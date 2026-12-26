-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import IntegralMTBrauer.Defs.GroupTheory
public import IntegralMTBrauer.Proofs.P2_CongruenceAndCounting
public import Mathlib.Algebra.MvPolynomial.PDeriv

import Mathlib.Algebra.MvPolynomial.Degrees
import Mathlib.Algebra.Polynomial.Derivative
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Data.Nat.Choose.Dvd
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic

namespace IntegralMTBrauer

section CommutatorJacobianHelpers

/-! ### Part 1: Truncated exponential and logarithm identities over `ZMod ℓ` (`ℓ > 2n`) -/

private lemma factorial_ne_zero_zmod {ℓ k : ℕ} [Fact ℓ.Prime] (hk : k < ℓ) :
    (k.factorial : ZMod ℓ) ≠ 0 := by
  have hℓ : Nat.Prime ℓ := Fact.out
  intro h0
  have hdvd : ℓ ∣ k.factorial := (ZMod.natCast_eq_zero_iff k.factorial ℓ).mp h0
  have hle : ℓ ≤ k := (hℓ.dvd_factorial).mp hdvd
  omega

private lemma nat_ne_zero_zmod {ℓ k : ℕ} [Fact ℓ.Prime] (hk1 : 1 ≤ k) (hkℓ : k < ℓ) :
    (k : ZMod ℓ) ≠ 0 := by
  intro h0
  have hdvd : ℓ ∣ k := (ZMod.natCast_eq_zero_iff k ℓ).mp h0
  have hle : ℓ ≤ k := Nat.le_of_dvd (by omega) hdvd
  omega

/-- For `1 ≤ n`, `truncExp 0 = 1`. -/
private lemma truncExp_zero_mat {n ℓ : ℕ} [Fact ℓ.Prime] (hn : 1 ≤ n) :
    truncExp (0 : Matrix (Fin n) (Fin n) (ZMod ℓ)) = 1 := by
  dsimp [truncExp]
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
  rw [Finset.sum_range_succ']
  have hrest : ∑ k ∈ Finset.range m, (((k + 1).factorial : ZMod ℓ))⁻¹ •
      (0 : Matrix (Fin (m + 1)) (Fin (m + 1)) (ZMod ℓ)) ^ (k + 1) = 0 :=
    Finset.sum_eq_zero fun k _ => by rw [zero_pow (Nat.succ_ne_zero k), smul_zero]
  rw [hrest, zero_add]
  simp

/-- Multiplicative law `truncExp ((a + b) • X) = truncExp (a • X) * truncExp (b • X)` for nilpotent
`X` (`X ^ n = 0`) over `ZMod ℓ` with `n < ℓ`. -/
private lemma truncExp_add_smul {n ℓ : ℕ} [Fact ℓ.Prime] (hnℓ : n < ℓ)
    (X : Matrix (Fin n) (Fin n) (ZMod ℓ)) (hX : X ^ n = 0) (a b : ZMod ℓ) :
    truncExp ((a + b) • X) = truncExp (a • X) * truncExp (b • X) := by
  have hXpow : ∀ m : ℕ, n ≤ m → X ^ m = 0 := fun m hm => by
    rw [← Nat.add_sub_cancel' hm, pow_add, hX, zero_mul]
  have hsmul : ∀ (c : ZMod ℓ), truncExp (c • X) =
      ∑ k ∈ Finset.range n, (((k.factorial : ZMod ℓ))⁻¹ * c ^ k) • (X ^ k) := fun c => by
    dsimp [truncExp]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [smul_pow, smul_smul]
  rw [hsmul (a + b), hsmul a, hsmul b, Finset.sum_mul]
  simp_rw [Finset.mul_sum, Matrix.smul_mul, Matrix.mul_smul, smul_smul, ← pow_add]
  have hprod_eq : ∑ i ∈ Finset.range n, ∑ j ∈ Finset.range n,
      (((i.factorial : ZMod ℓ))⁻¹ * a ^ i * (((j.factorial : ZMod ℓ))⁻¹ * b ^ j)) • X ^ (i + j) =
      ∑ k ∈ Finset.range n,
        (∑ i ∈ Finset.range (k + 1),
          (((i.factorial : ZMod ℓ))⁻¹ * a ^ i * ((((k - i).factorial : ZMod ℓ))⁻¹ * b ^ (k - i)))) •
        X ^ k := by
    rw [← Finset.sum_product']
    let P := (Finset.range n) ×ˢ (Finset.range n)
    let P_lt := P.filter (fun p : ℕ × ℕ => p.1 + p.2 < n)
    have hdrop : ∑ p ∈ P, (((p.1.factorial : ZMod ℓ))⁻¹ * a ^ p.1 *
        (((p.2.factorial : ZMod ℓ))⁻¹ * b ^ p.2)) • X ^ (p.1 + p.2) =
        ∑ p ∈ P_lt, (((p.1.factorial : ZMod ℓ))⁻¹ * a ^ p.1 *
        (((p.2.factorial : ZMod ℓ))⁻¹ * b ^ p.2)) • X ^ (p.1 + p.2) := by
      symm
      refine Finset.sum_subset (Finset.filter_subset _ _) fun p hp hnot => ?_
      have hge : n ≤ p.1 + p.2 := by
        have : ¬ (p.1 + p.2 < n) := fun h => hnot (Finset.mem_filter.mpr ⟨hp, h⟩)
        omega
      rw [hXpow (p.1 + p.2) hge, smul_zero]
    rw [hdrop]
    rw [← Finset.sum_fiberwise_of_maps_to (g := fun p : ℕ × ℕ => p.1 + p.2) (t := Finset.range n)
      (fun p hp => Finset.mem_range.mpr (Finset.mem_filter.mp hp).2)]
    refine Finset.sum_congr rfl fun k hk => ?_
    rw [Finset.mem_range] at hk
    rw [Finset.sum_smul]
    refine Finset.sum_bij (fun p _ => p.1) ?_ ?_ ?_ ?_
    · intro p hp
      have h1 := (Finset.mem_filter.mp hp).2
      exact Finset.mem_range.mpr (by omega)
    · intro p₁ hp₁ p₂ hp₂ h
      have h1 := (Finset.mem_filter.mp hp₁).2
      have h2 := (Finset.mem_filter.mp hp₂).2
      exact Prod.ext h (by omega)
    · intro i hi
      rw [Finset.mem_range] at hi
      refine ⟨(i, k - i), ?_, rfl⟩
      refine Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_product.mpr
        ⟨Finset.mem_range.mpr (by omega), Finset.mem_range.mpr (by omega)⟩, by omega⟩, by omega⟩
    · intro p hp
      have h1 := (Finset.mem_filter.mp hp).2
      have hp2 : p.2 = k - p.1 := by omega
      rw [hp2, ← h1]
      congr 2
      omega
  rw [hprod_eq]
  refine Finset.sum_congr rfl fun k hk => ?_
  rw [Finset.mem_range] at hk
  congr 1
  rw [add_pow, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i hi => ?_
  rw [Finset.mem_range] at hi
  have hi_le : i ≤ k := by omega
  have hfact_id : (k.choose i : ZMod ℓ) * (i.factorial : ZMod ℓ) * ((k - i).factorial : ZMod ℓ) =
      (k.factorial : ZMod ℓ) := by
    have h := congrArg (Nat.cast : ℕ → ZMod ℓ) (Nat.choose_mul_factorial_mul_factorial hi_le)
    simpa [Nat.cast_mul] using h
  have hk_ne : (k.factorial : ZMod ℓ) ≠ 0 := factorial_ne_zero_zmod (by omega)
  have hi_ne : (i.factorial : ZMod ℓ) ≠ 0 := factorial_ne_zero_zmod (by omega)
  have hki_ne : ((k - i).factorial : ZMod ℓ) ≠ 0 := factorial_ne_zero_zmod (by omega)
  have hcoeff : ((k.factorial : ZMod ℓ))⁻¹ * (k.choose i : ZMod ℓ) =
      ((i.factorial : ZMod ℓ))⁻¹ * (((k - i).factorial : ZMod ℓ))⁻¹ := by
    field_simp [hk_ne, hi_ne, hki_ne]
    linear_combination hfact_id
  calc ((k.factorial : ZMod ℓ))⁻¹ * (a ^ i * b ^ (k - i) * (k.choose i : ZMod ℓ))
      = (((k.factorial : ZMod ℓ))⁻¹ * (k.choose i : ZMod ℓ)) * (a ^ i * b ^ (k - i)) := by ring
    _ = (((i.factorial : ZMod ℓ))⁻¹ * (((k - i).factorial : ZMod ℓ))⁻¹) *
        (a ^ i * b ^ (k - i)) := by rw [hcoeff]
    _ = ((i.factorial : ZMod ℓ))⁻¹ * a ^ i * ((((k - i).factorial : ZMod ℓ))⁻¹ * b ^ (k - i)) := by ring

/-- Formal polynomial identity: for `1 ≤ n` and `n < ℓ`, the composition `E ∘ L` of the truncated
exponential and truncated logarithm polynomials of degree `< n` agrees with `1 + T` on all
coefficients of degree `< n`. -/
private lemma truncExp_comp_truncLog_coeff {n ℓ : ℕ} [Fact ℓ.Prime] (hn : 1 ≤ n) (hnℓ : n < ℓ) :
    let E : Polynomial (ZMod ℓ) :=
      ∑ k ∈ Finset.range n, Polynomial.C (((k.factorial : ZMod ℓ))⁻¹) * Polynomial.X ^ k
    let L : Polynomial (ZMod ℓ) :=
      ∑ k ∈ Finset.Ico 1 n,
        Polynomial.C (((-1 : ZMod ℓ) ^ (k - 1)) * ((k : ZMod ℓ))⁻¹) * Polynomial.X ^ k
    ∀ j < n, (E.comp L).coeff j = (1 + Polynomial.X : Polynomial (ZMod ℓ)).coeff j := by
  intro E L
  let Q : Polynomial (ZMod ℓ) := E.comp L
  have hE_coeff : ∀ k : ℕ, E.coeff k = if k < n then ((k.factorial : ZMod ℓ))⁻¹ else 0 := fun k => by
    dsimp [E]
    rw [Polynomial.finsetSum_coeff]
    simp only [Polynomial.coeff_C_mul_X_pow]
    rw [Finset.sum_ite_eq]
    by_cases hk : k < n <;> simp [hk]
  have hL_coeff : ∀ k : ℕ, L.coeff k =
      if 1 ≤ k ∧ k < n then ((-1 : ZMod ℓ) ^ (k - 1)) * ((k : ZMod ℓ))⁻¹ else 0 := fun k => by
    dsimp [L]
    rw [Polynomial.finsetSum_coeff]
    simp only [Polynomial.coeff_C_mul_X_pow]
    rw [Finset.sum_ite_eq]
    by_cases hk : 1 ≤ k ∧ k < n <;> simp [Finset.mem_Ico, hk]
  have hL0 : L.eval 0 = 0 := by
    rw [← Polynomial.coeff_zero_eq_eval_zero, hL_coeff 0]
    simp
  have hE_deriv : Polynomial.derivative E =
      E - Polynomial.C ((((n - 1).factorial : ZMod ℓ))⁻¹) * Polynomial.X ^ (n - 1) := by
    ext j
    rw [Polynomial.coeff_derivative, Polynomial.coeff_sub, Polynomial.coeff_C_mul_X_pow,
      hE_coeff (j + 1), hE_coeff j]
    by_cases hj : j + 1 < n
    · have hj_ne : j ≠ n - 1 := by omega
      have hjn : j < n := by omega
      simp only [hj, hjn, hj_ne, ↓reduceIte, sub_zero]
      have hfact : (((j + 1).factorial : ZMod ℓ)) = (j + 1 : ZMod ℓ) * (j.factorial : ZMod ℓ) := by
        rw [Nat.factorial_succ, Nat.cast_mul, Nat.cast_add, Nat.cast_one]
      have hj1_ne : (j + 1 : ZMod ℓ) ≠ 0 := by
        have := nat_ne_zero_zmod (ℓ := ℓ) (k := j + 1) (by omega) (by omega)
        simpa using this
      have hjf_ne : (j.factorial : ZMod ℓ) ≠ 0 := factorial_ne_zero_zmod (by omega)
      rw [hfact, mul_inv]
      field_simp [hj1_ne, hjf_ne]
    · by_cases hjeq : j = n - 1
      · subst hjeq
        have hlt : n - 1 < n := by omega
        have hnot : ¬ (n - 1 + 1 < n) := by omega
        simp [hlt, hnot]
      · have hnot : ¬ (j < n) := by omega
        simp [hj, hnot, hjeq]
  have hL_deriv : (1 + Polynomial.X) * Polynomial.derivative L =
      1 - (-Polynomial.X) ^ (n - 1) := by
    have hLd : Polynomial.derivative L = ∑ j ∈ Finset.range (n - 1), (-Polynomial.X) ^ j := by
      ext j
      rw [Polynomial.coeff_derivative, hL_coeff (j + 1), Polynomial.finsetSum_coeff]
      have hterm : ∀ m ∈ Finset.range (n - 1), ((-Polynomial.X : Polynomial (ZMod ℓ)) ^ m).coeff j =
          if j = m then (-1 : ZMod ℓ) ^ m else 0 := fun m _ => by
        rw [show (-Polynomial.X : Polynomial (ZMod ℓ)) = Polynomial.C (-1) * Polynomial.X by simp,
          mul_pow, ← map_pow, Polynomial.coeff_C_mul_X_pow]
      rw [Finset.sum_congr rfl hterm, Finset.sum_ite_eq]
      by_cases hj : j < n - 1
      · have hj1 : 1 ≤ j + 1 ∧ j + 1 < n := by omega
        have hj1_ne : ((j + 1 : ℕ) : ZMod ℓ) ≠ 0 := nat_ne_zero_zmod (by omega) (by omega)
        simp only [Finset.mem_range, hj, hj1, and_self, ↓reduceIte, Nat.add_sub_cancel]
        have hcast : (j : ZMod ℓ) + 1 = ((j + 1 : ℕ) : ZMod ℓ) := by push_cast; rfl
        rw [hcast, mul_assoc, inv_mul_cancel₀ hj1_ne, mul_one]
      · have hj1 : ¬ (j + 1 < n) := by omega
        simp [Finset.mem_range, hj, hj1]
    rw [hLd]
    have hgeom : ∀ m : ℕ, (1 + Polynomial.X : Polynomial (ZMod ℓ)) *
        ∑ j ∈ Finset.range m, (-Polynomial.X) ^ j = 1 - (-Polynomial.X) ^ m := by
      intro m
      induction m with
      | zero => simp
      | succ m ih =>
        rw [Finset.sum_range_succ, mul_add, ih, pow_succ']
        ring
    exact hgeom (n - 1)
  have hX_dvd_L : Polynomial.X ∣ L := by
    rw [Polynomial.X_dvd_iff, Polynomial.coeff_zero_eq_eval_zero]
    exact hL0
  have hXn_dvd_Ln : Polynomial.X ^ (n - 1) ∣ L ^ (n - 1) := pow_dvd_pow_of_dvd hX_dvd_L (n - 1)
  have hode : ∀ j < n - 1, ((1 + Polynomial.X) * Polynomial.derivative Q).coeff j = Q.coeff j := by
    intro j hj
    have hQderiv : Polynomial.derivative Q = Polynomial.derivative L * (Polynomial.derivative E).comp L :=
      Polynomial.derivative_comp E L
    rw [hQderiv, ← mul_assoc, hL_deriv, hE_deriv, Polynomial.sub_comp, Polynomial.mul_comp,
      Polynomial.C_comp, Polynomial.pow_comp, Polynomial.X_comp]
    obtain ⟨U, hU⟩ := hXn_dvd_Ln
    rw [hU]
    have hdiff : (1 - (-Polynomial.X) ^ (n - 1)) *
        (Q - Polynomial.C ((((n - 1).factorial : ZMod ℓ))⁻¹) * (Polynomial.X ^ (n - 1) * U)) =
        Q + Polynomial.X ^ (n - 1) *
          (- Q * Polynomial.C ((-1 : ZMod ℓ) ^ (n - 1)) -
            Polynomial.C ((((n - 1).factorial : ZMod ℓ))⁻¹) * U *
              (1 - (-Polynomial.X) ^ (n - 1))) := by
      have hneg : (-Polynomial.X : Polynomial (ZMod ℓ)) ^ (n - 1) =
          Polynomial.C ((-1 : ZMod ℓ) ^ (n - 1)) * Polynomial.X ^ (n - 1) := by
        rw [show (-Polynomial.X : Polynomial (ZMod ℓ)) = Polynomial.C (-1) * Polynomial.X by simp,
          mul_pow, ← map_pow]
      rw [hneg]
      ring
    rw [hdiff, Polynomial.coeff_add, Polynomial.coeff_X_pow_mul']
    have hnot_le : ¬ (n - 1 ≤ j) := by omega
    simp [hnot_le]
  have hQ0 : Q.coeff 0 = 1 := by
    rw [Polynomial.coeff_zero_eq_eval_zero]
    dsimp [Q]
    rw [Polynomial.eval_comp, hL0, ← Polynomial.coeff_zero_eq_eval_zero, hE_coeff 0]
    have hn0 : 0 < n := by omega
    simp [hn0]
  intro j
  induction j with
  | zero =>
    intro _
    rw [hQ0]
    simp [Polynomial.coeff_one, Polynomial.coeff_X]
  | succ j ih =>
    intro hj
    have hstep := hode j (by omega)
    have hlhs : ((1 + Polynomial.X) * Polynomial.derivative Q).coeff j =
        (j + 1 : ZMod ℓ) * Q.coeff (j + 1) + (j : ZMod ℓ) * Q.coeff j := by
      rw [add_mul, one_mul, Polynomial.coeff_add, Polynomial.coeff_derivative]
      cases j with
      | zero => simp
      | succ k =>
        rw [Polynomial.coeff_X_mul, Polynomial.coeff_derivative]
        push_cast
        ring
    rw [hlhs] at hstep
    have hj1_ne : (j + 1 : ZMod ℓ) ≠ 0 := by
      have := nat_ne_zero_zmod (ℓ := ℓ) (k := j + 1) (by omega) (by omega)
      simpa using this
    cases j with
    | zero =>
      simp only [Nat.cast_zero, zero_add, one_mul, zero_mul, add_zero, hQ0] at hstep
      rw [hstep]
      simp [Polynomial.coeff_one, Polynomial.coeff_X]
    | succ k =>
      have hprev := ih (by omega)
      cases k with
      | zero =>
        have hQ1 : Q.coeff 1 = 1 := by simpa [Polynomial.coeff_one, Polynomial.coeff_X] using hprev
        simp only [zero_add, Nat.cast_one, one_mul, hQ1] at hstep
        have h0 : ((1 + 1 : ZMod ℓ) * Q.coeff 2) = 0 := by linear_combination hstep
        have h2_ne : (1 + 1 : ZMod ℓ) ≠ 0 := by simpa using hj1_ne
        have hQ2 : Q.coeff 2 = 0 := (mul_eq_zero.mp h0).resolve_left h2_ne
        rw [hQ2]
        simp [Polynomial.coeff_one, Polynomial.coeff_X]
      | succ m =>
        have hQm : Q.coeff (m + 2) = 0 := by
          have : (1 + Polynomial.X : Polynomial (ZMod ℓ)).coeff (m + 2) = 0 := by
            simp [Polynomial.coeff_one, Polynomial.coeff_X]
          rwa [this] at hprev
        rw [hQm, mul_zero, add_zero] at hstep
        have hQnext : Q.coeff (m + 3) = 0 := (mul_eq_zero.mp hstep).resolve_left hj1_ne
        rw [hQnext]
        simp [Polynomial.coeff_one, Polynomial.coeff_X]

/-- Nilpotency of `truncLog U` when `(U - 1) ^ n = 0`. -/
private lemma truncLog_pow_eq_zero {n ℓ : ℕ} [Fact ℓ.Prime]
    (U : Matrix (Fin n) (Fin n) (ZMod ℓ)) (hU : (U - 1) ^ n = 0) :
    (truncLog U) ^ n = 0 := by
  let N := U - 1
  have hfact : ∃ M : Matrix (Fin n) (Fin n) (ZMod ℓ), truncLog U = N * M ∧ Commute N M := by
    refine ⟨∑ k ∈ Finset.Ico 1 n,
        (((-1 : ZMod ℓ) ^ (k - 1)) * ((k : ZMod ℓ))⁻¹) • (N ^ (k - 1)), ?_, ?_⟩
    · dsimp [truncLog]
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun k hk => ?_
      rw [Finset.mem_Ico] at hk
      rw [Matrix.mul_smul, ← pow_succ', Nat.sub_add_cancel hk.1]
    · rw [Commute, SemiconjBy, Finset.mul_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [Matrix.mul_smul, Matrix.smul_mul, ← pow_succ', ← pow_succ]
  obtain ⟨M, hM, hcomm⟩ := hfact
  rw [hM, hcomm.mul_pow, hU, zero_mul]

/-- Inverse identity `truncExp (truncLog U) = U` for `(U - 1)^n = 0`, `1 ≤ n < ℓ`. -/
private lemma truncExp_truncLog_eq {n ℓ : ℕ} [Fact ℓ.Prime] (hn : 1 ≤ n) (hnℓ : n < ℓ)
    (U : Matrix (Fin n) (Fin n) (ZMod ℓ)) (hU : (U - 1) ^ n = 0) :
    truncExp (truncLog U) = U := by
  let N := U - 1
  let E : Polynomial (ZMod ℓ) :=
    ∑ k ∈ Finset.range n, Polynomial.C (((k.factorial : ZMod ℓ))⁻¹) * Polynomial.X ^ k
  let L : Polynomial (ZMod ℓ) :=
    ∑ k ∈ Finset.Ico 1 n,
      Polynomial.C (((-1 : ZMod ℓ) ^ (k - 1)) * ((k : ZMod ℓ))⁻¹) * Polynomial.X ^ k
  have haeval_E : ∀ M : Matrix (Fin n) (Fin n) (ZMod ℓ), Polynomial.aeval M E = truncExp M := fun M => by
    dsimp [E, truncExp]
    rw [map_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [map_mul, Polynomial.aeval_C, map_pow, Polynomial.aeval_X, Algebra.algebraMap_eq_smul_one,
      smul_mul_assoc, one_mul]
  have haeval_L : Polynomial.aeval N L = truncLog U := by
    dsimp [L, truncLog]
    rw [map_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [map_mul, Polynomial.aeval_C, map_pow, Polynomial.aeval_X, Algebra.algebraMap_eq_smul_one,
      smul_mul_assoc, one_mul]
  have hcomp : Polynomial.aeval N (E.comp L) = truncExp (truncLog U) := by
    rw [Polynomial.aeval_comp, haeval_L, haeval_E]
  have hQ_eval : Polynomial.aeval N (E.comp L) = 1 + N := by
    have hcoeff := truncExp_comp_truncLog_coeff (ℓ := ℓ) hn hnℓ
    rw [Polynomial.aeval_eq_sum_range]
    have hsplit : ∀ m : ℕ, ∑ k ∈ Finset.range m, ((E.comp L).coeff k) • N ^ k =
        ∑ k ∈ Finset.range (min m n), ((E.comp L).coeff k) • N ^ k := fun m => by
      symm
      refine Finset.sum_subset (Finset.range_mono (min_le_left m n)) fun k hk hnot => ?_
      have hge : n ≤ k := by
        rw [Finset.mem_range] at hk hnot
        omega
      have hNk : N ^ k = 0 := by rw [← Nat.add_sub_cancel' hge, pow_add, hU, zero_mul]
      rw [hNk, smul_zero]
    rw [hsplit]
    have hmin_le : min ((E.comp L).natDegree + 1) n ≤ n := min_le_right _ _
    have heq_n : ∑ k ∈ Finset.range (min ((E.comp L).natDegree + 1) n), ((E.comp L).coeff k) • N ^ k =
        ∑ k ∈ Finset.range n, ((E.comp L).coeff k) • N ^ k := by
      refine Finset.sum_subset (Finset.range_mono hmin_le) fun k hk hnot => ?_
      have hgt : (E.comp L).natDegree < k := by
        rw [Finset.mem_range] at hk hnot
        omega
      rw [Polynomial.coeff_eq_zero_of_natDegree_lt hgt, zero_smul]
    rw [heq_n]
    have hcongr : ∑ k ∈ Finset.range n, ((E.comp L).coeff k) • N ^ k =
        ∑ k ∈ Finset.range n, ((1 + Polynomial.X : Polynomial (ZMod ℓ)).coeff k) • N ^ k :=
      Finset.sum_congr rfl fun k hk => by rw [hcoeff k (Finset.mem_range.mp hk)]
    rw [hcongr]
    by_cases hn1 : n = 1
    · subst hn1
      have hN1 : N = 0 := by simpa using hU
      rw [Finset.range_one, Finset.sum_singleton]
      simp [hN1, Polynomial.coeff_one, Polynomial.coeff_X]
    · have h01 : Finset.range n = insert 0 (insert 1 (Finset.Ico 2 n)) := by
        ext k; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Ico]; omega
      rw [h01, Finset.sum_insert (by simp), Finset.sum_insert (by simp)]
      have htail : ∑ k ∈ Finset.Ico 2 n, ((1 + Polynomial.X : Polynomial (ZMod ℓ)).coeff k) • N ^ k = 0 :=
        Finset.sum_eq_zero fun k hk => by
          rw [Finset.mem_Ico] at hk
          have hk0 : k ≠ 0 := by omega
          have hk1 : 1 ≠ k := by omega
          simp [Polynomial.coeff_one, Polynomial.coeff_X, hk0, hk1]
      rw [htail, add_zero]
      simp [Polynomial.coeff_one, Polynomial.coeff_X]
  rw [← hcomp, hQ_eval]
  dsimp [N]
  abel

/-! ### Part 2: Polynomial matrix calculus, degrees, and partial derivatives -/

private lemma totalDegree_pderiv_le {σ R : Type*} [CommRing R] [DecidableEq σ]
    (j : σ) (f : MvPolynomial σ R) :
    (MvPolynomial.pderiv j f).totalDegree ≤ f.totalDegree - 1 := by
  classical
  rw [MvPolynomial.totalDegree, Finset.sup_le_iff]
  intro s hs
  rw [MvPolynomial.mem_support_iff, MvPolynomial.coeff_pderiv] at hs
  have hmem : s + Finsupp.single j 1 ∈ f.support := by
    rw [MvPolynomial.mem_support_iff]
    intro h0
    rw [h0, zero_mul] at hs
    exact hs rfl
  have hle := MvPolynomial.le_totalDegree hmem
  have hsum : (s + Finsupp.single j 1).sum (fun _ e => e) = s.sum (fun _ e => e) + 1 := by
    rw [Finsupp.sum_add_index' (fun _ => rfl) (fun _ _ _ => rfl), Finsupp.sum_single_index rfl]
  omega

private lemma totalDegree_matrix_mul_le {n d : ℕ} {R : Type*} [CommRing R]
    {A B : Matrix (Fin n) (Fin n) (MvPolynomial (Fin d) R)} {D₁ D₂ : ℕ}
    (hA : ∀ a b, (A a b).totalDegree ≤ D₁) (hB : ∀ a b, (B a b).totalDegree ≤ D₂) :
    ∀ a b, ((A * B) a b).totalDegree ≤ D₁ + D₂ := by
  intro a b
  rw [Matrix.mul_apply]
  refine le_trans (MvPolynomial.totalDegree_finsetSum _ _) ?_
  rw [Finset.sup_le_iff]
  intro m _
  exact le_trans (MvPolynomial.totalDegree_mul _ _) (Nat.add_le_add (hA a m) (hB m b))

private lemma totalDegree_det_le {d : ℕ} {R : Type*} [CommRing R]
    (M : Matrix (Fin d) (Fin d) (MvPolynomial (Fin d) R)) (D : ℕ)
    (hM : ∀ i j, (M i j).totalDegree ≤ D) :
    (Matrix.det M).totalDegree ≤ d * D := by
  classical
  rw [Matrix.det_apply]
  refine le_trans (MvPolynomial.totalDegree_finsetSum _ _) ?_
  rw [Finset.sup_le_iff]
  intro σ _
  have hsmul : ((Equiv.Perm.sign σ : ℤ) • ∏ i : Fin d, M (σ i) i).totalDegree ≤
      (∏ i : Fin d, M (σ i) i).totalDegree := by
    rw [zsmul_eq_mul]
    have hC : ((Equiv.Perm.sign σ : ℤ) : MvPolynomial (Fin d) R) =
        MvPolynomial.C ((Equiv.Perm.sign σ : ℤ) : R) := by simp
    rw [hC]
    refine le_trans (MvPolynomial.totalDegree_mul _ _) ?_
    rw [MvPolynomial.totalDegree_C, zero_add]
  refine le_trans hsmul ?_
  refine le_trans (MvPolynomial.totalDegree_finsetProd _ _) ?_
  calc ∑ i : Fin d, (M (σ i) i).totalDegree
      ≤ ∑ _i : Fin d, D := Finset.sum_le_sum fun i _ => hM (σ i) i
    _ = d * D := by simp

private lemma matrix_map_pderiv_mul {n d : ℕ} {R : Type*} [CommRing R]
    (j : Fin d) (A B : Matrix (Fin n) (Fin n) (MvPolynomial (Fin d) R)) :
    (A * B).map (MvPolynomial.pderiv j) =
      A.map (MvPolynomial.pderiv j) * B + A * B.map (MvPolynomial.pderiv j) := by
  ext a b
  simp only [Matrix.map_apply, Matrix.mul_apply, Matrix.add_apply, map_sum,
    MvPolynomial.pderiv_mul, Finset.sum_add_distrib]

private lemma list_prod_pderiv_eval_zero {n d : ℕ} {R : Type*} [CommRing R]
    (j : Fin d) (L : List (Matrix (Fin n) (Fin n) (MvPolynomial (Fin d) R)))
    (hL1 : ∀ M ∈ L, M.map (MvPolynomial.eval 0) = 1) :
    (L.prod.map (MvPolynomial.pderiv j)).map (MvPolynomial.eval 0) =
      (L.map (fun M => (M.map (MvPolynomial.pderiv j)).map (MvPolynomial.eval 0))).sum := by
  induction L with
  | nil =>
    simp only [List.prod_nil, List.map_nil, List.sum_nil]
    ext a b
    by_cases hab : a = b
    · subst hab; simp [Matrix.one_apply_eq]
    · simp [Matrix.one_apply_ne hab]
  | cons M Ms ih =>
    have hM1 : M.map (MvPolynomial.eval 0) = 1 := hL1 M List.mem_cons_self
    have hMs1 : ∀ N ∈ Ms, N.map (MvPolynomial.eval 0) = 1 := fun N hN =>
      hL1 N (List.mem_cons_of_mem M hN)
    have hMs_prod1 : Ms.prod.map (MvPolynomial.eval 0) = 1 := by
      clear ih hM1 M hL1
      induction Ms with
      | nil =>
        ext a b
        by_cases hab : a = b
        · subst hab; simp [Matrix.one_apply_eq]
        · simp [Matrix.one_apply_ne hab]
      | cons N Ns ihN =>
        rw [List.prod_cons, Matrix.map_mul, hMs1 N List.mem_cons_self, Matrix.one_mul]
        exact ihN fun K hK => hMs1 K (List.mem_cons_of_mem N hK)
    rw [List.prod_cons, List.map_cons, List.sum_cons, matrix_map_pderiv_mul,
      Matrix.map_add _ (map_add _), Matrix.map_mul, Matrix.map_mul, hM1, hMs_prod1,
      Matrix.mul_one, Matrix.one_mul, ih hMs1]

/-- Extracting `d` coordinates from `d` linearly independent matrices over a field so that the
resulting `d × d` evaluation matrix has nonzero determinant. -/
private lemma exists_coords_det_ne_zero
    {n d : ℕ} {K : Type*} [Field K]
    (v : Fin d → Matrix (Fin n) (Fin n) K)
    (hv : LinearIndependent K v) :
    ∃ coord : Fin d → Fin n × Fin n,
      Matrix.det (fun i j : Fin d => v j (coord i).1 (coord i).2) ≠ 0 := by
  classical
  let M : Matrix (Fin d) (Fin n × Fin n) K := fun j p => v j p.1 p.2
  let col : (Fin n × Fin n) → (Fin d → K) := fun p j => M j p
  have hspan_top : Submodule.span K (Set.range col) = ⊤ := by
    by_contra hlt
    have hlt' : Submodule.span K (Set.range col) < ⊤ := lt_top_iff_ne_top.mpr hlt
    obtain ⟨φ, hφ_ne, hφ_ker⟩ := Submodule.exists_le_ker_of_lt_top _ hlt'
    let c : Fin d → K := fun j => φ (Pi.single j 1)
    have hφ_eq : ∀ w : Fin d → K, φ w = ∑ j : Fin d, w j * c j := fun w => by
      have hw : w = ∑ j : Fin d, w j • Pi.single j (1 : K) := by
        funext i; simp [Finset.sum_apply, Pi.single_apply]
      conv_lhs => rw [hw]
      rw [map_sum]
      refine Finset.sum_congr rfl fun j _ => by rw [map_smul, smul_eq_mul]
    have hc_sum : ∑ j : Fin d, c j • v j = 0 := by
      ext a b
      rw [Matrix.sum_apply]
      have hmem : col (a, b) ∈ LinearMap.ker φ :=
        hφ_ker (Submodule.subset_span ⟨(a, b), rfl⟩)
      rw [LinearMap.mem_ker, hφ_eq] at hmem
      simpa [col, M, mul_comm] using hmem
    have hc0 : ∀ j : Fin d, c j = 0 := Fintype.linearIndependent_iff.mp hv c hc_sum
    apply hφ_ne
    apply LinearMap.ext
    intro w
    rw [hφ_eq w]
    simp [hc0]
  obtain ⟨s, hs_sub, hs_span, hs_li⟩ := exists_linearIndependent K (Set.range col)
  have hs_top : Submodule.span K (Set.range (Subtype.val : s → Fin d → K)) = ⊤ := by
    rw [Subtype.range_coe_subtype, Set.ofPred_mem_eq, hs_span, hspan_top]
  let b : Module.Basis s K (Fin d → K) := Module.Basis.mk hs_li (le_of_eq hs_top.symm)
  have : Finite s := (Set.finite_range col).subset hs_sub
  have : Fintype s := Fintype.ofFinite s
  have hcard : Fintype.card s = d := by
    have h1 := Module.finrank_eq_card_basis b
    rw [Module.finrank_fin_fun] at h1
    exact h1.symm
  let e : Fin d ≃ s := (Fintype.equivFinOfCardEq hcard).symm
  choose coord hcoord using fun i : Fin d => hs_sub (e i).2
  refine ⟨coord, ?_⟩
  have hrows_li : LinearIndependent K (fun i : Fin d => fun j : Fin d => v j (coord i).1 (coord i).2) := by
    have heq : (fun i : Fin d => fun j : Fin d => v j (coord i).1 (coord i).2) =
        fun i => (e i).1 := by
      funext i
      exact hcoord i
    rw [heq]
    exact hs_li.comp e e.injective
  exact (Matrix.isUnit_iff_isUnit_det _ |>.mp (Matrix.linearIndependent_row_iff_isUnit.mp hrows_li)).ne_zero

end CommutatorJacobianHelpers

@[expose] public section

/-- **Section 6.2 invariant-functional Lie-spanning derivation**:
Given a subgroup `H ≤ GL_n(F_ℓ)` preserving a Lie subspace `LieS ≤ Mat_n(F_ℓ)` by conjugation,
a spanning family `gen` of `LieS`, and the invariant-functional criterion (every `H`-invariant
linear form on `LieS` vanishes), every proper subspace `W < LieS` misses some commutator
difference `h * gen i * h⁻¹ - gen i` (`h ∈ H`). -/
theorem ad_diff_span_of_inv_form
    {n ℓ : ℕ} [Fact ℓ.Prime]
    (H : Subgroup (Matrix.GeneralLinearGroup (Fin n) (ZMod ℓ)))
    (LieS : Submodule (ZMod ℓ) (Matrix (Fin n) (Fin n) (ZMod ℓ)))
    (hAd_mem : ∀ h ∈ H, ∀ X ∈ LieS, h.val * X * h.inv ∈ LieS)
    {ι : Type*} (gen : ι → Matrix (Fin n) (Fin n) (ZMod ℓ))
    (hgen_mem : ∀ i : ι, gen i ∈ LieS)
    (hgen_span : Submodule.span (ZMod ℓ) (Set.range gen) = LieS)
    (hinv_zero : ∀ φ : LieS →ₗ[ZMod ℓ] ZMod ℓ,
      (∀ h (hh : h ∈ H) (x : LieS), φ ⟨h.val * x.1 * h.inv, hAd_mem h hh x.1 x.2⟩ = φ x) →
      φ = 0) :
    ∀ W : Submodule (ZMod ℓ) (Matrix (Fin n) (Fin n) (ZMod ℓ)),
      W < LieS →
      ∃ h ∈ H, ∃ i : ι,
        h.val * gen i * h.inv - gen i ∈ LieS ∧
        h.val * gen i * h.inv - gen i ∉ W := by
  intro W hWlt
  let W' : Submodule (ZMod ℓ) LieS := W.comap LieS.subtype
  have hW'lt : W' < ⊤ := by
    rw [lt_top_iff_ne_top]
    intro htop
    apply ne_of_lt hWlt
    refine le_antisymm (le_of_lt hWlt) fun x hx => ?_
    have : (⟨x, hx⟩ : LieS) ∈ W' := htop.symm ▸ trivial
    exact this
  obtain ⟨φ, hφ_ne, hφ_ker⟩ := Submodule.exists_le_ker_of_lt_top W' hW'lt
  by_contra hall
  push Not at hall
  apply hφ_ne
  apply hinv_zero
  intro h hh x
  have hlin_eq : ∀ y : LieS, φ ⟨h.val * y.1 * h.inv, hAd_mem h hh y.1 y.2⟩ - φ y = 0 := by
    let ψ : LieS →ₗ[ZMod ℓ] ZMod ℓ :=
      { toFun := fun y => φ ⟨h.val * y.1 * h.inv, hAd_mem h hh y.1 y.2⟩ - φ y
        map_add' := fun y₁ y₂ => by
          have h1 : (⟨h.val * (y₁ + y₂).1 * h.inv, hAd_mem h hh _ (LieS.add_mem y₁.2 y₂.2)⟩ : LieS) =
              ⟨h.val * y₁.1 * h.inv, hAd_mem h hh y₁.1 y₁.2⟩ +
              ⟨h.val * y₂.1 * h.inv, hAd_mem h hh y₂.1 y₂.2⟩ := by
            ext; simp [Submodule.coe_add, Matrix.mul_add, Matrix.add_mul]
          rw [h1, map_add, map_add]; ring
        map_smul' := fun c y => by
          have h1 : (⟨h.val * (c • y).1 * h.inv, hAd_mem h hh _ (LieS.smul_mem c y.2)⟩ : LieS) =
              c • ⟨h.val * y.1 * h.inv, hAd_mem h hh y.1 y.2⟩ := by
            ext; simp [SetLike.val_smul]
          rw [h1, map_smul, map_smul]; simp [mul_sub] }
    have hψ_gen : ∀ i : ι, ψ ⟨gen i, hgen_mem i⟩ = 0 := by
      intro i
      have hmemLie : h.val * gen i * h.inv - gen i ∈ LieS :=
        LieS.sub_mem (hAd_mem h hh (gen i) (hgen_mem i)) (hgen_mem i)
      have hmemW : h.val * gen i * h.inv - gen i ∈ W := hall h hh i hmemLie
      have hker : (⟨h.val * gen i * h.inv - gen i, hmemLie⟩ : LieS) ∈ LinearMap.ker φ :=
        hφ_ker hmemW
      rw [LinearMap.mem_ker] at hker
      have hsub : (⟨h.val * gen i * h.inv - gen i, hmemLie⟩ : LieS) =
          ⟨h.val * gen i * h.inv, hAd_mem h hh (gen i) (hgen_mem i)⟩ - ⟨gen i, hgen_mem i⟩ := rfl
      rw [hsub, map_sub] at hker
      exact hker
    intro y
    have hy_span : y.1 ∈ Submodule.span (ZMod ℓ) (Set.range gen) := hgen_span.symm ▸ y.2
    refine Submodule.span_induction (p := fun z hz => ψ ⟨z, hgen_span ▸ hz⟩ = 0)
      (fun z hz => by rcases hz with ⟨i, rfl⟩; exact hψ_gen i)
      (by exact map_zero ψ)
      (fun z₁ z₂ hz₁ hz₂ h₁ h₂ => by
        have : (⟨z₁ + z₂, hgen_span ▸ Submodule.add_mem _ hz₁ hz₂⟩ : LieS) =
            ⟨z₁, hgen_span ▸ hz₁⟩ + ⟨z₂, hgen_span ▸ hz₂⟩ := rfl
        rw [this, map_add, h₁, h₂, add_zero])
      (fun c z hz hcz => by
        have : (⟨c • z, hgen_span ▸ Submodule.smul_mem _ c hz⟩ : LieS) =
            c • ⟨z, hgen_span ▸ hz⟩ := rfl
        rw [this, map_smul, hcz, smul_zero])
      hy_span
  exact sub_eq_zero.mp (hlin_eq x)

/-- **Section 6.2 unipotent polynomial exponential identity**:
For `1 ≤ n`, prime `ℓ > 2n`, and `u ∈ GL_n(F_ℓ)` with `u^ℓ = 1`, we have
`truncExp (t • truncLog u.val) = (u ^ t.val).val` for every `t : ZMod ℓ`. -/
theorem truncExp_smul_truncLog_eq_pow
    {n ℓ : ℕ} [Fact ℓ.Prime] (hn : 1 ≤ n) (hℓ : 2 * n < ℓ)
    (u : Matrix.GeneralLinearGroup (Fin n) (ZMod ℓ))
    (hu : u ^ ℓ = 1) (t : ZMod ℓ) :
    truncExp (t • truncLog u.val) = (u ^ t.val).val := by
  have hℓPrime : Nat.Prime ℓ := Fact.out
  have hu_pow : u.val ^ ℓ = 1 := by
    have h1 := congrArg Units.val hu
    simpa using h1
  have hUsub_ℓ : (u.val - 1) ^ ℓ = 0 := by
    have hdecomp : u.val = 1 + (u.val - 1) := by abel
    have h1 : (1 + (u.val - 1)) ^ ℓ = 1 := by rw [← hdecomp]; exact hu_pow
    have hcomm : Commute (u.val - 1) (1 : Matrix (Fin n) (Fin n) (ZMod ℓ)) := Commute.one_right _
    have hexpand : (1 + (u.val - 1)) ^ ℓ = 1 + (u.val - 1) ^ ℓ := by
      rw [add_comm, hcomm.add_pow, Finset.sum_range_succ]
      have htop : (u.val - 1) ^ ℓ * 1 ^ (ℓ - ℓ) * (ℓ.choose ℓ : Matrix (Fin n) (Fin n) (ZMod ℓ)) =
          (u.val - 1) ^ ℓ := by simp
      rw [htop]
      have hbot : ∑ k ∈ Finset.range ℓ, (u.val - 1) ^ k * 1 ^ (ℓ - k) *
          (ℓ.choose k : Matrix (Fin n) (Fin n) (ZMod ℓ)) = 1 := by
        have hsplit : Finset.range ℓ = insert 0 (Finset.image Nat.succ (Finset.range (ℓ - 1))) := by
          ext k
          simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_image]
          constructor
          · intro hk; cases k with
            | zero => exact Or.inl rfl
            | succ k => exact Or.inr ⟨k, by omega, rfl⟩
          · rintro (rfl | ⟨k, hk, rfl⟩) <;> omega
        rw [hsplit, Finset.sum_insert (by simp), Finset.sum_image (fun _ _ _ _ h => Nat.succ.inj h)]
        have hmid : ∑ k ∈ Finset.range (ℓ - 1), (u.val - 1) ^ (k + 1) * 1 ^ (ℓ - (k + 1)) *
            (ℓ.choose (k + 1) : Matrix (Fin n) (Fin n) (ZMod ℓ)) = 0 := by
          refine Finset.sum_eq_zero fun k hk => ?_
          rw [Finset.mem_range] at hk
          have hdvd : ℓ ∣ ℓ.choose (k + 1) :=
            Nat.Prime.dvd_choose_self hℓPrime (Nat.succ_ne_zero k) (by omega)
          have hz : (ℓ.choose (k + 1) : ZMod ℓ) = 0 := (ZMod.natCast_eq_zero_iff _ ℓ).mpr hdvd
          have hzm : (ℓ.choose (k + 1) : Matrix (Fin n) (Fin n) (ZMod ℓ)) = 0 := by
            ext i j; rw [Matrix.natCast_apply]; by_cases hij : i = j <;> simp [hij, hz]
          rw [hzm, mul_zero]
        rw [hmid, add_zero]
        simp
      rw [hbot]
    rw [hexpand] at h1
    exact add_left_cancel (h1.trans (add_zero 1).symm)
  have hUsub_n : (u.val - 1) ^ n = 0 := by
    let f : Module.End (ZMod ℓ) (Fin n → ZMod ℓ) := Matrix.toLin' (u.val - 1)
    have hf_pow : ∀ k : ℕ, f ^ k = Matrix.toLin' ((u.val - 1) ^ k) := fun k => by
      induction k with
      | zero => rw [pow_zero, pow_zero, Matrix.toLin'_one]; rfl
      | succ k ih => rw [pow_succ, pow_succ, ih]; exact (Matrix.toLin'_mul _ _).symm
    have hfm : f ^ ℓ = 0 := by rw [hf_pow ℓ, hUsub_ℓ, map_zero]
    have hrange_anti : ∀ k : ℕ, LinearMap.range (f ^ (k + 1)) ≤ LinearMap.range (f ^ k) := by
      intro k y hy; rcases hy with ⟨x, rfl⟩; refine ⟨f x, ?_⟩; rw [pow_succ]; rfl
    have hstab : ∀ k : ℕ, LinearMap.range (f ^ (k + 1)) = LinearMap.range (f ^ k) →
        ∀ j : ℕ, LinearMap.range (f ^ (k + j)) = LinearMap.range (f ^ k) := by
      intro k hk j
      induction j with
      | zero => simp
      | succ j ih =>
        have h1 : LinearMap.range (f ^ (k + j + 1)) = (LinearMap.range (f ^ (k + j))).map f := by
          rw [pow_succ', ← LinearMap.range_comp]; rfl
        have h2 : LinearMap.range (f ^ (k + 1)) = (LinearMap.range (f ^ k)).map f := by
          rw [pow_succ', ← LinearMap.range_comp]; rfl
        rw [← Nat.add_assoc, h1, ih, ← h2, hk]
    have hfn_zero : LinearMap.range (f ^ n) = ⊥ := by
      by_contra hne
      have hstrict : ∀ k < n, LinearMap.range (f ^ (k + 1)) < LinearMap.range (f ^ k) := by
        intro k hk
        refine lt_of_le_of_ne (hrange_anti k) fun heq => ?_
        have hkn : LinearMap.range (f ^ n) ≤ LinearMap.range (f ^ k) := by
          have hle : ∀ r : ℕ, LinearMap.range (f ^ (k + r)) ≤ LinearMap.range (f ^ k) := fun r => by
            induction r with
            | zero => exact le_rfl
            | succ r ihr => exact (hrange_anti (k + r)).trans ihr
          have h := hle (n - k); rwa [Nat.add_sub_cancel' (le_of_lt hk)] at h
        have hkm : LinearMap.range (f ^ (k + ℓ)) = ⊥ := by
          rw [pow_add, hfm, mul_zero, LinearMap.range_zero]
        have hbot : LinearMap.range (f ^ k) = ⊥ := (hstab k heq ℓ).symm.trans hkm
        rw [hbot] at hkn; exact hne (le_bot_iff.mp hkn)
      have hrank : ∀ k ≤ n, Module.finrank (ZMod ℓ) (LinearMap.range (f ^ k)) + k ≤ n := by
        intro k
        induction k with
        | zero =>
          intro _; rw [add_zero]
          have := Submodule.finrank_le (LinearMap.range (f ^ 0))
          rwa [Module.finrank_fin_fun] at this
        | succ k ih =>
          intro hk
          have hlt := Submodule.finrank_lt_finrank_of_lt (hstrict k (by omega))
          have hprev := ih (by omega); omega
      have h0 : Module.finrank (ZMod ℓ) (LinearMap.range (f ^ n)) = 0 := by
        have := hrank n le_rfl; omega
      have : Subsingleton (LinearMap.range (f ^ n)) := Module.finrank_zero_iff.mp h0
      apply hne; rw [Submodule.eq_bot_iff]; intro v hv
      exact congrArg Subtype.val (Subsingleton.elim (⟨v, hv⟩ : LinearMap.range (f ^ n)) 0)
    have hfn : f ^ n = 0 := LinearMap.range_eq_bot.mp hfn_zero
    rw [hf_pow n] at hfn
    exact Matrix.toLin'.injective (by rw [hfn, map_zero])
  have hlog_nil : (truncLog u.val) ^ n = 0 := truncLog_pow_eq_zero u.val hUsub_n
  have hbase : truncExp (truncLog u.val) = u.val := truncExp_truncLog_eq hn (by omega) u.val hUsub_n
  have hind : ∀ m : ℕ, truncExp ((m : ZMod ℓ) • truncLog u.val) = (u ^ m).val := by
    intro m
    induction m with
    | zero =>
      simp only [Nat.cast_zero, zero_smul, pow_zero]
      exact truncExp_zero_mat hn
    | succ m ih =>
      rw [Nat.cast_add, Nat.cast_one, truncExp_add_smul (by omega) _ hlog_nil, ih, one_smul, hbase,
        pow_succ]
      rfl
  have hcast : (t.val : ZMod ℓ) = t := ZMod.natCast_zmod_val t
  conv_lhs => rw [← hcast]
  exact hind t.val

/-- **Section 6.2 commutator polynomial map and Jacobian nonvanishing + Schwartz-Zippel count**:
Given `1 ≤ n`, `1 ≤ d`, prime `ℓ > 2n`, and `d` pairs `(h_j, u_j)` in `GL_n(F_ℓ)` with `u_j^ℓ = 1`
whose commutator derivatives `h_j * truncLog(u_j) * h_j⁻¹ - truncLog(u_j)` are linearly independent,
there exist a polynomial matrix `Φ`, `d` coordinates `coord`, and a nonzero Jacobian determinant
polynomial `J_poly` such that:
1. `Φ` evaluates at every `t : Fin d → ZMod ℓ` to the exact commutator product
   `∏_j (h_j * u_j^{t_j} * h_j⁻¹ * (u_j^{t_j})⁻¹)`;
2. every coordinate `Φ a b` has total degree at most `D₀ = 2 * d * (n - 1)`;
3. `J_poly` is the exact Jacobian determinant of `(Φ (coord i).1 (coord i).2)_i`, satisfies
   `eval 0 J_poly ≠ 0`, and has total degree at most `d * (D₀ - 1)`;
4. at least `ℓ ^ d - d * (D₀ - 1) * ℓ ^ (d - 1)` points `t : Fin d → ZMod ℓ` satisfy
   `eval t J_poly ≠ 0`. -/
theorem commutator_map_jacobian_nonzero
    {n d ℓ : ℕ} [Fact ℓ.Prime] (hn : 1 ≤ n) (hd : 1 ≤ d) (hℓ : 2 * n < ℓ)
    (h u : Fin d → Matrix.GeneralLinearGroup (Fin n) (ZMod ℓ))
    (hu : ∀ j : Fin d, (u j) ^ ℓ = 1)
    (hli : LinearIndependent (ZMod ℓ)
      (fun j : Fin d => (h j).val * truncLog (u j).val * (h j).inv - truncLog (u j).val)) :
    ∃ (Φ : Matrix (Fin n) (Fin n) (MvPolynomial (Fin d) (ZMod ℓ)))
      (coord : Fin d → Fin n × Fin n)
      (J_poly : MvPolynomial (Fin d) (ZMod ℓ)),
      (∀ t : Fin d → ZMod ℓ,
        Φ.map (MvPolynomial.eval t) =
          (List.ofFn (fun j : Fin d =>
            (h j) * (u j) ^ (t j).val * (h j)⁻¹ * ((u j) ^ (t j).val)⁻¹)).prod.val) ∧
      (∀ a b : Fin n, (Φ a b).totalDegree ≤ 2 * d * (n - 1)) ∧
      J_poly = Matrix.det (fun i j : Fin d => MvPolynomial.pderiv j (Φ (coord i).1 (coord i).2)) ∧
      MvPolynomial.eval 0 J_poly ≠ 0 ∧
      J_poly.totalDegree ≤ d * (2 * d * (n - 1) - 1) ∧
      ℓ ^ d - (d * (2 * d * (n - 1) - 1)) * ℓ ^ (d - 1) ≤
        Nat.card { t : Fin d → ZMod ℓ // MvPolynomial.eval t J_poly ≠ 0 } := by
  classical
  have hn2 : 2 ≤ n := by
    by_contra hlt
    have hn1 : n = 1 := by omega
    subst hn1
    let j0 : Fin d := ⟨0, by omega⟩
    have hzero : (h j0).val * truncLog (u j0).val * (h j0).inv - truncLog (u j0).val = 0 := by
      have hlog0 : truncLog (u j0).val = 0 := by simp [truncLog]
      simp [hlog0]
    exact hli.ne_zero j0 hzero
  let X : Fin d → Matrix (Fin n) (Fin n) (ZMod ℓ) := fun j => truncLog (u j).val
  let Cmat : Matrix (Fin n) (Fin n) (ZMod ℓ) → Matrix (Fin n) (Fin n) (MvPolynomial (Fin d) (ZMod ℓ)) :=
    fun M => M.map MvPolynomial.C
  let polyTruncExp : Fin d → Matrix (Fin n) (Fin n) (ZMod ℓ) →
      Matrix (Fin n) (Fin n) (MvPolynomial (Fin d) (ZMod ℓ)) := fun j Y =>
    ∑ k ∈ Finset.range n,
      (MvPolynomial.C ((k.factorial : ZMod ℓ)⁻¹) * (MvPolynomial.X j : MvPolynomial (Fin d) (ZMod ℓ)) ^ k) •
        Cmat (Y ^ k)
  let commFactor : Fin d → Matrix (Fin n) (Fin n) (MvPolynomial (Fin d) (ZMod ℓ)) := fun j =>
    Cmat (h j).val * polyTruncExp j (X j) * Cmat (h j).inv * polyTruncExp j (-(X j))
  let Φ : Matrix (Fin n) (Fin n) (MvPolynomial (Fin d) (ZMod ℓ)) := (List.ofFn commFactor).prod
  -- Property 1: evaluation at `t : Fin d → ZMod ℓ`
  have hpolyExp_eval : ∀ (t : Fin d → ZMod ℓ) (j : Fin d) (Y : Matrix (Fin n) (Fin n) (ZMod ℓ)),
      (polyTruncExp j Y).map (MvPolynomial.eval t) = truncExp (t j • Y) := by
    intro t j Y
    ext a b
    dsimp [polyTruncExp, Cmat, truncExp]
    simp only [Matrix.map_apply, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, map_sum,
      map_mul, map_pow, MvPolynomial.eval_X, MvPolynomial.eval_C]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [smul_pow, Matrix.smul_apply, smul_eq_mul]
    ring
  have hΦ_eval : ∀ t : Fin d → ZMod ℓ,
      Φ.map (MvPolynomial.eval t) =
        (List.ofFn (fun j : Fin d =>
          (h j) * (u j) ^ (t j).val * (h j)⁻¹ * ((u j) ^ (t j).val)⁻¹)).prod.val := by
    intro t
    have hlist_map : ∀ L : List (Matrix (Fin n) (Fin n) (MvPolynomial (Fin d) (ZMod ℓ))),
        L.prod.map (MvPolynomial.eval t) = (L.map (Matrix.map · (MvPolynomial.eval t))).prod := by
      intro L
      induction L with
      | nil =>
        ext a b; by_cases hab : a = b <;> simp [hab]
      | cons M Ms ih =>
        rw [List.prod_cons, List.map_cons, List.prod_cons, Matrix.map_mul, ih]
    have hgl_list : ∀ L : List (Matrix.GeneralLinearGroup (Fin n) (ZMod ℓ)),
        L.prod.val = (L.map Units.val).prod := by
      intro L
      induction L with
      | nil => rfl
      | cons g gs ih => rw [List.prod_cons, List.map_cons, List.prod_cons, Units.val_mul, ih]
    rw [hlist_map, hgl_list, List.map_ofFn, List.map_ofFn]
    congr 1
    apply List.ofFn_inj.mpr
    funext j
    show (commFactor j).map (MvPolynomial.eval t) =
      ((h j) * (u j) ^ (t j).val * (h j)⁻¹ * ((u j) ^ (t j).val)⁻¹).val
    dsimp [commFactor]
    have hCeval : ∀ M : Matrix (Fin n) (Fin n) (ZMod ℓ),
        (Cmat M).map (MvPolynomial.eval t) = M := fun M => by
      ext a b; simp [Cmat]
    rw [Matrix.map_mul, Matrix.map_mul, Matrix.map_mul, hCeval, hCeval,
      hpolyExp_eval t j (X j), hpolyExp_eval t j (-(X j))]
    have hpos : truncExp (t j • X j) = ((u j) ^ (t j).val).val :=
      truncExp_smul_truncLog_eq_pow hn hℓ (u j) (hu j) (t j)
    have hneg : truncExp (t j • (-(X j))) = (((u j) ^ (t j).val)⁻¹).val := by
      rw [smul_neg, ← neg_smul]
      have hneg_pow := truncExp_smul_truncLog_eq_pow hn hℓ (u j) (hu j) (-(t j))
      rw [hneg_pow]
      have hmul : (u j) ^ (t j).val * (u j) ^ (-(t j)).val = 1 := by
        rw [← pow_add]
        have hsum_dvd : ℓ ∣ (t j).val + (-(t j)).val := by
          have hz : (((t j).val + (-(t j)).val : ℕ) : ZMod ℓ) = 0 := by
            rw [Nat.cast_add, ZMod.natCast_zmod_val, ZMod.natCast_zmod_val, add_neg_cancel]
          exact (ZMod.natCast_eq_zero_iff _ ℓ).mp hz
        obtain ⟨q, hq⟩ := hsum_dvd
        rw [hq, pow_mul, hu j, one_pow]
      have heq : (u j) ^ (-(t j)).val = ((u j) ^ (t j).val)⁻¹ :=
        eq_inv_of_mul_eq_one_right hmul
      rw [heq]
    rw [hpos, hneg]
    rfl
  -- Property 2: degree bound `≤ 2 * d * (n - 1)`
  have hCmat_deg : ∀ (M : Matrix (Fin n) (Fin n) (ZMod ℓ)) (a b : Fin n),
      (Cmat M a b).totalDegree ≤ 0 := fun M a b => by simp [Cmat]
  have hpolyExp_deg : ∀ (j : Fin d) (Y : Matrix (Fin n) (Fin n) (ZMod ℓ)) (a b : Fin n),
      (polyTruncExp j Y a b).totalDegree ≤ n - 1 := by
    intro j Y a b
    dsimp [polyTruncExp, Cmat]
    rw [Matrix.sum_apply]
    refine le_trans (MvPolynomial.totalDegree_finsetSum _ _) ?_
    rw [Finset.sup_le_iff]
    intro k hk
    rw [Finset.mem_range] at hk
    rw [Matrix.smul_apply, smul_eq_mul, Matrix.map_apply]
    have hdeg1 := MvPolynomial.totalDegree_mul
      (MvPolynomial.C ((k.factorial : ZMod ℓ)⁻¹) * (MvPolynomial.X j : MvPolynomial (Fin d) (ZMod ℓ)) ^ k)
      (MvPolynomial.C ((Y ^ k) a b))
    have hdeg2 := MvPolynomial.totalDegree_mul (MvPolynomial.C ((k.factorial : ZMod ℓ)⁻¹))
      ((MvPolynomial.X j : MvPolynomial (Fin d) (ZMod ℓ)) ^ k)
    have hdeg3 : ((MvPolynomial.X j : MvPolynomial (Fin d) (ZMod ℓ)) ^ k).totalDegree ≤ k :=
      le_trans (MvPolynomial.totalDegree_pow _ _) (by simp)
    simp only [MvPolynomial.totalDegree_C, zero_add, add_zero] at hdeg1 hdeg2
    omega
  have hfactor_deg : ∀ (j : Fin d) (a b : Fin n), (commFactor j a b).totalDegree ≤ 2 * (n - 1) := by
    intro j a b
    have h1 := totalDegree_matrix_mul_le (hCmat_deg (h j).val) (hpolyExp_deg j (X j))
    have h2 := totalDegree_matrix_mul_le h1 (hCmat_deg (h j).inv)
    have h3 := totalDegree_matrix_mul_le h2 (hpolyExp_deg j (-(X j))) a b
    change ((Cmat (h j).val * polyTruncExp j (X j) * Cmat (h j).inv * polyTruncExp j (-(X j))) a b).totalDegree ≤
      2 * (n - 1)
    linarith
  have hΦ_deg : ∀ a b : Fin n, (Φ a b).totalDegree ≤ 2 * d * (n - 1) := by
    have hlist_deg : ∀ L : List (Matrix (Fin n) (Fin n) (MvPolynomial (Fin d) (ZMod ℓ))),
        (∀ M ∈ L, ∀ a b, (M a b).totalDegree ≤ 2 * (n - 1)) →
        ∀ a b, (L.prod a b).totalDegree ≤ L.length * (2 * (n - 1)) := by
      intro L hL
      induction L with
      | nil =>
        intro a b
        by_cases hab : a = b
        · subst hab; simp [Matrix.one_apply_eq]
        · simp [Matrix.one_apply_ne hab]
      | cons M Ms ih =>
        intro a b
        rw [List.prod_cons, List.length_cons]
        have hM := hL M List.mem_cons_self
        have hMs := ih fun N hN => hL N (List.mem_cons_of_mem M hN)
        have hmul := totalDegree_matrix_mul_le hM hMs a b
        have heq : (Ms.length + 1) * (2 * (n - 1)) = 2 * (n - 1) + Ms.length * (2 * (n - 1)) := by ring
        linarith
    intro a b
    have h := hlist_deg (List.ofFn commFactor) (fun M hM => by
      rcases List.mem_ofFn.mp hM with ⟨j, rfl⟩
      exact hfactor_deg j) a b
    rw [List.length_ofFn] at h
    have heq : d * (2 * (n - 1)) = 2 * d * (n - 1) := by ring
    linarith
  -- Property 3: partial derivatives of `Φ` at `0` equal `(h j) * X j * (h j)⁻¹ - X j`
  have hfactor_eval0 : ∀ k : Fin d, (commFactor k).map (MvPolynomial.eval 0) = 1 := by
    intro k
    dsimp [commFactor]
    have hCeval : ∀ M : Matrix (Fin n) (Fin n) (ZMod ℓ),
        (Cmat M).map (MvPolynomial.eval 0) = M := fun M => by ext a b; simp [Cmat]
    rw [Matrix.map_mul, Matrix.map_mul, Matrix.map_mul, hCeval, hCeval,
      hpolyExp_eval 0 k (X k), hpolyExp_eval 0 k (-(X k))]
    simp only [Pi.zero_apply, zero_smul, truncExp_zero_mat hn, Matrix.mul_one]
    exact (h k).val_inv
  have hpolyExp_pderiv0 : ∀ (j k : Fin d) (Y : Matrix (Fin n) (Fin n) (ZMod ℓ)),
      ((polyTruncExp k Y).map (MvPolynomial.pderiv j)).map (MvPolynomial.eval 0) =
        if j = k then Y else 0 := by
    intro j k Y
    ext a b
    dsimp [polyTruncExp, Cmat]
    simp only [Matrix.map_apply, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, map_sum,
      MvPolynomial.pderiv_mul, MvPolynomial.pderiv_C, mul_zero, zero_mul, add_zero, zero_add,
      map_mul, MvPolynomial.eval_C]
    have hterm : ∀ m ∈ Finset.range n,
        (m.factorial : ZMod ℓ)⁻¹ *
          MvPolynomial.eval 0 (MvPolynomial.pderiv j ((MvPolynomial.X k : MvPolynomial (Fin d) (ZMod ℓ)) ^ m)) *
          (Y ^ m) a b =
        if m = 1 then (if j = k then Y a b else 0) else 0 := by
      intro m _
      cases m with
      | zero => simp
      | succ m =>
        cases m with
        | zero =>
          by_cases hjk : j = k
          · subst hjk; simp
          · simp [MvPolynomial.pderiv_X_of_ne (Ne.symm hjk), hjk]
        | succ m =>
          rw [MvPolynomial.pderiv_pow]
          simp [zero_pow (Nat.succ_ne_zero m)]
    rw [Finset.sum_congr rfl hterm, Finset.sum_ite_eq']
    have h1mem : 1 ∈ Finset.range n := Finset.mem_range.mpr (by omega)
    by_cases hjk : j = k <;> simp [h1mem, hjk]
  have hCmat_pderiv : ∀ (j : Fin d) (M : Matrix (Fin n) (Fin n) (ZMod ℓ)),
      (Cmat M).map (MvPolynomial.pderiv j) = 0 := fun j M => by
    ext a b; simp [Cmat]
  have hfactor_pderiv0 : ∀ j k : Fin d,
      ((commFactor k).map (MvPolynomial.pderiv j)).map (MvPolynomial.eval 0) =
        if j = k then (h k).val * X k * (h k).inv - X k else 0 := by
    intro j k
    dsimp [commFactor]
    have hCeval : ∀ M : Matrix (Fin n) (Fin n) (ZMod ℓ),
        (Cmat M).map (MvPolynomial.eval 0) = M := fun M => by ext a b; simp [Cmat]
    have hExp0 : ∀ Y : Matrix (Fin n) (Fin n) (ZMod ℓ),
        (polyTruncExp k Y).map (MvPolynomial.eval 0) = 1 := fun Y => by
      rw [hpolyExp_eval 0 k Y]
      simp [truncExp_zero_mat hn]
    rw [matrix_map_pderiv_mul, matrix_map_pderiv_mul, matrix_map_pderiv_mul,
      hCmat_pderiv, hCmat_pderiv, Matrix.zero_mul, zero_add, Matrix.mul_zero, add_zero]
    rw [Matrix.map_add _ (map_add _), Matrix.map_mul, Matrix.map_mul, Matrix.map_mul,
      Matrix.map_mul, Matrix.map_mul, Matrix.map_mul, hCeval, hCeval, hExp0, hExp0,
      hpolyExp_pderiv0 j k (X k), hpolyExp_pderiv0 j k (-(X k))]
    by_cases hjk : j = k
    · simp only [hjk, ↓reduceIte, Matrix.mul_one]
      have hki : (h k).val * ((h k)⁻¹).val = 1 := (h k).val_inv
      rw [hki, Matrix.one_mul]
      abel
    · simp [hjk]
  have hΦ_pderiv0 : ∀ j : Fin d,
      (Φ.map (MvPolynomial.pderiv j)).map (MvPolynomial.eval 0) =
        (h j).val * X j * (h j).inv - X j := by
    intro j
    dsimp [Φ]
    rw [list_prod_pderiv_eval_zero j (List.ofFn commFactor) (fun M hM => by
      rcases List.mem_ofFn.mp hM with ⟨k, rfl⟩
      exact hfactor_eval0 k)]
    rw [List.map_ofFn, List.sum_ofFn]
    have hcongr : ∑ k : Fin d,
        (((fun M => (M.map (MvPolynomial.pderiv j)).map (MvPolynomial.eval 0)) ∘ commFactor) k) =
        ∑ k : Fin d, if j = k then (h k).val * X k * (h k).inv - X k else 0 :=
      Finset.sum_congr rfl fun k _ => hfactor_pderiv0 j k
    rw [hcongr]
    simp
  -- Property 4: Extract `d` coordinates with nonzero Jacobian determinant at `0` + Schwartz-Zippel
  obtain ⟨coord, hcoord_det⟩ := exists_coords_det_ne_zero _ hli
  let J_mat : Matrix (Fin d) (Fin d) (MvPolynomial (Fin d) (ZMod ℓ)) :=
    Matrix.of fun i j => MvPolynomial.pderiv j (Φ (coord i).1 (coord i).2)
  let J_poly : MvPolynomial (Fin d) (ZMod ℓ) := Matrix.det J_mat
  have hJ_eval0 : MvPolynomial.eval 0 J_poly ≠ 0 := by
    dsimp [J_poly]
    rw [RingHom.map_det (MvPolynomial.eval 0) J_mat]
    have hmat_eq : (MvPolynomial.eval 0).mapMatrix J_mat =
        Matrix.of (fun i j : Fin d => ((h j).val * X j * (h j).inv - X j) (coord i).1 (coord i).2) := by
      ext i j
      exact congrArg (fun M : Matrix (Fin n) (Fin n) (ZMod ℓ) => M (coord i).1 (coord i).2)
        (hΦ_pderiv0 j)
    rw [hmat_eq]
    exact hcoord_det
  have hJ_ne : J_poly ≠ 0 := fun h0 => hJ_eval0 (by rw [h0, map_zero])
  have hJ_deg : J_poly.totalDegree ≤ d * (2 * d * (n - 1) - 1) := by
    refine totalDegree_det_le J_mat (2 * d * (n - 1) - 1) fun i j => ?_
    exact le_trans (totalDegree_pderiv_le j _) (Nat.sub_le_sub_right (hΦ_deg _ _) 1)
  have hsz := schwartz_zippel_zmod hd J_poly hJ_ne hJ_deg
  exact ⟨Φ, coord, J_poly, hΦ_eval, hΦ_deg, rfl, hJ_eval0, hJ_deg, hsz⟩

end

end IntegralMTBrauer
