-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import IntegralMTBrauer.Defs.GroupTheory
public import IntegralMTBrauer.Defs.IntegralMTAndBrauer
public import IntegralMTBrauer.Proofs.P2_CommutatorJacobian
public import IntegralMTBrauer.Proofs.P2_UnitriangularPGroup
public import IntegralMTBrauer.C97.C97_ResidualLieTransfer
public import Mathlib.Algebra.DualNumber
public import Mathlib.LinearAlgebra.Dual.Defs

import Mathlib.Algebra.MvPolynomial.Degrees
import Mathlib.GroupTheory.Perm.Cycle.Type
import Mathlib.GroupTheory.OrderOfElement
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Data.Nat.Choose.Dvd
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic

namespace IntegralMTBrauer

@[expose] public section

/-! ### Section 6.2 Unipotent Logarithm-Span Equality `U = LieS` (`v1` lines 2368–2422)

Proves:
1. **Unipotent triviality on `LieS / U`:** For `1 ≤ n`, prime `ℓ > 2n`, a Lie ideal `U ≤ LieS`,
   and any `u ∈ GL_n(ZMod ℓ)` with `u ^ ℓ = 1` and `truncLog u.val ∈ U`, we have
   `u.val * Z * u.inv - Z ∈ U` for all `Z ∈ LieS` (via `truncExp X * Z * truncExp (-X) =
   ∑_{k < 2n} (k!)⁻¹ (ad X)^k Z`).
2. **Prime-to-`ℓ` action on `LieS / U`:** Combining (1) with `p_subgroup_exponent_nilpotency`
   and Cauchy's theorem shows the image of `H` in `GL(LieS ⧸ U)` has order coprime to `ℓ`.
3. **`2J`-degree double `DualNumber` tangent differentiation → `U = LieS`:** Constructs
   `adPowFormPoly J φ A` (`totalDegree ≤ 2 * J`), proves `(1 + ε X)^J = 1 + ε (J • X)` in
   `DualNumber`, lifts twice via `HasResidualEquationsAt M_complex H D` (`2 * J ≤ D`), applies
   `htangent` + the Jacobi identity (`J² φ([[X, Y], Z]) = 0`) + `¬ (ℓ ∣ J)` + perfectness
   `[LieS, LieS] = LieS` twice to conclude `U = LieS`. -/

/-! #### Part 1: Adjoint Exponential Formula and Unipotent Triviality on `LieS / U` -/

section UnipotentTriviality

private lemma pow_n_eq_zero_of_pow_prime_eq_one {n ℓ : ℕ} [Fact ℓ.Prime]
    (hℓ : 2 * n < ℓ) (u : Matrix.GeneralLinearGroup (Fin n) (ZMod ℓ)) (hu : u ^ ℓ = 1) :
    (u.val - 1) ^ n = 0 := by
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
      apply le_antisymm
      · exact (hrange_anti (k + j)).trans (le_of_eq ih)
      · rw [← hk]
        intro y hy
        rcases hy with ⟨x, rfl⟩
        have hx : (f ^ k) x ∈ LinearMap.range (f ^ (k + j)) := ih.symm ▸ ⟨x, rfl⟩
        rcases hx with ⟨z, hz⟩
        refine ⟨z, ?_⟩
        change (f ^ (k + j + 1)) z = (f ^ (k + 1)) x
        rw [pow_succ', pow_succ']
        exact congrArg f hz
  have hexists_eq : ∃ k ≤ n, LinearMap.range (f ^ (k + 1)) = LinearMap.range (f ^ k) := by
    by_contra hno
    push Not at hno
    have hstrict : ∀ k ≤ n,
        Module.finrank (ZMod ℓ) (LinearMap.range (f ^ (k + 1))) <
        Module.finrank (ZMod ℓ) (LinearMap.range (f ^ k)) := by
      intro k hk
      exact Submodule.finrank_lt_finrank_of_lt (lt_of_le_of_ne (hrange_anti k) (hno k hk))
    have hdesc : ∀ k ≤ n + 1,
        Module.finrank (ZMod ℓ) (LinearMap.range (f ^ k)) + k ≤ n := by
      intro k
      induction k with
      | zero =>
        intro _
        rw [pow_zero, add_zero]
        have htop : Module.finrank (ZMod ℓ) (LinearMap.range (1 : Module.End (ZMod ℓ) (Fin n → ZMod ℓ))) ≤
            Module.finrank (ZMod ℓ) (Fin n → ZMod ℓ) := Submodule.finrank_le _
        simpa [Module.finrank_fin_fun] using htop
      | succ k ih =>
        intro hk
        have h1 := hstrict k (by omega)
        have h2 := ih (by omega)
        omega
    have := hdesc (n + 1) le_rfl
    omega
  obtain ⟨k, hk_le, hk_eq⟩ := hexists_eq
  have hbot : LinearMap.range (f ^ k) = ⊥ := by
    have hk_le_ℓ : k ≤ ℓ := by omega
    have h1 := hstab k hk_eq (ℓ - k)
    rw [Nat.add_sub_cancel' hk_le_ℓ, hfm, LinearMap.range_zero] at h1
    exact h1.symm
  have hn_bot : LinearMap.range (f ^ n) = ⊥ := by
    have h1 := hstab k hk_eq (n - k)
    rw [Nat.add_sub_cancel' hk_le, hbot] at h1
    exact h1
  have hfn : f ^ n = 0 := LinearMap.range_eq_bot.mp hn_bot
  rw [hf_pow n] at hfn
  exact Matrix.toLin'.injective (by simpa using hfn)

private lemma truncLog_pow_n_eq_zero {n ℓ : ℕ} [Fact ℓ.Prime]
    (hℓ : 2 * n < ℓ) (u : Matrix.GeneralLinearGroup (Fin n) (ZMod ℓ)) (hu : u ^ ℓ = 1) :
    (truncLog u.val) ^ n = 0 := by
  have hN : (u.val - 1) ^ n = 0 := pow_n_eq_zero_of_pow_prime_eq_one hℓ u hu
  let N := u.val - 1
  let B : Matrix (Fin n) (Fin n) (ZMod ℓ) :=
    (Finset.Ico 1 n).sum fun k =>
      (((-1 : ZMod ℓ) ^ (k - 1)) * ((k : ZMod ℓ))⁻¹) • (N ^ (k - 1))
  have hfact : truncLog u.val = N * B := by
    unfold truncLog
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun k hk => ?_
    have hk1 : 1 ≤ k := (Finset.mem_Ico.mp hk).1
    rw [Matrix.mul_smul, ← pow_succ', Nat.sub_add_cancel hk1]
  have hcomm : Commute N B := by
    show N * B = B * N
    rw [Finset.mul_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [Matrix.mul_smul, Matrix.smul_mul, ← pow_succ', ← pow_succ]
  rw [hfact, hcomm.mul_pow, hN, zero_mul]

/-- Adjoint linear endomorphism `ad_X(A) = X * A - A * X` on `Mat_n(R)`. -/
def adEnd {n : ℕ} {R : Type*} [CommRing R] (X : Matrix (Fin n) (Fin n) R) :
    Module.End R (Matrix (Fin n) (Fin n) R) where
  toFun A := X * A - A * X
  map_add' A B := by noncomm_ring
  map_smul' c A := by simp [smul_sub]

private def leftMulEnd {n : ℕ} {R : Type*} [CommRing R] (X : Matrix (Fin n) (Fin n) R) :
    Module.End R (Matrix (Fin n) (Fin n) R) where
  toFun A := X * A
  map_add' A B := mul_add X A B
  map_smul' c A := by simp

private def rightMulEnd {n : ℕ} {R : Type*} [CommRing R] (X : Matrix (Fin n) (Fin n) R) :
    Module.End R (Matrix (Fin n) (Fin n) R) where
  toFun A := A * X
  map_add' A B := add_mul A B X
  map_smul' c A := by simp

private lemma leftMulEnd_pow {n : ℕ} {R : Type*} [CommRing R]
    (X A : Matrix (Fin n) (Fin n) R) (a : ℕ) :
    ((leftMulEnd X) ^ a) A = X ^ a * A := by
  induction a with
  | zero => simp
  | succ a ih =>
    rw [pow_succ', Module.End.mul_apply, ih, pow_succ', mul_assoc]
    rfl

private lemma rightMulEnd_pow {n : ℕ} {R : Type*} [CommRing R]
    (X A : Matrix (Fin n) (Fin n) R) (b : ℕ) :
    ((rightMulEnd X) ^ b) A = A * X ^ b := by
  induction b with
  | zero => simp
  | succ b ih =>
    rw [pow_succ', Module.End.mul_apply, ih, pow_succ]
    exact mul_assoc A (X ^ b) X

private lemma adEnd_pow_apply {n : ℕ} {R : Type*} [CommRing R]
    (X Z : Matrix (Fin n) (Fin n) R) (k : ℕ) :
    ((adEnd X) ^ k) Z =
      Finset.sum (Finset.range (k + 1)) fun a =>
        (k.choose a : R) • ((-1 : R) ^ (k - a) • (X ^ a * Z * X ^ (k - a))) := by
  have hsplit : adEnd X = leftMulEnd X + (-rightMulEnd X) := by
    ext A i j
    simp [adEnd, leftMulEnd, rightMulEnd, sub_eq_add_neg]
  have hcomm : Commute (leftMulEnd X) (-rightMulEnd X) := by
    show leftMulEnd X * (-rightMulEnd X) = (-rightMulEnd X) * leftMulEnd X
    ext A i j
    simp [leftMulEnd, rightMulEnd, mul_assoc]
  rw [hsplit, hcomm.add_pow]
  simp only [LinearMap.sum_apply]
  refine Finset.sum_congr rfl fun a _ => ?_
  have hneg : ((-rightMulEnd X) ^ (k - a)) Z = (-1 : R) ^ (k - a) • (Z * X ^ (k - a)) := by
    have h1 : (-rightMulEnd X) = (-1 : R) • rightMulEnd X := by ext A i j; simp
    rw [h1, smul_pow, LinearMap.smul_apply, rightMulEnd_pow]
  have hL : ((leftMulEnd X) ^ a) ((-1 : R) ^ (k - a) • (Z * X ^ (k - a))) =
      (-1 : R) ^ (k - a) • (X ^ a * Z * X ^ (k - a)) := by
    rw [map_smul, leftMulEnd_pow, mul_assoc]
  have hnat : ∀ (m : ℕ) (M : Matrix (Fin n) (Fin n) R),
      ((m : Module.End R (Matrix (Fin n) (Fin n) R)) M) = (m : R) • M := by
    intro m M
    induction m with
    | zero => simp
    | succ m ih =>
      simp only [Nat.cast_succ, LinearMap.add_apply, Module.End.one_apply, ih, add_smul, one_smul]
  rw [Module.End.mul_apply, Module.End.mul_apply, hnat, map_smul, map_smul, hneg, hL]

/-- **Adjoint exponential identity:** For any `X : Mat_n(ZMod ℓ)` with `X ^ n = 0` and prime
`ℓ > 2 * n`, conjugation by `truncExp X` and `truncExp (-X)` equals the truncated adjoint
exponential `∑_{k < 2n} (k!)⁻¹ • (ad X)^k Z`. -/
theorem truncExp_conj_eq_sum_adEnd {n ℓ : ℕ} [Fact ℓ.Prime]
    (hℓ : 2 * n < ℓ) {X : Matrix (Fin n) (Fin n) (ZMod ℓ)} (hXn : X ^ n = 0)
    (Z : Matrix (Fin n) (Fin n) (ZMod ℓ)) :
    truncExp X * Z * truncExp (-X) =
      Finset.sum (Finset.range (2 * n)) fun k =>
        ((k.factorial : ZMod ℓ)⁻¹) • ((adEnd X) ^ k) Z := by
  have hℓPrime : Nat.Prime ℓ := Fact.out
  have hfact_ne : ∀ m < 2 * n, (m.factorial : ZMod ℓ) ≠ 0 := by
    intro m hm
    rw [Ne, ZMod.natCast_eq_zero_iff]
    intro hdvd
    have := hℓPrime.dvd_factorial.mp hdvd
    omega
  have hXge : ∀ m : ℕ, n ≤ m → X ^ m = 0 := by
    intro m hm
    rw [← Nat.add_sub_cancel' hm, pow_add, hXn, zero_mul]
  -- Expand LHS as a double sum over `range n × range n`
  have hLHS : truncExp X * Z * truncExp (-X) =
      Finset.sum (Finset.range n ×ˢ Finset.range n) fun p =>
        (((p.1.factorial : ZMod ℓ)⁻¹ * (p.2.factorial : ZMod ℓ)⁻¹ * (-1 : ZMod ℓ) ^ p.2)) •
          (X ^ p.1 * Z * X ^ p.2) := by
    unfold truncExp
    rw [Finset.sum_mul, Finset.sum_mul, Finset.sum_product]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun b _ => ?_
    have hneg : (-X) ^ b = (-1 : ZMod ℓ) ^ b • X ^ b := by
      have : -X = (-1 : ZMod ℓ) • X := by simp
      rw [this, smul_pow]
    rw [hneg, Matrix.smul_mul, Matrix.smul_mul, Matrix.mul_smul, Matrix.mul_smul,
      smul_smul, smul_smul]
  -- Expand RHS as a sum over `S = {(a, b) ∈ range (2n) × range (2n) | a + b < 2n}`
  let f : ℕ × ℕ → Matrix (Fin n) (Fin n) (ZMod ℓ) := fun p =>
    (((p.1.factorial : ZMod ℓ)⁻¹ * (p.2.factorial : ZMod ℓ)⁻¹ * (-1 : ZMod ℓ) ^ p.2)) •
      (X ^ p.1 * Z * X ^ p.2)
  have hRHS_step :
      (Finset.sum (Finset.range (2 * n)) fun k =>
        ((k.factorial : ZMod ℓ)⁻¹) • ((adEnd X) ^ k) Z) =
      Finset.sum (Finset.range (2 * n)) fun k =>
        Finset.sum (Finset.range (k + 1)) fun a => f (a, k - a) := by
    refine Finset.sum_congr rfl fun k hk => ?_
    have hk_lt : k < 2 * n := Finset.mem_range.mp hk
    rw [adEnd_pow_apply, Finset.smul_sum]
    refine Finset.sum_congr rfl fun a ha => ?_
    have ha_le : a ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp ha)
    have hcoef : (k.factorial : ZMod ℓ)⁻¹ * (k.choose a : ZMod ℓ) * (-1 : ZMod ℓ) ^ (k - a) =
        (a.factorial : ZMod ℓ)⁻¹ * ((k - a).factorial : ZMod ℓ)⁻¹ * (-1 : ZMod ℓ) ^ (k - a) := by
      have hchoose : (k.choose a : ZMod ℓ) * (a.factorial : ZMod ℓ) * ((k - a).factorial : ZMod ℓ) =
          (k.factorial : ZMod ℓ) := by
        calc (k.choose a : ZMod ℓ) * (a.factorial : ZMod ℓ) * ((k - a).factorial : ZMod ℓ)
            = ((k.choose a * a.factorial * (k - a).factorial : ℕ) : ZMod ℓ) := by push_cast; rfl
          _ = (k.factorial : ZMod ℓ) := by rw [Nat.choose_mul_factorial_mul_factorial ha_le]
      have hk0 := hfact_ne k hk_lt
      have ha0 := hfact_ne a (by omega)
      have hb0 := hfact_ne (k - a) (by omega)
      have h1 : (k.factorial : ZMod ℓ)⁻¹ * (k.choose a : ZMod ℓ) =
          (a.factorial : ZMod ℓ)⁻¹ * ((k - a).factorial : ZMod ℓ)⁻¹ := by
        apply mul_right_cancel₀ (mul_ne_zero ha0 hb0)
        calc (k.factorial : ZMod ℓ)⁻¹ * (k.choose a : ZMod ℓ) *
              ((a.factorial : ZMod ℓ) * ((k - a).factorial : ZMod ℓ))
            = (k.factorial : ZMod ℓ)⁻¹ *
                ((k.choose a : ZMod ℓ) * (a.factorial : ZMod ℓ) * ((k - a).factorial : ZMod ℓ)) := by ring
          _ = (k.factorial : ZMod ℓ)⁻¹ * (k.factorial : ZMod ℓ) := by rw [hchoose]
          _ = 1 := inv_mul_cancel₀ hk0
          _ = (a.factorial : ZMod ℓ)⁻¹ * ((k - a).factorial : ZMod ℓ)⁻¹ *
                ((a.factorial : ZMod ℓ) * ((k - a).factorial : ZMod ℓ)) := by
              rw [show (a.factorial : ZMod ℓ)⁻¹ * ((k - a).factorial : ZMod ℓ)⁻¹ *
                  ((a.factorial : ZMod ℓ) * ((k - a).factorial : ZMod ℓ)) =
                  ((a.factorial : ZMod ℓ)⁻¹ * (a.factorial : ZMod ℓ)) *
                  (((k - a).factorial : ZMod ℓ)⁻¹ * ((k - a).factorial : ZMod ℓ)) by ring,
                inv_mul_cancel₀ ha0, inv_mul_cancel₀ hb0, mul_one]
      rw [h1]
    simp only [f, smul_smul]
    rw [← mul_assoc, hcoef]
  -- Reindex `∑_{k < 2n} ∑_{a ≤ k} f (a, k - a)` = `∑_{(a,b) ∈ S} f (a, b)`
  let S : Finset (ℕ × ℕ) := (Finset.range (2 * n) ×ˢ Finset.range (2 * n)).filter fun p => p.1 + p.2 < 2 * n
  have hRHS_S :
      (Finset.sum (Finset.range (2 * n)) fun k =>
        Finset.sum (Finset.range (k + 1)) fun a => f (a, k - a)) =
      Finset.sum S f := by
    rw [Finset.sum_sigma' (Finset.range (2 * n)) (fun k => Finset.range (k + 1))
      (fun k a => f (a, k - a))]
    refine Finset.sum_bij (fun (q : Σ _ : ℕ, ℕ) _ => (q.2, q.1 - q.2)) ?_ ?_ ?_ ?_
    · intro ⟨k, a⟩ hq
      simp only [Finset.mem_sigma, Finset.mem_range] at hq
      simp only [S, Finset.mem_filter, Finset.mem_product, Finset.mem_range]
      refine ⟨⟨by omega, by omega⟩, by omega⟩
    · intro ⟨k₁, a₁⟩ hq₁ ⟨k₂, a₂⟩ hq₂ heq
      simp only [Finset.mem_sigma, Finset.mem_range] at hq₁ hq₂
      simp only [Prod.mk.injEq] at heq
      have hk : k₁ = k₂ := by omega
      subst hk
      have ha : a₁ = a₂ := heq.1
      subst ha
      rfl
    · intro ⟨a, b⟩ hab
      simp only [S, Finset.mem_filter, Finset.mem_product, Finset.mem_range] at hab
      refine ⟨⟨a + b, a⟩, ?_, ?_⟩
      · simp only [Finset.mem_sigma, Finset.mem_range]
        exact ⟨hab.2, by omega⟩
      · simp
    · intro ⟨k, a⟩ _
      rfl
  -- Restrict `S` to `range n ×ˢ range n` since `f (a, b) = 0` when `a ≥ n ∨ b ≥ n`
  have hsub : Finset.range n ×ˢ Finset.range n ⊆ S := by
    intro ⟨a, b⟩ hp
    simp only [Finset.mem_product, Finset.mem_range] at hp
    simp only [S, Finset.mem_filter, Finset.mem_product, Finset.mem_range]
    exact ⟨⟨by omega, by omega⟩, by omega⟩
  have hS_eq : Finset.sum S f = Finset.sum (Finset.range n ×ˢ Finset.range n) f := by
    symm
    refine Finset.sum_subset hsub fun ⟨a, b⟩ _ hnot => ?_
    simp only [Finset.mem_product, Finset.mem_range, not_and_or, not_lt] at hnot
    change (((a.factorial : ZMod ℓ)⁻¹ * (b.factorial : ZMod ℓ)⁻¹ * (-1 : ZMod ℓ) ^ b)) •
      (X ^ a * Z * X ^ b) = 0
    rcases hnot with ha | hb
    · rw [hXge a ha, zero_mul, zero_mul, smul_zero]
    · rw [hXge b hb, mul_zero, smul_zero]
  rw [hLHS, hRHS_step, hRHS_S, hS_eq]

/-- **Part 1 (Unipotent triviality on `LieS / U`, `v1` lines 2373–2376):**
For `1 ≤ n`, prime `ℓ > 2n`, a Lie ideal `U ≤ LieS` (`∀ Y ∈ LieS, ∀ X ∈ U, Y * X - X * Y ∈ U`),
and any `u ∈ GL_n(ZMod ℓ)` with `u ^ ℓ = 1` and `truncLog u.val ∈ U`, conjugation by `u` acts
trivially on `LieS / U`: `∀ Z ∈ LieS, u.val * Z * u.inv - Z ∈ U`. -/
theorem unipotent_ad_sub_mem_ideal
    {n ℓ : ℕ} [Fact ℓ.Prime] (hn : 1 ≤ n) (hℓ : 2 * n < ℓ)
    (LieS U : Submodule (ZMod ℓ) (Matrix (Fin n) (Fin n) (ZMod ℓ)))
    (hU_le : U ≤ LieS)
    (hU_ideal : ∀ Y ∈ LieS, ∀ X ∈ U, Y * X - X * Y ∈ U)
    (u : Matrix.GeneralLinearGroup (Fin n) (ZMod ℓ))
    (hu : u ^ ℓ = 1) (hlog : truncLog u.val ∈ U) :
    ∀ Z ∈ LieS, u.val * Z * u.inv - Z ∈ U := by
  have : NeZero ℓ := ⟨(Fact.out : Nat.Prime ℓ).ne_zero⟩
  have h1_lt : 1 < ℓ := by omega
  have hu_val : u.val = truncExp (truncLog u.val) := by
    have h := truncExp_smul_truncLog_eq_pow hn hℓ u hu (1 : ZMod ℓ)
    have h1v : (1 : ZMod ℓ).val = 1 := ZMod.val_one'' (by omega)
    rw [one_smul, h1v, pow_one] at h
    exact h.symm
  have hu_inv : u.inv = truncExp (-truncLog u.val) := by
    have h := truncExp_smul_truncLog_eq_pow hn hℓ u hu (-1 : ZMod ℓ)
    have hmv : (-1 : ZMod ℓ).val = ℓ - 1 := by
      obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : ℓ ≠ 0)
      simp [ZMod.val_neg_one]
    have hup : u ^ (ℓ - 1) = u⁻¹ := by
      apply mul_right_cancel (b := u)
      rw [← pow_succ, Nat.sub_add_cancel (by omega), hu, inv_mul_cancel]
    rw [neg_one_smul, hmv, hup] at h
    exact h.symm
  have hXn : (truncLog u.val) ^ n = 0 := truncLog_pow_n_eq_zero hℓ u hu
  intro Z hZ
  rw [hu_val, hu_inv, truncExp_conj_eq_sum_adEnd hℓ hXn Z]
  have hsplit : Finset.range (2 * n) = insert 0 (Finset.Ico 1 (2 * n)) := by
    ext k
    simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Ico]
    omega
  rw [hsplit, Finset.sum_insert (by simp)]
  have hzero_term : ((Nat.factorial 0 : ZMod ℓ)⁻¹) • ((adEnd (truncLog u.val)) ^ 0) Z = Z := by
    simp
  rw [hzero_term, add_sub_cancel_left]
  refine U.sum_mem fun k hk => ?_
  have hk1 : 1 ≤ k := (Finset.mem_Ico.mp hk).1
  refine U.smul_mem _ ?_
  -- Prove `((adEnd X) ^ k) Z ∈ U` for all `k ≥ 1`
  have had_mem : ∀ m : ℕ, 1 ≤ m → ((adEnd (truncLog u.val)) ^ m) Z ∈ U := by
    intro m
    induction m with
    | zero => intro h0; omega
    | succ m ih =>
      intro _
      cases m with
      | zero =>
        rw [zero_add, pow_one]
        change truncLog u.val * Z - Z * truncLog u.val ∈ U
        have h1 := hU_ideal Z hZ (truncLog u.val) hlog
        have heq : truncLog u.val * Z - Z * truncLog u.val =
            -(Z * truncLog u.val - truncLog u.val * Z) := by abel
        rw [heq]
        exact U.neg_mem h1
      | succ m =>
        have hprev : ((adEnd (truncLog u.val)) ^ (m + 1)) Z ∈ U := ih (by omega)
        rw [pow_succ', Module.End.mul_apply]
        change truncLog u.val * ((adEnd (truncLog u.val)) ^ (m + 1)) Z -
          ((adEnd (truncLog u.val)) ^ (m + 1)) Z * truncLog u.val ∈ U
        have h1 := hU_ideal _ (hU_le hprev) (truncLog u.val) hlog
        have heq : truncLog u.val * ((adEnd (truncLog u.val)) ^ (m + 1)) Z -
            ((adEnd (truncLog u.val)) ^ (m + 1)) Z * truncLog u.val =
            -(((adEnd (truncLog u.val)) ^ (m + 1)) Z * truncLog u.val -
              truncLog u.val * ((adEnd (truncLog u.val)) ^ (m + 1)) Z) := by abel
        rw [heq]
        exact U.neg_mem h1
  exact had_mem k hk1

end UnipotentTriviality

/-! #### Part 2: Prime-to-`ℓ` Order of `Ad(H)` on `LieS / U` -/

section PrimeToLQuotient

/-- Adjoint linear automorphism of `LieS` induced by `h ∈ H`. -/
def adLieSEquiv {n ℓ : ℕ}
    (H : Subgroup (Matrix.GeneralLinearGroup (Fin n) (ZMod ℓ)))
    (LieS : Submodule (ZMod ℓ) (Matrix (Fin n) (Fin n) (ZMod ℓ)))
    (hAd_LieS : ∀ h ∈ H, ∀ X ∈ LieS, h.val * X * h.inv ∈ LieS)
    (h : H) : LieS ≃ₗ[ZMod ℓ] LieS :=
  LinearEquiv.ofLinearMap
    { toFun := fun x => ⟨h.1.val * x.1 * h.1.inv, hAd_LieS h.1 h.2 x.1 x.2⟩
      map_add' := fun x y => by ext i j; simp [mul_add, add_mul]
      map_smul' := fun c x => by ext i j; simp }
    { toFun := fun x => ⟨h.1.inv * x.1 * h.1.val,
        by
          have hinv := hAd_LieS h.1⁻¹ (H.inv_mem h.2) x.1 x.2
          simpa using hinv⟩
      map_add' := fun x y => by ext i j; simp [mul_add, add_mul]
      map_smul' := fun c x => by ext i j; simp }
    (by
      ext x i j
      simp only [LinearMap.comp_apply, LinearMap.id_apply, LinearMap.coe_mk, AddHom.coe_mk]
      have h1 : h.1.val * (h.1.inv * x.1 * h.1.val) * h.1.inv = x.1 := by
        calc h.1.val * (h.1.inv * x.1 * h.1.val) * h.1.inv
            = (h.1.val * h.1.inv) * x.1 * (h.1.val * h.1.inv) := by simp only [mul_assoc]
          _ = 1 * x.1 * 1 := by rw [h.1.val_inv]
          _ = x.1 := by simp
      exact congrFun (congrFun h1 i) j)
    (by
      ext x i j
      simp only [LinearMap.comp_apply, LinearMap.id_apply, LinearMap.coe_mk, AddHom.coe_mk]
      have h1 : h.1.inv * (h.1.val * x.1 * h.1.inv) * h.1.val = x.1 := by
        calc h.1.inv * (h.1.val * x.1 * h.1.inv) * h.1.val
            = (h.1.inv * h.1.val) * x.1 * (h.1.inv * h.1.val) := by simp only [mul_assoc]
          _ = 1 * x.1 * 1 := by rw [h.1.inv_val]
          _ = x.1 := by simp
      exact congrFun (congrFun h1 i) j)

/-- Induced adjoint group homomorphism `H →* GL(LieS ⧸ U')` where `U' = U.comap LieS.subtype`. -/
def adQuotHom {n ℓ : ℕ}
    (H : Subgroup (Matrix.GeneralLinearGroup (Fin n) (ZMod ℓ)))
    (LieS U : Submodule (ZMod ℓ) (Matrix (Fin n) (Fin n) (ZMod ℓ)))
    (hAd_LieS : ∀ h ∈ H, ∀ X ∈ LieS, h.val * X * h.inv ∈ LieS)
    (hAd_U : ∀ h ∈ H, ∀ X ∈ U, h.val * X * h.inv ∈ U) :
    H →* ((LieS ⧸ U.comap LieS.subtype) ≃ₗ[ZMod ℓ] (LieS ⧸ U.comap LieS.subtype)) where
  toFun h :=
    let U' := U.comap LieS.subtype
    let f : LieS →ₗ[ZMod ℓ] LieS := (adLieSEquiv H LieS hAd_LieS h).toLinearMap
    let g : LieS →ₗ[ZMod ℓ] LieS := (adLieSEquiv H LieS hAd_LieS h).symm.toLinearMap
    have hf : U' ≤ U'.comap f := fun x hx => hAd_U h.1 h.2 x.1 hx
    have hg : U' ≤ U'.comap g := fun x hx => by
      show ((adLieSEquiv H LieS hAd_LieS h).symm x).1 ∈ U
      have hinv := hAd_U h.1⁻¹ (H.inv_mem h.2) x.1 hx
      simpa [adLieSEquiv] using hinv
    LinearEquiv.ofLinearMap (Submodule.mapQ U' U' f hf) (Submodule.mapQ U' U' g hg)
      (by
        apply Submodule.linearMap_qext U'
        ext x
        simp only [LinearMap.comp_apply, LinearMap.id_apply, Submodule.mkQ_apply,
          Submodule.mapQ_apply]
        change Submodule.Quotient.mk ((adLieSEquiv H LieS hAd_LieS h)
          ((adLieSEquiv H LieS hAd_LieS h).symm x)) = Submodule.Quotient.mk x
        rw [LinearEquiv.apply_symm_apply])
      (by
        apply Submodule.linearMap_qext U'
        ext x
        simp only [LinearMap.comp_apply, LinearMap.id_apply, Submodule.mkQ_apply,
          Submodule.mapQ_apply]
        change Submodule.Quotient.mk ((adLieSEquiv H LieS hAd_LieS h).symm
          ((adLieSEquiv H LieS hAd_LieS h) x)) = Submodule.Quotient.mk x
        rw [LinearEquiv.symm_apply_apply])
  map_one' := by
    apply LinearEquiv.ext
    intro q
    refine Quotient.inductionOn' q fun z => ?_
    change Submodule.Quotient.mk (adLieSEquiv H LieS hAd_LieS 1 z) = Submodule.Quotient.mk z
    congr 1
    ext i j
    simp [adLieSEquiv]
  map_mul' h₁ h₂ := by
    apply LinearEquiv.ext
    intro q
    refine Quotient.inductionOn' q fun z => ?_
    change Submodule.Quotient.mk (adLieSEquiv H LieS hAd_LieS (h₁ * h₂) z) =
      Submodule.Quotient.mk (adLieSEquiv H LieS hAd_LieS h₁ (adLieSEquiv H LieS hAd_LieS h₂ z))
    congr 1
    ext i j
    have hmul : (h₁.1 * h₂.1).val * z.1 * (h₁.1 * h₂.1).inv =
        h₁.1.val * (h₂.1.val * z.1 * h₂.1.inv) * h₁.1.inv := by
      change (h₁.1.val * h₂.1.val) * z.1 * (h₂.1.inv * h₁.1.inv) = _
      simp only [mul_assoc]
    exact congrFun (congrFun hmul i) j

/-- **Part 2 (Prime-to-`ℓ` order on `LieS / U`):**
For `1 ≤ n`, prime `ℓ > 2n`, a Lie ideal `U ≤ LieS` stabilized by `H` and containing `truncLog u`
for every `u ∈ H` with `u ^ ℓ = 1`, the image of `H` in `GL(LieS ⧸ U')` has order coprime to `ℓ`. -/
theorem adQuot_range_coprime_prime
    {n ℓ : ℕ} [Fact ℓ.Prime] (hn : 1 ≤ n) (hℓ : 2 * n < ℓ)
    (H : Subgroup (Matrix.GeneralLinearGroup (Fin n) (ZMod ℓ)))
    (LieS U : Submodule (ZMod ℓ) (Matrix (Fin n) (Fin n) (ZMod ℓ)))
    (hU_le : U ≤ LieS)
    (hAd_LieS : ∀ h ∈ H, ∀ X ∈ LieS, h.val * X * h.inv ∈ LieS)
    (hAd_U : ∀ h ∈ H, ∀ X ∈ U, h.val * X * h.inv ∈ U)
    (hU_ideal : ∀ Y ∈ LieS, ∀ X ∈ U, Y * X - X * Y ∈ U)
    (hlog_in_U : ∀ u ∈ H, u ^ ℓ = 1 → truncLog u.val ∈ U) :
    Nat.Coprime ℓ (Nat.card (adQuotHom H LieS U hAd_LieS hAd_U).range) := by
  classical
  have hℓPrime : Nat.Prime ℓ := Fact.out
  let φ := adQuotHom H LieS U hAd_LieS hAd_U
  rw [hℓPrime.coprime_iff_not_dvd]
  intro hdvd
  -- `φ.range` is finite as the image of finite `H ≤ GL_n(ZMod ℓ)`
  have : Finite H := Subtype.finite
  have : Finite φ.range := Set.finite_coe_iff.mpr (Set.finite_range φ)
  obtain ⟨y, hy_ord⟩ := exists_prime_orderOf_dvd_card' ℓ hdvd
  obtain ⟨x, hx_eq⟩ := y.2
  -- Extract the `ℓ`-part `x' = x ^ m` where `m` is the prime-to-`ℓ` part of `orderOf x.1`
  let o : ℕ := orderOf x.1
  have ho_pos : 0 < o := orderOf_pos x.1
  let e : ℕ := o.factorization ℓ
  let m : ℕ := o / ℓ ^ e
  have hpow_dvd : ℓ ^ e ∣ o := Nat.ordProj_dvd o ℓ
  have hm_eq : ℓ ^ e * m = o := Nat.mul_div_cancel' hpow_dvd
  have hℓ_ndvd_m : ¬ (ℓ ∣ m) := by
    intro hdm
    have hsucc : ℓ ^ (e + 1) ∣ o := by
      rw [pow_succ, ← hm_eq]
      exact mul_dvd_mul_left (ℓ ^ e) hdm
    have hle : e + 1 ≤ o.factorization ℓ :=
      (hℓPrime.pow_dvd_iff_le_factorization ho_pos.ne').mp hsucc
    omega
  let x' : H := x ^ m
  have hx'_pow : (x'.1) ^ (ℓ ^ e) = 1 := by
    change (x.1 ^ m) ^ (ℓ ^ e) = 1
    rw [← pow_mul, mul_comm, hm_eq]
    exact pow_orderOf_eq_one x.1
  -- The cyclic subgroup `Subgroup.zpowers x'.1` is an `ℓ`-group, so `x'.1 ^ ℓ = 1`
  have hP : IsPGroup ℓ (Subgroup.zpowers x'.1) := by
    rw [IsPGroup.iff_orderOf]
    intro ⟨g, hg⟩
    obtain ⟨k, rfl⟩ := Subgroup.mem_zpowers_iff.mp hg
    have hg_pow : (x'.1 ^ k) ^ (ℓ ^ e) = 1 := by
      rw [← zpow_natCast, ← zpow_mul, mul_comm, zpow_mul, zpow_natCast, hx'_pow, one_zpow]
    have hdvd_pow : orderOf (⟨x'.1 ^ k, hg⟩ : Subgroup.zpowers x'.1) ∣ ℓ ^ e := by
      rw [← Subgroup.orderOf_coe (⟨x'.1 ^ k, hg⟩ : Subgroup.zpowers x'.1)]
      exact orderOf_dvd_of_pow_eq_one hg_pow
    obtain ⟨r, _, hr⟩ := (Nat.dvd_prime_pow hℓPrime).mp hdvd_pow
    exact ⟨r, hr⟩
  have hmax : max 2 n < ℓ := by omega
  have hx'_ℓ : (x'.1) ^ ℓ = 1 := by
    have h1 := (p_subgroup_exponent_nilpotency hn hmax (Subgroup.zpowers x'.1) hP).1
      ⟨x'.1, Subgroup.mem_zpowers x'.1⟩
    exact congrArg Subtype.val h1
  -- By Part 1, `x'` acts trivially on `LieS ⧸ U'`, so `φ x' = 1`
  have htriv : φ x' = 1 := by
    apply LinearEquiv.ext
    intro q
    refine Quotient.inductionOn' q fun z => ?_
    change Submodule.Quotient.mk (adLieSEquiv H LieS hAd_LieS x' z) = Submodule.Quotient.mk z
    rw [Submodule.Quotient.eq]
    show (x'.1.val * z.1 * x'.1.inv - z.1) ∈ U
    exact unipotent_ad_sub_mem_ideal hn hℓ LieS U hU_le hU_ideal x'.1 hx'_ℓ
      (hlog_in_U x'.1 x'.2 hx'_ℓ) z.1 z.2
  -- Contradiction: `φ x' = (φ x) ^ m = y.1 ^ m`, so `y ^ m = 1`, hence `ℓ = orderOf y ∣ m`
  have hym : y ^ m = 1 := by
    apply Subtype.ext
    change y.1 ^ m = 1
    rw [← hx_eq, ← map_pow]
    exact htriv
  have hℓ_dvd_m : ℓ ∣ m := by
    rw [← hy_ord]
    exact orderOf_dvd_of_pow_eq_one hym
  exact hℓ_ndvd_m hℓ_dvd_m

end PrimeToLQuotient

/-! #### Part 3: `2J`-Degree Double `DualNumber` Tangent Differentiation and `U = LieS` -/

section LogSpanEquality

/-- Formal matrix of matrix-entry variables `X (Sum.inl (i, j))`. -/
noncomputable def matVarPoly {n : ℕ} {R : Type*} [CommRing R] :
    Matrix (Fin n) (Fin n) (MvPolynomial (MatInvVar n) R) :=
  fun i j => MvPolynomial.X (Sum.inl (i, j))

/-- Formal matrix of inverse-matrix-entry variables `X (Sum.inr (i, j))`. -/
noncomputable def invVarPoly {n : ℕ} {R : Type*} [CommRing R] :
    Matrix (Fin n) (Fin n) (MvPolynomial (MatInvVar n) R) :=
  fun i j => MvPolynomial.X (Sum.inr (i, j))

private lemma totalDegree_X_le_one' {σ R : Type*} [CommRing R] (v : σ) :
    (MvPolynomial.X v : MvPolynomial σ R).totalDegree ≤ 1 := by
  rw [MvPolynomial.X]
  exact (MvPolynomial.totalDegree_monomial_le (Finsupp.single v 1) (1 : R)).trans (by simp)

private lemma matrix_mul_totalDegree_le {n : ℕ} {σ R : Type*} [CommRing R]
    (A B : Matrix (Fin n) (Fin n) (MvPolynomial σ R)) {d₁ d₂ : ℕ}
    (hA : ∀ i j, (A i j).totalDegree ≤ d₁)
    (hB : ∀ i j, (B i j).totalDegree ≤ d₂) :
    ∀ i j, ((A * B) i j).totalDegree ≤ d₁ + d₂ := by
  intro i j
  rw [Matrix.mul_apply]
  refine (MvPolynomial.totalDegree_finsetSum _ _).trans (Finset.sup_le fun k _ => ?_)
  exact (MvPolynomial.totalDegree_mul _ _).trans (Nat.add_le_add (hA i k) (hB k j))

private lemma matVarPoly_pow_totalDegree_le {n : ℕ} {R : Type*} [CommRing R] (J : ℕ) :
    ∀ i j, ((matVarPoly (n := n) (R := R) ^ J) i j).totalDegree ≤ J := by
  induction J with
  | zero =>
    intro i j
    rw [pow_zero]
    by_cases hij : i = j
    · subst hij; simp
    · simp [hij]
  | succ J ih =>
    intro i j
    rw [pow_succ]
    exact matrix_mul_totalDegree_le _ _ ih (fun a b => totalDegree_X_le_one' _) i j

private lemma invVarPoly_pow_totalDegree_le {n : ℕ} {R : Type*} [CommRing R] (J : ℕ) :
    ∀ i j, ((invVarPoly (n := n) (R := R) ^ J) i j).totalDegree ≤ J := by
  induction J with
  | zero =>
    intro i j
    rw [pow_zero]
    by_cases hij : i = j
    · subst hij; simp
    · simp [hij]
  | succ J ih =>
    intro i j
    rw [pow_succ]
    exact matrix_mul_totalDegree_le _ _ ih (fun a b => totalDegree_X_le_one' _) i j

/-- Explicit degree-`≤ 2J` polynomial in `(g, g⁻¹)` representing `g ↦ φ ((g ^ J) * A * (g ^ J)⁻¹)`. -/
noncomputable def adPowFormPoly {n : ℕ} {R : Type*} [CommRing R] (J : ℕ)
    (φ : Matrix (Fin n) (Fin n) R →ₗ[R] R)
    (A : Matrix (Fin n) (Fin n) R) : MvPolynomial (MatInvVar n) R :=
  let M : Matrix (Fin n) (Fin n) (MvPolynomial (MatInvVar n) R) :=
    (matVarPoly ^ J) * A.map MvPolynomial.C * (invVarPoly ^ J)
  Finset.univ.sum fun i : Fin n =>
    Finset.univ.sum fun j : Fin n =>
      MvPolynomial.C (φ (elemMat i j)) * M i j

/-- `adPowFormPoly J φ A` has total degree at most `2 * J`. -/
theorem adPowFormPoly_totalDegree_le {n : ℕ} {R : Type*} [CommRing R] (J : ℕ)
    (φ : Matrix (Fin n) (Fin n) R →ₗ[R] R)
    (A : Matrix (Fin n) (Fin n) R) :
    (adPowFormPoly J φ A).totalDegree ≤ 2 * J := by
  let M₁ : Matrix (Fin n) (Fin n) (MvPolynomial (MatInvVar n) R) :=
    (matVarPoly ^ J) * A.map MvPolynomial.C
  let M : Matrix (Fin n) (Fin n) (MvPolynomial (MatInvVar n) R) :=
    M₁ * (invVarPoly ^ J)
  have hmid : ∀ i j, (M₁ i j).totalDegree ≤ J := by
    have h1 := matrix_mul_totalDegree_le (d₁ := J) (d₂ := 0)
      (matVarPoly (n := n) (R := R) ^ J) (A.map MvPolynomial.C)
      (matVarPoly_pow_totalDegree_le J) (fun a b => by simp [Matrix.map_apply])
    simpa [M₁] using h1
  have hprod : ∀ i j, (M i j).totalDegree ≤ 2 * J := by
    have h2 := matrix_mul_totalDegree_le M₁ (invVarPoly (n := n) (R := R) ^ J)
      hmid (invVarPoly_pow_totalDegree_le J)
    intro i j
    exact (h2 i j).trans (by omega)
  unfold adPowFormPoly
  refine (MvPolynomial.totalDegree_finsetSum _ _).trans (Finset.sup_le fun i _ => ?_)
  refine (MvPolynomial.totalDegree_finsetSum _ _).trans (Finset.sup_le fun j _ => ?_)
  calc (MvPolynomial.C (φ (elemMat i j)) * M i j).totalDegree
      ≤ (MvPolynomial.C (φ (elemMat i j)) : MvPolynomial (MatInvVar n) R).totalDegree +
          (M i j).totalDegree :=
        MvPolynomial.totalDegree_mul _ _
    _ ≤ 0 + 2 * J := Nat.add_le_add (by rw [MvPolynomial.totalDegree_C]) (hprod i j)
    _ = 2 * J := zero_add _

private lemma matrix_eq_sum_elemMat' {n : ℕ} {R : Type*} [CommRing R]
    (A : Matrix (Fin n) (Fin n) R) :
    A = Finset.univ.sum (fun i : Fin n =>
      Finset.univ.sum (fun j : Fin n => A i j • elemMat i j)) := by
  ext r s
  simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, elemMat]
  rw [Finset.sum_eq_single r]
  · rw [Finset.sum_eq_single s]
    · simp
    · intro j _ hjs; simp [Ne.symm hjs]
    · intro hs; exact absurd (Finset.mem_univ s) hs
  · intro i _ hir
    refine Finset.sum_eq_zero fun j _ => ?_
    simp [Ne.symm hir]
  · intro hr; exact absurd (Finset.mem_univ r) hr

private lemma linearMap_apply_matrix' {n : ℕ} {R : Type*} [CommRing R]
    (φ : Matrix (Fin n) (Fin n) R →ₗ[R] R) (A : Matrix (Fin n) (Fin n) R) :
    φ A = Finset.univ.sum (fun i : Fin n =>
      Finset.univ.sum (fun j : Fin n => φ (elemMat i j) * A i j)) := by
  conv_lhs => rw [matrix_eq_sum_elemMat' A]
  simp only [map_sum, map_smul, smul_eq_mul, mul_comm]

/-- Evaluating `adPowFormPoly J φ A` at `g ∈ GL_n(R)` recovers `φ ((g ^ J).val * A * (g ^ J).inv)`. -/
theorem evalGL_adPowFormPoly {n : ℕ} {R : Type*} [CommRing R] (J : ℕ)
    (φ : Matrix (Fin n) (Fin n) R →ₗ[R] R)
    (A : Matrix (Fin n) (Fin n) R)
    (g : Matrix.GeneralLinearGroup (Fin n) R) :
    evalGL (adPowFormPoly J φ A) g = φ ((g ^ J).val * A * (g ^ J).inv) := by
  let ev : MvPolynomial (MatInvVar n) R →+* R :=
    MvPolynomial.eval (fun v => match v with
      | Sum.inl (i, j) => g.val i j
      | Sum.inr (i, j) => g.inv i j)
  have hmap_mat : RingHom.mapMatrix ev (matVarPoly (n := n) (R := R)) = g.val := by
    ext i j; simp [ev, matVarPoly]
  have hmap_inv : RingHom.mapMatrix ev (invVarPoly (n := n) (R := R)) = g.inv := by
    ext i j; simp [ev, invVarPoly]
  have hmap_A : RingHom.mapMatrix ev (A.map MvPolynomial.C) = A := by
    ext i j; simp [ev]
  let M : Matrix (Fin n) (Fin n) (MvPolynomial (MatInvVar n) R) :=
    (matVarPoly ^ J) * A.map MvPolynomial.C * (invVarPoly ^ J)
  have hprod : RingHom.mapMatrix ev M = (g ^ J).val * A * (g ^ J).inv := by
    show RingHom.mapMatrix ev ((matVarPoly ^ J) * A.map MvPolynomial.C * (invVarPoly ^ J)) = _
    rw [map_mul, map_mul, map_pow, map_pow, hmap_mat, hmap_inv, hmap_A]
    have h1 : (g ^ J).val = g.val ^ J := by simp
    have h2 : (g ^ J).inv = g.inv ^ J := by
      have hinv : (g ^ J)⁻¹ = (g⁻¹) ^ J := (inv_pow g J).symm
      change ((g ^ J)⁻¹ : Matrix.GeneralLinearGroup (Fin n) R).val =
        (g⁻¹ : Matrix.GeneralLinearGroup (Fin n) R).val ^ J
      rw [hinv]
      simp
    rw [h1, h2]
  rw [linearMap_apply_matrix' φ ((g ^ J).val * A * (g ^ J).inv)]
  unfold evalGL evalMatInv adPowFormPoly
  change ev (Finset.univ.sum fun i => Finset.univ.sum fun j =>
    MvPolynomial.C (φ (elemMat i j)) * M i j) = _
  simp only [map_sum, map_mul]
  refine Finset.sum_congr rfl fun i _ => ?_
  refine Finset.sum_congr rfl fun j _ => ?_
  have hc : ev (MvPolynomial.C (φ (elemMat i j))) = φ (elemMat i j) := by simp [ev]
  have he : ev (M i j) = ((g ^ J).val * A * (g ^ J).inv) i j := by
    have := congrFun (congrFun hprod i) j
    simpa [RingHom.mapMatrix_apply] using this
  rw [hc, he]

/-- Over `DualNumber R`, `(1 + ε X) ^ J = 1 + ε (J • X)`. -/
theorem dualTangentMat_pow {n : ℕ} {R : Type*} [CommRing R]
    (X : Matrix (Fin n) (Fin n) R) (J : ℕ) :
    (dualTangentMat X) ^ J = dualTangentMat ((J : R) • X) := by
  induction J with
  | zero =>
    ext i j
    · simp [dualTangentMat]
      by_cases hij : i = j
      · subst hij; simp
      · simp [hij]
    · simp [dualTangentMat]
      by_cases hij : i = j
      · subst hij; simp
      · simp [hij]
  | succ J ih =>
    rw [pow_succ, ih]
    ext i j
    · simp only [Matrix.mul_apply, dualTangentMat, TrivSqZeroExt.fst_sum,
        TrivSqZeroExt.fst_mul, TrivSqZeroExt.fst_add, TrivSqZeroExt.fst_inl,
        TrivSqZeroExt.fst_inr, add_zero]
      have h1 : (Finset.univ.sum fun k : Fin n =>
          (1 : Matrix (Fin n) (Fin n) R) i k * (1 : Matrix (Fin n) (Fin n) R) k j) =
          (((1 : Matrix (Fin n) (Fin n) R) * 1 : Matrix (Fin n) (Fin n) R) i j) := rfl
      rw [h1, mul_one]
    · simp only [Matrix.mul_apply, dualTangentMat, TrivSqZeroExt.snd_sum,
        TrivSqZeroExt.snd_mul, TrivSqZeroExt.snd_add, TrivSqZeroExt.fst_add,
        TrivSqZeroExt.fst_inl, TrivSqZeroExt.fst_inr, TrivSqZeroExt.snd_inl,
        TrivSqZeroExt.snd_inr, add_zero, zero_add, zero_mul, smul_eq_mul,
        MulOpposite.smul_eq_mul_unop, MulOpposite.unop_op, Matrix.smul_apply,
        Nat.cast_succ, add_mul, one_mul]
      rw [Finset.sum_add_distrib]
      have hL : (Finset.univ.sum fun k : Fin n =>
          (1 : Matrix (Fin n) (Fin n) R) i k * X k j) = X i j := by
        rw [Finset.sum_eq_single i]
        · simp
        · intro k _ hki; simp [Ne.symm hki]
        · intro hi; exact absurd (Finset.mem_univ i) hi
      have hR : (Finset.univ.sum fun k : Fin n =>
          ((J : R) * X i k) * (1 : Matrix (Fin n) (Fin n) R) k j) = (J : R) * X i j := by
        rw [Finset.sum_eq_single j]
        · simp
        · intro k _ hkj; simp [hkj]
        · intro hj; exact absurd (Finset.mem_univ j) hj
      rw [hL, hR, add_comm]

/-- Over `DualNumber R`, `(1 - ε X) ^ J = 1 - ε (J • X)`. -/
theorem dualTangentInvMat_pow {n : ℕ} {R : Type*} [CommRing R]
    (X : Matrix (Fin n) (Fin n) R) (J : ℕ) :
    (dualTangentInvMat X) ^ J = dualTangentInvMat ((J : R) • X) := by
  have h := dualTangentMat_pow (-X) J
  have h1 : dualTangentMat (-X) = dualTangentInvMat X := rfl
  have h2 : dualTangentMat ((J : R) • (-X)) = dualTangentInvMat ((J : R) • X) := by
    ext i j <;> simp [dualTangentMat, dualTangentInvMat]
  rw [h1, h2] at h
  exact h

/-- The `ε`-coefficient of `adPowFormPoly J φ A` at `(1 + ε X, 1 - ε X)` is
`(J : R) * φ (X * A - A * X)`. -/
theorem evalDualTangent_adPowFormPoly_snd {n : ℕ} {R : Type*} [CommRing R] (J : ℕ)
    (φ : Matrix (Fin n) (Fin n) R →ₗ[R] R)
    (A X : Matrix (Fin n) (Fin n) R) :
    (evalDualTangent (adPowFormPoly J φ A) X).snd = (J : R) * φ (X * A - A * X) := by
  let ev : MvPolynomial (MatInvVar n) R →+* DualNumber R :=
    (MvPolynomial.eval (fun v => match v with
      | Sum.inl (i, j) => dualTangentMat X i j
      | Sum.inr (i, j) => dualTangentInvMat X i j)).comp
      (MvPolynomial.map (TrivSqZeroExt.inlHom R R))
  have hmap_mat : RingHom.mapMatrix ev (matVarPoly (n := n) (R := R)) = dualTangentMat X := by
    ext i j <;> simp [ev, matVarPoly]
  have hmap_inv : RingHom.mapMatrix ev (invVarPoly (n := n) (R := R)) = dualTangentInvMat X := by
    ext i j <;> simp [ev, invVarPoly]
  have hmap_A : RingHom.mapMatrix ev (A.map MvPolynomial.C) = A.map TrivSqZeroExt.inl := by
    ext i j <;> simp [ev]
  let M : Matrix (Fin n) (Fin n) (MvPolynomial (MatInvVar n) R) :=
    (matVarPoly ^ J) * A.map MvPolynomial.C * (invVarPoly ^ J)
  let Dconj : Matrix (Fin n) (Fin n) (DualNumber R) :=
    dualTangentMat ((J : R) • X) * A.map TrivSqZeroExt.inl * dualTangentInvMat ((J : R) • X)
  have hprod : RingHom.mapMatrix ev M = Dconj := by
    show RingHom.mapMatrix ev ((matVarPoly ^ J) * A.map MvPolynomial.C * (invVarPoly ^ J)) = _
    rw [map_mul, map_mul, map_pow, map_pow, hmap_mat, hmap_inv, hmap_A,
      dualTangentMat_pow, dualTangentInvMat_pow]
  -- Compute the `.snd` entry of `(1 + ε Y) * A * (1 - ε Y)` for `Y = J • X`
  have hconj_snd : ∀ (Y : Matrix (Fin n) (Fin n) R) (i j : Fin n),
      let P : Matrix (Fin n) (Fin n) (DualNumber R) :=
        dualTangentMat Y * A.map TrivSqZeroExt.inl
      ((P * dualTangentInvMat Y) i j).snd = (Y * A - A * Y) i j := by
    intro Y i j P
    have hYA_fst : ∀ k, (P i k).fst = A i k := by
      intro k
      simp only [P, Matrix.mul_apply, Matrix.map_apply, dualTangentMat,
        TrivSqZeroExt.fst_sum, TrivSqZeroExt.fst_mul, TrivSqZeroExt.fst_add,
        TrivSqZeroExt.fst_inl, TrivSqZeroExt.fst_inr, add_zero]
      rw [Finset.sum_eq_single i]
      · simp
      · intro a _ hai; simp [Ne.symm hai]
      · intro hi; exact absurd (Finset.mem_univ i) hi
    have hYA_snd : ∀ k, (P i k).snd = (Y * A) i k := by
      intro k
      simp only [P, Matrix.mul_apply, Matrix.map_apply, dualTangentMat,
        TrivSqZeroExt.snd_sum, TrivSqZeroExt.snd_mul, TrivSqZeroExt.snd_add,
        TrivSqZeroExt.fst_add, TrivSqZeroExt.fst_inl, TrivSqZeroExt.fst_inr,
        TrivSqZeroExt.snd_inl, TrivSqZeroExt.snd_inr, add_zero, zero_add,
        smul_eq_mul, mul_zero, MulOpposite.smul_eq_mul_unop, MulOpposite.unop_op]
    simp only [Matrix.mul_apply, dualTangentInvMat, TrivSqZeroExt.snd_sum,
      TrivSqZeroExt.snd_mul, TrivSqZeroExt.fst_add, TrivSqZeroExt.snd_add,
      TrivSqZeroExt.fst_inl, TrivSqZeroExt.fst_inr, TrivSqZeroExt.snd_inl,
      TrivSqZeroExt.snd_inr, add_zero, zero_add, smul_eq_mul,
      MulOpposite.smul_eq_mul_unop, MulOpposite.unop_op]
    simp_rw [hYA_fst, hYA_snd, Finset.sum_add_distrib]
    have hR : (Finset.univ.sum fun k : Fin n =>
        (Y * A) i k * (1 : Matrix (Fin n) (Fin n) R) k j) = (Y * A) i j := by
      rw [Finset.sum_eq_single j]
      · simp
      · intro k _ hkj; simp [hkj]
      · intro hj; exact absurd (Finset.mem_univ j) hj
    have hL : (Finset.univ.sum fun k : Fin n => A i k * -Y k j) = -(A * Y) i j := by
      simp only [mul_neg, Finset.sum_neg_distrib, Matrix.mul_apply]
    rw [hL, hR, Matrix.sub_apply]
    ring
  have heval_eq : (evalDualTangent (adPowFormPoly J φ A) X).snd =
      Finset.univ.sum fun i : Fin n =>
        Finset.univ.sum fun j : Fin n =>
          φ (elemMat i j) * (((J : R) • X) * A - A * ((J : R) • X)) i j := by
    unfold evalDualTangent evalGL evalMatInv adPowFormPoly dualTangentGL
    change (ev (Finset.univ.sum fun i => Finset.univ.sum fun j =>
      MvPolynomial.C (φ (elemMat i j)) * M i j)).snd = _
    simp only [map_sum, map_mul, TrivSqZeroExt.snd_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    refine Finset.sum_congr rfl fun j _ => ?_
    have hc : ev (MvPolynomial.C (φ (elemMat i j))) = TrivSqZeroExt.inl (φ (elemMat i j)) := by
      simp [ev]
    have he : ev (M i j) = Dconj i j := by
      have := congrFun (congrFun hprod i) j
      simpa [RingHom.mapMatrix_apply] using this
    rw [hc, he, TrivSqZeroExt.snd_mul, TrivSqZeroExt.fst_inl, TrivSqZeroExt.snd_inl,
      smul_eq_mul, smul_zero, add_zero]
    exact congrArg (φ (elemMat i j) * ·) (hconj_snd ((J : R) • X) i j)
  rw [heval_eq, ← linearMap_apply_matrix' φ]
  have hsmul : ((J : R) • X) * A - A * ((J : R) • X) = (J : R) • (X * A - A * X) := by
    rw [Matrix.smul_mul, Matrix.mul_smul, smul_sub]
  rw [hsmul, map_smul, smul_eq_mul]

private lemma exists_functional_separating' {K V : Type*} [Field K] [AddCommGroup V] [Module K V]
    (U : Submodule K V) {v : V} (hv : v ∉ U) :
    ∃ ψ : V →ₗ[K] K, (∀ y ∈ U, ψ y = 0) ∧ ψ v ≠ 0 := by
  let qv : V ⧸ U := U.mkQ v
  have hqv_ne : qv ≠ 0 := by
    intro h0
    exact hv ((Submodule.Quotient.mk_eq_zero U).mp h0)
  let line : K →ₗ[K] (V ⧸ U) := LinearMap.toSpanSingleton K (V ⧸ U) qv
  have hker : LinearMap.ker line = ⊥ := by
    rw [Submodule.eq_bot_iff]
    intro c hc
    rw [LinearMap.mem_ker] at hc
    have hsmul : c • qv = 0 := by simpa [line] using hc
    rcases smul_eq_zero.mp hsmul with rfl | hq0
    · rfl
    · exact absurd hq0 hqv_ne
  obtain ⟨r, hr⟩ := LinearMap.exists_leftInverse_of_injective line hker
  refine ⟨r.comp U.mkQ, ?_, ?_⟩
  · intro y hy
    rw [LinearMap.comp_apply, Submodule.mkQ_apply, (Submodule.Quotient.mk_eq_zero U).mpr hy,
      map_zero]
  · have hr1 : r qv = 1 := by
      have := LinearMap.congr_fun hr 1
      simpa [line] using this
    simp only [LinearMap.comp_apply]
    change r qv ≠ 0
    rw [hr1]
    exact one_ne_zero

/-- **Part 3 (`2J`-degree double `DualNumber` differentiation → `U = LieS`, `v1` lines 2388–2422):**
Given `¬ (ℓ ∣ J)`, `2 * J ≤ D`, `HasResidualEquationsAt M_complex H D`, the model tangent
condition `htangent`, perfectness `[LieS, LieS] = LieS`, and Jordan commutation of `J`-th powers
on `LieS / U` (`hcomm_pow_mod_U`), any subspace `U ≤ LieS` MUST equal `LieS`! -/
theorem log_span_eq_of_residual_eq_and_jordan_comm
    {n ℓ J D : ℕ} [Fact ℓ.Prime] (hJ_ndvd : ¬ (ℓ ∣ J)) (hD : 2 * J ≤ D)
    (M_complex : Set (Matrix.GeneralLinearGroup (Fin n) ℂ))
    (H : Subgroup (Matrix.GeneralLinearGroup (Fin n) (ZMod ℓ)))
    (hres : HasResidualEquationsAt M_complex H D)
    (LieS U : Submodule (ZMod ℓ) (Matrix (Fin n) (Fin n) (ZMod ℓ)))
    (hU_le : U ≤ LieS)
    (htangent : ∀ F ∈ IntegralMatrixRelations M_complex D,
      ∀ Y ∈ LieS, (evalDualTangent (redMatInvPoly ℓ F) Y).snd = 0)
    (hperfect : Submodule.span (ZMod ℓ)
      { Z : Matrix (Fin n) (Fin n) (ZMod ℓ) |
        ∃ Y ∈ LieS, ∃ X ∈ LieS, Z = Y * X - X * Y } = LieS)
    (hcomm_pow_mod_U : ∀ x ∈ H, ∀ y ∈ H, ∀ Z ∈ LieS,
      (x ^ J * y ^ J).val * Z * (x ^ J * y ^ J).inv -
      (y ^ J * x ^ J).val * Z * (y ^ J * x ^ J).inv ∈ U) :
    U = LieS := by
  have hJ_ne : (J : ZMod ℓ) ≠ 0 := by
    rw [Ne, ZMod.natCast_eq_zero_iff]
    exact hJ_ndvd
  -- Any linear functional `φ : Mat_n(ZMod ℓ) →ₗ ZMod ℓ` killing `U` vanishes on all of `LieS`
  have hkill_LieS : ∀ φ : Matrix (Fin n) (Fin n) (ZMod ℓ) →ₗ[ZMod ℓ] ZMod ℓ,
      (∀ W ∈ U, φ W = 0) → ∀ V ∈ LieS, φ V = 0 := by
    intro φ hφ_U
    -- Step A: For fixed `y ∈ H`, `X ∈ LieS`, `Z ∈ LieS`, lift and differentiate in `x`
    have hstepA : ∀ y ∈ H, ∀ X ∈ LieS, ∀ Z ∈ LieS,
        φ (X * ((y ^ J).val * Z * (y ^ J).inv) - ((y ^ J).val * Z * (y ^ J).inv) * X) -
        φ ((y ^ J).val * (X * Z - Z * X) * (y ^ J).inv) = 0 := by
      intro y hy X hX Z hZ
      let φy : Matrix (Fin n) (Fin n) (ZMod ℓ) →ₗ[ZMod ℓ] ZMod ℓ :=
        { toFun := fun A => φ ((y ^ J).val * A * (y ^ J).inv)
          map_add' := fun A B => by
            have : (y ^ J).val * (A + B) * (y ^ J).inv =
                (y ^ J).val * A * (y ^ J).inv + (y ^ J).val * B * (y ^ J).inv := by
              rw [mul_add, add_mul]
            rw [this, map_add]
          map_smul' := fun c A => by
            have : (y ^ J).val * (c • A) * (y ^ J).inv =
                c • ((y ^ J).val * A * (y ^ J).inv) := by
              rw [Matrix.mul_smul, Matrix.smul_mul]
            rw [this, map_smul, RingHom.id_apply] }
      let P₁ : MvPolynomial (MatInvVar n) (ZMod ℓ) :=
        adPowFormPoly J φ ((y ^ J).val * Z * (y ^ J).inv) - adPowFormPoly J φy Z
      have hP₁_deg : P₁.totalDegree ≤ D := by
        calc P₁.totalDegree
            ≤ max (adPowFormPoly J φ ((y ^ J).val * Z * (y ^ J).inv)).totalDegree
                (adPowFormPoly J φy Z).totalDegree := MvPolynomial.totalDegree_sub _ _
          _ ≤ max (2 * J) (2 * J) :=
              max_le_max (adPowFormPoly_totalDegree_le J _ _) (adPowFormPoly_totalDegree_le J _ _)
          _ = 2 * J := max_self _
          _ ≤ D := hD
      have hP₁_res : P₁ ∈ ResidualMatrixRelations H D := by
        refine ⟨hP₁_deg, fun x hx => ?_⟩
        have hsub_ev : evalGL P₁ x =
            evalGL (adPowFormPoly J φ ((y ^ J).val * Z * (y ^ J).inv)) x -
            evalGL (adPowFormPoly J φy Z) x := by
          unfold P₁ evalGL evalMatInv; simp
        rw [hsub_ev, evalGL_adPowFormPoly, evalGL_adPowFormPoly]
        have hmul1 : (x ^ J).val * ((y ^ J).val * Z * (y ^ J).inv) * (x ^ J).inv =
            (x ^ J * y ^ J).val * Z * (x ^ J * y ^ J).inv := by
          change _ = ((x ^ J).val * (y ^ J).val) * Z * ((y ^ J).inv * (x ^ J).inv)
          simp only [mul_assoc]
        have hmul2 : (y ^ J).val * ((x ^ J).val * Z * (x ^ J).inv) * (y ^ J).inv =
            (y ^ J * x ^ J).val * Z * (y ^ J * x ^ J).inv := by
          change _ = ((y ^ J).val * (x ^ J).val) * Z * ((x ^ J).inv * (y ^ J).inv)
          simp only [mul_assoc]
        change φ ((x ^ J).val * ((y ^ J).val * Z * (y ^ J).inv) * (x ^ J).inv) -
          φ ((y ^ J).val * ((x ^ J).val * Z * (x ^ J).inv) * (y ^ J).inv) = 0
        rw [hmul1, hmul2, ← map_sub]
        exact hφ_U _ (hcomm_pow_mod_U x hx y hy Z hZ)
      obtain ⟨F₁, hF₁_mem, hF₁_red⟩ := (hres P₁).mp hP₁_res
      have htan := htangent F₁ hF₁_mem X hX
      rw [hF₁_red] at htan
      have hP₁_snd : (evalDualTangent P₁ X).snd =
          (J : ZMod ℓ) * (φ (X * ((y ^ J).val * Z * (y ^ J).inv) - ((y ^ J).val * Z * (y ^ J).inv) * X) -
            φ ((y ^ J).val * (X * Z - Z * X) * (y ^ J).inv)) := by
        have hsub : evalDualTangent P₁ X =
            evalDualTangent (adPowFormPoly J φ ((y ^ J).val * Z * (y ^ J).inv)) X -
            evalDualTangent (adPowFormPoly J φy Z) X := by
          unfold P₁ evalDualTangent evalGL evalMatInv; simp
        rw [hsub, TrivSqZeroExt.snd_sub, evalDualTangent_adPowFormPoly_snd,
          evalDualTangent_adPowFormPoly_snd]
        change (J : ZMod ℓ) * φ (X * ((y ^ J).val * Z * (y ^ J).inv) - ((y ^ J).val * Z * (y ^ J).inv) * X) -
          (J : ZMod ℓ) * φ ((y ^ J).val * (X * Z - Z * X) * (y ^ J).inv) = _
        ring
      rw [hP₁_snd] at htan
      exact (mul_eq_zero.mp htan).resolve_left hJ_ne
    -- Step B & C: For fixed `X, Y, Z ∈ LieS`, lift and differentiate in `y`, then apply Jacobi
    have hjacobi : ∀ X ∈ LieS, ∀ Y ∈ LieS, ∀ Z ∈ LieS,
        φ ((X * Y - Y * X) * Z - Z * (X * Y - Y * X)) = 0 := by
      intro X hX Y hY Z hZ
      let φX : Matrix (Fin n) (Fin n) (ZMod ℓ) →ₗ[ZMod ℓ] ZMod ℓ :=
        { toFun := fun A => φ (X * A - A * X)
          map_add' := fun A B => by
            have : X * (A + B) - (A + B) * X = (X * A - A * X) + (X * B - B * X) := by noncomm_ring
            rw [this, map_add]
          map_smul' := fun c A => by
            have : X * (c • A) - (c • A) * X = c • (X * A - A * X) := by
              rw [Matrix.mul_smul, Matrix.smul_mul, smul_sub]
            rw [this, map_smul, RingHom.id_apply] }
      let P₂ : MvPolynomial (MatInvVar n) (ZMod ℓ) :=
        adPowFormPoly J φX Z - adPowFormPoly J φ (X * Z - Z * X)
      have hP₂_deg : P₂.totalDegree ≤ D := by
        calc P₂.totalDegree
            ≤ max (adPowFormPoly J φX Z).totalDegree
                (adPowFormPoly J φ (X * Z - Z * X)).totalDegree := MvPolynomial.totalDegree_sub _ _
          _ ≤ max (2 * J) (2 * J) :=
              max_le_max (adPowFormPoly_totalDegree_le J _ _) (adPowFormPoly_totalDegree_le J _ _)
          _ = 2 * J := max_self _
          _ ≤ D := hD
      have hP₂_res : P₂ ∈ ResidualMatrixRelations H D := by
        refine ⟨hP₂_deg, fun y hy => ?_⟩
        have hsub_ev : evalGL P₂ y =
            evalGL (adPowFormPoly J φX Z) y - evalGL (adPowFormPoly J φ (X * Z - Z * X)) y := by
          unfold P₂ evalGL evalMatInv; simp
        rw [hsub_ev, evalGL_adPowFormPoly, evalGL_adPowFormPoly]
        exact hstepA y hy X hX Z hZ
      obtain ⟨F₂, hF₂_mem, hF₂_red⟩ := (hres P₂).mp hP₂_res
      have htan := htangent F₂ hF₂_mem Y hY
      rw [hF₂_red] at htan
      have hP₂_snd : (evalDualTangent P₂ Y).snd =
          (J : ZMod ℓ) * φ ((X * Y - Y * X) * Z - Z * (X * Y - Y * X)) := by
        have hsub : evalDualTangent P₂ Y =
            evalDualTangent (adPowFormPoly J φX Z) Y -
            evalDualTangent (adPowFormPoly J φ (X * Z - Z * X)) Y := by
          unfold P₂ evalDualTangent evalGL evalMatInv; simp
        rw [hsub, TrivSqZeroExt.snd_sub, evalDualTangent_adPowFormPoly_snd,
          evalDualTangent_adPowFormPoly_snd]
        have hjac : (X * (Y * Z - Z * Y) - (Y * Z - Z * Y) * X) -
            (Y * (X * Z - Z * X) - (X * Z - Z * X) * Y) =
            (X * Y - Y * X) * Z - Z * (X * Y - Y * X) := by noncomm_ring
        change (J : ZMod ℓ) * φ (X * (Y * Z - Z * Y) - (Y * Z - Z * Y) * X) -
          (J : ZMod ℓ) * φ (Y * (X * Z - Z * X) - (X * Z - Z * X) * Y) = _
        rw [← mul_sub, ← map_sub, hjac]
      rw [hP₂_snd] at htan
      exact (mul_eq_zero.mp htan).resolve_left hJ_ne
    -- Step D: Apply perfectness `[LieS, LieS] = LieS` TWICE
    have hkill_once : ∀ W ∈ LieS, ∀ Z ∈ LieS, φ (W * Z - Z * W) = 0 := by
      intro W hW Z hZ
      have hW_span : W ∈ Submodule.span (ZMod ℓ)
          { A : Matrix (Fin n) (Fin n) (ZMod ℓ) |
            ∃ Y ∈ LieS, ∃ X ∈ LieS, A = Y * X - X * Y } := hperfect.symm ▸ hW
      refine Submodule.span_induction ?_ ?_ ?_ ?_ hW_span
      · rintro _ ⟨Y, hY, X, hX, rfl⟩
        exact hjacobi Y hY X hX Z hZ
      · simp
      · intro A B _ _ hA hB
        have : (A + B) * Z - Z * (A + B) = (A * Z - Z * A) + (B * Z - Z * B) := by noncomm_ring
        rw [this, map_add, hA, hB, add_zero]
      · intro c A _ hA
        have : (c • A) * Z - Z * (c • A) = c • (A * Z - Z * A) := by
          rw [Matrix.smul_mul, Matrix.mul_smul, smul_sub]
        rw [this, map_smul, hA, smul_zero]
    intro V hV
    have hV_span : V ∈ Submodule.span (ZMod ℓ)
        { A : Matrix (Fin n) (Fin n) (ZMod ℓ) |
          ∃ Y ∈ LieS, ∃ X ∈ LieS, A = Y * X - X * Y } := hperfect.symm ▸ hV
    refine Submodule.span_induction ?_ ?_ ?_ ?_ hV_span
    · rintro _ ⟨Y, hY, X, hX, rfl⟩
      exact hkill_once Y hY X hX
    · exact map_zero φ
    · intro A B _ _ hA hB; rw [map_add, hA, hB, add_zero]
    · intro c A _ hA; rw [map_smul, hA, smul_zero]
  -- Conclude `U = LieS` by dual separation
  refine le_antisymm hU_le fun V hV => ?_
  by_contra hnot
  obtain ⟨φ, hφ_U, hφ_ne⟩ := exists_functional_separating' U hnot
  exact hφ_ne (hkill_LieS φ hφ_U V hV)

/-- **All-in-one Section 6.2 `U = LieS` + `hinv_zero` theorem (`v1` lines 2368–2422):**
Combines `C97_ResidualLieTransfer` (dual-number Lie-ideal stability + invariant-form vanishing),
Part 1 (unipotent triviality on `LieS / U`), Part 2 (prime-to-`ℓ` action on `LieS / U` via
`p_subgroup_exponent_nilpotency`), Jordan's theorem on finite prime-to-`ℓ` linear groups
(`hJordan`), and Part 3 (`2J`-degree double `DualNumber` differentiation + Jacobi + perfectness
twice) to prove BOTH:
1. the actual span `U` of truncated logarithms of elements of `Γ` killed by the `ℓ`-th power map
   equals `LieS` (`U = LieS`), AND
2. every `reducedImage Γ`-invariant linear functional `φ : LieS →ₗ[ZMod ℓ] ZMod ℓ` is zero! -/
theorem unipotent_log_span_eq_LieS_and_inv_form_zero
    {n ℓ J D : ℕ} [Fact ℓ.Prime] (hn : 1 ≤ n) (hℓ : 2 * n < ℓ)
    (hJ_pos : 1 ≤ J) (hJ_ndvd : ¬ (ℓ ∣ J)) (hD : 2 * J ≤ D)
    (M_complex : Set (Matrix.GeneralLinearGroup (Fin n) ℂ))
    (Γ : Subgroup (Matrix.GeneralLinearGroup (Fin n) ℤ_[ℓ]))
    (hres : HasResidualEquationsAt M_complex (reducedImage Γ) D)
    (LieS : Submodule (ZMod ℓ) (Matrix (Fin n) (Fin n) (ZMod ℓ)))
    (hAd_H : ∀ h ∈ reducedImage Γ, ∀ X ∈ LieS, h.val * X * h.inv ∈ LieS)
    (hlog_mem : ∀ g ∈ Γ, (padicReductionHom g) ^ ℓ = 1 →
      truncLog (padicReductionHom g).val ∈ LieS)
    (htangent : ∀ F ∈ IntegralMatrixRelations M_complex D,
      ∀ Y ∈ LieS, (evalDualTangent (redMatInvPoly ℓ F) Y).snd = 0)
    (hperfect : Submodule.span (ZMod ℓ)
      { Z : Matrix (Fin n) (Fin n) (ZMod ℓ) |
        ∃ Y ∈ LieS, ∃ X ∈ LieS, Z = Y * X - X * Y } = LieS)
    (hJordan : ∀ (U : Submodule (ZMod ℓ) (Matrix (Fin n) (Fin n) (ZMod ℓ)))
      (K : Subgroup ((LieS ⧸ U.comap LieS.subtype) ≃ₗ[ZMod ℓ] (LieS ⧸ U.comap LieS.subtype))),
      Nat.Coprime ℓ (Nat.card K) →
      ∀ a ∈ K, ∀ b ∈ K, a ^ J * b ^ J = b ^ J * a ^ J) :
    Submodule.span (ZMod ℓ)
      (Set.range (fun u : { g : Matrix.GeneralLinearGroup (Fin n) ℤ_[ℓ] //
          g ∈ Γ ∧ (padicReductionHom g) ^ ℓ = 1 } =>
        truncLog (padicReductionHom u.1).val)) = LieS ∧
    (∀ φ : LieS →ₗ[ZMod ℓ] ZMod ℓ,
      (∀ h (hh : h ∈ reducedImage Γ) (x : LieS),
        φ ⟨h.val * x.1 * h.inv, hAd_H h hh x.1 x.2⟩ = φ x) →
      φ = 0) := by
  have hD2 : 2 ≤ D := by omega
  let U : Submodule (ZMod ℓ) (Matrix (Fin n) (Fin n) (ZMod ℓ)) :=
    Submodule.span (ZMod ℓ)
      (Set.range (fun u : { g : Matrix.GeneralLinearGroup (Fin n) ℤ_[ℓ] //
          g ∈ Γ ∧ (padicReductionHom g) ^ ℓ = 1 } =>
        truncLog (padicReductionHom u.1).val))
  have hU_le : U ≤ LieS := by
    rw [Submodule.span_le]
    rintro _ ⟨⟨g, hg, hpow⟩, rfl⟩
    exact hlog_mem g hg hpow
  have hAd_U : ∀ h ∈ reducedImage Γ, ∀ X ∈ U, h.val * X * h.inv ∈ U :=
    ad_stable_unipotent_log_span Γ
  have hU_ideal : ∀ Y ∈ LieS, ∀ X ∈ U, Y * X - X * Y ∈ U :=
    unipotent_log_span_lie_ideal_of_residual_eq_deg2 hD2 M_complex Γ hres LieS htangent
  have hlog_in_U : ∀ u ∈ reducedImage Γ, u ^ ℓ = 1 → truncLog u.val ∈ U := by
    intro u hu hpow
    rcases hu with ⟨g, hg, rfl⟩
    exact Submodule.subset_span ⟨⟨g, hg, hpow⟩, rfl⟩
  have hcop := adQuot_range_coprime_prime hn hℓ (reducedImage Γ) LieS U hU_le hAd_H hAd_U
    hU_ideal hlog_in_U
  have hcomm_quot := hJordan U (adQuotHom (reducedImage Γ) LieS U hAd_H hAd_U).range hcop
  have hcomm_pow_mod_U : ∀ x ∈ reducedImage Γ, ∀ y ∈ reducedImage Γ, ∀ Z ∈ LieS,
      (x ^ J * y ^ J).val * Z * (x ^ J * y ^ J).inv -
      (y ^ J * x ^ J).val * Z * (y ^ J * x ^ J).inv ∈ U := by
    intro x hx y hy Z hZ
    let φ := adQuotHom (reducedImage Γ) LieS U hAd_H hAd_U
    have heq := hcomm_quot (φ ⟨x, hx⟩) ⟨⟨x, hx⟩, rfl⟩ (φ ⟨y, hy⟩) ⟨⟨y, hy⟩, rfl⟩
    have hmap : φ (⟨x, hx⟩ ^ J * ⟨y, hy⟩ ^ J) = φ (⟨y, hy⟩ ^ J * ⟨x, hx⟩ ^ J) := by
      simp only [map_mul, map_pow]
      exact heq
    have happ := congrArg (fun e => e (Submodule.Quotient.mk ⟨Z, hZ⟩)) hmap
    change Submodule.Quotient.mk (adLieSEquiv (reducedImage Γ) LieS hAd_H
        (⟨x, hx⟩ ^ J * ⟨y, hy⟩ ^ J) ⟨Z, hZ⟩) =
      Submodule.Quotient.mk (adLieSEquiv (reducedImage Γ) LieS hAd_H
        (⟨y, hy⟩ ^ J * ⟨x, hx⟩ ^ J) ⟨Z, hZ⟩) at happ
    rw [Submodule.Quotient.eq] at happ
    exact happ
  refine ⟨?_, ?_⟩
  · exact log_span_eq_of_residual_eq_and_jordan_comm hJ_ndvd hD M_complex (reducedImage Γ) hres
      LieS U hU_le htangent hperfect hcomm_pow_mod_U
  · intro φ hφ_inv
    exact inv_form_vanishes_of_residual_eq_and_perfect hD2 M_complex (reducedImage Γ) hres
      LieS htangent hAd_H hperfect φ hφ_inv

end LogSpanEquality

end

end IntegralMTBrauer
