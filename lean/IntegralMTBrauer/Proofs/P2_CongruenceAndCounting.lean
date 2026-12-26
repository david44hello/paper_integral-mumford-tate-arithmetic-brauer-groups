-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import IntegralMTBrauer.Defs.GroupTheory

import Mathlib.Algebra.MvPolynomial.SchwartzZippel
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.NumberTheory.Padics.RingHoms
import Mathlib.NumberTheory.Padics.PadicIntegers
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Data.Nat.Choose.Dvd
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic

namespace IntegralMTBrauer

section CongruenceAndCountingHelpers

/-! ### Part 1: Matrix power homomorphism, nilpotent bound, and binomial congruences -/

private lemma matrix_pow_map_hom {n : ℕ} {R S : Type*} [CommRing R] [CommRing S]
    (φ : R →+* S) (M : Matrix (Fin n) (Fin n) R) :
    ∀ k : ℕ, (M ^ k).map φ = (M.map φ) ^ k
  | 0 => by
    ext i j
    by_cases hij : i = j <;> simp [hij]
  | k + 1 => by
    rw [pow_succ, pow_succ, Matrix.map_mul, matrix_pow_map_hom φ M k]

/-- A nilpotent `n × n` matrix over a field satisfies `B ^ n = 0`. -/
private lemma nilpotent_matrix_pow_dim_eq_zero
    {n : ℕ} {K : Type*} [Field K]
    (B : Matrix (Fin n) (Fin n) K) (m : ℕ) (hm : B ^ m = 0) :
    B ^ n = 0 := by
  let f : Module.End K (Fin n → K) := Matrix.toLin' B
  have hf_pow : ∀ k : ℕ, f ^ k = Matrix.toLin' (B ^ k) := fun k => by
    induction k with
    | zero =>
      rw [pow_zero, pow_zero, Matrix.toLin'_one]
      rfl
    | succ k ih =>
      rw [pow_succ, pow_succ, ih]
      exact (Matrix.toLin'_mul (B ^ k) B).symm
  have hfm : f ^ m = 0 := by rw [hf_pow m, hm, map_zero]
  have hrange_anti : ∀ k : ℕ, LinearMap.range (f ^ (k + 1)) ≤ LinearMap.range (f ^ k) := by
    intro k y hy
    rcases hy with ⟨x, rfl⟩
    refine ⟨f x, ?_⟩
    rw [pow_succ]
    rfl
  have hstab : ∀ k : ℕ, LinearMap.range (f ^ (k + 1)) = LinearMap.range (f ^ k) →
      ∀ j : ℕ, LinearMap.range (f ^ (k + j)) = LinearMap.range (f ^ k) := by
    intro k hk j
    induction j with
    | zero => simp
    | succ j ih =>
      have h1 : LinearMap.range (f ^ (k + j + 1)) =
          (LinearMap.range (f ^ (k + j))).map f := by
        rw [pow_succ', ← LinearMap.range_comp]
        rfl
      have h2 : LinearMap.range (f ^ (k + 1)) = (LinearMap.range (f ^ k)).map f := by
        rw [pow_succ', ← LinearMap.range_comp]
        rfl
      rw [← Nat.add_assoc, h1, ih, ← h2, hk]
  have hfn_zero : LinearMap.range (f ^ n) = ⊥ := by
    by_contra hne
    have hstrict : ∀ k < n, LinearMap.range (f ^ (k + 1)) < LinearMap.range (f ^ k) := by
      intro k hk
      refine lt_of_le_of_ne (hrange_anti k) ?_
      intro heq
      have hkn : LinearMap.range (f ^ n) ≤ LinearMap.range (f ^ k) := by
        have hle : ∀ t : ℕ, LinearMap.range (f ^ (k + t)) ≤ LinearMap.range (f ^ k) := by
          intro t
          induction t with
          | zero => exact le_rfl
          | succ t iht => exact (hrange_anti (k + t)).trans iht
        have h := hle (n - k)
        rwa [Nat.add_sub_cancel' (le_of_lt hk)] at h
      have hkm : LinearMap.range (f ^ (k + m)) = ⊥ := by
        rw [pow_add, hfm, mul_zero, LinearMap.range_zero]
      have hbot : LinearMap.range (f ^ k) = ⊥ := (hstab k heq m).symm.trans hkm
      rw [hbot] at hkn
      exact hne (le_bot_iff.mp hkn)
    have hrank_drop : ∀ k ≤ n, Module.finrank K (LinearMap.range (f ^ k)) + k ≤ n := by
      intro k
      induction k with
      | zero =>
        intro _
        rw [add_zero]
        have := Submodule.finrank_le (LinearMap.range (f ^ 0))
        rwa [Module.finrank_fin_fun] at this
      | succ k ih =>
        intro hk
        have hlt : Module.finrank K (LinearMap.range (f ^ (k + 1))) <
            Module.finrank K (LinearMap.range (f ^ k)) :=
          Submodule.finrank_lt_finrank_of_lt (hstrict k (by omega))
        have hprev := ih (by omega)
        omega
    have h0 : Module.finrank K (LinearMap.range (f ^ n)) = 0 := by
      have := hrank_drop n le_rfl
      omega
    have : Subsingleton (LinearMap.range (f ^ n)) := Module.finrank_zero_iff.mp h0
    apply hne
    rw [Submodule.eq_bot_iff]
    intro v hv
    exact congrArg Subtype.val (Subsingleton.elim (⟨v, hv⟩ : LinearMap.range (f ^ n)) 0)
  have hfn : f ^ n = 0 := LinearMap.range_eq_bot.mp hfn_zero
  rw [hf_pow n] at hfn
  exact Matrix.toLin'.injective (by rw [hfn, map_zero])

/-- Congruence for `(ℓ - 1).choose j ≡ (-1)^j (mod ℓ)` for `j < ℓ` and prime `ℓ`. -/
private lemma choose_pred_zmod {ℓ : ℕ} [Fact ℓ.Prime] :
    ∀ j : ℕ, j < ℓ → (((ℓ - 1).choose j : ℕ) : ZMod ℓ) = (-1 : ZMod ℓ) ^ j := by
  have hℓ : Nat.Prime ℓ := Fact.out
  intro j
  induction j with
  | zero =>
    intro _
    simp
  | succ j ih =>
    intro hj
    have hpascal : (ℓ - 1).choose j + (ℓ - 1).choose (j + 1) = ℓ.choose (j + 1) := by
      have h1 : (ℓ - 1) + 1 = ℓ := Nat.sub_add_cancel hℓ.pos
      have h2 := Nat.choose_succ_succ (ℓ - 1) j
      simpa [Nat.succ_eq_add_one, h1] using h2.symm
    have hdvd : ℓ ∣ ℓ.choose (j + 1) := Nat.Prime.dvd_choose_self hℓ (Nat.succ_ne_zero j) hj
    have hzero : ((ℓ.choose (j + 1) : ℕ) : ZMod ℓ) = 0 := (ZMod.natCast_eq_zero_iff _ ℓ).mpr hdvd
    have hsum : (((ℓ - 1).choose j : ℕ) : ZMod ℓ) + (((ℓ - 1).choose (j + 1) : ℕ) : ZMod ℓ) = 0 := by
      rw [← Nat.cast_add, hpascal, hzero]
    rw [ih (by omega)] at hsum
    have hneg : (((ℓ - 1).choose (j + 1) : ℕ) : ZMod ℓ) = -((-1 : ZMod ℓ) ^ j) :=
      eq_neg_of_add_eq_zero_right hsum
    rw [hneg, pow_succ]
    ring

/-- Congruence for `(ℓ.choose k / ℓ : ZMod ℓ) = (-1)^(k-1) * k⁻¹` for `1 ≤ k < ℓ` and prime `ℓ`. -/
private lemma choose_div_prime_zmod {ℓ k : ℕ} [Fact ℓ.Prime] (hk1 : 1 ≤ k) (hkℓ : k < ℓ) :
    (((ℓ.choose k / ℓ : ℕ) : ZMod ℓ)) = ((-1 : ZMod ℓ) ^ (k - 1)) * ((k : ZMod ℓ))⁻¹ := by
  have hℓ : Nat.Prime ℓ := Fact.out
  have hdvd : ℓ ∣ ℓ.choose k := Nat.Prime.dvd_choose_self hℓ (by omega) hkℓ
  have hmul_eq : k * (ℓ.choose k / ℓ) = (ℓ - 1).choose (k - 1) := by
    have h1 : ℓ * ((ℓ - 1).choose (k - 1)) = k * ℓ.choose k := by
      have hpred : (ℓ - 1) + 1 = ℓ := Nat.sub_add_cancel hℓ.pos
      have hkpred : (k - 1) + 1 = k := Nat.sub_add_cancel hk1
      have h2 := Nat.add_one_mul_choose_eq (ℓ - 1) (k - 1)
      rw [hpred, hkpred] at h2
      simpa [mul_comm] using h2
    have h2 : ℓ * (k * (ℓ.choose k / ℓ)) = ℓ * ((ℓ - 1).choose (k - 1)) := by
      calc ℓ * (k * (ℓ.choose k / ℓ))
          = k * (ℓ * (ℓ.choose k / ℓ)) := by ring
        _ = k * ℓ.choose k := by rw [Nat.mul_div_cancel' hdvd]
        _ = ℓ * ((ℓ - 1).choose (k - 1)) := h1.symm
    exact Nat.eq_of_mul_eq_mul_left hℓ.pos h2
  have hcast : (k : ZMod ℓ) * ((ℓ.choose k / ℓ : ℕ) : ZMod ℓ) = (-1 : ZMod ℓ) ^ (k - 1) := by
    rw [← Nat.cast_mul, hmul_eq]
    exact choose_pred_zmod (k - 1) (by omega)
  have hk_ne : (k : ZMod ℓ) ≠ 0 := by
    intro h0
    have hkdvd : ℓ ∣ k := (ZMod.natCast_eq_zero_iff k ℓ).mp h0
    have hle : ℓ ≤ k := Nat.le_of_dvd (by omega) hkdvd
    omega
  calc ((ℓ.choose k / ℓ : ℕ) : ZMod ℓ)
      = ((k : ZMod ℓ))⁻¹ * ((k : ZMod ℓ) * ((ℓ.choose k / ℓ : ℕ) : ZMod ℓ)) := by
          rw [← mul_assoc, inv_mul_cancel₀ hk_ne, one_mul]
    _ = ((k : ZMod ℓ))⁻¹ * ((-1 : ZMod ℓ) ^ (k - 1)) := by rw [hcast]
    _ = ((-1 : ZMod ℓ) ^ (k - 1)) * ((k : ZMod ℓ))⁻¹ := mul_comm _ _

/-- Matrix binomial expansion `(1 + M) ^ m = ∑ k ∈ range (m + 1), (m.choose k : R) • M ^ k`. -/
private lemma one_add_matrix_pow {n : ℕ} {R : Type*} [CommRing R]
    (M : Matrix (Fin n) (Fin n) R) (m : ℕ) :
    (1 + M) ^ m = ∑ k ∈ Finset.range (m + 1), (m.choose k : R) • (M ^ k) := by
  have hcomm : Commute M (1 : Matrix (Fin n) (Fin n) R) := Commute.one_right M
  rw [add_comm, hcomm.add_pow]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [one_pow, mul_one]
  ext i j
  rw [Matrix.mul_apply, Matrix.smul_apply, smul_eq_mul]
  rw [Finset.sum_eq_single j]
  · simp [Matrix.natCast_apply, mul_comm]
  · intro l _ hlj
    simp [Matrix.natCast_apply, hlj]
  · intro h; exact (h (Finset.mem_univ j)).elim

end CongruenceAndCountingHelpers

@[expose] public section

/-- **Schwartz-Zippel polynomial nonvanishing bound over `ZMod ℓ`** (§6.2):
For `1 ≤ d`, prime `ℓ`, nonzero `f : MvPolynomial (Fin d) (ZMod ℓ)` of total degree `≤ D`,
at least `ℓ ^ d - D * ℓ ^ (d - 1)` points of `(ZMod ℓ)^d` satisfy `eval x f ≠ 0`. -/
theorem schwartz_zippel_zmod
    {d ℓ D : ℕ} [Fact ℓ.Prime] (hd : 1 ≤ d)
    (f : MvPolynomial (Fin d) (ZMod ℓ)) (hf : f ≠ 0) (hdeg : f.totalDegree ≤ D) :
    ℓ ^ d - D * ℓ ^ (d - 1) ≤ Nat.card { x : Fin d → ZMod ℓ // MvPolynomial.eval x f ≠ 0 } := by
  classical
  have hℓ : Nat.Prime ℓ := Fact.out
  have hsz := MvPolynomial.schwartz_zippel_totalDegree (R := ZMod ℓ) hf (Finset.univ : Finset (ZMod ℓ))
  have hpi : Fintype.piFinset (fun _ : Fin d => (Finset.univ : Finset (ZMod ℓ))) = Finset.univ := by
    ext x; simp
  rw [hpi, Finset.card_univ, ZMod.card] at hsz
  have hℓpos : (0 : ℚ≥0) < (ℓ : ℚ≥0) := by exact_mod_cast hℓ.pos
  have hℓpow_pos : (0 : ℚ≥0) < (ℓ : ℚ≥0) ^ d := pow_pos hℓpos d
  have hmul := (div_le_iff₀ hℓpow_pos).mp hsz
  have hzero_q : ((Finset.univ.filter (fun x : Fin d → ZMod ℓ => MvPolynomial.eval x f = 0)).card : ℚ≥0) ≤
      (f.totalDegree * ℓ ^ (d - 1) : ℕ) := by
    calc ((Finset.univ.filter (fun x : Fin d → ZMod ℓ => MvPolynomial.eval x f = 0)).card : ℚ≥0)
        ≤ (f.totalDegree : ℚ≥0) / (ℓ : ℚ≥0) * (ℓ : ℚ≥0) ^ d := hmul
      _ = (f.totalDegree : ℚ≥0) * ((ℓ : ℚ≥0) ^ d / (ℓ : ℚ≥0)) := by ring
      _ = (f.totalDegree : ℚ≥0) * (ℓ : ℚ≥0) ^ (d - 1) := by
          congr 1
          have hpow : (ℓ : ℚ≥0) ^ d = (ℓ : ℚ≥0) ^ (d - 1) * (ℓ : ℚ≥0) := by
            rw [← pow_succ, Nat.sub_add_cancel hd]
          rw [hpow, mul_div_cancel_right₀ _ (ne_of_gt hℓpos)]
      _ = (f.totalDegree * ℓ ^ (d - 1) : ℕ) := by push_cast; rfl
  have hzero : (Finset.univ.filter (fun x : Fin d → ZMod ℓ => MvPolynomial.eval x f = 0)).card ≤
      f.totalDegree * ℓ ^ (d - 1) := by exact_mod_cast hzero_q
  have hzeroD : (Finset.univ.filter (fun x : Fin d → ZMod ℓ => MvPolynomial.eval x f = 0)).card ≤
      D * ℓ ^ (d - 1) := le_trans hzero (Nat.mul_le_mul_right _ hdeg)
  have htot : (Finset.univ.filter (fun x : Fin d → ZMod ℓ => MvPolynomial.eval x f = 0)).card +
      (Finset.univ.filter (fun x : Fin d → ZMod ℓ => MvPolynomial.eval x f ≠ 0)).card = ℓ ^ d := by
    have hsum := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (Fin d → ZMod ℓ)))
      (p := fun x => MvPolynomial.eval x f = 0)
    rw [Finset.card_univ, Fintype.card_pi, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
      ZMod.card] at hsum
    exact hsum
  rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
  omega

/-- **Congruence-kernel powering identity** (§6.3):
For odd prime `ℓ`, `r ≥ 1`, and `Z : Mat_n(ℤ_ℓ)`,
`(1 + ℓ^r Z)^ℓ ≡ 1 + ℓ^{r+1} Z (mod ℓ^{r+2})`. -/
theorem padic_power_congruence
    {n ℓ r : ℕ} [Fact ℓ.Prime] (hℓ : 2 < ℓ) (hr : 1 ≤ r)
    (Z : Matrix (Fin n) (Fin n) ℤ_[ℓ]) :
    ∃ W : Matrix (Fin n) (Fin n) ℤ_[ℓ],
      (1 + ((ℓ : ℤ_[ℓ]) ^ r) • Z) ^ ℓ =
        1 + ((ℓ : ℤ_[ℓ]) ^ (r + 1)) • Z + ((ℓ : ℤ_[ℓ]) ^ (r + 2)) • W := by
  have hℓPrime : Nat.Prime ℓ := Fact.out
  rw [one_add_matrix_pow]
  have hsplit : ∑ k ∈ Finset.range (ℓ + 1),
      (ℓ.choose k : ℤ_[ℓ]) • (((ℓ : ℤ_[ℓ]) ^ r) • Z) ^ k =
      1 + ((ℓ : ℤ_[ℓ]) ^ (r + 1)) • Z +
      ∑ k ∈ Finset.Ico 2 (ℓ + 1),
        (ℓ.choose k : ℤ_[ℓ]) • (((ℓ : ℤ_[ℓ]) ^ r) • Z) ^ k := by
    have h01 : Finset.range (ℓ + 1) = insert 0 (insert 1 (Finset.Ico 2 (ℓ + 1))) := by
      ext k
      simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Ico]
      omega
    rw [h01, Finset.sum_insert (by simp), Finset.sum_insert (by simp)]
    simp only [Nat.choose_zero_right, Nat.cast_one, pow_zero, one_smul,
      Nat.choose_one_right, pow_one, smul_smul, add_assoc]
    rw [show (ℓ : ℤ_[ℓ]) * (ℓ : ℤ_[ℓ]) ^ r = (ℓ : ℤ_[ℓ]) ^ (r + 1) from (pow_succ' _ _).symm]
  rw [hsplit]
  have hterm : ∀ k ∈ Finset.Ico 2 (ℓ + 1),
      ∃ T : Matrix (Fin n) (Fin n) ℤ_[ℓ],
        (ℓ.choose k : ℤ_[ℓ]) • (((ℓ : ℤ_[ℓ]) ^ r) • Z) ^ k =
          ((ℓ : ℤ_[ℓ]) ^ (r + 2)) • T := by
    intro k hk
    rw [Finset.mem_Ico] at hk
    have hsmul_pow : (((ℓ : ℤ_[ℓ]) ^ r) • Z) ^ k = ((ℓ : ℤ_[ℓ]) ^ (r * k)) • (Z ^ k) := by
      rw [smul_pow, ← pow_mul]
    rw [hsmul_pow, smul_smul]
    by_cases hkℓ : k < ℓ
    · have hdvd : ℓ ∣ ℓ.choose k := Nat.Prime.dvd_choose_self hℓPrime (by omega) hkℓ
      obtain ⟨q, hq⟩ := hdvd
      have hexp : r + 2 ≤ 1 + r * k := by
        have h2r : 2 * r ≤ r * k := by
          rw [mul_comm 2 r]
          exact Nat.mul_le_mul_left r hk.1
        omega
      refine ⟨((q : ℤ_[ℓ]) * (ℓ : ℤ_[ℓ]) ^ (1 + r * k - (r + 2))) • (Z ^ k), ?_⟩
      rw [smul_smul, hq, Nat.cast_mul]
      congr 1
      calc (ℓ : ℤ_[ℓ]) * (q : ℤ_[ℓ]) * (ℓ : ℤ_[ℓ]) ^ (r * k)
          = (q : ℤ_[ℓ]) * ((ℓ : ℤ_[ℓ]) ^ (1 + r * k)) := by rw [pow_add, pow_one]; ring
        _ = (q : ℤ_[ℓ]) * ((ℓ : ℤ_[ℓ]) ^ (r + 2) * (ℓ : ℤ_[ℓ]) ^ (1 + r * k - (r + 2))) := by
            rw [← pow_add, Nat.add_sub_cancel' hexp]
        _ = (ℓ : ℤ_[ℓ]) ^ (r + 2) * ((q : ℤ_[ℓ]) * (ℓ : ℤ_[ℓ]) ^ (1 + r * k - (r + 2))) := by ring
    · have hk_eq : k = ℓ := by omega
      rw [hk_eq]
      have hexp : r + 2 ≤ r * ℓ := by
        have h3r : r * 3 ≤ r * ℓ := Nat.mul_le_mul_left r (by omega)
        omega
      refine ⟨((ℓ : ℤ_[ℓ]) ^ (r * ℓ - (r + 2))) • (Z ^ ℓ), ?_⟩
      rw [Nat.choose_self, Nat.cast_one, one_mul, smul_smul, ← pow_add, Nat.add_sub_cancel' hexp]
  choose T hT using hterm
  refine ⟨∑ k ∈ Finset.Ico 2 (ℓ + 1), if hk : k ∈ Finset.Ico 2 (ℓ + 1) then T k hk else 0, ?_⟩
  congr 1
  rw [Finset.smul_sum]
  refine Finset.sum_congr rfl fun k hk => ?_
  split_ifs
  exact hT k hk

/-- **Unipotent `ℓ`-th power logarithm congruence** (§6.3):
For prime `ℓ > 2n` and `g ∈ GL_n(ℤ_ℓ)` whose reduction modulo `ℓ` satisfies `u^ℓ = 1`,
there exist `Zhat, W ∈ Mat_n(ℤ_ℓ)` with `Zhat mod ℓ = truncLog u` and
`g^ℓ = 1 + ℓ Zhat + ℓ^2 W`. -/
theorem padic_unipotent_pow_log
    {n ℓ : ℕ} [Fact ℓ.Prime] (hℓ : 2 * n < ℓ)
    (g : Matrix.GeneralLinearGroup (Fin n) ℤ_[ℓ])
    (hu : (padicReductionHom g) ^ ℓ = 1) :
    ∃ (Zhat W : Matrix (Fin n) (Fin n) ℤ_[ℓ]),
      Zhat.map PadicInt.toZMod = truncLog (padicReductionHom g).val ∧
      g.val ^ ℓ = 1 + (ℓ : ℤ_[ℓ]) • Zhat + ((ℓ : ℤ_[ℓ]) ^ 2) • W := by
  have hℓPrime : Nat.Prime ℓ := Fact.out
  let A : Matrix (Fin n) (Fin n) ℤ_[ℓ] := g.val - 1
  let U : Matrix (Fin n) (Fin n) (ZMod ℓ) := (padicReductionHom g).val
  have hU_val : U = g.val.map PadicInt.toZMod := rfl
  have hA_map : A.map PadicInt.toZMod = U - 1 := by
    ext i j
    simp only [A, U, hU_val, Matrix.map_apply, Matrix.sub_apply, map_sub]
    congr 1
    by_cases hij : i = j
    · subst hij; simp [Matrix.one_apply_eq]
    · simp [Matrix.one_apply_ne hij]
  -- Step 1: `(U - 1) ^ ℓ = 0`, hence `(U - 1) ^ n = 0`
  have hU_pow : U ^ ℓ = 1 := by
    have h1 := congrArg Units.val hu
    simpa [U] using h1
  have hUsub_pow_ℓ : (U - 1) ^ ℓ = 0 := by
    have hdecomp : U = 1 + (U - 1) := by abel
    have h1 : (1 + (U - 1)) ^ ℓ = 1 := by rw [← hdecomp]; exact hU_pow
    have hmid : ∑ k ∈ Finset.range (ℓ - 1),
        (ℓ.choose (k + 1) : ZMod ℓ) • ((U - 1) ^ (k + 1)) = 0 := by
      refine Finset.sum_eq_zero fun k hk => ?_
      rw [Finset.mem_range] at hk
      have hdvd : ℓ ∣ ℓ.choose (k + 1) :=
        Nat.Prime.dvd_choose_self hℓPrime (Nat.succ_ne_zero k) (by omega)
      have hz : (ℓ.choose (k + 1) : ZMod ℓ) = 0 := (ZMod.natCast_eq_zero_iff _ ℓ).mpr hdvd
      rw [hz, zero_smul]
    have hrange : ℓ = (ℓ - 1) + 1 := (Nat.sub_add_cancel hℓPrime.pos).symm
    have hfull : (1 + (U - 1)) ^ ℓ = 1 + (U - 1) ^ ℓ := by
      rw [one_add_matrix_pow, Finset.sum_range_succ]
      have htop : (ℓ.choose ℓ : ZMod ℓ) • ((U - 1) ^ ℓ) = (U - 1) ^ ℓ := by simp
      rw [htop]
      have hbot : ∑ k ∈ Finset.range ℓ, (ℓ.choose k : ZMod ℓ) • ((U - 1) ^ k) = 1 := by
        have hsplit : Finset.range ℓ = insert 0 (Finset.image Nat.succ (Finset.range (ℓ - 1))) := by
          ext k
          simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_image]
          constructor
          · intro hk
            cases k with
            | zero => exact Or.inl rfl
            | succ k => exact Or.inr ⟨k, by omega, rfl⟩
          · rintro (rfl | ⟨k, hk, rfl⟩) <;> omega
        rw [hsplit, Finset.sum_insert (by simp), Finset.sum_image (fun _ _ _ _ h => Nat.succ.inj h)]
        simp only [Nat.choose_zero_right, Nat.cast_one, pow_zero, one_smul]
        rw [hmid, add_zero]
      rw [hbot]
    rw [hfull] at h1
    exact add_left_cancel (h1.trans (add_zero 1).symm)
  have hUsub_pow_n : (U - 1) ^ n = 0 := nilpotent_matrix_pow_dim_eq_zero (U - 1) ℓ hUsub_pow_ℓ
  -- Step 2: `A ^ n = (ℓ : ℤ_[ℓ]) • B` for some `B : Mat_n(ℤ_ℓ)`
  have hAn_dvd : ∀ i j : Fin n, (ℓ : ℤ_[ℓ]) ∣ (A ^ n) i j := by
    intro i j
    have h0 : PadicInt.toZMod ((A ^ n) i j) = 0 := by
      have hmap : (A ^ n).map PadicInt.toZMod = (U - 1) ^ n := by
        rw [matrix_pow_map_hom, hA_map]
      exact congrArg (fun M : Matrix (Fin n) (Fin n) (ZMod ℓ) => M i j) (hmap.trans hUsub_pow_n)
    have hker : (A ^ n) i j ∈ RingHom.ker (PadicInt.toZMod : ℤ_[ℓ] →+* ZMod ℓ) := h0
    rw [PadicInt.ker_toZMod, PadicInt.maximalIdeal_eq_span_p, Ideal.mem_span_singleton] at hker
    exact hker
  choose Bentry hBentry using hAn_dvd
  let B : Matrix (Fin n) (Fin n) ℤ_[ℓ] := Matrix.of Bentry
  have hAn_eq : A ^ n = (ℓ : ℤ_[ℓ]) • B :=
    Matrix.ext fun i j => hBentry i j
  -- Step 3: Define `Zhat = ∑ k ∈ Ico 1 n, (ℓ.choose k / ℓ : ℤ_[ℓ]) • A^k`
  let Zhat : Matrix (Fin n) (Fin n) ℤ_[ℓ] :=
    ∑ k ∈ Finset.Ico 1 n, (((ℓ.choose k / ℓ : ℕ) : ℤ_[ℓ])) • (A ^ k)
  have hZhat_map : Zhat.map PadicInt.toZMod = truncLog U := by
    dsimp [Zhat, truncLog]
    ext i j
    simp only [Matrix.map_apply, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, map_sum,
      map_mul, map_natCast]
    refine Finset.sum_congr rfl fun k hk => ?_
    rw [Finset.mem_Ico] at hk
    have hcoeff := choose_div_prime_zmod hk.1 (by omega : k < ℓ)
    have hpow : PadicInt.toZMod ((A ^ k) i j) = ((U - 1) ^ k) i j := by
      have hmap : (A ^ k).map PadicInt.toZMod = (U - 1) ^ k := by
        rw [matrix_pow_map_hom, hA_map]
      exact congrArg (fun M : Matrix (Fin n) (Fin n) (ZMod ℓ) => M i j) hmap
    rw [hcoeff, hpow]
  -- Step 4: Expand `g.val ^ ℓ = (1 + A) ^ ℓ` and factor `ℓ^2` out of `k ≥ n`
  have hg_eq : g.val = 1 + A := by dsimp [A]; abel
  have hpow_expand : g.val ^ ℓ = 1 + (ℓ : ℤ_[ℓ]) • Zhat +
      ∑ k ∈ Finset.Ico (max 1 n) (ℓ + 1), (ℓ.choose k : ℤ_[ℓ]) • (A ^ k) := by
    rw [hg_eq, one_add_matrix_pow]
    have hrange_split : Finset.range (ℓ + 1) =
        insert 0 (Finset.Ico 1 n ∪ Finset.Ico (max 1 n) (ℓ + 1)) := by
      ext k
      simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_union, Finset.mem_Ico]
      omega
    have hdisj : Disjoint (Finset.Ico 1 n) (Finset.Ico (max 1 n) (ℓ + 1)) := by
      rw [Finset.disjoint_left]
      intro k hk1 hk2
      rw [Finset.mem_Ico] at hk1 hk2
      omega
    have hnot0 : (0 : ℕ) ∉ Finset.Ico 1 n ∪ Finset.Ico (max 1 n) (ℓ + 1) := by
      simp
    rw [hrange_split, Finset.sum_insert hnot0, Finset.sum_union hdisj]
    simp only [Nat.choose_zero_right, Nat.cast_one, pow_zero, one_smul]
    rw [← add_assoc]
    congr 2
    dsimp [Zhat]
    rw [Finset.smul_sum]
    refine Finset.sum_congr rfl fun k hk => ?_
    rw [Finset.mem_Ico] at hk
    have hdvd : ℓ ∣ ℓ.choose k := Nat.Prime.dvd_choose_self hℓPrime (by omega) (by omega)
    rw [smul_smul, ← Nat.cast_mul, Nat.mul_div_cancel' hdvd]
  have htail : ∀ k ∈ Finset.Ico (max 1 n) (ℓ + 1),
      ∃ T : Matrix (Fin n) (Fin n) ℤ_[ℓ],
        (ℓ.choose k : ℤ_[ℓ]) • (A ^ k) = ((ℓ : ℤ_[ℓ]) ^ 2) • T := by
    intro k hk
    rw [Finset.mem_Ico] at hk
    have hkn : n ≤ k := le_trans (le_max_right 1 n) hk.1
    by_cases hkℓ : k < ℓ
    · have hdvd : ℓ ∣ ℓ.choose k := Nat.Prime.dvd_choose_self hℓPrime (by omega) hkℓ
      obtain ⟨q, hq⟩ := hdvd
      refine ⟨(q : ℤ_[ℓ]) • (B * A ^ (k - n)), ?_⟩
      have hAk : A ^ k = (ℓ : ℤ_[ℓ]) • (B * A ^ (k - n)) := by
        calc A ^ k = A ^ (n + (k - n)) := by rw [Nat.add_sub_cancel' hkn]
          _ = A ^ n * A ^ (k - n) := pow_add A n (k - n)
          _ = ((ℓ : ℤ_[ℓ]) • B) * A ^ (k - n) := by rw [hAn_eq]
          _ = (ℓ : ℤ_[ℓ]) • (B * A ^ (k - n)) := Matrix.smul_mul _ _ _
      rw [hAk, hq, Nat.cast_mul, smul_smul, smul_smul]
      congr 1
      ring
    · have hk_eq : k = ℓ := by omega
      rw [hk_eq]
      have h2n : 2 * n ≤ ℓ := by omega
      refine ⟨B * B * A ^ (ℓ - 2 * n), ?_⟩
      rw [Nat.choose_self, Nat.cast_one, one_smul]
      calc A ^ ℓ = A ^ (n + n + (ℓ - 2 * n)) := by congr 1; omega
        _ = A ^ n * A ^ n * A ^ (ℓ - 2 * n) := by rw [pow_add, pow_add]
        _ = ((ℓ : ℤ_[ℓ]) • B) * ((ℓ : ℤ_[ℓ]) • B) * A ^ (ℓ - 2 * n) := by rw [hAn_eq]
        _ = ((ℓ : ℤ_[ℓ]) ^ 2) • (B * B * A ^ (ℓ - 2 * n)) := by
            rw [Matrix.smul_mul, Matrix.mul_smul, Matrix.smul_mul, Matrix.smul_mul, smul_smul, sq]
  choose T hT using htail
  refine ⟨Zhat, ∑ k ∈ Finset.Ico (max 1 n) (ℓ + 1),
      if hk : k ∈ Finset.Ico (max 1 n) (ℓ + 1) then T k hk else 0, hZhat_map, ?_⟩
  rw [hpow_expand]
  congr 1
  rw [Finset.smul_sum]
  refine Finset.sum_congr rfl fun k hk => ?_
  split_ifs
  exact hT k hk

end

end IntegralMTBrauer
