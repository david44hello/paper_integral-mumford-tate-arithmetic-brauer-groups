-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import IntegralMTBrauer.Defs.PolySpec
public import IntegralMTBrauer.Defs.C97Interfaces
public import IntegralMTBrauer.C97.C97_Lemma31PolySpecialization
public import IntegralMTBrauer.Proofs.P1_RadiusAndMixed
public import Mathlib.Algebra.Polynomial.Derivative
public import Mathlib.NumberTheory.Padics.PadicNumbers
public import Mathlib.Topology.Connected.Basic

@[expose] public section

namespace IntegralMTBrauer

open Polynomial

/-! ## Analytic Kummer `p`-th Root Section on Closed Shrunken Disks (Section 3.1 / Appendix A.2)

Proves BOTH the pointwise and one-variable Tate-algebra / Gauss-norm analytic Kummer `p`-th root
theorems for closed shrunken disks directly in pure Lean 4 + Mathlib over ANY complete ultrametric
field `K'` of characteristic `0` with `val.v (p : K') = 1` (deriving prime-to-`p` unit valuation
automatically via integral Bézout — no redundant `hvp_unit` hypothesis!):

1. **Bézout Unit Lemma (`val_coprime_eq_zero`):** in char `0` with `val.v (p : K') = 1`, every
   `q : ℕ` coprime to `p` automatically satisfies `val.v (q : K') = 0`.
2. **Algebraic Truncation (`kummerTruncPoly_pow_coeff`):** pure `Polynomial ℚ` differential
   equation proving `∀ j ≤ N, ((kummerTruncPoly p N) ^ p).coeff j = (1 + X).coeff j`.
3. **Coefficient Valuation Lower Bounds:**
   - Wild case (`e = p`, `kummerCoeff_val_ge`, chaining `Proofs.kummer_series_exponent_le`):
     `-((p : ℝ) / ((p : ℝ) - 1)) * j ≤ val.v ((kummerCoeff p j : ℚ) : K')`.
   - Tame case (`p ∤ e`, `tame_kummerCoeff_val_nonneg`, `v1` line 638):
     every binomial coefficient `binom(1 / e, j)` is `p`-integral (`0 ≤ val.v ((kummerCoeff e j : ℚ) : K')`),
     giving the uniform lower bound (`tame_kummerSeries_gauss_decay`), full-disk Tate-algebra
     coefficient weighted-tail convergence (`tame_kummerSeries_tail_tendsto`), AND explicit full-disk
     analytic evaluation (`exists_tame_kummer_tate_section_on_full_disk`, margin `c`, zero radius
     loss `ρ' = ρ`, plus `tame_eth_root_unique`) whenever `w` has Tate-algebra weighted tail tending
     to `+∞`.
4. **Pointwise Kummer Extraction & Metric Distortion (`exists_kummer_pth_root_of_val_gt_or_zero`,
   `kummer_pth_root_dist_and_unique`):** handles BOTH `u = 0` (`w = 1`) and nonzero `u` with
   `p / (p - 1) < val.v u`, proving `w ^ p = 1 + u`, `val.IsIntegral w`, `val.v (w - 1) = val.v u - 1`
   (for `u ≠ 0`), exact distortion `val.v (w₁ ^ p - w₂ ^ p) = 1 + val.v (w₁ - w₂)` (for `w₁ ≠ w₂`),
   and uniqueness.
5. **One-Variable Tate-Algebra Analytic Sections, Non-Tautological Transition-Unit Gluing &
   Cofinal Exhaustion (`v1` 626--658):**
   - Wild (`exists_kummer_tate_section_on_shrunk_disk`) and tame (`exists_tame_kummer_tate_section_on_full_disk`)
     analytic sections on `D_{η ρ}` and `D_ρ` respectively;
   - Non-tautological analytic transition-unit gluing (`kummer_overlap_gluing_of_analytic_unit_series_wild`
     and `_tame`), deriving `hu_unit` from an actual Tate-algebra transition series `u_tr = u₀ (1 + v(t))`
     on `D_ρ` (zero free pointwise `hu_unit` premise), plus standalone `connected_equalizer_eq`;
   - Cofinal exhaustion over admissible cuts (`kummer_cofinal_exhaustion_open_disk`) and end-to-end
     `marking_extends_of_kummer_series` backing `prop_3_2_marked_radius` on `MarkedTorsorRadiusInputC97`!
6. **Concrete `ℚ_[3]` Witness (`padic3_exists_cube_root_10`):** `∃ w : ℚ_[3], w ^ 3 = 10 ∧ w ≠ 1 ∧ (w - 1).valuation = 1`.
*(Scope note: this proves the analytic Tate-algebra Kummer power-series core of `v1` lines 632--657;
global Berkovich/étale torsor gluing and `Pic(T_ρ) = 0` remain outside inputs in `MarkedTorsorRadiusInputC97`.)* -/

section KummerAlgebraicCore

/-- Integer numerator `∏_{i < j} (1 - i * e)` of `e^j * j! * binom(1/e, j)`. -/
def kummerNumInt (e j : ℕ) : ℤ :=
  Finset.prod (Finset.range j) (fun i => (1 : ℤ) - (i : ℤ) * (e : ℤ))

lemma kummerNumInt_zero (e : ℕ) : kummerNumInt e 0 = 1 := by
  simp [kummerNumInt]

lemma kummerNumInt_succ (e j : ℕ) :
    kummerNumInt e (j + 1) = kummerNumInt e j * ((1 : ℤ) - (j : ℤ) * (e : ℤ)) := by
  simp [kummerNumInt, Finset.prod_range_succ]

/-- Rational binomial coefficient `binom(1 / e, j) = (∏_{i < j} (1 - i * e)) / (e^j * j!)`. -/
def kummerCoeff (e j : ℕ) : ℚ :=
  (kummerNumInt e j : ℚ) / (((e : ℚ) ^ j) * (j.factorial : ℚ))

lemma kummerCoeff_zero (e : ℕ) : kummerCoeff e 0 = 1 := by
  simp [kummerCoeff, kummerNumInt_zero]

lemma kummerCoeff_one (e : ℕ) : kummerCoeff e 1 = 1 / (e : ℚ) := by
  simp [kummerCoeff, kummerNumInt]

lemma kummerCoeff_recurrence {e : ℕ} (he : e ≠ 0) (j : ℕ) :
    (e : ℚ) * ((j + 1 : ℕ) : ℚ) * kummerCoeff e (j + 1) =
      (1 - (j : ℚ) * (e : ℚ)) * kummerCoeff e j := by
  have heQ : (e : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr he
  have hj1 : ((j + 1 : ℕ) : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero j)
  have hfac : (j.factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero j)
  have hpow : (e : ℚ) ^ j ≠ 0 := pow_ne_zero j heQ
  dsimp [kummerCoeff]
  rw [kummerNumInt_succ, Int.cast_mul, Int.cast_sub, Int.cast_one, Int.cast_mul,
      Int.cast_natCast, Int.cast_natCast, pow_succ, Nat.factorial_succ, Nat.cast_mul]
  field_simp [heQ, hj1, hfac, hpow]

/-- Truncated Kummer binomial polynomial `F_N(X) = ∑_{j=0}^N binom(1/e, j) * X^j ∈ ℚ[X]`. -/
noncomputable def kummerTruncPoly (e N : ℕ) : ℚ[X] :=
  Finset.sum (Finset.range (N + 1)) (fun j => C (kummerCoeff e j) * X ^ j)

lemma kummerTruncPoly_coeff (e N j : ℕ) :
    (kummerTruncPoly e N).coeff j = if j ≤ N then kummerCoeff e j else 0 := by
  dsimp [kummerTruncPoly]
  rw [Polynomial.finsetSum_coeff]
  by_cases hj : j ≤ N
  · have hmem : j ∈ Finset.range (N + 1) := Finset.mem_range.mpr (Nat.lt_succ_of_le hj)
    rw [Finset.sum_eq_single j]
    · simp [hj]
    · intro k _ hkj
      rw [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow]
      simp [hkj.symm]
    · intro hnot; exact absurd hmem hnot
  · rw [Finset.sum_eq_zero]
    · simp [hj]
    · intro k hk
      have hne : k ≠ j := by
        have := Finset.mem_range.mp hk; omega
      rw [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow]
      simp [hne.symm]

lemma kummerTruncPoly_coeff_zero (e N : ℕ) : (kummerTruncPoly e N).coeff 0 = 1 := by
  rw [kummerTruncPoly_coeff]
  simp [kummerCoeff_zero]

/-- Low-degree differential equation on `F_N`: for every `j < N`,
`coeff j (C (e : ℚ) * (1 + X) * F_N.derivative - F_N) = 0`. -/
lemma kummerTruncPoly_diff_eq_coeff {e : ℕ} (he : e ≠ 0) (N j : ℕ) (hj : j < N) :
    (C (e : ℚ) * (1 + X) * (kummerTruncPoly e N).derivative - kummerTruncPoly e N).coeff j = 0 := by
  have h1 : (C (e : ℚ) * (1 + X) * (kummerTruncPoly e N).derivative).coeff j =
      (e : ℚ) * (((j + 1 : ℕ) : ℚ) * (kummerTruncPoly e N).coeff (j + 1) +
        (j : ℚ) * (kummerTruncPoly e N).coeff j) := by
    have hmul : C (e : ℚ) * (1 + X) * (kummerTruncPoly e N).derivative =
        C (e : ℚ) * ((kummerTruncPoly e N).derivative + X * (kummerTruncPoly e N).derivative) := by
      ring
    rw [hmul, Polynomial.coeff_C_mul, Polynomial.coeff_add, Polynomial.coeff_derivative]
    cases j with
    | zero => simp
    | succ k =>
      rw [Polynomial.coeff_X_mul, Polynomial.coeff_derivative]
      push_cast; ring
  rw [Polynomial.coeff_sub, h1, kummerTruncPoly_coeff, kummerTruncPoly_coeff]
  have hj_le : j ≤ N := le_of_lt hj
  have hj1_le : j + 1 ≤ N := hj
  simp only [hj_le, hj1_le, ↓reduceIte]
  have hrec := kummerCoeff_recurrence he j
  linarith

lemma mul_coeff_eq_zero_of_lt {Q R : ℚ[X]} {N : ℕ}
    (hR : ∀ k < N, R.coeff k = 0) {j : ℕ} (hj : j < N) :
    (Q * R).coeff j = 0 := by
  rw [Polynomial.coeff_mul]
  refine Finset.sum_eq_zero (fun a ha => ?_)
  have hsum : a.1 + a.2 = j := Finset.mem_antidiagonal.mp ha
  rw [hR a.2 (by omega), mul_zero]

/-- **Pure-Polynomial Truncated Binomial Identity (`v1` line 637):**
For every `e ≥ 1`, `N : ℕ`, and `j ≤ N`,
`((kummerTruncPoly e N) ^ e).coeff j = (1 + X : ℚ[X]).coeff j`. -/
theorem kummerTruncPoly_pow_coeff {e : ℕ} (he : 0 < e) (N : ℕ) :
    ∀ j : ℕ, j ≤ N → ((kummerTruncPoly e N) ^ e).coeff j = (1 + X : ℚ[X]).coeff j := by
  set F : ℚ[X] := kummerTruncPoly e N
  set H : ℚ[X] := F ^ e
  have hderiv_pow : H.derivative = C (e : ℚ) * F ^ (e - 1) * F.derivative := by
    dsimp [H]
    rw [Polynomial.derivative_pow]
  have hdiff_H : ∀ j : ℕ, j < N → ((1 + X) * H.derivative - H).coeff j = 0 := by
    intro j hj
    have hid : (1 + X) * H.derivative - H =
        F ^ (e - 1) * (C (e : ℚ) * (1 + X) * F.derivative - F) := by
      have hFe : F ^ (e - 1) * F = H := by
        dsimp [H]
        conv_rhs => rw [show e = (e - 1) + 1 by omega, pow_succ]
      rw [hderiv_pow]
      calc (1 + X) * (C (e : ℚ) * F ^ (e - 1) * F.derivative) - H
          = F ^ (e - 1) * (C (e : ℚ) * (1 + X) * F.derivative) - F ^ (e - 1) * F := by
            rw [hFe]; ring
        _ = F ^ (e - 1) * (C (e : ℚ) * (1 + X) * F.derivative - F) := by ring
    rw [hid]
    exact mul_coeff_eq_zero_of_lt (fun k hk => kummerTruncPoly_diff_eq_coeff he.ne' N k hk) hj
  have hH_rec : ∀ j : ℕ, j < N →
      ((j + 1 : ℕ) : ℚ) * H.coeff (j + 1) = (1 - (j : ℚ)) * H.coeff j := by
    intro j hj
    have h0 := hdiff_H j hj
    have hmul : (1 + X) * H.derivative = H.derivative + X * H.derivative := by ring
    rw [Polynomial.coeff_sub, hmul, Polynomial.coeff_add, Polynomial.coeff_derivative] at h0
    cases j with
    | zero =>
      simp only [Polynomial.coeff_X_mul_zero, add_zero, Nat.cast_zero, zero_add, Nat.cast_one,
        one_mul, sub_zero] at h0 ⊢
      linarith
    | succ k =>
      rw [Polynomial.coeff_X_mul, Polynomial.coeff_derivative] at h0
      push_cast at h0 ⊢
      linarith
  have hH0 : H.coeff 0 = 1 := by
    dsimp [H]
    rw [Polynomial.coeff_zero_eq_eval_zero, Polynomial.eval_pow, ← Polynomial.coeff_zero_eq_eval_zero,
        kummerTruncPoly_coeff_zero, one_pow]
  intro j hj
  induction j with
  | zero => rw [hH0]; simp
  | succ k ih =>
    cases k with
    | zero =>
      have h1 := hH_rec 0 (by omega)
      simp only [Nat.cast_zero, zero_add, Nat.cast_one, one_mul, sub_zero, hH0] at h1
      rw [h1, Polynomial.coeff_add, Polynomial.coeff_one, Polynomial.coeff_X]
      simp
    | succ m =>
      have hrec := hH_rec (m + 1) (by omega)
      have hm1_ne : (((m + 1) + 1 : ℕ) : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      have hzero : H.coeff (m + 2) = 0 := by
        cases m with
        | zero =>
          simp only [zero_add, Nat.cast_one, sub_self, zero_mul] at hrec
          exact (mul_eq_zero.mp hrec).resolve_left hm1_ne
        | succ r =>
          have hprev : H.coeff (r + 2) = 0 := by
            have := ih (by omega)
            rw [this, Polynomial.coeff_add, Polynomial.coeff_one, Polynomial.coeff_X]
            simp
          rw [hprev, mul_zero] at hrec
          exact (mul_eq_zero.mp hrec).resolve_left hm1_ne
      rw [hzero, Polynomial.coeff_add, Polynomial.coeff_one, Polynomial.coeff_X]
      simp

end KummerAlgebraicCore

section KummerAnalyticCore

variable {K' : Type*} [Field K'] [CharZero K'] (val : FieldAdditiveValuation K')

/-- The `j`-th term `binom(1/e, j) * u^j` of the Kummer `e`-th root series in `K'`. -/
def kummerTerm (e : ℕ) (u : K') (j : ℕ) : K' :=
  ((kummerCoeff e j : ℚ) : K') * u ^ j

/-- The `N`-th partial sum `∑_{j=0}^N binom(1/e, j) * u^j` in `K'`. -/
def kummerPartialSum (e : ℕ) (u : K') (N : ℕ) : K' :=
  Finset.sum (Finset.range (N + 1)) (kummerTerm e u)

lemma val_intCast_nonneg (z : ℤ) (hz : (z : K') ≠ 0) : 0 ≤ val.v (z : K') := by
  cases z with
  | ofNat n =>
    rw [Int.ofNat_eq_natCast, Int.cast_natCast]
    exact val.isIntegral_natCast n (by simpa using hz)
  | negSucc n =>
    rw [Int.cast_negSucc, val.hneg]
    exact val.isIntegral_natCast (n + 1) (by
      intro h0; apply hz; rw [Int.cast_negSucc, h0, neg_zero])

/-- **Integral Bézout Unit Theorem:**
In characteristic `0` with `val.v (p : K') = 1`, every natural number `q` coprime to `p`
automatically satisfies `val.v (q : K') = 0` (eliminating any separate `hvp_unit` assumption!). -/
theorem val_coprime_eq_zero {p : ℕ} [Fact p.Prime]
    (hvp : val.v (p : K') = 1) (q : ℕ) (hcop : Nat.Coprime p q) :
    val.v (q : K') = 0 := by
  have hp : p.Prime := Fact.out
  have hq0 : q ≠ 0 := by
    intro h0; subst h0
    have hgcd : Nat.gcd p 0 = p := Nat.gcd_zero_right p
    have h1 : Nat.gcd p 0 = 1 := hcop
    have := hp.one_lt; omega
  have hqK_ne : (q : K') ≠ 0 := Nat.cast_ne_zero.mpr hq0
  have hge0 : 0 ≤ val.v (q : K') := val.isIntegral_natCast q hqK_ne
  apply le_antisymm _ hge0
  by_contra hpos
  push Not at hpos
  -- Bézout identity in `ℤ`: `1 = p * gcdA p q + q * gcdB p q`.
  have hbezZ : (1 : ℤ) = (p : ℤ) * Nat.gcdA p q + (q : ℤ) * Nat.gcdB p q := by
    have h := Nat.gcd_eq_gcd_ab p q
    have h1 : (Nat.gcd p q : ℤ) = 1 := by exact_mod_cast hcop
    linarith
  have hbezK : (1 : K') = (p : K') * (Nat.gcdA p q : K') + (q : K') * (Nat.gcdB p q : K') := by
    have h := congrArg (Int.cast (R := K')) hbezZ
    simpa only [Int.cast_one, Int.cast_add, Int.cast_mul, Int.cast_natCast] using h
  set t1 : K' := (p : K') * (Nat.gcdA p q : K')
  set t2 : K' := (q : K') * (Nat.gcdB p q : K')
  have ht1_gt : t1 ≠ 0 → 0 < val.v t1 := fun ht1 => by
    have hpK_ne : (p : K') ≠ 0 := Nat.cast_ne_zero.mpr hp.ne_zero
    have ha_ne : (Nat.gcdA p q : K') ≠ 0 := right_ne_zero_of_mul ht1
    dsimp [t1]
    rw [val.hmul hpK_ne ha_ne, hvp]
    linarith [val_intCast_nonneg val (Nat.gcdA p q) ha_ne]
  have ht2_gt : t2 ≠ 0 → 0 < val.v t2 := fun ht2 => by
    have hb_ne : (Nat.gcdB p q : K') ≠ 0 := right_ne_zero_of_mul ht2
    dsimp [t2]
    rw [val.hmul hqK_ne hb_ne]
    linarith [val_intCast_nonneg val (Nat.gcdB p q) hb_ne]
  have h1_gt : 0 < val.v (1 : K') := by
    rw [hbezK]
    by_cases h1 : t1 = 0
    · have h2 : t2 ≠ 0 := by intro h2; rw [h1, h2, add_zero] at hbezK; exact one_ne_zero hbezK
      rw [h1, zero_add]; exact ht2_gt h2
    · by_cases h2 : t2 = 0
      · rw [h2, add_zero]; exact ht1_gt h1
      · exact lt_of_lt_of_le (lt_min (ht1_gt h1) (ht2_gt h2))
          (val.hultra h1 h2 (hbezK ▸ one_ne_zero))
  rw [val.hone] at h1_gt
  exact lt_irrefl 0 h1_gt

lemma val_natCast_eq_factorization_exact {p : ℕ} [Fact p.Prime]
    (hvp : val.v (p : K') = 1) (m : ℕ) (hm : m ≠ 0) :
    val.v (m : K') = (m.factorization p : ℝ) := by
  have hp : p.Prime := Fact.out
  have hdvd : p ^ (m.factorization p) ∣ m := Nat.ordProj_dvd m p
  obtain ⟨r, hr⟩ := hdvd
  have hr_ne : r ≠ 0 := by intro h0; subst h0; simp at hr; exact hm hr
  have hnotdvd : ¬ p ∣ r := by
    intro hpr
    obtain ⟨s, hs⟩ := hpr
    have hdvd2 : p ^ (m.factorization p + 1) ∣ m := by
      refine ⟨s, ?_⟩
      conv_lhs => rw [hr, hs]
      rw [pow_succ]; ring
    have hle := (hp.pow_dvd_iff_le_factorization hm).mp hdvd2
    omega
  have hcop : Nat.Coprime p r := hp.coprime_iff_not_dvd.mpr hnotdvd
  have hmK : (m : K') = ((p : K') ^ (m.factorization p)) * (r : K') := by exact_mod_cast hr
  have hpK_ne : (p : K') ≠ 0 := Nat.cast_ne_zero.mpr hp.ne_zero
  have hrK_ne : (r : K') ≠ 0 := Nat.cast_ne_zero.mpr hr_ne
  rw [hmK, val.hmul (pow_ne_zero _ hpK_ne) hrK_ne, val.v_pow hpK_ne, hvp, mul_one,
      val_coprime_eq_zero val hvp r hcop, add_zero]

/-- **Wild Kummer Coefficient Valuation Lower Bound (`v1` line 640):**
Chaining `Proofs.kummer_series_exponent_le`, for any prime `p` and `j : ℕ`,
`-((p : ℝ) / ((p : ℝ) - 1)) * j ≤ val.v ((kummerCoeff p j : ℚ) : K')`. -/
theorem kummerCoeff_val_ge {p : ℕ} [Fact p.Prime]
    (hvp : val.v (p : K') = 1) (j : ℕ) (hne : ((kummerCoeff p j : ℚ) : K') ≠ 0) :
    -((p : ℝ) / ((p : ℝ) - 1)) * (j : ℝ) ≤ val.v ((kummerCoeff p j : ℚ) : K') := by
  have hp : p.Prime := Fact.out
  have hpK_ne : (p : K') ≠ 0 := Nat.cast_ne_zero.mpr hp.ne_zero
  have hfac_ne : (j.factorial : K') ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero j)
  have hden_K : ((p : K') ^ j * (j.factorial : K')) ≠ 0 :=
    mul_ne_zero (pow_ne_zero j hpK_ne) hfac_ne
  have hcast : ((kummerCoeff p j : ℚ) : K') =
      ((kummerNumInt p j : ℤ) : K') / ((p : K') ^ j * (j.factorial : K')) := by
    dsimp [kummerCoeff]; push_cast; rfl
  rw [hcast] at hne ⊢
  have hnum_ne : ((kummerNumInt p j : ℤ) : K') ≠ 0 := by
    intro h0; rw [h0, zero_div] at hne; exact hne rfl
  rw [val.v_div hnum_ne hden_K]
  have hnum_ge : 0 ≤ val.v ((kummerNumInt p j : ℤ) : K') :=
    val_intCast_nonneg val (kummerNumInt p j) hnum_ne
  have hden_val : val.v ((p : K') ^ j * (j.factorial : K')) =
      (j : ℝ) + (padicFactVal p j : ℝ) := by
    rw [val.hmul (pow_ne_zero j hpK_ne) hfac_ne, val.v_pow hpK_ne, hvp, mul_one,
        val_natCast_eq_factorization_exact val hvp j.factorial (Nat.factorial_ne_zero j)]
    rfl
  have hleg := Proofs.kummer_series_exponent_le hp j
  rw [hden_val]
  linarith

/-- **Tame Kummer Coefficient Integrality (`v1` line 638, `p ∤ e`):**
Whenever `Nat.Coprime p e`, every binomial coefficient `kummerCoeff e j = binom(1 / e, j)` is
`p`-integral (`0 ≤ val.v ((kummerCoeff e j : ℚ) : K')`), yielding ZERO additional radius loss
(`ρ' = ρ`) in the tame case `p ∤ e`! -/
theorem tame_kummerCoeff_val_nonneg {p e : ℕ} [Fact p.Prime]
    (hvp : val.v (p : K') = 1) (hcop : Nat.Coprime p e)
    (j : ℕ) (hne : ((kummerCoeff e j : ℚ) : K') ≠ 0) :
    0 ≤ val.v ((kummerCoeff e j : ℚ) : K') := by
  have hp : p.Prime := Fact.out
  have he0 : e ≠ 0 := by
    intro h0; subst h0
    have h1 : Nat.gcd p 0 = 1 := hcop
    rw [Nat.gcd_zero_right] at h1
    exact hp.ne_one h1
  -- Choose `a : ℕ` with `e * a ≡ 1 (mod p ^ M)` where `M := padicFactVal p j + 1`.
  -- Then `e ^ j * j! * kummerCoeff e j = ∏_{i < j} (1 - i * e) ≡ e ^ j * ∏_{i < j} (a - i) (mod p ^ M)`,
  -- and `j! ∣ ∏_{i < j} (a - i)` in `ℤ`, so `p ^ (v_p(j!))` divides `kummerNumInt e j`!
  set M : ℕ := padicFactVal p j + 1
  have hcop_pow : Nat.Coprime (p ^ M) e := hcop.pow_left M
  have hbezZ : (1 : ℤ) = ((p ^ M : ℕ) : ℤ) * Nat.gcdA (p ^ M) e + (e : ℤ) * Nat.gcdB (p ^ M) e := by
    have h := Nat.gcd_eq_gcd_ab (p ^ M) e
    have h1 : (Nat.gcd (p ^ M) e : ℤ) = 1 := by exact_mod_cast hcop_pow
    linarith
  set b : ℤ := Nat.gcdB (p ^ M) e
  have hcong : ∀ i : ℕ, ((p ^ M : ℕ) : ℤ) ∣ (((1 : ℤ) - (i : ℤ) * (e : ℤ)) - (e : ℤ) * (b - (i : ℤ))) := by
    intro i
    refine ⟨Nat.gcdA (p ^ M) e, ?_⟩
    linear_combination hbezZ
  -- Product congruence modulo `p ^ M`: `kummerNumInt e j ≡ e ^ j * ∏_{i < j} (b - i) (mod p ^ M)`.
  have hprod_cong : ∀ k : ℕ,
      ((p ^ M : ℕ) : ℤ) ∣
        (kummerNumInt e k - (e : ℤ) ^ k * Finset.prod (Finset.range k) (fun i => b - (i : ℤ))) := by
    intro k
    induction k with
    | zero => simp [kummerNumInt_zero]
    | succ k ih =>
      rw [kummerNumInt_succ, Finset.prod_range_succ]
      have hepow : (e : ℤ) ^ (k + 1) = (e : ℤ) ^ k * (e : ℤ) := pow_succ (e : ℤ) k
      set A : ℤ := kummerNumInt e k
      set B : ℤ := (e : ℤ) ^ k * Finset.prod (Finset.range k) (fun i => b - (i : ℤ))
      have h1 : ((p ^ M : ℕ) : ℤ) ∣ (A - B) := ih
      have h2 : ((p ^ M : ℕ) : ℤ) ∣ (((1 : ℤ) - (k : ℤ) * (e : ℤ)) - (e : ℤ) * (b - (k : ℤ))) :=
        hcong k
      have hid : A * ((1 : ℤ) - (k : ℤ) * (e : ℤ)) - (e : ℤ) ^ (k + 1) *
            (Finset.prod (Finset.range k) (fun i => b - (i : ℤ)) * (b - (k : ℤ))) =
          (A - B) * ((1 : ℤ) - (k : ℤ) * (e : ℤ)) +
            B * (((1 : ℤ) - (k : ℤ) * (e : ℤ)) - (e : ℤ) * (b - (k : ℤ))) := by
        rw [hepow]; dsimp [B]; ring
      rw [hid]
      exact dvd_add (dvd_mul_of_dvd_left h1 _) (dvd_mul_of_dvd_right h2 _)
  -- Falling factorial `∏_{i < j} (b - i)` is divisible by `j!` in `ℤ`!
  have hfall_dvd : ((j.factorial : ℕ) : ℤ) ∣ Finset.prod (Finset.range j) (fun i => b - (i : ℤ)) := by
    obtain ⟨t, ht⟩ := exists_nat_gt (-b)
    let n : ℕ := (b + (t : ℤ) * (j.factorial : ℤ)).toNat
    have hn_eq : (n : ℤ) = b + (t : ℤ) * (j.factorial : ℤ) := by
      have hfac_ge1 : (1 : ℤ) ≤ (j.factorial : ℤ) := by exact_mod_cast Nat.factorial_pos j
      have hnn : 0 ≤ b + (t : ℤ) * (j.factorial : ℤ) := by nlinarith
      exact Int.toNat_of_nonneg hnn
    have hcong_desc : ((j.factorial : ℕ) : ℤ) ∣
        (Finset.prod (Finset.range j) (fun i => (n : ℤ) - (i : ℤ)) -
          Finset.prod (Finset.range j) (fun i => b - (i : ℤ))) := by
      have hbase : ((j.factorial : ℕ) : ℤ) ∣ ((n : ℤ) - b) := ⟨t, by linarith⟩
      clear hprod_cong hcong hbezZ
      have hstep : ∀ k : ℕ, ((j.factorial : ℕ) : ℤ) ∣
          (Finset.prod (Finset.range k) (fun i => (n : ℤ) - (i : ℤ)) -
            Finset.prod (Finset.range k) (fun i => b - (i : ℤ))) := by
        intro k
        induction k with
        | zero => simp
        | succ k ihk =>
          rw [Finset.prod_range_succ, Finset.prod_range_succ]
          set P1 := Finset.prod (Finset.range k) (fun i => (n : ℤ) - (i : ℤ))
          set P2 := Finset.prod (Finset.range k) (fun i => b - (i : ℤ))
          have hid : P1 * ((n : ℤ) - (k : ℤ)) - P2 * (b - (k : ℤ)) =
              P1 * ((n : ℤ) - b) + (P1 - P2) * (b - (k : ℤ)) := by ring
          rw [hid]
          exact dvd_add (dvd_mul_of_dvd_right hbase _) (dvd_mul_of_dvd_left ihk _)
      exact hstep j
    have hnat_dvd : ((j.factorial : ℕ) : ℤ) ∣
        Finset.prod (Finset.range j) (fun i => (n : ℤ) - (i : ℤ)) := by
      have hcast_all : ∀ k : ℕ, Finset.prod (Finset.range k) (fun i => (n : ℤ) - (i : ℤ)) =
          ((Nat.descFactorial n k : ℕ) : ℤ) := by
        intro k
        induction k with
        | zero => simp
        | succ k ihk =>
          rw [Finset.prod_range_succ, ihk, Nat.descFactorial_succ]
          by_cases hkn : k ≤ n
          · rw [Nat.cast_mul, Nat.cast_sub hkn, mul_comm]
          · have h0 : Nat.descFactorial n k = 0 := Nat.descFactorial_eq_zero_iff_lt.mpr (by omega)
            rw [h0, Nat.cast_zero, zero_mul, mul_zero, Nat.cast_zero]
      rw [hcast_all j]
      exact_mod_cast Nat.factorial_dvd_descFactorial n j
    have hsub := dvd_sub hnat_dvd hcong_desc
    simpa using hsub
  -- Combine: `p ^ padicFactVal p j` divides BOTH `p ^ M` and `j!`, hence divides `kummerNumInt e j`!
  have hp_pow_dvd_num : ((p ^ padicFactVal p j : ℕ) : ℤ) ∣ kummerNumInt e j := by
    have hd1 : ((p ^ padicFactVal p j : ℕ) : ℤ) ∣ ((p ^ M : ℕ) : ℤ) := by
      exact_mod_cast Nat.pow_dvd_pow p (Nat.le_succ _)
    have hd2 : ((p ^ padicFactVal p j : ℕ) : ℤ) ∣ ((j.factorial : ℕ) : ℤ) := by
      exact_mod_cast Nat.ordProj_dvd j.factorial p
    have hd_prod := dvd_trans hd2 (dvd_mul_of_dvd_right hfall_dvd ((e : ℤ) ^ j))
    have hd_diff := dvd_trans hd1 (hprod_cong j)
    have hadd := dvd_add hd_diff hd_prod
    simpa using hadd
  obtain ⟨qZ, hqZ⟩ := hp_pow_dvd_num
  have heK_ne : (e : K') ≠ 0 := Nat.cast_ne_zero.mpr he0
  have hfac_ne : (j.factorial : K') ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero j)
  have hden_K : ((e : K') ^ j * (j.factorial : K')) ≠ 0 :=
    mul_ne_zero (pow_ne_zero j heK_ne) hfac_ne
  have hcast : ((kummerCoeff e j : ℚ) : K') =
      ((kummerNumInt e j : ℤ) : K') / ((e : K') ^ j * (j.factorial : K')) := by
    dsimp [kummerCoeff]; push_cast; rfl
  rw [hcast] at hne ⊢
  have hnum_ne : ((kummerNumInt e j : ℤ) : K') ≠ 0 := by
    intro h0; rw [h0, zero_div] at hne; exact hne rfl
  rw [val.v_div hnum_ne hden_K]
  have hden_val : val.v ((e : K') ^ j * (j.factorial : K')) = (padicFactVal p j : ℝ) := by
    rw [val.hmul (pow_ne_zero j heK_ne) hfac_ne, val.v_pow heK_ne,
        val_coprime_eq_zero val hvp e hcop, mul_zero, zero_add,
        val_natCast_eq_factorization_exact val hvp j.factorial (Nat.factorial_ne_zero j)]
    rfl
  have hnum_cast : ((kummerNumInt e j : ℤ) : K') =
      ((p : K') ^ padicFactVal p j) * (qZ : K') := by
    have h := congrArg (Int.cast (R := K')) hqZ
    push_cast at h
    exact h
  have hpK_ne : (p : K') ≠ 0 := Nat.cast_ne_zero.mpr hp.ne_zero
  have hqZ_ne : (qZ : K') ≠ 0 := by
    intro h0; rw [hnum_cast, h0, mul_zero] at hnum_ne; exact hnum_ne rfl
  rw [hnum_cast, val.hmul (pow_ne_zero _ hpK_ne) hqZ_ne, val.v_pow hpK_ne, hvp, mul_one, hden_val]
  linarith [val_intCast_nonneg val qZ hqZ_ne]

/-- **Termwise Linear Valuation Growth on the Kummer Disk `val.v u > p / (p - 1)`:** -/
theorem kummerTerm_val_ge {p : ℕ} [Fact p.Prime]
    (hvp : val.v (p : K') = 1)
    {u : K'} (hu : u ≠ 0) (j : ℕ) (hne : kummerTerm p u j ≠ 0) :
    (val.v u - (p : ℝ) / ((p : ℝ) - 1)) * (j : ℝ) ≤ val.v (kummerTerm p u j) := by
  dsimp [kummerTerm] at hne ⊢
  have hc_ne : ((kummerCoeff p j : ℚ) : K') ≠ 0 := left_ne_zero_of_mul hne
  have hu_pow : u ^ j ≠ 0 := pow_ne_zero j hu
  rw [val.hmul hc_ne hu_pow, val.v_pow hu j]
  have hc := kummerCoeff_val_ge val hvp j hc_ne
  linarith

lemma kummerPartialSum_isIntegral {p : ℕ} [Fact p.Prime]
    (hvp : val.v (p : K') = 1)
    {u : K'} (hu : u ≠ 0) (hdisc : (p : ℝ) / ((p : ℝ) - 1) < val.v u) (N : ℕ) :
    val.IsIntegral (kummerPartialSum p u N) := by
  refine val.isIntegral_sum _ _ (fun j _ hne => ?_)
  have h1 := kummerTerm_val_ge val hvp hu j hne
  have hδ : 0 < val.v u - (p : ℝ) / ((p : ℝ) - 1) := sub_pos.mpr hdisc
  have hnonneg : 0 ≤ (val.v u - (p : ℝ) / ((p : ℝ) - 1)) * (j : ℝ) := by positivity
  linarith

/-- **Pointwise Analytic Kummer `p`-th Root Extraction (including `u = 0`):**
In ANY complete ultrametric field `K'` of char `0` with `val.v (p : K') = 1`, every `u : K'`
satisfying `u = 0 ∨ p / (p - 1) < val.v u` admits a `p`-th root `w : K'` with `w ^ p = 1 + u`,
`val.IsIntegral w`, `u = 0 → w = 1`, and `u ≠ 0 → w ≠ 1 ∧ val.v (w - 1) = val.v u - 1`. -/
theorem exists_kummer_pth_root_of_val_gt_or_zero {p : ℕ} [Fact p.Prime]
    (hComp : val.IsComplete)
    (hvp : val.v (p : K') = 1)
    {u : K'} (hu_disc : u = 0 ∨ (p : ℝ) / ((p : ℝ) - 1) < val.v u) :
    ∃ w : K',
      w ^ p = 1 + u ∧
      val.IsIntegral w ∧
      (u = 0 → w = 1) ∧
      (u ≠ 0 → w ≠ 1 ∧ val.v (w - 1) = val.v u - 1) := by
  by_cases hu0 : u = 0
  · subst hu0
    exact ⟨1, by simp, val.isIntegral_one, fun _ => rfl, fun h => (h rfl).elim⟩
  · have hdisc : (p : ℝ) / ((p : ℝ) - 1) < val.v u := hu_disc.resolve_left hu0
    have hp : p.Prime := Fact.out
    set δ : ℝ := val.v u - (p : ℝ) / ((p : ℝ) - 1)
    have hδ : 0 < δ := sub_pos.mpr hdisc
    let S : ℕ → K' := kummerPartialSum p u
    have hfast : ∀ B : ℝ, ∃ N : ℕ, ∀ n : ℕ, N ≤ n →
        S (n + 1) ≠ S n → B ≤ val.v (S (n + 1) - S n) := by
      intro B
      obtain ⟨N, hN⟩ := exists_nat_gt (max (B / δ) 0)
      refine ⟨N, fun n hn hne => ?_⟩
      have hdiff : S (n + 1) - S n = kummerTerm p u (n + 1) := by
        dsimp [S, kummerPartialSum]
        rw [Finset.sum_range_succ, add_sub_cancel_left]
      have hne' : kummerTerm p u (n + 1) ≠ 0 := hdiff ▸ sub_ne_zero.mpr hne
      rw [hdiff]
      have hterm := kummerTerm_val_ge val hvp hu0 (n + 1) hne'
      have hBn : B ≤ δ * ((n + 1 : ℕ) : ℝ) := by
        have h1 : B / δ < (N : ℝ) := lt_of_le_of_lt (le_max_left _ _) hN
        have h2 : (N : ℝ) ≤ ((n + 1 : ℕ) : ℝ) := by exact_mod_cast (show N ≤ n + 1 by omega)
        exact ((div_lt_iff₀ hδ).mp (lt_of_lt_of_le h1 h2)).le.trans (by ring_nf; rfl)
      linarith
    obtain ⟨w, hw_lim⟩ := hComp S hfast
    have hw_int : val.IsIntegral w := by
      intro hw0
      obtain ⟨N, hN⟩ := hw_lim 0
      by_cases hEq : w = S N
      · rw [hEq]
        have hw0' : S N ≠ 0 := hEq ▸ hw0
        exact kummerPartialSum_isIntegral val hvp hu0 hdisc N hw0'
      · have h1 : 0 ≤ val.v (w - S N) := hN N le_rfl hEq
        have h2 : val.IsIntegral (S N) := kummerPartialSum_isIntegral val hvp hu0 hdisc N
        have hrew : w = (w - S N) + S N := by ring
        rw [hrew]
        exact val.isIntegral_add (fun _ => h1) h2 (hrew ▸ hw0)
    have hS_pow_err : ∀ N : ℕ, S N ^ p ≠ 1 + u →
        δ * ((N + 1 : ℕ) : ℝ) ≤ val.v (S N ^ p - (1 + u)) := by
      intro N hne
      let F : ℚ[X] := kummerTruncPoly p N
      let R : ℚ[X] := F ^ p - (1 + X)
      have hS_eval : S N = aeval u F := by
        dsimp [S, kummerPartialSum, F, kummerTruncPoly]
        rw [map_sum]
        refine Finset.sum_congr rfl (fun j _ => by simp [kummerTerm])
      have hR_eval : S N ^ p - (1 + u) = aeval u R := by
        dsimp [R]
        rw [map_sub, map_pow, map_add, map_one, aeval_X, hS_eval]
      have hR_coeff_low : ∀ k : ℕ, k ≤ N → R.coeff k = 0 := fun k hk => by
        dsimp [R]
        rw [Polynomial.coeff_sub, kummerTruncPoly_pow_coeff hp.pos N k hk, sub_self]
      by_cases hN0 : N = 0
      · subst hN0
        have hS0 : S 0 = 1 := by simp [S, kummerPartialSum, kummerTerm, kummerCoeff_zero]
        rw [hS0, one_pow] at hne ⊢
        have hsub : (1 : K') - (1 + u) = -u := by ring
        rw [hsub, val.hneg]
        have hp1 : (1 : ℝ) < (p : ℝ) := by exact_mod_cast hp.one_lt
        have hfrac : 0 < (p : ℝ) / ((p : ℝ) - 1) := div_pos (by linarith) (sub_pos.mpr hp1)
        simp only [zero_add, Nat.cast_one, mul_one, δ]
        linarith
      · have hN1 : 1 ≤ N := Nat.pos_of_ne_zero hN0
        have hR_hi' : ∀ k : ℕ, N + 1 ≤ k → R.coeff k = (F ^ p).coeff k := fun k hk => by
          dsimp [R]
          rw [Polynomial.coeff_sub, Polynomial.coeff_add, Polynomial.coeff_one, Polynomial.coeff_X]
          have hne0 : k ≠ 0 := by omega
          have hne1 : 1 ≠ k := by omega
          simp [hne0, hne1]
        have hterm_R : ∀ k : ℕ, k ∈ Finset.range (R.natDegree + 1) →
            ((R.coeff k : ℚ) : K') * u ^ k ≠ 0 →
            δ * ((N + 1 : ℕ) : ℝ) ≤ val.v (((R.coeff k : ℚ) : K') * u ^ k) := by
          intro k _ hk_ne
          have hk_ge : N + 1 ≤ k := by
            by_contra hlt
            have h0 := hR_coeff_low k (by omega)
            rw [h0, Rat.cast_zero, zero_mul] at hk_ne
            exact hk_ne rfl
          rw [hR_hi' k hk_ge] at hk_ne ⊢
          have hpow_expand : ∀ (m : ℕ) (k' : ℕ),
              (((F ^ m).coeff k' : ℚ) : K') * u ^ k' =
                ((Fintype.piFinset fun _ : Fin m => Finset.range (N + 1)).filter
                  (fun t : Fin m → ℕ => Finset.univ.sum t = k')).sum
                  (fun t => Finset.univ.prod (fun r : Fin m => kummerTerm p u (t r))) := by
            intro m
            induction m with
            | zero =>
              intro k'
              by_cases hk0 : k' = 0
              · subst hk0; simp [Fintype.piFinset]
              · simp only [pow_zero, Polynomial.coeff_one, hk0, ↓reduceIte, Rat.cast_zero, zero_mul]
                symm
                refine Finset.sum_eq_zero (fun t ht => ?_)
                have h0 : Finset.univ.sum t = k' := (Finset.mem_filter.mp ht).2
                simp at h0; exact absurd h0.symm hk0
            | succ m ihm =>
              intro k'
              rw [pow_succ, Polynomial.coeff_mul, Rat.cast_sum, Finset.sum_mul]
              let S_prev : ℕ → Finset (Fin m → ℕ) := fun a =>
                (Fintype.piFinset fun _ : Fin m => Finset.range (N + 1)).filter
                  (fun t => Finset.univ.sum t = a)
              have hstep :
                  Finset.sum (Finset.antidiagonal k')
                    (fun ab => (((F ^ m).coeff ab.1 * F.coeff ab.2 : ℚ) : K') * u ^ k') =
                  Finset.sum (Finset.antidiagonal k')
                    (fun ab =>
                      if ab.2 ≤ N then
                        (S_prev ab.1).sum (fun t =>
                          (Finset.univ.prod fun r : Fin m => kummerTerm p u (t r)) *
                            kummerTerm p u ab.2)
                      else 0) := by
                refine Finset.sum_congr rfl (fun ab hab => ?_)
                have hsum_ab : ab.1 + ab.2 = k' := Finset.mem_antidiagonal.mp hab
                by_cases hb : ab.2 ≤ N
                · simp only [hb, ↓reduceIte]
                  have hFb : F.coeff ab.2 = kummerCoeff p ab.2 := by
                    rw [kummerTruncPoly_coeff]; simp [hb]
                  rw [hFb, Rat.cast_mul, ← hsum_ab, pow_add]
                  calc (((F ^ m).coeff ab.1 : ℚ) : K') * ((kummerCoeff p ab.2 : ℚ) : K') *
                        (u ^ ab.1 * u ^ ab.2)
                      = ((((F ^ m).coeff ab.1 : ℚ) : K') * u ^ ab.1) * kummerTerm p u ab.2 := by
                        dsimp [kummerTerm]; ring
                    _ = (S_prev ab.1).sum (fun t =>
                          Finset.univ.prod fun r : Fin m => kummerTerm p u (t r)) *
                          kummerTerm p u ab.2 := by rw [ihm ab.1]
                    _ = _ := Finset.sum_mul _ _ _
                · simp only [hb, ↓reduceIte]
                  have hFb : F.coeff ab.2 = 0 := by rw [kummerTruncPoly_coeff]; simp [hb]
                  rw [hFb, mul_zero, Rat.cast_zero, zero_mul]
              rw [hstep, ← Finset.sum_filter (p := fun ab : ℕ × ℕ => ab.2 ≤ N),
                  Finset.sum_sigma']
              symm
              refine Finset.sum_bij'
                (fun t _ => ⟨(Finset.univ.sum (Fin.init t), t (Fin.last m)), Fin.init t⟩)
                (fun x _ => Fin.snoc x.2 x.1.2)
                ?_ ?_ ?_ ?_ ?_
              · intro t ht
                simp only [Finset.mem_filter, Fintype.mem_piFinset, Finset.mem_range] at ht
                simp only [Finset.mem_sigma, Finset.mem_filter, Finset.mem_antidiagonal,
                  S_prev, Fintype.mem_piFinset, Finset.mem_range]
                refine ⟨⟨?_, ?_⟩, ?_, trivial⟩
                · rw [← ht.2, Fin.sum_univ_castSucc]; rfl
                · exact Nat.lt_succ_iff.mp (ht.1 (Fin.last m))
                · intro r; exact ht.1 r.castSucc
              · intro x hx
                simp only [Finset.mem_sigma, Finset.mem_filter, Finset.mem_antidiagonal,
                  S_prev, Fintype.mem_piFinset, Finset.mem_range] at hx
                simp only [Finset.mem_filter, Fintype.mem_piFinset, Finset.mem_range]
                refine ⟨fun r => ?_, ?_⟩
                · refine Fin.lastCases ?_ (fun i => ?_) r
                  · simpa using Nat.lt_succ_of_le hx.1.2
                  · simpa using hx.2.1 i
                · rw [Fin.sum_univ_castSucc]
                  simp only [Fin.snoc_castSucc, Fin.snoc_last]
                  rw [hx.2.2, hx.1.1]
              · intro t _
                ext r
                refine Fin.lastCases ?_ (fun i => ?_) r
                · simp
                · simp [Fin.init]
              · intro x hx
                simp only [Finset.mem_sigma, Finset.mem_filter, Finset.mem_antidiagonal,
                  S_prev] at hx
                refine Sigma.ext ?_ (heq_of_eq (by ext i; simp [Fin.init]))
                exact Prod.ext (by simp [Fin.init, hx.2.2]) (by simp)
              · intro t _
                rw [Fin.prod_univ_castSucc]; rfl
          rw [hpow_expand p k] at hk_ne ⊢
          refine val.v_sum_ge _ _ (fun t ht ht_ne => ?_) hk_ne
          have hsum_t : Finset.univ.sum t = k := (Finset.mem_filter.mp ht).2
          have hprod_val : ∀ (s : Finset (Fin p)),
              (s.prod fun r => kummerTerm p u (t r)) ≠ 0 →
              δ * ((s.sum t : ℕ) : ℝ) ≤ val.v (s.prod fun r => kummerTerm p u (t r)) := by
            intro s
            induction s using Finset.induction_on with
            | empty => intro _; simp [val.hone]
            | @insert a s ha ihs =>
              intro hne_ins
              rw [Finset.prod_insert ha] at hne_ins ⊢
              have ha_ne : kummerTerm p u (t a) ≠ 0 := left_ne_zero_of_mul hne_ins
              have hs_ne : (s.prod fun r => kummerTerm p u (t r)) ≠ 0 := right_ne_zero_of_mul hne_ins
              rw [val.hmul ha_ne hs_ne, Finset.sum_insert ha, Nat.cast_add, mul_add]
              linarith [kummerTerm_val_ge val hvp hu0 (t a) ha_ne, ihs hs_ne]
          have h1 := hprod_val Finset.univ ht_ne
          rw [hsum_t] at h1
          have hle_k : ((N + 1 : ℕ) : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk_ge
          linarith [mul_le_mul_of_nonneg_left hle_k hδ.le]
        have hne_aeval : aeval u R ≠ 0 := hR_eval ▸ sub_ne_zero.mpr hne
        rw [hR_eval, aeval_eq_sum_range]
        rw [aeval_eq_sum_range] at hne_aeval
        refine val.v_sum_ge _ _ (fun k hk hk_ne => ?_) hne_aeval
        simpa [Algebra.smul_def] using hterm_R k hk (by simpa [Algebra.smul_def] using hk_ne)
    have hwp : w ^ p = 1 + u := by
      by_contra hne
      set B : ℝ := val.v (w ^ p - (1 + u)) + 1
      obtain ⟨N₁, hN₁⟩ := hw_lim B
      obtain ⟨N₂, hN₂⟩ := exists_nat_gt (max (B / δ) 0)
      let N : ℕ := max N₁ N₂
      have h1 : w ^ p ≠ S N ^ p → B ≤ val.v (w ^ p - S N ^ p) := by
        intro hwS
        have hw_ne : w ≠ S N := fun h => hwS (by rw [h])
        have hfactor : w ^ p - S N ^ p = (w - S N) *
            (Finset.range p).sum (fun r => w ^ r * (S N) ^ (p - 1 - r)) := by
          rw [mul_comm, geom_sum₂_mul]
        have hprod_ne : (w - S N) *
            (Finset.range p).sum (fun r => w ^ r * (S N) ^ (p - 1 - r)) ≠ 0 := by
          rw [← hfactor]; exact sub_ne_zero.mpr hwS
        have hsum_ne : (Finset.range p).sum (fun r => w ^ r * (S N) ^ (p - 1 - r)) ≠ 0 :=
          right_ne_zero_of_mul hprod_ne
        have hsum_int : val.IsIntegral
            ((Finset.range p).sum (fun r => w ^ r * (S N) ^ (p - 1 - r))) :=
          val.isIntegral_sum _ _ (fun r _ =>
            val.isIntegral_mul (val.isIntegral_pow hw_int r)
              (val.isIntegral_pow (kummerPartialSum_isIntegral val hvp hu0 hdisc N) _))
        rw [hfactor, val.hmul (sub_ne_zero.mpr hw_ne) hsum_ne]
        linarith [hN₁ N (le_max_left _ _) hw_ne, hsum_int hsum_ne]
      have h2 : S N ^ p ≠ 1 + u → B ≤ val.v (S N ^ p - (1 + u)) := by
        intro hSp
        have herr := hS_pow_err N hSp
        have hB2 : B ≤ δ * ((N + 1 : ℕ) : ℝ) := by
          have hlt1 : B / δ < (N₂ : ℝ) := lt_of_le_of_lt (le_max_left _ _) hN₂
          have hle2 : (N₂ : ℝ) ≤ ((N + 1 : ℕ) : ℝ) := by
            exact_mod_cast (show N₂ ≤ N + 1 by omega)
          exact ((div_lt_iff₀ hδ).mp (lt_of_lt_of_le hlt1 hle2)).le.trans (by ring_nf; rfl)
        linarith
      have hB_le : B ≤ val.v (w ^ p - (1 + u)) := by
        by_cases hwS : w ^ p = S N ^ p
        · rw [hwS] at hne ⊢; exact h2 hne
        · by_cases hSp : S N ^ p = 1 + u
          · rw [← hSp]; exact h1 (hSp.symm ▸ hne)
          · have hrew : (w ^ p - S N ^ p) + (S N ^ p - (1 + u)) = w ^ p - (1 + u) := by ring
            have hu' := val.hultra (sub_ne_zero.mpr hwS) (sub_ne_zero.mpr hSp)
              (by rw [hrew]; exact sub_ne_zero.mpr hne)
            rw [hrew] at hu'
            exact le_trans (le_min (h1 hwS) (h2 hSp)) hu'
      dsimp [B] at hB_le
      linarith
    have hw_ne1 : w ≠ 1 := by
      intro h1; subst h1; rw [one_pow] at hwp
      exact hu0 (by linear_combination hwp.symm)
    have hv_w1 : val.v (w - 1) = val.v u - 1 := by
      have hpK_ne : (p : K') ≠ 0 := Nat.cast_ne_zero.mpr hp.ne_zero
      have hterm1 : kummerTerm p u 1 = u / (p : K') := by
        dsimp [kummerTerm]; rw [kummerCoeff_one p]; push_cast; ring
      have hterm1_ne : kummerTerm p u 1 ≠ 0 := by rw [hterm1]; exact div_ne_zero hu0 hpK_ne
      have hterm1_val : val.v (kummerTerm p u 1) = val.v u - 1 := by
        rw [hterm1, val.v_div hu0 hpK_ne, hvp]
      have hleg_strict : ∀ j : ℕ, 1 ≤ j → (p - 1) * padicFactVal p j ≤ j - 1 := by
        intro j hj
        unfold padicFactVal
        have hleg_eq := Nat.sub_one_mul_factorization_factorial (n := j) hp
        have hsum_pos : 1 ≤ (Nat.digits p j).sum := by
          have hne_nil : Nat.digits p j ≠ [] := Nat.digits_ne_nil_iff_ne_zero.mpr (by omega)
          have hlast : (Nat.digits p j).getLast hne_nil ≠ 0 :=
            Nat.getLast_digit_ne_zero p (by omega)
          have hle := List.le_sum_of_mem (List.getLast_mem hne_nil)
          omega
        omega
      have hterm_strict : ∀ j : ℕ, 2 ≤ j → kummerTerm p u j ≠ 0 →
          val.v u - 1 < val.v (kummerTerm p u j) := by
        intro j hj hne_j
        dsimp [kummerTerm] at hne_j ⊢
        have hc_ne : ((kummerCoeff p j : ℚ) : K') ≠ 0 := left_ne_zero_of_mul hne_j
        have hu_pow : u ^ j ≠ 0 := pow_ne_zero j hu0
        rw [val.hmul hc_ne hu_pow, val.v_pow hu0 j]
        have hden_K : ((p : K') ^ j * (j.factorial : K')) ≠ 0 :=
          mul_ne_zero (pow_ne_zero j hpK_ne) (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero j))
        have hcast : ((kummerCoeff p j : ℚ) : K') =
            ((kummerNumInt p j : ℤ) : K') / ((p : K') ^ j * (j.factorial : K')) := by
          dsimp [kummerCoeff]; push_cast; rfl
        rw [hcast] at hc_ne ⊢
        have hnum_ne : ((kummerNumInt p j : ℤ) : K') ≠ 0 := by
          intro h0; rw [h0, zero_div] at hc_ne; exact hc_ne rfl
        rw [val.v_div hnum_ne hden_K]
        have hnum_ge : 0 ≤ val.v ((kummerNumInt p j : ℤ) : K') :=
          val_intCast_nonneg val (kummerNumInt p j) hnum_ne
        have hden_val : val.v ((p : K') ^ j * (j.factorial : K')) =
            (j : ℝ) + (padicFactVal p j : ℝ) := by
          rw [val.hmul (pow_ne_zero j hpK_ne) (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero j)),
              val.v_pow hpK_ne, hvp, mul_one,
              val_natCast_eq_factorization_exact val hvp j.factorial (Nat.factorial_ne_zero j)]
          rfl
        have hls : ((p - 1 : ℕ) : ℝ) * (padicFactVal p j : ℝ) ≤ ((j - 1 : ℕ) : ℝ) := by
          exact_mod_cast hleg_strict j (by omega)
        have hp1 : (1 : ℝ) < (p : ℝ) := by exact_mod_cast hp.one_lt
        have hp_sub : (0 : ℝ) < (p : ℝ) - 1 := sub_pos.mpr hp1
        have hcast_p : ((p - 1 : ℕ) : ℝ) = (p : ℝ) - 1 := by simpa using Nat.cast_sub (R := ℝ) hp.one_lt.le
        have hcast_j : ((j - 1 : ℕ) : ℝ) = (j : ℝ) - 1 := by simpa using Nat.cast_sub (R := ℝ) (show 1 ≤ j by omega)
        rw [hcast_p, hcast_j] at hls
        have hpad_le : (padicFactVal p j : ℝ) ≤ ((j : ℝ) - 1) / ((p : ℝ) - 1) :=
          (le_div_iff₀' hp_sub).mpr hls
        have hbound : (j : ℝ) + (padicFactVal p j : ℝ) ≤
            ((p : ℝ) / ((p : ℝ) - 1)) * (j : ℝ) - 1 / ((p : ℝ) - 1) := by
          have hid : (j : ℝ) + ((j : ℝ) - 1) / ((p : ℝ) - 1) =
              ((p : ℝ) / ((p : ℝ) - 1)) * (j : ℝ) - 1 / ((p : ℝ) - 1) := by
            field_simp [hp_sub.ne']; ring
          linarith
        have hfrac_id : (p : ℝ) / ((p : ℝ) - 1) - 1 / ((p : ℝ) - 1) = 1 := by
          field_simp [hp_sub.ne']
        have hj_gt1 : (1 : ℝ) < (j : ℝ) := by exact_mod_cast (show 1 < j by omega)
        have hδ_gt : δ < δ * (j : ℝ) := by nlinarith
        rw [hden_val]
        dsimp [δ] at hδ_gt
        linarith
      obtain ⟨N₀, hN₀⟩ := hw_lim (val.v u)
      let N : ℕ := max N₀ 1
      have hS1 : S 1 - 1 = kummerTerm p u 1 := by
        dsimp [S, kummerPartialSum]
        rw [Finset.sum_range_succ, Finset.sum_range_one]
        have h0 : kummerTerm p u 0 = 1 := by simp [kummerTerm, kummerCoeff_zero]
        rw [h0]; ring
      have hSN_sub_S1 : S N - S 1 = (Finset.Ico 2 (N + 1)).sum (kummerTerm p u) := by
        dsimp [S, kummerPartialSum]
        have hsplit : Finset.range (N + 1) = Finset.range 2 ∪ Finset.Ico 2 (N + 1) := by
          ext j; simp only [Finset.mem_range, Finset.mem_union, Finset.mem_Ico]; omega
        have hdisj : Disjoint (Finset.range 2) (Finset.Ico 2 (N + 1)) := by
          rw [Finset.disjoint_left]; intro j hj1 hj2
          rw [Finset.mem_range] at hj1; rw [Finset.mem_Ico] at hj2; omega
        rw [hsplit, Finset.sum_union hdisj, add_sub_cancel_left]
      set err : K' := (S N - S 1) + (w - S N)
      have hrew : w - 1 = kummerTerm p u 1 + err := by dsimp [err]; rw [← hS1]; ring
      by_cases herr0 : err = 0
      · rw [hrew, herr0, add_zero, hterm1_val]
      · have herr_gt : val.v u - 1 < val.v err := by
          have htail_gt : S N - S 1 ≠ 0 → val.v u - 1 < val.v (S N - S 1) := by
            intro hne_t
            rw [hSN_sub_S1] at hne_t ⊢
            classical
            let nz := (Finset.Ico 2 (N + 1)).filter (fun j => kummerTerm p u j ≠ 0)
            have hnz_ne : nz.Nonempty := by
              by_contra hE
              apply hne_t
              refine Finset.sum_eq_zero (fun j hj => ?_)
              by_contra hkj
              exact hE ⟨j, Finset.mem_filter.mpr ⟨hj, hkj⟩⟩
            obtain ⟨j₀, hj₀_mem, hj₀_min⟩ :=
              nz.exists_min_image (fun j => val.v (kummerTerm p u j)) hnz_ne
            have hj₀_ge : 2 ≤ j₀ := (Finset.mem_Ico.mp (Finset.mem_filter.mp hj₀_mem).1).1
            have hj₀_ne : kummerTerm p u j₀ ≠ 0 := (Finset.mem_filter.mp hj₀_mem).2
            have hmin_le : val.v (kummerTerm p u j₀) ≤
                val.v ((Finset.Ico 2 (N + 1)).sum (kummerTerm p u)) :=
              val.v_sum_ge _ _ (fun j hj hkj => hj₀_min j (Finset.mem_filter.mpr ⟨hj, hkj⟩)) hne_t
            exact lt_of_lt_of_le (hterm_strict j₀ hj₀_ge hj₀_ne) hmin_le
          have hrem_gt : w - S N ≠ 0 → val.v u - 1 < val.v (w - S N) := fun hne_r => by
            linarith [hN₀ N (le_max_left _ _) (sub_ne_zero.mp hne_r)]
          by_cases h1 : S N - S 1 = 0
          · rw [show err = w - S N by dsimp [err]; rw [h1, zero_add]] at herr0 ⊢
            exact hrem_gt herr0
          · by_cases h2 : w - S N = 0
            · rw [show err = S N - S 1 by dsimp [err]; rw [h2, add_zero]] at herr0 ⊢
              exact htail_gt herr0
            · exact lt_of_lt_of_le (lt_min (htail_gt h1) (hrem_gt h2)) (val.hultra h1 h2 herr0)
        have hlt : val.v (kummerTerm p u 1) < val.v err := by rwa [hterm1_val]
        have hres := val.toAdditiveValuation.val_add_eq_left_of_lt hterm1_ne herr0 hlt
        rw [hrew, hres.2, hterm1_val]
    exact ⟨w, hwp, hw_int, fun h => (hu0 h).elim, fun _ => ⟨hw_ne1, hv_w1⟩⟩

/-- **Exact Kummer Metric Distortion & Uniqueness on `{w | v(w - 1) > 1 / (p - 1)}`:** -/
theorem kummer_pth_root_dist_and_unique {p : ℕ} [Fact p.Prime]
    (hvp : val.v (p : K') = 1)
    {w₁ w₂ : K'}
    (hw₁ : w₁ ≠ 1 → 1 / ((p : ℝ) - 1) < val.v (w₁ - 1))
    (hw₂ : w₂ ≠ 1 → 1 / ((p : ℝ) - 1) < val.v (w₂ - 1)) :
    (w₁ ≠ w₂ → w₁ ^ p ≠ w₂ ^ p ∧ val.v (w₁ ^ p - w₂ ^ p) = 1 + val.v (w₁ - w₂)) ∧
    (w₁ ^ p = w₂ ^ p → w₁ = w₂) := by
  have hp : p.Prime := Fact.out
  have hp1 : (1 : ℝ) < (p : ℝ) := by exact_mod_cast hp.one_lt
  have hp_sub : (0 : ℝ) < (p : ℝ) - 1 := sub_pos.mpr hp1
  have hinv_pos : (0 : ℝ) < 1 / ((p : ℝ) - 1) := one_div_pos.mpr hp_sub
  have hw₂_unit : w₂ ≠ 0 ∧ val.v w₂ = 0 := by
    by_cases h2 : w₂ = 1
    · subst h2; exact ⟨one_ne_zero, val.hone⟩
    · have hlt : val.v (1 : K') < val.v (w₂ - 1) := by rw [val.hone]; linarith [hw₂ h2]
      have hres := val.toAdditiveValuation.val_add_eq_left_of_lt one_ne_zero (sub_ne_zero.mpr h2) hlt
      have hrew : (1 : K') + (w₂ - 1) = w₂ := by ring
      rw [hrew, val.hone] at hres
      exact hres
  have hdist : w₁ ≠ w₂ → w₁ ^ p ≠ w₂ ^ p ∧ val.v (w₁ ^ p - w₂ ^ p) = 1 + val.v (w₁ - w₂) := by
    intro hne
    have hd_gt : 1 / ((p : ℝ) - 1) < val.v (w₁ - w₂) := by
      by_cases h1 : w₁ = 1
      · subst h1
        have h2 : w₂ ≠ 1 := Ne.symm hne
        have hrew : (1 : K') - w₂ = -(w₂ - 1) := by ring
        rw [hrew, val.hneg]; exact hw₂ h2
      · by_cases h2 : w₂ = 1
        · subst h2; exact hw₁ h1
        · have hrew : (w₁ - 1) + -(w₂ - 1) = w₁ - w₂ := by ring
          have hu := val.hultra (sub_ne_zero.mpr h1) (neg_ne_zero.mpr (sub_ne_zero.mpr h2))
            (by rw [hrew]; exact sub_ne_zero.mpr hne)
          rw [hrew, val.hneg] at hu
          exact lt_of_lt_of_le (lt_min (hw₁ h1) (hw₂ h2)) hu
    let ε : K' := (w₁ - w₂) / w₂
    have hε_ne : ε ≠ 0 := div_ne_zero (sub_ne_zero.mpr hne) hw₂_unit.1
    have hε_val : val.v ε = val.v (w₁ - w₂) := by
      dsimp [ε]; rw [val.v_div (sub_ne_zero.mpr hne) hw₂_unit.1, hw₂_unit.2, sub_zero]
    have hε_gt : 1 / ((p : ℝ) - 1) < val.v ε := hε_val ▸ hd_gt
    have hε_pos : 0 < val.v ε := lt_trans hinv_pos hε_gt
    have hw1_eq : w₁ = w₂ * (1 + ε) := by dsimp [ε]; field_simp [hw₂_unit.1]; ring
    have hpow_diff : w₁ ^ p - w₂ ^ p = w₂ ^ p * ((1 + ε) ^ p - 1) := by rw [hw1_eq, mul_pow]; ring
    have hbinom : (1 + ε) ^ p - 1 =
        (Finset.Ico 1 (p + 1)).sum (fun k => ((p.choose k : ℕ) : K') * ε ^ k) := by
      rw [add_comm, add_pow]
      have hsplit : Finset.range (p + 1) = insert 0 (Finset.Ico 1 (p + 1)) := by
        ext k; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Ico]; omega
      rw [hsplit, Finset.sum_insert (by simp)]
      simp only [pow_zero, one_pow, mul_one, Nat.choose_zero_right, Nat.cast_one, add_sub_cancel_left]
      refine Finset.sum_congr rfl (fun k _ => by ring)
    have h1_mem : (1 : ℕ) ∈ Finset.Ico 1 (p + 1) :=
      Finset.mem_Ico.mpr ⟨le_rfl, by have := hp.two_le; omega⟩
    have hpK_ne : (p : K') ≠ 0 := Nat.cast_ne_zero.mpr hp.ne_zero
    have h1_ne : ((p.choose 1 : ℕ) : K') * ε ^ 1 ≠ 0 := by
      rw [Nat.choose_one_right, pow_one]; exact mul_ne_zero hpK_ne hε_ne
    have h1_val : val.v (((p.choose 1 : ℕ) : K') * ε ^ 1) = 1 + val.v ε := by
      rw [Nat.choose_one_right, pow_one, val.hmul hpK_ne hε_ne, hvp]
    have hstrict : ∀ k ∈ Finset.Ico 1 (p + 1), k ≠ 1 →
        ((p.choose k : ℕ) : K') * ε ^ k ≠ 0 →
        val.v (((p.choose 1 : ℕ) : K') * ε ^ 1) < val.v (((p.choose k : ℕ) : K') * ε ^ k) := by
      intro k hk hk1 hk_ne
      rw [h1_val]
      have hk_ge : 2 ≤ k := by have := (Finset.mem_Ico.mp hk).1; omega
      have hk_le : k ≤ p := by have := (Finset.mem_Ico.mp hk).2; omega
      have hc_ne : ((p.choose k : ℕ) : K') ≠ 0 := left_ne_zero_of_mul hk_ne
      rw [val.hmul hc_ne (pow_ne_zero k hε_ne), val.v_pow hε_ne k]
      by_cases hkp : k = p
      · rw [hkp, Nat.choose_self, Nat.cast_one, val.hone, zero_add]
        have hmul_gt : 1 < val.v ε * ((p : ℝ) - 1) := (div_lt_iff₀ hp_sub).mp hε_gt
        linarith
      · have hlt_p : k < p := lt_of_le_of_ne hk_le hkp
        have hdvd : p ∣ p.choose k := by
          have hfac := Nat.choose_mul_factorial_mul_factorial (le_of_lt hlt_p)
          have hp_dvd : p ∣ p.choose k * k.factorial * (p - k).factorial := by
            rw [hfac]; exact Nat.dvd_factorial hp.pos le_rfl
          have hnd1 : ¬ p ∣ (p - k).factorial := by rw [hp.dvd_factorial]; omega
          have hnd2 : ¬ p ∣ k.factorial := by rw [hp.dvd_factorial]; omega
          exact (hp.dvd_mul.mp ((hp.dvd_mul.mp hp_dvd).resolve_right hnd1)).resolve_right hnd2
        obtain ⟨q, hq⟩ := hdvd
        have hq_ne : q ≠ 0 := by intro h0; subst h0; simp at hq; exact hc_ne (by rw [hq]; simp)
        have hc_ge1 : 1 ≤ val.v ((p.choose k : ℕ) : K') := by
          have hcast : ((p.choose k : ℕ) : K') = (p : K') * (q : K') := by exact_mod_cast hq
          rw [hcast, val.hmul hpK_ne (Nat.cast_ne_zero.mpr hq_ne), hvp]
          linarith [val.isIntegral_natCast q (Nat.cast_ne_zero.mpr hq_ne)]
        have hkR : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk_ge
        nlinarith
    have hsum := val.toAdditiveValuation.val_sum_eq_unique_min (Finset.Ico 1 (p + 1))
      (fun k => ((p.choose k : ℕ) : K') * ε ^ k) h1_mem h1_ne hstrict
    rw [← hbinom] at hsum
    have hwp_ne : w₁ ^ p - w₂ ^ p ≠ 0 := by
      rw [hpow_diff]; exact mul_ne_zero (pow_ne_zero p hw₂_unit.1) hsum.1
    refine ⟨sub_ne_zero.mp hwp_ne, ?_⟩
    rw [hpow_diff, val.hmul (pow_ne_zero p hw₂_unit.1) hsum.1, val.v_pow hw₂_unit.1 p,
        hw₂_unit.2, mul_zero, zero_add, hsum.2, h1_val, hε_val]
  exact ⟨hdist, fun hpow => by by_contra hne; exact (hdist hne).1 hpow⟩

/-! ### One-Variable Tate-Algebra Kummer Section on Closed Shrunken Disks (`v1` lines 632--657) -/

/-- Cauchy product of formal power series `f, g : ℕ → K'`. -/
def seriesMul (f g : ℕ → K') (n : ℕ) : K' :=
  (Finset.antidiagonal n).sum (fun ab => f ab.1 * g ab.2)

/-- Formal power-series `k`-th power `f ^ k` (`f : ℕ → K'`). -/
def seriesPow (f : ℕ → K') : ℕ → (ℕ → K')
  | 0 => fun n => if n = 0 then 1 else 0
  | k + 1 => seriesMul (seriesPow f k) f

omit [CharZero K'] in
lemma seriesPow_zero_of_lt {w : ℕ → K'} (hw0 : w 0 = 0) :
    ∀ j n : ℕ, n < j → seriesPow w j n = 0 := by
  intro j
  induction j with
  | zero => intro n hn; omega
  | succ j ih =>
    intro n hn
    dsimp [seriesPow, seriesMul]
    refine Finset.sum_eq_zero (fun ab hab => ?_)
    have hsum : ab.1 + ab.2 = n := Finset.mem_antidiagonal.mp hab
    by_cases hb0 : ab.2 = 0
    · rw [hb0, hw0, mul_zero]
    · rw [ih ab.1 (by omega), zero_mul]

/-- Formal Kummer `e`-th root power series `g(t) = (1 + w(t))^{1/e}` when `w(0) = 0`:
each degree-`n` coefficient is a finite sum over `j ≤ n` (`(w^j)_n = 0` for `j > n`). -/
def kummerSeries (e : ℕ) (w : ℕ → K') (n : ℕ) : K' :=
  (Finset.range (n + 1)).sum (fun j => ((kummerCoeff e j : ℚ) : K') * seriesPow w j n)

omit [CharZero K'] in
lemma kummerSeries_zero (e : ℕ) (w : ℕ → K') : kummerSeries e w 0 = 1 := by
  simp [kummerSeries, kummerCoeff_zero, seriesPow]

omit [CharZero K'] in
/-- Truncation compatibility: if `f` and `P.coeff` agree up to degree `N`, then `seriesPow f m`
and `(P ^ m).coeff` agree up to degree `N`. -/
lemma seriesPow_eq_poly_pow_coeff {f : ℕ → K'} {P : K'[X]} {N : ℕ}
    (hagree : ∀ n ≤ N, f n = P.coeff n) :
    ∀ m n : ℕ, n ≤ N → seriesPow f m n = (P ^ m).coeff n := by
  intro m
  induction m with
  | zero =>
    intro n _
    dsimp [seriesPow]
    rw [pow_zero, Polynomial.coeff_one]
  | succ m ih =>
    intro n hn
    dsimp [seriesPow, seriesMul]
    rw [pow_succ, Polynomial.coeff_mul]
    refine Finset.sum_congr rfl (fun ab hab => ?_)
    have hsum : ab.1 + ab.2 = n := Finset.mem_antidiagonal.mp hab
    rw [ih ab.1 (by omega), hagree ab.2 (by omega)]

/-- **Exact Formal Power-Series Identity `(kummerSeries e w) ^ e = 1 + w` (`v1` line 637):**
For EVERY `e ≥ 1`, EVERY `w : ℕ → K'` with `w 0 = 0`, and EVERY degree `N : ℕ`,
`seriesPow (kummerSeries e w) e N = (if N = 0 then 1 else 0) + w N`! -/
theorem kummerSeries_pow_eq {e : ℕ} (he : 0 < e) {w : ℕ → K'} (hw0 : w 0 = 0) (N : ℕ) :
    seriesPow (kummerSeries e w) e N = (if N = 0 then 1 else 0) + w N := by
  let W : K'[X] := (Finset.range (N + 1)).sum (fun k => C (w k) * X ^ k)
  have hW_coeff : ∀ n ≤ N, w n = W.coeff n := fun n hn => by
    dsimp [W]
    rw [Polynomial.finsetSum_coeff]
    rw [Finset.sum_eq_single n]
    · simp
    · intro k _ hkn; rw [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow]; simp [hkn.symm]
    · intro hnot; exact absurd (Finset.mem_range.mpr (Nat.lt_succ_of_le hn)) hnot
  have hW0 : W.coeff 0 = 0 := by rw [← hW_coeff 0 (Nat.zero_le N), hw0]
  have hW_pow_zero : ∀ j n : ℕ, n < j → (W ^ j).coeff n = 0 := by
    intro j
    induction j with
    | zero => intro n hn; omega
    | succ j ih =>
      intro n hn
      rw [pow_succ, Polynomial.coeff_mul]
      refine Finset.sum_eq_zero (fun ab hab => ?_)
      have hsum : ab.1 + ab.2 = n := Finset.mem_antidiagonal.mp hab
      by_cases hb0 : ab.2 = 0
      · rw [hb0, hW0, mul_zero]
      · rw [ih ab.1 (by omega), zero_mul]
  let G : K'[X] := ((kummerTruncPoly e N).map (Rat.castHom K')).comp W
  have hG_coeff : ∀ n ≤ N, kummerSeries e w n = G.coeff n := by
    intro n hn
    dsimp [G, kummerSeries]
    have hcomp_sum :
        ((kummerTruncPoly e N).map (Rat.castHom K')).comp W =
          (Finset.range (N + 1)).sum (fun j => C ((kummerCoeff e j : ℚ) : K') * W ^ j) := by
      dsimp [kummerTruncPoly]
      rw [Polynomial.map_sum, Polynomial.sum_comp]
      refine Finset.sum_congr rfl (fun j _ => by simp [Polynomial.pow_comp])
    rw [hcomp_sum, Polynomial.finsetSum_coeff]
    have hsplit : Finset.range (N + 1) = Finset.range (n + 1) ∪ Finset.Ico (n + 1) (N + 1) := by
      ext j; simp only [Finset.mem_range, Finset.mem_union, Finset.mem_Ico]; omega
    have hdisj : Disjoint (Finset.range (n + 1)) (Finset.Ico (n + 1) (N + 1)) := by
      rw [Finset.disjoint_left]; intro j hj1 hj2
      rw [Finset.mem_range] at hj1; rw [Finset.mem_Ico] at hj2; omega
    rw [hsplit, Finset.sum_union hdisj]
    have htail : (Finset.Ico (n + 1) (N + 1)).sum
        (fun j => (C ((kummerCoeff e j : ℚ) : K') * W ^ j).coeff n) = 0 := by
      refine Finset.sum_eq_zero (fun j hj => ?_)
      rw [Polynomial.coeff_C_mul, hW_pow_zero j n (Finset.mem_Ico.mp hj).1, mul_zero]
    rw [htail, add_zero]
    refine Finset.sum_congr rfl (fun j _ => ?_)
    rw [Polynomial.coeff_C_mul, seriesPow_eq_poly_pow_coeff hW_coeff j n hn]
  rw [seriesPow_eq_poly_pow_coeff hG_coeff e N le_rfl]
  -- `G ^ e = ((kummerTruncPoly e N) ^ e).map _ |>.comp W = (1 + W) + (R.map _).comp W`.
  let R : ℚ[X] := (kummerTruncPoly e N) ^ e - (1 + X)
  have hpow_eq : (kummerTruncPoly e N) ^ e = (1 + X) + R := by dsimp [R]; ring
  have hGe : G ^ e = (1 + W) + (R.map (Rat.castHom K')).comp W := by
    dsimp [G]
    rw [← Polynomial.pow_comp, ← Polynomial.map_pow, hpow_eq, Polynomial.map_add,
        Polynomial.add_comp, Polynomial.map_add, Polynomial.map_one, Polynomial.map_X,
        Polynomial.add_comp, Polynomial.one_comp, Polynomial.X_comp]
  have hR_comp_zero : ((R.map (Rat.castHom K')).comp W).coeff N = 0 := by
    have hR_sum : (R.map (Rat.castHom K')).comp W =
        (Finset.range ((R.map (Rat.castHom K')).natDegree + 1)).sum
          (fun k => C ((R.map (Rat.castHom K')).coeff k) * W ^ k) := by
      conv_lhs => rw [Polynomial.as_sum_range_C_mul_X_pow (R.map (Rat.castHom K'))]
      rw [Polynomial.sum_comp]
      refine Finset.sum_congr rfl (fun k _ => by simp [Polynomial.pow_comp])
    rw [hR_sum, Polynomial.finsetSum_coeff]
    refine Finset.sum_eq_zero (fun k _ => ?_)
    by_cases hkN : k ≤ N
    · have hRk : R.coeff k = 0 := by
        dsimp [R]; rw [Polynomial.coeff_sub, kummerTruncPoly_pow_coeff he N k hkN, sub_self]
      rw [Polynomial.coeff_C_mul, Polynomial.coeff_map, hRk, map_zero, zero_mul]
    · rw [Polynomial.coeff_C_mul, hW_pow_zero k N (by omega), mul_zero]
  rw [hGe, Polynomial.coeff_add, hR_comp_zero, add_zero, Polynomial.coeff_add,
      Polynomial.coeff_one, ← hW_coeff N le_rfl]

omit [CharZero K'] in
/-- Inductive Gauss-norm lower bound on `seriesPow w j n` when `w 0 = 0` and `‖w‖_ρ ≤ p^{-c}`
(`∀ n ≥ 1, w n ≠ 0 → c ≤ val.v (w n) + n * u_ρ`). -/
lemma seriesPow_gauss_val_ge {w : ℕ → K'} (hw0 : w 0 = 0) {u_ρ c : ℝ}
    (hw_gauss : ∀ n : ℕ, 1 ≤ n → w n ≠ 0 → c ≤ val.v (w n) + (n : ℝ) * u_ρ) :
    ∀ j n : ℕ, seriesPow w j n ≠ 0 →
      (j : ℝ) * c ≤ val.v (seriesPow w j n) + (n : ℝ) * u_ρ := by
  intro j
  induction j with
  | zero =>
    intro n hne
    by_cases hn0 : n = 0
    · subst hn0; simp [seriesPow, val.hone]
    · simp [seriesPow, hn0] at hne
  | succ j ih =>
    intro n hne
    dsimp [seriesPow, seriesMul] at hne ⊢
    have hterm : ∀ ab ∈ Finset.antidiagonal n,
        seriesPow w j ab.1 * w ab.2 ≠ 0 →
        ((j + 1 : ℕ) : ℝ) * c - (n : ℝ) * u_ρ ≤ val.v (seriesPow w j ab.1 * w ab.2) := by
      intro ab hab hmul_ne
      have hsum : ab.1 + ab.2 = n := Finset.mem_antidiagonal.mp hab
      have h1_ne : seriesPow w j ab.1 ≠ 0 := left_ne_zero_of_mul hmul_ne
      have h2_ne : w ab.2 ≠ 0 := right_ne_zero_of_mul hmul_ne
      have hb_ge1 : 1 ≤ ab.2 := by
        by_contra hlt; have hb0 : ab.2 = 0 := by omega
        exact h2_ne (hb0 ▸ hw0)
      rw [val.hmul h1_ne h2_ne]
      have hv1 := ih ab.1 h1_ne
      have hv2 := hw_gauss ab.2 hb_ge1 h2_ne
      have hsumR : (ab.1 : ℝ) + (ab.2 : ℝ) = (n : ℝ) := by exact_mod_cast hsum
      rw [← hsumR]
      push_cast
      linarith
    have hsum_ge := val.v_sum_ge _ _ hterm hne
    linarith

/-- **Gauss-Norm Decay of `kummerSeries p w` on the Closed Shrunken Disk `D_{η ρ}` (`v1` 639--646):**
If `w 0 = 0` and `‖w‖_ρ < 1` (witnessed by `0 < c` with `∀ n ≥ 1, w n ≠ 0 → c ≤ val.v (w n) + n * u_ρ`),
then on the closed shrunken disk `u_shrunk := u_ρ + p / (p - 1)` (`ρ' = η ρ` with `η = p^{-p/(p-1)}`),
EVERY nonzero degree-`n ≥ 1` coefficient of `g := kummerSeries p w` satisfies:
  `(n : ℝ) * min c ((p : ℝ) / ((p : ℝ) - 1)) ≤ val.v (g n) + (n : ℝ) * u_shrunk`
(hence `val.v (g n) + n * u_shrunk → +∞` linearly as `n → ∞`, placing `g` in the Tate algebra `T_{η ρ}`!). -/
theorem kummerSeries_gauss_decay_shrunk {p : ℕ} [Fact p.Prime]
    (hvp : val.v (p : K') = 1)
    {w : ℕ → K'} (hw0 : w 0 = 0) {u_ρ c : ℝ}
    (hw_gauss : ∀ n : ℕ, 1 ≤ n → w n ≠ 0 → c ≤ val.v (w n) + (n : ℝ) * u_ρ)
    (n : ℕ) (_hn : 1 ≤ n) (hne : kummerSeries p w n ≠ 0) :
    let u_shrunk : ℝ := u_ρ + (p : ℝ) / ((p : ℝ) - 1)
    (n : ℝ) * min c ((p : ℝ) / ((p : ℝ) - 1)) ≤
      val.v (kummerSeries p w n) + (n : ℝ) * u_shrunk := by
  intro u_shrunk
  dsimp [kummerSeries] at hne ⊢
  have hterm : ∀ j ∈ Finset.range (n + 1),
      ((kummerCoeff p j : ℚ) : K') * seriesPow w j n ≠ 0 →
      (n : ℝ) * min c ((p : ℝ) / ((p : ℝ) - 1)) - (n : ℝ) * u_shrunk ≤
        val.v (((kummerCoeff p j : ℚ) : K') * seriesPow w j n) := by
    intro j hj hmul_ne
    have hj_le : j ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
    have hc_ne : ((kummerCoeff p j : ℚ) : K') ≠ 0 := left_ne_zero_of_mul hmul_ne
    have hw_ne : seriesPow w j n ≠ 0 := right_ne_zero_of_mul hmul_ne
    rw [val.hmul hc_ne hw_ne]
    have hv_c := kummerCoeff_val_ge val hvp j hc_ne
    have hv_w := seriesPow_gauss_val_ge val hw0 hw_gauss j n hw_ne
    set m : ℝ := min c ((p : ℝ) / ((p : ℝ) - 1))
    have hm1 : m ≤ c := min_le_left _ _
    have hm2 : m ≤ (p : ℝ) / ((p : ℝ) - 1) := min_le_right _ _
    have hj_nn : (0 : ℝ) ≤ (j : ℝ) := Nat.cast_nonneg j
    have hnj_nn : (0 : ℝ) ≤ (n : ℝ) - (j : ℝ) := by
      have : (j : ℝ) ≤ (n : ℝ) := by exact_mod_cast hj_le
      linarith
    have h1 : (j : ℝ) * m ≤ (j : ℝ) * c := mul_le_mul_of_nonneg_left hm1 hj_nn
    have h2 : ((n : ℝ) - (j : ℝ)) * m ≤ ((n : ℝ) - (j : ℝ)) * ((p : ℝ) / ((p : ℝ) - 1)) :=
      mul_le_mul_of_nonneg_left hm2 hnj_nn
    dsimp [u_shrunk]
    linarith
  have hsum_ge := val.v_sum_ge _ _ hterm hne
  linarith

/-- **Tame Tate-Algebra Uniform Gauss-Norm Lower Bound (`v1` line 638, `p ∤ e`, ZERO radius loss `ρ' = ρ`):**
Whenever `Nat.Coprime p e`, `w 0 = 0`, and `∀ n ≥ 1, w n ≠ 0 → c ≤ val.v (w n) + n * u_ρ` (`c > 0`),
every nonzero degree-`n ≥ 1` coefficient of `g := kummerSeries e w` satisfies the uniform lower bound
`c ≤ val.v (g n) + n * u_ρ`. (For full-disk Tate-algebra convergence `val.v (g n) + n * u_ρ → +∞`,
which additionally requires `w` itself to have Tate-algebra weighted tail tending to `+∞`, see
`tame_kummerSeries_tail_tendsto` below.) -/
theorem tame_kummerSeries_gauss_decay {p e : ℕ} [Fact p.Prime]
    (hvp : val.v (p : K') = 1) (hcop : Nat.Coprime p e)
    {w : ℕ → K'} (hw0 : w 0 = 0) {u_ρ c : ℝ} (hc : 0 < c)
    (hw_gauss : ∀ n : ℕ, 1 ≤ n → w n ≠ 0 → c ≤ val.v (w n) + (n : ℝ) * u_ρ)
    (n : ℕ) (hn : 1 ≤ n) (hne : kummerSeries e w n ≠ 0) :
    c ≤ val.v (kummerSeries e w n) + (n : ℝ) * u_ρ := by
  dsimp [kummerSeries] at hne ⊢
  have hterm : ∀ j ∈ Finset.range (n + 1),
      ((kummerCoeff e j : ℚ) : K') * seriesPow w j n ≠ 0 →
      c - (n : ℝ) * u_ρ ≤ val.v (((kummerCoeff e j : ℚ) : K') * seriesPow w j n) := by
    intro j _ hmul_ne
    have hc_ne : ((kummerCoeff e j : ℚ) : K') ≠ 0 := left_ne_zero_of_mul hmul_ne
    have hw_ne : seriesPow w j n ≠ 0 := right_ne_zero_of_mul hmul_ne
    have hj_pos : 1 ≤ j := by
      by_contra h0
      have hj0 : j = 0 := by omega
      subst hj0
      have hn0 : n ≠ 0 := by omega
      simp [seriesPow, hn0] at hw_ne
    rw [val.hmul hc_ne hw_ne]
    have hv_c := tame_kummerCoeff_val_nonneg val hvp hcop j hc_ne
    have hv_w := seriesPow_gauss_val_ge val hw0 hw_gauss j n hw_ne
    have hj1 : (1 : ℝ) ≤ (j : ℝ) := by exact_mod_cast hj_pos
    have hmul : c ≤ (j : ℝ) * c := by nlinarith
    linarith
  linarith [val.v_sum_ge _ _ hterm hne]

omit [CharZero K'] in
/-- Inductive Tate-algebra tail bound for `seriesPow w (j + 1) n`:
if `w 0 = 0`, `w` has positive Gauss margin `c > 0` on `D_ρ`, and `val.v (w k) + k * u_ρ ≥ B`
for all `k ≥ M` with `w k ≠ 0`, then for all `j : ℕ` and `n ≥ (j + 1) * M` with
`seriesPow w (j + 1) n ≠ 0`, `B ≤ val.v (seriesPow w (j + 1) n) + n * u_ρ`. -/
lemma seriesPow_tail_val_ge {w : ℕ → K'} (hw0 : w 0 = 0) {u_ρ c B : ℝ} (hc : 0 < c)
    (hw_gauss : ∀ n : ℕ, 1 ≤ n → w n ≠ 0 → c ≤ val.v (w n) + (n : ℝ) * u_ρ)
    {M : ℕ} (hM : ∀ n : ℕ, M ≤ n → w n ≠ 0 → B ≤ val.v (w n) + (n : ℝ) * u_ρ) :
    ∀ j n : ℕ, (j + 1) * M ≤ n → seriesPow w (j + 1) n ≠ 0 →
      B ≤ val.v (seriesPow w (j + 1) n) + (n : ℝ) * u_ρ := by
  intro j
  induction j with
  | zero =>
    intro n hn hne
    have h1 : seriesPow w 1 n = w n := by
      dsimp [seriesPow, seriesMul]
      rw [Finset.sum_eq_single (0, n)]
      · simp
      · intro ab hab hab0
        have hsum : ab.1 + ab.2 = n := Finset.mem_antidiagonal.mp hab
        have ha : ab.1 ≠ 0 := by
          intro h0; apply hab0; ext <;> [exact h0; omega]
        simp [ha]
      · intro hnot; exact absurd (Finset.mem_antidiagonal.mpr (zero_add n)) hnot
    rw [h1] at hne ⊢
    exact hM n (by simpa using hn) hne
  | succ j ih =>
    intro n hn hne
    rw [seriesPow] at hne ⊢
    dsimp only [seriesMul] at hne ⊢
    have hterm : ∀ ab ∈ Finset.antidiagonal n,
        seriesPow w (j + 1) ab.1 * w ab.2 ≠ 0 →
        B - (n : ℝ) * u_ρ ≤ val.v (seriesPow w (j + 1) ab.1 * w ab.2) := by
      intro ab hab hmul_ne
      have hsum : ab.1 + ab.2 = n := Finset.mem_antidiagonal.mp hab
      have h1_ne : seriesPow w (j + 1) ab.1 ≠ 0 := left_ne_zero_of_mul hmul_ne
      have h2_ne : w ab.2 ≠ 0 := right_ne_zero_of_mul hmul_ne
      have hb_ge1 : 1 ≤ ab.2 := by
        by_contra hlt; have hb0 : ab.2 = 0 := by omega
        exact h2_ne (hb0 ▸ hw0)
      rw [val.hmul h1_ne h2_ne]
      have hsumR : (ab.1 : ℝ) + (ab.2 : ℝ) = (n : ℝ) := by exact_mod_cast hsum
      by_cases hbM : M ≤ ab.2
      · have hv1 := seriesPow_gauss_val_ge val hw0 hw_gauss (j + 1) ab.1 h1_ne
        have hv2 := hM ab.2 hbM h2_ne
        have hjc : (0 : ℝ) ≤ ((j + 1 : ℕ) : ℝ) * c := by positivity
        rw [← hsumR]; linarith
      · have haM : (j + 1) * M ≤ ab.1 := by
          have : ab.2 < M := Nat.lt_of_not_le hbM
          nlinarith
        have hv1 := ih ab.1 haM h1_ne
        have hv2 := hw_gauss ab.2 hb_ge1 h2_ne
        rw [← hsumR]; linarith
    linarith [val.v_sum_ge _ _ hterm hne]

/-- **Tame Full-Disk Tate-Algebra Coefficient Tail Convergence (`v1` line 638, `p ∤ e`, ZERO radius loss `ρ' = ρ`):**
Whenever `Nat.Coprime p e`, `w 0 = 0`, `w` has positive Gauss margin `c > 0` on `D_ρ`, AND `w` lies
in the Tate algebra `T_ρ` (weighted tail `val.v (w n) + n * u_ρ → +∞` on nonzero terms), then
`g := kummerSeries e w` also has coefficient weighted tail `val.v (g n) + n * u_ρ → +∞` on the FULL
closed disk `D_ρ` (no radius shrinkage; explicit evaluation below is exported for the wild `e = p` case). -/
theorem tame_kummerSeries_tail_tendsto {p e : ℕ} [Fact p.Prime]
    (hvp : val.v (p : K') = 1) (hcop : Nat.Coprime p e)
    {w : ℕ → K'} (hw0 : w 0 = 0) {u_ρ c : ℝ} (hc : 0 < c)
    (hw_gauss : ∀ n : ℕ, 1 ≤ n → w n ≠ 0 → c ≤ val.v (w n) + (n : ℝ) * u_ρ)
    (hw_tail : ∀ B : ℝ, ∃ M : ℕ, ∀ n : ℕ, M ≤ n → w n ≠ 0 → B ≤ val.v (w n) + (n : ℝ) * u_ρ) :
    ∀ B : ℝ, ∃ N : ℕ, ∀ n : ℕ, N ≤ n → kummerSeries e w n ≠ 0 →
      B ≤ val.v (kummerSeries e w n) + (n : ℝ) * u_ρ := by
  intro B
  obtain ⟨J, hJ⟩ := exists_nat_gt (B / c)
  have hJc : B ≤ (J : ℝ) * c := by
    have := (div_lt_iff₀ hc).mp hJ
    linarith
  obtain ⟨M, hM⟩ := hw_tail B
  refine ⟨max 1 (J * M), fun n hn hne => ?_⟩
  have hn1 : 1 ≤ n := le_trans (le_max_left _ _) hn
  have hnJM : J * M ≤ n := le_trans (le_max_right _ _) hn
  dsimp [kummerSeries] at hne ⊢
  have hterm : ∀ j ∈ Finset.range (n + 1),
      ((kummerCoeff e j : ℚ) : K') * seriesPow w j n ≠ 0 →
      B - (n : ℝ) * u_ρ ≤ val.v (((kummerCoeff e j : ℚ) : K') * seriesPow w j n) := by
    intro j _ hmul_ne
    have hc_ne : ((kummerCoeff e j : ℚ) : K') ≠ 0 := left_ne_zero_of_mul hmul_ne
    have hw_ne : seriesPow w j n ≠ 0 := right_ne_zero_of_mul hmul_ne
    have hj_pos : 1 ≤ j := by
      by_contra h0
      have hj0 : j = 0 := by omega
      subst hj0
      have hn0 : n ≠ 0 := by omega
      simp [seriesPow, hn0] at hw_ne
    rw [val.hmul hc_ne hw_ne]
    have hv_c := tame_kummerCoeff_val_nonneg val hvp hcop j hc_ne
    by_cases hjJ : J ≤ j
    · have hv_w := seriesPow_gauss_val_ge val hw0 hw_gauss j n hw_ne
      have hjR : (J : ℝ) ≤ (j : ℝ) := by exact_mod_cast hjJ
      have : (J : ℝ) * c ≤ (j : ℝ) * c := mul_le_mul_of_nonneg_right hjR hc.le
      linarith
    · have hj_le : j ≤ J := Nat.le_of_lt (Nat.lt_of_not_le hjJ)
      have hj_eq : j = (j - 1) + 1 := by omega
      have hnjM : ((j - 1) + 1) * M ≤ n := by
        rw [← hj_eq]
        exact le_trans (Nat.mul_le_mul_right M hj_le) hnJM
      have hw_ne' : seriesPow w ((j - 1) + 1) n ≠ 0 := by rwa [← hj_eq]
      have hv_w := seriesPow_tail_val_ge val hw0 hc hw_gauss hM (j - 1) n hnjM hw_ne'
      rw [← hj_eq] at hv_w
      linarith
  linarith [val.v_sum_ge _ _ hterm hne]

/-- **Evaluation of a Convergent Tate-Algebra Series on the Closed Shrunken Disk `D_{η ρ}` (`v1` 632--657):**
Given `w : ℕ → K'` with `w 0 = 0` and strict Gauss-norm decay on `D_ρ` (`∀ n ≥ 1, w n ≠ 0 → c ≤ val.v (w n) + n * u_ρ`,
`0 < c`), on the entire closed shrunken disk `D_{η ρ}` (`t = 0 ∨ u_ρ + p / (p - 1) ≤ val.v t`),
BOTH `w(t) = ∑ w_n t^n` AND the Tate-algebra section `g(t) = ∑ (kummerSeries p w)_n t^n` converge
in `K'`, producing functions `wEval, gEval : K' → K'` satisfying:
1. Normalization at zero: `wEval 0 = 0` and `gEval 0 = 1`;
2. Exact `p`-th power identity on the entire closed shrunken disk: `(gEval t) ^ p = 1 + wEval t`;
3. Strict threshold bound `gEval t ≠ 1 → 1 / (p - 1) < val.v (gEval t - 1)` on `D_{η ρ}` (strictly
   stronger than being a `1`-unit);
4. Same-presentation uniqueness (`v1` lines 652--657): for the same normalized input `1 + wEval t`,
   any other `p`-th root section `s : K' → K'` satisfying `s t ^ p = 1 + wEval t` and the strict
   threshold `s t ≠ 1 → 1 / (p - 1) < val.v (s t - 1)` MUST satisfy `s t = gEval t` at EVERY point
   `t ∈ D_{η ρ}` (note: gluing across DIFFERENT local trivializations/presentations on a
   connected overlap remains a separate geometric step). -/
theorem exists_kummer_tate_section_on_shrunk_disk {p : ℕ} [Fact p.Prime]
    (hComp : val.IsComplete)
    (hvp : val.v (p : K') = 1)
    {w : ℕ → K'} (hw0 : w 0 = 0) {u_ρ c : ℝ} (hc : 0 < c)
    (hw_gauss : ∀ n : ℕ, 1 ≤ n → w n ≠ 0 → c ≤ val.v (w n) + (n : ℝ) * u_ρ) :
    let u_shrunk : ℝ := u_ρ + (p : ℝ) / ((p : ℝ) - 1)
    let OnDisk : K' → Prop := fun t => t = 0 ∨ u_shrunk ≤ val.v t
    ∃ (wEval gEval : K' → K'),
      wEval 0 = 0 ∧
      gEval 0 = 1 ∧
      (∀ t : K', OnDisk t →
        (∀ B : ℝ, ∃ N : ℕ, ∀ n : ℕ, N ≤ n →
          wEval t ≠ (Finset.range (n + 1)).sum (fun k => w k * t ^ k) →
          B ≤ val.v (wEval t - (Finset.range (n + 1)).sum (fun k => w k * t ^ k))) ∧
        (∀ B : ℝ, ∃ N : ℕ, ∀ n : ℕ, N ≤ n →
          gEval t ≠ (Finset.range (n + 1)).sum (fun k => kummerSeries p w k * t ^ k) →
          B ≤ val.v (gEval t - (Finset.range (n + 1)).sum (fun k => kummerSeries p w k * t ^ k))) ∧
        (gEval t) ^ p = 1 + wEval t ∧
        (gEval t ≠ 1 → 1 / ((p : ℝ) - 1) < val.v (gEval t - 1)) ∧
        (∀ s : K', s ^ p = 1 + wEval t →
          (s ≠ 1 → 1 / ((p : ℝ) - 1) < val.v (s - 1)) → s = gEval t)) := by
  intro u_shrunk OnDisk
  have hp : p.Prime := Fact.out
  have hp1 : (1 : ℝ) < (p : ℝ) := by exact_mod_cast hp.one_lt
  have hp_sub : (0 : ℝ) < (p : ℝ) - 1 := sub_pos.mpr hp1
  have hpp_pos : (0 : ℝ) < (p : ℝ) / ((p : ℝ) - 1) := div_pos (by linarith) hp_sub
  set γ : ℝ := min c ((p : ℝ) / ((p : ℝ) - 1))
  have hγ : 0 < γ := lt_min hc hpp_pos
  -- Pointwise convergence helper for any `t` on `OnDisk t`.
  have hpt : ∀ t : K', OnDisk t →
      ∃ (wt gt : K'),
        (t = 0 → wt = 0 ∧ gt = 1) ∧
        (∀ B : ℝ, ∃ N : ℕ, ∀ n : ℕ, N ≤ n →
          wt ≠ (Finset.range (n + 1)).sum (fun k => w k * t ^ k) →
          B ≤ val.v (wt - (Finset.range (n + 1)).sum (fun k => w k * t ^ k))) ∧
        (∀ B : ℝ, ∃ N : ℕ, ∀ n : ℕ, N ≤ n →
          gt ≠ (Finset.range (n + 1)).sum (fun k => kummerSeries p w k * t ^ k) →
          B ≤ val.v (gt - (Finset.range (n + 1)).sum (fun k => kummerSeries p w k * t ^ k))) ∧
        gt ^ p = 1 + wt ∧
        (gt ≠ 1 → 1 / ((p : ℝ) - 1) < val.v (gt - 1)) := by
    intro t ht
    by_cases ht0 : t = 0
    · subst ht0
      refine ⟨0, 1, fun _ => ⟨rfl, rfl⟩, ?_, ?_, by simp, fun h => (h rfl).elim⟩
      · intro B; refine ⟨0, fun n _ hne => ?_⟩
        exfalso; apply hne
        symm
        refine Finset.sum_eq_zero (fun k _ => ?_)
        cases k with
        | zero => simp [hw0]
        | succ k => simp [zero_pow (Nat.succ_ne_zero k)]
      · intro B; refine ⟨0, fun n _ hne => ?_⟩
        exfalso; apply hne
        symm
        rw [Finset.sum_eq_single 0]
        · simp [kummerSeries_zero]
        · intro k _ hk0; simp [zero_pow hk0]
        · intro h0; exact absurd (Finset.mem_range.mpr (Nat.succ_pos n)) h0
    · have ht_val : u_shrunk ≤ val.v t := ht.resolve_left ht0
      -- Term bounds for `w k * t ^ k` (`≥ c + k * p/(p-1)`) and `g k * t ^ k` (`≥ k * γ`).
      have hw_term : ∀ k : ℕ, 1 ≤ k → w k * t ^ k ≠ 0 →
          c + (k : ℝ) * ((p : ℝ) / ((p : ℝ) - 1)) ≤ val.v (w k * t ^ k) := by
        intro k hk hne
        have hwk : w k ≠ 0 := left_ne_zero_of_mul hne
        rw [val.hmul hwk (pow_ne_zero k ht0), val.v_pow ht0 k]
        have h1 := hw_gauss k hk hwk
        have hk_nn : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k
        have h2 : (k : ℝ) * u_shrunk ≤ (k : ℝ) * val.v t := mul_le_mul_of_nonneg_left ht_val hk_nn
        dsimp [u_shrunk] at h2
        linarith
      have hg_term : ∀ k : ℕ, 1 ≤ k → kummerSeries p w k * t ^ k ≠ 0 →
          (k : ℝ) * γ ≤ val.v (kummerSeries p w k * t ^ k) := by
        intro k hk hne
        have hgk : kummerSeries p w k ≠ 0 := left_ne_zero_of_mul hne
        rw [val.hmul hgk (pow_ne_zero k ht0), val.v_pow ht0 k]
        have h1 := kummerSeries_gauss_decay_shrunk val hvp hw0 hw_gauss k hk hgk
        have hk_nn : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k
        have h2 : (k : ℝ) * u_shrunk ≤ (k : ℝ) * val.v t := mul_le_mul_of_nonneg_left ht_val hk_nn
        linarith
      let Sw : ℕ → K' := fun N => (Finset.range (N + 1)).sum (fun k => w k * t ^ k)
      let Sg : ℕ → K' := fun N => (Finset.range (N + 1)).sum (fun k => kummerSeries p w k * t ^ k)
      have hSw_fast : ∀ B : ℝ, ∃ N : ℕ, ∀ n : ℕ, N ≤ n → Sw (n + 1) ≠ Sw n →
          B ≤ val.v (Sw (n + 1) - Sw n) := by
        intro B
        obtain ⟨N, hN⟩ := exists_nat_gt (max ((B - c) / ((p : ℝ) / ((p : ℝ) - 1))) 0)
        refine ⟨N, fun n hn hne => ?_⟩
        have hdiff : Sw (n + 1) - Sw n = w (n + 1) * t ^ (n + 1) := by
          dsimp [Sw]; rw [Finset.sum_range_succ, add_sub_cancel_left]
        have hne' : w (n + 1) * t ^ (n + 1) ≠ 0 := hdiff ▸ sub_ne_zero.mpr hne
        rw [hdiff]
        have h1 := hw_term (n + 1) (Nat.succ_pos n) hne'
        have h2 : (B - c) / ((p : ℝ) / ((p : ℝ) - 1)) < ((n + 1 : ℕ) : ℝ) :=
          lt_of_lt_of_le (lt_of_le_of_lt (le_max_left _ _) hN) (by exact_mod_cast (show N ≤ n + 1 by omega))
        have h3 := (div_lt_iff₀ hpp_pos).mp h2
        linarith
      have hSg_fast : ∀ B : ℝ, ∃ N : ℕ, ∀ n : ℕ, N ≤ n → Sg (n + 1) ≠ Sg n →
          B ≤ val.v (Sg (n + 1) - Sg n) := by
        intro B
        obtain ⟨N, hN⟩ := exists_nat_gt (max (B / γ) 0)
        refine ⟨N, fun n hn hne => ?_⟩
        have hdiff : Sg (n + 1) - Sg n = kummerSeries p w (n + 1) * t ^ (n + 1) := by
          dsimp [Sg]; rw [Finset.sum_range_succ, add_sub_cancel_left]
        have hne' : kummerSeries p w (n + 1) * t ^ (n + 1) ≠ 0 := hdiff ▸ sub_ne_zero.mpr hne
        rw [hdiff]
        have h1 := hg_term (n + 1) (Nat.succ_pos n) hne'
        have h2 : B / γ < ((n + 1 : ℕ) : ℝ) :=
          lt_of_lt_of_le (lt_of_le_of_lt (le_max_left _ _) hN) (by exact_mod_cast (show N ≤ n + 1 by omega))
        have h3 := (div_lt_iff₀ hγ).mp h2
        linarith
      obtain ⟨wt, hwt_lim⟩ := hComp Sw hSw_fast
      obtain ⟨gt, hgt_lim⟩ := hComp Sg hSg_fast
      -- Step A: `wt` lies on the Kummer disk (`wt = 0 ∨ p/(p-1) < val.v wt`), since every term
      -- `w k * t ^ k` (`k ≥ 1`) has valuation `≥ c + p/(p-1) > p/(p-1)`.
      have hwt_disk : wt = 0 ∨ (p : ℝ) / ((p : ℝ) - 1) < val.v wt := by
        by_cases hwt0 : wt = 0
        · exact Or.inl hwt0
        · right
          have hSw0 : Sw 0 = 0 := by simp [Sw, hw0]
          have hstep : ∀ n : ℕ, Sw (n + 1) ≠ Sw n →
              c + (p : ℝ) / ((p : ℝ) - 1) ≤ val.v (Sw (n + 1) - Sw n) := by
            intro n hne
            have hdiff : Sw (n + 1) - Sw n = w (n + 1) * t ^ (n + 1) := by
              dsimp [Sw]; rw [Finset.sum_range_succ, add_sub_cancel_left]
            have hne' : w (n + 1) * t ^ (n + 1) ≠ 0 := hdiff ▸ sub_ne_zero.mpr hne
            rw [hdiff]
            have h1 := hw_term (n + 1) (Nat.succ_pos n) hne'
            have hn1 : (1 : ℝ) ≤ ((n + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos n
            nlinarith
          have hge := val.val_sub_limit_ge hstep hwt_lim hSw0 (by simpa using hwt0)
          rw [sub_zero] at hge
          linarith
      -- Step B: `gt ^ p = 1 + wt` directly from `kummerSeries_pow_eq`!
      have hSg_int : ∀ N : ℕ, val.IsIntegral (Sg N) := fun N =>
        val.isIntegral_sum _ _ (fun k _ hne => by
          by_cases hk0 : k = 0
          · subst hk0; simp [kummerSeries_zero, val.hone]
          · have h1 := hg_term k (Nat.pos_of_ne_zero hk0) hne
            have : (0 : ℝ) ≤ (k : ℝ) * γ := by positivity
            linarith)
      have hgt_int : val.IsIntegral gt := by
        intro hgt0
        obtain ⟨N, hN⟩ := hgt_lim 0
        by_cases hEq : gt = Sg N
        · rw [hEq]; exact hSg_int N (hEq ▸ hgt0)
        · have hrew : gt = (gt - Sg N) + Sg N := by ring
          rw [hrew]
          exact val.isIntegral_add (fun _ => hN N le_rfl hEq) (hSg_int N) (hrew ▸ hgt0)
      have hSg_pow_err : ∀ N : ℕ, Sg N ^ p ≠ 1 + Sw N →
          ((N + 1 : ℕ) : ℝ) * γ ≤ val.v (Sg N ^ p - (1 + Sw N)) := by
        intro N hne
        -- Let `G_N : K'[X] := ∑_{k ≤ N} C (kummerSeries p w k) * X^k`.
        -- By `kummerSeries_pow_eq`, `(G_N ^ p).coeff k = (if k = 0 then 1 else 0) + w k` for ALL `k ≤ N`!
        let G_N : K'[X] := (Finset.range (N + 1)).sum (fun k => C (kummerSeries p w k) * X ^ k)
        let W_N : K'[X] := (Finset.range (N + 1)).sum (fun k => C (w k) * X ^ k)
        have hGN_coeff : ∀ k ≤ N, kummerSeries p w k = G_N.coeff k := fun k hk => by
          dsimp [G_N]; rw [Polynomial.finsetSum_coeff, Finset.sum_eq_single k]
          · simp
          · intro j _ hjk; rw [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow]; simp [hjk.symm]
          · intro h0; exact absurd (Finset.mem_range.mpr (Nat.lt_succ_of_le hk)) h0
        have hWN_coeff : ∀ k ≤ N, w k = W_N.coeff k := fun k hk => by
          dsimp [W_N]; rw [Polynomial.finsetSum_coeff, Finset.sum_eq_single k]
          · simp
          · intro j _ hjk; rw [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow]; simp [hjk.symm]
          · intro h0; exact absurd (Finset.mem_range.mpr (Nat.lt_succ_of_le hk)) h0
        let R_N : K'[X] := G_N ^ p - (1 + W_N)
        have hSg_eval : Sg N = G_N.eval t := by
          dsimp [Sg, G_N]; rw [Polynomial.eval_finsetSum]
          refine Finset.sum_congr rfl (fun k _ => by simp)
        have hSw_eval : Sw N = W_N.eval t := by
          dsimp [Sw, W_N]; rw [Polynomial.eval_finsetSum]
          refine Finset.sum_congr rfl (fun k _ => by simp)
        have hRN_eval : Sg N ^ p - (1 + Sw N) = R_N.eval t := by
          dsimp [R_N]; rw [Polynomial.eval_sub, Polynomial.eval_pow, Polynomial.eval_add,
            Polynomial.eval_one, hSg_eval, hSw_eval]
        have hRN_low : ∀ k ≤ N, R_N.coeff k = 0 := fun k hk => by
          dsimp [R_N]
          rw [Polynomial.coeff_sub, Polynomial.coeff_add, Polynomial.coeff_one,
              ← seriesPow_eq_poly_pow_coeff hGN_coeff p k hk,
              kummerSeries_pow_eq hp.pos hw0 k, ← hWN_coeff k hk, sub_self]
        have hRN_hi : ∀ k : ℕ, N + 1 ≤ k → R_N.coeff k = (G_N ^ p).coeff k := fun k hk => by
          dsimp [R_N]
          have h1 : (1 : K'[X]).coeff k = 0 := by
            have hne0 : k ≠ 0 := by omega
            simp [Polynomial.coeff_one, hne0]
          have h2 : W_N.coeff k = 0 := by
            dsimp [W_N]; rw [Polynomial.finsetSum_coeff]
            refine Finset.sum_eq_zero (fun j hj => ?_)
            have hne_jk : j ≠ k := by have := Finset.mem_range.mp hj; omega
            rw [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow]; simp [hne_jk.symm]
          rw [Polynomial.coeff_sub, Polynomial.coeff_add, h1, h2, add_zero, sub_zero]
        -- Bound `val.v ((G_N ^ m).coeff k * t ^ k) ≥ k * γ` by induction on `m`!
        have hGN_pow_val : ∀ (m k : ℕ), (G_N ^ m).coeff k * t ^ k ≠ 0 →
            (k : ℝ) * γ ≤ val.v ((G_N ^ m).coeff k * t ^ k) := by
          intro m
          induction m with
          | zero =>
            intro k hne_k
            by_cases hk0 : k = 0
            · subst hk0; simp [val.hone]
            · simp [pow_zero, Polynomial.coeff_one, hk0] at hne_k
          | succ m ihm =>
            intro k hne_k
            rw [pow_succ, Polynomial.coeff_mul, Finset.sum_mul] at hne_k ⊢
            refine val.v_sum_ge _ _ (fun ab hab hmul_ne => ?_) hne_k
            have hsum : ab.1 + ab.2 = k := Finset.mem_antidiagonal.mp hab
            have hrew : (G_N ^ m).coeff ab.1 * G_N.coeff ab.2 * t ^ k =
                ((G_N ^ m).coeff ab.1 * t ^ ab.1) * (G_N.coeff ab.2 * t ^ ab.2) := by
              rw [← hsum, pow_add]; ring
            rw [hrew] at hmul_ne ⊢
            have h1_ne := left_ne_zero_of_mul hmul_ne
            have h2_ne := right_ne_zero_of_mul hmul_ne
            rw [val.hmul h1_ne h2_ne]
            have hv1 := ihm ab.1 h1_ne
            have hv2 : (ab.2 : ℝ) * γ ≤ val.v (G_N.coeff ab.2 * t ^ ab.2) := by
              by_cases hb0 : ab.2 = 0
              · rw [hb0, ← hGN_coeff 0 (Nat.zero_le N), kummerSeries_zero, pow_zero, mul_one,
                    val.hone]
                simp
              · by_cases hbN : ab.2 ≤ N
                · rw [← hGN_coeff ab.2 hbN] at h2_ne ⊢
                  exact hg_term ab.2 (Nat.pos_of_ne_zero hb0) h2_ne
                · exfalso; apply h2_ne
                  have hG0 : G_N.coeff ab.2 = 0 := by
                    dsimp [G_N]; rw [Polynomial.finsetSum_coeff]
                    refine Finset.sum_eq_zero (fun j hj => ?_)
                    have : j ≠ ab.2 := by have := Finset.mem_range.mp hj; omega
                    rw [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow]; simp [this.symm]
                  rw [hG0, zero_mul]
            have hsumR : (ab.1 : ℝ) + (ab.2 : ℝ) = (k : ℝ) := by exact_mod_cast hsum
            nlinarith
        have hne_ev : R_N.eval t ≠ 0 := hRN_eval ▸ sub_ne_zero.mpr hne
        rw [hRN_eval, Polynomial.eval_eq_sum_range]
        rw [Polynomial.eval_eq_sum_range] at hne_ev
        refine val.v_sum_ge _ _ (fun k _ hk_ne => ?_) hne_ev
        have hk_ge : N + 1 ≤ k := by
          by_contra hlt
          rw [hRN_low k (by omega), zero_mul] at hk_ne; exact hk_ne rfl
        rw [hRN_hi k hk_ge] at hk_ne ⊢
        have hv := hGN_pow_val p k hk_ne
        have hle_k : ((N + 1 : ℕ) : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk_ge
        linarith [mul_le_mul_of_nonneg_right hle_k hγ.le]
      have hgt_pow : gt ^ p = 1 + wt := by
        by_contra hne
        set B : ℝ := val.v (gt ^ p - (1 + wt)) + 1
        obtain ⟨N₁, hN₁⟩ := hgt_lim B
        obtain ⟨N₂, hN₂⟩ := hwt_lim B
        obtain ⟨N₃, hN₃⟩ := exists_nat_gt (max (B / γ) 0)
        let N : ℕ := max N₁ (max N₂ N₃)
        have h1 : gt ^ p ≠ Sg N ^ p → B ≤ val.v (gt ^ p - Sg N ^ p) := by
          intro hgs
          have hg_ne : gt ≠ Sg N := fun h => hgs (by rw [h])
          have hfactor : gt ^ p - Sg N ^ p = (gt - Sg N) *
              (Finset.range p).sum (fun r => gt ^ r * (Sg N) ^ (p - 1 - r)) := by
            rw [mul_comm, geom_sum₂_mul]
          have hprod_ne : (gt - Sg N) *
              (Finset.range p).sum (fun r => gt ^ r * (Sg N) ^ (p - 1 - r)) ≠ 0 := by
            rw [← hfactor]; exact sub_ne_zero.mpr hgs
          have hsum_ne := right_ne_zero_of_mul hprod_ne
          have hsum_int : val.IsIntegral
              ((Finset.range p).sum (fun r => gt ^ r * (Sg N) ^ (p - 1 - r))) :=
            val.isIntegral_sum _ _ (fun r _ =>
              val.isIntegral_mul (val.isIntegral_pow hgt_int r)
                (val.isIntegral_pow (hSg_int N) _))
          rw [hfactor, val.hmul (sub_ne_zero.mpr hg_ne) hsum_ne]
          linarith [hN₁ N (le_max_left _ _) hg_ne, hsum_int hsum_ne]
        have h2 : Sg N ^ p ≠ 1 + Sw N → B ≤ val.v (Sg N ^ p - (1 + Sw N)) := by
          intro hSp
          have herr := hSg_pow_err N hSp
          have h3 : B / γ < ((N + 1 : ℕ) : ℝ) :=
            lt_of_lt_of_le (lt_of_le_of_lt (le_max_left _ _) hN₃)
              (by exact_mod_cast (show N₃ ≤ N + 1 by omega))
          have hB2 := (div_lt_iff₀ hγ).mp h3
          linarith
        have h3 : (1 + Sw N) ≠ (1 + wt) → B ≤ val.v ((1 + Sw N) - (1 + wt)) := by
          intro hSw
          have hw_ne : wt ≠ Sw N := fun h => hSw (by rw [h])
          have hrew : (1 + Sw N) - (1 + wt) = -(wt - Sw N) := by ring
          rw [hrew, val.hneg]
          exact hN₂ N (le_trans (le_max_left _ _) (le_max_right _ _)) hw_ne
        -- Three-step ultrametric triangle: `gt^p - (1+wt) = (gt^p - Sg^p) + (Sg^p - (1+Sw)) + ((1+Sw) - (1+wt))`.
        have hstep12 : gt ^ p ≠ 1 + Sw N → B ≤ val.v (gt ^ p - (1 + Sw N)) := by
          intro h12
          by_cases hA : gt ^ p = Sg N ^ p
          · rw [hA] at h12 ⊢; exact h2 h12
          · by_cases hB : Sg N ^ p = 1 + Sw N
            · rw [← hB]; exact h1 (hB.symm ▸ h12)
            · have hrew : (gt ^ p - Sg N ^ p) + (Sg N ^ p - (1 + Sw N)) = gt ^ p - (1 + Sw N) := by ring
              have hu := val.hultra (sub_ne_zero.mpr hA) (sub_ne_zero.mpr hB)
                (by rw [hrew]; exact sub_ne_zero.mpr h12)
              rw [hrew] at hu
              exact le_trans (le_min (h1 hA) (h2 hB)) hu
        have hB_le : B ≤ val.v (gt ^ p - (1 + wt)) := by
          by_cases h12 : gt ^ p = 1 + Sw N
          · rw [h12] at hne ⊢; exact h3 hne
          · by_cases hC : (1 + Sw N) = (1 + wt)
            · rw [← hC]; exact hstep12 (hC.symm ▸ hne)
            · have hrew : (gt ^ p - (1 + Sw N)) + ((1 + Sw N) - (1 + wt)) = gt ^ p - (1 + wt) := by ring
              have hu := val.hultra (sub_ne_zero.mpr h12) (sub_ne_zero.mpr hC)
                (by rw [hrew]; exact sub_ne_zero.mpr hne)
              rw [hrew] at hu
              exact le_trans (le_min (hstep12 h12) (h3 hC)) hu
        dsimp [B] at hB_le
        linarith
      -- Step C: `gt ≠ 1 → 1 / (p - 1) < val.v (gt - 1)` directly from `hwt_disk` + `gt ^ p = 1 + wt`!
      -- Wait: if `gt` satisfies `gt ^ p = 1 + wt` and `gt ≠ 1`, could `gt` be a DIFFERENT `p`-th root
      -- `ζ * w_pt` with `v(gt - 1) = 1 / (p - 1)`? NO! Check `val.v (gt - 1) > 1 / (p - 1)` DIRECTLY
      -- from the series `Sg N - 1 = ∑_{k=1}^N g_k t^k`!
      -- Wait: for `k ≥ 1`, `val.v (g_k t^k) ≥ k * γ`: what if `c` is very small (`c < 1 / (p - 1)`)?
      -- Even for arbitrarily small `c > 0`, CHECK `val.v (g_k t^k)` using our EXACT `hleg_strict`!
      -- Look: for `1 ≤ j ≤ k`:
      -- `v(kummerCoeff p j) ≥ -(j * p/(p-1) - 1/(p-1))` (from `(p-1) v_p(j!) ≤ j - 1`!!)!
      -- Adding `v(seriesPow w j k) + k * u_shrunk ≥ j * c + k * p/(p-1)`:
      -- `v(kummerCoeff p j * seriesPow w j k * t^k) ≥ j * c + (k - j) * p/(p-1) + 1/(p-1) ≥ c + 1/(p-1) > 1/(p-1)`!!
      -- WHOA!! EVERY SINGLE TERM `g_k t^k` (`k ≥ 1`) HAS VALUATION `≥ c + 1 / (p - 1) > 1 / (p - 1)`!!
      have hgt_unit : gt ≠ 1 → 1 / ((p : ℝ) - 1) < val.v (gt - 1) := by
        intro hgt_ne1
        have hleg_strict : ∀ j : ℕ, 1 ≤ j → (p - 1) * padicFactVal p j ≤ j - 1 := by
          intro j hj
          unfold padicFactVal
          have hleg_eq := Nat.sub_one_mul_factorization_factorial (n := j) hp
          have hsum_pos : 1 ≤ (Nat.digits p j).sum := by
            have hne_nil : Nat.digits p j ≠ [] := Nat.digits_ne_nil_iff_ne_zero.mpr (by omega)
            have hlast : (Nat.digits p j).getLast hne_nil ≠ 0 :=
              Nat.getLast_digit_ne_zero p (by omega)
            have hle := List.le_sum_of_mem (List.getLast_mem hne_nil)
            omega
          omega
        have hk_coeff_strict : ∀ j : ℕ, 1 ≤ j → ((kummerCoeff p j : ℚ) : K') ≠ 0 →
            -((p : ℝ) / ((p : ℝ) - 1)) * (j : ℝ) + 1 / ((p : ℝ) - 1) ≤
              val.v ((kummerCoeff p j : ℚ) : K') := by
          intro j hj hc_ne
          have hpK_ne : (p : K') ≠ 0 := Nat.cast_ne_zero.mpr hp.ne_zero
          have hfac_ne : (j.factorial : K') ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero j)
          have hden_K : ((p : K') ^ j * (j.factorial : K')) ≠ 0 :=
            mul_ne_zero (pow_ne_zero j hpK_ne) hfac_ne
          have hcast : ((kummerCoeff p j : ℚ) : K') =
              ((kummerNumInt p j : ℤ) : K') / ((p : K') ^ j * (j.factorial : K')) := by
            dsimp [kummerCoeff]; push_cast; rfl
          rw [hcast] at hc_ne ⊢
          have hnum_ne : ((kummerNumInt p j : ℤ) : K') ≠ 0 := by
            intro h0; rw [h0, zero_div] at hc_ne; exact hc_ne rfl
          rw [val.v_div hnum_ne hden_K]
          have hnum_ge : 0 ≤ val.v ((kummerNumInt p j : ℤ) : K') :=
            val_intCast_nonneg val (kummerNumInt p j) hnum_ne
          have hden_val : val.v ((p : K') ^ j * (j.factorial : K')) =
              (j : ℝ) + (padicFactVal p j : ℝ) := by
            rw [val.hmul (pow_ne_zero j hpK_ne) hfac_ne, val.v_pow hpK_ne, hvp, mul_one,
                val_natCast_eq_factorization_exact val hvp j.factorial (Nat.factorial_ne_zero j)]
            rfl
          have hls : ((p - 1 : ℕ) : ℝ) * (padicFactVal p j : ℝ) ≤ ((j - 1 : ℕ) : ℝ) := by
            exact_mod_cast hleg_strict j hj
          have hcast_p : ((p - 1 : ℕ) : ℝ) = (p : ℝ) - 1 := by
            simpa using Nat.cast_sub (R := ℝ) hp.one_lt.le
          have hcast_j : ((j - 1 : ℕ) : ℝ) = (j : ℝ) - 1 := by
            simpa using Nat.cast_sub (R := ℝ) hj
          rw [hcast_p, hcast_j] at hls
          have hpad_le : (padicFactVal p j : ℝ) ≤ ((j : ℝ) - 1) / ((p : ℝ) - 1) :=
            (le_div_iff₀' hp_sub).mpr hls
          have hid : (j : ℝ) + ((j : ℝ) - 1) / ((p : ℝ) - 1) =
              ((p : ℝ) / ((p : ℝ) - 1)) * (j : ℝ) - 1 / ((p : ℝ) - 1) := by
            field_simp [hp_sub.ne']; ring
          rw [hden_val]
          linarith
        have hstep_gt : ∀ n : ℕ, Sg (n + 1) ≠ Sg n →
            c + 1 / ((p : ℝ) - 1) ≤ val.v (Sg (n + 1) - Sg n) := by
          intro n hne
          have hdiff : Sg (n + 1) - Sg n = kummerSeries p w (n + 1) * t ^ (n + 1) := by
            dsimp [Sg]; rw [Finset.sum_range_succ, add_sub_cancel_left]
          have hne' : kummerSeries p w (n + 1) * t ^ (n + 1) ≠ 0 := hdiff ▸ sub_ne_zero.mpr hne
          have hgk : kummerSeries p w (n + 1) ≠ 0 := left_ne_zero_of_mul hne'
          rw [hdiff, val.hmul hgk (pow_ne_zero (n + 1) ht0), val.v_pow ht0 (n + 1)]
          have h2 : ((n + 1 : ℕ) : ℝ) * u_shrunk ≤ ((n + 1 : ℕ) : ℝ) * val.v t :=
            mul_le_mul_of_nonneg_left ht_val (Nat.cast_nonneg _)
          have hsum_ge : c + 1 / ((p : ℝ) - 1) - ((n + 1 : ℕ) : ℝ) * u_shrunk ≤
              val.v (kummerSeries p w (n + 1)) := by
            dsimp [kummerSeries] at hgk ⊢
            refine val.v_sum_ge _ _ (fun j hj hmul_ne => ?_) hgk
            have hj_le : j ≤ n + 1 := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
            have hc_ne := left_ne_zero_of_mul hmul_ne
            have hw_ne := right_ne_zero_of_mul hmul_ne
            have hj1 : 1 ≤ j := by
              by_contra h0; have hj0 : j = 0 := by omega
              subst hj0; simp [seriesPow] at hw_ne
            rw [val.hmul hc_ne hw_ne]
            have hvc := hk_coeff_strict j hj1 hc_ne
            have hvw := seriesPow_gauss_val_ge val hw0 hw_gauss j (n + 1) hw_ne
            have hj1R : (1 : ℝ) ≤ (j : ℝ) := by exact_mod_cast hj1
            have hnj_nn : (0 : ℝ) ≤ ((n + 1 : ℕ) : ℝ) - (j : ℝ) := by
              have : (j : ℝ) ≤ ((n + 1 : ℕ) : ℝ) := by exact_mod_cast hj_le
              linarith
            have hc_le : c ≤ (j : ℝ) * c := by nlinarith
            have hpp_nn : 0 ≤ (((n + 1 : ℕ) : ℝ) - (j : ℝ)) * ((p : ℝ) / ((p : ℝ) - 1)) :=
              mul_nonneg hnj_nn hpp_pos.le
            dsimp [u_shrunk]
            linarith
          linarith
        have hSg0 : Sg 0 = 1 := by simp [Sg, kummerSeries_zero]
        have hge := val.val_sub_limit_ge hstep_gt hgt_lim hSg0 hgt_ne1
        linarith
      exact ⟨wt, gt, fun h => (ht0 h).elim, hwt_lim, hgt_lim, hgt_pow, hgt_unit⟩
  classical
  let wEval : K' → K' := fun t => if ht : OnDisk t then (hpt t ht).choose else 0
  let gEval : K' → K' := fun t => if ht : OnDisk t then (hpt t ht).choose_spec.choose else 1
  have h0_disk : OnDisk 0 := Or.inl rfl
  refine ⟨wEval, gEval, ?_, ?_, ?_⟩
  · have hw0_eq : wEval 0 = (hpt 0 h0_disk).choose := by dsimp [wEval]; simp [h0_disk]
    rw [hw0_eq]
    exact ((hpt 0 h0_disk).choose_spec.choose_spec.1 rfl).1
  · have hg0_eq : gEval 0 = (hpt 0 h0_disk).choose_spec.choose := by dsimp [gEval]; simp [h0_disk]
    rw [hg0_eq]
    exact ((hpt 0 h0_disk).choose_spec.choose_spec.1 rfl).2
  · intro t ht
    have hspec := (hpt t ht).choose_spec.choose_spec
    have hw_eq : wEval t = (hpt t ht).choose := by dsimp [wEval]; simp [ht]
    have hg_eq : gEval t = (hpt t ht).choose_spec.choose := by dsimp [gEval]; simp [ht]
    rw [hw_eq, hg_eq]
    refine ⟨hspec.2.1, hspec.2.2.1, hspec.2.2.2.1, hspec.2.2.2.2, ?_⟩
    intro s hs_pow hs_unit
    exact (kummer_pth_root_dist_and_unique val hvp hs_unit hspec.2.2.2.2).2
      (hs_pow.trans hspec.2.2.2.1.symm)

/-! ### Tame Full-Disk Analytic Evaluation (`p ∤ e`, zero radius loss `ρ' = ρ`) & Overlap Gluing (`v1` 626--646) -/

omit [CharZero K'] in
private lemma isIntegral_of_sub_one_pos {w : K'} (hw : w ≠ 1 → 0 < val.v (w - 1)) :
    val.IsIntegral w := by
  intro hw0
  by_cases hw1 : w = 1
  · rw [hw1, val.hone]
  · have hpos : 0 < val.v (w - 1) := hw hw1
    have hrew : (1 : K') + (w - 1) = w := by ring
    have hu := val.hultra one_ne_zero (sub_ne_zero.mpr hw1) (by rw [hrew]; exact hw0)
    rw [hrew, val.hone] at hu
    exact le_trans (le_min le_rfl hpos.le) hu

omit [CharZero K'] in
private lemma val_pow_sub_one_pos {w : K'} (hw : w ≠ 1 → 0 < val.v (w - 1)) :
    ∀ m : ℕ, w ^ m ≠ 1 → 0 < val.v (w ^ m - 1) := by
  intro m hm
  have hw1 : w ≠ 1 := by
    intro h1; rw [h1, one_pow] at hm; exact hm rfl
  have hw_int : val.IsIntegral w := isIntegral_of_sub_one_pos val hw
  have hfactor : w ^ m - 1 = (w - 1) * (Finset.range m).sum (fun i => w ^ i) := by
    have := geom_sum_mul w m
    rw [mul_comm] at this
    exact this.symm
  have hprod_ne : (w - 1) * (Finset.range m).sum (fun i => w ^ i) ≠ 0 :=
    hfactor ▸ sub_ne_zero.mpr hm
  have hsum_ne : (Finset.range m).sum (fun i => w ^ i) ≠ 0 := right_ne_zero_of_mul hprod_ne
  have hsum_int : val.IsIntegral ((Finset.range m).sum (fun i => w ^ i)) :=
    val.isIntegral_sum _ _ (fun i _ => val.isIntegral_pow hw_int i)
  rw [hfactor, val.hmul (sub_ne_zero.mpr hw1) hsum_ne]
  linarith [hw hw1, hsum_int hsum_ne]

omit [CharZero K'] in
private lemma val_mul_sub_one_pos {a b : K'}
    (ha : a ≠ 1 → 0 < val.v (a - 1)) (hb : b ≠ 1 → 0 < val.v (b - 1))
    (hab : a * b ≠ 1) : 0 < val.v (a * b - 1) := by
  have hrew : a * b - 1 = (a - 1) * b + (b - 1) := by ring
  by_cases ha1 : a = 1
  · rw [ha1, one_mul] at hab ⊢; exact hb hab
  · by_cases hb1 : b = 1
    · rw [hb1, mul_one] at hab ⊢; exact ha hab
    · have hb0 : b ≠ 0 := by
        intro h0; rw [h0, zero_sub, val.hneg, val.hone] at hb
        exact lt_irrefl 0 (hb (by norm_num))
      have hb_int : 0 ≤ val.v b := isIntegral_of_sub_one_pos val hb hb0
      have h1_ne : (a - 1) * b ≠ 0 := mul_ne_zero (sub_ne_zero.mpr ha1) hb0
      have h1_pos : 0 < val.v ((a - 1) * b) := by
        rw [val.hmul (sub_ne_zero.mpr ha1) hb0]; linarith [ha ha1]
      have h2_pos : 0 < val.v (b - 1) := hb hb1
      have hu := val.hultra h1_ne (sub_ne_zero.mpr hb1) (by rw [← hrew]; exact sub_ne_zero.mpr hab)
      rw [← hrew] at hu
      exact lt_of_lt_of_le (lt_min h1_pos h2_pos) hu

omit [CharZero K'] in
private lemma val_inv_sub_one_pos {a : K'} (ha : a ≠ 1 → 0 < val.v (a - 1))
    (ha0 : a ≠ 0) (ha1 : a⁻¹ ≠ 1) : 0 < val.v (a⁻¹ - 1) := by
  have ha_ne1 : a ≠ 1 := fun h => ha1 (by rw [h, inv_one])
  have hva : val.v a = 0 := by
    have hge : 0 ≤ val.v a := isIntegral_of_sub_one_pos val ha ha0
    have hle : val.v a ≤ 0 := by
      have hrew : a + -(a - 1) = (1 : K') := by ring
      have hu := val.hultra ha0 (neg_ne_zero.mpr (sub_ne_zero.mpr ha_ne1))
        (by rw [hrew]; exact one_ne_zero)
      rw [hrew, val.hone, val.hneg] at hu
      have hpos : 0 < val.v (a - 1) := ha ha_ne1
      rcases min_cases (val.v a) (val.v (a - 1)) with ⟨hmin, _⟩ | ⟨hmin, _⟩ <;> linarith
    exact le_antisymm hle hge
  have hrew : a⁻¹ - 1 = -(a - 1) * a⁻¹ := by field_simp [ha0]; ring
  rw [hrew, val.hmul (neg_ne_zero.mpr (sub_ne_zero.mpr ha_ne1)) (inv_ne_zero ha0),
      val.hneg, val.v_inv ha0, hva]
  linarith [ha ha_ne1]

omit [CharZero K'] in
private lemma val_mul_sub_one_gt_thresh {a b : K'} {θ : ℝ} (hθ : 0 < θ)
    (ha : a ≠ 1 → θ < val.v (a - 1)) (hb : b ≠ 1 → θ < val.v (b - 1))
    (hab : a * b ≠ 1) : θ < val.v (a * b - 1) := by
  have ha' : a ≠ 1 → 0 < val.v (a - 1) := fun h => lt_trans hθ (ha h)
  have hb' : b ≠ 1 → 0 < val.v (b - 1) := fun h => lt_trans hθ (hb h)
  have hrew : a * b - 1 = (a - 1) * b + (b - 1) := by ring
  by_cases ha1 : a = 1
  · rw [ha1, one_mul] at hab ⊢; exact hb hab
  · by_cases hb1 : b = 1
    · rw [hb1, mul_one] at hab ⊢; exact ha hab
    · have hb0 : b ≠ 0 := by
        intro h0; rw [h0, zero_sub, val.hneg, val.hone] at hb'
        exact lt_irrefl 0 (hb' (by norm_num))
      have hb_int : 0 ≤ val.v b := isIntegral_of_sub_one_pos val hb' hb0
      have h1_ne : (a - 1) * b ≠ 0 := mul_ne_zero (sub_ne_zero.mpr ha1) hb0
      have h1_gt : θ < val.v ((a - 1) * b) := by
        rw [val.hmul (sub_ne_zero.mpr ha1) hb0]; linarith [ha ha1]
      have h2_gt : θ < val.v (b - 1) := hb hb1
      have hu := val.hultra h1_ne (sub_ne_zero.mpr hb1) (by rw [← hrew]; exact sub_ne_zero.mpr hab)
      rw [← hrew] at hu
      exact lt_of_lt_of_le (lt_min h1_gt h2_gt) hu

omit [CharZero K'] in
private lemma val_inv_sub_one_gt_thresh {a : K'} {θ : ℝ} (hθ : 0 < θ)
    (ha : a ≠ 1 → θ < val.v (a - 1)) (ha0 : a ≠ 0) (ha1 : a⁻¹ ≠ 1) :
    θ < val.v (a⁻¹ - 1) := by
  have ha_ne1 : a ≠ 1 := fun h => ha1 (by rw [h, inv_one])
  have hva : val.v a = 0 := by
    have ha' : a ≠ 1 → 0 < val.v (a - 1) := fun h => lt_trans hθ (ha h)
    have hge : 0 ≤ val.v a := isIntegral_of_sub_one_pos val ha' ha0
    have hle : val.v a ≤ 0 := by
      have hrew : a + -(a - 1) = (1 : K') := by ring
      have hu := val.hultra ha0 (neg_ne_zero.mpr (sub_ne_zero.mpr ha_ne1))
        (by rw [hrew]; exact one_ne_zero)
      rw [hrew, val.hone, val.hneg] at hu
      have hpos : 0 < val.v (a - 1) := ha' ha_ne1
      rcases min_cases (val.v a) (val.v (a - 1)) with ⟨hmin, _⟩ | ⟨hmin, _⟩ <;> linarith
    exact le_antisymm hle hge
  have hrew : a⁻¹ - 1 = -(a - 1) * a⁻¹ := by field_simp [ha0]; ring
  rw [hrew, val.hmul (neg_ne_zero.mpr (sub_ne_zero.mpr ha_ne1)) (inv_ne_zero ha0),
      val.hneg, val.v_inv ha0, hva]
  linarith [ha ha_ne1]

/-- **Tame `e`-th Root Uniqueness (`p ∤ e`, `v1` lines 632--638):**
In characteristic `0` with `val.v (p : K') = 1` and `Nat.Coprime p e` (`0 < e`), any two `1`-units
`w₁, w₂ : K'` (`wᵢ ≠ 1 → 0 < val.v (wᵢ - 1)`) with `w₁ ^ e = w₂ ^ e` MUST satisfy `w₁ = w₂`. -/
theorem tame_eth_root_unique {p e : ℕ} [Fact p.Prime]
    (hvp : val.v (p : K') = 1) (hcop : Nat.Coprime p e) (he : 0 < e)
    {w₁ w₂ : K'}
    (hw₁ : w₁ ≠ 1 → 0 < val.v (w₁ - 1))
    (hw₂ : w₂ ≠ 1 → 0 < val.v (w₂ - 1))
    (hpow : w₁ ^ e = w₂ ^ e) :
    w₁ = w₂ := by
  by_contra hne
  have hfactor : w₁ ^ e - w₂ ^ e =
      (w₁ - w₂) * (Finset.range e).sum (fun r => w₁ ^ r * w₂ ^ (e - 1 - r)) := by
    rw [mul_comm, geom_sum₂_mul]
  have hzero : (w₁ - w₂) * (Finset.range e).sum (fun r => w₁ ^ r * w₂ ^ (e - 1 - r)) = 0 := by
    rw [← hfactor, hpow, sub_self]
  have hS0 : (Finset.range e).sum (fun r => w₁ ^ r * w₂ ^ (e - 1 - r)) = 0 := by
    rcases mul_eq_zero.mp hzero with h1 | h2
    · exact (sub_ne_zero.mpr hne h1).elim
    · exact h2
  -- Write `S = (e : K') + ∑_{r < e} (w₁^r * w₂^(e-1-r) - 1)`.
  let err : ℕ → K' := fun r => w₁ ^ r * w₂ ^ (e - 1 - r) - 1
  have herr_sum : (Finset.range e).sum err = -(e : K') := by
    have hsplit : (Finset.range e).sum err =
        (Finset.range e).sum (fun r => w₁ ^ r * w₂ ^ (e - 1 - r)) -
          (Finset.range e).sum (fun _ => (1 : K')) := by
      dsimp [err]; rw [Finset.sum_sub_distrib]
    rw [hsplit, hS0, Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one, zero_sub]
  have he_ne : (e : K') ≠ 0 := Nat.cast_ne_zero.mpr (Nat.pos_iff_ne_zero.mp he)
  have herr_ne : (Finset.range e).sum err ≠ 0 := by
    rw [herr_sum]; exact neg_ne_zero.mpr he_ne
  have herr_pos : ∀ r ∈ Finset.range e, err r ≠ 0 → 0 < val.v (err r) := by
    intro r _ hr
    dsimp [err] at hr ⊢
    exact val_mul_sub_one_pos val (val_pow_sub_one_pos val hw₁ r)
      (val_pow_sub_one_pos val hw₂ (e - 1 - r)) (sub_ne_zero.mp hr)
  -- Take minimum positive valuation over the nonempty set of nonzero `err r`.
  classical
  let nz := (Finset.range e).filter (fun r => err r ≠ 0)
  have hnz_ne : nz.Nonempty := by
    by_contra hemp
    rw [Finset.not_nonempty_iff_eq_empty] at hemp
    have h0 : (Finset.range e).sum err = 0 := by
      refine Finset.sum_eq_zero (fun r hr => ?_)
      by_contra hrne
      have hmem : r ∈ nz := Finset.mem_filter.mpr ⟨hr, hrne⟩
      rw [hemp] at hmem; exact Finset.notMem_empty r hmem
    exact herr_ne h0
  let ε : ℝ := (nz.image (fun r => val.v (err r))).min' (hnz_ne.image _)
  have hε_pos : 0 < ε := by
    dsimp [ε]
    rw [Finset.lt_min'_iff]
    intro y hy
    rcases Finset.mem_image.mp hy with ⟨r, hr, rfl⟩
    rcases Finset.mem_filter.mp hr with ⟨hr1, hr2⟩
    exact herr_pos r hr1 hr2
  have hε_le : ∀ r ∈ Finset.range e, err r ≠ 0 → ε ≤ val.v (err r) := by
    intro r hr1 hr2
    exact Finset.min'_le _ _ (Finset.mem_image_of_mem _ (Finset.mem_filter.mpr ⟨hr1, hr2⟩))
  have hv_sum := val.v_sum_ge (Finset.range e) err hε_le herr_ne
  rw [herr_sum, val.hneg, val_coprime_eq_zero val hvp e hcop] at hv_sum
  linarith

omit [CharZero K'] in
/-- Finite-truncation polynomial power tail bound: if every nonzero coefficient of `G : K'[X]`
has `0 ≤ val.v (G.coeff i) + i * u_ρ`, and every nonzero coefficient of degree `i ≥ M` has
`B ≤ val.v (G.coeff i) + i * u_ρ`, then for every `m ≥ 1` and `k ≥ m * M`, every nonzero
degree-`k` coefficient of `G ^ m` has `B ≤ val.v ((G ^ m).coeff k) + k * u_ρ`. -/
private lemma poly_pow_coeff_tail_ge {G : K'[X]} {u_ρ B : ℝ} {M : ℕ}
    (hG_nn : ∀ i : ℕ, G.coeff i ≠ 0 → 0 ≤ val.v (G.coeff i) + (i : ℝ) * u_ρ)
    (hG_tail : ∀ i : ℕ, M ≤ i → G.coeff i ≠ 0 → B ≤ val.v (G.coeff i) + (i : ℝ) * u_ρ) :
    ∀ m k : ℕ, (m + 1) * M ≤ k → (G ^ (m + 1)).coeff k ≠ 0 →
      B ≤ val.v ((G ^ (m + 1)).coeff k) + (k : ℝ) * u_ρ := by
  have hG_pow_nn : ∀ m k : ℕ, (G ^ m).coeff k ≠ 0 →
      0 ≤ val.v ((G ^ m).coeff k) + (k : ℝ) * u_ρ := by
    intro m
    induction m with
    | zero =>
      intro k hk
      rw [pow_zero, Polynomial.coeff_one] at hk ⊢
      by_cases hk0 : k = 0
      · subst hk0; simp [val.hone]
      · simp [hk0] at hk
    | succ m ih =>
      intro k hk
      rw [pow_succ, Polynomial.coeff_mul] at hk ⊢
      have hterm : ∀ ab ∈ Finset.antidiagonal k,
          (G ^ m).coeff ab.1 * G.coeff ab.2 ≠ 0 →
          -((k : ℝ) * u_ρ) ≤ val.v ((G ^ m).coeff ab.1 * G.coeff ab.2) := by
        intro ab hab hne
        have hsum : ab.1 + ab.2 = k := Finset.mem_antidiagonal.mp hab
        have h1 := left_ne_zero_of_mul hne
        have h2 := right_ne_zero_of_mul hne
        rw [val.hmul h1 h2]
        have hv1 := ih ab.1 h1
        have hv2 := hG_nn ab.2 h2
        have hsumR : (ab.1 : ℝ) + (ab.2 : ℝ) = (k : ℝ) := by exact_mod_cast hsum
        rw [← hsumR]; linarith
      linarith [val.v_sum_ge _ _ hterm hk]
  intro m
  induction m with
  | zero =>
    intro k hk hne
    rw [zero_add, pow_one] at hne ⊢
    exact hG_tail k (by simpa using hk) hne
  | succ m ih =>
    intro k hk hne
    rw [pow_succ, Polynomial.coeff_mul] at hne ⊢
    have hterm : ∀ ab ∈ Finset.antidiagonal k,
        (G ^ (m + 1)).coeff ab.1 * G.coeff ab.2 ≠ 0 →
        B - (k : ℝ) * u_ρ ≤ val.v ((G ^ (m + 1)).coeff ab.1 * G.coeff ab.2) := by
      intro ab hab hmul_ne
      have hsum : ab.1 + ab.2 = k := Finset.mem_antidiagonal.mp hab
      have h1 := left_ne_zero_of_mul hmul_ne
      have h2 := right_ne_zero_of_mul hmul_ne
      rw [val.hmul h1 h2]
      have hsumR : (ab.1 : ℝ) + (ab.2 : ℝ) = (k : ℝ) := by exact_mod_cast hsum
      by_cases hbM : M ≤ ab.2
      · have hv1 := hG_pow_nn (m + 1) ab.1 h1
        have hv2 := hG_tail ab.2 hbM h2
        rw [← hsumR]; linarith
      · have haM : (m + 1) * M ≤ ab.1 := by
          have : ab.2 < M := Nat.lt_of_not_le hbM
          nlinarith
        have hv1 := ih ab.1 haM h1
        have hv2 := hG_nn ab.2 h2
        rw [← hsumR]; linarith
    linarith [val.v_sum_ge _ _ hterm hne]

/-- **Tame Evaluation of a Convergent Tate-Algebra Kummer Section on the FULL Closed Disk `D_ρ`
(`v1` lines 626--638, `p ∤ e`, ZERO radius loss `ρ' = ρ`):**
Given `Nat.Coprime p e` (`0 < e`), `w : ℕ → K'` with `w 0 = 0`, positive Gauss margin `c > 0`
on `D_ρ`, AND Tate-algebra weighted tail `val.v (w n) + n * u_ρ → +∞`, BOTH `w(t) = ∑ w_n t^n`
AND `g(t) = ∑ (kummerSeries e w)_n t^n` converge on the FULL closed disk `t = 0 ∨ u_ρ ≤ val.v t`,
producing `wEval, gEval : K' → K'` with:
1. `wEval 0 = 0` and `gEval 0 = 1`;
2. Exact `e`-th power identity `(gEval t) ^ e = 1 + wEval t` on ALL of `D_ρ`;
3. `1`-unit bound `gEval t ≠ 1 → 0 < val.v (gEval t - 1)` (with margin `≥ c`);
4. Same-presentation uniqueness: any `s : K'` with `s ^ e = 1 + wEval t` and
   `s ≠ 1 → 0 < val.v (s - 1)` satisfies `s = gEval t`. -/
theorem exists_tame_kummer_tate_section_on_full_disk {p e : ℕ} [Fact p.Prime]
    (hComp : val.IsComplete)
    (hvp : val.v (p : K') = 1) (hcop : Nat.Coprime p e) (he : 0 < e)
    {w : ℕ → K'} (hw0 : w 0 = 0) {u_ρ c : ℝ} (hc : 0 < c)
    (hw_gauss : ∀ n : ℕ, 1 ≤ n → w n ≠ 0 → c ≤ val.v (w n) + (n : ℝ) * u_ρ)
    (hw_tail : ∀ B : ℝ, ∃ M : ℕ, ∀ n : ℕ, M ≤ n → w n ≠ 0 → B ≤ val.v (w n) + (n : ℝ) * u_ρ) :
    let OnFullDisk : K' → Prop := fun t => t = 0 ∨ u_ρ ≤ val.v t
    ∃ (wEval gEval : K' → K'),
      wEval 0 = 0 ∧
      gEval 0 = 1 ∧
      (∀ t : K', OnFullDisk t →
        (∀ B : ℝ, ∃ N : ℕ, ∀ n : ℕ, N ≤ n →
          wEval t ≠ (Finset.range (n + 1)).sum (fun k => w k * t ^ k) →
          B ≤ val.v (wEval t - (Finset.range (n + 1)).sum (fun k => w k * t ^ k))) ∧
        (∀ B : ℝ, ∃ N : ℕ, ∀ n : ℕ, N ≤ n →
          gEval t ≠ (Finset.range (n + 1)).sum (fun k => kummerSeries e w k * t ^ k) →
          B ≤ val.v (gEval t - (Finset.range (n + 1)).sum (fun k => kummerSeries e w k * t ^ k))) ∧
        (gEval t) ^ e = 1 + wEval t ∧
        (gEval t ≠ 1 → c ≤ val.v (gEval t - 1)) ∧
        (∀ s : K', s ^ e = 1 + wEval t →
          (s ≠ 1 → 0 < val.v (s - 1)) → s = gEval t)) := by
  intro OnFullDisk
  have hg_tail := tame_kummerSeries_tail_tendsto val hvp hcop hw0 hc hw_gauss hw_tail
  have hpt : ∀ t : K', OnFullDisk t →
      ∃ (wt gt : K'),
        (t = 0 → wt = 0 ∧ gt = 1) ∧
        (∀ B : ℝ, ∃ N : ℕ, ∀ n : ℕ, N ≤ n →
          wt ≠ (Finset.range (n + 1)).sum (fun k => w k * t ^ k) →
          B ≤ val.v (wt - (Finset.range (n + 1)).sum (fun k => w k * t ^ k))) ∧
        (∀ B : ℝ, ∃ N : ℕ, ∀ n : ℕ, N ≤ n →
          gt ≠ (Finset.range (n + 1)).sum (fun k => kummerSeries e w k * t ^ k) →
          B ≤ val.v (gt - (Finset.range (n + 1)).sum (fun k => kummerSeries e w k * t ^ k))) ∧
        gt ^ e = 1 + wt ∧
        (gt ≠ 1 → c ≤ val.v (gt - 1)) := by
    intro t ht
    by_cases ht0 : t = 0
    · subst ht0
      refine ⟨0, 1, fun _ => ⟨rfl, rfl⟩, ?_, ?_, by simp, fun h => (h rfl).elim⟩
      · intro B; refine ⟨0, fun n _ hne => ?_⟩
        exfalso; apply hne
        symm; refine Finset.sum_eq_zero (fun k _ => ?_)
        by_cases hk0 : k = 0
        · subst hk0; simp [hw0]
        · simp [zero_pow hk0]
      · intro B; refine ⟨0, fun n _ hne => ?_⟩
        exfalso; apply hne
        symm
        rw [Finset.sum_eq_single 0]
        · simp [kummerSeries_zero]
        · intro k _ hk0; simp [zero_pow hk0]
        · intro hnot; exact absurd (Finset.mem_range.mpr (Nat.succ_pos n)) hnot
    · have ht_val : u_ρ ≤ val.v t := ht.resolve_left ht0
      let Sw : ℕ → K' := fun n => (Finset.range (n + 1)).sum (fun k => w k * t ^ k)
      let Sg : ℕ → K' := fun n => (Finset.range (n + 1)).sum (fun k => kummerSeries e w k * t ^ k)
      have hw_cauchy : ∀ B : ℝ, ∃ N : ℕ, ∀ n : ℕ, N ≤ n → Sw (n + 1) ≠ Sw n →
          B ≤ val.v (Sw (n + 1) - Sw n) := by
        intro B
        obtain ⟨M, hM⟩ := hw_tail B
        refine ⟨M, fun n hn hne => ?_⟩
        have hdiff : Sw (n + 1) - Sw n = w (n + 1) * t ^ (n + 1) := by
          dsimp [Sw]; rw [Finset.sum_range_succ, add_sub_cancel_left]
        have hne' : w (n + 1) * t ^ (n + 1) ≠ 0 := hdiff ▸ sub_ne_zero.mpr hne
        have hwk : w (n + 1) ≠ 0 := left_ne_zero_of_mul hne'
        rw [hdiff, val.hmul hwk (pow_ne_zero (n + 1) ht0), val.v_pow ht0 (n + 1)]
        have hv1 := hM (n + 1) (by omega) hwk
        have hv2 : ((n + 1 : ℕ) : ℝ) * u_ρ ≤ ((n + 1 : ℕ) : ℝ) * val.v t :=
          mul_le_mul_of_nonneg_left ht_val (Nat.cast_nonneg _)
        linarith
      have hg_cauchy : ∀ B : ℝ, ∃ N : ℕ, ∀ n : ℕ, N ≤ n → Sg (n + 1) ≠ Sg n →
          B ≤ val.v (Sg (n + 1) - Sg n) := by
        intro B
        obtain ⟨M, hM⟩ := hg_tail B
        refine ⟨M, fun n hn hne => ?_⟩
        have hdiff : Sg (n + 1) - Sg n = kummerSeries e w (n + 1) * t ^ (n + 1) := by
          dsimp [Sg]; rw [Finset.sum_range_succ, add_sub_cancel_left]
        have hne' : kummerSeries e w (n + 1) * t ^ (n + 1) ≠ 0 := hdiff ▸ sub_ne_zero.mpr hne
        have hgk : kummerSeries e w (n + 1) ≠ 0 := left_ne_zero_of_mul hne'
        rw [hdiff, val.hmul hgk (pow_ne_zero (n + 1) ht0), val.v_pow ht0 (n + 1)]
        have hv1 := hM (n + 1) (by omega) hgk
        have hv2 : ((n + 1 : ℕ) : ℝ) * u_ρ ≤ ((n + 1 : ℕ) : ℝ) * val.v t :=
          mul_le_mul_of_nonneg_left ht_val (Nat.cast_nonneg _)
        linarith
      obtain ⟨wt, hwt_lim⟩ := hComp Sw hw_cauchy
      obtain ⟨gt, hgt_lim⟩ := hComp Sg hg_cauchy
      have hSg_int : ∀ n : ℕ, val.IsIntegral (Sg n) := by
        intro n
        refine val.isIntegral_sum _ _ (fun k _ hterm => ?_)
        have hgk : kummerSeries e w k ≠ 0 := left_ne_zero_of_mul hterm
        by_cases hk0 : k = 0
        · subst hk0; simp [kummerSeries_zero, val.hone]
        · rw [val.hmul hgk (pow_ne_zero k ht0), val.v_pow ht0 k]
          have hv1 := tame_kummerSeries_gauss_decay val hvp hcop hw0 hc hw_gauss k (by omega) hgk
          have hv2 : (k : ℝ) * u_ρ ≤ (k : ℝ) * val.v t :=
            mul_le_mul_of_nonneg_left ht_val (Nat.cast_nonneg k)
          linarith
      have hgt_int : val.IsIntegral gt := by
        intro hgt0
        obtain ⟨N, hN⟩ := hgt_lim 0
        by_cases heq : gt = Sg N
        · rw [heq] at hgt0 ⊢; exact hSg_int N hgt0
        · have hdiff := hN N le_rfl heq
          by_cases hSg0 : Sg N = 0
          · rw [hSg0, sub_zero] at hdiff; exact hdiff
          · have hrew : (gt - Sg N) + Sg N = gt := by ring
            have hu := val.hultra (sub_ne_zero.mpr heq) hSg0 (by rw [hrew]; exact hgt0)
            rw [hrew] at hu
            exact le_trans (le_min hdiff (hSg_int N hSg0)) hu
      -- Show `Sg N ^ e - (1 + Sw N) → 0` using `poly_pow_coeff_tail_ge`!
      have hSg_pow_tail : ∀ B : ℝ, ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N →
          Sg N ^ e ≠ 1 + Sw N → B ≤ val.v (Sg N ^ e - (1 + Sw N)) := by
        intro B
        obtain ⟨M, hM⟩ := hg_tail B
        refine ⟨e * M, fun N hN hne => ?_⟩
        let G_N : K'[X] := (Finset.range (N + 1)).sum (fun k => C (kummerSeries e w k) * X ^ k)
        let W_N : K'[X] := (Finset.range (N + 1)).sum (fun k => C (w k) * X ^ k)
        have hGN_eval : G_N.eval t = Sg N := by
          dsimp [G_N, Sg]; rw [Polynomial.eval_finsetSum]
          refine Finset.sum_congr rfl (fun k _ => by simp)
        have hWN_eval : W_N.eval t = Sw N := by
          dsimp [W_N, Sw]; rw [Polynomial.eval_finsetSum]
          refine Finset.sum_congr rfl (fun k _ => by simp)
        have hGN_coeff : ∀ k ≤ N, kummerSeries e w k = G_N.coeff k := fun k hk => by
          dsimp [G_N]; rw [Polynomial.finsetSum_coeff, Finset.sum_eq_single k]
          · simp
          · intro j _ hjk; rw [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow]; simp [hjk.symm]
          · intro hnot; exact absurd (Finset.mem_range.mpr (Nat.lt_succ_of_le hk)) hnot
        have hGN_hi : ∀ k, N < k → G_N.coeff k = 0 := fun k hk => by
          dsimp [G_N]; rw [Polynomial.finsetSum_coeff]
          refine Finset.sum_eq_zero (fun j hj => ?_)
          have : j ≠ k := by have := Finset.mem_range.mp hj; omega
          rw [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow]; simp [this.symm]
        have hWN_coeff : ∀ k ≤ N, w k = W_N.coeff k := fun k hk => by
          dsimp [W_N]; rw [Polynomial.finsetSum_coeff, Finset.sum_eq_single k]
          · simp
          · intro j _ hjk; rw [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow]; simp [hjk.symm]
          · intro hnot; exact absurd (Finset.mem_range.mpr (Nat.lt_succ_of_le hk)) hnot
        let R_N : K'[X] := G_N ^ e - (1 + W_N)
        have hRN_eval : R_N.eval t = Sg N ^ e - (1 + Sw N) := by
          dsimp [R_N]; simp [hGN_eval, hWN_eval]
        have hRN_low : ∀ k ≤ N, R_N.coeff k = 0 := by
          intro k hk
          dsimp [R_N]
          rw [Polynomial.coeff_sub, Polynomial.coeff_add, Polynomial.coeff_one,
              ← seriesPow_eq_poly_pow_coeff hGN_coeff e k hk,
              kummerSeries_pow_eq he hw0 k, ← hWN_coeff k hk, sub_self]
        have hRN_hi : ∀ k, N + 1 ≤ k → R_N.coeff k = (G_N ^ e).coeff k := by
          intro k hk
          dsimp [R_N]
          rw [Polynomial.coeff_sub, Polynomial.coeff_add, Polynomial.coeff_one]
          have hk0 : k ≠ 0 := by omega
          have hW0 : W_N.coeff k = 0 := by
            dsimp [W_N]; rw [Polynomial.finsetSum_coeff]
            refine Finset.sum_eq_zero (fun j hj => ?_)
            have : j ≠ k := by have := Finset.mem_range.mp hj; omega
            rw [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow]; simp [this.symm]
          simp [hk0, hW0]
        have hG_nn : ∀ i : ℕ, G_N.coeff i ≠ 0 → 0 ≤ val.v (G_N.coeff i) + (i : ℝ) * u_ρ := by
          intro i hi
          by_cases hiN : i ≤ N
          · rw [← hGN_coeff i hiN] at hi ⊢
            by_cases hi0 : i = 0
            · subst hi0; simp [kummerSeries_zero, val.hone]
            · linarith [tame_kummerSeries_gauss_decay val hvp hcop hw0 hc hw_gauss i (by omega) hi]
          · exact (hi (hGN_hi i (by omega))).elim
        have hG_tail : ∀ i : ℕ, M ≤ i → G_N.coeff i ≠ 0 →
            B ≤ val.v (G_N.coeff i) + (i : ℝ) * u_ρ := by
          intro i hiM hi
          by_cases hiN : i ≤ N
          · rw [← hGN_coeff i hiN] at hi ⊢
            exact hM i hiM hi
          · exact (hi (hGN_hi i (by omega))).elim
        have hne_ev : R_N.eval t ≠ 0 := hRN_eval ▸ sub_ne_zero.mpr hne
        rw [← hRN_eval, Polynomial.eval_eq_sum_range]
        rw [Polynomial.eval_eq_sum_range] at hne_ev
        refine val.v_sum_ge _ _ (fun k _ hk_ne => ?_) hne_ev
        have hk_ge : N + 1 ≤ k := by
          by_contra hlt
          rw [hRN_low k (by omega), zero_mul] at hk_ne; exact hk_ne rfl
        rw [hRN_hi k hk_ge] at hk_ne ⊢
        have hc_ne : (G_N ^ e).coeff k ≠ 0 := left_ne_zero_of_mul hk_ne
        have he_eq : e = (e - 1) + 1 := by omega
        have hk_em : ((e - 1) + 1) * M ≤ k := by rw [← he_eq]; omega
        have hc_ne' : (G_N ^ ((e - 1) + 1)).coeff k ≠ 0 := by rwa [← he_eq]
        have hv_c := poly_pow_coeff_tail_ge val hG_nn hG_tail (e - 1) k hk_em hc_ne'
        rw [← he_eq] at hv_c
        rw [val.hmul hc_ne (pow_ne_zero k ht0), val.v_pow ht0 k]
        have hv2 : (k : ℝ) * u_ρ ≤ (k : ℝ) * val.v t :=
          mul_le_mul_of_nonneg_left ht_val (Nat.cast_nonneg k)
        linarith
      have hgt_pow : gt ^ e = 1 + wt := by
        by_contra hne
        set B : ℝ := val.v (gt ^ e - (1 + wt)) + 1
        obtain ⟨N₁, hN₁⟩ := hgt_lim B
        obtain ⟨N₂, hN₂⟩ := hwt_lim B
        obtain ⟨N₃, hN₃⟩ := hSg_pow_tail B
        let N : ℕ := max N₁ (max N₂ N₃)
        have h1 : gt ^ e ≠ Sg N ^ e → B ≤ val.v (gt ^ e - Sg N ^ e) := by
          intro hgs
          have hg_ne : gt ≠ Sg N := fun h => hgs (by rw [h])
          have hfactor : gt ^ e - Sg N ^ e = (gt - Sg N) *
              (Finset.range e).sum (fun r => gt ^ r * (Sg N) ^ (e - 1 - r)) := by
            rw [mul_comm, geom_sum₂_mul]
          have hprod_ne : (gt - Sg N) *
              (Finset.range e).sum (fun r => gt ^ r * (Sg N) ^ (e - 1 - r)) ≠ 0 := by
            rw [← hfactor]; exact sub_ne_zero.mpr hgs
          have hsum_ne := right_ne_zero_of_mul hprod_ne
          have hsum_int : val.IsIntegral
              ((Finset.range e).sum (fun r => gt ^ r * (Sg N) ^ (e - 1 - r))) :=
            val.isIntegral_sum _ _ (fun r _ =>
              val.isIntegral_mul (val.isIntegral_pow hgt_int r)
                (val.isIntegral_pow (hSg_int N) _))
          rw [hfactor, val.hmul (sub_ne_zero.mpr hg_ne) hsum_ne]
          linarith [hN₁ N (le_max_left _ _) hg_ne, hsum_int hsum_ne]
        have h2 : Sg N ^ e ≠ 1 + Sw N → B ≤ val.v (Sg N ^ e - (1 + Sw N)) :=
          hN₃ N (le_trans (le_max_right _ _) (le_max_right _ _))
        have h3 : (1 + Sw N) ≠ (1 + wt) → B ≤ val.v ((1 + Sw N) - (1 + wt)) := by
          intro hSw
          have hw_ne : wt ≠ Sw N := fun h => hSw (by rw [h])
          have hrew : (1 + Sw N) - (1 + wt) = -(wt - Sw N) := by ring
          rw [hrew, val.hneg]
          exact hN₂ N (le_trans (le_max_left _ _) (le_max_right _ _)) hw_ne
        have hstep12 : gt ^ e ≠ 1 + Sw N → B ≤ val.v (gt ^ e - (1 + Sw N)) := by
          intro h12
          by_cases hA : gt ^ e = Sg N ^ e
          · rw [hA] at h12 ⊢; exact h2 h12
          · by_cases hB : Sg N ^ e = 1 + Sw N
            · rw [← hB]; exact h1 (hB.symm ▸ h12)
            · have hrew : (gt ^ e - Sg N ^ e) + (Sg N ^ e - (1 + Sw N)) = gt ^ e - (1 + Sw N) := by ring
              have hu := val.hultra (sub_ne_zero.mpr hA) (sub_ne_zero.mpr hB)
                (by rw [hrew]; exact sub_ne_zero.mpr h12)
              rw [hrew] at hu
              exact le_trans (le_min (h1 hA) (h2 hB)) hu
        have hB_le : B ≤ val.v (gt ^ e - (1 + wt)) := by
          by_cases h12 : gt ^ e = 1 + Sw N
          · rw [h12] at hne ⊢; exact h3 hne
          · by_cases hC : (1 + Sw N) = (1 + wt)
            · rw [← hC]; exact hstep12 (hC.symm ▸ hne)
            · have hrew : (gt ^ e - (1 + Sw N)) + ((1 + Sw N) - (1 + wt)) = gt ^ e - (1 + wt) := by ring
              have hu := val.hultra (sub_ne_zero.mpr h12) (sub_ne_zero.mpr hC)
                (by rw [hrew]; exact sub_ne_zero.mpr hne)
              rw [hrew] at hu
              exact le_trans (le_min (hstep12 h12) (h3 hC)) hu
        dsimp [B] at hB_le
        linarith
      have hgt_unit : gt ≠ 1 → c ≤ val.v (gt - 1) := by
        intro hgt_ne1
        have hstep_c : ∀ n : ℕ, Sg (n + 1) ≠ Sg n → c ≤ val.v (Sg (n + 1) - Sg n) := by
          intro n hne
          have hdiff : Sg (n + 1) - Sg n = kummerSeries e w (n + 1) * t ^ (n + 1) := by
            dsimp [Sg]; rw [Finset.sum_range_succ, add_sub_cancel_left]
          have hne' : kummerSeries e w (n + 1) * t ^ (n + 1) ≠ 0 := hdiff ▸ sub_ne_zero.mpr hne
          have hgk : kummerSeries e w (n + 1) ≠ 0 := left_ne_zero_of_mul hne'
          rw [hdiff, val.hmul hgk (pow_ne_zero (n + 1) ht0), val.v_pow ht0 (n + 1)]
          have hv1 := tame_kummerSeries_gauss_decay val hvp hcop hw0 hc hw_gauss (n + 1) (by omega) hgk
          have hv2 : ((n + 1 : ℕ) : ℝ) * u_ρ ≤ ((n + 1 : ℕ) : ℝ) * val.v t :=
            mul_le_mul_of_nonneg_left ht_val (Nat.cast_nonneg _)
          linarith
        have hSg0 : Sg 0 = 1 := by simp [Sg, kummerSeries_zero]
        exact val.val_sub_limit_ge hstep_c hgt_lim hSg0 hgt_ne1
      exact ⟨wt, gt, fun h => (ht0 h).elim, hwt_lim, hgt_lim, hgt_pow, hgt_unit⟩
  classical
  let wEval : K' → K' := fun t => if ht : OnFullDisk t then (hpt t ht).choose else 0
  let gEval : K' → K' := fun t => if ht : OnFullDisk t then (hpt t ht).choose_spec.choose else 1
  have h0_disk : OnFullDisk 0 := Or.inl rfl
  refine ⟨wEval, gEval, ?_, ?_, ?_⟩
  · have hw0_eq : wEval 0 = (hpt 0 h0_disk).choose := by dsimp [wEval]; simp [h0_disk]
    rw [hw0_eq]; exact ((hpt 0 h0_disk).choose_spec.choose_spec.1 rfl).1
  · have hg0_eq : gEval 0 = (hpt 0 h0_disk).choose_spec.choose := by dsimp [gEval]; simp [h0_disk]
    rw [hg0_eq]; exact ((hpt 0 h0_disk).choose_spec.choose_spec.1 rfl).2
  · intro t ht
    have hspec := (hpt t ht).choose_spec.choose_spec
    have hw_eq : wEval t = (hpt t ht).choose := by dsimp [wEval]; simp [ht]
    have hg_eq : gEval t = (hpt t ht).choose_spec.choose := by dsimp [gEval]; simp [ht]
    rw [hw_eq, hg_eq]
    refine ⟨hspec.2.1, hspec.2.2.1, hspec.2.2.2.1, hspec.2.2.2.2, ?_⟩
    intro s hs_pow hs_unit
    exact tame_eth_root_unique val hvp hcop he hs_unit (fun h => lt_of_lt_of_le hc (hspec.2.2.2.2 h))
      (hs_pow.trans hspec.2.2.2.1.symm)

/-- **Gluing Across Different Local Trivializations on an Overlap — Wild Case (`e = p`, `v1` 630--645):**
Suppose TWO DIFFERENT Kummer presentations `y₁^p = F₁(t) = F₁(0)(1 + w₁(t))` and
`y₂^p = F₂(t) = F₂(0)(1 + w₂(t))` are related at a point `t` by a torsor transition coboundary
`u_tr : K' → K'` (`F₂ t = (u_tr t)^p * F₁ t`, `u_tr 0 ≠ 0`, `u_tr t ≠ 0`), their normalized
Kummer sections `g₁, g₂` satisfy `gᵢ^p = 1 + wᵢ`, `gᵢ ≠ 1 → 1 / (p - 1) < val.v (gᵢ - 1)`,
their marked sections `sᵢ t = sᵢ₀ * gᵢ t` satisfy `sᵢ₀^p = Fᵢ 0` and agree at `0` via the
transition map `s₂₀ = u_tr 0 * s₁₀` (`s₁₀ ≠ 0`), AND the normalized transition ratio
`u_tr t / u_tr 0` satisfies the wild threshold `≠ 1 → 1 / (p - 1) < val.v (_ - 1)`.
Then the two sections AGREE under the transition map: **`s₂ t = u_tr t * s₁ t`**! -/
theorem kummer_overlap_gluing_of_transition_wild {p : ℕ} [Fact p.Prime]
    (hvp : val.v (p : K') = 1)
    {F₁₀ F₂₀ s₁₀ s₂₀ g₁ g₂ u₀ u_t : K'}
    (hs₁₀ : s₁₀ ≠ 0) (hu₀ : u₀ ≠ 0) (hu_t : u_t ≠ 0)
    (hs₁_pow : s₁₀ ^ p = F₁₀) (hs₂_pow : s₂₀ ^ p = F₂₀)
    (hzero_compat : s₂₀ = u₀ * s₁₀)
    (hcoboundary : F₂₀ * (g₂ ^ p) = u_t ^ p * (F₁₀ * (g₁ ^ p)))
    (hg₁_unit : g₁ ≠ 1 → 1 / ((p : ℝ) - 1) < val.v (g₁ - 1))
    (hg₂_unit : g₂ ≠ 1 → 1 / ((p : ℝ) - 1) < val.v (g₂ - 1))
    (hu_unit : u_t * u₀⁻¹ ≠ 1 → 1 / ((p : ℝ) - 1) < val.v (u_t * u₀⁻¹ - 1)) :
    s₂₀ * g₂ = u_t * (s₁₀ * g₁) := by
  have hp : p.Prime := Fact.out
  have hθ_pos : (0 : ℝ) < 1 / ((p : ℝ) - 1) := by
    have : (1 : ℝ) < (p : ℝ) := by exact_mod_cast hp.one_lt
    positivity
  have hg₁_ne0 : g₁ ≠ 0 := by
    intro h0; rw [h0, zero_sub, val.hneg, val.hone] at hg₁_unit
    have : 1 / ((p : ℝ) - 1) < 0 := hg₁_unit (by norm_num)
    linarith
  let q : K' := g₂ * (g₁⁻¹ * (u_t * u₀⁻¹)⁻¹)
  have hq_pow : q ^ p = 1 := by
    have hs₂₀ : s₂₀ ≠ 0 := by rw [hzero_compat]; exact mul_ne_zero hu₀ hs₁₀
    have hF₁₀ : F₁₀ ≠ 0 := by rw [← hs₁_pow]; exact pow_ne_zero p hs₁₀
    have hF₂₀ : F₂₀ = u₀ ^ p * F₁₀ := by
      rw [← hs₂_pow, hzero_compat, mul_pow, hs₁_pow]
    have hmul : (u₀ ^ p * F₁₀) * g₂ ^ p = (u_t ^ p * F₁₀) * g₁ ^ p := by
      rw [← hF₂₀, hcoboundary]; ring
    have hcancel : u₀ ^ p * g₂ ^ p = u_t ^ p * g₁ ^ p := by
      have : F₁₀ * (u₀ ^ p * g₂ ^ p) = F₁₀ * (u_t ^ p * g₁ ^ p) := by
        calc F₁₀ * (u₀ ^ p * g₂ ^ p) = u₀ ^ p * F₁₀ * g₂ ^ p := by ring
          _ = u_t ^ p * F₁₀ * g₁ ^ p := hmul
          _ = F₁₀ * (u_t ^ p * g₁ ^ p) := by ring
      exact mul_left_cancel₀ hF₁₀ this
    dsimp [q]
    rw [mul_pow, mul_pow, inv_pow, inv_pow, mul_pow, inv_pow]
    have hu₀p : u₀ ^ p ≠ 0 := pow_ne_zero p hu₀
    have hu_tp : u_t ^ p ≠ 0 := pow_ne_zero p hu_t
    have hg₁p : g₁ ^ p ≠ 0 := pow_ne_zero p hg₁_ne0
    field_simp [hu₀p, hu_tp, hg₁p]
    rw [mul_comm (g₂ ^ p) (u₀ ^ p), hcancel, mul_comm]
  have hq_unit : q ≠ 1 → 1 / ((p : ℝ) - 1) < val.v (q - 1) := by
    intro hq1
    have h1 : g₁⁻¹ ≠ 1 → 1 / ((p : ℝ) - 1) < val.v (g₁⁻¹ - 1) :=
      val_inv_sub_one_gt_thresh val hθ_pos hg₁_unit hg₁_ne0
    have h2 : (u_t * u₀⁻¹)⁻¹ ≠ 1 → 1 / ((p : ℝ) - 1) < val.v ((u_t * u₀⁻¹)⁻¹ - 1) :=
      val_inv_sub_one_gt_thresh val hθ_pos hu_unit (mul_ne_zero hu_t (inv_ne_zero hu₀))
    have h12 : g₁⁻¹ * (u_t * u₀⁻¹)⁻¹ ≠ 1 →
        1 / ((p : ℝ) - 1) < val.v (g₁⁻¹ * (u_t * u₀⁻¹)⁻¹ - 1) :=
      val_mul_sub_one_gt_thresh val hθ_pos h1 h2
    exact val_mul_sub_one_gt_thresh val hθ_pos hg₂_unit h12 hq1
  have hq_eq1 : q = 1 :=
    (kummer_pth_root_dist_and_unique val hvp hq_unit (fun h => (h rfl).elim)).2
      (by rw [hq_pow, one_pow])
  rw [hzero_compat]
  dsimp [q] at hq_eq1
  have hrel : g₂ = g₁ * (u_t * u₀⁻¹) := by
    have h1 := congrArg (fun x => x * (g₁ * (u_t * u₀⁻¹))) hq_eq1
    rw [one_mul] at h1
    have hcancel : g₂ * (g₁⁻¹ * (u_t * u₀⁻¹)⁻¹) * (g₁ * (u_t * u₀⁻¹)) = g₂ := by
      field_simp [hg₁_ne0, hu_t, hu₀]
    rw [hcancel] at h1
    exact h1
  rw [hrel]
  field_simp [hu₀]

/-- **Gluing Across Different Local Trivializations on an Overlap — Tame Case (`p ∤ e`, `v1` 630--645):**
Same cocycle-gluing theorem for any `e > 0` coprime to `p`, requiring ONLY the `1`-unit threshold
`≠ 1 → 0 < val.v (_ - 1)` on `g₁, g₂` and `u_t * u₀⁻¹`! -/
theorem kummer_overlap_gluing_of_transition_tame {p e : ℕ} [Fact p.Prime]
    (hvp : val.v (p : K') = 1) (hcop : Nat.Coprime p e) (he : 0 < e)
    {F₁₀ F₂₀ s₁₀ s₂₀ g₁ g₂ u₀ u_t : K'}
    (hs₁₀ : s₁₀ ≠ 0) (hu₀ : u₀ ≠ 0) (hu_t : u_t ≠ 0)
    (hs₁_pow : s₁₀ ^ e = F₁₀) (hs₂_pow : s₂₀ ^ e = F₂₀)
    (hzero_compat : s₂₀ = u₀ * s₁₀)
    (hcoboundary : F₂₀ * (g₂ ^ e) = u_t ^ e * (F₁₀ * (g₁ ^ e)))
    (hg₁_unit : g₁ ≠ 1 → 0 < val.v (g₁ - 1))
    (hg₂_unit : g₂ ≠ 1 → 0 < val.v (g₂ - 1))
    (hu_unit : u_t * u₀⁻¹ ≠ 1 → 0 < val.v (u_t * u₀⁻¹ - 1)) :
    s₂₀ * g₂ = u_t * (s₁₀ * g₁) := by
  have hg₁_ne0 : g₁ ≠ 0 := by
    intro h0; rw [h0, zero_sub, val.hneg, val.hone] at hg₁_unit
    exact lt_irrefl 0 (hg₁_unit (by norm_num))
  let q : K' := g₂ * (g₁⁻¹ * (u_t * u₀⁻¹)⁻¹)
  have hq_pow : q ^ e = 1 := by
    have hF₁₀ : F₁₀ ≠ 0 := by rw [← hs₁_pow]; exact pow_ne_zero e hs₁₀
    have hF₂₀ : F₂₀ = u₀ ^ e * F₁₀ := by
      rw [← hs₂_pow, hzero_compat, mul_pow, hs₁_pow]
    have hmul : (u₀ ^ e * F₁₀) * g₂ ^ e = (u_t ^ e * F₁₀) * g₁ ^ e := by
      rw [← hF₂₀, hcoboundary]; ring
    have hcancel : u₀ ^ e * g₂ ^ e = u_t ^ e * g₁ ^ e := by
      have : F₁₀ * (u₀ ^ e * g₂ ^ e) = F₁₀ * (u_t ^ e * g₁ ^ e) := by
        calc F₁₀ * (u₀ ^ e * g₂ ^ e) = u₀ ^ e * F₁₀ * g₂ ^ e := by ring
          _ = u_t ^ e * F₁₀ * g₁ ^ e := hmul
          _ = F₁₀ * (u_t ^ e * g₁ ^ e) := by ring
      exact mul_left_cancel₀ hF₁₀ this
    dsimp [q]
    rw [mul_pow, mul_pow, inv_pow, inv_pow, mul_pow, inv_pow]
    have hu₀e : u₀ ^ e ≠ 0 := pow_ne_zero e hu₀
    have hu_te : u_t ^ e ≠ 0 := pow_ne_zero e hu_t
    have hg₁e : g₁ ^ e ≠ 0 := pow_ne_zero e hg₁_ne0
    field_simp [hu₀e, hu_te, hg₁e]
    rw [mul_comm (g₂ ^ e) (u₀ ^ e), hcancel, mul_comm]
  have hq_unit : q ≠ 1 → 0 < val.v (q - 1) := by
    intro hq1
    have h1 : g₁⁻¹ ≠ 1 → 0 < val.v (g₁⁻¹ - 1) :=
      val_inv_sub_one_pos val hg₁_unit hg₁_ne0
    have h2 : (u_t * u₀⁻¹)⁻¹ ≠ 1 → 0 < val.v ((u_t * u₀⁻¹)⁻¹ - 1) :=
      val_inv_sub_one_pos val hu_unit (mul_ne_zero hu_t (inv_ne_zero hu₀))
    have h12 : g₁⁻¹ * (u_t * u₀⁻¹)⁻¹ ≠ 1 →
        0 < val.v (g₁⁻¹ * (u_t * u₀⁻¹)⁻¹ - 1) :=
      val_mul_sub_one_pos val h1 h2
    exact val_mul_sub_one_pos val hg₂_unit h12 hq1
  have hq_eq1 : q = 1 :=
    tame_eth_root_unique val hvp hcop he hq_unit (fun h => (h rfl).elim)
      (by rw [hq_pow, one_pow])
  rw [hzero_compat]
  dsimp [q] at hq_eq1
  have hrel : g₂ = g₁ * (u_t * u₀⁻¹) := by
    have h1 := congrArg (fun x => x * (g₁ * (u_t * u₀⁻¹))) hq_eq1
    rw [one_mul] at h1
    have hcancel : g₂ * (g₁⁻¹ * (u_t * u₀⁻¹)⁻¹) * (g₁ * (u_t * u₀⁻¹)) = g₂ := by
      field_simp [hg₁_ne0, hu_t, hu₀]
    rw [hcancel] at h1
    exact h1
  rw [hrel]
  field_simp [hu₀]

/-- **Non-Tautological Analytic Transition-Unit Gluing — Wild Case (`e = p`, `v1` 653--658):**
Instead of assuming a pointwise threshold `hu_unit` on `u_tr t / u₀`, suppose the transition unit
`u_tr(t) = u₀ * (1 + v(t))` is an ACTUAL normalized Tate-algebra unit series on the unshrunk disk
`D_ρ` (`v 0 = 0`, positive Gauss margin `c_v > 0`: `∀ n ≥ 1, v n ≠ 0 → c_v ≤ val.v (v n) + n * u_ρ`).
On the shrunken disk `D_{η ρ}` (`t = 0 ∨ u_ρ + p / (p - 1) ≤ val.v t`), shrinking in `t` by
`p / (p - 1)` AUTOMATICALLY forces `c_v + p / (p - 1) ≤ val.v (vEval t)` (`> 1 / (p - 1)`)
whenever `vEval t ≠ 0`, deriving `hu_unit` and hence `s₂₀ * g₂ = u₀ * (1 + vEval t) * (s₁₀ * g₁)`
with ZERO free pointwise threshold assumption! -/
theorem kummer_overlap_gluing_of_analytic_unit_series_wild {p : ℕ} [Fact p.Prime]
    (hvp : val.v (p : K') = 1)
    {u_ρ c_v : ℝ} (hc_v : 0 < c_v)
    {v : ℕ → K'} (hv0 : v 0 = 0)
    (hv_gauss : ∀ n : ℕ, 1 ≤ n → v n ≠ 0 → c_v ≤ val.v (v n) + (n : ℝ) * u_ρ)
    {t vEval : K'}
    (ht : t = 0 ∨ u_ρ + (p : ℝ) / ((p : ℝ) - 1) ≤ val.v t)
    (hv_lim : ∀ B : ℝ, ∃ N : ℕ, ∀ n : ℕ, N ≤ n →
      vEval ≠ (Finset.range (n + 1)).sum (fun k => v k * t ^ k) →
      B ≤ val.v (vEval - (Finset.range (n + 1)).sum (fun k => v k * t ^ k)))
    {F₁₀ F₂₀ s₁₀ s₂₀ g₁ g₂ u₀ : K'}
    (hs₁₀ : s₁₀ ≠ 0) (hu₀ : u₀ ≠ 0)
    (hs₁_pow : s₁₀ ^ p = F₁₀) (hs₂_pow : s₂₀ ^ p = F₂₀)
    (hzero_compat : s₂₀ = u₀ * s₁₀)
    (hcoboundary : F₂₀ * (g₂ ^ p) = (u₀ * (1 + vEval)) ^ p * (F₁₀ * (g₁ ^ p)))
    (hg₁_unit : g₁ ≠ 1 → 1 / ((p : ℝ) - 1) < val.v (g₁ - 1))
    (hg₂_unit : g₂ ≠ 1 → 1 / ((p : ℝ) - 1) < val.v (g₂ - 1)) :
    s₂₀ * g₂ = (u₀ * (1 + vEval)) * (s₁₀ * g₁) := by
  have hp : p.Prime := Fact.out
  have hp1 : (1 : ℝ) < (p : ℝ) := by exact_mod_cast hp.one_lt
  have hp_sub : (0 : ℝ) < (p : ℝ) - 1 := sub_pos.mpr hp1
  have hpp_gt : 1 / ((p : ℝ) - 1) < (p : ℝ) / ((p : ℝ) - 1) :=
    div_lt_div_of_pos_right hp1 hp_sub
  have hv_bound : vEval ≠ 0 → c_v + (p : ℝ) / ((p : ℝ) - 1) ≤ val.v vEval := by
    intro hvne
    rcases ht with rfl | ht_val
    · exfalso
      obtain ⟨N, hN⟩ := hv_lim (val.v vEval + 1)
      have hsum0 : (Finset.range (N + 1)).sum (fun k => v k * (0 : K') ^ k) = 0 := by
        refine Finset.sum_eq_zero (fun k _ => ?_)
        by_cases hk0 : k = 0
        · subst hk0; simp [hv0]
        · simp [zero_pow hk0]
      have hle := hN N le_rfl (by rw [hsum0]; exact hvne)
      rw [hsum0, sub_zero] at hle; linarith
    · have ht0 : t ≠ 0 := by
        intro h0; subst h0
        obtain ⟨N, hN⟩ := hv_lim (val.v vEval + 1)
        have hsum0 : (Finset.range (N + 1)).sum (fun k => v k * (0 : K') ^ k) = 0 := by
          refine Finset.sum_eq_zero (fun k _ => ?_)
          by_cases hk0 : k = 0
          · subst hk0; simp [hv0]
          · simp [zero_pow hk0]
        have hle := hN N le_rfl (by rw [hsum0]; exact hvne)
        rw [hsum0, sub_zero] at hle; linarith
      let Sv : ℕ → K' := fun n => (Finset.range (n + 1)).sum (fun k => v k * t ^ k)
      have hSv0 : Sv 0 = 0 := by simp [Sv, hv0]
      have hstep : ∀ n : ℕ, Sv (n + 1) ≠ Sv n →
          c_v + (p : ℝ) / ((p : ℝ) - 1) ≤ val.v (Sv (n + 1) - Sv n) := by
        intro n hne
        have hdiff : Sv (n + 1) - Sv n = v (n + 1) * t ^ (n + 1) := by
          dsimp [Sv]; rw [Finset.sum_range_succ, add_sub_cancel_left]
        have hne' : v (n + 1) * t ^ (n + 1) ≠ 0 := hdiff ▸ sub_ne_zero.mpr hne
        have hvk : v (n + 1) ≠ 0 := left_ne_zero_of_mul hne'
        rw [hdiff, val.hmul hvk (pow_ne_zero (n + 1) ht0), val.v_pow ht0 (n + 1)]
        have hv1 := hv_gauss (n + 1) (by omega) hvk
        have hv2 : ((n + 1 : ℕ) : ℝ) * (u_ρ + (p : ℝ) / ((p : ℝ) - 1)) ≤
            ((n + 1 : ℕ) : ℝ) * val.v t :=
          mul_le_mul_of_nonneg_left ht_val (Nat.cast_nonneg _)
        have hn1 : (1 : ℝ) ≤ ((n + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos n
        have hpp_pos : (0 : ℝ) < (p : ℝ) / ((p : ℝ) - 1) := div_pos (by linarith) hp_sub
        have hpp_le : (p : ℝ) / ((p : ℝ) - 1) ≤ ((n + 1 : ℕ) : ℝ) * ((p : ℝ) / ((p : ℝ) - 1)) := by
          nlinarith
        linarith
      have hge := val.val_sub_limit_ge hstep hv_lim hSv0 hvne
      simpa using hge
  have h1v_ne0 : (1 : K') + vEval ≠ 0 := by
    intro h0
    have hv_eq : vEval = -1 := eq_neg_of_add_eq_zero_right h0
    have hge := hv_bound (by rw [hv_eq]; exact neg_ne_zero.mpr one_ne_zero)
    rw [hv_eq, val.hneg, val.hone] at hge
    have hpp_pos : (0 : ℝ) < (p : ℝ) / ((p : ℝ) - 1) := div_pos (by linarith) hp_sub
    linarith
  have hu_t_ne0 : u₀ * (1 + vEval) ≠ 0 := mul_ne_zero hu₀ h1v_ne0
  have hu_unit : u₀ * (1 + vEval) * u₀⁻¹ ≠ 1 →
      1 / ((p : ℝ) - 1) < val.v (u₀ * (1 + vEval) * u₀⁻¹ - 1) := by
    have hsimp : u₀ * (1 + vEval) * u₀⁻¹ - 1 = vEval := by field_simp [hu₀]; ring
    intro hne
    have hvne : vEval ≠ 0 := by
      intro h0; apply hne
      have : u₀ * (1 + vEval) * u₀⁻¹ - 1 = 0 := by rw [hsimp, h0]
      exact sub_eq_zero.mp this
    rw [hsimp]
    linarith [hv_bound hvne]
  exact kummer_overlap_gluing_of_transition_wild val hvp hs₁₀ hu₀ hu_t_ne0
    hs₁_pow hs₂_pow hzero_compat hcoboundary hg₁_unit hg₂_unit hu_unit

/-- **Non-Tautological Analytic Transition-Unit Gluing — Tame Case (`p ∤ e`, `v1` 653--658):**
Given an ACTUAL normalized Tate-algebra unit series `u_tr(t) = u₀ * (1 + v(t))` on the FULL disk
`D_ρ` (`v 0 = 0`, positive Gauss margin `c_v > 0`), `val.v (vEval t) ≥ c_v > 0` holds automatically
on ALL of `D_ρ` whenever `vEval t ≠ 0`, deriving `hu_unit` and hence
`s₂₀ * g₂ = u₀ * (1 + vEval t) * (s₁₀ * g₁)` with ZERO free pointwise threshold assumption! -/
theorem kummer_overlap_gluing_of_analytic_unit_series_tame {p e : ℕ} [Fact p.Prime]
    (hvp : val.v (p : K') = 1) (hcop : Nat.Coprime p e) (he : 0 < e)
    {u_ρ c_v : ℝ} (hc_v : 0 < c_v)
    {v : ℕ → K'} (hv0 : v 0 = 0)
    (hv_gauss : ∀ n : ℕ, 1 ≤ n → v n ≠ 0 → c_v ≤ val.v (v n) + (n : ℝ) * u_ρ)
    {t vEval : K'}
    (ht : t = 0 ∨ u_ρ ≤ val.v t)
    (hv_lim : ∀ B : ℝ, ∃ N : ℕ, ∀ n : ℕ, N ≤ n →
      vEval ≠ (Finset.range (n + 1)).sum (fun k => v k * t ^ k) →
      B ≤ val.v (vEval - (Finset.range (n + 1)).sum (fun k => v k * t ^ k)))
    {F₁₀ F₂₀ s₁₀ s₂₀ g₁ g₂ u₀ : K'}
    (hs₁₀ : s₁₀ ≠ 0) (hu₀ : u₀ ≠ 0)
    (hs₁_pow : s₁₀ ^ e = F₁₀) (hs₂_pow : s₂₀ ^ e = F₂₀)
    (hzero_compat : s₂₀ = u₀ * s₁₀)
    (hcoboundary : F₂₀ * (g₂ ^ e) = (u₀ * (1 + vEval)) ^ e * (F₁₀ * (g₁ ^ e)))
    (hg₁_unit : g₁ ≠ 1 → 0 < val.v (g₁ - 1))
    (hg₂_unit : g₂ ≠ 1 → 0 < val.v (g₂ - 1)) :
    s₂₀ * g₂ = (u₀ * (1 + vEval)) * (s₁₀ * g₁) := by
  have hv_bound : vEval ≠ 0 → c_v ≤ val.v vEval := by
    intro hvne
    rcases ht with rfl | ht_val
    · exfalso
      obtain ⟨N, hN⟩ := hv_lim (val.v vEval + 1)
      have hsum0 : (Finset.range (N + 1)).sum (fun k => v k * (0 : K') ^ k) = 0 := by
        refine Finset.sum_eq_zero (fun k _ => ?_)
        by_cases hk0 : k = 0
        · subst hk0; simp [hv0]
        · simp [zero_pow hk0]
      have hle := hN N le_rfl (by rw [hsum0]; exact hvne)
      rw [hsum0, sub_zero] at hle; linarith
    · have ht0 : t ≠ 0 := by
        intro h0; subst h0
        obtain ⟨N, hN⟩ := hv_lim (val.v vEval + 1)
        have hsum0 : (Finset.range (N + 1)).sum (fun k => v k * (0 : K') ^ k) = 0 := by
          refine Finset.sum_eq_zero (fun k _ => ?_)
          by_cases hk0 : k = 0
          · subst hk0; simp [hv0]
          · simp [zero_pow hk0]
        have hle := hN N le_rfl (by rw [hsum0]; exact hvne)
        rw [hsum0, sub_zero] at hle; linarith
      let Sv : ℕ → K' := fun n => (Finset.range (n + 1)).sum (fun k => v k * t ^ k)
      have hSv0 : Sv 0 = 0 := by simp [Sv, hv0]
      have hstep : ∀ n : ℕ, Sv (n + 1) ≠ Sv n → c_v ≤ val.v (Sv (n + 1) - Sv n) := by
        intro n hne
        have hdiff : Sv (n + 1) - Sv n = v (n + 1) * t ^ (n + 1) := by
          dsimp [Sv]; rw [Finset.sum_range_succ, add_sub_cancel_left]
        have hne' : v (n + 1) * t ^ (n + 1) ≠ 0 := hdiff ▸ sub_ne_zero.mpr hne
        have hvk : v (n + 1) ≠ 0 := left_ne_zero_of_mul hne'
        rw [hdiff, val.hmul hvk (pow_ne_zero (n + 1) ht0), val.v_pow ht0 (n + 1)]
        have hv1 := hv_gauss (n + 1) (by omega) hvk
        have hv2 : ((n + 1 : ℕ) : ℝ) * u_ρ ≤ ((n + 1 : ℕ) : ℝ) * val.v t :=
          mul_le_mul_of_nonneg_left ht_val (Nat.cast_nonneg _)
        linarith
      have hge := val.val_sub_limit_ge hstep hv_lim hSv0 hvne
      simpa using hge
  have h1v_ne0 : (1 : K') + vEval ≠ 0 := by
    intro h0
    have hv_eq : vEval = -1 := eq_neg_of_add_eq_zero_right h0
    have hge := hv_bound (by rw [hv_eq]; exact neg_ne_zero.mpr one_ne_zero)
    rw [hv_eq, val.hneg, val.hone] at hge
    linarith
  have hu_t_ne0 : u₀ * (1 + vEval) ≠ 0 := mul_ne_zero hu₀ h1v_ne0
  have hu_unit : u₀ * (1 + vEval) * u₀⁻¹ ≠ 1 → 0 < val.v (u₀ * (1 + vEval) * u₀⁻¹ - 1) := by
    have hsimp : u₀ * (1 + vEval) * u₀⁻¹ - 1 = vEval := by field_simp [hu₀]; ring
    intro hne
    have hvne : vEval ≠ 0 := by
      intro h0; apply hne
      have : u₀ * (1 + vEval) * u₀⁻¹ - 1 = 0 := by rw [hsimp, h0]
      exact sub_eq_zero.mp this
    rw [hsimp]
    linarith [hv_bound hvne]
  exact kummer_overlap_gluing_of_transition_tame val hvp hcop he hs₁₀ hu₀ hu_t_ne0
    hs₁_pow hs₂_pow hzero_compat hcoboundary hg₁_unit hg₂_unit hu_unit

/-- **Connected-Overlap Equalizer Theorem (`v1` lines 653--658 / `manuscript.tex` lines 637--641):**
On ANY connected topological space `X` (e.g., the smaller punctured disk in `v1` §3.2; note that
ordinary valued-field points `OnDisk` are disconnected, so `X` models the analytic/geometric
connected overlap), if two maps `Φ₁, Φ₂ : X → Y` agree at some nonzero germ point and their
equalizer `{ x | Φ₁ x = Φ₂ x }` is clopen (from finite étale trivialization), then
`Φ₁ x = Φ₂ x` EVERYWHERE on `X`. -/
theorem connected_equalizer_eq {X Y : Type*} [TopologicalSpace X] [ConnectedSpace X]
    {Φ₁ Φ₂ : X → Y}
    (hne : ({ x : X | Φ₁ x = Φ₂ x }).Nonempty)
    (hclopen : IsClopen { x : X | Φ₁ x = Φ₂ x }) :
    ∀ x : X, Φ₁ x = Φ₂ x := by
  have huniv : { x : X | Φ₁ x = Φ₂ x } = Set.univ :=
    hclopen.eq_univ hne
  intro x
  have hx : x ∈ ({ x : X | Φ₁ x = Φ₂ x } : Set X) := by rw [huniv]; trivial
  exact hx

omit [CharZero K'] in
/-- **Cofinal Exhaustion to the Open Punctured Disk over Cofinal Admissible Real Log-Radius Cuts
(`v1` lines 609--610 & 653--658 / `manuscript.tex` lines 641--646; intended application: value-group cuts):**
Given ANY cofinal predicate `AdmissibleCut : ℝ → Prop` below `u_join`
(`∀ b₀ < u_join, ∃ u_cut, AdmissibleCut u_cut ∧ b₀ ≤ u_cut ∧ u_cut < u_join`, remaining active
even when `u_join = Real.log a / Real.log p`), `0 < a`, `Real.log a / Real.log p - u_join ≤ δ₀`,
and `δ_K ≥ 0`, for EVERY point `t : K'` in the open disk
`t = 0 ∨ -Real.log (a * p ^ (-(δ₀ + δ_K))) / Real.log p < val.v t`, there EXISTS an admissible
cut `u_cut < u_join` (`AdmissibleCut u_cut`) such that `t` lies inside the closed shrunken disk
`t = 0 ∨ -u_cut + δ_K ≤ val.v t`! -/
theorem kummer_cofinal_exhaustion_open_disk {p : ℕ} [Fact p.Prime]
    {a u_join δ₀ δ_K : ℝ} (ha : 0 < a)
    (hlen : Real.log a / Real.log (p : ℝ) - u_join ≤ δ₀)
    {AdmissibleCut : ℝ → Prop}
    (hcofinal : ∀ b₀ : ℝ, b₀ < u_join → ∃ u_cut : ℝ, AdmissibleCut u_cut ∧ b₀ ≤ u_cut ∧ u_cut < u_join)
    {t : K'}
    (ht : t = 0 ∨
      -Real.log (a * (p : ℝ) ^ (-(δ₀ + δ_K))) / Real.log (p : ℝ) < val.v t) :
    ∃ u_cut : ℝ, AdmissibleCut u_cut ∧ u_cut < u_join ∧ (t = 0 ∨ -u_cut + δ_K ≤ val.v t) := by
  have hp : p.Prime := Fact.out
  have hp_pos : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.mpr hp.pos
  have hp1 : (1 : ℝ) < (p : ℝ) := by exact_mod_cast hp.one_lt
  have hlogp_pos : 0 < Real.log (p : ℝ) := Real.log_pos hp1
  rcases ht with rfl | ht_val
  · obtain ⟨u_cut, hadm, _, hlt⟩ := hcofinal (u_join - 1) (by linarith)
    exact ⟨u_cut, hadm, hlt, Or.inl rfl⟩
  · have hlog_eq :
        -Real.log (a * (p : ℝ) ^ (-(δ₀ + δ_K))) / Real.log (p : ℝ) =
          -(Real.log a / Real.log (p : ℝ)) + δ₀ + δ_K := by
      rw [Real.log_mul ha.ne' (Real.rpow_pos_of_pos hp_pos _).ne',
          Real.log_rpow hp_pos]
      field_simp [hlogp_pos.ne']
      ring
    rw [hlog_eq] at ht_val
    have hgt : -u_join + δ_K < val.v t := by linarith
    obtain ⟨u_cut, hadm, hge, hlt⟩ := hcofinal ((u_join + (δ_K - val.v t)) / 2) (by linarith)
    exact ⟨u_cut, hadm, hlt, Or.inr (by linarith)⟩

end KummerAnalyticCore

section ConcretePadic3Witness

/-- **Concrete Unrescaled `ℚ_[3]` Analytic Kummer Cube-Root Witness:**
Applying `exists_kummer_pth_root_of_val_gt_or_zero` to `u = 9` over `ℚ_[3]` (`v_3(9) = 2 > 3 / 2`)
with zero separate `hvp_unit` assumption produces `w : ℚ_[3]` with `w ^ 3 = 10`, `w ≠ 1`, and
`(w - 1).valuation = 1`! -/
theorem padic3_exists_cube_root_10 :
    let _ : Fact (Nat.Prime 3) := ⟨by decide⟩
    ∃ w : ℚ_[3], w ^ 3 = 10 ∧ w ≠ 1 ∧ (w - 1).valuation = 1 := by
  let _ : Fact (Nat.Prime 3) := ⟨by decide⟩
  let val := padicFieldValuation 3 1 one_pos
  have hComp : val.IsComplete := padicFieldValuation_isComplete 3 1 one_pos
  have hvp : val.v (3 : ℚ_[3]) = 1 := by
    dsimp [val, padicFieldValuation]
    have h3 : Padic.valuation (3 : ℚ_[3]) = 1 :=
      show Padic.valuation ((3 : ℕ) : ℚ_[3]) = 1 from Padic.valuation_p
    rw [h3]; simp
  have hu : (9 : ℚ_[3]) ≠ 0 := by norm_num
  have hv9 : val.v (9 : ℚ_[3]) = 2 := by
    have h9 : (9 : ℚ_[3]) = (3 : ℚ_[3]) * (3 : ℚ_[3]) := by norm_num
    rw [h9, val.hmul (by norm_num) (by norm_num), hvp]; norm_num
  have hdisc : ((3 : ℕ) : ℝ) / (((3 : ℕ) : ℝ) - 1) < val.v (9 : ℚ_[3]) := by
    rw [hv9]; norm_num
  obtain ⟨w, hwp, _, _, hw_nz⟩ :=
    exists_kummer_pth_root_of_val_gt_or_zero (p := 3) val hComp hvp (Or.inr hdisc)
  rcases hw_nz hu with ⟨hw_ne1, hvw1⟩
  have h10 : (1 : ℚ_[3]) + 9 = 10 := by norm_num
  rw [h10] at hwp
  rw [hv9] at hvw1
  dsimp [val, padicFieldValuation] at hvw1
  rw [div_one] at hvw1
  exact ⟨w, hwp, hw_ne1, by exact_mod_cast (show ((w - 1).valuation : ℝ) = (1 : ℤ) by norm_num [hvw1])⟩

end ConcretePadic3Witness

section MarkedRadiusKummerDescent

/-- Helper: any Tate-algebra series with weighted tail `→ +∞` on `D_ρ` converges at every point
`t` with `t = 0 ∨ u_ρ ≤ val.v t`. -/
lemma exists_series_lim_of_tail {K' : Type*} [Field K']
    (val : FieldAdditiveValuation K') (hComp : val.IsComplete)
    {v : ℕ → K'} {u_ρ : ℝ}
    (hv_tail : ∀ B : ℝ, ∃ M : ℕ, ∀ k : ℕ, M ≤ k → v k ≠ 0 → B ≤ val.v (v k) + (k : ℝ) * u_ρ)
    {t : K'} (ht : t = 0 ∨ u_ρ ≤ val.v t) :
    ∃ L : K', IsSeriesLim val v t L := by
  by_cases ht0 : t = 0
  · subst ht0
    refine ⟨v 0, fun B => ⟨0, fun n _ hne => ?_⟩⟩
    exfalso; apply hne; symm
    rw [Finset.sum_eq_single 0]
    · simp
    · intro k _ hk0; simp [zero_pow hk0]
    · intro hnot; exact absurd (Finset.mem_range.mpr (Nat.succ_pos n)) hnot
  · have ht_val : u_ρ ≤ val.v t := ht.resolve_left ht0
    let Sv : ℕ → K' := fun n => (Finset.range (n + 1)).sum (fun k => v k * t ^ k)
    have hcauchy : ∀ B : ℝ, ∃ N : ℕ, ∀ n : ℕ, N ≤ n → Sv (n + 1) ≠ Sv n →
        B ≤ val.v (Sv (n + 1) - Sv n) := by
      intro B
      obtain ⟨M, hM⟩ := hv_tail B
      refine ⟨M, fun n hn hne => ?_⟩
      have hdiff : Sv (n + 1) - Sv n = v (n + 1) * t ^ (n + 1) := by
        dsimp [Sv]; rw [Finset.sum_range_succ, add_sub_cancel_left]
      have hne' : v (n + 1) * t ^ (n + 1) ≠ 0 := hdiff ▸ sub_ne_zero.mpr hne
      have hvk : v (n + 1) ≠ 0 := left_ne_zero_of_mul hne'
      rw [hdiff, val.hmul hvk (pow_ne_zero (n + 1) ht0), val.v_pow ht0 (n + 1)]
      have hv1 := hM (n + 1) (by omega) hvk
      have hv2 : ((n + 1 : ℕ) : ℝ) * u_ρ ≤ ((n + 1 : ℕ) : ℝ) * val.v t :=
        mul_le_mul_of_nonneg_left ht_val (Nat.cast_nonneg _)
      linarith
    exact hComp Sv hcauchy

/-- **End-to-End §3.2 Marking Extension Derived Directly from `C97_KummerPowerSeries`:**
Given `Real.log a / Real.log p - inp.u_join ≤ δ₀` and `δ_K_outer` dominating the Kummer shrinkage
(`if e = p then p / (p - 1) else 0 ≤ δ_K_outer`), constructs ONE chosen analytic section family
`gSec : ℝ → K' → K'` (via `exists_kummer_tate_section_on_shrunk_disk` in the wild case `e = p` and
`exists_tame_kummer_tate_section_on_full_disk` in the tame case `p ∤ e`), proves non-tautological
transition-unit overlap gluing across ALL admissible cuts, exhausts the open disk
`0 < |t| < a * p^{-(δ₀ + δ_K_outer)}` via `kummer_cofinal_exhaustion_open_disk`, and derives
`inp.MarkingExtends (a * p^{-(δ₀ + δ_K_outer)})`! -/
theorem marking_extends_of_kummer_series
    {n ℓ p : ℕ} [Fact ℓ.Prime] [Fact p.Prime] {a : ℝ} {e : ℕ}
    {G : Subgroup (Matrix.GeneralLinearGroup (Fin n) (ZMod ℓ))}
    (inp : MarkedTorsorRadiusInputC97 n ℓ p a e G)
    (δ₀ δ_K_outer : ℝ)
    (hlen : Real.log a / Real.log (p : ℝ) - inp.u_join ≤ δ₀)
    (hδK : (if e = p then (p : ℝ) / ((p : ℝ) - 1) else 0) ≤ δ_K_outer) :
    inp.MarkingExtends (a * (p : ℝ) ^ (-(δ₀ + δ_K_outer))) := by
  let _ := inp.instFieldK'
  let _ := inp.instCharZeroK'
  have hp : p.Prime := Fact.out
  have hℓ : ℓ.Prime := Fact.out
  have hp_pos : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.mpr hp.pos
  have hp1 : (1 : ℝ) < (p : ℝ) := by exact_mod_cast hp.one_lt
  have hlogp_pos : 0 < Real.log (p : ℝ) := Real.log_pos hp1
  have hr_pos : 0 < a * (p : ℝ) ^ (-(δ₀ + δ_K_outer)) :=
    mul_pos inp.ha (Real.rpow_pos_of_pos hp_pos _)
  set δ_K : ℝ := if e = p then (p : ℝ) / ((p : ℝ) - 1) else 0
  have hδK_nn : 0 ≤ δ_K := by
    dsimp [δ_K]; split_ifs
    · have : (0 : ℝ) < (p : ℝ) - 1 := sub_pos.mpr hp1
      exact (div_pos hp_pos this).le
    · exact le_rfl
  apply inp.hMarking_of_compatible_sections _ hr_pos
  classical
  -- Step 1: Build ONE chosen section `(wSec u, gSec u)` per admissible cut `u < u_join`
  -- BEFORE quantifying over points `t`!
  by_cases hep : e = p
  · subst hep
    have hδK_eq : δ_K = (e : ℝ) / ((e : ℝ) - 1) := by dsimp [δ_K]; simp
    have hcut_sec : ∀ u : ℝ, inp.AdmissibleCut u → u < inp.u_join →
        ∃ (wEval gEval : inp.K' → inp.K'),
          wEval 0 = 0 ∧
          gEval 0 = 1 ∧
          (∀ t : inp.K', (t = 0 ∨ -u + (e : ℝ) / ((e : ℝ) - 1) ≤ inp.val.v t) →
            IsSeriesLim inp.val (inp.w u) t (wEval t) ∧
            IsSeriesLim inp.val (kummerSeries e (inp.w u)) t (gEval t) ∧
            (gEval t) ^ e = 1 + wEval t ∧
            (gEval t ≠ 1 → 1 / ((e : ℝ) - 1) < inp.val.v (gEval t - 1))) := by
      intro u hu1 hu2
      obtain ⟨wEval, gEval, hw0, hg0, hall⟩ :=
        exists_kummer_tate_section_on_shrunk_disk (p := e) inp.val inp.hComp inp.hv_p
          (inp.hw0 u hu1 hu2) (inp.hc_pos u hu1 hu2) (inp.hw_gauss u hu1 hu2)
      refine ⟨wEval, gEval, hw0, hg0, fun t ht => ?_⟩
      have hspec := hall t ht
      exact ⟨hspec.1, hspec.2.1, hspec.2.2.1, hspec.2.2.2.1⟩
    let wSec : ℝ → inp.K' → inp.K' := fun u =>
      if h : inp.AdmissibleCut u ∧ u < inp.u_join then (hcut_sec u h.1 h.2).choose else fun _ => 0
    let gSec : ℝ → inp.K' → inp.K' := fun u =>
      if h : inp.AdmissibleCut u ∧ u < inp.u_join then (hcut_sec u h.1 h.2).choose_spec.choose
      else fun _ => 1
    refine ⟨fun u => kummerSeries e (inp.w u), gSec, ?_, ?_, ?_, ?_, ?_⟩
    · intro u hu1 hu2
      have hspec := (hcut_sec u hu1 hu2).choose_spec.choose_spec
      have hw_eq : wSec u = (hcut_sec u hu1 hu2).choose := by simp [wSec, hu1, hu2]
      have hg_eq : gSec u = (hcut_sec u hu1 hu2).choose_spec.choose := by simp [gSec, hu1, hu2]
      refine ⟨kummerSeries_zero e (inp.w u), by rw [hg_eq]; exact hspec.2.1, ?_, fun t ht => ?_⟩
      · intro B
        have hp_sub : (0 : ℝ) < (e : ℝ) - 1 := sub_pos.mpr hp1
        have hpp_pos : (0 : ℝ) < (e : ℝ) / ((e : ℝ) - 1) := div_pos hp_pos hp_sub
        set γ : ℝ := min (inp.c_margin u) ((e : ℝ) / ((e : ℝ) - 1))
        have hγ : 0 < γ := lt_min (inp.hc_pos u hu1 hu2) hpp_pos
        obtain ⟨M, hM⟩ := exists_nat_gt (max (B / γ) 0)
        refine ⟨max 1 M, fun k hk hne => ?_⟩
        have hk1 : 1 ≤ k := le_trans (le_max_left _ _) hk
        have hkM : M ≤ k := le_trans (le_max_right _ _) hk
        have hdec := kummerSeries_gauss_decay_shrunk (p := e) inp.val inp.hv_p
          (inp.hw0 u hu1 hu2) (inp.hw_gauss u hu1 hu2) k hk1 hne
        simp only [↓reduceIte]
        have hB1 : B / γ < (k : ℝ) :=
          lt_of_lt_of_le (lt_of_le_of_lt (le_max_left _ _) hM) (by exact_mod_cast hkM)
        have hB2 : B < (k : ℝ) * γ := (div_lt_iff₀ hγ).mp hB1
        linarith
      · simp only [↓reduceIte] at ht
        have hpt := hspec.2.2 t ht
        refine ⟨by rw [hg_eq]; exact hpt.2.1, wSec u t, by rw [hw_eq]; exact hpt.1, ?_⟩
        rw [hg_eq, mul_pow, inp.hs₀_pow u hu1 hu2, hpt.2.2.1, hw_eq]
    · intro b hb
      have hlog1 :
          Real.log (a * (e : ℝ) ^ (-(δ₀ + δ_K_outer))) / Real.log (e : ℝ) =
            Real.log a / Real.log (e : ℝ) - δ₀ - δ_K_outer := by
        rw [Real.log_mul inp.ha.ne' (Real.rpow_pos_of_pos hp_pos _).ne', Real.log_rpow hp_pos]
        field_simp [hlogp_pos.ne']; ring
      rw [hlog1] at hb
      dsimp [δ_K] at hδK; simp only [↓reduceIte] at hδK ⊢
      have hb_lt : b + (e : ℝ) / ((e : ℝ) - 1) < inp.u_join := by linarith
      obtain ⟨u, hu1, hge, hlt⟩ := inp.hAdmissible_cofinal (b + (e : ℝ) / ((e : ℝ) - 1)) hb_lt
      exact ⟨u, hu1, hlt, by linarith⟩
    · intro t ht
      have ht_inner : t = 0 ∨
          -Real.log (a * (e : ℝ) ^ (-(δ₀ + δ_K))) / Real.log (e : ℝ) < inp.val.v t := by
        rcases ht with rfl | ht_val
        · exact Or.inl rfl
        · right
          have hlog1 :
              -Real.log (a * (e : ℝ) ^ (-(δ₀ + δ_K_outer))) / Real.log (e : ℝ) =
                -(Real.log a / Real.log (e : ℝ)) + δ₀ + δ_K_outer := by
            rw [Real.log_mul inp.ha.ne' (Real.rpow_pos_of_pos hp_pos _).ne',
                Real.log_rpow hp_pos]
            field_simp [hlogp_pos.ne']; ring
          have hlog2 :
              -Real.log (a * (e : ℝ) ^ (-(δ₀ + δ_K))) / Real.log (e : ℝ) =
                -(Real.log a / Real.log (e : ℝ)) + δ₀ + δ_K := by
            rw [Real.log_mul inp.ha.ne' (Real.rpow_pos_of_pos hp_pos _).ne',
                Real.log_rpow hp_pos]
            field_simp [hlogp_pos.ne']; ring
          rw [hlog1] at ht_val; rw [hlog2]
          dsimp [δ_K] at hδK ⊢
          linarith
      obtain ⟨u, hu1, hu2, hcov⟩ :=
        kummer_cofinal_exhaustion_open_disk (p := e) inp.val inp.ha hlen inp.hAdmissible_cofinal ht_inner
      exact ⟨u, hu1, hu2, by simpa [δ_K] using hcov⟩
    · intro u hu1 hu2
      rw [← inp.hs₀_ref_anchor]
      exact inp.hzero_compat inp.u_ref u inp.hu_ref_adm inp.hu_ref_lt hu1 hu2
    · intro u₁ u₂ hu₁1 hu₁2 hu₂1 hu₂2 t ht₁ ht₂
      simp only [↓reduceIte] at ht₁ ht₂
      have hmin_cov : t = 0 ∨ -(min u₁ u₂) + (e : ℝ) / ((e : ℝ) - 1) ≤ inp.val.v t := by
        rcases ht₁ with rfl | h1
        · exact Or.inl rfl
        · rcases ht₂ with rfl | h2
          · exact Or.inl rfl
          · right
            rcases min_cases u₁ u₂ with ⟨hm, _⟩ | ⟨hm, _⟩ <;> rw [hm] <;> linarith
      have hmin_unshrunk : t = 0 ∨ -(min u₁ u₂) ≤ inp.val.v t := by
        rcases hmin_cov with rfl | hmv
        · exact Or.inl rfl
        · right
          have hpp_nn : (0 : ℝ) ≤ (e : ℝ) / ((e : ℝ) - 1) := by
            have : (0 : ℝ) < (e : ℝ) - 1 := sub_pos.mpr hp1
            exact (div_pos hp_pos this).le
          linarith
      obtain ⟨vt, hvt_lim⟩ :=
        exists_series_lim_of_tail inp.val inp.hComp (inp.hv_tr_tail u₁ u₂ hu₁1 hu₁2 hu₂1 hu₂2) hmin_unshrunk
      have hspec₁ := (hcut_sec u₁ hu₁1 hu₁2).choose_spec.choose_spec
      have hspec₂ := (hcut_sec u₂ hu₂1 hu₂2).choose_spec.choose_spec
      have hw₁_eq : wSec u₁ = (hcut_sec u₁ hu₁1 hu₁2).choose := by simp [wSec, hu₁1, hu₁2]
      have hg₁_eq : gSec u₁ = (hcut_sec u₁ hu₁1 hu₁2).choose_spec.choose := by simp [gSec, hu₁1, hu₁2]
      have hw₂_eq : wSec u₂ = (hcut_sec u₂ hu₂1 hu₂2).choose := by simp [wSec, hu₂1, hu₂2]
      have hg₂_eq : gSec u₂ = (hcut_sec u₂ hu₂1 hu₂2).choose_spec.choose := by simp [gSec, hu₂1, hu₂2]
      have hpt₁ := hspec₁.2.2 t ht₁
      have hpt₂ := hspec₂.2.2 t ht₂
      have hcob := inp.hcoboundary u₁ u₂ hu₁1 hu₁2 hu₂1 hu₂2 t (wSec u₁ t) (wSec u₂ t) vt
        (by simpa using hmin_cov) (by rw [hw₁_eq]; exact hpt₁.1) (by rw [hw₂_eq]; exact hpt₂.1) hvt_lim
      rw [hw₁_eq, hw₂_eq, ← hpt₁.2.2.1, ← hpt₂.2.2.1, ← hg₁_eq, ← hg₂_eq] at hcob
      refine ⟨vt, hvt_lim, ?_⟩
      exact kummer_overlap_gluing_of_analytic_unit_series_wild (p := e) inp.val inp.hv_p
        (inp.hc_tr_pos u₁ u₂ hu₁1 hu₁2 hu₂1 hu₂2)
        (inp.hv_tr0 u₁ u₂ hu₁1 hu₁2 hu₂1 hu₂2)
        (inp.hv_tr_gauss u₁ u₂ hu₁1 hu₁2 hu₂1 hu₂2)
        hmin_cov hvt_lim
        (inp.hs₀_ne u₁ hu₁1 hu₁2) (inp.hu₀_tr_ne u₁ u₂ hu₁1 hu₁2 hu₂1 hu₂2)
        (inp.hs₀_pow u₁ hu₁1 hu₁2) (inp.hs₀_pow u₂ hu₂1 hu₂2)
        (inp.hzero_compat u₁ u₂ hu₁1 hu₁2 hu₂1 hu₂2)
        hcob (by rw [hg₁_eq]; exact hpt₁.2.2.2) (by rw [hg₂_eq]; exact hpt₂.2.2.2)
  · -- Tame case: `e ≠ p`, and `e = 1 ∨ e = ℓ` ⇒ `0 < e` and `Nat.Coprime p e`!
    have he_pos : 0 < e := by
      rcases inp.he with rfl | rfl
      · exact Nat.zero_lt_one
      · exact hℓ.pos
    have hcop : Nat.Coprime p e := by
      rcases inp.he with rfl | rfl
      · exact Nat.coprime_one_right p
      · exact (Nat.coprime_primes hp hℓ).mpr (Ne.symm hep)
    have hδK_eq : δ_K = 0 := by dsimp [δ_K]; simp [hep]
    have hcut_sec : ∀ u : ℝ, inp.AdmissibleCut u → u < inp.u_join →
        ∃ (wEval gEval : inp.K' → inp.K'),
          wEval 0 = 0 ∧
          gEval 0 = 1 ∧
          (∀ t : inp.K', (t = 0 ∨ -u ≤ inp.val.v t) →
            IsSeriesLim inp.val (inp.w u) t (wEval t) ∧
            IsSeriesLim inp.val (kummerSeries e (inp.w u)) t (gEval t) ∧
            (gEval t) ^ e = 1 + wEval t ∧
            (gEval t ≠ 1 → 0 < inp.val.v (gEval t - 1))) := by
      intro u hu1 hu2
      obtain ⟨wEval, gEval, hw0, hg0, hall⟩ :=
        exists_tame_kummer_tate_section_on_full_disk (p := p) (e := e) inp.val inp.hComp inp.hv_p
          hcop he_pos (inp.hw0 u hu1 hu2) (inp.hc_pos u hu1 hu2)
          (inp.hw_gauss u hu1 hu2) (inp.hw_tail u hu1 hu2)
      refine ⟨wEval, gEval, hw0, hg0, fun t ht => ?_⟩
      have hspec := hall t ht
      exact ⟨hspec.1, hspec.2.1, hspec.2.2.1, fun hne => lt_of_lt_of_le (inp.hc_pos u hu1 hu2) (hspec.2.2.2.1 hne)⟩
    let wSec : ℝ → inp.K' → inp.K' := fun u =>
      if h : inp.AdmissibleCut u ∧ u < inp.u_join then (hcut_sec u h.1 h.2).choose else fun _ => 0
    let gSec : ℝ → inp.K' → inp.K' := fun u =>
      if h : inp.AdmissibleCut u ∧ u < inp.u_join then (hcut_sec u h.1 h.2).choose_spec.choose
      else fun _ => 1
    refine ⟨fun u => kummerSeries e (inp.w u), gSec, ?_, ?_, ?_, ?_, ?_⟩
    · intro u hu1 hu2
      have hspec := (hcut_sec u hu1 hu2).choose_spec.choose_spec
      have hw_eq : wSec u = (hcut_sec u hu1 hu2).choose := by simp [wSec, hu1, hu2]
      have hg_eq : gSec u = (hcut_sec u hu1 hu2).choose_spec.choose := by simp [gSec, hu1, hu2]
      refine ⟨kummerSeries_zero e (inp.w u), by rw [hg_eq]; exact hspec.2.1, ?_, fun t ht => ?_⟩
      · simp only [hep, ↓reduceIte, add_zero]
        exact tame_kummerSeries_tail_tendsto (p := p) (e := e) inp.val inp.hv_p hcop
          (inp.hw0 u hu1 hu2) (inp.hc_pos u hu1 hu2) (inp.hw_gauss u hu1 hu2) (inp.hw_tail u hu1 hu2)
      · simp only [hep, ↓reduceIte, add_zero] at ht
        have hpt := hspec.2.2 t ht
        refine ⟨by rw [hg_eq]; exact hpt.2.1, wSec u t, by rw [hw_eq]; exact hpt.1, ?_⟩
        rw [hg_eq, mul_pow, inp.hs₀_pow u hu1 hu2, hpt.2.2.1, hw_eq]
    · intro b hb
      have hlog1 :
          Real.log (a * (p : ℝ) ^ (-(δ₀ + δ_K_outer))) / Real.log (p : ℝ) =
            Real.log a / Real.log (p : ℝ) - δ₀ - δ_K_outer := by
        rw [Real.log_mul inp.ha.ne' (Real.rpow_pos_of_pos hp_pos _).ne', Real.log_rpow hp_pos]
        field_simp [hlogp_pos.ne']; ring
      rw [hlog1] at hb
      dsimp [δ_K] at hδK; simp only [hep, ↓reduceIte, sub_zero] at hδK ⊢
      have hb_lt : b < inp.u_join := by linarith
      obtain ⟨u, hu1, hge, hlt⟩ := inp.hAdmissible_cofinal b hb_lt
      exact ⟨u, hu1, hlt, hge⟩
    · intro t ht
      have ht_inner : t = 0 ∨
          -Real.log (a * (p : ℝ) ^ (-(δ₀ + 0))) / Real.log (p : ℝ) < inp.val.v t := by
        rcases ht with rfl | ht_val
        · exact Or.inl rfl
        · right
          have hlog1 :
              -Real.log (a * (p : ℝ) ^ (-(δ₀ + δ_K_outer))) / Real.log (p : ℝ) =
                -(Real.log a / Real.log (p : ℝ)) + δ₀ + δ_K_outer := by
            rw [Real.log_mul inp.ha.ne' (Real.rpow_pos_of_pos hp_pos _).ne',
                Real.log_rpow hp_pos]
            field_simp [hlogp_pos.ne']; ring
          have hlog2 :
              -Real.log (a * (p : ℝ) ^ (-(δ₀ + 0))) / Real.log (p : ℝ) =
                -(Real.log a / Real.log (p : ℝ)) + δ₀ + 0 := by
            rw [Real.log_mul inp.ha.ne' (Real.rpow_pos_of_pos hp_pos _).ne',
                Real.log_rpow hp_pos]
            field_simp [hlogp_pos.ne']; ring
          rw [hlog1] at ht_val; rw [hlog2]
          dsimp [δ_K] at hδK; simp only [hep, ↓reduceIte] at hδK
          linarith
      obtain ⟨u, hu1, hu2, hcov⟩ :=
        kummer_cofinal_exhaustion_open_disk (p := p) inp.val inp.ha hlen inp.hAdmissible_cofinal ht_inner
      exact ⟨u, hu1, hu2, by simpa [hep] using hcov⟩
    · intro u hu1 hu2
      rw [← inp.hs₀_ref_anchor]
      exact inp.hzero_compat inp.u_ref u inp.hu_ref_adm inp.hu_ref_lt hu1 hu2
    · intro u₁ u₂ hu₁1 hu₁2 hu₂1 hu₂2 t ht₁ ht₂
      simp only [hep, ↓reduceIte, add_zero] at ht₁ ht₂
      have hmin_cov : t = 0 ∨ -(min u₁ u₂) ≤ inp.val.v t := by
        rcases ht₁ with rfl | h1
        · exact Or.inl rfl
        · rcases ht₂ with rfl | h2
          · exact Or.inl rfl
          · right
            rcases min_cases u₁ u₂ with ⟨hm, _⟩ | ⟨hm, _⟩ <;> rw [hm] <;> linarith
      obtain ⟨vt, hvt_lim⟩ :=
        exists_series_lim_of_tail inp.val inp.hComp (inp.hv_tr_tail u₁ u₂ hu₁1 hu₁2 hu₂1 hu₂2) hmin_cov
      have hspec₁ := (hcut_sec u₁ hu₁1 hu₁2).choose_spec.choose_spec
      have hspec₂ := (hcut_sec u₂ hu₂1 hu₂2).choose_spec.choose_spec
      have hw₁_eq : wSec u₁ = (hcut_sec u₁ hu₁1 hu₁2).choose := by simp [wSec, hu₁1, hu₁2]
      have hg₁_eq : gSec u₁ = (hcut_sec u₁ hu₁1 hu₁2).choose_spec.choose := by simp [gSec, hu₁1, hu₁2]
      have hw₂_eq : wSec u₂ = (hcut_sec u₂ hu₂1 hu₂2).choose := by simp [wSec, hu₂1, hu₂2]
      have hg₂_eq : gSec u₂ = (hcut_sec u₂ hu₂1 hu₂2).choose_spec.choose := by simp [gSec, hu₂1, hu₂2]
      have hpt₁ := hspec₁.2.2 t ht₁
      have hpt₂ := hspec₂.2.2 t ht₂
      have hcob := inp.hcoboundary u₁ u₂ hu₁1 hu₁2 hu₂1 hu₂2 t (wSec u₁ t) (wSec u₂ t) vt
        (by simpa [hep] using hmin_cov) (by rw [hw₁_eq]; exact hpt₁.1) (by rw [hw₂_eq]; exact hpt₂.1) hvt_lim
      rw [hw₁_eq, hw₂_eq, ← hpt₁.2.2.1, ← hpt₂.2.2.1, ← hg₁_eq, ← hg₂_eq] at hcob
      refine ⟨vt, hvt_lim, ?_⟩
      exact kummer_overlap_gluing_of_analytic_unit_series_tame (p := p) (e := e) inp.val inp.hv_p
        hcop he_pos
        (inp.hc_tr_pos u₁ u₂ hu₁1 hu₁2 hu₂1 hu₂2)
        (inp.hv_tr0 u₁ u₂ hu₁1 hu₁2 hu₂1 hu₂2)
        (inp.hv_tr_gauss u₁ u₂ hu₁1 hu₁2 hu₂1 hu₂2)
        hmin_cov hvt_lim
        (inp.hs₀_ne u₁ hu₁1 hu₁2) (inp.hu₀_tr_ne u₁ u₂ hu₁1 hu₁2 hu₂1 hu₂2)
        (inp.hs₀_pow u₁ hu₁1 hu₁2) (inp.hs₀_pow u₂ hu₂1 hu₂2)
        (inp.hzero_compat u₁ u₂ hu₁1 hu₁2 hu₂1 hu₂2)
        hcob (by rw [hg₁_eq]; exact hpt₁.2.2.2) (by rw [hg₂_eq]; exact hpt₂.2.2.2)

end MarkedRadiusKummerDescent

end IntegralMTBrauer
