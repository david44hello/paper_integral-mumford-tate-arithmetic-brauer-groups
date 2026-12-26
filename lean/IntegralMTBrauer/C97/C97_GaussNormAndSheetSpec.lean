-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import IntegralMTBrauer.Defs.PolySpec
public import IntegralMTBrauer.C97.C97_Lemma31PolySpecialization
public import IntegralMTBrauer.Proofs.P2_UnitriangularPGroup
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.RingTheory.Polynomial.GaussNorm
public import Mathlib.RingTheory.AdjoinRoot

import Mathlib.Tactic

@[expose] public section

namespace IntegralMTBrauer

open Polynomial

/-! ## Section 3.1 Gauss-Norm Rational Approximation, Étale-Sheet Hensel Lifting, `π z`
Eisenstein Specialization, and Complete Multiplicative `AdjoinRoot` Valuation Extension (`v1` lines 328--411)

Promoted onto `lem_3_1_gauss_different_bound` via `GaussFieldRationalSpecInput` (while keeping
`GaussFieldPolySpecInput` and `lem_3_1_of_poly_spec` intact):

1. **Part A (`v1` lines 359--361):** Bridges `FieldAdditiveValuation` to Mathlib's
   `Polynomial.gaussNorm` and `Polynomial.gaussNorm_mul`, proving Gauss-norm unit normalization
   (`f.gaussNorm = 1 ↔ HasMinCoeffVal f 0`) and finite-product closure for common denominators.
2. **Part B (`v1` lines 328--351):** Proves `approx_preserves_minima_and_remainders`: perturbing
   exact Galois polynomials `(P_exact, A_exact g)` over a valued field by error `> M > D`
   automatically preserves `HasMinCoeffVal` for `P'`, `(P' ∘ A_g) %ₘ P`, and `A_g - A_h`, and
   derives strict `> M` coefficient valuation bounds on the `mod P` remainders
   `(P ∘ A_g) %ₘ P` and `(A_g ∘ A_h - A_{hg}) %ₘ P`.
3. **Part C (`v1` lines 391--397):** For any complete discrete valued field `(K, val_K)` and any
   shifted-Eisenstein polynomial `P : K[X]`, constructs a complete multiplicative valuation
   `eisensteinAdjoinRootValuation` on `AdjoinRoot P` extending `val_K` on nonzero elements and
   proves invariance under base automorphisms `AdjoinRoot P ≃ₐ[K] AdjoinRoot P`.
4. **Part D (`v1` lines 380--389, 391--411):** Proves bivariate first-order Taylor expansion,
   Hensel lifting along an étale sheet `H(T, U) = 0`, two-lift `π z` perturbation (`z : Fin 2`)
   producing shifted-Eisenstein polynomials `P_{e₀}` simultaneously for all `e₀` from a single
   fixed `K₀` family, non-circular Galois recovery, and `lem_3_1_of_rational_spec`.
-/

/-! ### Part A: Mathlib `Polynomial.gaussNorm` Bridge (`v1` lines 359--361) -/

section GaussNormBridgePartA

variable {K : Type*} [Field K]

lemma FieldAdditiveValuation.toAbsVal_apply_ne (p : ℕ) [Fact p.Prime]
    (val : FieldAdditiveValuation K) {x : K} (hx : x ≠ 0) :
    val.toAbsVal p x = (p : ℝ) ^ (-val.v x) := by
  classical
  change (if x = 0 then 0 else (p : ℝ) ^ (-val.v x)) = _
  simp [hx]

lemma FieldAdditiveValuation.isNonarchimedean_toAbsVal (p : ℕ) [Fact p.Prime]
    (val : FieldAdditiveValuation K) :
    IsNonarchimedean (val.toAbsVal p) := by
  intro x y
  have hp_pos : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.mpr (Fact.out : p.Prime).pos
  have hp_gt1 : (1 : ℝ) < (p : ℝ) := by exact_mod_cast (Fact.out : p.Prime).one_lt
  by_cases hx : x = 0
  · simp [hx]
  · by_cases hy : y = 0
    · simp [hy]
    · by_cases hxy : x + y = 0
      · rw [hxy, map_zero]
        exact le_trans (Real.rpow_pos_of_pos hp_pos _).le
          (by rw [val.toAbsVal_apply_ne p hx]; exact le_max_left _ _)
      · rw [val.toAbsVal_apply_ne p hx, val.toAbsVal_apply_ne p hy, val.toAbsVal_apply_ne p hxy]
        have hu := val.hultra hx hy hxy
        rcases min_cases (val.v x) (val.v y) with ⟨hmin, _⟩ | ⟨hmin, _⟩
        · rw [hmin] at hu
          exact le_trans (Real.rpow_le_rpow_of_exponent_le hp_gt1.le (neg_le_neg hu))
            (le_max_left _ _)
        · rw [hmin] at hu
          exact le_trans (Real.rpow_le_rpow_of_exponent_le hp_gt1.le (neg_le_neg hu))
            (le_max_right _ _)

/-- Bridge between Mathlib's `Polynomial.gaussNorm` at `c = 1` and `HasCoeffValGe`. -/
theorem gaussNorm_le_rpow_iff_hasCoeffValGe (p : ℕ) [Fact p.Prime]
    (val : FieldAdditiveValuation K) (f : K[X]) (b : ℝ) :
    f.gaussNorm (val.toAbsVal p) 1 ≤ (p : ℝ) ^ (-b) ↔ HasCoeffValGe val f b := by
  have hp_pos : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.mpr (Fact.out : p.Prime).pos
  have hp_gt1 : (1 : ℝ) < (p : ℝ) := by exact_mod_cast (Fact.out : p.Prime).one_lt
  constructor
  · intro hle i hi
    have h1 := f.le_gaussNorm (val.toAbsVal p) zero_le_one i
    rw [one_pow, mul_one, val.toAbsVal_apply_ne p hi] at h1
    have h2 : (p : ℝ) ^ (-val.v (f.coeff i)) ≤ (p : ℝ) ^ (-b) := le_trans h1 hle
    have h3 : -val.v (f.coeff i) ≤ -b := (Real.rpow_le_rpow_left_iff hp_gt1).mp h2
    change b ≤ val.v (f.coeff i)
    linarith
  · intro hge
    by_cases hf : f = 0
    · rw [hf, Polynomial.gaussNorm_zero]
      exact (Real.rpow_pos_of_pos hp_pos _).le
    · obtain ⟨i, hi⟩ := f.exists_eq_gaussNorm (val.toAbsVal p) 1
      rw [hi, one_pow, mul_one]
      by_cases hci : f.coeff i = 0
      · rw [hci, map_zero]
        exact (Real.rpow_pos_of_pos hp_pos _).le
      · rw [val.toAbsVal_apply_ne p hci]
        have hbi : b ≤ val.v (f.coeff i) := hge i hci
        exact Real.rpow_le_rpow_of_exponent_le hp_gt1.le (neg_le_neg hbi)

/-- Exact equivalence between Gauss norm `= 1` (via Mathlib's `Polynomial.gaussNorm`) and
`HasMinCoeffVal val f 0` (integral polynomial with at least one unit coefficient). -/
theorem gaussNorm_eq_one_iff_hasMinCoeffVal_zero (p : ℕ) [Fact p.Prime]
    (val : FieldAdditiveValuation K) (f : K[X]) :
    f.gaussNorm (val.toAbsVal p) 1 = 1 ↔ HasMinCoeffVal val f 0 := by
  have hp_gt1 : (1 : ℝ) < (p : ℝ) := by exact_mod_cast (Fact.out : p.Prime).one_lt
  constructor
  · intro h1
    have hle : f.gaussNorm (val.toAbsVal p) 1 ≤ (p : ℝ) ^ (-(0 : ℝ)) := by
      rw [h1, neg_zero, Real.rpow_zero]
    have hge : HasCoeffValGe val f 0 :=
      (gaussNorm_le_rpow_iff_hasCoeffValGe p val f 0).mp hle
    obtain ⟨i, hi⟩ := f.exists_eq_gaussNorm (val.toAbsVal p) 1
    rw [h1, one_pow, mul_one] at hi
    have hci : f.coeff i ≠ 0 := by
      intro h0
      rw [h0, map_zero] at hi
      norm_num at hi
    rw [val.toAbsVal_apply_ne p hci] at hi
    have hv0 : val.v (f.coeff i) = 0 := by
      have hr : (p : ℝ) ^ (-val.v (f.coeff i)) = (p : ℝ) ^ (0 : ℝ) := by
        rw [Real.rpow_zero]; exact hi.symm
      have heq := (Real.rpow_right_inj (lt_trans zero_lt_one hp_gt1) hp_gt1.ne').mp hr
      linarith
    exact ⟨hge, i, hci, hv0⟩
  · rintro ⟨hge, i, hci, hvi⟩
    have hle : f.gaussNorm (val.toAbsVal p) 1 ≤ 1 := by
      have h := (gaussNorm_le_rpow_iff_hasCoeffValGe p val f 0).mpr hge
      simpa using h
    have hge1 : 1 ≤ f.gaussNorm (val.toAbsVal p) 1 := by
      have h := f.le_gaussNorm (val.toAbsVal p) zero_le_one i
      rw [one_pow, mul_one, val.toAbsVal_apply_ne p hci] at h
      have hvi' : val.v (f.coeff i) = 0 := hvi
      rw [hvi', neg_zero, Real.rpow_zero] at h
      exact h
    exact le_antisymm hle hge1

/-- **Gauss's Lemma via Mathlib `Polynomial.gaussNorm_mul`:** the product of two Gauss-norm-`1`
denominators has Gauss norm `1`, and more generally any finite product of Gauss-norm-`1`
denominators has Gauss norm `1` (giving a single common Gauss-norm-`1` denominator `denomPoly`,
`v1` lines 359--361). -/
theorem gaussNorm_mul_eq_one (p : ℕ) [Fact p.Prime]
    (val : FieldAdditiveValuation K) {f g : K[X]}
    (hf : f.gaussNorm (val.toAbsVal p) 1 = 1)
    (hg : g.gaussNorm (val.toAbsVal p) 1 = 1) :
    (f * g).gaussNorm (val.toAbsVal p) 1 = 1 := by
  rw [Polynomial.gaussNorm_mul (val.isNonarchimedean_toAbsVal p) zero_lt_one f g, hf, hg, mul_one]

theorem gaussNorm_finset_prod_eq_one (p : ℕ) [Fact p.Prime]
    (val : FieldAdditiveValuation K) {ι : Type*} (s : Finset ι) (d : ι → K[X])
    (hd : ∀ i ∈ s, (d i).gaussNorm (val.toAbsVal p) 1 = 1) :
    (s.prod d).gaussNorm (val.toAbsVal p) 1 = 1 := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    rw [Finset.prod_empty]
    change (C (1 : K)).gaussNorm (val.toAbsVal p) 1 = 1
    rw [Polynomial.gaussNorm_C, map_one]
  | @insert a s ha ih =>
    rw [Finset.prod_insert ha]
    exact gaussNorm_mul_eq_one p val (hd a (Finset.mem_insert_self a s))
      (ih fun i hi => hd i (Finset.mem_insert_of_mem hi))

/-- Every nonzero polynomial `g : K[X]` admits a nonzero scalar `a : K` normalizing its Mathlib
Gauss norm to `1` (`(C a⁻¹ * g).gaussNorm (val.toAbsVal p) 1 = 1`, `v1` lines 359--361). -/
theorem exists_mathlib_gaussNorm_eq_one (p : ℕ) [Fact p.Prime]
    (val : FieldAdditiveValuation K) {g : K[X]} (hg : g ≠ 0) :
    ∃ a : K, a ≠ 0 ∧ (C a⁻¹ * g).gaussNorm (val.toAbsVal p) 1 = 1 := by
  obtain ⟨a, ha, hmin⟩ := exists_gaussNorm_unit_normalization (K' := K) val hg
  exact ⟨a, ha, (gaussNorm_eq_one_iff_hasMinCoeffVal_zero p val _).mpr hmin⟩

end GaussNormBridgePartA

/-! ### Part B: Exact-to-Approximate Polynomial Preservation (`v1` lines 328--351) -/

section ExactToApproxPartB

variable {K K' : Type*} [Field K] [Field K'] [Algebra K K']
variable (val : FieldAdditiveValuation K')

/-- Strict coefficient valuation lower bound: every nonzero coefficient of `F` has valuation `> M`. -/
def HasCoeffValGt (F : K[X]) (M : ℝ) : Prop :=
  ∀ i : ℕ, F.coeff i ≠ 0 → M < val.v (algebraMap K K' (F.coeff i))

lemma hasCoeffValGt_zero (M : ℝ) : HasCoeffValGt val (0 : K[X]) M := fun _ h => by simp at h

lemma hasCoeffValGt_neg {F : K[X]} {M : ℝ} (hF : HasCoeffValGt val F M) :
    HasCoeffValGt val (-F) M := fun i hi => by
  rw [Polynomial.coeff_neg] at hi ⊢
  rw [map_neg, val.hneg]
  exact hF i (neg_ne_zero.mp hi)

lemma hasCoeffValGt_add {F G : K[X]} {M : ℝ}
    (hF : HasCoeffValGt val F M) (hG : HasCoeffValGt val G M) :
    HasCoeffValGt val (F + G) M := by
  intro i hi
  rw [Polynomial.coeff_add] at hi ⊢
  rw [map_add]
  by_cases hFi : F.coeff i = 0
  · rw [hFi, map_zero, zero_add]
    exact hG i (by rwa [hFi, zero_add] at hi)
  · by_cases hGi : G.coeff i = 0
    · rw [hGi, map_zero, add_zero]
      exact hF i hFi
    · have hF' : algebraMap K K' (F.coeff i) ≠ 0 :=
        fun h0 => hFi ((injective_iff_map_eq_zero _).mp (algebraMap K K').injective _ h0)
      have hG' : algebraMap K K' (G.coeff i) ≠ 0 :=
        fun h0 => hGi ((injective_iff_map_eq_zero _).mp (algebraMap K K').injective _ h0)
      have hS' : algebraMap K K' (F.coeff i) + algebraMap K K' (G.coeff i) ≠ 0 := by
        rw [← map_add]
        exact fun h0 => hi ((injective_iff_map_eq_zero _).mp (algebraMap K K').injective _ h0)
      exact lt_of_lt_of_le (lt_min (hF i hFi) (hG i hGi)) (val.hultra hF' hG' hS')

lemma hasCoeffValGt_sub {F G : K[X]} {M : ℝ}
    (hF : HasCoeffValGt val F M) (hG : HasCoeffValGt val G M) :
    HasCoeffValGt val (F - G) M := by
  rw [sub_eq_add_neg]; exact hasCoeffValGt_add val hF (hasCoeffValGt_neg val hG)

lemma hasCoeffValGt_sum {ι : Type*} (s : Finset ι) (f : ι → K[X]) {M : ℝ}
    (hf : ∀ j ∈ s, HasCoeffValGt val (f j) M) :
    HasCoeffValGt val (s.sum f) M := by
  classical
  induction s using Finset.induction_on with
  | empty => rw [Finset.sum_empty]; exact hasCoeffValGt_zero val M
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact hasCoeffValGt_add val (hf a (Finset.mem_insert_self a s))
      (ih fun j hj => hf j (Finset.mem_insert_of_mem hj))

lemma hasCoeffValGt_C_mul {c : K} {F : K[X]} {M : ℝ}
    (hc : val.IsIntegral (algebraMap K K' c)) (hF : HasCoeffValGt val F M) :
    HasCoeffValGt val (C c * F) M := by
  intro i hi
  rw [Polynomial.coeff_C_mul] at hi ⊢
  have hc_ne : c ≠ 0 := left_ne_zero_of_mul hi
  have hFi_ne : F.coeff i ≠ 0 := right_ne_zero_of_mul hi
  have hcK' : algebraMap K K' c ≠ 0 :=
    fun h0 => hc_ne ((injective_iff_map_eq_zero _).mp (algebraMap K K').injective _ h0)
  have hFK' : algebraMap K K' (F.coeff i) ≠ 0 :=
    fun h0 => hFi_ne ((injective_iff_map_eq_zero _).mp (algebraMap K K').injective _ h0)
  rw [map_mul, val.hmul hcK' hFK']
  linarith [hc hcK', hF i hFi_ne]

lemma hasCoeffValGt_mul_of_int_left {A B : K[X]} {M : ℝ}
    (hA : IsIntegralPoly val A) (hB : HasCoeffValGt val B M) :
    HasCoeffValGt val (A * B) M := by
  intro k hk
  rw [Polynomial.coeff_mul] at hk ⊢
  rw [map_sum]
  have hsum_gt : ∀ p ∈ Finset.antidiagonal k,
      algebraMap K K' (A.coeff p.1 * B.coeff p.2) ≠ 0 →
      M < val.v (algebraMap K K' (A.coeff p.1 * B.coeff p.2)) := by
    intro p _ hp
    have hpK : A.coeff p.1 * B.coeff p.2 ≠ 0 := fun h0 => hp (by rw [h0, map_zero])
    have h1 : A.coeff p.1 ≠ 0 := left_ne_zero_of_mul hpK
    have h2 : B.coeff p.2 ≠ 0 := right_ne_zero_of_mul hpK
    have h1' : algebraMap K K' (A.coeff p.1) ≠ 0 :=
      fun h0 => h1 ((injective_iff_map_eq_zero _).mp (algebraMap K K').injective _ h0)
    have h2' : algebraMap K K' (B.coeff p.2) ≠ 0 :=
      fun h0 => h2 ((injective_iff_map_eq_zero _).mp (algebraMap K K').injective _ h0)
    rw [map_mul, val.hmul h1' h2']
    linarith [hA p.1 h1, hB p.2 h2]
  -- Finite ultrametric sum of terms strictly `> M` is strictly `> M`.
  have hne' : (Finset.antidiagonal k).sum (fun p => algebraMap K K' (A.coeff p.1 * B.coeff p.2)) ≠ 0 := by
    rw [← map_sum]
    exact fun h0 => hk ((injective_iff_map_eq_zero _).mp (algebraMap K K').injective _ h0)
  -- Pick the minimum valuation among nonzero terms in the finite sum.
  classical
  let T := (Finset.antidiagonal k).filter (fun p => algebraMap K K' (A.coeff p.1 * B.coeff p.2) ≠ 0)
  have hT_ne : T.Nonempty := by
    by_contra hE
    rw [Finset.not_nonempty_iff_eq_empty] at hE
    apply hne'
    refine Finset.sum_eq_zero (fun p hp => ?_)
    by_contra hnz
    have : p ∈ T := Finset.mem_filter.mpr ⟨hp, hnz⟩
    rw [hE] at this
    exact Finset.notMem_empty p this
  obtain ⟨p₀, hp₀_mem, hp₀_min⟩ := T.exists_min_image
    (fun p => val.v (algebraMap K K' (A.coeff p.1 * B.coeff p.2))) hT_ne
  have hge_min : val.v (algebraMap K K' (A.coeff p₀.1 * B.coeff p₀.2)) ≤
      val.v ((Finset.antidiagonal k).sum (fun p => algebraMap K K' (A.coeff p.1 * B.coeff p.2))) :=
    val.v_sum_ge _ _ (fun p hp hnz => hp₀_min p (Finset.mem_filter.mpr ⟨hp, hnz⟩)) hne'
  have hp₀_gt : M < val.v (algebraMap K K' (A.coeff p₀.1 * B.coeff p₀.2)) :=
    hsum_gt p₀ (Finset.mem_filter.mp hp₀_mem).1 (Finset.mem_filter.mp hp₀_mem).2
  exact lt_of_lt_of_le hp₀_gt hge_min

lemma hasCoeffValGt_mul_of_int_right {A B : K[X]} {M : ℝ}
    (hA : HasCoeffValGt val A M) (hB : IsIntegralPoly val B) :
    HasCoeffValGt val (A * B) M := by
  rw [mul_comm]; exact hasCoeffValGt_mul_of_int_left val hB hA

lemma isIntegralPoly_add {A B : K[X]} (hA : IsIntegralPoly val A) (hB : IsIntegralPoly val B) :
    IsIntegralPoly val (A + B) := by
  intro i hi
  rw [Polynomial.coeff_add] at hi ⊢
  rw [map_add]
  exact val.isIntegral_add (isIntegral_coeff_of_isIntegralPoly val hA i)
    (isIntegral_coeff_of_isIntegralPoly val hB i)
    (by rw [← map_add]; exact fun h0 => hi ((injective_iff_map_eq_zero _).mp (algebraMap K K').injective _ h0))

lemma isIntegralPoly_mul {A B : K[X]} (hA : IsIntegralPoly val A) (hB : IsIntegralPoly val B) :
    IsIntegralPoly val (A * B) := by
  intro k hk
  rw [Polynomial.coeff_mul] at hk ⊢
  rw [map_sum]
  exact val.isIntegral_sum _ _ (fun p _ => by
    rw [map_mul]
    exact val.isIntegral_mul (isIntegral_coeff_of_isIntegralPoly val hA p.1)
      (isIntegral_coeff_of_isIntegralPoly val hB p.2))
    (by rw [← map_sum]; exact fun h0 => hk ((injective_iff_map_eq_zero _).mp (algebraMap K K').injective _ h0))

lemma isIntegralPoly_pow {A : K[X]} (hA : IsIntegralPoly val A) (k : ℕ) :
    IsIntegralPoly val (A ^ k) := by
  induction k with
  | zero =>
    intro i hi
    rw [pow_zero, Polynomial.coeff_one] at hi ⊢
    split_ifs at hi ⊢ with h
    · rw [map_one, val.hone]
    · exact (hi rfl).elim
  | succ k ih => rw [pow_succ]; exact isIntegralPoly_mul val ih hA

lemma isIntegralPoly_derivative {A : K[X]} (hA : IsIntegralPoly val A) :
    IsIntegralPoly val A.derivative := by
  intro i hi
  rw [Polynomial.coeff_derivative, ← Nat.cast_succ] at hi ⊢
  rw [map_mul, map_natCast (algebraMap K K')]
  exact val.isIntegral_mul (isIntegral_coeff_of_isIntegralPoly val hA (i + 1))
    (val.isIntegral_natCast (i + 1))
    (by
      rw [← map_natCast (algebraMap K K'), ← map_mul]
      exact fun h0 => hi ((injective_iff_map_eq_zero _).mp (algebraMap K K').injective _ h0))

lemma isIntegralPoly_comp {A B : K[X]} (hA : IsIntegralPoly val A) (hB : IsIntegralPoly val B) :
    IsIntegralPoly val (A.comp B) := by
  rw [Polynomial.comp_eq_sum_left, Polynomial.sum_def]
  intro i hi
  rw [Polynomial.finsetSum_coeff] at hi ⊢
  rw [map_sum]
  exact val.isIntegral_sum _ _ (fun j _ => by
    have hterm : IsIntegralPoly val (C (A.coeff j) * B ^ j) := by
      refine isIntegralPoly_mul val ?_ (isIntegralPoly_pow val hB j)
      intro r hr
      rw [Polynomial.coeff_C] at hr ⊢
      split_ifs at hr ⊢ with hr0
      · exact hA j hr
      · exact (hr rfl).elim
    exact isIntegral_coeff_of_isIntegralPoly val hterm i)
    (by rw [← map_sum]; exact fun h0 => hi ((injective_iff_map_eq_zero _).mp (algebraMap K K').injective _ h0))

lemma hasCoeffValGt_derivative {F : K[X]} {M : ℝ} (hF : HasCoeffValGt val F M) :
    HasCoeffValGt val F.derivative M := by
  intro i hi
  rw [Polynomial.coeff_derivative, ← Nat.cast_succ] at hi ⊢
  have h1 : F.coeff (i + 1) ≠ 0 := left_ne_zero_of_mul hi
  have h2 : ((i + 1 : ℕ) : K) ≠ 0 := right_ne_zero_of_mul hi
  have h1' : algebraMap K K' (F.coeff (i + 1)) ≠ 0 :=
    fun h0 => h1 ((injective_iff_map_eq_zero _).mp (algebraMap K K').injective _ h0)
  have h2' : algebraMap K K' ((i + 1 : ℕ) : K) ≠ 0 :=
    fun h0 => h2 ((injective_iff_map_eq_zero _).mp (algebraMap K K').injective _ h0)
  rw [map_mul, val.hmul h1' h2', map_natCast]
  linarith [hF (i + 1) h1, val.isIntegral_natCast (i + 1) (by simpa using h2')]

/-- Strict `> M` version of `hasCoeffValGe_modByMonic`: reducing a polynomial with all nonzero
coefficients of valuation `> M` modulo a monic integral polynomial `P` keeps every nonzero
coefficient strictly `> M`! -/
theorem hasCoeffValGt_modByMonic {P : K[X]} (hP_monic : P.Monic) (hP_int : IsIntegralPoly val P)
    {M : ℝ} {R : K[X]} (hR : HasCoeffValGt val R M) :
    HasCoeffValGt val (R %ₘ P) M := by
  by_cases hR0 : R = 0
  · rw [hR0, Polynomial.zero_modByMonic]; exact hasCoeffValGt_zero val M
  · -- Finite nonzero support of `R` achieves a minimum valuation `b > M`; apply `hasCoeffValGe_modByMonic`!
    classical
    let S := (Finset.range (R.natDegree + 1)).filter (fun i => R.coeff i ≠ 0)
    have hS_ne : S.Nonempty := ⟨R.natDegree, Finset.mem_filter.mpr
      ⟨Finset.mem_range.mpr (Nat.lt_succ_self _), Polynomial.leadingCoeff_ne_zero.mpr hR0⟩⟩
    obtain ⟨i₀, hi₀_mem, hi₀_min⟩ := S.exists_min_image
      (fun i => val.v (algebraMap K K' (R.coeff i))) hS_ne
    set b := val.v (algebraMap K K' (R.coeff i₀))
    have hb_gt : M < b := hR i₀ (Finset.mem_filter.mp hi₀_mem).2
    have hR_ge : HasCoeffValGe val R b := fun i hi =>
      hi₀_min i (Finset.mem_filter.mpr
        ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le (Polynomial.le_natDegree_of_ne_zero hi)), hi⟩)
    have hmod_ge := hasCoeffValGe_modByMonic val hP_monic hP_int R hR_ge
    exact fun i hi => lt_of_lt_of_le hb_gt (hmod_ge i hi)

lemma hasCoeffValGt_pow_sub {A B : K[X]} {M : ℝ}
    (hA : IsIntegralPoly val A) (hB : IsIntegralPoly val B) (hAB : HasCoeffValGt val (A - B) M)
    (k : ℕ) :
    HasCoeffValGt val (A ^ k - B ^ k) M := by
  induction k with
  | zero => rw [pow_zero, pow_zero, sub_self]; exact hasCoeffValGt_zero val M
  | succ k ih =>
    have hid : A ^ (k + 1) - B ^ (k + 1) = (A - B) * A ^ k + B * (A ^ k - B ^ k) := by ring
    rw [hid]
    exact hasCoeffValGt_add val
      (hasCoeffValGt_mul_of_int_right val hAB (isIntegralPoly_pow val hA k))
      (hasCoeffValGt_mul_of_int_left val hB ih)

/-- Integral polynomial composition Lipschitz in the left argument (`v1` lines 346--350). -/
theorem hasCoeffValGt_comp_sub_left {F F' G : K[X]} {M : ℝ}
    (hFF' : HasCoeffValGt val (F - F') M) (hG : IsIntegralPoly val G) :
    HasCoeffValGt val (F.comp G - F'.comp G) M := by
  rw [← Polynomial.sub_comp, Polynomial.comp_eq_sum_left, Polynomial.sum_def]
  refine hasCoeffValGt_sum val _ _ (fun i _ => ?_)
  by_cases hci : (F - F').coeff i = 0
  · rw [hci, map_zero, zero_mul]; exact hasCoeffValGt_zero val M
  · refine hasCoeffValGt_mul_of_int_right val ?_ (isIntegralPoly_pow val hG i)
    intro r hr
    rw [Polynomial.coeff_C] at hr ⊢
    split_ifs at hr ⊢ with hr0
    · exact hFF' i hr
    · exact (hr rfl).elim

/-- Integral polynomial composition Lipschitz in the right argument (`v1` lines 346--350). -/
theorem hasCoeffValGt_comp_sub_right {F G G' : K[X]} {M : ℝ}
    (hF : IsIntegralPoly val F) (hG : IsIntegralPoly val G) (hG' : IsIntegralPoly val G')
    (hGG' : HasCoeffValGt val (G - G') M) :
    HasCoeffValGt val (F.comp G - F.comp G') M := by
  rw [Polynomial.comp_eq_sum_left, Polynomial.comp_eq_sum_left,
      Polynomial.sum_def, Polynomial.sum_def, ← Finset.sum_sub_distrib]
  refine hasCoeffValGt_sum val _ _ (fun i _ => ?_)
  rw [← mul_sub]
  exact hasCoeffValGt_C_mul val (isIntegral_coeff_of_isIntegralPoly val hF i)
    (hasCoeffValGt_pow_sub val hG hG' hGG' i)

/-- Integral Euclidean quotient of an integral polynomial by a monic integral polynomial is
integral (`v1` line 350). -/
theorem isIntegralPoly_divByMonic {P : K[X]} (hP_monic : P.Monic) (hP_int : IsIntegralPoly val P) :
    ∀ (R : K[X]), IsIntegralPoly val R → IsIntegralPoly val (R /ₘ P) := by
  intro R
  induction hn : R.natDegree using Nat.strong_induction_on generalizing R with
  | h d ih =>
    intro hR
    by_cases hR0 : R = 0
    · rw [hR0, Polynomial.zero_divByMonic]; intro i hi; simp at hi
    · by_cases hlt : R.natDegree < P.natDegree
      · rw [Polynomial.divByMonic_eq_zero_iff hP_monic |>.mpr (Polynomial.degree_lt_degree hlt)]
        intro i hi; simp at hi
      · by_cases hP1 : P.natDegree = 0
        · have hPe1 : P = 1 := Polynomial.eq_one_of_monic_natDegree_zero hP_monic hP1
          rw [hPe1, Polynomial.divByMonic_one]; exact hR
        · set k := R.natDegree - P.natDegree
          set a := R.leadingCoeff
          set Q₀ : K[X] := C a * X ^ k
          set R' : K[X] := R - Q₀ * P
          have hQ₀_int : IsIntegralPoly val Q₀ := by
            intro i hi
            dsimp [Q₀] at hi ⊢
            rw [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow] at hi ⊢
            split_ifs at hi ⊢ with hik
            · rw [mul_one] at hi ⊢; exact hR R.natDegree hi
            · simp at hi
          have hR'_int : IsIntegralPoly val R' := by
            dsimp [R']
            rw [sub_eq_add_neg]
            refine isIntegralPoly_add val hR (fun i hi => ?_)
            rw [Polynomial.coeff_neg] at hi ⊢
            rw [map_neg, val.hneg]
            exact isIntegralPoly_mul val hQ₀_int hP_int i (neg_ne_zero.mp hi)
          have hdiv_eq : R /ₘ P = Q₀ + R' /ₘ P := by
            have hmod_eq : R' %ₘ P = R %ₘ P := by
              dsimp [R']
              rw [Polynomial.sub_modByMonic,
                  (Polynomial.modByMonic_eq_zero_iff_dvd hP_monic).mpr (dvd_mul_left P Q₀), sub_zero]
            have h1 : R %ₘ P + P * (R /ₘ P) = R := Polynomial.modByMonic_add_div R P
            have h2 : R' %ₘ P + P * (R' /ₘ P) = R' := Polynomial.modByMonic_add_div R' P
            have h3 : P * (R /ₘ P) = P * (Q₀ + R' /ₘ P) := by
              have hRdef : R' = R - Q₀ * P := rfl
              rw [hmod_eq] at h2
              linear_combination h1 - h2 - hRdef
            exact mul_left_cancel₀ hP_monic.ne_zero h3
          rw [hdiv_eq]
          by_cases hR'0 : R' = 0
          · rw [hR'0, Polynomial.zero_divByMonic, add_zero]; exact hQ₀_int
          · have hR'_lt : R'.natDegree < d := by
              rw [← hn]
              refine (Polynomial.natDegree_lt_iff_degree_lt hR'0).mpr ?_
              refine (Polynomial.degree_lt_iff_coeff_zero _ _).mpr (fun m hm => ?_)
              dsimp [R', Q₀]
              rw [Polynomial.coeff_sub, mul_assoc, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow_mul']
              by_cases hmeq : m = R.natDegree
              · subst hmeq
                have hk_le : k ≤ R.natDegree := Nat.sub_le _ _
                simp only [hk_le, ↓reduceIte]
                rw [show R.natDegree - k = P.natDegree by omega,
                    hP_monic.coeff_natDegree, mul_one, show a = R.coeff R.natDegree from rfl, sub_self]
              · have hm_gt : R.natDegree < m := lt_of_le_of_ne hm (Ne.symm hmeq)
                rw [Polynomial.coeff_eq_zero_of_natDegree_lt hm_gt, zero_sub, neg_eq_zero]
                split_ifs with hik
                · rw [Polynomial.coeff_eq_zero_of_natDegree_lt (by omega), mul_zero]
                · exact mul_zero a
            exact isIntegralPoly_add val hQ₀_int (ih R'.natDegree hR'_lt R' rfl hR'_int)

/-- Perturbation of the monic integral modulus `P → P'` preserves `R %ₘ P` to valuation `> M`
(`v1` lines 349--350)! -/
theorem hasCoeffValGt_modByMonic_sub_modulus {P P' R : K[X]} {M : ℝ}
    (hP_monic : P.Monic) (hP'_monic : P'.Monic)
    (hP_int : IsIntegralPoly val P) (hP'_int : IsIntegralPoly val P')
    (hPP' : HasCoeffValGt val (P - P') M)
    (hR_int : IsIntegralPoly val R)
    (hdeg_eq : P.natDegree = P'.natDegree) :
    HasCoeffValGt val (R %ₘ P - R %ₘ P') M := by
  -- Write `R = Q * P + (R %ₘ P) = Q * P' + (Q * (P - P') + R %ₘ P)`.
  -- Since `deg(R %ₘ P) < deg P = deg P'`, reducing mod `P'` gives
  -- `R %ₘ P' = (Q * (P - P')) %ₘ P' + R %ₘ P`, so `R %ₘ P - R %ₘ P' = -((Q * (P - P')) %ₘ P')`!
  set Q := R /ₘ P
  have hQ_int : IsIntegralPoly val Q := isIntegralPoly_divByMonic val hP_monic hP_int R hR_int
  have hdecomp : R = Q * P' + (Q * (P - P') + R %ₘ P) := by
    have h1 : R %ₘ P + P * Q = R := Polynomial.modByMonic_add_div R P
    linear_combination -h1
  have hrem_self : (R %ₘ P) %ₘ P' = R %ₘ P := by
    by_cases hP'1 : P'.natDegree = 0
    · have hPe1 : P' = 1 := Polynomial.eq_one_of_monic_natDegree_zero hP'_monic hP'1
      have hP1 : P = 1 := Polynomial.eq_one_of_monic_natDegree_zero hP_monic (hdeg_eq.trans hP'1)
      rw [hPe1, hP1, Polynomial.modByMonic_one, Polynomial.modByMonic_one]
    · have hP_pos : 0 < P.natDegree := by omega
      have hlt : (R %ₘ P).degree < P'.degree := by
        rw [Polynomial.degree_eq_natDegree hP'_monic.ne_zero, ← hdeg_eq,
            ← Polynomial.degree_eq_natDegree hP_monic.ne_zero]
        exact Polynomial.degree_modByMonic_lt R hP_monic
      exact (Polynomial.modByMonic_eq_self_iff hP'_monic).mpr hlt
  have hmod_eq : R %ₘ P' = (Q * (P - P')) %ₘ P' + R %ₘ P := by
    conv_lhs => rw [hdecomp]
    rw [Polynomial.add_modByMonic, Polynomial.add_modByMonic,
        (Polynomial.modByMonic_eq_zero_iff_dvd hP'_monic).mpr (dvd_mul_left P' Q),
        zero_add, hrem_self]
  have hdiff : R %ₘ P - R %ₘ P' = -((Q * (P - P')) %ₘ P') := by
    rw [hmod_eq]; ring
  rw [hdiff]
  exact hasCoeffValGt_neg val
    (hasCoeffValGt_modByMonic val hP'_monic hP'_int
      (hasCoeffValGt_mul_of_int_left val hQ_int hPP'))

/-- **Full Section 3.1 Exact-to-Approximate Preservation Theorem (`v1` lines 328--351):**
Given exact integral Galois polynomials `(P_exact, A_exact g)` over a valued field `(K, val)`
satisfying the exact `mod P_exact` relations and derivative/difference minima, ANY integral
approximations `(P_approx, A_approx g)` matching `(P_exact, A_exact g)` to strict coefficient
valuation error `> M` (with `D < M` and `P_approx.natDegree = P_exact.natDegree`) AUTOMATICALLY
retain ALL FIVE specialization estimates:
1. `HasMinCoeffVal val P_approx.derivative D`,
2. `HasMinCoeffVal val ((P_approx.derivative.comp (A_approx g)) %ₘ P_approx) D`,
3. `HasCoeffValGt val ((P_approx.comp (A_approx g)) %ₘ P_approx) M`,
4. `HasCoeffValGt val (((A_approx g).comp (A_approx h) - A_approx (h * g)) %ₘ P_approx) M`,
5. `∀ g ≠ h, ∃ b ≤ D, HasMinCoeffVal val (A_approx g - A_approx h) b`. -/
theorem approx_preserves_minima_and_remainders
    {J : Type*} [Group J] {D M : ℝ} (hDM : D < M)
    {P_exact P_approx : K[X]} {A_exact A_approx : J → K[X]}
    (hPe_monic : P_exact.Monic) (hPa_monic : P_approx.Monic)
    (hdeg_eq : P_exact.natDegree = P_approx.natDegree)
    (hPe_int : IsIntegralPoly val P_exact) (hPa_int : IsIntegralPoly val P_approx)
    (hAe_int : ∀ g, IsIntegralPoly val (A_exact g))
    (hAa_int : ∀ g, IsIntegralPoly val (A_approx g))
    (hP_err : HasCoeffValGt val (P_approx - P_exact) M)
    (hA_err : ∀ g, HasCoeffValGt val (A_approx g - A_exact g) M)
    (hPe_comp : ∀ g, (P_exact.comp (A_exact g)) %ₘ P_exact = 0)
    (hAe_comp : ∀ g h, ((A_exact g).comp (A_exact h) - A_exact (h * g)) %ₘ P_exact = 0)
    (hPe_deriv : HasMinCoeffVal val P_exact.derivative D)
    (hPe_deriv_comp : ∀ g, HasMinCoeffVal val ((P_exact.derivative.comp (A_exact g)) %ₘ P_exact) D)
    (hAe_diff : ∀ g h, g ≠ h → ∃ b : ℝ, b ≤ D ∧ HasMinCoeffVal val (A_exact g - A_exact h) b) :
    HasMinCoeffVal val P_approx.derivative D ∧
    (∀ g, HasMinCoeffVal val ((P_approx.derivative.comp (A_approx g)) %ₘ P_approx) D) ∧
    (∀ g, HasCoeffValGt val ((P_approx.comp (A_approx g)) %ₘ P_approx) M) ∧
    (∀ g h, HasCoeffValGt val (((A_approx g).comp (A_approx h) - A_approx (h * g)) %ₘ P_approx) M) ∧
    (∀ g h, g ≠ h → ∃ b : ℝ, b ≤ D ∧ HasMinCoeffVal val (A_approx g - A_approx h) b) := by
  have hP_err_sym : HasCoeffValGt val (P_exact - P_approx) M := by
    rw [show P_exact - P_approx = -(P_approx - P_exact) by ring]
    exact hasCoeffValGt_neg val hP_err
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · -- (1) `P_approx.derivative`
    have hsplit : P_approx.derivative = P_exact.derivative + (P_approx - P_exact).derivative := by
      rw [Polynomial.derivative_sub]; ring
    rw [hsplit]
    exact hasMinCoeffVal_add_of_gt val hPe_deriv fun i hi =>
      lt_trans hDM (hasCoeffValGt_derivative val hP_err i hi)
  · -- (2) `(P_approx.derivative.comp (A_approx g)) %ₘ P_approx`
    intro g
    set E := (P_approx.derivative.comp (A_approx g)) %ₘ P_approx -
      (P_exact.derivative.comp (A_exact g)) %ₘ P_exact
    have hE_gt : HasCoeffValGt val E M := by
      have h1 : E =
          ((P_approx.derivative.comp (A_approx g) - P_exact.derivative.comp (A_approx g)) %ₘ P_approx) +
          ((P_exact.derivative.comp (A_approx g) - P_exact.derivative.comp (A_exact g)) %ₘ P_approx) +
          ((P_exact.derivative.comp (A_exact g)) %ₘ P_approx -
            (P_exact.derivative.comp (A_exact g)) %ₘ P_exact) := by
        dsimp [E]
        rw [Polynomial.sub_modByMonic, Polynomial.sub_modByMonic]
        ring
      rw [h1]
      refine hasCoeffValGt_add val (hasCoeffValGt_add val ?_ ?_) ?_
      · exact hasCoeffValGt_modByMonic val hPa_monic hPa_int
          (hasCoeffValGt_comp_sub_left val (by rw [← Polynomial.derivative_sub]; exact hasCoeffValGt_derivative val hP_err)
            (hAa_int g))
      · exact hasCoeffValGt_modByMonic val hPa_monic hPa_int
          (hasCoeffValGt_comp_sub_right val (isIntegralPoly_derivative val hPe_int)
            (hAa_int g) (hAe_int g) (hA_err g))
      · exact hasCoeffValGt_modByMonic_sub_modulus val hPa_monic hPe_monic hPa_int hPe_int
          hP_err (isIntegralPoly_comp val (isIntegralPoly_derivative val hPe_int) (hAe_int g))
          hdeg_eq.symm
    have hsplit : (P_approx.derivative.comp (A_approx g)) %ₘ P_approx =
        (P_exact.derivative.comp (A_exact g)) %ₘ P_exact + E := by
      dsimp [E]; ring
    rw [hsplit]
    exact hasMinCoeffVal_add_of_gt val (hPe_deriv_comp g) fun i hi => lt_trans hDM (hE_gt i hi)
  · -- (3) `(P_approx.comp (A_approx g)) %ₘ P_approx`
    intro g
    have h1 : (P_approx.comp (A_approx g)) %ₘ P_approx =
        ((P_approx.comp (A_approx g) - P_exact.comp (A_approx g)) %ₘ P_approx) +
        ((P_exact.comp (A_approx g) - P_exact.comp (A_exact g)) %ₘ P_approx) +
        ((P_exact.comp (A_exact g)) %ₘ P_approx - (P_exact.comp (A_exact g)) %ₘ P_exact) := by
      rw [hPe_comp g, sub_zero, Polynomial.sub_modByMonic, Polynomial.sub_modByMonic]
      ring
    rw [h1]
    refine hasCoeffValGt_add val (hasCoeffValGt_add val ?_ ?_) ?_
    · exact hasCoeffValGt_modByMonic val hPa_monic hPa_int
        (hasCoeffValGt_comp_sub_left val hP_err (hAa_int g))
    · exact hasCoeffValGt_modByMonic val hPa_monic hPa_int
        (hasCoeffValGt_comp_sub_right val hPe_int (hAa_int g) (hAe_int g) (hA_err g))
    · exact hasCoeffValGt_modByMonic_sub_modulus val hPa_monic hPe_monic hPa_int hPe_int
        hP_err (isIntegralPoly_comp val hPe_int (hAe_int g)) hdeg_eq.symm
  · -- (4) `((A_approx g).comp (A_approx h) - A_approx (h * g)) %ₘ P_approx`
    intro g h
    set R_a := (A_approx g).comp (A_approx h) - A_approx (h * g)
    set R_e := (A_exact g).comp (A_exact h) - A_exact (h * g)
    have hR_e_int : IsIntegralPoly val R_e := by
      dsimp [R_e]
      rw [sub_eq_add_neg]
      refine isIntegralPoly_add val (isIntegralPoly_comp val (hAe_int g) (hAe_int h)) (fun i hi => ?_)
      rw [Polynomial.coeff_neg] at hi ⊢
      rw [map_neg, val.hneg]
      exact hAe_int (h * g) i (neg_ne_zero.mp hi)
    have hRa_Re : HasCoeffValGt val (R_a - R_e) M := by
      have hid : R_a - R_e =
          ((A_approx g).comp (A_approx h) - (A_exact g).comp (A_approx h)) +
          ((A_exact g).comp (A_approx h) - (A_exact g).comp (A_exact h)) -
          (A_approx (h * g) - A_exact (h * g)) := by
        dsimp [R_a, R_e]; ring
      rw [hid]
      exact hasCoeffValGt_sub val
        (hasCoeffValGt_add val
          (hasCoeffValGt_comp_sub_left val (hA_err g) (hAa_int h))
          (hasCoeffValGt_comp_sub_right val (hAe_int g) (hAa_int h) (hAe_int h) (hA_err h)))
        (hA_err (h * g))
    have h1 : R_a %ₘ P_approx = ((R_a - R_e) %ₘ P_approx) + (R_e %ₘ P_approx - R_e %ₘ P_exact) := by
      rw [hAe_comp g h, sub_zero, Polynomial.sub_modByMonic R_a R_e P_approx]
      ring
    rw [h1]
    exact hasCoeffValGt_add val
      (hasCoeffValGt_modByMonic val hPa_monic hPa_int hRa_Re)
      (hasCoeffValGt_modByMonic_sub_modulus val hPa_monic hPe_monic hPa_int hPe_int
        hP_err hR_e_int hdeg_eq.symm)
  · -- (5) `A_approx g - A_approx h`
    intro g h hne
    obtain ⟨b, hbD, hmin⟩ := hAe_diff g h hne
    refine ⟨b, hbD, ?_⟩
    have hsplit : A_approx g - A_approx h =
        (A_exact g - A_exact h) + ((A_approx g - A_exact g) - (A_approx h - A_exact h)) := by
      ring
    rw [hsplit]
    have hdiff_gt := hasCoeffValGt_sub val (hA_err g) (hA_err h)
    exact hasMinCoeffVal_add_of_gt val hmin fun i hi =>
      lt_of_le_of_lt hbD (lt_trans hDM (hdiff_gt i hi))

end ExactToApproxPartB

/-! ### Part C: Complete Multiplicative Galois-Invariant Valuation on `AdjoinRoot P`
for Any Shifted-Eisenstein Polynomial `P` (`v1` lines 391--397) -/

section EisensteinAdjoinRootPartC

variable {K : Type*} [Field K]

/-- Weighted polynomial valuation `wVal val q e_K f = min_{i : f_i ≠ 0} (val.v (f_i) + i / (q * e_K))`
(and `0` for `f = 0`) associated to an Eisenstein extension of degree `q` over `(K, val)`. -/
noncomputable def eisensteinWVal (val : FieldAdditiveValuation K) (q : ℕ) (e_K : ℝ)
    (f : K[X]) : ℝ :=
  open Classical in
  if h : f.support.Nonempty then
    f.support.inf' h (fun i => val.v (f.coeff i) + (i : ℝ) / ((q : ℝ) * e_K))
  else 0

lemma eisensteinWVal_le (val : FieldAdditiveValuation K) (q : ℕ) (e_K : ℝ)
    {f : K[X]} {i : ℕ} (hi : f.coeff i ≠ 0) :
    eisensteinWVal val q e_K f ≤ val.v (f.coeff i) + (i : ℝ) / ((q : ℝ) * e_K) := by
  classical
  have hmem : i ∈ f.support := Polynomial.mem_support_iff.mpr hi
  have hne : f.support.Nonempty := ⟨i, hmem⟩
  simp only [eisensteinWVal, hne, ↓reduceDIte]
  exact Finset.inf'_le (fun j => val.v (f.coeff j) + (j : ℝ) / ((q : ℝ) * e_K)) hmem

lemma exists_eq_eisensteinWVal (val : FieldAdditiveValuation K) (q : ℕ) (e_K : ℝ)
    {f : K[X]} (hf : f ≠ 0) :
    ∃ i : ℕ, f.coeff i ≠ 0 ∧
      eisensteinWVal val q e_K f = val.v (f.coeff i) + (i : ℝ) / ((q : ℝ) * e_K) := by
  classical
  have hne : f.support.Nonempty := Polynomial.support_nonempty.mpr hf
  obtain ⟨i, hi_mem, hi_eq⟩ := Finset.exists_mem_eq_inf' hne
    (fun j => val.v (f.coeff j) + (j : ℝ) / ((q : ℝ) * e_K))
  refine ⟨i, Polynomial.mem_support_iff.mp hi_mem, ?_⟩
  simp only [eisensteinWVal, hne, ↓reduceDIte]
  exact hi_eq

lemma eisensteinWVal_ge_of_forall (val : FieldAdditiveValuation K) (q : ℕ) (e_K : ℝ)
    {f : K[X]} (hf : f ≠ 0) {b : ℝ}
    (hb : ∀ i : ℕ, f.coeff i ≠ 0 → b ≤ val.v (f.coeff i) + (i : ℝ) / ((q : ℝ) * e_K)) :
    b ≤ eisensteinWVal val q e_K f := by
  obtain ⟨i, hi, heq⟩ := exists_eq_eisensteinWVal val q e_K hf
  rw [heq]; exact hb i hi

lemma eisensteinWVal_gt_of_forall (val : FieldAdditiveValuation K) (q : ℕ) (e_K : ℝ)
    {f : K[X]} (hf : f ≠ 0) {b : ℝ}
    (hb : ∀ i : ℕ, f.coeff i ≠ 0 → b < val.v (f.coeff i) + (i : ℝ) / ((q : ℝ) * e_K)) :
    b < eisensteinWVal val q e_K f := by
  obtain ⟨i, hi, heq⟩ := exists_eq_eisensteinWVal val q e_K hf
  rw [heq]; exact hb i hi

lemma eisensteinWVal_neg (val : FieldAdditiveValuation K) (q : ℕ) (e_K : ℝ) (f : K[X]) :
    eisensteinWVal val q e_K (-f) = eisensteinWVal val q e_K f := by
  by_cases hf : f = 0
  · subst hf; simp [eisensteinWVal]
  · apply le_antisymm
    · obtain ⟨i, hi, heq⟩ := exists_eq_eisensteinWVal val q e_K hf
      have hni : (-f).coeff i ≠ 0 := by rw [Polynomial.coeff_neg]; exact neg_ne_zero.mpr hi
      have hle := eisensteinWVal_le val q e_K hni
      rw [Polynomial.coeff_neg, val.hneg, ← heq] at hle
      exact hle
    · obtain ⟨i, hi, heq⟩ := exists_eq_eisensteinWVal val q e_K (neg_ne_zero.mpr hf)
      have hfi : f.coeff i ≠ 0 := by rw [Polynomial.coeff_neg] at hi; exact neg_ne_zero.mp hi
      have hle := eisensteinWVal_le val q e_K hfi
      rw [← val.hneg (f.coeff i), ← Polynomial.coeff_neg, ← heq] at hle
      exact hle

lemma eisensteinWVal_add_ge (val : FieldAdditiveValuation K) (q : ℕ) (e_K : ℝ)
    {f g : K[X]} (_hf : f ≠ 0) (_hg : g ≠ 0) (hfg : f + g ≠ 0) :
    min (eisensteinWVal val q e_K f) (eisensteinWVal val q e_K g) ≤
      eisensteinWVal val q e_K (f + g) := by
  apply eisensteinWVal_ge_of_forall val q e_K hfg
  intro i hi
  rw [Polynomial.coeff_add] at hi ⊢
  by_cases hfi : f.coeff i = 0
  · rw [hfi, zero_add] at hi ⊢
    exact le_trans (min_le_right _ _) (eisensteinWVal_le val q e_K hi)
  · by_cases hgi : g.coeff i = 0
    · rw [hgi, add_zero] at hi ⊢
      exact le_trans (min_le_left _ _) (eisensteinWVal_le val q e_K hfi)
    · have hu := val.hultra hfi hgi hi
      have h1 := eisensteinWVal_le val q e_K hfi
      have h2 := eisensteinWVal_le val q e_K hgi
      have hm1 : min (eisensteinWVal val q e_K f) (eisensteinWVal val q e_K g) ≤
          val.v (f.coeff i) + (i : ℝ) / ((q : ℝ) * e_K) := le_trans (min_le_left _ _) h1
      have hm2 : min (eisensteinWVal val q e_K f) (eisensteinWVal val q e_K g) ≤
          val.v (g.coeff i) + (i : ℝ) / ((q : ℝ) * e_K) := le_trans (min_le_right _ _) h2
      rcases min_cases (val.v (f.coeff i)) (val.v (g.coeff i)) with ⟨hmin, _⟩ | ⟨hmin, _⟩
      · rw [hmin] at hu; linarith
      · rw [hmin] at hu; linarith

lemma eisensteinWVal_C (val : FieldAdditiveValuation K) (q : ℕ) (e_K : ℝ) {a : K} (ha : a ≠ 0) :
    eisensteinWVal val q e_K (C a) = val.v a := by
  obtain ⟨i, hi, heq⟩ := exists_eq_eisensteinWVal val q e_K (Polynomial.C_ne_zero.mpr ha)
  rw [Polynomial.coeff_C] at hi
  split_ifs at hi with hi0
  · subst hi0; rw [heq, Polynomial.coeff_C_zero]; simp
  · exact (hi rfl).elim

lemma eisensteinWVal_C_mul_X_pow (val : FieldAdditiveValuation K) (q : ℕ) (e_K : ℝ)
    {a : K} (ha : a ≠ 0) (k : ℕ) :
    eisensteinWVal val q e_K (C a * X ^ k) = val.v a + (k : ℝ) / ((q : ℝ) * e_K) := by
  have hne : C a * X ^ k ≠ 0 := mul_ne_zero (Polynomial.C_ne_zero.mpr ha) (pow_ne_zero k Polynomial.X_ne_zero)
  obtain ⟨i, hi, heq⟩ := exists_eq_eisensteinWVal val q e_K hne
  rw [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow] at hi
  split_ifs at hi with hik
  · subst hik; rw [heq, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow_self, mul_one]
  · simp at hi

/-- For `f ≠ 0` of degree `< q` over a discrete `(1/e_K) ℤ`-valued field, the weighted minimum
`eisensteinWVal` is achieved at a UNIQUE index `i₀ < q`! -/
lemma eisensteinWVal_unique_min_of_deg_lt
    (val : FieldAdditiveValuation K) {q : ℕ} {e_K : ℝ} (hq : 0 < q) (he_K : 0 < e_K)
    (hLat : ∀ a : K, a ≠ 0 → ∃ k : ℤ, val.v a = (k : ℝ) / e_K)
    {f : K[X]} (hf : f ≠ 0) (hdeg : ∀ i : ℕ, q ≤ i → f.coeff i = 0) :
    ∃ i₀ : ℕ, i₀ < q ∧ f.coeff i₀ ≠ 0 ∧
      eisensteinWVal val q e_K f = val.v (f.coeff i₀) + (i₀ : ℝ) / ((q : ℝ) * e_K) ∧
      ∀ j : ℕ, j ≠ i₀ → f.coeff j ≠ 0 →
        eisensteinWVal val q e_K f < val.v (f.coeff j) + (j : ℝ) / ((q : ℝ) * e_K) := by
  obtain ⟨i₀, hi₀_ne, hi₀_eq⟩ := exists_eq_eisensteinWVal val q e_K hf
  have hi₀_lt : i₀ < q := by
    by_contra hge; exact hi₀_ne (hdeg i₀ (Nat.le_of_not_lt hge))
  refine ⟨i₀, hi₀_lt, hi₀_ne, hi₀_eq, fun j hj_ne hfj => ?_⟩
  have hj_lt : j < q := by
    by_contra hge; exact hfj (hdeg j (Nat.le_of_not_lt hge))
  refine lt_of_le_of_ne (eisensteinWVal_le val q e_K hfj) (fun heq => ?_)
  rw [hi₀_eq] at heq
  obtain ⟨k₁, hk₁⟩ := hLat (f.coeff i₀) hi₀_ne
  obtain ⟨k₂, hk₂⟩ := hLat (f.coeff j) hfj
  rw [hk₁, hk₂] at heq
  have hqe : (q : ℝ) * e_K ≠ 0 := mul_ne_zero (Nat.cast_ne_zero.mpr hq.ne') he_K.ne'
  have h1 : ((k₁ : ℝ) * (q : ℝ) + (i₀ : ℝ)) / ((q : ℝ) * e_K) =
      ((k₂ : ℝ) * (q : ℝ) + (j : ℝ)) / ((q : ℝ) * e_K) := by
    have ha : (k₁ : ℝ) / e_K + (i₀ : ℝ) / ((q : ℝ) * e_K) =
        ((k₁ : ℝ) * (q : ℝ) + (i₀ : ℝ)) / ((q : ℝ) * e_K) := by field_simp
    have hb : (k₂ : ℝ) / e_K + (j : ℝ) / ((q : ℝ) * e_K) =
        ((k₂ : ℝ) * (q : ℝ) + (j : ℝ)) / ((q : ℝ) * e_K) := by field_simp
    rw [← ha, ← hb]; exact heq
  have h2 : (k₁ : ℝ) * (q : ℝ) + (i₀ : ℝ) = (k₂ : ℝ) * (q : ℝ) + (j : ℝ) :=
    (div_left_inj' hqe).mp h1
  have h3 : k₁ * (q : ℤ) + (i₀ : ℤ) = k₂ * (q : ℤ) + (j : ℤ) := by exact_mod_cast h2
  have hmod : (k₁ * (q : ℤ) + (i₀ : ℤ)) % (q : ℤ) = (k₂ * (q : ℤ) + (j : ℤ)) % (q : ℤ) :=
    congrArg (· % (q : ℤ)) h3
  rw [Int.mul_add_emod_self_right, Int.mul_add_emod_self_right,
      Int.emod_eq_of_lt (Int.natCast_nonneg i₀) (by exact_mod_cast hi₀_lt),
      Int.emod_eq_of_lt (Int.natCast_nonneg j) (by exact_mod_cast hj_lt)] at hmod
  exact hj_ne (Int.ofNat.inj hmod.symm)

/-- Product of two nonzero polynomials of degree `< q` has a UNIQUE minimum-weight term at
`k₀ = i₀ + j₀ < 2q` with exact weight `wVal f + wVal g`! -/
lemma eisensteinWVal_mul_unique_min_of_deg_lt
    (val : FieldAdditiveValuation K) {q : ℕ} {e_K : ℝ} (hq : 0 < q) (he_K : 0 < e_K)
    (hLat : ∀ a : K, a ≠ 0 → ∃ k : ℤ, val.v a = (k : ℝ) / e_K)
    {f g : K[X]} (hf : f ≠ 0) (hg : g ≠ 0)
    (hf_deg : ∀ i : ℕ, q ≤ i → f.coeff i = 0)
    (hg_deg : ∀ j : ℕ, q ≤ j → g.coeff j = 0) :
    ∃ k₀ : ℕ, k₀ < 2 * q ∧ (f * g).coeff k₀ ≠ 0 ∧
      val.v ((f * g).coeff k₀) + (k₀ : ℝ) / ((q : ℝ) * e_K) =
        eisensteinWVal val q e_K f + eisensteinWVal val q e_K g ∧
      ∀ k : ℕ, k ≠ k₀ → (f * g).coeff k ≠ 0 →
        eisensteinWVal val q e_K f + eisensteinWVal val q e_K g <
          val.v ((f * g).coeff k) + (k : ℝ) / ((q : ℝ) * e_K) := by
  obtain ⟨i₀, hi₀_lt, hi₀_ne, hi₀_eq, hi₀_min⟩ :=
    eisensteinWVal_unique_min_of_deg_lt val hq he_K hLat hf hf_deg
  obtain ⟨j₀, hj₀_lt, hj₀_ne, hj₀_eq, hj₀_min⟩ :=
    eisensteinWVal_unique_min_of_deg_lt val hq he_K hLat hg hg_deg
  set W := eisensteinWVal val q e_K f + eisensteinWVal val q e_K g
  have hpair_ge : ∀ a b : ℕ, f.coeff a ≠ 0 → g.coeff b ≠ 0 →
      W ≤ val.v (f.coeff a * g.coeff b) + ((a + b : ℕ) : ℝ) / ((q : ℝ) * e_K) := by
    intro a b ha hb
    rw [val.hmul ha hb, Nat.cast_add, add_div]
    linarith [eisensteinWVal_le val q e_K ha, eisensteinWVal_le val q e_K hb]
  have hpair_gt : ∀ a b : ℕ, (a, b) ≠ (i₀, j₀) → f.coeff a ≠ 0 → g.coeff b ≠ 0 →
      W < val.v (f.coeff a * g.coeff b) + ((a + b : ℕ) : ℝ) / ((q : ℝ) * e_K) := by
    intro a b hne ha hb
    rw [val.hmul ha hb, Nat.cast_add, add_div]
    by_cases ha_eq : a = i₀
    · have hb_ne : b ≠ j₀ := fun hb_eq => hne (Prod.ext ha_eq hb_eq)
      linarith [eisensteinWVal_le val q e_K ha, hj₀_min b hb_ne hb]
    · linarith [hi₀_min a ha_eq ha, eisensteinWVal_le val q e_K hb]
  refine ⟨i₀ + j₀, by omega, ?_, ?_, ?_⟩
  · -- At `k₀ = i₀ + j₀`, the `(i₀, j₀)` term has strictly smaller valuation than all other terms!
    rw [Polynomial.coeff_mul]
    have hmem : (i₀, j₀) ∈ Finset.antidiagonal (i₀ + j₀) :=
      Finset.mem_antidiagonal.mpr rfl
    have h0_ne : f.coeff i₀ * g.coeff j₀ ≠ 0 := mul_ne_zero hi₀_ne hj₀_ne
    have h0_val : val.v (f.coeff i₀ * g.coeff j₀) = W - ((i₀ + j₀ : ℕ) : ℝ) / ((q : ℝ) * e_K) := by
      rw [val.hmul hi₀_ne hj₀_ne, Nat.cast_add, add_div]; dsimp [W]; linarith
    have hstrict : ∀ p ∈ Finset.antidiagonal (i₀ + j₀), p ≠ (i₀, j₀) →
        f.coeff p.1 * g.coeff p.2 ≠ 0 →
        val.v (f.coeff i₀ * g.coeff j₀) < val.v (f.coeff p.1 * g.coeff p.2) := by
      intro p hp hne hnz
      have hp_sum : p.1 + p.2 = i₀ + j₀ := Finset.mem_antidiagonal.mp hp
      have hgt := hpair_gt p.1 p.2 hne (left_ne_zero_of_mul hnz) (right_ne_zero_of_mul hnz)
      rw [hp_sum] at hgt
      linarith
    exact (val.toAdditiveValuation.val_sum_eq_unique_min _ _ hmem h0_ne hstrict).1
  · rw [Polynomial.coeff_mul]
    have hmem : (i₀, j₀) ∈ Finset.antidiagonal (i₀ + j₀) :=
      Finset.mem_antidiagonal.mpr rfl
    have h0_ne : f.coeff i₀ * g.coeff j₀ ≠ 0 := mul_ne_zero hi₀_ne hj₀_ne
    have h0_val : val.v (f.coeff i₀ * g.coeff j₀) = W - ((i₀ + j₀ : ℕ) : ℝ) / ((q : ℝ) * e_K) := by
      rw [val.hmul hi₀_ne hj₀_ne, Nat.cast_add, add_div]; dsimp [W]; linarith
    have hstrict : ∀ p ∈ Finset.antidiagonal (i₀ + j₀), p ≠ (i₀, j₀) →
        f.coeff p.1 * g.coeff p.2 ≠ 0 →
        val.v (f.coeff i₀ * g.coeff j₀) < val.v (f.coeff p.1 * g.coeff p.2) := by
      intro p hp hne hnz
      have hp_sum : p.1 + p.2 = i₀ + j₀ := Finset.mem_antidiagonal.mp hp
      have hgt := hpair_gt p.1 p.2 hne (left_ne_zero_of_mul hnz) (right_ne_zero_of_mul hnz)
      rw [hp_sum] at hgt
      linarith
    rw [(val.toAdditiveValuation.val_sum_eq_unique_min _ _ hmem h0_ne hstrict).2, h0_val]
    ring
  · intro k hk_ne hfk
    rw [Polynomial.coeff_mul] at hfk ⊢
    classical
    let T := (Finset.antidiagonal k).filter (fun p => f.coeff p.1 * g.coeff p.2 ≠ 0)
    have hT_ne : T.Nonempty := by
      by_contra hE
      rw [Finset.not_nonempty_iff_eq_empty] at hE
      apply hfk
      refine Finset.sum_eq_zero (fun p hp => ?_)
      by_contra hnz
      have : p ∈ T := Finset.mem_filter.mpr ⟨hp, hnz⟩
      rw [hE] at this
      exact Finset.notMem_empty p this
    obtain ⟨p₀, hp₀_mem, hp₀_min⟩ := T.exists_min_image (fun p => val.v (f.coeff p.1 * g.coeff p.2)) hT_ne
    have hge_min := val.v_sum_ge _ _ (fun p hp hnz => hp₀_min p (Finset.mem_filter.mpr ⟨hp, hnz⟩)) hfk
    have hp₀_sum : p₀.1 + p₀.2 = k := Finset.mem_antidiagonal.mp (Finset.mem_filter.mp hp₀_mem).1
    have hp₀_ne : p₀ ≠ (i₀, j₀) := fun heq => hk_ne (by rw [← hp₀_sum, heq])
    have hp₀_nz : f.coeff p₀.1 * g.coeff p₀.2 ≠ 0 := (Finset.mem_filter.mp hp₀_mem).2
    have hgt := hpair_gt p₀.1 p₀.2 hp₀_ne (left_ne_zero_of_mul hp₀_nz) (right_ne_zero_of_mul hp₀_nz)
    rw [hp₀_sum] at hgt
    linarith

/-- Reducing any polynomial `h` modulo an Eisenstein polynomial `Q` NEVER decreases `eisensteinWVal`! -/
lemma eisensteinWVal_modByMonic_ge
    (val : FieldAdditiveValuation K) {Q : K[X]} {q : ℕ} {e_K : ℝ}
    (hq : 0 < q) (he_K : 0 < e_K) (hQ_monic : Q.Monic) (hQ_deg : Q.natDegree = q)
    (hQ_ge : ∀ i : ℕ, i < q → Q.coeff i ≠ 0 → 1 / e_K ≤ val.v (Q.coeff i)) :
    ∀ (h : K[X]) (b : ℝ),
      (∀ i : ℕ, h.coeff i ≠ 0 → b ≤ val.v (h.coeff i) + (i : ℝ) / ((q : ℝ) * e_K)) →
      ∀ i : ℕ, (h %ₘ Q).coeff i ≠ 0 → b ≤ val.v ((h %ₘ Q).coeff i) + (i : ℝ) / ((q : ℝ) * e_K) := by
  intro h
  induction hn : h.natDegree using Nat.strong_induction_on generalizing h with
  | h d ih =>
    intro b hb
    by_cases hh0 : h = 0
    · rw [hh0, Polynomial.zero_modByMonic]; intro i hi; simp at hi
    · by_cases hlt : h.natDegree < Q.natDegree
      · rw [(Polynomial.modByMonic_eq_self_iff hQ_monic).mpr (Polynomial.degree_lt_degree hlt)]
        exact hb
      · set k := h.natDegree - q
        set a := h.leadingCoeff
        set h' : K[X] := h - C a * X ^ k * Q
        have hmod_eq : h' %ₘ Q = h %ₘ Q := by
          dsimp [h']
          rw [Polynomial.sub_modByMonic,
              (Polynomial.modByMonic_eq_zero_iff_dvd hQ_monic).mpr (dvd_mul_left Q _), sub_zero]
        have ha_ne : a ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr hh0
        have ha_ge : b ≤ val.v a + (h.natDegree : ℝ) / ((q : ℝ) * e_K) := hb h.natDegree ha_ne
        have hterm_ge : ∀ i : ℕ, (C a * X ^ k * Q).coeff i ≠ 0 →
            b ≤ val.v ((C a * X ^ k * Q).coeff i) + (i : ℝ) / ((q : ℝ) * e_K) := by
          intro i hti
          rw [mul_assoc, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow_mul'] at hti ⊢
          split_ifs at hti ⊢ with hik
          · have hQi_ne : Q.coeff (i - k) ≠ 0 := right_ne_zero_of_mul hti
            have hi_le : i - k ≤ q := by
              rw [← hQ_deg]; exact Polynomial.le_natDegree_of_ne_zero hQi_ne
            rw [val.hmul ha_ne hQi_ne]
            by_cases hiq : i - k = q
            · have hi_eq : i = h.natDegree := by omega
              have hQq : Q.coeff (i - k) = 1 := by rw [hiq, ← hQ_deg]; exact hQ_monic.coeff_natDegree
              rw [hQq, val.hone, add_zero, hi_eq]
              exact ha_ge
            · have hi_lt : i - k < q := lt_of_le_of_ne hi_le hiq
              have hQv : 1 / e_K ≤ val.v (Q.coeff (i - k)) := hQ_ge (i - k) hi_lt hQi_ne
              have hqe_pos : (0 : ℝ) < (q : ℝ) * e_K := mul_pos (Nat.cast_pos.mpr hq) he_K
              have hq_div : 1 / e_K = (q : ℝ) / ((q : ℝ) * e_K) := by
                have hq0 : (q : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hq.ne'
                field_simp
              have hdeg_le : (h.natDegree : ℝ) ≤ (q : ℝ) + (i : ℝ) := by
                have : h.natDegree ≤ q + i := by omega
                exact_mod_cast this
              have hdiv_le : (h.natDegree : ℝ) / ((q : ℝ) * e_K) ≤
                  ((q : ℝ) + (i : ℝ)) / ((q : ℝ) * e_K) :=
                div_le_div_of_nonneg_right hdeg_le hqe_pos.le
              rw [add_div, ← hq_div] at hdiv_le
              linarith
          · simp at hti
        have hh'_ge : ∀ i : ℕ, h'.coeff i ≠ 0 →
            b ≤ val.v (h'.coeff i) + (i : ℝ) / ((q : ℝ) * e_K) := by
          intro i hi
          dsimp [h'] at hi ⊢
          rw [Polynomial.coeff_sub] at hi ⊢
          by_cases hhi : h.coeff i = 0
          · rw [hhi, zero_sub, val.hneg]
            exact hterm_ge i (neg_ne_zero.mp (by rwa [hhi, zero_sub] at hi))
          · by_cases hti : (C a * X ^ k * Q).coeff i = 0
            · rw [hti, sub_zero]; exact hb i hhi
            · have h1 := hb i hhi
              have h2 := hterm_ge i hti
              rw [sub_eq_add_neg] at hi ⊢
              have hu := val.hultra hhi (neg_ne_zero.mpr hti) hi
              rw [val.hneg] at hu
              rcases min_cases (val.v (h.coeff i)) (val.v ((C a * X ^ k * Q).coeff i)) with
                ⟨hmin, _⟩ | ⟨hmin, _⟩
              · rw [hmin] at hu; linarith
              · rw [hmin] at hu; linarith
        by_cases hh'0 : h' = 0
        · rw [← hmod_eq, hh'0, Polynomial.zero_modByMonic]; intro i hi; simp at hi
        · have hh'_lt : h'.natDegree < d := by
            rw [← hn]
            refine (Polynomial.natDegree_lt_iff_degree_lt hh'0).mpr ?_
            refine (Polynomial.degree_lt_iff_coeff_zero _ _).mpr (fun m hm => ?_)
            dsimp [h']
            rw [Polynomial.coeff_sub, mul_assoc, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow_mul']
            by_cases hmeq : m = h.natDegree
            · subst hmeq
              have hk_le : k ≤ h.natDegree := by omega
              simp only [hk_le, ↓reduceIte]
              rw [show h.natDegree - k = Q.natDegree by omega,
                  hQ_monic.coeff_natDegree, mul_one, show a = h.coeff h.natDegree from rfl, sub_self]
            · have hm_gt : h.natDegree < m := lt_of_le_of_ne hm (Ne.symm hmeq)
              rw [Polynomial.coeff_eq_zero_of_natDegree_lt hm_gt, zero_sub, neg_eq_zero]
              split_ifs with hik
              · rw [Polynomial.coeff_eq_zero_of_natDegree_lt (by omega), mul_zero]
              · exact mul_zero a
          rw [← hmod_eq]
          exact ih h'.natDegree hh'_lt h' rfl b hh'_ge

/-- Strict `>` version of `eisensteinWVal_modByMonic_ge`. -/
lemma eisensteinWVal_modByMonic_gt
    (val : FieldAdditiveValuation K) {Q : K[X]} {q : ℕ} {e_K : ℝ}
    (hq : 0 < q) (he_K : 0 < e_K) (hQ_monic : Q.Monic) (hQ_deg : Q.natDegree = q)
    (hQ_ge : ∀ i : ℕ, i < q → Q.coeff i ≠ 0 → 1 / e_K ≤ val.v (Q.coeff i))
    {h : K[X]} {b : ℝ}
    (hb : ∀ i : ℕ, h.coeff i ≠ 0 → b < val.v (h.coeff i) + (i : ℝ) / ((q : ℝ) * e_K)) :
    ∀ i : ℕ, (h %ₘ Q).coeff i ≠ 0 → b < val.v ((h %ₘ Q).coeff i) + (i : ℝ) / ((q : ℝ) * e_K) := by
  by_cases hh0 : h = 0
  · rw [hh0, Polynomial.zero_modByMonic]; intro i hi; simp at hi
  · obtain ⟨i₀, hi₀_ne, hi₀_eq⟩ := exists_eq_eisensteinWVal val q e_K hh0
    set b' := eisensteinWVal val q e_K h
    have hb'_gt : b < b' := by rw [hi₀_eq]; exact hb i₀ hi₀_ne
    have hb'_le : ∀ i : ℕ, h.coeff i ≠ 0 → b' ≤ val.v (h.coeff i) + (i : ℝ) / ((q : ℝ) * e_K) :=
      fun i hi => eisensteinWVal_le val q e_K hi
    exact fun i hi => lt_of_lt_of_le hb'_gt
      (eisensteinWVal_modByMonic_ge val hq he_K hQ_monic hQ_deg hQ_ge h b' hb'_le i hi)

/-- **Key Multiplicativity Engine:** If `h` has a unique minimum-weight term at `k₀ < 2q` of weight
`W`, then `h %ₘ Q ≠ 0` and `eisensteinWVal (h %ₘ Q) = W`! -/
lemma eisensteinWVal_modByMonic_eq_of_unique_min
    (val : FieldAdditiveValuation K) {Q : K[X]} {q : ℕ} {e_K : ℝ}
    (hq : 0 < q) (he_K : 0 < e_K) (hQ_monic : Q.Monic) (hQ_deg : Q.natDegree = q)
    (hQ0_ne : Q.coeff 0 ≠ 0) (hQ0_val : val.v (Q.coeff 0) = 1 / e_K)
    (hQ_ge : ∀ i : ℕ, i < q → Q.coeff i ≠ 0 → 1 / e_K ≤ val.v (Q.coeff i))
    {h : K[X]} {k₀ : ℕ} {W : ℝ}
    (hk₀_lt : k₀ < 2 * q) (ha_ne : h.coeff k₀ ≠ 0)
    (hW_eq : val.v (h.coeff k₀) + (k₀ : ℝ) / ((q : ℝ) * e_K) = W)
    (hstrict : ∀ k : ℕ, k ≠ k₀ → h.coeff k ≠ 0 →
      W < val.v (h.coeff k) + (k : ℝ) / ((q : ℝ) * e_K)) :
    h %ₘ Q ≠ 0 ∧ eisensteinWVal val q e_K (h %ₘ Q) = W := by
  set a := h.coeff k₀
  set R : K[X] := h - C a * X ^ k₀
  have hR_gt : ∀ k : ℕ, R.coeff k ≠ 0 → W < val.v (R.coeff k) + (k : ℝ) / ((q : ℝ) * e_K) := by
    intro k hk
    dsimp [R] at hk ⊢
    rw [Polynomial.coeff_sub, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow] at hk ⊢
    by_cases hke : k = k₀
    · subst hke; simp [a] at hk
    · simp only [hke, ↓reduceIte, mul_zero, sub_zero] at hk ⊢
      exact hstrict k hke hk
  have hR_mod_gt : ∀ i : ℕ, (R %ₘ Q).coeff i ≠ 0 →
      W < val.v ((R %ₘ Q).coeff i) + (i : ℝ) / ((q : ℝ) * e_K) :=
    eisensteinWVal_modByMonic_gt val hq he_K hQ_monic hQ_deg hQ_ge hR_gt
  -- Split into `k₀ < q` and `q ≤ k₀ < 2q`!
  have hmain : ∃ m₀ : ℕ, m₀ < q ∧ ∃ c₀ : K, c₀ ≠ 0 ∧
      val.v c₀ + (m₀ : ℝ) / ((q : ℝ) * e_K) = W ∧
      ∃ E : K[X], (C a * X ^ k₀) %ₘ Q = C c₀ * X ^ m₀ + E ∧
        ∀ i : ℕ, E.coeff i ≠ 0 → W < val.v (E.coeff i) + (i : ℝ) / ((q : ℝ) * e_K) := by
    by_cases hlt : k₀ < q
    · refine ⟨k₀, hlt, a, ha_ne, hW_eq, 0, ?_, fun i hi => by simp at hi⟩
      rw [add_zero, (Polynomial.modByMonic_eq_self_iff hQ_monic).mpr ?_]
      have hdeg_le : (C a * X ^ k₀).degree ≤ (k₀ : WithBot ℕ) := by
        calc (C a * X ^ k₀).degree ≤ (C a).degree + (X ^ k₀).degree := Polynomial.degree_mul_le _ _
          _ ≤ 0 + k₀ := add_le_add Polynomial.degree_C_le (by rw [Polynomial.degree_X_pow])
          _ = k₀ := zero_add _
      exact lt_of_le_of_lt hdeg_le
        (by rw [Polynomial.degree_eq_natDegree hQ_monic.ne_zero, hQ_deg]; exact WithBot.coe_lt_coe.mpr hlt)
    · -- `q ≤ k₀ < 2q`: write `k₀ = q + m₀`, reduce `C a * X ^ (q + m₀) = C a * X ^ m₀ * Q - C a * X ^ m₀ * (Q - X ^ q)`!
      set m₀ := k₀ - q
      have hm₀_lt : m₀ < q := by omega
      have hk₀_eq : k₀ = m₀ + q := by omega
      set Q_tail : K[X] := Q - X ^ q - C (Q.coeff 0)
      have hQ_decomp : C a * X ^ k₀ =
          C a * X ^ m₀ * Q + C (-a * Q.coeff 0) * X ^ m₀ - C a * X ^ m₀ * Q_tail := by
        dsimp [Q_tail]
        rw [hk₀_eq, pow_add]
        simp only [map_neg, map_mul]
        ring
      have hQ_tail_gt : ∀ i : ℕ, (-(C a * X ^ m₀ * Q_tail)).coeff i ≠ 0 →
          W < val.v ((-(C a * X ^ m₀ * Q_tail)).coeff i) + (i : ℝ) / ((q : ℝ) * e_K) := by
        intro i hi
        rw [Polynomial.coeff_neg] at hi ⊢
        rw [val.hneg]
        have hi' := neg_ne_zero.mp hi
        rw [mul_assoc, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow_mul'] at hi' ⊢
        split_ifs at hi' ⊢ with him
        · have hQt_ne : Q_tail.coeff (i - m₀) ≠ 0 := right_ne_zero_of_mul hi'
          have h1_le : 1 ≤ i - m₀ := by
            by_contra h0
            have h0' : i - m₀ = 0 := by omega
            rw [h0'] at hQt_ne
            dsimp [Q_tail] at hQt_ne
            rw [Polynomial.coeff_sub, Polynomial.coeff_sub, Polynomial.coeff_X_pow,
                Polynomial.coeff_C_zero] at hQt_ne
            have h0q : (0 : ℕ) ≠ q := hq.ne'.symm
            simp [h0q] at hQt_ne
          have hlt_q : i - m₀ < q := by
            by_contra hge
            dsimp [Q_tail] at hQt_ne
            rw [Polynomial.coeff_sub, Polynomial.coeff_sub, Polynomial.coeff_X_pow,
                Polynomial.coeff_C] at hQt_ne
            have hne0 : i - m₀ ≠ 0 := by omega
            by_cases heqq : i - m₀ = q
            · rw [heqq] at hQt_ne
              have hQq : Q.coeff q = 1 := by rw [← hQ_deg]; exact hQ_monic.coeff_natDegree
              have hq0 : q ≠ 0 := hq.ne'
              simp [hQq, hq0] at hQt_ne
            · have hgtq : Q.natDegree < i - m₀ := by omega
              rw [Polynomial.coeff_eq_zero_of_natDegree_lt hgtq] at hQt_ne
              simp [heqq, hne0] at hQt_ne
          have hQt_eq : Q_tail.coeff (i - m₀) = Q.coeff (i - m₀) := by
            dsimp [Q_tail]
            rw [Polynomial.coeff_sub, Polynomial.coeff_sub, Polynomial.coeff_X_pow, Polynomial.coeff_C]
            have hne0 : i - m₀ ≠ 0 := by omega
            have hneq : i - m₀ ≠ q := by omega
            simp [hne0, hneq]
          rw [hQt_eq] at hQt_ne ⊢
          rw [val.hmul ha_ne hQt_ne]
          have hQv : 1 / e_K ≤ val.v (Q.coeff (i - m₀)) := hQ_ge (i - m₀) hlt_q hQt_ne
          have hqe_pos : (0 : ℝ) < (q : ℝ) * e_K := mul_pos (Nat.cast_pos.mpr hq) he_K
          have hq_div : 1 / e_K = (q : ℝ) / ((q : ℝ) * e_K) := by
            have hq0 : (q : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hq.ne'
            field_simp
          have hi_gt : (k₀ : ℝ) < (q : ℝ) + (i : ℝ) := by
            have : k₀ < q + i := by omega
            exact_mod_cast this
          have hdiv_lt : (k₀ : ℝ) / ((q : ℝ) * e_K) < ((q : ℝ) + (i : ℝ)) / ((q : ℝ) * e_K) :=
            div_lt_div_of_pos_right hi_gt hqe_pos
          rw [add_div, ← hq_div] at hdiv_lt
          linarith
        · simp at hi'
      have hterm_mod : (C (-a * Q.coeff 0) * X ^ m₀) %ₘ Q = C (-a * Q.coeff 0) * X ^ m₀ := by
        refine (Polynomial.modByMonic_eq_self_iff hQ_monic).mpr ?_
        have hdeg_le : (C (-a * Q.coeff 0) * X ^ m₀).degree ≤ (m₀ : WithBot ℕ) := by
          calc (C (-a * Q.coeff 0) * X ^ m₀).degree ≤
              (C (-a * Q.coeff 0)).degree + (X ^ m₀).degree := Polynomial.degree_mul_le _ _
            _ ≤ 0 + m₀ := add_le_add Polynomial.degree_C_le (by rw [Polynomial.degree_X_pow])
            _ = m₀ := zero_add _
        exact lt_of_le_of_lt hdeg_le
          (by rw [Polynomial.degree_eq_natDegree hQ_monic.ne_zero, hQ_deg]; exact WithBot.coe_lt_coe.mpr hm₀_lt)
      refine ⟨m₀, hm₀_lt, -a * Q.coeff 0, mul_ne_zero (neg_ne_zero.mpr ha_ne) hQ0_ne, ?_,
        (-(C a * X ^ m₀ * Q_tail)) %ₘ Q, ?_,
        eisensteinWVal_modByMonic_gt val hq he_K hQ_monic hQ_deg hQ_ge hQ_tail_gt⟩
      · rw [val.hmul (neg_ne_zero.mpr ha_ne) hQ0_ne, val.hneg, hQ0_val]
        have hq0 : (q : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hq.ne'
        have hq_div : 1 / e_K = (q : ℝ) / ((q : ℝ) * e_K) := by field_simp
        rw [hq_div, ← hW_eq, hk₀_eq, Nat.cast_add, add_div]
        ring
      · conv_lhs => rw [hQ_decomp]
        rw [sub_eq_add_neg, Polynomial.add_modByMonic, Polynomial.add_modByMonic,
            (Polynomial.modByMonic_eq_zero_iff_dvd hQ_monic).mpr (dvd_mul_left Q _),
            zero_add, hterm_mod]
  rcases hmain with ⟨m₀, _, c₀, hc₀_ne, hc₀_val, E, hmod_lead, hE_gt⟩
  have hmod_total : h %ₘ Q = C c₀ * X ^ m₀ + (E + R %ₘ Q) := by
    have hh_eq : h = C a * X ^ k₀ + R := by dsimp [R]; ring
    conv_lhs => rw [hh_eq]
    rw [Polynomial.add_modByMonic, hmod_lead, add_assoc]
  have hTail_gt : ∀ i : ℕ, (E + R %ₘ Q).coeff i ≠ 0 →
      W < val.v ((E + R %ₘ Q).coeff i) + (i : ℝ) / ((q : ℝ) * e_K) := by
    intro i hi
    rw [Polynomial.coeff_add] at hi ⊢
    by_cases hEi : E.coeff i = 0
    · rw [hEi, zero_add] at hi ⊢; exact hR_mod_gt i hi
    · by_cases hRi : (R %ₘ Q).coeff i = 0
      · rw [hRi, add_zero] at hi ⊢; exact hE_gt i hEi
      · have hu := val.hultra hEi hRi hi
        have h1 := hE_gt i hEi
        have h2 := hR_mod_gt i hRi
        rcases min_cases (val.v (E.coeff i)) (val.v ((R %ₘ Q).coeff i)) with ⟨hmin, _⟩ | ⟨hmin, _⟩
        · rw [hmin] at hu; linarith
        · rw [hmin] at hu; linarith
  -- At index `m₀`, `(h %ₘ Q).coeff m₀ = c₀ + (E + R %ₘ Q).coeff m₀` is nonzero with weight `W`!
  have hm₀_coeff : (h %ₘ Q).coeff m₀ ≠ 0 ∧
      val.v ((h %ₘ Q).coeff m₀) + (m₀ : ℝ) / ((q : ℝ) * e_K) = W := by
    rw [hmod_total, Polynomial.coeff_add, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow_self, mul_one]
    by_cases ht0 : (E + R %ₘ Q).coeff m₀ = 0
    · rw [ht0, add_zero]; exact ⟨hc₀_ne, hc₀_val⟩
    · have hlt : val.v c₀ < val.v ((E + R %ₘ Q).coeff m₀) := by
        have hgt := hTail_gt m₀ ht0; linarith
      have hres := val.toAdditiveValuation.val_add_eq_left_of_lt hc₀_ne ht0 hlt
      exact ⟨hres.1, by rw [hres.2]; exact hc₀_val⟩
  have hmod_ne : h %ₘ Q ≠ 0 := fun h0 => hm₀_coeff.1 (by rw [h0, Polynomial.coeff_zero])
  refine ⟨hmod_ne, le_antisymm ?_ ?_⟩
  · have hle := eisensteinWVal_le val q e_K hm₀_coeff.1
    rw [hm₀_coeff.2] at hle; exact hle
  · apply eisensteinWVal_ge_of_forall val q e_K hmod_ne
    intro i hi
    by_cases him : i = m₀
    · subst him; rw [hm₀_coeff.2]
    · rw [hmod_total, Polynomial.coeff_add, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow] at hi ⊢
      simp only [him, ↓reduceIte, mul_zero, zero_add] at hi ⊢
      exact (hTail_gt i hi).le

/-- Canonical shifted polynomial representative of degree `< q` for any `x : AdjoinRoot P`
with respect to `Q = Polynomial.taylor c P` (evaluating `y' - c` recovers `x`). -/
noncomputable def eisensteinShiftedPoly {P : K[X]} (c : K) (x : AdjoinRoot P) : K[X] :=
  (Polynomial.taylor c (Classical.choose (AdjoinRoot.mk_surjective x))) %ₘ (Polynomial.taylor c P)

lemma aeval_taylor_sub_eq {L : Type*} [CommRing L] [Algebra K L] (f : K[X]) (c : K) (y : L) :
    aeval (y - algebraMap K L c) (Polynomial.taylor c f) = aeval y f := by
  have hcomp : Polynomial.taylor c f = f.comp (X + C c) := by
    rw [Polynomial.taylor_apply]
  rw [hcomp, Polynomial.aeval_comp]
  simp [sub_add_cancel]

lemma aeval_modByMonic_of_root_commRing {L : Type*} [CommRing L] [Algebra K L]
    {F P : K[X]} {y : L} (hy : aeval y P = 0) :
    aeval y (F %ₘ P) = aeval y F := by
  have h := congrArg (aeval y) (Polynomial.modByMonic_add_div F P)
  rw [map_add, map_mul, hy, zero_mul, add_zero] at h
  exact h

lemma eisensteinShiftedPoly_aeval {P : K[X]} (_hP_monic : P.Monic) (c : K) (x : AdjoinRoot P) :
    aeval (AdjoinRoot.root P - algebraMap K (AdjoinRoot P) c) (eisensteinShiftedPoly c x) = x := by
  rw [eisensteinShiftedPoly]
  set f := Classical.choose (AdjoinRoot.mk_surjective x)
  have hf : AdjoinRoot.mk P f = x := Classical.choose_spec (AdjoinRoot.mk_surjective x)
  have hQ_root : aeval (AdjoinRoot.root P - algebraMap K (AdjoinRoot P) c) (Polynomial.taylor c P) = 0 := by
    rw [aeval_taylor_sub_eq, AdjoinRoot.aeval_eq, AdjoinRoot.mk_self]
  rw [aeval_modByMonic_of_root_commRing hQ_root, aeval_taylor_sub_eq, AdjoinRoot.aeval_eq, hf]

lemma eisensteinShiftedPoly_coeff_eq_zero {P : K[X]} {q : ℕ}
    (hP_monic : P.Monic) (hP_deg : P.natDegree = q) (c : K) (x : AdjoinRoot P)
    {i : ℕ} (hi : q ≤ i) :
    (eisensteinShiftedPoly c x).coeff i = 0 := by
  dsimp [eisensteinShiftedPoly]
  have hQ_monic : (Polynomial.taylor c P).Monic := by
    rw [Polynomial.taylor_apply]
    exact hP_monic.comp (Polynomial.monic_X_add_C c) (by rw [Polynomial.natDegree_X_add_C]; omega)
  have hQ_deg : (Polynomial.taylor c P).natDegree = q := by
    rw [Polynomial.taylor_apply, Polynomial.natDegree_comp, Polynomial.natDegree_X_add_C, mul_one, hP_deg]
  by_cases h0 : (Polynomial.taylor c (Classical.choose (AdjoinRoot.mk_surjective x))) %ₘ
      (Polynomial.taylor c P) = 0
  · rw [h0, Polynomial.coeff_zero]
  · apply Polynomial.coeff_eq_zero_of_natDegree_lt
    have hlt := Polynomial.degree_modByMonic_lt
      (Polynomial.taylor c (Classical.choose (AdjoinRoot.mk_surjective x))) hQ_monic
    rw [Polynomial.degree_eq_natDegree h0, Polynomial.degree_eq_natDegree hQ_monic.ne_zero, hQ_deg] at hlt
    exact lt_of_lt_of_le (WithBot.coe_lt_coe.mp hlt) hi

lemma eisensteinShiftedPoly_unique {P : K[X]} {q : ℕ}
    (hP_monic : P.Monic) (hP_deg : P.natDegree = q) (c : K) {x : AdjoinRoot P} {g : K[X]}
    (hg_deg : ∀ i : ℕ, q ≤ i → g.coeff i = 0)
    (hg_eval : aeval (AdjoinRoot.root P - algebraMap K (AdjoinRoot P) c) g = x) :
    g = eisensteinShiftedPoly c x := by
  set d := g - eisensteinShiftedPoly c x
  by_contra hne
  have hd_ne : d ≠ 0 := sub_ne_zero.mpr hne
  have hd_deg : d.natDegree < q := by
    by_contra hge
    have hle : q ≤ d.natDegree := Nat.le_of_not_lt hge
    have hc : d.coeff d.natDegree = 0 := by
      show (g - eisensteinShiftedPoly c x).coeff d.natDegree = 0
      rw [Polynomial.coeff_sub, hg_deg _ hle,
          eisensteinShiftedPoly_coeff_eq_zero hP_monic hP_deg c x hle, sub_self]
    exact Polynomial.leadingCoeff_ne_zero.mpr hd_ne hc
  have hd_eval : aeval (AdjoinRoot.root P - algebraMap K (AdjoinRoot P) c) d = 0 := by
    change aeval (AdjoinRoot.root P - algebraMap K (AdjoinRoot P) c) (g - eisensteinShiftedPoly c x) = 0
    rw [map_sub, hg_eval, eisensteinShiftedPoly_aeval hP_monic c x, sub_self]
  -- Pull back to `d_unshifted := d.comp (X - C c)` which vanishes at `AdjoinRoot.root P`!
  set d_u : K[X] := d.comp (X - C c)
  have hdu_eval : AdjoinRoot.mk P d_u = 0 := by
    rw [← AdjoinRoot.aeval_eq]
    dsimp [d_u]
    rw [Polynomial.aeval_comp]
    simpa [AdjoinRoot.algebraMap_eq] using hd_eval
  have hdvd : P ∣ d_u := (AdjoinRoot.mk_eq_zero).mp hdu_eval
  have hdu_ne : d_u ≠ 0 := by
    intro h0
    have hcomp : d = d_u.comp (X + C c) := by
      dsimp [d_u]
      rw [Polynomial.comp_assoc]
      simp
    rw [h0, Polynomial.zero_comp] at hcomp
    exact hd_ne hcomp
  have hdu_deg : d_u.natDegree = d.natDegree := by
    dsimp [d_u]
    rw [Polynomial.natDegree_comp, Polynomial.natDegree_X_sub_C, mul_one]
  have hle_deg := Polynomial.natDegree_le_of_dvd hdvd hdu_ne
  omega

/-- **Complete Multiplicative Galois-Invariant Valuation on `AdjoinRoot P`** for ANY
shifted-Eisenstein polynomial `P : K[X]` over a discrete `(1 / e_K) ℤ`-valued field `(K, val)`
extending `val` on nonzero elements (`v1` lines 391--397)! -/
noncomputable def eisensteinAdjoinRootValuation
    (val : FieldAdditiveValuation K) {P : K[X]} {c : K} {q : ℕ} {e_K : ℝ}
    (hLat : ∀ a : K, a ≠ 0 → ∃ k : ℤ, val.v a = (k : ℝ) / e_K)
    (hEis : IsEisensteinShifted val P c q e_K) :
    letI : Fact (Irreducible P) := ⟨eisenstein_irreducible (K' := K) val hEis hLat⟩
    FieldAdditiveValuation (AdjoinRoot P) := by
  haveI : Fact (Irreducible P) := ⟨eisenstein_irreducible (K' := K) val hEis hLat⟩
  set Q := Polynomial.taylor c P
  have hQ_monic : Q.Monic := by
    dsimp [Q]; rw [Polynomial.taylor_apply]
    exact hEis.hP_monic.comp (Polynomial.monic_X_add_C c) (by rw [Polynomial.natDegree_X_add_C]; omega)
  have hQ_deg : Q.natDegree = q := by
    dsimp [Q]; rw [Polynomial.taylor_apply, Polynomial.natDegree_comp, Polynomial.natDegree_X_add_C,
      mul_one, hEis.hP_deg]
  have hQ_ge : ∀ i : ℕ, i < q → Q.coeff i ≠ 0 → 1 / e_K ≤ val.v (Q.coeff i) := by
    intro i hi hne
    by_cases hi0 : i = 0
    · subst hi0; exact le_of_eq hEis.hQ0_val.symm
    · exact hEis.hQi_ge i (Nat.pos_of_ne_zero hi0) hi hne
  have hsp_zero : eisensteinShiftedPoly c (0 : AdjoinRoot P) = 0 :=
    (eisensteinShiftedPoly_unique hEis.hP_monic hEis.hP_deg c (fun _ _ => Polynomial.coeff_zero _)
      (by simp)).symm
  have hsp_ne_zero : ∀ {x : AdjoinRoot P}, x ≠ 0 → eisensteinShiftedPoly c x ≠ 0 := by
    intro x hx h0
    apply hx
    rw [← eisensteinShiftedPoly_aeval hEis.hP_monic c x, h0, map_zero]
  have hsp_add : ∀ x y : AdjoinRoot P,
      eisensteinShiftedPoly c (x + y) = eisensteinShiftedPoly c x + eisensteinShiftedPoly c y := by
    intro x y
    symm
    refine eisensteinShiftedPoly_unique hEis.hP_monic hEis.hP_deg c (fun i hi => ?_) (by
      rw [map_add, eisensteinShiftedPoly_aeval hEis.hP_monic c x,
          eisensteinShiftedPoly_aeval hEis.hP_monic c y])
    rw [Polynomial.coeff_add,
        eisensteinShiftedPoly_coeff_eq_zero hEis.hP_monic hEis.hP_deg c x hi,
        eisensteinShiftedPoly_coeff_eq_zero hEis.hP_monic hEis.hP_deg c y hi, add_zero]
  have hsp_neg : ∀ x : AdjoinRoot P,
      eisensteinShiftedPoly c (-x) = -(eisensteinShiftedPoly c x) := by
    intro x
    symm
    refine eisensteinShiftedPoly_unique hEis.hP_monic hEis.hP_deg c (fun i hi => ?_) (by
      rw [map_neg, eisensteinShiftedPoly_aeval hEis.hP_monic c x])
    rw [Polynomial.coeff_neg,
        eisensteinShiftedPoly_coeff_eq_zero hEis.hP_monic hEis.hP_deg c x hi, neg_zero]
  have hsp_one : eisensteinShiftedPoly c (1 : AdjoinRoot P) = 1 := by
    symm
    refine eisensteinShiftedPoly_unique hEis.hP_monic hEis.hP_deg c (fun i hi => ?_) (by simp)
    rw [Polynomial.coeff_one]
    have hi0 : i ≠ 0 := by have := hEis.hq_pos; omega
    simp [hi0]
  have hsp_mul : ∀ x y : AdjoinRoot P,
      eisensteinShiftedPoly c (x * y) =
        (eisensteinShiftedPoly c x * eisensteinShiftedPoly c y) %ₘ Q := by
    intro x y
    symm
    refine eisensteinShiftedPoly_unique hEis.hP_monic hEis.hP_deg c (fun i hi => ?_) ?_
    · by_cases h0 : (eisensteinShiftedPoly c x * eisensteinShiftedPoly c y) %ₘ Q = 0
      · rw [h0, Polynomial.coeff_zero]
      · apply Polynomial.coeff_eq_zero_of_natDegree_lt
        have hlt := Polynomial.degree_modByMonic_lt
          (eisensteinShiftedPoly c x * eisensteinShiftedPoly c y) hQ_monic
        rw [Polynomial.degree_eq_natDegree h0, Polynomial.degree_eq_natDegree hQ_monic.ne_zero, hQ_deg] at hlt
        exact lt_of_lt_of_le (WithBot.coe_lt_coe.mp hlt) hi
    · have hQ_root : aeval (AdjoinRoot.root P - algebraMap K (AdjoinRoot P) c) Q = 0 := by
        change aeval (AdjoinRoot.root P - algebraMap K (AdjoinRoot P) c) (Polynomial.taylor c P) = 0
        rw [aeval_taylor_sub_eq, AdjoinRoot.aeval_eq, AdjoinRoot.mk_self]
      rw [aeval_modByMonic_of_root_commRing hQ_root, map_mul,
          eisensteinShiftedPoly_aeval hEis.hP_monic c x,
          eisensteinShiftedPoly_aeval hEis.hP_monic c y]
  exact
    { v := fun x => eisensteinWVal val q e_K (eisensteinShiftedPoly c x)
      hultra := fun {x y} hx hy hxy => by
        rw [hsp_add]
        exact eisensteinWVal_add_ge val q e_K (hsp_ne_zero hx) (hsp_ne_zero hy)
          (by rw [← hsp_add]; exact hsp_ne_zero hxy)
      hneg := fun x => by
        rw [hsp_neg]; exact eisensteinWVal_neg val q e_K _
      hmul := fun {x y} hx hy => by
        rw [hsp_mul]
        obtain ⟨k₀, hk₀_lt, ha_ne, hW_eq, hstrict⟩ :=
          eisensteinWVal_mul_unique_min_of_deg_lt val hEis.hq_pos hEis.he_K_pos hLat
            (hsp_ne_zero hx) (hsp_ne_zero hy)
            (fun i hi => eisensteinShiftedPoly_coeff_eq_zero hEis.hP_monic hEis.hP_deg c x hi)
            (fun j hj => eisensteinShiftedPoly_coeff_eq_zero hEis.hP_monic hEis.hP_deg c y hj)
        exact (eisensteinWVal_modByMonic_eq_of_unique_min val hEis.hq_pos hEis.he_K_pos
          hQ_monic hQ_deg hEis.hQ0_ne hEis.hQ0_val hQ_ge hk₀_lt ha_ne hW_eq hstrict).2
      hone := by
        rw [hsp_one]
        simpa [val.hone] using eisensteinWVal_C val q e_K (one_ne_zero : (1 : K) ≠ 0) }

/-- `eisensteinAdjoinRootValuation` extends `val` identically on `algebraMap K (AdjoinRoot P)`. -/
theorem eisensteinAdjoinRootValuation_algebraMap
    (val : FieldAdditiveValuation K) {P : K[X]} {c : K} {q : ℕ} {e_K : ℝ}
    (hLat : ∀ a : K, a ≠ 0 → ∃ k : ℤ, val.v a = (k : ℝ) / e_K)
    (hEis : IsEisensteinShifted val P c q e_K) (a : K) (ha : a ≠ 0) :
    letI : Fact (Irreducible P) := ⟨eisenstein_irreducible (K' := K) val hEis hLat⟩
    (eisensteinAdjoinRootValuation val hLat hEis).v (algebraMap K (AdjoinRoot P) a) = val.v a := by
  have : Fact (Irreducible P) := ⟨eisenstein_irreducible (K' := K) val hEis hLat⟩
  have hsp : eisensteinShiftedPoly c (algebraMap K (AdjoinRoot P) a) = C a := by
    symm
    refine eisensteinShiftedPoly_unique hEis.hP_monic hEis.hP_deg c (fun i hi => ?_) (by simp)
    rw [Polynomial.coeff_C]
    have hi0 : i ≠ 0 := by have := hEis.hq_pos; omega
    simp [hi0]
  change eisensteinWVal val q e_K (eisensteinShiftedPoly c (algebraMap K (AdjoinRoot P) a)) = val.v a
  rw [hsp]
  exact eisensteinWVal_C val q e_K ha

/-- Completeness of `eisensteinAdjoinRootValuation` derived directly from completeness of `(K, val)`
via coordinatewise Cauchy convergence in the shifted power basis! -/
theorem eisensteinAdjoinRootValuation_isComplete
    (val : FieldAdditiveValuation K) {P : K[X]} {c : K} {q : ℕ} {e_K : ℝ}
    (hLat : ∀ a : K, a ≠ 0 → ∃ k : ℤ, val.v a = (k : ℝ) / e_K)
    (hEis : IsEisensteinShifted val P c q e_K)
    (hComp : val.IsComplete) :
    letI : Fact (Irreducible P) := ⟨eisenstein_irreducible (K' := K) val hEis hLat⟩
    (eisensteinAdjoinRootValuation val hLat hEis).IsComplete := by
  have : Fact (Irreducible P) := ⟨eisenstein_irreducible (K' := K) val hEis hLat⟩
  set val' := eisensteinAdjoinRootValuation val hLat hEis
  intro seq hCauchy
  have hsp_sub : ∀ x y : AdjoinRoot P,
      eisensteinShiftedPoly c (x - y) = eisensteinShiftedPoly c x - eisensteinShiftedPoly c y := by
    intro x y
    symm
    refine eisensteinShiftedPoly_unique hEis.hP_monic hEis.hP_deg c (fun i hi => ?_) (by
      rw [map_sub, eisensteinShiftedPoly_aeval hEis.hP_monic c x,
          eisensteinShiftedPoly_aeval hEis.hP_monic c y])
    rw [Polynomial.coeff_sub,
        eisensteinShiftedPoly_coeff_eq_zero hEis.hP_monic hEis.hP_deg c x hi,
        eisensteinShiftedPoly_coeff_eq_zero hEis.hP_monic hEis.hP_deg c y hi, sub_self]
  -- Each coordinate sequence `n ↦ (eisensteinShiftedPoly c (seq n)).coeff i` is Cauchy in `(K, val)`.
  have hcoord_lim : ∀ i : Fin q, ∃ L_i : K, ∀ B : ℝ, ∃ N : ℕ, ∀ n : ℕ, N ≤ n →
      L_i ≠ (eisensteinShiftedPoly c (seq n)).coeff i.1 →
      B ≤ val.v (L_i - (eisensteinShiftedPoly c (seq n)).coeff i.1) := by
    intro i
    apply hComp (fun n => (eisensteinShiftedPoly c (seq n)).coeff i.1)
    intro B
    obtain ⟨N, hN⟩ := hCauchy (B + (i.1 : ℝ) / ((q : ℝ) * e_K))
    refine ⟨N, fun n hn hne => ?_⟩
    have hseq_ne : seq (n + 1) ≠ seq n := fun heq => hne (by rw [heq])
    have hdiff : B + (i.1 : ℝ) / ((q : ℝ) * e_K) ≤
        eisensteinWVal val q e_K (eisensteinShiftedPoly c (seq (n + 1) - seq n)) :=
      hN n hn hseq_ne
    have hci_ne : (eisensteinShiftedPoly c (seq (n + 1) - seq n)).coeff i.1 ≠ 0 := by
      rw [hsp_sub, Polynomial.coeff_sub]; exact sub_ne_zero.mpr hne
    have hle := le_trans hdiff (eisensteinWVal_le val q e_K hci_ne)
    rw [hsp_sub, Polynomial.coeff_sub] at hle
    linarith
  choose L_coord hL_coord using hcoord_lim
  let polyL : K[X] := Finset.univ.sum (fun i : Fin q => C (L_coord i) * X ^ i.1)
  have hpolyL_coeff : ∀ i : ℕ, polyL.coeff i = if h : i < q then L_coord ⟨i, h⟩ else 0 := by
    intro i
    dsimp [polyL]
    rw [Polynomial.finsetSum_coeff]
    by_cases h : i < q
    · simp only [h, ↓reduceDIte]
      rw [Finset.sum_eq_single (⟨i, h⟩ : Fin q)]
      · rw [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow_self, mul_one]
      · intro j _ hji
        rw [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow]
        have hne : i ≠ j.1 := fun heq => hji (Fin.ext heq.symm)
        simp [hne]
      · intro hnm; exact (hnm (Finset.mem_univ _)).elim
    · simp only [h, ↓reduceDIte]
      refine Finset.sum_eq_zero (fun j _ => ?_)
      rw [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow]
      have hne : i ≠ j.1 := fun heq => h (heq ▸ j.isLt)
      simp [hne]
  have hpolyL_deg : ∀ i : ℕ, q ≤ i → polyL.coeff i = 0 := fun i hi => by
    rw [hpolyL_coeff]; simp [Nat.not_lt.mpr hi]
  let L : AdjoinRoot P := aeval (AdjoinRoot.root P - algebraMap K (AdjoinRoot P) c) polyL
  have hsp_L : eisensteinShiftedPoly c L = polyL :=
    (eisensteinShiftedPoly_unique hEis.hP_monic hEis.hP_deg c hpolyL_deg rfl).symm
  refine ⟨L, fun B => ?_⟩
  have hN_each : ∀ i : Fin q, ∃ N : ℕ, ∀ n : ℕ, N ≤ n →
      L_coord i ≠ (eisensteinShiftedPoly c (seq n)).coeff i.1 →
      B ≤ val.v (L_coord i - (eisensteinShiftedPoly c (seq n)).coeff i.1) :=
    fun i => hL_coord i B
  choose N_coord hN_coord using hN_each
  refine ⟨Finset.univ.sup N_coord, fun n hn hLne => ?_⟩
  have hsp_ne : eisensteinShiftedPoly c (L - seq n) ≠ 0 := by
    intro h0
    apply hLne
    have h1 := eisensteinShiftedPoly_aeval hEis.hP_monic c (L - seq n)
    rw [h0, map_zero] at h1
    exact sub_eq_zero.mp h1.symm
  change B ≤ eisensteinWVal val q e_K (eisensteinShiftedPoly c (L - seq n))
  apply eisensteinWVal_ge_of_forall val q e_K hsp_ne
  intro i hi
  have hi_lt : i < q := by
    by_contra hge
    exact hi (eisensteinShiftedPoly_coeff_eq_zero hEis.hP_monic hEis.hP_deg c (L - seq n)
      (Nat.le_of_not_lt hge))
  have hL_eq : polyL.coeff i = L_coord ⟨i, hi_lt⟩ := by
    rw [hpolyL_coeff]; simp [hi_lt]
  rw [hsp_sub, hsp_L, Polynomial.coeff_sub, hL_eq] at hi ⊢
  have hn_i : N_coord ⟨i, hi_lt⟩ ≤ n := le_trans (Finset.le_sup (Finset.mem_univ (⟨i, hi_lt⟩ : Fin q))) hn
  have hBi := hN_coord ⟨i, hi_lt⟩ n hn_i (sub_ne_zero.mp hi)
  have hdiv_nn : (0 : ℝ) ≤ (i : ℝ) / ((q : ℝ) * e_K) := by
    have := hEis.hq_pos; have := hEis.he_K_pos; positivity
  linarith

/-- Every `K`-algebra automorphism `σ : AdjoinRoot P ≃ₐ[K] AdjoinRoot P` preserves
`eisensteinAdjoinRootValuation` identically (`hGal_val_pres` derived in Lean!). -/
theorem eisensteinAdjoinRootValuation_gal_pres
    (val : FieldAdditiveValuation K) {P : K[X]} {c : K} {q : ℕ} {e_K : ℝ}
    (hLat : ∀ a : K, a ≠ 0 → ∃ k : ℤ, val.v a = (k : ℝ) / e_K)
    (hEis : IsEisensteinShifted val P c q e_K)
    (σ : letI : Fact (Irreducible P) := ⟨eisenstein_irreducible (K' := K) val hEis hLat⟩
      AdjoinRoot P ≃ₐ[K] AdjoinRoot P)
    (x : AdjoinRoot P) :
    letI : Fact (Irreducible P) := ⟨eisenstein_irreducible (K' := K) val hEis hLat⟩
    (eisensteinAdjoinRootValuation val hLat hEis).v (σ x) =
      (eisensteinAdjoinRootValuation val hLat hEis).v x := by
  have : Fact (Irreducible P) := ⟨eisenstein_irreducible (K' := K) val hEis hLat⟩
  set val' := eisensteinAdjoinRootValuation val hLat hEis
  by_cases hx0 : x = 0
  · subst hx0; simp [map_zero]
  · have hEis' : IsEisensteinShifted (K := K) (K' := AdjoinRoot P) val' P c q e_K :=
      { hq_pos := hEis.hq_pos
        he_K_pos := hEis.he_K_pos
        hP_monic := hEis.hP_monic
        hP_deg := hEis.hP_deg
        hc_int := fun h => by
          have hc_ne : c ≠ 0 := fun h0 => h (by simp [h0])
          rw [eisensteinAdjoinRootValuation_algebraMap val hLat hEis c hc_ne]
          exact hEis.hc_int hc_ne
        hQ0_ne := hEis.hQ0_ne
        hQ0_val := by
          rw [eisensteinAdjoinRootValuation_algebraMap val hLat hEis _ hEis.hQ0_ne]
          exact hEis.hQ0_val
        hQi_ge := fun i h1 h2 hne => by
          rw [eisensteinAdjoinRootValuation_algebraMap val hLat hEis _ hne]
          exact hEis.hQi_ge i h1 h2 hne }
    -- `σ (AdjoinRoot.root P)` is ALSO a root of `P`, hence `σ(y' - c)` has exact valuation `1/(q * e_K)`!
    have hσ_root : aeval (σ (AdjoinRoot.root P)) P = 0 := by
      have h0 : aeval (AdjoinRoot.root P) P = 0 := by rw [AdjoinRoot.aeval_eq, AdjoinRoot.mk_self]
      have hmap := congrArg σ h0
      rw [map_zero] at hmap
      simp [Polynomial.aeval_algHom_apply] at hmap ⊢
    have hσ_y'_val := eisenstein_root_val_eq val' hEis' hσ_root
    -- Expand `x = aeval (y' - c) f` where `f = eisensteinShiftedPoly c x` has degree `< q`.
    set f := eisensteinShiftedPoly c x
    have hf_ne : f ≠ 0 := by
      intro h0; apply hx0
      rw [← eisensteinShiftedPoly_aeval hEis.hP_monic c x]
      change aeval _ f = 0
      rw [h0, map_zero]
    have hf_deg : ∀ i : ℕ, q ≤ i → f.coeff i = 0 := fun i hi =>
      eisensteinShiftedPoly_coeff_eq_zero hEis.hP_monic hEis.hP_deg c x hi
    have hσx_eq : σ x = (Finset.range q).sum (fun i =>
        algebraMap K (AdjoinRoot P) (f.coeff i) * (σ (AdjoinRoot.root P) - algebraMap K (AdjoinRoot P) c) ^ i) := by
      have hx_eq : x = (Finset.range q).sum (fun i =>
          algebraMap K (AdjoinRoot P) (f.coeff i) * (AdjoinRoot.root P - algebraMap K (AdjoinRoot P) c) ^ i) := by
        rw [← eisensteinShiftedPoly_aeval hEis.hP_monic c x, Polynomial.aeval_eq_sum_range' (n := q)]
        · simp only [Algebra.smul_def]; rfl
        · by_contra hge
          exact Polynomial.leadingCoeff_ne_zero.mpr hf_ne (hf_deg f.natDegree (Nat.le_of_not_lt hge))
      conv_lhs => rw [hx_eq]
      rw [map_sum]
      refine Finset.sum_congr rfl (fun i _ => ?_)
      rw [map_mul, AlgEquiv.commutes, map_pow, map_sub, AlgEquiv.commutes]
    -- Apply `eisensteinWVal_unique_min_of_deg_lt` to get the unique minimum term `i₀ < q`!
    obtain ⟨i₀, hi₀_lt, hi₀_ne, hi₀_eq, hi₀_min⟩ :=
      eisensteinWVal_unique_min_of_deg_lt val hEis.hq_pos hEis.he_K_pos hLat hf_ne hf_deg
    let term : ℕ → AdjoinRoot P := fun i =>
      algebraMap K (AdjoinRoot P) (f.coeff i) * (σ (AdjoinRoot.root P) - algebraMap K (AdjoinRoot P) c) ^ i
    have hterm_val : ∀ i : ℕ, f.coeff i ≠ 0 →
        term i ≠ 0 ∧ val'.v (term i) = val.v (f.coeff i) + (i : ℝ) / ((q : ℝ) * e_K) := by
      intro i hi
      have ha_ne : algebraMap K (AdjoinRoot P) (f.coeff i) ≠ 0 :=
        fun h0 => hi ((injective_iff_map_eq_zero _).mp (algebraMap K (AdjoinRoot P)).injective _ h0)
      have hp_ne : (σ (AdjoinRoot.root P) - algebraMap K (AdjoinRoot P) c) ^ i ≠ 0 :=
        pow_ne_zero i hσ_y'_val.1
      refine ⟨mul_ne_zero ha_ne hp_ne, ?_⟩
      change val'.v (algebraMap K (AdjoinRoot P) (f.coeff i) *
        (σ (AdjoinRoot.root P) - algebraMap K (AdjoinRoot P) c) ^ i) = _
      rw [val'.hmul ha_ne hp_ne,
          eisensteinAdjoinRootValuation_algebraMap val hLat hEis (f.coeff i) hi,
          val'.v_pow hσ_y'_val.1 i, hσ_y'_val.2.1]
      ring
    have hmin_term := val'.toAdditiveValuation.val_sum_eq_unique_min (Finset.range q) term
      (Finset.mem_range.mpr hi₀_lt) (hterm_val i₀ hi₀_ne).1 (fun j _ hj_ne htj => by
        have hfj : f.coeff j ≠ 0 := fun h0 => htj (by simp [term, h0])
        rw [(hterm_val i₀ hi₀_ne).2, (hterm_val j hfj).2, ← hi₀_eq]
        exact hi₀_min j hj_ne hfj)
    rw [hσx_eq, hmin_term.2, (hterm_val i₀ hi₀_ne).2]
    exact hi₀_eq.symm

/-- `AdjoinRoot P` is always generated over `K` by `AdjoinRoot.root P` (`hadjoin_top` derived!). -/
theorem eisensteinAdjoinRoot_adjoin_top {P : K[X]} :
    Algebra.adjoin K ({AdjoinRoot.root P} : Set (AdjoinRoot P)) = ⊤ := by
  rw [eq_top_iff]
  intro x _
  obtain ⟨f, rfl⟩ := AdjoinRoot.mk_surjective x
  rw [← AdjoinRoot.aeval_eq]
  exact Polynomial.aeval_mem_adjoin_singleton K (AdjoinRoot.root P)

end EisensteinAdjoinRootPartC

/-! ### Part D: Bivariate Taylor, Étale-Sheet Hensel Lifting, Two-Lift `π z` Eisenstein
Perturbation, Non-Circular Galois Recovery, and `lem_3_1_of_rational_spec` (`v1` lines 352--411) -/

section SheetSpecializationPartD

variable {K₀ K : Type*} [Field K₀] [Field K] [Algebra K₀ K]

lemma evalBivar_def_eq (f : (K₀[X])[X]) (t u : K) :
    evalBivar f t u = (f.map (Polynomial.eval₂RingHom (algebraMap K₀ K) t)).eval u := by
  rw [evalBivar, Polynomial.eval_map]

lemma evalBivar_add (f g : (K₀[X])[X]) (t u : K) :
    evalBivar (f + g) t u = evalBivar f t u + evalBivar g t u := by
  simp [evalBivar]

lemma evalBivar_sub (f g : (K₀[X])[X]) (t u : K) :
    evalBivar (f - g) t u = evalBivar f t u - evalBivar g t u := by
  simp [evalBivar]

lemma evalBivar_mul (f g : (K₀[X])[X]) (t u : K) :
    evalBivar (f * g) t u = evalBivar f t u * evalBivar g t u := by
  simp [evalBivar]

lemma evalBivar_algebraMap (f : (K₀[X])[X]) (t₀ u₀ : K₀) :
    evalBivar f (algebraMap K₀ K t₀) (algebraMap K₀ K u₀) =
      algebraMap K₀ K (evalBivar f t₀ u₀) := by
  rw [evalBivar, evalBivar]
  have h1 : Polynomial.eval₂RingHom (algebraMap K₀ K) (algebraMap K₀ K t₀) =
      (algebraMap K₀ K).comp (Polynomial.eval₂RingHom (RingHom.id K₀) t₀) := by
    apply Polynomial.ringHom_ext
    · intro a; simp
    · simp
  rw [h1, Polynomial.hom_eval₂]
  rfl

lemma evalSheetHom_bivar (denomPoly : K₀[X]) (t u : K)
    (hden : Polynomial.eval₂ (algebraMap K₀ K) t denomPoly ≠ 0) (f : (K₀[X])[X]) :
    evalSheetHom denomPoly t u hden (bivarToSheet denomPoly f) = evalBivar f t u := by
  rw [evalSheetHom, bivarToSheet, evalBivar]
  change Polynomial.eval₂ _ u (f.map (algebraMap K₀[X] (Localization.Away denomPoly))) = _
  rw [Polynomial.eval₂_map]
  congr 1
  apply Polynomial.ringHom_ext
  · intro a; simp
  · simp

lemma evalSheetHom_scalar (denomPoly : K₀[X]) (t u : K)
    (hden : Polynomial.eval₂ (algebraMap K₀ K) t denomPoly ≠ 0) (a : K₀) :
    evalSheetHom denomPoly t u hden (scalarToSheet denomPoly a) = algebraMap K₀ K a := by
  rw [scalarToSheet, RingHom.comp_apply, RingHom.comp_apply, evalSheetHom_bivar]
  simp [evalBivar]

lemma evalSheetHom_invDenom (denomPoly : K₀[X]) (t u : K)
    (hden : Polynomial.eval₂ (algebraMap K₀ K) t denomPoly ≠ 0) :
    evalSheetHom denomPoly t u hden (sheetInvDenom denomPoly) =
      (Polynomial.eval₂ (algebraMap K₀ K) t denomPoly)⁻¹ := by
  change Polynomial.eval₂ _ u (Polynomial.C _) = _
  rw [Polynomial.eval₂_C]
  have hmul : Polynomial.eval₂ (algebraMap K₀ K) t denomPoly *
      IsLocalization.Away.lift (x := denomPoly) (g := Polynomial.eval₂RingHom (algebraMap K₀ K) t)
        (isUnit_iff_ne_zero.mpr hden)
        (IsLocalization.Away.invSelf (S := Localization.Away denomPoly) denomPoly) = 1 := by
    have h1 := IsLocalization.Away.mul_invSelf (S := Localization.Away denomPoly) denomPoly
    have h2 := congrArg (IsLocalization.Away.lift (x := denomPoly)
      (g := Polynomial.eval₂RingHom (algebraMap K₀ K) t) (isUnit_iff_ne_zero.mpr hden)) h1
    rw [map_mul, map_one, IsLocalization.Away.lift_eq] at h2
    exact h2
  exact eq_inv_of_mul_eq_one_right hmul

lemma isIntegral_of_compat {val₀ : FieldAdditiveValuation K₀} {valK : FieldAdditiveValuation K}
    (hcompat : ∀ a : K₀, a ≠ 0 → valK.v (algebraMap K₀ K a) = val₀.v a)
    {a : K₀} (ha : val₀.IsIntegral a) :
    valK.IsIntegral (algebraMap K₀ K a) := by
  intro hne
  have ha_ne : a ≠ 0 := fun h0 => hne (by rw [h0, map_zero])
  rw [hcompat a ha_ne]
  exact ha ha_ne

lemma isIntegralPoly_of_isIntegralBivar_coeff
    {val₀ : FieldAdditiveValuation K₀} {valK : FieldAdditiveValuation K}
    (hcompat : ∀ a : K₀, a ≠ 0 → valK.v (algebraMap K₀ K a) = val₀.v a)
    {f : (K₀[X])[X]} (hf : IsIntegralBivar val₀ f) (j : ℕ) :
    IsIntegralPoly (K := K₀) (K' := K) valK (f.coeff j) := by
  intro i hi
  rw [hcompat _ hi]
  exact hf j i hi

lemma isIntegralPoly_map_eval_of_isIntegralBivar
    {val₀ : FieldAdditiveValuation K₀} {valK : FieldAdditiveValuation K}
    (hcompat : ∀ a : K₀, a ≠ 0 → valK.v (algebraMap K₀ K a) = val₀.v a)
    {f : (K₀[X])[X]} (hf : IsIntegralBivar val₀ f) {t : K} (ht : valK.IsIntegral t) :
    IsIntegralPoly (K := K) (K' := K) valK (f.map (Polynomial.eval₂RingHom (algebraMap K₀ K) t)) := by
  intro j hj
  rw [Polynomial.coeff_map] at hj ⊢
  change 0 ≤ valK.v (aeval t (f.coeff j))
  exact isIntegral_aeval_of_isIntegralPoly valK
    (isIntegralPoly_of_isIntegralBivar_coeff hcompat hf j) ht hj

lemma isIntegral_evalBivar_of_isIntegralBivar
    {val₀ : FieldAdditiveValuation K₀} {valK : FieldAdditiveValuation K}
    (hcompat : ∀ a : K₀, a ≠ 0 → valK.v (algebraMap K₀ K a) = val₀.v a)
    {f : (K₀[X])[X]} (hf : IsIntegralBivar val₀ f)
    {t u : K} (ht : valK.IsIntegral t) (hu : valK.IsIntegral u) :
    valK.IsIntegral (evalBivar f t u) := by
  rw [evalBivar_def_eq]
  exact isIntegral_aeval_of_isIntegralPoly (K := K) (K' := K) valK
    (isIntegralPoly_map_eval_of_isIntegralBivar hcompat hf ht) hu

lemma isIntegralBivar_derivative {val₀ : FieldAdditiveValuation K₀}
    {f : (K₀[X])[X]} (hf : IsIntegralBivar val₀ f) :
    IsIntegralBivar val₀ f.derivative := by
  intro j i hi
  rw [Polynomial.coeff_derivative, ← Nat.cast_succ, Polynomial.coeff_mul_natCast] at hi ⊢
  have h1 : (f.coeff (j + 1)).coeff i ≠ 0 := left_ne_zero_of_mul hi
  have h2 : ((j + 1 : ℕ) : K₀) ≠ 0 := right_ne_zero_of_mul hi
  rw [val₀.hmul h1 h2]
  linarith [hf (j + 1) i h1, val₀.isIntegral_natCast (j + 1) h2]

lemma isIntegralBivar_bivarDerivT {val₀ : FieldAdditiveValuation K₀}
    {f : (K₀[X])[X]} (hf : IsIntegralBivar val₀ f) :
    IsIntegralBivar val₀ (bivarDerivT f) := by
  intro j i hi
  have hcoeff : (bivarDerivT f).coeff j = (f.coeff j).derivative := by
    rw [bivarDerivT, Polynomial.sum_def, Polynomial.finsetSum_coeff]
    by_cases hj : j ∈ f.support
    · rw [Finset.sum_eq_single j]
      · simp
      · intro k _ hkj; simp [Polynomial.coeff_monomial, hkj]
      · intro hnm; exact (hnm hj).elim
    · have hf0 : f.coeff j = 0 := Polynomial.notMem_support_iff.mp hj
      rw [hf0, Polynomial.derivative_zero]
      refine Finset.sum_eq_zero (fun k hk => ?_)
      have hkj : k ≠ j := fun h => hj (h ▸ hk)
      simp [Polynomial.coeff_monomial, hkj]
  rw [hcoeff, Polynomial.coeff_derivative, ← Nat.cast_succ] at hi ⊢
  have h1 : (f.coeff j).coeff (i + 1) ≠ 0 := left_ne_zero_of_mul hi
  have h2 : ((i + 1 : ℕ) : K₀) ≠ 0 := right_ne_zero_of_mul hi
  rw [val₀.hmul h1 h2]
  linarith [hf j (i + 1) h1, val₀.isIntegral_natCast (i + 1) h2]

lemma val_evalBivar_gt_of_hasBivarCoeffValGt
    {val₀ : FieldAdditiveValuation K₀} {valK : FieldAdditiveValuation K}
    (hcompat : ∀ a : K₀, a ≠ 0 → valK.v (algebraMap K₀ K a) = val₀.v a)
    {E : (K₀[X])[X]} {M : ℝ} (hE : HasBivarCoeffValGt val₀ E M)
    {t u : K} (ht : valK.IsIntegral t) (hu : valK.IsIntegral u)
    (hne : evalBivar E t u ≠ 0) :
    M < valK.v (evalBivar E t u) := by
  rw [evalBivar_def_eq, Polynomial.eval_eq_sum_range] at hne ⊢
  classical
  let termU : ℕ → K := fun j => Polynomial.eval₂ (algebraMap K₀ K) t (E.coeff j) * u ^ j
  have hrew : (Finset.range ((E.map (Polynomial.eval₂RingHom (algebraMap K₀ K) t)).natDegree + 1)).sum
      (fun j => (E.map (Polynomial.eval₂RingHom (algebraMap K₀ K) t)).coeff j * u ^ j) =
      (Finset.range ((E.map (Polynomial.eval₂RingHom (algebraMap K₀ K) t)).natDegree + 1)).sum termU := by
    refine Finset.sum_congr rfl (fun j _ => ?_)
    rw [Polynomial.coeff_map]; rfl
  rw [hrew] at hne ⊢
  have hterm_gt : ∀ j : ℕ, termU j ≠ 0 → M < valK.v (termU j) := by
    intro j hj
    have hp_ne : Polynomial.eval₂ (algebraMap K₀ K) t (E.coeff j) ≠ 0 := left_ne_zero_of_mul hj
    have hu_ne : u ^ j ≠ 0 := right_ne_zero_of_mul hj
    dsimp [termU]
    rw [valK.hmul hp_ne hu_ne]
    have hcoeff_gt : M < valK.v (Polynomial.eval₂ (algebraMap K₀ K) t (E.coeff j)) := by
      rw [Polynomial.eval₂_eq_sum_range] at hp_ne ⊢
      let termT : ℕ → K := fun i => algebraMap K₀ K ((E.coeff j).coeff i) * t ^ i
      let S := (Finset.range ((E.coeff j).natDegree + 1)).filter (fun i => termT i ≠ 0)
      have hS_ne : S.Nonempty := by
        by_contra hEmp
        rw [Finset.not_nonempty_iff_eq_empty] at hEmp
        apply hp_ne
        refine Finset.sum_eq_zero (fun i hi => ?_)
        by_contra hnz
        have : i ∈ S := Finset.mem_filter.mpr ⟨hi, hnz⟩
        rw [hEmp] at this
        exact Finset.notMem_empty i this
      obtain ⟨i₀, hi₀_mem, hi₀_min⟩ := S.exists_min_image (fun i => valK.v (termT i)) hS_ne
      have hge := valK.v_sum_ge _ termT (fun i hi hnz => hi₀_min i (Finset.mem_filter.mpr ⟨hi, hnz⟩)) hp_ne
      have hi₀_nz : termT i₀ ≠ 0 := (Finset.mem_filter.mp hi₀_mem).2
      have hci_ne : (E.coeff j).coeff i₀ ≠ 0 := fun h0 => hi₀_nz (by simp [termT, h0])
      have hti_ne : t ^ i₀ ≠ 0 := right_ne_zero_of_mul hi₀_nz
      have h1 : M < valK.v (termT i₀) := by
        dsimp [termT]
        rw [valK.hmul (left_ne_zero_of_mul hi₀_nz) hti_ne, hcompat _ hci_ne]
        linarith [hE j i₀ hci_ne, valK.isIntegral_pow ht i₀ hti_ne]
      exact lt_of_lt_of_le h1 hge
    linarith [valK.isIntegral_pow hu j hu_ne]
  let S := (Finset.range ((E.map (Polynomial.eval₂RingHom (algebraMap K₀ K) t)).natDegree + 1)).filter
    (fun j => termU j ≠ 0)
  have hS_ne : S.Nonempty := by
    by_contra hEmp
    rw [Finset.not_nonempty_iff_eq_empty] at hEmp
    apply hne
    refine Finset.sum_eq_zero (fun j hj => ?_)
    by_contra hnz
    have : j ∈ S := Finset.mem_filter.mpr ⟨hj, hnz⟩
    rw [hEmp] at this
    exact Finset.notMem_empty j this
  obtain ⟨j₀, hj₀_mem, hj₀_min⟩ := S.exists_min_image (fun j => valK.v (termU j)) hS_ne
  have hge := valK.v_sum_ge _ termU (fun j hj hnz => hj₀_min j (Finset.mem_filter.mpr ⟨hj, hnz⟩)) hne
  exact lt_of_lt_of_le (hterm_gt j₀ (Finset.mem_filter.mp hj₀_mem).2) hge

/-- Bivariate Lipschitz estimate: if `IsIntegralBivar val₀ f` and `(t₁, u₁), (t₂, u₂) ∈ 𝒪_K²`
agree to valuation `≥ r` (`0 ≤ r`), then `evalBivar f t₁ u₁ - evalBivar f t₂ u₂` has valuation `≥ r`! -/
theorem evalBivar_sub_val_ge_of_close
    {val₀ : FieldAdditiveValuation K₀} {valK : FieldAdditiveValuation K}
    (hcompat : ∀ a : K₀, a ≠ 0 → valK.v (algebraMap K₀ K a) = val₀.v a)
    {f : (K₀[X])[X]} (hf : IsIntegralBivar val₀ f)
    {t₁ t₂ u₁ u₂ : K} {r : ℝ}
    (ht₁ : valK.IsIntegral t₁) (ht₂ : valK.IsIntegral t₂)
    (hu₁ : valK.IsIntegral u₁) (hu₂ : valK.IsIntegral u₂)
    (hdt : t₁ ≠ t₂ → r ≤ valK.v (t₁ - t₂))
    (hdu : u₁ ≠ u₂ → r ≤ valK.v (u₁ - u₂))
    (hne : evalBivar f t₁ u₁ ≠ evalBivar f t₂ u₂) :
    r ≤ valK.v (evalBivar f t₁ u₁ - evalBivar f t₂ u₂) := by
  -- Split `f(t₁, u₁) - f(t₂, u₂) = (f(t₁, u₁) - f(t₁, u₂)) + (f(t₁, u₂) - f(t₂, u₂))`.
  have hpart1 : evalBivar f t₁ u₁ ≠ evalBivar f t₁ u₂ →
      r ≤ valK.v (evalBivar f t₁ u₁ - evalBivar f t₁ u₂) := by
    intro h1
    have hu_ne : u₁ ≠ u₂ := fun heq => h1 (by rw [heq])
    rw [evalBivar_def_eq, evalBivar_def_eq] at h1 ⊢
    have hlip := integral_poly_lipschitz (K := K) (K' := K) valK
      (isIntegralPoly_map_eval_of_isIntegralBivar hcompat hf ht₁) hu₁ hu₂ hu_ne
      (by simpa using h1)
    exact le_trans (hdu hu_ne) (by simpa using hlip)
  have hpart2 : evalBivar f t₁ u₂ ≠ evalBivar f t₂ u₂ →
      r ≤ valK.v (evalBivar f t₁ u₂ - evalBivar f t₂ u₂) := by
    intro h2
    have ht_ne : t₁ ≠ t₂ := fun heq => h2 (by rw [heq])
    have hdiff_eq : evalBivar f t₁ u₂ - evalBivar f t₂ u₂ =
        (Finset.range (f.natDegree + 1)).sum (fun j =>
          (aeval t₁ (f.coeff j) - aeval t₂ (f.coeff j)) * u₂ ^ j) := by
      rw [evalBivar, evalBivar, Polynomial.eval₂_eq_sum_range, Polynomial.eval₂_eq_sum_range,
          ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl (fun j _ => ?_)
      change Polynomial.eval₂ (algebraMap K₀ K) t₁ (f.coeff j) * u₂ ^ j -
        Polynomial.eval₂ (algebraMap K₀ K) t₂ (f.coeff j) * u₂ ^ j = _
      simp only [Polynomial.aeval_def]
      ring
    rw [hdiff_eq]
    apply valK.v_sum_ge
    · intro j _ hterm
      have hfj_ne : aeval t₁ (f.coeff j) - aeval t₂ (f.coeff j) ≠ 0 := left_ne_zero_of_mul hterm
      have hu_ne : u₂ ^ j ≠ 0 := right_ne_zero_of_mul hterm
      rw [valK.hmul hfj_ne hu_ne]
      have hlip := integral_poly_lipschitz valK
        (isIntegralPoly_of_isIntegralBivar_coeff hcompat hf j) ht₁ ht₂ ht_ne
        (sub_ne_zero.mp hfj_ne)
      linarith [hdt ht_ne, valK.isIntegral_pow hu₂ j hu_ne]
    · rw [← hdiff_eq]; exact sub_ne_zero.mpr h2
  have hsplit : evalBivar f t₁ u₁ - evalBivar f t₂ u₂ =
      (evalBivar f t₁ u₁ - evalBivar f t₁ u₂) + (evalBivar f t₁ u₂ - evalBivar f t₂ u₂) := by ring
  rw [hsplit]
  by_cases h1 : evalBivar f t₁ u₁ = evalBivar f t₁ u₂
  · rw [h1, sub_self, zero_add]
    exact hpart2 (by rwa [← h1])
  · by_cases h2 : evalBivar f t₁ u₂ = evalBivar f t₂ u₂
    · rw [h2, sub_self, add_zero]
      rw [← h2]; exact hpart1 h1
    · exact le_trans (le_min (hpart1 h1) (hpart2 h2))
        (valK.hultra (sub_ne_zero.mpr h1) (sub_ne_zero.mpr h2) (by rw [← hsplit]; exact sub_ne_zero.mpr hne))

/-- Unit persistence under `> 0`-valuation perturbation on a bivariate integral polynomial. -/
theorem evalBivar_unit_of_close
    {val₀ : FieldAdditiveValuation K₀} {valK : FieldAdditiveValuation K}
    (hcompat : ∀ a : K₀, a ≠ 0 → valK.v (algebraMap K₀ K a) = val₀.v a)
    {f : (K₀[X])[X]} (hf : IsIntegralBivar val₀ f)
    {t_ref u_ref : K₀} (ht_ref : val₀.IsIntegral t_ref) (hu_ref : val₀.IsIntegral u_ref)
    (hunit : evalBivar f t_ref u_ref ≠ 0 ∧ val₀.v (evalBivar f t_ref u_ref) = 0)
    {t u : K} {r : ℝ} (hr : 0 < r)
    (ht : valK.IsIntegral t) (hu : valK.IsIntegral u)
    (hdt : t ≠ algebraMap K₀ K t_ref → r ≤ valK.v (t - algebraMap K₀ K t_ref))
    (hdu : u ≠ algebraMap K₀ K u_ref → r ≤ valK.v (u - algebraMap K₀ K u_ref)) :
    evalBivar f t u ≠ 0 ∧ valK.v (evalBivar f t u) = 0 := by
  have href_eq : evalBivar f (algebraMap K₀ K t_ref) (algebraMap K₀ K u_ref) =
      algebraMap K₀ K (evalBivar f t_ref u_ref) := evalBivar_algebraMap f t_ref u_ref
  have href_ne : evalBivar f (algebraMap K₀ K t_ref) (algebraMap K₀ K u_ref) ≠ 0 := by
    rw [href_eq]
    exact fun h0 => hunit.1 ((injective_iff_map_eq_zero _).mp (algebraMap K₀ K).injective _ h0)
  have href_val : valK.v (evalBivar f (algebraMap K₀ K t_ref) (algebraMap K₀ K u_ref)) = 0 := by
    rw [href_eq, hcompat _ hunit.1, hunit.2]
  by_cases heq : evalBivar f t u = evalBivar f (algebraMap K₀ K t_ref) (algebraMap K₀ K u_ref)
  · rw [heq]; exact ⟨href_ne, href_val⟩
  · have hdiff := evalBivar_sub_val_ge_of_close hcompat hf ht (isIntegral_of_compat hcompat ht_ref)
      hu (isIntegral_of_compat hcompat hu_ref) hdt hdu heq
    have hlt : valK.v (evalBivar f (algebraMap K₀ K t_ref) (algebraMap K₀ K u_ref)) <
        valK.v (evalBivar f t u - evalBivar f (algebraMap K₀ K t_ref) (algebraMap K₀ K u_ref)) := by
      rw [href_val]; linarith
    have hres := valK.toAdditiveValuation.val_add_eq_left_of_lt href_ne (sub_ne_zero.mpr heq) hlt
    have hsum : evalBivar f (algebraMap K₀ K t_ref) (algebraMap K₀ K u_ref) +
        (evalBivar f t u - evalBivar f (algebraMap K₀ K t_ref) (algebraMap K₀ K u_ref)) =
        evalBivar f t u := by ring
    rw [hsum] at hres
    exact ⟨hres.1, hres.2.trans href_val⟩

/-- **Gauss-norm unit denominator persistence (`v1` line 374):**
Directly consumes Mathlib's `denomPoly.gaussNorm (val₀.toAbsVal p) 1 = 1` (via
`gaussNorm_eq_one_iff_hasMinCoeffVal_zero`) to prove `denomPoly` is integral, and hence
`denomPoly(t)` remains a unit (`≠ 0`, `val = 0`) at EVERY lift `t ≡ t_ref`! -/
theorem denomPoly_unit_of_gaussNorm_and_close
    {p : ℕ} [Fact p.Prime]
    {val₀ : FieldAdditiveValuation K₀} {valK : FieldAdditiveValuation K}
    (hcompat : ∀ a : K₀, a ≠ 0 → valK.v (algebraMap K₀ K a) = val₀.v a)
    {denomPoly : K₀[X]} (hgn : denomPoly.gaussNorm (val₀.toAbsVal p) 1 = 1)
    {t_ref : K₀} (ht_ref : val₀.IsIntegral t_ref)
    (hunit_ref : denomPoly.eval t_ref ≠ 0 ∧ val₀.v (denomPoly.eval t_ref) = 0)
    {t : K} {r : ℝ} (hr : 0 < r) (ht : valK.IsIntegral t)
    (hdt : t ≠ algebraMap K₀ K t_ref → r ≤ valK.v (t - algebraMap K₀ K t_ref)) :
    Polynomial.eval₂ (algebraMap K₀ K) t denomPoly ≠ 0 ∧
      valK.v (Polynomial.eval₂ (algebraMap K₀ K) t denomPoly) = 0 := by
  have hmin0 : HasMinCoeffVal val₀ denomPoly 0 :=
    (gaussNorm_eq_one_iff_hasMinCoeffVal_zero p val₀ denomPoly).mp hgn
  have hC_int : IsIntegralBivar val₀ (Polynomial.C denomPoly) := by
    intro j i hi
    rw [Polynomial.coeff_C] at hi ⊢
    split_ifs at hi ⊢ with hj0
    · exact hmin0.1 i hi
    · simp at hi
  have hC_unit : evalBivar (Polynomial.C denomPoly) t_ref (0 : K₀) ≠ 0 ∧
      val₀.v (evalBivar (Polynomial.C denomPoly) t_ref (0 : K₀)) = 0 := by
    simpa [evalBivar, Polynomial.eval₂_C] using hunit_ref
  have hres := evalBivar_unit_of_close hcompat hC_int ht_ref val₀.isIntegral_zero hC_unit
    hr ht valK.isIntegral_zero hdt (fun h => (h (map_zero _).symm).elim)
  simpa [evalBivar, Polynomial.eval₂_C] using hres

/-- **Bivariate First-Order Taylor Expansion (`v1` lines 378--381):**
For any integral bivariate polynomial `f : (K₀[T])[U]` and integral `t, u, δ, η ∈ 𝒪_K` with
`val δ ≥ r`, `val η ≥ r` (`0 ≤ r`), the first-order Taylor remainder
`f(t + δ, u + η) - (f(t, u) + δ * f_T(t, u) + η * f_U(t, u))` has valuation `≥ 2 * r`! -/
theorem bivar_taylor_first_order
    {val₀ : FieldAdditiveValuation K₀} {valK : FieldAdditiveValuation K}
    (hcompat : ∀ a : K₀, a ≠ 0 → valK.v (algebraMap K₀ K a) = val₀.v a)
    {f : (K₀[X])[X]} (hf : IsIntegralBivar val₀ f)
    {t u δ η : K} {r : ℝ} (hr : 0 ≤ r)
    (ht : valK.IsIntegral t) (hu : valK.IsIntegral u)
    (hδ : δ ≠ 0 → r ≤ valK.v δ) (hη : η ≠ 0 → r ≤ valK.v η) :
    let rem := evalBivar f (t + δ) (u + η) -
      (evalBivar f t u + δ * evalBivar (bivarDerivT f) t u + η * evalBivar f.derivative t u)
    rem ≠ 0 → 2 * r ≤ valK.v rem := by
  have hδ_int : valK.IsIntegral δ := fun h => le_trans hr (hδ h)
  have hη_int : valK.IsIntegral η := fun h => le_trans hr (hη h)
  have htδ_int : valK.IsIntegral (t + δ) := valK.isIntegral_add ht hδ_int
  -- Step 1: Quadratic Taylor in `u + η` for `f_tδ := f(t + δ, ·)`.
  set f_tδ : K[X] := f.map (Polynomial.eval₂RingHom (algebraMap K₀ K) (t + δ))
  have hf_tδ_int : IsIntegralPoly (K := K) (K' := K) valK f_tδ :=
    isIntegralPoly_map_eval_of_isIntegralBivar hcompat hf htδ_int
  set T_u : K[X] := Polynomial.taylor u (f_tδ.map (algebraMap K K))
  set R_u : K := (Finset.range (T_u.natDegree - 1)).sum (fun j => T_u.coeff (j + 2) * η ^ j)
  have hR_u_eq : aeval (u + η) f_tδ - (aeval u f_tδ + aeval u f_tδ.derivative * η) = η ^ 2 * R_u :=
    aeval_add_eq_quadratic_remainder (K := K) (K' := K) f_tδ u η
  have hR_u_val : valK.IsIntegral R_u :=
    valK.isIntegral_sum _ _ (fun j _ =>
      valK.isIntegral_mul (isIntegral_taylor_map_coeff valK hf_tδ_int hu (j + 2))
        (valK.isIntegral_pow hη_int j))
  have hRu_term : η ^ 2 * R_u ≠ 0 → 2 * r ≤ valK.v (η ^ 2 * R_u) := by
    intro hne
    have hηne : η ≠ 0 := fun h0 => left_ne_zero_of_mul hne (by simp [h0])
    have hRne : R_u ≠ 0 := right_ne_zero_of_mul hne
    rw [valK.hmul (pow_ne_zero 2 hηne) hRne, valK.v_pow hηne 2, Nat.cast_ofNat]
    linarith [hR_u_val hRne, hη hηne]
  -- Step 2: Expand `evalBivar f (t + δ) u - evalBivar f t u - δ * evalBivar (bivarDerivT f) t u`
  -- term-by-term in `j` using `aeval_add_eq_quadratic_remainder` on each `f.coeff j`!
  have hT_quad : evalBivar f (t + δ) u - evalBivar f t u - δ * evalBivar (bivarDerivT f) t u ≠ 0 →
      2 * r ≤ valK.v (evalBivar f (t + δ) u - evalBivar f t u - δ * evalBivar (bivarDerivT f) t u) := by
    intro hne
    have hbT_coeff : ∀ j : ℕ, (bivarDerivT f).coeff j = (f.coeff j).derivative := by
      intro j
      rw [bivarDerivT, Polynomial.sum_def, Polynomial.finsetSum_coeff]
      by_cases hj : j ∈ f.support
      · rw [Finset.sum_eq_single j]
        · simp
        · intro k _ hkj; simp [Polynomial.coeff_monomial, hkj]
        · intro hnm; exact (hnm hj).elim
      · have hf0 : f.coeff j = 0 := Polynomial.notMem_support_iff.mp hj
        rw [hf0, Polynomial.derivative_zero]
        refine Finset.sum_eq_zero (fun k hk => ?_)
        have hkj : k ≠ j := fun h => hj (h ▸ hk)
        simp [Polynomial.coeff_monomial, hkj]
    have hdeg_le : (bivarDerivT f).natDegree ≤ f.natDegree := by
      by_cases h0 : bivarDerivT f = 0
      · rw [h0, Polynomial.natDegree_zero]; exact Nat.zero_le _
      · by_contra hgt
        have hlt : f.natDegree < (bivarDerivT f).natDegree := Nat.lt_of_not_ge hgt
        have hcz : (bivarDerivT f).coeff (bivarDerivT f).natDegree = 0 := by
          rw [hbT_coeff, Polynomial.coeff_eq_zero_of_natDegree_lt hlt, Polynomial.derivative_zero]
        exact Polynomial.leadingCoeff_ne_zero.mpr h0 hcz
    have hsum_eq : evalBivar f (t + δ) u - evalBivar f t u - δ * evalBivar (bivarDerivT f) t u =
        (Finset.range (f.natDegree + 1)).sum (fun j =>
          (aeval (t + δ) (f.coeff j) - aeval t (f.coeff j) - δ * aeval t (f.coeff j).derivative) * u ^ j) := by
      have hbT_sum : evalBivar (bivarDerivT f) t u =
          (Finset.range (f.natDegree + 1)).sum (fun j =>
            Polynomial.eval₂ (algebraMap K₀ K) t ((bivarDerivT f).coeff j) * u ^ j) := by
        rw [evalBivar, Polynomial.eval₂_eq_sum_range]
        refine Finset.sum_subset (Finset.range_mono (Nat.succ_le_succ hdeg_le)) (fun j _ hj => ?_)
        have hgt : (bivarDerivT f).natDegree < j := by
          rw [Finset.mem_range] at hj; omega
        rw [Polynomial.coeff_eq_zero_of_natDegree_lt hgt, map_zero, zero_mul]
      rw [hbT_sum, evalBivar, evalBivar,
          Polynomial.eval₂_eq_sum_range, Polynomial.eval₂_eq_sum_range,
          Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl (fun j _ => ?_)
      rw [hbT_coeff j]
      simp only [Polynomial.coe_eval₂RingHom, Polynomial.aeval_def]
      ring
    rw [hsum_eq]
    apply valK.v_sum_ge
    · intro j _ hterm
      have h1_ne : aeval (t + δ) (f.coeff j) - aeval t (f.coeff j) -
          δ * aeval t (f.coeff j).derivative ≠ 0 := left_ne_zero_of_mul hterm
      have hu_ne : u ^ j ≠ 0 := right_ne_zero_of_mul hterm
      rw [valK.hmul h1_ne hu_ne]
      set Tj : K[X] := Polynomial.taylor t ((f.coeff j).map (algebraMap K₀ K))
      set Rj : K := (Finset.range (Tj.natDegree - 1)).sum (fun k => Tj.coeff (k + 2) * δ ^ k)
      have hRj_eq : aeval (t + δ) (f.coeff j) - (aeval t (f.coeff j) + aeval t (f.coeff j).derivative * δ) =
          δ ^ 2 * Rj := aeval_add_eq_quadratic_remainder (f.coeff j) t δ
      have hRj_val : valK.IsIntegral Rj :=
        valK.isIntegral_sum _ _ (fun k _ =>
          valK.isIntegral_mul (isIntegral_taylor_map_coeff valK
            (isIntegralPoly_of_isIntegralBivar_coeff hcompat hf j) ht (k + 2))
            (valK.isIntegral_pow hδ_int k))
      have hsub_eq : aeval (t + δ) (f.coeff j) - aeval t (f.coeff j) -
          δ * aeval t (f.coeff j).derivative = δ ^ 2 * Rj := by
        linear_combination hRj_eq
      rw [hsub_eq] at h1_ne ⊢
      have hδne : δ ≠ 0 := fun h0 => left_ne_zero_of_mul h1_ne (by simp [h0])
      have hRjne : Rj ≠ 0 := right_ne_zero_of_mul h1_ne
      rw [valK.hmul (pow_ne_zero 2 hδne) hRjne, valK.v_pow hδne 2, Nat.cast_ofNat]
      linarith [hRj_val hRjne, hδ hδne, valK.isIntegral_pow hu j hu_ne]
    · rw [← hsum_eq]; exact hne
  -- Step 3: Cross term `η * (f_U(t + δ, u) - f_U(t, u))` has valuation `≥ r + r = 2 * r`!
  have hcross : η * (evalBivar f.derivative (t + δ) u - evalBivar f.derivative t u) ≠ 0 →
      2 * r ≤ valK.v (η * (evalBivar f.derivative (t + δ) u - evalBivar f.derivative t u)) := by
    intro hne
    have hηne : η ≠ 0 := left_ne_zero_of_mul hne
    have hdne : evalBivar f.derivative (t + δ) u - evalBivar f.derivative t u ≠ 0 := right_ne_zero_of_mul hne
    rw [valK.hmul hηne hdne]
    have hlip := evalBivar_sub_val_ge_of_close hcompat (isIntegralBivar_derivative hf)
      htδ_int ht hu hu (fun h => hδ (by simpa [add_sub_cancel_left] using sub_ne_zero.mpr h) |> fun h' => by simpa [add_sub_cancel_left] using h')
      (fun h => (h rfl).elim) (sub_ne_zero.mp hdne)
    linarith [hη hηne]
  -- Combine all 3 terms!
  have hf_tδ_deriv : f_tδ.derivative = f.derivative.map (Polynomial.eval₂RingHom (algebraMap K₀ K) (t + δ)) :=
    Polynomial.derivative_map f _
  have hrem_split :
      evalBivar f (t + δ) (u + η) -
        (evalBivar f t u + δ * evalBivar (bivarDerivT f) t u + η * evalBivar f.derivative t u) =
      (evalBivar f (t + δ) u - evalBivar f t u - δ * evalBivar (bivarDerivT f) t u) +
      η * (evalBivar f.derivative (t + δ) u - evalBivar f.derivative t u) +
      η ^ 2 * R_u := by
    have h1 : evalBivar f (t + δ) (u + η) -
        (evalBivar f (t + δ) u + evalBivar f.derivative (t + δ) u * η) = η ^ 2 * R_u := by
      rw [evalBivar_def_eq, evalBivar_def_eq, evalBivar_def_eq, ← hf_tδ_deriv]
      simpa [f_tδ] using hR_u_eq
    linear_combination h1
  intro rem hrem_ne
  dsimp only [rem] at hrem_ne ⊢
  rw [hrem_split] at hrem_ne ⊢
  set T₁ := evalBivar f (t + δ) u - evalBivar f t u - δ * evalBivar (bivarDerivT f) t u
  set T₂ := η * (evalBivar f.derivative (t + δ) u - evalBivar f.derivative t u)
  set T₃ := η ^ 2 * R_u
  have h12 : T₁ + T₂ ≠ 0 → 2 * r ≤ valK.v (T₁ + T₂) := by
    intro hne12
    by_cases h1 : T₁ = 0
    · rw [h1, zero_add] at hne12 ⊢; exact hcross hne12
    · by_cases h2 : T₂ = 0
      · rw [h2, add_zero] at hne12 ⊢; exact hT_quad hne12
      · exact le_trans (le_min (hT_quad h1) (hcross h2)) (valK.hultra h1 h2 hne12)
  by_cases h12_0 : T₁ + T₂ = 0
  · rw [h12_0, zero_add] at hrem_ne ⊢; exact hRu_term hrem_ne
  · by_cases h3_0 : T₃ = 0
    · rw [h3_0, add_zero] at hrem_ne ⊢; exact h12 h12_0
    · exact le_trans (le_min (h12 h12_0) (hRu_term h3_0)) (valK.hultra h12_0 h3_0 hrem_ne)

/-- **Étale-Sheet Hensel Lift (`v1` lines 376--378):**
Applies `ultrametric_newton_hensel` to the univariate slice `H(t, ·) : K[U]` to lift any
approximate root `u_init ∈ 𝒪_K` with `val_K(H(t, u_init)) ≥ r > 0` and unit derivative
`val_K(H_U(t, u_init)) = 0` to an exact root `u_exact ∈ 𝒪_K` (`H(t, u_exact) = 0`,
`val_K(u_exact - u_init) ≥ r`)! -/
theorem etale_sheet_hensel_lift
    {val₀ : FieldAdditiveValuation K₀} {valK : FieldAdditiveValuation K}
    (hcompat : ∀ a : K₀, a ≠ 0 → valK.v (algebraMap K₀ K a) = val₀.v a)
    (hComp : valK.IsComplete)
    {H : (K₀[X])[X]} (hH : IsIntegralBivar val₀ H)
    {t u_init : K} {r : ℝ} (hr : 0 < r)
    (ht : valK.IsIntegral t) (hu_init : valK.IsIntegral u_init)
    (hH_small : evalBivar H t u_init ≠ 0 → r ≤ valK.v (evalBivar H t u_init))
    (hHU_unit : evalBivar H.derivative t u_init ≠ 0 ∧ valK.v (evalBivar H.derivative t u_init) = 0) :
    ∃ u_exact : K,
      valK.IsIntegral u_exact ∧
      evalBivar H t u_exact = 0 ∧
      (u_exact ≠ u_init → r ≤ valK.v (u_exact - u_init)) := by
  by_cases h0 : evalBivar H t u_init = 0
  · exact ⟨u_init, hu_init, h0, fun h => (h rfl).elim⟩
  · set Ht : K[X] := H.map (Polynomial.eval₂RingHom (algebraMap K₀ K) t)
    have hHt_int : IsIntegralPoly (K := K) (K' := K) valK Ht :=
      isIntegralPoly_map_eval_of_isIntegralBivar hcompat hH ht
    have hHt_deriv : Ht.derivative = H.derivative.map (Polynomial.eval₂RingHom (algebraMap K₀ K) t) :=
      Polynomial.derivative_map H _
    have hPa : aeval u_init Ht ≠ 0 := by simpa [Ht, evalBivar_def_eq] using h0
    have hPda : aeval u_init Ht.derivative ≠ 0 := by
      simpa [Ht, hHt_deriv, evalBivar_def_eq] using hHU_unit.1
    have hval_d : valK.v (aeval u_init Ht.derivative) = 0 := by
      simpa [Ht, hHt_deriv, evalBivar_def_eq] using hHU_unit.2
    have hval_a : r ≤ valK.v (aeval u_init Ht) := by
      simpa [Ht, evalBivar_def_eq] using hH_small h0
    have hgap : 2 * valK.v (aeval u_init Ht.derivative) < valK.v (aeval u_init Ht) := by
      rw [hval_d]; linarith
    obtain ⟨u_exact, hu_int, hu_root, hu_close⟩ :=
      ultrametric_newton_hensel (K := K) (K' := K) valK hComp hHt_int hu_init hPda
        (by rw [hval_d]) (fun _ => hgap)
    refine ⟨u_exact, hu_int, by simpa [Ht, evalBivar_def_eq] using hu_root, fun hne => ?_⟩
    have hc := hu_close hne
    rw [hval_d, sub_zero] at hc
    linarith

/-- **Two-Lift `z ∈ {0, 1}` Shifted-Eisenstein Perturbation (`v1` lines 375--385):**
Using ONLY the two lifts `t₀ = t_ref` (`z = 0`) and `t₁ = t_ref + π` (`z = 1`) along the Hensel
étale sheet `H(t_z, u_z) = 0` (NO global `∀ h : K` Taylor hypothesis!), chooses `z : Fin 2` and
exact sheet lift `u_z ∈ 𝒪_K` such that the specialized polynomial `P_spec := P_sheet.map (evalSheetHom t_z u_z)`
satisfies `IsEisensteinShifted valK P_spec (algebraMap K₀ K c₀) q e_K`! -/
theorem two_lift_eisenstein_specialization
    {n p : ℕ} [Fact p.Prime] {D : ℝ}
    (inp : GaussFieldRationalSpecInput n p D) (e₀ : ℕ) (he₀ : 0 < e₀) :
    letI := inp.instFieldK₀
    letI := inp.instFieldK e₀
    letI := inp.instAlgK₀ e₀
    ∃ (z : Fin 2) (u_z : inp.K e₀),
      let t_z : inp.K e₀ := algebraMap inp.K₀ (inp.K e₀) inp.t_ref + (z.1 : inp.K e₀) * inp.pi e₀
      (inp.val_K e₀).IsIntegral t_z ∧
      (inp.val_K e₀).IsIntegral u_z ∧
      (t_z ≠ algebraMap inp.K₀ (inp.K e₀) inp.t_ref →
        1 / (inp.specIndex e₀ : ℝ) ≤ (inp.val_K e₀).v (t_z - algebraMap inp.K₀ (inp.K e₀) inp.t_ref)) ∧
      (u_z ≠ algebraMap inp.K₀ (inp.K e₀) inp.u_ref →
        1 / (inp.specIndex e₀ : ℝ) ≤ (inp.val_K e₀).v (u_z - algebraMap inp.K₀ (inp.K e₀) inp.u_ref)) ∧
      evalBivar inp.H t_z u_z = 0 ∧
      ∃ (hden : Polynomial.eval₂ (algebraMap inp.K₀ (inp.K e₀)) t_z inp.denomPoly ≠ 0),
        (inp.val_K e₀).v (Polynomial.eval₂ (algebraMap inp.K₀ (inp.K e₀)) t_z inp.denomPoly) = 0 ∧
        IsEisensteinShifted (inp.val_K e₀)
          (inp.P_sheet.map (evalSheetHom inp.denomPoly t_z u_z hden))
          (algebraMap inp.K₀ (inp.K e₀) inp.c₀)
          (Nat.card inp.wildGroup) (inp.specIndex e₀ : ℝ) := by
  let _ := inp.instFieldK₀
  let _ := inp.instFieldK e₀
  let _ := inp.instAlgK₀ e₀
  set val₀ := inp.val₀
  set valK := inp.val_K e₀
  set e_K : ℝ := (inp.specIndex e₀ : ℝ)
  have he_ge1 : (1 : ℝ) ≤ e_K := by
    dsimp [e_K]
    have h1 : 1 ≤ inp.specIndex e₀ := le_trans he₀ (inp.hspecIndex_ge e₀ he₀)
    exact_mod_cast h1
  have he_pos : 0 < e_K := lt_of_lt_of_le zero_lt_one he_ge1
  have hinv_pos : 0 < 1 / e_K := one_div_pos.mpr he_pos
  have hcompat := inp.hval_K_compat e₀
  have hLat := inp.hBaseLattice_K e₀ he₀
  have hComp := inp.hComplete_K e₀ he₀
  have hpi := inp.hpi_val e₀ he₀
  have hpi_int : valK.IsIntegral (inp.pi e₀) := fun _ => by rw [hpi.2]; exact hinv_pos.le
  -- Helper: any element of `K` with strictly positive valuation has valuation `≥ 1 / e_K` by `hBaseLattice_K`!
  have hpos_ge_inv : ∀ x : inp.K e₀, x ≠ 0 → 0 < valK.v x → 1 / e_K ≤ valK.v x := by
    intro x hx hpos
    obtain ⟨k, hk⟩ := hLat x hx
    rw [hk] at hpos ⊢
    have hk_pos : (0 : ℝ) < (k : ℝ) := by
      have h1 := mul_pos hpos he_pos
      rwa [div_mul_cancel₀ _ he_pos.ne'] at h1
    have hk_int : (1 : ℤ) ≤ k := by
      have : (0 : ℤ) < k := by exact_mod_cast hk_pos
      omega
    have hk_ge1 : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk_int
    exact div_le_div_of_nonneg_right hk_ge1 he_pos.le
  set t₀ : inp.K e₀ := algebraMap inp.K₀ (inp.K e₀) inp.t_ref
  set u_refK : inp.K e₀ := algebraMap inp.K₀ (inp.K e₀) inp.u_ref
  have ht₀_int : valK.IsIntegral t₀ := isIntegral_of_compat hcompat inp.ht_ref_int
  have hu_refK_int : valK.IsIntegral u_refK := isIntegral_of_compat hcompat inp.hu_ref_int
  -- Step 1: Hensel-lift `u₀` on `H(t₀, ·)` starting from `u_refK`.
  have hH_t0_small : evalBivar inp.H t₀ u_refK ≠ 0 → 1 / e_K ≤ valK.v (evalBivar inp.H t₀ u_refK) := by
    intro hne
    rw [evalBivar_algebraMap] at hne ⊢
    have h0ne : evalBivar inp.H inp.t_ref inp.u_ref ≠ 0 :=
      fun h0 => hne (by rw [h0, map_zero])
    exact hpos_ge_inv _ hne (by rw [hcompat _ h0ne]; exact inp.hH_ref_pos h0ne)
  have hHU_t0_unit : evalBivar inp.H.derivative t₀ u_refK ≠ 0 ∧
      valK.v (evalBivar inp.H.derivative t₀ u_refK) = 0 :=
    evalBivar_unit_of_close hcompat (isIntegralBivar_derivative inp.hH_int) inp.ht_ref_int inp.hu_ref_int
      inp.hH_U_unit_ref hinv_pos ht₀_int hu_refK_int (fun h => (h rfl).elim) (fun h => (h rfl).elim)
  obtain ⟨u₀, hu₀_int, hH_u0, hu₀_close⟩ :=
    etale_sheet_hensel_lift hcompat hComp inp.hH_int hinv_pos ht₀_int hu_refK_int hH_t0_small hHU_t0_unit
  -- Helper: any `(t, u)` close to `(t_ref, u_ref)` with `H(t, u) = 0` and exact `v(P_shift0_num t u) = 1/e_K`
  -- immediately produces `IsEisensteinShifted`!
  have hmake_eis : ∀ (t u : inp.K e₀),
      valK.IsIntegral t → valK.IsIntegral u →
      (t ≠ t₀ → 1 / e_K ≤ valK.v (t - t₀)) →
      (u ≠ u_refK → 1 / e_K ≤ valK.v (u - u_refK)) →
      evalBivar inp.H t u = 0 →
      (evalBivar inp.P_shift0_num t u ≠ 0 ∧ valK.v (evalBivar inp.P_shift0_num t u) = 1 / e_K) →
      ∃ (hden : Polynomial.eval₂ (algebraMap inp.K₀ (inp.K e₀)) t inp.denomPoly ≠ 0),
        valK.v (Polynomial.eval₂ (algebraMap inp.K₀ (inp.K e₀)) t inp.denomPoly) = 0 ∧
        IsEisensteinShifted valK
          (inp.P_sheet.map (evalSheetHom inp.denomPoly t u hden))
          (algebraMap inp.K₀ (inp.K e₀) inp.c₀)
          (Nat.card inp.wildGroup) e_K := by
    intro t u ht hu hdt hdu hHtu hP0_exact
    have hden_unit := denomPoly_unit_of_gaussNorm_and_close (p := p) hcompat inp.hdenom_gaussNorm
      inp.ht_ref_int inp.hdenom_unit_ref hinv_pos ht hdt
    refine ⟨hden_unit.1, hden_unit.2, ?_⟩
    set ev := evalSheetHom inp.denomPoly t u hden_unit.1
    set P_spec : (inp.K e₀)[X] := inp.P_sheet.map ev
    have hP_monic : P_spec.Monic := inp.hP_sheet_monic.map ev
    have hP_deg : P_spec.natDegree = Nat.card inp.wildGroup := by
      rw [inp.hP_sheet_monic.natDegree_map ev, inp.hP_sheet_deg]
    -- Show `taylor (algebraMap c₀) P_spec = (taylor (scalarToSheet c₀) P_sheet).map ev`.
    have htaylor_map : Polynomial.taylor (algebraMap inp.K₀ (inp.K e₀) inp.c₀) P_spec =
        (Polynomial.taylor (scalarToSheet inp.denomPoly inp.c₀) inp.P_sheet).map ev := by
      rw [Polynomial.taylor_apply, Polynomial.taylor_apply, Polynomial.map_comp,
          Polynomial.map_add, Polynomial.map_X, Polynomial.map_C, evalSheetHom_scalar]
    -- Constant term of shifted polynomial has exact valuation `1 / e_K` via `hP_shift0_eq`!
    have hQ0_eq : (Polynomial.taylor (algebraMap inp.K₀ (inp.K e₀) inp.c₀) P_spec).coeff 0 =
        evalBivar inp.P_shift0_num t u *
          ((Polynomial.eval₂ (algebraMap inp.K₀ (inp.K e₀)) t inp.denomPoly)⁻¹) ^ inp.P_shift0_pow := by
      rw [htaylor_map, Polynomial.coeff_map, inp.hP_shift0_eq, map_mul, map_pow,
          evalSheetHom_bivar, evalSheetHom_invDenom]
    have hden_inv_ne : ((Polynomial.eval₂ (algebraMap inp.K₀ (inp.K e₀)) t inp.denomPoly)⁻¹) ^ inp.P_shift0_pow ≠ 0 :=
      pow_ne_zero _ (inv_ne_zero hden_unit.1)
    have hden_inv_val : valK.v (((Polynomial.eval₂ (algebraMap inp.K₀ (inp.K e₀)) t inp.denomPoly)⁻¹) ^ inp.P_shift0_pow) = 0 := by
      rw [valK.v_pow (inv_ne_zero hden_unit.1), valK.v_inv hden_unit.1, hden_unit.2]; ring
    have hQ0_ne : (Polynomial.taylor (algebraMap inp.K₀ (inp.K e₀) inp.c₀) P_spec).coeff 0 ≠ 0 := by
      rw [hQ0_eq]; exact mul_ne_zero hP0_exact.1 hden_inv_ne
    have hQ0_val : valK.v ((Polynomial.taylor (algebraMap inp.K₀ (inp.K e₀) inp.c₀) P_spec).coeff 0) = 1 / e_K := by
      rw [hQ0_eq, valK.hmul hP0_exact.1 hden_inv_ne, hP0_exact.2, hden_inv_val, add_zero]
    -- Intermediate coefficients `1 ≤ i < q`: close to `(t_ref, u_ref)` where they are `0` or `> 0`, hence `≥ 1 / e_K`!
    have hQi_ge : ∀ i : ℕ, 1 ≤ i → i < Nat.card inp.wildGroup →
        (Polynomial.taylor (algebraMap inp.K₀ (inp.K e₀) inp.c₀) P_spec).coeff i ≠ 0 →
        1 / e_K ≤ valK.v ((Polynomial.taylor (algebraMap inp.K₀ (inp.K e₀) inp.c₀) P_spec).coeff i) := by
      intro i _ hi_lt hci_ne
      set ev_ref := evalSheetHom inp.denomPoly inp.t_ref inp.u_ref (by simpa using inp.hdenom_unit_ref.1)
      set P_ref_K₀ : inp.K₀[X] := inp.P_sheet.map ev_ref
      set P_ref_K : (inp.K e₀)[X] := P_ref_K₀.map (algebraMap inp.K₀ (inp.K e₀))
      have hden0_unit := denomPoly_unit_of_gaussNorm_and_close (p := p) hcompat inp.hdenom_gaussNorm
        inp.ht_ref_int inp.hdenom_unit_ref hinv_pos ht₀_int (fun h => (h rfl).elim)
      have hden_int_K : IsIntegralPoly (K := inp.K₀) (K' := inp.K e₀) valK inp.denomPoly := by
        have hmin0 := (gaussNorm_eq_one_iff_hasMinCoeffVal_zero p val₀ inp.denomPoly).mp inp.hdenom_gaussNorm
        intro m hm; rw [hcompat _ hm]; exact hmin0.1 m hm
      -- Every `Y`-coefficient of `P_spec - P_ref_K` has valuation `≥ 1 / e_K`!
      have hP_diff : HasCoeffValGe (K := inp.K e₀) (K' := inp.K e₀) valK (P_spec - P_ref_K) (1 / e_K) := by
        intro j hj
        rw [Polynomial.coeff_sub, Polynomial.coeff_map, Polynomial.coeff_map, Polynomial.coeff_map] at hj ⊢
        obtain ⟨k, num, hreq, hnum_int⟩ := inp.hP_sheet_int j
        set d_t := Polynomial.eval₂ (algebraMap inp.K₀ (inp.K e₀)) t inp.denomPoly
        set d_0 := Polynomial.eval₂ (algebraMap inp.K₀ (inp.K e₀)) t₀ inp.denomPoly
        have hLHS : ev (inp.P_sheet.coeff j) = evalBivar num t u * (d_t⁻¹) ^ k := by
          rw [hreq, map_mul, map_pow, evalSheetHom_bivar, evalSheetHom_invDenom]
        have hRHS : algebraMap inp.K₀ (inp.K e₀) (ev_ref (inp.P_sheet.coeff j)) =
            evalBivar num t₀ u_refK * (d_0⁻¹) ^ k := by
          rw [hreq, map_mul, map_pow, evalSheetHom_bivar, evalSheetHom_invDenom,
              map_mul, map_pow, map_inv₀, evalBivar_algebraMap]
          congr 3
          change algebraMap inp.K₀ (inp.K e₀) (Polynomial.eval₂ (RingHom.id inp.K₀) inp.t_ref inp.denomPoly) = d_0
          rw [Polynomial.hom_eval₂]; rfl
        change 1 / e_K ≤ valK.v (ev (inp.P_sheet.coeff j) -
          algebraMap inp.K₀ (inp.K e₀) (ev_ref (inp.P_sheet.coeff j)))
        rw [hLHS, hRHS] at hj ⊢
        -- Clear the unit denominators `d_t ^ k * d_0 ^ k` (valuation `0`):
        have hdt_pow_ne : d_t ^ k ≠ 0 := pow_ne_zero k hden_unit.1
        have hd0_pow_ne : d_0 ^ k ≠ 0 := pow_ne_zero k hden0_unit.1
        have hdt_pow_val : valK.v (d_t ^ k) = 0 := by rw [valK.v_pow hden_unit.1 k, hden_unit.2, mul_zero]
        have hd0_pow_val : valK.v (d_0 ^ k) = 0 := by rw [valK.v_pow hden0_unit.1 k, hden0_unit.2, mul_zero]
        have hclr : evalBivar num t u * (d_t⁻¹) ^ k - evalBivar num t₀ u_refK * (d_0⁻¹) ^ k =
            ((evalBivar num t u - evalBivar num t₀ u_refK) * d_0 ^ k +
              evalBivar num t₀ u_refK * (d_0 ^ k - d_t ^ k)) / (d_t ^ k * d_0 ^ k) := by
          rw [inv_pow, inv_pow]; field_simp [hdt_pow_ne, hd0_pow_ne]; ring
        rw [hclr] at hj ⊢
        have hnum_ne : (evalBivar num t u - evalBivar num t₀ u_refK) * d_0 ^ k +
            evalBivar num t₀ u_refK * (d_0 ^ k - d_t ^ k) ≠ 0 :=
          fun h0 => hj (by rw [h0, zero_div])
        rw [valK.v_div hnum_ne (mul_ne_zero hdt_pow_ne hd0_pow_ne),
            valK.hmul hdt_pow_ne hd0_pow_ne, hdt_pow_val, hd0_pow_val, add_zero, sub_zero]
        have hterm1 : (evalBivar num t u - evalBivar num t₀ u_refK) * d_0 ^ k ≠ 0 →
            1 / e_K ≤ valK.v ((evalBivar num t u - evalBivar num t₀ u_refK) * d_0 ^ k) := by
          intro h1
          have hsub_ne : evalBivar num t u - evalBivar num t₀ u_refK ≠ 0 := left_ne_zero_of_mul h1
          rw [valK.hmul hsub_ne hd0_pow_ne, hd0_pow_val, add_zero]
          exact evalBivar_sub_val_ge_of_close hcompat hnum_int ht ht₀_int hu hu_refK_int hdt hdu
            (sub_ne_zero.mp hsub_ne)
        have hterm2 : evalBivar num t₀ u_refK * (d_0 ^ k - d_t ^ k) ≠ 0 →
            1 / e_K ≤ valK.v (evalBivar num t₀ u_refK * (d_0 ^ k - d_t ^ k)) := by
          intro h2
          have h1_ne : evalBivar num t₀ u_refK ≠ 0 := left_ne_zero_of_mul h2
          have h2_ne : d_0 ^ k - d_t ^ k ≠ 0 := right_ne_zero_of_mul h2
          rw [valK.hmul h1_ne h2_ne]
          have hnum0_int := isIntegral_evalBivar_of_isIntegralBivar hcompat hnum_int ht₀_int hu_refK_int h1_ne
          have hdt_int : valK.IsIntegral d_t := fun _ => by rw [hden_unit.2]
          have hd0_int : valK.IsIntegral d_0 := fun _ => by rw [hden0_unit.2]
          have hpow_diff : 1 / e_K ≤ valK.v (d_0 ^ k - d_t ^ k) := by
            have hd_diff : d_0 ≠ d_t → 1 / e_K ≤ valK.v (d_0 - d_t) := by
              intro hdne
              have ht_ne : t ≠ t₀ := fun heq => hdne (by simp [d_0, d_t, heq])
              have hlip := integral_poly_lipschitz valK hden_int_K ht₀_int ht ht_ne.symm
                (by simpa [d_0, d_t, Polynomial.aeval_def] using hdne)
              rw [← neg_sub t t₀, valK.hneg] at hlip
              exact le_trans (hdt ht_ne) (by simpa [d_0, d_t, Polynomial.aeval_def] using hlip)
            -- `d_0^k - d_t^k = (d_0 - d_t) * ∑_{r<k} d_0^r d_t^{k-1-r}`
            have hfac : d_0 ^ k - d_t ^ k = (d_0 - d_t) * (Finset.range k).sum (fun r => d_0 ^ r * d_t ^ (k - 1 - r)) := by
              rw [mul_comm]; exact (geom_sum₂_mul d_0 d_t k).symm
            rw [hfac] at h2_ne ⊢
            have hsub_ne : d_0 - d_t ≠ 0 := left_ne_zero_of_mul h2_ne
            have hsum_ne : (Finset.range k).sum (fun r => d_0 ^ r * d_t ^ (k - 1 - r)) ≠ 0 := right_ne_zero_of_mul h2_ne
            rw [valK.hmul hsub_ne hsum_ne]
            have hsum_int : 0 ≤ valK.v ((Finset.range k).sum (fun r => d_0 ^ r * d_t ^ (k - 1 - r))) :=
              valK.isIntegral_sum _ _ (fun r _ => valK.isIntegral_mul (valK.isIntegral_pow hd0_int r)
                (valK.isIntegral_pow hdt_int (k - 1 - r))) hsum_ne
            linarith [hd_diff (sub_ne_zero.mp hsub_ne)]
          linarith
        by_cases h1 : (evalBivar num t u - evalBivar num t₀ u_refK) * d_0 ^ k = 0
        · rw [h1, zero_add] at hnum_ne ⊢; exact hterm2 hnum_ne
        · by_cases h2 : evalBivar num t₀ u_refK * (d_0 ^ k - d_t ^ k) = 0
          · rw [h2, add_zero] at hnum_ne ⊢; exact hterm1 hnum_ne
          · exact le_trans (le_min (hterm1 h1) (hterm2 h2)) (valK.hultra h1 h2 hnum_ne)
      -- Translate `P_spec - P_ref_K` by integral `algebraMap c₀` via `hasCoeffValGe_taylor`!
      have htaylor_diff : HasCoeffValGe (K := inp.K e₀) (K' := inp.K e₀) valK
          (Polynomial.taylor (algebraMap inp.K₀ (inp.K e₀) inp.c₀) (P_spec - P_ref_K)) (1 / e_K) :=
        hasCoeffValGe_taylor (K := inp.K e₀) (K' := inp.K e₀) valK
          (isIntegral_of_compat hcompat inp.hc₀_int) hP_diff
      have hRef_i : (Polynomial.taylor (algebraMap inp.K₀ (inp.K e₀) inp.c₀) P_ref_K).coeff i ≠ 0 →
          1 / e_K ≤ valK.v ((Polynomial.taylor (algebraMap inp.K₀ (inp.K e₀) inp.c₀) P_ref_K).coeff i) := by
        intro href_ne
        have hmap_t : Polynomial.taylor (algebraMap inp.K₀ (inp.K e₀) inp.c₀) P_ref_K =
            (Polynomial.taylor inp.c₀ P_ref_K₀).map (algebraMap inp.K₀ (inp.K e₀)) := by
          rw [Polynomial.taylor_apply, Polynomial.taylor_apply, Polynomial.map_comp,
              Polynomial.map_add, Polynomial.map_X, Polynomial.map_C]
        rw [hmap_t, Polynomial.coeff_map] at href_ne ⊢
        have h0_ne : (Polynomial.taylor inp.c₀ P_ref_K₀).coeff i ≠ 0 :=
          fun h0 => href_ne (by rw [h0, map_zero])
        exact hpos_ge_inv _ href_ne (by rw [hcompat _ h0_ne]; exact inp.hP_shift_red_pos i hi_lt h0_ne)
      have hsplit : (Polynomial.taylor (algebraMap inp.K₀ (inp.K e₀) inp.c₀) P_spec).coeff i =
          (Polynomial.taylor (algebraMap inp.K₀ (inp.K e₀) inp.c₀) (P_spec - P_ref_K)).coeff i +
          (Polynomial.taylor (algebraMap inp.K₀ (inp.K e₀) inp.c₀) P_ref_K).coeff i := by
        rw [map_sub, Polynomial.coeff_sub]; ring
      rw [hsplit] at hci_ne ⊢
      by_cases h1 : (Polynomial.taylor (algebraMap inp.K₀ (inp.K e₀) inp.c₀) (P_spec - P_ref_K)).coeff i = 0
      · rw [h1, zero_add] at hci_ne ⊢; exact hRef_i hci_ne
      · by_cases h2 : (Polynomial.taylor (algebraMap inp.K₀ (inp.K e₀) inp.c₀) P_ref_K).coeff i = 0
        · rw [h2, add_zero] at hci_ne ⊢; exact htaylor_diff i h1
        · exact le_trans (le_min (htaylor_diff i h1) (hRef_i h2)) (valK.hultra h1 h2 hci_ne)
    exact
      { hq_pos := Nat.card_pos
        he_K_pos := he_pos
        hP_monic := hP_monic
        hP_deg := hP_deg
        hc_int := isIntegral_of_compat hcompat inp.hc₀_int
        hQ0_ne := hQ0_ne
        hQ0_val := hQ0_val
        hQi_ge := hQi_ge }
  -- Step 2: Check `z = 0` at `(t₀, u₀)`. First show `evalBivar P_shift0_num t₀ u₀` is `0` or `≥ 1/e_K`.
  have hP0_t0_ge : evalBivar inp.P_shift0_num t₀ u₀ ≠ 0 → 1 / e_K ≤ valK.v (evalBivar inp.P_shift0_num t₀ u₀) := by
    intro hne
    -- At `(t_ref, u_ref)`, `P_shift0_num` equals `(taylor c₀ P_ref_K₀).coeff 0 * denomPoly(t_ref)^P_shift0_pow`!
    set ev_ref := evalSheetHom inp.denomPoly inp.t_ref inp.u_ref (by simpa using inp.hdenom_unit_ref.1)
    have href0_eq : evalBivar inp.P_shift0_num inp.t_ref inp.u_ref =
        (Polynomial.taylor inp.c₀ (inp.P_sheet.map ev_ref)).coeff 0 *
          (inp.denomPoly.eval inp.t_ref) ^ inp.P_shift0_pow := by
      have htmap : Polynomial.taylor inp.c₀ (inp.P_sheet.map ev_ref) =
          (Polynomial.taylor (scalarToSheet inp.denomPoly inp.c₀) inp.P_sheet).map ev_ref := by
        rw [Polynomial.taylor_apply, Polynomial.taylor_apply, Polynomial.map_comp,
            Polynomial.map_add, Polynomial.map_X, Polynomial.map_C, evalSheetHom_scalar]
        simp
      have h1 : (Polynomial.taylor inp.c₀ (inp.P_sheet.map ev_ref)).coeff 0 =
          evalBivar inp.P_shift0_num inp.t_ref inp.u_ref *
            ((inp.denomPoly.eval inp.t_ref)⁻¹) ^ inp.P_shift0_pow := by
        rw [htmap, Polynomial.coeff_map, inp.hP_shift0_eq, map_mul, map_pow,
            evalSheetHom_bivar, evalSheetHom_invDenom]
        rfl
      rw [h1, mul_assoc, inv_pow, inv_mul_cancel₀ (pow_ne_zero _ inp.hdenom_unit_ref.1), mul_one]
    have hRef_ge : evalBivar inp.P_shift0_num t₀ u_refK ≠ 0 →
        1 / e_K ≤ valK.v (evalBivar inp.P_shift0_num t₀ u_refK) := by
      intro hrefK_ne
      rw [evalBivar_algebraMap] at hrefK_ne ⊢
      have h0_ne : evalBivar inp.P_shift0_num inp.t_ref inp.u_ref ≠ 0 :=
        fun h0 => hrefK_ne (by rw [h0, map_zero])
      apply hpos_ge_inv _ hrefK_ne
      rw [hcompat _ h0_ne, href0_eq]
      have hc0_ne : (Polynomial.taylor inp.c₀ (inp.P_sheet.map ev_ref)).coeff 0 ≠ 0 :=
        left_ne_zero_of_mul (by rwa [← href0_eq])
      have hd_ne : (inp.denomPoly.eval inp.t_ref) ^ inp.P_shift0_pow ≠ 0 :=
        pow_ne_zero _ inp.hdenom_unit_ref.1
      rw [val₀.hmul hc0_ne hd_ne, val₀.v_pow inp.hdenom_unit_ref.1, inp.hdenom_unit_ref.2, mul_zero, add_zero]
      exact inp.hP_shift_red_pos 0 Nat.card_pos hc0_ne
    have hsplit : evalBivar inp.P_shift0_num t₀ u₀ =
        (evalBivar inp.P_shift0_num t₀ u₀ - evalBivar inp.P_shift0_num t₀ u_refK) +
        evalBivar inp.P_shift0_num t₀ u_refK := by ring
    rw [hsplit] at hne ⊢
    by_cases h1 : evalBivar inp.P_shift0_num t₀ u₀ - evalBivar inp.P_shift0_num t₀ u_refK = 0
    · rw [h1, zero_add] at hne ⊢; exact hRef_ge hne
    · by_cases h2 : evalBivar inp.P_shift0_num t₀ u_refK = 0
      · rw [h2, add_zero] at hne ⊢
        rw [← h2]
        exact evalBivar_sub_val_ge_of_close hcompat inp.hP_shift0_int ht₀_int ht₀_int hu₀_int hu_refK_int
          (fun h => (h rfl).elim) hu₀_close (sub_ne_zero.mp h1)
      · have h1_ge := evalBivar_sub_val_ge_of_close hcompat inp.hP_shift0_int ht₀_int ht₀_int hu₀_int hu_refK_int
          (fun h => (h rfl).elim) hu₀_close (sub_ne_zero.mp h1)
        exact le_trans (le_min h1_ge (hRef_ge h2)) (valK.hultra h1 h2 hne)
  by_cases hhit : evalBivar inp.P_shift0_num t₀ u₀ ≠ 0 ∧ valK.v (evalBivar inp.P_shift0_num t₀ u₀) = 1 / e_K
  · -- Choose `z = 0`, `u_z = u₀`!
    refine ⟨0, u₀, ?_, hu₀_int, ?_, hu₀_close, ?_, ?_⟩
    · simpa [t₀] using ht₀_int
    · intro h; exfalso; apply h; simp [t₀]
    · simpa [t₀] using hH_u0
    · simpa [t₀] using hmake_eis t₀ u₀ ht₀_int hu₀_int (fun h => (h rfl).elim) hu₀_close hH_u0 hhit
  · -- Otherwise choose `z = 1`, `t₁ = t₀ + π`, Hensel-lift `u₁` on `H(t₁, ·)`!
    set t₁ : inp.K e₀ := t₀ + inp.pi e₀
    have ht₁_int : valK.IsIntegral t₁ := valK.isIntegral_add ht₀_int hpi_int
    have ht₁_close : t₁ ≠ t₀ → 1 / e_K ≤ valK.v (t₁ - t₀) := fun _ => by
      have hsub : t₁ - t₀ = inp.pi e₀ := add_sub_cancel_left t₀ (inp.pi e₀)
      rw [hsub, hpi.2]
    have hH_t1_small : evalBivar inp.H t₁ u₀ ≠ 0 → 1 / e_K ≤ valK.v (evalBivar inp.H t₁ u₀) := by
      intro hne
      have hsub : evalBivar inp.H t₁ u₀ = evalBivar inp.H t₁ u₀ - evalBivar inp.H t₀ u₀ := by
        rw [hH_u0, sub_zero]
      rw [hsub]
      exact evalBivar_sub_val_ge_of_close hcompat inp.hH_int ht₁_int ht₀_int hu₀_int hu₀_int
        ht₁_close (fun h => (h rfl).elim) (by rwa [hH_u0])
    have hHU_t1_unit : evalBivar inp.H.derivative t₁ u₀ ≠ 0 ∧
        valK.v (evalBivar inp.H.derivative t₁ u₀) = 0 :=
      evalBivar_unit_of_close hcompat (isIntegralBivar_derivative inp.hH_int) inp.ht_ref_int inp.hu_ref_int
        inp.hH_U_unit_ref hinv_pos ht₁_int hu₀_int ht₁_close hu₀_close
    obtain ⟨u₁, hu₁_int, hH_u1, hu₁_close0⟩ :=
      etale_sheet_hensel_lift hcompat hComp inp.hH_int hinv_pos ht₁_int hu₀_int hH_t1_small hHU_t1_unit
    have hu₁_close_ref : u₁ ≠ u_refK → 1 / e_K ≤ valK.v (u₁ - u_refK) := by
      intro hne
      have hsplit : u₁ - u_refK = (u₁ - u₀) + (u₀ - u_refK) := by ring
      rw [hsplit]
      by_cases h1 : u₁ = u₀
      · rw [h1, sub_self, zero_add]; exact hu₀_close (by rwa [← h1])
      · by_cases h2 : u₀ = u_refK
        · rw [h2, sub_self, add_zero]; rw [← h2]; exact hu₁_close0 h1
        · exact le_trans (le_min (hu₁_close0 h1) (hu₀_close h2))
            (valK.hultra (sub_ne_zero.mpr h1) (sub_ne_zero.mpr h2) (by rw [← hsplit]; exact sub_ne_zero.mpr hne))
    -- Apply `bivar_taylor_first_order` to `H` and `P_shift0_num` at `(t₀, u₀)` with `δ = π`, `η = u₁ - u₀`!
    set δu : inp.K e₀ := u₁ - u₀
    have hδu_ge : δu ≠ 0 → 1 / e_K ≤ valK.v δu := fun h => hu₁_close0 (sub_ne_zero.mp h)
    have hpi_ge : inp.pi e₀ ≠ 0 → 1 / e_K ≤ valK.v (inp.pi e₀) := fun _ => le_of_eq hpi.2.symm
    have hremH := bivar_taylor_first_order hcompat inp.hH_int hinv_pos.le ht₀_int hu₀_int hpi_ge hδu_ge
    have hremP := bivar_taylor_first_order hcompat inp.hP_shift0_int hinv_pos.le ht₀_int hu₀_int hpi_ge hδu_ge
    have hHU_t0_exact := evalBivar_unit_of_close hcompat (isIntegralBivar_derivative inp.hH_int)
      inp.ht_ref_int inp.hu_ref_int inp.hH_U_unit_ref hinv_pos ht₀_int hu₀_int
      (fun h => (h rfl).elim) hu₀_close
    set HT0 := evalBivar (bivarDerivT inp.H) t₀ u₀
    set HU0 := evalBivar inp.H.derivative t₀ u₀
    set PT0 := evalBivar (bivarDerivT inp.P_shift0_num) t₀ u₀
    set PU0 := evalBivar inp.P_shift0_num.derivative t₀ u₀
    set remH := evalBivar inp.H (t₀ + inp.pi e₀) (u₀ + δu) - (evalBivar inp.H t₀ u₀ + inp.pi e₀ * HT0 + δu * HU0)
    set remP := evalBivar inp.P_shift0_num (t₀ + inp.pi e₀) (u₀ + δu) -
      (evalBivar inp.P_shift0_num t₀ u₀ + inp.pi e₀ * PT0 + δu * PU0)
    have hu0_add : u₀ + δu = u₁ := by dsimp [δu]; ring
    have hremH_eq : remH = -(inp.pi e₀ * HT0 + δu * HU0) := by
      change evalBivar inp.H (t₀ + inp.pi e₀) (u₀ + δu) -
        (evalBivar inp.H t₀ u₀ + inp.pi e₀ * HT0 + δu * HU0) = _
      have ht1_eq : t₀ + inp.pi e₀ = t₁ := rfl
      rw [ht1_eq, hu0_add, hH_u1, hH_u0]
      ring
    have hδu_expr : δu = -(HT0 / HU0) * inp.pi e₀ - remH / HU0 := by
      have h1 : inp.pi e₀ * HT0 + δu * HU0 = -remH := by rw [hremH_eq]; ring
      field_simp [hHU_t0_exact.1]
      linear_combination h1
    set d_sheet0 := PT0 - (HT0 / HU0) * PU0
    -- Show `d_sheet0` is a unit (`val = 0`) because it is close to `d_sheet_ref`!
    have hd_sheet0_unit : d_sheet0 ≠ 0 ∧ valK.v d_sheet0 = 0 := by
      -- Compare `d_sheet0 * HU0 = PT0 * HU0 - HT0 * PU0` (a pure bivariate polynomial!) with `(t_ref, u_ref)`!
      let Dpoly : (inp.K₀[X])[X] :=
        bivarDerivT inp.P_shift0_num * inp.H.derivative - bivarDerivT inp.H * inp.P_shift0_num.derivative
      have hDpoly_int : IsIntegralBivar val₀ Dpoly := by
        have h1 := isIntegralBivar_bivarDerivT inp.hP_shift0_int
        have h2 := isIntegralBivar_derivative inp.hH_int
        have h3 := isIntegralBivar_bivarDerivT inp.hH_int
        have h4 := isIntegralBivar_derivative inp.hP_shift0_int
        have hmul_int : ∀ {f g : (inp.K₀[X])[X]}, IsIntegralBivar val₀ f → IsIntegralBivar val₀ g →
            IsIntegralBivar val₀ (f * g) := by
          intro f g hf hg j i hi
          rw [Polynomial.coeff_mul, Polynomial.finsetSum_coeff] at hi ⊢
          apply val₀.isIntegral_sum _ _ (fun p _ => by
            rw [Polynomial.coeff_mul]
            exact val₀.isIntegral_sum _ _ (fun q _ =>
              val₀.isIntegral_mul (fun h => hf p.1 q.1 h) (fun h => hg p.2 q.2 h))) hi
        intro j i hi
        dsimp [Dpoly] at hi ⊢
        rw [Polynomial.coeff_sub, Polynomial.coeff_sub] at hi ⊢
        exact val₀.isIntegral_sub (fun h => hmul_int h1 h2 j i h) (fun h => hmul_int h3 h4 j i h) hi
      have hDpoly_ref : evalBivar Dpoly inp.t_ref inp.u_ref =
          (evalBivar (bivarDerivT inp.P_shift0_num) inp.t_ref inp.u_ref -
            (evalBivar (bivarDerivT inp.H) inp.t_ref inp.u_ref / evalBivar inp.H.derivative inp.t_ref inp.u_ref) *
              evalBivar inp.P_shift0_num.derivative inp.t_ref inp.u_ref) *
            evalBivar inp.H.derivative inp.t_ref inp.u_ref := by
        dsimp [Dpoly]
        rw [evalBivar_sub, evalBivar_mul, evalBivar_mul]
        field_simp [inp.hH_U_unit_ref.1]
      have hDpoly_unit_ref : evalBivar Dpoly inp.t_ref inp.u_ref ≠ 0 ∧
          val₀.v (evalBivar Dpoly inp.t_ref inp.u_ref) = 0 := by
        rw [hDpoly_ref]
        refine ⟨mul_ne_zero inp.hP_shift0_deriv_unit.1 inp.hH_U_unit_ref.1, ?_⟩
        rw [val₀.hmul inp.hP_shift0_deriv_unit.1 inp.hH_U_unit_ref.1,
            inp.hP_shift0_deriv_unit.2, inp.hH_U_unit_ref.2, add_zero]
      have hDpoly_t0 := evalBivar_unit_of_close hcompat hDpoly_int inp.ht_ref_int inp.hu_ref_int
        hDpoly_unit_ref hinv_pos ht₀_int hu₀_int (fun h => (h rfl).elim) hu₀_close
      have hDpoly_t0_eq : evalBivar Dpoly t₀ u₀ = d_sheet0 * HU0 := by
        dsimp [Dpoly, d_sheet0, PT0, HT0, HU0, PU0]
        rw [evalBivar_sub, evalBivar_mul, evalBivar_mul]
        have hHU_ne : evalBivar inp.H.derivative t₀ u₀ ≠ 0 := hHU_t0_exact.1
        field_simp [hHU_ne]
      rw [hDpoly_t0_eq] at hDpoly_t0
      have hd_ne : d_sheet0 ≠ 0 := left_ne_zero_of_mul hDpoly_t0.1
      refine ⟨hd_ne, ?_⟩
      have h2 := hDpoly_t0.2
      rw [valK.hmul hd_ne hHU_t0_exact.1, hHU_t0_exact.2, add_zero] at h2
      exact h2
    -- Assemble `P_shift0_num(t₁, u₁) = π * d_sheet0 + err_total` where `err_total` is `0` or `> 1 / e_K`!
    set err_total := evalBivar inp.P_shift0_num t₀ u₀ + remP - (remH / HU0) * PU0
    have hP1_eq : evalBivar inp.P_shift0_num t₁ u₁ = inp.pi e₀ * d_sheet0 + err_total := by
      have h1 : evalBivar inp.P_shift0_num t₁ u₁ =
          evalBivar inp.P_shift0_num t₀ u₀ + inp.pi e₀ * PT0 + δu * PU0 + remP := by
        dsimp [remP]; rw [hu0_add]; ring
      rw [h1, hδu_expr]
      dsimp [d_sheet0, err_total]
      ring
    have herr_gt : err_total ≠ 0 → 1 / e_K < valK.v err_total := by
      intro herr_ne
      have hP0_gt : evalBivar inp.P_shift0_num t₀ u₀ ≠ 0 → 1 / e_K < valK.v (evalBivar inp.P_shift0_num t₀ u₀) :=
        fun h => lt_of_le_of_ne (hP0_t0_ge h) (fun heq => hhit ⟨h, heq.symm⟩)
      have hremP_gt : remP ≠ 0 → 1 / e_K < valK.v remP := fun h => by
        have := hremP h; linarith
      have hremH_term_gt : -((remH / HU0) * PU0) ≠ 0 → 1 / e_K < valK.v (-((remH / HU0) * PU0)) := by
        intro hne
        rw [valK.hneg]
        have hne' := neg_ne_zero.mp hne
        have hdiv_ne : remH / HU0 ≠ 0 := left_ne_zero_of_mul hne'
        have hPU_ne : PU0 ≠ 0 := right_ne_zero_of_mul hne'
        have hremH_ne : remH ≠ 0 := fun h0 => hdiv_ne (by simp [h0])
        rw [valK.hmul hdiv_ne hPU_ne, valK.v_div hremH_ne hHU_t0_exact.1, hHU_t0_exact.2, sub_zero]
        have hPU_int := isIntegral_evalBivar_of_isIntegralBivar hcompat
          (isIntegralBivar_derivative inp.hP_shift0_int) ht₀_int hu₀_int hPU_ne
        have := hremH hremH_ne
        linarith
      have h12 : evalBivar inp.P_shift0_num t₀ u₀ + remP ≠ 0 →
          1 / e_K < valK.v (evalBivar inp.P_shift0_num t₀ u₀ + remP) := by
        intro hne12
        by_cases h1 : evalBivar inp.P_shift0_num t₀ u₀ = 0
        · rw [h1, zero_add] at hne12 ⊢; exact hremP_gt hne12
        · by_cases h2 : remP = 0
          · rw [h2, add_zero] at hne12 ⊢; exact hP0_gt hne12
          · exact lt_of_lt_of_le (lt_min (hP0_gt h1) (hremP_gt h2)) (valK.hultra h1 h2 hne12)
      dsimp [err_total] at herr_ne ⊢
      rw [sub_eq_add_neg] at herr_ne ⊢
      by_cases h1 : evalBivar inp.P_shift0_num t₀ u₀ + remP = 0
      · rw [h1, zero_add] at herr_ne ⊢; exact hremH_term_gt herr_ne
      · by_cases h2 : -((remH / HU0) * PU0) = 0
        · rw [h2, add_zero] at herr_ne ⊢; exact h12 h1
        · exact lt_of_lt_of_le (lt_min (h12 h1) (hremH_term_gt h2)) (valK.hultra h1 h2 herr_ne)
    have hlead_ne : inp.pi e₀ * d_sheet0 ≠ 0 := mul_ne_zero hpi.1 hd_sheet0_unit.1
    have hlead_val : valK.v (inp.pi e₀ * d_sheet0) = 1 / e_K := by
      rw [valK.hmul hpi.1 hd_sheet0_unit.1, hpi.2, hd_sheet0_unit.2, add_zero]
    have hP1_exact : evalBivar inp.P_shift0_num t₁ u₁ ≠ 0 ∧ valK.v (evalBivar inp.P_shift0_num t₁ u₁) = 1 / e_K := by
      rw [hP1_eq]
      by_cases herr0 : err_total = 0
      · rw [herr0, add_zero]; exact ⟨hlead_ne, hlead_val⟩
      · have hlt : valK.v (inp.pi e₀ * d_sheet0) < valK.v err_total := by
          rw [hlead_val]; exact herr_gt herr0
        have hres := valK.toAdditiveValuation.val_add_eq_left_of_lt hlead_ne herr0 hlt
        exact ⟨hres.1, hres.2.trans hlead_val⟩
    refine ⟨1, u₁, ?_, hu₁_int, ?_, hu₁_close_ref, ?_, ?_⟩
    · simpa [t₁, t₀] using ht₁_int
    · simpa [t₁, t₀] using ht₁_close
    · simpa [t₁, t₀] using hH_u1
    · simpa [t₁, t₀] using hmake_eis t₁ u₁ ht₁_int hu₁_int ht₁_close hu₁_close_ref hH_u1 hP1_exact

/-- Uniform sheet-ring strict lower bound `> M` specializes to `HasCoeffValGt` at EVERY lift
`(t, u) ∈ 𝒪_K²` lying on `H(t, u) = 0` where `denomPoly(t)` is a unit! -/
theorem evalSheetHom_hasCoeffValGt_of_hasSheetPolyValGt
    {val₀ : FieldAdditiveValuation K₀} {valK : FieldAdditiveValuation K}
    (hcompat : ∀ a : K₀, a ≠ 0 → valK.v (algebraMap K₀ K a) = val₀.v a)
    {denomPoly : K₀[X]} {H : (K₀[X])[X]}
    {F : (SheetLocRing K₀ denomPoly)[X]} {M : ℝ}
    (hF : HasSheetPolyValGt val₀ denomPoly H F M)
    {t u : K} (ht : valK.IsIntegral t) (hu : valK.IsIntegral u)
    (hH : evalBivar H t u = 0)
    (hden : Polynomial.eval₂ (algebraMap K₀ K) t denomPoly ≠ 0)
    (hden_val : valK.v (Polynomial.eval₂ (algebraMap K₀ K) t denomPoly) = 0) :
    ∀ i : ℕ, (F.map (evalSheetHom denomPoly t u hden)).coeff i ≠ 0 →
      M < valK.v ((F.map (evalSheetHom denomPoly t u hden)).coeff i) := by
  intro i hi
  rw [Polynomial.coeff_map] at hi ⊢
  obtain ⟨q_H, k, E, hreq, hE_gt⟩ := hF i
  have hev : evalSheetHom denomPoly t u hden (F.coeff i) =
      evalBivar E t u * ((Polynomial.eval₂ (algebraMap K₀ K) t denomPoly)⁻¹) ^ k := by
    rw [hreq, map_add, map_mul, map_mul, map_pow, evalSheetHom_bivar, evalSheetHom_bivar,
        evalSheetHom_invDenom, hH, mul_zero, zero_add]
  rw [hev] at hi ⊢
  have hE_ne : evalBivar E t u ≠ 0 := left_ne_zero_of_mul hi
  have hd_ne : ((Polynomial.eval₂ (algebraMap K₀ K) t denomPoly)⁻¹) ^ k ≠ 0 := right_ne_zero_of_mul hi
  rw [valK.hmul hE_ne hd_ne, valK.v_pow (inv_ne_zero hden) k, valK.v_inv hden, hden_val]
  simp only [neg_zero, mul_zero, add_zero]
  exact val_evalBivar_gt_of_hasBivarCoeffValGt hcompat hE_gt ht hu hE_ne

/-- Uniform sheet-ring scaled-residue minimum `b` specializes to `HasMinCoeffVal` at EVERY lift
`(t, u) ≡ (t_ref, u_ref)` lying on `H(t, u) = 0` where `denomPoly(t)` is a unit! -/
theorem evalSheetHom_hasMinCoeffVal_of_hasSheetMinVal
    {val₀ : FieldAdditiveValuation K₀} {valK : FieldAdditiveValuation K}
    (hcompat : ∀ a : K₀, a ≠ 0 → valK.v (algebraMap K₀ K a) = val₀.v a)
    {denomPoly : K₀[X]} {H : (K₀[X])[X]} {t_ref u_ref : K₀}
    (ht_ref : val₀.IsIntegral t_ref) (hu_ref : val₀.IsIntegral u_ref)
    {F : (SheetLocRing K₀ denomPoly)[X]} {b : ℝ}
    (hF : HasSheetMinVal val₀ denomPoly H t_ref u_ref F b)
    {t u : K} {r : ℝ} (hr : 0 < r) (ht : valK.IsIntegral t) (hu : valK.IsIntegral u)
    (hdt : t ≠ algebraMap K₀ K t_ref → r ≤ valK.v (t - algebraMap K₀ K t_ref))
    (hdu : u ≠ algebraMap K₀ K u_ref → r ≤ valK.v (u - algebraMap K₀ K u_ref))
    (hH : evalBivar H t u = 0)
    (hden : Polynomial.eval₂ (algebraMap K₀ K) t denomPoly ≠ 0)
    (hden_val : valK.v (Polynomial.eval₂ (algebraMap K₀ K) t denomPoly) = 0) :
    HasMinCoeffVal (K := K) (K' := K) valK (F.map (evalSheetHom denomPoly t u hden)) b := by
  rcases hF with ⟨α, hα_ne, hα_val, hall, ⟨i₀, q_H0, k₀, N₀, hreq0, hN0_int, hN0_ne, hN0_val⟩⟩
  have hαK_ne : algebraMap K₀ K α ≠ 0 :=
    fun h0 => hα_ne ((injective_iff_map_eq_zero _).mp (algebraMap K₀ K).injective _ h0)
  have hαK_val : valK.v (algebraMap K₀ K α) = b := (hcompat α hα_ne).trans hα_val
  constructor
  · intro i hi
    rw [Polynomial.coeff_map] at hi ⊢
    obtain ⟨q_H, k, N, hreq, hN_int⟩ := hall i
    have hev : evalSheetHom denomPoly t u hden (F.coeff i) =
        algebraMap K₀ K α * evalBivar N t u * ((Polynomial.eval₂ (algebraMap K₀ K) t denomPoly)⁻¹) ^ k := by
      rw [hreq, map_add, map_mul, map_mul, map_mul, map_pow, evalSheetHom_bivar, evalSheetHom_scalar,
          evalSheetHom_bivar, evalSheetHom_invDenom, hH, mul_zero, zero_add]
    change b ≤ valK.v (evalSheetHom denomPoly t u hden (F.coeff i))
    rw [hev] at hi ⊢
    have h1_ne : algebraMap K₀ K α * evalBivar N t u ≠ 0 := left_ne_zero_of_mul hi
    have hN_ne : evalBivar N t u ≠ 0 := right_ne_zero_of_mul h1_ne
    have hd_ne : ((Polynomial.eval₂ (algebraMap K₀ K) t denomPoly)⁻¹) ^ k ≠ 0 := right_ne_zero_of_mul hi
    rw [valK.hmul h1_ne hd_ne, valK.hmul hαK_ne hN_ne, hαK_val,
        valK.v_pow (inv_ne_zero hden) k, valK.v_inv hden, hden_val]
    have hNv := isIntegral_evalBivar_of_isIntegralBivar hcompat hN_int ht hu hN_ne
    linarith
  · refine ⟨i₀, ?_, ?_⟩
    · rw [Polynomial.coeff_map]
      have hev : evalSheetHom denomPoly t u hden (F.coeff i₀) =
          algebraMap K₀ K α * evalBivar N₀ t u * ((Polynomial.eval₂ (algebraMap K₀ K) t denomPoly)⁻¹) ^ k₀ := by
        rw [hreq0, map_add, map_mul, map_mul, map_mul, map_pow, evalSheetHom_bivar, evalSheetHom_scalar,
            evalSheetHom_bivar, evalSheetHom_invDenom, hH, mul_zero, zero_add]
      rw [hev]
      have hN0_unit := evalBivar_unit_of_close hcompat hN0_int ht_ref hu_ref ⟨hN0_ne, hN0_val⟩
        hr ht hu hdt hdu
      exact mul_ne_zero (mul_ne_zero hαK_ne hN0_unit.1) (pow_ne_zero _ (inv_ne_zero hden))
    · rw [Polynomial.coeff_map]
      have hev : evalSheetHom denomPoly t u hden (F.coeff i₀) =
          algebraMap K₀ K α * evalBivar N₀ t u * ((Polynomial.eval₂ (algebraMap K₀ K) t denomPoly)⁻¹) ^ k₀ := by
        rw [hreq0, map_add, map_mul, map_mul, map_mul, map_pow, evalSheetHom_bivar, evalSheetHom_scalar,
            evalSheetHom_bivar, evalSheetHom_invDenom, hH, mul_zero, zero_add]
      change valK.v (evalSheetHom denomPoly t u hden (F.coeff i₀)) = b
      rw [hev]
      have hN0_unit := evalBivar_unit_of_close hcompat hN0_int ht_ref hu_ref ⟨hN0_ne, hN0_val⟩
        hr ht hu hdt hdu
      have hd_ne : ((Polynomial.eval₂ (algebraMap K₀ K) t denomPoly)⁻¹) ^ k₀ ≠ 0 :=
        pow_ne_zero _ (inv_ne_zero hden)
      rw [valK.hmul (mul_ne_zero hαK_ne hN0_unit.1) hd_ne, valK.hmul hαK_ne hN0_unit.1,
          hαK_val, hN0_unit.2, valK.v_pow (inv_ne_zero hden) k₀, valK.v_inv hden, hden_val]
      ring

/-- **Non-Circular Single-Extension Galois Recovery:**
Given a single Eisenstein specialization `(K, valK, P, c, A)` at fixed `e_K ≥ 1` (WITHOUT ANY
upper-break or Abrashkin hypothesis!), proves `Nonempty (J ≃* (AdjoinRoot P ≃ₐ[K] AdjoinRoot P))`
directly from Hensel lifting, root separation, and Galois valuation preservation! -/
theorem single_eisenstein_galois_equiv
    {J : Type*} [Group J] [Finite J]
    {D M e_K : ℝ} (hD_nn : 0 ≤ D) (he_ge1 : 1 ≤ e_K) (hM : 3 * D + 5 < M)
    (valK : FieldAdditiveValuation K) (hComp : valK.IsComplete)
    (hLat : ∀ a : K, a ≠ 0 → ∃ k : ℤ, valK.v a = (k : ℝ) / e_K)
    {P : K[X]} {c : K} (hEis : IsEisensteinShifted valK P c (Nat.card J) e_K)
    (A : J → K[X])
    (hA_one : letI : Fact (Irreducible P) := ⟨eisenstein_irreducible (K' := K) valK hEis hLat⟩
      aeval (AdjoinRoot.root P) (A 1) = AdjoinRoot.root P)
    (hA_deg : ∀ g, (A g).natDegree < Nat.card J)
    (hA_int : ∀ g, IsIntegralPoly valK (A g))
    (hP_deriv_comp_min : ∀ g, HasMinCoeffVal valK ((P.derivative.comp (A g)) %ₘ P) D)
    (hP_comp_rem : ∀ g i, ((P.comp (A g)) %ₘ P).coeff i ≠ 0 → M < valK.v (((P.comp (A g)) %ₘ P).coeff i))
    (hA_comp_rem : ∀ g h i, (((A g).comp (A h) - A (h * g)) %ₘ P).coeff i ≠ 0 →
      M < valK.v ((((A g).comp (A h) - A (h * g)) %ₘ P).coeff i))
    (hA_diff_min : ∀ g h, g ≠ h → ∃ b : ℝ, b ≤ D ∧ HasMinCoeffVal valK (A g - A h) b) :
    letI : Fact (Irreducible P) := ⟨eisenstein_irreducible (K' := K) valK hEis hLat⟩
    Nonempty (J ≃* (AdjoinRoot P ≃ₐ[K] AdjoinRoot P)) := by
  classical
  have : Fintype J := Fintype.ofFinite J
  have hP_irred : Irreducible P := eisenstein_irreducible (K' := K) valK hEis hLat
  have : Fact (Irreducible P) := ⟨hP_irred⟩
  set K' := AdjoinRoot P
  set y' : K' := AdjoinRoot.root P
  set val' : FieldAdditiveValuation K' := eisensteinAdjoinRootValuation valK hLat hEis
  have hComp' : val'.IsComplete := eisensteinAdjoinRootValuation_isComplete valK hLat hEis hComp
  have hGal_pres : ∀ (σ : K' ≃ₐ[K] K') (x : K'), val'.v (σ x) = val'.v x :=
    fun σ x => eisensteinAdjoinRootValuation_gal_pres valK hLat hEis σ x
  have hmap_val : ∀ a : K, a ≠ 0 → val'.v (algebraMap K K' a) = valK.v a :=
    fun a ha => eisensteinAdjoinRootValuation_algebraMap valK hLat hEis a ha
  have hLat' : ∀ a : K, a ≠ 0 → ∃ k : ℤ, val'.v (algebraMap K K' a) = (k : ℝ) / e_K :=
    fun a ha => by rw [hmap_val a ha]; exact hLat a ha
  have hEis' : IsEisensteinShifted (K := K) (K' := K') val' P c (Nat.card J) e_K :=
    { hq_pos := hEis.hq_pos
      he_K_pos := hEis.he_K_pos
      hP_monic := hEis.hP_monic
      hP_deg := hEis.hP_deg
      hc_int := fun h => by
        have hc_ne : c ≠ 0 := fun h0 => h (by simp [h0])
        rw [hmap_val c hc_ne]; exact hEis.hc_int hc_ne
      hQ0_ne := hEis.hQ0_ne
      hQ0_val := by rw [hmap_val _ hEis.hQ0_ne]; exact hEis.hQ0_val
      hQi_ge := fun i h1 h2 hne => by rw [hmap_val _ hne]; exact hEis.hQi_ge i h1 h2 hne }
  have hy'_root : aeval y' P = 0 := by rw [AdjoinRoot.aeval_eq, AdjoinRoot.mk_self]
  have hy'_int : val'.IsIntegral y' := (eisenstein_root_val_eq val' hEis' hy'_root).2.2.2
  have hP_int' : IsIntegralPoly (K := K) (K' := K') val' P := isIntegralPoly_of_eisenstein val' hEis'
  have hA_int' : ∀ g, IsIntegralPoly (K := K) (K' := K') val' (A g) := fun g i hi => by
    rw [hmap_val _ hi]; exact hA_int g i hi
  have he_pos : 0 < e_K := lt_of_lt_of_le zero_lt_one he_ge1
  have hinv_le1 : 1 / e_K ≤ 1 := by rw [div_le_iff₀ he_pos]; linarith
  have hq_pos : 0 < Nat.card J := Nat.card_pos
  have hP_ne_one : P ≠ 1 := by
    intro h1; have h0 := hEis.hP_deg; rw [h1, Polynomial.natDegree_one] at h0; omega
  -- Lift each approximate root `aeval y' (A g)` to an exact root `lRoot g` of `P` in `K'`.
  have hlRoot_exists : ∀ g : J, ∃ r : K',
      val'.IsIntegral r ∧ aeval r P = 0 ∧
      (r ≠ aeval y' (A g) → M - D - 1 / e_K < val'.v (r - aeval y' (A g))) := by
    intro g
    set a₀ := aeval y' (A g)
    have ha₀_int : val'.IsIntegral a₀ := isIntegral_aeval_of_isIntegralPoly val' (hA_int' g) hy'_int
    by_cases hroot : aeval a₀ P = 0
    · exact ⟨a₀, ha₀_int, hroot, fun h => (h rfl).elim⟩
    · set R_P := (P.comp (A g)) %ₘ P
      have hRP_eval : aeval y' R_P = aeval a₀ P := by
        rw [aeval_modByMonic_of_root hy'_root, aeval_comp]
      have hRP_deg : R_P.natDegree < Nat.card J := by
        rw [← hEis.hP_deg]; exact Polynomial.natDegree_modByMonic_lt _ hEis.hP_monic hP_ne_one
      have hRP_gt : M < val'.v (aeval a₀ P) := by
        rw [← hRP_eval]
        exact eisenstein_poly_eval_val_gt val' hEis' hy'_root hRP_deg
          (fun i hi => by rw [hmap_val _ hi]; exact hP_comp_rem g i hi) (by rwa [hRP_eval])
      set R_d := (P.derivative.comp (A g)) %ₘ P
      have hRd_eval : aeval y' R_d = aeval a₀ P.derivative := by
        rw [aeval_modByMonic_of_root hy'_root, aeval_comp]
      have hRd_deg : R_d.natDegree < Nat.card J := by
        rw [← hEis.hP_deg]; exact Polynomial.natDegree_modByMonic_lt _ hEis.hP_monic hP_ne_one
      have hRd_min' : HasMinCoeffVal (K := K) (K' := K') val' R_d D :=
        ⟨fun i hi => by rw [hmap_val _ hi]; exact (hP_deriv_comp_min g).1 i hi,
         let ⟨i, hi, hv⟩ := (hP_deriv_comp_min g).2; ⟨i, hi, by rw [hmap_val _ hi]; exact hv⟩⟩
      have hRd_bnd := poly_eval_val_bounds_of_eisenstein val' hEis' hLat' hy'_root hRd_deg hRd_min'
      rw [hRd_eval] at hRd_bnd
      have hgap : 2 * val'.v (aeval a₀ P.derivative) < val'.v (aeval a₀ P) := by
        have := hRd_bnd.2.2.2.2.2.2.2; linarith
      obtain ⟨r, hr_int, hr_root, hr_close⟩ :=
        ultrametric_newton_hensel val' hComp' hP_int' ha₀_int hRd_bnd.2.2.2.2.2.1
          (le_trans hD_nn hRd_bnd.2.2.2.2.2.2.1) (fun _ => hgap)
      refine ⟨r, hr_int, hr_root, fun hne => ?_⟩
      have hc := hr_close hne
      have := hRd_bnd.2.2.2.2.2.2.2
      linarith
  choose lRoot_raw hlRoot_raw using hlRoot_exists
  let lRoot : J → K' := fun g => if g = 1 then y' else lRoot_raw g
  have hlRoot_core : ∀ g, val'.IsIntegral (lRoot g) ∧ aeval (lRoot g) P = 0 ∧
      (lRoot g ≠ aeval y' (A g) → M - D - 1 / e_K < val'.v (lRoot g - aeval y' (A g))) := by
    intro g
    by_cases hg : g = 1
    · subst hg
      simp only [lRoot, ↓reduceIte]
      exact ⟨hy'_int, hy'_root, fun h => (h hA_one.symm).elim⟩
    · simp only [lRoot, hg, ↓reduceIte]; exact hlRoot_raw g
  have hsep : ∀ g h : J, g ≠ h →
      aeval y' (A g) ≠ aeval y' (A h) ∧
      val'.v (aeval y' (A g) - aeval y' (A h)) < D + 1 / e_K := by
    intro g h hgh
    rcases hA_diff_min g h hgh with ⟨b, hbD, hmin⟩
    have hmin' : HasMinCoeffVal (K := K) (K' := K') val' (A g - A h) b :=
      ⟨fun i hi => by rw [hmap_val _ hi]; exact hmin.1 i hi,
       let ⟨i, hi, hv⟩ := hmin.2; ⟨i, hi, by rw [hmap_val _ hi]; exact hv⟩⟩
    have hdeg : (A g - A h).natDegree < Nat.card J :=
      lt_of_le_of_lt (Polynomial.natDegree_sub_le (A g) (A h)) (max_lt (hA_deg g) (hA_deg h))
    have hbnd := poly_eval_val_bounds_of_eisenstein val' hEis' hLat' hy'_root hdeg hmin'
    have hsub : aeval y' (A g - A h) = aeval y' (A g) - aeval y' (A h) := map_sub _ _ _
    rw [hsub] at hbnd
    exact ⟨sub_ne_zero.mp hbnd.2.2.2.2.2.1, lt_of_lt_of_le hbnd.2.2.2.2.2.2.2 (by linarith)⟩
  have hcomp : ∀ g h : J,
      aeval (aeval y' (A h)) (A g) ≠ aeval y' (A (h * g)) →
      M < val'.v (aeval (aeval y' (A h)) (A g) - aeval y' (A (h * g))) := by
    intro g h hne
    set R := ((A g).comp (A h) - A (h * g)) %ₘ P
    have hR_eval : aeval y' R = aeval (aeval y' (A h)) (A g) - aeval y' (A (h * g)) := by
      rw [aeval_modByMonic_of_root hy'_root, map_sub, aeval_comp]
    have hR_deg : R.natDegree < Nat.card J := by
      rw [← hEis.hP_deg]; exact Polynomial.natDegree_modByMonic_lt _ hEis.hP_monic hP_ne_one
    rw [← hR_eval]
    exact eisenstein_poly_eval_val_gt val' hEis' hy'_root hR_deg
      (fun i hi => by rw [hmap_val _ hi]; exact hA_comp_rem g h i hi) (by rw [hR_eval]; exact sub_ne_zero.mpr hne)
  have hlip : ∀ g h : J, lRoot h ≠ aeval y' (A h) →
      aeval (lRoot h) (A g) ≠ aeval (aeval y' (A h)) (A g) →
      val'.v (lRoot h - aeval y' (A h)) ≤ val'.v (aeval (lRoot h) (A g) - aeval (aeval y' (A h)) (A g)) :=
    fun g h h1 h2 => integral_poly_lipschitz val' (hA_int' g) (hlRoot_core h).1
      (isIntegral_aeval_of_isIntegralPoly val' (hA_int' h) hy'_int) h1 h2
  have hsep_lifted : Function.Injective lRoot := fun g h heq => by
    by_contra hne
    have hm := val'.toAdditiveValuation.hensel_root_separation_and_mul_table
      (D := D) (e_K := e_K) (M := M) hD_nn he_ge1 hM
      (fun g x => aeval x (A g)) (fun g => aeval y' (A g)) lRoot
      (fun g => (hlRoot_core g).2.2) hsep hcomp hlip
    exact (hm.1 g h hne).1 heq
  -- Build `toGal : J → (K' ≃ₐ[K] K')` via `PowerBasis` on `AdjoinRoot P`!
  have hy'_intK : IsIntegral K y' := ⟨P, hEis.hP_monic, hy'_root⟩
  have hmin : minpoly K y' = P := (minpoly.eq_of_irreducible_of_monic hP_irred hy'_root hEis.hP_monic).symm
  let eTop : Algebra.adjoin K ({y'} : Set K') ≃ₐ[K] K' :=
    (Subalgebra.equivOfEq _ _ eisensteinAdjoinRoot_adjoin_top).trans Subalgebra.topEquiv
  let pb : PowerBasis K K' := (Algebra.adjoin.powerBasis hy'_intK).map eTop
  have hpb_gen : pb.gen = y' := rfl
  have : FiniteDimensional K K' := Module.Finite.of_basis pb.basis
  have hroots_mem : ∀ r : K', aeval r P = 0 → ∃ k : J, lRoot k = r := by
    intro r hr
    set P' : K'[X] := P.map (algebraMap K K')
    have hP'_monic : P'.Monic := hEis.hP_monic.map _
    have hP'_deg : P'.natDegree = Nat.card J := by
      rw [Polynomial.natDegree_map_eq_of_injective (algebraMap K K').injective, hEis.hP_deg]
    have hsub : Finset.univ.image lRoot ⊆ P'.roots.toFinset := by
      intro x hx
      rcases Finset.mem_image.mp hx with ⟨k, _, rfl⟩
      rw [Multiset.mem_toFinset, Polynomial.mem_roots hP'_monic.ne_zero, Polynomial.IsRoot.def,
          Polynomial.eval_map, ← Polynomial.aeval_def]
      exact (hlRoot_core k).2.1
    have hcard_img : (Finset.univ.image lRoot).card = Nat.card J := by
      rw [Finset.card_image_of_injective _ hsep_lifted, Finset.card_univ, Nat.card_eq_fintype_card]
    have hcard_roots : P'.roots.toFinset.card ≤ (Finset.univ.image lRoot).card := by
      calc P'.roots.toFinset.card ≤ P'.roots.card := Multiset.toFinset_card_le _
        _ ≤ P'.natDegree := Polynomial.card_roots' P'
        _ = (Finset.univ.image lRoot).card := by rw [hP'_deg, hcard_img]
    have heq_set : Finset.univ.image lRoot = P'.roots.toFinset :=
      Finset.eq_of_subset_of_card_le hsub hcard_roots
    have hr_mem : r ∈ P'.roots.toFinset := by
      rw [Multiset.mem_toFinset, Polynomial.mem_roots hP'_monic.ne_zero, Polynomial.IsRoot.def,
          Polynomial.eval_map, ← Polynomial.aeval_def]
      exact hr
    rw [← heq_set, Finset.mem_image] at hr_mem
    rcases hr_mem with ⟨k, _, hk⟩
    exact ⟨k, hk⟩
  let toGal : J → (K' ≃ₐ[K] K') := fun h =>
    let φ : K' →ₐ[K] K' := pb.lift (lRoot h) (by rw [hpb_gen, hmin]; exact (hlRoot_core h).2.1)
    AlgEquiv.ofBijective φ ⟨φ.toRingHom.injective,
      LinearMap.injective_iff_surjective.mp (show Function.Injective φ.toLinearMap from φ.toRingHom.injective)⟩
  have htoGal_y' : ∀ h, toGal h y' = lRoot h := fun h =>
    pb.lift_gen (lRoot h) (by rw [hpb_gen, hmin]; exact (hlRoot_core h).2.1)
  have hfaith : ∀ τ₁ τ₂ : K' ≃ₐ[K] K', (∀ g : J, τ₁ (lRoot g) = τ₂ (lRoot g)) → τ₁ = τ₂ := by
    intro τ₁ τ₂ hEq
    have hy : τ₁.toAlgHom pb.gen = τ₂.toAlgHom pb.gen := by
      change τ₁ y' = τ₂ y'
      have h1 : lRoot 1 = y' := by simp [lRoot]
      rw [← h1]; exact hEq 1
    exact AlgEquiv.ext (fun x => AlgHom.congr_fun (pb.algHom_ext hy) x)
  have hsurj : Function.Surjective toGal := by
    intro σ
    have hroot_σ : aeval (σ y') P = 0 := by
      have h1 := Polynomial.aeval_algHom_apply σ.toAlgHom y' P
      change aeval (σ.toAlgHom y') P = 0
      rw [h1, hy'_root, map_zero]
    rcases hroots_mem (σ y') hroot_σ with ⟨h, hh⟩
    have hhom : (toGal h).toAlgHom = σ.toAlgHom := pb.algHom_ext (by
      change toGal h y' = σ y'
      rw [htoGal_y' h, hh])
    exact ⟨h, AlgEquiv.ext (fun x => AlgHom.congr_fun hhom x)⟩
  have hperm : ∀ h g : J, ∃ k : J, toGal h (lRoot g) = lRoot k := by
    intro h g
    have hroot' : aeval (toGal h (lRoot g)) P = 0 := by
      have h1 := Polynomial.aeval_algHom_apply (toGal h).toAlgHom (lRoot g) P
      change aeval ((toGal h).toAlgHom (lRoot g)) P = 0
      rw [h1, (hlRoot_core g).2.1, map_zero]
    rcases hroots_mem (toGal h (lRoot g)) hroot' with ⟨k, hk⟩
    exact ⟨k, hk.symm⟩
  have htable : ∀ h g : J, toGal h (lRoot g) = lRoot (h * g) :=
    val'.toAdditiveValuation.hensel_galois_mul_table_of_val_preserving
      (D := D) (e_K := e_K) (M := M) hD_nn he_ge1 hM
      (fun g x => aeval x (A g)) (fun g => aeval y' (A g)) lRoot
      (fun g => (hlRoot_core g).2.2) hsep hcomp hlip
      (fun h x => toGal h x) hperm
      (fun h x y => by rw [← map_sub]; exact hGal_pres (toGal h) (x - y))
      (fun h g => by
        have h1 := Polynomial.aeval_algHom_apply (toGal h).toAlgHom y' (A g)
        change (toGal h).toAlgHom (aeval y' (A g)) = _
        rw [← h1]; change aeval (toGal h y') (A g) = _; rw [htoGal_y' h])
  exact ⟨AdditiveValuation.mulEquiv_of_hensel_root_action hsep_lifted
    (fun τ x => τ x) (fun _ _ _ => rfl) hfaith toGal hsurj htable⟩

/-- **Main Promoted Lemma 3.1 from Single-Family Gauss-Norm Rational-Sheet Specialization
(`v1` lines 294--415):**
Consumes `GaussFieldRationalSpecInput n p D` (ONE fixed `K₀`, ONE Mathlib `Polynomial.gaussNorm`-1
denominator `denomPoly`, ONE étale sheet `H`, ONE sheet family `(P_sheet, A_sheet)`, ONE common
residue point `(t_ref, u_ref)` + shift `c₀`, base tower `K e₀ / K₀` with uniformizers `π e₀`, and
Galois-restricted shared upper break + Abrashkin Theorem 4.5 for `1 ≤ s < p`).
Proves:
1. `(∀ g : inp.wildGroup, g ^ p = 1) ∧ inp.wildGroup.lowerCentralSeries (n - 1) = ⊥`,
2. `D ≤ 1 + ((n : ℝ) - 1) / ((p : ℝ) - 1)`,
3. For every `e₀ > 0`, explicit two-lift `z : Fin 2` and exact sheet lift `u_z ∈ 𝒪_{K e₀}`
   (`H(t_ref + z π, u_z) = 0`) producing the shifted-Eisenstein irreducible polynomial
   `P := P_sheet.map (evalSheetHom t_z u_z)` with `wildGroup ≃* (AdjoinRoot P ≃ₐ[K e₀] AdjoinRoot P)`! -/
theorem lem_3_1_of_rational_spec
    {n p : ℕ} [Fact p.Prime] (hn : 1 ≤ n) (hp : max 2 n < p)
    (D : ℝ) (inp : GaussFieldRationalSpecInput n p D) :
    letI := inp.instFieldK₀
    (∀ g : inp.wildGroup, g ^ p = 1) ∧
    inp.wildGroup.lowerCentralSeries (n - 1) = ⊥ ∧
    D ≤ 1 + ((n : ℝ) - 1) / ((p : ℝ) - 1) ∧
    (∀ e₀ : ℕ, 0 < e₀ →
      letI := inp.instFieldK e₀
      letI := inp.instAlgK₀ e₀
      ∃ (z : Fin 2) (u_z : inp.K e₀),
        let t_z : inp.K e₀ := algebraMap inp.K₀ (inp.K e₀) inp.t_ref + (z.1 : inp.K e₀) * inp.pi e₀
        (inp.val_K e₀).IsIntegral u_z ∧
        (u_z ≠ algebraMap inp.K₀ (inp.K e₀) inp.u_ref →
          1 / (inp.specIndex e₀ : ℝ) ≤ (inp.val_K e₀).v (u_z - algebraMap inp.K₀ (inp.K e₀) inp.u_ref)) ∧
        evalBivar inp.H t_z u_z = 0 ∧
        ∃ (hden : Polynomial.eval₂ (algebraMap inp.K₀ (inp.K e₀)) t_z inp.denomPoly ≠ 0),
          (inp.val_K e₀).v (Polynomial.eval₂ (algebraMap inp.K₀ (inp.K e₀)) t_z inp.denomPoly) = 0 ∧
          let P : (inp.K e₀)[X] := inp.P_sheet.map (evalSheetHom inp.denomPoly t_z u_z hden)
          ∃ (hP_irred : Irreducible P),
            letI : Fact (Irreducible P) := ⟨hP_irred⟩
            IsEisensteinShifted (inp.val_K e₀) P (algebraMap inp.K₀ (inp.K e₀) inp.c₀)
              (Nat.card inp.wildGroup) (inp.specIndex e₀ : ℝ) ∧
            Nonempty (inp.wildGroup ≃* (AdjoinRoot P ≃ₐ[inp.K e₀] AdjoinRoot P))) := by
  let _ := inp.instFieldK₀
  have : Finite inp.wildGroup := inferInstance
  -- Step 1: Group-theoretic exponent `p` and nilpotency class `≤ n - 1` (`p_subgroup_exponent_nilpotency`).
  have hp_gt_n : n < p := lt_of_le_of_lt (le_max_right 2 n) hp
  have hp_gt_2 : 2 < p := lt_of_le_of_lt (le_max_left 2 n) hp
  have hgrp := p_subgroup_exponent_nilpotency hn hp inp.wildGroup inp.wildGroup_isPGroup
  -- Step 2: For every `e₀ > 0`, construct `(z, u_z, hden, P, hP_irred, hEis, hGalIso)` AND `D ≤ val'(P'(y'))`!
  have hspec_all : ∀ e₀ : ℕ, 0 < e₀ →
      letI := inp.instFieldK e₀
      letI := inp.instAlgK₀ e₀
      ∃ (z : Fin 2) (u_z : inp.K e₀),
        let t_z : inp.K e₀ := algebraMap inp.K₀ (inp.K e₀) inp.t_ref + (z.1 : inp.K e₀) * inp.pi e₀
        (inp.val_K e₀).IsIntegral u_z ∧
        (u_z ≠ algebraMap inp.K₀ (inp.K e₀) inp.u_ref →
          1 / (inp.specIndex e₀ : ℝ) ≤ (inp.val_K e₀).v (u_z - algebraMap inp.K₀ (inp.K e₀) inp.u_ref)) ∧
        evalBivar inp.H t_z u_z = 0 ∧
        ∃ (hden : Polynomial.eval₂ (algebraMap inp.K₀ (inp.K e₀)) t_z inp.denomPoly ≠ 0),
          (inp.val_K e₀).v (Polynomial.eval₂ (algebraMap inp.K₀ (inp.K e₀)) t_z inp.denomPoly) = 0 ∧
          let P : (inp.K e₀)[X] := inp.P_sheet.map (evalSheetHom inp.denomPoly t_z u_z hden)
          ∃ (hP_irred : Irreducible P),
            letI : Fact (Irreducible P) := ⟨hP_irred⟩
            IsEisensteinShifted (inp.val_K e₀) P (algebraMap inp.K₀ (inp.K e₀) inp.c₀)
              (Nat.card inp.wildGroup) (inp.specIndex e₀ : ℝ) ∧
            Nonempty (inp.wildGroup ≃* (AdjoinRoot P ≃ₐ[inp.K e₀] AdjoinRoot P)) ∧
            HasMinCoeffVal (inp.val_K e₀) P.derivative D := by
    intro e₀ he₀
    let _ := inp.instFieldK e₀
    let _ := inp.instAlgK₀ e₀
    set valK := inp.val_K e₀
    set e_K : ℝ := (inp.specIndex e₀ : ℝ)
    have he_ge1 : (1 : ℝ) ≤ e_K := by
      dsimp [e_K]; exact_mod_cast (le_trans he₀ (inp.hspecIndex_ge e₀ he₀))
    have he_pos : 0 < e_K := lt_of_lt_of_le zero_lt_one he_ge1
    have hinv_pos : 0 < 1 / e_K := one_div_pos.mpr he_pos
    obtain ⟨z, u_z, ht_int, hu_int, hdt, hdu, hH_eq, hden, hden_val, hEis⟩ :=
      two_lift_eisenstein_specialization inp e₀ he₀
    set t_z : inp.K e₀ := algebraMap inp.K₀ (inp.K e₀) inp.t_ref + (z.1 : inp.K e₀) * inp.pi e₀
    set ev := evalSheetHom inp.denomPoly t_z u_z hden
    set P : (inp.K e₀)[X] := inp.P_sheet.map ev
    set A : inp.wildGroup → (inp.K e₀)[X] := fun g => (inp.A_sheet g).map ev
    have hP_irred : Irreducible P := eisenstein_irreducible (K' := inp.K e₀) valK hEis (inp.hBaseLattice_K e₀ he₀)
    have : Fact (Irreducible P) := ⟨hP_irred⟩
    have hA_one : aeval (AdjoinRoot.root P) (A 1) = AdjoinRoot.root P := by
      have hrem_zero : ((inp.A_sheet 1 - X) %ₘ inp.P_sheet).map ev = 0 := by
        ext i
        rw [Polynomial.coeff_map, Polynomial.coeff_zero]
        obtain ⟨q_H, hq⟩ := inp.hA_sheet_one i
        rw [hq, map_mul, evalSheetHom_bivar, hH_eq, mul_zero]
      have hmod_map : (A 1 - X) %ₘ P = 0 := by
        have h1 : ((inp.A_sheet 1 - X) %ₘ inp.P_sheet).map ev =
            (inp.A_sheet 1 - X).map ev %ₘ inp.P_sheet.map ev :=
          Polynomial.map_modByMonic ev inp.hP_sheet_monic
        simpa [A, P, Polynomial.map_sub, Polynomial.map_X] using h1.symm.trans hrem_zero
      have hrootP : aeval (AdjoinRoot.root P) P = 0 := by rw [AdjoinRoot.aeval_eq, AdjoinRoot.mk_self]
      have hsub0 : aeval (AdjoinRoot.root P) (A 1 - X) = 0 := by
        rw [← aeval_modByMonic_of_root hrootP, hmod_map, map_zero]
      rw [map_sub, aeval_X, sub_eq_zero] at hsub0
      exact hsub0
    have hA_deg : ∀ g, (A g).natDegree < Nat.card inp.wildGroup := fun g =>
      lt_of_le_of_lt Polynomial.natDegree_map_le (inp.hA_sheet_deg g)
    have hA_int : ∀ g, IsIntegralPoly valK (A g) := fun g i hi => by
      rw [Polynomial.coeff_map] at hi ⊢
      obtain ⟨k, num, hreq, hnum_int⟩ := inp.hA_sheet_int g i
      have hev : ev ((inp.A_sheet g).coeff i) =
          evalBivar num t_z u_z * ((Polynomial.eval₂ (algebraMap inp.K₀ (inp.K e₀)) t_z inp.denomPoly)⁻¹) ^ k := by
        rw [hreq, map_mul, map_pow, evalSheetHom_bivar, evalSheetHom_invDenom]
      change 0 ≤ valK.v (ev ((inp.A_sheet g).coeff i))
      rw [hev] at hi ⊢
      have h1 : evalBivar num t_z u_z ≠ 0 := left_ne_zero_of_mul hi
      have h2 : ((Polynomial.eval₂ (algebraMap inp.K₀ (inp.K e₀)) t_z inp.denomPoly)⁻¹) ^ k ≠ 0 := right_ne_zero_of_mul hi
      rw [valK.hmul h1 h2, valK.v_pow (inv_ne_zero hden) k, valK.v_inv hden, hden_val]
      simp only [neg_zero, mul_zero, add_zero]
      exact isIntegral_evalBivar_of_isIntegralBivar (inp.hval_K_compat e₀) hnum_int ht_int hu_int h1
    have hP_deriv_min : HasMinCoeffVal valK P.derivative D := by
      have hd : P.derivative = inp.P_sheet.derivative.map ev := Polynomial.derivative_map inp.P_sheet ev
      rw [hd]
      exact evalSheetHom_hasMinCoeffVal_of_hasSheetMinVal (inp.hval_K_compat e₀)
        inp.ht_ref_int inp.hu_ref_int inp.hP_deriv_min_sheet hinv_pos ht_int hu_int hdt hdu hH_eq hden hden_val
    have hP_deriv_comp_min : ∀ g, HasMinCoeffVal valK ((P.derivative.comp (A g)) %ₘ P) D := fun g => by
      have heq : (P.derivative.comp (A g)) %ₘ P =
          ((inp.P_sheet.derivative.comp (inp.A_sheet g)) %ₘ inp.P_sheet).map ev := by
        rw [Polynomial.map_modByMonic ev inp.hP_sheet_monic, Polynomial.map_comp, Polynomial.derivative_map]
      rw [heq]
      exact evalSheetHom_hasMinCoeffVal_of_hasSheetMinVal (inp.hval_K_compat e₀)
        inp.ht_ref_int inp.hu_ref_int (inp.hP_deriv_comp_min_sheet g) hinv_pos ht_int hu_int hdt hdu hH_eq hden hden_val
    have hP_comp_rem : ∀ g i, ((P.comp (A g)) %ₘ P).coeff i ≠ 0 →
        inp.precM < valK.v (((P.comp (A g)) %ₘ P).coeff i) := fun g i hi => by
      have heq : (P.comp (A g)) %ₘ P = ((inp.P_sheet.comp (inp.A_sheet g)) %ₘ inp.P_sheet).map ev := by
        rw [Polynomial.map_modByMonic ev inp.hP_sheet_monic, Polynomial.map_comp]
      rw [heq] at hi ⊢
      exact evalSheetHom_hasCoeffValGt_of_hasSheetPolyValGt (inp.hval_K_compat e₀)
        (inp.hP_comp_rem_sheet g) ht_int hu_int hH_eq hden hden_val i hi
    have hA_comp_rem : ∀ g h i, (((A g).comp (A h) - A (h * g)) %ₘ P).coeff i ≠ 0 →
        inp.precM < valK.v ((((A g).comp (A h) - A (h * g)) %ₘ P).coeff i) := fun g h i hi => by
      have heq : ((A g).comp (A h) - A (h * g)) %ₘ P =
          (((inp.A_sheet g).comp (inp.A_sheet h) - inp.A_sheet (h * g)) %ₘ inp.P_sheet).map ev := by
        rw [Polynomial.map_modByMonic ev inp.hP_sheet_monic, Polynomial.map_sub, Polynomial.map_comp]
      rw [heq] at hi ⊢
      exact evalSheetHom_hasCoeffValGt_of_hasSheetPolyValGt (inp.hval_K_compat e₀)
        (inp.hA_comp_rem_sheet g h) ht_int hu_int hH_eq hden hden_val i hi
    have hA_diff_min : ∀ g h, g ≠ h → ∃ b : ℝ, b ≤ D ∧ HasMinCoeffVal valK (A g - A h) b := fun g h hgh => by
      obtain ⟨b, hbD, hmin_s⟩ := inp.hA_diff_min_sheet g h hgh
      refine ⟨b, hbD, ?_⟩
      have heq : A g - A h = (inp.A_sheet g - inp.A_sheet h).map ev := (Polynomial.map_sub ev).symm
      rw [heq]
      exact evalSheetHom_hasMinCoeffVal_of_hasSheetMinVal (inp.hval_K_compat e₀)
        inp.ht_ref_int inp.hu_ref_int hmin_s hinv_pos ht_int hu_int hdt hdu hH_eq hden hden_val
    have hGalIso := single_eisenstein_galois_equiv inp.hD_nonneg he_ge1 inp.hprecM
      valK (inp.hComplete_K e₀ he₀) (inp.hBaseLattice_K e₀ he₀) hEis A
      hA_one hA_deg hA_int hP_deriv_comp_min hP_comp_rem hA_comp_rem hA_diff_min
    exact ⟨z, u_z, hu_int, hdu, hH_eq, hden, hden_val, hP_irred, hEis, hGalIso, hP_deriv_min⟩
  -- Step 3: Prove `D ≤ 1 + (n - 1) / (p - 1)`!
  have hD_bound : D ≤ 1 + ((n : ℝ) - 1) / ((p : ℝ) - 1) := by
    by_cases hbot : inp.wildGroup = ⊥
    · rw [inp.hTrivial_zero hbot]
      have hn' : (0 : ℝ) ≤ (n : ℝ) - 1 := by
        have : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
        linarith
      have hp' : (0 : ℝ) < (p : ℝ) - 1 := by
        have : (2 : ℝ) < (p : ℝ) := by exact_mod_cast hp_gt_2
        linarith
      have hdiv : (0 : ℝ) ≤ ((n : ℝ) - 1) / ((p : ℝ) - 1) := div_nonneg hn' hp'.le
      linarith
    · -- Nontrivial wild group: `n ≥ 2`, `1 ≤ n - 1 < p`!
      have hn2 : 2 ≤ n := by
        by_contra hlt
        have hn1 : n = 1 := by omega
        subst hn1
        -- `lowerCentralSeries 0 = ⊤ = ⊥` contradicts `wildGroup ≠ ⊥`!
        have h0 := hgrp.2
        rw [Nat.sub_self, Subgroup.lowerCentralSeries_zero] at h0
        exact hbot h0
      have hs_ge1 : 1 ≤ n - 1 := by omega
      have hs_lt_p : n - 1 < p := by omega
      -- Show `∀ e₀ > 0, D ≤ 1 + (n - 1)/(p - 1) + 1 / e₀`!
      have hper_e0 : ∀ e₀ : ℕ, 0 < e₀ →
          D ≤ 1 + ((n : ℝ) - 1) / ((p : ℝ) - 1) + 1 / (e₀ : ℝ) := by
        intro e₀ he₀
        let _ := inp.instFieldK e₀
        let _ := inp.instAlgK₀ e₀
        obtain ⟨z, u_z, _, _, _, hden, _, hP_irred, hEis, ⟨eGal⟩, hP_deriv_min⟩ := hspec_all e₀ he₀
        have : Fact (Irreducible (inp.P_sheet.map (evalSheetHom inp.denomPoly
            (algebraMap inp.K₀ (inp.K e₀) inp.t_ref + (z.1 : inp.K e₀) * inp.pi e₀) u_z hden))) := ⟨hP_irred⟩
        set t_z : inp.K e₀ := algebraMap inp.K₀ (inp.K e₀) inp.t_ref + (z.1 : inp.K e₀) * inp.pi e₀
        set P : (inp.K e₀)[X] := inp.P_sheet.map (evalSheetHom inp.denomPoly t_z u_z hden)
        set valK := inp.val_K e₀
        set e_K : ℝ := (inp.specIndex e₀ : ℝ)
        set val' := eisensteinAdjoinRootValuation valK (inp.hBaseLattice_K e₀ he₀) hEis
        have hmap_val : ∀ a : inp.K e₀, a ≠ 0 → val'.v (algebraMap (inp.K e₀) (AdjoinRoot P) a) = valK.v a :=
          fun a ha => eisensteinAdjoinRootValuation_algebraMap valK (inp.hBaseLattice_K e₀ he₀) hEis a ha
        have hEis' : IsEisensteinShifted (K := inp.K e₀) (K' := AdjoinRoot P) val' P
            (algebraMap inp.K₀ (inp.K e₀) inp.c₀) (Nat.card inp.wildGroup) e_K :=
          { hq_pos := hEis.hq_pos
            he_K_pos := hEis.he_K_pos
            hP_monic := hEis.hP_monic
            hP_deg := hEis.hP_deg
            hc_int := fun h => by
              have hne : algebraMap inp.K₀ (inp.K e₀) inp.c₀ ≠ 0 := fun h0 => h (by simp [h0])
              rw [hmap_val _ hne]; exact hEis.hc_int hne
            hQ0_ne := hEis.hQ0_ne
            hQ0_val := by rw [hmap_val _ hEis.hQ0_ne]; exact hEis.hQ0_val
            hQi_ge := fun i h1 h2 hne => by rw [hmap_val _ hne]; exact hEis.hQi_ge i h1 h2 hne }
        have hP_deriv_min' : HasMinCoeffVal (K := inp.K e₀) (K' := AdjoinRoot P) val' P.derivative D :=
          ⟨fun i hi => by rw [hmap_val _ hi]; exact hP_deriv_min.1 i hi,
           let ⟨i, hi, hv⟩ := hP_deriv_min.2; ⟨i, hi, by rw [hmap_val _ hi]; exact hv⟩⟩
        -- Transfer exponent `p` and nilpotency class `n - 1` to `AdjoinRoot P ≃ₐ[K e₀] AdjoinRoot P`!
        have hnil_sub : (⊤ : Subgroup inp.wildGroup).lowerCentralSeries (n - 1) = ⊥ := by
          have htop : Subgroup.map inp.wildGroup.subtype (⊤ : Subgroup inp.wildGroup) = inp.wildGroup := by
            ext x; simp
          have hmap : ∀ k : ℕ,
              Subgroup.map inp.wildGroup.subtype ((⊤ : Subgroup inp.wildGroup).lowerCentralSeries k) =
                inp.wildGroup.lowerCentralSeries k := by
            intro k
            induction k with
            | zero => simp [Subgroup.lowerCentralSeries_zero, htop]
            | succ k ih =>
              rw [Subgroup.lowerCentralSeries_succ, Subgroup.lowerCentralSeries_succ,
                  Subgroup.map_commutator, ih, htop]
          have hbot_img : Subgroup.map inp.wildGroup.subtype
              ((⊤ : Subgroup inp.wildGroup).lowerCentralSeries (n - 1)) = ⊥ := by
            rw [hmap, hgrp.2]
          ext g
          simp only [Subgroup.mem_bot]
          constructor
          · intro hg
            have hmem : (g : Matrix.GeneralLinearGroup (Fin n) (ZMod p)) ∈
                (⊥ : Subgroup (Matrix.GeneralLinearGroup (Fin n) (ZMod p))) :=
              hbot_img ▸ ⟨g, hg, rfl⟩
            exact Subtype.ext (Subgroup.mem_bot.mp hmem)
          · rintro rfl; exact Subgroup.one_mem _
        have htr := AdditiveValuation.exponent_and_nilpotency_transfer eGal hgrp.1 hnil_sub
        obtain ⟨u_max, hu_int_bnd, hu_abr⟩ := inp.hUpperBreak_and_Abrashkin e₀ (n - 1) he₀ hs_ge1 hs_lt_p
          P hP_irred val' hmap_val
          (eisensteinAdjoinRootValuation_isComplete valK (inp.hBaseLattice_K e₀ he₀) hEis (inp.hComplete_K e₀ he₀))
          (fun σ x => eisensteinAdjoinRootValuation_gal_pres valK (inp.hBaseLattice_K e₀ he₀) hEis σ x)
          hEis' ⟨eGal⟩ htr.1 htr.2
        -- Lower bound `D ≤ val'.v (aeval (AdjoinRoot.root P) P.derivative)` via `poly_eval_val_bounds_of_eisenstein`!
        have hP_deriv_deg : P.derivative.natDegree < Nat.card inp.wildGroup :=
          lt_of_lt_of_le (Polynomial.natDegree_derivative_lt (by
            intro h0; have := hEis.hP_deg; rw [h0] at this; have := hEis.hq_pos; omega)) hEis.hP_deg.le
        have hLat' : ∀ a : inp.K e₀, a ≠ 0 → ∃ k : ℤ, val'.v (algebraMap (inp.K e₀) (AdjoinRoot P) a) = (k : ℝ) / e_K :=
          fun a ha => by rw [hmap_val a ha]; exact inp.hBaseLattice_K e₀ he₀ a ha
        have hrootP : aeval (AdjoinRoot.root P) P = 0 := by rw [AdjoinRoot.aeval_eq, AdjoinRoot.mk_self]
        have hD_le_v : D ≤ val'.v (aeval (AdjoinRoot.root P) P.derivative) :=
          (poly_eval_val_bounds_of_eisenstein val' hEis' hLat' hrootP hP_deriv_deg hP_deriv_min').2.2.2.2.2.2.1
        have he_pos : 0 < e_K := Nat.cast_pos.mpr (lt_of_lt_of_le he₀ (inp.hspecIndex_ge e₀ he₀))
        have he0_pos : (0 : ℝ) < (e₀ : ℝ) := Nat.cast_pos.mpr he₀
        have he0_le : (e₀ : ℝ) ≤ e_K := by dsimp [e_K]; exact_mod_cast (inp.hspecIndex_ge e₀ he₀)
        have hinv_le : 1 / e_K ≤ 1 / (e₀ : ℝ) := one_div_le_one_div_of_le he0_pos he0_le
        have hcast_n1 : ((n - 1 : ℕ) : ℝ) = (n : ℝ) - 1 := by rw [Nat.cast_sub hn, Nat.cast_one]
        rw [hcast_n1] at hu_abr
        have hstep1 : (1 + u_max) / e_K ≤ 1 + ((n : ℝ) - 1) / ((p : ℝ) - 1) + 1 / e_K := by
          rw [add_div]
          have h2 : u_max / e_K ≤ 1 + ((n : ℝ) - 1) / ((p : ℝ) - 1) := by
            rw [div_le_iff₀ he_pos]; linarith
          linarith
        linarith
      -- Let `e₀ → ∞`!
      by_contra hgt
      push Not at hgt
      set gap := D - (1 + ((n : ℝ) - 1) / ((p : ℝ) - 1))
      have hgap_pos : 0 < gap := sub_pos.mpr hgt
      obtain ⟨N, hN⟩ := exists_nat_gt (1 / gap)
      have hN_pos : 0 < N + 1 := Nat.succ_pos N
      have hle := hper_e0 (N + 1) hN_pos
      have hN1_gt : 1 / gap < ((N + 1 : ℕ) : ℝ) := by
        have : (N : ℝ) < ((N + 1 : ℕ) : ℝ) := by push_cast; linarith
        linarith
      have hinv_lt : 1 / ((N + 1 : ℕ) : ℝ) < gap := by
        have hN1_pos : (0 : ℝ) < ((N + 1 : ℕ) : ℝ) := Nat.cast_pos.mpr hN_pos
        rw [div_lt_iff₀ hN1_pos]
        have := (div_lt_iff₀ hgap_pos).mp hN1_gt
        linarith
      dsimp [gap] at hinv_lt
      linarith
  exact ⟨hgrp.1, hgrp.2, hD_bound, fun e₀ he₀ => by
    let _ := inp.instFieldK e₀
    let _ := inp.instAlgK₀ e₀
    obtain ⟨z, u_z, hu_int, hdu, hH, hden, hden_val, hP_irred, hEis, hGal, _⟩ := hspec_all e₀ he₀
    exact ⟨z, u_z, hu_int, hdu, hH, hden, hden_val, hP_irred, hEis, hGal⟩⟩

end SheetSpecializationPartD

/-! ### Part E: Genuine Nontrivial Wild (`wildGroup = U_2(𝔽_3) ≠ ⊥`, `D = 1`) Witnesses for
`GaussFieldRationalSpecInput 2 3 1` (Trivial Sheet AND Nontrivial Quadratic Sheet `U^2 = 1 + T`
with Nontrivial Gauss-Norm-`1` Denominator `1 + T`) -/

section RationalSpecWitnessesPartE

/-- `ℚ_[3]`-algebra embedding `Padic3RamField 0 ↪ Padic3RamField e₀` sending `ω ↦ π^{e₀ + 1}`
(since `(π^{e₀ + 1})^2 = π^{2(e₀ + 1)} = -3`). -/
noncomputable def padic3RamBaseEmbed [Fact (Nat.Prime 3)] (e₀ : ℕ) :
    Padic3RamField 0 →ₐ[ℚ_[3]] Padic3RamField e₀ :=
  AdjoinRoot.liftAlgHom (padic3RamPoly 0) (Algebra.ofId ℚ_[3] (Padic3RamField e₀))
    ((padic3RamPB e₀).gen ^ (e₀ + 1)) (by
      change Polynomial.eval₂ (algebraMap ℚ_[3] (Padic3RamField e₀))
        ((padic3RamPB e₀).gen ^ (e₀ + 1)) (X ^ (2 * (0 + 1)) + C (3 : ℚ_[3])) = 0
      rw [Polynomial.eval₂_add, Polynomial.eval₂_X_pow, Polynomial.eval₂_C, map_ofNat, ← pow_mul]
      have hexp : (e₀ + 1) * (2 * (0 + 1)) = 2 * (e₀ + 1) := by omega
      rw [hexp, padic3RamGen_pow e₀]
      simp)

lemma padic3RamBaseEmbed_gen [Fact (Nat.Prime 3)] (e₀ : ℕ) :
    padic3RamBaseEmbed e₀ (padic3RamPB 0).gen = (padic3RamPB e₀).gen ^ (e₀ + 1) := by
  change AdjoinRoot.liftAlgHom (padic3RamPoly 0) _ _ _ (AdjoinRoot.root (padic3RamPoly 0)) = _
  exact AdjoinRoot.liftAlgHom_root _ _ _ _

lemma padic3RamBaseEmbed_repr [Fact (Nat.Prime 3)] (e₀ : ℕ) (a : Padic3RamField 0)
    (k : Fin (padic3RamPB e₀).dim) :
    (padic3RamPB e₀).basis.repr (padic3RamBaseEmbed e₀ a) k =
      if _ : k.val % (e₀ + 1) = 0 then
        (padic3RamPB 0).basis.repr a ⟨k.val / (e₀ + 1), by
          have := k.isLt; have h0 := padic3RamPB_dim 0; have he := padic3RamPB_dim e₀
          have hq : k.val / (e₀ + 1) < 2 := Nat.div_lt_of_lt_mul (by omega)
          omega⟩
      else 0 := by
  let pb0 := padic3RamPB 0
  let pbe := padic3RamPB e₀
  have hd0 : pb0.dim = 2 := by simpa using padic3RamPB_dim 0
  have hde : pbe.dim = 2 * (e₀ + 1) := padic3RamPB_dim e₀
  have ha_sum : a = Finset.univ.sum (fun i : Fin pb0.dim => pb0.basis.repr a i • pb0.basis i) :=
    (pb0.basis.sum_repr a).symm
  have hembed : padic3RamBaseEmbed e₀ a =
      Finset.univ.sum (fun i : Fin pb0.dim =>
        pb0.basis.repr a i • pbe.basis ⟨(e₀ + 1) * i.val, by
          have h0 : (padic3RamPB 0).dim = 2 := by simpa using padic3RamPB_dim 0
          have he : (padic3RamPB e₀).dim = 2 * (e₀ + 1) := padic3RamPB_dim e₀
          have hi : i.val < 2 := lt_of_lt_of_eq i.isLt h0
          change (e₀ + 1) * i.val < (padic3RamPB e₀).dim
          rw [he]; nlinarith⟩) := by
    conv_lhs => rw [ha_sum]
    rw [map_sum]
    refine Finset.sum_congr rfl (fun i _ => ?_)
    rw [map_smul, pb0.basis_eq_pow, map_pow, padic3RamBaseEmbed_gen e₀, ← pow_mul, pbe.basis_eq_pow]
  rw [hembed, map_sum, Finsupp.finsetSum_apply]
  split_ifs with hmod
  · let i₀ : Fin pb0.dim := ⟨k.val / (e₀ + 1), by
      have h0 : (padic3RamPB 0).dim = 2 := by simpa using padic3RamPB_dim 0
      have he : (padic3RamPB e₀).dim = 2 * (e₀ + 1) := padic3RamPB_dim e₀
      have hlt : k.val < 2 * (e₀ + 1) := lt_of_lt_of_eq k.isLt he
      have hq : k.val / (e₀ + 1) < 2 := Nat.div_lt_of_lt_mul (by linarith)
      change k.val / (e₀ + 1) < (padic3RamPB 0).dim
      omega⟩
    rw [Finset.sum_eq_single i₀]
    · rw [map_smul, Finsupp.smul_apply, smul_eq_mul, pbe.basis.repr_self]
      have heq : (⟨(e₀ + 1) * i₀.val, by
          have h0 : (padic3RamPB 0).dim = 2 := by simpa using padic3RamPB_dim 0
          have he : (padic3RamPB e₀).dim = 2 * (e₀ + 1) := padic3RamPB_dim e₀
          have hi : i₀.val < 2 := lt_of_lt_of_eq i₀.isLt h0
          change (e₀ + 1) * i₀.val < (padic3RamPB e₀).dim
          rw [he]; nlinarith⟩ : Fin pbe.dim) = k := by
        apply Fin.ext; dsimp [i₀]
        have hdm := Nat.div_add_mod k.val (e₀ + 1)
        omega
      rw [heq, Finsupp.single_eq_same, mul_one]
    · intro i _ hi_ne
      rw [map_smul, Finsupp.smul_apply, smul_eq_mul, pbe.basis.repr_self]
      have hne : (⟨(e₀ + 1) * i.val, by
          have h0 : (padic3RamPB 0).dim = 2 := by simpa using padic3RamPB_dim 0
          have he : (padic3RamPB e₀).dim = 2 * (e₀ + 1) := padic3RamPB_dim e₀
          have hi : i.val < 2 := lt_of_lt_of_eq i.isLt h0
          change (e₀ + 1) * i.val < (padic3RamPB e₀).dim
          rw [he]; nlinarith⟩ : Fin pbe.dim) ≠ k := by
        intro heq; apply hi_ne; apply Fin.ext
        have hval := congrArg Fin.val heq; dsimp at hval; dsimp [i₀]
        rw [← hval, Nat.mul_div_cancel_left _ (Nat.succ_pos e₀)]
      rw [Finsupp.single_eq_of_ne hne.symm, mul_zero]
    · intro hnot; exact absurd (Finset.mem_univ i₀) hnot
  · refine Finset.sum_eq_zero (fun i _ => ?_)
    rw [map_smul, Finsupp.smul_apply, smul_eq_mul, pbe.basis.repr_self]
    have hne : (⟨(e₀ + 1) * i.val, by
        have h0 : (padic3RamPB 0).dim = 2 := by simpa using padic3RamPB_dim 0
        have he : (padic3RamPB e₀).dim = 2 * (e₀ + 1) := padic3RamPB_dim e₀
        have hi : i.val < 2 := lt_of_lt_of_eq i.isLt h0
        change (e₀ + 1) * i.val < (padic3RamPB e₀).dim
        rw [he]; nlinarith⟩ : Fin pbe.dim) ≠ k := by
      intro heq
      have hval := congrArg Fin.val heq; dsimp at hval
      apply hmod
      rw [← hval, Nat.mul_mod_right]
    rw [Finsupp.single_eq_of_ne hne.symm, mul_zero]

lemma padic3RamBaseEmbed_val [Fact (Nat.Prime 3)] (e₀ : ℕ) {a : Padic3RamField 0} (ha : a ≠ 0) :
    (padic3RamFieldValuation e₀).v (padic3RamBaseEmbed e₀ a) =
      (padic3RamFieldValuation 0).v a := by
  have hea : padic3RamBaseEmbed e₀ a ≠ 0 := by
    intro h0; exact ha ((padic3RamBaseEmbed e₀).injective (h0.trans (map_zero _).symm))
  rw [padic3RamFieldValuation_apply_ne e₀ hea, padic3RamFieldValuation_apply_ne 0 ha]
  let pb0 := padic3RamPB 0
  let pbe := padic3RamPB e₀
  have hd0 : pb0.dim = 2 := by simpa using padic3RamPB_dim 0
  have hde : pbe.dim = 2 * (e₀ + 1) := padic3RamPB_dim e₀
  have hZ : padic3RamZVal e₀ (padic3RamBaseEmbed e₀ a) hea =
      ((e₀ + 1 : ℕ) : ℤ) * padic3RamZVal 0 a ha := by
    apply le_antisymm
    · obtain ⟨i₀, hi₀_ne, hi₀_eq⟩ := padic3RamZVal_exists_min 0 ha
      let k₀ : Fin pbe.dim := ⟨(e₀ + 1) * i₀.val, by
        have h0 : (padic3RamPB 0).dim = 2 := by simpa using padic3RamPB_dim 0
        have he : (padic3RamPB e₀).dim = 2 * (e₀ + 1) := padic3RamPB_dim e₀
        have hi : i₀.val < 2 := lt_of_lt_of_eq i₀.isLt h0
        change (e₀ + 1) * i₀.val < (padic3RamPB e₀).dim
        rw [he]; nlinarith⟩
      have hk₀_ne : pbe.basis.repr (padic3RamBaseEmbed e₀ a) k₀ ≠ 0 := by
        rw [padic3RamBaseEmbed_repr e₀ a k₀]
        have hm : k₀.val % (e₀ + 1) = 0 := by dsimp [k₀]; exact Nat.mul_mod_right _ _
        simp only [hm, ↓reduceDIte]
        have hdiv : (⟨k₀.val / (e₀ + 1), by
            have h0 : (padic3RamPB 0).dim = 2 := by simpa using padic3RamPB_dim 0
            have he : (padic3RamPB e₀).dim = 2 * (e₀ + 1) := padic3RamPB_dim e₀
            have hlt : k₀.val < 2 * (e₀ + 1) := lt_of_lt_of_eq k₀.isLt he
            have hq : k₀.val / (e₀ + 1) < 2 := Nat.div_lt_of_lt_mul (by linarith)
            change k₀.val / (e₀ + 1) < (padic3RamPB 0).dim
            omega⟩ : Fin pb0.dim) = i₀ := by
          apply Fin.ext; dsimp [k₀]; exact Nat.mul_div_cancel_left _ (Nat.succ_pos e₀)
        rwa [hdiv]
      have hle := padic3RamZVal_le e₀ hea k₀ hk₀_ne
      have htv : padic3RamTermVal e₀ (padic3RamBaseEmbed e₀ a) k₀ =
          ((e₀ + 1 : ℕ) : ℤ) * padic3RamTermVal 0 a i₀ := by
        dsimp [padic3RamTermVal]
        rw [padic3RamBaseEmbed_repr e₀ a k₀]
        have hm : k₀.val % (e₀ + 1) = 0 := by dsimp [k₀]; exact Nat.mul_mod_right _ _
        simp only [hm, ↓reduceDIte]
        have hdiv : (⟨k₀.val / (e₀ + 1), by
            have h0 : (padic3RamPB 0).dim = 2 := by simpa using padic3RamPB_dim 0
            have he : (padic3RamPB e₀).dim = 2 * (e₀ + 1) := padic3RamPB_dim e₀
            have hlt : k₀.val < 2 * (e₀ + 1) := lt_of_lt_of_eq k₀.isLt he
            have hq : k₀.val / (e₀ + 1) < 2 := Nat.div_lt_of_lt_mul (by linarith)
            change k₀.val / (e₀ + 1) < (padic3RamPB 0).dim
            omega⟩ : Fin pb0.dim) = i₀ := by
          apply Fin.ext; dsimp [k₀]; exact Nat.mul_div_cancel_left _ (Nat.succ_pos e₀)
        rw [hdiv]
        have hd_eq : (pbe.dim : ℤ) = ((e₀ + 1 : ℕ) : ℤ) * (pb0.dim : ℤ) := by
          change ((padic3RamPB e₀).dim : ℤ) = ((e₀ + 1 : ℕ) : ℤ) * ((padic3RamPB 0).dim : ℤ)
          rw [padic3RamPB_dim e₀, padic3RamPB_dim 0]; push_cast; ring
        have hk_eq : (k₀.val : ℤ) = ((e₀ + 1 : ℕ) : ℤ) * (i₀.val : ℤ) :=
          Int.natCast_mul (e₀ + 1) i₀.val
        change (pbe.dim : ℤ) * _ + (k₀.val : ℤ) = ((e₀ + 1 : ℕ) : ℤ) * ((pb0.dim : ℤ) * _ + (i₀.val : ℤ))
        rw [hd_eq, hk_eq]; ring
      rw [← hi₀_eq, ← htv]; exact hle
    · obtain ⟨k₀, hk₀_ne, hk₀_eq⟩ := padic3RamZVal_exists_min e₀ hea
      have hmod : k₀.val % (e₀ + 1) = 0 := by
        by_contra hne
        have h0 := padic3RamBaseEmbed_repr e₀ a k₀
        simp only [hne, ↓reduceDIte] at h0
        exact hk₀_ne h0
      let i₀ : Fin pb0.dim := ⟨k₀.val / (e₀ + 1), by
        have h0 : (padic3RamPB 0).dim = 2 := by simpa using padic3RamPB_dim 0
        have he : (padic3RamPB e₀).dim = 2 * (e₀ + 1) := padic3RamPB_dim e₀
        have hlt : k₀.val < 2 * (e₀ + 1) := lt_of_lt_of_eq k₀.isLt he
        have hq : k₀.val / (e₀ + 1) < 2 := Nat.div_lt_of_lt_mul (by linarith)
        change k₀.val / (e₀ + 1) < (padic3RamPB 0).dim
        omega⟩
      have hi₀_ne : pb0.basis.repr a i₀ ≠ 0 := by
        have hr := padic3RamBaseEmbed_repr e₀ a k₀
        simp only [hmod, ↓reduceDIte] at hr
        rwa [← hr]
      have hle := padic3RamZVal_le 0 ha i₀ hi₀_ne
      have htv : padic3RamTermVal e₀ (padic3RamBaseEmbed e₀ a) k₀ =
          ((e₀ + 1 : ℕ) : ℤ) * padic3RamTermVal 0 a i₀ := by
        dsimp [padic3RamTermVal]
        rw [padic3RamBaseEmbed_repr e₀ a k₀]
        simp only [hmod, ↓reduceDIte]
        have hd_eq : (pbe.dim : ℤ) = ((e₀ + 1 : ℕ) : ℤ) * (pb0.dim : ℤ) := by
          change ((padic3RamPB e₀).dim : ℤ) = ((e₀ + 1 : ℕ) : ℤ) * ((padic3RamPB 0).dim : ℤ)
          rw [padic3RamPB_dim e₀, padic3RamPB_dim 0]; push_cast; ring
        have hk_eq : (k₀.val : ℤ) = ((e₀ + 1 : ℕ) : ℤ) * (i₀.val : ℤ) := by
          dsimp [i₀]
          have hdm := Nat.div_add_mod k₀.val (e₀ + 1)
          have : k₀.val = (e₀ + 1) * (k₀.val / (e₀ + 1)) := by omega
          exact_mod_cast this
        change (pbe.dim : ℤ) * _ + (k₀.val : ℤ) = ((e₀ + 1 : ℕ) : ℤ) * ((pb0.dim : ℤ) * _ + (i₀.val : ℤ))
        rw [hd_eq, hk_eq]; ring
      rw [← hk₀_eq, htv]
      exact mul_le_mul_of_nonneg_left hle (by positivity)
  rw [hZ, Int.cast_mul, Int.cast_natCast]
  have he1_ne : ((e₀ + 1 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero e₀)
  have h2_ne : (2 : ℝ) ≠ 0 := by norm_num
  push_cast
  field_simp [he1_ne, h2_ne]

/-- Universal cubic upper-break + Abrashkin bound (with NO mention of `D`!) on `Padic3RamField e₀`:
for ANY monic shifted-Eisenstein cubic `P : (Padic3RamField e₀)[X]`, `P'.coeff 2 = 3` has valuation
`1`, so `min coeff val b ≤ 1` and `v(P'(y')) < 1 + 1/e_K ≤ 1/e_K + 1 + s/2` for all `1 ≤ s < 3`! -/
lemma padic3Ram_cubic_hUpperBreak_and_Abrashkin [Fact (Nat.Prime 3)]
    (e₀ s : ℕ) (_he₀ : 0 < e₀) (hs1 : 1 ≤ s) (_hsp : s < 3)
    (P : (Padic3RamField e₀)[X]) (hP_irred : Irreducible P)
    (c : Padic3RamField e₀)
    (val' : letI : Fact (Irreducible P) := ⟨hP_irred⟩; FieldAdditiveValuation (AdjoinRoot P))
    (hmap_val : letI : Fact (Irreducible P) := ⟨hP_irred⟩
      ∀ a : Padic3RamField e₀, a ≠ 0 →
        val'.v (algebraMap (Padic3RamField e₀) (AdjoinRoot P) a) = (padic3RamFieldValuation e₀).v a)
    (hEis : letI : Fact (Irreducible P) := ⟨hP_irred⟩
      IsEisensteinShifted val' P c (Nat.card u2F3WildSubgroup) ((2 * (e₀ + 1) : ℕ) : ℝ)) :
    letI : Fact (Irreducible P) := ⟨hP_irred⟩
    ∃ u_max : ℝ,
      val'.v (aeval (AdjoinRoot.root P) P.derivative) ≤ (1 + u_max) / ((2 * (e₀ + 1) : ℕ) : ℝ) ∧
      u_max ≤ ((2 * (e₀ + 1) : ℕ) : ℝ) * (1 + (s : ℝ) / ((3 : ℝ) - 1)) := by
  have : Fact (Irreducible P) := ⟨hP_irred⟩
  set e_K : ℝ := ((2 * (e₀ + 1) : ℕ) : ℝ)
  have he_pos : 0 < e_K := Nat.cast_pos.mpr (by omega)
  have hP_deg3 : P.natDegree = 3 := hEis.hP_deg.trans u2F3WildSubgroup_card
  have hPd2 : P.derivative.coeff 2 = 3 := by
    rw [Polynomial.coeff_derivative, show (2 : ℕ) + 1 = P.natDegree by omega, hEis.hP_monic.coeff_natDegree]
    norm_num
  have h3_ne : (3 : Padic3RamField e₀) ≠ 0 := padic3Ram_three_ne e₀
  have hPd_ne : P.derivative ≠ 0 := fun h0 => h3_ne (by rw [← hPd2, h0, Polynomial.coeff_zero])
  -- Extract the exact minimum coefficient valuation `b` of `P.derivative`, with `b ≤ 1`!
  classical
  let S := (Finset.range (P.derivative.natDegree + 1)).filter (fun i => P.derivative.coeff i ≠ 0)
  have h2_mem : 2 ∈ S := Finset.mem_filter.mpr
    ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le (Polynomial.le_natDegree_of_ne_zero (by rw [hPd2]; exact h3_ne))),
     by rw [hPd2]; exact h3_ne⟩
  obtain ⟨i₀, hi₀_mem, hi₀_min⟩ := S.exists_min_image
    (fun i => val'.v (algebraMap (Padic3RamField e₀) (AdjoinRoot P) (P.derivative.coeff i))) ⟨2, h2_mem⟩
  set b := val'.v (algebraMap (Padic3RamField e₀) (AdjoinRoot P) (P.derivative.coeff i₀))
  have hb_le1 : b ≤ 1 := by
    have hle := hi₀_min 2 h2_mem
    rw [hPd2, hmap_val 3 h3_ne, padic3RamFieldValuation_three e₀] at hle
    exact hle
  have hmin : HasMinCoeffVal val' P.derivative b :=
    ⟨fun i hi => hi₀_min i (Finset.mem_filter.mpr
        ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le (Polynomial.le_natDegree_of_ne_zero hi)), hi⟩),
     i₀, (Finset.mem_filter.mp hi₀_mem).2, rfl⟩
  have hLat' : ∀ a : Padic3RamField e₀, a ≠ 0 →
      ∃ k : ℤ, val'.v (algebraMap (Padic3RamField e₀) (AdjoinRoot P) a) = (k : ℝ) / e_K := by
    intro a ha
    refine ⟨padic3RamZVal e₀ a ha, ?_⟩
    rw [hmap_val a ha, padic3RamFieldValuation_apply_ne e₀ ha]
  have hrootP : aeval (AdjoinRoot.root P) P = 0 := by rw [AdjoinRoot.aeval_eq, AdjoinRoot.mk_self]
  have hdeg_lt : P.derivative.natDegree < Nat.card u2F3WildSubgroup := by
    rw [u2F3WildSubgroup_card]
    exact lt_of_lt_of_le (Polynomial.natDegree_derivative_lt (by omega)) (by omega)
  have hv_lt : val'.v (aeval (AdjoinRoot.root P) P.derivative) < b + 1 / e_K :=
    (poly_eval_val_bounds_of_eisenstein val' hEis hLat' hrootP hdeg_lt hmin).2.2.2.2.2.2.2
  refine ⟨e_K * (1 + (s : ℝ) / ((3 : ℝ) - 1)), ?_, le_rfl⟩
  have hsR : (1 : ℝ) ≤ (s : ℝ) := by exact_mod_cast hs1
  have hrhs : (1 + e_K * (1 + (s : ℝ) / ((3 : ℝ) - 1))) / e_K =
      1 / e_K + 1 + (s : ℝ) / 2 := by
    field_simp [he_pos.ne']; ring
  rw [hrhs]
  linarith

/-- Helper: `padic3RamFieldValuation 0` of `2` is `0` (`2 = -1 + 3` with `v(-1) = 0 < 1 = v(3)`). -/
lemma padic3RamFieldValuation_two_zero [Fact (Nat.Prime 3)] :
    (padic3RamFieldValuation 0).v (2 : Padic3RamField 0) = 0 := by
  have h2eq : (2 : Padic3RamField 0) = (-1 : Padic3RamField 0) + (3 : Padic3RamField 0) := by ring
  have hm1_ne : (-1 : Padic3RamField 0) ≠ 0 := neg_ne_zero.mpr one_ne_zero
  have hm1_val : (padic3RamFieldValuation 0).v (-1 : Padic3RamField 0) = 0 := by
    rw [(padic3RamFieldValuation 0).hneg, (padic3RamFieldValuation 0).hone]
  have hlt : (padic3RamFieldValuation 0).v (-1 : Padic3RamField 0) <
      (padic3RamFieldValuation 0).v (3 : Padic3RamField 0) := by
    rw [hm1_val, padic3RamFieldValuation_three 0]; norm_num
  rw [h2eq]
  exact ((padic3RamFieldValuation 0).toAdditiveValuation.val_add_eq_left_of_lt
    hm1_ne (padic3Ram_three_ne 0) hlt).2.trans hm1_val

lemma nontrivial_localization_away_of_eval_ne {K₀ : Type*} [Field K₀]
    (denom : K₀[X]) (t₀ : K₀) (ht₀ : denom.eval t₀ ≠ 0) :
    Nontrivial (Localization.Away denom) :=
  ⟨⟨(0 : Localization.Away denom), (1 : Localization.Away denom), fun h01 => zero_ne_one (α := K₀) (by
    have h := congrArg (evalSheetHom denom t₀ (0 : K₀) (by simpa using ht₀)) (congrArg Polynomial.C h01)
    simp at h)⟩⟩

lemma isIntegralBivar_one {K₀ : Type*} [Field K₀] (val₀ : FieldAdditiveValuation K₀) :
    IsIntegralBivar val₀ (1 : (K₀[X])[X]) := fun j m hm => by
  rw [Polynomial.coeff_one] at hm ⊢
  split_ifs at hm ⊢ with hj0
  · rw [Polynomial.coeff_one] at hm ⊢
    split_ifs at hm ⊢ with hm0
    · rw [val₀.hone]
    · exact (hm rfl).elim
  · exact (hm rfl).elim

lemma bivarDerivT_coeff_eq {K₀ : Type*} [Field K₀] (f : (K₀[X])[X]) (j : ℕ) :
    (bivarDerivT f).coeff j = (f.coeff j).derivative := by
  rw [bivarDerivT, Polynomial.sum_def, Polynomial.finsetSum_coeff]
  by_cases hj : j ∈ f.support
  · rw [Finset.sum_eq_single j]
    · simp
    · intro k _ hkj; simp [Polynomial.coeff_monomial, hkj]
    · intro hnm; exact (hnm hj).elim
  · have hf0 : f.coeff j = 0 := Polynomial.notMem_support_iff.mp hj
    rw [hf0, Polynomial.derivative_zero]
    refine Finset.sum_eq_zero (fun k hk => ?_)
    have hkj : k ≠ j := fun h => hj (h ▸ hk)
    simp [Polynomial.coeff_monomial, hkj]

lemma bivarDerivT_C {K₀ : Type*} [Field K₀] (p : K₀[X]) :
    bivarDerivT (Polynomial.C p) = Polynomial.C p.derivative := by
  ext j i
  rw [bivarDerivT_coeff_eq, Polynomial.coeff_C, Polynomial.coeff_C]
  split_ifs <;> simp

lemma bivarDerivT_X_pow {K₀ : Type*} [Field K₀] (k : ℕ) :
    bivarDerivT (X ^ k : (K₀[X])[X]) = 0 := by
  ext j i
  rw [bivarDerivT_coeff_eq, Polynomial.coeff_X_pow, Polynomial.coeff_zero]
  split_ifs <;> simp

lemma bivarDerivT_sub {K₀ : Type*} [Field K₀] (f g : (K₀[X])[X]) :
    bivarDerivT (f - g) = bivarDerivT f - bivarDerivT g := by
  ext j i
  rw [bivarDerivT_coeff_eq, Polynomial.coeff_sub, Polynomial.coeff_sub,
      bivarDerivT_coeff_eq, bivarDerivT_coeff_eq, Polynomial.derivative_sub]

lemma bivarDerivT_neg {K₀ : Type*} [Field K₀] (f : (K₀[X])[X]) :
    bivarDerivT (-f) = -bivarDerivT f := by
  ext j i
  rw [bivarDerivT_coeff_eq, Polynomial.coeff_neg, Polynomial.coeff_neg,
      bivarDerivT_coeff_eq, Polynomial.derivative_neg]

lemma u2F3_one_entry_01 : ((1 : u2F3WildSubgroup).1.val 0 1).val = 0 := by
  have h1 : (1 : u2F3WildSubgroup).1.val 0 1 = 0 := by
    change (1 : Matrix (Fin 2) (Fin 2) (ZMod 3)) 0 1 = 0
    exact Matrix.one_apply_ne (by decide)
  rw [h1]; rfl

/-- **Witness 1 (Upgraded Clause-1 Nontrivial Wild Witness, `wildGroup = U_2(𝔽_3) ≠ ⊥`, `D = 1`):**
Inhabits `GaussFieldRationalSpecInput 2 3 1` over ONE fixed base field `K₀ = Padic3RamField 0`
(`ℚ_[3][ω]/(ω^2 + 3)`), with `denomPoly = 1`, `H(T, U) = U - T`, `P_sheet = Y^3 - T`,
`A_sheet g = ζ_0^{g_{0,1}} Y`, and base tower `K e₀ = Padic3RamField e₀` (`ω ↦ π^{e₀+1}`)! -/
noncomputable def witness_gauss_rational_wild_u2_f3 [Fact (Nat.Prime 3)] :
    GaussFieldRationalSpecInput 2 3 1 :=
  letI := (inferInstance : Field (Padic3RamField 0))
  let val₀ := padic3RamFieldValuation 0
  let denom : (Padic3RamField 0)[X] := 1
  letI : Nontrivial (Localization.Away denom) :=
    nontrivial_localization_away_of_eval_ne denom 0 (by simp [denom])
  let H : ((Padic3RamField 0)[X])[X] := X - C X
  let P_s : (SheetLocRing (Padic3RamField 0) denom)[X] := X ^ 3 - C (bivarToSheet denom (C X))
  let A_s : u2F3WildSubgroup → (SheetLocRing (Padic3RamField 0) denom)[X] := fun g =>
    C (scalarToSheet denom ((padic3RamZeta 0) ^ (g.1.val 0 1).val)) * X
  have hP_monic : P_s.Monic := by
    have h1 : (X ^ 3 : (SheetLocRing (Padic3RamField 0) denom)[X]).Monic := monic_X_pow 3
    refine h1.sub_of_left ?_
    calc (C (bivarToSheet denom (C X))).degree ≤ 0 := Polynomial.degree_C_le
      _ < (3 : WithBot ℕ) := by decide
      _ = (X ^ 3 : (SheetLocRing (Padic3RamField 0) denom)[X]).degree := (Polynomial.degree_X_pow 3).symm
  have hP_deg : P_s.natDegree = 3 := by
    rw [Polynomial.natDegree_sub_eq_left_of_natDegree_lt]
    · exact Polynomial.natDegree_X_pow 3
    · rw [Polynomial.natDegree_C, Polynomial.natDegree_X_pow]; omega
  have hζ_val : ∀ k : ℕ, val₀.v ((padic3RamZeta 0) ^ k) = 0 := fun k => by
    rw [val₀.v_pow (padic3RamZeta_ne_zero 0) k, padic3RamZeta_val 0, mul_zero]
  have hζ_pow3 : ∀ k : ℕ, ((padic3RamZeta 0) ^ k) ^ 3 = 1 := fun k => by
    rw [← pow_mul, mul_comm, pow_mul, padic3RamZeta_pow3 0, one_pow]
  have hP_deriv : P_s.derivative = C (scalarToSheet denom (3 : Padic3RamField 0)) * X ^ 2 := by
    dsimp [P_s]
    rw [Polynomial.derivative_sub, Polynomial.derivative_X_pow, Polynomial.derivative_C, sub_zero]
    simp [map_ofNat]
  have hzero_gt : ∀ (F : (SheetLocRing (Padic3RamField 0) denom)[X]), F = 0 →
      HasSheetPolyValGt val₀ denom H F 9 := by
    intro F hF i
    rw [hF, Polynomial.coeff_zero]
    exact ⟨0, 0, 0, by simp, fun _ _ h => by simp at h⟩
  have hH_int_pf : IsIntegralBivar val₀ H := by
    intro j i hi
    change ((X - C X : ((Padic3RamField 0)[X])[X]).coeff j).coeff i ≠ 0 at hi
    change 0 ≤ val₀.v (((X - C X : ((Padic3RamField 0)[X])[X]).coeff j).coeff i)
    rw [Polynomial.coeff_sub, Polynomial.coeff_X, Polynomial.coeff_C] at hi ⊢
    by_cases hj1 : 1 = j
    · subst hj1; simp only [↓reduceIte, Nat.one_ne_zero, sub_zero, Polynomial.coeff_one] at hi ⊢
      split_ifs at hi ⊢ with hi0
      · rw [val₀.hone]
      · simp at hi
    · by_cases hj0 : j = 0
      · subst hj0; simp only [Nat.one_ne_zero, ↓reduceIte, zero_sub, Polynomial.coeff_neg, Polynomial.coeff_X] at hi ⊢
        split_ifs at hi ⊢ with hi1
        · rw [val₀.hneg, val₀.hone]
        · simp at hi
      · simp [hj1, hj0] at hi
  let negCX : ((Padic3RamField 0)[X])[X] := -(Polynomial.C (Polynomial.X : (Padic3RamField 0)[X]))
  have hnegCX_int : IsIntegralBivar val₀ negCX := fun j m hm => by
    change (negCX.coeff j).coeff m ≠ 0 at hm
    change 0 ≤ val₀.v ((negCX.coeff j).coeff m)
    dsimp only [negCX] at hm ⊢
    rw [Polynomial.coeff_neg, Polynomial.coeff_C] at hm ⊢
    split_ifs at hm ⊢ with hj0
    · rw [Polynomial.coeff_neg, Polynomial.coeff_X] at hm ⊢
      split_ifs at hm ⊢ with hm1
      · rw [val₀.hneg, val₀.hone]
      · simp at hm
    · simp at hm
  have hP_sheet_int_pf : IsIntegralSheetPoly val₀ denom P_s := fun i => by
    dsimp only [P_s]
    rw [Polynomial.coeff_sub, Polynomial.coeff_X_pow, Polynomial.coeff_C]
    by_cases hi3 : i = 3
    · subst hi3; exact ⟨0, 1, by simp, isIntegralBivar_one val₀⟩
    · by_cases hi0 : i = 0
      · subst hi0
        refine ⟨0, negCX, ?_, hnegCX_int⟩
        simp only [show (0 : ℕ) ≠ 3 by omega, ↓reduceIte, zero_sub, pow_zero, mul_one, negCX, map_neg]
      · refine ⟨0, 0, by simp [hi3, hi0], fun _ _ h => by simp at h⟩
  have hA_sheet_one_pf : ∀ i : ℕ, ∃ q_H : SheetLocRing (Padic3RamField 0) denom,
      ((A_s 1 - X) %ₘ P_s).coeff i = q_H * bivarToSheet denom H := fun i => by
    have hA1 : A_s 1 = X := by
      dsimp only [A_s]
      rw [u2F3_one_entry_01, pow_zero, map_one, map_one, one_mul]
    have h0 : A_s 1 - X = 0 := sub_eq_zero.mpr hA1
    rw [h0, Polynomial.zero_modByMonic, Polynomial.coeff_zero]
    exact ⟨0, by simp⟩
  have hP_deriv_min_pf : HasSheetMinVal val₀ denom H 0 0 P_s.derivative 1 := by
    refine ⟨3, padic3Ram_three_ne 0, padic3RamFieldValuation_three 0, fun i => ?_,
      2, 0, 0, 1, ?_, isIntegralBivar_one val₀, ?_, ?_⟩
    · rw [hP_deriv, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow]
      by_cases hi2 : i = 2
      · subst hi2
        refine ⟨0, 0, 1, ?_, isIntegralBivar_one val₀⟩
        simp only [↓reduceIte, mul_one, zero_mul, zero_add, map_one, pow_zero]
      · exact ⟨0, 0, 0, by simp [hi2], fun _ _ h => by simp at h⟩
    · rw [hP_deriv, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow_self, mul_one,
          zero_mul, zero_add, map_one, mul_one, pow_zero, mul_one]
    · simp [evalBivar]
    · simp [evalBivar, val₀.hone]
  have hP_deriv_comp_min_pf : ∀ g, HasSheetMinVal val₀ denom H 0 0 ((P_s.derivative.comp (A_s g)) %ₘ P_s) 1 := fun g => by
    set ζg := (padic3RamZeta 0) ^ (g.1.val 0 1).val
    have hcomp_eq : (P_s.derivative.comp (A_s g)) %ₘ P_s =
        C (scalarToSheet denom (3 : Padic3RamField 0) * scalarToSheet denom (ζg ^ 2)) * X ^ 2 := by
      have h1 : P_s.derivative.comp (A_s g) =
          C (scalarToSheet denom (3 : Padic3RamField 0) * scalarToSheet denom (ζg ^ 2)) * X ^ 2 := by
        rw [hP_deriv]; dsimp only [A_s]
        rw [Polynomial.mul_comp, Polynomial.C_comp, Polynomial.pow_comp, Polynomial.X_comp,
            mul_pow, ← Polynomial.C_pow, ← mul_assoc, ← Polynomial.C_mul, ← map_pow (scalarToSheet denom) ζg 2]
      rw [h1, (Polynomial.modByMonic_eq_self_iff hP_monic).mpr ?_]
      calc (C (scalarToSheet denom 3 * scalarToSheet denom (ζg ^ 2)) * X ^ 2).degree
          ≤ (C (scalarToSheet denom 3 * scalarToSheet denom (ζg ^ 2))).degree + (X ^ 2).degree :=
            Polynomial.degree_mul_le _ _
        _ ≤ 0 + 2 := add_le_add Polynomial.degree_C_le (le_of_eq (Polynomial.degree_X_pow 2))
        _ < (3 : WithBot ℕ) := by decide
        _ = P_s.degree := by rw [Polynomial.degree_eq_natDegree hP_monic.ne_zero, hP_deg]; rfl
    rw [hcomp_eq]
    have hN_int : IsIntegralBivar val₀ (C (C (ζg ^ 2))) := fun j m hm => by
      rw [Polynomial.coeff_C] at hm ⊢
      split_ifs at hm ⊢ with hj0
      · rw [Polynomial.coeff_C] at hm ⊢
        split_ifs at hm ⊢ with hm0
        · rw [← pow_mul, hζ_val]
        · exact (hm rfl).elim
      · exact (hm rfl).elim
    refine ⟨3, padic3Ram_three_ne 0, padic3RamFieldValuation_three 0, fun i => ?_,
      2, 0, 0, C (C (ζg ^ 2)), ?_, hN_int, ?_, ?_⟩
    · rw [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow]
      by_cases hi2 : i = 2
      · subst hi2
        refine ⟨0, 0, C (C (ζg ^ 2)), ?_, hN_int⟩
        simp only [↓reduceIte, mul_one, zero_mul, zero_add, pow_zero]
        rfl
      · exact ⟨0, 0, 0, by simp [hi2], fun _ _ h => by simp at h⟩
    · rw [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow_self]
      simp only [mul_one, zero_mul, zero_add, pow_zero]
      rfl
    · simp only [evalBivar, Polynomial.eval₂_C, Polynomial.coe_eval₂RingHom]
      exact pow_ne_zero _ (pow_ne_zero _ (padic3RamZeta_ne_zero 0))
    · simp only [evalBivar, Polynomial.eval₂_C, Polynomial.coe_eval₂RingHom]
      change val₀.v (ζg ^ 2) = 0
      rw [← pow_mul, hζ_val]
  have hA_comp_rem_pf : ∀ g h, HasSheetPolyValGt val₀ denom H (((A_s g).comp (A_s h) - A_s (h * g)) %ₘ P_s) 9 := fun g h =>
    hzero_gt _ (by
      have hpow : (padic3RamZeta 0) ^ (g.1.val 0 1).val * (padic3RamZeta 0) ^ (h.1.val 0 1).val =
          (padic3RamZeta 0) ^ ((h * g).1.val 0 1).val := by
        rw [← pow_add, add_comm, u2F3WildSubgroup_mul_01 h g, ZMod.val_add]
        exact padic3RamZeta_pow_mod3 0 ((h.1.val 0 1).val + (g.1.val 0 1).val)
      have h1 : (A_s g).comp (A_s h) = A_s (h * g) := by
        dsimp only [A_s]
        rw [Polynomial.mul_comp, Polynomial.C_comp, Polynomial.X_comp, ← mul_assoc, ← Polynomial.C_mul,
            ← map_mul, hpow]
      have h2 : (A_s g).comp (A_s h) - A_s (h * g) = 0 := sub_eq_zero.mpr h1
      rw [h2, Polynomial.zero_modByMonic])
  have hA_diff_min_pf : ∀ g h, g ≠ h → ∃ b : ℝ, b ≤ 1 ∧ HasSheetMinVal val₀ denom H 0 0 (A_s g - A_s h) b := fun g h hgh => by
    have hne01 : g.1.val 0 1 ≠ h.1.val 0 1 := fun heq => hgh (u2F3WildSubgroup_ext_01 heq)
    set α := (padic3RamZeta 0) ^ (g.1.val 0 1).val - (padic3RamZeta 0) ^ (h.1.val 0 1).val
    have hα := padic3RamZeta_diff_val 0 hne01
    have hsub_eq : A_s g - A_s h = C (scalarToSheet denom α) * X := by
      simp only [A_s, α, map_sub]
      ring
    refine ⟨1 / 2, by norm_num, α, hα.1, hα.2, fun i => ?_,
      1, 0, 0, 1, ?_, isIntegralBivar_one val₀, ?_, ?_⟩
    · rw [hsub_eq, Polynomial.coeff_C_mul, Polynomial.coeff_X]
      by_cases hi1 : 1 = i
      · subst hi1
        refine ⟨0, 0, 1, ?_, isIntegralBivar_one val₀⟩
        simp only [↓reduceIte, mul_one, zero_mul, zero_add, map_one, pow_zero]
      · exact ⟨0, 0, 0, by simp [hi1], fun _ _ hm => by simp at hm⟩
    · rw [hsub_eq, Polynomial.coeff_C_mul, Polynomial.coeff_X_one, mul_one,
          zero_mul, zero_add, map_one, mul_one, pow_zero, mul_one]
    · simp [evalBivar]
    · simp [evalBivar, val₀.hone]
  { hD_nonneg := zero_le_one
    wildGroup := u2F3WildSubgroup
    wildGroup_isPGroup := u2F3WildSubgroup_isPGroup
    hTrivial_zero := fun h => (u2F3WildSubgroup_ne_bot h).elim
    K₀ := Padic3RamField 0
    instFieldK₀ := inferInstance
    instAlgQpK₀ := inferInstance
    instFinDimQpK₀ := Module.Finite.of_basis (padic3RamPB 0).basis
    val₀ := val₀
    hv₀_p_eq_one := padic3RamFieldValuation_three 0
    hmu_p₀ := padic3RamField_exists_mu3 0
    precM := 9
    hprecM := by norm_num
    denomPoly := denom
    hdenom_gaussNorm := by
      dsimp [denom]
      change (C (1 : Padic3RamField 0)).gaussNorm (val₀.toAbsVal 3) 1 = 1
      rw [Polynomial.gaussNorm_C, map_one]
    H := H
    hH_int := hH_int_pf
    P_sheet := P_s
    hP_sheet_monic := hP_monic
    hP_sheet_deg := hP_deg.trans u2F3WildSubgroup_card.symm
    hP_sheet_int := hP_sheet_int_pf
    A_sheet := A_s
    hA_sheet_deg := fun g => by
      rw [u2F3WildSubgroup_card]
      have hne : scalarToSheet denom ((padic3RamZeta 0) ^ (g.1.val 0 1).val) ≠ 0 := by
        intro h0
        have h1 := congrArg (evalSheetHom denom (0 : Padic3RamField 0) 0 (by simp [denom])) h0
        rw [evalSheetHom_scalar, map_zero] at h1
        exact pow_ne_zero _ (padic3RamZeta_ne_zero 0) h1
      dsimp only [A_s]
      rw [Polynomial.natDegree_C_mul hne, Polynomial.natDegree_X]; omega
    hA_sheet_int := fun g i => by
      dsimp only [A_s]
      rw [Polynomial.coeff_C_mul, Polynomial.coeff_X]
      by_cases hi1 : 1 = i
      · subst hi1
        refine ⟨0, C (C ((padic3RamZeta 0) ^ (g.1.val 0 1).val)), by simp [scalarToSheet], fun j m hm => ?_⟩
        rw [Polynomial.coeff_C] at hm ⊢
        split_ifs at hm ⊢ with hj0
        · rw [Polynomial.coeff_C] at hm ⊢
          split_ifs at hm ⊢ with hm0
          · rw [hζ_val]
          · exact (hm rfl).elim
        · exact (hm rfl).elim
      · refine ⟨0, 0, by simp [hi1], fun _ _ h => by simp at h⟩
    hA_sheet_one := hA_sheet_one_pf
    t_ref := 0
    u_ref := 0
    c₀ := 0
    ht_ref_int := val₀.isIntegral_zero
    hu_ref_int := val₀.isIntegral_zero
    hc₀_int := val₀.isIntegral_zero
    hdenom_unit_ref := ⟨by simp [denom], by simp [denom, val₀.hone]⟩
    hH_ref_pos := fun h => (h (by simp [H, evalBivar])).elim
    hH_U_unit_ref := by
      have hd : H.derivative = 1 := by dsimp only [H]; simp
      rw [hd]
      exact ⟨by simp [evalBivar], by simp [evalBivar, val₀.hone]⟩
    hP_shift_red_pos := fun i hi_lt hci => by
      rw [u2F3WildSubgroup_card] at hi_lt
      rw [Polynomial.taylor_zero] at hci
      dsimp only [P_s] at hci
      rw [Polynomial.map_sub, Polynomial.map_pow, Polynomial.map_X, Polynomial.map_C,
          evalSheetHom_bivar, Polynomial.coeff_sub, Polynomial.coeff_X_pow, Polynomial.coeff_C] at hci
      have hi3 : i ≠ 3 := by omega
      simp [hi3, evalBivar] at hci
    P_shift0_num := negCX
    P_shift0_pow := 0
    hP_shift0_int := hnegCX_int
    hP_shift0_eq := by
      dsimp only [P_s, negCX]
      rw [map_zero (scalarToSheet denom), Polynomial.taylor_zero, Polynomial.coeff_sub,
          Polynomial.coeff_X_pow, Polynomial.coeff_C_zero]
      simp [map_neg]
    hP_shift0_deriv_unit := by
      have hdT : bivarDerivT negCX = -1 := by
        dsimp only [negCX]
        rw [bivarDerivT_neg, bivarDerivT_C, Polynomial.derivative_X, map_one]
      have hdU : negCX.derivative = 0 := by dsimp only [negCX]; simp
      dsimp only
      rw [hdT, hdU]
      simp [evalBivar, val₀.hneg, val₀.hone]
    hP_deriv_min_sheet := hP_deriv_min_pf
    hP_deriv_comp_min_sheet := hP_deriv_comp_min_pf
    hP_comp_rem_sheet := fun g => hzero_gt _ (by
      have h1 : P_s.comp (A_s g) = P_s := by
        dsimp only [P_s, A_s]
        rw [Polynomial.sub_comp, Polynomial.pow_comp, Polynomial.X_comp, Polynomial.C_comp,
            mul_pow, ← Polynomial.C_pow, ← map_pow, hζ_pow3, map_one, map_one, one_mul]
      rw [h1, Polynomial.modByMonic_self hP_monic])
    hA_comp_rem_sheet := hA_comp_rem_pf
    hA_diff_min_sheet := hA_diff_min_pf
    specIndex := fun e₀ => 2 * (e₀ + 1)
    hspecIndex_ge := fun e₀ _ => by omega
    K := fun e₀ => Padic3RamField e₀
    instFieldK := fun _ => inferInstance
    instAlgK₀ := fun e₀ => (padic3RamBaseEmbed e₀).toRingHom.toAlgebra
    instAlgQp := fun _ => inferInstance
    instFinDimQp := fun e₀ => Module.Finite.of_basis (padic3RamPB e₀).basis
    val_K := fun e₀ => padic3RamFieldValuation e₀
    hval_K_compat := fun e₀ a ha => padic3RamBaseEmbed_val e₀ ha
    hComplete_K := fun e₀ _ => padic3RamFieldValuation_isComplete e₀
    hBaseLattice_K := fun e₀ _ a ha => ⟨padic3RamZVal e₀ a ha, padic3RamFieldValuation_apply_ne e₀ ha⟩
    pi := fun e₀ => (padic3RamPB e₀).gen
    hpi_val := fun e₀ _ => padic3RamFieldValuation_gen e₀
    hUpperBreak_and_Abrashkin := fun e₀ s he₀ hs1 hsp P hP_irred val' hmap_val _ _ hEis _ _ _ =>
      padic3Ram_cubic_hUpperBreak_and_Abrashkin e₀ s he₀ hs1 hsp P hP_irred _ val' hmap_val hEis }

/-- End-to-end verification that `witness_gauss_rational_wild_u2_f3` fires `lem_3_1_of_rational_spec`! -/
theorem witness_gauss_rational_wild_u2_f3_fires_lem_3_1 [Fact (Nat.Prime 3)] :
    let inp := witness_gauss_rational_wild_u2_f3
    inp.wildGroup ≠ ⊥ ∧
    (∀ g : inp.wildGroup, g ^ 3 = 1) ∧
    inp.wildGroup.lowerCentralSeries 1 = ⊥ := by
  have h := lem_3_1_of_rational_spec (n := 2) (p := 3) (by omega) (by decide) 1 witness_gauss_rational_wild_u2_f3
  exact ⟨u2F3WildSubgroup_ne_bot, h.1, h.2.1⟩

/-- **Witness 2 (Nontrivial Gauss-Norm-`1` Denominator `1 + T` + Nontrivial Quadratic Étale Sheet
`H(T, U) = U^2 - (1 + T)`):**
Inhabits `GaussFieldRationalSpecInput 2 3 1` with `denomPoly = 1 + T` (`gaussNorm = 1`),
`H(T, U) = U^2 - (1 + T)` (`H(0, 1) = 0`, `H_U(0, 1) = 2` unit), `P_sheet = Y^3 - (U - 1)/(1 + T)`,
`A_sheet g = ζ_0^{g_{0,1}} Y`, forcing `two_lift_eisenstein_specialization` to reject `z = 0`,
Hensel-lift `u_1 = √(1 + π)` on `U^2 = 1 + π`, and specialize the nontrivial denominator `(1 + π)⁻¹`! -/
noncomputable def witness_gauss_rational_nontrivial_sheet [Fact (Nat.Prime 3)] :
    GaussFieldRationalSpecInput 2 3 1 :=
  letI := (inferInstance : Field (Padic3RamField 0))
  let val₀ := padic3RamFieldValuation 0
  let denom : (Padic3RamField 0)[X] := 1 + X
  have hdenom_eval0 : Polynomial.eval (0 : Padic3RamField 0) denom = 1 := by
    dsimp only [denom]; rw [Polynomial.eval_add, Polynomial.eval_one, Polynomial.eval_X, add_zero]
  have hdenom_eval0_ne : Polynomial.eval (0 : Padic3RamField 0) denom ≠ 0 := by
    rw [hdenom_eval0]; exact one_ne_zero
  have hdenom_eval2_ne :
      Polynomial.eval₂ (algebraMap (Padic3RamField 0) (Padic3RamField 0)) 0 denom ≠ 0 := by
    rw [Algebra.algebraMap_self, Polynomial.eval₂_id]; exact hdenom_eval0_ne
  letI : Nontrivial (Localization.Away denom) :=
    nontrivial_localization_away_of_eval_ne denom 0 hdenom_eval0_ne
  let H : ((Padic3RamField 0)[X])[X] := X ^ 2 - C (1 + X)
  let c_const : SheetLocRing (Padic3RamField 0) denom :=
    bivarToSheet denom (X - 1) * sheetInvDenom denom
  let P_s : (SheetLocRing (Padic3RamField 0) denom)[X] := X ^ 3 - C c_const
  let A_s : u2F3WildSubgroup → (SheetLocRing (Padic3RamField 0) denom)[X] := fun g =>
    C (scalarToSheet denom ((padic3RamZeta 0) ^ (g.1.val 0 1).val)) * X
  have hP_monic : P_s.Monic := by
    have h1 : (X ^ 3 : (SheetLocRing (Padic3RamField 0) denom)[X]).Monic := monic_X_pow 3
    refine h1.sub_of_left ?_
    calc (C c_const).degree ≤ 0 := Polynomial.degree_C_le
      _ < (3 : WithBot ℕ) := by decide
      _ = (X ^ 3 : (SheetLocRing (Padic3RamField 0) denom)[X]).degree := (Polynomial.degree_X_pow 3).symm
  have hP_deg : P_s.natDegree = 3 := by
    rw [Polynomial.natDegree_sub_eq_left_of_natDegree_lt]
    · exact Polynomial.natDegree_X_pow 3
    · rw [Polynomial.natDegree_C, Polynomial.natDegree_X_pow]; omega
  have hζ_val : ∀ k : ℕ, val₀.v ((padic3RamZeta 0) ^ k) = 0 := fun k => by
    rw [val₀.v_pow (padic3RamZeta_ne_zero 0) k, padic3RamZeta_val 0, mul_zero]
  have hζ_pow3 : ∀ k : ℕ, ((padic3RamZeta 0) ^ k) ^ 3 = 1 := fun k => by
    rw [← pow_mul, mul_comm, pow_mul, padic3RamZeta_pow3 0, one_pow]
  have hP_deriv : P_s.derivative = C (scalarToSheet denom (3 : Padic3RamField 0)) * X ^ 2 := by
    dsimp [P_s]
    rw [Polynomial.derivative_sub, Polynomial.derivative_X_pow, Polynomial.derivative_C, sub_zero]
    simp [map_ofNat]
  have hzero_gt : ∀ (F : (SheetLocRing (Padic3RamField 0) denom)[X]), F = 0 →
      HasSheetPolyValGt val₀ denom H F 9 := by
    intro F hF i
    rw [hF, Polynomial.coeff_zero]
    exact ⟨0, 0, 0, by simp, fun _ _ h => by simp at h⟩
  have hneg_X_sub1_int : IsIntegralBivar val₀ (-(X - 1) : ((Padic3RamField 0)[X])[X]) := fun j m hm => by
    change ((-(X - 1) : ((Padic3RamField 0)[X])[X]).coeff j).coeff m ≠ 0 at hm
    change 0 ≤ val₀.v (((-(X - 1) : ((Padic3RamField 0)[X])[X]).coeff j).coeff m)
    rw [Polynomial.coeff_neg, Polynomial.coeff_sub, Polynomial.coeff_X, Polynomial.coeff_one] at hm ⊢
    by_cases hj1 : 1 = j
    · subst hj1; simp only [↓reduceIte, Nat.one_ne_zero, sub_zero, Polynomial.coeff_neg, Polynomial.coeff_one] at hm ⊢
      split_ifs at hm ⊢ with hm0
      · rw [val₀.hneg, val₀.hone]
      · simp at hm
    · by_cases hj0 : j = 0
      · subst hj0; simp only [Nat.one_ne_zero, ↓reduceIte, zero_sub, neg_neg, Polynomial.coeff_one] at hm ⊢
        split_ifs at hm ⊢ with hm0
        · rw [val₀.hone]
        · exact (hm rfl).elim
      · simp [hj1, hj0] at hm
  have hH_int_pf : IsIntegralBivar val₀ H := by
    intro j i hi
    change ((X ^ 2 - C (1 + X) : ((Padic3RamField 0)[X])[X]).coeff j).coeff i ≠ 0 at hi
    change 0 ≤ val₀.v (((X ^ 2 - C (1 + X) : ((Padic3RamField 0)[X])[X]).coeff j).coeff i)
    rw [Polynomial.coeff_sub, Polynomial.coeff_X_pow, Polynomial.coeff_C] at hi ⊢
    by_cases hj2 : j = 2
    · subst hj2; simp only [↓reduceIte, show (2 : ℕ) ≠ 0 by omega, sub_zero, Polynomial.coeff_one] at hi ⊢
      split_ifs at hi ⊢ with hi0
      · rw [val₀.hone]
      · simp at hi
    · by_cases hj0 : j = 0
      · subst hj0
        simp only [show (0 : ℕ) ≠ 2 by omega, ↓reduceIte, zero_sub, Polynomial.coeff_neg,
          Polynomial.coeff_add, Polynomial.coeff_one, Polynomial.coeff_X] at hi ⊢
        by_cases hi0 : i = 0
        · subst hi0; simp [val₀.hneg, val₀.hone]
        · by_cases hi1 : 1 = i
          · subst hi1; simp [val₀.hneg, val₀.hone]
          · simp [hi0, hi1] at hi
      · simp [hj2, hj0] at hi
  have hP_sheet_int_pf : IsIntegralSheetPoly val₀ denom P_s := fun i => by
    dsimp only [P_s]
    rw [Polynomial.coeff_sub, Polynomial.coeff_X_pow, Polynomial.coeff_C]
    by_cases hi3 : i = 3
    · subst hi3; exact ⟨0, 1, by simp, isIntegralBivar_one val₀⟩
    · by_cases hi0 : i = 0
      · subst hi0
        refine ⟨1, -(X - 1), ?_, hneg_X_sub1_int⟩
        simp only [show (0 : ℕ) ≠ 3 by omega, ↓reduceIte, zero_sub, pow_one, map_neg]
        dsimp only [c_const]; ring
      · refine ⟨0, 0, by simp [hi3, hi0], fun _ _ h => by simp at h⟩
  have hA_sheet_one_pf : ∀ i : ℕ, ∃ q_H : SheetLocRing (Padic3RamField 0) denom,
      ((A_s 1 - X) %ₘ P_s).coeff i = q_H * bivarToSheet denom H := fun i => by
    have hA1 : A_s 1 = X := by
      dsimp only [A_s]
      rw [u2F3_one_entry_01, pow_zero, map_one, map_one, one_mul]
    have h0 : A_s 1 - X = 0 := sub_eq_zero.mpr hA1
    rw [h0, Polynomial.zero_modByMonic, Polynomial.coeff_zero]
    exact ⟨0, by simp⟩
  have hP_shift_red_pf : ∀ i : ℕ, i < Nat.card u2F3WildSubgroup →
      let ev := evalSheetHom denom (0 : Padic3RamField 0) 1 hdenom_eval2_ne
      let c_i := (Polynomial.taylor (0 : Padic3RamField 0) (P_s.map ev)).coeff i
      c_i ≠ 0 → 0 < val₀.v c_i := fun i hi_lt hci => by
    rw [u2F3WildSubgroup_card] at hi_lt
    change (Polynomial.taylor (0 : Padic3RamField 0) (P_s.map _)).coeff i ≠ 0 at hci
    rw [Polynomial.taylor_zero] at hci
    dsimp only [P_s] at hci
    rw [Polynomial.map_sub, Polynomial.map_pow, Polynomial.map_X, Polynomial.map_C,
        Polynomial.coeff_sub, Polynomial.coeff_X_pow, Polynomial.coeff_C] at hci
    have hi3 : i ≠ 3 := by omega
    have hc0 : evalSheetHom denom (0 : Padic3RamField 0) 1 hdenom_eval2_ne c_const = 0 := by
      dsimp only [c_const]; rw [map_mul, evalSheetHom_bivar, evalSheetHom_invDenom]; simp [evalBivar]
    simp [hi3, hc0] at hci
  have hP_shift0_eq_pf :
      (Polynomial.taylor (scalarToSheet denom (0 : Padic3RamField 0)) P_s).coeff 0 =
        bivarToSheet denom (-(X - 1)) * sheetInvDenom denom ^ 1 := by
    rw [map_zero (scalarToSheet denom), Polynomial.taylor_zero]
    dsimp only [P_s, c_const]
    rw [Polynomial.coeff_sub, Polynomial.coeff_X_pow, Polynomial.coeff_C_zero]
    simp only [show (0 : ℕ) ≠ 3 by omega, ↓reduceIte, zero_sub, pow_one, map_neg]
    ring
  have hP_deriv_min_pf : HasSheetMinVal val₀ denom H 0 1 P_s.derivative 1 := by
    refine ⟨3, padic3Ram_three_ne 0, padic3RamFieldValuation_three 0, fun i => ?_,
      2, 0, 0, 1, ?_, isIntegralBivar_one val₀, ?_, ?_⟩
    · rw [hP_deriv, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow]
      by_cases hi2 : i = 2
      · subst hi2
        refine ⟨0, 0, 1, ?_, isIntegralBivar_one val₀⟩
        simp only [↓reduceIte, mul_one, zero_mul, zero_add, map_one, pow_zero]
      · exact ⟨0, 0, 0, by simp [hi2], fun _ _ h => by simp at h⟩
    · rw [hP_deriv, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow_self, mul_one,
          zero_mul, zero_add, map_one, mul_one, pow_zero, mul_one]
    · simp [evalBivar]
    · simp [evalBivar, val₀.hone]
  have hP_deriv_comp_min_pf : ∀ g, HasSheetMinVal val₀ denom H 0 1 ((P_s.derivative.comp (A_s g)) %ₘ P_s) 1 := fun g => by
    set ζg := (padic3RamZeta 0) ^ (g.1.val 0 1).val
    have hcomp_eq : (P_s.derivative.comp (A_s g)) %ₘ P_s =
        C (scalarToSheet denom (3 : Padic3RamField 0) * scalarToSheet denom (ζg ^ 2)) * X ^ 2 := by
      have h1 : P_s.derivative.comp (A_s g) =
          C (scalarToSheet denom (3 : Padic3RamField 0) * scalarToSheet denom (ζg ^ 2)) * X ^ 2 := by
        rw [hP_deriv]; dsimp only [A_s]
        rw [Polynomial.mul_comp, Polynomial.C_comp, Polynomial.pow_comp, Polynomial.X_comp,
            mul_pow, ← Polynomial.C_pow, ← mul_assoc, ← Polynomial.C_mul, ← map_pow (scalarToSheet denom) ζg 2]
      rw [h1, (Polynomial.modByMonic_eq_self_iff hP_monic).mpr ?_]
      calc (C (scalarToSheet denom 3 * scalarToSheet denom (ζg ^ 2)) * X ^ 2).degree
          ≤ (C (scalarToSheet denom 3 * scalarToSheet denom (ζg ^ 2))).degree + (X ^ 2).degree :=
            Polynomial.degree_mul_le _ _
        _ ≤ 0 + 2 := add_le_add Polynomial.degree_C_le (le_of_eq (Polynomial.degree_X_pow 2))
        _ < (3 : WithBot ℕ) := by decide
        _ = P_s.degree := by rw [Polynomial.degree_eq_natDegree hP_monic.ne_zero, hP_deg]; rfl
    rw [hcomp_eq]
    have hN_int : IsIntegralBivar val₀ (C (C (ζg ^ 2))) := fun j m hm => by
      rw [Polynomial.coeff_C] at hm ⊢
      split_ifs at hm ⊢ with hj0
      · rw [Polynomial.coeff_C] at hm ⊢
        split_ifs at hm ⊢ with hm0
        · rw [← pow_mul, hζ_val]
        · exact (hm rfl).elim
      · exact (hm rfl).elim
    refine ⟨3, padic3Ram_three_ne 0, padic3RamFieldValuation_three 0, fun i => ?_,
      2, 0, 0, C (C (ζg ^ 2)), ?_, hN_int, ?_, ?_⟩
    · rw [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow]
      by_cases hi2 : i = 2
      · subst hi2
        refine ⟨0, 0, C (C (ζg ^ 2)), ?_, hN_int⟩
        simp only [↓reduceIte, mul_one, zero_mul, zero_add, pow_zero]
        rfl
      · exact ⟨0, 0, 0, by simp [hi2], fun _ _ h => by simp at h⟩
    · rw [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow_self]
      simp only [mul_one, zero_mul, zero_add, pow_zero]
      rfl
    · simp only [evalBivar, Polynomial.eval₂_C, Polynomial.coe_eval₂RingHom]
      exact pow_ne_zero _ (pow_ne_zero _ (padic3RamZeta_ne_zero 0))
    · simp only [evalBivar, Polynomial.eval₂_C, Polynomial.coe_eval₂RingHom]
      change val₀.v (ζg ^ 2) = 0
      rw [← pow_mul, hζ_val]
  have hA_comp_rem_pf : ∀ g h, HasSheetPolyValGt val₀ denom H (((A_s g).comp (A_s h) - A_s (h * g)) %ₘ P_s) 9 := fun g h =>
    hzero_gt _ (by
      have hpow : (padic3RamZeta 0) ^ (g.1.val 0 1).val * (padic3RamZeta 0) ^ (h.1.val 0 1).val =
          (padic3RamZeta 0) ^ ((h * g).1.val 0 1).val := by
        rw [← pow_add, add_comm, u2F3WildSubgroup_mul_01 h g, ZMod.val_add]
        exact padic3RamZeta_pow_mod3 0 ((h.1.val 0 1).val + (g.1.val 0 1).val)
      have h1 : (A_s g).comp (A_s h) = A_s (h * g) := by
        dsimp only [A_s]
        rw [Polynomial.mul_comp, Polynomial.C_comp, Polynomial.X_comp, ← mul_assoc, ← Polynomial.C_mul,
            ← map_mul, hpow]
      have h2 : (A_s g).comp (A_s h) - A_s (h * g) = 0 := sub_eq_zero.mpr h1
      rw [h2, Polynomial.zero_modByMonic])
  have hA_diff_min_pf : ∀ g h, g ≠ h → ∃ b : ℝ, b ≤ 1 ∧ HasSheetMinVal val₀ denom H 0 1 (A_s g - A_s h) b := fun g h hgh => by
    have hne01 : g.1.val 0 1 ≠ h.1.val 0 1 := fun heq => hgh (u2F3WildSubgroup_ext_01 heq)
    set α := (padic3RamZeta 0) ^ (g.1.val 0 1).val - (padic3RamZeta 0) ^ (h.1.val 0 1).val
    have hα := padic3RamZeta_diff_val 0 hne01
    have hsub_eq : A_s g - A_s h = C (scalarToSheet denom α) * X := by
      simp only [A_s, α, map_sub]
      ring
    refine ⟨1 / 2, by norm_num, α, hα.1, hα.2, fun i => ?_,
      1, 0, 0, 1, ?_, isIntegralBivar_one val₀, ?_, ?_⟩
    · rw [hsub_eq, Polynomial.coeff_C_mul, Polynomial.coeff_X]
      by_cases hi1 : 1 = i
      · subst hi1
        refine ⟨0, 0, 1, ?_, isIntegralBivar_one val₀⟩
        simp only [↓reduceIte, mul_one, zero_mul, zero_add, map_one, pow_zero]
      · exact ⟨0, 0, 0, by simp [hi1], fun _ _ hm => by simp at hm⟩
    · rw [hsub_eq, Polynomial.coeff_C_mul, Polynomial.coeff_X_one, mul_one,
          zero_mul, zero_add, map_one, mul_one, pow_zero, mul_one]
    · simp [evalBivar]
    · simp [evalBivar, val₀.hone]
  { hD_nonneg := zero_le_one
    wildGroup := u2F3WildSubgroup
    wildGroup_isPGroup := u2F3WildSubgroup_isPGroup
    hTrivial_zero := fun h => (u2F3WildSubgroup_ne_bot h).elim
    K₀ := Padic3RamField 0
    instFieldK₀ := inferInstance
    instAlgQpK₀ := inferInstance
    instFinDimQpK₀ := Module.Finite.of_basis (padic3RamPB 0).basis
    val₀ := val₀
    hv₀_p_eq_one := padic3RamFieldValuation_three 0
    hmu_p₀ := padic3RamField_exists_mu3 0
    precM := 9
    hprecM := by norm_num
    denomPoly := denom
    hdenom_gaussNorm := by
      rw [gaussNorm_eq_one_iff_hasMinCoeffVal_zero 3 val₀ denom]
      refine ⟨fun i hi => ?_, 0, by simp [denom], by simp [denom, val₀.hone]⟩
      change (1 + X : (Padic3RamField 0)[X]).coeff i ≠ 0 at hi
      change 0 ≤ val₀.v ((1 + X : (Padic3RamField 0)[X]).coeff i)
      rw [Polynomial.coeff_add, Polynomial.coeff_one, Polynomial.coeff_X] at hi ⊢
      by_cases hi0 : i = 0
      · subst hi0; simp [val₀.hone]
      · by_cases hi1 : 1 = i
        · subst hi1; simp [val₀.hone]
        · simp [hi0, hi1] at hi
    H := H
    hH_int := hH_int_pf
    P_sheet := P_s
    hP_sheet_monic := hP_monic
    hP_sheet_deg := hP_deg.trans u2F3WildSubgroup_card.symm
    hP_sheet_int := hP_sheet_int_pf
    A_sheet := A_s
    hA_sheet_deg := fun g => by
      rw [u2F3WildSubgroup_card]
      have hne : scalarToSheet denom ((padic3RamZeta 0) ^ (g.1.val 0 1).val) ≠ 0 := by
        intro h0
        have h1 := congrArg (evalSheetHom denom (0 : Padic3RamField 0) 1 hdenom_eval2_ne) h0
        rw [evalSheetHom_scalar, map_zero] at h1
        exact pow_ne_zero _ (padic3RamZeta_ne_zero 0) h1
      dsimp only [A_s]
      rw [Polynomial.natDegree_C_mul hne, Polynomial.natDegree_X]; omega
    hA_sheet_int := fun g i => by
      dsimp only [A_s]
      rw [Polynomial.coeff_C_mul, Polynomial.coeff_X]
      by_cases hi1 : 1 = i
      · subst hi1
        refine ⟨0, C (C ((padic3RamZeta 0) ^ (g.1.val 0 1).val)), by simp [scalarToSheet], fun j m hm => ?_⟩
        rw [Polynomial.coeff_C] at hm ⊢
        split_ifs at hm ⊢ with hj0
        · rw [Polynomial.coeff_C] at hm ⊢
          split_ifs at hm ⊢ with hm0
          · rw [hζ_val]
          · exact (hm rfl).elim
        · exact (hm rfl).elim
      · refine ⟨0, 0, by simp [hi1], fun _ _ h => by simp at h⟩
    hA_sheet_one := hA_sheet_one_pf
    t_ref := 0
    u_ref := 1
    c₀ := 0
    ht_ref_int := val₀.isIntegral_zero
    hu_ref_int := val₀.isIntegral_one
    hc₀_int := val₀.isIntegral_zero
    hdenom_unit_ref := ⟨hdenom_eval0_ne, by rw [hdenom_eval0, val₀.hone]⟩
    hH_ref_pos := fun h => (h (by simp [H, evalBivar])).elim
    hH_U_unit_ref := by
      dsimp only
      have hd : H.derivative = C 2 * X := by
        dsimp only [H]; rw [Polynomial.derivative_sub, Polynomial.derivative_X_pow, Polynomial.derivative_C, sub_zero]
        simp
      rw [hd]
      have hev : evalBivar (C 2 * X : ((Padic3RamField 0)[X])[X]) 0 1 = (2 : Padic3RamField 0) := by
        simp [evalBivar]
      rw [hev]
      exact ⟨padic3Ram_two_ne 0, padic3RamFieldValuation_two_zero⟩
    hP_shift_red_pos := hP_shift_red_pf
    P_shift0_num := (-(X - 1) : ((Padic3RamField 0)[X])[X])
    P_shift0_pow := 1
    hP_shift0_int := hneg_X_sub1_int
    hP_shift0_eq := hP_shift0_eq_pf
    hP_shift0_deriv_unit := by
      have hdT_P : bivarDerivT (-(X - 1) : ((Padic3RamField 0)[X])[X]) = 0 := by
        rw [bivarDerivT_neg, bivarDerivT_sub, show (X : ((Padic3RamField 0)[X])[X]) = X ^ 1 from (pow_one X).symm,
            bivarDerivT_X_pow, show (1 : ((Padic3RamField 0)[X])[X]) = C 1 from Polynomial.C_1.symm,
            bivarDerivT_C, Polynomial.derivative_one, map_zero, sub_self, neg_zero]
      have hdU_P : (-(X - 1) : ((Padic3RamField 0)[X])[X]).derivative = -1 := by simp
      have hdT_H : bivarDerivT H = -1 := by
        dsimp only [H]
        rw [bivarDerivT_sub, bivarDerivT_X_pow, bivarDerivT_C, Polynomial.derivative_add,
            Polynomial.derivative_one, Polynomial.derivative_X, zero_add, map_one, zero_sub]
      have hdU_H : H.derivative = C 2 * X := by
        dsimp only [H]; rw [Polynomial.derivative_sub, Polynomial.derivative_X_pow, Polynomial.derivative_C, sub_zero]; simp
      change evalBivar (bivarDerivT (-(X - 1))) 0 1 -
        (evalBivar (bivarDerivT H) 0 1 / evalBivar H.derivative 0 1) *
          evalBivar (-(X - 1) : ((Padic3RamField 0)[X])[X]).derivative 0 1 ≠ 0 ∧ _
      rw [hdT_P, hdU_P, hdT_H, hdU_H]
      have hcalc : evalBivar (0 : ((Padic3RamField 0)[X])[X]) 0 1 -
          (evalBivar (-1 : ((Padic3RamField 0)[X])[X]) 0 1 /
            evalBivar (C 2 * X : ((Padic3RamField 0)[X])[X]) 0 1) *
            evalBivar (-1 : ((Padic3RamField 0)[X])[X]) 0 1 = -((2 : Padic3RamField 0)⁻¹) := by
        simp [evalBivar]; ring
      rw [hcalc]
      refine ⟨neg_ne_zero.mpr (inv_ne_zero (padic3Ram_two_ne 0)), ?_⟩
      rw [val₀.hneg, val₀.v_inv (padic3Ram_two_ne 0), padic3RamFieldValuation_two_zero, neg_zero]
    hP_deriv_min_sheet := hP_deriv_min_pf
    hP_deriv_comp_min_sheet := hP_deriv_comp_min_pf
    hP_comp_rem_sheet := fun g => hzero_gt _ (by
      have h1 : P_s.comp (A_s g) = P_s := by
        dsimp only [P_s, A_s]
        rw [Polynomial.sub_comp, Polynomial.pow_comp, Polynomial.X_comp, Polynomial.C_comp,
            mul_pow, ← Polynomial.C_pow, ← map_pow, hζ_pow3, map_one, map_one, one_mul]
      rw [h1, Polynomial.modByMonic_self hP_monic])
    hA_comp_rem_sheet := hA_comp_rem_pf
    hA_diff_min_sheet := hA_diff_min_pf
    specIndex := fun e₀ => 2 * (e₀ + 1)
    hspecIndex_ge := fun e₀ _ => by omega
    K := fun e₀ => Padic3RamField e₀
    instFieldK := fun _ => inferInstance
    instAlgK₀ := fun e₀ => (padic3RamBaseEmbed e₀).toRingHom.toAlgebra
    instAlgQp := fun _ => inferInstance
    instFinDimQp := fun e₀ => Module.Finite.of_basis (padic3RamPB e₀).basis
    val_K := fun e₀ => padic3RamFieldValuation e₀
    hval_K_compat := fun e₀ a ha => padic3RamBaseEmbed_val e₀ ha
    hComplete_K := fun e₀ _ => padic3RamFieldValuation_isComplete e₀
    hBaseLattice_K := fun e₀ _ a ha => ⟨padic3RamZVal e₀ a ha, padic3RamFieldValuation_apply_ne e₀ ha⟩
    pi := fun e₀ => (padic3RamPB e₀).gen
    hpi_val := fun e₀ _ => padic3RamFieldValuation_gen e₀
    hUpperBreak_and_Abrashkin := fun e₀ s he₀ hs1 hsp P hP_irred val' hmap_val _ _ hEis _ _ _ =>
      padic3Ram_cubic_hUpperBreak_and_Abrashkin e₀ s he₀ hs1 hsp P hP_irred _ val' hmap_val hEis }

private lemma evalBivar_quad_sheet {K₀ K : Type*} [Field K₀] [Field K] [Algebra K₀ K] (t u : K) :
    evalBivar (X ^ 2 - C (1 + X) : (K₀[X])[X]) t u = u ^ 2 - (1 + t) := by
  simp only [evalBivar, Polynomial.eval₂_sub, Polynomial.eval₂_pow, Polynomial.eval₂_X,
    Polynomial.eval₂_C, Polynomial.coe_eval₂RingHom, Polynomial.eval₂_add, Polynomial.eval₂_one]

/-- End-to-end verification that `witness_gauss_rational_nontrivial_sheet` (`denomPoly = 1 + T`,
`H = U^2 - (1 + T)`) fires `lem_3_1_of_rational_spec` AND actually forces the nontrivial `z = 1`
perturbation (rejecting `z = 0`), exporting both `u_z^2 = 1 + π` and the residue sign `u_z ≡ 1`! -/
theorem witness_gauss_rational_nontrivial_sheet_fires_lem_3_1 [Fact (Nat.Prime 3)] :
    let inp := witness_gauss_rational_nontrivial_sheet
    inp.wildGroup ≠ ⊥ ∧
    (∀ g : inp.wildGroup, g ^ 3 = 1) ∧
    inp.wildGroup.lowerCentralSeries 1 = ⊥ ∧
    ∀ e₀ : ℕ, 0 < e₀ →
      letI := inp.instFieldK e₀
      letI := inp.instAlgK₀ e₀
      ∃ (u_z : inp.K e₀),
        u_z ^ 2 = 1 + inp.pi e₀ ∧
        (inp.val_K e₀).IsIntegral u_z ∧
        (u_z ≠ 1 → 1 / (inp.specIndex e₀ : ℝ) ≤ (inp.val_K e₀).v (u_z - 1)) := by
  have h := lem_3_1_of_rational_spec (n := 2) (p := 3) (by omega) (by decide) 1
    witness_gauss_rational_nontrivial_sheet
  refine ⟨u2F3WildSubgroup_ne_bot, h.1, h.2.1, fun e₀ he₀ => ?_⟩
  let inp := witness_gauss_rational_nontrivial_sheet
  let _ := inp.instFieldK₀
  let _ := inp.instFieldK e₀
  let _ := inp.instAlgK₀ e₀
  let _ : Algebra (Padic3RamField 0) (Padic3RamField e₀) := (padic3RamBaseEmbed e₀).toAlgebra
  obtain ⟨z, u_z, hu_int, hdu, hH, hden, _, _, hEis, _⟩ := h.2.2.2 e₀ he₀
  have hH_eq : u_z ^ 2 - (1 + (algebraMap inp.K₀ (inp.K e₀) inp.t_ref + (z.1 : inp.K e₀) * inp.pi e₀)) = 0 := by
    have hH_def : inp.H = (X ^ 2 - C (1 + X) : (inp.K₀[X])[X]) := rfl
    rw [hH_def] at hH
    rw [← evalBivar_quad_sheet (K₀ := inp.K₀)]
    exact hH
  have hz1 : z = 1 := by
    fin_cases z
    · -- `z = 0` gives `t_z = 0`, so `H(0, u_z) = u_z^2 - 1 = 0`, and since `u_z ≡ 1`, `u_z = 1`,
      -- making `taylor 0 P` have constant term `-(u_z - 1)/1 = 0`, contradicting `hEis.hQ0_ne`!
      exfalso
      have htr : inp.t_ref = 0 := rfl
      dsimp only at hH_eq
      rw [htr, map_zero, Nat.cast_zero, zero_mul, add_zero, add_zero] at hH_eq
      have hu_sq : u_z ^ 2 = 1 := sub_eq_zero.mp hH_eq
      have hu_cases : u_z = 1 ∨ u_z = -1 := sq_eq_one_iff.mp hu_sq
      have hu1 : u_z = 1 := by
        rcases hu_cases with h1 | hm1
        · exact h1
        · exfalso
          have hur : algebraMap inp.K₀ (inp.K e₀) inp.u_ref = 1 := by
            change algebraMap inp.K₀ (inp.K e₀) (1 : inp.K₀) = 1
            exact map_one _
          have hne1 : u_z ≠ algebraMap inp.K₀ (inp.K e₀) inp.u_ref := by
            rw [hm1, hur]
            intro heq
            have h20 : (2 : Padic3RamField e₀) = 0 := by
              have heq' : (-1 : Padic3RamField e₀) = 1 := heq
              calc (2 : Padic3RamField e₀) = 1 - (-1) := by ring
                _ = 1 - 1 := by rw [heq']
                _ = 0 := sub_self 1
            exact padic3Ram_two_ne e₀ h20
          have hv := hdu hne1
          rw [hm1, hur] at hv
          change 1 / ((2 * (e₀ + 1) : ℕ) : ℝ) ≤
            (padic3RamFieldValuation e₀).v (-1 - 1) at hv
          have hneg2 : (-1 - 1 : Padic3RamField e₀) = -(2 : Padic3RamField e₀) := by ring
          rw [hneg2, (padic3RamFieldValuation e₀).hneg] at hv
          have h2eq : (2 : Padic3RamField e₀) = padic3RamBaseEmbed e₀ (2 : Padic3RamField 0) :=
            (map_ofNat _ 2).symm
          rw [h2eq, padic3RamBaseEmbed_val e₀ (padic3Ram_two_ne 0), padic3RamFieldValuation_two_zero] at hv
          have hpos : (0 : ℝ) < 1 / ((2 * (e₀ + 1) : ℕ) : ℝ) := one_div_pos.mpr (Nat.cast_pos.mpr (by omega))
          linarith
      have hQ0 := hEis.hQ0_ne
      have hc0 : algebraMap inp.K₀ (inp.K e₀) inp.c₀ = 0 := by
        change algebraMap inp.K₀ (inp.K e₀) (0 : inp.K₀) = 0
        exact map_zero _
      rw [hc0, Polynomial.taylor_zero, Polynomial.coeff_map] at hQ0
      apply hQ0
      have hP0 := inp.hP_shift0_eq
      have hsc0 : scalarToSheet inp.denomPoly inp.c₀ = 0 := by
        change scalarToSheet inp.denomPoly (0 : inp.K₀) = 0
        exact map_zero _
      rw [hsc0, Polynomial.taylor_zero] at hP0
      rw [hP0, map_mul, evalSheetHom_bivar]
      have hevP0 : ∀ t : inp.K e₀, evalBivar inp.P_shift0_num t u_z = 0 := fun t => by
        have hnum : inp.P_shift0_num = (-(X - 1) : (inp.K₀[X])[X]) := rfl
        rw [hnum, evalBivar, Polynomial.eval₂_neg, Polynomial.eval₂_sub, Polynomial.eval₂_X,
            Polynomial.eval₂_one, hu1, sub_self, neg_zero]
      rw [hevP0, zero_mul]
    · rfl
  subst hz1
  refine ⟨u_z, ?_, hu_int, fun hne => ?_⟩
  · have htr : inp.t_ref = 0 := rfl
    have ht1 : algebraMap inp.K₀ (inp.K e₀) inp.t_ref + ((1 : Fin 2).1 : inp.K e₀) * inp.pi e₀ = inp.pi e₀ := by
      rw [htr, map_zero, zero_add]
      change ((1 : ℕ) : inp.K e₀) * inp.pi e₀ = inp.pi e₀
      rw [Nat.cast_one, one_mul]
    rw [ht1] at hH_eq
    exact sub_eq_zero.mp hH_eq
  · have hur : algebraMap inp.K₀ (inp.K e₀) inp.u_ref = 1 := by
      change algebraMap inp.K₀ (inp.K e₀) (1 : inp.K₀) = 1
      exact map_one _
    rw [← hur] at hne ⊢
    exact hdu hne

end RationalSpecWitnessesPartE

end IntegralMTBrauer
