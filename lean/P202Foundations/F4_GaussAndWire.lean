-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import Mathlib.Analysis.Normed.Field.Ultra
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Data.ZMod.Basic
public import Mathlib.FieldTheory.RatFunc.Basic
public import Mathlib.NumberTheory.Padics.PadicNumbers
public import Mathlib.RingTheory.Polynomial.GaussNorm
public import Mathlib.Topology.UniformSpace.Completion

@[expose] public noncomputable section

/-!
# F4: Gauss-Valuation Function Field `F` and Mixed-Level Wire `A = (Λ / 2^{a+b} ℓ Λ)²`

Honest mathematical definitions matching version 2 of the paper (Sections 3.1–3.2 & 4.1):
- `unitGaussNorm`: unit Gauss norm on `Polynomial K` for a non-archimedean normed field `K`
  (wrapping Mathlib's `Polynomial.gaussNorm` at `c = 1`, `v(p) = 1`).
- `MixedWire n a b ℓ`: the concrete finite abelian group `(ℤ / 2^{a+b}ℓ ℤ)^n × (ℤ / 2^{a+b}ℓ ℤ)^n`
  with its signed pairing `(x, y) ↦ ∑ (x₁ y₁ - x₂ y₂)` (Section 3.2) and the canonical
  coprime embeddings `Δ` (`ℓ`-torsion) and `R` (`2^s`-torsion), **proved** to satisfy
  `Δ ⊓ R = ⊥` for every odd prime `ℓ`.
- Concrete compiled witnesses for both the unit Gauss norm at `p = 3` and the split mixed wire
  at `n = 1, a = 1, b = 1, s = 1, ℓ = 3`.
-/

namespace P202Foundations

/-! ## 1. Unit Gauss norm on `K[T]` -/

/-- The `AbsoluteValue` associated to a `NormedField K`, bundled as a `FunLike` for
Mathlib's `Polynomial.gaussNorm`. -/
def normedFieldAbsVal (K : Type*) [NormedField K] : AbsoluteValue K ℝ where
  toFun x := ‖x‖
  map_mul' := norm_mul
  nonneg' := norm_nonneg
  eq_zero' := fun _ => norm_eq_zero
  add_le' := norm_add_le

/-- The unit Gauss norm on `Polynomial K` over a normed field `K` (evaluating Mathlib's
`Polynomial.gaussNorm` at `c = 1`, where `|∑ a_i T^i| = max_i |a_i|`). -/
def unitGaussNorm {K : Type*} [NormedField K] (p : Polynomial K) : ℝ :=
  p.gaussNorm (normedFieldAbsVal K) 1

lemma unitGaussNorm_X {K : Type*} [NormedField K] :
    unitGaussNorm (Polynomial.X : Polynomial K) = 1 := by
  simp [unitGaussNorm, Polynomial.gaussNorm, normedFieldAbsVal]

lemma unitGaussNorm_C {K : Type*} [NormedField K] (a : K) :
    unitGaussNorm (Polynomial.C a) = ‖a‖ := by
  by_cases ha : a = 0
  · subst ha; simp [unitGaussNorm, Polynomial.gaussNorm]
  · simp [unitGaussNorm, Polynomial.gaussNorm, Polynomial.support_C ha, normedFieldAbsVal]

/-- Witness: over `ℚ_[3]`, the unit Gauss norm satisfies `‖T‖_G = 1` and `‖3‖_G = 1/3`. -/
theorem witness_gaussNorm_padic3 :
    unitGaussNorm (Polynomial.X : Polynomial ℚ_[3]) = 1 ∧
    unitGaussNorm (Polynomial.C (3 : ℚ_[3])) = (3 : ℝ)⁻¹ := by
  refine ⟨unitGaussNorm_X, ?_⟩
  rw [unitGaussNorm_C]
  have h3 : (3 : ℚ_[3]) = ((3 : ℕ) : ℚ_[3]) := by norm_num
  rw [h3, Padic.norm_p]
  norm_num

/-! ## 1b. Extension of the Gauss norm to `RatFunc K`, completion `F = \widehat{K(T)}`, and different -/

lemma normedFieldAbsVal_isNonarchimedean (K : Type*) [NormedField K] [IsUltrametricDist K] :
    IsNonarchimedean (normedFieldAbsVal K) := fun x y =>
  IsUltrametricDist.norm_add_le_max x y

lemma unitGaussNorm_mul {K : Type*} [NormedField K] [IsUltrametricDist K] (p q : Polynomial K) :
    unitGaussNorm (p * q) = unitGaussNorm p * unitGaussNorm q :=
  Polynomial.gaussNorm_mul (normedFieldAbsVal_isNonarchimedean K) zero_lt_one p q

lemma unitGaussNorm_eq_zero_iff {K : Type*} [NormedField K] (p : Polynomial K) :
    unitGaussNorm p = 0 ↔ p = 0 :=
  Polynomial.gaussNorm_eq_zero_iff (normedFieldAbsVal K) p
    (fun _ hx => (AbsoluteValue.eq_zero _).mp hx) zero_lt_one

lemma unitGaussNorm_nonneg {K : Type*} [NormedField K] (p : Polynomial K) :
    0 ≤ unitGaussNorm p :=
  Polynomial.gaussNorm_nonneg (normedFieldAbsVal K) p zero_le_one

lemma unitGaussNorm_add_le_max {K : Type*} [NormedField K] [IsUltrametricDist K]
    (p q : Polynomial K) :
    unitGaussNorm (p + q) ≤ max (unitGaussNorm p) (unitGaussNorm q) :=
  Polynomial.isNonarchimedean_gaussNorm (normedFieldAbsVal K)
    (normedFieldAbsVal_isNonarchimedean K) zero_le_one p q

/-- The unit Gauss absolute value on `K[T]` for any non-archimedean normed field `K`. -/
def unitGaussAbsVal (K : Type*) [NormedField K] [IsUltrametricDist K] :
    AbsoluteValue (Polynomial K) ℝ where
  toFun := unitGaussNorm
  map_mul' := unitGaussNorm_mul
  nonneg' := unitGaussNorm_nonneg
  eq_zero' := unitGaussNorm_eq_zero_iff
  add_le' p q :=
    (unitGaussNorm_add_le_max p q).trans (max_le (le_add_of_nonneg_right (unitGaussNorm_nonneg q))
      (le_add_of_nonneg_left (unitGaussNorm_nonneg p)))

/-- The unit Gauss norm on the rational function field `K(T) = RatFunc K`:
`|p / q|_G = |p|_G / |q|_G`. -/
def ratFuncGaussNorm {K : Type*} [NormedField K] (x : RatFunc K) : ℝ :=
  unitGaussNorm x.num / unitGaussNorm x.denom

lemma ratFuncGaussNorm_div {K : Type*} [NormedField K] [IsUltrametricDist K]
    (p q : Polynomial K) (hq : q ≠ 0) :
    ratFuncGaussNorm (algebraMap (Polynomial K) (RatFunc K) p /
      algebraMap (Polynomial K) (RatFunc K) q) = unitGaussNorm p / unitGaussNorm q := by
  set x := algebraMap (Polynomial K) (RatFunc K) p / algebraMap (Polynomial K) (RatFunc K) q
  have hq0 : algebraMap (Polynomial K) (RatFunc K) q ≠ 0 := by
    intro h; exact hq (RatFunc.algebraMap_injective K (h.trans (map_zero _).symm))
  have hden0 : algebraMap (Polynomial K) (RatFunc K) x.denom ≠ 0 := by
    intro h; exact RatFunc.denom_ne_zero x (RatFunc.algebraMap_injective K (h.trans (map_zero _).symm))
  have hrel : algebraMap (Polynomial K) (RatFunc K) x.num /
      algebraMap (Polynomial K) (RatFunc K) x.denom =
      algebraMap (Polynomial K) (RatFunc K) p / algebraMap (Polynomial K) (RatFunc K) q :=
    RatFunc.num_div_denom x
  have hcross_rf : algebraMap (Polynomial K) (RatFunc K) (x.num * q) =
      algebraMap (Polynomial K) (RatFunc K) (p * x.denom) := by
    rw [map_mul, map_mul]
    exact (div_eq_div_iff hden0 hq0).mp hrel
  have hcross : x.num * q = p * x.denom := RatFunc.algebraMap_injective K hcross_rf
  have hmul := congrArg unitGaussNorm hcross
  rw [unitGaussNorm_mul, unitGaussNorm_mul] at hmul
  have hnq : unitGaussNorm q ≠ 0 := fun h => hq ((unitGaussNorm_eq_zero_iff q).mp h)
  have hnd : unitGaussNorm x.denom ≠ 0 :=
    fun h => RatFunc.denom_ne_zero x ((unitGaussNorm_eq_zero_iff x.denom).mp h)
  exact (div_eq_div_iff hnd hnq).mpr hmul

lemma ratFuncGaussNorm_isNonarchimedean {K : Type*} [NormedField K] [IsUltrametricDist K]
    (x y : RatFunc K) :
    ratFuncGaussNorm (x + y) ≤ max (ratFuncGaussNorm x) (ratFuncGaussNorm y) := by
  have hx := RatFunc.num_div_denom x
  have hy := RatFunc.num_div_denom y
  have hdx : x.denom ≠ 0 := RatFunc.denom_ne_zero x
  have hdy : y.denom ≠ 0 := RatFunc.denom_ne_zero y
  have hdx0 : algebraMap (Polynomial K) (RatFunc K) x.denom ≠ 0 :=
    fun h => hdx (RatFunc.algebraMap_injective K (h.trans (map_zero _).symm))
  have hdy0 : algebraMap (Polynomial K) (RatFunc K) y.denom ≠ 0 :=
    fun h => hdy (RatFunc.algebraMap_injective K (h.trans (map_zero _).symm))
  have hsum : x + y =
      algebraMap (Polynomial K) (RatFunc K) (x.num * y.denom + y.num * x.denom) /
        algebraMap (Polynomial K) (RatFunc K) (x.denom * y.denom) := by
    nth_rw 1 [← hx, ← hy]
    rw [div_add_div _ _ hdx0 hdy0, map_add, map_mul, map_mul, map_mul, mul_comm (algebraMap _ _ x.denom)]
  rw [hsum, ratFuncGaussNorm_div _ _ (mul_ne_zero hdx hdy), unitGaussNorm_mul]
  have hpx : 0 < unitGaussNorm x.denom :=
    lt_of_le_of_ne (unitGaussNorm_nonneg _) (Ne.symm fun h => hdx ((unitGaussNorm_eq_zero_iff _).mp h))
  have hpy : 0 < unitGaussNorm y.denom :=
    lt_of_le_of_ne (unitGaussNorm_nonneg _) (Ne.symm fun h => hdy ((unitGaussNorm_eq_zero_iff _).mp h))
  have hle : unitGaussNorm (x.num * y.denom + y.num * x.denom) ≤
      max (unitGaussNorm x.num * unitGaussNorm y.denom) (unitGaussNorm y.num * unitGaussNorm x.denom) := by
    simpa [unitGaussNorm_mul] using unitGaussNorm_add_le_max (x.num * y.denom) (y.num * x.denom)
  have hdiv : unitGaussNorm (x.num * y.denom + y.num * x.denom) /
      (unitGaussNorm x.denom * unitGaussNorm y.denom) ≤
      max (unitGaussNorm x.num * unitGaussNorm y.denom) (unitGaussNorm y.num * unitGaussNorm x.denom) /
        (unitGaussNorm x.denom * unitGaussNorm y.denom) :=
    div_le_div_of_nonneg_right hle (mul_pos hpx hpy).le
  refine hdiv.trans ?_
  rw [div_le_iff₀ (mul_pos hpx hpy)]
  apply max_le
  · calc
      unitGaussNorm x.num * unitGaussNorm y.denom
          = ratFuncGaussNorm x * (unitGaussNorm x.denom * unitGaussNorm y.denom) := by
            unfold ratFuncGaussNorm; field_simp [hpx.ne']
      _ ≤ max (ratFuncGaussNorm x) (ratFuncGaussNorm y) * (unitGaussNorm x.denom * unitGaussNorm y.denom) :=
            mul_le_mul_of_nonneg_right (le_max_left _ _) (mul_pos hpx hpy).le
  · calc
      unitGaussNorm y.num * unitGaussNorm x.denom
          = ratFuncGaussNorm y * (unitGaussNorm x.denom * unitGaussNorm y.denom) := by
            unfold ratFuncGaussNorm; field_simp [hpy.ne']
      _ ≤ max (ratFuncGaussNorm x) (ratFuncGaussNorm y) * (unitGaussNorm x.denom * unitGaussNorm y.denom) :=
            mul_le_mul_of_nonneg_right (le_max_right _ _) (mul_pos hpx hpy).le

/-- The non-archimedean unit Gauss absolute value on `RatFunc K`. -/
def ratFuncGaussAbsVal (K : Type*) [NormedField K] [IsUltrametricDist K] :
    AbsoluteValue (RatFunc K) ℝ where
  toFun := ratFuncGaussNorm
  map_mul' x y := by
    have hx := RatFunc.num_div_denom x
    have hy := RatFunc.num_div_denom y
    have hdx : x.denom ≠ 0 := RatFunc.denom_ne_zero x
    have hdy : y.denom ≠ 0 := RatFunc.denom_ne_zero y
    have hprod : x * y =
        algebraMap (Polynomial K) (RatFunc K) (x.num * y.num) /
          algebraMap (Polynomial K) (RatFunc K) (x.denom * y.denom) := by
      nth_rw 1 [← hx, ← hy]
      rw [map_mul, map_mul, div_mul_div_comm]
    rw [hprod, ratFuncGaussNorm_div _ _ (mul_ne_zero hdx hdy), unitGaussNorm_mul, unitGaussNorm_mul]
    exact (div_mul_div_comm _ _ _ _).symm
  nonneg' x := div_nonneg (unitGaussNorm_nonneg _) (unitGaussNorm_nonneg _)
  eq_zero' x := by
    change unitGaussNorm x.num / unitGaussNorm x.denom = 0 ↔ x = 0
    have hnd : unitGaussNorm x.denom ≠ 0 :=
      fun h => RatFunc.denom_ne_zero x ((unitGaussNorm_eq_zero_iff x.denom).mp h)
    rw [div_eq_zero_iff, or_iff_left hnd, unitGaussNorm_eq_zero_iff, RatFunc.num_eq_zero_iff]
  add_le' x y :=
    (ratFuncGaussNorm_isNonarchimedean x y).trans (max_le
      (le_add_of_nonneg_right (div_nonneg (unitGaussNorm_nonneg _) (unitGaussNorm_nonneg _)))
      (le_add_of_nonneg_left (div_nonneg (unitGaussNorm_nonneg _) (unitGaussNorm_nonneg _))))

/-- `RatFunc K` equipped with the unit Gauss `NormedField` structure (`IsUltrametricDist`). -/
def WithGaussNorm (K : Type*) [NormedField K] [IsUltrametricDist K] : Type _ := RatFunc K

instance {K : Type*} [NormedField K] [IsUltrametricDist K] : Field (WithGaussNorm K) :=
  inferInstanceAs (Field (RatFunc K))

instance {K : Type*} [NormedField K] [IsUltrametricDist K] : NormedField (WithGaussNorm K) :=
  let v : AbsoluteValue (WithGaussNorm K) ℝ := ratFuncGaussAbsVal K
  { toField := inferInstanceAs (Field (RatFunc K))
    norm := fun x => v x
    dist := fun x y => v (x - y)
    edist := fun x y => ENNReal.ofReal (v (x - y))
    dist_self := fun x => by rw [sub_self]; exact v.map_zero
    dist_comm := fun x y => v.map_sub x y
    dist_triangle := fun x y z => by
      have h : x - z = (x - y) + (y - z) := by abel
      rw [h]; exact v.add_le _ _
    edist_dist := fun _ _ => rfl
    eq_of_dist_eq_zero := fun {x y} h => sub_eq_zero.mp ((v.eq_zero).mp h)
    dist_eq := fun x y => by rw [v.map_sub x y, sub_eq_add_neg, add_comm]
    norm_mul := fun x y => v.map_mul x y }

instance {K : Type*} [NormedField K] [IsUltrametricDist K] : IsUltrametricDist (WithGaussNorm K) :=
  IsUltrametricDist.isUltrametricDist_of_isNonarchimedean_norm fun x y =>
    ratFuncGaussNorm_isNonarchimedean (x : RatFunc K) (y : RatFunc K)

/-- The complete Gauss-valuation function field `F = \widehat{K(T)}` (for `K = ℂ_p`, this is
the Berkovich Type II Gauss field `F = \widehat{\mathbf{C}_p(T)}` of Section 3.1). -/
abbrev GaussFunctionField (K : Type*) [NormedField K] [IsUltrametricDist K] : Type _ :=
  UniformSpace.Completion (WithGaussNorm K)

/-- Additive Gauss valuation `v_p(x) = -log |x|_G / log p` normalized with `v_p(p) = 1`. -/
def gaussValuation {K : Type*} [NormedField K] [IsUltrametricDist K] (p : ℕ)
    (x : WithGaussNorm K) : ℝ := by
  classical
  exact if x = 0 then 0 else -Real.log ‖x‖ / Real.log (p : ℝ)

/-- Different exponent `D(L/F) = v(P'(α))` for a monogenic/shifted-Eisenstein extension
`L = F(α)` generated by a root `α` of a monic separable integral polynomial `P ∈ 𝒪_F[Y]`
(Lemma 3.1). -/
def monogenicDifferentExponent {F L : Type*} [CommRing F] [CommRing L] [Algebra F L]
    (v : L → ℝ) (P : Polynomial F) (α : L) : ℝ :=
  v (Polynomial.aeval α P.derivative)

/-- Witness: in `RatFunc ℚ_[3]`, `|T / (T + 3)|_G = 1` and `|3 / T|_G = 1/3`. -/
theorem witness_ratFuncGauss_padic3 :
    ratFuncGaussAbsVal ℚ_[3]
      (algebraMap (Polynomial ℚ_[3]) (RatFunc ℚ_[3]) Polynomial.X /
        algebraMap (Polynomial ℚ_[3]) (RatFunc ℚ_[3]) (Polynomial.X + Polynomial.C (3 : ℚ_[3]))) = 1 ∧
    ratFuncGaussAbsVal ℚ_[3]
      (algebraMap (Polynomial ℚ_[3]) (RatFunc ℚ_[3]) (Polynomial.C (3 : ℚ_[3])) /
        algebraMap (Polynomial ℚ_[3]) (RatFunc ℚ_[3]) Polynomial.X) = (3 : ℝ)⁻¹ := by
  have h3norm : ‖(3 : ℚ_[3])‖ = (3 : ℝ)⁻¹ := by
    have h3 : (3 : ℚ_[3]) = ((3 : ℕ) : ℚ_[3]) := by norm_num
    rw [h3, Padic.norm_p]; norm_num
  have hX3 : unitGaussNorm ((Polynomial.X + Polynomial.C (3 : ℚ_[3])) : Polynomial ℚ_[3]) = 1 := by
    apply le_antisymm
    · refine (unitGaussNorm_add_le_max _ _).trans (max_le ?_ ?_)
      · rw [unitGaussNorm_X]
      · rw [unitGaussNorm_C, h3norm]; norm_num
    · have h1 := Polynomial.le_gaussNorm (normedFieldAbsVal ℚ_[3]) (Polynomial.X + Polynomial.C (3 : ℚ_[3]))
        zero_le_one 1
      have hc : (Polynomial.X + Polynomial.C (3 : ℚ_[3])).coeff 1 = 1 := by simp
      simpa [unitGaussNorm, hc, normedFieldAbsVal] using h1
  have hX3_ne : (Polynomial.X + Polynomial.C (3 : ℚ_[3]) : Polynomial ℚ_[3]) ≠ 0 := by
    intro h0
    have := congrArg unitGaussNorm h0
    rw [hX3, show unitGaussNorm (0 : Polynomial ℚ_[3]) = 0 from Polynomial.gaussNorm_zero _ _] at this
    norm_num at this
  have hX_ne : (Polynomial.X : Polynomial ℚ_[3]) ≠ 0 := Polynomial.X_ne_zero
  refine ⟨?_, ?_⟩
  · change ratFuncGaussNorm _ = 1
    rw [ratFuncGaussNorm_div _ _ hX3_ne, unitGaussNorm_X, hX3, div_one]
  · change ratFuncGaussNorm _ = (3 : ℝ)⁻¹
    rw [ratFuncGaussNorm_div _ _ hX_ne, unitGaussNorm_C, unitGaussNorm_X, h3norm, div_one]

/-! ## 2. Mixed-level wire `A = (Λ / N Λ)⊕²`, signed pairing, and coprime subgroup splitting -/

/-- The mixed-level wire `A = (Λ / N Λ)^2` with `N = 2^{a+b} ℓ` and rank `n`
(Sections 3.2 & 4.1). -/
abbrev MixedWire (n a b ℓ : ℕ) : Type :=
  (Fin n → ZMod (2 ^ (a + b) * ℓ)) × (Fin n → ZMod (2 ^ (a + b) * ℓ))

/-- The signed pairing on the mixed wire `A`, with the minus sign on the imaginary (second) copy
(Section 3.2: "The pairing has the minus sign on the imaginary coordinate."). -/
def signedWirePairing {n a b ℓ : ℕ} (x y : MixedWire n a b ℓ) : ZMod (2 ^ (a + b) * ℓ) :=
  ∑ i : Fin n, (x.1 i * y.1 i - x.2 i * y.2 i)

/-- The `ℓ`-torsion subgroup `Δ_max = (N / ℓ) A = 2^{a+b} A ≤ MixedWire n a b ℓ`. -/
def wireEllTorsion (n a b ℓ : ℕ) : AddSubgroup (MixedWire n a b ℓ) where
  carrier := { x | ℓ • x = 0 }
  zero_mem' := smul_zero ℓ
  add_mem' := fun {x y} hx hy => by
    change ℓ • (x + y) = 0
    rw [smul_add, hx, hy, add_zero]
  neg_mem' := fun {x} hx => by
    change ℓ • (-x) = 0
    rw [smul_neg, hx, neg_zero]

/-- The `2^s`-torsion subgroup `R_max = (N / 2^s) A ≤ MixedWire n a b ℓ` (for `s ≤ a + b`). -/
def wireTwoPowerTorsion (n a b ℓ s : ℕ) : AddSubgroup (MixedWire n a b ℓ) where
  carrier := { x | (2 ^ s) • x = 0 }
  zero_mem' := smul_zero (2 ^ s)
  add_mem' := fun {x y} hx hy => by
    change (2 ^ s) • (x + y) = 0
    rw [smul_add, hx, hy, add_zero]
  neg_mem' := fun {x} hx => by
    change (2 ^ s) • (-x) = 0
    rw [smul_neg, hx, neg_zero]

/-- For any odd prime `ℓ` and any subgroups `Δ ≤ wireEllTorsion` and `R ≤ wireTwoPowerTorsion`,
their intersection is trivial (`Δ ⊓ R = ⊥`), yielding the split exact sequence
`0 → Δ → Δ + R → q(R) → 0` of Lemma 4.1 (`lem:stable-kernel`). -/
theorem wire_ell_inf_twoPower_eq_bot {n a b ℓ s : ℕ} [Fact ℓ.Prime] (hℓ : ℓ ≠ 2)
    (Δ : AddSubgroup (MixedWire n a b ℓ)) (hΔ : Δ ≤ wireEllTorsion n a b ℓ)
    (R : AddSubgroup (MixedWire n a b ℓ)) (hR : R ≤ wireTwoPowerTorsion n a b ℓ s) :
    Δ ⊓ R = ⊥ := by
  rw [eq_bot_iff]
  intro x hx
  have h1 : ℓ • x = 0 := hΔ hx.1
  have h2 : (2 ^ s) • x = 0 := hR hx.2
  have hcop : Nat.Coprime ℓ (2 ^ s) :=
    ((Fact.out : ℓ.Prime).coprime_iff_not_dvd.mpr fun hdvd =>
      hℓ (Nat.prime_dvd_prime_iff_eq (Fact.out : ℓ.Prime) Nat.prime_two |>.mp hdvd)).pow_right s
  have hbez : (1 : ℤ) = (ℓ : ℤ) * Nat.gcdA ℓ (2 ^ s) + ((2 ^ s : ℕ) : ℤ) * Nat.gcdB ℓ (2 ^ s) := by
    have h := Nat.gcd_eq_gcd_ab ℓ (2 ^ s)
    rw [hcop.gcd_eq_one] at h
    exact_mod_cast h
  have hz1 : (ℓ : ℤ) • x = 0 := by rw [natCast_zsmul]; exact h1
  have hz2 : ((2 ^ s : ℕ) : ℤ) • x = 0 := by rw [natCast_zsmul]; exact h2
  have h1x : (1 : ℤ) • x = 0 := by
    calc
      (1 : ℤ) • x = ((ℓ : ℤ) * Nat.gcdA ℓ (2 ^ s) + ((2 ^ s : ℕ) : ℤ) * Nat.gcdB ℓ (2 ^ s)) • x := by
        rw [← hbez]
      _ = (Nat.gcdA ℓ (2 ^ s) * (ℓ : ℤ)) • x + (Nat.gcdB ℓ (2 ^ s) * ((2 ^ s : ℕ) : ℤ)) • x := by
        rw [add_smul, mul_comm (ℓ : ℤ), mul_comm ((2 ^ s : ℕ) : ℤ)]
      _ = Nat.gcdA ℓ (2 ^ s) • ((ℓ : ℤ) • x) + Nat.gcdB ℓ (2 ^ s) • (((2 ^ s : ℕ) : ℤ) • x) := by
        rw [mul_smul, mul_smul]
      _ = 0 := by rw [hz1, hz2, smul_zero, smul_zero, add_zero]
  simpa using h1x

/-- Concrete witness: `MixedWire 1 1 1 3` (`N = 12`) has nontrivial `3`-torsion (`4 ∈ ZMod 12`)
and nontrivial `2`-torsion (`6 ∈ ZMod 12`) with `Δ ⊓ R = ⊥`. -/
theorem witness_mixedWire_split :
    wireEllTorsion 1 1 1 3 ⊓ wireTwoPowerTorsion 1 1 1 3 1 = ⊥ ∧
    ((fun _ : Fin 1 => (4 : ZMod (2 ^ (1 + 1) * 3))), (fun _ => 0)) ∈ wireEllTorsion 1 1 1 3 ∧
    ((fun _ : Fin 1 => (6 : ZMod (2 ^ (1 + 1) * 3))), (fun _ => 0)) ∈ wireTwoPowerTorsion 1 1 1 3 1 := by
  have : Fact (Nat.Prime 3) := ⟨by decide⟩
  refine ⟨wire_ell_inf_twoPower_eq_bot (by decide) _ le_rfl _ le_rfl, ?_, ?_⟩
  · change 3 • ((fun _ : Fin 1 => (4 : ZMod 12)), (fun _ => 0)) = 0
    ext i <;> fin_cases i <;> decide
  · change (2 ^ 1) • ((fun _ : Fin 1 => (6 : ZMod 12)), (fun _ => 0)) = 0
    ext i <;> fin_cases i <;> decide

end P202Foundations
