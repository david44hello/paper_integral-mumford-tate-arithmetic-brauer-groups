-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import IntegralMTBrauer.Defs.RadiusAndDifferent
public import Mathlib.Algebra.Polynomial.Taylor
public import Mathlib.Algebra.Polynomial.Div
public import Mathlib.Algebra.Polynomial.AlgebraMap
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.LinearAlgebra.FiniteDimensional.Defs
public import Mathlib.NumberTheory.Padics.PadicNumbers
public import Mathlib.RingTheory.AdjoinRoot
public import Mathlib.RingTheory.Localization.Away.Basic
public import Mathlib.RingTheory.Polynomial.GaussNorm

@[expose] public section

namespace IntegralMTBrauer

open Polynomial

/-! ## Pure Definitions for Section 3.1 Polynomial & Eisenstein Specialization (`v1` lines 294--432)

Zero project proof imports: exposes `AdditiveValuation`, `FieldAdditiveValuation`,
`HasCoeffValGe`, `HasMinCoeffVal`, `IsIntegralPoly`, `IsEisensteinShifted`, and
`GaussFieldPolySpecInput` cleanly for `Defs/C97Interfaces.lean`, `Paper/Statements.lean`, and
`comparator/Challenge.lean`. -/

/-- Abstract non-archimedean additive valuation on an additive group `K'`. -/
structure AdditiveValuation (K' : Type*) [AddCommGroup K'] where
  v : K' → ℝ
  hultra : ∀ {x y : K'}, x ≠ 0 → y ≠ 0 → x + y ≠ 0 → min (v x) (v y) ≤ v (x + y)
  hneg : ∀ x : K', v (-x) = v x

/-- Multiplicative non-archimedean additive valuation `v : K' → ℝ` on a field `K'`. -/
structure FieldAdditiveValuation (K' : Type*) [Field K'] extends AdditiveValuation K' where
  hmul : ∀ {x y : K'}, x ≠ 0 → y ≠ 0 → v (x * y) = v x + v y
  hone : v 1 = 0

namespace FieldAdditiveValuation

variable {K' : Type*} [Field K'] (val : FieldAdditiveValuation K')

/-- Integrality predicate `x ∈ 𝒪_{K'}` (`x ≠ 0 → 0 ≤ v x`). -/
def IsIntegral (x : K') : Prop := x ≠ 0 → 0 ≤ val.v x

/-- Sequential Cauchy completeness with respect to `val`: every fast Cauchy sequence
(whose consecutive differences have valuation tending to `+∞`) converges to a limit in `K'`. -/
def IsComplete : Prop :=
  ∀ seq : ℕ → K',
    (∀ B : ℝ, ∃ N : ℕ, ∀ n : ℕ, N ≤ n → seq (n + 1) ≠ seq n → B ≤ val.v (seq (n + 1) - seq n)) →
    ∃ L : K', ∀ B : ℝ, ∃ N : ℕ, ∀ n : ℕ, N ≤ n → L ≠ seq n → B ≤ val.v (L - seq n)

end FieldAdditiveValuation

/-- Power-series convergence predicate `∑_{k=0}^∞ a_k t^k = L` in `(K', val)` (pure definition,
zero proof imports; used by `MarkedTorsorRadiusInputC97` and `C97_KummerPowerSeries`). -/
def IsSeriesLim {K' : Type*} [Field K'] (val : FieldAdditiveValuation K')
    (a : ℕ → K') (t L : K') : Prop :=
  ∀ B : ℝ, ∃ N : ℕ, ∀ n : ℕ, N ≤ n →
    L ≠ (Finset.range (n + 1)).sum (fun k => a k * t ^ k) →
    B ≤ val.v (L - (Finset.range (n + 1)).sum (fun k => a k * t ^ k))

section PolynomialValuationsDefs

variable {K K' : Type*} [Field K] [Field K'] [Algebra K K']
variable (val : FieldAdditiveValuation K')

/-- Every nonzero coefficient of `F : K[X]` has valuation at least `b`. -/
def HasCoeffValGe (F : K[X]) (b : ℝ) : Prop :=
  ∀ i : ℕ, F.coeff i ≠ 0 → b ≤ val.v (algebraMap K K' (F.coeff i))

/-- `F : K[X]` has minimum coefficient valuation exactly `b` (all nonzero coefficients have
valuation `≥ b`, and at least one nonzero coefficient achieves `= b`). -/
def HasMinCoeffVal (F : K[X]) (b : ℝ) : Prop :=
  HasCoeffValGe val F b ∧ ∃ i : ℕ, F.coeff i ≠ 0 ∧ val.v (algebraMap K K' (F.coeff i)) = b

/-- Every coefficient of `F : K[X]` is integral (`HasCoeffValGe val F 0`). -/
def IsIntegralPoly (F : K[X]) : Prop :=
  HasCoeffValGe val F 0

/-- Eisenstein condition on the shifted monic polynomial `Q := Polynomial.taylor c P`:
`P` is monic of degree `q > 0`, `Q.coeff 0` has exact valuation `1 / e_K`, and every intermediate
coefficient `1 ≤ i < q` has valuation `≥ 1 / e_K`. -/
structure IsEisensteinShifted (P : K[X]) (c : K) (q : ℕ) (e_K : ℝ) : Prop where
  hq_pos : 0 < q
  he_K_pos : 0 < e_K
  hP_monic : P.Monic
  hP_deg : P.natDegree = q
  hc_int : val.IsIntegral (algebraMap K K' c)
  hQ0_ne : (Polynomial.taylor c P).coeff 0 ≠ 0
  hQ0_val : val.v (algebraMap K K' ((Polynomial.taylor c P).coeff 0)) = 1 / e_K
  hQi_ge : ∀ i : ℕ, 1 ≤ i → i < q → (Polynomial.taylor c P).coeff i ≠ 0 →
    1 / e_K ≤ val.v (algebraMap K K' ((Polynomial.taylor c P).coeff i))

end PolynomialValuationsDefs

/-- **Actual Polynomial & Eisenstein Specialization Input for Lemma 3.1 (`v1` lines 294--432):**
Replaces all 15 supplied additive/ultrametric/Lipschitz/Hensel/Galois-action fields of
`GaussFieldUltrametricSpecInput` with actual polynomials `P e₀, A e₀ g : (K e₀)[X]`, an actual
complete finite extension `K e₀ / ℚ_[p]` containing `μ_p` with normalized `v(p) = 1`, actual
extension `K' e₀ = K(y')`, and actual `K`-algebra automorphisms `K' e₀ ≃ₐ[K e₀] K' e₀`.
Separates the trivial wild case `wildGroup = ⊥` (`hTrivial_zero`, `v1` line 311) from positive
nilpotency class `1 ≤ s < p` in Abrashkin Theorem 4.5 (`abr.pdf` p. 26). -/
structure GaussFieldPolySpecInput (n p : ℕ) [Fact p.Prime] (D : ℝ) where
  hD_nonneg : 0 ≤ D
  wildGroup : Subgroup (Matrix.GeneralLinearGroup (Fin n) (ZMod p))
  wildGroup_isPGroup : IsPGroup p wildGroup
  hTrivial_zero : wildGroup = ⊥ → D = 0
  specIndex : ℕ → ℕ
  specUpperBreak : ℕ → ℝ
  hspecIndex_ge : ∀ e₀ : ℕ, 0 < e₀ → e₀ ≤ specIndex e₀
  precM : ℕ → ℝ
  hprecM : ∀ e₀, 0 < e₀ → 3 * D + 5 < precM e₀
  /-- Actual base field `K e₀` (a genuine finite extension of `ℚ_[p]` containing `μ_p`, with
  normalized valuation `v(p) = 1` so `specIndex e₀` is the actual absolute ramification index
  needed for Abrashkin Theorem 4.5, `v1` lines 352 & 405--408) and actual extension field
  `K' e₀ = K(y')`. -/
  K : ℕ → Type
  instFieldK : ∀ e₀, Field (K e₀)
  instAlgQp : ∀ e₀, let _ := instFieldK e₀; Algebra ℚ_[p] (K e₀)
  instFinDimQp : ∀ e₀, let _ := instFieldK e₀; let _ := instAlgQp e₀; FiniteDimensional ℚ_[p] (K e₀)
  K' : ℕ → Type
  instFieldK' : ∀ e₀, Field (K' e₀)
  instAlgK : ∀ e₀, let _ := instFieldK e₀; let _ := instFieldK' e₀; Algebra (K e₀) (K' e₀)
  val : ∀ e₀, let _ := instFieldK' e₀; FieldAdditiveValuation (K' e₀)
  hComplete : ∀ e₀, 0 < e₀ → let _ := instFieldK' e₀; (val e₀).IsComplete
  /-- Normalized valuation `v(p) = 1` (`v1` line 286), preventing artificial rescaling of
  `specIndex e₀` and tying `specIndex e₀` to the genuine absolute ramification index of `K e₀ / ℚ_p`. -/
  hv_p_eq_one : ∀ e₀, 0 < e₀ → let _ := instFieldK' e₀; (val e₀).v (p : K' e₀) = 1
  /-- Presence of primitive `p`-th roots of unity `μ_p ⊂ K e₀` (`v1` lines 352 & 405). -/
  hmu_p : ∀ e₀, 0 < e₀ → let _ := instFieldK e₀; ∃ ζ : K e₀, ζ ≠ 1 ∧ ζ ^ p = 1
  hBaseLattice : ∀ e₀, 0 < e₀ →
    let _ := instFieldK e₀; let _ := instFieldK' e₀; let _ := instAlgK e₀
    ∀ a : K e₀, a ≠ 0 →
      ∃ k : ℤ, (val e₀).v (algebraMap (K e₀) (K' e₀) a) = (k : ℝ) / (specIndex e₀ : ℝ)
  /-- Actual monic specialized polynomial `P e₀ : (K e₀)[X]` of degree `q = |wildGroup|`,
  Eisenstein after translation by integral `c e₀ : K e₀`, with root `y' e₀ : K' e₀` generating
  `K' e₀ = K(y')`. -/
  P : ∀ e₀, let _ := instFieldK e₀; (K e₀)[X]
  c : ∀ e₀, K e₀
  y' : ∀ e₀, K' e₀
  hP_eisenstein : ∀ e₀, 0 < e₀ →
    let _ := instFieldK e₀; let _ := instFieldK' e₀; let _ := instAlgK e₀
    IsEisensteinShifted (val e₀) (P e₀) (c e₀) (Nat.card wildGroup) (specIndex e₀ : ℝ)
  hy'_root : ∀ e₀, 0 < e₀ →
    let _ := instFieldK e₀; let _ := instFieldK' e₀; let _ := instAlgK e₀
    aeval (y' e₀) (P e₀) = 0
  hadjoin_top : ∀ e₀, 0 < e₀ →
    let _ := instFieldK e₀; let _ := instFieldK' e₀; let _ := instAlgK e₀
    Algebra.adjoin (K e₀) ({y' e₀} : Set (K' e₀)) = ⊤
  /-- Actual integral approximate Galois polynomials `A e₀ g : (K e₀)[X]` (`deg < |J|`, with
  `aeval (y' e₀) (A e₀ 1) = y' e₀`, i.e. `X %ₘ P`), retaining derivative minimum `D`, difference
  minimum `≤ D`, and `mod P` congruences `> precM e₀` from the Gauss-norm approximation
  (`v1` lines 328--374). -/
  A : ∀ e₀, wildGroup → let _ := instFieldK e₀; (K e₀)[X]
  hA_one : ∀ e₀, 0 < e₀ →
    let _ := instFieldK e₀; let _ := instFieldK' e₀; let _ := instAlgK e₀
    aeval (y' e₀) (A e₀ 1) = y' e₀
  hA_deg : ∀ e₀ (g : wildGroup), 0 < e₀ →
    let _ := instFieldK e₀; (A e₀ g).natDegree < Nat.card wildGroup
  hA_int : ∀ e₀ (g : wildGroup), 0 < e₀ →
    let _ := instFieldK e₀; let _ := instFieldK' e₀; let _ := instAlgK e₀
    IsIntegralPoly (val e₀) (A e₀ g)
  hP_deriv_min : ∀ e₀, 0 < e₀ →
    let _ := instFieldK e₀; let _ := instFieldK' e₀; let _ := instAlgK e₀
    HasMinCoeffVal (val e₀) (P e₀).derivative D
  hP_deriv_comp_min : ∀ e₀ (g : wildGroup), 0 < e₀ →
    let _ := instFieldK e₀; let _ := instFieldK' e₀; let _ := instAlgK e₀
    HasMinCoeffVal (val e₀) (((P e₀).derivative.comp (A e₀ g)) %ₘ (P e₀)) D
  hP_comp_rem : ∀ e₀ (g : wildGroup), 0 < e₀ →
    let _ := instFieldK e₀; let _ := instFieldK' e₀; let _ := instAlgK e₀
    ∀ i, (((P e₀).comp (A e₀ g)) %ₘ (P e₀)).coeff i ≠ 0 →
      precM e₀ < (val e₀).v (algebraMap (K e₀) (K' e₀) ((((P e₀).comp (A e₀ g)) %ₘ (P e₀)).coeff i))
  hA_comp_rem : ∀ e₀ (g h : wildGroup), 0 < e₀ →
    let _ := instFieldK e₀; let _ := instFieldK' e₀; let _ := instAlgK e₀
    ∀ i, ((((A e₀ g).comp (A e₀ h) - A e₀ (h * g)) %ₘ (P e₀))).coeff i ≠ 0 →
      precM e₀ < (val e₀).v (algebraMap (K e₀) (K' e₀)
        (((((A e₀ g).comp (A e₀ h) - A e₀ (h * g)) %ₘ (P e₀))).coeff i))
  hA_diff_min : ∀ e₀ (g h : wildGroup), 0 < e₀ → g ≠ h →
    let _ := instFieldK e₀; let _ := instFieldK' e₀; let _ := instAlgK e₀
    ∃ b : ℝ, b ≤ D ∧ HasMinCoeffVal (val e₀) (A e₀ g - A e₀ h) b
  /-- Galois automorphisms of complete local fields preserve the unique extension valuation. -/
  hGal_val_pres : ∀ e₀, 0 < e₀ →
    let _ := instFieldK e₀; let _ := instFieldK' e₀; let _ := instAlgK e₀
    ∀ (σ : K' e₀ ≃ₐ[K e₀] K' e₀) (x : K' e₀), (val e₀).v (σ x) = (val e₀).v x
  /-- Upper-numbering different integral for the actual monogenic derivative `P'(y')`
  (`v1` lines 403--411). -/
  hspec_upper_integral : ∀ e₀ : ℕ, 0 < e₀ →
    let _ := instFieldK e₀; let _ := instFieldK' e₀; let _ := instAlgK e₀
    (val e₀).v (aeval (y' e₀) (P e₀).derivative) ≤
      (1 + specUpperBreak e₀) / (specIndex e₀ : ℝ)
  /-- Abrashkin Theorem 4.5 (`abr.pdf` p. 26, A2 cited local-field bound) invoked ONLY for
  positive nilpotency class `1 ≤ s < p` on the ACTUAL Galois group `K' e₀ ≃ₐ[K e₀] K' e₀`
  (`Gal(K'/K)`). The trivial wild case `wildGroup = ⊥` (`s = 0`) is handled separately via
  `hTrivial_zero : wildGroup = ⊥ → D = 0` (`v1` line 311) without invoking Abrashkin at `s = 0`. -/
  hAbrashkin_on_Gal :
    ∀ (e₀ s : ℕ), 0 < e₀ → 1 ≤ s → s < p →
      let _ := instFieldK e₀; let _ := instFieldK' e₀; let _ := instAlgK e₀
      (∀ τ : K' e₀ ≃ₐ[K e₀] K' e₀, τ ^ p = 1) →
      (⊤ : Subgroup (K' e₀ ≃ₐ[K e₀] K' e₀)).lowerCentralSeries s = ⊥ →
      specUpperBreak e₀ ≤ (specIndex e₀ : ℝ) * (1 + (s : ℝ) / ((p : ℝ) - 1))

/-! ## Pure Definitions for Section 3.1 Gauss-Norm Rational-Sheet Specialization (`v1` lines 328--411)

Zero project proof imports: exposes `FieldAdditiveValuation.toAbsVal`, the localized étale-sheet
ring `SheetLocRing K₀ denomPoly := (Localization.Away denomPoly)[X]`, bivariate evaluation &
differentiation, uniform sheet-ring precision (`HasSheetPolyValGt`) and scaled-residue minima
(`HasSheetMinVal`), and `GaussFieldRationalSpecInput`. -/

/-- Multiplicative nonarchimedean absolute value `x ↦ p^{-val.v x}` (with `0 ↦ 0`) associated to
a `FieldAdditiveValuation K` and a prime `p`. -/
noncomputable def FieldAdditiveValuation.toAbsVal {K : Type*} [Field K] (p : ℕ) [Fact p.Prime]
    (val : FieldAdditiveValuation K) : AbsoluteValue K ℝ where
  toFun x := open Classical in if x = 0 then 0 else (p : ℝ) ^ (-val.v x)
  map_mul' x y := by
    classical
    by_cases hx : x = 0
    · simp [hx]
    · by_cases hy : y = 0
      · simp [hy]
      · have hxy : x * y ≠ 0 := mul_ne_zero hx hy
        have hp_pos : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.mpr (Fact.out : p.Prime).pos
        simp only [hx, hy, hxy, ↓reduceIte]
        rw [val.hmul hx hy, neg_add, Real.rpow_add hp_pos]
  nonneg' x := by
    classical
    by_cases hx : x = 0
    · simp [hx]
    · simp only [hx, ↓reduceIte]
      have hp_pos : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.mpr (Fact.out : p.Prime).pos
      exact (Real.rpow_pos_of_pos hp_pos _).le
  eq_zero' x := by
    classical
    constructor
    · intro hx
      by_contra hne
      simp only [hne, ↓reduceIte] at hx
      have hp_pos : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.mpr (Fact.out : p.Prime).pos
      exact (Real.rpow_pos_of_pos hp_pos _).ne' hx
    · rintro rfl; simp
  add_le' x y := by
    classical
    have hp_pos : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.mpr (Fact.out : p.Prime).pos
    have hp_gt1 : (1 : ℝ) < (p : ℝ) := by exact_mod_cast (Fact.out : p.Prime).one_lt
    by_cases hx : x = 0
    · simp [hx]
    · by_cases hy : y = 0
      · simp [hy]
      · by_cases hxy : x + y = 0
        · simp only [hx, hy, hxy, ↓reduceIte]
          positivity
        · simp only [hx, hy, hxy, ↓reduceIte]
          have hu := val.hultra hx hy hxy
          have hle_max : (p : ℝ) ^ (-val.v (x + y)) ≤
              max ((p : ℝ) ^ (-val.v x)) ((p : ℝ) ^ (-val.v y)) := by
            rcases min_cases (val.v x) (val.v y) with ⟨hmin, _⟩ | ⟨hmin, _⟩
            · rw [hmin] at hu
              exact le_trans (Real.rpow_le_rpow_of_exponent_le hp_gt1.le (neg_le_neg hu))
                (le_max_left _ _)
            · rw [hmin] at hu
              exact le_trans (Real.rpow_le_rpow_of_exponent_le hp_gt1.le (neg_le_neg hu))
                (le_max_right _ _)
          have hpx : 0 ≤ (p : ℝ) ^ (-val.v x) := (Real.rpow_pos_of_pos hp_pos _).le
          have hpy : 0 ≤ (p : ℝ) ^ (-val.v y) := (Real.rpow_pos_of_pos hp_pos _).le
          exact le_trans hle_max (max_le (le_add_of_nonneg_right hpy) (le_add_of_nonneg_left hpx))

section SheetLocRingDefs

/-- Localized étale-sheet ring `K₀[T][1 / denomPoly][U]`, where `T` is the inner polynomial
variable (`K₀[X]`), `denomPoly : K₀[X]` is inverted, and `U` is the outer polynomial variable. -/
abbrev SheetLocRing (K₀ : Type*) [Field K₀] (denomPoly : K₀[X]) : Type _ :=
  (Localization.Away denomPoly)[X]

/-- Canonical ring homomorphism embedding bivariate polynomials `(K₀[T])[U]` into
`SheetLocRing K₀ denomPoly`. -/
noncomputable def bivarToSheet {K₀ : Type*} [Field K₀] (denomPoly : K₀[X]) :
    (K₀[X])[X] →+* SheetLocRing K₀ denomPoly :=
  Polynomial.mapRingHom (algebraMap K₀[X] (Localization.Away denomPoly))

/-- The inverse of `denomPoly` viewed as a constant in `SheetLocRing K₀ denomPoly`. -/
noncomputable def sheetInvDenom {K₀ : Type*} [Field K₀] (denomPoly : K₀[X]) :
    SheetLocRing K₀ denomPoly :=
  Polynomial.C (IsLocalization.Away.invSelf (S := Localization.Away denomPoly) denomPoly)

/-- Canonical scalar embedding `K₀ →+* SheetLocRing K₀ denomPoly`. -/
noncomputable def scalarToSheet {K₀ : Type*} [Field K₀] (denomPoly : K₀[X]) :
    K₀ →+* SheetLocRing K₀ denomPoly :=
  (bivarToSheet denomPoly).comp (Polynomial.C.comp Polynomial.C)

/-- Evaluate a bivariate polynomial `f : (K₀[T])[U]` at `(t, u) : K × K` for any `K₀`-algebra `K`. -/
noncomputable def evalBivar {K₀ K : Type*} [Field K₀] [Field K] [Algebra K₀ K]
    (f : (K₀[X])[X]) (t u : K) : K :=
  f.eval₂ ((Polynomial.eval₂RingHom (algebraMap K₀ K) t)) u

/-- Partial derivative with respect to the inner variable `T` of a bivariate polynomial `f : (K₀[T])[U]`. -/
noncomputable def bivarDerivT {K₀ : Type*} [Field K₀] (f : (K₀[X])[X]) : (K₀[X])[X] :=
  f.sum (fun j p => Polynomial.monomial j p.derivative)

/-- Evaluation ring homomorphism `SheetLocRing K₀ denomPoly →+* K` at any `(t, u) : K × K` where
`denomPoly` does not vanish at `t`. -/
noncomputable def evalSheetHom {K₀ K : Type*} [Field K₀] [Field K] [Algebra K₀ K]
    (denomPoly : K₀[X]) (t u : K)
    (hden : Polynomial.eval₂ (algebraMap K₀ K) t denomPoly ≠ 0) :
    SheetLocRing K₀ denomPoly →+* K :=
  Polynomial.eval₂RingHom
    (IsLocalization.Away.lift (x := denomPoly) (g := Polynomial.eval₂RingHom (algebraMap K₀ K) t)
      (isUnit_iff_ne_zero.mpr hden))
    u

/-- Every `(T, U)`-coefficient of `f : (K₀[T])[U]` is integral in `(K₀, val₀)`. -/
def IsIntegralBivar {K₀ : Type*} [Field K₀] (val₀ : FieldAdditiveValuation K₀)
    (f : (K₀[X])[X]) : Prop :=
  ∀ j i : ℕ, (f.coeff j).coeff i ≠ 0 → 0 ≤ val₀.v ((f.coeff j).coeff i)

/-- Every nonzero `(T, U)`-coefficient of `f : (K₀[T])[U]` has valuation strictly `> M` in `(K₀, val₀)`. -/
def HasBivarCoeffValGt {K₀ : Type*} [Field K₀] (val₀ : FieldAdditiveValuation K₀)
    (f : (K₀[X])[X]) (M : ℝ) : Prop :=
  ∀ j i : ℕ, (f.coeff j).coeff i ≠ 0 → M < val₀.v ((f.coeff j).coeff i)

/-- A sheet element `r : SheetLocRing K₀ denomPoly` is integral over `K₀[T, U][1 / denomPoly]`:
it equals `num / denomPoly^k` with `IsIntegralBivar val₀ num` (`v1` lines 359--361). -/
def IsIntegralSheetElem {K₀ : Type*} [Field K₀] (val₀ : FieldAdditiveValuation K₀)
    (denomPoly : K₀[X]) (r : SheetLocRing K₀ denomPoly) : Prop :=
  ∃ (k : ℕ) (num : (K₀[X])[X]),
    r = bivarToSheet denomPoly num * sheetInvDenom denomPoly ^ k ∧
    IsIntegralBivar val₀ num

/-- Every `Y`-coefficient of `F : (SheetLocRing K₀ denomPoly)[Y]` is integral over `denomPoly`. -/
def IsIntegralSheetPoly {K₀ : Type*} [Field K₀] (val₀ : FieldAdditiveValuation K₀)
    (denomPoly : K₀[X]) (F : (SheetLocRing K₀ denomPoly)[X]) : Prop :=
  ∀ i : ℕ, IsIntegralSheetElem val₀ denomPoly (F.coeff i)

/-- Uniform sheet-ring strict lower bound `> M` modulo `H`: every `Y`-coefficient `r` decomposes
in `SheetLocRing K₀ denomPoly` as `q_H * H + E / denomPoly^k` where EVERY nonzero `(T, U)`-coefficient
of `E` has `val₀.v > M` (preventing pointwise-cancellation counterexamples on perturbed lifts). -/
def HasSheetPolyValGt {K₀ : Type*} [Field K₀] (val₀ : FieldAdditiveValuation K₀)
    (denomPoly : K₀[X]) (H : (K₀[X])[X]) (F : (SheetLocRing K₀ denomPoly)[X]) (M : ℝ) : Prop :=
  ∀ i : ℕ, ∃ (q_H : SheetLocRing K₀ denomPoly) (k : ℕ) (E : (K₀[X])[X]),
    F.coeff i = q_H * bivarToSheet denomPoly H +
      bivarToSheet denomPoly E * sheetInvDenom denomPoly ^ k ∧
    HasBivarCoeffValGt val₀ E M

/-- Uniform sheet-ring minimum `b` at the common residue point `(t_ref, u_ref)` (`v1` lines 352--366):
there exists a normalizing constant `α ∈ K₀` with `val₀.v α = b` such that:
1. every `Y`-coefficient of `F` decomposes modulo `H` as `q_H * H + α * N_i / denomPoly^{k_i}` with
   `IsIntegralBivar val₀ N_i` (giving uniform lower bound `≥ b` at EVERY lift `(t, u)` on `H = 0`),
2. at least one `Y`-coefficient `i₀` has `evalBivar N_{i₀} t_ref u_ref` a unit in `𝒪_{K₀}`
   (`val₀.v = 0`, ensuring the exact minimum `= b` persists at EVERY lift `(t, u) ≡ (t_ref, u_ref)`!). -/
def HasSheetMinVal {K₀ : Type*} [Field K₀] (val₀ : FieldAdditiveValuation K₀)
    (denomPoly : K₀[X]) (H : (K₀[X])[X]) (t_ref u_ref : K₀)
    (F : (SheetLocRing K₀ denomPoly)[X]) (b : ℝ) : Prop :=
  ∃ (α : K₀), α ≠ 0 ∧ val₀.v α = b ∧
    (∀ i : ℕ, ∃ (q_H : SheetLocRing K₀ denomPoly) (k : ℕ) (N : (K₀[X])[X]),
      F.coeff i = q_H * bivarToSheet denomPoly H +
        scalarToSheet denomPoly α * bivarToSheet denomPoly N * sheetInvDenom denomPoly ^ k ∧
      IsIntegralBivar val₀ N) ∧
    (∃ (i₀ : ℕ) (q_H : SheetLocRing K₀ denomPoly) (k : ℕ) (N : (K₀[X])[X]),
      F.coeff i₀ = q_H * bivarToSheet denomPoly H +
        scalarToSheet denomPoly α * bivarToSheet denomPoly N * sheetInvDenom denomPoly ^ k ∧
      IsIntegralBivar val₀ N ∧
      evalBivar N t_ref u_ref ≠ 0 ∧
      val₀.v (evalBivar N t_ref u_ref) = 0)

end SheetLocRingDefs

/-- **Single-Family Gauss-Norm Rational-Sheet Specialization Input for Lemma 3.1 (`v1` lines 328--411):**
Eliminates ALL per-`e₀` hand-supplied specialized polynomials (`P e₀`, `A e₀`), shifts (`c e₀`),
Eisenstein/remainder/derivative/difference bounds (`hP_eisenstein`, `hA_int`, `hP_deriv_min`,
`hP_deriv_comp_min`, `hP_comp_rem`, `hA_comp_rem`, `hA_diff_min`), AND the entire extension-field
package (`K' e₀`, `y' e₀`, `val e₀`, `hComplete`, `hv_p_eq_one`, `hBaseLattice`, `hy'_root`,
`hadjoin_top`, `hGal_val_pres`).

Takes ONE fixed base field `K₀ / ℚ_[p]` (`v₀(p) = 1`, `μ_p ⊂ K₀`), ONE Gauss-norm-`1` common
denominator `denomPoly : K₀[T]` (via Mathlib `Polynomial.gaussNorm`), ONE étale sheet `H(T, U)`
and ONE polynomial family `(P_sheet, A_sheet)` over `SheetLocRing K₀ denomPoly`, ONE common
residue point `(t_ref, u_ref)` + shift `c₀`, an unbounded-ramification base tower `K e₀ / K₀`
with uniformizers `π e₀`, and the Galois-restricted shared upper-break + Abrashkin Theorem 4.5
bounds (`1 ≤ s < p`). Lean constructs the Hensel sheet lifts `(t_z, u_z)` (`z : Fin 2`), proves
`IsEisensteinShifted` and `Irreducible P` via two-lift `π z` perturbation, builds `AdjoinRoot P`
with its complete multiplicative Galois-invariant valuation extension, proves
`wildGroup ≃* (AdjoinRoot P ≃ₐ[K e₀] AdjoinRoot P)`, and finishes Lemma 3.1! -/
structure GaussFieldRationalSpecInput (n p : ℕ) [Fact p.Prime] (D : ℝ) where
  hD_nonneg : 0 ≤ D
  wildGroup : Subgroup (Matrix.GeneralLinearGroup (Fin n) (ZMod p))
  wildGroup_isPGroup : IsPGroup p wildGroup
  hTrivial_zero : wildGroup = ⊥ → D = 0
  /-- ONE fixed base field `K₀ / ℚ_[p]` containing `μ_p` with normalized `v₀(p) = 1`. -/
  K₀ : Type
  instFieldK₀ : Field K₀
  instAlgQpK₀ : let _ := instFieldK₀; Algebra ℚ_[p] K₀
  instFinDimQpK₀ : let _ := instFieldK₀; let _ := instAlgQpK₀; FiniteDimensional ℚ_[p] K₀
  val₀ : let _ := instFieldK₀; FieldAdditiveValuation K₀
  hv₀_p_eq_one : let _ := instFieldK₀; val₀.v (p : K₀) = 1
  hmu_p₀ : let _ := instFieldK₀; ∃ ζ : K₀, ζ ≠ 1 ∧ ζ ^ p = 1
  precM : ℝ
  hprecM : 3 * D + 5 < precM
  /-- ONE Gauss-norm-`1` common denominator `denomPoly : K₀[T]` via Mathlib `Polynomial.gaussNorm`
  (`v1` lines 359--361). -/
  denomPoly : let _ := instFieldK₀; K₀[X]
  hdenom_gaussNorm : let _ := instFieldK₀;
    denomPoly.gaussNorm (val₀.toAbsVal p) 1 = 1
  /-- ONE integral bivariate étale-sheet polynomial `H(T, U) : (K₀[T])[U]`. -/
  H : let _ := instFieldK₀; (K₀[X])[X]
  hH_int : let _ := instFieldK₀; IsIntegralBivar val₀ H
  /-- ONE monic degree-`q` sheet polynomial `P_sheet` and degree-`< q` Galois approximations
  `A_sheet g` in `(SheetLocRing K₀ denomPoly)[Y]`. -/
  P_sheet : let _ := instFieldK₀; (SheetLocRing K₀ denomPoly)[X]
  hP_sheet_monic : let _ := instFieldK₀; P_sheet.Monic
  hP_sheet_deg : let _ := instFieldK₀; P_sheet.natDegree = Nat.card wildGroup
  hP_sheet_int : let _ := instFieldK₀; IsIntegralSheetPoly val₀ denomPoly P_sheet
  A_sheet : let _ := instFieldK₀; wildGroup → (SheetLocRing K₀ denomPoly)[X]
  hA_sheet_deg : let _ := instFieldK₀; ∀ g, (A_sheet g).natDegree < Nat.card wildGroup
  hA_sheet_int : let _ := instFieldK₀; ∀ g, IsIntegralSheetPoly val₀ denomPoly (A_sheet g)
  /-- Identity representative modulo `(P_sheet, H)` (uniformly valid for both `q = 1` and `q > 1`). -/
  hA_sheet_one : let _ := instFieldK₀;
    ∀ i : ℕ, ∃ q_H : SheetLocRing K₀ denomPoly,
      ((A_sheet 1 - X) %ₘ P_sheet).coeff i = q_H * bivarToSheet denomPoly H
  /-- ONE common residue point lift `(t_ref, u_ref)` and shift lift `c₀` in `𝒪_{K₀}`. -/
  t_ref : K₀
  u_ref : K₀
  c₀ : K₀
  ht_ref_int : let _ := instFieldK₀; val₀.IsIntegral t_ref
  hu_ref_int : let _ := instFieldK₀; val₀.IsIntegral u_ref
  hc₀_int : let _ := instFieldK₀; val₀.IsIntegral c₀
  hdenom_unit_ref : let _ := instFieldK₀;
    denomPoly.eval t_ref ≠ 0 ∧ val₀.v (denomPoly.eval t_ref) = 0
  hH_ref_pos : let _ := instFieldK₀;
    evalBivar H t_ref u_ref ≠ 0 → 0 < val₀.v (evalBivar H t_ref u_ref)
  hH_U_unit_ref : let _ := instFieldK₀;
    evalBivar H.derivative t_ref u_ref ≠ 0 ∧ val₀.v (evalBivar H.derivative t_ref u_ref) = 0
  /-- Shifted polynomial `taylor c₀ P_sheet` reduces to `Y^q` at `(t_ref, u_ref)`: all coefficients
  `0 ≤ i < q` are zero-or-positive in `(K₀, val₀)` (`v1` lines 382--383). -/
  hP_shift_red_pos : let _ := instFieldK₀;
    ∀ i : ℕ, i < Nat.card wildGroup →
      let ev := evalSheetHom denomPoly t_ref u_ref (by simpa using hdenom_unit_ref.1)
      let c_i := (Polynomial.taylor c₀ (P_sheet.map ev)).coeff i
      c_i ≠ 0 → 0 < val₀.v c_i
  /-- Exact numerator presentation of the shifted constant term `(taylor c₀ P_sheet).coeff 0`
  in `SheetLocRing K₀ denomPoly`, with nonvanishing residue total derivative along `H = 0`
  (`-da/dT ≠ 0`, `v1` lines 363 & 378--381). -/
  P_shift0_num : let _ := instFieldK₀; (K₀[X])[X]
  P_shift0_pow : ℕ
  hP_shift0_int : let _ := instFieldK₀; IsIntegralBivar val₀ P_shift0_num
  hP_shift0_eq : let _ := instFieldK₀;
    (Polynomial.taylor (scalarToSheet denomPoly c₀) P_sheet).coeff 0 =
      bivarToSheet denomPoly P_shift0_num * sheetInvDenom denomPoly ^ P_shift0_pow
  hP_shift0_deriv_unit : let _ := instFieldK₀;
    let d_sheet := evalBivar (bivarDerivT P_shift0_num) t_ref u_ref -
      (evalBivar (bivarDerivT H) t_ref u_ref / evalBivar H.derivative t_ref u_ref) *
        evalBivar P_shift0_num.derivative t_ref u_ref
    d_sheet ≠ 0 ∧ val₀.v d_sheet = 0
  /-- Uniform sheet-ring precision (`> precM` modulo `H`) and scaled-residue minima at `(t_ref, u_ref)`
  (`v1` lines 346--366). -/
  hP_deriv_min_sheet : let _ := instFieldK₀;
    HasSheetMinVal val₀ denomPoly H t_ref u_ref P_sheet.derivative D
  hP_deriv_comp_min_sheet : let _ := instFieldK₀;
    ∀ g, HasSheetMinVal val₀ denomPoly H t_ref u_ref ((P_sheet.derivative.comp (A_sheet g)) %ₘ P_sheet) D
  hP_comp_rem_sheet : let _ := instFieldK₀;
    ∀ g, HasSheetPolyValGt val₀ denomPoly H ((P_sheet.comp (A_sheet g)) %ₘ P_sheet) precM
  hA_comp_rem_sheet : let _ := instFieldK₀;
    ∀ g h, HasSheetPolyValGt val₀ denomPoly H (((A_sheet g).comp (A_sheet h) - A_sheet (h * g)) %ₘ P_sheet) precM
  hA_diff_min_sheet : let _ := instFieldK₀;
    ∀ g h, g ≠ h → ∃ b : ℝ, b ≤ D ∧ HasSheetMinVal val₀ denomPoly H t_ref u_ref (A_sheet g - A_sheet h) b
  /-- Unbounded-ramification complete base tower `K e₀ / K₀` with uniformizers `π e₀`
  (`v1` lines 375--376). -/
  specIndex : ℕ → ℕ
  hspecIndex_ge : ∀ e₀ : ℕ, 0 < e₀ → e₀ ≤ specIndex e₀
  K : ℕ → Type
  instFieldK : ∀ e₀, Field (K e₀)
  instAlgK₀ : ∀ e₀, let _ := instFieldK₀; let _ := instFieldK e₀; Algebra K₀ (K e₀)
  instAlgQp : ∀ e₀, let _ := instFieldK e₀; Algebra ℚ_[p] (K e₀)
  instFinDimQp : ∀ e₀, let _ := instFieldK e₀; let _ := instAlgQp e₀; FiniteDimensional ℚ_[p] (K e₀)
  val_K : ∀ e₀, let _ := instFieldK e₀; FieldAdditiveValuation (K e₀)
  hval_K_compat : ∀ e₀, let _ := instFieldK₀; let _ := instFieldK e₀; let _ := instAlgK₀ e₀;
    ∀ a : K₀, a ≠ 0 → (val_K e₀).v (algebraMap K₀ (K e₀) a) = val₀.v a
  hComplete_K : ∀ e₀, 0 < e₀ → let _ := instFieldK e₀; (val_K e₀).IsComplete
  hBaseLattice_K : ∀ e₀, 0 < e₀ → let _ := instFieldK e₀;
    ∀ a : K e₀, a ≠ 0 → ∃ k : ℤ, (val_K e₀).v a = (k : ℝ) / (specIndex e₀ : ℝ)
  pi : ∀ e₀, K e₀
  hpi_val : ∀ e₀, 0 < e₀ → let _ := instFieldK e₀;
    pi e₀ ≠ 0 ∧ (val_K e₀).v (pi e₀) = 1 / (specIndex e₀ : ℝ)
  /-- **Galois-restricted shared upper-numbering different integral + Abrashkin Theorem 4.5**
  (`v1` lines 403--422, `abr.pdf` p. 26): restricted strictly to actual finite Galois Eisenstein
  extensions `AdjoinRoot P / K e₀` (already proved to satisfy `wildGroup ≃* Gal(AdjoinRoot P / K e₀)`
  with exponent dividing `p` and nilpotency class bounded by `1 ≤ s < p`), with ONE shared scalar
  `u_max` for that exact `P` and valuation extension `val'` (`v(p) = 1`), with NO mention of `D`. -/
  hUpperBreak_and_Abrashkin :
    ∀ (e₀ s : ℕ), 0 < e₀ → 1 ≤ s → s < p →
      let _ := instFieldK₀; let _ := instFieldK e₀; let _ := instAlgK₀ e₀
      ∀ (P : (K e₀)[X]) (hP_irred : Irreducible P),
        let _ : Fact (Irreducible P) := ⟨hP_irred⟩
        ∀ (val' : FieldAdditiveValuation (AdjoinRoot P)),
          (∀ a : K e₀, a ≠ 0 → val'.v (algebraMap (K e₀) (AdjoinRoot P) a) = (val_K e₀).v a) →
          val'.IsComplete →
          (∀ (σ : AdjoinRoot P ≃ₐ[K e₀] AdjoinRoot P) (x : AdjoinRoot P), val'.v (σ x) = val'.v x) →
          IsEisensteinShifted val' P (algebraMap K₀ (K e₀) c₀) (Nat.card wildGroup) (specIndex e₀ : ℝ) →
          Nonempty (wildGroup ≃* (AdjoinRoot P ≃ₐ[K e₀] AdjoinRoot P)) →
          (∀ τ : AdjoinRoot P ≃ₐ[K e₀] AdjoinRoot P, τ ^ p = 1) →
          (⊤ : Subgroup (AdjoinRoot P ≃ₐ[K e₀] AdjoinRoot P)).lowerCentralSeries s = ⊥ →
          ∃ u_max : ℝ,
            val'.v (aeval (AdjoinRoot.root P) P.derivative) ≤ (1 + u_max) / (specIndex e₀ : ℝ) ∧
            u_max ≤ (specIndex e₀ : ℝ) * (1 + (s : ℝ) / ((p : ℝ) - 1))

end IntegralMTBrauer
