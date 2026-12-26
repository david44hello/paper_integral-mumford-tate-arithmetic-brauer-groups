-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import IntegralMTBrauer.Defs.InitialDisks
public import IntegralMTBrauer.Defs.C97Interfaces
public import IntegralMTBrauer.C97.C97_KummerPowerSeries
public import IntegralMTBrauer.Proofs.P1_RadiusAndMixed
public import IntegralMTBrauer.Proofs.P2_TameAction
public import IntegralMTBrauer.Proofs.P2_UnitriangularPGroup
public import Mathlib.NumberTheory.NumberField.InfinitePlace.Basic
public import Mathlib.NumberTheory.NumberField.Completion.FinitePlace
public import Mathlib.NumberTheory.Height.NumberField
public import Mathlib.RingTheory.RamificationInertia.Basic
public import Mathlib.NumberTheory.RamificationInertia.Inertia
public import Mathlib.NumberTheory.RamificationInertia.Ramification
public import Mathlib.NumberTheory.Zsqrtd.GaussianInt
public import Mathlib.Topology.Connected.Basic

@[expose] public section

namespace IntegralMTBrauer

open NumberField Height

/-! ## Section 3.2: Initial Disks, Absolute Weights, Weil Height & Puiseux Radius (`v1` lines 672--712)

Formalization over ANY `[Field F] [NumberField F]` using Mathlib's actual
`NumberField.FinitePlace`, `NumberField.InfinitePlace`, `Height.logHeight₁`,
`NumberField.absLogHeight₁`, and `Ideal.sum_ramification_inertia_eq_finrank`:
the numerical height, radius-identity, full-fiber weight, common-chart, and extension-invariance
estimates are proved from number-field data alone (`v1` lines 672--676 normalization, 683--687
finite & archimedean height strengthening, 701--705 weights, 709--710 charts, 710--712 extension),
while `puiseux_t_marking_of_prop_3_2` (`v1` lines 689--700) is conditional on
`MarkedTorsorRadiusInputC97` at the root radius `a_v^{1/m₀}` (leaving analytic Puiseux series
convergence and complex covering theory outside Lean). -/

section PlaceBasics

variable {F : Type*} [Field F] [NumberField F]

/-- The residue field `𝓞 F ⧸ v.maximalIdeal.asIdeal` is finite. -/
lemma finite_residueQuot (v : FinitePlace F) :
    Finite (𝓞 F ⧸ v.maximalIdeal.asIdeal) :=
  Ring.HasFiniteQuotients.finiteQuotient v.maximalIdeal.ne_bot

/-- The underlying rational prime `placePrime v` is prime. -/
theorem placePrime_prime (v : FinitePlace F) : (placePrime v).Prime := by
  have : v.maximalIdeal.asIdeal.IsMaximal := v.maximalIdeal.isMaximal
  have : Finite (𝓞 F ⧸ v.maximalIdeal.asIdeal) := finite_residueQuot v
  have hne : ringChar (𝓞 F ⧸ v.maximalIdeal.asIdeal) ≠ 0 :=
    CharP.char_ne_zero_of_finite (𝓞 F ⧸ v.maximalIdeal.asIdeal) _
  have : NeZero (placePrime v) := ⟨hne⟩
  exact (CharP.char_is_prime_of_pos (𝓞 F ⧸ v.maximalIdeal.asIdeal) (placePrime v)).out

/-- `Fact (placePrime v).Prime` helper. -/
lemma placePrime_fact (v : FinitePlace F) : Fact (placePrime v).Prime :=
  ⟨placePrime_prime v⟩

/-- The contraction of `v.maximalIdeal.asIdeal` to `ℤ` is `Ideal.span {(placePrime v : ℤ)}`. -/
theorem under_int_eq_span_placePrime (v : FinitePlace F) :
    v.maximalIdeal.asIdeal.under ℤ = Ideal.span {(placePrime v : ℤ)} := by
  ext z
  rw [Ideal.mem_under, Ideal.mem_span_singleton]
  have hmk : algebraMap ℤ (𝓞 F) z ∈ v.maximalIdeal.asIdeal ↔
      (Ideal.Quotient.mk v.maximalIdeal.asIdeal) (algebraMap ℤ (𝓞 F) z) = 0 :=
    (Ideal.Quotient.eq_zero_iff_mem).symm
  rw [hmk]
  have hcast : (Ideal.Quotient.mk v.maximalIdeal.asIdeal) (algebraMap ℤ (𝓞 F) z) =
      (z : 𝓞 F ⧸ v.maximalIdeal.asIdeal) := by
    simp
  rw [hcast]
  exact CharP.intCast_eq_zero_iff (𝓞 F ⧸ v.maximalIdeal.asIdeal) (placePrime v) z

/-- `v.maximalIdeal.asIdeal` lies over `Ideal.span {(placePrime v : ℤ)}`. -/
lemma liesOver_span_placePrime (v : FinitePlace F) :
    v.maximalIdeal.asIdeal.LiesOver (Ideal.span {(placePrime v : ℤ)}) := by
  rw [Ideal.liesOver_iff, under_int_eq_span_placePrime v]

/-- `placeLocalDeg v = e_v * f_v > 0`. -/
theorem placeLocalDeg_pos (v : FinitePlace F) : 0 < placeLocalDeg v := by
  have : v.maximalIdeal.asIdeal.IsPrime := v.maximalIdeal.isPrime
  have : v.maximalIdeal.asIdeal.IsMaximal := v.maximalIdeal.isMaximal
  unfold placeLocalDeg
  exact Nat.mul_pos (v.maximalIdeal.asIdeal.ramificationIdx_pos ℤ)
    (v.maximalIdeal.asIdeal.inertiaDeg_pos ℤ)

/-- `placeWeight v > 0`. -/
theorem placeWeight_pos (v : FinitePlace F) : 0 < placeWeight v := by
  unfold placeWeight
  have hdeg : (0 : ℝ) < (placeLocalDeg v : ℝ) := Nat.cast_pos.mpr (placeLocalDeg_pos v)
  have hfr : (0 : ℝ) < (Module.finrank ℚ F : ℝ) := Nat.cast_pos.mpr Module.finrank_pos
  exact div_pos hdeg hfr

/-- `paperAbsVal v x ≥ 0`. -/
lemma paperAbsVal_nonneg (v : FinitePlace F) (x : F) : 0 ≤ paperAbsVal v x :=
  Real.rpow_nonneg (apply_nonneg v x) _

/-- `paperAbsVal v x > 0` for `x ≠ 0`. -/
lemma paperAbsVal_pos (v : FinitePlace F) {x : F} (hx : x ≠ 0) : 0 < paperAbsVal v x :=
  Real.rpow_pos_of_pos (v.val.pos hx) _

lemma paperAbsVal_zero (v : FinitePlace F) : paperAbsVal v 0 = 0 := by
  unfold paperAbsVal
  rw [map_zero, Real.zero_rpow]
  exact inv_ne_zero (Nat.cast_ne_zero.mpr (placeLocalDeg_pos v).ne')

lemma paperAbsVal_one (v : FinitePlace F) : paperAbsVal v 1 = 1 := by
  unfold paperAbsVal
  rw [map_one, Real.one_rpow]

lemma paperAbsVal_mul (v : FinitePlace F) (x y : F) :
    paperAbsVal v (x * y) = paperAbsVal v x * paperAbsVal v y := by
  unfold paperAbsVal
  rw [map_mul, Real.mul_rpow (apply_nonneg v x) (apply_nonneg v y)]

lemma paperAbsVal_inv (v : FinitePlace F) (x : F) :
    paperAbsVal v x⁻¹ = (paperAbsVal v x)⁻¹ := by
  unfold paperAbsVal
  rw [map_inv₀, Real.inv_rpow (apply_nonneg v x)]

lemma paperAbsVal_add_le_max (v : FinitePlace F) (x y : F) :
    paperAbsVal v (x + y) ≤ max (paperAbsVal v x) (paperAbsVal v y) := by
  unfold paperAbsVal
  have hdeg : (0 : ℝ) ≤ ((placeLocalDeg v : ℝ)⁻¹) :=
    inv_nonneg.mpr (Nat.cast_nonneg _)
  have hmono := Real.rpow_le_rpow (apply_nonneg v (x + y)) (FinitePlace.add_le v x y) hdeg
  rcases max_cases (v x) (v y) with ⟨hmax, _⟩ | ⟨hmax, _⟩
  · rw [hmax] at hmono
    exact hmono.trans (le_max_left _ _)
  · rw [hmax] at hmono
    exact hmono.trans (le_max_right _ _)

/-- Helper: `{v : FinitePlace F | placePrime v = p}` is finite for any prime `p`. -/
lemma finite_places_over_prime {p : ℕ} (hp : p.Prime) :
    { v : FinitePlace F | placePrime v = p }.Finite := by
  let I : Ideal (𝓞 F) := Ideal.span {(p : 𝓞 F)}
  have hI_ne : I ≠ ⊥ := mt Ideal.span_singleton_eq_bot.mp (Nat.cast_ne_zero.mpr hp.ne_zero)
  have hfac : { w : IsDedekindDomain.HeightOneSpectrum (𝓞 F) | w.asIdeal ∣ I }.Finite :=
    Ideal.finite_factors hI_ne
  refine (hfac.preimage (Set.injOn_of_injective FinitePlace.maximalIdeal_injective)).subset ?_
  intro v hv
  simp only [Set.mem_preimage, Set.mem_ofPred_eq] at hv ⊢
  rw [Ideal.dvd_iff_le]
  have hmem : (p : 𝓞 F) ∈ v.maximalIdeal.asIdeal := by
    have h1 : (p : ℤ) ∈ Ideal.span {(p : ℤ)} := Ideal.subset_span (Set.mem_singleton _)
    rw [← hv, ← under_int_eq_span_placePrime v, Ideal.mem_under] at h1
    simpa [hv] using h1
  exact Ideal.span_le.mpr (Set.singleton_subset_iff.mpr hmem)

/-- Exact normalization (`v1` line 672): `paperAbsVal v (placePrime v : F) = (placePrime v : ℝ)⁻¹`. -/
theorem paperAbsVal_placePrime (v : FinitePlace F) :
    paperAbsVal v (placePrime v : F) = ((placePrime v : ℝ))⁻¹ := by
  set p := placePrime v
  have hp : p.Prime := placePrime_prime v
  have : v.maximalIdeal.asIdeal.IsPrime := v.maximalIdeal.isPrime
  have : v.maximalIdeal.asIdeal.IsMaximal := v.maximalIdeal.isMaximal
  have : v.maximalIdeal.asIdeal.LiesOver (Ideal.span {(p : ℤ)}) := liesOver_span_placePrime v
  have hpZ_prime : Prime (p : ℤ) := Nat.prime_iff_prime_int.mp hp
  have : (Ideal.span {(p : ℤ)}).IsPrime :=
    (Ideal.span_singleton_prime (Int.natCast_ne_zero.mpr hp.ne_zero)).mpr hpZ_prime
  have : (Ideal.span {(p : ℤ)}).IsMaximal :=
    PrincipalIdealRing.isMaximal_of_irreducible hpZ_prime.irreducible
  have hpO_ne : (p : 𝓞 F) ≠ 0 := Nat.cast_ne_zero.mpr hp.ne_zero
  have hmul := FinitePlace.apply_mul_absNorm_pow_eq_one v hpO_ne
  have hp_cast : ((p : 𝓞 F) : F) = (p : F) := by simp
  rw [hp_cast] at hmul
  -- `absNorm P = p ^ (P.inertiaDeg ℤ)`
  have hnorm : v.maximalIdeal.asIdeal.absNorm = p ^ (v.maximalIdeal.asIdeal.inertiaDeg ℤ) := by
    simpa using (Ideal.natAbs_pow_inertiaDeg (p : ℤ) v.maximalIdeal.asIdeal).symm
  -- `multiplicity P (span {p}) = P.ramificationIdx ℤ`
  have hmult : multiplicity v.maximalIdeal.asIdeal (Ideal.span {(p : 𝓞 F)}) =
      v.maximalIdeal.asIdeal.ramificationIdx ℤ := by
    have hmap : Ideal.map (algebraMap ℤ (𝓞 F)) (Ideal.span {(p : ℤ)}) =
        Ideal.span {(p : 𝓞 F)} := by
      rw [Ideal.map_span, Set.image_singleton]
      simp
    have hmap_ne : Ideal.map (algebraMap ℤ (𝓞 F)) (Ideal.span {(p : ℤ)}) ≠ ⊥ := by
      rw [hmap]; exact mt Ideal.span_singleton_eq_bot.mp hpO_ne
    rw [← hmap]
    have h1 := Ideal.ramificationIdx'_eq_ramificationIdx (Ideal.span {(p : ℤ)}) v.maximalIdeal.asIdeal
      (mt Ideal.span_singleton_eq_bot.mp (Int.natCast_ne_zero.mpr hp.ne_zero))
    rw [← h1]
    exact (Ideal.IsDedekindDomain.ramificationIdx'_eq_multiplicity hmap_ne v.maximalIdeal.isPrime).symm
  rw [hnorm, hmult] at hmul
  have hpow_eq :
      ((p ^ (v.maximalIdeal.asIdeal.inertiaDeg ℤ) : ℕ) : ℝ) ^
          (v.maximalIdeal.asIdeal.ramificationIdx ℤ) =
      ((p : ℝ) ^ placeLocalDeg v) := by
    push_cast
    rw [← pow_mul, mul_comm (v.maximalIdeal.asIdeal.inertiaDeg ℤ)]
    rfl
  rw [hpow_eq] at hmul
  have hp_pos : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.mpr hp.pos
  have hpow_pos : (0 : ℝ) < ((p : ℝ) ^ placeLocalDeg v) := pow_pos hp_pos _
  have hv_eq : v (p : F) = ((p : ℝ) ^ placeLocalDeg v)⁻¹ := eq_inv_of_mul_eq_one_left hmul
  unfold paperAbsVal
  rw [hv_eq, Real.inv_rpow hpow_pos.le, ← Real.rpow_natCast, ← Real.rpow_mul hp_pos.le,
    mul_inv_cancel₀ (Nat.cast_ne_zero.mpr (placeLocalDeg_pos v).ne'), Real.rpow_one]

/-- Positive-log scaling identity: `Real.posLog (r ^ c) = c * Real.posLog r` for `0 ≤ r, c`. -/
lemma posLog_rpow_of_nonneg {r c : ℝ} (hr : 0 ≤ r) (hc : 0 ≤ c) :
    Real.posLog (r ^ c) = c * Real.posLog r := by
  by_cases hr0 : r = 0
  · subst hr0
    by_cases hc0 : c = 0
    · subst hc0; simp [Real.posLog_one]
    · rw [Real.zero_rpow hc0, Real.posLog_zero, mul_zero]
  · have hr_pos : 0 < r := lt_of_le_of_ne hr (Ne.symm hr0)
    rw [Real.posLog_apply, Real.posLog_apply, Real.log_rpow hr_pos, mul_max_of_nonneg _ _ hc, mul_zero]

/-- Key weight-cancellation identity:
`placeWeight v * Real.posLog (paperAbsVal v x) = (Module.finrank ℚ F : ℝ)⁻¹ * Real.posLog (v x)`. -/
theorem placeWeight_mul_posLog_paperAbsVal (v : FinitePlace F) (x : F) :
    placeWeight v * Real.posLog (paperAbsVal v x) =
      (Module.finrank ℚ F : ℝ)⁻¹ * Real.posLog (v x) := by
  unfold placeWeight paperAbsVal
  have hdeg_pos : (0 : ℝ) < (placeLocalDeg v : ℝ) := Nat.cast_pos.mpr (placeLocalDeg_pos v)
  rw [posLog_rpow_of_nonneg (apply_nonneg v x) (inv_nonneg.mpr hdeg_pos.le)]
  field_simp [hdeg_pos.ne']

/-- Exact fiber-weight identity (`v1` line 699): for every rational prime `p`, the absolute
weights of the finite places lying over `p` sum to `1`. -/
theorem sum_placeWeight_over_prime {p : ℕ} (hp : p.Prime) :
    ∑ᶠ v : FinitePlace F, (if placePrime v = p then placeWeight v else 0) = 1 := by
  classical
  let pZ : Ideal ℤ := Ideal.span {(p : ℤ)}
  have hpZ_prime : Prime (p : ℤ) := Nat.prime_iff_prime_int.mp hp
  have : pZ.IsPrime := (Ideal.span_singleton_prime (Int.natCast_ne_zero.mpr hp.ne_zero)).mpr hpZ_prime
  have hpZ_ne : pZ ≠ ⊥ := mt Ideal.span_singleton_eq_bot.mp (Int.natCast_ne_zero.mpr hp.ne_zero)
  have hfin_v : { v : FinitePlace F | placePrime v = p }.Finite := finite_places_over_prime hp
  let _ : Fintype { v : FinitePlace F // placePrime v = p } := hfin_v.fintype
  -- Bijection between `{ v : FinitePlace F // placePrime v = p }` and `pZ.primesOver (𝓞 F)`.
  let toPO : { v : FinitePlace F // placePrime v = p } → pZ.primesOver (𝓞 F) := fun v =>
    ⟨v.1.maximalIdeal.asIdeal, v.1.maximalIdeal.isPrime, by
      rw [Ideal.liesOver_iff, under_int_eq_span_placePrime v.1, v.2]⟩
  have hbij : Function.Bijective toPO := by
    constructor
    · rintro ⟨v₁, hv₁⟩ ⟨v₂, hv₂⟩ h
      have h1 : v₁.maximalIdeal = v₂.maximalIdeal :=
        IsDedekindDomain.HeightOneSpectrum.ext (congrArg Subtype.val h)
      exact Subtype.ext (FinitePlace.maximalIdeal_injective h1)
    · rintro ⟨P, hP_prime, hP_over⟩
      have hP_ne : P ≠ ⊥ := by
        intro hbot
        apply hpZ_ne
        rw [hP_over.over, hbot]
        exact Ideal.comap_bot_of_injective _ (FaithfulSMul.algebraMap_injective ℤ (𝓞 F))
      let spec : IsDedekindDomain.HeightOneSpectrum (𝓞 F) := ⟨P, hP_prime, hP_ne⟩
      let v : FinitePlace F := FinitePlace.equivHeightOneSpectrum.symm spec
      have hv_max : v.maximalIdeal = spec :=
        FinitePlace.equivHeightOneSpectrum.apply_symm_apply spec
      have hv_prime : placePrime v = p := by
        have hu := under_int_eq_span_placePrime v
        rw [hv_max] at hu
        have heq : Ideal.span {(placePrime v : ℤ)} = Ideal.span {(p : ℤ)} :=
          hu.symm.trans hP_over.over.symm
        have hdvd1 : (placePrime v : ℤ) ∣ (p : ℤ) :=
          Ideal.mem_span_singleton.mp (heq ▸ Ideal.subset_span (Set.mem_singleton _))
        have hdvd2 : (p : ℤ) ∣ (placePrime v : ℤ) :=
          Ideal.mem_span_singleton.mp (heq.symm ▸ Ideal.subset_span (Set.mem_singleton _))
        exact Nat.dvd_antisymm (Int.ofNat_dvd.mp hdvd1) (Int.ofNat_dvd.mp hdvd2)
      refine ⟨⟨v, hv_prime⟩, Subtype.ext ?_⟩
      change v.maximalIdeal.asIdeal = P
      rw [hv_max]
  let e : { v : FinitePlace F // placePrime v = p } ≃ pZ.primesOver (𝓞 F) :=
    Equiv.ofBijective toPO hbij
  let _ : Fintype (pZ.primesOver (𝓞 F)) := Fintype.ofEquiv _ e
  rw [finsum_eq_sum_of_support_subset _ (s := hfin_v.toFinset) (by
    intro v hv
    rw [Finset.mem_coe, Set.Finite.mem_toFinset]
    change placePrime v = p
    by_contra hne
    exact hv (ite_eq_right hne))]
  have hsum_eq :
      ∑ v ∈ hfin_v.toFinset, (if placePrime v = p then placeWeight v else 0) =
      ∑ v : { v : FinitePlace F // placePrime v = p }, placeWeight v.1 := by
    calc ∑ v ∈ hfin_v.toFinset, (if placePrime v = p then placeWeight v else 0)
        = ∑ v ∈ hfin_v.toFinset, placeWeight v :=
          Finset.sum_congr rfl fun v hv => ite_eq_left (hfin_v.mem_toFinset.mp hv)
      _ = ∑ v : { v : FinitePlace F // placePrime v = p }, placeWeight v.1 :=
          Finset.sum_subtype hfin_v.toFinset (fun _ => hfin_v.mem_toFinset)
            (fun v => placeWeight v)
  rw [hsum_eq]
  have hsum_po :
      ∑ v : { v : FinitePlace F // placePrime v = p }, placeWeight v.1 =
      (∑ q : pZ.primesOver (𝓞 F), ((q.1.ramificationIdx ℤ * q.1.inertiaDeg ℤ : ℕ) : ℝ)) /
        (Module.finrank ℚ F : ℝ) := by
    rw [Finset.sum_div]
    refine Fintype.sum_equiv e _ _ (fun v => ?_)
    rfl
  rw [hsum_po]
  have hnat : ∑ q : pZ.primesOver (𝓞 F), q.1.ramificationIdx ℤ * q.1.inertiaDeg ℤ =
      Module.finrank ℚ F := by
    have h1 := Ideal.sum_ramification_inertia_eq_finrank pZ (𝓞 F)
    rw [NumberField.RingOfIntegers.rank] at h1
    exact h1
  have hreal : (∑ q : pZ.primesOver (𝓞 F), ((q.1.ramificationIdx ℤ * q.1.inertiaDeg ℤ : ℕ) : ℝ)) =
      (Module.finrank ℚ F : ℝ) := by
    exact_mod_cast hnat
  rw [hreal, div_self (Nat.cast_ne_zero.mpr Module.finrank_pos.ne')]

/-- Infinite-place sum equals sum over complex embeddings. -/
lemma sum_infinitePlace_eq_sum_embeddings (g : ℝ → ℝ) (y : F) :
    ∑ w : InfinitePlace F, (w.mult : ℝ) * g (w y) = ∑ φ : F →+* ℂ, g ‖φ y‖ := by
  classical
  rw [← Finset.sum_fiberwise Finset.univ (fun φ : F →+* ℂ => InfinitePlace.mk φ) (fun φ => g ‖φ y‖)]
  refine Finset.sum_congr rfl fun w _ => ?_
  have hconst : ∀ φ ∈ Finset.univ.filter (fun φ : F →+* ℂ => InfinitePlace.mk φ = w),
      g ‖φ y‖ = g (w y) := by
    intro φ hφ
    rw [← (Finset.mem_filter.mp hφ).2, InfinitePlace.apply]
  rw [Finset.sum_congr rfl hconst, Finset.sum_const, InfinitePlace.card_filter_mk_eq, nsmul_eq_mul]

end PlaceBasics

section ExtensionAndHeight

variable {K L : Type*} [Field K] [NumberField K] [Field L] [NumberField L] [Algebra K L]

/-- The unique finite place of `K` lying under a finite place `w` of `L`. -/
noncomputable def finitePlaceUnder (w : FinitePlace L) : FinitePlace K := by
  have : w.maximalIdeal.asIdeal.IsPrime := w.maximalIdeal.isPrime
  have hne : w.maximalIdeal.asIdeal.under (𝓞 K) ≠ ⊥ := by
    intro hbot
    have hZ := under_int_eq_span_placePrime w
    have hcomp : w.maximalIdeal.asIdeal.under ℤ =
        (w.maximalIdeal.asIdeal.under (𝓞 K)).under ℤ := by
      ext z; simp
    rw [hbot] at hcomp
    have hbotZ : (⊥ : Ideal (𝓞 K)).under ℤ = ⊥ :=
      Ideal.comap_bot_of_injective _ (FaithfulSMul.algebraMap_injective ℤ (𝓞 K))
    rw [hbotZ] at hcomp
    have hp := (placePrime_prime w).ne_zero
    have hmem : (placePrime w : ℤ) ∈ Ideal.span {(placePrime w : ℤ)} :=
      Ideal.subset_span (Set.mem_singleton _)
    rw [← hZ, hcomp, Ideal.mem_bot] at hmem
    exact hp (Int.natCast_eq_zero.mp hmem)
  exact FinitePlace.equivHeightOneSpectrum.symm
    ⟨w.maximalIdeal.asIdeal.under (𝓞 K), Ideal.IsPrime.under (𝓞 K) w.maximalIdeal.asIdeal, hne⟩

lemma finitePlaceUnder_maximalIdeal (w : FinitePlace L) :
    (finitePlaceUnder (K := K) w).maximalIdeal.asIdeal = w.maximalIdeal.asIdeal.under (𝓞 K) := by
  unfold finitePlaceUnder
  change (FinitePlace.equivHeightOneSpectrum (FinitePlace.equivHeightOneSpectrum.symm _)).asIdeal = _
  rw [FinitePlace.equivHeightOneSpectrum.apply_symm_apply]

lemma liesOver_finitePlaceUnder (w : FinitePlace L) :
    w.maximalIdeal.asIdeal.LiesOver (finitePlaceUnder (K := K) w).maximalIdeal.asIdeal := by
  rw [Ideal.liesOver_iff, finitePlaceUnder_maximalIdeal]

lemma placePrime_finitePlaceUnder (w : FinitePlace L) :
    placePrime (finitePlaceUnder (K := K) w) = placePrime w := by
  have h1 := under_int_eq_span_placePrime (finitePlaceUnder (K := K) w)
  have h2 := under_int_eq_span_placePrime w
  rw [finitePlaceUnder_maximalIdeal] at h1
  have hcomp : (w.maximalIdeal.asIdeal.under (𝓞 K)).under ℤ = w.maximalIdeal.asIdeal.under ℤ := by
    ext z; simp
  rw [hcomp, h2] at h1
  have hdvd1 : (placePrime w : ℤ) ∣ (placePrime (finitePlaceUnder (K := K) w) : ℤ) :=
    Ideal.mem_span_singleton.mp (h1 ▸ Ideal.subset_span (Set.mem_singleton _))
  have hdvd2 : (placePrime (finitePlaceUnder (K := K) w) : ℤ) ∣ (placePrime w : ℤ) :=
    Ideal.mem_span_singleton.mp (h1.symm ▸ Ideal.subset_span (Set.mem_singleton _))
  exact Nat.dvd_antisymm (Int.ofNat_dvd.mp hdvd2) (Int.ofNat_dvd.mp hdvd1)

/-- Helper: `{w : FinitePlace L | finitePlaceUnder w = v}` is finite. -/
lemma finite_places_over_place (v : FinitePlace K) :
    { w : FinitePlace L | finitePlaceUnder (K := K) w = v }.Finite := by
  let I : Ideal (𝓞 L) := Ideal.map (algebraMap (𝓞 K) (𝓞 L)) v.maximalIdeal.asIdeal
  have hI_ne : I ≠ ⊥ := by
    intro hbot
    apply v.maximalIdeal.ne_bot
    have hinj := FaithfulSMul.algebraMap_injective (𝓞 K) (𝓞 L)
    exact le_antisymm (by
      rw [← Ideal.comap_bot_of_injective (algebraMap (𝓞 K) (𝓞 L)) hinj, ← hbot]
      exact Ideal.le_comap_map) bot_le
  have hfac : { w : IsDedekindDomain.HeightOneSpectrum (𝓞 L) | w.asIdeal ∣ I }.Finite :=
    Ideal.finite_factors hI_ne
  refine (hfac.preimage (Set.injOn_of_injective FinitePlace.maximalIdeal_injective)).subset ?_
  intro w hw
  simp only [Set.mem_preimage, Set.mem_ofPred_eq] at hw ⊢
  rw [Ideal.dvd_iff_le, Ideal.map_le_iff_le_comap]
  change v.maximalIdeal.asIdeal ≤ w.maximalIdeal.asIdeal.under (𝓞 K)
  rw [← finitePlaceUnder_maximalIdeal (K := K) w, hw]

/-- Multiplicativity of local degree in a tower `ℤ ↪ 𝓞 K ↪ 𝓞 L`:
`placeLocalDeg w = placeLocalDeg (finitePlaceUnder w) * (e(w/v) * f(w/v))`. -/
theorem placeLocalDeg_eq_mul_rel (w : FinitePlace L) :
    placeLocalDeg w =
      placeLocalDeg (finitePlaceUnder (K := K) w) *
        (w.maximalIdeal.asIdeal.ramificationIdx (𝓞 K) *
         w.maximalIdeal.asIdeal.inertiaDeg (𝓞 K)) := by
  have : w.maximalIdeal.asIdeal.IsPrime := w.maximalIdeal.isPrime
  have : (finitePlaceUnder (K := K) w).maximalIdeal.asIdeal.IsPrime :=
    (finitePlaceUnder (K := K) w).maximalIdeal.isPrime
  have : w.maximalIdeal.asIdeal.LiesOver (finitePlaceUnder (K := K) w).maximalIdeal.asIdeal :=
    liesOver_finitePlaceUnder w
  have : Module.Finite (𝓞 K) (𝓞 L) := Module.Finite.of_restrictScalars_finite ℤ (𝓞 K) (𝓞 L)
  have he : w.maximalIdeal.asIdeal.ramificationIdx ℤ =
      (finitePlaceUnder (K := K) w).maximalIdeal.asIdeal.ramificationIdx ℤ *
        w.maximalIdeal.asIdeal.ramificationIdx (𝓞 K) :=
    Ideal.ramificationIdx_tower (R := ℤ) (S := 𝓞 K) (T := 𝓞 L)
      (finitePlaceUnder (K := K) w).maximalIdeal.asIdeal w.maximalIdeal.asIdeal
  have hf : w.maximalIdeal.asIdeal.inertiaDeg ℤ =
      (finitePlaceUnder (K := K) w).maximalIdeal.asIdeal.inertiaDeg ℤ *
        w.maximalIdeal.asIdeal.inertiaDeg (𝓞 K) :=
    Ideal.inertiaDeg_tower (R := ℤ) (S := 𝓞 K) (T := 𝓞 L)
      (finitePlaceUnder (K := K) w).maximalIdeal.asIdeal w.maximalIdeal.asIdeal
  unfold placeLocalDeg
  rw [he, hf]
  ring

/-- Raw Mathlib `FinitePlace` extension power formula for `finitePlaceUnder`. -/
theorem finitePlace_algebraMap_eq_pow (w : FinitePlace L) (x : K) :
    w (algebraMap K L x) =
      (finitePlaceUnder (K := K) w x) ^
        (w.maximalIdeal.asIdeal.ramificationIdx (𝓞 K) *
         w.maximalIdeal.asIdeal.inertiaDeg (𝓞 K)) := by
  have : w.maximalIdeal.asIdeal.LiesOver (finitePlaceUnder (K := K) w).maximalIdeal.asIdeal :=
    liesOver_finitePlaceUnder w
  have hw : FinitePlace.equivHeightOneSpectrum.symm w.maximalIdeal = w :=
    FinitePlace.equivHeightOneSpectrum.symm_apply_apply w
  have hv : FinitePlace.equivHeightOneSpectrum.symm (finitePlaceUnder (K := K) w).maximalIdeal =
      finitePlaceUnder (K := K) w :=
    FinitePlace.equivHeightOneSpectrum.symm_apply_apply _
  have h := FinitePlace.equivHeightOneSpectrum_symm_apply_algebraMap
    (finitePlaceUnder (K := K) w).maximalIdeal w.maximalIdeal x
  rw [hw, hv] at h
  exact h

/-- Extension invariance of the paper-normalized absolute value (`v1` line 708):
`paperAbsVal w (algebraMap K L x) = paperAbsVal (finitePlaceUnder w) x`. -/
theorem paperAbsVal_algebraMap (w : FinitePlace L) (x : K) :
    paperAbsVal w (algebraMap K L x) = paperAbsVal (finitePlaceUnder (K := K) w) x := by
  unfold paperAbsVal
  rw [finitePlace_algebraMap_eq_pow (K := K) w x, placeLocalDeg_eq_mul_rel (K := K) w]
  set v := finitePlaceUnder (K := K) w
  set d := w.maximalIdeal.asIdeal.ramificationIdx (𝓞 K) * w.maximalIdeal.asIdeal.inertiaDeg (𝓞 K)
  have hd_pos : 0 < d := by
    have : w.maximalIdeal.asIdeal.IsPrime := w.maximalIdeal.isPrime
    have : Module.Finite (𝓞 K) (𝓞 L) := Module.Finite.of_restrictScalars_finite ℤ (𝓞 K) (𝓞 L)
    exact Nat.mul_pos (w.maximalIdeal.asIdeal.ramificationIdx_pos (𝓞 K))
      (w.maximalIdeal.asIdeal.inertiaDeg_pos (𝓞 K))
  rw [← Real.rpow_natCast, ← Real.rpow_mul (apply_nonneg v x)]
  congr 1
  push_cast
  have hd_ne : (d : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hd_pos.ne'
  have hv_ne : (placeLocalDeg v : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (placeLocalDeg_pos v).ne'
  field_simp [hd_ne, hv_ne]

open scoped Classical in
/-- Relative fiber-weight conservation (`v1` lines 707--709):
the absolute weights of all places `w` of `L` above `v` sum to `placeWeight v`. -/
theorem sum_placeWeight_over_place (v : FinitePlace K) :
    ∑ᶠ w : FinitePlace L, (if finitePlaceUnder (K := K) w = v then placeWeight w else 0) =
      placeWeight v := by
  have : Module.Finite (𝓞 K) (𝓞 L) := Module.Finite.of_restrictScalars_finite ℤ (𝓞 K) (𝓞 L)
  have : Module.Flat (𝓞 K) (𝓞 L) := by
    have : Module.IsTorsionFree (𝓞 K) (𝓞 L) := by
      refine Module.isTorsionFree_iff_smul_eq_zero.mpr fun r x hr => ?_
      have h1 : algebraMap (𝓞 K) (𝓞 L) r * x = 0 := by simpa [Algebra.smul_def] using hr
      rcases mul_eq_zero.mp h1 with h2 | h2
      · left; exact (FaithfulSMul.algebraMap_injective (𝓞 K) (𝓞 L)) (by simpa using h2)
      · exact Or.inr h2
    infer_instance
  let vI : Ideal (𝓞 K) := v.maximalIdeal.asIdeal
  have : vI.IsPrime := v.maximalIdeal.isPrime
  have hvI_ne : vI ≠ ⊥ := v.maximalIdeal.ne_bot
  have hfin_w : { w : FinitePlace L | finitePlaceUnder (K := K) w = v }.Finite :=
    finite_places_over_place (K := K) (L := L) v
  let _ : Fintype { w : FinitePlace L // finitePlaceUnder (K := K) w = v } := hfin_w.fintype
  let toPO : { w : FinitePlace L // finitePlaceUnder (K := K) w = v } → vI.primesOver (𝓞 L) :=
    fun w => ⟨w.1.maximalIdeal.asIdeal, w.1.maximalIdeal.isPrime, by
      rw [Ideal.liesOver_iff, ← finitePlaceUnder_maximalIdeal (K := K) w.1, w.2]⟩
  have hbij : Function.Bijective toPO := by
    constructor
    · rintro ⟨w₁, hw₁⟩ ⟨w₂, hw₂⟩ h
      exact Subtype.ext (FinitePlace.maximalIdeal_injective
        (IsDedekindDomain.HeightOneSpectrum.ext (congrArg Subtype.val h)))
    · rintro ⟨P, hP_prime, hP_over⟩
      have hP_ne : P ≠ ⊥ := by
        intro hbot
        apply hvI_ne
        rw [hP_over.over, hbot]
        exact Ideal.comap_bot_of_injective _ (FaithfulSMul.algebraMap_injective (𝓞 K) (𝓞 L))
      let spec : IsDedekindDomain.HeightOneSpectrum (𝓞 L) := ⟨P, hP_prime, hP_ne⟩
      let w : FinitePlace L := FinitePlace.equivHeightOneSpectrum.symm spec
      have hw_max : w.maximalIdeal = spec :=
        FinitePlace.equivHeightOneSpectrum.apply_symm_apply spec
      have hw_under : finitePlaceUnder (K := K) w = v := by
        apply FinitePlace.maximalIdeal_injective
        apply IsDedekindDomain.HeightOneSpectrum.ext
        rw [finitePlaceUnder_maximalIdeal, hw_max]
        exact hP_over.over.symm
      refine ⟨⟨w, hw_under⟩, Subtype.ext ?_⟩
      change w.maximalIdeal.asIdeal = P
      rw [hw_max]
  let e : { w : FinitePlace L // finitePlaceUnder (K := K) w = v } ≃ vI.primesOver (𝓞 L) :=
    Equiv.ofBijective toPO hbij
  let _ : Fintype (vI.primesOver (𝓞 L)) := Fintype.ofEquiv _ e
  rw [finsum_eq_sum_of_support_subset _ (s := hfin_w.toFinset) (by
    intro w hw
    rw [Finset.mem_coe, Set.Finite.mem_toFinset]
    change finitePlaceUnder (K := K) w = v
    by_contra hne; exact hw (ite_eq_right hne))]
  have hsum_eq :
      ∑ w ∈ hfin_w.toFinset, (if finitePlaceUnder (K := K) w = v then placeWeight w else 0) =
      ∑ w : { w : FinitePlace L // finitePlaceUnder (K := K) w = v }, placeWeight w.1 := by
    calc ∑ w ∈ hfin_w.toFinset, (if finitePlaceUnder (K := K) w = v then placeWeight w else 0)
        = ∑ w ∈ hfin_w.toFinset, placeWeight w :=
          Finset.sum_congr rfl fun w hw => ite_eq_left (hfin_w.mem_toFinset.mp hw)
      _ = ∑ w : { w : FinitePlace L // finitePlaceUnder (K := K) w = v }, placeWeight w.1 :=
          Finset.sum_subtype hfin_w.toFinset (fun _ => hfin_w.mem_toFinset)
            (fun w => placeWeight w)
  rw [hsum_eq]
  have hsum_po :
      ∑ w : { w : FinitePlace L // finitePlaceUnder (K := K) w = v }, placeWeight w.1 =
      (placeLocalDeg v : ℝ) *
        (∑ q : vI.primesOver (𝓞 L), ((q.1.ramificationIdx (𝓞 K) * q.1.inertiaDeg (𝓞 K) : ℕ) : ℝ)) /
        (Module.finrank ℚ L : ℝ) := by
    rw [Finset.mul_sum, Finset.sum_div]
    refine Fintype.sum_equiv e _ _ (fun w => ?_)
    unfold placeWeight
    rw [placeLocalDeg_eq_mul_rel (K := K) w.1, w.2]
    push_cast; rfl
  rw [hsum_po]
  have hnat : ∑ q : vI.primesOver (𝓞 L), q.1.ramificationIdx (𝓞 K) * q.1.inertiaDeg (𝓞 K) =
      Module.finrank K L := by
    have h1 := Ideal.sum_ramification_inertia_eq_finrank vI (𝓞 L)
    have h2 : Module.finrank (𝓞 K) (𝓞 L) = Module.finrank K L :=
      (IsFractionRing.finrank_eq (𝓞 K) K (𝓞 L) L).symm
    rw [h2] at h1
    exact h1
  have hreal :
      (∑ q : vI.primesOver (𝓞 L), ((q.1.ramificationIdx (𝓞 K) * q.1.inertiaDeg (𝓞 K) : ℕ) : ℝ)) =
      (Module.finrank K L : ℝ) := by
    exact_mod_cast hnat
  have htower : Module.finrank ℚ K * Module.finrank K L = Module.finrank ℚ L :=
    Module.finrank_mul_finrank ℚ K L
  have hKL_ne : (Module.finrank K L : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Module.finrank_pos.ne'
  have hQ_ne : (Module.finrank ℚ K : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Module.finrank_pos.ne'
  rw [hreal, ← htower]
  push_cast
  unfold placeWeight
  field_simp [hKL_ne, hQ_ne]

/-- Infinite-place fiber identity:
`∑ w : InfinitePlace L, w.mult * g (w (algebraMap K L x)) = finrank K L * ∑ v : InfinitePlace K, v.mult * g (v x)`. -/
lemma sum_infinitePlace_algebraMap (g : ℝ → ℝ) (x : K) :
    ∑ w : InfinitePlace L, (w.mult : ℝ) * g (w (algebraMap K L x)) =
      (Module.finrank K L : ℝ) * ∑ v : InfinitePlace K, (v.mult : ℝ) * g (v x) := by
  classical
  rw [sum_infinitePlace_eq_sum_embeddings (F := L) g (algebraMap K L x),
    sum_infinitePlace_eq_sum_embeddings (F := K) g x]
  rw [← Finset.sum_fiberwise Finset.univ (fun ψ : L →+* ℂ => ψ.comp (algebraMap K L))
    (fun ψ => g ‖ψ (algebraMap K L x)‖)]
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun φ _ => ?_
  have hconst : ∀ ψ ∈ Finset.univ.filter (fun ψ : L →+* ℂ => ψ.comp (algebraMap K L) = φ),
      g ‖ψ (algebraMap K L x)‖ = g ‖φ x‖ := by
    intro ψ hψ
    have hEq := (Finset.mem_filter.mp hψ).2
    have hval : ψ (algebraMap K L x) = φ x := by
      simpa using RingHom.congr_fun hEq x
    rw [hval]
  rw [Finset.sum_congr rfl hconst, Finset.sum_const, nsmul_eq_mul]
  congr 1
  let _ : Algebra K ℂ := φ.toAlgebra
  have : FiniteDimensional K L := Module.Finite.of_restrictScalars_finite ℚ K L
  have hcard_alg : Fintype.card (L →ₐ[K] ℂ) = Module.finrank K L :=
    AlgHom.card K L ℂ
  have hbij : (Finset.univ.filter (fun ψ : L →+* ℂ => ψ.comp (algebraMap K L) = φ)).card =
      Fintype.card (L →ₐ[K] ℂ) := by
    rw [← Fintype.card_coe]
    refine Fintype.card_congr ?_
    exact
      { toFun := fun ⟨ψ, hψ⟩ =>
          { toRingHom := ψ
            commutes' := fun r => RingHom.congr_fun (Finset.mem_filter.mp hψ).2 r }
        invFun := fun f => ⟨f.toRingHom, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
          ext r; exact f.commutes r⟩⟩
        left_inv := fun ⟨_, _⟩ => by ext; rfl
        right_inv := fun _ => by ext; rfl }
  rw [hbij, hcard_alg]

/-- Finite-place Weil height extension identity:
`∑ᶠ w : FinitePlace L, Real.posLog (w (algebraMap K L x)) = finrank K L * ∑ᶠ v : FinitePlace K, Real.posLog (v x)`. -/
lemma sum_finitePlace_posLog_algebraMap (x : K) :
    (∑ᶠ w : FinitePlace L, Real.posLog (w (algebraMap K L x))) =
      (Module.finrank K L : ℝ) * ∑ᶠ v : FinitePlace K, Real.posLog (v x) := by
  classical
  by_cases hx : x = 0
  · subst hx; simp [Real.posLog_zero]
  have hsupp_K : (Function.support (fun v : FinitePlace K => Real.posLog (v x))).Finite := by
    refine (FinitePlace.hasFiniteMulSupport hx).subset ?_
    intro v hv
    simp only [Function.mem_support, ne_eq] at hv
    simp only [Function.mem_mulSupport, ne_eq]
    intro h1; rw [h1, Real.posLog_one] at hv; exact hv rfl
  have hxL : algebraMap K L x ≠ 0 := mt (map_eq_zero_iff _ (algebraMap K L).injective).mp hx
  have hsupp_L : (Function.support (fun w : FinitePlace L => Real.posLog (w (algebraMap K L x)))).Finite := by
    refine (FinitePlace.hasFiniteMulSupport hxL).subset ?_
    intro w hw
    simp only [Function.mem_support, ne_eq] at hw
    simp only [Function.mem_mulSupport, ne_eq]
    intro h1; rw [h1, Real.posLog_one] at hw; exact hw rfl
  rw [finsum_eq_sum_of_support_subset _ (s := hsupp_L.toFinset) (fun w hw => hsupp_L.mem_toFinset.mpr hw)]
  rw [finsum_eq_sum_of_support_subset _ (s := hsupp_K.toFinset) (fun v hv => hsupp_K.mem_toFinset.mpr hv)]
  have himg : ∀ w ∈ hsupp_L.toFinset, finitePlaceUnder (K := K) w ∈ hsupp_K.toFinset := by
    intro w hw
    rw [Set.Finite.mem_toFinset] at hw ⊢
    simp only [Function.mem_support, ne_eq] at hw ⊢
    intro hv0
    have hpow := finitePlace_algebraMap_eq_pow (K := K) w x
    have hdeg_nn : (0 : ℝ) ≤ ((w.maximalIdeal.asIdeal.ramificationIdx (𝓞 K) *
        w.maximalIdeal.asIdeal.inertiaDeg (𝓞 K) : ℕ) : ℝ) := Nat.cast_nonneg _
    rw [hpow, ← Real.rpow_natCast, posLog_rpow_of_nonneg (apply_nonneg _ x) hdeg_nn, hv0, mul_zero] at hw
    exact hw rfl
  rw [← Finset.sum_fiberwise_of_maps_to himg]
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun v hv => ?_
  have hpos_v : Real.posLog (v x) ≠ 0 := hsupp_K.mem_toFinset.mp hv
  have hterm : ∀ w : FinitePlace L, finitePlaceUnder (K := K) w = v →
      Real.posLog (w (algebraMap K L x)) =
        ((w.maximalIdeal.asIdeal.ramificationIdx (𝓞 K) *
          w.maximalIdeal.asIdeal.inertiaDeg (𝓞 K) : ℕ) : ℝ) * Real.posLog (v x) := by
    intro w hwv
    rw [finitePlace_algebraMap_eq_pow (K := K) w x, hwv, ← Real.rpow_natCast,
      posLog_rpow_of_nonneg (apply_nonneg v x) (Nat.cast_nonneg _)]
  have hmem_L : ∀ w : FinitePlace L, finitePlaceUnder (K := K) w = v → w ∈ hsupp_L.toFinset := by
    intro w hwv
    rw [Set.Finite.mem_toFinset, Function.mem_support, hterm w hwv]
    have : w.maximalIdeal.asIdeal.IsPrime := w.maximalIdeal.isPrime
    have : Module.Finite (𝓞 K) (𝓞 L) := Module.Finite.of_restrictScalars_finite ℤ (𝓞 K) (𝓞 L)
    have hdeg_pos : 0 < w.maximalIdeal.asIdeal.ramificationIdx (𝓞 K) *
        w.maximalIdeal.asIdeal.inertiaDeg (𝓞 K) :=
      Nat.mul_pos (w.maximalIdeal.asIdeal.ramificationIdx_pos (𝓞 K))
        (w.maximalIdeal.asIdeal.inertiaDeg_pos (𝓞 K))
    exact mul_ne_zero (Nat.cast_ne_zero.mpr hdeg_pos.ne') hpos_v
  have hweight := sum_placeWeight_over_place (K := K) (L := L) v
  have hfib_sum :
      ∑ w ∈ hsupp_L.toFinset.filter (fun w => finitePlaceUnder (K := K) w = v),
        Real.posLog (w (algebraMap K L x)) =
      (∑ w ∈ hsupp_L.toFinset.filter (fun w => finitePlaceUnder (K := K) w = v),
        ((w.maximalIdeal.asIdeal.ramificationIdx (𝓞 K) *
          w.maximalIdeal.asIdeal.inertiaDeg (𝓞 K) : ℕ) : ℝ)) * Real.posLog (v x) := by
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun w hw => hterm w (Finset.mem_filter.mp hw).2
  rw [hfib_sum]
  congr 1
  have hsum_w :
      ∑ w ∈ hsupp_L.toFinset.filter (fun w => finitePlaceUnder (K := K) w = v), placeWeight w =
        placeWeight v := by
    rw [← hweight, finsum_eq_sum_of_support_subset _
      (s := hsupp_L.toFinset.filter (fun w => finitePlaceUnder (K := K) w = v))]
    · refine Finset.sum_congr rfl fun w hw => by rw [ite_eq_left (Finset.mem_filter.mp hw).2]
    · intro w hw
      simp only [Function.mem_support, ne_eq] at hw
      by_cases hwv : finitePlaceUnder (K := K) w = v
      · exact Finset.mem_filter.mpr ⟨hmem_L w hwv, hwv⟩
      · exact absurd (ite_eq_right hwv) hw
  have hrew :
      ∑ w ∈ hsupp_L.toFinset.filter (fun w => finitePlaceUnder (K := K) w = v), placeWeight w =
      ((placeLocalDeg v : ℝ) / (Module.finrank ℚ L : ℝ)) *
        ∑ w ∈ hsupp_L.toFinset.filter (fun w => finitePlaceUnder (K := K) w = v),
          ((w.maximalIdeal.asIdeal.ramificationIdx (𝓞 K) *
            w.maximalIdeal.asIdeal.inertiaDeg (𝓞 K) : ℕ) : ℝ) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun w hw => ?_
    unfold placeWeight
    rw [placeLocalDeg_eq_mul_rel (K := K) w, (Finset.mem_filter.mp hw).2]
    push_cast; ring
  rw [hrew] at hsum_w
  unfold placeWeight at hsum_w
  have htower : (Module.finrank ℚ L : ℝ) = (Module.finrank ℚ K : ℝ) * (Module.finrank K L : ℝ) := by
    exact_mod_cast (Module.finrank_mul_finrank ℚ K L).symm
  have hdv : (placeLocalDeg v : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (placeLocalDeg_pos v).ne'
  have hQ : (Module.finrank ℚ K : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Module.finrank_pos.ne'
  have hKL : (Module.finrank K L : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Module.finrank_pos.ne'
  rw [htower] at hsum_w
  have hmul : (placeLocalDeg v : ℝ) / ((Module.finrank ℚ K : ℝ) * (Module.finrank K L : ℝ)) *
      (∑ w ∈ hsupp_L.toFinset.filter (fun w => finitePlaceUnder (K := K) w = v),
        ((w.maximalIdeal.asIdeal.ramificationIdx (𝓞 K) *
          w.maximalIdeal.asIdeal.inertiaDeg (𝓞 K) : ℕ) : ℝ)) *
      ((Module.finrank ℚ K : ℝ) * (Module.finrank K L : ℝ)) =
      (placeLocalDeg v : ℝ) / (Module.finrank ℚ K : ℝ) *
      ((Module.finrank ℚ K : ℝ) * (Module.finrank K L : ℝ)) :=
    congrArg (· * ((Module.finrank ℚ K : ℝ) * (Module.finrank K L : ℝ))) hsum_w
  field_simp [hdv, hQ, hKL] at hmul
  exact hmul

/-- **Weil Logarithmic Height Extension Theorem:**
`Height.logHeight₁ (algebraMap K L x) = (Module.finrank K L : ℝ) * Height.logHeight₁ x`. -/
theorem logHeight₁_algebraMap (x : K) :
    Height.logHeight₁ (algebraMap K L x) = (Module.finrank K L : ℝ) * Height.logHeight₁ x := by
  rw [NumberField.logHeight₁_eq, NumberField.logHeight₁_eq]
  change (∑ w : InfinitePlace L, (w.mult : ℝ) * Real.posLog (w (algebraMap K L x))) +
      (∑ᶠ w : FinitePlace L, Real.posLog (w (algebraMap K L x))) =
    (Module.finrank K L : ℝ) *
      ((∑ v : InfinitePlace K, (v.mult : ℝ) * Real.posLog (v x)) +
        (∑ᶠ v : FinitePlace K, Real.posLog (v x)))
  rw [sum_infinitePlace_algebraMap (K := K) (L := L) Real.posLog x,
    sum_finitePlace_posLog_algebraMap (K := K) (L := L) x]
  ring

/-- **Absolute Logarithmic Height Formula over any Number Field `F`:**
Mathlib's `NumberField.absLogHeight₁ x` equals `Height.logHeight₁ x / (Module.finrank ℚ F : ℝ)`. -/
theorem absLogHeight₁_eq_logHeight₁_div_finrank {F : Type*} [Field F] [NumberField F] (x : F) :
    NumberField.absLogHeight₁ x = Height.logHeight₁ x / (Module.finrank ℚ F : ℝ) := by
  have hint : IsIntegral ℚ x := Algebra.IsIntegral.isIntegral x
  have : FiniteDimensional ℚ (IntermediateField.adjoin ℚ ({x} : Set F)) :=
    IntermediateField.adjoin.finiteDimensional hint
  have : NumberField (IntermediateField.adjoin ℚ ({x} : Set F)) := {}
  unfold NumberField.absLogHeight₁ NumberField.absMulHeight₁
  rw [dite_eq_left hint]
  set E := IntermediateField.adjoin ℚ ({x} : Set F)
  set gen : E := IntermediateField.AdjoinSimple.gen ℚ x
  have hmul_pos : 0 < Height.mulHeight₁ gen := lt_of_lt_of_le zero_lt_one (Height.one_le_mulHeight₁ gen)
  rw [Real.log_rpow hmul_pos, ← Height.logHeight₁_eq_log_mulHeight₁]
  have hgen_map : algebraMap E F gen = x := rfl
  have hext := logHeight₁_algebraMap (K := E) (L := F) gen
  rw [hgen_map] at hext
  have htower : Module.finrank ℚ E * Module.finrank E F = Module.finrank ℚ F :=
    Module.finrank_mul_finrank ℚ E F
  have hE_ne : (Module.finrank ℚ E : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Module.finrank_pos.ne'
  have hEF_ne : (Module.finrank E F : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Module.finrank_pos.ne'
  rw [hext, ← htower]
  push_cast
  dsimp only [E] at hE_ne hEF_ne ⊢
  field_simp [hE_ne, hEF_ne]

end ExtensionAndHeight

section InitialDisksAndPuiseux

variable {F : Type*} [Field F] [NumberField F]

/-- Empty difference set gives `initialDiskRadius ∅ v = 1`. -/
theorem initialDiskRadius_empty (v : FinitePlace F) :
    initialDiskRadius (∅ : Finset F) v = 1 := by
  unfold initialDiskRadius
  simp

/-- `initialDiskRadius D v ≤ 1`. -/
theorem initialDiskRadius_le_one (D : Finset F) (v : FinitePlace F) :
    initialDiskRadius D v ≤ 1 := by
  unfold initialDiskRadius
  exact Finset.min'_le _ 1 (Finset.mem_insert_self 1 _)

/-- `initialDiskRadius D v ≤ paperAbsVal v d` for every `d ∈ D`. -/
theorem initialDiskRadius_le_paperAbsVal {D : Finset F} {d : F} (hd : d ∈ D) (v : FinitePlace F) :
    initialDiskRadius D v ≤ paperAbsVal v d := by
  unfold initialDiskRadius
  exact Finset.min'_le _ _ (Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ hd))

/-- `0 < initialDiskRadius D v` whenever all `d ∈ D` are nonzero. -/
theorem initialDiskRadius_pos {D : Finset F} (hD : ∀ d ∈ D, d ≠ 0) (v : FinitePlace F) :
    0 < initialDiskRadius D v := by
  unfold initialDiskRadius
  have hmem := Finset.min'_mem (insert (1 : ℝ) (D.image (paperAbsVal v))) (Finset.insert_nonempty _ _)
  rcases Finset.mem_insert.mp hmem with h1 | himg
  · rw [h1]; exact zero_lt_one
  · rcases Finset.mem_image.mp himg with ⟨d, hd, hEq⟩
    rw [← hEq]
    exact paperAbsVal_pos v (hD d hd)

/-- `initialDiskRadius D v = 1` away from a fixed finite set of finite places (`v1` line 678). -/
theorem initialDiskRadius_ne_one_finite {D : Finset F} (hD : ∀ d ∈ D, d ≠ 0) :
    { v : FinitePlace F | initialDiskRadius D v ≠ 1 }.Finite := by
  have hU : (⋃ d ∈ D, { v : FinitePlace F | v d ≠ 1 }).Finite :=
    D.finite_toSet.biUnion fun d hd => FinitePlace.hasFiniteMulSupport (hD d hd)
  refine hU.subset ?_
  intro v hv
  simp only [Set.mem_ofPred_eq] at hv
  have hmem := Finset.min'_mem (insert (1 : ℝ) (D.image (paperAbsVal v))) (Finset.insert_nonempty _ _)
  rcases Finset.mem_insert.mp hmem with h1 | himg
  · exact absurd h1 hv
  · rcases Finset.mem_image.mp himg with ⟨d, hd, hEq⟩
    refine Set.mem_iUnion₂.mpr ⟨d, hd, ?_⟩
    intro hvd1
    apply hv
    change (insert (1 : ℝ) (D.image (paperAbsVal v))).min' _ = 1
    rw [← hEq]
    unfold paperAbsVal
    rw [hvd1, Real.one_rpow]

/-- Pointwise log bound: `Real.log (initialDiskRadius D v)⁻¹ ≤ ∑ d ∈ D, Real.posLog (paperAbsVal v d⁻¹)`. -/
lemma log_initialDiskRadius_inv_le_sum_posLog {D : Finset F} (_hD : ∀ d ∈ D, d ≠ 0)
    (v : FinitePlace F) :
    Real.log (initialDiskRadius D v)⁻¹ ≤ ∑ d ∈ D, Real.posLog (paperAbsVal v d⁻¹) := by
  have hmem := Finset.min'_mem (insert (1 : ℝ) (D.image (paperAbsVal v))) (Finset.insert_nonempty _ _)
  rcases Finset.mem_insert.mp hmem with h1 | himg
  · change initialDiskRadius D v = 1 at h1
    rw [h1, inv_one, Real.log_one]
    exact Finset.sum_nonneg fun d _ => Real.posLog_nonneg
  · rcases Finset.mem_image.mp himg with ⟨d₀, hd₀, hEq⟩
    change paperAbsVal v d₀ = initialDiskRadius D v at hEq
    rw [← hEq, ← paperAbsVal_inv]
    calc Real.log (paperAbsVal v d₀⁻¹)
        ≤ Real.posLog (paperAbsVal v d₀⁻¹) := le_max_right 0 _
      _ ≤ ∑ d ∈ D, Real.posLog (paperAbsVal v d⁻¹) :=
          Finset.single_le_sum (f := fun d => Real.posLog (paperAbsVal v d⁻¹))
            (fun _ _ => Real.posLog_nonneg) hd₀

/-- **Section 3.2 Initial-Disk Absolute Height Bound (`v1` lines 678--681):**
For ANY number field `F` and ANY finite set `D : Finset F` of nonzero differences (including
`D = ∅`),
  `∑ᶠ v : FinitePlace F, placeWeight v * Real.log (initialDiskRadius D v)⁻¹ ≤ ∑ d ∈ D, NumberField.absLogHeight₁ d⁻¹`. -/
theorem sum_initial_disk_log_inv_le_absLogHeight {D : Finset F} (hD : ∀ d ∈ D, d ≠ 0) :
    (∑ᶠ v : FinitePlace F, placeWeight v * Real.log (initialDiskRadius D v)⁻¹) ≤
      ∑ d ∈ D, NumberField.absLogHeight₁ d⁻¹ := by
  classical
  have hfin_a : { v : FinitePlace F | initialDiskRadius D v ≠ 1 }.Finite :=
    initialDiskRadius_ne_one_finite hD
  have hsupp_lhs :
      (Function.support (fun v : FinitePlace F =>
        placeWeight v * Real.log (initialDiskRadius D v)⁻¹)).Finite := by
    refine hfin_a.subset ?_
    intro v hv
    simp only [Function.mem_support, ne_eq] at hv
    intro h1; rw [h1, inv_one, Real.log_one, mul_zero] at hv; exact hv rfl
  have hfin_d : ∀ d ∈ D, (Function.support (fun v : FinitePlace F => Real.posLog (v d⁻¹))).Finite := by
    intro d hd
    refine (FinitePlace.hasFiniteMulSupport (inv_ne_zero (hD d hd))).subset ?_
    intro v hv
    simp only [Function.mem_support, ne_eq] at hv
    simp only [Function.mem_mulSupport, ne_eq]
    intro h1; rw [h1, Real.posLog_one] at hv; exact hv rfl
  let S : Finset (FinitePlace F) :=
    hsupp_lhs.toFinset ∪ D.biUnion (fun d => if hd : d ∈ D then (hfin_d d hd).toFinset else ∅)
  rw [finsum_eq_sum_of_support_subset _ (s := S) (fun v hv =>
    Finset.mem_union_left _ (hsupp_lhs.mem_toFinset.mpr hv))]
  calc
    ∑ v ∈ S, placeWeight v * Real.log (initialDiskRadius D v)⁻¹
        ≤ ∑ v ∈ S, placeWeight v * (∑ d ∈ D, Real.posLog (paperAbsVal v d⁻¹)) := by
          refine Finset.sum_le_sum fun v _ =>
            mul_le_mul_of_nonneg_left (log_initialDiskRadius_inv_le_sum_posLog hD v)
              (placeWeight_pos v).le
    _ = ∑ d ∈ D, ∑ v ∈ S, placeWeight v * Real.posLog (paperAbsVal v d⁻¹) := by
          simp_rw [Finset.mul_sum]; exact Finset.sum_comm
    _ = ∑ d ∈ D, (Module.finrank ℚ F : ℝ)⁻¹ * (∑ v ∈ S, Real.posLog (v d⁻¹)) := by
          refine Finset.sum_congr rfl fun d _ => ?_
          simp_rw [placeWeight_mul_posLog_paperAbsVal, ← Finset.mul_sum]
    _ = ∑ d ∈ D, (Module.finrank ℚ F : ℝ)⁻¹ * (∑ᶠ v : FinitePlace F, Real.posLog (v d⁻¹)) := by
          refine Finset.sum_congr rfl fun d hd => ?_
          congr 1
          rw [finsum_eq_sum_of_support_subset _ (s := S)]
          intro v hv
          refine Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨d, hd, ?_⟩)
          rw [dite_eq_left hd]
          exact (hfin_d d hd).mem_toFinset.mpr hv
    _ ≤ ∑ d ∈ D, NumberField.absLogHeight₁ d⁻¹ := by
          refine Finset.sum_le_sum fun d _ => ?_
          rw [absLogHeight₁_eq_logHeight₁_div_finrank, div_eq_inv_mul, NumberField.logHeight₁_eq]
          refine mul_le_mul_of_nonneg_left ?_ (inv_nonneg.mpr (Nat.cast_nonneg _))
          have hinf_nn : 0 ≤ ∑ w : InfinitePlace F, (w.mult : ℝ) * Real.posLog (w d⁻¹) :=
            Finset.sum_nonneg fun w _ => mul_nonneg (Nat.cast_nonneg _) Real.posLog_nonneg
          linarith

/-- **Section 3.2 Puiseux Power-Substitution Radius Identity (`v1` lines 685--698):**
For fixed positive integer `m₀`, applying radius `a_v^{1/m₀}` in `t` with loss `p^{-L_p}` and
raising to the `m₀`-th power gives `R_v = a_v * p^{-m₀ * L_p}` with NO extra factor `e`. -/
theorem puiseuxRadius_eq_pow_marked {n ℓ cardG m₀ : ℕ} (hm₀ : 0 < m₀)
    {D : Finset F} (hD : ∀ d ∈ D, d ≠ 0) (v : FinitePlace F) :
    ((initialDiskRadius D v) ^ ((1 : ℝ) / (m₀ : ℝ)) *
      ((placePrime v : ℝ) ^ (-(radiusLossExponent n ℓ (placePrime v) cardG)))) ^ m₀ =
    puiseuxRadius n ℓ cardG m₀ D v := by
  unfold puiseuxRadius
  have ha_pos : 0 < initialDiskRadius D v := initialDiskRadius_pos hD v
  have hp_pos : (0 : ℝ) < (placePrime v : ℝ) := Nat.cast_pos.mpr (placePrime_prime v).pos
  have hm₀_ne : (m₀ : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hm₀.ne'
  rw [mul_pow, ← Real.rpow_natCast, ← Real.rpow_natCast,
    ← Real.rpow_mul ha_pos.le, ← Real.rpow_mul hp_pos.le]
  congr 1
  · rw [one_div, inv_mul_cancel₀ hm₀_ne, Real.rpow_one]
  · congr 1; ring

/-- **Section 3.2 `t`-Coordinate Marking Extension & Power-Substitution Radius Identity (`v1` lines 689--700):**
At any finite place `v` of `F` with `p = placePrime v`, given `MarkedTorsorRadiusInputC97` in the
`t`-coordinate with initial radius `a_v^{1/m₀}`, `prop_3_2_marked_radius` extends the marking in
`t` to `r_t = a_v^{1/m₀} * p^{-L_p}`, and raising to `m₀` gives `r_t ^ m₀ = R_v = a_v * p^{-m₀ L_p}`
with no extra factor `e`. (Analytic Puiseux series convergence in `w = t^{m₀}` allowing
`w^{1/(m₀ e)}` on `0 < |w|_v < R_v` is the geometric power-substitution interpretation of this
`t`-coordinate marking extension and radius identity, not encoded as a separate series object here.) -/
theorem puiseux_t_marking_of_prop_3_2
    {n ℓ m₀ : ℕ} [Fact ℓ.Prime] (hm₀ : 0 < m₀)
    (G : Subgroup (Matrix.GeneralLinearGroup (Fin n) (ZMod ℓ)))
    {D : Finset F} (hD : ∀ d ∈ D, d ≠ 0)
    (v : FinitePlace F) (e : ℕ)
    (inp : letI : Fact (placePrime v).Prime := placePrime_fact v
      MarkedTorsorRadiusInputC97 n ℓ (placePrime v)
        ((initialDiskRadius D v) ^ ((1 : ℝ) / (m₀ : ℝ))) e G)
    (hprop32 : ∀ (p : ℕ) [Fact p.Prime] (a : ℝ) (e : ℕ)
      (inp : MarkedTorsorRadiusInputC97 n ℓ p a e G),
      inp.MarkingExtends (a * (p : ℝ) ^ (-(radiusLossExponent n ℓ p (Nat.card G))))) :
    letI : Fact (placePrime v).Prime := placePrime_fact v
    let r_t := (initialDiskRadius D v) ^ ((1 : ℝ) / (m₀ : ℝ)) *
      ((placePrime v : ℝ) ^ (-(radiusLossExponent n ℓ (placePrime v) (Nat.card G))))
    inp.MarkingExtends r_t ∧ r_t ^ m₀ = puiseuxRadius n ℓ (Nat.card G) m₀ D v := by
  let _ : Fact (placePrime v).Prime := placePrime_fact v
  exact ⟨hprop32 (placePrime v) _ e inp, puiseuxRadius_eq_pow_marked hm₀ hD v⟩

/-- Pointwise log-loss identity at a finite place `v`:
`Real.log (initialDiskRadius D v / puiseuxRadius n ℓ cardG m₀ D v) = m₀ * L_{p_v} * log p_v`. -/
lemma log_initialDiskRadius_div_puiseuxRadius {n ℓ cardG m₀ : ℕ}
    {D : Finset F} (hD : ∀ d ∈ D, d ≠ 0) (v : FinitePlace F) :
    Real.log (initialDiskRadius D v / puiseuxRadius n ℓ cardG m₀ D v) =
      (m₀ : ℝ) * radiusLossExponent n ℓ (placePrime v) cardG * Real.log (placePrime v : ℝ) := by
  unfold puiseuxRadius
  have ha_pos : 0 < initialDiskRadius D v := initialDiskRadius_pos hD v
  have hp_pos : (0 : ℝ) < (placePrime v : ℝ) := Nat.cast_pos.mpr (placePrime_prime v).pos
  have hdiv : initialDiskRadius D v /
      (initialDiskRadius D v *
        (placePrime v : ℝ) ^ (-((m₀ : ℝ) * radiusLossExponent n ℓ (placePrime v) cardG))) =
      (placePrime v : ℝ) ^ ((m₀ : ℝ) * radiusLossExponent n ℓ (placePrime v) cardG) := by
    rw [div_mul_eq_div_div, div_self ha_pos.ne', one_div, ← Real.rpow_neg hp_pos.le, neg_neg]
  rw [hdiv, Real.log_rpow hp_pos]

/-- **Section 3.2 Full-Fiber Place-to-Prime Equality & Global Radius-Loss Bound (`v1` lines 699--705):**
For ANY number field `F`, ANY finite set `D : Finset F` of nonzero differences, ANY fixed `m₀ : ℕ`,
and ANY finite set `S : Finset ℕ` of primes covering ALL nonzero losses (`ℓ ∈ S` and every prime
divisor of `Nat.card G` lies in `S`):
1. Exact place-to-prime equality using full fiber weights `∑_{v ∣ p} n_v = 1`:
   `∑ᶠ v : FinitePlace F, placeWeight v * Real.log (a_v / R_v) = m₀ * ∑ p ∈ S, L_p * log p`,
2. Global upper bound (`v1` line 701):
   `∑ᶠ v : FinitePlace F, placeWeight v * Real.log (a_v / R_v) ≤ m₀ * (2n + 2 + 2 C_n n²) * log ℓ`. -/
theorem sum_placeWeight_puiseux_loss_eq_and_le
    {n ℓ m₀ : ℕ} [Fact ℓ.Prime] (hn : 1 ≤ n) (hℓ : max 2 n < ℓ)
    (G : Subgroup (Matrix.GeneralLinearGroup (Fin n) (ZMod ℓ)))
    {D : Finset F} (hD : ∀ d ∈ D, d ≠ 0)
    (S : Finset ℕ) (hS_prime : ∀ p ∈ S, p.Prime) (hℓS : ℓ ∈ S)
    (hG_dvd : ∀ p : ℕ, p.Prime → p ∣ Nat.card G → p ∈ S) :
    (∑ᶠ v : FinitePlace F,
      placeWeight v * Real.log (initialDiskRadius D v / puiseuxRadius n ℓ (Nat.card G) m₀ D v)) =
      (m₀ : ℝ) * (S.sum fun p => radiusLossExponent n ℓ p (Nat.card G) * Real.log (p : ℝ)) ∧
    (∑ᶠ v : FinitePlace F,
      placeWeight v * Real.log (initialDiskRadius D v / puiseuxRadius n ℓ (Nat.card G) m₀ D v)) ≤
      (m₀ : ℝ) * (((2 * n + 2 + 2 * tameBound n * n ^ 2 : ℕ) : ℝ) * Real.log (ℓ : ℝ)) := by
  classical
  have hloss_zero_outside : ∀ v : FinitePlace F, placePrime v ∉ S →
      radiusLossExponent n ℓ (placePrime v) (Nat.card G) = 0 := by
    intro v hvS
    unfold radiusLossExponent
    have hne : placePrime v ≠ ℓ := fun heq => hvS (heq ▸ hℓS)
    rw [ite_eq_right hne]
    have hndvd : ¬ placePrime v ∣ Nat.card G := fun hd => hvS (hG_dvd _ (placePrime_prime v) hd)
    have hfac0 : (Nat.card G).factorization (placePrime v) = 0 :=
      Nat.factorization_eq_zero_of_not_dvd hndvd
    rw [hfac0]; simp
  have hfib_fin : ∀ p ∈ S, { v : FinitePlace F | placePrime v = p }.Finite :=
    fun p hpS => finite_places_over_prime (hS_prime p hpS)
  let V : Finset (FinitePlace F) :=
    S.biUnion fun p => if hp : p ∈ S then (hfib_fin p hp).toFinset else ∅
  have hmem_V : ∀ v : FinitePlace F, placePrime v ∈ S → v ∈ V := by
    intro v hvS
    refine Finset.mem_biUnion.mpr ⟨placePrime v, hvS, ?_⟩
    rw [dite_eq_left hvS, Set.Finite.mem_toFinset]
    rfl
  have hEq :
      (∑ᶠ v : FinitePlace F,
        placeWeight v * Real.log (initialDiskRadius D v / puiseuxRadius n ℓ (Nat.card G) m₀ D v)) =
      (m₀ : ℝ) * (S.sum fun p => radiusLossExponent n ℓ p (Nat.card G) * Real.log (p : ℝ)) := by
    rw [finsum_eq_sum_of_support_subset _ (s := V)]
    · simp_rw [log_initialDiskRadius_div_puiseuxRadius hD]
      have himg : ∀ v ∈ V, placePrime v ∈ S := by
        intro v hv
        rcases Finset.mem_biUnion.mp hv with ⟨p, hpS, hv'⟩
        rw [dite_eq_left hpS, Set.Finite.mem_toFinset] at hv'
        exact hv'.symm ▸ hpS
      rw [← Finset.sum_fiberwise_of_maps_to himg, Finset.mul_sum]
      refine Finset.sum_congr rfl fun p hpS => ?_
      have hfib_eq :
          ∑ v ∈ V.filter (fun v => placePrime v = p),
            placeWeight v * ((m₀ : ℝ) * radiusLossExponent n ℓ (placePrime v) (Nat.card G) *
              Real.log (placePrime v : ℝ)) =
          (∑ v ∈ V.filter (fun v => placePrime v = p), placeWeight v) *
            ((m₀ : ℝ) * (radiusLossExponent n ℓ p (Nat.card G) * Real.log (p : ℝ))) := by
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun v hv => ?_
        rw [(Finset.mem_filter.mp hv).2]; ring
      rw [hfib_eq]
      have hweight := sum_placeWeight_over_prime (F := F) (hS_prime p hpS)
      have hsum1 : ∑ v ∈ V.filter (fun v => placePrime v = p), placeWeight v = 1 := by
        rw [← hweight, finsum_eq_sum_of_support_subset _ (s := V.filter (fun v => placePrime v = p))]
        · refine Finset.sum_congr rfl fun v hv => by rw [ite_eq_left (Finset.mem_filter.mp hv).2]
        · intro v hv
          simp only [Function.mem_support, ne_eq] at hv
          by_cases hvp : placePrime v = p
          · exact Finset.mem_filter.mpr ⟨hmem_V v (hvp.symm ▸ hpS), hvp⟩
          · exact absurd (ite_eq_right hvp) hv
      rw [hsum1, one_mul]
    · intro v hv
      simp only [Function.mem_support, ne_eq] at hv
      by_contra hnot
      have hvS : placePrime v ∉ S := fun h => hnot (hmem_V v h)
      rw [log_initialDiskRadius_div_puiseuxRadius hD v, hloss_zero_outside v hvS] at hv
      simp at hv
  refine ⟨hEq, ?_⟩
  rw [hEq]
  have hbound := (Proofs.prop_3_2_marked_radius_proof hn hℓ G
    (fun D inp =>
      let hgrp := p_subgroup_exponent_nilpotency hn hℓ inp.wildGroup inp.wildGroup_isPGroup
      Proofs.lem_3_1_limit_step hn hℓ D inp hgrp.1 hgrp.2)
    (fun p _ hpℓ P hP => lem_3_3_tame_action_proof hpℓ P hP)).2
  exact hbound S (m₀ : ℝ) (Nat.cast_nonneg m₀) hS_prime hℓS

/-- **Section 3.2 Common-Chart Minimum Radius Bound (`v1` lines 705--706):**
For a nonempty finite family of charts `c : ι` with difference sets `D c` (nonzero), power-substitution
exponents `m₀ c`, and groups `G c ≤ GL_n(F_ℓ)`, taking the chart-wise minimum initial radius
`a_common v = min_c a_{c,v}` and common Puiseux radius `R_common v = min_c R_{c,v}` bounds
`∑ᶠ v, n_v * log (a_common v / R_common v)` by the sum over the fixed charts `c : ι`. -/
theorem sum_placeWeight_common_chart_loss_le
    {ι : Type*} [Fintype ι] [Nonempty ι]
    {n ℓ : ℕ} [Fact ℓ.Prime]
    (D : ι → Finset F) (hD : ∀ c, ∀ d ∈ D c, d ≠ 0)
    (m₀ : ι → ℕ)
    (G : ι → Subgroup (Matrix.GeneralLinearGroup (Fin n) (ZMod ℓ))) :
    let a_common : FinitePlace F → ℝ := fun v =>
      Finset.univ.inf' Finset.univ_nonempty (fun c => initialDiskRadius (D c) v)
    let R_common : FinitePlace F → ℝ := fun v =>
      Finset.univ.inf' Finset.univ_nonempty
        (fun c => puiseuxRadius n ℓ (Nat.card (G c)) (m₀ c) (D c) v)
    (∑ᶠ v : FinitePlace F, placeWeight v * Real.log (a_common v / R_common v)) ≤
      ∑ c : ι, ∑ᶠ v : FinitePlace F,
        placeWeight v * Real.log
          (initialDiskRadius (D c) v / puiseuxRadius n ℓ (Nat.card (G c)) (m₀ c) (D c) v) := by
  classical
  intro a_common R_common
  have hloss_nn : ∀ c (v : FinitePlace F),
      0 ≤ Real.log (initialDiskRadius (D c) v /
        puiseuxRadius n ℓ (Nat.card (G c)) (m₀ c) (D c) v) := by
    intro c v
    rw [log_initialDiskRadius_div_puiseuxRadius (hD c) v]
    have hp1 : (1 : ℝ) ≤ (placePrime v : ℝ) := by
      exact_mod_cast (placePrime_prime v).one_lt.le
    have hL_nn : 0 ≤ radiusLossExponent n ℓ (placePrime v) (Nat.card (G c)) := by
      unfold radiusLossExponent; split_ifs <;> positivity
    exact mul_nonneg (mul_nonneg (Nat.cast_nonneg _) hL_nn) (Real.log_nonneg hp1)
  have hpt : ∀ v : FinitePlace F,
      Real.log (a_common v / R_common v) ≤
        ∑ c : ι, Real.log (initialDiskRadius (D c) v /
          puiseuxRadius n ℓ (Nat.card (G c)) (m₀ c) (D c) v) := by
    intro v
    obtain ⟨c₀, _, hc₀⟩ := Finset.exists_mem_eq_inf' Finset.univ_nonempty
      (fun c : ι => puiseuxRadius n ℓ (Nat.card (G c)) (m₀ c) (D c) v)
    have hR_pos : 0 < R_common v := by
      change 0 < Finset.univ.inf' Finset.univ_nonempty _
      rw [hc₀]
      unfold puiseuxRadius
      exact mul_pos (initialDiskRadius_pos (hD c₀) v)
        (Real.rpow_pos_of_pos (Nat.cast_pos.mpr (placePrime_prime v).pos) _)
    have ha_pos : 0 < a_common v := by
      obtain ⟨c₁, _, hc₁⟩ := Finset.exists_mem_eq_inf' Finset.univ_nonempty
        (fun c : ι => initialDiskRadius (D c) v)
      change 0 < Finset.univ.inf' Finset.univ_nonempty _
      rw [hc₁]
      exact initialDiskRadius_pos (hD c₁) v
    have hle_div : a_common v / R_common v ≤
        initialDiskRadius (D c₀) v / puiseuxRadius n ℓ (Nat.card (G c₀)) (m₀ c₀) (D c₀) v := by
      have h1 : a_common v ≤ initialDiskRadius (D c₀) v :=
        Finset.inf'_le (fun c : ι => initialDiskRadius (D c) v) (Finset.mem_univ c₀)
      have h2 : R_common v = puiseuxRadius n ℓ (Nat.card (G c₀)) (m₀ c₀) (D c₀) v := hc₀
      rw [h2]
      exact div_le_div_of_nonneg_right h1 (h2 ▸ hR_pos.le)
    calc Real.log (a_common v / R_common v)
        ≤ Real.log (initialDiskRadius (D c₀) v /
            puiseuxRadius n ℓ (Nat.card (G c₀)) (m₀ c₀) (D c₀) v) :=
          Real.log_le_log (div_pos ha_pos hR_pos) hle_div
      _ ≤ ∑ c : ι, Real.log (initialDiskRadius (D c) v /
            puiseuxRadius n ℓ (Nat.card (G c)) (m₀ c) (D c) v) :=
          Finset.single_le_sum (fun c _ => hloss_nn c v) (Finset.mem_univ c₀)
  have hfin_c : ∀ c : ι,
      (Function.support (fun v : FinitePlace F =>
        placeWeight v * Real.log (initialDiskRadius (D c) v /
          puiseuxRadius n ℓ (Nat.card (G c)) (m₀ c) (D c) v))).Finite := by
    intro c
    let Sc : Finset ℕ := insert ℓ (Nat.card (G c)).primeFactors
    have hSc_prime : ∀ p ∈ Sc, p.Prime := by
      intro p hp
      rcases Finset.mem_insert.mp hp with rfl | hmem
      · exact Fact.out
      · exact Nat.prime_of_mem_primeFactors hmem
    have hfib : ∀ p ∈ Sc, { v : FinitePlace F | placePrime v = p }.Finite :=
      fun p hpS => finite_places_over_prime (hSc_prime p hpS)
    refine (Sc.finite_toSet.biUnion hfib).subset ?_
    intro v hv
    simp only [Function.mem_support, ne_eq] at hv
    have hvSc : placePrime v ∈ Sc := by
      by_contra hnot
      have hne : placePrime v ≠ ℓ := fun h => hnot (Finset.mem_insert.mpr (Or.inl h))
      have hndvd : ¬ placePrime v ∣ Nat.card (G c) := fun hd =>
        hnot (Finset.mem_insert_of_mem (Nat.mem_primeFactors.mpr
          ⟨placePrime_prime v, hd, Nat.card_pos.ne'⟩))
      have hL0 : radiusLossExponent n ℓ (placePrime v) (Nat.card (G c)) = 0 := by
        unfold radiusLossExponent; rw [ite_eq_right hne, Nat.factorization_eq_zero_of_not_dvd hndvd]; simp
      rw [log_initialDiskRadius_div_puiseuxRadius (hD c) v, hL0] at hv
      simp at hv
    exact Set.mem_iUnion₂.mpr ⟨placePrime v, hvSc, rfl⟩
  let V : Finset (FinitePlace F) :=
    Finset.univ.biUnion fun c => (hfin_c c).toFinset
  have hsupp_lhs :
      Function.support (fun v : FinitePlace F =>
        placeWeight v * Real.log (a_common v / R_common v)) ⊆ (V : Set (FinitePlace F)) := by
    intro v hv
    simp only [Function.mem_support, ne_eq] at hv
    by_contra hnot
    have hzero_all : ∀ c : ι,
        Real.log (initialDiskRadius (D c) v /
          puiseuxRadius n ℓ (Nat.card (G c)) (m₀ c) (D c) v) = 0 := by
      intro c
      have hnc : v ∉ (hfin_c c).toFinset := fun hc => hnot (Finset.mem_biUnion.mpr ⟨c, Finset.mem_univ c, hc⟩)
      rw [Set.Finite.mem_toFinset, Function.mem_support, not_not] at hnc
      exact (mul_eq_zero.mp hnc).resolve_left (placeWeight_pos v).ne'
    have hR_eq_a : ∀ c : ι,
        puiseuxRadius n ℓ (Nat.card (G c)) (m₀ c) (D c) v = initialDiskRadius (D c) v := by
      intro c
      have hz := hzero_all c
      have ha_pos := initialDiskRadius_pos (hD c) v
      have hR_pos : 0 < puiseuxRadius n ℓ (Nat.card (G c)) (m₀ c) (D c) v := by
        unfold puiseuxRadius
        exact mul_pos ha_pos (Real.rpow_pos_of_pos (Nat.cast_pos.mpr (placePrime_prime v).pos) _)
      have hdiv1 : initialDiskRadius (D c) v / puiseuxRadius n ℓ (Nat.card (G c)) (m₀ c) (D c) v = 1 :=
        (Real.log_eq_zero.mp hz).resolve_left (div_pos ha_pos hR_pos).ne' |>.resolve_right
          (ne_of_gt (by linarith [div_pos ha_pos hR_pos]))
      exact ((div_eq_one_iff_eq hR_pos.ne').mp hdiv1).symm
    have hRa : R_common v = a_common v := by
      dsimp [R_common, a_common]
      exact Finset.inf'_congr Finset.univ_nonempty rfl (fun c _ => hR_eq_a c)
    have ha_pos : 0 < a_common v := by
      obtain ⟨c₁, _, hc₁⟩ := Finset.exists_mem_eq_inf' Finset.univ_nonempty
        (fun c : ι => initialDiskRadius (D c) v)
      change 0 < Finset.univ.inf' Finset.univ_nonempty _
      rw [hc₁]; exact initialDiskRadius_pos (hD c₁) v
    rw [hRa, div_self ha_pos.ne', Real.log_one, mul_zero] at hv
    exact hv rfl
  rw [finsum_eq_sum_of_support_subset _ hsupp_lhs]
  calc
    ∑ v ∈ V, placeWeight v * Real.log (a_common v / R_common v)
        ≤ ∑ v ∈ V, placeWeight v *
            ∑ c : ι, Real.log (initialDiskRadius (D c) v /
              puiseuxRadius n ℓ (Nat.card (G c)) (m₀ c) (D c) v) :=
          Finset.sum_le_sum fun v _ =>
            mul_le_mul_of_nonneg_left (hpt v) (placeWeight_pos v).le
    _ = ∑ c : ι, ∑ v ∈ V,
          placeWeight v * Real.log (initialDiskRadius (D c) v /
            puiseuxRadius n ℓ (Nat.card (G c)) (m₀ c) (D c) v) := by
          simp_rw [Finset.mul_sum]; exact Finset.sum_comm
    _ = ∑ c : ι, ∑ᶠ v : FinitePlace F,
          placeWeight v * Real.log (initialDiskRadius (D c) v /
            puiseuxRadius n ℓ (Nat.card (G c)) (m₀ c) (D c) v) := by
          refine Finset.sum_congr rfl fun c _ => ?_
          symm
          exact finsum_eq_sum_of_support_subset _ (fun v hv =>
            Finset.mem_biUnion.mpr ⟨c, Finset.mem_univ c, (hfin_c c).mem_toFinset.mpr hv⟩)

end InitialDisksAndPuiseux

section ExtensionInvariance

variable {K L : Type*} [Field K] [NumberField K] [Field L] [NumberField L] [Algebra K L]

/-- Extension invariance of initial disk radius (`v1` lines 707--709):
for `w : FinitePlace L` above `v = finitePlaceUnder w`, `initialDiskRadius (D.image (algebraMap K L)) w = initialDiskRadius D v`. -/
theorem initialDiskRadius_algebraMap [DecidableEq L] (D : Finset K) (w : FinitePlace L) :
    initialDiskRadius (D.image (algebraMap K L)) w =
      initialDiskRadius D (finitePlaceUnder (K := K) w) := by
  classical
  unfold initialDiskRadius
  have himg : (D.image (algebraMap K L)).image (paperAbsVal w) =
      D.image (paperAbsVal (finitePlaceUnder (K := K) w)) := by
    ext r
    simp only [Finset.mem_image]
    constructor
    · rintro ⟨_, ⟨d, hd, rfl⟩, rfl⟩
      exact ⟨d, hd, (paperAbsVal_algebraMap (K := K) w d).symm⟩
    · rintro ⟨d, hd, rfl⟩
      exact ⟨algebraMap K L d, ⟨d, hd, rfl⟩, paperAbsVal_algebraMap (K := K) w d⟩
  simp_rw [himg]

/-- **Section 3.2 Data-Field Extension Invariance (`v1` lines 707--709):**
Extending the data field `K ↪ L` preserves BOTH the initial-disk weighted log-sum AND the
Puiseux radius-loss weighted sum verbatim (because the absolute weights above each old place sum
to its original weight). -/
theorem extension_invariance_initial_and_puiseux [DecidableEq L]
    {n ℓ cardG m₀ : ℕ} {D : Finset K} (hD : ∀ d ∈ D, d ≠ 0) :
    (∑ᶠ w : FinitePlace L,
      placeWeight w * Real.log (initialDiskRadius (D.image (algebraMap K L)) w)⁻¹) =
      (∑ᶠ v : FinitePlace K,
        placeWeight v * Real.log (initialDiskRadius D v)⁻¹) ∧
    (∑ᶠ w : FinitePlace L,
      placeWeight w * Real.log (initialDiskRadius (D.image (algebraMap K L)) w /
        puiseuxRadius n ℓ cardG m₀ (D.image (algebraMap K L)) w)) =
      (∑ᶠ v : FinitePlace K,
        placeWeight v * Real.log (initialDiskRadius D v /
          puiseuxRadius n ℓ cardG m₀ D v)) := by
  classical
  have hD_L : ∀ d ∈ D.image (algebraMap K L), d ≠ 0 := by
    intro d hd
    rcases Finset.mem_image.mp hd with ⟨d₀, hd₀, rfl⟩
    exact mt (map_eq_zero_iff _ (algebraMap K L).injective).mp (hD d₀ hd₀)
  have hlift : ∀ (f : FinitePlace K → ℝ),
      (Function.support f).Finite →
      (∑ᶠ w : FinitePlace L, placeWeight w * f (finitePlaceUnder (K := K) w)) =
        ∑ᶠ v : FinitePlace K, placeWeight v * f v := by
    intro f hfin
    have hfib_fin : ∀ v : FinitePlace K,
        { w : FinitePlace L | finitePlaceUnder (K := K) w = v }.Finite :=
      fun v => finite_places_over_place (K := K) (L := L) v
    let VK : Finset (FinitePlace K) := hfin.toFinset
    let VL : Finset (FinitePlace L) := VK.biUnion fun v => (hfib_fin v).toFinset
    rw [finsum_eq_sum_of_support_subset _ (s := VL)]
    · rw [finsum_eq_sum_of_support_subset _ (s := VK)]
      · have himg : ∀ w ∈ VL, finitePlaceUnder (K := K) w ∈ VK := by
          intro w hw
          rcases Finset.mem_biUnion.mp hw with ⟨v, hvK, hwv⟩
          rw [Set.Finite.mem_toFinset] at hwv
          exact hwv.symm ▸ hvK
        rw [← Finset.sum_fiberwise_of_maps_to himg]
        refine Finset.sum_congr rfl fun v hvK => ?_
        have hfib_eq :
            ∑ w ∈ VL.filter (fun w => finitePlaceUnder (K := K) w = v),
              placeWeight w * f (finitePlaceUnder (K := K) w) =
            (∑ w ∈ VL.filter (fun w => finitePlaceUnder (K := K) w = v), placeWeight w) * f v := by
          rw [Finset.sum_mul]
          refine Finset.sum_congr rfl fun w hw => by rw [(Finset.mem_filter.mp hw).2]
        rw [hfib_eq]
        congr 1
        rw [← sum_placeWeight_over_place (K := K) (L := L) v,
          finsum_eq_sum_of_support_subset _ (s := VL.filter (fun w => finitePlaceUnder (K := K) w = v))]
        · refine Finset.sum_congr rfl fun w hw => by rw [ite_eq_left (Finset.mem_filter.mp hw).2]
        · intro w hw
          simp only [Function.mem_support, ne_eq] at hw
          by_cases hwv : finitePlaceUnder (K := K) w = v
          · exact Finset.mem_filter.mpr ⟨Finset.mem_biUnion.mpr ⟨v, hvK, (hfib_fin v).mem_toFinset.mpr hwv⟩, hwv⟩
          · exact absurd (ite_eq_right hwv) hw
      · intro v hv
        simp only [Function.mem_support, ne_eq] at hv
        exact hfin.mem_toFinset.mpr fun hf0 => hv (by rw [hf0, mul_zero])
    · intro w hw
      simp only [Function.mem_support, ne_eq] at hw
      have hv_supp : finitePlaceUnder (K := K) w ∈ VK :=
        hfin.mem_toFinset.mpr fun hf0 => hw (by rw [hf0, mul_zero])
      exact Finset.mem_biUnion.mpr ⟨finitePlaceUnder (K := K) w, hv_supp,
        (hfib_fin _).mem_toFinset.mpr rfl⟩
  constructor
  · have h1 : (fun w : FinitePlace L =>
        placeWeight w * Real.log (initialDiskRadius (D.image (algebraMap K L)) w)⁻¹) =
        (fun w : FinitePlace L =>
          placeWeight w * Real.log (initialDiskRadius D (finitePlaceUnder (K := K) w))⁻¹) := by
      funext w; rw [initialDiskRadius_algebraMap]
    rw [h1]
    refine hlift (fun v => Real.log (initialDiskRadius D v)⁻¹) ?_
    refine (initialDiskRadius_ne_one_finite hD).subset ?_
    intro v hv
    simp only [Function.mem_support, ne_eq] at hv
    intro h1; rw [h1, inv_one, Real.log_one] at hv; exact hv rfl
  · have h2 : (fun w : FinitePlace L =>
        placeWeight w * Real.log (initialDiskRadius (D.image (algebraMap K L)) w /
          puiseuxRadius n ℓ cardG m₀ (D.image (algebraMap K L)) w)) =
        (fun w : FinitePlace L =>
          placeWeight w * Real.log (initialDiskRadius D (finitePlaceUnder (K := K) w) /
            puiseuxRadius n ℓ cardG m₀ D (finitePlaceUnder (K := K) w))) := by
      funext w
      rw [log_initialDiskRadius_div_puiseuxRadius hD_L w,
        log_initialDiskRadius_div_puiseuxRadius hD (finitePlaceUnder (K := K) w),
        placePrime_finitePlaceUnder (K := K) w]
    rw [h2]
    refine hlift (fun v => Real.log (initialDiskRadius D v / puiseuxRadius n ℓ cardG m₀ D v)) ?_
    let S : Finset ℕ := insert ℓ cardG.primeFactors
    have hfib : ∀ p ∈ S, { v : FinitePlace K | placePrime v = p }.Finite := by
      intro p _
      by_cases hp : p.Prime
      · exact finite_places_over_prime hp
      · have hempty : { v : FinitePlace K | placePrime v = p } = ∅ := by
          ext v; simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
          intro h; exact hp (h ▸ placePrime_prime v)
        rw [hempty]; exact Set.finite_empty
    refine (S.finite_toSet.biUnion hfib).subset ?_
    intro v hv
    simp only [Function.mem_support, ne_eq] at hv
    rw [log_initialDiskRadius_div_puiseuxRadius hD v] at hv
    have hvS : placePrime v ∈ S := by
      by_contra hnot
      have hne : placePrime v ≠ ℓ := fun h => hnot (Finset.mem_insert.mpr (Or.inl h))
      have hfac0 : cardG.factorization (placePrime v) = 0 := by
        by_cases hG0 : cardG = 0
        · simp [hG0]
        · apply Nat.factorization_eq_zero_of_not_dvd
          intro hd
          exact hnot (Finset.mem_insert_of_mem (Nat.mem_primeFactors.mpr
            ⟨placePrime_prime v, hd, hG0⟩))
      have hL0 : radiusLossExponent n ℓ (placePrime v) cardG = 0 := by
        unfold radiusLossExponent; rw [ite_eq_right hne, hfac0]; simp
      rw [hL0] at hv; simp at hv
    exact Set.mem_iUnion₂.mpr ⟨placePrime v, hvS, rfl⟩

end ExtensionInvariance

section PuncturedOverlapEqualizer

/-- **Standalone Connected-Space Clopen-Equalizer Implication (intended application: `v1` lines 653--658):**
Given any connected topological space `U_overlap`, any two maps `Φ₁, Φ₂ : U_overlap → Y`, a single
point `u₀ : U_overlap` where `Φ₁ u₀ = Φ₂ u₀`, and `IsClopen {u : U_overlap | Φ₁ u = Φ₂ u}`,
concludes `∀ u : U_overlap, Φ₁ u = Φ₂ u`.
(Intended geometric interpretation: comparing two induced `G`-maps on the smaller connected
punctured overlap `D^*_{min(ρ'₁, ρ'₂)}` at a common nonzero germ point `u₀`, distinct from the
zero-centered connected-disk step `D_{min(c, ρ')}`; no geometric puncture, germ, or `G`-action
data are encoded in the type.) -/
theorem punctured_overlap_induced_maps_eq
    {U_overlap Y : Type*} [TopologicalSpace U_overlap] [ConnectedSpace U_overlap]
    (Φ₁ Φ₂ : U_overlap → Y)
    (u₀ : U_overlap) (hagree_germ : Φ₁ u₀ = Φ₂ u₀)
    (hclopen : IsClopen { u : U_overlap | Φ₁ u = Φ₂ u }) :
    ∀ u : U_overlap, Φ₁ u = Φ₂ u :=
  connected_equalizer_eq ⟨u₀, hagree_germ⟩ hclopen

end PuncturedOverlapEqualizer

section GaussianRatSanityCheck

/-- `ℚ(i)` modeled concretely as `FractionRing GaussianInt`. -/
abbrev GaussianRat : Type := FractionRing GaussianInt

private lemma gaussianRat_charZero : CharZero GaussianRat := ⟨fun a b hab => by
  have hinj := IsFractionRing.injective GaussianInt GaussianRat
  have hab' : algebraMap GaussianInt GaussianRat (a : GaussianInt) =
      algebraMap GaussianInt GaussianRat (b : GaussianInt) := by simpa using hab
  exact Nat.cast_injective (hinj hab')⟩

private lemma gaussianRat_basis_data :
    let _ : CharZero GaussianRat := gaussianRat_charZero
    let ei : GaussianRat := algebraMap GaussianInt GaussianRat ⟨0, 1⟩
    LinearIndependent ℚ ![(1 : GaussianRat), ei] ∧
    ⊤ ≤ Submodule.span ℚ (Set.range ![(1 : GaussianRat), ei]) := by
  let _ : CharZero GaussianRat := gaussianRat_charZero
  have hinj := IsFractionRing.injective GaussianInt GaussianRat
  let ei : GaussianRat := algebraMap GaussianInt GaussianRat ⟨0, 1⟩
  refine ⟨?_, ?_⟩
  · rw [Fintype.linearIndependent_iff]
    intro c hc
    rw [Fin.sum_univ_two] at hc
    have hc' : (c 0 : GaussianRat) + (c 1 : GaussianRat) * ei = 0 := by
      simpa [Algebra.smul_def] using hc
    let D : ℤ := (c 0).den * (c 1).den
    have hD_ne : (D : ℚ) ≠ 0 := by
      have h0 : ((c 0).den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (c 0).den_nz
      have h1 : ((c 1).den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (c 1).den_nz
      simp [D, h0, h1]
    let a : ℤ := (c 0).num * (c 1).den
    let b : ℤ := (c 1).num * (c 0).den
    have ha : (D : ℚ) * c 0 = (a : ℚ) := by
      have h0 := Rat.mul_den_eq_num (c 0)
      calc (D : ℚ) * c 0 = ((c 1).den : ℚ) * (c 0 * ((c 0).den : ℚ)) := by push_cast [D]; ring
        _ = ((c 1).den : ℚ) * ((c 0).num : ℚ) := by rw [h0]
        _ = (a : ℚ) := by push_cast [a]; ring
    have hb : (D : ℚ) * c 1 = (b : ℚ) := by
      have h1 := Rat.mul_den_eq_num (c 1)
      calc (D : ℚ) * c 1 = ((c 0).den : ℚ) * (c 1 * ((c 1).den : ℚ)) := by push_cast [D]; ring
        _ = ((c 0).den : ℚ) * ((c 1).num : ℚ) := by rw [h1]
        _ = (b : ℚ) := by push_cast [b]; ring
    have hmulD : (a : GaussianRat) + (b : GaussianRat) * ei = 0 := by
      have h0 := congrArg (fun x : GaussianRat => ((D : ℚ) : GaussianRat) * x) hc'
      have haK : ((D : ℚ) : GaussianRat) * (c 0 : GaussianRat) = (a : GaussianRat) := by
        exact_mod_cast ha
      have hbK : ((D : ℚ) : GaussianRat) * (c 1 : GaussianRat) = (b : GaussianRat) := by
        exact_mod_cast hb
      rw [mul_add, ← mul_assoc, haK, hbK, mul_zero] at h0
      exact h0
    have hg0 : algebraMap GaussianInt GaussianRat ⟨a, b⟩ = 0 := by
      have hsplit : (⟨a, b⟩ : GaussianInt) = (a : GaussianInt) + (b : GaussianInt) * ⟨0, 1⟩ := by
        ext <;> simp
      rw [hsplit, map_add, map_mul, map_intCast, map_intCast]
      exact hmulD
    have hab0 : (⟨a, b⟩ : GaussianInt) = 0 := hinj (hg0.trans (map_zero _).symm)
    have ha0 : a = 0 := congrArg Zsqrtd.re hab0
    have hb0 : b = 0 := congrArg Zsqrtd.im hab0
    intro idx; fin_cases idx
    · rw [ha0, Int.cast_zero] at ha; exact (mul_eq_zero.mp ha).resolve_left hD_ne
    · rw [hb0, Int.cast_zero] at hb; exact (mul_eq_zero.mp hb).resolve_left hD_ne
  · intro x _
    obtain ⟨⟨z, d⟩, hzd⟩ := IsLocalization.surj (nonZeroDivisors GaussianInt) x
    have hd_ne : d.1 ≠ 0 := nonZeroDivisors.ne_zero d.2
    let N : ℤ := d.1.re * d.1.re + d.1.im * d.1.im
    have hN_ne : N ≠ 0 := by
      intro h0
      have hre : d.1.re = 0 := by dsimp only [N] at h0; nlinarith
      have him : d.1.im = 0 := by dsimp only [N] at h0; nlinarith
      exact hd_ne (by ext <;> simp [hre, him])
    let dbar : GaussianInt := ⟨d.1.re, -d.1.im⟩
    let w : GaussianInt := z * dbar
    have hdw : d.1 * dbar = (N : GaussianInt) := by
      ext
      · simp [dbar, N]
      · simp [dbar, N]; ring
    have hxN : x * (N : GaussianRat) = algebraMap GaussianInt GaussianRat w := by
      have h1 := congrArg (fun t => t * algebraMap GaussianInt GaussianRat dbar) hzd
      rw [mul_assoc, ← map_mul, hdw, map_intCast, ← map_mul] at h1
      exact h1
    have hNK_ne : (N : GaussianRat) ≠ 0 := Int.cast_ne_zero.mpr hN_ne
    have hx_eq : x = ((w.re : ℚ) / (N : ℚ)) • (1 : GaussianRat) +
        ((w.im : ℚ) / (N : ℚ)) • ei := by
      have hw_split : w = (w.re : GaussianInt) + (w.im : GaussianInt) * ⟨0, 1⟩ := by
        ext <;> simp
      have hxN' : x * (N : GaussianRat) = (w.re : GaussianRat) + (w.im : GaussianRat) * ei := by
        conv_lhs => rw [hxN, hw_split]
        simp only [map_add, map_mul, map_intCast, ei]
      apply mul_right_cancel₀ hNK_ne
      rw [hxN', add_mul]
      simp only [Algebra.smul_def, map_div₀, map_intCast, mul_one]
      have h1 : (w.re : GaussianRat) / (N : GaussianRat) * (N : GaussianRat) = (w.re : GaussianRat) :=
        div_mul_cancel₀ _ hNK_ne
      have h2 : (w.im : GaussianRat) / (N : GaussianRat) * ei * (N : GaussianRat) =
          (w.im : GaussianRat) * ei := by
        rw [mul_right_comm, div_mul_cancel₀ _ hNK_ne]
      rw [h1, h2]
    rw [Submodule.mem_span_range_iff_exists_fun]
    refine ⟨![(w.re : ℚ) / (N : ℚ), (w.im : ℚ) / (N : ℚ)], ?_⟩
    rw [Fin.sum_univ_two]
    exact hx_eq.symm

instance instNumberFieldGaussianRat : NumberField GaussianRat where
  to_charZero := gaussianRat_charZero
  to_finiteDimensional := by
    let b : Module.Basis (Fin 2) ℚ GaussianRat :=
      Module.Basis.mk gaussianRat_basis_data.1 gaussianRat_basis_data.2
    exact Module.Finite.of_basis b

private lemma gaussianRat_finrank : Module.finrank ℚ GaussianRat = 2 := by
  let b : Module.Basis (Fin 2) ℚ GaussianRat :=
    Module.Basis.mk gaussianRat_basis_data.1 gaussianRat_basis_data.2
  exact Module.finrank_eq_card_basis b

private lemma gaussianInt_prime_three : Prime (3 : GaussianInt) := by
  have hnorm3 : Zsqrtd.norm (3 : GaussianInt) = 9 := by
    change (3 : ℤ) * 3 - (-1) * (0 * 0) = 9; norm_num
  have hnu : ¬ IsUnit (3 : GaussianInt) := by
    intro hu
    have h1 := Zsqrtd.norm_eq_one_iff.mpr hu
    rw [hnorm3] at h1; norm_num at h1
  rw [← irreducible_iff_prime]
  refine ⟨hnu, fun a b hab => ?_⟩
  have hmul : Zsqrtd.norm a * Zsqrtd.norm b = 9 := by
    rw [← Zsqrtd.norm_mul, ← hab, hnorm3]
  have ha_nn : 0 ≤ Zsqrtd.norm a := by
    rw [Zsqrtd.norm_def]; nlinarith [mul_self_nonneg a.re, mul_self_nonneg a.im]
  have hb_nn : 0 ≤ Zsqrtd.norm b := by
    rw [Zsqrtd.norm_def]; nlinarith [mul_self_nonneg b.re, mul_self_nonneg b.im]
  have hno3 : ∀ z : GaussianInt, Zsqrtd.norm z ≠ 3 := by
    intro z hz
    rw [Zsqrtd.norm_def] at hz
    have hsq : z.re * z.re + z.im * z.im = 3 := by linarith
    have hre_bd : -1 ≤ z.re ∧ z.re ≤ 1 := by constructor <;> nlinarith
    have him_bd : -1 ≤ z.im ∧ z.im ≤ 1 := by constructor <;> nlinarith
    rcases (by omega : z.re = -1 ∨ z.re = 0 ∨ z.re = 1) with hr | hr | hr <;>
      rcases (by omega : z.im = -1 ∨ z.im = 0 ∨ z.im = 1) with hi | hi | hi <;>
      rw [hr, hi] at hsq <;> norm_num at hsq
  have ha_cases : Zsqrtd.norm a = 1 ∨ Zsqrtd.norm a = 3 ∨ Zsqrtd.norm a = 9 := by
    have hdvd : Zsqrtd.norm a ∣ 9 := ⟨Zsqrtd.norm b, hmul.symm⟩
    have hle : Zsqrtd.norm a ≤ 9 := Int.le_of_dvd (by norm_num) hdvd
    interval_cases hna : Zsqrtd.norm a <;> simp_all
  rcases ha_cases with h1 | h3 | h9
  · left; exact Zsqrtd.norm_eq_one_iff.mp (by rw [h1]; rfl)
  · exact absurd h3 (hno3 a)
  · right
    have hb1 : Zsqrtd.norm b = 1 := by nlinarith
    exact Zsqrtd.norm_eq_one_iff.mp (by rw [hb1]; rfl)

/-- **Sanity Check (`F = ℚ(i)`, `d = 3`, `v1` lines 672--681):**
Verifies the exact local-degree normalization in Mathlib `56a00585`:
in `F = ℚ(i)` (`Module.finrank ℚ F = 2`), `3` is inert (`X² + 1` irreducible mod `3`), so there
is a unique finite place `v ∣ 3` with `placeLocalDeg v = 2`, `placeWeight v = 1`, raw Mathlib
value `v 3 = 1 / 9`, paper-normalized `paperAbsVal v 3 = 1 / 3`, `initialDiskRadius {3} v = 1 / 3`,
`NumberField.absLogHeight₁ (3 : F)⁻¹ = Real.log 3`, and
`∑ᶠ w : FinitePlace F, placeWeight w * Real.log (initialDiskRadius {3} w)⁻¹ = Real.log 3`
(confirming that using raw `v 3 = 1/9` with `placeWeight v = 1` would fail `log 9 ≤ log 3`,
whereas the normalized `paperAbsVal v 3 = 1/3` gives exact equality `log 3 = log 3`). -/
theorem gaussianRat_three_sanity_check :
    Module.finrank ℚ GaussianRat = 2 ∧
    ∃ v : FinitePlace GaussianRat,
      placePrime v = 3 ∧
      (∀ w : FinitePlace GaussianRat, placePrime w = 3 → w = v) ∧
      placeLocalDeg v = 2 ∧
      placeWeight v = 1 ∧
      v (3 : GaussianRat) = (1 : ℝ) / 9 ∧
      paperAbsVal v (3 : GaussianRat) = (1 : ℝ) / 3 ∧
      initialDiskRadius ({(3 : GaussianRat)} : Finset GaussianRat) v = (1 : ℝ) / 3 ∧
      NumberField.absLogHeight₁ ((3 : GaussianRat)⁻¹) = Real.log 3 ∧
      (∑ᶠ w : FinitePlace GaussianRat,
        placeWeight w * Real.log (initialDiskRadius ({(3 : GaussianRat)} : Finset GaussianRat) w)⁻¹) =
        Real.log 3 := by
  refine ⟨gaussianRat_finrank, ?_⟩
  -- Step 1: Construct `eO : GaussianInt ≃+* 𝓞 GaussianRat`.
  have hO_eq : ∀ x : 𝓞 GaussianRat, ∃ z : GaussianInt, algebraMap GaussianInt GaussianRat z = (x : GaussianRat) := by
    intro x
    obtain ⟨p, hp_monic, hp_eval⟩ := RingOfIntegers.isIntegral_coe x
    have hhint : IsIntegral GaussianInt (x : GaussianRat) := by
      refine ⟨p.map (algebraMap ℤ GaussianInt), hp_monic.map _, ?_⟩
      rw [Polynomial.eval₂_map]
      have hcomp : (algebraMap GaussianInt GaussianRat).comp (algebraMap ℤ GaussianInt) =
          @algebraMap ℤ GaussianRat _ (FractionRing.field GaussianInt).toDivisionRing.toSemiring
            (Ring.toIntAlgebra GaussianRat) := Subsingleton.elim _ _
      rw [hcomp]
      exact hp_eval
    exact IsIntegrallyClosed.isIntegral_iff.mp hhint
  let f : GaussianInt →+* 𝓞 GaussianRat :=
    { toFun := fun z => ⟨algebraMap GaussianInt GaussianRat z, by
        refine ⟨Polynomial.X ^ 2 - Polynomial.C (2 * z.re) * Polynomial.X + Polynomial.C (Zsqrtd.norm z), ?_, ?_⟩
        · have hdeg1 : (Polynomial.C (2 * z.re) * Polynomial.X : Polynomial ℤ).degree <
              (Polynomial.X ^ 2 : Polynomial ℤ).degree := by
            rw [Polynomial.degree_X_pow]
            exact lt_of_le_of_lt (Polynomial.degree_C_mul_X_le (2 * z.re)) (by decide)
          have h1 : (Polynomial.X ^ 2 - Polynomial.C (2 * z.re) * Polynomial.X : Polynomial ℤ).Monic :=
            (Polynomial.monic_X_pow 2).sub_of_left hdeg1
          have hdeg2 : (Polynomial.C (Zsqrtd.norm z) : Polynomial ℤ).degree <
              (Polynomial.X ^ 2 - Polynomial.C (2 * z.re) * Polynomial.X : Polynomial ℤ).degree := by
            rw [Polynomial.degree_sub_eq_left_of_degree_lt hdeg1, Polynomial.degree_X_pow]
            exact lt_of_le_of_lt Polynomial.degree_C_le (by decide)
          exact h1.add_of_left hdeg2
        · have h0 : z ^ 2 - (2 * z.re : ℤ) * z + (Zsqrtd.norm z : ℤ) = 0 := by
            rw [sq]
            ext <;> simp [Zsqrtd.norm_def] <;> ring
          have h1 := congrArg (algebraMap GaussianInt GaussianRat) h0
          simp only [map_add, map_sub, map_pow, map_mul, map_intCast, map_zero] at h1
          rw [Polynomial.eval₂_add, Polynomial.eval₂_sub, Polynomial.eval₂_pow,
            Polynomial.eval₂_mul, Polynomial.eval₂_X, Polynomial.eval₂_C, Polynomial.eval₂_C]
          simpa only [eq_intCast] using h1⟩
      map_one' := Subtype.ext (map_one _)
      map_mul' := fun a b => Subtype.ext (map_mul _ _ _)
      map_zero' := Subtype.ext (map_zero _)
      map_add' := fun a b => Subtype.ext (map_add _ _ _) }
  have hf_bij : Function.Bijective f := by
    constructor
    · intro a b hab
      exact IsFractionRing.injective GaussianInt GaussianRat (congrArg Subtype.val hab)
    · intro y
      obtain ⟨z, hz⟩ := hO_eq y
      exact ⟨z, Subtype.ext hz⟩
  let eO : GaussianInt ≃+* 𝓞 GaussianRat := RingEquiv.ofBijective f hf_bij
  -- Step 2: Uniqueness of finite place above `3` via `Ideal.comap eO = Ideal.span {3}` in PID `GaussianInt`.
  have huniq : ∀ v₁ v₂ : FinitePlace GaussianRat, placePrime v₁ = 3 → placePrime v₂ = 3 → v₁ = v₂ := by
    intro v₁ v₂ hv₁ hv₂
    have hspan_max : (Ideal.span {(3 : GaussianInt)}).IsMaximal :=
      PrincipalIdealRing.isMaximal_of_irreducible gaussianInt_prime_three.irreducible
    have hcomap_eq : ∀ v : FinitePlace GaussianRat, placePrime v = 3 →
        Ideal.comap (eO : GaussianInt →+* 𝓞 GaussianRat) v.maximalIdeal.asIdeal =
          Ideal.span {(3 : GaussianInt)} := by
      intro v hv
      have h3_in : (3 : 𝓞 GaussianRat) ∈ v.maximalIdeal.asIdeal := by
        have h1 : (3 : ℤ) ∈ Ideal.span {(placePrime v : ℤ)} := by
          rw [hv]; exact Ideal.subset_span (Set.mem_singleton _)
        rw [← under_int_eq_span_placePrime v, Ideal.mem_under] at h1
        simpa using h1
      have hle : Ideal.span {(3 : GaussianInt)} ≤
          Ideal.comap (eO : GaussianInt →+* 𝓞 GaussianRat) v.maximalIdeal.asIdeal := by
        refine Ideal.span_le.mpr (Set.singleton_subset_iff.mpr ?_)
        change eO 3 ∈ v.maximalIdeal.asIdeal
        rw [map_ofNat]; exact h3_in
      have hne_top : Ideal.comap (eO : GaussianInt →+* 𝓞 GaussianRat) v.maximalIdeal.asIdeal ≠ ⊤ := by
        intro htop
        have h1 : (1 : GaussianInt) ∈ Ideal.comap (eO : GaussianInt →+* 𝓞 GaussianRat) v.maximalIdeal.asIdeal := by
          rw [htop]; trivial
        change eO 1 ∈ v.maximalIdeal.asIdeal at h1
        rw [map_one] at h1
        exact v.maximalIdeal.isPrime.ne_top (Ideal.eq_top_of_isUnit_mem _ h1 isUnit_one)
      exact (hspan_max.eq_of_le hne_top hle).symm
    have hEq_comap :
        Ideal.comap (eO : GaussianInt →+* 𝓞 GaussianRat) v₁.maximalIdeal.asIdeal =
        Ideal.comap (eO : GaussianInt →+* 𝓞 GaussianRat) v₂.maximalIdeal.asIdeal :=
      (hcomap_eq v₁ hv₁).trans (hcomap_eq v₂ hv₂).symm
    have hEq_ideal : v₁.maximalIdeal.asIdeal = v₂.maximalIdeal.asIdeal := by
      ext y
      obtain ⟨z, rfl⟩ := eO.surjective y
      have := SetLike.ext_iff.mp hEq_comap z
      exact this
    exact FinitePlace.maximalIdeal_injective (IsDedekindDomain.HeightOneSpectrum.ext hEq_ideal)
  -- Step 3: Existence of `v` above `3` from `sum_placeWeight_over_prime (p := 3) = 1`.
  have hsum3 := sum_placeWeight_over_prime (F := GaussianRat) (p := 3) (by decide)
  have hex : ∃ v : FinitePlace GaussianRat, placePrime v = 3 := by
    by_contra hnone
    push Not at hnone
    have h0 : (∑ᶠ v : FinitePlace GaussianRat, if placePrime v = 3 then placeWeight v else 0) = 0 := by
      rw [finsum_eq_zero_of_forall_eq_zero]
      intro v; exact ite_eq_right (hnone v)
    rw [h0] at hsum3
    norm_num at hsum3
  obtain ⟨v, hv3⟩ := hex
  have hweight_v : placeWeight v = 1 := by
    have hsingle : (∑ᶠ w : FinitePlace GaussianRat, if placePrime w = 3 then placeWeight w else 0) =
        placeWeight v := by
      rw [finsum_eq_single _ v]
      · exact ite_eq_left hv3
      · intro w hw
        exact ite_eq_right fun hw3 => hw (huniq w v hw3 hv3)
    rw [hsingle] at hsum3
    exact hsum3
  have hdeg_v : placeLocalDeg v = 2 := by
    unfold placeWeight at hweight_v
    rw [gaussianRat_finrank] at hweight_v
    have h2 : (placeLocalDeg v : ℝ) = 2 := by linarith
    exact_mod_cast h2
  have hpap_v : paperAbsVal v (3 : GaussianRat) = (1 : ℝ) / 3 := by
    have hp := paperAbsVal_placePrime v
    rw [hv3] at hp
    simpa [one_div] using hp
  have hraw_v : v (3 : GaussianRat) = (1 : ℝ) / 9 := by
    unfold paperAbsVal at hpap_v
    rw [hdeg_v] at hpap_v
    have hsq := congrArg (fun r : ℝ => r ^ (2 : ℕ)) hpap_v
    rw [← Real.rpow_natCast, ← Real.rpow_mul (apply_nonneg v _)] at hsq
    norm_num at hsq
    exact hsq
  have hrad_v : initialDiskRadius ({(3 : GaussianRat)} : Finset GaussianRat) v = (1 : ℝ) / 3 := by
    unfold initialDiskRadius
    simp only [Finset.image_singleton, hpap_v]
    apply le_antisymm
    · exact Finset.min'_le _ ((1 : ℝ) / 3) (Finset.mem_insert_of_mem (Finset.mem_singleton_self _))
    · refine Finset.le_min' _ _ _ fun y hy => ?_
      rcases Finset.mem_insert.mp hy with rfl | hy'
      · norm_num
      · rw [Finset.mem_singleton.mp hy']
  have hht3 : NumberField.absLogHeight₁ ((3 : GaussianRat)⁻¹) = Real.log 3 := by
    have hq : ((3 : GaussianRat)⁻¹) = algebraMap ℚ GaussianRat ((3 : ℚ)⁻¹) := by simp
    rw [absLogHeight₁_eq_logHeight₁_div_finrank, hq,
      logHeight₁_algebraMap (K := ℚ) (L := GaussianRat), gaussianRat_finrank]
    have hQ_eq : Height.logHeight₁ ((3 : ℚ)⁻¹) = Real.log 3 := by
      rw [Rat.logHeight₁_eq_log_max]
      norm_num
    rw [hQ_eq]
    ring
  have hsum_rad :
      (∑ᶠ w : FinitePlace GaussianRat,
        placeWeight w * Real.log (initialDiskRadius ({(3 : GaussianRat)} : Finset GaussianRat) w)⁻¹) =
      Real.log 3 := by
    have hother : ∀ w : FinitePlace GaussianRat, w ≠ v →
        initialDiskRadius ({(3 : GaussianRat)} : Finset GaussianRat) w = 1 := by
      intro w hw
      have hw3 : placePrime w ≠ 3 := fun h => hw (huniq w v h hv3)
      have h3_not_mem : (3 : 𝓞 GaussianRat) ∉ w.maximalIdeal.asIdeal := by
        intro hmem
        have h1 : (3 : ℤ) ∈ w.maximalIdeal.asIdeal.under ℤ := by
          rw [Ideal.mem_under]
          simpa using hmem
        rw [under_int_eq_span_placePrime w, Ideal.mem_span_singleton] at h1
        have hdvd : placePrime w ∣ 3 := Int.ofNat_dvd.mp h1
        have hp_w := placePrime_prime w
        have h3p : Nat.Prime 3 := by decide
        exact hw3 ((h3p.eq_one_or_self_of_dvd _ hdvd).resolve_left hp_w.ne_one)
      have hw3_eq1 : w (3 : GaussianRat) = 1 := by
        have hmul := FinitePlace.apply_mul_absNorm_pow_eq_one w (x := (3 : 𝓞 GaussianRat)) (by norm_num)
        have hcast : ((3 : 𝓞 GaussianRat) : GaussianRat) = (3 : GaussianRat) :=
          map_ofNat (algebraMap (𝓞 GaussianRat) GaussianRat) 3
        rw [hcast] at hmul
        have hndvd : ¬ w.maximalIdeal.asIdeal ∣ Ideal.span {(3 : 𝓞 GaussianRat)} := by
          rw [Ideal.dvd_iff_le]
          intro hle
          exact h3_not_mem (hle (Ideal.subset_span (Set.mem_singleton _)))
        have hmult0 : multiplicity w.maximalIdeal.asIdeal (Ideal.span {(3 : 𝓞 GaussianRat)}) = 0 := by
          rw [multiplicity, emultiplicity_eq_zero.mpr hndvd]; rfl
        rw [hmult0, pow_zero, mul_one] at hmul
        exact hmul
      have hpap_w : paperAbsVal w (3 : GaussianRat) = 1 := by
        unfold paperAbsVal; rw [hw3_eq1, Real.one_rpow]
      unfold initialDiskRadius
      simp [hpap_w]
    rw [finsum_eq_single _ v]
    · rw [hweight_v, hrad_v, one_mul]
      norm_num
    · intro w hw
      rw [hother w hw, inv_one, Real.log_one, mul_zero]
  exact ⟨v, hv3, fun w hw => huniq w v hw hv3, hdeg_v, hweight_v, hraw_v, hpap_v, hrad_v, hht3, hsum_rad⟩

/-- **Split-Fiber Sanity Check (`F = ℚ(i)`, `D = {2 + i, 2 - i}` above `5`, `v1` lines 672--705):**
Complements the inert `d = 3` check: in `F = ℚ(i)`, `5 = (2 + i)(2 - i)` splits into two distinct
finite places `v₁ ≠ v₂` above `5`, each with `placeLocalDeg = 1` and `placeWeight = 1 / 2`.
Taking `D = {2 + i, 2 - i}`, exactly one difference is small at each place above `5`, giving
`initialDiskRadius D v₁ = 1 / 5`, `initialDiskRadius D v₂ = 1 / 5`, both sides of the height
bound equal to `Real.log 5` (`∑ᶠ w, n_w log a_w⁻¹ = Real.log 5 = ∑ d ∈ D, absLogHeight₁ d⁻¹`),
and for `m₀ = 2`, `puiseuxRadius n ℓ cardG 2 D v₁ = (5 : ℝ) ^ (-(1 + 2 * radiusLossExponent n ℓ 5 cardG))`! -/
theorem gaussianRat_five_split_sanity_check :
    let α₁ : GaussianRat := algebraMap GaussianInt GaussianRat ⟨2, 1⟩
    let α₂ : GaussianRat := algebraMap GaussianInt GaussianRat ⟨2, -1⟩
    let D : Finset GaussianRat := {α₁, α₂}
    ∃ v₁ v₂ : FinitePlace GaussianRat,
      v₁ ≠ v₂ ∧
      (∀ w : FinitePlace GaussianRat, placePrime w = 5 ↔ w = v₁ ∨ w = v₂) ∧
      placeLocalDeg v₁ = 1 ∧ placeLocalDeg v₂ = 1 ∧
      placeWeight v₁ = (1 : ℝ) / 2 ∧ placeWeight v₂ = (1 : ℝ) / 2 ∧
      paperAbsVal v₁ α₁ = (1 : ℝ) / 5 ∧ paperAbsVal v₁ α₂ = 1 ∧
      paperAbsVal v₂ α₁ = 1 ∧ paperAbsVal v₂ α₂ = (1 : ℝ) / 5 ∧
      initialDiskRadius D v₁ = (1 : ℝ) / 5 ∧ initialDiskRadius D v₂ = (1 : ℝ) / 5 ∧
      (∑ᶠ w : FinitePlace GaussianRat, placeWeight w * Real.log (initialDiskRadius D w)⁻¹) = Real.log 5 ∧
      (∑ d ∈ D, NumberField.absLogHeight₁ d⁻¹) = Real.log 5 ∧
      (∀ (n ℓ cardG : ℕ),
        puiseuxRadius n ℓ cardG 2 D v₁ =
          (5 : ℝ) ^ (-((1 : ℝ) + 2 * radiusLossExponent n ℓ 5 cardG)) ∧
        puiseuxRadius n ℓ cardG 2 D v₂ =
          (5 : ℝ) ^ (-((1 : ℝ) + 2 * radiusLossExponent n ℓ 5 cardG))) := by
  intro α₁ α₂ D
  classical
  have hO_eq : ∀ x : 𝓞 GaussianRat, ∃ z : GaussianInt, algebraMap GaussianInt GaussianRat z = (x : GaussianRat) := by
    intro x
    obtain ⟨p, hp_monic, hp_eval⟩ := RingOfIntegers.isIntegral_coe x
    have hhint : IsIntegral GaussianInt (x : GaussianRat) := by
      refine ⟨p.map (algebraMap ℤ GaussianInt), hp_monic.map _, ?_⟩
      rw [Polynomial.eval₂_map]
      have hcomp : (algebraMap GaussianInt GaussianRat).comp (algebraMap ℤ GaussianInt) =
          @algebraMap ℤ GaussianRat _ (FractionRing.field GaussianInt).toDivisionRing.toSemiring
            (Ring.toIntAlgebra GaussianRat) := Subsingleton.elim _ _
      rw [hcomp]
      exact hp_eval
    exact IsIntegrallyClosed.isIntegral_iff.mp hhint
  let f : GaussianInt →+* 𝓞 GaussianRat :=
    { toFun := fun z => ⟨algebraMap GaussianInt GaussianRat z, by
        refine ⟨Polynomial.X ^ 2 - Polynomial.C (2 * z.re) * Polynomial.X + Polynomial.C (Zsqrtd.norm z), ?_, ?_⟩
        · have hdeg1 : (Polynomial.C (2 * z.re) * Polynomial.X : Polynomial ℤ).degree <
              (Polynomial.X ^ 2 : Polynomial ℤ).degree := by
            rw [Polynomial.degree_X_pow]
            exact lt_of_le_of_lt (Polynomial.degree_C_mul_X_le (2 * z.re)) (by decide)
          have h1 : (Polynomial.X ^ 2 - Polynomial.C (2 * z.re) * Polynomial.X : Polynomial ℤ).Monic :=
            (Polynomial.monic_X_pow 2).sub_of_left hdeg1
          have hdeg2 : (Polynomial.C (Zsqrtd.norm z) : Polynomial ℤ).degree <
              (Polynomial.X ^ 2 - Polynomial.C (2 * z.re) * Polynomial.X : Polynomial ℤ).degree := by
            rw [Polynomial.degree_sub_eq_left_of_degree_lt hdeg1, Polynomial.degree_X_pow]
            exact lt_of_le_of_lt Polynomial.degree_C_le (by decide)
          exact h1.add_of_left hdeg2
        · have h0 : z ^ 2 - (2 * z.re : ℤ) * z + (Zsqrtd.norm z : ℤ) = 0 := by
            rw [sq]; ext <;> simp [Zsqrtd.norm_def] <;> ring
          have h1 := congrArg (algebraMap GaussianInt GaussianRat) h0
          simp only [map_add, map_sub, map_pow, map_mul, map_intCast, map_zero] at h1
          rw [Polynomial.eval₂_add, Polynomial.eval₂_sub, Polynomial.eval₂_pow,
            Polynomial.eval₂_mul, Polynomial.eval₂_X, Polynomial.eval₂_C, Polynomial.eval₂_C]
          simpa only [eq_intCast] using h1⟩
      map_one' := Subtype.ext (map_one _)
      map_mul' := fun a b => Subtype.ext (map_mul _ _ _)
      map_zero' := Subtype.ext (map_zero _)
      map_add' := fun a b => Subtype.ext (map_add _ _ _) }
  have hf_bij : Function.Bijective f := by
    constructor
    · intro a b hab; exact IsFractionRing.injective GaussianInt GaussianRat (congrArg Subtype.val hab)
    · intro y; obtain ⟨z, hz⟩ := hO_eq y; exact ⟨z, Subtype.ext hz⟩
  let eO : GaussianInt ≃+* 𝓞 GaussianRat := RingEquiv.ofBijective f hf_bij
  let g₁ : GaussianInt := ⟨2, 1⟩
  let g₂ : GaussianInt := ⟨2, -1⟩
  have hnorm5 : ∀ z : GaussianInt, Zsqrtd.norm z = 5 → Prime z := by
    intro z hnz
    have hnu : ¬ IsUnit z := fun hu => by
      have h1 := Zsqrtd.norm_eq_one_iff.mpr hu; rw [hnz] at h1; norm_num at h1
    rw [← irreducible_iff_prime]
    refine ⟨hnu, fun a b hab => ?_⟩
    have hmul : Zsqrtd.norm a * Zsqrtd.norm b = 5 := by rw [← Zsqrtd.norm_mul, ← hab, hnz]
    have ha_nn : 0 ≤ Zsqrtd.norm a := by rw [Zsqrtd.norm_def]; nlinarith [mul_self_nonneg a.re, mul_self_nonneg a.im]
    have hb_nn : 0 ≤ Zsqrtd.norm b := by rw [Zsqrtd.norm_def]; nlinarith [mul_self_nonneg b.re, mul_self_nonneg b.im]
    have hdvd : Zsqrtd.norm a ∣ 5 := ⟨Zsqrtd.norm b, hmul.symm⟩
    have hle : Zsqrtd.norm a ≤ 5 := Int.le_of_dvd (by norm_num) hdvd
    interval_cases hna : Zsqrtd.norm a <;> try (norm_num at hdvd; done)
    · left; exact Zsqrtd.norm_eq_one_iff.mp (by rw [hna]; rfl)
    · right
      have hb1 : Zsqrtd.norm b = 1 := by nlinarith
      exact Zsqrtd.norm_eq_one_iff.mp (by rw [hb1]; rfl)
  have hg₁_prime : Prime g₁ := hnorm5 g₁ (by rw [Zsqrtd.norm_def]; norm_num [g₁])
  have hg₂_prime : Prime g₂ := hnorm5 g₂ (by rw [Zsqrtd.norm_def]; norm_num [g₂])
  have hg_prod : g₁ * g₂ = (5 : GaussianInt) := by ext <;> simp [g₁, g₂]
  have hndvd12 : ¬ g₁ ∣ g₂ := by
    rintro ⟨c, hc⟩
    have hmul : g₂ * g₂ = (5 : GaussianInt) * c := by
      calc g₂ * g₂ = g₂ * (g₁ * c) := by rw [hc]
        _ = (g₁ * g₂) * c := by ring
        _ = 5 * c := by rw [hg_prod]
    have hre := congrArg Zsqrtd.re hmul
    have him := congrArg Zsqrtd.im hmul
    simp [g₂] at hre him
    omega
  have hndvd21 : ¬ g₂ ∣ g₁ := by
    rintro ⟨c, hc⟩
    have hmul : g₁ * g₁ = (5 : GaussianInt) * c := by
      calc g₁ * g₁ = g₁ * (g₂ * c) := by rw [hc]
        _ = (g₁ * g₂) * c := by ring
        _ = 5 * c := by rw [hg_prod]
    have hre := congrArg Zsqrtd.re hmul
    simp [g₁] at hre
    omega
  -- Build the two distinct `HeightOneSpectrum (𝓞 GaussianRat)` ideals `P₁ = eO(span {g₁})`, `P₂ = eO(span {g₂})`.
  have hmax_map : ∀ g : GaussianInt, Prime g →
      (Ideal.map (eO : GaussianInt →+* 𝓞 GaussianRat) (Ideal.span {g})).IsMaximal := by
    intro g hg
    have hmax : (Ideal.span {g}).IsMaximal := PrincipalIdealRing.isMaximal_of_irreducible hg.irreducible
    have hcomap : Ideal.map (eO : GaussianInt →+* 𝓞 GaussianRat) (Ideal.span {g}) =
        Ideal.comap (eO.symm : 𝓞 GaussianRat →+* GaussianInt) (Ideal.span {g}) := by
      ext x
      rw [Ideal.map_span, Set.image_singleton, Ideal.mem_comap, Ideal.mem_span_singleton,
        Ideal.mem_span_singleton]
      constructor
      · rintro ⟨a, ha⟩; exact ⟨eO.symm a, by apply eO.injective; simp [ha]⟩
      · rintro ⟨b, hb⟩; exact ⟨eO b, by
          change x = eO g * eO b; rw [← map_mul, ← hb]; exact (eO.apply_symm_apply x).symm⟩
    rw [hcomap]
    exact Ideal.comap_isMaximal_of_surjective _ eO.symm.surjective
  let P₁ : Ideal (𝓞 GaussianRat) := Ideal.map (eO : GaussianInt →+* 𝓞 GaussianRat) (Ideal.span {g₁})
  let P₂ : Ideal (𝓞 GaussianRat) := Ideal.map (eO : GaussianInt →+* 𝓞 GaussianRat) (Ideal.span {g₂})
  have hP₁_max : P₁.IsMaximal := hmax_map g₁ hg₁_prime
  have hP₂_max : P₂.IsMaximal := hmax_map g₂ hg₂_prime
  have hP₁_ne : P₁ ≠ ⊥ := by
    intro hbot
    have hmem : eO g₁ ∈ P₁ := Ideal.mem_map_of_mem _ (Ideal.subset_span (Set.mem_singleton _))
    rw [hbot, Ideal.mem_bot] at hmem
    exact hg₁_prime.ne_zero (eO.injective (hmem.trans (map_zero eO).symm))
  have hP₂_ne : P₂ ≠ ⊥ := by
    intro hbot
    have hmem : eO g₂ ∈ P₂ := Ideal.mem_map_of_mem _ (Ideal.subset_span (Set.mem_singleton _))
    rw [hbot, Ideal.mem_bot] at hmem
    exact hg₂_prime.ne_zero (eO.injective (hmem.trans (map_zero eO).symm))
  let s₁ : IsDedekindDomain.HeightOneSpectrum (𝓞 GaussianRat) := ⟨P₁, hP₁_max.isPrime, hP₁_ne⟩
  let s₂ : IsDedekindDomain.HeightOneSpectrum (𝓞 GaussianRat) := ⟨P₂, hP₂_max.isPrime, hP₂_ne⟩
  let v₁ : FinitePlace GaussianRat := FinitePlace.equivHeightOneSpectrum.symm s₁
  let v₂ : FinitePlace GaussianRat := FinitePlace.equivHeightOneSpectrum.symm s₂
  have hv₁_max : v₁.maximalIdeal = s₁ := FinitePlace.equivHeightOneSpectrum.apply_symm_apply s₁
  have hv₂_max : v₂.maximalIdeal = s₂ := FinitePlace.equivHeightOneSpectrum.apply_symm_apply s₂
  have hmem_iff : ∀ (g : GaussianInt) (z : GaussianInt),
      eO z ∈ Ideal.map (eO : GaussianInt →+* 𝓞 GaussianRat) (Ideal.span {g}) ↔ g ∣ z := by
    intro g z
    rw [Ideal.map_span, Set.image_singleton, Ideal.mem_span_singleton]
    constructor
    · rintro ⟨u, hu⟩; exact ⟨eO.symm u, eO.injective (by simp [hu])⟩
    · rintro ⟨c, hc⟩; exact ⟨eO c, by change eO z = eO g * eO c; rw [← map_mul, ← hc]⟩
  have hv₁_ne_v₂ : v₁ ≠ v₂ := by
    intro heq
    have hI : P₁ = P₂ := by
      have := congrArg (fun v : FinitePlace GaussianRat => v.maximalIdeal.asIdeal) heq
      change v₁.maximalIdeal.asIdeal = v₂.maximalIdeal.asIdeal at this
      rw [hv₁_max, hv₂_max] at this; exact this
    have hmem : eO g₂ ∈ P₁ := hI ▸ Ideal.mem_map_of_mem _ (Ideal.subset_span (Set.mem_singleton _))
    exact hndvd12 ((hmem_iff g₁ g₂).mp hmem)
  have hv₁_prime : placePrime v₁ = 5 := by
    have h5in : (5 : 𝓞 GaussianRat) ∈ P₁ := by
      have h5 : (5 : 𝓞 GaussianRat) = eO (5 : GaussianInt) := (map_ofNat eO 5).symm
      rw [h5]; exact (hmem_iff g₁ 5).mpr ⟨g₂, hg_prod.symm⟩
    have h5u : (5 : ℤ) ∈ v₁.maximalIdeal.asIdeal.under ℤ := by
      rw [hv₁_max]; change (5 : 𝓞 GaussianRat) ∈ P₁; exact h5in
    rw [under_int_eq_span_placePrime v₁, Ideal.mem_span_singleton] at h5u
    have hdvd : placePrime v₁ ∣ 5 := Int.ofNat_dvd.mp h5u
    exact ((by decide : Nat.Prime 5).eq_one_or_self_of_dvd _ hdvd).resolve_left (placePrime_prime v₁).ne_one
  have hv₂_prime : placePrime v₂ = 5 := by
    have h5in : (5 : 𝓞 GaussianRat) ∈ P₂ := by
      have h5 : (5 : 𝓞 GaussianRat) = eO (5 : GaussianInt) := (map_ofNat eO 5).symm
      rw [h5]; exact (hmem_iff g₂ 5).mpr ⟨g₁, by rw [mul_comm, hg_prod]⟩
    have h5u : (5 : ℤ) ∈ v₂.maximalIdeal.asIdeal.under ℤ := by
      rw [hv₂_max]; change (5 : 𝓞 GaussianRat) ∈ P₂; exact h5in
    rw [under_int_eq_span_placePrime v₂, Ideal.mem_span_singleton] at h5u
    have hdvd : placePrime v₂ ∣ 5 := Int.ofNat_dvd.mp h5u
    exact ((by decide : Nat.Prime 5).eq_one_or_self_of_dvd _ hdvd).resolve_left (placePrime_prime v₂).ne_one
  have hfive_iff : ∀ w : FinitePlace GaussianRat, placePrime w = 5 ↔ w = v₁ ∨ w = v₂ := by
    intro w
    constructor
    · intro hw5
      have h5in : (5 : 𝓞 GaussianRat) ∈ w.maximalIdeal.asIdeal := by
        have h1 : (5 : ℤ) ∈ Ideal.span {(placePrime w : ℤ)} := by
          rw [hw5]; exact Ideal.subset_span (Set.mem_singleton _)
        rw [← under_int_eq_span_placePrime w, Ideal.mem_under] at h1
        simpa using h1
      have hprod_in : eO g₁ * eO g₂ ∈ w.maximalIdeal.asIdeal := by
        rw [← map_mul, hg_prod, map_ofNat]; exact h5in
      rcases w.maximalIdeal.isPrime.mem_or_mem hprod_in with h1 | h2
      · left
        have hle : P₁ ≤ w.maximalIdeal.asIdeal := by
          dsimp only [P₁]
          rw [Ideal.map_span, Set.image_singleton]
          exact Ideal.span_le.mpr (Set.singleton_subset_iff.mpr h1)
        have heq := hP₁_max.eq_of_le w.maximalIdeal.isPrime.ne_top hle
        exact FinitePlace.maximalIdeal_injective (IsDedekindDomain.HeightOneSpectrum.ext (by
          change w.maximalIdeal.asIdeal = v₁.maximalIdeal.asIdeal
          rw [hv₁_max]; exact heq.symm))
      · right
        have hle : P₂ ≤ w.maximalIdeal.asIdeal := by
          dsimp only [P₂]
          rw [Ideal.map_span, Set.image_singleton]
          exact Ideal.span_le.mpr (Set.singleton_subset_iff.mpr h2)
        have heq := hP₂_max.eq_of_le w.maximalIdeal.isPrime.ne_top hle
        exact FinitePlace.maximalIdeal_injective (IsDedekindDomain.HeightOneSpectrum.ext (by
          change w.maximalIdeal.asIdeal = v₂.maximalIdeal.asIdeal
          rw [hv₂_max]; exact heq.symm))
    · rintro (rfl | rfl)
      · exact hv₁_prime
      · exact hv₂_prime
  -- Fiber weight sum = 1 with two places of local degree ≥ 1 and total degree 2 forces both = 1!
  have hsum5 := sum_placeWeight_over_prime (F := GaussianRat) (p := 5) (by decide)
  have hsum_pair : placeWeight v₁ + placeWeight v₂ = 1 := by
    rw [← hsum5, finsum_eq_sum_of_support_subset _ (s := ({v₁, v₂} : Finset (FinitePlace GaussianRat)))]
    · rw [Finset.sum_pair hv₁_ne_v₂, ite_eq_left hv₁_prime, ite_eq_left hv₂_prime]
    · intro w hw
      simp only [Function.mem_support, ne_eq] at hw
      by_cases hw5 : placePrime w = 5
      · rcases (hfive_iff w).mp hw5 with rfl | rfl <;> simp
      · exact absurd (ite_eq_right hw5) hw
  have hdeg_sum : placeLocalDeg v₁ + placeLocalDeg v₂ = 2 := by
    unfold placeWeight at hsum_pair
    rw [gaussianRat_finrank] at hsum_pair
    have hR : (placeLocalDeg v₁ : ℝ) + (placeLocalDeg v₂ : ℝ) = 2 := by linarith
    exact_mod_cast hR
  have hdeg₁ : placeLocalDeg v₁ = 1 := by have := placeLocalDeg_pos v₁; have := placeLocalDeg_pos v₂; omega
  have hdeg₂ : placeLocalDeg v₂ = 1 := by have := placeLocalDeg_pos v₁; have := placeLocalDeg_pos v₂; omega
  have hw₁ : placeWeight v₁ = (1 : ℝ) / 2 := by unfold placeWeight; rw [hdeg₁, gaussianRat_finrank]; norm_num
  have hw₂ : placeWeight v₂ = (1 : ℝ) / 2 := by unfold placeWeight; rw [hdeg₂, gaussianRat_finrank]; norm_num
  -- Compute `paperAbsVal` of `α₁, α₂` at `v₁`, `v₂`, and all other places!
  have hval_unit : ∀ (w : FinitePlace GaussianRat) (g : GaussianInt),
      g ≠ 0 → eO g ∉ w.maximalIdeal.asIdeal →
      w (algebraMap GaussianInt GaussianRat g) = 1 ∧ paperAbsVal w (algebraMap GaussianInt GaussianRat g) = 1 := by
    intro w g hg0 hnot
    have hgO_ne : eO g ≠ 0 := fun h0 => hg0 (eO.injective (h0.trans (map_zero eO).symm))
    have hmul := FinitePlace.apply_mul_absNorm_pow_eq_one w hgO_ne
    have hcast : ((eO g : 𝓞 GaussianRat) : GaussianRat) = algebraMap GaussianInt GaussianRat g := rfl
    rw [hcast] at hmul
    have hndvd : ¬ w.maximalIdeal.asIdeal ∣ Ideal.span {eO g} := by
      rw [Ideal.dvd_iff_le]
      intro hle; exact hnot (hle (Ideal.subset_span (Set.mem_singleton _)))
    have hm0 : multiplicity w.maximalIdeal.asIdeal (Ideal.span {eO g}) = 0 := by
      rw [multiplicity, emultiplicity_eq_zero.mpr hndvd]; rfl
    rw [hm0, pow_zero, mul_one] at hmul
    refine ⟨hmul, ?_⟩
    unfold paperAbsVal; rw [hmul, Real.one_rpow]
  have hv₁_α₂ : v₁ α₂ = 1 ∧ paperAbsVal v₁ α₂ = 1 :=
    hval_unit v₁ g₂ hg₂_prime.ne_zero (by rw [hv₁_max]; intro hm; exact hndvd12 ((hmem_iff g₁ g₂).mp hm))
  have hv₂_α₁ : v₂ α₁ = 1 ∧ paperAbsVal v₂ α₁ = 1 :=
    hval_unit v₂ g₁ hg₁_prime.ne_zero (by rw [hv₂_max]; intro hm; exact hndvd21 ((hmem_iff g₂ g₁).mp hm))
  have hv₁_5 : paperAbsVal v₁ (5 : GaussianRat) = (1 : ℝ) / 5 := by
    have h := paperAbsVal_placePrime v₁; rw [hv₁_prime] at h; simpa [one_div] using h
  have hv₂_5 : paperAbsVal v₂ (5 : GaussianRat) = (1 : ℝ) / 5 := by
    have h := paperAbsVal_placePrime v₂; rw [hv₂_prime] at h; simpa [one_div] using h
  have hprod_rat : α₁ * α₂ = (5 : GaussianRat) := by
    change algebraMap GaussianInt GaussianRat g₁ * algebraMap GaussianInt GaussianRat g₂ = 5
    rw [← map_mul, hg_prod, map_ofNat]
  have hv₁_α₁_pap : paperAbsVal v₁ α₁ = (1 : ℝ) / 5 := by
    have h := paperAbsVal_mul v₁ α₁ α₂
    rw [hprod_rat, hv₁_5, hv₁_α₂.2, mul_one] at h; exact h.symm
  have hv₂_α₂_pap : paperAbsVal v₂ α₂ = (1 : ℝ) / 5 := by
    have h := paperAbsVal_mul v₂ α₁ α₂
    rw [hprod_rat, hv₂_5, hv₂_α₁.2, one_mul] at h; exact h.symm
  have hv₁_α₁_raw : v₁ α₁ = (1 : ℝ) / 5 := by
    unfold paperAbsVal at hv₁_α₁_pap; rw [hdeg₁] at hv₁_α₁_pap; simpa using hv₁_α₁_pap
  have hv₂_α₂_raw : v₂ α₂ = (1 : ℝ) / 5 := by
    unfold paperAbsVal at hv₂_α₂_pap; rw [hdeg₂] at hv₂_α₂_pap; simpa using hv₂_α₂_pap
  have hother_unit : ∀ w : FinitePlace GaussianRat, w ≠ v₁ → w ≠ v₂ →
      w α₁ = 1 ∧ paperAbsVal w α₁ = 1 ∧ w α₂ = 1 ∧ paperAbsVal w α₂ = 1 := by
    intro w hw1 hw2
    have hw5 : placePrime w ≠ 5 := fun h => by
      rcases (hfive_iff w).mp h with rfl | rfl
      · exact hw1 rfl
      · exact hw2 rfl
    have h5not : (5 : 𝓞 GaussianRat) ∉ w.maximalIdeal.asIdeal := by
      intro hm
      have h1 : (5 : ℤ) ∈ w.maximalIdeal.asIdeal.under ℤ := by rw [Ideal.mem_under]; simpa using hm
      rw [under_int_eq_span_placePrime w, Ideal.mem_span_singleton] at h1
      exact hw5 (((by decide : Nat.Prime 5).eq_one_or_self_of_dvd _ (Int.ofNat_dvd.mp h1)).resolve_left
        (placePrime_prime w).ne_one)
    have h1not : eO g₁ ∉ w.maximalIdeal.asIdeal := fun hm =>
      h5not (by have : (5 : 𝓞 GaussianRat) = eO g₁ * eO g₂ := by rw [← map_mul, hg_prod, map_ofNat]
                rw [this]; exact Ideal.mul_mem_right _ _ hm)
    have h2not : eO g₂ ∉ w.maximalIdeal.asIdeal := fun hm =>
      h5not (by have : (5 : 𝓞 GaussianRat) = eO g₁ * eO g₂ := by rw [← map_mul, hg_prod, map_ofNat]
                rw [this]; exact Ideal.mul_mem_left _ _ hm)
    have h1 := hval_unit w g₁ hg₁_prime.ne_zero h1not
    have h2 := hval_unit w g₂ hg₂_prime.ne_zero h2not
    exact ⟨h1.1, h1.2, h2.1, h2.2⟩
  have hrad₁ : initialDiskRadius D v₁ = (1 : ℝ) / 5 := by
    apply le_antisymm
    · calc initialDiskRadius D v₁ ≤ paperAbsVal v₁ α₁ :=
            initialDiskRadius_le_paperAbsVal (Finset.mem_insert_self α₁ _) v₁
        _ = (1 : ℝ) / 5 := hv₁_α₁_pap
    · unfold initialDiskRadius
      refine Finset.le_min' _ _ _ fun y hy => ?_
      rcases Finset.mem_insert.mp hy with rfl | hy'
      · norm_num
      · rcases Finset.mem_image.mp hy' with ⟨d, hd, rfl⟩
        rcases Finset.mem_insert.mp hd with rfl | hd'
        · rw [hv₁_α₁_pap]
        · rw [Finset.mem_singleton.mp hd', hv₁_α₂.2]; norm_num
  have hrad₂ : initialDiskRadius D v₂ = (1 : ℝ) / 5 := by
    apply le_antisymm
    · calc initialDiskRadius D v₂ ≤ paperAbsVal v₂ α₂ :=
            initialDiskRadius_le_paperAbsVal (Finset.mem_insert_of_mem (Finset.mem_singleton_self α₂)) v₂
        _ = (1 : ℝ) / 5 := hv₂_α₂_pap
    · unfold initialDiskRadius
      refine Finset.le_min' _ _ _ fun y hy => ?_
      rcases Finset.mem_insert.mp hy with rfl | hy'
      · norm_num
      · rcases Finset.mem_image.mp hy' with ⟨d, hd, rfl⟩
        rcases Finset.mem_insert.mp hd with rfl | hd'
        · rw [hv₂_α₁.2]; norm_num
        · rw [Finset.mem_singleton.mp hd', hv₂_α₂_pap]
  have hrad_other : ∀ w : FinitePlace GaussianRat, w ≠ v₁ → w ≠ v₂ → initialDiskRadius D w = 1 := by
    intro w hw1 hw2
    have ho := hother_unit w hw1 hw2
    apply le_antisymm (initialDiskRadius_le_one D w)
    unfold initialDiskRadius
    refine Finset.le_min' _ _ _ fun y hy => ?_
    rcases Finset.mem_insert.mp hy with rfl | hy'
    · exact le_rfl
    · rcases Finset.mem_image.mp hy' with ⟨d, hd, rfl⟩
      rcases Finset.mem_insert.mp hd with rfl | hd'
      · rw [ho.2.1]
      · rw [Finset.mem_singleton.mp hd', ho.2.2.2]
  have hsum_lhs :
      (∑ᶠ w : FinitePlace GaussianRat, placeWeight w * Real.log (initialDiskRadius D w)⁻¹) = Real.log 5 := by
    rw [finsum_eq_sum_of_support_subset _ (s := ({v₁, v₂} : Finset (FinitePlace GaussianRat)))]
    · rw [Finset.sum_pair hv₁_ne_v₂, hw₁, hw₂, hrad₁, hrad₂]
      norm_num; ring
    · intro w hw
      simp only [Function.mem_support, ne_eq] at hw
      by_contra hnot
      have hw1 : w ≠ v₁ := fun h => hnot (by simp [h])
      have hw2 : w ≠ v₂ := fun h => hnot (by simp [h])
      rw [hrad_other w hw1 hw2, inv_one, Real.log_one, mul_zero] at hw
      exact hw rfl
  -- Infinite places of `GaussianRat` satisfy `‖φ α₁‖² = ‖φ α₂‖² = 5`, so `w (αᵢ⁻¹) ≤ 1`!
  have hinf_posLog_zero : ∀ (φ : GaussianRat →+* ℂ) (g : GaussianInt),
      Zsqrtd.norm g = 5 → Real.posLog ‖φ (algebraMap GaussianInt GaussianRat g)⁻¹‖ = 0 := by
    intro φ g hng
    have hnorm_ge1 : (1 : ℝ) ≤ ‖φ (algebraMap GaussianInt GaussianRat g)‖ := by
      -- `i_φ := φ(algebraMap ⟨0, 1⟩)` satisfies `i_φ ^ 2 = -1`, so `i_φ = I` or `-I`!
      set j : ℂ := φ (algebraMap GaussianInt GaussianRat ⟨0, 1⟩)
      have hj2 : j ^ 2 = -1 := by
        have h1 : (⟨0, 1⟩ : GaussianInt) ^ 2 = (-1 : GaussianInt) := by rw [sq]; ext <;> simp
        have h2 := congrArg (fun x => φ (algebraMap GaussianInt GaussianRat x)) h1
        simpa [j] using h2
      have hj_cases : j = Complex.I ∨ j = -Complex.I := by
        have hfac : (j - Complex.I) * (j + Complex.I) = 0 := by
          have : (j - Complex.I) * (j + Complex.I) = j ^ 2 + 1 := by
            ring_nf; rw [Complex.I_sq]; ring
          rw [this, hj2]; ring
        rcases mul_eq_zero.mp hfac with h | h
        · left; exact sub_eq_zero.mp h
        · right; exact eq_neg_of_add_eq_zero_left h
      have hg_split : φ (algebraMap GaussianInt GaussianRat g) = (g.re : ℂ) + (g.im : ℂ) * j := by
        have hs : g = (g.re : GaussianInt) + (g.im : GaussianInt) * ⟨0, 1⟩ := by ext <;> simp
        conv_lhs => rw [hs]
        simp only [map_add, map_mul, map_intCast, j]
      have hsq : ‖φ (algebraMap GaussianInt GaussianRat g)‖ ^ 2 = 5 := by
        rw [hg_split, ← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
        have hR : (g.re : ℝ) * (g.re : ℝ) + (g.im : ℝ) * (g.im : ℝ) = 5 := by
          rw [Zsqrtd.norm_def] at hng
          exact_mod_cast (by linarith : g.re * g.re + g.im * g.im = 5)
        rcases hj_cases with hj | hj <;> rw [hj]
        · simp only [Complex.add_re, Complex.intCast_re, Complex.mul_re, Complex.I_re, mul_zero,
            Complex.intCast_im, Complex.I_im, mul_one, sub_self, add_zero, Complex.add_im,
            Complex.mul_im, zero_add]
          linarith
        · simp only [Complex.add_re, Complex.intCast_re, Complex.mul_re, Complex.neg_re,
            Complex.I_re, neg_zero, mul_zero, Complex.intCast_im, Complex.neg_im, Complex.I_im,
            mul_neg, mul_one, sub_zero, add_zero, Complex.add_im, Complex.mul_im]
          linarith
      nlinarith [norm_nonneg (φ (algebraMap GaussianInt GaussianRat g))]
    rw [map_inv₀, norm_inv, Real.posLog_eq_zero_iff, abs_of_nonneg (inv_nonneg.mpr (norm_nonneg _))]
    exact inv_le_one_of_one_le₀ hnorm_ge1
  have hht_α₁ : NumberField.absLogHeight₁ α₁⁻¹ = Real.log 5 / 2 := by
    rw [absLogHeight₁_eq_logHeight₁_div_finrank, gaussianRat_finrank, NumberField.logHeight₁_eq]
    have hinf0 : ∑ w : InfinitePlace GaussianRat, (w.mult : ℝ) * Real.posLog (w α₁⁻¹) = 0 := by
      rw [sum_infinitePlace_eq_sum_embeddings]
      exact Finset.sum_eq_zero fun φ _ => hinf_posLog_zero φ g₁ (by rw [Zsqrtd.norm_def]; norm_num [g₁])
    have hfin5 : ∑ᶠ w : FinitePlace GaussianRat, Real.posLog (w α₁⁻¹) = Real.log 5 := by
      rw [finsum_eq_single _ v₁]
      · rw [map_inv₀, hv₁_α₁_raw]; norm_num; rw [Real.posLog_eq_log (by norm_num)]
      · intro w hw
        by_cases hw2 : w = v₂
        · subst hw2; rw [map_inv₀, hv₂_α₁.1, inv_one, Real.posLog_one]
        · rw [map_inv₀, (hother_unit w hw hw2).1, inv_one, Real.posLog_one]
    change ((∑ w : InfinitePlace GaussianRat, (w.mult : ℝ) * Real.posLog (w α₁⁻¹)) +
      ∑ᶠ w : FinitePlace GaussianRat, Real.posLog (w α₁⁻¹)) / 2 = Real.log 5 / 2
    rw [hinf0, hfin5, zero_add]
  have hht_α₂ : NumberField.absLogHeight₁ α₂⁻¹ = Real.log 5 / 2 := by
    rw [absLogHeight₁_eq_logHeight₁_div_finrank, gaussianRat_finrank, NumberField.logHeight₁_eq]
    have hinf0 : ∑ w : InfinitePlace GaussianRat, (w.mult : ℝ) * Real.posLog (w α₂⁻¹) = 0 := by
      rw [sum_infinitePlace_eq_sum_embeddings]
      exact Finset.sum_eq_zero fun φ _ => hinf_posLog_zero φ g₂ (by rw [Zsqrtd.norm_def]; norm_num [g₂])
    have hfin5 : ∑ᶠ w : FinitePlace GaussianRat, Real.posLog (w α₂⁻¹) = Real.log 5 := by
      rw [finsum_eq_single _ v₂]
      · rw [map_inv₀, hv₂_α₂_raw]; norm_num; rw [Real.posLog_eq_log (by norm_num)]
      · intro w hw
        by_cases hw1 : w = v₁
        · subst hw1; rw [map_inv₀, hv₁_α₂.1, inv_one, Real.posLog_one]
        · rw [map_inv₀, (hother_unit w hw1 hw).2.2.1, inv_one, Real.posLog_one]
    change ((∑ w : InfinitePlace GaussianRat, (w.mult : ℝ) * Real.posLog (w α₂⁻¹)) +
      ∑ᶠ w : FinitePlace GaussianRat, Real.posLog (w α₂⁻¹)) / 2 = Real.log 5 / 2
    rw [hinf0, hfin5, zero_add]
  have hα_ne : α₁ ≠ α₂ := fun h => by
    have := IsFractionRing.injective GaussianInt GaussianRat h
    have him := congrArg Zsqrtd.im this
    simp at him
  have hsum_rhs : (∑ d ∈ D, NumberField.absLogHeight₁ d⁻¹) = Real.log 5 := by
    change (∑ d ∈ ({α₁, α₂} : Finset GaussianRat), NumberField.absLogHeight₁ d⁻¹) = Real.log 5
    rw [Finset.sum_pair hα_ne, hht_α₁, hht_α₂]; ring
  have hpuiseux : ∀ (n ℓ cardG : ℕ),
      puiseuxRadius n ℓ cardG 2 D v₁ =
        (5 : ℝ) ^ (-((1 : ℝ) + 2 * radiusLossExponent n ℓ 5 cardG)) ∧
      puiseuxRadius n ℓ cardG 2 D v₂ =
        (5 : ℝ) ^ (-((1 : ℝ) + 2 * radiusLossExponent n ℓ 5 cardG)) := by
    intro n ℓ cardG
    have h5pos : (0 : ℝ) < 5 := by norm_num
    constructor
    · unfold puiseuxRadius
      rw [hrad₁, hv₁_prime]
      have h15 : (1 : ℝ) / 5 = (5 : ℝ) ^ (-1 : ℝ) := by rw [Real.rpow_neg_one]; norm_num
      rw [h15, Nat.cast_ofNat, ← Real.rpow_add h5pos]
      congr 1; ring
    · unfold puiseuxRadius
      rw [hrad₂, hv₂_prime]
      have h15 : (1 : ℝ) / 5 = (5 : ℝ) ^ (-1 : ℝ) := by rw [Real.rpow_neg_one]; norm_num
      rw [h15, Nat.cast_ofNat, ← Real.rpow_add h5pos]
      congr 1; ring
  exact ⟨v₁, v₂, hv₁_ne_v₂, hfive_iff, hdeg₁, hdeg₂, hw₁, hw₂,
    hv₁_α₁_pap, hv₁_α₂.2, hv₂_α₁.2, hv₂_α₂_pap, hrad₁, hrad₂, hsum_lhs, hsum_rhs, hpuiseux⟩

end GaussianRatSanityCheck

section ArchimedeanAndAllPlaces

variable {F : Type*} [Field F] [NumberField F]

/-- `0 < archPlaceWeight v`. -/
theorem archPlaceWeight_pos (v : InfinitePlace F) : 0 < archPlaceWeight v := by
  unfold archPlaceWeight
  have hmult : (0 : ℝ) < (v.mult : ℝ) := by
    have : 0 < v.mult := Nat.pos_of_ne_zero v.mult_ne_zero
    exact Nat.cast_pos.mpr this
  exact div_pos hmult (Nat.cast_pos.mpr Module.finrank_pos)

/-- Total archimedean weight equals `1`: `∑ v : InfinitePlace F, archPlaceWeight v = 1`. -/
theorem sum_archPlaceWeight : ∑ v : InfinitePlace F, archPlaceWeight v = 1 := by
  unfold archPlaceWeight
  rw [← Finset.sum_div]
  have hsum : (∑ v : InfinitePlace F, (v.mult : ℝ)) = (Module.finrank ℚ F : ℝ) := by
    exact_mod_cast InfinitePlace.sum_mult_eq (K := F)
  rw [hsum, div_self (Nat.cast_ne_zero.mpr Module.finrank_pos.ne')]

/-- Empty difference set gives `archInitialDiskRadius ∅ v = 1`. -/
theorem archInitialDiskRadius_empty (v : InfinitePlace F) :
    archInitialDiskRadius (∅ : Finset F) v = 1 := by
  unfold archInitialDiskRadius; simp

/-- `archInitialDiskRadius D v ≤ 1`. -/
theorem archInitialDiskRadius_le_one (D : Finset F) (v : InfinitePlace F) :
    archInitialDiskRadius D v ≤ 1 := by
  unfold archInitialDiskRadius
  exact Finset.min'_le _ 1 (Finset.mem_insert_self 1 _)

/-- `archInitialDiskRadius D v ≤ v d` for every `d ∈ D`. -/
theorem archInitialDiskRadius_le_apply {D : Finset F} {d : F} (hd : d ∈ D) (v : InfinitePlace F) :
    archInitialDiskRadius D v ≤ v d := by
  unfold archInitialDiskRadius
  exact Finset.min'_le _ _ (Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ hd))

/-- `0 < archInitialDiskRadius D v` whenever all `d ∈ D` are nonzero. -/
theorem archInitialDiskRadius_pos {D : Finset F} (hD : ∀ d ∈ D, d ≠ 0) (v : InfinitePlace F) :
    0 < archInitialDiskRadius D v := by
  unfold archInitialDiskRadius
  have hmem := Finset.min'_mem (insert (1 : ℝ) (D.image (fun d => v d))) (Finset.insert_nonempty _ _)
  rcases Finset.mem_insert.mp hmem with h1 | himg
  · rw [h1]; exact zero_lt_one
  · rcases Finset.mem_image.mp himg with ⟨d, hd, hEq⟩
    rw [← hEq]
    exact v.val.pos (hD d hd)

/-- Pointwise archimedean log bound: `Real.log (archInitialDiskRadius D v)⁻¹ ≤ ∑ d ∈ D, Real.posLog (v d⁻¹)`. -/
lemma log_archInitialDiskRadius_inv_le_sum_posLog {D : Finset F} (_hD : ∀ d ∈ D, d ≠ 0)
    (v : InfinitePlace F) :
    Real.log (archInitialDiskRadius D v)⁻¹ ≤ ∑ d ∈ D, Real.posLog (v d⁻¹) := by
  have hmem := Finset.min'_mem (insert (1 : ℝ) (D.image (fun d => v d))) (Finset.insert_nonempty _ _)
  rcases Finset.mem_insert.mp hmem with h1 | himg
  · change archInitialDiskRadius D v = 1 at h1
    rw [h1, inv_one, Real.log_one]
    exact Finset.sum_nonneg fun d _ => Real.posLog_nonneg
  · rcases Finset.mem_image.mp himg with ⟨d₀, hd₀, hEq⟩
    change v d₀ = archInitialDiskRadius D v at hEq
    rw [← hEq, ← map_inv₀]
    calc Real.log (v d₀⁻¹)
        ≤ Real.posLog (v d₀⁻¹) := le_max_right 0 _
      _ ≤ ∑ d ∈ D, Real.posLog (v d⁻¹) :=
          Finset.single_le_sum (f := fun d => Real.posLog (v d⁻¹))
            (fun _ _ => Real.posLog_nonneg) hd₀

/-- **Section 3.2 Combined All-Places (Archimedean + Nonarchimedean) Initial-Disk Height Bound
(strengthening of `v1` lines 683--687):**
Whereas `v1` lines 683--685 bound the finite-place sum alone and lines 686--687 note that the same
choice with ordinary absolute values works at infinity (complex covering theory remains outside
Lean), for ANY number field `F` and ANY finite set `D : Finset F` of nonzero differences
(including `D = ∅`), the sum of BOTH the archimedean weighted initial-disk log-losses AND the
nonarchimedean weighted initial-disk log-losses simultaneously satisfies
  `(∑ v : InfinitePlace F, archPlaceWeight v * Real.log (archInitialDiskRadius D v)⁻¹) +`
  `  (∑ᶠ v : FinitePlace F, placeWeight v * Real.log (initialDiskRadius D v)⁻¹) ≤`
  `  ∑ d ∈ D, NumberField.absLogHeight₁ d⁻¹`
counting every archimedean and nonarchimedean term of `NumberField.logHeight₁_eq` once! -/
theorem sum_all_places_initial_disk_log_inv_le_absLogHeight {D : Finset F} (hD : ∀ d ∈ D, d ≠ 0) :
    (∑ v : InfinitePlace F, archPlaceWeight v * Real.log (archInitialDiskRadius D v)⁻¹) +
      (∑ᶠ v : FinitePlace F, placeWeight v * Real.log (initialDiskRadius D v)⁻¹) ≤
      ∑ d ∈ D, NumberField.absLogHeight₁ d⁻¹ := by
  classical
  have hfin_a : { v : FinitePlace F | initialDiskRadius D v ≠ 1 }.Finite :=
    initialDiskRadius_ne_one_finite hD
  have hsupp_lhs :
      (Function.support (fun v : FinitePlace F =>
        placeWeight v * Real.log (initialDiskRadius D v)⁻¹)).Finite := by
    refine hfin_a.subset ?_
    intro v hv
    simp only [Function.mem_support, ne_eq] at hv
    intro h1; rw [h1, inv_one, Real.log_one, mul_zero] at hv; exact hv rfl
  have hfin_d : ∀ d ∈ D, (Function.support (fun v : FinitePlace F => Real.posLog (v d⁻¹))).Finite := by
    intro d hd
    refine (FinitePlace.hasFiniteMulSupport (inv_ne_zero (hD d hd))).subset ?_
    intro v hv
    simp only [Function.mem_support, ne_eq] at hv
    simp only [Function.mem_mulSupport, ne_eq]
    intro h1; rw [h1, Real.posLog_one] at hv; exact hv rfl
  let S : Finset (FinitePlace F) :=
    hsupp_lhs.toFinset ∪ D.biUnion (fun d => if hd : d ∈ D then (hfin_d d hd).toFinset else ∅)
  -- Bound the archimedean sum by `∑ d ∈ D, [F:ℚ]⁻¹ * ∑ v : InfinitePlace F, v.mult * posLog (v d⁻¹)`.
  have harch :
      ∑ v : InfinitePlace F, archPlaceWeight v * Real.log (archInitialDiskRadius D v)⁻¹ ≤
      ∑ d ∈ D, (Module.finrank ℚ F : ℝ)⁻¹ *
        (∑ v : InfinitePlace F, (v.mult : ℝ) * Real.posLog (v d⁻¹)) := by
    calc ∑ v : InfinitePlace F, archPlaceWeight v * Real.log (archInitialDiskRadius D v)⁻¹
        ≤ ∑ v : InfinitePlace F, archPlaceWeight v * (∑ d ∈ D, Real.posLog (v d⁻¹)) :=
          Finset.sum_le_sum fun v _ =>
            mul_le_mul_of_nonneg_left (log_archInitialDiskRadius_inv_le_sum_posLog hD v)
              (archPlaceWeight_pos v).le
      _ = ∑ d ∈ D, ∑ v : InfinitePlace F, archPlaceWeight v * Real.posLog (v d⁻¹) := by
          simp_rw [Finset.mul_sum]; exact Finset.sum_comm
      _ = ∑ d ∈ D, (Module.finrank ℚ F : ℝ)⁻¹ *
            (∑ v : InfinitePlace F, (v.mult : ℝ) * Real.posLog (v d⁻¹)) := by
          refine Finset.sum_congr rfl fun d _ => ?_
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun v _ => ?_
          unfold archPlaceWeight; ring
  -- Bound the nonarchimedean sum by `∑ d ∈ D, [F:ℚ]⁻¹ * ∑ᶠ v : FinitePlace F, posLog (v d⁻¹)`.
  have hnonarch :
      (∑ᶠ v : FinitePlace F, placeWeight v * Real.log (initialDiskRadius D v)⁻¹) ≤
      ∑ d ∈ D, (Module.finrank ℚ F : ℝ)⁻¹ * (∑ᶠ v : FinitePlace F, Real.posLog (v d⁻¹)) := by
    rw [finsum_eq_sum_of_support_subset _ (s := S) (fun v hv =>
      Finset.mem_union_left _ (hsupp_lhs.mem_toFinset.mpr hv))]
    calc ∑ v ∈ S, placeWeight v * Real.log (initialDiskRadius D v)⁻¹
        ≤ ∑ v ∈ S, placeWeight v * (∑ d ∈ D, Real.posLog (paperAbsVal v d⁻¹)) :=
          Finset.sum_le_sum fun v _ =>
            mul_le_mul_of_nonneg_left (log_initialDiskRadius_inv_le_sum_posLog hD v)
              (placeWeight_pos v).le
      _ = ∑ d ∈ D, ∑ v ∈ S, placeWeight v * Real.posLog (paperAbsVal v d⁻¹) := by
          simp_rw [Finset.mul_sum]; exact Finset.sum_comm
      _ = ∑ d ∈ D, (Module.finrank ℚ F : ℝ)⁻¹ * (∑ v ∈ S, Real.posLog (v d⁻¹)) := by
          refine Finset.sum_congr rfl fun d _ => ?_
          simp_rw [placeWeight_mul_posLog_paperAbsVal, ← Finset.mul_sum]
      _ = ∑ d ∈ D, (Module.finrank ℚ F : ℝ)⁻¹ * (∑ᶠ v : FinitePlace F, Real.posLog (v d⁻¹)) := by
          refine Finset.sum_congr rfl fun d hd => ?_
          congr 1
          rw [finsum_eq_sum_of_support_subset _ (s := S)]
          intro v hv
          refine Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨d, hd, ?_⟩)
          rw [dite_eq_left hd]
          exact (hfin_d d hd).mem_toFinset.mpr hv
  -- Combine both sums into `∑ d ∈ D, NumberField.absLogHeight₁ d⁻¹`!
  calc (∑ v : InfinitePlace F, archPlaceWeight v * Real.log (archInitialDiskRadius D v)⁻¹) +
        (∑ᶠ v : FinitePlace F, placeWeight v * Real.log (initialDiskRadius D v)⁻¹)
      ≤ (∑ d ∈ D, (Module.finrank ℚ F : ℝ)⁻¹ *
          (∑ v : InfinitePlace F, (v.mult : ℝ) * Real.posLog (v d⁻¹))) +
        (∑ d ∈ D, (Module.finrank ℚ F : ℝ)⁻¹ * (∑ᶠ v : FinitePlace F, Real.posLog (v d⁻¹))) :=
        add_le_add harch hnonarch
    _ = ∑ d ∈ D, NumberField.absLogHeight₁ d⁻¹ := by
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun d _ => ?_
        rw [absLogHeight₁_eq_logHeight₁_div_finrank, div_eq_inv_mul, NumberField.logHeight₁_eq]
        change (Module.finrank ℚ F : ℝ)⁻¹ * (∑ v : InfinitePlace F, (v.mult : ℝ) * Real.posLog (v d⁻¹)) +
            (Module.finrank ℚ F : ℝ)⁻¹ * (∑ᶠ v : FinitePlace F, Real.posLog (v d⁻¹)) =
          (Module.finrank ℚ F : ℝ)⁻¹ *
            ((∑ v : InfinitePlace F, (v.mult : ℝ) * Real.posLog (v d⁻¹)) +
              (∑ᶠ v : FinitePlace F, Real.posLog (v d⁻¹)))
        ring

/-- **Section 3.2 Archimedean Extension Invariance (`v1` lines 686--687, 710--712):**
For any finite extension `K ↪ L` of number fields, extending the data field preserves the
archimedean weighted initial-disk log-sum verbatim. -/
theorem extension_invariance_archimedean
    {K L : Type*} [Field K] [NumberField K] [Field L] [NumberField L] [Algebra K L] [DecidableEq L]
    (D : Finset K) :
    (∑ w : InfinitePlace L,
      archPlaceWeight w * Real.log (archInitialDiskRadius (D.image (algebraMap K L)) w)⁻¹) =
      (∑ v : InfinitePlace K,
        archPlaceWeight v * Real.log (archInitialDiskRadius D v)⁻¹) := by
  classical
  -- Rewrite via complex embeddings: for each `ψ : L →+* ℂ`, the image `{‖ψ (algebraMap d)‖}`
  -- depends only on `φ = ψ.comp (algebraMap K L)`, and each fiber has cardinality `[L : K]`!
  let fK : (K →+* ℂ) → ℝ := fun φ =>
    Real.log ((insert (1 : ℝ) (D.image (fun d => ‖φ d‖))).min' (Finset.insert_nonempty _ _))⁻¹
  let fL : (L →+* ℂ) → ℝ := fun ψ =>
    Real.log ((insert (1 : ℝ) ((D.image (algebraMap K L)).image (fun d => ‖ψ d‖))).min'
      (Finset.insert_nonempty _ _))⁻¹
  have hL_eq :
      (∑ w : InfinitePlace L,
        archPlaceWeight w * Real.log (archInitialDiskRadius (D.image (algebraMap K L)) w)⁻¹) =
      (Module.finrank ℚ L : ℝ)⁻¹ * (∑ ψ : L →+* ℂ, fL ψ) := by
    have h1 : ∀ w : InfinitePlace L,
        archPlaceWeight w * Real.log (archInitialDiskRadius (D.image (algebraMap K L)) w)⁻¹ =
        (Module.finrank ℚ L : ℝ)⁻¹ *
          ((w.mult : ℝ) * Real.log (archInitialDiskRadius (D.image (algebraMap K L)) w)⁻¹) := by
      intro w; unfold archPlaceWeight; ring
    simp_rw [h1, ← Finset.mul_sum]
    congr 1
    rw [← Finset.sum_fiberwise Finset.univ (fun ψ : L →+* ℂ => InfinitePlace.mk ψ) fL]
    refine Finset.sum_congr rfl fun w _ => ?_
    have hconst : ∀ ψ ∈ Finset.univ.filter (fun ψ : L →+* ℂ => InfinitePlace.mk ψ = w),
        fL ψ = Real.log (archInitialDiskRadius (D.image (algebraMap K L)) w)⁻¹ := by
      intro ψ hψ
      have hmk := (Finset.mem_filter.mp hψ).2
      have hval : ∀ y : L, ‖ψ y‖ = w y := fun y => by rw [← hmk, InfinitePlace.apply]
      dsimp only [fL]
      unfold archInitialDiskRadius
      congr 2
      have himg : (D.image (algebraMap K L)).image (fun d => ‖ψ d‖) =
          (D.image (algebraMap K L)).image (fun d => w d) := by
        ext r; simp only [Finset.mem_image]
        exact ⟨fun ⟨d, hd, hr⟩ => ⟨d, hd, by rw [← hval d]; exact hr⟩,
               fun ⟨d, hd, hr⟩ => ⟨d, hd, by rw [hval d]; exact hr⟩⟩
      simp_rw [himg]
    rw [Finset.sum_congr rfl hconst, Finset.sum_const, InfinitePlace.card_filter_mk_eq, nsmul_eq_mul]
  have hK_eq :
      (∑ v : InfinitePlace K,
        archPlaceWeight v * Real.log (archInitialDiskRadius D v)⁻¹) =
      (Module.finrank ℚ K : ℝ)⁻¹ * (∑ φ : K →+* ℂ, fK φ) := by
    have h1 : ∀ v : InfinitePlace K,
        archPlaceWeight v * Real.log (archInitialDiskRadius D v)⁻¹ =
        (Module.finrank ℚ K : ℝ)⁻¹ *
          ((v.mult : ℝ) * Real.log (archInitialDiskRadius D v)⁻¹) := by
      intro v; unfold archPlaceWeight; ring
    simp_rw [h1, ← Finset.mul_sum]
    congr 1
    rw [← Finset.sum_fiberwise Finset.univ (fun φ : K →+* ℂ => InfinitePlace.mk φ) fK]
    refine Finset.sum_congr rfl fun v _ => ?_
    have hconst : ∀ φ ∈ Finset.univ.filter (fun φ : K →+* ℂ => InfinitePlace.mk φ = v),
        fK φ = Real.log (archInitialDiskRadius D v)⁻¹ := by
      intro φ hφ
      have hmk := (Finset.mem_filter.mp hφ).2
      have hval : ∀ y : K, ‖φ y‖ = v y := fun y => by rw [← hmk, InfinitePlace.apply]
      dsimp only [fK]
      unfold archInitialDiskRadius
      congr 2
      have himg : D.image (fun d => ‖φ d‖) = D.image (fun d => v d) := by
        ext r; simp only [Finset.mem_image]
        exact ⟨fun ⟨d, hd, hr⟩ => ⟨d, hd, by rw [← hval d]; exact hr⟩,
               fun ⟨d, hd, hr⟩ => ⟨d, hd, by rw [hval d]; exact hr⟩⟩
      simp_rw [himg]
    rw [Finset.sum_congr rfl hconst, Finset.sum_const, InfinitePlace.card_filter_mk_eq, nsmul_eq_mul]
  rw [hL_eq, hK_eq]
  rw [← Finset.sum_fiberwise Finset.univ (fun ψ : L →+* ℂ => ψ.comp (algebraMap K L)) fL]
  have hfib : ∀ φ : K →+* ℂ,
      (∑ ψ ∈ Finset.univ.filter (fun ψ : L →+* ℂ => ψ.comp (algebraMap K L) = φ), fL ψ) =
        (Module.finrank K L : ℝ) * fK φ := by
    intro φ
    have hconst : ∀ ψ ∈ Finset.univ.filter (fun ψ : L →+* ℂ => ψ.comp (algebraMap K L) = φ),
        fL ψ = fK φ := by
      intro ψ hψ
      have hEq := (Finset.mem_filter.mp hψ).2
      dsimp only [fL, fK]
      congr 2
      have himg : (D.image (algebraMap K L)).image (fun d => ‖ψ d‖) = D.image (fun d => ‖φ d‖) := by
        ext r; simp only [Finset.mem_image]
        constructor
        · rintro ⟨_, ⟨d, hd, rfl⟩, rfl⟩
          exact ⟨d, hd, by rw [← RingHom.comp_apply, hEq]⟩
        · rintro ⟨d, hd, rfl⟩
          exact ⟨algebraMap K L d, ⟨d, hd, rfl⟩, by rw [← RingHom.comp_apply, hEq]⟩
      simp_rw [himg]
    rw [Finset.sum_congr rfl hconst, Finset.sum_const, nsmul_eq_mul]
    congr 1
    let _ : Algebra K ℂ := φ.toAlgebra
    have : FiniteDimensional K L := Module.Finite.of_restrictScalars_finite ℚ K L
    have hcard_alg : Fintype.card (L →ₐ[K] ℂ) = Module.finrank K L := AlgHom.card K L ℂ
    have hbij : (Finset.univ.filter (fun ψ : L →+* ℂ => ψ.comp (algebraMap K L) = φ)).card =
        Fintype.card (L →ₐ[K] ℂ) := by
      rw [← Fintype.card_coe]
      refine Fintype.card_congr ?_
      exact
        { toFun := fun ⟨ψ, hψ⟩ =>
            { toRingHom := ψ
              commutes' := fun r => RingHom.congr_fun (Finset.mem_filter.mp hψ).2 r }
          invFun := fun f => ⟨f.toRingHom, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
            ext r; exact f.commutes r⟩⟩
          left_inv := fun ⟨_, _⟩ => by ext; rfl
          right_inv := fun _ => by ext; rfl }
    rw [hbij, hcard_alg]
  simp_rw [hfib, ← Finset.mul_sum]
  have htower : Module.finrank ℚ K * Module.finrank K L = Module.finrank ℚ L :=
    Module.finrank_mul_finrank ℚ K L
  have hKL_ne : (Module.finrank K L : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Module.finrank_pos.ne'
  have hQ_ne : (Module.finrank ℚ K : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Module.finrank_pos.ne'
  rw [← htower]
  push_cast
  field_simp [hKL_ne, hQ_ne]

/-- **Sharp All-Places Sanity Check (`F = ℚ(i)`, `D = {3, 3⁻¹}`, strengthening of `v1` lines 683--687):**
On `F = ℚ(i)` with `D = {3, 3⁻¹}`:
- the archimedean weighted sum equals `Real.log 3` (driven by `|3⁻¹|_∞ = 1/3`),
- the nonarchimedean weighted sum equals `Real.log 3` (driven by `|3|_{v_3}^{paper} = 1/3`),
- the combined all-places sum equals `2 * Real.log 3`, achieving **exact equality** with
  `∑ d ∈ D, NumberField.absLogHeight₁ d⁻¹ = Real.log 3 + Real.log 3 = 2 * Real.log 3`! -/
theorem gaussianRat_all_places_sharp_check :
    let D : Finset GaussianRat := {(3 : GaussianRat), (3 : GaussianRat)⁻¹}
    (∑ v : InfinitePlace GaussianRat, archPlaceWeight v * Real.log (archInitialDiskRadius D v)⁻¹) =
      Real.log 3 ∧
    (∑ᶠ v : FinitePlace GaussianRat, placeWeight v * Real.log (initialDiskRadius D v)⁻¹) =
      Real.log 3 ∧
    (∑ d ∈ D, NumberField.absLogHeight₁ d⁻¹) = 2 * Real.log 3 := by
  intro D
  classical
  have h3_ne : (3 : GaussianRat) ≠ (3 : GaussianRat)⁻¹ := by
    intro h
    have hmul : (3 : GaussianRat) * (3 : GaussianRat) = 1 := by
      calc (3 : GaussianRat) * (3 : GaussianRat) = (3 : GaussianRat) * (3 : GaussianRat)⁻¹ := by
            conv_lhs => rhs; rw [h]
        _ = 1 := mul_inv_cancel₀ (by norm_num)
    norm_num at hmul
  -- 1. Archimedean sum = `Real.log 3`: at every `v : InfinitePlace GaussianRat`, `v 3 = 3`, `v 3⁻¹ = 1/3`!
  have harch :
      (∑ v : InfinitePlace GaussianRat, archPlaceWeight v * Real.log (archInitialDiskRadius D v)⁻¹) =
      Real.log 3 := by
    have hrad : ∀ v : InfinitePlace GaussianRat, archInitialDiskRadius D v = (1 : ℝ) / 3 := by
      intro v
      have hv3 : v (3 : GaussianRat) = 3 := by
        rw [← InfinitePlace.mk_embedding v, InfinitePlace.apply, map_ofNat]
        norm_num
      have hv3i : v ((3 : GaussianRat)⁻¹) = (1 : ℝ) / 3 := by
        rw [map_inv₀, hv3, one_div]
      apply le_antisymm
      · calc archInitialDiskRadius D v ≤ v ((3 : GaussianRat)⁻¹) :=
              archInitialDiskRadius_le_apply (Finset.mem_insert_of_mem (Finset.mem_singleton_self _)) v
          _ = (1 : ℝ) / 3 := hv3i
      · unfold archInitialDiskRadius
        refine Finset.le_min' _ _ _ fun y hy => ?_
        rcases Finset.mem_insert.mp hy with rfl | hy'
        · norm_num
        · rcases Finset.mem_image.mp hy' with ⟨d, hd, rfl⟩
          rcases Finset.mem_insert.mp hd with rfl | hd'
          · rw [hv3]; norm_num
          · rw [Finset.mem_singleton.mp hd', hv3i]
    have hsum_eq :
        ∑ v : InfinitePlace GaussianRat, archPlaceWeight v * Real.log (archInitialDiskRadius D v)⁻¹ =
        (∑ v : InfinitePlace GaussianRat, archPlaceWeight v) * Real.log 3 := by
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun v _ => ?_
      rw [hrad v]; norm_num
    rw [hsum_eq, sum_archPlaceWeight, one_mul]
  -- 2. Nonarchimedean sum = `Real.log 3`: at unique `v₃ ∣ 3`, `paperAbsVal v₃ 3 = 1/3`, `paperAbsVal v₃ 3⁻¹ = 3`,
  -- and at every other `w ≠ v₃`, both `paperAbsVal = 1`!
  obtain ⟨_, v₃, hv₃_prime, hv₃_uniq, _, hv₃_weight, _, hv₃_pap, _, hv₃_ht3i, _⟩ :=
    gaussianRat_three_sanity_check
  have hnonarch :
      (∑ᶠ w : FinitePlace GaussianRat, placeWeight w * Real.log (initialDiskRadius D w)⁻¹) =
      Real.log 3 := by
    have hrad_v3 : initialDiskRadius D v₃ = (1 : ℝ) / 3 := by
      have hp_inv : paperAbsVal v₃ ((3 : GaussianRat)⁻¹) = 3 := by
        rw [paperAbsVal_inv, hv₃_pap]; norm_num
      apply le_antisymm
      · calc initialDiskRadius D v₃ ≤ paperAbsVal v₃ (3 : GaussianRat) :=
              initialDiskRadius_le_paperAbsVal (Finset.mem_insert_self _ _) v₃
          _ = (1 : ℝ) / 3 := hv₃_pap
      · unfold initialDiskRadius
        refine Finset.le_min' _ _ _ fun y hy => ?_
        rcases Finset.mem_insert.mp hy with rfl | hy'
        · norm_num
        · rcases Finset.mem_image.mp hy' with ⟨d, hd, rfl⟩
          rcases Finset.mem_insert.mp hd with rfl | hd'
          · rw [hv₃_pap]
          · rw [Finset.mem_singleton.mp hd', hp_inv]; norm_num
    have hrad_other : ∀ w : FinitePlace GaussianRat, w ≠ v₃ → initialDiskRadius D w = 1 := by
      intro w hw
      have hw3 : placePrime w ≠ 3 := fun h => hw (hv₃_uniq w h)
      have h3_not_mem : (3 : 𝓞 GaussianRat) ∉ w.maximalIdeal.asIdeal := by
        intro hmem
        have h1 : (3 : ℤ) ∈ w.maximalIdeal.asIdeal.under ℤ := by rw [Ideal.mem_under]; simpa using hmem
        rw [under_int_eq_span_placePrime w, Ideal.mem_span_singleton] at h1
        exact hw3 (((by decide : Nat.Prime 3).eq_one_or_self_of_dvd _ (Int.ofNat_dvd.mp h1)).resolve_left
          (placePrime_prime w).ne_one)
      have hw3_eq1 : w (3 : GaussianRat) = 1 := by
        have hmul := FinitePlace.apply_mul_absNorm_pow_eq_one w (x := (3 : 𝓞 GaussianRat)) (by norm_num)
        have hcast : ((3 : 𝓞 GaussianRat) : GaussianRat) = (3 : GaussianRat) :=
          map_ofNat (algebraMap (𝓞 GaussianRat) GaussianRat) 3
        rw [hcast] at hmul
        have hndvd : ¬ w.maximalIdeal.asIdeal ∣ Ideal.span {(3 : 𝓞 GaussianRat)} := by
          rw [Ideal.dvd_iff_le]
          intro hle; exact h3_not_mem (hle (Ideal.subset_span (Set.mem_singleton _)))
        have hmult0 : multiplicity w.maximalIdeal.asIdeal (Ideal.span {(3 : 𝓞 GaussianRat)}) = 0 := by
          rw [multiplicity, emultiplicity_eq_zero.mpr hndvd]; rfl
        rw [hmult0, pow_zero, mul_one] at hmul; exact hmul
      have hpap1 : paperAbsVal w (3 : GaussianRat) = 1 := by unfold paperAbsVal; rw [hw3_eq1, Real.one_rpow]
      have hpap1i : paperAbsVal w ((3 : GaussianRat)⁻¹) = 1 := by rw [paperAbsVal_inv, hpap1, inv_one]
      apply le_antisymm (initialDiskRadius_le_one D w)
      unfold initialDiskRadius
      refine Finset.le_min' _ _ _ fun y hy => ?_
      rcases Finset.mem_insert.mp hy with rfl | hy'
      · exact le_rfl
      · rcases Finset.mem_image.mp hy' with ⟨d, hd, rfl⟩
        rcases Finset.mem_insert.mp hd with rfl | hd'
        · rw [hpap1]
        · rw [Finset.mem_singleton.mp hd', hpap1i]
    rw [finsum_eq_single _ v₃]
    · rw [hv₃_weight, hrad_v3, one_mul]; norm_num
    · intro w hw; rw [hrad_other w hw, inv_one, Real.log_one, mul_zero]
  -- 3. `∑ d ∈ D, absLogHeight₁ d⁻¹ = absLogHeight₁ 3⁻¹ + absLogHeight₁ 3 = log 3 + log 3 = 2 log 3`!
  have hht3 : NumberField.absLogHeight₁ (3 : GaussianRat) = Real.log 3 := by
    have hq : (3 : GaussianRat) = algebraMap ℚ GaussianRat (3 : ℚ) := by simp
    rw [absLogHeight₁_eq_logHeight₁_div_finrank, hq,
      logHeight₁_algebraMap (K := ℚ) (L := GaussianRat), gaussianRat_finrank]
    have hQ : Height.logHeight₁ (3 : ℚ) = Real.log 3 := by
      rw [Rat.logHeight₁_eq_log_max]; norm_num
    rw [hQ]; ring
  have hsum_ht : (∑ d ∈ D, NumberField.absLogHeight₁ d⁻¹) = 2 * Real.log 3 := by
    change (∑ d ∈ ({(3 : GaussianRat), (3 : GaussianRat)⁻¹} : Finset GaussianRat),
      NumberField.absLogHeight₁ d⁻¹) = 2 * Real.log 3
    rw [Finset.sum_pair h3_ne, inv_inv, hv₃_ht3i, hht3]; ring
  exact ⟨harch, hnonarch, hsum_ht⟩

end ArchimedeanAndAllPlaces

end IntegralMTBrauer
