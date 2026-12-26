-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import IntegralMTBrauer.Defs.C97Interfaces
public import IntegralMTBrauer.C97.C97_MixedTransportBounds
public import Mathlib.MeasureTheory.Integral.Lebesgue.Basic

@[expose] public section

namespace IntegralMTBrauer

/-! ## Simultaneous Window Exclusions, Aggregate Phase Cost, & Scale-Independent Centering (`v1` Section 4.3)

Formalizes the simultaneous window-exclusion phase selection and bounded aggregate cost reduction:
1. `exists_eligible_phase_cost_le`: on any weighted finite phase space `(Φ, wΦ)` with nonnegative
   phase cost `c : Φ → ℝ` and any eligible surviving-window subset `E : Finset Φ` of total weight
   `∑ φ ∈ E, wΦ φ ≥ η` (`0 < η`, e.g. `η = 1/4` after removing both window exclusions), there
   exists `φ ∈ E` with `0 < wΦ φ` and `c φ ≤ (1 / η) * ∑ φ', wΦ φ' * c φ'`.
2. `totalPhaseCost`, `avgPhaseCost`, `boundedPhaseCost := min 1 (4 * avgPhaseCost)`, and
   `windowSucc := { ω | boundedPhaseCost ω < τ }` on ANY general probability space `(Ω, μ)`:
   proves measurability, general-measure Markov directly on `μ`, and existence of a **surviving
   eligible phase `φ ∈ E`** at which NO test is discarded (`disc < 1`) and EVERY test error
   satisfies `|testEval - testTarget| ≤ R_f f * (τ / P_f f)` — removing the need to assume
   window laws on excluded phases.
3. `scale_independent_centering_identity` and `two_point_law_tail_gap_le`: exact algebraic
   cancellation combining two varying-order quotient lengths with a scale-independent centering
   coefficient `D` and reducing to explicit two-point laws on `[-L', L']`. -/

open scoped BigOperators
open MeasureTheory

/-- **Eligible Surviving-Window Phase Selection:**
If `E : Finset Φ` has total weight at least `η > 0` under nonnegative weights `wΦ : Φ → ℝ`, and
`c : Φ → ℝ` is nonnegative, then some `φ ∈ E` has strictly positive weight `0 < wΦ φ` and
cost `c φ ≤ (1 / η) * ∑ φ' : Φ, wΦ φ' * c φ'`. -/
theorem exists_eligible_phase_cost_le
    {Φ : Type*} [Fintype Φ]
    (wΦ c : Φ → ℝ) (hwΦ_nn : ∀ φ, 0 ≤ wΦ φ) (hc_nn : ∀ φ, 0 ≤ c φ)
    (E : Finset Φ) {η : ℝ} (hη_pos : 0 < η) (hE_mass : η ≤ ∑ φ ∈ E, wΦ φ) :
    ∃ φ ∈ E, 0 < wΦ φ ∧ c φ ≤ (1 / η) * ∑ φ' : Φ, wΦ φ' * c φ' := by
  set T : ℝ := ∑ φ' : Φ, wΦ φ' * c φ'
  by_contra hnone
  have hE_pos_exists : ∃ φ ∈ E, 0 < wΦ φ := by
    by_contra hno_pos
    have hzero : ∑ φ ∈ E, wΦ φ = 0 := by
      refine Finset.sum_eq_zero (fun φ hφ => ?_)
      have hle : wΦ φ ≤ 0 := not_lt.mp (fun hlt => hno_pos ⟨φ, hφ, hlt⟩)
      exact le_antisymm hle (hwΦ_nn φ)
    linarith
  have hstrict : ∑ φ ∈ E, wΦ φ * ((1 / η) * T) < ∑ φ ∈ E, wΦ φ * c φ := by
    refine Finset.sum_lt_sum ?_ ?_
    · intro φ hφ
      rcases eq_or_lt_of_le (hwΦ_nn φ) with h0 | hpos
      · rw [← h0]; simp
      · have hgt : (1 / η) * T < c φ := not_le.mp (fun hle => hnone ⟨φ, hφ, hpos, hle⟩)
        exact mul_le_mul_of_nonneg_left hgt.le hpos.le
    · obtain ⟨φ₀, hφ₀E, hφ₀pos⟩ := hE_pos_exists
      have hgt : (1 / η) * T < c φ₀ := not_le.mp (fun hle => hnone ⟨φ₀, hφ₀E, hφ₀pos, hle⟩)
      exact ⟨φ₀, hφ₀E, mul_lt_mul_of_pos_left hgt hφ₀pos⟩
  have hlhs : ∑ φ ∈ E, wΦ φ * ((1 / η) * T) = (∑ φ ∈ E, wΦ φ) * ((1 / η) * T) := by
    rw [← Finset.sum_mul]
  have hT_nn : 0 ≤ T := Finset.sum_nonneg (fun φ _ => mul_nonneg (hwΦ_nn φ) (hc_nn φ))
  have hge_T : T ≤ (∑ φ ∈ E, wΦ φ) * ((1 / η) * T) := by
    have h1 : 1 ≤ (∑ φ ∈ E, wΦ φ) * (1 / η) := by
      have hmul : η * (1 / η) = 1 := by field_simp
      calc
        (1 : ℝ) = η * (1 / η) := hmul.symm
        _ ≤ (∑ φ ∈ E, wΦ φ) * (1 / η) :=
          mul_le_mul_of_nonneg_right hE_mass (div_nonneg zero_le_one hη_pos.le)
    calc
      T = 1 * T := (one_mul T).symm
      _ ≤ ((∑ φ ∈ E, wΦ φ) * (1 / η)) * T := mul_le_mul_of_nonneg_right h1 hT_nn
      _ = (∑ φ ∈ E, wΦ φ) * ((1 / η) * T) := by ring
  have hle_T : ∑ φ ∈ E, wΦ φ * c φ ≤ T :=
    Finset.sum_le_univ_sum_of_nonneg (fun φ => mul_nonneg (hwΦ_nn φ) (hc_nn φ))
  linarith

theorem totalPhaseCost_nonneg {Ω Φ FIdx : Type*} [Fintype FIdx]
    (disc testEval : Ω → Φ → Fin 2 → FIdx → ℝ)
    (testTarget : Φ → FIdx → ℝ)
    (P_f R_f : FIdx → ℝ)
    (hdisc_nn : ∀ ω φ ι f, 0 ≤ disc ω φ ι f)
    (hP_nn : ∀ f, 0 ≤ P_f f) (hR_pos : ∀ f, 0 < R_f f) (ω : Ω) (φ : Φ) :
    0 ≤ totalPhaseCost disc testEval testTarget P_f R_f ω φ :=
  Finset.sum_nonneg (fun ι _ => Finset.sum_nonneg (fun f _ =>
    add_nonneg (hdisc_nn ω φ ι f)
      (div_nonneg (mul_nonneg (hP_nn f) (abs_nonneg _)) (hR_pos f).le)))

theorem measurable_avgPhaseCost
    {Ω Φ FIdx : Type*} [MeasurableSpace Ω] [Fintype Φ] [Fintype FIdx]
    (wΦ : Ω → Φ → ℝ)
    (disc testEval : Ω → Φ → Fin 2 → FIdx → ℝ)
    (testTarget : Φ → FIdx → ℝ)
    (P_f R_f : FIdx → ℝ)
    (hwΦ_meas : ∀ φ, Measurable (fun ω => wΦ ω φ))
    (hdisc_meas : ∀ φ ι f, Measurable (fun ω => disc ω φ ι f))
    (heval_meas : ∀ φ ι f, Measurable (fun ω => testEval ω φ ι f)) :
    Measurable (avgPhaseCost wΦ disc testEval testTarget P_f R_f) := by
  unfold avgPhaseCost totalPhaseCost
  refine Finset.measurable_sum Finset.univ (fun φ _ => ?_)
  refine (hwΦ_meas φ).mul (Finset.measurable_sum Finset.univ (fun ι _ =>
    Finset.measurable_sum Finset.univ (fun f _ => ?_)))
  refine (hdisc_meas φ ι f).add ?_
  have habs : Measurable (fun ω => |testEval ω φ ι f - testTarget φ f|) :=
    continuous_abs.measurable.comp ((heval_meas φ ι f).sub measurable_const)
  exact (measurable_const.mul habs).div measurable_const

theorem measurable_boundedPhaseCost
    {Ω Φ FIdx : Type*} [MeasurableSpace Ω] [Fintype Φ] [Fintype FIdx]
    (wΦ : Ω → Φ → ℝ)
    (disc testEval : Ω → Φ → Fin 2 → FIdx → ℝ)
    (testTarget : Φ → FIdx → ℝ)
    (P_f R_f : FIdx → ℝ)
    (hwΦ_meas : ∀ φ, Measurable (fun ω => wΦ ω φ))
    (hdisc_meas : ∀ φ ι f, Measurable (fun ω => disc ω φ ι f))
    (heval_meas : ∀ φ ι f, Measurable (fun ω => testEval ω φ ι f)) :
    Measurable (boundedPhaseCost wΦ disc testEval testTarget P_f R_f) :=
  measurable_const.min (measurable_const.mul
    (measurable_avgPhaseCost wΦ disc testEval testTarget P_f R_f hwΦ_meas hdisc_meas heval_meas))

theorem measurableSet_windowSucc
    {Ω Φ FIdx : Type*} [MeasurableSpace Ω] [Fintype Φ] [Fintype FIdx]
    (wΦ : Ω → Φ → ℝ)
    (disc testEval : Ω → Φ → Fin 2 → FIdx → ℝ)
    (testTarget : Φ → FIdx → ℝ)
    (P_f R_f : FIdx → ℝ) (τ : ℝ)
    (hwΦ_meas : ∀ φ, Measurable (fun ω => wΦ ω φ))
    (hdisc_meas : ∀ φ ι f, Measurable (fun ω => disc ω φ ι f))
    (heval_meas : ∀ φ ι f, Measurable (fun ω => testEval ω φ ι f)) :
    MeasurableSet (windowSucc wΦ disc testEval testTarget P_f R_f τ) :=
  measurableSet_lt
    (measurable_boundedPhaseCost wΦ disc testEval testTarget P_f R_f hwΦ_meas hdisc_meas heval_meas)
    measurable_const

/-- **General-Measure Markov Bound for `windowSucc` directly on `μ`:**
On ANY general probability space `(Ω, μ)`, bounds `μ (windowSucc)ᶜ` directly by
`(8 * |FIdx| * P_max / τ) * bound` (and hence `≤ (8 * |FIdx| * P_max / τ^2) * bound` for `τ ≤ 1`). -/
theorem windowSucc_compl_measure_le
    {Ω Φ FIdx : Type*} [MeasurableSpace Ω] [Fintype Φ] [Fintype FIdx]
    (μ : Measure Ω)
    (wΦ : Ω → Φ → ℝ) (hwΦ_nn : ∀ ω φ, 0 ≤ wΦ ω φ)
    (disc testEval : Ω → Φ → Fin 2 → FIdx → ℝ)
    (testTarget : Φ → FIdx → ℝ)
    (P_f R_f : FIdx → ℝ)
    (hdisc_nn : ∀ ω φ ι f, 0 ≤ disc ω φ ι f)
    (hR_pos : ∀ f, 0 < R_f f)
    (hwΦ_meas : ∀ φ, Measurable (fun ω => wΦ ω φ))
    (hdisc_meas : ∀ φ ι f, Measurable (fun ω => disc ω φ ι f))
    (heval_meas : ∀ φ ι f, Measurable (fun ω => testEval ω φ ι f))
    {τ P_max bound : ℝ} (hτ_pos : 0 < τ) (hP_max_ge : 1 ≤ P_max)
    (hP_le : ∀ f, P_f f ≤ P_max)
    (hsingle : ∀ (ι : Fin 2) (f : FIdx),
      (∫⁻ ω, ENNReal.ofReal (∑ φ : Φ, wΦ ω φ *
        (disc ω φ ι f + |testEval ω φ ι f - testTarget φ f| / R_f f)) ∂μ) ≤
        ENNReal.ofReal bound) :
    μ (windowSucc wΦ disc testEval testTarget P_f R_f τ)ᶜ ≤
      ENNReal.ofReal ((8 * (Fintype.card FIdx : ℝ) * P_max / τ) * bound) := by
  have hP_max_pos : 0 < P_max := lt_of_lt_of_le zero_lt_one hP_max_ge
  have hmeas_compl : MeasurableSet (windowSucc wΦ disc testEval testTarget P_f R_f τ)ᶜ :=
    (measurableSet_windowSucc wΦ disc testEval testTarget P_f R_f τ
      hwΦ_meas hdisc_meas heval_meas).compl
  have hτ_ne_zero : ENNReal.ofReal τ ≠ 0 := (ENNReal.ofReal_pos.mpr hτ_pos).ne'
  have hτ_ne_top : ENNReal.ofReal τ ≠ ⊤ := ENNReal.ofReal_ne_top
  have hmarkov :
      ENNReal.ofReal τ * μ (windowSucc wΦ disc testEval testTarget P_f R_f τ)ᶜ ≤
        ∫⁻ ω, ENNReal.ofReal (4 * avgPhaseCost wΦ disc testEval testTarget P_f R_f ω) ∂μ := by
    calc
      ENNReal.ofReal τ * μ (windowSucc wΦ disc testEval testTarget P_f R_f τ)ᶜ
          = ∫⁻ _ in (windowSucc wΦ disc testEval testTarget P_f R_f τ)ᶜ, ENNReal.ofReal τ ∂μ := by
            rw [setLIntegral_const]
      _ ≤ ∫⁻ ω in (windowSucc wΦ disc testEval testTarget P_f R_f τ)ᶜ,
            ENNReal.ofReal (4 * avgPhaseCost wΦ disc testEval testTarget P_f R_f ω) ∂μ := by
            refine setLIntegral_mono' hmeas_compl (fun ω hω => ?_)
            have hle1 : τ ≤ boundedPhaseCost wΦ disc testEval testTarget P_f R_f ω := by
              simp only [Set.mem_compl_iff, windowSucc, Set.mem_ofPred_eq, not_lt] at hω
              exact hω
            exact ENNReal.ofReal_le_ofReal (le_trans hle1 (min_le_right _ _))
      _ ≤ ∫⁻ ω, ENNReal.ofReal (4 * avgPhaseCost wΦ disc testEval testTarget P_f R_f ω) ∂μ :=
            setLIntegral_le_lintegral _ _
  have hterm_meas : ∀ (ι : Fin 2) (f : FIdx),
      Measurable (fun ω => ENNReal.ofReal (∑ φ : Φ, wΦ ω φ *
        (disc ω φ ι f + |testEval ω φ ι f - testTarget φ f| / R_f f))) := by
    intro ι f
    refine ENNReal.measurable_ofReal.comp (Finset.measurable_sum Finset.univ (fun φ _ => ?_))
    have habs : Measurable (fun ω => |testEval ω φ ι f - testTarget φ f|) :=
      continuous_abs.measurable.comp ((heval_meas φ ι f).sub measurable_const)
    exact (hwΦ_meas φ).mul ((hdisc_meas φ ι f).add (habs.div measurable_const))
  have hpt : ∀ ω,
      ENNReal.ofReal (4 * avgPhaseCost wΦ disc testEval testTarget P_f R_f ω) ≤
        ENNReal.ofReal (4 * P_max) *
          ∑ ι : Fin 2, ∑ f : FIdx,
            ENNReal.ofReal (∑ φ : Φ, wΦ ω φ *
              (disc ω φ ι f + |testEval ω φ ι f - testTarget φ f| / R_f f)) := by
    intro ω
    have havg_le :
        avgPhaseCost wΦ disc testEval testTarget P_f R_f ω ≤
          P_max * ∑ ι : Fin 2, ∑ f : FIdx,
            ∑ φ : Φ, wΦ ω φ * (disc ω φ ι f + |testEval ω φ ι f - testTarget φ f| / R_f f) := by
      unfold avgPhaseCost totalPhaseCost
      have hcomm :
          (∑ φ : Φ, wΦ ω φ * ∑ ι : Fin 2, ∑ f : FIdx,
              (disc ω φ ι f + P_f f * |testEval ω φ ι f - testTarget φ f| / R_f f)) =
            ∑ ι : Fin 2, ∑ f : FIdx, ∑ φ : Φ,
              wΦ ω φ * (disc ω φ ι f + P_f f * |testEval ω φ ι f - testTarget φ f| / R_f f) := by
        simp_rw [Finset.mul_sum]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl (fun ι _ => ?_)
        rw [Finset.sum_comm]
      rw [hcomm, Finset.mul_sum]
      refine Finset.sum_le_sum (fun ι _ => ?_)
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum (fun f _ => ?_)
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum (fun φ _ => ?_)
      have h1 : disc ω φ ι f ≤ P_max * disc ω φ ι f := by
        calc
          disc ω φ ι f = 1 * disc ω φ ι f := (one_mul _).symm
          _ ≤ P_max * disc ω φ ι f := mul_le_mul_of_nonneg_right hP_max_ge (hdisc_nn ω φ ι f)
      have h2 : P_f f * |testEval ω φ ι f - testTarget φ f| / R_f f ≤
          P_max * (|testEval ω φ ι f - testTarget φ f| / R_f f) := by
        rw [mul_div_assoc]
        exact mul_le_mul_of_nonneg_right (hP_le f) (div_nonneg (abs_nonneg _) (hR_pos f).le)
      have hsum : disc ω φ ι f + P_f f * |testEval ω φ ι f - testTarget φ f| / R_f f ≤
          P_max * (disc ω φ ι f + |testEval ω φ ι f - testTarget φ f| / R_f f) := by
        linarith
      calc
        wΦ ω φ * (disc ω φ ι f + P_f f * |testEval ω φ ι f - testTarget φ f| / R_f f)
            ≤ wΦ ω φ * (P_max * (disc ω φ ι f + |testEval ω φ ι f - testTarget φ f| / R_f f)) :=
              mul_le_mul_of_nonneg_left hsum (hwΦ_nn ω φ)
        _ = P_max * (wΦ ω φ * (disc ω φ ι f + |testEval ω φ ι f - testTarget φ f| / R_f f)) := by
              ring
    have hnn : ∀ (ι : Fin 2) (f : FIdx),
        0 ≤ ∑ φ : Φ, wΦ ω φ * (disc ω φ ι f + |testEval ω φ ι f - testTarget φ f| / R_f f) :=
      fun ι f => Finset.sum_nonneg (fun φ _ =>
        mul_nonneg (hwΦ_nn ω φ) (add_nonneg (hdisc_nn ω φ ι f)
          (div_nonneg (abs_nonneg _) (hR_pos f).le)))
    calc
      ENNReal.ofReal (4 * avgPhaseCost wΦ disc testEval testTarget P_f R_f ω)
          ≤ ENNReal.ofReal ((4 * P_max) * ∑ ι : Fin 2, ∑ f : FIdx,
              ∑ φ : Φ, wΦ ω φ * (disc ω φ ι f + |testEval ω φ ι f - testTarget φ f| / R_f f)) := by
            apply ENNReal.ofReal_le_ofReal
            linarith
      _ = ENNReal.ofReal (4 * P_max) *
            ENNReal.ofReal (∑ ι : Fin 2, ∑ f : FIdx,
              ∑ φ : Φ, wΦ ω φ * (disc ω φ ι f + |testEval ω φ ι f - testTarget φ f| / R_f f)) :=
            ENNReal.ofReal_mul (by positivity)
      _ = ENNReal.ofReal (4 * P_max) *
            ∑ ι : Fin 2, ∑ f : FIdx,
              ENNReal.ofReal (∑ φ : Φ, wΦ ω φ *
                (disc ω φ ι f + |testEval ω φ ι f - testTarget φ f| / R_f f)) := by
            congr 1
            rw [ENNReal.ofReal_sum_of_nonneg (fun ι _ => Finset.sum_nonneg (fun f _ => hnn ι f))]
            refine Finset.sum_congr rfl (fun ι _ => ?_)
            rw [ENNReal.ofReal_sum_of_nonneg (fun f _ => hnn ι f)]
  have hlint_le :
      (∫⁻ ω, ENNReal.ofReal (4 * avgPhaseCost wΦ disc testEval testTarget P_f R_f ω) ∂μ) ≤
        ENNReal.ofReal ((4 * P_max) * (2 * (Fintype.card FIdx : ℝ) * bound)) := by
    calc
      (∫⁻ ω, ENNReal.ofReal (4 * avgPhaseCost wΦ disc testEval testTarget P_f R_f ω) ∂μ)
          ≤ ∫⁻ ω, ENNReal.ofReal (4 * P_max) *
              (∑ ι : Fin 2, ∑ f : FIdx,
                ENNReal.ofReal (∑ φ : Φ, wΦ ω φ *
                  (disc ω φ ι f + |testEval ω φ ι f - testTarget φ f| / R_f f))) ∂μ :=
            lintegral_mono hpt
      _ = ENNReal.ofReal (4 * P_max) *
            ∫⁻ ω, (∑ ι : Fin 2, ∑ f : FIdx,
              ENNReal.ofReal (∑ φ : Φ, wΦ ω φ *
                (disc ω φ ι f + |testEval ω φ ι f - testTarget φ f| / R_f f))) ∂μ :=
            lintegral_const_mul _ (Finset.measurable_sum Finset.univ (fun ι _ =>
              Finset.measurable_sum Finset.univ (fun f _ => hterm_meas ι f)))
      _ = ENNReal.ofReal (4 * P_max) *
            ∑ ι : Fin 2, ∑ f : FIdx,
              ∫⁻ ω, ENNReal.ofReal (∑ φ : Φ, wΦ ω φ *
                (disc ω φ ι f + |testEval ω φ ι f - testTarget φ f| / R_f f)) ∂μ := by
            congr 1
            rw [lintegral_finsetSum Finset.univ (fun ι _ =>
              Finset.measurable_sum Finset.univ (fun f _ => hterm_meas ι f))]
            refine Finset.sum_congr rfl (fun ι _ => ?_)
            exact lintegral_finsetSum Finset.univ (fun f _ => hterm_meas ι f)
      _ ≤ ENNReal.ofReal (4 * P_max) *
            ∑ _ι : Fin 2, ∑ _f : FIdx, ENNReal.ofReal bound := by
            gcongr with ι _ f _
            exact hsingle ι f
      _ = ENNReal.ofReal ((4 * P_max) * (2 * (Fintype.card FIdx : ℝ) * bound)) := by
            simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
            rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_mul (by positivity),
              ENNReal.ofReal_mul (by positivity)]
            simp [mul_assoc, ENNReal.ofReal_natCast]
  have hcomb := le_trans hmarkov hlint_le
  have hdiv : μ (windowSucc wΦ disc testEval testTarget P_f R_f τ)ᶜ ≤
      ENNReal.ofReal ((4 * P_max) * (2 * (Fintype.card FIdx : ℝ) * bound)) / ENNReal.ofReal τ :=
    (ENNReal.le_div_iff_mul_le (Or.inl hτ_ne_zero) (Or.inl hτ_ne_top)).mpr
      (by rwa [mul_comm])
  have hrew :
      ENNReal.ofReal ((4 * P_max) * (2 * (Fintype.card FIdx : ℝ) * bound)) / ENNReal.ofReal τ =
        ENNReal.ofReal ((8 * (Fintype.card FIdx : ℝ) * P_max / τ) * bound) := by
    rw [← ENNReal.ofReal_div_of_pos hτ_pos]
    congr 1
    field_simp
    ring
  rwa [hrew] at hdiv

/-- **Surviving Eligible Good Phase from `windowSucc` (`v1` Section 4.3, lines 1788--1823):**
Whenever `ω ∈ windowSucc ... τ` (`0 < τ ≤ 1`) and `E : Finset Φ` is ANY eligible subset of phases
surviving both window exclusions with total weight `∑ φ ∈ E, wΦ ω φ ≥ 1 / 4`, there EXISTS a
surviving phase **`φ ∈ E`** with `0 < wΦ ω φ` such that:
- NO test is discarded (`disc ω φ ι f < 1`), AND
- EVERY test satisfies `|testEval ω φ ι f - testTarget φ f| ≤ R_f f * (τ / P_f f)`! -/
theorem surviving_good_phase_of_mem_windowSucc
    {Ω Φ FIdx : Type*} [Fintype Φ] [Fintype FIdx]
    (wΦ : Ω → Φ → ℝ) (hwΦ_nn : ∀ ω φ, 0 ≤ wΦ ω φ)
    (disc testEval : Ω → Φ → Fin 2 → FIdx → ℝ)
    (testTarget : Φ → FIdx → ℝ)
    (P_f R_f : FIdx → ℝ)
    (hdisc_nn : ∀ ω φ ι f, 0 ≤ disc ω φ ι f)
    (hP_pos : ∀ f, 0 < P_f f) (hR_pos : ∀ f, 0 < R_f f)
    {τ : ℝ} (hτ_le : τ ≤ 1)
    {ω : Ω} (hω : ω ∈ windowSucc wΦ disc testEval testTarget P_f R_f τ)
    (E : Finset Φ) (hE_mass : (1 : ℝ) / 4 ≤ ∑ φ ∈ E, wΦ ω φ) :
    ∃ φ ∈ E, 0 < wΦ ω φ ∧
      ∀ (ι : Fin 2) (f : FIdx),
        disc ω φ ι f < 1 ∧
        |testEval ω φ ι f - testTarget φ f| ≤ R_f f * (τ / P_f f) := by
  have hlt_tau : 4 * avgPhaseCost wΦ disc testEval testTarget P_f R_f ω < τ := by
    have hmin_lt : min 1 (4 * avgPhaseCost wΦ disc testEval testTarget P_f R_f ω) < τ := hω
    rcases lt_or_ge (4 * avgPhaseCost wΦ disc testEval testTarget P_f R_f ω) 1 with h4 | h4
    · rwa [min_eq_right h4.le] at hmin_lt
    · rw [min_eq_left h4] at hmin_lt
      linarith
  obtain ⟨φ, hφE, hφpos, hφcost⟩ :=
    exists_eligible_phase_cost_le (wΦ ω)
      (totalPhaseCost disc testEval testTarget P_f R_f ω)
      (hwΦ_nn ω)
      (fun φ' => totalPhaseCost_nonneg disc testEval testTarget P_f R_f hdisc_nn
        (fun f => (hP_pos f).le) hR_pos ω φ')
      E (by norm_num : (0 : ℝ) < 1 / 4) hE_mass
  have hcost_lt : totalPhaseCost disc testEval testTarget P_f R_f ω φ < τ := by
    have h14 : (1 : ℝ) / (1 / 4) = 4 := by norm_num
    rw [h14] at hφcost
    exact lt_of_le_of_lt hφcost hlt_tau
  refine ⟨φ, hφE, hφpos, fun ι f => ?_⟩
  have hterm_le :
      disc ω φ ι f + P_f f * |testEval ω φ ι f - testTarget φ f| / R_f f ≤
        totalPhaseCost disc testEval testTarget P_f R_f ω φ := by
    unfold totalPhaseCost
    have hinner :
        disc ω φ ι f + P_f f * |testEval ω φ ι f - testTarget φ f| / R_f f ≤
          ∑ f' : FIdx, (disc ω φ ι f' + P_f f' * |testEval ω φ ι f' - testTarget φ f'| / R_f f') :=
      Finset.single_le_sum
        (f := fun f' => disc ω φ ι f' + P_f f' * |testEval ω φ ι f' - testTarget φ f'| / R_f f')
        (fun f' _ => add_nonneg (hdisc_nn ω φ ι f')
          (div_nonneg (mul_nonneg (hP_pos f').le (abs_nonneg _)) (hR_pos f').le))
        (Finset.mem_univ f)
    have houter :
        (∑ f' : FIdx, (disc ω φ ι f' + P_f f' * |testEval ω φ ι f' - testTarget φ f'| / R_f f')) ≤
          ∑ ι' : Fin 2, ∑ f' : FIdx,
            (disc ω φ ι' f' + P_f f' * |testEval ω φ ι' f' - testTarget φ f'| / R_f f') :=
      Finset.single_le_sum
        (f := fun ι' => ∑ f' : FIdx,
          (disc ω φ ι' f' + P_f f' * |testEval ω φ ι' f' - testTarget φ f'| / R_f f'))
        (fun ι' _ => Finset.sum_nonneg (fun f' _ => add_nonneg (hdisc_nn ω φ ι' f')
          (div_nonneg (mul_nonneg (hP_pos f').le (abs_nonneg _)) (hR_pos f').le)))
        (Finset.mem_univ ι)
    exact le_trans hinner houter
  have hterm_lt : disc ω φ ι f + P_f f * |testEval ω φ ι f - testTarget φ f| / R_f f < τ :=
    lt_of_le_of_lt hterm_le hcost_lt
  have herr_nn : 0 ≤ P_f f * |testEval ω φ ι f - testTarget φ f| / R_f f :=
    div_nonneg (mul_nonneg (hP_pos f).le (abs_nonneg _)) (hR_pos f).le
  constructor
  · linarith
  · have hscaled : P_f f * |testEval ω φ ι f - testTarget φ f| / R_f f ≤ τ := by
      linarith [hdisc_nn ω φ ι f]
    have h1 : P_f f * |testEval ω φ ι f - testTarget φ f| ≤ τ * R_f f :=
      (div_le_iff₀ (hR_pos f)).mp hscaled
    have h2 : |testEval ω φ ι f - testTarget φ f| ≤ (τ * R_f f) / P_f f :=
      (le_div_iff₀' (hP_pos f)).mpr h1
    have hrew : (τ * R_f f) / P_f f = R_f f * (τ / P_f f) := by ring
    rwa [hrew] at h2

/-- **Chebyshev/Markov Per-Packet Window Exclusion (`v1` Section 4.3, lines 1799–1808):**
If `wΦ : Φ → ℝ` is nonnegative and `winErr : Φ → ℝ` is nonnegative with mean-squared bound
`∑ φ, wΦ φ * (winErr φ)^2 ≤ (3 / 2) * ξ^2` (`0 < ξ`), then the set of phases failing the
threshold `2 * ξ` has total weight at most `3 / 8`! -/
theorem window_exclusion_mass_le_three_eighths
    {Φ : Type*} [Fintype Φ]
    (wΦ winErr : Φ → ℝ) (hwΦ_nn : ∀ φ, 0 ≤ wΦ φ) (_herr_nn : ∀ φ, 0 ≤ winErr φ)
    {ξ : ℝ} (hξ_pos : 0 < ξ)
    (hrms : ∑ φ : Φ, wΦ φ * (winErr φ) ^ 2 ≤ (3 : ℝ) / 2 * ξ ^ 2) :
    letI : DecidablePred (fun φ : Φ => 2 * ξ < winErr φ) := Classical.decPred _
    ∑ φ ∈ Finset.univ.filter (fun φ => 2 * ξ < winErr φ), wΦ φ ≤ (3 : ℝ) / 8 := by
  classical
  set Bad : Finset Φ := Finset.univ.filter (fun φ => 2 * ξ < winErr φ)
  have h4ξ2_pos : 0 < 4 * ξ ^ 2 := by positivity
  have hmul : 4 * ξ ^ 2 * (∑ φ ∈ Bad, wΦ φ) ≤ (3 : ℝ) / 2 * ξ ^ 2 := by
    calc
      4 * ξ ^ 2 * (∑ φ ∈ Bad, wΦ φ)
          = ∑ φ ∈ Bad, wΦ φ * (2 * ξ) ^ 2 := by
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl (fun φ _ => by ring)
      _ ≤ ∑ φ ∈ Bad, wΦ φ * (winErr φ) ^ 2 := by
            refine Finset.sum_le_sum (fun φ hφ => ?_)
            have hlt : 2 * ξ < winErr φ := (Finset.mem_filter.mp hφ).2
            have hsq : (2 * ξ) ^ 2 ≤ (winErr φ) ^ 2 :=
              pow_le_pow_left₀ (by positivity) hlt.le 2
            exact mul_le_mul_of_nonneg_left hsq (hwΦ_nn φ)
      _ ≤ ∑ φ : Φ, wΦ φ * (winErr φ) ^ 2 :=
            Finset.sum_le_univ_sum_of_nonneg (fun φ => mul_nonneg (hwΦ_nn φ) (sq_nonneg _))
      _ ≤ (3 : ℝ) / 2 * ξ ^ 2 := hrms
  have hdiv : ∑ φ ∈ Bad, wΦ φ ≤ ((3 : ℝ) / 2 * ξ ^ 2) / (4 * ξ ^ 2) :=
    (le_div_iff₀' h4ξ2_pos).mpr hmul
  have hrew : ((3 : ℝ) / 2 * ξ ^ 2) / (4 * ξ ^ 2) = (3 : ℝ) / 8 := by
    have hξ2_ne : ξ ^ 2 ≠ 0 := (sq_pos_of_pos hξ_pos).ne'
    field_simp [hξ2_ne]
    ring
  rwa [hrew] at hdiv

/-- **Simultaneous Two-Window Surviving Phase Mass (`≥ 1 / 4`):**
Given a probability weighting `∑ φ, wΦ φ = 1` and two excluded phase sets `Bad₁, Bad₂ : Finset Φ`
each of total weight `≤ 3 / 8`, the surviving set `(Bad₁ ∪ Bad₂)ᶜ` has total weight `≥ 1 / 4`! -/
theorem surviving_set_mass_ge_quarter_of_two_exclusions
    {Φ : Type*} [Fintype Φ] [DecidableEq Φ]
    (wΦ : Φ → ℝ) (hwΦ_nn : ∀ φ, 0 ≤ wΦ φ) (hwΦ_sum : ∑ φ : Φ, wΦ φ = 1)
    (Bad₁ Bad₂ : Finset Φ)
    (hBad₁ : ∑ φ ∈ Bad₁, wΦ φ ≤ (3 : ℝ) / 8)
    (hBad₂ : ∑ φ ∈ Bad₂, wΦ φ ≤ (3 : ℝ) / 8) :
    (1 : ℝ) / 4 ≤ ∑ φ ∈ (Bad₁ ∪ Bad₂)ᶜ, wΦ φ := by
  have hunion : ∑ φ ∈ Bad₁ ∪ Bad₂, wΦ φ ≤ ∑ φ ∈ Bad₁, wΦ φ + ∑ φ ∈ Bad₂, wΦ φ := by
    have hadd := Finset.sum_union_inter (s₁ := Bad₁) (s₂ := Bad₂) (f := wΦ)
    have hinter_nn : 0 ≤ ∑ φ ∈ Bad₁ ∩ Bad₂, wΦ φ := Finset.sum_nonneg (fun φ _ => hwΦ_nn φ)
    linarith
  have hcompl : ∑ φ ∈ (Bad₁ ∪ Bad₂)ᶜ, wΦ φ + ∑ φ ∈ Bad₁ ∪ Bad₂, wΦ φ = ∑ φ : Φ, wΦ φ := by
    rw [add_comm, Finset.sum_add_sum_compl]
  linarith

/-- **Surviving Common Good Phase from Two Per-Packet Window RMS Bounds + `windowSucc`:**
Discharges BOTH window exclusions (`v1` Section 4.3, lines 1799–1808) directly in Lean!
From `∑ φ, wΦ ω φ = 1`, `ω ∈ windowSucc ... τ`, and two per-packet mean-squared window bounds
`∑ φ, wΦ ω φ * (winErrᵢ φ)^2 ≤ (3 / 2) * ξ^2` (`i = 1, 2`), proves there EXISTS a common phase
`φ : Φ` with:
- strictly positive weight `0 < wΦ ω φ`,
- BOTH window bounds `winErr₁ φ ≤ 2 * ξ` AND `winErr₂ φ ≤ 2 * ξ`,
- AND no discard (`disc ω φ ι f < 1`) plus `|testEval ω φ ι f - testTarget φ f| ≤ R_f f * (τ / P_f f)`! -/
theorem surviving_good_phase_of_two_window_rms
    {Ω Φ FIdx : Type*} [Fintype Φ] [Fintype FIdx]
    (wΦ : Ω → Φ → ℝ) (hwΦ_nn : ∀ ω φ, 0 ≤ wΦ ω φ) (hwΦ_sum : ∀ ω, ∑ φ : Φ, wΦ ω φ = 1)
    (disc testEval : Ω → Φ → Fin 2 → FIdx → ℝ)
    (testTarget : Φ → FIdx → ℝ)
    (P_f R_f : FIdx → ℝ)
    (hdisc_nn : ∀ ω φ ι f, 0 ≤ disc ω φ ι f)
    (hP_pos : ∀ f, 0 < P_f f) (hR_pos : ∀ f, 0 < R_f f)
    {τ ξ : ℝ} (hτ_le : τ ≤ 1) (hξ_pos : 0 < ξ)
    {ω : Ω} (hω : ω ∈ windowSucc wΦ disc testEval testTarget P_f R_f τ)
    (winErr₁ winErr₂ : Φ → ℝ)
    (herr₁_nn : ∀ φ, 0 ≤ winErr₁ φ) (herr₂_nn : ∀ φ, 0 ≤ winErr₂ φ)
    (hrms₁ : ∑ φ : Φ, wΦ ω φ * (winErr₁ φ) ^ 2 ≤ (3 : ℝ) / 2 * ξ ^ 2)
    (hrms₂ : ∑ φ : Φ, wΦ ω φ * (winErr₂ φ) ^ 2 ≤ (3 : ℝ) / 2 * ξ ^ 2) :
    ∃ φ : Φ, 0 < wΦ ω φ ∧
      winErr₁ φ ≤ 2 * ξ ∧ winErr₂ φ ≤ 2 * ξ ∧
      ∀ (ι : Fin 2) (f : FIdx),
        disc ω φ ι f < 1 ∧
        |testEval ω φ ι f - testTarget φ f| ≤ R_f f * (τ / P_f f) := by
  classical
  let Bad₁ : Finset Φ := Finset.univ.filter (fun φ => 2 * ξ < winErr₁ φ)
  let Bad₂ : Finset Φ := Finset.univ.filter (fun φ => 2 * ξ < winErr₂ φ)
  have hB₁ : ∑ φ ∈ Bad₁, wΦ ω φ ≤ (3 : ℝ) / 8 :=
    window_exclusion_mass_le_three_eighths (wΦ ω) winErr₁ (hwΦ_nn ω) herr₁_nn hξ_pos hrms₁
  have hB₂ : ∑ φ ∈ Bad₂, wΦ ω φ ≤ (3 : ℝ) / 8 :=
    window_exclusion_mass_le_three_eighths (wΦ ω) winErr₂ (hwΦ_nn ω) herr₂_nn hξ_pos hrms₂
  have hE_mass : (1 : ℝ) / 4 ≤ ∑ φ ∈ (Bad₁ ∪ Bad₂)ᶜ, wΦ ω φ :=
    surviving_set_mass_ge_quarter_of_two_exclusions (wΦ ω) (hwΦ_nn ω) (hwΦ_sum ω) Bad₁ Bad₂ hB₁ hB₂
  obtain ⟨φ, hφE, hφ_pos, hφ_good⟩ :=
    surviving_good_phase_of_mem_windowSucc wΦ hwΦ_nn disc testEval testTarget P_f R_f
      hdisc_nn hP_pos hR_pos hτ_le hω (Bad₁ ∪ Bad₂)ᶜ hE_mass
  have hnot_union : φ ∉ Bad₁ ∪ Bad₂ := (Finset.mem_compl.mp hφE)
  have hnot₁ : φ ∉ Bad₁ := fun h => hnot_union (Finset.mem_union_left _ h)
  have hnot₂ : φ ∉ Bad₂ := fun h => hnot_union (Finset.mem_union_right _ h)
  have hle₁ : winErr₁ φ ≤ 2 * ξ := not_lt.mp (fun hlt => hnot₁ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlt⟩))
  have hle₂ : winErr₂ φ ≤ 2 * ξ := not_lt.mp (fun hlt => hnot₂ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlt⟩))
  exact ⟨φ, hφ_pos, hle₁, hle₂, hφ_good⟩

/-- **Scale-Independent Centering Identity (combining two varying-order quotient lengths):**
Given `h > 0`, `u ≥ 1`, `U ≥ u` with `U / u ≤ K`, bounded quotient lengths `|a_i|, |b_i| ≤ M`,
common scale-dependent orders `L_a, L_b ∈ [0, J]`, and centered squares
`d_iz² = U² L_z - 2 U z_i + e_iz` with `0 ≤ e_iz ≤ A²`, setting `α = u / (h U)`,
`D ≥ 1 + (2 K J + 4 M) / h`, and `R = u² D - α U² (L_a + L_b) + 2 u (b_1 + b_2) / h` yields
`0 ≤ R`, exact centered squares `D_i² = u² D - 2 u ((a_i - b_i)/h) + α (e_ia + e_jb)`,
and `D_i ≤ C₃ + u √D` for `C₃ ≥ max (2 M / h) (A * √(2 / h))`. -/
theorem scale_independent_centering_identity
    {h u U K M J A L_a L_b a₁ a₂ b₁ b₂ d₁a d₂a d₁b d₂b e₁a e₂a e₁b e₂b D C₃ : ℝ}
    (hh : 0 < h) (hu : 1 ≤ u) (hU : u ≤ U) (hUK : U / u ≤ K)
    (hM : 0 ≤ M) (hJ : 0 ≤ J) (hA : 0 ≤ A)
    (hLa : 0 ≤ L_a ∧ L_a ≤ J) (hLb : 0 ≤ L_b ∧ L_b ≤ J)
    (ha₁ : |a₁| ≤ M) (ha₂ : |a₂| ≤ M) (hb₁ : |b₁| ≤ M) (hb₂ : |b₂| ≤ M)
    (he₁a : 0 ≤ e₁a ∧ e₁a ≤ A ^ 2) (he₂a : 0 ≤ e₂a ∧ e₂a ≤ A ^ 2)
    (he₁b : 0 ≤ e₁b ∧ e₁b ≤ A ^ 2) (he₂b : 0 ≤ e₂b ∧ e₂b ≤ A ^ 2)
    (hd₁a : d₁a ^ 2 = U ^ 2 * L_a - 2 * U * a₁ + e₁a)
    (hd₂a : d₂a ^ 2 = U ^ 2 * L_a - 2 * U * a₂ + e₂a)
    (hd₁b : d₁b ^ 2 = U ^ 2 * L_b - 2 * U * b₁ + e₁b)
    (hd₂b : d₂b ^ 2 = U ^ 2 * L_b - 2 * U * b₂ + e₂b)
    (hD : 1 + (2 * K * J + 4 * M) / h ≤ D)
    (hC₃_M : 2 * M / h ≤ C₃) (hC₃_A : A * Real.sqrt (2 / h) ≤ C₃) :
    let α := u / (h * U)
    let R := u ^ 2 * D - α * U ^ 2 * (L_a + L_b) + 2 * u * (b₁ + b₂) / h
    let D₁ := Real.sqrt (α * (d₁a ^ 2 + d₂b ^ 2) + R)
    let D₂ := Real.sqrt (α * (d₂a ^ 2 + d₁b ^ 2) + R)
    0 ≤ R ∧
    D₁ ^ 2 = u ^ 2 * D - 2 * u * ((a₁ - b₁) / h) + α * (e₁a + e₂b) ∧
    D₂ ^ 2 = u ^ 2 * D - 2 * u * ((a₂ - b₂) / h) + α * (e₂a + e₁b) ∧
    0 ≤ α * (e₁a + e₂b) ∧ α * (e₁a + e₂b) ≤ C₃ ^ 2 ∧
    0 ≤ α * (e₂a + e₁b) ∧ α * (e₂a + e₁b) ≤ C₃ ^ 2 ∧
    D₁ ≤ C₃ + u * Real.sqrt D ∧ D₂ ≤ C₃ + u * Real.sqrt D := by
  have hu_pos : 0 < u := lt_of_lt_of_le zero_lt_one hu
  have hU_pos : 0 < U := lt_of_lt_of_le hu_pos hU
  have hα_pos : 0 < u / (h * U) := div_pos hu_pos (mul_pos hh hU_pos)
  have hU_le_Ku : U ≤ K * u := (div_le_iff₀ hu_pos).mp hUK
  have hR_nn : 0 ≤ u ^ 2 * D - (u / (h * U)) * U ^ 2 * (L_a + L_b) + 2 * u * (b₁ + b₂) / h := by
    have hterm1 : (u / (h * U)) * U ^ 2 * (L_a + L_b) ≤ u ^ 2 * (2 * K * J / h) := by
      have hsimp : (u / (h * U)) * U ^ 2 * (L_a + L_b) = (u * U * (L_a + L_b)) / h := by
        field_simp
      rw [hsimp]
      have hnum : u * U * (L_a + L_b) ≤ u ^ 2 * (2 * K * J) := by
        have hsum : L_a + L_b ≤ 2 * J := by linarith [hLa.2, hLb.2]
        have hKu_nn : 0 ≤ K * u := le_trans hU_pos.le hU_le_Ku
        have h1 : U * (L_a + L_b) ≤ (K * u) * (2 * J) :=
          mul_le_mul hU_le_Ku hsum (by linarith [hLa.1, hLb.1]) hKu_nn
        have h2 := mul_le_mul_of_nonneg_left h1 hu_pos.le
        have hl : u * (U * (L_a + L_b)) = u * U * (L_a + L_b) := by ring
        have hr : u * (K * u * (2 * J)) = u ^ 2 * (2 * K * J) := by ring
        linarith
      have : u ^ 2 * (2 * K * J / h) = (u ^ 2 * (2 * K * J)) / h := by ring
      rw [this]
      exact div_le_div_of_nonneg_right hnum hh.le
    have hb_ge : -2 * M ≤ b₁ + b₂ := by
      linarith [(abs_le.mp hb₁).1, (abs_le.mp hb₂).1]
    have hterm2 : -(u ^ 2 * (4 * M / h)) ≤ 2 * u * (b₁ + b₂) / h := by
      have h1 : -4 * M * u ≤ 2 * u * (b₁ + b₂) := by
        have := mul_le_mul_of_nonneg_left hb_ge (by linarith [hu_pos] : 0 ≤ 2 * u)
        linarith
      have h2 : -(u ^ 2 * (4 * M)) ≤ -4 * M * u := by
        have h4Mu : 4 * M * u ≤ u ^ 2 * (4 * M) := by
          have := mul_le_mul_of_nonneg_right hu (by positivity : 0 ≤ 4 * M * u)
          have hsq : u * (4 * M * u) = u ^ 2 * (4 * M) := by ring
          linarith
        linarith
      have h3 : -(u ^ 2 * (4 * M)) ≤ 2 * u * (b₁ + b₂) := le_trans h2 h1
      have : -(u ^ 2 * (4 * M / h)) = -(u ^ 2 * (4 * M)) / h := by ring
      rw [this]
      exact div_le_div_of_nonneg_right h3 hh.le
    have hD_mul : u ^ 2 * (1 + (2 * K * J + 4 * M) / h) ≤ u ^ 2 * D :=
      mul_le_mul_of_nonneg_left hD (sq_nonneg u)
    have hsplit : u ^ 2 * (1 + (2 * K * J + 4 * M) / h) =
        u ^ 2 + u ^ 2 * (2 * K * J / h) + u ^ 2 * (4 * M / h) := by ring
    have hu2_nn : 0 ≤ u ^ 2 := sq_nonneg u
    linarith
  have hD₁_sq :
      (u / (h * U)) * (d₁a ^ 2 + d₂b ^ 2) +
        (u ^ 2 * D - (u / (h * U)) * U ^ 2 * (L_a + L_b) + 2 * u * (b₁ + b₂) / h) =
      u ^ 2 * D - 2 * u * ((a₁ - b₁) / h) + (u / (h * U)) * (e₁a + e₂b) := by
    rw [hd₁a, hd₂b]
    field_simp
    ring
  have hD₂_sq :
      (u / (h * U)) * (d₂a ^ 2 + d₁b ^ 2) +
        (u ^ 2 * D - (u / (h * U)) * U ^ 2 * (L_a + L_b) + 2 * u * (b₁ + b₂) / h) =
      u ^ 2 * D - 2 * u * ((a₂ - b₂) / h) + (u / (h * U)) * (e₂a + e₁b) := by
    rw [hd₂a, hd₁b]
    field_simp
    ring
  have harg₁_nn : 0 ≤ (u / (h * U)) * (d₁a ^ 2 + d₂b ^ 2) +
      (u ^ 2 * D - (u / (h * U)) * U ^ 2 * (L_a + L_b) + 2 * u * (b₁ + b₂) / h) := by
    have : 0 ≤ (u / (h * U)) * (d₁a ^ 2 + d₂b ^ 2) :=
      mul_nonneg hα_pos.le (add_nonneg (sq_nonneg _) (sq_nonneg _))
    linarith
  have harg₂_nn : 0 ≤ (u / (h * U)) * (d₂a ^ 2 + d₁b ^ 2) +
      (u ^ 2 * D - (u / (h * U)) * U ^ 2 * (L_a + L_b) + 2 * u * (b₁ + b₂) / h) := by
    have : 0 ≤ (u / (h * U)) * (d₂a ^ 2 + d₁b ^ 2) :=
      mul_nonneg hα_pos.le (add_nonneg (sq_nonneg _) (sq_nonneg _))
    linarith
  have hC₃_nn : 0 ≤ C₃ := le_trans (div_nonneg (by linarith) hh.le) hC₃_M
  have hα_le : u / (h * U) ≤ 1 / h := by
    rw [div_le_div_iff₀ (mul_pos hh hU_pos) hh]
    have := mul_le_mul_of_nonneg_left hU hh.le
    linarith
  have hA2_le_C32 : (2 / h) * A ^ 2 ≤ C₃ ^ 2 := by
    have hsq : (A * Real.sqrt (2 / h)) ^ 2 ≤ C₃ ^ 2 :=
      pow_le_pow_left₀ (mul_nonneg hA (Real.sqrt_nonneg _)) hC₃_A 2
    rw [mul_pow, Real.sq_sqrt (by positivity)] at hsq
    linarith
  have he1_nn : 0 ≤ (u / (h * U)) * (e₁a + e₂b) :=
    mul_nonneg hα_pos.le (add_nonneg he₁a.1 he₂b.1)
  have he2_nn : 0 ≤ (u / (h * U)) * (e₂a + e₁b) :=
    mul_nonneg hα_pos.le (add_nonneg he₂a.1 he₁b.1)
  have he1_le : (u / (h * U)) * (e₁a + e₂b) ≤ C₃ ^ 2 := by
    calc
      (u / (h * U)) * (e₁a + e₂b)
          ≤ (1 / h) * (2 * A ^ 2) :=
            mul_le_mul hα_le (by linarith [he₁a.2, he₂b.2]) (add_nonneg he₁a.1 he₂b.1) (by positivity)
      _ = (2 / h) * A ^ 2 := by ring
      _ ≤ C₃ ^ 2 := hA2_le_C32
  have he2_le : (u / (h * U)) * (e₂a + e₁b) ≤ C₃ ^ 2 := by
    calc
      (u / (h * U)) * (e₂a + e₁b)
          ≤ (1 / h) * (2 * A ^ 2) :=
            mul_le_mul hα_le (by linarith [he₂a.2, he₁b.2]) (add_nonneg he₂a.1 he₁b.1) (by positivity)
      _ = (2 / h) * A ^ 2 := by ring
      _ ≤ C₃ ^ 2 := hA2_le_C32
  have hD_ge1 : 1 ≤ D := by
    have hK_nn : 0 ≤ K := le_trans (div_nonneg hU_pos.le hu_pos.le) hUK
    have : 0 ≤ (2 * K * J + 4 * M) / h := div_nonneg (by positivity) hh.le
    linarith
  have hsqrtD_ge1 : 1 ≤ Real.sqrt D := by
    rw [← Real.sqrt_one]
    exact Real.sqrt_le_sqrt hD_ge1
  have hbound_D : ∀ {a b e : ℝ}, |a| ≤ M → |b| ≤ M → (u / (h * U)) * e ≤ C₃ ^ 2 →
      Real.sqrt (u ^ 2 * D - 2 * u * ((a - b) / h) + (u / (h * U)) * e) ≤ C₃ + u * Real.sqrt D := by
    intro a b e ha hb he
    have hab : -(2 * M / h) ≤ (a - b) / h := by
      have h1 : -2 * M ≤ a - b := by linarith [(abs_le.mp ha).1, (abs_le.mp hb).2]
      have : -(2 * M / h) = (-2 * M) / h := by ring
      rw [this]
      exact div_le_div_of_nonneg_right h1 hh.le
    have h2u : -2 * u * ((a - b) / h) ≤ 2 * u * C₃ * Real.sqrt D := by
      have h1 : -((a - b) / h) ≤ C₃ := by linarith
      have h2 : -2 * u * ((a - b) / h) ≤ 2 * u * C₃ := by
        have := mul_le_mul_of_nonneg_left h1 (by linarith [hu_pos] : 0 ≤ 2 * u)
        linarith
      have h3 : 2 * u * C₃ ≤ 2 * u * C₃ * Real.sqrt D := by
        have := mul_le_mul_of_nonneg_left hsqrtD_ge1 (by positivity : 0 ≤ 2 * u * C₃)
        linarith
      exact le_trans h2 h3
    have hsq_le : u ^ 2 * D - 2 * u * ((a - b) / h) + (u / (h * U)) * e ≤
        (C₃ + u * Real.sqrt D) ^ 2 := by
      have hrhs : (C₃ + u * Real.sqrt D) ^ 2 = C₃ ^ 2 + 2 * u * C₃ * Real.sqrt D + u ^ 2 * D := by
        rw [add_sq, mul_pow, Real.sq_sqrt (by linarith)]
        ring
      linarith
    exact (Real.sqrt_le_left (by positivity)).mpr hsq_le
  refine ⟨hR_nn, ?_, ?_, he1_nn, he1_le, he2_nn, he2_le, ?_, ?_⟩
  · rw [Real.sq_sqrt harg₁_nn, hD₁_sq]
  · rw [Real.sq_sqrt harg₂_nn, hD₂_sq]
  · rw [hD₁_sq]; exact hbound_D ha₁ hb₁ he1_le
  · rw [hD₂_sq]; exact hbound_D ha₂ hb₂ he2_le

/-- **Two-Point Finite Law Reduction:**
For `L' ≥ 1` and `V₁, V₂ ≥ 0` with `V₁² ≤ 2 (L')²` and `V₂² ≤ 2 (L')²`, the two-point probability
laws placing mass `Vᵢ² / (2 (L')²)` at `L'` and `1 - Vᵢ² / (2 (L')²)` at `0` satisfy:
- exact second moment `2 * ∑ wᵢ Zᵢ² = Vᵢ²`;
- positive-part tail difference `≤ |V₁² - V₂²| / (2 L')` at EVERY `t ∈ [-L', L']`! -/
theorem two_point_law_tail_gap_le
    {L' V₁ V₂ : ℝ} (hL' : 1 ≤ L')
    (hV₁_le : V₁ ^ 2 ≤ 2 * L' ^ 2) (hV₂_le : V₂ ^ 2 ≤ 2 * L' ^ 2) :
    let w₁ : Fin 2 → ℝ := ![V₁ ^ 2 / (2 * L' ^ 2), 1 - V₁ ^ 2 / (2 * L' ^ 2)]
    let w₂ : Fin 2 → ℝ := ![V₂ ^ 2 / (2 * L' ^ 2), 1 - V₂ ^ 2 / (2 * L' ^ 2)]
    let Z : Fin 2 → ℝ := ![L', 0]
    (∀ i, 0 ≤ w₁ i) ∧ (∑ i : Fin 2, w₁ i = 1) ∧
    (∀ i, 0 ≤ w₂ i) ∧ (∑ i : Fin 2, w₂ i = 1) ∧
    (∀ i, -L' ≤ Z i ∧ Z i ≤ L') ∧
    2 * (∑ i : Fin 2, w₁ i * (Z i) ^ 2) = V₁ ^ 2 ∧
    2 * (∑ i : Fin 2, w₂ i * (Z i) ^ 2) = V₂ ^ 2 ∧
    ∀ t : ℝ, -L' ≤ t → t ≤ L' →
      |(∑ i : Fin 2, w₁ i * max (Z i - t) 0) - (∑ i : Fin 2, w₂ i * max (Z i - t) 0)| ≤
        |V₁ ^ 2 - V₂ ^ 2| / (2 * L') := by
  have hL'_pos : 0 < L' := lt_of_lt_of_le zero_lt_one hL'
  have h2L2_pos : 0 < 2 * L' ^ 2 := by positivity
  have hp1_le : V₁ ^ 2 / (2 * L' ^ 2) ≤ 1 := (div_le_one h2L2_pos).mpr hV₁_le
  have hp2_le : V₂ ^ 2 / (2 * L' ^ 2) ≤ 1 := (div_le_one h2L2_pos).mpr hV₂_le
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro i
    fin_cases i
    · change 0 ≤ V₁ ^ 2 / (2 * L' ^ 2)
      exact div_nonneg (sq_nonneg _) h2L2_pos.le
    · change 0 ≤ 1 - V₁ ^ 2 / (2 * L' ^ 2)
      linarith
  · simp [Fin.sum_univ_two]
  · intro i
    fin_cases i
    · change 0 ≤ V₂ ^ 2 / (2 * L' ^ 2)
      exact div_nonneg (sq_nonneg _) h2L2_pos.le
    · change 0 ≤ 1 - V₂ ^ 2 / (2 * L' ^ 2)
      linarith
  · simp [Fin.sum_univ_two]
  · intro i
    fin_cases i
    · change -L' ≤ L' ∧ L' ≤ L'
      exact ⟨by linarith, le_rfl⟩
    · change -L' ≤ 0 ∧ (0 : ℝ) ≤ L'
      exact ⟨by linarith, hL'_pos.le⟩
  · simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one]
    field_simp
    ring
  · simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one]
    field_simp
    ring
  · intro t ht_lo ht_hi
    simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one]
    have hdiff_eq :
        (V₁ ^ 2 / (2 * L' ^ 2) * max (L' - t) 0 + (1 - V₁ ^ 2 / (2 * L' ^ 2)) * max (0 - t) 0) -
        (V₂ ^ 2 / (2 * L' ^ 2) * max (L' - t) 0 + (1 - V₂ ^ 2 / (2 * L' ^ 2)) * max (0 - t) 0) =
        ((V₁ ^ 2 - V₂ ^ 2) / (2 * L' ^ 2)) * (max (L' - t) 0 - max (0 - t) 0) := by ring
    rw [hdiff_eq, abs_mul, abs_div, abs_of_pos h2L2_pos]
    have hmax_nonneg : 0 ≤ max (L' - t) 0 - max (0 - t) 0 := by
      have : max (0 - t) 0 ≤ max (L' - t) 0 := max_le_max (by linarith) le_rfl
      linarith
    have hmax_le : max (L' - t) 0 - max (0 - t) 0 ≤ L' := by
      by_cases ht0 : 0 ≤ t
      · rw [max_eq_right (by linarith : 0 - t ≤ 0), sub_zero, max_eq_left (by linarith : 0 ≤ L' - t)]
        linarith
      · rw [max_eq_left (by linarith : 0 ≤ 0 - t), max_eq_left (by linarith : 0 ≤ L' - t)]
        linarith
    rw [abs_of_nonneg hmax_nonneg]
    calc
      |V₁ ^ 2 - V₂ ^ 2| / (2 * L' ^ 2) * (max (L' - t) 0 - max (0 - t) 0)
          ≤ |V₁ ^ 2 - V₂ ^ 2| / (2 * L' ^ 2) * L' :=
            mul_le_mul_of_nonneg_left hmax_le (div_nonneg (abs_nonneg _) h2L2_pos.le)
      _ = |V₁ ^ 2 - V₂ ^ 2| / (2 * L') := by field_simp

end IntegralMTBrauer
