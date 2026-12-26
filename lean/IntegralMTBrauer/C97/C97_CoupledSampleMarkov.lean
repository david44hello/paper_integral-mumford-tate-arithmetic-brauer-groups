-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import IntegralMTBrauer.Defs.C97Interfaces
public import IntegralMTBrauer.C97.C97_MixedTransportBounds
public import Mathlib.MeasureTheory.Integral.Lebesgue.Basic

@[expose] public section

namespace IntegralMTBrauer

/-! ## Coupled General-Measure Sample-Phase Markov & Good-Phase Test Agreement (`v1` Section 4.3)

Closes the decoupled finite-envelope gap in two-step Markov failure bounds on ANY general
probability space `(Ω, MeasurableSpace Ω, μ)` (without restricting `Ω` to `Fintype`, and allowing
sample-dependent finite phase weights `wΦ : Ω → Φ → ℝ`):
1. Defines `coupledBadPhase`, `coupledBadMass`, and `coupledSucc := { ω | badMass ω < τ }`
   DIRECTLY on the actual sample space `Ω`.
2. Proves `measurableSet_coupledSucc` from measurability of `wΦ`, `disc`, `err`.
3. Proves the pointwise phase-Markov bound `coupledBadMass ω ≤ (P / τ) * ∑ ι f φ, wΦ ω φ * (disc + err)`.
4. Applies measure-theoretic Markov directly on the original sample law `μ` to prove
   `μ (coupledSucc)ᶜ ≤ ENNReal.ofReal ((2 * |FIdx| * P / τ^2) * bound)`.
5. Proves `exists_good_phase_of_mem_coupledSucc` and `packet_test_agreement_of_mem_coupledSucc`,
   deriving `|eval₁ ω φ f - eval₂ ω φ f| ≤ 2 * (τ / P)` directly from `ω ∈ coupledSucc`. -/

open scoped BigOperators
open MeasureTheory

/-- Measurability of `coupledBadMass` on any measurable space `Ω`. -/
theorem measurable_coupledBadMass
    {Ω Φ FIdx : Type*} [MeasurableSpace Ω] [Fintype Φ] [Fintype FIdx]
    (wΦ : Ω → Φ → ℝ) (disc err : Ω → Φ → Fin 2 → FIdx → ℝ) (τ P : ℝ)
    (hwΦ_meas : ∀ φ, Measurable (fun ω => wΦ ω φ))
    (hdisc_meas : ∀ φ ι f, Measurable (fun ω => disc ω φ ι f))
    (herr_meas : ∀ φ ι f, Measurable (fun ω => err ω φ ι f)) :
    Measurable (coupledBadMass wΦ disc err τ P) := by
  classical
  unfold coupledBadMass
  refine Finset.measurable_sum Finset.univ (fun φ _ => ?_)
  have hset : MeasurableSet { ω : Ω | coupledBadPhase disc err τ P ω φ } := by
    have heq :
        { ω : Ω | coupledBadPhase disc err τ P ω φ } =
          ⋃ (ι : Fin 2) (f : FIdx),
            ({ ω : Ω | 1 ≤ disc ω φ ι f } ∪ { ω : Ω | τ / P < err ω φ ι f }) := by
      ext ω
      simp [coupledBadPhase]
    rw [heq]
    refine MeasurableSet.iUnion (fun ι => MeasurableSet.iUnion (fun f => ?_))
    exact (measurableSet_le measurable_const (hdisc_meas φ ι f)).union
      (measurableSet_lt measurable_const (herr_meas φ ι f))
  exact Measurable.ite hset (hwΦ_meas φ) measurable_const

/-- Measurability of `coupledSucc` on any measurable space `Ω`. -/
theorem measurableSet_coupledSucc
    {Ω Φ FIdx : Type*} [MeasurableSpace Ω] [Fintype Φ] [Fintype FIdx]
    (wΦ : Ω → Φ → ℝ) (disc err : Ω → Φ → Fin 2 → FIdx → ℝ) (τ P : ℝ)
    (hwΦ_meas : ∀ φ, Measurable (fun ω => wΦ ω φ))
    (hdisc_meas : ∀ φ ι f, Measurable (fun ω => disc ω φ ι f))
    (herr_meas : ∀ φ ι f, Measurable (fun ω => err ω φ ι f)) :
    MeasurableSet (coupledSucc wΦ disc err τ P) :=
  measurableSet_lt
    (measurable_coupledBadMass wΦ disc err τ P hwΦ_meas hdisc_meas herr_meas)
    measurable_const

/-- **Step 1 (Pointwise Phase-Markov Bound):**
At EVERY sample `ω`, the bad-phase weight is bounded by `(P / τ)` times the sum over both packets
and all tests of the phase-averaged discard + error cost. -/
theorem coupledBadMass_le_phase_sum
    {Ω Φ FIdx : Type*} [Fintype Φ] [Fintype FIdx]
    (wΦ : Ω → Φ → ℝ) (hwΦ_nn : ∀ ω φ, 0 ≤ wΦ ω φ)
    (disc err : Ω → Φ → Fin 2 → FIdx → ℝ)
    (hdisc_nn : ∀ ω φ ι f, 0 ≤ disc ω φ ι f)
    (herr_nn : ∀ ω φ ι f, 0 ≤ err ω φ ι f)
    {τ P : ℝ} (hτ_pos : 0 < τ) (hτ_le : τ ≤ 1) (hP_ge : 1 ≤ P) (ω : Ω) :
    coupledBadMass wΦ disc err τ P ω ≤
      (P / τ) * ∑ ι : Fin 2, ∑ f : FIdx, ∑ φ : Φ,
        wΦ ω φ * (disc ω φ ι f + err ω φ ι f) := by
  have hP_pos : 0 < P := lt_of_lt_of_le zero_lt_one hP_ge
  have hP_div_ge_one : 1 ≤ P / τ := by
    rw [one_le_div hτ_pos]
    exact le_trans hτ_le hP_ge
  have hP_div_nn : 0 ≤ P / τ := div_nonneg hP_pos.le hτ_pos.le
  have hterm : ∀ φ : Φ,
      @ite ℝ (coupledBadPhase disc err τ P ω φ) (Classical.propDecidable _) (wΦ ω φ) 0 ≤
        (P / τ) * ∑ ι : Fin 2, ∑ f : FIdx, wΦ ω φ * (disc ω φ ι f + err ω φ ι f) := by
    intro φ
    by_cases hbad : coupledBadPhase disc err τ P ω φ
    · simp only [hbad, ↓reduceIte]
      rcases hbad with ⟨ι₀, f₀, hcond⟩
      have hge1 : 1 ≤ (P / τ) * (disc ω φ ι₀ f₀ + err ω φ ι₀ f₀) := by
        rcases hcond with hd | he
        · have hsum_ge : 1 ≤ disc ω φ ι₀ f₀ + err ω φ ι₀ f₀ :=
            by linarith [herr_nn ω φ ι₀ f₀]
          calc
            (1 : ℝ) = 1 * 1 := by ring
            _ ≤ (P / τ) * (disc ω φ ι₀ f₀ + err ω φ ι₀ f₀) :=
              mul_le_mul hP_div_ge_one hsum_ge zero_le_one hP_div_nn
        · have hsum_ge : τ / P ≤ disc ω φ ι₀ f₀ + err ω φ ι₀ f₀ :=
            by linarith [hdisc_nn ω φ ι₀ f₀]
          have hmul : (P / τ) * (τ / P) = 1 := by field_simp
          calc
            (1 : ℝ) = (P / τ) * (τ / P) := hmul.symm
            _ ≤ (P / τ) * (disc ω φ ι₀ f₀ + err ω φ ι₀ f₀) :=
              mul_le_mul_of_nonneg_left hsum_ge hP_div_nn
      have hsingle_le :
          wΦ ω φ * (disc ω φ ι₀ f₀ + err ω φ ι₀ f₀) ≤
            ∑ ι : Fin 2, ∑ f : FIdx, wΦ ω φ * (disc ω φ ι f + err ω φ ι f) := by
        have hinner :
            wΦ ω φ * (disc ω φ ι₀ f₀ + err ω φ ι₀ f₀) ≤
              ∑ f : FIdx, wΦ ω φ * (disc ω φ ι₀ f + err ω φ ι₀ f) :=
          Finset.single_le_sum
            (fun f _ => mul_nonneg (hwΦ_nn ω φ) (add_nonneg (hdisc_nn ω φ ι₀ f) (herr_nn ω φ ι₀ f)))
            (Finset.mem_univ f₀)
        have houter :
            (∑ f : FIdx, wΦ ω φ * (disc ω φ ι₀ f + err ω φ ι₀ f)) ≤
              ∑ ι : Fin 2, ∑ f : FIdx, wΦ ω φ * (disc ω φ ι f + err ω φ ι f) :=
          Finset.single_le_sum
            (fun ι _ => Finset.sum_nonneg (fun f _ =>
              mul_nonneg (hwΦ_nn ω φ) (add_nonneg (hdisc_nn ω φ ι f) (herr_nn ω φ ι f))))
            (Finset.mem_univ ι₀)
        exact le_trans hinner houter
      calc
        wΦ ω φ = wΦ ω φ * 1 := (mul_one _).symm
        _ ≤ wΦ ω φ * ((P / τ) * (disc ω φ ι₀ f₀ + err ω φ ι₀ f₀)) :=
          mul_le_mul_of_nonneg_left hge1 (hwΦ_nn ω φ)
        _ = (P / τ) * (wΦ ω φ * (disc ω φ ι₀ f₀ + err ω φ ι₀ f₀)) := by ring
        _ ≤ (P / τ) * ∑ ι : Fin 2, ∑ f : FIdx, wΦ ω φ * (disc ω φ ι f + err ω φ ι f) :=
          mul_le_mul_of_nonneg_left hsingle_le hP_div_nn
    · simp only [hbad, ↓reduceIte]
      exact mul_nonneg hP_div_nn (Finset.sum_nonneg (fun ι _ => Finset.sum_nonneg (fun f _ =>
        mul_nonneg (hwΦ_nn ω φ) (add_nonneg (hdisc_nn ω φ ι f) (herr_nn ω φ ι f)))))
  have hsum := Finset.sum_le_sum (fun φ (_ : φ ∈ Finset.univ) => hterm φ)
  unfold coupledBadMass
  have hcomm :
      (∑ φ : Φ, (P / τ) * ∑ ι : Fin 2, ∑ f : FIdx, wΦ ω φ * (disc ω φ ι f + err ω φ ι f)) =
        (P / τ) * ∑ ι : Fin 2, ∑ f : FIdx, ∑ φ : Φ, wΦ ω φ * (disc ω φ ι f + err ω φ ι f) := by
    rw [← Finset.mul_sum]
    congr 1
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl (fun ι _ => ?_)
    rw [Finset.sum_comm]
  linarith

/-- **Step 2 (General-Measure Two-Step Markov Failure Bound on Original `μ`):**
On ANY general probability space `(Ω, MeasurableSpace Ω, μ)`, integrating Step 1 over `μ`
directly proves `μ (coupledSucc)ᶜ ≤ ENNReal.ofReal ((2 * |FIdx| * P / τ^2) * bound)`. -/
theorem coupledSucc_compl_measure_le
    {Ω Φ FIdx : Type*} [MeasurableSpace Ω] [Fintype Φ] [Fintype FIdx]
    (μ : Measure Ω)
    (wΦ : Ω → Φ → ℝ) (hwΦ_nn : ∀ ω φ, 0 ≤ wΦ ω φ)
    (disc err : Ω → Φ → Fin 2 → FIdx → ℝ)
    (hdisc_nn : ∀ ω φ ι f, 0 ≤ disc ω φ ι f)
    (herr_nn : ∀ ω φ ι f, 0 ≤ err ω φ ι f)
    (hwΦ_meas : ∀ φ, Measurable (fun ω => wΦ ω φ))
    (hdisc_meas : ∀ φ ι f, Measurable (fun ω => disc ω φ ι f))
    (herr_meas : ∀ φ ι f, Measurable (fun ω => err ω φ ι f))
    {τ P bound : ℝ} (hτ_pos : 0 < τ) (hτ_le : τ ≤ 1) (hP_ge : 1 ≤ P)
    (hsingle : ∀ (ι : Fin 2) (f : FIdx),
      (∫⁻ ω, ENNReal.ofReal (∑ φ : Φ, wΦ ω φ * (disc ω φ ι f + err ω φ ι f)) ∂μ) ≤
        ENNReal.ofReal bound) :
    μ (coupledSucc wΦ disc err τ P)ᶜ ≤
      ENNReal.ofReal ((2 * (Fintype.card FIdx : ℝ) * P / τ ^ 2) * bound) := by
  have hP_pos : 0 < P := lt_of_lt_of_le zero_lt_one hP_ge
  have hP_div_nn : 0 ≤ P / τ := div_nonneg hP_pos.le hτ_pos.le
  have hmeas_compl : MeasurableSet (coupledSucc wΦ disc err τ P)ᶜ :=
    (measurableSet_coupledSucc wΦ disc err τ P hwΦ_meas hdisc_meas herr_meas).compl
  have hτ_ne_zero : ENNReal.ofReal τ ≠ 0 := (ENNReal.ofReal_pos.mpr hτ_pos).ne'
  have hτ_ne_top : ENNReal.ofReal τ ≠ ⊤ := ENNReal.ofReal_ne_top
  -- First show: ENNReal.ofReal τ * μ (coupledSucc)ᶜ ≤ ∫⁻ ω, ENNReal.ofReal (coupledBadMass ω) ∂μ
  have hmarkov1 :
      ENNReal.ofReal τ * μ (coupledSucc wΦ disc err τ P)ᶜ ≤
        ∫⁻ ω, ENNReal.ofReal (coupledBadMass wΦ disc err τ P ω) ∂μ := by
    calc
      ENNReal.ofReal τ * μ (coupledSucc wΦ disc err τ P)ᶜ
          = ∫⁻ _ in (coupledSucc wΦ disc err τ P)ᶜ, ENNReal.ofReal τ ∂μ := by
            rw [setLIntegral_const]
      _ ≤ ∫⁻ ω in (coupledSucc wΦ disc err τ P)ᶜ,
            ENNReal.ofReal (coupledBadMass wΦ disc err τ P ω) ∂μ := by
            refine setLIntegral_mono' hmeas_compl (fun ω hω => ?_)
            have hle : τ ≤ coupledBadMass wΦ disc err τ P ω := by
              simp only [Set.mem_compl_iff, coupledSucc, Set.mem_ofPred_eq, not_lt] at hω
              exact hω
            exact ENNReal.ofReal_le_ofReal hle
      _ ≤ ∫⁻ ω, ENNReal.ofReal (coupledBadMass wΦ disc err τ P ω) ∂μ :=
            setLIntegral_le_lintegral _ _
  -- Next bound the lintegral via Step 1 + linearity of lintegral over finite sums
  have hterm_meas : ∀ (ι : Fin 2) (f : FIdx),
      Measurable (fun ω => ENNReal.ofReal (∑ φ : Φ, wΦ ω φ * (disc ω φ ι f + err ω φ ι f))) := by
    intro ι f
    refine ENNReal.measurable_ofReal.comp ?_
    refine Finset.measurable_sum Finset.univ (fun φ _ => ?_)
    exact (hwΦ_meas φ).mul ((hdisc_meas φ ι f).add (herr_meas φ ι f))
  have hlint_le :
      (∫⁻ ω, ENNReal.ofReal (coupledBadMass wΦ disc err τ P ω) ∂μ) ≤
        ENNReal.ofReal ((P / τ) * (2 * (Fintype.card FIdx : ℝ) * bound)) := by
    have hpt : ∀ ω,
        ENNReal.ofReal (coupledBadMass wΦ disc err τ P ω) ≤
          ENNReal.ofReal (P / τ) *
            ∑ ι : Fin 2, ∑ f : FIdx,
              ENNReal.ofReal (∑ φ : Φ, wΦ ω φ * (disc ω φ ι f + err ω φ ι f)) := by
      intro ω
      have h1 := coupledBadMass_le_phase_sum wΦ hwΦ_nn disc err hdisc_nn herr_nn hτ_pos hτ_le hP_ge ω
      have hnn : ∀ (ι : Fin 2) (f : FIdx),
          0 ≤ ∑ φ : Φ, wΦ ω φ * (disc ω φ ι f + err ω φ ι f) := fun ι f =>
        Finset.sum_nonneg (fun φ _ =>
          mul_nonneg (hwΦ_nn ω φ) (add_nonneg (hdisc_nn ω φ ι f) (herr_nn ω φ ι f)))
      calc
        ENNReal.ofReal (coupledBadMass wΦ disc err τ P ω)
            ≤ ENNReal.ofReal ((P / τ) * ∑ ι : Fin 2, ∑ f : FIdx,
                ∑ φ : Φ, wΦ ω φ * (disc ω φ ι f + err ω φ ι f)) :=
              ENNReal.ofReal_le_ofReal h1
        _ = ENNReal.ofReal (P / τ) *
              ENNReal.ofReal (∑ ι : Fin 2, ∑ f : FIdx,
                ∑ φ : Φ, wΦ ω φ * (disc ω φ ι f + err ω φ ι f)) :=
              ENNReal.ofReal_mul hP_div_nn
        _ = ENNReal.ofReal (P / τ) *
              ∑ ι : Fin 2, ∑ f : FIdx,
                ENNReal.ofReal (∑ φ : Φ, wΦ ω φ * (disc ω φ ι f + err ω φ ι f)) := by
              congr 1
              rw [ENNReal.ofReal_sum_of_nonneg (fun ι _ => Finset.sum_nonneg (fun f _ => hnn ι f))]
              refine Finset.sum_congr rfl (fun ι _ => ?_)
              rw [ENNReal.ofReal_sum_of_nonneg (fun f _ => hnn ι f)]
    calc
      (∫⁻ ω, ENNReal.ofReal (coupledBadMass wΦ disc err τ P ω) ∂μ)
          ≤ ∫⁻ ω, ENNReal.ofReal (P / τ) *
              (∑ ι : Fin 2, ∑ f : FIdx,
                ENNReal.ofReal (∑ φ : Φ, wΦ ω φ * (disc ω φ ι f + err ω φ ι f))) ∂μ :=
            lintegral_mono hpt
      _ = ENNReal.ofReal (P / τ) *
            ∫⁻ ω, (∑ ι : Fin 2, ∑ f : FIdx,
              ENNReal.ofReal (∑ φ : Φ, wΦ ω φ * (disc ω φ ι f + err ω φ ι f))) ∂μ :=
            lintegral_const_mul _ (Finset.measurable_sum Finset.univ (fun ι _ =>
              Finset.measurable_sum Finset.univ (fun f _ => hterm_meas ι f)))
      _ = ENNReal.ofReal (P / τ) *
            ∑ ι : Fin 2, ∑ f : FIdx,
              ∫⁻ ω, ENNReal.ofReal (∑ φ : Φ, wΦ ω φ * (disc ω φ ι f + err ω φ ι f)) ∂μ := by
            congr 1
            rw [lintegral_finsetSum Finset.univ (fun ι _ =>
              Finset.measurable_sum Finset.univ (fun f _ => hterm_meas ι f))]
            refine Finset.sum_congr rfl (fun ι _ => ?_)
            exact lintegral_finsetSum Finset.univ (fun f _ => hterm_meas ι f)
      _ ≤ ENNReal.ofReal (P / τ) *
            ∑ _ι : Fin 2, ∑ _f : FIdx, ENNReal.ofReal bound := by
            gcongr with ι _ f _
            exact hsingle ι f
      _ = ENNReal.ofReal ((P / τ) * (2 * (Fintype.card FIdx : ℝ) * bound)) := by
            simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
            rw [ENNReal.ofReal_mul hP_div_nn, ENNReal.ofReal_mul (by positivity),
              ENNReal.ofReal_mul (by positivity)]
            simp [mul_assoc, ENNReal.ofReal_natCast]
  have hcomb : ENNReal.ofReal τ * μ (coupledSucc wΦ disc err τ P)ᶜ ≤
      ENNReal.ofReal ((P / τ) * (2 * (Fintype.card FIdx : ℝ) * bound)) :=
    le_trans hmarkov1 hlint_le
  have hdiv : μ (coupledSucc wΦ disc err τ P)ᶜ ≤
      ENNReal.ofReal ((P / τ) * (2 * (Fintype.card FIdx : ℝ) * bound)) / ENNReal.ofReal τ :=
    (ENNReal.le_div_iff_mul_le (Or.inl hτ_ne_zero) (Or.inl hτ_ne_top)).mpr
      (by rwa [mul_comm])
  have hrew :
      ENNReal.ofReal ((P / τ) * (2 * (Fintype.card FIdx : ℝ) * bound)) / ENNReal.ofReal τ =
        ENNReal.ofReal ((2 * (Fintype.card FIdx : ℝ) * P / τ ^ 2) * bound) := by
    rw [← ENNReal.ofReal_div_of_pos hτ_pos]
    congr 1
    field_simp
  rwa [hrew] at hdiv

/-- **Good-Phase Existence on `coupledSucc`:**
Whenever `∑ φ, wΦ ω φ = 1` and `τ ≤ 1`, every sample `ω ∈ coupledSucc` has at least one good phase
`φ` (of strictly positive weight) at which NO `(ι, f)` is discarded and EVERY `(ι, f)` satisfies
`err ω φ ι f ≤ τ / P`. -/
theorem exists_good_phase_of_mem_coupledSucc
    {Ω Φ FIdx : Type*} [Fintype Φ]
    (wΦ : Ω → Φ → ℝ) (hwΦ_sum : ∀ ω, ∑ φ : Φ, wΦ ω φ = 1)
    (disc err : Ω → Φ → Fin 2 → FIdx → ℝ)
    {τ P : ℝ} (hτ_le : τ ≤ 1)
    {ω : Ω} (hω : ω ∈ coupledSucc wΦ disc err τ P) :
    ∃ φ : Φ, 0 < wΦ ω φ ∧
      ∀ (ι : Fin 2) (f : FIdx), disc ω φ ι f < 1 ∧ err ω φ ι f ≤ τ / P := by
  have hbad_lt : coupledBadMass wΦ disc err τ P ω < 1 := lt_of_lt_of_le hω hτ_le
  by_contra hnone
  have hsum_le : ∑ φ : Φ, wΦ ω φ ≤ coupledBadMass wΦ disc err τ P ω := by
    unfold coupledBadMass
    refine Finset.sum_le_sum (fun φ _ => ?_)
    by_cases hbad : coupledBadPhase disc err τ P ω φ
    · simp only [hbad, ↓reduceIte, le_rfl]
    · simp only [hbad, ↓reduceIte]
      by_contra hpos
      have hpos' : 0 < wΦ ω φ := lt_of_not_ge hpos
      apply hnone
      refine ⟨φ, hpos', fun ι f => ?_⟩
      constructor
      · by_contra hge
        exact hbad ⟨ι, f, Or.inl (le_of_not_gt hge)⟩
      · by_contra hgt
        exact hbad ⟨ι, f, Or.inr (lt_of_not_ge hgt)⟩
  linarith [hwΦ_sum ω]

/-- **Direct Packet-to-Packet Test Agreement from `coupledSucc`:**
If `err ω φ 0 f` bounds `|eval₁ ω φ f - target φ f|` and `err ω φ 1 f` bounds
`|eval₂ ω φ f - target φ f|` on the SAME sample `ω` and phase `φ`, then any `ω ∈ coupledSucc`
yields a good phase `φ` where `|eval₁ ω φ f - eval₂ ω φ f| ≤ 2 * (τ / P)` for every test `f`. -/
theorem packet_test_agreement_of_mem_coupledSucc
    {Ω Φ FIdx : Type*} [Fintype Φ]
    (wΦ : Ω → Φ → ℝ) (hwΦ_sum : ∀ ω, ∑ φ : Φ, wΦ ω φ = 1)
    (disc err : Ω → Φ → Fin 2 → FIdx → ℝ)
    (eval₁ eval₂ : Ω → Φ → FIdx → ℝ) (target : Φ → FIdx → ℝ)
    (hbind₁ : ∀ ω φ f, |eval₁ ω φ f - target φ f| ≤ err ω φ 0 f)
    (hbind₂ : ∀ ω φ f, |eval₂ ω φ f - target φ f| ≤ err ω φ 1 f)
    {τ P : ℝ} (hτ_le : τ ≤ 1)
    {ω : Ω} (hω : ω ∈ coupledSucc wΦ disc err τ P) :
    ∃ φ : Φ, 0 < wΦ ω φ ∧
      ∀ f : FIdx, |eval₁ ω φ f - eval₂ ω φ f| ≤ 2 * (τ / P) := by
  obtain ⟨φ, hφ_pos, hφ_good⟩ :=
    exists_good_phase_of_mem_coupledSucc wΦ hwΦ_sum disc err hτ_le hω
  refine ⟨φ, hφ_pos, fun f => ?_⟩
  have h1 : |eval₁ ω φ f - target φ f| ≤ τ / P :=
    le_trans (hbind₁ ω φ f) (hφ_good 0 f).2
  have h2 : |eval₂ ω φ f - target φ f| ≤ τ / P :=
    le_trans (hbind₂ ω φ f) (hφ_good 1 f).2
  have htri : |eval₁ ω φ f - eval₂ ω φ f| ≤
      |eval₁ ω φ f - target φ f| + |target φ f - eval₂ ω φ f| := by
    have heq : eval₁ ω φ f - eval₂ ω φ f =
        (eval₁ ω φ f - target φ f) + (target φ f - eval₂ ω φ f) := by ring
    rw [heq]
    exact abs_add_le _ _
  rw [abs_sub_comm (target φ f) (eval₂ ω φ f)] at htri
  linarith

end IntegralMTBrauer
