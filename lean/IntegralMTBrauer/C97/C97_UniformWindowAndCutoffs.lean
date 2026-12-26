-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import IntegralMTBrauer.C97.C97_SimultaneousWindowCost
public import IntegralMTBrauer.C97.C97_PairedQuotientWindow

import Mathlib.Tactic

@[expose] public section

namespace IntegralMTBrauer

/-! ## One-Reading-Per-Stage Selection, Outer-Measure Slack, Subsequence Uniformity, & Stage-`j` Clipped Cost

Proves the complete application-level uniformity and selection infrastructure for Theorem 4.3
(`v1` Section 4.3, lines 1731–1861):
1. **One-reading-per-stage full-law selection with arbitrary positive slack `a_j ∈ (0, 1]`**:
   - `unbounded_succ_measure_ge_of_pFail_le`: continuity from above (`Antitone.measure_iInter`)
     on the original probability space yields `ENNReal.ofReal (1 - a / 2) ≤ μ(S_inf)` whenever
     `pFail ≤ a / 2`;
   - `exists_good_sample_of_outer_measure_lt`: any exceptional subset `Bad ⊆ S_inf` (with ZERO
     measurability assumption!) of outer measure `< ENNReal.ofReal (1 - a / 2)` leaves a shared
     common sample `ω ∈ S_inf \ Bad`;
   - `one_reading_stage_budget_bounds`: converts `stageTau`, `stageMeshCap`, and `stageRemCap`
     into the `1 / j` term bounds (chained with `paired_quotient_length_diff_le` in `C97_ApplicationWiring`
     to yield the `j`-independent bound `K_const / j`);
   - `diagonal_stage_selection` & `eq_of_vanishing_diff_and_cluster`: builds strictly increasing
     cutoffs `M_j` with `j(m) → ∞` and deduces both limiting `WireOrderSystem` size equalities
     from `hLim_cluster` without uniform `rem`, uniform `rhoMesh`, or all-sample uniformity.
2. **Worst-sample / subsequence uniformity (`eventually_all_eligible_excess_le` and
   `uniformPairedExcess_spec`)**: general contraposition theorem deriving uniform vanishing
   remainders from per-sequence vanishing excess.
3. **Realization-cutoff selection (`realization_cutoff_to_surviving_phase`)**: genuinely uses
   `hinf N₀` to extract a successful level `n ≥ N₀` and a surviving positive-weight phase `φ`
   from mean-square window bounds `≤ (3/2) * ε_win^2` (equivalently RMS `≤ √(3/2) * ε_win`) for
   any `0 < ε_win ≤ ξ`.
4. **Growing-stage `j ≥ 3` clipped aggregate cost (`stageClippedCost`,
   `stage_clipped_cost_markov_le`, and `stage_clipped_cost_surviving_phase_gap_le`)**: full-law
   Markov bound and sharpened surviving-phase mesh gap `≤ 8 * q_star * τ / j^2 ≤ q_star * τ`. -/

open scoped BigOperators MeasureTheory

/-! ### Part 1: Worst-Sample / Subsequence Uniformity for Vanishing Excess -/

/-- **Subsequence Contraposition for Uniform Vanishing Excess:**
Given a family of eligible inputs `Elig : ℕ → Type*` and nonnegative excess predicates
`HasExcess : ∀ m, Elig m → ℝ → Prop`, if along every strictly increasing subsequence `sub` and
every eligible sequence `x : ∀ k, Elig (sub k)` there exists `ηSeq ≥ 0` with `ηSeq → 0` and
`HasExcess (sub k) (x k) (ηSeq k)`, then for every `ε > 0` there exists `M : ℕ` such that for
every `m ≥ M` and every `x : Elig m`, there exists `η ∈ [0, ε]` with `HasExcess m x η`. -/
theorem eventually_all_eligible_excess_le
    {Elig : ℕ → Type*}
    (HasExcess : ∀ m, Elig m → ℝ → Prop)
    (hsubseq :
      ∀ (sub : ℕ → ℕ), StrictMono sub →
        ∀ (x : ∀ k, Elig (sub k)),
          ∃ ηSeq : ℕ → ℝ,
            (∀ k, 0 ≤ ηSeq k) ∧
            Filter.Tendsto ηSeq Filter.atTop (nhds 0) ∧
            (∀ k, HasExcess (sub k) (x k) (ηSeq k))) :
    ∀ ε : ℝ, 0 < ε →
      ∃ M : ℕ, ∀ m : ℕ, M ≤ m → ∀ x : Elig m,
        ∃ η : ℝ, 0 ≤ η ∧ η ≤ ε ∧ HasExcess m x η := by
  intro ε hε
  by_contra hcontra
  push Not at hcontra
  have hstep : ∀ M : ℕ, ∃ p : Σ m : ℕ, Elig m,
      M ≤ p.1 ∧ ∀ η : ℝ, 0 ≤ η → η ≤ ε → ¬ HasExcess p.1 p.2 η := by
    intro M
    obtain ⟨m, hm, x, hx⟩ := hcontra M
    exact ⟨⟨m, x⟩, hm, hx⟩
  let pick : ℕ → Σ m : ℕ, Elig m := fun M => Classical.choose (hstep M)
  have hpick_ge : ∀ M : ℕ, M ≤ (pick M).1 := fun M => (Classical.choose_spec (hstep M)).1
  have hpick_bad : ∀ M : ℕ, ∀ η : ℝ, 0 ≤ η → η ≤ ε → ¬ HasExcess (pick M).1 (pick M).2 η :=
    fun M => (Classical.choose_spec (hstep M)).2
  let build : ℕ → Σ m : ℕ, Elig m :=
    Nat.rec (pick 0) (fun _ prev => pick (prev.1 + 1))
  have hbuild_bad : ∀ k : ℕ, ∀ η : ℝ, 0 ≤ η → η ≤ ε → ¬ HasExcess (build k).1 (build k).2 η := by
    intro k
    cases k with
    | zero => exact hpick_bad 0
    | succ k => exact hpick_bad ((build k).1 + 1)
  have hbuild_strict : StrictMono (fun k => (build k).1) := by
    refine strictMono_nat_of_lt_succ fun k => ?_
    have hge : (build k).1 + 1 ≤ (build (k + 1)).1 := hpick_ge ((build k).1 + 1)
    omega
  obtain ⟨ηSeq, hη_nn, hη_tendsto, hη_has⟩ :=
    hsubseq (fun k => (build k).1) hbuild_strict (fun k => (build k).2)
  have hev : ∀ᶠ k in Filter.atTop, ηSeq k ∈ Set.Iio ε :=
    hη_tendsto.eventually (Iio_mem_nhds hε)
  obtain ⟨k₀, hk₀⟩ := Filter.eventually_atTop.mp hev
  exact hbuild_bad k₀ (ηSeq k₀) (hη_nn k₀) (le_of_lt (hk₀ k₀ le_rfl)) (hη_has k₀)

/-- Uniform scale-`m` excess envelope with automatic early-scale cap `M_cap ≥ 0` and strict
positive slack `1 / (m + 1)`. -/
noncomputable def uniformPairedExcess (P : ℕ → ℝ → Prop) (M_cap : ℝ) (m : ℕ) : ℝ :=
  sInf ({ η : ℝ | 0 ≤ η ∧ P m η } ∪ {M_cap}) + 1 / ((m : ℝ) + 1)

/-- Properties of `uniformPairedExcess`: nonnegativity, either attainment of `P m η` at some
`0 ≤ η ≤ uniformPairedExcess P M_cap m` or cap coverage `M_cap ≤ uniformPairedExcess P M_cap m`,
and convergence to `0` whenever `P m` eventually holds at arbitrarily small `ε > 0`. -/
theorem uniformPairedExcess_spec
    (P : ℕ → ℝ → Prop) {M_cap : ℝ} (hM_cap : 0 ≤ M_cap)
    (hP_ev : ∀ ε : ℝ, 0 < ε → ∃ M : ℕ, ∀ m : ℕ, M ≤ m → P m ε) :
    (∀ m : ℕ, 0 ≤ uniformPairedExcess P M_cap m) ∧
    (∀ m : ℕ,
      (∃ η : ℝ, 0 ≤ η ∧ η ≤ uniformPairedExcess P M_cap m ∧ P m η) ∨
      M_cap ≤ uniformPairedExcess P M_cap m) ∧
    (∀ ε : ℝ, 0 < ε → ∃ M : ℕ, ∀ m : ℕ, M ≤ m → uniformPairedExcess P M_cap m ≤ ε) := by
  have hS_ne : ∀ m : ℕ, ({ η : ℝ | 0 ≤ η ∧ P m η } ∪ {M_cap}).Nonempty :=
    fun _ => ⟨M_cap, Or.inr rfl⟩
  have hS_bdd : ∀ m : ℕ, BddBelow ({ η : ℝ | 0 ≤ η ∧ P m η } ∪ {M_cap}) := fun _ =>
    ⟨0, by
      rintro η (⟨hη, _⟩ | rfl)
      · exact hη
      · exact hM_cap⟩
  have hsInf_nn : ∀ m : ℕ, 0 ≤ sInf ({ η : ℝ | 0 ≤ η ∧ P m η } ∪ {M_cap}) := fun m =>
    le_csInf (hS_ne m) (by
      rintro η (⟨hη, _⟩ | rfl)
      · exact hη
      · exact hM_cap)
  refine ⟨?_, ?_, ?_⟩
  · intro m
    unfold uniformPairedExcess
    have hpos : (0 : ℝ) ≤ 1 / ((m : ℝ) + 1) := by positivity
    linarith [hsInf_nn m]
  · intro m
    have hlt : sInf ({ η : ℝ | 0 ≤ η ∧ P m η } ∪ {M_cap}) < uniformPairedExcess P M_cap m := by
      unfold uniformPairedExcess
      have hpos : (0 : ℝ) < 1 / ((m : ℝ) + 1) := by positivity
      linarith
    obtain ⟨η, hη_mem, hη_lt⟩ := (csInf_lt_iff (hS_bdd m) (hS_ne m)).mp hlt
    rcases hη_mem with ⟨hη_nn, hη_P⟩ | rfl
    · exact Or.inl ⟨η, hη_nn, hη_lt.le, hη_P⟩
    · exact Or.inr hη_lt.le
  · intro ε hε
    obtain ⟨M₁, hM₁⟩ := hP_ev (ε / 2) (by linarith)
    obtain ⟨M₂, hM₂⟩ := exists_nat_gt (2 / ε)
    refine ⟨max M₁ M₂, fun m hm => ?_⟩
    have hm1 : M₁ ≤ m := le_trans (le_max_left _ _) hm
    have hm2 : M₂ ≤ m := le_trans (le_max_right _ _) hm
    have hinf_le : sInf ({ η : ℝ | 0 ≤ η ∧ P m η } ∪ {M_cap}) ≤ ε / 2 :=
      csInf_le (hS_bdd m) (Or.inl ⟨by linarith, hM₁ m hm1⟩)
    have hm_gt : 2 / ε < (m : ℝ) + 1 := by
      have hcast : (M₂ : ℝ) ≤ (m : ℝ) := Nat.cast_le.mpr hm2
      linarith
    have hinv_le : 1 / ((m : ℝ) + 1) ≤ ε / 2 := by
      have hm_pos : (0 : ℝ) < (m : ℝ) + 1 := by positivity
      rw [div_le_div_iff₀ hm_pos (by norm_num : (0 : ℝ) < 2)]
      have hmul := mul_lt_mul_of_pos_left hm_gt hε
      have hcancel : ε * (2 / ε) = 2 := by field_simp [hε.ne']
      linarith
    unfold uniformPairedExcess
    linarith

/-! ### Part 2: One-Reading-Per-Stage Full-Law Selection & Outer-Measure Slack -/

/-- **Continuity from Above with Arbitrary Slack `a ∈ (0, 1]`:**
If `μ` is a probability measure and `μ (Succ n)ᶜ ≤ ENNReal.ofReal (a / 2)` for every `n : ℕ`
(with `0 ≤ a ≤ 1`), then the infinitely-many-successes event
`S_inf := { ω | ∀ N, ∃ n ≥ N, ω ∈ Succ n }` satisfies `ENNReal.ofReal (1 - a / 2) ≤ μ S_inf`. -/
theorem unbounded_succ_measure_ge_of_pFail_le
    {Ω : Type*} [MeasurableSpace Ω] (μ : MeasureTheory.Measure Ω)
    [MeasureTheory.IsProbabilityMeasure μ]
    (Succ : ℕ → Set Ω) (hSucc_meas : ∀ n, MeasurableSet (Succ n))
    {a : ℝ} (ha0 : 0 ≤ a) (ha1 : a ≤ 1)
    (hfail : ∀ n : ℕ, μ (Succ n)ᶜ ≤ ENNReal.ofReal (a / 2)) :
    ENNReal.ofReal (1 - a / 2) ≤ μ { ω : Ω | ∀ N : ℕ, ∃ n : ℕ, N ≤ n ∧ ω ∈ Succ n } := by
  let T : ℕ → Set Ω := fun N => ⋃ n : ℕ, ⋃ (_ : N ≤ n), Succ n
  have hS_eq : { ω : Ω | ∀ N : ℕ, ∃ n : ℕ, N ≤ n ∧ ω ∈ Succ n } = ⋂ N : ℕ, T N := by
    ext ω
    simp [T]
  have hT_anti : Antitone T := by
    intro N₁ N₂ h12 ω hω
    simp only [T, Set.mem_iUnion] at hω ⊢
    obtain ⟨n, hn, hmem⟩ := hω
    exact ⟨n, h12.trans hn, hmem⟩
  have hT_meas : ∀ N, MeasureTheory.NullMeasurableSet (T N) μ := fun N =>
    (MeasurableSet.iUnion (fun n => MeasurableSet.iUnion (fun _ => hSucc_meas n))).nullMeasurableSet
  have hT_lb : ∀ N : ℕ, ENNReal.ofReal (1 - a / 2) ≤ μ (T N) := by
    intro N
    have hsub : Succ N ⊆ T N := by
      intro ω hω
      simp only [T, Set.mem_iUnion]
      exact ⟨N, le_rfl, hω⟩
    have hle_T : μ (Succ N) ≤ μ (T N) := MeasureTheory.measure_mono hsub
    have hcompl : μ (Succ N)ᶜ ≤ ENNReal.ofReal (a / 2) := hfail N
    have hadd : μ (Succ N) + μ (Succ N)ᶜ = 1 := by
      rw [MeasureTheory.measure_add_measure_compl (hSucc_meas N), MeasureTheory.measure_univ]
    have hsum1 : ENNReal.ofReal (1 - a / 2) + ENNReal.ofReal (a / 2) = 1 := by
      rw [← ENNReal.ofReal_add (by linarith) (by linarith)]
      norm_num
    have hsucc_ge : ENNReal.ofReal (1 - a / 2) ≤ μ (Succ N) := by
      by_contra hlt
      push Not at hlt
      have hsum_lt : μ (Succ N) + μ (Succ N)ᶜ <
          ENNReal.ofReal (1 - a / 2) + ENNReal.ofReal (a / 2) :=
        ENNReal.add_lt_add_of_lt_of_le (by simp) hlt hcompl
      rw [hadd, hsum1] at hsum_lt
      exact lt_irrefl 1 hsum_lt
    exact hsucc_ge.trans hle_T
  rw [hS_eq, hT_anti.measure_iInter hT_meas ⟨0, MeasureTheory.measure_ne_top _ _⟩]
  exact le_iInf hT_lb

/-- **Non-Measurable Outer-Measure Selection:**
If `ENNReal.ofReal (1 - a / 2) ≤ μ S` and the bad subset `{ ω ∈ S | ¬ Good ω }` has outer
measure strictly below `ENNReal.ofReal (1 - a / 2)`, then there exists `ω ∈ S` with `Good ω`. -/
theorem exists_good_sample_of_outer_measure_lt
    {Ω : Type*} [MeasurableSpace Ω] (μ : MeasureTheory.Measure Ω)
    (S : Set Ω) (Good : Ω → Prop) {c : ENNReal}
    (hS : c ≤ μ S)
    (hBad : μ { ω : Ω | ω ∈ S ∧ ¬ Good ω } < c) :
    ∃ ω : Ω, ω ∈ S ∧ Good ω := by
  by_contra hnone
  push Not at hnone
  have hsub : S ⊆ { ω : Ω | ω ∈ S ∧ ¬ Good ω } := fun ω hω => ⟨hω, hnone ω hω⟩
  have hle : c ≤ μ { ω : Ω | ω ∈ S ∧ ¬ Good ω } := hS.trans (MeasureTheory.measure_mono hsub)
  exact not_lt_of_ge hle hBad

/-- **Stage-`j` Prescribed Tolerance Positivity & Paired Error Simplification:**
For `j ≥ 1`, `h_cap > 0`, `K_scale ≥ 1`, `J_order, M_len, A_err, L_j, q_j ≥ 0`, verifies:
1. `0 < stageTau ≤ 1`,
2. `√(12 * L' * (8 * q' * stageTau)) ≤ 1 / j`,
3. `2 * √(48 * L_j * ρ / h_cap) ≤ 1 / j` for `0 ≤ ρ ≤ stageMeshCap`,
4. `2 * √(1 / h_cap) * η ≤ 1 / j` for `0 ≤ η ≤ stageRemCap`. -/
theorem one_reading_stage_budget_bounds
    {h_cap K_scale J_order M_len L_j q_j ρ η : ℝ} {j : ℕ}
    (hj : 1 ≤ j) (hh : 0 < h_cap) (_hK : 1 ≤ K_scale) (_hJ : 0 ≤ J_order) (_hM : 0 ≤ M_len)
    (hL : 0 ≤ L_j) (hq : 0 ≤ q_j)
    (hρ0 : 0 ≤ ρ) (hρ_le : ρ ≤ h_cap / (192 * (1 + L_j) * (j : ℝ) ^ 2))
    (_hη0 : 0 ≤ η) (hη_le : η ≤ Real.sqrt h_cap / (2 * (j : ℝ))) :
    let D := 1 + (2 * K_scale * J_order + 4 * M_len) / h_cap
    let L' := max 1 (Real.sqrt ((4 / h_cap) * L_j ^ 2 + (j : ℝ) ^ 2 * D + 4 * (j : ℝ) * M_len / h_cap))
    let q' := 12 * L_j * q_j / h_cap
    let τ_j := min 1 (1 / (96 * L' * (1 + q') * (j : ℝ) ^ 2))
    0 < τ_j ∧ τ_j ≤ 1 ∧
    Real.sqrt (12 * L' * (8 * q' * τ_j)) ≤ 1 / (j : ℝ) ∧
    2 * Real.sqrt (48 * L_j * ρ / h_cap) ≤ 1 / (j : ℝ) ∧
    2 * Real.sqrt (1 / h_cap) * η ≤ 1 / (j : ℝ) := by
  intro D L' q' τ_j
  have hj_pos : (0 : ℝ) < (j : ℝ) := Nat.cast_pos.mpr (lt_of_lt_of_le Nat.zero_lt_one hj)
  have hL'_ge1 : 1 ≤ L' := le_max_left _ _
  have hL'_pos : 0 < L' := lt_of_lt_of_le zero_lt_one hL'_ge1
  have hq'_nn : 0 ≤ q' := div_nonneg (mul_nonneg (mul_nonneg (by norm_num) hL) hq) hh.le
  have hdenom_pos : 0 < 96 * L' * (1 + q') * (j : ℝ) ^ 2 := by positivity
  have hτ_pos : 0 < τ_j := lt_min zero_lt_one (div_pos zero_lt_one hdenom_pos)
  have hτ_le1 : τ_j ≤ 1 := min_le_left _ _
  have hτ_term : Real.sqrt (12 * L' * (8 * q' * τ_j)) ≤ 1 / (j : ℝ) := by
    have hτ_le_inv : τ_j ≤ 1 / (96 * L' * (1 + q') * (j : ℝ) ^ 2) := min_le_right _ _
    have hprod_le : 12 * L' * (8 * q' * τ_j) ≤ (1 / (j : ℝ)) ^ 2 := by
      have h1 : 12 * L' * (8 * q' * τ_j) = (96 * L' * q') * τ_j := by ring
      rw [h1]
      calc
        (96 * L' * q') * τ_j
            ≤ (96 * L' * (1 + q')) * (1 / (96 * L' * (1 + q') * (j : ℝ) ^ 2)) :=
              mul_le_mul (by nlinarith) hτ_le_inv hτ_pos.le (by positivity)
        _ = (1 / (j : ℝ)) ^ 2 := by field_simp [hL'_pos.ne', (by linarith : (0 : ℝ) < 1 + q').ne', hj_pos.ne']
    calc
      Real.sqrt (12 * L' * (8 * q' * τ_j))
          ≤ Real.sqrt ((1 / (j : ℝ)) ^ 2) := Real.sqrt_le_sqrt hprod_le
      _ = 1 / (j : ℝ) := Real.sqrt_sq (by positivity)
  have hmesh_term : 2 * Real.sqrt (48 * L_j * ρ / h_cap) ≤ 1 / (j : ℝ) := by
    have hrad : 48 * L_j * ρ / h_cap ≤ (1 / (2 * (j : ℝ))) ^ 2 := by
      have h1L : 0 < 1 + L_j := by linarith
      calc
        48 * L_j * ρ / h_cap
            = (48 * L_j / h_cap) * ρ := by ring
        _ ≤ (48 * (1 + L_j) / h_cap) * (h_cap / (192 * (1 + L_j) * (j : ℝ) ^ 2)) :=
            mul_le_mul (div_le_div_of_nonneg_right (by linarith) hh.le) hρ_le hρ0 (by positivity)
        _ = (1 / (2 * (j : ℝ))) ^ 2 := by field_simp [hh.ne', h1L.ne', hj_pos.ne']; ring
    have hsq : Real.sqrt (48 * L_j * ρ / h_cap) ≤ 1 / (2 * (j : ℝ)) := by
      calc
        Real.sqrt (48 * L_j * ρ / h_cap)
            ≤ Real.sqrt ((1 / (2 * (j : ℝ))) ^ 2) := Real.sqrt_le_sqrt hrad
        _ = 1 / (2 * (j : ℝ)) := Real.sqrt_sq (by positivity)
    have h2 : 2 * (1 / (2 * (j : ℝ))) = 1 / (j : ℝ) := by field_simp [hj_pos.ne']
    linarith
  have hrem_term : 2 * Real.sqrt (1 / h_cap) * η ≤ 1 / (j : ℝ) := by
    have hsqrt_inv : Real.sqrt (1 / h_cap) * Real.sqrt h_cap = 1 := by
      rw [← Real.sqrt_mul (by positivity : (0 : ℝ) ≤ 1 / h_cap), one_div_mul_cancel hh.ne',
        Real.sqrt_one]
    calc
      2 * Real.sqrt (1 / h_cap) * η
          ≤ 2 * Real.sqrt (1 / h_cap) * (Real.sqrt h_cap / (2 * (j : ℝ))) :=
            mul_le_mul_of_nonneg_left hη_le (by positivity)
      _ = (Real.sqrt (1 / h_cap) * Real.sqrt h_cap) / (j : ℝ) := by ring
      _ = 1 / (j : ℝ) := by rw [hsqrt_inv]
  exact ⟨hτ_pos, hτ_le1, hτ_term, hmesh_term, hrem_term⟩

/-- **Diagonal Stage Staircase Selection (`j(m) → ∞`):**
Given any family of eventual stage witnesses `∀ j ≥ 1, ∃ M_j, ∀ m ≥ M_j, StageGood m j`,
produces a stage function `jStage : ℕ → ℕ` and threshold `M₁ : ℕ` such that:
1. for every `m ≥ M₁`, `1 ≤ jStage m` and `StageGood m (jStage m)`;
2. for every `J ≥ 1`, there exists `M : ℕ` such that `J ≤ jStage m` for all `m ≥ M`! -/
theorem diagonal_stage_selection
    (StageGood : ℕ → ℕ → Prop)
    (hstage : ∀ j : ℕ, 1 ≤ j → ∃ M : ℕ, ∀ m : ℕ, M ≤ m → StageGood m j) :
    ∃ (M₁ : ℕ) (jStage : ℕ → ℕ),
      (∀ m : ℕ, M₁ ≤ m → 1 ≤ jStage m ∧ StageGood m (jStage m)) ∧
      (∀ J : ℕ, ∃ M : ℕ, ∀ m : ℕ, M ≤ m → J ≤ jStage m) := by
  let M0 : ℕ → ℕ := fun r => Classical.choose (hstage (r + 1) (Nat.succ_pos r))
  have hM0_spec : ∀ r m : ℕ, M0 r ≤ m → StageGood m (r + 1) :=
    fun r => Classical.choose_spec (hstage (r + 1) (Nat.succ_pos r))
  let M_mono : ℕ → ℕ := Nat.rec (M0 0) (fun r prev => max (prev + 1) (M0 (r + 1)))
  have hM_mono_ge : ∀ r : ℕ, M0 r ≤ M_mono r := by
    intro r
    cases r with
    | zero => exact le_rfl
    | succ r => exact le_max_right _ _
  have hM_mono_strict : StrictMono M_mono := by
    refine strictMono_nat_of_lt_succ fun r => ?_
    have : M_mono r + 1 ≤ M_mono (r + 1) := le_max_left _ _
    omega
  have hM_mono_id : ∀ r : ℕ, r ≤ M_mono r := hM_mono_strict.id_le
  have hexists_gt : ∀ m : ℕ, ∃ r : ℕ, m < M_mono r := fun m =>
    ⟨m + 1, Nat.lt_of_lt_of_le (Nat.lt_succ_self m) (hM_mono_id (m + 1))⟩
  let firstGt : ℕ → ℕ := fun m =>
    @Nat.find (fun r => m < M_mono r) (fun r => Nat.decLt m (M_mono r)) (hexists_gt m)
  let rStage : ℕ → ℕ := fun m => firstGt m - 1
  have hrStage_spec : ∀ m : ℕ, M_mono 0 ≤ m →
      M_mono (rStage m) ≤ m ∧ m < M_mono (rStage m + 1) := by
    intro m hm0
    have hgt : m < M_mono (firstGt m) :=
      @Nat.find_spec (fun r => m < M_mono r) (fun r => Nat.decLt m (M_mono r)) (hexists_gt m)
    have hpos : 0 < firstGt m := by
      by_contra h0
      have hfg0 : firstGt m = 0 := Nat.eq_zero_of_not_pos h0
      rw [hfg0] at hgt
      omega
    have hpred_lt : firstGt m - 1 < firstGt m := Nat.sub_lt hpos Nat.zero_lt_one
    have hnot_gt : ¬ (m < M_mono (firstGt m - 1)) :=
      @Nat.find_min (fun r => m < M_mono r) (fun r => Nat.decLt m (M_mono r)) (hexists_gt m) _ hpred_lt
    have hsucc : rStage m + 1 = firstGt m := Nat.sub_add_cancel hpos
    exact ⟨Nat.le_of_not_lt hnot_gt, by rwa [hsucc]⟩
  refine ⟨M_mono 0, fun m => rStage m + 1, ?_, ?_⟩
  · intro m hm0
    refine ⟨Nat.succ_pos _, hM0_spec (rStage m) m ?_⟩
    exact (hM_mono_ge (rStage m)).trans (hrStage_spec m hm0).1
  · intro J
    refine ⟨M_mono J, fun m hm => ?_⟩
    have hm0 : M_mono 0 ≤ m := (hM_mono_strict.monotone (Nat.zero_le J)).trans hm
    have hlt := (hrStage_spec m hm0).2
    by_contra hnot
    dsimp only at hnot
    have hle_succ : rStage m + 1 ≤ J := by omega
    have hmono := hM_mono_strict.monotone hle_succ
    omega

/-- **Limiting Size Equality from Vanishing Sequence Discrepancy & Cluster Approximation:**
If `|lenA m - lenB m| → 0` and `(lenA m, lenB m)` simultaneously cluster arbitrarily close to
`(valA, valB)` for arbitrarily large `m`, then `valA = valB`. -/
theorem eq_of_vanishing_diff_and_cluster
    {lenA lenB : ℕ → ℝ} {valA valB : ℝ}
    (hdiff : ∀ ε : ℝ, 0 < ε → ∃ M : ℕ, ∀ m : ℕ, M ≤ m → |lenA m - lenB m| ≤ ε)
    (hcluster : ∀ (ε : ℝ) (M : ℕ), 0 < ε →
      ∃ m : ℕ, M ≤ m ∧ |lenA m - valA| ≤ ε ∧ |lenB m - valB| ≤ ε) :
    valA = valB := by
  by_contra hne
  have hpos : 0 < |valA - valB| := abs_pos.mpr (sub_ne_zero.mpr hne)
  set ε : ℝ := |valA - valB| / 4
  have hε : 0 < ε := by dsimp [ε]; linarith
  obtain ⟨M, hM⟩ := hdiff ε hε
  obtain ⟨m, hm, hA, hB⟩ := hcluster ε M hε
  have hAB : |lenA m - lenB m| ≤ ε := hM m hm
  have htri : |valA - valB| ≤ |valA - lenA m| + |lenA m - lenB m| + |lenB m - valB| := by
    have h1 := abs_sub_le valA (lenA m) valB
    have h2 := abs_sub_le (lenA m) (lenB m) valB
    linarith
  rw [abs_sub_comm valA (lenA m)] at htri
  have hε_eq : ε = |valA - valB| / 4 := rfl
  linarith

/-! ### Part 3: Realization-Cutoff Level Selection & Raw Physical Window RMS Extraction -/

/-- **Cutoff Level Selection + Mean-Square Window Extraction:**
Selects `n ≥ N₀` via `hinf N₀` and extracts a surviving positive-weight phase `φ` from mean-square
window bounds `≤ (3/2) * ε_win^2` (equivalently RMS `≤ √(3/2) * ε_win`) for ANY accuracy
`0 < ε_win ≤ ξ`. -/
theorem realization_cutoff_to_surviving_phase
    {Ω : Type*} {Φ FIdx : ℕ → Type*}
    [∀ n, Fintype (Φ n)] [∀ n, Fintype (FIdx n)]
    (wPhase : ∀ n, Ω → Φ n → ℝ)
    (disc testEval : ∀ n, Ω → Φ n → Fin 2 → FIdx n → ℝ)
    (testTarget : ∀ n, Φ n → FIdx n → ℝ)
    (P_f R_f : ∀ n, FIdx n → ℝ)
    (hw_nonneg : ∀ n ω φ, 0 ≤ wPhase n ω φ)
    (hw_sum : ∀ n ω, ∑ φ : Φ n, wPhase n ω φ = 1)
    (hdisc_nonneg : ∀ n ω φ ι f, 0 ≤ disc n ω φ ι f)
    (hP_pos : ∀ n f, 0 < P_f n f)
    (hR_pos : ∀ n f, 0 < R_f n f)
    {ω : Ω} {τ ξ ε_win : ℝ} {N₀ : ℕ}
    (hτ_le : τ ≤ 1)
    (hε_pos : 0 < ε_win) (hε_le : ε_win ≤ ξ)
    (hinf : ∀ N : ℕ, ∃ n : ℕ, N ≤ n ∧
      ω ∈ windowSucc (wPhase n) (disc n) (testEval n) (testTarget n) (P_f n) (R_f n) τ)
    (hcutoff : ∀ n : ℕ, N₀ ≤ n →
      ω ∈ windowSucc (wPhase n) (disc n) (testEval n) (testTarget n) (P_f n) (R_f n) τ →
      ∃ (winErr₁ winErr₂ : Φ n → ℝ),
        (∀ φ, 0 ≤ winErr₁ φ) ∧ (∀ φ, 0 ≤ winErr₂ φ) ∧
        (∑ φ : Φ n, wPhase n ω φ * (winErr₁ φ) ^ 2 ≤ (3 : ℝ) / 2 * ε_win ^ 2) ∧
        (∑ φ : Φ n, wPhase n ω φ * (winErr₂ φ) ^ 2 ≤ (3 : ℝ) / 2 * ε_win ^ 2)) :
    ∃ (n : ℕ) (winErr₁ winErr₂ : Φ n → ℝ) (φ : Φ n),
      N₀ ≤ n ∧
      ω ∈ windowSucc (wPhase n) (disc n) (testEval n) (testTarget n) (P_f n) (R_f n) τ ∧
      0 < wPhase n ω φ ∧
      0 ≤ winErr₁ φ ∧ winErr₁ φ ≤ 2 * ε_win ∧ winErr₁ φ ≤ 2 * ξ ∧
      0 ≤ winErr₂ φ ∧ winErr₂ φ ≤ 2 * ε_win ∧ winErr₂ φ ≤ 2 * ξ ∧
      (∀ (ι : Fin 2) (f : FIdx n),
        disc n ω φ ι f < 1 ∧
        |testEval n ω φ ι f - testTarget n φ f| ≤ R_f n f * (τ / P_f n f)) := by
  obtain ⟨n, hn_ge, hω_succ⟩ := hinf N₀
  obtain ⟨winErr₁, winErr₂, herr1_nn, herr2_nn, hrms1, hrms2⟩ := hcutoff n hn_ge hω_succ
  obtain ⟨φ, hφ_pos, hφ_e1, hφ_e2, hφ_tests⟩ :=
    surviving_good_phase_of_two_window_rms
      (wPhase n) (hw_nonneg n) (hw_sum n)
      (disc n) (testEval n) (testTarget n) (P_f n) (R_f n)
      (hdisc_nonneg n) (hP_pos n) (hR_pos n)
      hτ_le hε_pos hω_succ winErr₁ winErr₂ herr1_nn herr2_nn hrms1 hrms2
  exact ⟨n, winErr₁, winErr₂, φ, hn_ge, hω_succ, hφ_pos,
    herr1_nn φ, hφ_e1, by linarith,
    herr2_nn φ, hφ_e2, by linarith, hφ_tests⟩

/-! ### Part 4: Growing-Stage `j ≥ 3` Clipped Aggregate Cost Markov & Mesh-Gap Bounds -/

/-- Stage-`j` clipped aggregate phase cost `min 1 (4 * j^2 * avgPhaseCost ω)` (`v1` Section 4.3). -/
noncomputable def stageClippedCost {Ω Φ FIdx : Type*} [Fintype Φ] [Fintype FIdx]
    (j : ℕ)
    (wPhase : Ω → Φ → ℝ)
    (disc testEval : Ω → Φ → Fin 2 → FIdx → ℝ)
    (testTarget : Φ → FIdx → ℝ)
    (P_f R_f : FIdx → ℝ) (ω : Ω) : ℝ :=
  min 1 (4 * (j : ℝ) ^ 2 * avgPhaseCost wPhase disc testEval testTarget P_f R_f ω)

/-- Measurability of the stage-`j` clipped aggregate phase cost. -/
theorem measurable_stageClippedCost {Ω Φ FIdx : Type*} [MeasurableSpace Ω]
    [Fintype Φ] [Fintype FIdx]
    (j : ℕ)
    (wPhase : Ω → Φ → ℝ)
    (disc testEval : Ω → Φ → Fin 2 → FIdx → ℝ)
    (testTarget : Φ → FIdx → ℝ)
    (P_f R_f : FIdx → ℝ)
    (hw_meas : ∀ φ, Measurable (fun ω => wPhase ω φ))
    (hdisc_meas : ∀ φ ι f, Measurable (fun ω => disc ω φ ι f))
    (heval_meas : ∀ φ ι f, Measurable (fun ω => testEval ω φ ι f)) :
    Measurable (stageClippedCost j wPhase disc testEval testTarget P_f R_f) :=
  measurable_const.min
    (measurable_const.mul
      (measurable_avgPhaseCost wPhase disc testEval testTarget P_f R_f hw_meas hdisc_meas heval_meas))

/-- **Full-Law Markov Bound for Stage-`j` Clipped Aggregate Cost (`j ≥ 1`):**
`μ { ω | τ ≤ min 1 (4 * j^2 * avgPhaseCost ω) } ≤ ENNReal.ofReal ((8 * j^2 * |FIdx| * P_max / τ) * singleBound)`. -/
theorem stage_clipped_cost_markov_le
    {Ω Φ FIdx : Type*} [MeasurableSpace Ω] [Fintype Φ] [Fintype FIdx]
    (μ : MeasureTheory.Measure Ω)
    (j : ℕ) (hj : 1 ≤ j)
    (wPhase : Ω → Φ → ℝ)
    (hw_nonneg : ∀ ω φ, 0 ≤ wPhase ω φ)
    (disc testEval : Ω → Φ → Fin 2 → FIdx → ℝ)
    (testTarget : Φ → FIdx → ℝ)
    (P_f R_f : FIdx → ℝ)
    (hdisc_nonneg : ∀ ω φ ι f, 0 ≤ disc ω φ ι f)
    (hR_pos : ∀ f, 0 < R_f f)
    (hw_meas : ∀ φ, Measurable (fun ω => wPhase ω φ))
    (hdisc_meas : ∀ φ ι f, Measurable (fun ω => disc ω φ ι f))
    (heval_meas : ∀ φ ι f, Measurable (fun ω => testEval ω φ ι f))
    {τ P_max singleBound : ℝ}
    (hτ_pos : 0 < τ) (hP_max_ge : 1 ≤ P_max) (hP_le : ∀ f, P_f f ≤ P_max)
    (hsingle : ∀ (ι : Fin 2) (f : FIdx),
      (∫⁻ ω, ENNReal.ofReal (∑ φ : Φ, wPhase ω φ *
        (disc ω φ ι f + |testEval ω φ ι f - testTarget φ f| / R_f f)) ∂μ) ≤
        ENNReal.ofReal singleBound) :
    μ { ω : Ω | τ ≤ stageClippedCost j wPhase disc testEval testTarget P_f R_f ω } ≤
      ENNReal.ofReal ((8 * (j : ℝ) ^ 2 * (Fintype.card FIdx : ℝ) * P_max / τ) * singleBound) := by
  have hj_pos : (0 : ℝ) < (j : ℝ) := Nat.cast_pos.mpr (lt_of_lt_of_le Nat.zero_lt_one hj)
  have hj2_pos : (0 : ℝ) < (j : ℝ) ^ 2 := sq_pos_of_pos hj_pos
  have hτ'_pos : 0 < τ / (j : ℝ) ^ 2 := div_pos hτ_pos hj2_pos
  have hsub :
      { ω : Ω | τ ≤ stageClippedCost j wPhase disc testEval testTarget P_f R_f ω } ⊆
        (windowSucc wPhase disc testEval testTarget P_f R_f (τ / (j : ℝ) ^ 2))ᶜ := by
    intro ω hω
    change ¬ boundedPhaseCost wPhase disc testEval testTarget P_f R_f ω < τ / (j : ℝ) ^ 2
    rw [not_lt]
    have h1 : τ ≤ 1 := le_trans hω (min_le_left _ _)
    have h2 : τ ≤ 4 * (j : ℝ) ^ 2 * avgPhaseCost wPhase disc testEval testTarget P_f R_f ω :=
      le_trans hω (min_le_right _ _)
    have hj2_ge1 : (1 : ℝ) ≤ (j : ℝ) ^ 2 := by
      have hj1 : (1 : ℝ) ≤ (j : ℝ) := Nat.one_le_cast.mpr hj
      nlinarith
    refine le_min ?_ ?_
    · exact (div_le_one hj2_pos).mpr (le_trans h1 hj2_ge1)
    · rw [div_le_iff₀ hj2_pos]
      linarith
  have hmk := windowSucc_compl_measure_le μ wPhase hw_nonneg disc testEval testTarget P_f R_f
    hdisc_nonneg hR_pos hw_meas hdisc_meas heval_meas hτ'_pos hP_max_ge hP_le hsingle
  have heq :
      (8 * (Fintype.card FIdx : ℝ) * P_max / (τ / (j : ℝ) ^ 2)) * singleBound =
        (8 * (j : ℝ) ^ 2 * (Fintype.card FIdx : ℝ) * P_max / τ) * singleBound := by
    field_simp [hτ_pos.ne', hj2_pos.ne']
  rw [heq] at hmk
  exact (MeasureTheory.measure_mono hsub).trans hmk

/-- **Growing-Stage `j ≥ 3` Surviving-Phase Tightened Test & Mesh-Gap Bound:**
If `stageClippedCost j ... ω < τ ≤ 1` with `j ≥ 3` and two window errors satisfy
`∑ w φ * (winErrᵢ φ)^2 ≤ (3/2) * ε_win^2` (`ε_win > 0`), then there exists a positive-weight
phase `φ` where BOTH `winErrᵢ φ ≤ 2 * ε_win`, ALL tests pass at tightened tolerance `τ / j^2`,
and any 4-test linear combination with `|c_r| ≤ P_f (f r) * q_star / R_f (f r)` is bounded by
`8 * q_star * τ / j^2 ≤ q_star * τ`! -/
theorem stage_clipped_cost_surviving_phase_gap_le
    {Ω Φ FIdx : Type*} [Fintype Φ] [Fintype FIdx]
    (j : ℕ) (hj : 3 ≤ j)
    (wPhase : Ω → Φ → ℝ)
    (hw_nonneg : ∀ ω φ, 0 ≤ wPhase ω φ)
    (hw_sum : ∀ ω, ∑ φ : Φ, wPhase ω φ = 1)
    (disc testEval : Ω → Φ → Fin 2 → FIdx → ℝ)
    (testTarget : Φ → FIdx → ℝ)
    (P_f R_f : FIdx → ℝ)
    (hdisc_nonneg : ∀ ω φ ι f, 0 ≤ disc ω φ ι f)
    (hP_pos : ∀ f, 0 < P_f f)
    (hR_pos : ∀ f, 0 < R_f f)
    {ω : Ω}
    {τ ε_win : ℝ} (_hτ_pos : 0 < τ) (hτ_le : τ ≤ 1) (hε_pos : 0 < ε_win)
    (hcost : stageClippedCost j wPhase disc testEval testTarget P_f R_f ω < τ)
    (winErr₁ winErr₂ : Φ → ℝ)
    (herr1_nn : ∀ φ, 0 ≤ winErr₁ φ) (herr2_nn : ∀ φ, 0 ≤ winErr₂ φ)
    (hrms1 : ∑ φ : Φ, wPhase ω φ * (winErr₁ φ) ^ 2 ≤ (3 : ℝ) / 2 * ε_win ^ 2)
    (hrms2 : ∑ φ : Φ, wPhase ω φ * (winErr₂ φ) ^ 2 ≤ (3 : ℝ) / 2 * ε_win ^ 2) :
    ∃ φ : Φ,
      0 < wPhase ω φ ∧
      winErr₁ φ ≤ 2 * ε_win ∧
      winErr₂ φ ≤ 2 * ε_win ∧
      (∀ (ι : Fin 2) (f : FIdx),
        disc ω φ ι f < 1 ∧
        |testEval ω φ ι f - testTarget φ f| ≤ R_f f * ((τ / (j : ℝ) ^ 2) / P_f f)) ∧
      (∀ (q_star : ℝ) (f : Fin 4 → FIdx) (c : Fin 4 → ℝ),
        0 ≤ q_star →
        (∀ r : Fin 4, |c r| ≤ P_f (f r) * q_star / R_f (f r)) →
        ∑ r : Fin 4, |c r| * |testEval ω φ 0 (f r) - testEval ω φ 1 (f r)| ≤ q_star * τ) := by
  have hj3 : (3 : ℝ) ≤ (j : ℝ) := Nat.ofNat_le_cast.mpr hj
  have hj2_ge9 : (9 : ℝ) ≤ (j : ℝ) ^ 2 := by nlinarith
  have hj2_pos : (0 : ℝ) < (j : ℝ) ^ 2 := by linarith
  have hτ'_le : τ / (j : ℝ) ^ 2 ≤ 1 := (div_le_one hj2_pos).mpr (by linarith)
  have hT_lt : 4 * (j : ℝ) ^ 2 * avgPhaseCost wPhase disc testEval testTarget P_f R_f ω < τ := by
    unfold stageClippedCost at hcost
    by_contra hge
    push Not at hge
    have hmin_ge : τ ≤ min 1 (4 * (j : ℝ) ^ 2 * avgPhaseCost wPhase disc testEval testTarget P_f R_f ω) :=
      le_min hτ_le hge
    linarith
  have hω_succ : ω ∈ windowSucc wPhase disc testEval testTarget P_f R_f (τ / (j : ℝ) ^ 2) := by
    show boundedPhaseCost wPhase disc testEval testTarget P_f R_f ω < τ / (j : ℝ) ^ 2
    unfold boundedPhaseCost
    have h4T_lt : 4 * avgPhaseCost wPhase disc testEval testTarget P_f R_f ω < τ / (j : ℝ) ^ 2 := by
      rw [lt_div_iff₀ hj2_pos]
      linarith
    exact lt_of_le_of_lt (min_le_right _ _) h4T_lt
  obtain ⟨φ, hφ_pos, hφ_e1, hφ_e2, hφ_tests⟩ :=
    surviving_good_phase_of_two_window_rms
      wPhase hw_nonneg hw_sum disc testEval testTarget P_f R_f
      hdisc_nonneg hP_pos hR_pos hτ'_le hε_pos hω_succ
      winErr₁ winErr₂ herr1_nn herr2_nn hrms1 hrms2
  refine ⟨φ, hφ_pos, hφ_e1, hφ_e2, hφ_tests, ?_⟩
  intro q_star f c hq_nn hc_le
  have hterm : ∀ r : Fin 4,
      |c r| * |testEval ω φ 0 (f r) - testEval ω φ 1 (f r)| ≤
        2 * q_star * (τ / (j : ℝ) ^ 2) := by
    intro r
    have hPf := hP_pos (f r)
    have hRf := hR_pos (f r)
    have h0 := (hφ_tests 0 (f r)).2
    have h1 := (hφ_tests 1 (f r)).2
    have hdiff :
        |testEval ω φ 0 (f r) - testEval ω φ 1 (f r)| ≤
          2 * (R_f (f r) * ((τ / (j : ℝ) ^ 2) / P_f (f r))) := by
      have htri :
          |testEval ω φ 0 (f r) - testEval ω φ 1 (f r)| ≤
            |testEval ω φ 0 (f r) - testTarget φ (f r)| +
            |testTarget φ (f r) - testEval ω φ 1 (f r)| := by
        have heq :
            testEval ω φ 0 (f r) - testEval ω φ 1 (f r) =
              (testEval ω φ 0 (f r) - testTarget φ (f r)) +
              (testTarget φ (f r) - testEval ω φ 1 (f r)) := by ring
        rw [heq]; exact abs_add_le _ _
      rw [abs_sub_comm (testTarget φ (f r))] at htri
      linarith
    calc
      |c r| * |testEval ω φ 0 (f r) - testEval ω φ 1 (f r)|
          ≤ (P_f (f r) * q_star / R_f (f r)) *
              (2 * (R_f (f r) * ((τ / (j : ℝ) ^ 2) / P_f (f r)))) :=
            mul_le_mul (hc_le r) hdiff (abs_nonneg _)
              (div_nonneg (mul_nonneg hPf.le hq_nn) hRf.le)
      _ = 2 * q_star * (τ / (j : ℝ) ^ 2) := by field_simp [hPf.ne', hRf.ne']
  have hsum :
      ∑ r : Fin 4, |c r| * |testEval ω φ 0 (f r) - testEval ω φ 1 (f r)| ≤
        8 * q_star * (τ / (j : ℝ) ^ 2) := by
    calc
      ∑ r : Fin 4, |c r| * |testEval ω φ 0 (f r) - testEval ω φ 1 (f r)|
          ≤ ∑ _r : Fin 4, (2 * q_star * (τ / (j : ℝ) ^ 2)) :=
            Finset.sum_le_sum fun r _ => hterm r
      _ = 8 * q_star * (τ / (j : ℝ) ^ 2) := by simp; ring
  have h8_le : 8 * q_star * (τ / (j : ℝ) ^ 2) ≤ q_star * τ := by
    have hfrac : 8 * (τ / (j : ℝ) ^ 2) ≤ τ := by
      have : 8 * (τ / (j : ℝ) ^ 2) = (8 * τ) / (j : ℝ) ^ 2 := by ring
      rw [this, div_le_iff₀ hj2_pos]
      nlinarith
    nlinarith
  exact hsum.trans h8_le

end IntegralMTBrauer
