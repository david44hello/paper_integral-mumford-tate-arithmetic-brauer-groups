-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import IntegralMTBrauer.Defs.C97Interfaces
public import IntegralMTBrauer.C97.C97_TorusQuotient
public import IntegralMTBrauer.C97.C97_QuotientSeparation
public import Mathlib.Order.Filter.Ultrafilter.Basic
import IntegralMTBrauer.Proofs.P1_RadiusAndMixed
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity

@[expose] public section

namespace IntegralMTBrauer

/-! ## C97 Bridge (Lemma 5.1 — Pre-Quotient Source-Marker Grading Law)

Proves the pre-quotient source-marker transfer theorems backing `PreQuotientSourceMarkerGrading`
(defined in `Defs/C97Interfaces.lean` with zero proof imports) for `v1` lines 2046–2089:
- `pushforward_hot_of_pre_quotient_source_marker` (source conditional-entropy proximity),
- `pushforward_hot_of_source_distance_to_box` (`v1` 1462–1474, 893–903, 2061–2089: direct
  fixed-section signal-distance contraction at the source without reversing the reading inequality),
- `pushforward_hot_of_ultrafilter_joint_tail_deficit` and
  `pushforward_hot_of_source_distance_and_tail_deficit` (`v1` 1270–1284: eliminates BOTH ordinary
  convergence assumptions `hPushforward_tendsto` and `hH_logCard_tendsto` in favor of a single
  tail-deficit comparison `∃ m ≥ M, D ≤ c_m - g_m + ε`),
- `tail_deficit_of_ultrafilter_tendsto` and `alternating_kernel_ultrafilter_tail_deficit_no_ordinary_limit`
  (deriving the tail-deficit comparison from any nonprincipal `Ultrafilter ℕ`, including on
  alternating zero/whole kernels where no ordinary `Filter.atTop` limit exists),
- `pushforward_hot_of_ultrafilter_quotient_grading` (`v1` 1270–1284, 2046–2089: eliminates
  abstract `physGrade` and one-sided arbitrarily late state-grade bounds via a common-ultrafilter
  representative quotient-grading structure with nonexpansive `gradeQuot`, Lipschitz `quotLen`,
  exact `U_col`-ultralimit wire size `quotRep`, and universal wire domination
  `∀ Z, W.Arrow q J Z → W.le R Z`, evaluated at `Z = q_! J` via `W.arrow_pushforward_proj`),
- `nonhot_pushforward_fails_source_box_condH` (diagnostic contrapositive).

Honest scope caveat: an abstract existential `PreQuotientSourceMarkerGrading` does NOT by itself
establish physical realization; genuinely linking the real marker state, its quotients, and the
physical grading on `H = ker(q)^⊥` remains a substantive physical input. -/

/-- **Main Pre-Quotient Source-Marker Pushforward Hotness Theorem (`v1` 2046–2089):**
Given:
- a pre-quotient source-marker grading system `pg` on the source object `AU`,
- a source state `prodMarker : W.State AU` whose reading `pg.sourceRead prodMarker m` on the full
  torus `L_m` is information-theoretically equivalent to `torusBoxIdx (L₀ m) (Q m)` at scale
  `rScale m` (stated purely at the source `AU`, independent of `G`, `q`, `H`!),
- ANY quotient object `G : W.Obj`, wire morphism `q : W.Hom AU G`, and annihilator subgroup
  family `H` such that:
  1. `pg.quotGrade m (H m) (σ m) (pg.sourceRead prodMarker m) → W.size (W.pushforward q prodMarker)`,
  2. eventual separation `L₀ m < torusDist h 0` for `h ∈ H m \ {0}`,
  3. `rScale m → ∞` (eventually positive), and
  4. `Real.log |H m| / rScale m → W.logCard G`,
we conclude **`W.pushforward q prodMarker = W.hot G`**! -/
theorem pushforward_hot_of_pre_quotient_source_marker
    {W : WireOrderSystem} {AU G : W.Obj} {d : ℕ}
    {L₀ Q : ℕ → ℕ} {hL₀ : ∀ m, 0 < L₀ m} {hQ : ∀ m, 0 < Q m}
    {rScale : ℕ → ℝ}
    (pg : PreQuotientSourceMarkerGrading W AU d L₀ Q hL₀ hQ rScale)
    (prodMarker : W.State AU)
    (hSourceBox_condH₁ :
      Filter.Tendsto
        (fun m =>
          let _ : NeZero (Q m) := ⟨(hQ m).ne'⟩
          let _ : NeZero (Q m * L₀ m) := ⟨(Nat.mul_pos (hQ m) (hL₀ m)).ne'⟩
          let _ := pg.instFinAlpha prodMarker m
          let _ := pg.instDecAlpha prodMarker m
          condH (pg.sourceRead prodMarker m) (torusBoxIdx (k := 2 * d) (L₀ m) (Q m)) / rScale m)
        Filter.atTop (nhds 0))
    (hSourceBox_condH₂ :
      Filter.Tendsto
        (fun m =>
          let _ : NeZero (Q m) := ⟨(hQ m).ne'⟩
          let _ : NeZero (Q m * L₀ m) := ⟨(Nat.mul_pos (hQ m) (hL₀ m)).ne'⟩
          let _ := pg.instFinAlpha prodMarker m
          let _ := pg.instDecAlpha prodMarker m
          condH (torusBoxIdx (k := 2 * d) (L₀ m) (Q m)) (pg.sourceRead prodMarker m) / rScale m)
        Filter.atTop (nhds 0))
    (q : W.Hom AU G)
    (H : ∀ m, AddSubgroup (Fin (2 * d) → ZMod (Q m * L₀ m)))
    (hPushforward_tendsto :
      ∀ (σ : ∀ m, ((Fin (2 * d) → ZMod (Q m * L₀ m)) ⧸ H m) → (Fin (2 * d) → ZMod (Q m * L₀ m))),
        (∀ m z, QuotientAddGroup.mk (s := H m) (σ m z) = z) →
        Filter.Tendsto
          (fun m =>
            let _ := pg.instFinAlpha prodMarker m
            let _ := pg.instDecAlpha prodMarker m
            pg.quotGrade m (H m) (σ m) (pg.sourceRead prodMarker m))
          Filter.atTop (nhds (W.size (W.pushforward q prodMarker))))
    (hH_sep_eventually : ∃ m₁ : ℕ, ∀ m : ℕ, m₁ ≤ m → ∀ h ∈ H m, h ≠ 0 → L₀ m < torusDist h 0)
    (hrScale_pos_eventually : ∃ m₂ : ℕ, ∀ m : ℕ, m₂ ≤ m → 0 < rScale m)
    (hrScale_tendsto : ∀ R : ℝ, ∃ m₀ : ℕ, ∀ m, m₀ ≤ m → R ≤ rScale m)
    (hH_logCard_tendsto :
      Filter.Tendsto
        (fun m => subgroupLogCardRatio (Nat.mul_pos (hQ m) (hL₀ m)) (H m) (rScale m))
        Filter.atTop (nhds (W.logCard G))) :
    W.pushforward q prodMarker = W.hot G := by
  -- Bind canonical section sequence `sec m` and normalized cardinality `hcard m` ONCE!
  let sec := fun m => constructTorusSectionReading (hL₀ m) (hQ m) (H m)
  let σ : ∀ m, ((Fin (2 * d) → ZMod (Q m * L₀ m)) ⧸ H m) → (Fin (2 * d) → ZMod (Q m * L₀ m)) :=
    fun m => (sec m).σ
  have hσ_mk : ∀ m z, QuotientAddGroup.mk (s := H m) (σ m z) = z := fun m => (sec m).hσ_mk
  let hcard : ℕ → ℝ :=
    fun m => subgroupLogCardRatio (Nat.mul_pos (hQ m) (hL₀ m)) (H m) (rScale m)
  let gMarker : ℕ → ℝ := fun m =>
    let _ := pg.instFinAlpha prodMarker m
    let _ := pg.instDecAlpha prodMarker m
    pg.quotGrade m (H m) (σ m) (pg.sourceRead prodMarker m)
  let eps_box : ℕ → ℝ := fun m =>
    let _ : NeZero (Q m) := ⟨(hQ m).ne'⟩
    let _ : NeZero (Q m * L₀ m) := ⟨(Nat.mul_pos (hQ m) (hL₀ m)).ne'⟩
    let _ := pg.instFinAlpha prodMarker m
    let _ := pg.instDecAlpha prodMarker m
    pg.C_conv * (pg.C_read *
      (Real.sqrt (condH (pg.sourceRead prodMarker m) (torusBoxIdx (k := 2 * d) (L₀ m) (Q m)) / rScale m) +
       Real.sqrt (condH (torusBoxIdx (k := 2 * d) (L₀ m) (Q m)) (pg.sourceRead prodMarker m) / rScale m)))
  have heps_box_tendsto : Filter.Tendsto eps_box Filter.atTop (nhds 0) := by
    have hs1 : Filter.Tendsto
        (fun m =>
          let _ : NeZero (Q m) := ⟨(hQ m).ne'⟩
          let _ : NeZero (Q m * L₀ m) := ⟨(Nat.mul_pos (hQ m) (hL₀ m)).ne'⟩
          let _ := pg.instFinAlpha prodMarker m
          let _ := pg.instDecAlpha prodMarker m
          Real.sqrt (condH (pg.sourceRead prodMarker m) (torusBoxIdx (k := 2 * d) (L₀ m) (Q m)) / rScale m))
        Filter.atTop (nhds 0) := by
      have h0 := (Real.continuous_sqrt.tendsto 0).comp hSourceBox_condH₁
      rw [Real.sqrt_zero] at h0
      exact h0
    have hs2 : Filter.Tendsto
        (fun m =>
          let _ : NeZero (Q m) := ⟨(hQ m).ne'⟩
          let _ : NeZero (Q m * L₀ m) := ⟨(Nat.mul_pos (hQ m) (hL₀ m)).ne'⟩
          let _ := pg.instFinAlpha prodMarker m
          let _ := pg.instDecAlpha prodMarker m
          Real.sqrt (condH (torusBoxIdx (k := 2 * d) (L₀ m) (Q m)) (pg.sourceRead prodMarker m) / rScale m))
        Filter.atTop (nhds 0) := by
      have h0 := (Real.continuous_sqrt.tendsto 0).comp hSourceBox_condH₂
      rw [Real.sqrt_zero] at h0
      exact h0
    have hsum : Filter.Tendsto
        (fun m =>
          let _ : NeZero (Q m) := ⟨(hQ m).ne'⟩
          let _ : NeZero (Q m * L₀ m) := ⟨(Nat.mul_pos (hQ m) (hL₀ m)).ne'⟩
          let _ := pg.instFinAlpha prodMarker m
          let _ := pg.instDecAlpha prodMarker m
          Real.sqrt (condH (pg.sourceRead prodMarker m) (torusBoxIdx (k := 2 * d) (L₀ m) (Q m)) / rScale m) +
          Real.sqrt (condH (torusBoxIdx (k := 2 * d) (L₀ m) (Q m)) (pg.sourceRead prodMarker m) / rScale m))
        Filter.atTop (nhds 0) := by
      simpa using hs1.add hs2
    have hmul := (hsum.const_mul pg.C_read).const_mul pg.C_conv
    simpa [eps_box] using hmul
  rcases hrScale_pos_eventually with ⟨m₂, hm₂⟩
  have hRuleC_ev : ∀ m : ℕ, m₂ ≤ m →
      let _ : NeZero (Q m) := ⟨(hQ m).ne'⟩
      let _ := pg.instFinAlpha prodMarker m
      let _ := pg.instDecAlpha prodMarker m
      |gMarker m - pg.quotGrade m (H m) (σ m) (torusBoxIdx (k := 2 * d) (L₀ m) (Q m))| ≤
        eps_box m := by
    intro m hm
    have : NeZero (Q m) := ⟨(hQ m).ne'⟩
    have : NeZero (Q m * L₀ m) := ⟨(Nat.mul_pos (hQ m) (hL₀ m)).ne'⟩
    let _ := pg.instFinAlpha prodMarker m
    let _ := pg.instDecAlpha prodMarker m
    rcases pg.hRuleA_grading_contraction m (H m) (σ m) (hσ_mk m)
        (pg.sourceRead prodMarker m) (torusBoxIdx (k := 2 * d) (L₀ m) (Q m)) with
      ⟨inp₁, inp₂, d₁₂, ht₁, ht₂, hLP₁, hLP₂, hLQ₁, hLQ₂, htri, hgradA⟩
    have hdiff₁ : inp₁.L_P - inp₁.L_Q =
        condH (pg.sourceRead prodMarker m) (torusBoxIdx (k := 2 * d) (L₀ m) (Q m)) := by
      rw [hLP₁, hLQ₁]; rfl
    have hdiff₂ : inp₂.L_P - inp₂.L_Q =
        condH (torusBoxIdx (k := 2 * d) (L₀ m) (Q m)) (pg.sourceRead prodMarker m) := by
      rw [hLP₂, hLQ₂, shannonH_prod_comm (pg.sourceRead prodMarker m) (torusBoxIdx (k := 2 * d) (L₀ m) (Q m))]
      rfl
    have hnn₁ : 0 ≤ condH (pg.sourceRead prodMarker m) (torusBoxIdx (k := 2 * d) (L₀ m) (Q m)) :=
      condH_nonneg _ _
    have hnn₂ : 0 ≤ condH (torusBoxIdx (k := 2 * d) (L₀ m) (Q m)) (pg.sourceRead prodMarker m) :=
      condH_nonneg _ _
    have hmr := Proofs.lem_4_1_mixed_refine_proof.2 inp₁ inp₂ d₁₂
      (by rw [ht₁, ht₂]) (by rw [hLP₁, hLP₂])
      (by rw [hdiff₁]; exact hnn₁) (by rw [hdiff₂]; exact hnn₂) htri
    rw [ht₁, hdiff₁, hdiff₂] at hmr
    have hsqrt_div₁ :
        Real.sqrt (condH (pg.sourceRead prodMarker m) (torusBoxIdx (k := 2 * d) (L₀ m) (Q m))) /
          Real.sqrt (rScale m) =
        Real.sqrt (condH (pg.sourceRead prodMarker m) (torusBoxIdx (k := 2 * d) (L₀ m) (Q m)) / rScale m) :=
      (Real.sqrt_div hnn₁ (rScale m)).symm
    have hsqrt_div₂ :
        Real.sqrt (condH (torusBoxIdx (k := 2 * d) (L₀ m) (Q m)) (pg.sourceRead prodMarker m)) /
          Real.sqrt (rScale m) =
        Real.sqrt (condH (torusBoxIdx (k := 2 * d) (L₀ m) (Q m)) (pg.sourceRead prodMarker m) / rScale m) :=
      (Real.sqrt_div hnn₂ (rScale m)).symm
    have hd_bound :
        d₁₂ ≤ pg.C_read *
          (Real.sqrt (condH (pg.sourceRead prodMarker m) (torusBoxIdx (k := 2 * d) (L₀ m) (Q m)) / rScale m) +
           Real.sqrt (condH (torusBoxIdx (k := 2 * d) (L₀ m) (Q m)) (pg.sourceRead prodMarker m) / rScale m)) := by
      calc d₁₂
          ≤ pg.C_read / Real.sqrt (rScale m) *
              (Real.sqrt (condH (pg.sourceRead prodMarker m) (torusBoxIdx (k := 2 * d) (L₀ m) (Q m))) +
               Real.sqrt (condH (torusBoxIdx (k := 2 * d) (L₀ m) (Q m)) (pg.sourceRead prodMarker m))) := hmr
        _ = pg.C_read *
              (Real.sqrt (condH (pg.sourceRead prodMarker m) (torusBoxIdx (k := 2 * d) (L₀ m) (Q m))) /
                Real.sqrt (rScale m) +
               Real.sqrt (condH (torusBoxIdx (k := 2 * d) (L₀ m) (Q m)) (pg.sourceRead prodMarker m)) /
                Real.sqrt (rScale m)) := by ring
        _ = _ := by rw [hsqrt_div₁, hsqrt_div₂]
    exact hgradA.trans (mul_le_mul_of_nonneg_left hd_bound pg.hC_conv)
  rcases hH_sep_eventually with ⟨m₁, hm₁⟩
  set K : ℝ := pg.C_conv * (pg.C_read * (2 * Real.sqrt (Real.log ((3 ^ (2 * d) : ℕ) : ℝ))))
  have hK_nn : 0 ≤ K := by
    apply mul_nonneg pg.hC_conv
    apply mul_nonneg pg.hC_read_pos.le
    positivity
  have htot : ∀ m : ℕ, max m₁ m₂ ≤ m →
      |gMarker m - hcard m| ≤ eps_box m + K / Real.sqrt (rScale m) := by
    intro m hm
    classical
    have : NeZero (Q m) := ⟨(hQ m).ne'⟩
    have : NeZero (Q m * L₀ m) := ⟨(Nat.mul_pos (hQ m) (hL₀ m)).ne'⟩
    let _ := pg.instFinAlpha prodMarker m
    let _ := pg.instDecAlpha prodMarker m
    have hm1 : m₁ ≤ m := le_trans (le_max_left _ _) hm
    have hm2 : m₂ ≤ m := le_trans (le_max_right _ _) hm
    have hcond := torus_section_condH_le_log_three_pow (hL₀ m) (hQ m) (H m) (hm₁ m hm1) (sec m)
    rcases pg.hRuleA_grading_contraction m (H m) (σ m) (hσ_mk m)
        (torusBoxIdx (k := 2 * d) (L₀ m) (Q m)) (sec m).clustRead with
      ⟨inp₁, inp₂, d₁₂, ht₁, ht₂, hLP₁, hLP₂, hLQ₁, hLQ₂, htri, hgradA⟩
    have hgradB : pg.quotGrade m (H m) (σ m) (sec m).clustRead = hcard m :=
      pg.hRuleB_split_product m (H m) (σ m) (hσ_mk m) (sec m).assign
    have hdiff₁ : inp₁.L_P - inp₁.L_Q =
        condH (torusBoxIdx (L₀ m) (Q m)) (sec m).clustRead := by rw [hLP₁, hLQ₁]; rfl
    have hdiff₂ : inp₂.L_P - inp₂.L_Q =
        condH (sec m).clustRead (torusBoxIdx (L₀ m) (Q m)) := by
      rw [hLP₂, hLQ₂, shannonH_prod_comm (torusBoxIdx (L₀ m) (Q m)) (sec m).clustRead]; rfl
    have hmr := Proofs.lem_4_1_mixed_refine_proof.2 inp₁ inp₂ d₁₂
      (by rw [ht₁, ht₂]) (by rw [hLP₁, hLP₂])
      (by rw [hdiff₁]; exact hcond.2.2.1.1)
      (by rw [hdiff₂]; exact hcond.2.2.2.1) htri
    rw [ht₁, hdiff₁, hdiff₂] at hmr
    have hsqrt_sum :
        Real.sqrt (condH (torusBoxIdx (L₀ m) (Q m)) (sec m).clustRead) +
          Real.sqrt (condH (sec m).clustRead (torusBoxIdx (L₀ m) (Q m))) ≤
        2 * Real.sqrt (Real.log ((3 ^ (2 * d) : ℕ) : ℝ)) := by
      have h1 := Real.sqrt_le_sqrt hcond.2.2.1.2
      have h2 := Real.sqrt_le_sqrt hcond.2.2.2.2
      linarith
    have hden_pos : 0 < Real.sqrt (rScale m) := Real.sqrt_pos.mpr (hm₂ m hm2)
    have hbox_clust :
        |pg.quotGrade m (H m) (σ m) (torusBoxIdx (k := 2 * d) (L₀ m) (Q m)) - hcard m| ≤
        K / Real.sqrt (rScale m) := by
      rw [← hgradB]
      refine hgradA.trans ?_
      calc pg.C_conv * d₁₂
          ≤ pg.C_conv * ((pg.C_read / Real.sqrt (rScale m)) *
              (Real.sqrt (condH (torusBoxIdx (L₀ m) (Q m)) (sec m).clustRead) +
               Real.sqrt (condH (sec m).clustRead (torusBoxIdx (L₀ m) (Q m))))) :=
            mul_le_mul_of_nonneg_left hmr pg.hC_conv
        _ ≤ pg.C_conv * ((pg.C_read / Real.sqrt (rScale m)) *
              (2 * Real.sqrt (Real.log ((3 ^ (2 * d) : ℕ) : ℝ)))) :=
            mul_le_mul_of_nonneg_left
              (mul_le_mul_of_nonneg_left hsqrt_sum (div_nonneg pg.hC_read_pos.le hden_pos.le))
              pg.hC_conv
        _ = K / Real.sqrt (rScale m) := by simp only [K]; ring
    have hC := hRuleC_ev m hm2
    calc |gMarker m - hcard m|
        = |(gMarker m - pg.quotGrade m (H m) (σ m) (torusBoxIdx (k := 2 * d) (L₀ m) (Q m))) +
            (pg.quotGrade m (H m) (σ m) (torusBoxIdx (k := 2 * d) (L₀ m) (Q m)) - hcard m)| := by
          ring_nf
      _ ≤ |gMarker m - pg.quotGrade m (H m) (σ m) (torusBoxIdx (k := 2 * d) (L₀ m) (Q m))| +
            |pg.quotGrade m (H m) (σ m) (torusBoxIdx (k := 2 * d) (L₀ m) (Q m)) - hcard m| :=
          abs_add_le _ _
      _ ≤ eps_box m + K / Real.sqrt (rScale m) := add_le_add hC hbox_clust
  -- Conclude `W.size (W.pushforward q prodMarker) = W.logCard G` cleanly via `hcard` & `gMarker`!
  have hsize_eq : W.size (W.pushforward q prodMarker) = W.logCard G := by
    by_contra hne
    have hpos : 0 < |W.size (W.pushforward q prodMarker) - W.logCard G| :=
      abs_pos.mpr (sub_ne_zero.mpr hne)
    set ε : ℝ := |W.size (W.pushforward q prodMarker) - W.logCard G| / 4
    have hε : 0 < ε := by positivity
    have h1 := Metric.tendsto_atTop.mp (hPushforward_tendsto σ hσ_mk) ε hε
    have h2 := Metric.tendsto_atTop.mp hH_logCard_tendsto ε hε
    have h3 := Metric.tendsto_atTop.mp heps_box_tendsto ε hε
    rcases h1 with ⟨N₁, hN₁⟩
    rcases h2 with ⟨N₂, hN₂⟩
    rcases h3 with ⟨N₃, hN₃⟩
    rcases hrScale_tendsto (((K + 1) / ε) ^ 2 + 1) with ⟨N₄, hN₄⟩
    let m := max (max m₁ m₂) (max (max N₁ N₂) (max N₃ N₄))
    have hm12 : max m₁ m₂ ≤ m := le_max_left _ _
    have hmN1 : N₁ ≤ m := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) (le_max_right _ _)
    have hmN2 : N₂ ≤ m := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) (le_max_right _ _)
    have hmN3 : N₃ ≤ m := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) (le_max_right _ _)
    have hmN4 : N₄ ≤ m := le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) (le_max_right _ _)
    have hd1 : |gMarker m - W.size (W.pushforward q prodMarker)| < ε := by
      have := hN₁ m hmN1
      rwa [Real.dist_eq] at this
    have hd2 : |hcard m - W.logCard G| < ε := by
      have := hN₂ m hmN2
      rwa [Real.dist_eq] at this
    have hd3 : |eps_box m| < ε := by
      have := hN₃ m hmN3
      simpa [Real.dist_eq] using this
    have hK_lt : K / Real.sqrt (rScale m) < ε := by
      have hr_ge : ((K + 1) / ε) ^ 2 + 1 ≤ rScale m := hN₄ m hmN4
      have hsq_pos : 0 < (K + 1) / ε := by positivity
      have hsqrt_gt : (K + 1) / ε < Real.sqrt (rScale m) := by
        rw [← Real.sqrt_sq hsq_pos.le]
        exact Real.sqrt_lt_sqrt (sq_nonneg _) (by linarith)
      have hden_pos : 0 < Real.sqrt (rScale m) := lt_trans hsq_pos hsqrt_gt
      rw [div_lt_iff₀ hden_pos]
      have h1' : K + 1 < ε * Real.sqrt (rScale m) := by
        rwa [div_lt_iff₀ hε, mul_comm] at hsqrt_gt
      linarith
    have htot_m := htot m hm12
    have hstep1 := abs_sub_le (W.size (W.pushforward q prodMarker)) (gMarker m) (W.logCard G)
    have hstep2 := abs_sub_le (gMarker m) (hcard m) (W.logCard G)
    rw [abs_sub_comm (W.size (W.pushforward q prodMarker)) (gMarker m)] at hstep1
    have heps_le : eps_box m ≤ |eps_box m| := le_abs_self _
    have h4ε : |W.size (W.pushforward q prodMarker) - W.logCard G| = 4 * ε := by dsimp [ε]; ring
    linarith
  exact W.eq_of_le_of_size_eq (W.le_hot _) (hsize_eq.trans (W.size_hot G).symm)

/-- **Diagnostic Corollary:**
Any source state `X : W.State AU` whose pushforward under `q : W.Hom AU G` is strictly smaller
than `W.logCard G` (in particular any cold pushforward `W.size (W.pushforward q X) = 0 < W.logCard G`)
provably FAILS source-level box proximity (`hSourceBox_condH₁ ∧ hSourceBox_condH₂`). -/
theorem nonhot_pushforward_fails_source_box_condH
    {W : WireOrderSystem} {AU G : W.Obj} {d : ℕ}
    {L₀ Q : ℕ → ℕ} {hL₀ : ∀ m, 0 < L₀ m} {hQ : ∀ m, 0 < Q m}
    {rScale : ℕ → ℝ}
    (pg : PreQuotientSourceMarkerGrading W AU d L₀ Q hL₀ hQ rScale)
    (X : W.State AU)
    (q : W.Hom AU G)
    (hnonhot : W.size (W.pushforward q X) < W.logCard G)
    (H : ∀ m, AddSubgroup (Fin (2 * d) → ZMod (Q m * L₀ m)))
    (hPushforward_tendsto :
      ∀ (σ : ∀ m, ((Fin (2 * d) → ZMod (Q m * L₀ m)) ⧸ H m) → (Fin (2 * d) → ZMod (Q m * L₀ m))),
        (∀ m z, QuotientAddGroup.mk (s := H m) (σ m z) = z) →
        Filter.Tendsto
          (fun m =>
            let _ := pg.instFinAlpha X m
            let _ := pg.instDecAlpha X m
            pg.quotGrade m (H m) (σ m) (pg.sourceRead X m))
          Filter.atTop (nhds (W.size (W.pushforward q X))))
    (hH_sep_eventually : ∃ m₁ : ℕ, ∀ m : ℕ, m₁ ≤ m → ∀ h ∈ H m, h ≠ 0 → L₀ m < torusDist h 0)
    (hrScale_pos_eventually : ∃ m₂ : ℕ, ∀ m : ℕ, m₂ ≤ m → 0 < rScale m)
    (hrScale_tendsto : ∀ R : ℝ, ∃ m₀ : ℕ, ∀ m, m₀ ≤ m → R ≤ rScale m)
    (hH_logCard_tendsto :
      Filter.Tendsto
        (fun m => subgroupLogCardRatio (Nat.mul_pos (hQ m) (hL₀ m)) (H m) (rScale m))
        Filter.atTop (nhds (W.logCard G))) :
    W.pushforward q X ≠ W.hot G ∧
    ¬ (Filter.Tendsto
        (fun m =>
          let _ : NeZero (Q m) := ⟨(hQ m).ne'⟩
          let _ : NeZero (Q m * L₀ m) := ⟨(Nat.mul_pos (hQ m) (hL₀ m)).ne'⟩
          let _ := pg.instFinAlpha X m
          let _ := pg.instDecAlpha X m
          condH (pg.sourceRead X m) (torusBoxIdx (k := 2 * d) (L₀ m) (Q m)) / rScale m)
        Filter.atTop (nhds 0) ∧
       Filter.Tendsto
        (fun m =>
          let _ : NeZero (Q m) := ⟨(hQ m).ne'⟩
          let _ : NeZero (Q m * L₀ m) := ⟨(Nat.mul_pos (hQ m) (hL₀ m)).ne'⟩
          let _ := pg.instFinAlpha X m
          let _ := pg.instDecAlpha X m
          condH (torusBoxIdx (k := 2 * d) (L₀ m) (Q m)) (pg.sourceRead X m) / rScale m)
        Filter.atTop (nhds 0)) := by
  have hne : W.pushforward q X ≠ W.hot G := by
    intro heq
    have hsz : W.size (W.pushforward q X) = W.size (W.hot G) := congrArg W.size heq
    rw [W.size_hot] at hsz
    linarith
  refine ⟨hne, fun ⟨h1, h2⟩ => hne ?_⟩
  exact pushforward_hot_of_pre_quotient_source_marker pg X h1 h2 q H
    hPushforward_tendsto hH_sep_eventually hrScale_pos_eventually hrScale_tendsto hH_logCard_tendsto

/-- **Direct Signal-Distance Variant (`v1` lines 1462–1474, 893–903, 2061–2089):**
Transfers a vanishing normalized signal-distance discrepancy `dist_box m → 0` between the
source product marker and `torusBoxIdx m` directly via fixed-section contraction
(`|quotGrade m (H m) σ (sourceRead) - quotGrade m (H m) σ (torusBoxIdx)| ≤ C_conv * dist_box m`),
avoiding any reversal of the reading inequality from distance to conditional entropy and using
conditional entropy ONLY for the torus box-to-cluster comparison! -/
theorem pushforward_hot_of_source_distance_to_box
    {W : WireOrderSystem} {AU G : W.Obj} {d : ℕ}
    {L₀ Q : ℕ → ℕ} {hL₀ : ∀ m, 0 < L₀ m} {hQ : ∀ m, 0 < Q m}
    {rScale : ℕ → ℝ}
    (pg : PreQuotientSourceMarkerGrading W AU d L₀ Q hL₀ hQ rScale)
    (prodMarker : W.State AU)
    (q : W.Hom AU G)
    (H : ∀ m, AddSubgroup (Fin (2 * d) → ZMod (Q m * L₀ m)))
    (dist_box : ℕ → ℝ)
    (hdist_box_tendsto : Filter.Tendsto dist_box Filter.atTop (nhds 0))
    (hSource_contract :
      ∀ (m : ℕ)
        (σ : ((Fin (2 * d) → ZMod (Q m * L₀ m)) ⧸ H m) → (Fin (2 * d) → ZMod (Q m * L₀ m))),
        (∀ z, QuotientAddGroup.mk (s := H m) (σ z) = z) →
        let _ : NeZero (Q m) := ⟨(hQ m).ne'⟩
        let _ := pg.instFinAlpha prodMarker m
        let _ := pg.instDecAlpha prodMarker m
        |pg.quotGrade m (H m) σ (pg.sourceRead prodMarker m) -
          pg.quotGrade m (H m) σ (torusBoxIdx (k := 2 * d) (L₀ m) (Q m))| ≤
          pg.C_conv * dist_box m)
    (hPushforward_tendsto :
      ∀ (σ : ∀ m, ((Fin (2 * d) → ZMod (Q m * L₀ m)) ⧸ H m) → (Fin (2 * d) → ZMod (Q m * L₀ m))),
        (∀ m z, QuotientAddGroup.mk (s := H m) (σ m z) = z) →
        Filter.Tendsto
          (fun m =>
            let _ := pg.instFinAlpha prodMarker m
            let _ := pg.instDecAlpha prodMarker m
            pg.quotGrade m (H m) (σ m) (pg.sourceRead prodMarker m))
          Filter.atTop (nhds (W.size (W.pushforward q prodMarker))))
    (hH_sep_eventually : ∃ m₁ : ℕ, ∀ m : ℕ, m₁ ≤ m → ∀ h ∈ H m, h ≠ 0 → L₀ m < torusDist h 0)
    (hrScale_pos_eventually : ∃ m₂ : ℕ, ∀ m : ℕ, m₂ ≤ m → 0 < rScale m)
    (hrScale_tendsto : ∀ R : ℝ, ∃ m₀ : ℕ, ∀ m, m₀ ≤ m → R ≤ rScale m)
    (hH_logCard_tendsto :
      Filter.Tendsto
        (fun m => subgroupLogCardRatio (Nat.mul_pos (hQ m) (hL₀ m)) (H m) (rScale m))
        Filter.atTop (nhds (W.logCard G))) :
    W.pushforward q prodMarker = W.hot G := by
  let sec := fun m => constructTorusSectionReading (hL₀ m) (hQ m) (H m)
  let σ : ∀ m, ((Fin (2 * d) → ZMod (Q m * L₀ m)) ⧸ H m) → (Fin (2 * d) → ZMod (Q m * L₀ m)) :=
    fun m => (sec m).σ
  have hσ_mk : ∀ m z, QuotientAddGroup.mk (s := H m) (σ m z) = z := fun m => (sec m).hσ_mk
  let hcard : ℕ → ℝ :=
    fun m => subgroupLogCardRatio (Nat.mul_pos (hQ m) (hL₀ m)) (H m) (rScale m)
  let gMarker : ℕ → ℝ := fun m =>
    let _ := pg.instFinAlpha prodMarker m
    let _ := pg.instDecAlpha prodMarker m
    pg.quotGrade m (H m) (σ m) (pg.sourceRead prodMarker m)
  have heps_tendsto : Filter.Tendsto (fun m => pg.C_conv * dist_box m) Filter.atTop (nhds 0) := by
    simpa using hdist_box_tendsto.const_mul pg.C_conv
  rcases hrScale_pos_eventually with ⟨m₂, hm₂⟩
  rcases hH_sep_eventually with ⟨m₁, hm₁⟩
  set K : ℝ := pg.C_conv * (pg.C_read * (2 * Real.sqrt (Real.log ((3 ^ (2 * d) : ℕ) : ℝ))))
  have hK_nn : 0 ≤ K := by
    apply mul_nonneg pg.hC_conv
    apply mul_nonneg pg.hC_read_pos.le
    positivity
  have htot : ∀ m : ℕ, max m₁ m₂ ≤ m →
      |gMarker m - hcard m| ≤ pg.C_conv * dist_box m + K / Real.sqrt (rScale m) := by
    intro m hm
    classical
    have : NeZero (Q m) := ⟨(hQ m).ne'⟩
    have : NeZero (Q m * L₀ m) := ⟨(Nat.mul_pos (hQ m) (hL₀ m)).ne'⟩
    let _ := pg.instFinAlpha prodMarker m
    let _ := pg.instDecAlpha prodMarker m
    have hm1 : m₁ ≤ m := le_trans (le_max_left _ _) hm
    have hm2 : m₂ ≤ m := le_trans (le_max_right _ _) hm
    have hcond := torus_section_condH_le_log_three_pow (hL₀ m) (hQ m) (H m) (hm₁ m hm1) (sec m)
    rcases pg.hRuleA_grading_contraction m (H m) (σ m) (hσ_mk m)
        (torusBoxIdx (k := 2 * d) (L₀ m) (Q m)) (sec m).clustRead with
      ⟨inp₁, inp₂, d₁₂, ht₁, ht₂, hLP₁, hLP₂, hLQ₁, hLQ₂, htri, hgradA⟩
    have hgradB : pg.quotGrade m (H m) (σ m) (sec m).clustRead = hcard m :=
      pg.hRuleB_split_product m (H m) (σ m) (hσ_mk m) (sec m).assign
    have hdiff₁ : inp₁.L_P - inp₁.L_Q =
        condH (torusBoxIdx (L₀ m) (Q m)) (sec m).clustRead := by rw [hLP₁, hLQ₁]; rfl
    have hdiff₂ : inp₂.L_P - inp₂.L_Q =
        condH (sec m).clustRead (torusBoxIdx (L₀ m) (Q m)) := by
      rw [hLP₂, hLQ₂, shannonH_prod_comm (torusBoxIdx (L₀ m) (Q m)) (sec m).clustRead]; rfl
    have hmr := Proofs.lem_4_1_mixed_refine_proof.2 inp₁ inp₂ d₁₂
      (by rw [ht₁, ht₂]) (by rw [hLP₁, hLP₂])
      (by rw [hdiff₁]; exact hcond.2.2.1.1)
      (by rw [hdiff₂]; exact hcond.2.2.2.1) htri
    rw [ht₁, hdiff₁, hdiff₂] at hmr
    have hsqrt_sum :
        Real.sqrt (condH (torusBoxIdx (L₀ m) (Q m)) (sec m).clustRead) +
          Real.sqrt (condH (sec m).clustRead (torusBoxIdx (L₀ m) (Q m))) ≤
        2 * Real.sqrt (Real.log ((3 ^ (2 * d) : ℕ) : ℝ)) := by
      have h1 := Real.sqrt_le_sqrt hcond.2.2.1.2
      have h2 := Real.sqrt_le_sqrt hcond.2.2.2.2
      linarith
    have hden_pos : 0 < Real.sqrt (rScale m) := Real.sqrt_pos.mpr (hm₂ m hm2)
    have hbox_clust :
        |pg.quotGrade m (H m) (σ m) (torusBoxIdx (k := 2 * d) (L₀ m) (Q m)) - hcard m| ≤
        K / Real.sqrt (rScale m) := by
      rw [← hgradB]
      refine hgradA.trans ?_
      calc pg.C_conv * d₁₂
          ≤ pg.C_conv * ((pg.C_read / Real.sqrt (rScale m)) *
              (Real.sqrt (condH (torusBoxIdx (L₀ m) (Q m)) (sec m).clustRead) +
               Real.sqrt (condH (sec m).clustRead (torusBoxIdx (L₀ m) (Q m))))) :=
            mul_le_mul_of_nonneg_left hmr pg.hC_conv
        _ ≤ pg.C_conv * ((pg.C_read / Real.sqrt (rScale m)) *
              (2 * Real.sqrt (Real.log ((3 ^ (2 * d) : ℕ) : ℝ)))) :=
            mul_le_mul_of_nonneg_left
              (mul_le_mul_of_nonneg_left hsqrt_sum (div_nonneg pg.hC_read_pos.le hden_pos.le))
              pg.hC_conv
        _ = K / Real.sqrt (rScale m) := by simp only [K]; ring
    have hC := hSource_contract m (σ m) (hσ_mk m)
    calc |gMarker m - hcard m|
        = |(gMarker m - pg.quotGrade m (H m) (σ m) (torusBoxIdx (k := 2 * d) (L₀ m) (Q m))) +
            (pg.quotGrade m (H m) (σ m) (torusBoxIdx (k := 2 * d) (L₀ m) (Q m)) - hcard m)| := by
          ring_nf
      _ ≤ |gMarker m - pg.quotGrade m (H m) (σ m) (torusBoxIdx (k := 2 * d) (L₀ m) (Q m))| +
            |pg.quotGrade m (H m) (σ m) (torusBoxIdx (k := 2 * d) (L₀ m) (Q m)) - hcard m| :=
          abs_add_le _ _
      _ ≤ pg.C_conv * dist_box m + K / Real.sqrt (rScale m) := add_le_add hC hbox_clust
  have hsize_eq : W.size (W.pushforward q prodMarker) = W.logCard G := by
    by_contra hne
    have hpos : 0 < |W.size (W.pushforward q prodMarker) - W.logCard G| :=
      abs_pos.mpr (sub_ne_zero.mpr hne)
    set ε : ℝ := |W.size (W.pushforward q prodMarker) - W.logCard G| / 4
    have hε : 0 < ε := by positivity
    rcases Metric.tendsto_atTop.mp (hPushforward_tendsto σ hσ_mk) ε hε with ⟨N₁, hN₁⟩
    rcases Metric.tendsto_atTop.mp hH_logCard_tendsto ε hε with ⟨N₂, hN₂⟩
    rcases Metric.tendsto_atTop.mp heps_tendsto ε hε with ⟨N₃, hN₃⟩
    rcases hrScale_tendsto (((K + 1) / ε) ^ 2 + 1) with ⟨N₄, hN₄⟩
    let m := max (max m₁ m₂) (max (max N₁ N₂) (max N₃ N₄))
    have hm12 : max m₁ m₂ ≤ m := le_max_left _ _
    have hmN1 : N₁ ≤ m := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) (le_max_right _ _)
    have hmN2 : N₂ ≤ m := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) (le_max_right _ _)
    have hmN3 : N₃ ≤ m := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) (le_max_right _ _)
    have hmN4 : N₄ ≤ m := le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) (le_max_right _ _)
    have hd1 : |gMarker m - W.size (W.pushforward q prodMarker)| < ε := by
      have := hN₁ m hmN1; rwa [Real.dist_eq] at this
    have hd2 : |hcard m - W.logCard G| < ε := by
      have := hN₂ m hmN2; rwa [Real.dist_eq] at this
    have hd3 : |pg.C_conv * dist_box m| < ε := by
      have := hN₃ m hmN3; simpa [Real.dist_eq] using this
    have hK_lt : K / Real.sqrt (rScale m) < ε := by
      have hr_ge : ((K + 1) / ε) ^ 2 + 1 ≤ rScale m := hN₄ m hmN4
      have hsq_pos : 0 < (K + 1) / ε := by positivity
      have hsqrt_gt : (K + 1) / ε < Real.sqrt (rScale m) := by
        rw [← Real.sqrt_sq hsq_pos.le]
        exact Real.sqrt_lt_sqrt (sq_nonneg _) (by linarith)
      have hden_pos : 0 < Real.sqrt (rScale m) := lt_trans hsq_pos hsqrt_gt
      rw [div_lt_iff₀ hden_pos]
      have h1' : K + 1 < ε * Real.sqrt (rScale m) := by
        rwa [div_lt_iff₀ hε, mul_comm] at hsqrt_gt
      linarith
    have htot_m := htot m hm12
    have hstep1 := abs_sub_le (W.size (W.pushforward q prodMarker)) (gMarker m) (W.logCard G)
    have hstep2 := abs_sub_le (gMarker m) (hcard m) (W.logCard G)
    rw [abs_sub_comm (W.size (W.pushforward q prodMarker)) (gMarker m)] at hstep1
    have heps_le : pg.C_conv * dist_box m ≤ |pg.C_conv * dist_box m| := le_abs_self _
    have h4ε : |W.size (W.pushforward q prodMarker) - W.logCard G| = 4 * ε := by dsimp [ε]; ring
    linarith
  exact W.eq_of_le_of_size_eq (W.le_hot _) (hsize_eq.trans (W.size_hot G).symm)

/-! ### Ultrafilter & Tail-Deficit Comparison (Zero Ordinary-Limit Assumption, `v1` 1270–1284) -/

/-- **Ultrafilter Joint Tail-Deficit Pushforward Hotness Theorem (`v1` 1270–1284, 2046–2089):**
Replaces BOTH ordinary-limit hypotheses (`hPushforward_tendsto` and `hH_logCard_tendsto`) AND
ordinary `atTop` convergence of `dist_box` with a SINGLE tail-comparison law: for every `ε > 0`
and cutoff `M`, there is an index `m ≥ M` where the limiting quotient deficit
`D = W.logCard G - W.size (W.pushforward q prodMarker)` is at most
`c_m - g_m + ε` AND `pg.C_conv * dist_box m ≤ ε`. -/
theorem pushforward_hot_of_ultrafilter_joint_tail_deficit
    {W : WireOrderSystem} {AU G : W.Obj} {d : ℕ}
    {L₀ Q : ℕ → ℕ} {hL₀ : ∀ m, 0 < L₀ m} {hQ : ∀ m, 0 < Q m}
    {rScale : ℕ → ℝ}
    (pg : PreQuotientSourceMarkerGrading W AU d L₀ Q hL₀ hQ rScale)
    (prodMarker : W.State AU)
    (q : W.Hom AU G)
    (H : ∀ m, AddSubgroup (Fin (2 * d) → ZMod (Q m * L₀ m)))
    (dist_box : ℕ → ℝ)
    (hSource_contract :
      ∀ (m : ℕ)
        (σ : ((Fin (2 * d) → ZMod (Q m * L₀ m)) ⧸ H m) → (Fin (2 * d) → ZMod (Q m * L₀ m))),
        (∀ z, QuotientAddGroup.mk (s := H m) (σ z) = z) →
        let _ : NeZero (Q m) := ⟨(hQ m).ne'⟩
        let _ := pg.instFinAlpha prodMarker m
        let _ := pg.instDecAlpha prodMarker m
        |pg.quotGrade m (H m) σ (pg.sourceRead prodMarker m) -
          pg.quotGrade m (H m) σ (torusBoxIdx (k := 2 * d) (L₀ m) (Q m))| ≤
          pg.C_conv * dist_box m)
    (hJoint_tail :
      ∀ (σ : ∀ m, ((Fin (2 * d) → ZMod (Q m * L₀ m)) ⧸ H m) → (Fin (2 * d) → ZMod (Q m * L₀ m))),
        (∀ m z, QuotientAddGroup.mk (s := H m) (σ m z) = z) →
        ∀ ε : ℝ, 0 < ε → ∀ M : ℕ, ∃ m : ℕ, M ≤ m ∧
          W.logCard G - W.size (W.pushforward q prodMarker) ≤
            subgroupLogCardRatio (Nat.mul_pos (hQ m) (hL₀ m)) (H m) (rScale m) -
              (let _ := pg.instFinAlpha prodMarker m
               let _ := pg.instDecAlpha prodMarker m
               pg.quotGrade m (H m) (σ m) (pg.sourceRead prodMarker m)) + ε ∧
          pg.C_conv * dist_box m ≤ ε)
    (hH_sep_eventually : ∃ m₁ : ℕ, ∀ m : ℕ, m₁ ≤ m → ∀ h ∈ H m, h ≠ 0 → L₀ m < torusDist h 0)
    (hrScale_pos_eventually : ∃ m₂ : ℕ, ∀ m : ℕ, m₂ ≤ m → 0 < rScale m)
    (hrScale_tendsto : ∀ R : ℝ, ∃ m₀ : ℕ, ∀ m, m₀ ≤ m → R ≤ rScale m) :
    W.pushforward q prodMarker = W.hot G := by
  let sec := fun m => constructTorusSectionReading (hL₀ m) (hQ m) (H m)
  let σ : ∀ m, ((Fin (2 * d) → ZMod (Q m * L₀ m)) ⧸ H m) → (Fin (2 * d) → ZMod (Q m * L₀ m)) :=
    fun m => (sec m).σ
  have hσ_mk : ∀ m z, QuotientAddGroup.mk (s := H m) (σ m z) = z := fun m => (sec m).hσ_mk
  let hcard : ℕ → ℝ :=
    fun m => subgroupLogCardRatio (Nat.mul_pos (hQ m) (hL₀ m)) (H m) (rScale m)
  let gMarker : ℕ → ℝ := fun m =>
    let _ := pg.instFinAlpha prodMarker m
    let _ := pg.instDecAlpha prodMarker m
    pg.quotGrade m (H m) (σ m) (pg.sourceRead prodMarker m)
  rcases hrScale_pos_eventually with ⟨m₂, hm₂⟩
  rcases hH_sep_eventually with ⟨m₁, hm₁⟩
  set K : ℝ := pg.C_conv * (pg.C_read * (2 * Real.sqrt (Real.log ((3 ^ (2 * d) : ℕ) : ℝ))))
  have hK_nn : 0 ≤ K := by
    apply mul_nonneg pg.hC_conv
    apply mul_nonneg pg.hC_read_pos.le
    positivity
  have htot : ∀ m : ℕ, max m₁ m₂ ≤ m →
      |gMarker m - hcard m| ≤ pg.C_conv * dist_box m + K / Real.sqrt (rScale m) := by
    intro m hm
    classical
    have : NeZero (Q m) := ⟨(hQ m).ne'⟩
    have : NeZero (Q m * L₀ m) := ⟨(Nat.mul_pos (hQ m) (hL₀ m)).ne'⟩
    let _ := pg.instFinAlpha prodMarker m
    let _ := pg.instDecAlpha prodMarker m
    have hm1 : m₁ ≤ m := le_trans (le_max_left _ _) hm
    have hm2 : m₂ ≤ m := le_trans (le_max_right _ _) hm
    have hcond := torus_section_condH_le_log_three_pow (hL₀ m) (hQ m) (H m) (hm₁ m hm1) (sec m)
    rcases pg.hRuleA_grading_contraction m (H m) (σ m) (hσ_mk m)
        (torusBoxIdx (k := 2 * d) (L₀ m) (Q m)) (sec m).clustRead with
      ⟨inp₁, inp₂, d₁₂, ht₁, ht₂, hLP₁, hLP₂, hLQ₁, hLQ₂, htri, hgradA⟩
    have hgradB : pg.quotGrade m (H m) (σ m) (sec m).clustRead = hcard m :=
      pg.hRuleB_split_product m (H m) (σ m) (hσ_mk m) (sec m).assign
    have hdiff₁ : inp₁.L_P - inp₁.L_Q =
        condH (torusBoxIdx (L₀ m) (Q m)) (sec m).clustRead := by rw [hLP₁, hLQ₁]; rfl
    have hdiff₂ : inp₂.L_P - inp₂.L_Q =
        condH (sec m).clustRead (torusBoxIdx (L₀ m) (Q m)) := by
      rw [hLP₂, hLQ₂, shannonH_prod_comm (torusBoxIdx (L₀ m) (Q m)) (sec m).clustRead]; rfl
    have hmr := Proofs.lem_4_1_mixed_refine_proof.2 inp₁ inp₂ d₁₂
      (by rw [ht₁, ht₂]) (by rw [hLP₁, hLP₂])
      (by rw [hdiff₁]; exact hcond.2.2.1.1)
      (by rw [hdiff₂]; exact hcond.2.2.2.1) htri
    rw [ht₁, hdiff₁, hdiff₂] at hmr
    have hsqrt_sum :
        Real.sqrt (condH (torusBoxIdx (L₀ m) (Q m)) (sec m).clustRead) +
          Real.sqrt (condH (sec m).clustRead (torusBoxIdx (L₀ m) (Q m))) ≤
        2 * Real.sqrt (Real.log ((3 ^ (2 * d) : ℕ) : ℝ)) := by
      have h1 := Real.sqrt_le_sqrt hcond.2.2.1.2
      have h2 := Real.sqrt_le_sqrt hcond.2.2.2.2
      linarith
    have hden_pos : 0 < Real.sqrt (rScale m) := Real.sqrt_pos.mpr (hm₂ m hm2)
    have hbox_clust :
        |pg.quotGrade m (H m) (σ m) (torusBoxIdx (k := 2 * d) (L₀ m) (Q m)) - hcard m| ≤
        K / Real.sqrt (rScale m) := by
      rw [← hgradB]
      refine hgradA.trans ?_
      calc pg.C_conv * d₁₂
          ≤ pg.C_conv * ((pg.C_read / Real.sqrt (rScale m)) *
              (Real.sqrt (condH (torusBoxIdx (L₀ m) (Q m)) (sec m).clustRead) +
               Real.sqrt (condH (sec m).clustRead (torusBoxIdx (L₀ m) (Q m))))) :=
            mul_le_mul_of_nonneg_left hmr pg.hC_conv
        _ ≤ pg.C_conv * ((pg.C_read / Real.sqrt (rScale m)) *
              (2 * Real.sqrt (Real.log ((3 ^ (2 * d) : ℕ) : ℝ)))) :=
            mul_le_mul_of_nonneg_left
              (mul_le_mul_of_nonneg_left hsqrt_sum (div_nonneg pg.hC_read_pos.le hden_pos.le))
              pg.hC_conv
        _ = K / Real.sqrt (rScale m) := by simp only [K]; ring
    have hC := hSource_contract m (σ m) (hσ_mk m)
    calc |gMarker m - hcard m|
        = |(gMarker m - pg.quotGrade m (H m) (σ m) (torusBoxIdx (k := 2 * d) (L₀ m) (Q m))) +
            (pg.quotGrade m (H m) (σ m) (torusBoxIdx (k := 2 * d) (L₀ m) (Q m)) - hcard m)| := by
          ring_nf
      _ ≤ |gMarker m - pg.quotGrade m (H m) (σ m) (torusBoxIdx (k := 2 * d) (L₀ m) (Q m))| +
            |pg.quotGrade m (H m) (σ m) (torusBoxIdx (k := 2 * d) (L₀ m) (Q m)) - hcard m| :=
          abs_add_le _ _
      _ ≤ pg.C_conv * dist_box m + K / Real.sqrt (rScale m) := add_le_add hC hbox_clust
  have hsize_le : W.size (W.pushforward q prodMarker) ≤ W.logCard G := by
    rw [← W.size_hot G]
    exact W.size_mono (W.le_hot _)
  have hsize_eq : W.size (W.pushforward q prodMarker) = W.logCard G := by
    by_contra hne
    have hD_pos : 0 < W.logCard G - W.size (W.pushforward q prodMarker) :=
      sub_pos.mpr (lt_of_le_of_ne hsize_le hne)
    set ε : ℝ := (W.logCard G - W.size (W.pushforward q prodMarker)) / 4
    have hε : 0 < ε := by positivity
    rcases hrScale_tendsto (((K + 1) / ε) ^ 2 + 1) with ⟨N₄, hN₄⟩
    let M := max (max m₁ m₂) N₄
    rcases hJoint_tail σ hσ_mk ε hε M with ⟨m, hmM, hdef, hdist⟩
    have hm12 : max m₁ m₂ ≤ m := le_trans (le_max_left _ _) hmM
    have hmN4 : N₄ ≤ m := le_trans (le_max_right _ _) hmM
    have hK_lt : K / Real.sqrt (rScale m) < ε := by
      have hr_ge : ((K + 1) / ε) ^ 2 + 1 ≤ rScale m := hN₄ m hmN4
      have hsq_pos : 0 < (K + 1) / ε := by positivity
      have hsqrt_gt : (K + 1) / ε < Real.sqrt (rScale m) := by
        rw [← Real.sqrt_sq hsq_pos.le]
        exact Real.sqrt_lt_sqrt (sq_nonneg _) (by linarith)
      have hden_pos : 0 < Real.sqrt (rScale m) := lt_trans hsq_pos hsqrt_gt
      rw [div_lt_iff₀ hden_pos]
      have h1' : K + 1 < ε * Real.sqrt (rScale m) := by
        rwa [div_lt_iff₀ hε, mul_comm] at hsqrt_gt
      linarith
    have htot_m := htot m hm12
    have hdiff_le : hcard m - gMarker m ≤ |gMarker m - hcard m| := by
      rw [abs_sub_comm]
      exact le_abs_self _
    have h4ε : W.logCard G - W.size (W.pushforward q prodMarker) = 4 * ε := by dsimp [ε]; ring
    linarith
  exact W.eq_of_le_of_size_eq (W.le_hot _) (hsize_eq.trans (W.size_hot G).symm)

/-- **Physical-Grade Pushforward Hotness Theorem (No Auxiliary `sourceRead` Required!):**
Directly consumes a physical normalized quotient grade `physGrade m H σ` (not forced to be an
auxiliary alphabet reading `pg.sourceRead`), bounded against `pg.quotGrade m H σ (torusBoxIdx ...)`
by `pg.C_conv * dist_box m`, together with the tail-deficit comparison on `physGrade`. -/
theorem pushforward_hot_of_physGrade_and_box_contraction
    {W : WireOrderSystem} {AU G : W.Obj} {d : ℕ}
    {L₀ Q : ℕ → ℕ} {hL₀ : ∀ m, 0 < L₀ m} {hQ : ∀ m, 0 < Q m}
    {rScale : ℕ → ℝ}
    (pg : PreQuotientSourceMarkerGrading W AU d L₀ Q hL₀ hQ rScale)
    (prodMarker : W.State AU)
    (q : W.Hom AU G)
    (H : ∀ m, AddSubgroup (Fin (2 * d) → ZMod (Q m * L₀ m)))
    (physGrade : ∀ (m : ℕ) (K : AddSubgroup (Fin (2 * d) → ZMod (Q m * L₀ m))),
      (((Fin (2 * d) → ZMod (Q m * L₀ m)) ⧸ K) → (Fin (2 * d) → ZMod (Q m * L₀ m))) → ℝ)
    (dist_box : ℕ → ℝ)
    (hPhys_contract :
      ∀ (m : ℕ)
        (σ : ((Fin (2 * d) → ZMod (Q m * L₀ m)) ⧸ H m) → (Fin (2 * d) → ZMod (Q m * L₀ m))),
        (∀ z, QuotientAddGroup.mk (s := H m) (σ z) = z) →
        let _ : NeZero (Q m) := ⟨(hQ m).ne'⟩
        |physGrade m (H m) σ -
          pg.quotGrade m (H m) σ (torusBoxIdx (k := 2 * d) (L₀ m) (Q m))| ≤
          pg.C_conv * dist_box m)
    (hJoint_tail :
      ∀ (σ : ∀ m, ((Fin (2 * d) → ZMod (Q m * L₀ m)) ⧸ H m) → (Fin (2 * d) → ZMod (Q m * L₀ m))),
        (∀ m z, QuotientAddGroup.mk (s := H m) (σ m z) = z) →
        ∀ ε : ℝ, 0 < ε → ∀ M : ℕ, ∃ m : ℕ, M ≤ m ∧
          W.logCard G - W.size (W.pushforward q prodMarker) ≤
            subgroupLogCardRatio (Nat.mul_pos (hQ m) (hL₀ m)) (H m) (rScale m) -
              physGrade m (H m) (σ m) + ε ∧
          pg.C_conv * dist_box m ≤ ε)
    (hH_sep_eventually : ∃ m₁ : ℕ, ∀ m : ℕ, m₁ ≤ m → ∀ h ∈ H m, h ≠ 0 → L₀ m < torusDist h 0)
    (hrScale_pos_eventually : ∃ m₂ : ℕ, ∀ m : ℕ, m₂ ≤ m → 0 < rScale m)
    (hrScale_tendsto : ∀ R : ℝ, ∃ m₀ : ℕ, ∀ m, m₀ ≤ m → R ≤ rScale m) :
    W.pushforward q prodMarker = W.hot G := by
  let sec := fun m => constructTorusSectionReading (hL₀ m) (hQ m) (H m)
  let σ : ∀ m, ((Fin (2 * d) → ZMod (Q m * L₀ m)) ⧸ H m) → (Fin (2 * d) → ZMod (Q m * L₀ m)) :=
    fun m => (sec m).σ
  have hσ_mk : ∀ m z, QuotientAddGroup.mk (s := H m) (σ m z) = z := fun m => (sec m).hσ_mk
  let hcard : ℕ → ℝ :=
    fun m => subgroupLogCardRatio (Nat.mul_pos (hQ m) (hL₀ m)) (H m) (rScale m)
  let gMarker : ℕ → ℝ := fun m => physGrade m (H m) (σ m)
  rcases hrScale_pos_eventually with ⟨m₂, hm₂⟩
  rcases hH_sep_eventually with ⟨m₁, hm₁⟩
  set K : ℝ := pg.C_conv * (pg.C_read * (2 * Real.sqrt (Real.log ((3 ^ (2 * d) : ℕ) : ℝ))))
  have hK_nn : 0 ≤ K := by
    apply mul_nonneg pg.hC_conv
    apply mul_nonneg pg.hC_read_pos.le
    positivity
  have htot : ∀ m : ℕ, max m₁ m₂ ≤ m →
      |gMarker m - hcard m| ≤ pg.C_conv * dist_box m + K / Real.sqrt (rScale m) := by
    intro m hm
    classical
    have : NeZero (Q m) := ⟨(hQ m).ne'⟩
    have : NeZero (Q m * L₀ m) := ⟨(Nat.mul_pos (hQ m) (hL₀ m)).ne'⟩
    have hm1 : m₁ ≤ m := le_trans (le_max_left _ _) hm
    have hm2 : m₂ ≤ m := le_trans (le_max_right _ _) hm
    have hcond := torus_section_condH_le_log_three_pow (hL₀ m) (hQ m) (H m) (hm₁ m hm1) (sec m)
    rcases pg.hRuleA_grading_contraction m (H m) (σ m) (hσ_mk m)
        (torusBoxIdx (k := 2 * d) (L₀ m) (Q m)) (sec m).clustRead with
      ⟨inp₁, inp₂, d₁₂, ht₁, ht₂, hLP₁, hLP₂, hLQ₁, hLQ₂, htri, hgradA⟩
    have hgradB : pg.quotGrade m (H m) (σ m) (sec m).clustRead = hcard m :=
      pg.hRuleB_split_product m (H m) (σ m) (hσ_mk m) (sec m).assign
    have hdiff₁ : inp₁.L_P - inp₁.L_Q =
        condH (torusBoxIdx (L₀ m) (Q m)) (sec m).clustRead := by rw [hLP₁, hLQ₁]; rfl
    have hdiff₂ : inp₂.L_P - inp₂.L_Q =
        condH (sec m).clustRead (torusBoxIdx (L₀ m) (Q m)) := by
      rw [hLP₂, hLQ₂, shannonH_prod_comm (torusBoxIdx (L₀ m) (Q m)) (sec m).clustRead]; rfl
    have hmr := Proofs.lem_4_1_mixed_refine_proof.2 inp₁ inp₂ d₁₂
      (by rw [ht₁, ht₂]) (by rw [hLP₁, hLP₂])
      (by rw [hdiff₁]; exact hcond.2.2.1.1)
      (by rw [hdiff₂]; exact hcond.2.2.2.1) htri
    rw [ht₁, hdiff₁, hdiff₂] at hmr
    have hsqrt_sum :
        Real.sqrt (condH (torusBoxIdx (L₀ m) (Q m)) (sec m).clustRead) +
          Real.sqrt (condH (sec m).clustRead (torusBoxIdx (L₀ m) (Q m))) ≤
        2 * Real.sqrt (Real.log ((3 ^ (2 * d) : ℕ) : ℝ)) := by
      have h1 := Real.sqrt_le_sqrt hcond.2.2.1.2
      have h2 := Real.sqrt_le_sqrt hcond.2.2.2.2
      linarith
    have hden_pos : 0 < Real.sqrt (rScale m) := Real.sqrt_pos.mpr (hm₂ m hm2)
    have hbox_clust :
        |pg.quotGrade m (H m) (σ m) (torusBoxIdx (k := 2 * d) (L₀ m) (Q m)) - hcard m| ≤
        K / Real.sqrt (rScale m) := by
      rw [← hgradB]
      refine hgradA.trans ?_
      calc pg.C_conv * d₁₂
          ≤ pg.C_conv * ((pg.C_read / Real.sqrt (rScale m)) *
              (Real.sqrt (condH (torusBoxIdx (L₀ m) (Q m)) (sec m).clustRead) +
               Real.sqrt (condH (sec m).clustRead (torusBoxIdx (L₀ m) (Q m))))) :=
            mul_le_mul_of_nonneg_left hmr pg.hC_conv
        _ ≤ pg.C_conv * ((pg.C_read / Real.sqrt (rScale m)) *
              (2 * Real.sqrt (Real.log ((3 ^ (2 * d) : ℕ) : ℝ)))) :=
            mul_le_mul_of_nonneg_left
              (mul_le_mul_of_nonneg_left hsqrt_sum (div_nonneg pg.hC_read_pos.le hden_pos.le))
              pg.hC_conv
        _ = K / Real.sqrt (rScale m) := by simp only [K]; ring
    have hC := hPhys_contract m (σ m) (hσ_mk m)
    calc |gMarker m - hcard m|
        = |(gMarker m - pg.quotGrade m (H m) (σ m) (torusBoxIdx (k := 2 * d) (L₀ m) (Q m))) +
            (pg.quotGrade m (H m) (σ m) (torusBoxIdx (k := 2 * d) (L₀ m) (Q m)) - hcard m)| := by
          ring_nf
      _ ≤ |gMarker m - pg.quotGrade m (H m) (σ m) (torusBoxIdx (k := 2 * d) (L₀ m) (Q m))| +
            |pg.quotGrade m (H m) (σ m) (torusBoxIdx (k := 2 * d) (L₀ m) (Q m)) - hcard m| :=
          abs_add_le _ _
      _ ≤ pg.C_conv * dist_box m + K / Real.sqrt (rScale m) := add_le_add hC hbox_clust
  have hsize_le : W.size (W.pushforward q prodMarker) ≤ W.logCard G := by
    rw [← W.size_hot G]
    exact W.size_mono (W.le_hot _)
  have hsize_eq : W.size (W.pushforward q prodMarker) = W.logCard G := by
    by_contra hne
    have hD_pos : 0 < W.logCard G - W.size (W.pushforward q prodMarker) :=
      sub_pos.mpr (lt_of_le_of_ne hsize_le hne)
    set ε : ℝ := (W.logCard G - W.size (W.pushforward q prodMarker)) / 4
    have hε : 0 < ε := by positivity
    rcases hrScale_tendsto (((K + 1) / ε) ^ 2 + 1) with ⟨N₄, hN₄⟩
    let M := max (max m₁ m₂) N₄
    rcases hJoint_tail σ hσ_mk ε hε M with ⟨m, hmM, hdef, hdist⟩
    have hm12 : max m₁ m₂ ≤ m := le_trans (le_max_left _ _) hmM
    have hmN4 : N₄ ≤ m := le_trans (le_max_right _ _) hmM
    have hK_lt : K / Real.sqrt (rScale m) < ε := by
      have hr_ge : ((K + 1) / ε) ^ 2 + 1 ≤ rScale m := hN₄ m hmN4
      have hsq_pos : 0 < (K + 1) / ε := by positivity
      have hsqrt_gt : (K + 1) / ε < Real.sqrt (rScale m) := by
        rw [← Real.sqrt_sq hsq_pos.le]
        exact Real.sqrt_lt_sqrt (sq_nonneg _) (by linarith)
      have hden_pos : 0 < Real.sqrt (rScale m) := lt_trans hsq_pos hsqrt_gt
      rw [div_lt_iff₀ hden_pos]
      have h1' : K + 1 < ε * Real.sqrt (rScale m) := by
        rwa [div_lt_iff₀ hε, mul_comm] at hsqrt_gt
      linarith
    have htot_m := htot m hm12
    have hdiff_le : hcard m - gMarker m ≤ |gMarker m - hcard m| := by
      rw [abs_sub_comm]
      exact le_abs_self _
    have h4ε : W.logCard G - W.size (W.pushforward q prodMarker) = 4 * ε := by dsimp [ε]; ring
    linarith
  exact W.eq_of_le_of_size_eq (W.le_hot _) (hsize_eq.trans (W.size_hot G).symm)

/-- **Common-Ultrafilter Representative Quotient-Grading Pushforward Hotness Theorem:**
Eliminates any unlinked abstract `physGrade` and one-sided arbitrarily late state-grade premise:
from ONE nonprincipal ultrafilter `U_col ≤ Filter.atTop`, a finite-scale quotient state space
`(QuotState m, quotDist m, quotLen m)` with `C_qLen`-Lipschitz length `quotLen`, nonexpansive
fixed-section grading `gradeQuot m σ : UProdState m → QuotState m`, product representation
`uProdRep uActual J`, quotient representation `quotRep` with exact `U_col`-ultralimit wire size
`quotLen →_{U_col} W.size R`, universal wire domination `∀ Z, W.Arrow q J Z → W.le R Z`
(evaluated at `Z = W.pushforward q J` via `W.arrow_pushforward_proj` to give `W.le R (q_! J)`),
and calibration of `quotLen (gradeQuot σ uStep)` to `pg.quotGrade m (H m) σ (torusBoxIdx ...)` on
the exact separated torus section `σ` constructed by `constructTorusSectionReading`, proves BOTH
`W.pushforward q J = W.hot G` AND that the represented graded state `R` equals `W.hot G`!
Works natively whenever `subgroupLogCardRatio (H m) (rScale m) →_{U_col} W.logCard G`. -/
theorem pushforward_hot_of_ultrafilter_quotient_grading
    {W : WireOrderSystem} {AU G : W.Obj} {d : ℕ}
    {L₀ Q : ℕ → ℕ} {hL₀ : ∀ m, 0 < L₀ m} {hQ : ∀ m, 0 < Q m}
    {rScale : ℕ → ℝ}
    (pg : PreQuotientSourceMarkerGrading W AU d L₀ Q hL₀ hQ rScale)
    (U_col : Ultrafilter ℕ) (hU_atTop : (U_col : Filter ℕ) ≤ Filter.atTop)
    (J : W.State AU)
    (q : W.Hom AU G) (hq_surj : W.IsSurj q)
    (H : ∀ m, AddSubgroup (Fin (2 * d) → ZMod (Q m * L₀ m)))
    {UProdState QuotState : ℕ → Type*}
    (uProdDist : ∀ m, UProdState m → UProdState m → ℝ)
    (uActual uStep : ∀ m, UProdState m)
    (quotDist : ∀ m, QuotState m → QuotState m → ℝ)
    (quotLen : ∀ m, QuotState m → ℝ)
    {C_qLen : ℝ} (hC_qLen : 0 ≤ C_qLen)
    (hquotLen_lip : ∀ (m : ℕ) (x y : QuotState m),
      |quotLen m x - quotLen m y| ≤ C_qLen * quotDist m x y)
    (gradeQuot : ∀ (m : ℕ),
      (((Fin (2 * d) → ZMod (Q m * L₀ m)) ⧸ H m) → (Fin (2 * d) → ZMod (Q m * L₀ m))) →
      UProdState m → QuotState m)
    (hgradeQuot_nonexp : ∀ (m : ℕ)
      (σ : ((Fin (2 * d) → ZMod (Q m * L₀ m)) ⧸ H m) → (Fin (2 * d) → ZMod (Q m * L₀ m))),
      (∀ z, QuotientAddGroup.mk (s := H m) (σ z) = z) →
      ∀ s₁ s₂ : UProdState m,
        quotDist m (gradeQuot m σ s₁) (gradeQuot m σ s₂) ≤ uProdDist m s₁ s₂)
    (uProdRep : (∀ m, UProdState m) → W.State AU → Prop)
    (quotRep : (∀ m, QuotState m) → W.State G → Prop)
    (huProdRep : uProdRep uActual J)
    (hquotRep_size_tendsto : ∀ (x : ∀ m, QuotState m) (R : W.State G),
      quotRep x R → Filter.Tendsto (fun m => quotLen m (x m)) (U_col : Filter ℕ) (nhds (W.size R)))
    (hgradeQuot_rep_le :
      ∀ (σ : ∀ m, ((Fin (2 * d) → ZMod (Q m * L₀ m)) ⧸ H m) → (Fin (2 * d) → ZMod (Q m * L₀ m))),
        (∀ m z, QuotientAddGroup.mk (s := H m) (σ m z) = z) →
        ∀ (u : ∀ m, UProdState m) (X : W.State AU), uProdRep u X →
          ∃ R : W.State G,
            quotRep (fun m => gradeQuot m (σ m) (u m)) R ∧
            (∀ Z : W.State G, W.Arrow q X Z → W.le R Z))
    (hquotLen_box_cal :
      ∀ (m : ℕ)
        (σ : ((Fin (2 * d) → ZMod (Q m * L₀ m)) ⧸ H m) → (Fin (2 * d) → ZMod (Q m * L₀ m))),
        (∀ z, QuotientAddGroup.mk (s := H m) (σ z) = z) →
        let _ : NeZero (Q m) := ⟨(hQ m).ne'⟩
        quotLen m (gradeQuot m σ (uStep m)) =
          pg.quotGrade m (H m) σ (torusBoxIdx (k := 2 * d) (L₀ m) (Q m)))
    (dist_box : ℕ → ℝ)
    (huDist_le : ∀ m, uProdDist m (uActual m) (uStep m) ≤ dist_box m)
    (hdist_box_ev : ∀ ε : ℝ, 0 < ε → ∃ M₁ : ℕ, ∀ m : ℕ, M₁ ≤ m → C_qLen * dist_box m ≤ ε)
    (hH_logCard_tendsto : Filter.Tendsto
      (fun m => subgroupLogCardRatio (Nat.mul_pos (hQ m) (hL₀ m)) (H m) (rScale m))
      (U_col : Filter ℕ) (nhds (W.logCard G)))
    (hH_sep_eventually : ∃ m₁ : ℕ, ∀ m : ℕ, m₁ ≤ m → ∀ h ∈ H m, h ≠ 0 → L₀ m < torusDist h 0)
    (hrScale_pos_eventually : ∃ m₂ : ℕ, ∀ m : ℕ, m₂ ≤ m → 0 < rScale m)
    (hrScale_tendsto : ∀ R : ℝ, ∃ m₀ : ℕ, ∀ m, m₀ ≤ m → R ≤ rScale m) :
    W.pushforward q J = W.hot G ∧
      ∃ R : W.State G,
        quotRep (fun m => gradeQuot m ((constructTorusSectionReading (hL₀ m) (hQ m) (H m)).σ)
          (uActual m)) R ∧
        R = W.hot G := by
  let sec := fun m => constructTorusSectionReading (hL₀ m) (hQ m) (H m)
  let σ : ∀ m, ((Fin (2 * d) → ZMod (Q m * L₀ m)) ⧸ H m) → (Fin (2 * d) → ZMod (Q m * L₀ m)) :=
    fun m => (sec m).σ
  have hσ_mk : ∀ m z, QuotientAddGroup.mk (s := H m) (σ m z) = z := fun m => (sec m).hσ_mk
  rcases hgradeQuot_rep_le σ hσ_mk uActual J huProdRep with ⟨R, hR_rep, hR_dom⟩
  have hR_le_push : W.le R (W.pushforward q J) :=
    hR_dom (W.pushforward q J) (W.arrow_pushforward_proj q hq_surj J)
  let hcard : ℕ → ℝ :=
    fun m => subgroupLogCardRatio (Nat.mul_pos (hQ m) (hL₀ m)) (H m) (rScale m)
  let gActual : ℕ → ℝ := fun m => quotLen m (gradeQuot m (σ m) (uActual m))
  have hlim_R : Filter.Tendsto gActual (U_col : Filter ℕ) (nhds (W.size R)) :=
    hquotRep_size_tendsto _ R hR_rep
  rcases hrScale_pos_eventually with ⟨m₂, hm₂⟩
  rcases hH_sep_eventually with ⟨m₁, hm₁⟩
  set K : ℝ := pg.C_conv * (pg.C_read * (2 * Real.sqrt (Real.log ((3 ^ (2 * d) : ℕ) : ℝ))))
  have hK_nn : 0 ≤ K := by
    apply mul_nonneg pg.hC_conv
    apply mul_nonneg pg.hC_read_pos.le
    positivity
  have htot : ∀ m : ℕ, max m₁ m₂ ≤ m →
      |gActual m - hcard m| ≤ C_qLen * dist_box m + K / Real.sqrt (rScale m) := by
    intro m hm
    classical
    have : NeZero (Q m) := ⟨(hQ m).ne'⟩
    have : NeZero (Q m * L₀ m) := ⟨(Nat.mul_pos (hQ m) (hL₀ m)).ne'⟩
    have hm1 : m₁ ≤ m := le_trans (le_max_left _ _) hm
    have hm2 : m₂ ≤ m := le_trans (le_max_right _ _) hm
    have hcond := torus_section_condH_le_log_three_pow (hL₀ m) (hQ m) (H m) (hm₁ m hm1) (sec m)
    rcases pg.hRuleA_grading_contraction m (H m) (σ m) (hσ_mk m)
        (torusBoxIdx (k := 2 * d) (L₀ m) (Q m)) (sec m).clustRead with
      ⟨inp₁, inp₂, d₁₂, ht₁, ht₂, hLP₁, hLP₂, hLQ₁, hLQ₂, htri, hgradA⟩
    have hgradB : pg.quotGrade m (H m) (σ m) (sec m).clustRead = hcard m :=
      pg.hRuleB_split_product m (H m) (σ m) (hσ_mk m) (sec m).assign
    have hdiff₁ : inp₁.L_P - inp₁.L_Q =
        condH (torusBoxIdx (L₀ m) (Q m)) (sec m).clustRead := by rw [hLP₁, hLQ₁]; rfl
    have hdiff₂ : inp₂.L_P - inp₂.L_Q =
        condH (sec m).clustRead (torusBoxIdx (L₀ m) (Q m)) := by
      rw [hLP₂, hLQ₂, shannonH_prod_comm (torusBoxIdx (L₀ m) (Q m)) (sec m).clustRead]; rfl
    have hmr := Proofs.lem_4_1_mixed_refine_proof.2 inp₁ inp₂ d₁₂
      (by rw [ht₁, ht₂]) (by rw [hLP₁, hLP₂])
      (by rw [hdiff₁]; exact hcond.2.2.1.1)
      (by rw [hdiff₂]; exact hcond.2.2.2.1) htri
    rw [ht₁, hdiff₁, hdiff₂] at hmr
    have hsqrt_sum :
        Real.sqrt (condH (torusBoxIdx (L₀ m) (Q m)) (sec m).clustRead) +
          Real.sqrt (condH (sec m).clustRead (torusBoxIdx (L₀ m) (Q m))) ≤
        2 * Real.sqrt (Real.log ((3 ^ (2 * d) : ℕ) : ℝ)) := by
      have h1 := Real.sqrt_le_sqrt hcond.2.2.1.2
      have h2 := Real.sqrt_le_sqrt hcond.2.2.2.2
      linarith
    have hden_pos : 0 < Real.sqrt (rScale m) := Real.sqrt_pos.mpr (hm₂ m hm2)
    have hbox_clust :
        |pg.quotGrade m (H m) (σ m) (torusBoxIdx (k := 2 * d) (L₀ m) (Q m)) - hcard m| ≤
        K / Real.sqrt (rScale m) := by
      rw [← hgradB]
      refine hgradA.trans ?_
      calc pg.C_conv * d₁₂
          ≤ pg.C_conv * ((pg.C_read / Real.sqrt (rScale m)) *
              (Real.sqrt (condH (torusBoxIdx (L₀ m) (Q m)) (sec m).clustRead) +
               Real.sqrt (condH (sec m).clustRead (torusBoxIdx (L₀ m) (Q m))))) :=
            mul_le_mul_of_nonneg_left hmr pg.hC_conv
        _ ≤ pg.C_conv * ((pg.C_read / Real.sqrt (rScale m)) *
              (2 * Real.sqrt (Real.log ((3 ^ (2 * d) : ℕ) : ℝ)))) :=
            mul_le_mul_of_nonneg_left
              (mul_le_mul_of_nonneg_left hsqrt_sum (div_nonneg pg.hC_read_pos.le hden_pos.le))
              pg.hC_conv
        _ = K / Real.sqrt (rScale m) := by simp only [K]; ring
    have hC : |gActual m - pg.quotGrade m (H m) (σ m) (torusBoxIdx (k := 2 * d) (L₀ m) (Q m))| ≤
        C_qLen * dist_box m := by
      rw [← hquotLen_box_cal m (σ m) (hσ_mk m)]
      exact (hquotLen_lip m (gradeQuot m (σ m) (uActual m)) (gradeQuot m (σ m) (uStep m))).trans
        (mul_le_mul_of_nonneg_left
          ((hgradeQuot_nonexp m (σ m) (hσ_mk m) (uActual m) (uStep m)).trans (huDist_le m))
          hC_qLen)
    calc |gActual m - hcard m|
        = |(gActual m - pg.quotGrade m (H m) (σ m) (torusBoxIdx (k := 2 * d) (L₀ m) (Q m))) +
            (pg.quotGrade m (H m) (σ m) (torusBoxIdx (k := 2 * d) (L₀ m) (Q m)) - hcard m)| := by
          ring_nf
      _ ≤ |gActual m - pg.quotGrade m (H m) (σ m) (torusBoxIdx (k := 2 * d) (L₀ m) (Q m))| +
            |pg.quotGrade m (H m) (σ m) (torusBoxIdx (k := 2 * d) (L₀ m) (Q m)) - hcard m| :=
          abs_add_le _ _
      _ ≤ C_qLen * dist_box m + K / Real.sqrt (rScale m) := add_le_add hC hbox_clust
  have hdiff_atTop : Filter.Tendsto (fun m => gActual m - hcard m) Filter.atTop (nhds 0) := by
    rw [Metric.tendsto_atTop]
    intro ε hε
    rcases hdist_box_ev (ε / 2) (by positivity) with ⟨M₁, hM₁⟩
    rcases hrScale_tendsto (((K + 1) / (ε / 2)) ^ 2 + 1) with ⟨N₄, hN₄⟩
    refine ⟨max (max m₁ m₂) (max M₁ N₄), fun m hm => ?_⟩
    have hm12 : max m₁ m₂ ≤ m := le_trans (le_max_left _ _) hm
    have hmM1 : M₁ ≤ m := le_trans (le_max_left _ _) (le_trans (le_max_right _ _) hm)
    have hmN4 : N₄ ≤ m := le_trans (le_max_right _ _) (le_trans (le_max_right _ _) hm)
    have hK_lt : K / Real.sqrt (rScale m) < ε / 2 := by
      have hr_ge : ((K + 1) / (ε / 2)) ^ 2 + 1 ≤ rScale m := hN₄ m hmN4
      have hsq_pos : 0 < (K + 1) / (ε / 2) := by positivity
      have hsqrt_gt : (K + 1) / (ε / 2) < Real.sqrt (rScale m) := by
        rw [← Real.sqrt_sq hsq_pos.le]
        exact Real.sqrt_lt_sqrt (sq_nonneg _) (by linarith)
      have hden_pos : 0 < Real.sqrt (rScale m) := lt_trans hsq_pos hsqrt_gt
      rw [div_lt_iff₀ hden_pos]
      have h1' : K + 1 < (ε / 2) * Real.sqrt (rScale m) := by
        rwa [div_lt_iff₀ (by positivity : (0 : ℝ) < ε / 2), mul_comm] at hsqrt_gt
      linarith
    have htot_m := htot m hm12
    have hdist_m := hM₁ m hmM1
    rw [Real.dist_eq, sub_zero]
    linarith
  have hdiff_U : Filter.Tendsto (fun m => gActual m - hcard m) (U_col : Filter ℕ) (nhds 0) :=
    hdiff_atTop.mono_left hU_atTop
  have hlim_logCard : Filter.Tendsto gActual (U_col : Filter ℕ) (nhds (W.logCard G)) := by
    have hsum := hdiff_U.add hH_logCard_tendsto
    simpa [hcard, sub_add_cancel, zero_add] using hsum
  have hR_size : W.size R = W.logCard G := tendsto_nhds_unique hlim_R hlim_logCard
  have hR_eq_hot : R = W.hot G :=
    W.eq_of_le_of_size_eq (W.le_hot R) (hR_size.trans (W.size_hot G).symm)
  have hpush_eq_hot : W.pushforward q J = W.hot G :=
    W.le_antisymm (W.le_hot _) (hR_eq_hot ▸ hR_le_push)
  exact ⟨hpush_eq_hot, R, hR_rep, hR_eq_hot⟩

/-- **Tail-Deficit Pushforward Hotness Theorem (Zero Ordinary-Limit Assumptions):**
Specialized from `pushforward_hot_of_ultrafilter_joint_tail_deficit` when `dist_box m → 0`
along `Filter.atTop`: needs ONLY the single tail-deficit comparison
`∃ m ≥ M, D ≤ c_m - g_m + ε` (neither `g_m` nor `c_m` needs an ordinary `atTop` limit!). -/
theorem pushforward_hot_of_source_distance_and_tail_deficit
    {W : WireOrderSystem} {AU G : W.Obj} {d : ℕ}
    {L₀ Q : ℕ → ℕ} {hL₀ : ∀ m, 0 < L₀ m} {hQ : ∀ m, 0 < Q m}
    {rScale : ℕ → ℝ}
    (pg : PreQuotientSourceMarkerGrading W AU d L₀ Q hL₀ hQ rScale)
    (prodMarker : W.State AU)
    (q : W.Hom AU G)
    (H : ∀ m, AddSubgroup (Fin (2 * d) → ZMod (Q m * L₀ m)))
    (dist_box : ℕ → ℝ)
    (hdist_box_tendsto : Filter.Tendsto dist_box Filter.atTop (nhds 0))
    (hSource_contract :
      ∀ (m : ℕ)
        (σ : ((Fin (2 * d) → ZMod (Q m * L₀ m)) ⧸ H m) → (Fin (2 * d) → ZMod (Q m * L₀ m))),
        (∀ z, QuotientAddGroup.mk (s := H m) (σ z) = z) →
        let _ : NeZero (Q m) := ⟨(hQ m).ne'⟩
        let _ := pg.instFinAlpha prodMarker m
        let _ := pg.instDecAlpha prodMarker m
        |pg.quotGrade m (H m) σ (pg.sourceRead prodMarker m) -
          pg.quotGrade m (H m) σ (torusBoxIdx (k := 2 * d) (L₀ m) (Q m))| ≤
          pg.C_conv * dist_box m)
    (hTail_deficit :
      ∀ (σ : ∀ m, ((Fin (2 * d) → ZMod (Q m * L₀ m)) ⧸ H m) → (Fin (2 * d) → ZMod (Q m * L₀ m))),
        (∀ m z, QuotientAddGroup.mk (s := H m) (σ m z) = z) →
        ∀ ε : ℝ, 0 < ε → ∀ M : ℕ, ∃ m : ℕ, M ≤ m ∧
          W.logCard G - W.size (W.pushforward q prodMarker) ≤
            subgroupLogCardRatio (Nat.mul_pos (hQ m) (hL₀ m)) (H m) (rScale m) -
              (let _ := pg.instFinAlpha prodMarker m
               let _ := pg.instDecAlpha prodMarker m
               pg.quotGrade m (H m) (σ m) (pg.sourceRead prodMarker m)) + ε)
    (hH_sep_eventually : ∃ m₁ : ℕ, ∀ m : ℕ, m₁ ≤ m → ∀ h ∈ H m, h ≠ 0 → L₀ m < torusDist h 0)
    (hrScale_pos_eventually : ∃ m₂ : ℕ, ∀ m : ℕ, m₂ ≤ m → 0 < rScale m)
    (hrScale_tendsto : ∀ R : ℝ, ∃ m₀ : ℕ, ∀ m, m₀ ≤ m → R ≤ rScale m) :
    W.pushforward q prodMarker = W.hot G := by
  have heps_tendsto : Filter.Tendsto (fun m => pg.C_conv * dist_box m) Filter.atTop (nhds 0) := by
    simpa using hdist_box_tendsto.const_mul pg.C_conv
  refine pushforward_hot_of_ultrafilter_joint_tail_deficit pg prodMarker q H dist_box
    hSource_contract ?_ hH_sep_eventually hrScale_pos_eventually hrScale_tendsto
  intro σ hσ ε hε M
  rcases Metric.tendsto_atTop.mp heps_tendsto ε hε with ⟨N, hN⟩
  rcases hTail_deficit σ hσ ε hε (max M N) with ⟨m, hm, hdef⟩
  refine ⟨m, le_trans (le_max_left _ _) hm, hdef, ?_⟩
  have h1 : |pg.C_conv * dist_box m| < ε := by
    have := hN m (le_trans (le_max_right _ _) hm)
    simpa [Real.dist_eq] using this
  exact le_trans (le_abs_self _) h1.le

/-- **Nonprincipal Ultrafilter Tail Comparison:**
Along any nonprincipal ultrafilter `𝒰 : Ultrafilter ℕ` (`∀ M, {m | M ≤ m} ∈ 𝒰`), if a real
sequence `f : ℕ → ℝ` has ultralimit `L`, then every neighborhood of `L` meets every tail
`{m | M ≤ m}`; in particular, `∀ ε > 0, ∀ M, ∃ m ≥ M, L ≤ f m + ε`. -/
theorem tail_deficit_of_ultrafilter_tendsto
    (𝒰 : Ultrafilter ℕ) (hnonprinc : ∀ M : ℕ, {m : ℕ | M ≤ m} ∈ 𝒰)
    (f : ℕ → ℝ) (L : ℝ) (hf : Filter.Tendsto f 𝒰 (nhds L)) :
    ∀ ε : ℝ, 0 < ε → ∀ M : ℕ, ∃ m : ℕ, M ≤ m ∧ |f m - L| < ε ∧ L ≤ f m + ε := by
  intro ε hε M
  have hball : {m : ℕ | |f m - L| < ε} ∈ (𝒰 : Filter ℕ) := by
    have hmem : Metric.ball L ε ∈ nhds L := Metric.ball_mem_nhds L hε
    have hpre : f ⁻¹' Metric.ball L ε ∈ (𝒰 : Filter ℕ) := hf hmem
    have heq : f ⁻¹' Metric.ball L ε = {m : ℕ | |f m - L| < ε} := by
      ext m; simp [Metric.mem_ball, Real.dist_eq]
    rwa [heq] at hpre
  have hinter : ({m : ℕ | M ≤ m} ∩ {m : ℕ | |f m - L| < ε}) ∈ (𝒰 : Filter ℕ) :=
    Filter.inter_mem (hnonprinc M) hball
  rcases Filter.nonempty_of_mem hinter with ⟨m, hmM, hmball⟩
  have hmb : |f m - L| < ε := hmball
  refine ⟨m, hmM, hmb, ?_⟩
  have h1 : L - f m ≤ |f m - L| := by
    rw [abs_sub_comm]
    exact le_abs_self _
  linarith

/-- **Alternating-Kernel Scope Witness:**
Models the alternating zero/whole kernel sequence (`a m = 0` on even `m`, `a m = c > 0` on odd `m`):
proves `a` has NO ordinary `Filter.atTop` limit, yet along ANY nonprincipal ultrafilter
`𝒰 : Ultrafilter ℕ` it has an ultralimit `L ∈ {0, c}` and satisfies the tail-deficit comparison! -/
theorem alternating_kernel_ultrafilter_tail_deficit_no_ordinary_limit
    (c : ℝ) (hc : 0 < c)
    (𝒰 : Ultrafilter ℕ) (hnonprinc : ∀ M : ℕ, {m : ℕ | M ≤ m} ∈ 𝒰) :
    let a : ℕ → ℝ := fun m => if Even m then 0 else c
    (∀ L : ℝ, ¬ Filter.Tendsto a Filter.atTop (nhds L)) ∧
    (∃ L : ℝ, (L = 0 ∨ L = c) ∧ Filter.Tendsto a 𝒰 (nhds L) ∧
      ∀ ε : ℝ, 0 < ε → ∀ M : ℕ, ∃ m : ℕ, M ≤ m ∧ L ≤ a m + ε) := by
  intro a
  constructor
  · intro L hL
    have hε : 0 < c / 2 := by positivity
    rcases Metric.tendsto_atTop.mp hL (c / 2) hε with ⟨N, hN⟩
    have heven : Even (2 * N) := ⟨N, by ring⟩
    have hodd : ¬ Even (2 * N + 1) := by
      intro ⟨k, hk⟩; omega
    have h1 : |0 - L| < c / 2 := by
      have := hN (2 * N) (by omega)
      simpa [a, heven, Real.dist_eq] using this
    have h2 : |c - L| < c / 2 := by
      have := hN (2 * N + 1) (by omega)
      simpa [a, hodd, Real.dist_eq] using this
    have htri : |c - 0| ≤ |c - L| + |0 - L| := by
      have := abs_sub_le c L 0
      rw [abs_sub_comm L 0] at this
      exact this
    rw [sub_zero, abs_of_pos hc] at htri
    linarith
  · rcases Ultrafilter.mem_or_compl_mem 𝒰 {m : ℕ | Even m} with hev | hodd
    · refine ⟨0, Or.inl rfl, ?_, ?_⟩
      · have hconst : Filter.Tendsto (fun _ : ℕ => (0 : ℝ)) 𝒰 (nhds 0) := tendsto_const_nhds
        refine hconst.congr' ?_
        filter_upwards [hev] with m hm
        simp [a, hm]
      · have ht : Filter.Tendsto a 𝒰 (nhds 0) := by
          have hconst : Filter.Tendsto (fun _ : ℕ => (0 : ℝ)) 𝒰 (nhds 0) := tendsto_const_nhds
          refine hconst.congr' ?_
          filter_upwards [hev] with m hm
          simp [a, hm]
        intro ε hε M
        rcases tail_deficit_of_ultrafilter_tendsto 𝒰 hnonprinc a 0 ht ε hε M with ⟨m, hm, _, hle⟩
        exact ⟨m, hm, hle⟩
    · refine ⟨c, Or.inr rfl, ?_, ?_⟩
      · have hconst : Filter.Tendsto (fun _ : ℕ => c) 𝒰 (nhds c) := tendsto_const_nhds
        refine hconst.congr' ?_
        filter_upwards [hodd] with m hm
        have hnot : ¬ Even m := hm
        simp [a, hnot]
      · have ht : Filter.Tendsto a 𝒰 (nhds c) := by
          have hconst : Filter.Tendsto (fun _ : ℕ => c) 𝒰 (nhds c) := tendsto_const_nhds
          refine hconst.congr' ?_
          filter_upwards [hodd] with m hm
          have hnot : ¬ Even m := hm
          simp [a, hnot]
        intro ε hε M
        rcases tail_deficit_of_ultrafilter_tendsto 𝒰 hnonprinc a c ht ε hε M with ⟨m, hm, _, hle⟩
        exact ⟨m, hm, hle⟩

end IntegralMTBrauer
