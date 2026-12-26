-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import IntegralMTBrauer.Defs.MixedTransport
public import IntegralMTBrauer.Defs.C97Interfaces
public import IntegralMTBrauer.C97.C97_BoxWireModel
public import IntegralMTBrauer.C97.C97_QuotientGradingModel
public import IntegralMTBrauer.C97.C97_LinkedWireBounds

import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Order.Filter.Ultrafilter.Basic
import Mathlib.Tactic

namespace IntegralMTBrauer

@[expose] public section

/-! ### Actual-Scale Bounded Cover and Strict Model Witnesses for `C97_LinkedWireBounds`

1. **Part 1 — Actual-Scale Bounded Cover (`u = ⌊log₂ k⌋`, `K = w`) for `cold_torsion_induction_of_pow2_arrows`:**
   - `actual_scale_bounded_cover_of_weight`: for `2 ≤ k`, `u := ⌊log₂ k⌋`, `s := ⌊(w/2) log₂ k⌋`,
     and `a := ⌊B log₂ k⌋`, proves `log₂ k ≤ 2 * u`, hence `s ≤ w * u` (constant cover `K = w`),
     and `s + u ≤ a` whenever `(w : ℝ) / 2 + 1 ≤ B` (in particular whenever `(w : ℝ) + 1 ≤ B`).
   - `actual_scale_cold_torsion_induction`: plugs `actual_scale_bounded_cover_of_weight`
     directly into `C97_LinkedWireBounds.cold_torsion_induction_of_pow2_arrows` on actual scales
     `k_m ≥ 2` without any abstract `K` or `hK_cover` assumption.
2. **Part 2 — Strict `2d / 4d / 6d` Witness for `capacity_coherence_of_ultrafilter_quotient_grading`
   with the Actual Pontryagin Annihilator:**
   - `qgCondHPreQuotientGrading`: constructs a concrete `PreQuotientSourceMarkerGrading` on
     `Fin (2 * d) → ZMod (qgQ m * qgL m)` (`1 ≤ d`, `C_read = 1`, `C_conv = √(6 d)`) via exact
     conditional Shannon entropy `condH R (mk' H) / log (qgK m)`.
   - `strict_2d_4d_6d_single_quotient_witness`: for EVERY `d ≥ 1`, on `qgScaleData` (defining free
     ultrafilter `V = Ultrafilter.of Filter.atTop`, successor-shifted ultrafilter `U = V.map Nat.succ`,
     parity set `E ∈ U` with `Eᶜ ∈ V`, kernel `K_split m = if m ∈ E then qgSepKernel (2 * d) m else ⊥`,
     and ACTUAL annihilator `H m = pontryaginAnnihilator (K_split m)`), instantiates EVERY
     hypothesis of `capacity_coherence_of_ultrafilter_quotient_grading` and proves the strict chain
     `c_E = 2 * d = W.size R < W.size (W.pushforward q J) = 4 * d < W.logCard (G / K_split) = 6 * d`.
3. **Part 3 — Non-Droppable Ambient-Capacity Witness for `combined_prod_size_lt_ambient_of_weight_shift`:**
   - `capacity_identity_needed_for_nonhot_witness`: concrete `d = 1` witness (`B = 1`, `C = 2`,
     `ν = 1`, `w = h_idx = R₀ = 0`, `2 d (B + C + 1 / ν) = 8`) on `qgScaleData` (`W.logCard G = 6`)
     satisfying all remaining (non-capacity) hypotheses of `combined_prod_size_lt_ambient_of_weight_shift`
     with `J = W.hot G` (`W.size J = 6 < 8`), showing that the remaining premises alone do not
     rule out `J = W.hot U` (some ambient-capacity lower bound such as `W.logCard U > d (W.size Z - w)`
     or `W.logCard U ≥ 2 d (B + C + 1 / ν)` is needed; the capacity premise cannot simply be dropped).
4. **Part 4 — All-Kernel Refutation of Complementary Ultrafilter (`U ≠ V`):**
   - `all_kernel_refutes_complementary_ultrafilter`: on `qgScaleData` (`V = qgScaleData.U`,
     `U = V.map Nat.succ`, parity split `E ∈ U` with `Eᶜ ∈ V`), defines
     `K_triv m := if m ∈ E then qgSepKernel (2 * d) m else ⊤` (trivial quotient on `Eᶜ`),
     computes `W.logCard (G / K_triv) = 0` along `V`, and proves explicit `False` if the
     `U`-representative quotient-grading hypotheses of `capacity_coherence_of_ultrafilter_quotient_grading`
     hold for `K_triv` at any `d ≥ 1` (`2 * d ≤ W.logCard (G / K_triv) = 0`, contradiction).
5. **Part 5 — Sharpened Ambient-Capacity Lower-Bound Theorems:**
   - `combined_prod_nonhot_of_capacity_gt` and `combined_prod_nonhot_of_capacity_ge_weight_shift`:
     proves that in `C97_LinkedWireBounds`'s coordinate-peeling setup, ANY ambient-capacity lower
     bound `d * (W.size Z - w) < W.logCard U` (and as a corollary `2 * d * (B + C + 1 / ν) ≤ W.logCard U`
     under `W.size Z = 2 * (C + h_idx + 1 / ν)`, `h_idx ≤ R₀`, `1 ≤ B - R₀`, `d ≥ 1`) already proves
     `W.size J < W.logCard U ∧ J ≠ W.hot U` without requiring exact equality.
6. **Part 6 — Signed vs. Unsigned Pontryagin Annihilator (`v1` line 1276):**
   - `imagNegHalf`: coordinate involution fixing `0 .. d - 1` and negating `d .. 2d - 1`.
   - `signedPontryaginAnnihilator`: split-sign annihilator `∑_{k<d} h_k x_k - ∑_{k<d} h_{d+k} x_{d+k} = 0`.
   - `signedPontryaginAnnihilator_eq_of_imagNeg_stable`: proves
     `signedPontryaginAnnihilator K = pontryaginAnnihilator K` whenever `K` is `imagNegHalf`-stable.
   - `ker_qB_imagNeg_stable` & `signedPontryaginAnnihilator_ker_qB_eq`: proves `imagNegHalf`-stability
     for Lemma 5.1's concrete kernel `K = ker(q ∘ B)`, hence
     `signedPontryaginAnnihilator K = pontryaginAnnihilator K = adaptedColKerAnn ...`.
   - `signed_ne_unsigned_pontryaginAnnihilator_diag_witness`: concrete `d = 1`, `N = 3` diagonal
     subgroup `K = { x | x 0 = x 1 }` witnessing `signedPontryaginAnnihilator K ≠ pontryaginAnnihilator K`. -/

/-! #### Part 1: Actual-Scale Bounded Cover (`u = ⌊log₂ k⌋`, `K = w`) -/

section ActualScaleBoundedCoverPart1

/-- **Actual-Scale Bounded Cover and Headroom (`k ≥ 2`, `u = ⌊log₂ k⌋`, `K = w`):**
For any real `k ≥ 2`, weight `w : ℕ`, and `B : ℝ`:
1. `1 ≤ ⌊log₂ k⌋` and `log₂ k ≤ 2 * ⌊log₂ k⌋`;
2. `⌊(w / 2) * log₂ k⌋ ≤ w * ⌊log₂ k⌋` (bounded cover with integer constant `K = w`);
3. Whenever `(w : ℝ) / 2 + 1 ≤ B` (in particular whenever `(w : ℝ) + 1 ≤ B`),
   `⌊(w / 2) * log₂ k⌋ + ⌊log₂ k⌋ ≤ ⌊B * log₂ k⌋`. -/
theorem actual_scale_bounded_cover_of_weight
    {w : ℕ} {B k : ℝ} (hk : 2 ≤ k) :
    let u : ℕ := Nat.floor (Real.logb 2 k)
    let s : ℕ := Nat.floor (((w : ℝ) / 2) * Real.logb 2 k)
    let a : ℕ := Nat.floor (B * Real.logb 2 k)
    1 ≤ u ∧
    Real.logb 2 k ≤ 2 * (u : ℝ) ∧
    s ≤ w * u ∧
    ((w : ℝ) / 2 + 1 ≤ B → s + u ≤ a) ∧
    ((w : ℝ) + 1 ≤ B → s + u ≤ a) := by
  intro u s a
  have hlog_ge1 : 1 ≤ Real.logb 2 k := by
    rw [← Real.logb_self_eq_one one_lt_two]
    exact Real.logb_le_logb_of_le one_lt_two zero_lt_two hk
  have hu_ge1 : 1 ≤ u := Nat.one_le_iff_ne_zero.mpr (by
    intro h0
    have hlt := Nat.lt_floor_add_one (Real.logb 2 k)
    change Real.logb 2 k < (u : ℝ) + 1 at hlt
    rw [h0] at hlt
    simp at hlt
    linarith)
  have hu_ge1R : (1 : ℝ) ≤ (u : ℝ) := Nat.one_le_cast.mpr hu_ge1
  have hlog_le_2u : Real.logb 2 k ≤ 2 * (u : ℝ) := by
    have hlt := Nat.lt_floor_add_one (Real.logb 2 k)
    change Real.logb 2 k < (u : ℝ) + 1 at hlt
    linarith
  have hs_le_wu : s ≤ w * u := by
    apply Nat.floor_le_of_le
    push_cast
    have hw_nn : (0 : ℝ) ≤ (w : ℝ) / 2 := by positivity
    calc ((w : ℝ) / 2) * Real.logb 2 k
        ≤ ((w : ℝ) / 2) * (2 * (u : ℝ)) := mul_le_mul_of_nonneg_left hlog_le_2u hw_nn
      _ = (w : ℝ) * (u : ℝ) := by ring
  have hhead : (w : ℝ) / 2 + 1 ≤ B → s + u ≤ a := by
    intro hB
    apply Nat.le_floor
    push_cast
    have hs_le : (s : ℝ) ≤ ((w : ℝ) / 2) * Real.logb 2 k :=
      Nat.floor_le (by positivity)
    have hu_le : (u : ℝ) ≤ Real.logb 2 k :=
      Nat.floor_le (by linarith)
    have hlog_nn : 0 ≤ Real.logb 2 k := by linarith
    calc (s : ℝ) + (u : ℝ)
        ≤ ((w : ℝ) / 2) * Real.logb 2 k + Real.logb 2 k := add_le_add hs_le hu_le
      _ = ((w : ℝ) / 2 + 1) * Real.logb 2 k := by ring
      _ ≤ B * Real.logb 2 k := mul_le_mul_of_nonneg_right hB hlog_nn
  have hhead_w1 : (w : ℝ) + 1 ≤ B → s + u ≤ a := fun hB =>
    hhead (by linarith [Nat.cast_nonneg (α := ℝ) w])
  exact ⟨hu_ge1, hlog_le_2u, hs_le_wu, hhead, hhead_w1⟩

/-- **Actual-Scale Cold Torsion Induction (Discharging `K` and `hK_cover`):**
Applies `C97_LinkedWireBounds.cold_torsion_induction_of_pow2_arrows` directly on actual scales
`kSeq m ≥ 2` with `uSeq m = ⌊log₂ (kSeq m)⌋`, `sSeq m = ⌊(w / 2) log₂ (kSeq m)⌋`,
`aSeq m = ⌊B log₂ (kSeq m)⌋`, and `(w : ℝ) / 2 + 1 ≤ B` (using integer cover `K = w`). -/
theorem actual_scale_cold_torsion_induction
    {W : WireOrderSystem} {kSeq : ℕ → ℝ} (hk : ∀ m, 2 ≤ kSeq m)
    {w : ℕ} {B : ℝ} (hB : (w : ℝ) / 2 + 1 ≤ B)
    (bSeq ℓSeq : ℕ → ℕ) (hℓ : ∀ m, 0 < ℓSeq m)
    (real : FiniteWireSeqRealization W kSeq
      (fun m => 2 ^ (Nat.floor (B * Real.logb 2 (kSeq m)) + bSeq m) * ℓSeq m))
    (M Z : W.State (real.realObj (MixedSubquotSeq.fullSeq 2
      (fun m => 2 ^ (Nat.floor (B * Real.logb 2 (kSeq m)) + bSeq m) * ℓSeq m))))
    (harrows : ∀ tSeq : ℕ → ℕ, (∀ m, tSeq m ≤ Nat.floor (((w : ℝ) / 2) * Real.logb 2 (kSeq m))) →
      W.Arrow (real.realHom (pow2MulSeqHom tSeq)) M Z)
    (hZ_cold :
      let aSeq := fun m => Nat.floor (B * Real.logb 2 (kSeq m))
      let uSeq := fun m => Nat.floor (Real.logb 2 (kSeq m))
      let G := MixedSubquotSeq.fullSeq 2 (fun m => 2 ^ (aSeq m + bSeq m) * ℓSeq m)
      W.size (W.restrict (real.realHom (G.subIncl
        (fun m => mixedLowBinSub (aSeq m) (bSeq m) (uSeq m) (ℓSeq m))
        (fun _ => bot_le) (fun _ => le_top))) Z) = 0) :
    let aSeq := fun m => Nat.floor (B * Real.logb 2 (kSeq m))
    let sSeq := fun m => Nat.floor (((w : ℝ) / 2) * Real.logb 2 (kSeq m))
    let uSeq := fun m => Nat.floor (Real.logb 2 (kSeq m))
    let G := MixedSubquotSeq.fullSeq 2 (fun m => 2 ^ (aSeq m + bSeq m) * ℓSeq m)
    W.size (W.restrict (real.realHom (G.subIncl
      (fun m => mixedLowBinSub (aSeq m) (bSeq m) (sSeq m) (ℓSeq m))
      (fun _ => bot_le) (fun _ => le_top))) M) = 0 ∧
    W.size (W.restrict (real.realHom (G.subIncl
      (fun m => mixedLowBinSub (aSeq m) (bSeq m) (sSeq m + uSeq m) (ℓSeq m))
      (fun _ => bot_le) (fun _ => le_top))) M) = 0 := by
  let aSeq := fun m => Nat.floor (B * Real.logb 2 (kSeq m))
  let sSeq := fun m => Nat.floor (((w : ℝ) / 2) * Real.logb 2 (kSeq m))
  let uSeq := fun m => Nat.floor (Real.logb 2 (kSeq m))
  exact cold_torsion_induction_of_pow2_arrows aSeq bSeq sSeq uSeq ℓSeq hℓ w
    (fun m => (actual_scale_bounded_cover_of_weight (w := w) (B := B) (hk m)).2.2.1)
    ⟨0, fun m _ => (actual_scale_bounded_cover_of_weight (w := w) (B := B) (hk m)).2.2.2.1 hB⟩
    real M Z harrows hZ_cold

end ActualScaleBoundedCoverPart1

/-! #### Part 2: Strict `2d / 4d / 6d` Witness for `capacity_coherence_of_ultrafilter_quotient_grading` -/

section StrictSingleQuotientWitnessPart2

local instance instNeZeroQgQ' (m : ℕ) : NeZero (qgQ m) := ⟨by have := qgQ_ge_16 m; omega⟩
local instance instNeZeroQgL' (m : ℕ) : NeZero (qgL m) := ⟨by have := qgL_ge_16 m; omega⟩
local instance instNeZeroQgN' (m : ℕ) : NeZero (qgN m) := ⟨(qgN_pos m).ne'⟩
local instance instNeZeroQgQL' (m : ℕ) : NeZero (qgQ m * qgL m) := ⟨(qgN_pos m).ne'⟩
local instance instNeZeroQgDataN' (m : ℕ) : NeZero (qgScaleData.NSeq m) := ⟨(qgN_pos m).ne'⟩

private lemma shannonH_nonneg_local {Ω α : Type*} [Fintype Ω] [Fintype α] [DecidableEq α]
    (R : Ω → α) : 0 ≤ shannonH R := by
  unfold shannonH
  rw [neg_nonneg]
  refine Finset.sum_nonpos (fun a _ => ?_)
  have hp0 : 0 ≤ readingProb R a := by unfold readingProb; positivity
  have hp1 : readingProb R a ≤ 1 := by
    unfold readingProb readingFiber
    by_cases h0 : Fintype.card Ω = 0
    · simp [h0]
    · rw [div_le_one (Nat.cast_pos.mpr (Nat.pos_of_ne_zero h0))]
      exact Nat.cast_le.mpr (Finset.card_filter_le _ _)
  exact mul_nonpos_of_nonneg_of_nonpos hp0 (Real.log_nonpos hp0 hp1)

private lemma shannonH_strong_subadd_local {Ω γ α β : Type*}
    [Fintype Ω] [Nonempty Ω] [Fintype γ] [Fintype α] [Fintype β]
    [DecidableEq γ] [DecidableEq α] [DecidableEq β]
    (Z : Ω → γ) (R₁ : Ω → α) (R₂ : Ω → β) :
    shannonH (fun ω => (Z ω, R₁ ω)) - shannonH (fun ω => (Z ω, R₂ ω)) ≤
      shannonH (fun ω => (R₁ ω, R₂ ω)) - shannonH R₂ := by
  classical
  have hmono : shannonH (fun ω => (Z ω, R₁ ω)) ≤ shannonH (fun ω => ((Z ω, R₁ ω), R₂ ω)) := by
    have hc := condH_nonneg R₂ (fun ω => (Z ω, R₁ ω))
    unfold condH at hc
    rw [shannonH_prod_comm R₂ (fun ω => (Z ω, R₁ ω))] at hc
    linarith
  suffices hssa :
      0 ≤ (shannonH (fun ω => (R₁ ω, R₂ ω)) - shannonH R₂) -
          (shannonH (fun ω => ((Z ω, R₁ ω), R₂ ω)) - shannonH (fun ω => (Z ω, R₂ ω))) by
    linarith
  let X3 : Ω → (γ × α) × β := fun ω => ((Z ω, R₁ ω), R₂ ω)
  let X12 : Ω → α × β := fun ω => (R₁ ω, R₂ ω)
  let Xz2 : Ω → γ × β := fun ω => (Z ω, R₂ ω)
  have hmarg_z2 : ∀ (z : γ) (r₂ : β),
      Finset.univ.sum (fun r₁ : α => readingProb X3 ((z, r₁), r₂)) = readingProb Xz2 (z, r₂) := by
    intro z r₂
    unfold readingProb
    rw [← Finset.sum_div]
    congr 1
    have hcard : Finset.univ.sum (fun r₁ : α => (readingFiber X3 ((z, r₁), r₂)).card) =
        (readingFiber Xz2 (z, r₂)).card := by
      rw [← Finset.card_biUnion]
      · congr 1; ext ω; simp [readingFiber, X3, Xz2, Prod.ext_iff]
      · intro a _ b _ hab
        exact Finset.disjoint_left.mpr fun ω h1 h2 => by
          simp only [readingFiber, Finset.mem_filter, X3, Prod.ext_iff] at h1 h2
          exact hab (h1.2.1.2.symm.trans h2.2.1.2)
    exact_mod_cast hcard
  have hmarg_12 : ∀ (r₁ : α) (r₂ : β),
      Finset.univ.sum (fun z : γ => readingProb X3 ((z, r₁), r₂)) = readingProb X12 (r₁, r₂) := by
    intro r₁ r₂
    unfold readingProb
    rw [← Finset.sum_div]
    congr 1
    have hcard : Finset.univ.sum (fun z : γ => (readingFiber X3 ((z, r₁), r₂)).card) =
        (readingFiber X12 (r₁, r₂)).card := by
      rw [← Finset.card_biUnion]
      · congr 1; ext ω; simp [readingFiber, X3, X12, Prod.ext_iff]
      · intro a _ b _ hab
        exact Finset.disjoint_left.mpr fun ω h1 h2 => by
          simp only [readingFiber, Finset.mem_filter, X3, Prod.ext_iff] at h1 h2
          exact hab (h1.2.1.1.symm.trans h2.2.1.1)
    exact_mod_cast hcard
  have hmarg_2_from_z2 : ∀ r₂ : β,
      Finset.univ.sum (fun z : γ => readingProb Xz2 (z, r₂)) = readingProb R₂ r₂ := by
    intro r₂; unfold readingProb; rw [← Finset.sum_div]; congr 1
    exact_mod_cast sum_jointFiber_card_left Z R₂ r₂
  have hmarg_2_from_12 : ∀ r₂ : β,
      Finset.univ.sum (fun r₁ : α => readingProb X12 (r₁, r₂)) = readingProb R₂ r₂ := by
    intro r₂; unfold readingProb; rw [← Finset.sum_div]; congr 1
    exact_mod_cast sum_jointFiber_card_left R₁ R₂ r₂
  have hH3 : shannonH X3 =
      - Finset.univ.sum fun r₂ : β => Finset.univ.sum fun z : γ => Finset.univ.sum fun r₁ : α =>
          readingProb X3 ((z, r₁), r₂) * Real.log (readingProb X3 ((z, r₁), r₂)) := by
    unfold shannonH; congr 1; rw [Fintype.sum_prod_type_right]
    refine Finset.sum_congr rfl fun r₂ _ => by rw [Fintype.sum_prod_type]
  have hH12 : shannonH X12 =
      - Finset.univ.sum fun r₂ : β => Finset.univ.sum fun z : γ => Finset.univ.sum fun r₁ : α =>
          readingProb X3 ((z, r₁), r₂) * Real.log (readingProb X12 (r₁, r₂)) := by
    unfold shannonH; congr 1; rw [Fintype.sum_prod_type_right]
    refine Finset.sum_congr rfl fun r₂ _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun r₁ _ => by rw [← Finset.sum_mul, hmarg_12]
  have hHz2 : shannonH Xz2 =
      - Finset.univ.sum fun r₂ : β => Finset.univ.sum fun z : γ => Finset.univ.sum fun r₁ : α =>
          readingProb X3 ((z, r₁), r₂) * Real.log (readingProb Xz2 (z, r₂)) := by
    unfold shannonH; congr 1; rw [Fintype.sum_prod_type_right]
    refine Finset.sum_congr rfl fun r₂ _ => Finset.sum_congr rfl fun z _ => by
      rw [← Finset.sum_mul, hmarg_z2]
  have hH2 : shannonH R₂ =
      - Finset.univ.sum fun r₂ : β => Finset.univ.sum fun z : γ => Finset.univ.sum fun r₁ : α =>
          readingProb X3 ((z, r₁), r₂) * Real.log (readingProb R₂ r₂) := by
    unfold shannonH; congr 1
    refine Finset.sum_congr rfl fun r₂ _ => ?_
    have hsum : Finset.univ.sum (fun z : γ => Finset.univ.sum fun r₁ : α =>
        readingProb X3 ((z, r₁), r₂)) = readingProb R₂ r₂ := by
      simp_rw [hmarg_z2, hmarg_2_from_z2]
    rw [← hsum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun z _ => by rw [Finset.sum_mul]
  have hpt : ∀ (r₂ : β) (z : γ) (r₁ : α),
      (if readingProb R₂ r₂ = 0 then 0
        else readingProb Xz2 (z, r₂) * readingProb X12 (r₁, r₂) / readingProb R₂ r₂) -
        readingProb X3 ((z, r₁), r₂) ≥
      -(readingProb X3 ((z, r₁), r₂) *
        (Real.log (readingProb X3 ((z, r₁), r₂)) + Real.log (readingProb R₂ r₂) -
         Real.log (readingProb Xz2 (z, r₂)) - Real.log (readingProb X12 (r₁, r₂)))) := by
    intro r₂ z r₁
    set p3 := readingProb X3 ((z, r₁), r₂)
    set pz2 := readingProb Xz2 (z, r₂)
    set p12 := readingProb X12 (r₁, r₂)
    set p2 := readingProb R₂ r₂
    by_cases hp3 : p3 = 0
    · rw [hp3]; simp only [zero_mul, neg_zero, sub_zero, ge_iff_le]
      split_ifs with hp2
      · exact le_rfl
      · exact div_nonneg (mul_nonneg (readingProb_nonneg _ _) (readingProb_nonneg _ _))
          (readingProb_nonneg _ _)
    · have hp3_pos : 0 < p3 := lt_of_le_of_ne (readingProb_nonneg _ _) (Ne.symm hp3)
      have hpz2_ge : p3 ≤ pz2 := by
        dsimp [p3, pz2]; rw [← hmarg_z2 z r₂]
        exact Finset.single_le_sum (f := fun r₁' : α => readingProb X3 ((z, r₁'), r₂))
          (fun _ _ => readingProb_nonneg _ _) (Finset.mem_univ r₁)
      have hp12_ge : p3 ≤ p12 := by
        dsimp [p3, p12]; rw [← hmarg_12 r₁ r₂]
        exact Finset.single_le_sum (f := fun z' : γ => readingProb X3 ((z', r₁), r₂))
          (fun _ _ => readingProb_nonneg _ _) (Finset.mem_univ z)
      have hp2_ge : pz2 ≤ p2 := by
        dsimp [pz2, p2]; rw [← hmarg_2_from_z2 r₂]
        exact Finset.single_le_sum (f := fun z' : γ => readingProb Xz2 (z', r₂))
          (fun _ _ => readingProb_nonneg _ _) (Finset.mem_univ z)
      have hpz2_pos : 0 < pz2 := lt_of_lt_of_le hp3_pos hpz2_ge
      have hp12_pos : 0 < p12 := lt_of_lt_of_le hp3_pos hp12_ge
      have hp2_pos : 0 < p2 := lt_of_lt_of_le hpz2_pos hp2_ge
      simp only [hp2_pos.ne', ↓reduceIte]
      have hratio_pos : 0 < pz2 * p12 / (p2 * p3) := by positivity
      have hgibbs := Real.log_le_sub_one_of_pos hratio_pos
      have hlog_eq : Real.log (pz2 * p12 / (p2 * p3)) =
          Real.log pz2 + Real.log p12 - Real.log p2 - Real.log p3 := by
        rw [Real.log_div (mul_pos hpz2_pos hp12_pos).ne' (mul_pos hp2_pos hp3_pos).ne',
          Real.log_mul hpz2_pos.ne' hp12_pos.ne', Real.log_mul hp2_pos.ne' hp3_pos.ne']; ring
      rw [hlog_eq] at hgibbs
      have hmul := mul_le_mul_of_nonneg_left hgibbs hp3_pos.le
      have hcancel : p3 * (pz2 * p12 / (p2 * p3) - 1) = pz2 * p12 / p2 - p3 := by
        field_simp [hp2_pos.ne', hp3_pos.ne']
      linarith
  have hsum_ineq :
      Finset.univ.sum (fun r₂ : β => Finset.univ.sum fun z : γ => Finset.univ.sum fun r₁ : α =>
        -(readingProb X3 ((z, r₁), r₂) *
          (Real.log (readingProb X3 ((z, r₁), r₂)) + Real.log (readingProb R₂ r₂) -
           Real.log (readingProb Xz2 (z, r₂)) - Real.log (readingProb X12 (r₁, r₂))))) ≤
      Finset.univ.sum (fun r₂ : β => Finset.univ.sum fun z : γ => Finset.univ.sum fun r₁ : α =>
        ((if readingProb R₂ r₂ = 0 then 0
          else readingProb Xz2 (z, r₂) * readingProb X12 (r₁, r₂) / readingProb R₂ r₂) -
          readingProb X3 ((z, r₁), r₂))) :=
    Finset.sum_le_sum fun r₂ _ => Finset.sum_le_sum fun z _ => Finset.sum_le_sum fun r₁ _ => hpt r₂ z r₁
  have hrhs_zero :
      Finset.univ.sum (fun r₂ : β => Finset.univ.sum fun z : γ => Finset.univ.sum fun r₁ : α =>
        ((if readingProb R₂ r₂ = 0 then 0
          else readingProb Xz2 (z, r₂) * readingProb X12 (r₁, r₂) / readingProb R₂ r₂) -
          readingProb X3 ((z, r₁), r₂))) = 0 := by
    simp_rw [Finset.sum_sub_distrib]
    have h1 : Finset.univ.sum (fun r₂ : β => Finset.univ.sum fun z : γ => Finset.univ.sum fun r₁ : α =>
        if readingProb R₂ r₂ = 0 then (0 : ℝ)
        else readingProb Xz2 (z, r₂) * readingProb X12 (r₁, r₂) / readingProb R₂ r₂) = 1 := by
      have hinner : ∀ r₂ : β,
          Finset.univ.sum (fun z : γ => Finset.univ.sum fun r₁ : α =>
            if readingProb R₂ r₂ = 0 then (0 : ℝ)
            else readingProb Xz2 (z, r₂) * readingProb X12 (r₁, r₂) / readingProb R₂ r₂) =
          readingProb R₂ r₂ := by
        intro r₂
        by_cases hp2 : readingProb R₂ r₂ = 0
        · simp [hp2]
        · simp only [hp2, ↓reduceIte]
          simp_rw [mul_div_assoc, ← Finset.mul_sum, ← Finset.sum_div,
            hmarg_2_from_12, ← Finset.sum_mul, hmarg_2_from_z2]
          field_simp [hp2]
      simp_rw [hinner]
      exact sum_readingProb R₂
    have h2 : Finset.univ.sum (fun r₂ : β => Finset.univ.sum fun z : γ => Finset.univ.sum fun r₁ : α =>
        readingProb X3 ((z, r₁), r₂)) = 1 := by
      have := sum_readingProb X3
      rw [Fintype.sum_prod_type_right] at this
      simpa only [Fintype.sum_prod_type] using this
    linarith
  have hlhs_eq :
      Finset.univ.sum (fun r₂ : β => Finset.univ.sum fun z : γ => Finset.univ.sum fun r₁ : α =>
        -(readingProb X3 ((z, r₁), r₂) *
          (Real.log (readingProb X3 ((z, r₁), r₂)) + Real.log (readingProb R₂ r₂) -
           Real.log (readingProb Xz2 (z, r₂)) - Real.log (readingProb X12 (r₁, r₂))))) =
      -((shannonH X12 - shannonH R₂) - (shannonH X3 - shannonH Xz2)) := by
    rw [hH12, hH2, hH3, hHz2]
    simp only [Finset.sum_neg_distrib, neg_neg, sub_eq_add_neg, mul_add, mul_neg,
      Finset.sum_add_distrib]
    ring
  linarith

/-- **Concrete Conditional-Entropy `PreQuotientSourceMarkerGrading` on `qgScaleData` (`C_read = 1`,
`C_conv = √(6 d)`):**
For EVERY `d ≥ 1`, any `W : WireOrderSystem`, and any `AU : W.Obj`, constructs a genuine
`PreQuotientSourceMarkerGrading` on `L_m = Fin (2 * d) → ZMod (qgQ m * qgL m)` at scale
`rScale m = Real.log (qgK m)` via exact conditional Shannon entropy
`quotGrade m H σ R = condH R (mk' H) / Real.log (qgK m)`. -/
noncomputable def qgCondHPreQuotientGrading
    (W : WireOrderSystem) (AU : W.Obj) (d : ℕ) :
    PreQuotientSourceMarkerGrading W AU d qgL qgQ
      (fun m => by have := qgL_ge_16 m; omega)
      (fun m => by have := qgQ_ge_16 m; omega)
      (fun m => Real.log (qgK m)) := by
  classical
  refine
    { quotGrade := fun m H _ _ _ _ R =>
        (shannonH (fun x : Fin (2 * d) → ZMod (qgQ m * qgL m) =>
            (QuotientAddGroup.mk (s := H) x, R x)) -
          shannonH (fun x : Fin (2 * d) → ZMod (qgQ m * qgL m) =>
            QuotientAddGroup.mk (s := H) x)) / Real.log (qgK m)
      C_conv := Real.sqrt (6 * (d : ℝ))
      hC_conv := Real.sqrt_nonneg _
      C_read := 1
      hC_read_pos := zero_lt_one
      hRuleB0_quotient_zero := fun m H _ _ _ _ _ qRead => by
        let L := Fin (2 * d) → ZMod (qgQ m * qgL m)
        have heq : shannonH (fun x : L => (QuotientAddGroup.mk (s := H) x, qRead (QuotientAddGroup.mk x))) =
            shannonH (fun x : L => QuotientAddGroup.mk (s := H) x) := by
          unfold shannonH
          congr 1
          rw [Fintype.sum_prod_type]
          refine Finset.sum_congr rfl fun z _ => ?_
          rw [Finset.sum_eq_single (qRead z)]
          · have hfib_eq :
                readingFiber (fun x : L => (QuotientAddGroup.mk (s := H) x, qRead (QuotientAddGroup.mk x)))
                  (z, qRead z) =
                readingFiber (fun x : L => QuotientAddGroup.mk (s := H) x) z := by
              ext x
              simp only [readingFiber, Finset.mem_filter, Finset.mem_univ, true_and, Prod.ext_iff]
              exact ⟨fun h => h.1, fun h => ⟨h, congrArg qRead h⟩⟩
            simp only [readingProb, hfib_eq]
          · intro y _ hy
            have hemp : readingFiber (fun x : L => (QuotientAddGroup.mk (s := H) x, qRead (QuotientAddGroup.mk x)))
                (z, y) = ∅ := by
              unfold readingFiber
              rw [Finset.filter_eq_empty_iff]
              intro x _ hx
              simp only [Prod.ext_iff] at hx
              exact hy (hx.1 ▸ hx.2).symm
            simp [readingProb, hemp]
          · intro h; exact (h (Finset.mem_univ _)).elim
        rw [heq, sub_self, zero_div]
      hRuleA_grading_contraction := fun m H _ _ _ _ _ _ _ _ R₁ R₂ => by
        let L := Fin (2 * d) → ZMod (qgQ m * qgL m)
        set r : ℝ := Real.log (qgK m)
        have hr_pos : 0 < r := Real.log_pos (by dsimp [qgK]; linarith)
        have hL_card : Fintype.card L = (qgN m) ^ (2 * d) := by
          dsimp [L]; rw [Fintype.card_fun, Fintype.card_fin, ZMod.card]; rfl
        have hlogL : Real.log (Fintype.card L : ℝ) = (6 * (d : ℝ)) * r := by
          have hN_cast : (qgN m : ℝ) = (qgK m) ^ 3 := by
            rw [qgN_eq_cube]; dsimp [qgK]; push_cast; ring
          rw [hL_card, Nat.cast_pow, hN_cast, ← pow_mul, Real.log_pow]
          push_cast; ring
        have hH_le_logL : ∀ {α : Type} [Fintype α] [DecidableEq α] (R : L → α),
            shannonH R ≤ (6 * (d : ℝ)) * r := by
          intro α _ _ R
          have hN_posR : (0 : ℝ) < (qgN m : ℝ) := Nat.cast_pos.mpr (qgN_pos m)
          have hcard_pos : (0 : ℝ) < (Fintype.card L : ℝ) := by
            rw [hL_card, Nat.cast_pow]; exact pow_pos hN_posR _
          have hb := shannonH_bounds_of_fiber_card R (A_lo := 1) (A_hi := (Fintype.card L : ℝ))
            zero_lt_one hcard_pos
            (fun a ha => ⟨by exact_mod_cast Finset.card_pos.mpr ha,
              by exact_mod_cast (Finset.card_filter_le _ _).trans (by simp)⟩)
          have h1 : Real.log ((Fintype.card L : ℝ) / 1) = (6 * (d : ℝ)) * r := by
            rw [div_one, hlogL]
          rw [h1] at hb
          exact hb.2
        let t : ℝ := 1 / Real.sqrt r
        have ht : 0 ≤ t := by positivity
        have hLP : 0 ≤ shannonH (fun x : L => (R₁ x, R₂ x)) := shannonH_nonneg_local _
        have hLQ1 : 0 ≤ shannonH R₂ := shannonH_nonneg_local _
        have hLQ2 : 0 ≤ shannonH R₁ := shannonH_nonneg_local _
        have hΔ1_nn : 0 ≤ shannonH (fun x : L => (R₁ x, R₂ x)) - shannonH R₂ := by
          have hc := condH_nonneg R₁ R₂; unfold condH at hc; linarith
        have hΔ2_nn : 0 ≤ shannonH (fun x : L => (R₁ x, R₂ x)) - shannonH R₁ := by
          have hc := condH_nonneg R₂ R₁; unfold condH at hc
          rw [shannonH_prod_comm R₂ R₁] at hc; linarith
        let mkB : ∀ (LP LQ : ℝ), 0 ≤ LP → 0 ≤ LQ → 0 ≤ LP - LQ → BusemannCloudInput :=
          fun LP LQ hP hQ hdiff =>
            { L_P := LP
              L_Q := LQ
              hL_P := hP
              hL_Q := hQ
              t := t
              ht := ht
              dist := t * Real.sqrt (LP - LQ)
              hdist_nonneg := mul_nonneg ht (Real.sqrt_nonneg _)
              h_U := -t * LQ
              h_UQ_sum := -t * LQ
              h_joint := -t * LQ + (-t * LQ)
              h_P_Q := -t * LQ
              hh_U := rfl
              hh_UQ_sum := rfl
              h_subadd := le_rfl
              h_prod := rfl
              h_prop_D6 := by rw [mul_pow, Real.sq_sqrt hdiff]; linarith }
        let inp₁ := mkB (shannonH (fun x : L => (R₁ x, R₂ x))) (shannonH R₂) hLP hLQ1 hΔ1_nn
        let inp₂ := mkB (shannonH (fun x : L => (R₁ x, R₂ x))) (shannonH R₁) hLP hLQ2 hΔ2_nn
        refine ⟨inp₁, inp₂, inp₁.dist + inp₂.dist, rfl, rfl, rfl, rfl, rfl, rfl, le_rfl, ?_⟩
        have hssa1 := shannonH_strong_subadd_local (fun x : L => QuotientAddGroup.mk (s := H) x) R₁ R₂
        have hssa2 := shannonH_strong_subadd_local (fun x : L => QuotientAddGroup.mk (s := H) x) R₂ R₁
        rw [shannonH_prod_comm R₂ R₁] at hssa2
        have hΔ1_le : shannonH (fun x : L => (R₁ x, R₂ x)) - shannonH R₂ ≤ (6 * (d : ℝ)) * r := by
          linarith [hH_le_logL (fun x : L => (R₁ x, R₂ x)), hLQ1]
        have hΔ2_le : shannonH (fun x : L => (R₁ x, R₂ x)) - shannonH R₁ ≤ (6 * (d : ℝ)) * r := by
          linarith [hH_le_logL (fun x : L => (R₁ x, R₂ x)), hLQ2]
        have hstep : ∀ Δ : ℝ, 0 ≤ Δ → Δ ≤ (6 * (d : ℝ)) * r →
            Δ / r ≤ Real.sqrt (6 * (d : ℝ)) * (t * Real.sqrt Δ) := by
          intro Δ hΔ0 hΔhi
          have hsr_pos : 0 < Real.sqrt r := Real.sqrt_pos.mpr hr_pos
          have hsqrt_le : Real.sqrt Δ ≤ Real.sqrt (6 * (d : ℝ)) * Real.sqrt r := by
            calc Real.sqrt Δ ≤ Real.sqrt ((6 * (d : ℝ)) * r) := Real.sqrt_le_sqrt hΔhi
              _ = Real.sqrt (6 * (d : ℝ)) * Real.sqrt r := Real.sqrt_mul (by positivity) r
          have h1 : Δ / r = (Real.sqrt Δ / Real.sqrt r) * (t * Real.sqrt Δ) := by
            dsimp [t]
            have : Real.sqrt Δ * Real.sqrt Δ = Δ := Real.mul_self_sqrt hΔ0
            have : Real.sqrt r * Real.sqrt r = r := Real.mul_self_sqrt hr_pos.le
            field_simp [hr_pos.ne', hsr_pos.ne']
            nlinarith
          have h2 : Real.sqrt Δ / Real.sqrt r ≤ Real.sqrt (6 * (d : ℝ)) := by
            rwa [div_le_iff₀ hsr_pos]
          rw [h1]
          exact mul_le_mul_of_nonneg_right h2 (mul_nonneg ht (Real.sqrt_nonneg _))
        have h1 := hstep _ hΔ1_nn hΔ1_le
        have h2 := hstep _ hΔ2_nn hΔ2_le
        have hdiff_eq :
            (shannonH (fun x : L => (QuotientAddGroup.mk (s := H) x, R₁ x)) -
              shannonH (fun x : L => QuotientAddGroup.mk (s := H) x)) / r -
            (shannonH (fun x : L => (QuotientAddGroup.mk (s := H) x, R₂ x)) -
              shannonH (fun x : L => QuotientAddGroup.mk (s := H) x)) / r =
            (shannonH (fun x : L => (QuotientAddGroup.mk (s := H) x, R₁ x)) -
              shannonH (fun x : L => (QuotientAddGroup.mk (s := H) x, R₂ x))) / r := by ring
        rw [hdiff_eq, abs_le]
        have ht1_nn : 0 ≤ inp₁.dist := inp₁.hdist_nonneg
        have ht2_nn : 0 ≤ inp₂.dist := inp₂.hdist_nonneg
        have hbd1 : (shannonH (fun x : L => (QuotientAddGroup.mk (s := H) x, R₁ x)) -
            shannonH (fun x : L => (QuotientAddGroup.mk (s := H) x, R₂ x))) / r ≤
            (shannonH (fun x : L => (R₁ x, R₂ x)) - shannonH R₂) / r :=
          div_le_div_of_nonneg_right hssa1 hr_pos.le
        have hbd2 : (shannonH (fun x : L => (QuotientAddGroup.mk (s := H) x, R₂ x)) -
            shannonH (fun x : L => (QuotientAddGroup.mk (s := H) x, R₁ x))) / r ≤
            (shannonH (fun x : L => (R₁ x, R₂ x)) - shannonH R₁) / r :=
          div_le_div_of_nonneg_right hssa2 hr_pos.le
        have hneg :
            ((shannonH (fun x : L => (QuotientAddGroup.mk (s := H) x, R₂ x)) -
              shannonH (fun x : L => (QuotientAddGroup.mk (s := H) x, R₁ x))) / r) =
            -((shannonH (fun x : L => (QuotientAddGroup.mk (s := H) x, R₁ x)) -
              shannonH (fun x : L => (QuotientAddGroup.mk (s := H) x, R₂ x))) / r) := by ring
        have hC_nn : 0 ≤ Real.sqrt (6 * (d : ℝ)) := Real.sqrt_nonneg _
        constructor <;> dsimp [inp₁, inp₂, mkB] at h1 h2 ht1_nn ht2_nn ⊢ <;> nlinarith
      hRuleB_split_product := fun m H σ hσ γ _ _ qRead _ _ => by
        let L := Fin (2 * d) → ZMod (qgQ m * qgL m)
        let X : L → (L ⧸ H) × (γ × H) := fun x =>
          (QuotientAddGroup.mk (s := H) x,
            (qRead (QuotientAddGroup.mk x),
              ⟨x - σ (QuotientAddGroup.mk x), by
                have hq : QuotientAddGroup.mk (s := H) (σ (QuotientAddGroup.mk x)) =
                    QuotientAddGroup.mk (s := H) x := hσ _
                rw [QuotientAddGroup.eq] at hq
                have : -(σ (QuotientAddGroup.mk x)) + x = x - σ (QuotientAddGroup.mk x) := by abel
                rwa [← this]⟩))
        have hX_inj : Function.Injective X := by
          intro x₁ x₂ hx
          have hq : QuotientAddGroup.mk (s := H) x₁ = QuotientAddGroup.mk (s := H) x₂ :=
            congrArg Prod.fst hx
          have hd : x₁ - σ (QuotientAddGroup.mk x₁) = x₂ - σ (QuotientAddGroup.mk x₂) :=
            congrArg (fun p => p.2.2.1) hx
          rw [hq] at hd
          exact sub_left_inj.mp hd
        have hHX : shannonH X = Real.log (Fintype.card L : ℝ) := by
          have hb := shannonH_bounds_of_fiber_card X (A_lo := 1) (A_hi := 1) zero_lt_one zero_lt_one
            (fun a ha => by
              obtain ⟨x, hx⟩ := ha
              have hfib : readingFiber X a = {x} := by
                ext y
                simp only [readingFiber, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
                simp only [readingFiber, Finset.mem_filter, Finset.mem_univ, true_and] at hx
                exact ⟨fun hy => hX_inj (hy.trans hx.symm), fun hy => hy ▸ hx⟩
              rw [hfib, Finset.card_singleton]; simp)
          have h1 : Real.log ((Fintype.card L : ℝ) / 1) = Real.log (Fintype.card L : ℝ) := by simp
          rw [h1] at hb
          linarith
        have hH_card_pos : 0 < Fintype.card H := Fintype.card_pos_iff.mpr ⟨⟨0, H.zero_mem⟩⟩
        have hH_pos : (0 : ℝ) < (Fintype.card H : ℝ) := Nat.cast_pos.mpr hH_card_pos
        have hN_posR : (0 : ℝ) < (qgN m : ℝ) := Nat.cast_pos.mpr (qgN_pos m)
        have hL_pos : (0 : ℝ) < (Fintype.card L : ℝ) := by
          dsimp [L]; rw [Fintype.card_fun, Fintype.card_fin, ZMod.card, Nat.cast_pow]
          exact pow_pos hN_posR _
        have hHmk : shannonH (fun x : L => QuotientAddGroup.mk (s := H) x) =
            Real.log ((Fintype.card L : ℝ) / (Fintype.card H : ℝ)) := by
          have hfib_card : ∀ z : L ⧸ H,
              (readingFiber (fun x : L => QuotientAddGroup.mk (s := H) x) z).card = Fintype.card H := by
            intro z
            let e : { x : L // QuotientAddGroup.mk (s := H) x = z } ≃ H :=
              { toFun := fun x => ⟨x.1 - σ z, by
                  have hq : QuotientAddGroup.mk (s := H) (σ z) = QuotientAddGroup.mk (s := H) x.1 := by
                    rw [hσ z, x.2]
                  rw [QuotientAddGroup.eq] at hq
                  have : -(σ z) + x.1 = x.1 - σ z := by abel
                  rwa [← this]⟩
                invFun := fun h => ⟨σ z + h.1, by
                  rw [QuotientAddGroup.mk_add, hσ z, (QuotientAddGroup.eq_zero_iff h.1).mpr h.2, add_zero]⟩
                left_inv := fun x => Subtype.ext (add_sub_cancel (σ z) x.1)
                right_inv := fun h => Subtype.ext (add_sub_cancel_left (σ z) h.1) }
            rw [← Fintype.card_congr e]
            exact (Fintype.card_subtype _).symm
          have hb := shannonH_bounds_of_fiber_card (fun x : L => QuotientAddGroup.mk (s := H) x)
            (A_lo := (Fintype.card H : ℝ)) (A_hi := (Fintype.card H : ℝ)) hH_pos hH_pos
            (fun z _ => by rw [hfib_card z]; exact ⟨le_rfl, le_rfl⟩)
          linarith
        have hdiff : Real.log (Fintype.card L : ℝ) -
            Real.log ((Fintype.card L : ℝ) / (Fintype.card H : ℝ)) =
            Real.log (Fintype.card H : ℝ) := by
          rw [Real.log_div hL_pos.ne' hH_pos.ne']; ring
        have hgoal : (shannonH X - shannonH (fun x : L => QuotientAddGroup.mk (s := H) x)) /
            Real.log (qgK m) =
            subgroupLogCardRatio (Nat.mul_pos (by have := qgQ_ge_16 m; omega)
              (by have := qgL_ge_16 m; omega)) H (Real.log (qgK m)) := by
          rw [hHX, hHmk, hdiff]
          unfold subgroupLogCardRatio
          congr 2
        exact hgoal
      SourceAlpha := fun _ _ => PUnit
      instFinAlpha := fun _ _ => inferInstance
      instDecAlpha := fun _ _ => inferInstance
      sourceRead := fun _ _ _ => () }

/-- On `qgSepKernel (2 * d) m`, the pair `(mk' H x, torusBoxIdx (qgL m) (qgQ m) x)` is injective
(every coset of `H = pontryaginAnnihilator (qgSepKernel (2 * d) m)` has coordinates separated by
multiples of `(qgL m)^2 > qgL m`), so exact conditional entropy equals `log |H| / log (qgK m) = 2 d`. -/
private lemma qgCondH_box_on_sepKernel
    (W : WireOrderSystem) (AU : W.Obj) (d m : ℕ)
    (σ : ((Fin (2 * d) → ZMod (qgN m)) ⧸ pontryaginAnnihilator (qgSepKernel (2 * d) m)) →
      (Fin (2 * d) → ZMod (qgN m))) :
    (qgCondHPreQuotientGrading W AU d).quotGrade m (pontryaginAnnihilator (qgSepKernel (2 * d) m)) σ
      (torusBoxIdx (k := 2 * d) (qgL m) (qgQ m)) = 2 * (d : ℝ) := by
  classical
  let H := pontryaginAnnihilator (qgSepKernel (2 * d) m)
  let L := Fin (2 * d) → ZMod (qgN m)
  let X : L → (L ⧸ H) × (Fin (2 * d) → ZMod (qgQ m)) :=
    fun x => (QuotientAddGroup.mk (s := H) x, torusBoxIdx (k := 2 * d) (qgL m) (qgQ m) x)
  have hX_inj : Function.Injective X := by
    intro x₁ x₂ hEq
    have hq : QuotientAddGroup.mk (s := H) x₁ = QuotientAddGroup.mk (s := H) x₂ :=
      congrArg Prod.fst hEq
    have hbox : torusBoxIdx (k := 2 * d) (qgL m) (qgQ m) x₁ =
        torusBoxIdx (k := 2 * d) (qgL m) (qgQ m) x₂ := congrArg Prod.snd hEq
    have hdiff_H : x₂ - x₁ ∈ H := by
      have hm := (QuotientAddGroup.eq).mp hq
      have : -x₁ + x₂ = x₂ - x₁ := by abel
      rwa [← this]
    by_contra hne
    have hdiff_ne : x₂ - x₁ ≠ 0 := sub_ne_zero.mpr (Ne.symm hne)
    have hsep := qgSepKernel_annihilator_separated (2 * d) m (x₂ - x₁) hdiff_H hdiff_ne
    have hdist_le : torusDist (x₂ - x₁) 0 ≤ qgL m := by
      unfold torusDist
      rw [Finset.sup_le_iff]
      intro i _
      have hi_box := congrFun hbox i
      dsimp [torusBoxIdx] at hi_box
      have hdiv1 : (x₁ i).val / qgL m < qgQ m := by
        have hlt : (x₁ i).val < qgL m * qgQ m := by
          simpa only [qgN, mul_comm] using ZMod.val_lt (x₁ i)
        exact Nat.div_lt_of_lt_mul hlt
      have hdiv2 : (x₂ i).val / qgL m < qgQ m := by
        have hlt : (x₂ i).val < qgL m * qgQ m := by
          simpa only [qgN, mul_comm] using ZMod.val_lt (x₂ i)
        exact Nat.div_lt_of_lt_mul hlt
      have hdiv_eq : (x₁ i).val / qgL m = (x₂ i).val / qgL m := by
        have hv := congrArg ZMod.val hi_box
        rw [ZMod.val_natCast, ZMod.val_natCast] at hv
        exact (Nat.mod_eq_of_lt hdiv1).symm.trans (hv.trans (Nat.mod_eq_of_lt hdiv2))
      have hmod1 : (x₁ i).val = qgL m * ((x₁ i).val / qgL m) + (x₁ i).val % qgL m :=
        (Nat.div_add_mod _ _).symm
      have hmod2 : (x₂ i).val = qgL m * ((x₂ i).val / qgL m) + (x₂ i).val % qgL m :=
        (Nat.div_add_mod _ _).symm
      rw [hdiv_eq] at hmod1
      have hrem1 : (x₁ i).val % qgL m < qgL m := Nat.mod_lt _ (by have := qgL_ge_16 m; omega)
      have hrem2 : (x₂ i).val % qgL m < qgL m := Nat.mod_lt _ (by have := qgL_ge_16 m; omega)
      unfold torusCoordDist
      rw [Pi.sub_apply, Pi.zero_apply, sub_zero, zero_sub, neg_sub]
      by_cases hle : (x₁ i).val ≤ (x₂ i).val
      · refine (min_le_left _ _).trans ?_
        have hsub_val : (x₂ i - x₁ i).val = (x₂ i).val - (x₁ i).val := by
          have hsub_lt : (x₂ i).val - (x₁ i).val < qgN m :=
            lt_of_le_of_lt (Nat.sub_le _ _) (ZMod.val_lt (x₂ i))
          have hcast : (((x₂ i).val - (x₁ i).val : ℕ) : ZMod (qgN m)) = x₂ i - x₁ i := by
            rw [Nat.cast_sub hle, ZMod.natCast_zmod_val, ZMod.natCast_zmod_val]
          rw [← hcast, ZMod.val_natCast, Nat.mod_eq_of_lt hsub_lt]
        rw [hsub_val]; omega
      · refine (min_le_right _ _).trans ?_
        have hle' : (x₂ i).val ≤ (x₁ i).val := by omega
        have hsub_val : (x₁ i - x₂ i).val = (x₁ i).val - (x₂ i).val := by
          have hsub_lt : (x₁ i).val - (x₂ i).val < qgN m :=
            lt_of_le_of_lt (Nat.sub_le _ _) (ZMod.val_lt (x₁ i))
          have hcast : (((x₁ i).val - (x₂ i).val : ℕ) : ZMod (qgN m)) = x₁ i - x₂ i := by
            rw [Nat.cast_sub hle', ZMod.natCast_zmod_val, ZMod.natCast_zmod_val]
          rw [← hcast, ZMod.val_natCast, Nat.mod_eq_of_lt hsub_lt]
        rw [hsub_val]; omega
    omega
  have hHX : shannonH X = Real.log (Fintype.card L : ℝ) := by
    have hb := shannonH_bounds_of_fiber_card X (A_lo := 1) (A_hi := 1) zero_lt_one zero_lt_one
      (fun a ha => by
        obtain ⟨x, hx⟩ := ha
        have hfib : readingFiber X a = {x} := by
          ext y
          simp only [readingFiber, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
          simp only [readingFiber, Finset.mem_filter, Finset.mem_univ, true_and] at hx
          exact ⟨fun hy => hX_inj (hy.trans hx.symm), fun hy => hy ▸ hx⟩
        rw [hfib, Finset.card_singleton]; simp)
    have h1 : Real.log ((Fintype.card L : ℝ) / 1) = Real.log (Fintype.card L : ℝ) := by simp
    rw [h1] at hb; linarith
  have hH_card_pos : 0 < Fintype.card H := Fintype.card_pos_iff.mpr ⟨⟨0, H.zero_mem⟩⟩
  have hH_pos : (0 : ℝ) < (Fintype.card H : ℝ) := Nat.cast_pos.mpr hH_card_pos
  have hN_posR : (0 : ℝ) < (qgN m : ℝ) := Nat.cast_pos.mpr (qgN_pos m)
  have hL_pos : (0 : ℝ) < (Fintype.card L : ℝ) := by
    dsimp [L]; rw [Fintype.card_fun, Fintype.card_fin, ZMod.card, Nat.cast_pow]
    exact pow_pos hN_posR _
  have hHmk : shannonH (fun x : L => QuotientAddGroup.mk (s := H) x) =
      Real.log ((Fintype.card L : ℝ) / (Fintype.card H : ℝ)) := by
    have hfib_card : ∀ z : L ⧸ H,
        (readingFiber (fun x : L => QuotientAddGroup.mk (s := H) x) z).card = Fintype.card H := by
      intro z
      let s0 : L := Quotient.out z
      have hs0 : QuotientAddGroup.mk (s := H) s0 = z := Quotient.out_eq z
      let e : { x : L // QuotientAddGroup.mk (s := H) x = z } ≃ H :=
        { toFun := fun x => ⟨x.1 - s0, by
            have hq : QuotientAddGroup.mk (s := H) s0 = QuotientAddGroup.mk (s := H) x.1 := by
              rw [hs0, x.2]
            rw [QuotientAddGroup.eq] at hq
            have : -s0 + x.1 = x.1 - s0 := by abel
            rwa [← this]⟩
          invFun := fun h => ⟨s0 + h.1, by
            rw [QuotientAddGroup.mk_add, hs0, (QuotientAddGroup.eq_zero_iff h.1).mpr h.2, add_zero]⟩
          left_inv := fun x => Subtype.ext (add_sub_cancel s0 x.1)
          right_inv := fun h => Subtype.ext (add_sub_cancel_left s0 h.1) }
      rw [← Fintype.card_congr e]
      exact (Fintype.card_subtype _).symm
    have hb := shannonH_bounds_of_fiber_card (fun x : L => QuotientAddGroup.mk (s := H) x)
      (A_lo := (Fintype.card H : ℝ)) (A_hi := (Fintype.card H : ℝ)) hH_pos hH_pos
      (fun z _ => by rw [hfib_card z]; exact ⟨le_rfl, le_rfl⟩)
    linarith
  have hcard_H : Fintype.card H = (qgL m) ^ (2 * d) := by
    rw [← Nat.card_eq_fintype_card,
      ← card_quotient_eq_card_pontryaginAnnihilator (qgN_pos m) (qgSepKernel (2 * d) m)]
    exact qgSepKernel_quot_card (2 * d) m
  have hlog_pos : 0 < Real.log (qgK m) := Real.log_pos (by dsimp [qgK]; linarith)
  have hL_eq : (qgL m : ℝ) = qgK m := by dsimp [qgL, qgK]; push_cast; ring
  change (shannonH X - shannonH (fun x : L => QuotientAddGroup.mk (s := H) x)) / Real.log (qgK m) = _
  rw [hHX, hHmk, Real.log_div hL_pos.ne' hH_pos.ne', sub_sub_cancel, hcard_H, Nat.cast_pow, hL_eq,
    Real.log_pow, mul_div_cancel_right₀ _ hlog_pos.ne']
  push_cast; ring

open Classical in
/-- **Strict `2d / 4d / 6d` Witness for `capacity_coherence_of_ultrafilter_quotient_grading`
with the Actual Pontryagin Annihilator:**
For EVERY `d ≥ 1`, on `qgScaleData` (defining free ultrafilter `V = qgScaleData.U`, successor-
shifted ultrafilter `U = V.map Nat.succ`, parity set `E ∈ U` with `Eᶜ ∈ V`, kernel
`K_split m = if m ∈ E then qgSepKernel (2 * d) m else ⊥`, and ACTUAL annihilator
`H m = pontryaginAnnihilator (K_split m)`):
1. Instantiates EVERY hypothesis of `capacity_coherence_of_ultrafilter_quotient_grading` on
   `U_col = U`, `J = [B(Q_m)]`, `R = q_! [B(L_m)]`, and `c_E = 2 * d`;
2. Proves the exact strict chain
   `c_E = 2 * d = W.size R < W.size (W.pushforward q J) = 4 * d < W.logCard (G / K_split) = 6 * d`,
   showing that a single-quotient lower bound alone leaves both inequalities strict even when
   `H` is the actual Pontryagin annihilator. -/
theorem strict_2d_4d_6d_single_quotient_witness (d : ℕ) (hd : 1 ≤ d) :
    let W := qgScaleData.toWireOrderSystem
    let real := qgScaleData.toFiniteWireSeqRealization
    let G_seq := MixedSubquotSeq.fullSeq (2 * d) qgN
    let U : Ultrafilter ℕ := qgScaleData.U.map Nat.succ
    let E : Set ℕ := if { m : ℕ | Even m } ∈ (U : Filter ℕ) then { m : ℕ | Even m } else { m : ℕ | ¬ Even m }
    let K_split : ∀ m, AddSubgroup (Fin (2 * d) → ZMod (qgN m)) :=
      fun m => if m ∈ E then qgSepKernel (2 * d) m else ⊥
    let GmodK := G_seq.quotSeq K_split (fun _ => bot_le) (fun _ => le_top)
    let q := real.realHom (G_seq.quotMk K_split (fun _ => bot_le) (fun _ => le_top))
    let H : ∀ m, AddSubgroup (Fin (2 * d) → ZMod (qgQ m * qgL m)) :=
      fun m => pontryaginAnnihilator (K_split m)
    ∃ (J : W.State (real.realObj G_seq)) (R : W.State (real.realObj GmodK)),
      (U : Filter ℕ) ≤ Filter.atTop ∧
      E ∈ (U : Filter ℕ) ∧
      Eᶜ ∈ (qgScaleData.U : Filter ℕ) ∧
      W.IsSurj q ∧
      (∀ m ∈ E, ∀ h ∈ H m, h ≠ 0 → qgL m < torusDist h 0) ∧
      Filter.Tendsto
        (fun m => subgroupLogCardRatio (qgN_pos m) (H m) (Real.log (qgK m)))
        (U : Filter ℕ) (nhds (2 * (d : ℝ))) ∧
      (∀ Z : W.State (real.realObj GmodK), W.Arrow q J Z → W.le R Z) ∧
      W.size R = 2 * (d : ℝ) ∧
      W.size (W.pushforward q J) = 4 * (d : ℝ) ∧
      W.logCard (real.realObj GmodK) = 6 * (d : ℝ) ∧
      W.size R < W.size (W.pushforward q J) ∧
      W.size (W.pushforward q J) < W.logCard (real.realObj GmodK) := by
  intro W real G_seq U E K_split GmodK q H
  have hd_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr (by omega)
  have hU_atTop : (U : Filter ℕ) ≤ Filter.atTop := by
    change Filter.map Nat.succ (qgScaleData.U : Filter ℕ) ≤ Filter.atTop
    exact (Filter.map_mono qgScaleData.hU_atTop).trans (Filter.tendsto_add_atTop_nat 1)
  have hE_U : E ∈ (U : Filter ℕ) := by
    dsimp only [E]
    by_cases hEv : { m : ℕ | Even m } ∈ (U : Filter ℕ)
    · simp only [hEv, ↓reduceIte]
    · simp only [hEv, ↓reduceIte]
      exact (Ultrafilter.mem_or_compl_mem U { m : ℕ | Even m }).resolve_left hEv
  have hEc_V : Eᶜ ∈ (qgScaleData.U : Filter ℕ) := by
    dsimp only [E]
    by_cases hEv : { m : ℕ | Even m } ∈ (U : Filter ℕ)
    · simp only [hEv, ↓reduceIte]
      have hpre : Nat.succ ⁻¹' { m : ℕ | Even m } ∈ (qgScaleData.U : Filter ℕ) := hEv
      have heq : Nat.succ ⁻¹' { m : ℕ | Even m } = ({ m : ℕ | Even m })ᶜ := by
        ext m; change Even (m + 1) ↔ ¬ Even m; exact Nat.even_add_one
      rwa [heq] at hpre
    · simp only [hEv, ↓reduceIte]
      have hodd : { m : ℕ | ¬ Even m } ∈ (U : Filter ℕ) :=
        (Ultrafilter.mem_or_compl_mem U { m : ℕ | Even m }).resolve_left hEv
      have hpre : Nat.succ ⁻¹' { m : ℕ | ¬ Even m } ∈ (qgScaleData.U : Filter ℕ) := hodd
      have heq : Nat.succ ⁻¹' { m : ℕ | ¬ Even m } = ({ m : ℕ | ¬ Even m })ᶜ := by
        ext m; change (¬ Even (m + 1)) ↔ ¬ (¬ Even m); rw [Nat.even_add_one]
      rwa [heq] at hpre
  have hq_surj : W.IsSurj q :=
    real.realHom_surj _ ⟨0, fun m _ => G_seq.quotMk_surjective K_split _ _ m⟩
  have hH_sep : ∀ m ∈ E, ∀ h ∈ H m, h ≠ 0 → qgL m < torusDist h 0 := by
    intro m hm h hh hne
    have hh' : h ∈ pontryaginAnnihilator (qgSepKernel (2 * d) m) := by
      dsimp only [H, K_split] at hh; simp only [hm, ↓reduceIte] at hh; exact hh
    exact qgSepKernel_annihilator_separated (2 * d) m h hh' hne
  have hH_tendsto : Filter.Tendsto
      (fun m => subgroupLogCardRatio (qgN_pos m) (H m) (Real.log (qgK m)))
      (U : Filter ℕ) (nhds (2 * (d : ℝ))) := by
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [hE_U] with m hm
    have hlog_pos : 0 < Real.log (qgK m) := Real.log_pos (by dsimp [qgK]; linarith)
    have hL_eq : (qgL m : ℝ) = qgK m := by dsimp [qgL, qgK]; push_cast; ring
    have hcard : Nat.card (H m) = (qgL m) ^ (2 * d) := by
      have hHm : H m = pontryaginAnnihilator (qgSepKernel (2 * d) m) := by
        dsimp only [H, K_split]; simp only [hm, ↓reduceIte]; rfl
      rw [hHm]
      have hc1 := card_quotient_eq_card_pontryaginAnnihilator (qgN_pos m) (qgSepKernel (2 * d) m)
      exact hc1.symm.trans (qgSepKernel_quot_card (2 * d) m)
    symm
    unfold subgroupLogCardRatio
    have : NeZero (qgQ m * qgL m) := ⟨(qgN_pos m).ne'⟩
    have hfc : @Fintype.card (H m) (by classical exact inferInstance) = (qgL m) ^ (2 * d) := by
      rw [← Nat.card_eq_fintype_card]
      exact hcard
    exact (congrArg (fun n : ℕ => Real.log (n : ℝ) / Real.log (qgK m)) hfc).trans
      (by rw [Nat.cast_pow, hL_eq, Real.log_pow, mul_div_cancel_right₀ _ hlog_pos.ne']; push_cast; ring)
  let G_out := Quotient.out (Quotient.mk qgScaleData.objSetoid G_seq)
  let Q_out := Quotient.out (Quotient.mk qgScaleData.objSetoid GmodK)
  let J : W.State (real.realObj G_seq) :=
    Quotient.mk (qgScaleData.stateSetoid G_out)
      ((periodicBoxRaw qgScaleData (2 * d) qgQ).imageHom (qgScaleData.castHomAt G_seq G_out))
  let R_src : W.State (real.realObj G_seq) :=
    Quotient.mk (qgScaleData.stateSetoid G_out)
      ((periodicBoxRaw qgScaleData (2 * d) qgL).imageHom (qgScaleData.castHomAt G_seq G_out))
  let R : W.State (real.realObj GmodK) := W.pushforward q R_src
  have hRsrc_le_J : W.le R_src J := by
    apply qgScaleData.smallCover_of_subset
    filter_upwards with m
    dsimp only [BoxWireScaleData.ApproxRaw.imageHom, periodicBoxRaw]
    apply Finset.image_subset_image
    apply Finset.image_subset_image
    intro x hx
    rw [mem_periodicBox] at hx ⊢
    exact hx.trans (by dsimp [qgL, qgQ]; nlinarith)
  have hR_le_pushJ : W.le R (W.pushforward q J) := by
    have harr : W.Arrow q R_src (W.pushforward q J) := by
      have h := W.arrow_comp (W.arrow_of_le hRsrc_le_J) (W.arrow_pushforward_proj q hq_surj J)
      rwa [W.compHom_id] at h
    exact (W.arrow_iff_pushforward_le q hq_surj R_src (W.pushforward q J)).mp harr
  have hR_dom : ∀ Z : W.State (real.realObj GmodK), W.Arrow q J Z → W.le R Z :=
    (le_pushforward_iff_forall_arrow W q hq_surj J R).mpr hR_le_pushJ
  rcases @Quotient.exact _ qgScaleData.objSetoid _ _
    (Quotient.out_eq (Quotient.mk qgScaleData.objSetoid G_seq)) with ⟨mG, hmG⟩
  rcases @Quotient.exact _ qgScaleData.objSetoid _ _
    (Quotient.out_eq (Quotient.mk qgScaleData.objSetoid GmodK)) with ⟨mQ, hmQ⟩
  have hquot_bij_on_Ec : ∀ m, m ∈ Eᶜ →
      Function.Bijective (G_seq.quotMk K_split (fun _ => bot_le) (fun _ => le_top) m) := by
    intro m hm
    have hnot : m ∉ E := hm
    constructor
    · intro x₁ x₂ hEq
      induction x₁ using QuotientAddGroup.induction_on with | H v₁ =>
      induction x₂ using QuotientAddGroup.induction_on with | H v₂ =>
      have hmem : -v₁ + v₂ ∈ (K_split m).addSubgroupOf ⊤ := (QuotientAddGroup.eq).mp hEq
      have hbot : K_split m = ⊥ := by dsimp only [K_split]; simp [hnot]
      have hv_mem : (-v₁ + v₂).1 ∈ (⊥ : AddSubgroup (Fin (2 * d) → ZMod (qgN m))) := by
        have h1 : (-v₁ + v₂).1 ∈ K_split m := hmem
        rwa [hbot] at h1
      have hv_eq : (-v₁ + v₂).1 = 0 := (AddSubgroup.mem_bot).mp hv_mem
      have h0 : -v₁ + v₂ = 0 := Subtype.ext hv_eq
      exact (QuotientAddGroup.eq).mpr (by rw [h0]; exact (AddSubgroup.zero_mem _))
    · exact G_seq.quotMk_surjective K_split _ _ m
  have hpush_box_size : ∀ (uSeq : ℕ → ℕ) (e : ℕ),
      (∀ m, (uSeq m : ℝ) = (qgK m) ^ e) →
      (∀ m, uSeq m ≤ qgN m) →
      (∀ m, 1 ≤ uSeq m) →
      W.size (W.pushforward q (Quotient.mk (qgScaleData.stateSetoid G_out)
        ((periodicBoxRaw qgScaleData (2 * d) uSeq).imageHom (qgScaleData.castHomAt G_seq G_out)))) =
        (2 * (e : ℝ)) * (d : ℝ) := by
    intro uSeq e hu_eq hu_le hu_ge1
    let pushRaw : qgScaleData.ApproxRaw Q_out :=
      ((periodicBoxRaw qgScaleData (2 * d) uSeq).imageHom (qgScaleData.castHomAt G_seq G_out)).imageHom
        (fun m => (qgScaleData.castHomAt GmodK Q_out m).comp
          ((G_seq.quotMk K_split (fun _ => bot_le) (fun _ => le_top) m).comp
            (qgScaleData.castHomAt G_out G_seq m)))
    have hlim : Filter.Tendsto
        (fun m => Real.log ((pushRaw.sets m).card : ℝ) / Real.log (qgK m))
        qgScaleData.U
        (nhds (W.size (W.pushforward q (Quotient.mk (qgScaleData.stateSetoid G_out)
          ((periodicBoxRaw qgScaleData (2 * d) uSeq).imageHom (qgScaleData.castHomAt G_seq G_out)))))) :=
      qgScaleData.setSize_tendsto Q_out pushRaw.sets (BoxWireScaleData.ApproxRaw.nonempty pushRaw)
    have hcard_ev : ∀ᶠ m in qgScaleData.U,
        (pushRaw.sets m).card = (periodicBox (p := 2 * d) (N := qgN m) (uSeq m)).card := by
      filter_upwards [qgScaleData.hU_atTop (Filter.Ici_mem_atTop (max mG mQ)), hEc_V] with m hm hmEc
      have hmG' : mG ≤ m := (le_max_left _ _).trans hm
      have hmQ' : mQ ≤ m := (le_max_right _ _).trans hm
      have h1_inj : Function.Injective (qgScaleData.castHomAt GmodK Q_out m) :=
        (qgScaleData.castHomAt_bijective_of_eq (hmQ m hmQ').symm).1
      have h2_inj : Function.Injective (G_seq.quotMk K_split (fun _ => bot_le) (fun _ => le_top) m) :=
        (hquot_bij_on_Ec m hmEc).1
      have h3_inj : Function.Injective (qgScaleData.castHomAt G_out G_seq m) :=
        (qgScaleData.castHomAt_bijective_of_eq (hmG m hmG')).1
      have h4_inj : Function.Injective (qgScaleData.castHomAt G_seq G_out m) :=
        (qgScaleData.castHomAt_bijective_of_eq (hmG m hmG').symm).1
      have h5_inj : Function.Injective (MixedSubquotSeq.fullSeqEquiv (2 * d) qgN m) :=
        (MixedSubquotSeq.fullSeqEquiv (2 * d) qgN m).injective
      have hcomp_inj : Function.Injective
          ((qgScaleData.castHomAt GmodK Q_out m).comp
            ((G_seq.quotMk K_split (fun _ => bot_le) (fun _ => le_top) m).comp
              (qgScaleData.castHomAt G_out G_seq m))) :=
        h1_inj.comp (h2_inj.comp h3_inj)
      change ((((periodicBox (p := 2 * d) (N := qgN m) (uSeq m)).image
          (MixedSubquotSeq.fullSeqEquiv (2 * d) qgN m)).image
          (qgScaleData.castHomAt G_seq G_out m)).image _).card = _
      exact ((Finset.card_image_of_injective _ hcomp_inj).trans
        (Finset.card_image_of_injective _ h4_inj)).trans
        (Finset.card_image_of_injective _ h5_inj)
    have hbox_lo_hi : ∀ m,
        (uSeq m) ^ (2 * d) ≤ (periodicBox (p := 2 * d) (N := qgN m) (uSeq m)).card ∧
        (periodicBox (p := 2 * d) (N := qgN m) (uSeq m)).card ≤ (2 * uSeq m + 1) ^ (2 * d) := by
      intro m
      constructor
      · let ι : (Fin (2 * d) → Fin (uSeq m)) → (Fin (2 * d) → ZMod (qgN m)) :=
          fun u i => ((u i).val : ZMod (qgN m))
        have hinj : Function.Injective ι := fun u v hEq => by
          ext i
          have hi := congrArg ZMod.val (congrFun hEq i)
          have hu : (u i).val < qgN m := lt_of_lt_of_le (u i).isLt (hu_le m)
          have hv : (v i).val < qgN m := lt_of_lt_of_le (v i).isLt (hu_le m)
          simpa [ι, ZMod.val_natCast, Nat.mod_eq_of_lt hu, Nat.mod_eq_of_lt hv] using hi
        have hmaps : Finset.univ.image ι ⊆ periodicBox (p := 2 * d) (N := qgN m) (uSeq m) := by
          intro x hx
          rcases Finset.mem_image.mp hx with ⟨u, _, rfl⟩
          rw [mem_periodicBox]
          unfold torusDist; rw [Finset.sup_le_iff]; intro i _
          have hu : (u i).val < qgN m := lt_of_lt_of_le (u i).isLt (hu_le m)
          unfold torusCoordDist; refine (min_le_left _ _).trans ?_
          change (((u i).val : ZMod (qgN m)) - 0).val ≤ uSeq m
          rw [sub_zero, ZMod.val_natCast, Nat.mod_eq_of_lt hu]
          exact (u i).isLt.le
        calc (uSeq m) ^ (2 * d) = Fintype.card (Fin (2 * d) → Fin (uSeq m)) := by
              rw [Fintype.card_fun, Fintype.card_fin, Fintype.card_fin]
          _ = (Finset.univ.image ι).card := (Finset.card_image_of_injective Finset.univ hinj).symm
          _ ≤ (periodicBox (p := 2 * d) (N := qgN m) (uSeq m)).card := Finset.card_le_card hmaps
      · let ψ : (Fin (2 * d) → ZMod (qgN m)) → (Fin (2 * d) → Fin (2 * uSeq m + 1)) := fun x i =>
          if h : 0 ≤ centeredLift (x i) + (uSeq m : ℤ) ∧
              (centeredLift (x i) + (uSeq m : ℤ)).toNat < 2 * uSeq m + 1 then
            ⟨(centeredLift (x i) + (uSeq m : ℤ)).toNat, h.2⟩
          else ⟨0, by omega⟩
        have hinj : Set.InjOn ψ (periodicBox (p := 2 * d) (N := qgN m) (uSeq m)) := by
          intro x hx y hy hEq
          have hx' := mem_periodicBox.mp hx
          have hy' := mem_periodicBox.mp hy
          ext i
          have hxi : (centeredLift (x i)).natAbs ≤ uSeq m := by
            rw [centeredLift_natAbs]; exact (torusCoordDist_le_torusDist x 0 i).trans hx'
          have hyi : (centeredLift (y i)).natAbs ≤ uSeq m := by
            rw [centeredLift_natAbs]; exact (torusCoordDist_le_torusDist y 0 i).trans hy'
          have hbx : 0 ≤ centeredLift (x i) + (uSeq m : ℤ) ∧
              (centeredLift (x i) + (uSeq m : ℤ)).toNat < 2 * uSeq m + 1 := by omega
          have hby : 0 ≤ centeredLift (y i) + (uSeq m : ℤ) ∧
              (centeredLift (y i) + (uSeq m : ℤ)).toNat < 2 * uSeq m + 1 := by omega
          have hi := congrArg Fin.val (congrFun hEq i)
          simp only [ψ, hbx, hby, and_self, ↓reduceDIte] at hi
          have hcl : centeredLift (x i) = centeredLift (y i) := by omega
          rw [← centeredLift_cast_self (x i), ← centeredLift_cast_self (y i), hcl]
        calc (periodicBox (p := 2 * d) (N := qgN m) (uSeq m)).card
            = ((periodicBox (p := 2 * d) (N := qgN m) (uSeq m)).image ψ).card :=
                (Finset.card_image_of_injOn hinj).symm
          _ ≤ Fintype.card (Fin (2 * d) → Fin (2 * uSeq m + 1)) := Finset.card_le_univ _
          _ = (2 * uSeq m + 1) ^ (2 * d) := by rw [Fintype.card_fun, Fintype.card_fin, Fintype.card_fin]
    have hlo : Filter.Tendsto (fun _ : ℕ => (2 * (e : ℝ)) * (d : ℝ))
        qgScaleData.U (nhds ((2 * (e : ℝ)) * (d : ℝ))) := tendsto_const_nhds
    have hhi : Filter.Tendsto
        (fun m => (2 * (e : ℝ)) * (d : ℝ) + (2 * (d : ℝ)) * Real.log 3 / Real.log (qgK m))
        qgScaleData.U (nhds ((2 * (e : ℝ)) * (d : ℝ))) := by
      have h0 : Filter.Tendsto (fun m => (2 * (d : ℝ)) * Real.log 3 / Real.log (qgK m))
          qgScaleData.U (nhds 0) := tendsto_const_nhds.div_atTop qgScaleData.hr_tendsto
      simpa using hlo.add h0
    let targetSize : ℝ :=
      W.size (W.pushforward q (Quotient.mk (qgScaleData.stateSetoid G_out)
        ((periodicBoxRaw qgScaleData (2 * d) uSeq).imageHom (qgScaleData.castHomAt G_seq G_out))))
    have hge : (2 * (e : ℝ)) * (d : ℝ) ≤ targetSize := by
      refine le_of_tendsto_of_tendsto hlo hlim ?_
      filter_upwards [hcard_ev] with m hm
      have hlog_pos : 0 < Real.log (qgK m) := Real.log_pos (by dsimp [qgK]; linarith)
      have hu_pos : (0 : ℝ) < ((uSeq m : ℝ) ^ (2 * d)) := by
        have : (1 : ℝ) ≤ (uSeq m : ℝ) := Nat.one_le_cast.mpr (hu_ge1 m)
        positivity
      have hR : ((uSeq m : ℝ) ^ (2 * d)) ≤ ((pushRaw.sets m).card : ℝ) := by
        rw [hm]; exact_mod_cast (hbox_lo_hi m).1
      have hlog_le := Real.log_le_log hu_pos hR
      rw [hu_eq m, ← pow_mul, Real.log_pow] at hlog_le
      have hdiv := div_le_div_of_nonneg_right hlog_le hlog_pos.le
      rw [mul_div_cancel_right₀ _ hlog_pos.ne'] at hdiv
      convert hdiv using 1; push_cast; ring
    have hle : targetSize ≤ (2 * (e : ℝ)) * (d : ℝ) := by
      refine le_of_tendsto_of_tendsto hlim hhi ?_
      filter_upwards [hcard_ev] with m hm
      have hlog_pos : 0 < Real.log (qgK m) := Real.log_pos (by dsimp [qgK]; linarith)
      have hpos_card : (0 : ℝ) < ((pushRaw.sets m).card : ℝ) := by
        rw [hm]; exact Nat.cast_pos.mpr (Finset.card_pos.mpr ⟨0, zero_mem_periodicBox (uSeq m)⟩)
      have h2u1_le : (2 * (uSeq m : ℝ) + 1) ≤ 3 * (uSeq m : ℝ) := by
        have : (1 : ℝ) ≤ (uSeq m : ℝ) := Nat.one_le_cast.mpr (hu_ge1 m)
        linarith
      have hR : ((pushRaw.sets m).card : ℝ) ≤ (3 * (uSeq m : ℝ)) ^ (2 * d) := by
        rw [hm]
        calc ((periodicBox (p := 2 * d) (N := qgN m) (uSeq m)).card : ℝ)
            ≤ ((2 * uSeq m + 1 : ℕ) : ℝ) ^ (2 * d) := by exact_mod_cast (hbox_lo_hi m).2
          _ = (2 * (uSeq m : ℝ) + 1) ^ (2 * d) := by push_cast; rfl
          _ ≤ (3 * (uSeq m : ℝ)) ^ (2 * d) := pow_le_pow_left₀ (by positivity) h2u1_le _
      have hlog_le := Real.log_le_log hpos_card hR
      have hu_pos : (0 : ℝ) < (uSeq m : ℝ) := by
        have : (1 : ℝ) ≤ (uSeq m : ℝ) := Nat.one_le_cast.mpr (hu_ge1 m)
        linarith
      rw [Real.log_pow, Real.log_mul (by norm_num) hu_pos.ne', hu_eq m, Real.log_pow] at hlog_le
      have hdiv := div_le_div_of_nonneg_right hlog_le hlog_pos.le
      have hrhs : ((2 * d : ℕ) : ℝ) * (Real.log 3 + (e : ℝ) * Real.log (qgK m)) / Real.log (qgK m) =
          (2 * (e : ℝ)) * (d : ℝ) + (2 * (d : ℝ)) * Real.log 3 / Real.log (qgK m) := by
        push_cast; field_simp [hlog_pos.ne']; ring
      linarith
    exact le_antisymm hle hge
  have hsize_R : W.size R = 2 * (d : ℝ) := by
    have h := hpush_box_size qgL 1
      (fun m => by dsimp [qgL, qgK]; push_cast; ring)
      (fun m => calc qgL m = m + 16 := rfl
        _ ≤ (m + 16) ^ 3 := Nat.le_self_pow (by norm_num) _
        _ = qgN m := (qgN_eq_cube m).symm)
      (fun m => by have := qgL_ge_16 m; omega)
    simpa using h
  have hsize_pushJ : W.size (W.pushforward q J) = 4 * (d : ℝ) := by
    have h := hpush_box_size qgQ 2
      (fun m => by dsimp [qgQ, qgK]; push_cast; ring)
      (fun m => calc qgQ m = (m + 16) ^ 2 := rfl
        _ ≤ (m + 16) ^ 3 := Nat.pow_le_pow_right (by omega) (by norm_num)
        _ = qgN m := (qgN_eq_cube m).symm)
      (fun m => by have := qgQ_ge_16 m; omega)
    simpa [show (2 : ℝ) * 2 = 4 by norm_num] using h
  have hlog_GmodK : W.logCard (real.realObj GmodK) = 6 * (d : ℝ) := by
    have hlim_hot : Filter.Tendsto
        (fun m => Real.log (((qgScaleData.hotRaw Q_out).sets m).card : ℝ) / Real.log (qgK m))
        qgScaleData.U (nhds (W.logCard (real.realObj GmodK))) :=
      qgScaleData.setSize_tendsto Q_out (qgScaleData.hotRaw Q_out).sets
        (BoxWireScaleData.ApproxRaw.nonempty _)
    have hconst_ev : ∀ᶠ m in qgScaleData.U,
        6 * (d : ℝ) = Real.log (((qgScaleData.hotRaw Q_out).sets m).card : ℝ) / Real.log (qgK m) := by
      filter_upwards [qgScaleData.hU_atTop (Filter.Ici_mem_atTop mQ), hEc_V] with m hm hmEc
      have hlog_pos : 0 < Real.log (qgK m) := Real.log_pos (by dsimp [qgK]; linarith)
      have hcard_eq : ((qgScaleData.hotRaw Q_out).sets m).card = (qgN m) ^ (2 * d) := by
        have h0 : ((qgScaleData.hotRaw Q_out).sets m).card = Nat.card (Q_out.carrier m) := by
          change Fintype.card (Q_out.carrier m) = Nat.card (Q_out.carrier m)
          exact (Nat.card_eq_fintype_card).symm
        have h1 : Nat.card (Q_out.carrier m) = Nat.card (GmodK.carrier m) :=
          Nat.card_congr (Equiv.ofBijective _ (qgScaleData.castHomAt_bijective_of_eq (hmQ m hm)))
        have h2 : Nat.card (G_seq.carrier m) = Nat.card (GmodK.carrier m) :=
          Nat.card_congr (Equiv.ofBijective _ (hquot_bij_on_Ec m hmEc))
        have h3 : Nat.card (Fin (2 * d) → ZMod (qgN m)) = Nat.card (G_seq.carrier m) :=
          Nat.card_congr (MixedSubquotSeq.fullSeqEquiv (2 * d) qgN m).toEquiv
        have h4 : Nat.card (Fin (2 * d) → ZMod (qgN m)) = (qgN m) ^ (2 * d) := by
          rw [Nat.card_eq_fintype_card, Fintype.card_fun, Fintype.card_fin, ZMod.card]
        exact h0.trans (h1.trans (h2.symm.trans (h3.symm.trans h4)))
      have hN_cast : (qgN m : ℝ) = (qgK m) ^ 3 := by
        rw [qgN_eq_cube]; dsimp [qgK]; push_cast; ring
      symm
      rw [hcard_eq, Nat.cast_pow, hN_cast, ← pow_mul, Real.log_pow,
        mul_div_cancel_right₀ _ hlog_pos.ne']
      push_cast; ring
    exact tendsto_nhds_unique hlim_hot (tendsto_const_nhds.congr' hconst_ev)
  -- Verify `capacity_coherence_of_ultrafilter_quotient_grading` fires directly on `(J, R)`!
  let pg := qgCondHPreQuotientGrading W (real.realObj G_seq) d
  have hcoherence := capacity_coherence_of_ultrafilter_quotient_grading
    (W := W) (AU := real.realObj G_seq) (G := real.realObj GmodK) (d := d)
    pg U hU_atTop J q hq_surj H
    (UProdState := fun _ => PUnit) (QuotState := fun _ => ℝ)
    (uProdDist := fun _ _ _ => 0) (uActual := fun _ => ()) (uStep := fun _ => ())
    (quotDist := fun _ x y => |x - y|) (quotLen := fun _ x => x)
    (C_qLen := 1) zero_le_one (fun _ _ _ => by simp)
    (gradeQuot := fun m σ _ => pg.quotGrade m (H m) σ (torusBoxIdx (k := 2 * d) (qgL m) (qgQ m)))
    (fun _ _ _ _ _ => by simp)
    (uProdRep := fun _ X => X = J)
    (quotRep := fun x R' => R' = R ∧ Filter.Tendsto x (U : Filter ℕ) (nhds (W.size R)))
    rfl
    (fun _ _ h => h.1 ▸ h.2)
    (fun σ _ _ X hX => by
      subst hX
      refine ⟨R, ⟨rfl, ?_⟩, hR_dom⟩
      rw [hsize_R]
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [hE_U] with m hm
      have hHm : H m = pontryaginAnnihilator (qgSepKernel (2 * d) m) := by
        dsimp only [H, K_split]; simp only [hm, ↓reduceIte]; rfl
      have hcal := qgCondH_box_on_sepKernel W (real.realObj G_seq) d m Quotient.out
      symm
      have hign : ∀ (H₁ H₂ : AddSubgroup (Fin (2 * d) → ZMod (qgQ m * qgL m)))
          (_ : H₁ = H₂)
          (σ₁ : ((Fin (2 * d) → ZMod (qgQ m * qgL m)) ⧸ H₁) → (Fin (2 * d) → ZMod (qgQ m * qgL m)))
          (σ₂ : ((Fin (2 * d) → ZMod (qgQ m * qgL m)) ⧸ H₂) → (Fin (2 * d) → ZMod (qgQ m * qgL m))),
          pg.quotGrade m H₁ σ₁ (torusBoxIdx (k := 2 * d) (qgL m) (qgQ m)) =
          pg.quotGrade m H₂ σ₂ (torusBoxIdx (k := 2 * d) (qgL m) (qgQ m)) := by
        rintro H₁ _ rfl _ _; rfl
      exact (hign (H m) (pontryaginAnnihilator (qgSepKernel (2 * d) m)) hHm (σ m) Quotient.out).trans hcal)
    (fun _ _ _ => rfl)
    (dist_box := fun _ => 0) (fun _ => le_rfl) (fun ε hε => ⟨0, fun _ _ => by simp [hε.le]⟩)
    hE_U hH_sep
    ⟨0, fun m _ => Real.log_pos (by dsimp [qgK]; linarith)⟩
    (fun M => ⟨Nat.ceil (Real.exp M), fun m hm => by
      have h1 : Real.exp M ≤ (qgK m) := by
        have hc : Real.exp M ≤ (Nat.ceil (Real.exp M) : ℝ) := Nat.le_ceil _
        have hmR : (Nat.ceil (Real.exp M) : ℝ) ≤ (m : ℝ) := Nat.cast_le.mpr hm
        dsimp [qgK]; linarith
      calc M = Real.log (Real.exp M) := (Real.log_exp M).symm
        _ ≤ Real.log (qgK m) := Real.log_le_log (Real.exp_pos M) h1⟩)
    hH_tendsto
  rcases hcoherence with ⟨R', ⟨hR'_eq, _⟩, _, _, _, _⟩
  subst hR'_eq
  exact ⟨J, R, hU_atTop, hE_U, hEc_V, hq_surj, hH_sep, hH_tendsto, hR_dom,
    hsize_R, hsize_pushJ, hlog_GmodK, by linarith, by linarith⟩

end StrictSingleQuotientWitnessPart2

/-! #### Part 3: Non-Droppable Ambient-Capacity Witness for `combined_prod_size_lt_ambient_of_weight_shift` -/

section CapacityIdentityNecessityPart3

/-- **Non-Droppable Ambient-Capacity Witness (`capacity_identity_needed_for_nonhot_witness`):**
In `combined_prod_size_lt_ambient_of_weight_shift`, with `d = 1`, `B = 1`, `C = 2`, `ν = 1`,
`w = h_idx = R₀ = 0` (`2 d (B + C + 1 / ν) = 8`), on `qgScaleData` (`W.logCard G = 6`), the
hot states `J = W.hot G`, `M 0 = W.hot G_2`, `Z = W.hot G_2` satisfy ALL remaining (non-capacity)
hypotheses (projection arrows, `W.size (M k) ≤ W.size Z - w`, `W.size Z = 2 (C + h_idx + 1 / ν) = 6`,
and `W.size J = 6 < 8`) while `J = W.hot G` — showing concretely that the remaining premises alone
do not rule out `J = W.hot U` (an ambient-capacity lower bound such as `W.logCard U > d (W.size Z - w)`
or `W.logCard U ≥ 2 d (B + C + 1 / ν)` cannot simply be dropped). -/
theorem capacity_identity_needed_for_nonhot_witness :
    let W := qgScaleData.toWireOrderSystem
    let real := qgScaleData.toFiniteWireSeqRealization
    let G := MixedSubquotSeq.fullSeq (2 * 1) qgN
    let G2 := MixedSubquotSeq.fullSeq 2 qgN
    let J : W.State (real.realObj G) := W.hot (real.realObj G)
    let M : Fin 1 → W.State (real.realObj G2) := fun _ => W.hot (real.realObj G2)
    let Z : W.State (real.realObj G2) := W.hot (real.realObj G2)
    (∀ k : Fin 1, W.Arrow (real.realHom (twoCoordProjSeqHom (d := 1) (NSeq := qgN) k)) J (M k)) ∧
    (∀ k : Fin 1, W.size (M k) ≤ W.size Z - 0) ∧
    W.size Z = 2 * ((2 : ℝ) + 0 + 1 / 1) ∧
    W.size J < 2 * (1 : ℝ) * (1 + 2 + 1 / 1) ∧
    W.logCard (real.realObj G) = 6 ∧
    J = W.hot (real.realObj G) := by
  intro W real G G2 J M Z
  have hlog2 : W.logCard (real.realObj G2) = 6 := by
    apply real.realObj_logCard G2 6
    have hconst : (fun m => Real.log (Nat.card (G2.carrier m) : ℝ) / Real.log (qgK m)) =
        fun _ => (6 : ℝ) := by
      funext m
      have : NeZero (qgN m) := ⟨(qgN_pos m).ne'⟩
      have hlog_pos : 0 < Real.log (qgK m) := Real.log_pos (by dsimp [qgK]; linarith)
      have hcard : Nat.card (G2.carrier m) = (qgN m) ^ 2 := by
        rw [← Nat.card_congr (MixedSubquotSeq.fullSeqEquiv 2 qgN m).toEquiv,
          Nat.card_eq_fintype_card, Fintype.card_fun, Fintype.card_fin, ZMod.card]
      have hN_cast : (qgN m : ℝ) = (qgK m) ^ 3 := by
        rw [qgN_eq_cube]; dsimp [qgK]; push_cast; ring
      rw [hcard, Nat.cast_pow, hN_cast, ← pow_mul, Real.log_pow,
        mul_div_cancel_right₀ _ hlog_pos.ne']
      norm_num
    change Filter.Tendsto (fun m => Real.log (Nat.card (G2.carrier m) : ℝ) / Real.log (qgK m))
      Filter.atTop (nhds 6)
    rw [hconst]
    exact tendsto_const_nhds
  have hZ : W.size Z = 6 := by rw [W.size_hot, hlog2]
  have hJ : W.size J = 6 := hZ
  refine ⟨fun k => W.arrow_to_hot _ J, fun _ => by simp [M, Z], by norm_num [hZ],
    by norm_num [hJ], hlog2, rfl⟩

end CapacityIdentityNecessityPart3

/-! #### Part 4: All-Kernel Refutation of Complementary Ultrafilter (`U ≠ V`) -/

section AllKernelRefutationPart4

open Classical in
/-- **All-Kernel Refutation of Complementary Ultrafilter (`all_kernel_refutes_complementary_ultrafilter`):**
On `qgScaleData` (`V = qgScaleData.U`, `U = V.map Nat.succ`, parity split `E ∈ U` with `Eᶜ ∈ V`),
for every `d ≥ 1`, let `K_triv m := if m ∈ E then qgSepKernel (2 * d) m else ⊤` (trivial quotient
on `Eᶜ`) and `H m := pontryaginAnnihilator (K_triv m)`. Then:
1. `W.logCard (real.realObj (G_seq / K_triv)) = 0` along `V`;
2. `H m` is `qgL m`-separated on `E ∈ U` and `subgroupLogCardRatio (H m) (log (qgK m)) →_U 2 * d`;
3. For ANY `PreQuotientSourceMarkerGrading`, ANY state `J`, and ANY `U`-representative
   quotient-grading data satisfying the hypotheses of
   `capacity_coherence_of_ultrafilter_quotient_grading` on `(q, H)`, we derive **`False`**
   (`2 * d ≤ W.logCard (G / K_triv) = 0`, contradicting `1 ≤ d`). -/
theorem all_kernel_refutes_complementary_ultrafilter
    (d : ℕ) (hd : 1 ≤ d) :
    let W := qgScaleData.toWireOrderSystem
    let real := qgScaleData.toFiniteWireSeqRealization
    let G_seq := MixedSubquotSeq.fullSeq (2 * d) qgN
    let U : Ultrafilter ℕ := qgScaleData.U.map Nat.succ
    let E : Set ℕ :=
      if { m : ℕ | Even m } ∈ (U : Filter ℕ) then { m : ℕ | Even m } else { m : ℕ | ¬ Even m }
    let K_triv : ∀ m, AddSubgroup (Fin (2 * d) → ZMod (qgN m)) :=
      fun m => if m ∈ E then qgSepKernel (2 * d) m else ⊤
    let GmodK := G_seq.quotSeq K_triv (fun _ => bot_le) (fun _ => le_top)
    let q := real.realHom (G_seq.quotMk K_triv (fun _ => bot_le) (fun _ => le_top))
    let H : ∀ m, AddSubgroup (Fin (2 * d) → ZMod (qgQ m * qgL m)) :=
      fun m => pontryaginAnnihilator (K_triv m)
    (U : Filter ℕ) ≤ Filter.atTop ∧
    E ∈ (U : Filter ℕ) ∧
    Eᶜ ∈ (qgScaleData.U : Filter ℕ) ∧
    W.IsSurj q ∧
    W.logCard (real.realObj GmodK) = 0 ∧
    (∀ m ∈ E, ∀ h ∈ H m, h ≠ 0 → qgL m < torusDist h 0) ∧
    Filter.Tendsto
      (fun m => subgroupLogCardRatio (qgN_pos m) (H m) (Real.log (qgK m)))
      (U : Filter ℕ) (nhds (2 * (d : ℝ))) ∧
    (∀ (pg : PreQuotientSourceMarkerGrading W (real.realObj G_seq) d
          qgL qgQ
          (fun m => by have := qgL_ge_16 m; omega)
          (fun m => by have := qgQ_ge_16 m; omega)
          (fun m => Real.log (qgK m)))
       (J : W.State (real.realObj G_seq))
       (UProdState QuotState : ℕ → Type*)
       (uProdDist : ∀ m, UProdState m → UProdState m → ℝ)
       (uActual uStep : ∀ m, UProdState m)
       (quotDist : ∀ m, QuotState m → QuotState m → ℝ)
       (quotLen : ∀ m, QuotState m → ℝ)
       (C_qLen : ℝ) (_hC_qLen : 0 ≤ C_qLen)
       (_hquotLen_lip : ∀ (m : ℕ) (x y : QuotState m),
         |quotLen m x - quotLen m y| ≤ C_qLen * quotDist m x y)
       (gradeQuot : ∀ (m : ℕ),
         (((Fin (2 * d) → ZMod (qgQ m * qgL m)) ⧸ H m) → (Fin (2 * d) → ZMod (qgQ m * qgL m))) →
         UProdState m → QuotState m)
       (_hgradeQuot_nonexp : ∀ (m : ℕ)
         (σ : ((Fin (2 * d) → ZMod (qgQ m * qgL m)) ⧸ H m) →
           (Fin (2 * d) → ZMod (qgQ m * qgL m))),
         (∀ z, QuotientAddGroup.mk (s := H m) (σ z) = z) →
         ∀ s₁ s₂ : UProdState m,
           quotDist m (gradeQuot m σ s₁) (gradeQuot m σ s₂) ≤ uProdDist m s₁ s₂)
       (uProdRep : (∀ m, UProdState m) → W.State (real.realObj G_seq) → Prop)
       (quotRep : (∀ m, QuotState m) → W.State (real.realObj GmodK) → Prop)
       (_huProdRep : uProdRep uActual J)
       (_hquotRep_size_tendsto : ∀ (x : ∀ m, QuotState m) (R : W.State (real.realObj GmodK)),
         quotRep x R → Filter.Tendsto (fun m => quotLen m (x m)) (U : Filter ℕ) (nhds (W.size R)))
       (_hgradeQuot_rep_le :
         ∀ (σ : ∀ m, ((Fin (2 * d) → ZMod (qgQ m * qgL m)) ⧸ H m) →
             (Fin (2 * d) → ZMod (qgQ m * qgL m))),
           (∀ m z, QuotientAddGroup.mk (s := H m) (σ m z) = z) →
           ∀ (u : ∀ m, UProdState m) (X : W.State (real.realObj G_seq)), uProdRep u X →
             ∃ R : W.State (real.realObj GmodK),
               quotRep (fun m => gradeQuot m (σ m) (u m)) R ∧
               (∀ Z : W.State (real.realObj GmodK), W.Arrow q X Z → W.le R Z))
       (_hquotLen_box_cal :
         ∀ (m : ℕ)
           (σ : ((Fin (2 * d) → ZMod (qgQ m * qgL m)) ⧸ H m) →
             (Fin (2 * d) → ZMod (qgQ m * qgL m))),
           (∀ z, QuotientAddGroup.mk (s := H m) (σ z) = z) →
           let _ : NeZero (qgQ m) := ⟨(by have := qgQ_ge_16 m; omega : 0 < qgQ m).ne'⟩
           quotLen m (gradeQuot m σ (uStep m)) =
             pg.quotGrade m (H m) σ (torusBoxIdx (k := 2 * d) (qgL m) (qgQ m)))
       (dist_box : ℕ → ℝ)
       (_huDist_le : ∀ m, uProdDist m (uActual m) (uStep m) ≤ dist_box m)
       (_hdist_box_ev : ∀ ε : ℝ, 0 < ε → ∃ M₁ : ℕ, ∀ m : ℕ, M₁ ≤ m → C_qLen * dist_box m ≤ ε),
       False) := by
  intro W real G_seq U E K_triv GmodK q H
  have hd_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr (by omega)
  have hU_atTop : (U : Filter ℕ) ≤ Filter.atTop := by
    change Filter.map Nat.succ (qgScaleData.U : Filter ℕ) ≤ Filter.atTop
    exact (Filter.map_mono qgScaleData.hU_atTop).trans (Filter.tendsto_add_atTop_nat 1)
  have hE_U : E ∈ (U : Filter ℕ) := by
    dsimp only [E]
    by_cases hEv : { m : ℕ | Even m } ∈ (U : Filter ℕ)
    · simp only [hEv, ↓reduceIte]
    · simp only [hEv, ↓reduceIte]
      exact (Ultrafilter.mem_or_compl_mem U { m : ℕ | Even m }).resolve_left hEv
  have hEc_V : Eᶜ ∈ (qgScaleData.U : Filter ℕ) := by
    dsimp only [E]
    by_cases hEv : { m : ℕ | Even m } ∈ (U : Filter ℕ)
    · simp only [hEv, ↓reduceIte]
      have hpre : Nat.succ ⁻¹' { m : ℕ | Even m } ∈ (qgScaleData.U : Filter ℕ) := hEv
      have heq : Nat.succ ⁻¹' { m : ℕ | Even m } = ({ m : ℕ | Even m })ᶜ := by
        ext m; change Even (m + 1) ↔ ¬ Even m; exact Nat.even_add_one
      rwa [heq] at hpre
    · simp only [hEv, ↓reduceIte]
      have hodd : { m : ℕ | ¬ Even m } ∈ (U : Filter ℕ) :=
        (Ultrafilter.mem_or_compl_mem U { m : ℕ | Even m }).resolve_left hEv
      have hpre : Nat.succ ⁻¹' { m : ℕ | ¬ Even m } ∈ (qgScaleData.U : Filter ℕ) := hodd
      have heq : Nat.succ ⁻¹' { m : ℕ | ¬ Even m } = ({ m : ℕ | ¬ Even m })ᶜ := by
        ext m; change (¬ Even (m + 1)) ↔ ¬ (¬ Even m); rw [Nat.even_add_one]
      rwa [heq] at hpre
  have hq_surj : W.IsSurj q :=
    real.realHom_surj _ ⟨0, fun m _ => G_seq.quotMk_surjective K_triv _ _ m⟩
  have hH_sep : ∀ m ∈ E, ∀ h ∈ H m, h ≠ 0 → qgL m < torusDist h 0 := by
    intro m hm h hh hne
    have hh' : h ∈ pontryaginAnnihilator (qgSepKernel (2 * d) m) := by
      dsimp only [H, K_triv] at hh; simp only [hm, ↓reduceIte] at hh; exact hh
    exact qgSepKernel_annihilator_separated (2 * d) m h hh' hne
  have hH_tendsto : Filter.Tendsto
      (fun m => subgroupLogCardRatio (qgN_pos m) (H m) (Real.log (qgK m)))
      (U : Filter ℕ) (nhds (2 * (d : ℝ))) := by
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [hE_U] with m hm
    have hlog_pos : 0 < Real.log (qgK m) := Real.log_pos (by dsimp [qgK]; linarith)
    have hL_eq : (qgL m : ℝ) = qgK m := by dsimp [qgL, qgK]; push_cast; ring
    have hcard : Nat.card (H m) = (qgL m) ^ (2 * d) := by
      have hHm : H m = pontryaginAnnihilator (qgSepKernel (2 * d) m) := by
        dsimp only [H, K_triv]; simp only [hm, ↓reduceIte]; rfl
      rw [hHm]
      have hc1 := card_quotient_eq_card_pontryaginAnnihilator (qgN_pos m) (qgSepKernel (2 * d) m)
      exact hc1.symm.trans (qgSepKernel_quot_card (2 * d) m)
    symm
    unfold subgroupLogCardRatio
    have : NeZero (qgQ m * qgL m) := ⟨(qgN_pos m).ne'⟩
    have hfc : @Fintype.card (H m) (by classical exact inferInstance) = (qgL m) ^ (2 * d) := by
      rw [← Nat.card_eq_fintype_card]
      exact hcard
    exact (congrArg (fun n : ℕ => Real.log (n : ℝ) / Real.log (qgK m)) hfc).trans
      (by rw [Nat.cast_pow, hL_eq, Real.log_pow, mul_div_cancel_right₀ _ hlog_pos.ne']; push_cast; ring)
  let Q_out := Quotient.out (Quotient.mk qgScaleData.objSetoid GmodK)
  rcases @Quotient.exact _ qgScaleData.objSetoid _ _
    (Quotient.out_eq (Quotient.mk qgScaleData.objSetoid GmodK)) with ⟨mQ, hmQ⟩
  have hlog_zero : W.logCard (real.realObj GmodK) = 0 := by
    have hlim_hot : Filter.Tendsto
        (fun m => Real.log (((qgScaleData.hotRaw Q_out).sets m).card : ℝ) / Real.log (qgK m))
        qgScaleData.U (nhds (W.logCard (real.realObj GmodK))) :=
      qgScaleData.setSize_tendsto Q_out (qgScaleData.hotRaw Q_out).sets
        (BoxWireScaleData.ApproxRaw.nonempty _)
    have hzero_ev : ∀ᶠ m in qgScaleData.U,
        (0 : ℝ) = Real.log (((qgScaleData.hotRaw Q_out).sets m).card : ℝ) / Real.log (qgK m) := by
      filter_upwards [qgScaleData.hU_atTop (Filter.Ici_mem_atTop mQ), hEc_V] with m hm hmEc
      have hnot : m ∉ E := hmEc
      have htop : K_triv m = ⊤ := by dsimp only [K_triv]; simp [hnot]
      have hsub : Subsingleton (GmodK.carrier m) := by
        refine ⟨fun a b => ?_⟩
        induction a using QuotientAddGroup.induction_on with | H va =>
        induction b using QuotientAddGroup.induction_on with | H vb =>
        apply QuotientAddGroup.eq.mpr
        change (-va + vb).1 ∈ K_triv m
        rw [htop]
        trivial
      have hcard1 : ((qgScaleData.hotRaw Q_out).sets m).card = 1 := by
        have h0 : ((qgScaleData.hotRaw Q_out).sets m).card = Nat.card (Q_out.carrier m) := by
          change Fintype.card (Q_out.carrier m) = Nat.card (Q_out.carrier m)
          exact (Nat.card_eq_fintype_card).symm
        have h1 : Nat.card (Q_out.carrier m) = Nat.card (GmodK.carrier m) :=
          Nat.card_congr (Equiv.ofBijective _ (qgScaleData.castHomAt_bijective_of_eq (hmQ m hm)))
        have h2 : Nat.card (GmodK.carrier m) = 1 :=
          @Nat.card_unique (GmodK.carrier m) ⟨0⟩ hsub
        rw [h0, h1, h2]
      rw [hcard1]
      simp
    exact tendsto_nhds_unique hlim_hot (tendsto_const_nhds.congr' hzero_ev)
  refine ⟨hU_atTop, hE_U, hEc_V, hq_surj, hlog_zero, hH_sep, hH_tendsto, ?_⟩
  intro pg J UProdState QuotState uProdDist uActual uStep quotDist quotLen C_qLen hC_qLen
    hquotLen_lip gradeQuot hgradeQuot_nonexp uProdRep quotRep huProdRep hquotRep_size_tendsto
    hgradeQuot_rep_le hquotLen_box_cal dist_box huDist_le hdist_box_ev
  have hcoh := capacity_coherence_of_ultrafilter_quotient_grading
    (W := W) (AU := real.realObj G_seq) (G := real.realObj GmodK) (d := d)
    pg U hU_atTop J q hq_surj H
    uProdDist uActual uStep quotDist quotLen hC_qLen hquotLen_lip
    gradeQuot hgradeQuot_nonexp uProdRep quotRep huProdRep hquotRep_size_tendsto
    hgradeQuot_rep_le hquotLen_box_cal dist_box huDist_le hdist_box_ev
    hE_U hH_sep
    ⟨0, fun m _ => Real.log_pos (by dsimp [qgK]; linarith)⟩
    (fun M => ⟨Nat.ceil (Real.exp M), fun m hm => by
      have h1 : Real.exp M ≤ (qgK m) := by
        have hc : Real.exp M ≤ (Nat.ceil (Real.exp M) : ℝ) := Nat.le_ceil _
        have hmR : (Nat.ceil (Real.exp M) : ℝ) ≤ (m : ℝ) := Nat.cast_le.mpr hm
        dsimp [qgK]; linarith
      calc M = Real.log (Real.exp M) := (Real.log_exp M).symm
        _ ≤ Real.log (qgK m) := Real.log_le_log (Real.exp_pos M) h1⟩)
    hH_tendsto
  rcases hcoh with ⟨_, _, _, _, hle_log, _⟩
  linarith

end AllKernelRefutationPart4

/-! #### Part 5: Sharpened Ambient-Capacity Lower-Bound Theorems -/

section AmbientCapacityLowerBoundPart5

/-- **Sharpened Ambient-Capacity Lower-Bound Theorem (`combined_prod_nonhot_of_capacity_gt`):**
In `C97_LinkedWireBounds`'s coordinate-peeling setup, ANY strict ambient-capacity lower bound
`d * (W.size Z - w) < W.logCard U` already implies `W.size J < W.logCard U` and `J ≠ W.hot U`
(no exact equality `W.logCard U = 2 * d * (B + C + 1 / ν)` is needed). -/
theorem combined_prod_nonhot_of_capacity_gt
    {W : WireOrderSystem} {kSeq : ℕ → ℝ} {NSeq : ℕ → ℕ}
    (real : FiniteWireSeqRealization W kSeq NSeq)
    {d : ℕ} {w : ℝ}
    (J : W.State (real.realObj (MixedSubquotSeq.fullSeq (2 * d) NSeq)))
    (M : Fin d → W.State (real.realObj (MixedSubquotSeq.fullSeq 2 NSeq)))
    (Z : W.State (real.realObj (MixedSubquotSeq.fullSeq 2 NSeq)))
    (hproj : ∀ k : Fin d, W.Arrow (real.realHom (twoCoordProjSeqHom (d := d) (NSeq := NSeq) k)) J (M k))
    (hM_le : ∀ k : Fin d, W.size (M k) ≤ W.size Z - w)
    (hcap_gt : (d : ℝ) * (W.size Z - w) <
      W.logCard (real.realObj (MixedSubquotSeq.fullSeq (2 * d) NSeq))) :
    W.size J < W.logCard (real.realObj (MixedSubquotSeq.fullSeq (2 * d) NSeq)) ∧
    J ≠ W.hot (real.realObj (MixedSubquotSeq.fullSeq (2 * d) NSeq)) := by
  have hpeel := size_fullSeq_le_sum_coord_proj real d J M hproj
  have hsum_le : ∑ k : Fin d, W.size (M k) ≤ (d : ℝ) * (W.size Z - w) := by
    calc ∑ k : Fin d, W.size (M k)
        ≤ ∑ _k : Fin d, (W.size Z - w) := Finset.sum_le_sum fun k _ => hM_le k
      _ = (d : ℝ) * (W.size Z - w) := by simp [mul_sub]
  have hlt : W.size J < W.logCard (real.realObj (MixedSubquotSeq.fullSeq (2 * d) NSeq)) :=
    lt_of_le_of_lt (hpeel.trans hsum_le) hcap_gt
  refine ⟨hlt, fun hhot => ?_⟩
  have hs := congrArg W.size hhot
  rw [W.size_hot] at hs
  linarith

/-- **Weight-Shift Ambient-Capacity Inequality Corollary (`combined_prod_nonhot_of_capacity_ge_weight_shift`):**
Under `1 ≤ d`, `0 ≤ w`, `h_idx ≤ R₀`, `1 ≤ B - R₀`, and `W.size Z = 2 * (C + h_idx + 1 / ν)`,
the weak ambient-capacity inequality `2 * d * (B + C + 1 / ν) ≤ W.logCard U` suffices to prove
`W.size J < W.logCard U ∧ J ≠ W.hot U` via `combined_prod_nonhot_of_capacity_gt`. -/
theorem combined_prod_nonhot_of_capacity_ge_weight_shift
    {W : WireOrderSystem} {kSeq : ℕ → ℝ} {NSeq : ℕ → ℕ}
    (real : FiniteWireSeqRealization W kSeq NSeq)
    {d : ℕ} (hd : 1 ≤ d)
    {B C R₀ h_idx ν w : ℝ} (hw : 0 ≤ w) (h_le_R₀ : h_idx ≤ R₀) (hunit : 1 ≤ B - R₀)
    (J : W.State (real.realObj (MixedSubquotSeq.fullSeq (2 * d) NSeq)))
    (M : Fin d → W.State (real.realObj (MixedSubquotSeq.fullSeq 2 NSeq)))
    (Z : W.State (real.realObj (MixedSubquotSeq.fullSeq 2 NSeq)))
    (hproj : ∀ k : Fin d, W.Arrow (real.realHom (twoCoordProjSeqHom (d := d) (NSeq := NSeq) k)) J (M k))
    (hM_le : ∀ k : Fin d, W.size (M k) ≤ W.size Z - w)
    (hZ_size : W.size Z = 2 * (C + h_idx + 1 / ν))
    (hcap_ge : 2 * (d : ℝ) * (B + C + 1 / ν) ≤
      W.logCard (real.realObj (MixedSubquotSeq.fullSeq (2 * d) NSeq))) :
    W.size J < W.logCard (real.realObj (MixedSubquotSeq.fullSeq (2 * d) NSeq)) ∧
    J ≠ W.hot (real.realObj (MixedSubquotSeq.fullSeq (2 * d) NSeq)) := by
  have hd_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr (Nat.lt_of_lt_of_le Nat.zero_lt_one hd)
  have hgap : (d : ℝ) * (W.size Z - w) < 2 * (d : ℝ) * (B + C + 1 / ν) := by
    have hrew : (d : ℝ) * (W.size Z - w) = 2 * (d : ℝ) * (C - w / 2 + h_idx + 1 / ν) := by
      rw [hZ_size]; ring
    rw [hrew]
    exact mul_lt_mul_of_pos_left (by linarith) (by positivity)
  exact combined_prod_nonhot_of_capacity_gt real J M Z hproj hM_le (lt_of_lt_of_le hgap hcap_ge)

end AmbientCapacityLowerBoundPart5

/-! #### Part 6: Signed vs. Unsigned Pontryagin Annihilator (`v1` line 1276) -/

section SignedVsUnsignedPontryaginPart6

/-- Coordinate involution on `Fin (2 * d) → ZMod N` fixing the first (real) half `0 .. d - 1`
and negating the second (imaginary) half `d .. 2d - 1`. -/
def imagNegHalf (d N : ℕ) : (Fin (2 * d) → ZMod N) ≃+ (Fin (2 * d) → ZMod N) where
  toFun x i := if i.1 < d then x i else -x i
  invFun x i := if i.1 < d then x i else -x i
  left_inv x := by funext i; by_cases h : i.1 < d <;> simp [h]
  right_inv x := by funext i; by_cases h : i.1 < d <;> simp [h]
  map_add' x y := by funext i; by_cases h : i.1 < d <;> simp [h, add_comm]

/-- Signed Pontryagin annihilator (`v1` line 1276) with respect to the split pairing
`(h, x) ↦ ∑_{k < d} h_k x_k - ∑_{k < d} h_{d+k} x_{d+k} ∈ ZMod N`. -/
def signedPontryaginAnnihilator {d N : ℕ} (K : AddSubgroup (Fin (2 * d) → ZMod N)) :
    AddSubgroup (Fin (2 * d) → ZMod N) where
  carrier := { h | ∀ x ∈ K,
    (Finset.univ.sum fun k : Fin d => h ⟨k.1, by omega⟩ * x ⟨k.1, by omega⟩) -
    (Finset.univ.sum fun k : Fin d => h ⟨d + k.1, by omega⟩ * x ⟨d + k.1, by omega⟩) = 0 }
  zero_mem' := by intro x _; simp
  add_mem' := fun {a b} ha hb x hx => by
    have ha' := ha x hx
    have hb' := hb x hx
    simp only [Pi.add_apply, add_mul, Finset.sum_add_distrib]
    linear_combination ha' + hb'
  neg_mem' := fun {a} ha x hx => by
    have ha' := ha x hx
    simp only [Pi.neg_apply, neg_mul, Finset.sum_neg_distrib]
    linear_combination -ha'

private lemma signedDot_eq_unsignedDot_imagNegHalf {d N : ℕ}
    (h x : Fin (2 * d) → ZMod N) :
    (Finset.univ.sum fun k : Fin d => h ⟨k.1, by omega⟩ * x ⟨k.1, by omega⟩) -
    (Finset.univ.sum fun k : Fin d => h ⟨d + k.1, by omega⟩ * x ⟨d + k.1, by omega⟩) =
    Finset.univ.sum fun r : Fin (2 * d) => h r * (imagNegHalf d N x) r := by
  let e : (Fin d ⊕ Fin d) ≃ Fin (2 * d) :=
    { toFun := Sum.elim (fun k => ⟨k.1, by omega⟩) (fun k => ⟨d + k.1, by omega⟩)
      invFun := fun r => if hr : r.1 < d then Sum.inl ⟨r.1, hr⟩ else Sum.inr ⟨r.1 - d, by omega⟩
      left_inv := fun s => by
        rcases s with k | k
        · simp [k.2]
        · have hnot : ¬ (d + k.1 < d) := by omega
          simp [hnot]
      right_inv := fun r => by
        by_cases hr : r.1 < d
        · simp [hr]
        · simp [hr]; ext; dsimp; omega }
  rw [← Equiv.sum_comp e (fun r : Fin (2 * d) => h r * (imagNegHalf d N x) r), Fintype.sum_sum_type]
  have h1 : (Finset.univ.sum fun k : Fin d =>
      h (e (Sum.inl k)) * (imagNegHalf d N x) (e (Sum.inl k))) =
      Finset.univ.sum fun k : Fin d => h ⟨k.1, by omega⟩ * x ⟨k.1, by omega⟩ := by
    refine Finset.sum_congr rfl fun k _ => ?_
    change h ⟨k.1, by omega⟩ * (if k.1 < d then x ⟨k.1, by omega⟩ else -x ⟨k.1, by omega⟩) = _
    simp [k.2]
  have h2 : (Finset.univ.sum fun k : Fin d =>
      h (e (Sum.inr k)) * (imagNegHalf d N x) (e (Sum.inr k))) =
      -(Finset.univ.sum fun k : Fin d => h ⟨d + k.1, by omega⟩ * x ⟨d + k.1, by omega⟩) := by
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun k _ => ?_
    have hnot : ¬ (d + k.1 < d) := by omega
    change h ⟨d + k.1, by omega⟩ *
      (if d + k.1 < d then x ⟨d + k.1, by omega⟩ else -x ⟨d + k.1, by omega⟩) = _
    simp [hnot, mul_neg]
  rw [h1, h2, sub_eq_add_neg]

/-- **Signed–Unsigned Pontryagin Annihilator Equality Under `imagNegHalf`-Stability:**
Whenever `K ≤ (Fin (2 * d) → ZMod N)` is stable under `imagNegHalf d N`, the signed annihilator
(`v1` line 1276) coincides identically with the unsigned `pontryaginAnnihilator K`. -/
theorem signedPontryaginAnnihilator_eq_of_imagNeg_stable {d N : ℕ}
    (K : AddSubgroup (Fin (2 * d) → ZMod N))
    (hK_stable : ∀ x ∈ K, imagNegHalf d N x ∈ K) :
    signedPontryaginAnnihilator K = pontryaginAnnihilator K := by
  ext h
  change (∀ x ∈ K,
      (Finset.univ.sum fun k : Fin d => h ⟨k.1, by omega⟩ * x ⟨k.1, by omega⟩) -
      (Finset.univ.sum fun k : Fin d => h ⟨d + k.1, by omega⟩ * x ⟨d + k.1, by omega⟩) = 0) ↔
    (∀ x ∈ K, Finset.univ.sum (fun r : Fin (2 * d) => h r * x r) = 0)
  constructor
  · intro hh x hx
    have h1 := hh (imagNegHalf d N x) (hK_stable x hx)
    rw [signedDot_eq_unsignedDot_imagNegHalf] at h1
    have hinv : imagNegHalf d N (imagNegHalf d N x) = x := (imagNegHalf d N).left_inv x
    simpa [hinv] using h1
  · intro hh x hx
    rw [signedDot_eq_unsignedDot_imagNegHalf]
    exact hh (imagNegHalf d N x) (hK_stable x hx)

/-- **Stability of Lemma 5.1's `ker(q ∘ B)` Under `imagNegHalf` (`ker_qB_imagNeg_stable`):**
Because `adaptedColWireHom b` acts identically on the first (real) and second (imaginary) halves
and `deltaEmbed hℓN Δ` is a product of `Δ` with itself (closed under negation in the second factor),
the concrete finite kernel `K = ker(q ∘ B)` of `adaptedColKerAnn` is stable under `imagNegHalf`. -/
theorem ker_qB_imagNeg_stable {d n : ℕ} {NSeq : ℕ → ℕ}
    (ℓSeq : ℕ → ℕ) (hℓN : ∀ m, ℓSeq m ∣ NSeq m)
    (bSeq : ℕ → Fin d → (Fin n → ℤ))
    (ΔSeq : ∀ m, Submodule (ZMod (ℓSeq m)) (Fin n → ZMod (ℓSeq m))) (m : ℕ) :
    let K_qB : AddSubgroup (Fin (2 * d) → ZMod (NSeq m)) :=
      (MixedSubquotSeq.fullSeq (2 * d) NSeq).kerSub (fun k =>
        ((MixedSubquotSeq.fullSeq (2 * n) NSeq).quotMk
          (fun r => (deltaEmbed (hℓN r) (ΔSeq r)).map (wireAmbientToFin n (NSeq r)).toAddMonoidHom)
          (fun _ => bot_le) (fun _ => le_top) k).comp
          (adaptedColSeqHom (NSeq := NSeq) bSeq k)) m
    ∀ x ∈ K_qB, imagNegHalf d (NSeq m) x ∈ K_qB := by
  intro K_qB x hx
  have hcol_imag : adaptedColWireHom (bSeq m) (imagNegHalf d (NSeq m) x) =
      ((adaptedColWireHom (bSeq m) x).1, -(adaptedColWireHom (bSeq m) x).2) := by
    ext i
    · change (Finset.univ.sum fun k : Fin d =>
        (if k.1 < d then x ⟨k.1, by omega⟩ else -x ⟨k.1, by omega⟩) * (bSeq m k i : ZMod (NSeq m))) = _
      refine Finset.sum_congr rfl fun k _ => by simp [k.2]
    · change (Finset.univ.sum fun k : Fin d =>
        (if d + k.1 < d then x ⟨d + k.1, by omega⟩ else -x ⟨d + k.1, by omega⟩) *
          (bSeq m k i : ZMod (NSeq m))) =
        -(Finset.univ.sum fun k : Fin d => x ⟨d + k.1, by omega⟩ * (bSeq m k i : ZMod (NSeq m)))
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun k _ => by
        have hnot : ¬ (d + k.1 < d) := by omega
        simp [hnot, neg_mul]
  have harg : ∀ y : Fin (2 * d) → ZMod (NSeq m),
      adaptedColSeqHom (NSeq := NSeq) bSeq m (MixedSubquotSeq.fullSeqEquiv (2 * d) NSeq m y) =
      MixedSubquotSeq.fullSeqEquiv (2 * n) NSeq m
        (wireAmbientToFin n (NSeq m) (adaptedColWireHom (bSeq m) y)) := fun y => by
    dsimp only [adaptedColSeqHom]
    simp only [AddMonoidHom.comp_apply, AddEquiv.coe_toAddMonoidHom, AddEquiv.symm_apply_apply]
  have hmem_iff : ∀ v : Fin (2 * d) → ZMod (NSeq m),
      v ∈ K_qB ↔ adaptedColWireHom (bSeq m) v ∈ deltaEmbed (hℓN m) (ΔSeq m) := by
    intro v
    constructor
    · rintro ⟨⟨y, _⟩, hy0, hvy⟩
      have hyeq : y = v := hvy
      subst hyeq
      have hy0' : ((MixedSubquotSeq.fullSeq (2 * n) NSeq).quotMk
          (fun r => (deltaEmbed (hℓN r) (ΔSeq r)).map (wireAmbientToFin n (NSeq r)).toAddMonoidHom)
          (fun _ => bot_le) (fun _ => le_top) m)
          (adaptedColSeqHom (NSeq := NSeq) bSeq m
            (MixedSubquotSeq.fullSeqEquiv (2 * d) NSeq m y)) = 0 := hy0
      rw [harg y] at hy0'
      have hq : QuotientAddGroup.mk'
          (((deltaEmbed (hℓN m) (ΔSeq m)).map
            (wireAmbientToFin n (NSeq m)).toAddMonoidHom).addSubgroupOf ⊤)
          ⟨wireAmbientToFin n (NSeq m) (adaptedColWireHom (bSeq m) y), trivial⟩ = 0 := hy0'
      rcases (QuotientAddGroup.eq_zero_iff _).mp hq with ⟨u, hu, hu_eq⟩
      have : u = adaptedColWireHom (bSeq m) y := (wireAmbientToFin n (NSeq m)).injective hu_eq
      exact this ▸ hu
    · intro hv
      refine ⟨⟨v, trivial⟩, ?_, rfl⟩
      change ((MixedSubquotSeq.fullSeq (2 * n) NSeq).quotMk
          (fun r => (deltaEmbed (hℓN r) (ΔSeq r)).map (wireAmbientToFin n (NSeq r)).toAddMonoidHom)
          (fun _ => bot_le) (fun _ => le_top) m)
          (adaptedColSeqHom (NSeq := NSeq) bSeq m
            (MixedSubquotSeq.fullSeqEquiv (2 * d) NSeq m v)) = 0
      rw [harg v]
      exact (QuotientAddGroup.eq_zero_iff _).mpr ⟨adaptedColWireHom (bSeq m) v, hv, rfl⟩
  rw [hmem_iff] at hx ⊢
  rw [hcol_imag]
  rcases hx with ⟨w₁, hw₁, w₂, hw₂, hEq⟩
  refine ⟨w₁, hw₁, -w₂, (ΔSeq m).neg_mem hw₂, ?_⟩
  ext i
  · exact congrFun (congrArg Prod.fst hEq) i
  · change -((adaptedColWireHom (bSeq m) x).2 i) = scaleEmbed (ℓSeq m) (NSeq m) (hℓN m) ((-w₂) i)
    rw [congrFun (congrArg Prod.snd hEq) i, Pi.neg_apply, map_neg]

/-- **Signed–Unsigned Equality on Lemma 5.1's `ker(q ∘ B)` (`signedPontryaginAnnihilator_ker_qB_eq`):**
For Lemma 5.1's concrete adapted column quotient kernel `K_qB = ker(q ∘ B)`, the signed Pontryagin
annihilator equals the unsigned `pontryaginAnnihilator K_qB` (`adaptedColKerAnn`). -/
theorem signedPontryaginAnnihilator_ker_qB_eq {d n : ℕ} {NSeq : ℕ → ℕ}
    (ℓSeq : ℕ → ℕ) (hℓN : ∀ m, ℓSeq m ∣ NSeq m)
    (bSeq : ℕ → Fin d → (Fin n → ℤ))
    (ΔSeq : ∀ m, Submodule (ZMod (ℓSeq m)) (Fin n → ZMod (ℓSeq m))) (m : ℕ) :
    signedPontryaginAnnihilator
      ((MixedSubquotSeq.fullSeq (2 * d) NSeq).kerSub (fun k =>
        ((MixedSubquotSeq.fullSeq (2 * n) NSeq).quotMk
          (fun r => (deltaEmbed (hℓN r) (ΔSeq r)).map (wireAmbientToFin n (NSeq r)).toAddMonoidHom)
          (fun _ => bot_le) (fun _ => le_top) k).comp
          (adaptedColSeqHom (NSeq := NSeq) bSeq k)) m) =
    adaptedColKerAnn ℓSeq hℓN bSeq ΔSeq m :=
  signedPontryaginAnnihilator_eq_of_imagNeg_stable _ (ker_qB_imagNeg_stable ℓSeq hℓN bSeq ΔSeq m)

/-- **Diagonal Subgroup Witness Separating Signed and Unsigned Annihilators (`d = 1`, `N = 3`):**
On `Fin (2 * 1) → ZMod 3`, the diagonal subgroup `K = { x | x 0 = x 1 }` is NOT `imagNegHalf`-stable
and strictly separates the two annihilators: `h = (1, 1)` belongs to `signedPontryaginAnnihilator K`
(`1 * x 0 - 1 * x 1 = 0`) yet fails `pontryaginAnnihilator K` (`1 * 1 + 1 * 1 = 2 ≠ 0` in `ZMod 3`),
proving `signedPontryaginAnnihilator K ≠ pontryaginAnnihilator K`. -/
theorem signed_ne_unsigned_pontryaginAnnihilator_diag_witness :
    let K : AddSubgroup (Fin (2 * 1) → ZMod 3) :=
      { carrier := { x | x 0 = x 1 }
        zero_mem' := rfl
        add_mem' := fun {a b} ha hb => by
          change a 0 + b 0 = a 1 + b 1
          have ha' : a 0 = a 1 := ha
          have hb' : b 0 = b 1 := hb
          rw [ha', hb']
        neg_mem' := fun {a} ha => by
          change -a 0 = -a 1
          have ha' : a 0 = a 1 := ha
          rw [ha'] }
    signedPontryaginAnnihilator K ≠ pontryaginAnnihilator K := by
  intro K hEq
  let h : Fin (2 * 1) → ZMod 3 := fun _ => 1
  have hh_signed : h ∈ signedPontryaginAnnihilator K := by
    intro x hx
    have hx' : x 0 = x 1 := hx
    change (Finset.univ.sum fun k : Fin 1 => h ⟨k.1, by omega⟩ * x ⟨k.1, by omega⟩) -
      (Finset.univ.sum fun k : Fin 1 => h ⟨1 + k.1, by omega⟩ * x ⟨1 + k.1, by omega⟩) = 0
    simp [h]
    exact sub_eq_zero.mpr hx'
  have hh_unsigned : h ∈ pontryaginAnnihilator K := hEq ▸ hh_signed
  let x : Fin (2 * 1) → ZMod 3 := fun _ => 1
  have hx_mem : x ∈ K := rfl
  have hsum0 : (Finset.univ.sum fun r : Fin (2 * 1) => h r * x r) = 0 := hh_unsigned x hx_mem
  have hsum2 : (Finset.univ.sum fun r : Fin (2 * 1) => h r * x r) = (2 : ZMod 3) := by
    decide
  rw [hsum2] at hsum0
  exact absurd hsum0 (by decide)

end SignedVsUnsignedPontryaginPart6

end

end IntegralMTBrauer
