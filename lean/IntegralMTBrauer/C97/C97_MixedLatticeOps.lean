-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import IntegralMTBrauer.Defs.C97Interfaces
public import IntegralMTBrauer.C97.C97_NestedDefectInterval
public import IntegralMTBrauer.C97.C97_FiniteWireRealization

import Mathlib.Tactic

namespace IntegralMTBrauer

@[expose] public section

/-! ### Four-Edge Packet Chain, Sum-Map Mixed Joins & One-Chain Mixed Meet/Join Preservation

1. **Part 1 — Four-Edge Packet Chain (Drops Four Redundant Flag Inputs & Pins Both Binary Sizes):**
   - `four_edge_packet_chain_finite_loss_le`: for any five full states `flagMin, y, x, z, flagMax`,
     bounds `|binSize (d_bin x) - binSize (π_bin (ρ_mix x))| ≤ B` and both interior mixed-increment
     losses `-c_i ≤ Δ_full - Δ_mix ≤ B`, where `B` is the direct-binary endpoint deficit plus the
     four successive reverse defects.
   - `four_edge_packet_chain_sizes_and_order`: from ONLY the four successive zero reverse defects
     `flagMin → y → x → z → flagMax` plus the four concrete `(D4)` links and direct binary
     endpoint resolution, proves exact nested-vs-direct binary size equality
     `binSize (d_bin x) = binSize (π_bin (ρ_mix x))` (ZERO self-defect premise!), exact zero-loss
     binary & mixed increments on BOTH `(y, x)` and `(x, z)`, and mixed wire order
     `W.le (ρ_mix y) (ρ_mix x)` and `W.le (ρ_mix x) (ρ_mix z)`.
   - `col_arrow_of_four_edge_packet_chain` & `row_arrows_of_four_edge_packet_chain`: direct
     column and row arrow transfers requiring ONLY the four successive packet edges (dropping
     `hfullState₁_min`, `hfullState₂_min`, `hfullState₁_max`, `hfullState₂_max`).
2. **Part 2 — Sum-Map Mixed Joins, Subgroup Restriction Contraction & One-Chain Meet/Join
   Preservation (`v1` 1485--1494):**
   - `wireJoin` & `wire_join_of_sum_map`: constructs pairwise least upper bounds
     `wireJoin W B C := W.pushforward q (W.prodState ![B, C])` on any wire object `A` from a
     surjective sum map `q = W.prodHom (fun _ : Fin 2 => W.idHom A)` and two inclusion arrows.
   - `real_subgroup_restrict_monotone_and_size_contract`: for any `FiniteWireSeqRealization`,
     any `MixedSubquotSeq G`, and any intermediate subgroup sequence `G.botSub ≤ H ≤ G.topSub`,
     proves that actual subgroup restriction `W.restrict (real.realHom (G.subIncl H ...))` is
     monotone in `W.le` and contracts size increments on ALL comparable mixed states.
   - `mixed_join_and_meet_preservation_of_one_chain`: from pairwise mixed joins `J`, a monotone
     size-increment-contracting binary projection `π`, direct binary order identification at
     `x, y` ONLY, and direct dyadic meet/join + `[m, j]` resolution, proves in a single squeeze
     chain BOTH `J (ρ x) (ρ y) = ρ j` AND `∀ L, W.le L (ρ x) → W.le L (ρ y) → W.le L (ρ m)`
     (ZERO mixed-meet existence assumption, ZERO self-zero assumption at `m, j`). -/

/-! #### Part 1: Four-Edge Packet Chain (`flagMin → y → x → z → flagMax`) -/

section FourEdgePacketChainPart1

/-- **Finite Four-Edge Packet Chain Loss Bounds:**
For any five full states `flagMin, y, x, z, flagMax` (no zero-defect premise), lets
`B := ((fullSize flagMax - fullSize flagMin) - (binSize (d_bin flagMax) - binSize (d_bin flagMin))) + fullDef y flagMin + fullDef x y + fullDef z x + fullDef flagMax z`
and proves:
1. `|binSize (d_bin x) - binSize (π_bin (ρ_mix x))| ≤ B`,
2. `-(fullDef x y) ≤ (fullSize x - fullSize y) - (W.size (ρ_mix x) - W.size (ρ_mix y)) ≤ B`,
3. `-(fullDef z x) ≤ (fullSize z - fullSize x) - (W.size (ρ_mix z) - W.size (ρ_mix x)) ≤ B`. -/
theorem four_edge_packet_chain_finite_loss_le
    {W : WireOrderSystem} {A : W.Obj}
    {FullState BinState : Type*}
    (fullSize : FullState → ℝ)
    (ρ_mix : FullState → W.State A)
    (π_bin : W.State A → BinState)
    (d_bin : FullState → BinState)
    (binSize : BinState → ℝ)
    (fullDef : FullState → FullState → ℝ)
    (mixDef : W.State A → W.State A → ℝ)
    (binDef : BinState → BinState → ℝ)
    (F : FullState → W.State A → ℝ)
    (G : W.State A → BinState → ℝ)
    (hmixDef_nonneg : ∀ X Y, 0 ≤ mixDef X Y)
    (hbinDef_nonneg : ∀ u v, 0 ≤ binDef u v)
    (hfull_len_diff : ∀ X Y, fullSize Y - fullSize X = fullDef X Y - fullDef Y X)
    (hmix_len_diff : ∀ X Y, W.size Y - W.size X = mixDef X Y - mixDef Y X)
    (hbin_len_diff : ∀ u v, binSize v - binSize u = binDef u v - binDef v u)
    (hmix_D4 : ∀ X Y, mixDef (ρ_mix X) (ρ_mix Y) ≤ fullDef X Y)
    (hbin_D4 : ∀ X Y, binDef (π_bin X) (π_bin Y) ≤ mixDef X Y)
    (hF_D4 : ∀ u v, F u (ρ_mix v) ≤ fullDef u v)
    (hG_D4 : ∀ u v, G (ρ_mix u) (d_bin v) ≤ fullDef u v)
    (hbin_G_D4 : ∀ u v, binDef (π_bin u) v ≤ G u v)
    (hbin_F_D4 : ∀ u v, binDef (d_bin u) (π_bin v) ≤ F u v)
    (flagMin y x z flagMax : FullState) :
    let B : ℝ :=
      ((fullSize flagMax - fullSize flagMin) - (binSize (d_bin flagMax) - binSize (d_bin flagMin))) +
        fullDef y flagMin + fullDef x y + fullDef z x + fullDef flagMax z
    |binSize (d_bin x) - binSize (π_bin (ρ_mix x))| ≤ B ∧
    (-(fullDef x y) ≤ (fullSize x - fullSize y) - (W.size (ρ_mix x) - W.size (ρ_mix y)) ∧
      (fullSize x - fullSize y) - (W.size (ρ_mix x) - W.size (ρ_mix y)) ≤ B) ∧
    (-(fullDef z x) ≤ (fullSize z - fullSize x) - (W.size (ρ_mix z) - W.size (ρ_mix x)) ∧
      (fullSize z - fullSize x) - (W.size (ρ_mix z) - W.size (ρ_mix x)) ≤ B) := by
  intro B
  let D : FullState → ℝ := fun t => binSize (d_bin t) - fullSize t
  let N : FullState → ℝ := fun t => binSize (π_bin (ρ_mix t)) - fullSize t
  have hDN : ∀ u v : FullState, N v ≤ D u + fullDef v u := fun u v => by
    have hb := hbin_len_diff (d_bin u) (π_bin (ρ_mix v))
    have hbn := hbinDef_nonneg (π_bin (ρ_mix v)) (d_bin u)
    have hc : binDef (d_bin u) (π_bin (ρ_mix v)) ≤ fullDef u v :=
      le_trans (hbin_F_D4 u (ρ_mix v)) (hF_D4 u v)
    have hf := hfull_len_diff u v
    dsimp only [D, N]; linarith
  have hND : ∀ u v : FullState, D v ≤ N u + fullDef v u := fun u v => by
    have hb := hbin_len_diff (π_bin (ρ_mix u)) (d_bin v)
    have hbn := hbinDef_nonneg (d_bin v) (π_bin (ρ_mix u))
    have hc : binDef (π_bin (ρ_mix u)) (d_bin v) ≤ fullDef u v :=
      le_trans (hbin_G_D4 (ρ_mix u) (d_bin v)) (hG_D4 u v)
    have hf := hfull_len_diff u v
    dsimp only [D, N]; linarith
  have hNN : ∀ u v : FullState, N v ≤ N u + fullDef v u := fun u v => by
    have hb := hbin_len_diff (π_bin (ρ_mix u)) (π_bin (ρ_mix v))
    have hbn := hbinDef_nonneg (π_bin (ρ_mix v)) (π_bin (ρ_mix u))
    have hc : binDef (π_bin (ρ_mix u)) (π_bin (ρ_mix v)) ≤ fullDef u v :=
      le_trans (hbin_D4 (ρ_mix u) (ρ_mix v)) (hmix_D4 u v)
    have hf := hfull_len_diff u v
    dsimp only [D, N]; linarith
  have hmix_bounds : ∀ u v : FullState,
      -(fullDef v u) ≤ (fullSize v - fullSize u) - (W.size (ρ_mix v) - W.size (ρ_mix u)) ∧
      (fullSize v - fullSize u) - (W.size (ρ_mix v) - W.size (ρ_mix u)) ≤
        N u - N v + fullDef v u := fun u v => by
    have hf := hfull_len_diff u v
    have hm := hmix_len_diff (ρ_mix u) (ρ_mix v)
    have hb := hbin_len_diff (π_bin (ρ_mix u)) (π_bin (ρ_mix v))
    have hmn := hmixDef_nonneg (ρ_mix v) (ρ_mix u)
    have hbn := hbinDef_nonneg (π_bin (ρ_mix v)) (π_bin (ρ_mix u))
    have hmuv := hmix_D4 u v
    have hmvu := hmix_D4 v u
    have hbuv := hbin_D4 (ρ_mix u) (ρ_mix v)
    dsimp only [N]
    constructor <;> linarith
  have h1 := hDN flagMin y
  have h2a := hNN y x
  have h2b := hND y x
  have h3a := hNN x z
  have h3b := hDN x z
  have h4 := hND z flagMax
  have hB_eq : B = D flagMin - D flagMax + fullDef y flagMin + fullDef x y +
      fullDef z x + fullDef flagMax z := by
    dsimp only [B, D]; ring
  have habs : |binSize (d_bin x) - binSize (π_bin (ρ_mix x))| ≤ B := by
    have hdx_nx : binSize (d_bin x) - binSize (π_bin (ρ_mix x)) = D x - N x := by
      dsimp only [D, N]; ring
    rw [hdx_nx, abs_le]
    constructor <;> linarith
  have hmyx := hmix_bounds y x
  have hmxz := hmix_bounds x z
  exact ⟨habs, ⟨hmyx.1, by linarith [hmyx.2]⟩, ⟨hmxz.1, by linarith [hmxz.2]⟩⟩

/-- **Four-Edge Packet Chain Sizes & Order (`flagMin → y → x → z → flagMax`):**
From ONLY the four successive zero reverse defects `hpy`, `hyx`, `hxz`, `hzq`, the four concrete
`(D4)` links, and direct binary endpoint resolution `hdir_bin_endpoint_res`, proves:
1. Exact nested-vs-direct binary size equality `binSize (d_bin x) = binSize (π_bin (ρ_mix x))`
   with ZERO self-defect premise!
2. Exact zero-loss binary & mixed increments on `(y, x)` and mixed order `W.le (ρ_mix y) (ρ_mix x)`.
3. Exact zero-loss binary & mixed increments on `(x, z)` and mixed order `W.le (ρ_mix x) (ρ_mix z)`. -/
theorem four_edge_packet_chain_sizes_and_order
    {W : WireOrderSystem} {A : W.Obj}
    {FullState BinState : Type*}
    (fullSize : FullState → ℝ)
    (ρ_mix : FullState → W.State A)
    (π_bin : W.State A → BinState)
    (d_bin : FullState → BinState)
    (binSize : BinState → ℝ)
    (fullDef : FullState → FullState → ℝ)
    (mixDef : W.State A → W.State A → ℝ)
    (binDef : BinState → BinState → ℝ)
    (F : FullState → W.State A → ℝ)
    (G : W.State A → BinState → ℝ)
    (hfullDef_nonneg : ∀ X Y, 0 ≤ fullDef X Y)
    (hmixDef_nonneg : ∀ X Y, 0 ≤ mixDef X Y)
    (hbinDef_nonneg : ∀ u v, 0 ≤ binDef u v)
    (hfull_len_diff : ∀ X Y, fullSize Y - fullSize X = fullDef X Y - fullDef Y X)
    (hmix_len_diff : ∀ X Y, W.size Y - W.size X = mixDef X Y - mixDef Y X)
    (hbin_len_diff : ∀ u v, binSize v - binSize u = binDef u v - binDef v u)
    (hmix_D4 : ∀ X Y, mixDef (ρ_mix X) (ρ_mix Y) ≤ fullDef X Y)
    (hbin_D4 : ∀ X Y, binDef (π_bin X) (π_bin Y) ≤ mixDef X Y)
    (hF_D4 : ∀ u v, F u (ρ_mix v) ≤ fullDef u v)
    (hG_D4 : ∀ u v, G (ρ_mix u) (d_bin v) ≤ fullDef u v)
    (hbin_G_D4 : ∀ u v, binDef (π_bin u) v ≤ G u v)
    (hbin_F_D4 : ∀ u v, binDef (d_bin u) (π_bin v) ≤ F u v)
    (hW_le_of_mixDef_zero : ∀ X Y, mixDef Y X = 0 → W.le X Y)
    (flagMin flagMax : FullState)
    (hdir_bin_endpoint_res :
      fullSize flagMax - fullSize flagMin ≤ binSize (d_bin flagMax) - binSize (d_bin flagMin))
    (y x z : FullState)
    (hpy : fullDef y flagMin = 0)
    (hyx : fullDef x y = 0)
    (hxz : fullDef z x = 0)
    (hzq : fullDef flagMax z = 0) :
    binSize (d_bin x) = binSize (π_bin (ρ_mix x)) ∧
    (binSize (π_bin (ρ_mix x)) - binSize (π_bin (ρ_mix y)) = fullSize x - fullSize y ∧
      W.size (ρ_mix x) - W.size (ρ_mix y) = fullSize x - fullSize y ∧
      W.le (ρ_mix y) (ρ_mix x)) ∧
    (binSize (π_bin (ρ_mix z)) - binSize (π_bin (ρ_mix x)) = fullSize z - fullSize x ∧
      W.size (ρ_mix z) - W.size (ρ_mix x) = fullSize z - fullSize x ∧
      W.le (ρ_mix x) (ρ_mix z)) := by
  have hstep := (four_D4_interval_retention_and_order fullSize ρ_mix π_bin d_bin binSize
    fullDef mixDef binDef F G hfullDef_nonneg hmixDef_nonneg hbinDef_nonneg
    hfull_len_diff hmix_len_diff hbin_len_diff hmix_D4 hbin_D4 hF_D4 hG_D4 hbin_G_D4 hbin_F_D4
    hW_le_of_mixDef_zero flagMin flagMax hdir_bin_endpoint_res).1
  have hfin := four_edge_packet_chain_finite_loss_le fullSize ρ_mix π_bin d_bin binSize
    fullDef mixDef binDef F G hmixDef_nonneg hbinDef_nonneg
    hfull_len_diff hmix_len_diff hbin_len_diff hmix_D4 hbin_D4 hF_D4 hG_D4 hbin_G_D4 hbin_F_D4
    flagMin y x z flagMax
  dsimp only at hfin
  have hB_le_zero :
      ((fullSize flagMax - fullSize flagMin) - (binSize (d_bin flagMax) - binSize (d_bin flagMin))) +
        fullDef y flagMin + fullDef x y + fullDef z x + fullDef flagMax z ≤ 0 := by
    linarith
  have hbin_eq_x : binSize (d_bin x) = binSize (π_bin (ρ_mix x)) := by
    have habs0 : |binSize (d_bin x) - binSize (π_bin (ρ_mix x))| ≤ 0 :=
      le_trans hfin.1 hB_le_zero
    have hzero : binSize (d_bin x) - binSize (π_bin (ρ_mix x)) = 0 :=
      abs_eq_zero.mp (le_antisymm habs0 (abs_nonneg _))
    linarith
  have hsyx := hstep y x hyx
  have hsxz := hstep x z hxz
  have hmix_yx : W.size (ρ_mix x) - W.size (ρ_mix y) = fullSize x - fullSize y := by
    linarith [hfin.2.1.2, hB_le_zero, hsyx.2.1]
  have hmix_xz : W.size (ρ_mix z) - W.size (ρ_mix x) = fullSize z - fullSize x := by
    linarith [hfin.2.2.2, hB_le_zero, hsxz.2.1]
  have hcross_py : binSize (π_bin (ρ_mix y)) - binSize (d_bin flagMin) ≤
      fullSize y - fullSize flagMin := by
    have hb := hbin_len_diff (d_bin flagMin) (π_bin (ρ_mix y))
    have hbn := hbinDef_nonneg (π_bin (ρ_mix y)) (d_bin flagMin)
    have hc : binDef (d_bin flagMin) (π_bin (ρ_mix y)) ≤ fullDef flagMin y :=
      le_trans (hbin_F_D4 flagMin (ρ_mix y)) (hF_D4 flagMin y)
    have hf := hfull_len_diff flagMin y
    linarith
  have hcross_zq : binSize (d_bin flagMax) - binSize (π_bin (ρ_mix z)) ≤
      fullSize flagMax - fullSize z := by
    have hb := hbin_len_diff (π_bin (ρ_mix z)) (d_bin flagMax)
    have hbn := hbinDef_nonneg (d_bin flagMax) (π_bin (ρ_mix z))
    have hc : binDef (π_bin (ρ_mix z)) (d_bin flagMax) ≤ fullDef z flagMax :=
      le_trans (hbin_G_D4 (ρ_mix z) (d_bin flagMax)) (hG_D4 z flagMax)
    have hf := hfull_len_diff z flagMax
    linarith
  have hbin_yx : binSize (π_bin (ρ_mix x)) - binSize (π_bin (ρ_mix y)) = fullSize x - fullSize y := by
    linarith [hsyx.2.2.2.1, hsxz.2.2.2.1, hsyx.2.1, hsxz.2.1]
  have hbin_xz : binSize (π_bin (ρ_mix z)) - binSize (π_bin (ρ_mix x)) = fullSize z - fullSize x := by
    linarith [hsyx.2.2.2.1, hsxz.2.2.2.1, hsyx.2.1, hsxz.2.1]
  exact ⟨hbin_eq_x, ⟨hbin_yx, hmix_yx, hsyx.2.2.2.2⟩, ⟨hbin_xz, hmix_xz, hsxz.2.2.2.2⟩⟩

/-- **Column Arrow Transfer via Four-Edge Packet Chain:**
Drops `hfullState₁_min`, `hfullState₂_min`, `hfullState₁_max`, and `hfullState₂_max` completely,
consuming ONLY the four successive packet edges `flagMin → Y₀_full → Sᵢ → Y_h_full → flagMax`. -/
theorem col_arrow_of_four_edge_packet_chain
    {W : WireOrderSystem} {A ColSrc : W.Obj}
    {FullState BinState : Type*}
    (fullSize : FullState → ℝ)
    (ρ_mix : FullState → W.State A)
    (π_bin : W.State A → BinState)
    (d_bin : FullState → BinState)
    (binSize : BinState → ℝ)
    (fullDef : FullState → FullState → ℝ)
    (mixDef : W.State A → W.State A → ℝ)
    (binDef : BinState → BinState → ℝ)
    (F : FullState → W.State A → ℝ)
    (G : W.State A → BinState → ℝ)
    (hfullDef_nonneg : ∀ X Y, 0 ≤ fullDef X Y)
    (hmixDef_nonneg : ∀ X Y, 0 ≤ mixDef X Y)
    (hbinDef_nonneg : ∀ u v, 0 ≤ binDef u v)
    (hfull_len_diff : ∀ X Y, fullSize Y - fullSize X = fullDef X Y - fullDef Y X)
    (hmix_len_diff : ∀ X Y, W.size Y - W.size X = mixDef X Y - mixDef Y X)
    (hbin_len_diff : ∀ u v, binSize v - binSize u = binDef u v - binDef v u)
    (hmix_D4 : ∀ X Y, mixDef (ρ_mix X) (ρ_mix Y) ≤ fullDef X Y)
    (hbin_D4 : ∀ X Y, binDef (π_bin X) (π_bin Y) ≤ mixDef X Y)
    (hF_D4 : ∀ u v, F u (ρ_mix v) ≤ fullDef u v)
    (hG_D4 : ∀ u v, G (ρ_mix u) (d_bin v) ≤ fullDef u v)
    (hbin_G_D4 : ∀ u v, binDef (π_bin u) v ≤ G u v)
    (hbin_F_D4 : ∀ u v, binDef (d_bin u) (π_bin v) ≤ F u v)
    (hW_le_of_mixDef_zero : ∀ X Y, mixDef Y X = 0 → W.le X Y)
    (flagMin flagMax : FullState)
    (hdir_bin_endpoint_res :
      fullSize flagMax - fullSize flagMin ≤ binSize (d_bin flagMax) - binSize (d_bin flagMin))
    (colHom : W.Hom ColSrc A) (X : W.State ColSrc)
    (Y₀_full S₁ S₂ Y_h_full : FullState)
    (hmin_Y₀ : fullDef Y₀_full flagMin = 0)
    (hY₀_S₁ : fullDef S₁ Y₀_full = 0)
    (hY₀_S₂ : fullDef S₂ Y₀_full = 0)
    (hS₁_Yh : fullDef Y_h_full S₁ = 0)
    (hS₂_Yh : fullDef Y_h_full S₂ = 0)
    (hYh_max : fullDef flagMax Y_h_full = 0)
    (harrow_Y₀ : W.Arrow colHom X (ρ_mix Y₀_full))
    (hcolHom_id : W.compHom (W.idHom A) colHom = colHom) :
    W.Arrow colHom X (ρ_mix S₁) ∧ W.Arrow colHom X (ρ_mix S₂) := by
  have hc1 := four_edge_packet_chain_sizes_and_order fullSize ρ_mix π_bin d_bin binSize
    fullDef mixDef binDef F G hfullDef_nonneg hmixDef_nonneg hbinDef_nonneg
    hfull_len_diff hmix_len_diff hbin_len_diff hmix_D4 hbin_D4 hF_D4 hG_D4 hbin_G_D4 hbin_F_D4
    hW_le_of_mixDef_zero flagMin flagMax hdir_bin_endpoint_res
    Y₀_full S₁ Y_h_full hmin_Y₀ hY₀_S₁ hS₁_Yh hYh_max
  have hc2 := four_edge_packet_chain_sizes_and_order fullSize ρ_mix π_bin d_bin binSize
    fullDef mixDef binDef F G hfullDef_nonneg hmixDef_nonneg hbinDef_nonneg
    hfull_len_diff hmix_len_diff hbin_len_diff hmix_D4 hbin_D4 hF_D4 hG_D4 hbin_G_D4 hbin_F_D4
    hW_le_of_mixDef_zero flagMin flagMax hdir_bin_endpoint_res
    Y₀_full S₂ Y_h_full hmin_Y₀ hY₀_S₂ hS₂_Yh hYh_max
  refine ⟨?_, ?_⟩
  · have h := W.arrow_comp harrow_Y₀ (W.arrow_of_le hc1.2.1.2.2)
    rwa [hcolHom_id] at h
  · have h := W.arrow_comp harrow_Y₀ (W.arrow_of_le hc2.2.1.2.2)
    rwa [hcolHom_id] at h

/-- **Row Arrow Transfers via Graph Factorization + Four-Edge Packet Chain:**
Consumes ONLY the four successive packet edges `flagMin → Y₀_full → Sᵢ → Y_h_full → flagMax`. -/
theorem row_arrows_of_four_edge_packet_chain
    {W : WireOrderSystem} {A RowTgt RowSumObj : W.Obj}
    {FullState BinState : Type*}
    (fullSize : FullState → ℝ)
    (ρ_mix : FullState → W.State A)
    (π_bin : W.State A → BinState)
    (d_bin : FullState → BinState)
    (binSize : BinState → ℝ)
    (fullDef : FullState → FullState → ℝ)
    (mixDef : W.State A → W.State A → ℝ)
    (binDef : BinState → BinState → ℝ)
    (F : FullState → W.State A → ℝ)
    (G : W.State A → BinState → ℝ)
    (hfullDef_nonneg : ∀ X Y, 0 ≤ fullDef X Y)
    (hmixDef_nonneg : ∀ X Y, 0 ≤ mixDef X Y)
    (hbinDef_nonneg : ∀ u v, 0 ≤ binDef u v)
    (hfull_len_diff : ∀ X Y, fullSize Y - fullSize X = fullDef X Y - fullDef Y X)
    (hmix_len_diff : ∀ X Y, W.size Y - W.size X = mixDef X Y - mixDef Y X)
    (hbin_len_diff : ∀ u v, binSize v - binSize u = binDef u v - binDef v u)
    (hmix_D4 : ∀ X Y, mixDef (ρ_mix X) (ρ_mix Y) ≤ fullDef X Y)
    (hbin_D4 : ∀ X Y, binDef (π_bin X) (π_bin Y) ≤ mixDef X Y)
    (hF_D4 : ∀ u v, F u (ρ_mix v) ≤ fullDef u v)
    (hG_D4 : ∀ u v, G (ρ_mix u) (d_bin v) ≤ fullDef u v)
    (hbin_G_D4 : ∀ u v, binDef (π_bin u) v ≤ G u v)
    (hbin_F_D4 : ∀ u v, binDef (d_bin u) (π_bin v) ≤ F u v)
    (hW_le_of_mixDef_zero : ∀ X Y, mixDef Y X = 0 → W.le X Y)
    (flagMin flagMax : FullState)
    (hdir_bin_endpoint_res :
      fullSize flagMax - fullSize flagMin ≤ binSize (d_bin flagMax) - binSize (d_bin flagMin))
    (rowHom : W.Hom A RowTgt) (rowState : W.State RowTgt)
    (rowInl : W.Hom A RowSumObj) (rowShearHom : W.Hom RowSumObj RowSumObj)
    (rowProj : W.Hom RowSumObj RowTgt) (rowSumState : W.State RowSumObj)
    (hgraph : W.compHom rowProj (W.compHom rowShearHom rowInl) = rowHom)
    (Y₀_full Y_h_full S₁ S₂ : FullState)
    (hmin_Y₀ : fullDef Y₀_full flagMin = 0)
    (hY₀_S₁ : fullDef S₁ Y₀_full = 0)
    (hY₀_S₂ : fullDef S₂ Y₀_full = 0)
    (hS₁_Yh : fullDef Y_h_full S₁ = 0)
    (hS₂_Yh : fullDef Y_h_full S₂ = 0)
    (hYh_max : fullDef flagMax Y_h_full = 0)
    (hinl : W.Arrow rowInl (ρ_mix Y_h_full) rowSumState)
    (hshear : W.Arrow rowShearHom rowSumState rowSumState)
    (hproj : W.Arrow rowProj rowSumState rowState)
    (hrowHom_id : W.compHom rowHom (W.idHom A) = rowHom) :
    W.Arrow rowHom (ρ_mix S₁) rowState ∧ W.Arrow rowHom (ρ_mix S₂) rowState := by
  have harrow_Yh : W.Arrow rowHom (ρ_mix Y_h_full) rowState := by
    have h1 := W.arrow_comp hinl hshear
    have h2 := W.arrow_comp h1 hproj
    rwa [hgraph] at h2
  have hc1 := four_edge_packet_chain_sizes_and_order fullSize ρ_mix π_bin d_bin binSize
    fullDef mixDef binDef F G hfullDef_nonneg hmixDef_nonneg hbinDef_nonneg
    hfull_len_diff hmix_len_diff hbin_len_diff hmix_D4 hbin_D4 hF_D4 hG_D4 hbin_G_D4 hbin_F_D4
    hW_le_of_mixDef_zero flagMin flagMax hdir_bin_endpoint_res
    Y₀_full S₁ Y_h_full hmin_Y₀ hY₀_S₁ hS₁_Yh hYh_max
  have hc2 := four_edge_packet_chain_sizes_and_order fullSize ρ_mix π_bin d_bin binSize
    fullDef mixDef binDef F G hfullDef_nonneg hmixDef_nonneg hbinDef_nonneg
    hfull_len_diff hmix_len_diff hbin_len_diff hmix_D4 hbin_D4 hF_D4 hG_D4 hbin_G_D4 hbin_F_D4
    hW_le_of_mixDef_zero flagMin flagMax hdir_bin_endpoint_res
    Y₀_full S₂ Y_h_full hmin_Y₀ hY₀_S₂ hS₂_Yh hYh_max
  refine ⟨?_, ?_⟩
  · have h := W.arrow_comp (W.arrow_of_le hc1.2.2.2.2) harrow_Yh
    rwa [hrowHom_id] at h
  · have h := W.arrow_comp (W.arrow_of_le hc2.2.2.2.2) harrow_Yh
    rwa [hrowHom_id] at h

end FourEdgePacketChainPart1

/-! #### Part 2: Sum-Map Mixed Joins, Subgroup Restriction Contraction & One-Chain Meet/Join Preservation -/

section SumMapJoinsAndLatticePreservationPart2

/-- Sum-map mixed join `q_!(B × C)` on a wire object `A`, where
`q = W.prodHom (fun _ : Fin 2 => W.idHom A)`. -/
def wireJoin (W : WireOrderSystem) {A : W.Obj} (B C : W.State A) : W.State A :=
  W.pushforward (W.prodHom (fun _ : Fin 2 => W.idHom A)) (W.prodState ![B, C])

/-- **Sum-Map Mixed Join Universal Property:**
Given a surjective sum map `q = W.prodHom (fun _ : Fin 2 => W.idHom A)` out of the two-copy
product `W.prodObj (fun _ : Fin 2 => A)` and two inclusions `i₀, i₁` satisfying `q ∘ i_k = id` and
`W.Arrow i₀ B (B × C)`, `W.Arrow i₁ C (B × C)`, proves that `wireJoin W B C = q_!(B × C)` is the
exact least upper bound of `B` and `C` in `W.le`. -/
theorem wire_join_of_sum_map
    (W : WireOrderSystem) {A : W.Obj}
    (hq_surj : W.IsSurj (W.prodHom (fun _ : Fin 2 => W.idHom A)))
    (i₀ i₁ : W.Hom A (W.prodObj (fun _ : Fin 2 => A)))
    (hqi₀ : W.compHom (W.prodHom (fun _ : Fin 2 => W.idHom A)) i₀ = W.idHom A)
    (hqi₁ : W.compHom (W.prodHom (fun _ : Fin 2 => W.idHom A)) i₁ = W.idHom A)
    (B C : W.State A)
    (hi₀_arrow : W.Arrow i₀ B (W.prodState ![B, C]))
    (hi₁_arrow : W.Arrow i₁ C (W.prodState ![B, C])) :
    (W.le B (wireJoin W B C) ∧ W.le C (wireJoin W B C)) ∧
    ∀ T : W.State A, W.le B T → W.le C T → W.le (wireJoin W B C) T := by
  let q := W.prodHom (fun _ : Fin 2 => W.idHom A)
  have hB_le : W.le B (wireJoin W B C) := by
    have h := W.arrow_comp hi₀_arrow (W.arrow_pushforward_proj q hq_surj (W.prodState ![B, C]))
    rw [hqi₀] at h
    exact W.le_of_arrow_id h
  have hC_le : W.le C (wireJoin W B C) := by
    have h := W.arrow_comp hi₁_arrow (W.arrow_pushforward_proj q hq_surj (W.prodState ![B, C]))
    rw [hqi₁] at h
    exact W.le_of_arrow_id h
  refine ⟨⟨hB_le, hC_le⟩, fun T hBT hCT => ?_⟩
  have hpair : ∀ k : Fin 2, W.Arrow (W.idHom A) ((![B, C] : Fin 2 → W.State A) k) T := fun k => by
    fin_cases k
    · exact W.arrow_of_le hBT
    · exact W.arrow_of_le hCT
  have hprod_arrow : W.Arrow q (W.prodState ![B, C]) T :=
    W.arrow_prod (fun _ : Fin 2 => W.idHom A) ![B, C] T hpair
  exact (W.arrow_iff_pushforward_le q hq_surj (W.prodState ![B, C]) T).mp hprod_arrow

/-- **Monotonicity & Size-Increment Contraction of Actual Realized Subgroup Restriction:**
For ANY `FiniteWireSeqRealization W kSeq NSeq`, any `MixedSubquotSeq G`, and any intermediate
subgroup sequence `G.botSub ≤ H ≤ G.topSub`, the actual wire subgroup restriction
`π := W.restrict (real.realHom (G.subIncl H hbot htop))` is BOTH:
1. monotone (`W.le X Y → W.le (π X) (π Y)`), AND
2. contracts size increments on ALL comparable mixed states
   (`W.le X Y → 0 ≤ W.size (π Y) - W.size (π X) ∧ W.size (π Y) - W.size (π X) ≤ W.size Y - W.size X`). -/
theorem real_subgroup_restrict_monotone_and_size_contract
    {W : WireOrderSystem} {kSeq : ℕ → ℝ} {NSeq : ℕ → ℕ}
    (real : FiniteWireSeqRealization W kSeq NSeq)
    (G : MixedSubquotSeq NSeq)
    (H : ∀ m, AddSubgroup (Fin G.rank → ZMod (NSeq m)))
    (hbot : ∀ m, G.botSub m ≤ H m)
    (htop : ∀ m, H m ≤ G.topSub m)
    (X Y : W.State (real.realObj G))
    (hXY : W.le X Y) :
    let i_H := real.realHom (G.subIncl H hbot htop)
    W.le (W.restrict i_H X) (W.restrict i_H Y) ∧
    0 ≤ W.size (W.restrict i_H Y) - W.size (W.restrict i_H X) ∧
    W.size (W.restrict i_H Y) - W.size (W.restrict i_H X) ≤ W.size Y - W.size X := by
  intro i_H
  let q_H := real.realHom (G.quotMk H hbot htop)
  have hi_inj : W.IsInj i_H :=
    real.realHom_inj (G.subIncl H hbot htop) ⟨0, fun m _ => G.subIncl_injective H hbot htop m⟩
  have hq_surj : W.IsSurj q_H :=
    real.realHom_surj (G.quotMk H hbot htop) ⟨0, fun m _ => G.quotMk_surjective H hbot htop m⟩
  have hid_comp_i : W.compHom (W.idHom (real.realObj G)) i_H = i_H := by
    rw [← real.realHom_id G, ← real.realHom_comp]
    refine real.realHom_eventual_eq _ _ ⟨0, fun m _ => ?_⟩
    ext z; rfl
  have hmon : W.le (W.restrict i_H X) (W.restrict i_H Y) := by
    have h1 := W.arrow_comp (W.arrow_restrict_incl i_H hi_inj X) (W.arrow_of_le hXY)
    rw [hid_comp_i] at h1
    have h2 : W.Arrow (W.idHom _) (W.restrict i_H X) (W.restrict i_H Y) := by
      rw [W.arrow_restrict_iff i_H hi_inj, W.compHom_id]
      exact h1
    exact W.le_of_arrow_id h2
  have hker_X : W.size (W.restrict i_H X) = W.size (W.kerState q_H X) :=
    real_restrict_size_eq_of_eventual_eq_sub real (G.quotMk H hbot htop)
      ⟨0, fun m _ => G.quotMk_surjective H hbot htop m⟩ H hbot htop
      ⟨0, fun m _ => G.kerSub_quotMk H hbot htop m⟩ X
  have hker_Y : W.size (W.restrict i_H Y) = W.size (W.kerState q_H Y) :=
    real_restrict_size_eq_of_eventual_eq_sub real (G.quotMk H hbot htop)
      ⟨0, fun m _ => G.quotMk_surjective H hbot htop m⟩ H hbot htop
      ⟨0, fun m _ => G.kerSub_quotMk H hbot htop m⟩ Y
  have hcons_X := W.size_conservation q_H hq_surj X
  have hcons_Y := W.size_conservation q_H hq_surj Y
  have hpush_le : W.le (W.pushforward q_H X) (W.pushforward q_H Y) := by
    have h1 := W.arrow_comp (W.arrow_of_le hXY) (W.arrow_pushforward_proj q_H hq_surj Y)
    rw [W.compHom_id] at h1
    exact (W.arrow_iff_pushforward_le q_H hq_surj X (W.pushforward q_H Y)).mp h1
  have hpush_sz : W.size (W.pushforward q_H X) ≤ W.size (W.pushforward q_H Y) :=
    W.size_mono hpush_le
  have hres_sz : W.size (W.restrict i_H X) ≤ W.size (W.restrict i_H Y) :=
    W.size_mono hmon
  exact ⟨hmon, by linarith, by linarith⟩

/-- **One-Chain Simultaneous Mixed Join & Mixed Meet Preservation (`v1` 1485--1494):**
From pairwise mixed joins `J` on `W.State A`, a monotone size-increment-contracting binary map `π`,
direct binary order identification at `x, y` ONLY, direct dyadic meet/join at `m, j`, and direct
binary resolution on `[m, j]`, proves in a single squeeze chain:
1. **Mixed join preserved:** `J (ρ x) (ρ y) = ρ j`, AND
2. **Mixed meet preserved (ZERO mixed-meet existence premise, ZERO self-zero at `m, j`):**
   for EVERY `L : W.State A`, `W.le L (ρ x) → W.le L (ρ y) → W.le L (ρ m)`. -/
theorem mixed_join_and_meet_preservation_of_one_chain
    {W : WireOrderSystem} {A : W.Obj}
    {FullState BinState : Type*}
    (J : W.State A → W.State A → W.State A)
    (hJ_le_left : ∀ B C : W.State A, W.le B (J B C))
    (hJ_le_right : ∀ B C : W.State A, W.le C (J B C))
    (hJ_lub : ∀ B C T : W.State A, W.le B T → W.le C T → W.le (J B C) T)
    (π : W.State A → BinState)
    (binLe : BinState → BinState → Prop)
    (binSize : BinState → ℝ)
    (hbinLe_trans : ∀ u v w : BinState, binLe u v → binLe v w → binLe u w)
    (hbinSize_mono : ∀ u v : BinState, binLe u v → binSize u ≤ binSize v)
    (hπ_mono : ∀ X Y : W.State A, W.le X Y → binLe (π X) (π Y))
    (hπ_size_contract : ∀ X Y : W.State A, W.le X Y →
      binSize (π Y) - binSize (π X) ≤ W.size Y - W.size X)
    (ρ : FullState → W.State A)
    (d : FullState → BinState)
    (S : FullState → ℝ)
    (x y m j : FullState)
    (hm_x : W.le (ρ m) (ρ x))
    (hm_y : W.le (ρ m) (ρ y))
    (hx_j : W.le (ρ x) (ρ j))
    (hy_j : W.le (ρ y) (ρ j))
    (hmix_mj : W.size (ρ j) - W.size (ρ m) ≤ S j - S m)
    (hdx_le : binLe (d x) (π (ρ x)))
    (hdy_le : binLe (d y) (π (ρ y)))
    (hπx_le : binLe (π (ρ x)) (d x))
    (hπy_le : binLe (π (ρ y)) (d y))
    (hbin_meet : ∀ w : BinState, binLe w (d x) → binLe w (d y) → binLe w (d m))
    (hbin_join : ∀ w : BinState, binLe (d x) w → binLe (d y) w → binLe (d j) w)
    (hdir_mj : S j - S m ≤ binSize (d j) - binSize (d m)) :
    J (ρ x) (ρ y) = ρ j ∧
    ∀ L : W.State A, W.le L (ρ x) → W.le L (ρ y) → W.le L (ρ m) := by
  let J_xy : W.State A := J (ρ x) (ρ y)
  have hJ_le_j : W.le J_xy (ρ j) := hJ_lub (ρ x) (ρ y) (ρ j) hx_j hy_j
  have hdj_le_πJ : binLe (d j) (π J_xy) :=
    hbin_join (π J_xy)
      (hbinLe_trans _ _ _ hdx_le (hπ_mono _ _ (hJ_le_left (ρ x) (ρ y))))
      (hbinLe_trans _ _ _ hdy_le (hπ_mono _ _ (hJ_le_right (ρ x) (ρ y))))
  have hbdj_le : binSize (d j) ≤ binSize (π J_xy) := hbinSize_mono _ _ hdj_le_πJ
  have hsJ_le : W.size J_xy ≤ W.size (ρ j) := W.size_mono hJ_le_j
  have hboth : ∀ L : W.State A, W.le L (ρ x) → W.le L (ρ y) →
      J_xy = ρ j ∧ W.le L (ρ m) := fun L hLx hLy => by
    let Z : W.State A := J L (ρ m)
    have hm_Z : W.le (ρ m) Z := hJ_le_right L (ρ m)
    have hL_Z : W.le L Z := hJ_le_left L (ρ m)
    have hZ_x : W.le Z (ρ x) := hJ_lub L (ρ m) (ρ x) hLx hm_x
    have hZ_y : W.le Z (ρ y) := hJ_lub L (ρ m) (ρ y) hLy hm_y
    have hZ_J : W.le Z J_xy := W.le_trans hZ_x (hJ_le_left (ρ x) (ρ y))
    have hπZ_le_dm : binLe (π Z) (d m) :=
      hbin_meet (π Z)
        (hbinLe_trans _ _ _ (hπ_mono _ _ hZ_x) hπx_le)
        (hbinLe_trans _ _ _ (hπ_mono _ _ hZ_y) hπy_le)
    have hbπZ_le : binSize (π Z) ≤ binSize (d m) := hbinSize_mono _ _ hπZ_le_dm
    have hsm_le : W.size (ρ m) ≤ W.size Z := W.size_mono hm_Z
    have hcontr : binSize (π J_xy) - binSize (π Z) ≤ W.size J_xy - W.size Z :=
      hπ_size_contract Z J_xy hZ_J
    have hJ_sz_eq : W.size J_xy = W.size (ρ j) := by linarith
    have hZ_sz_eq : W.size (ρ m) = W.size Z := by linarith
    have hJ_eq : J_xy = ρ j := W.eq_of_le_of_size_eq hJ_le_j hJ_sz_eq
    have hZ_eq : ρ m = Z := W.eq_of_le_of_size_eq hm_Z hZ_sz_eq
    exact ⟨hJ_eq, hZ_eq ▸ hL_Z⟩
  exact ⟨(hboth (ρ m) hm_x hm_y).1, fun L hLx hLy => (hboth L hLx hLy).2⟩

end SumMapJoinsAndLatticePreservationPart2

end

end IntegralMTBrauer
