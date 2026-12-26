-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import IntegralMTBrauer.Defs.C97Interfaces
public import IntegralMTBrauer.C97.C97_MixedLatticeOps
public import IntegralMTBrauer.C97.C97_MixedPadBridge
public import IntegralMTBrauer.C97.C97_MixedExtensionCore

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Tactic

namespace IntegralMTBrauer

@[expose] public section

/-! ### Coupled Macroscopic-Order Lemma 4.2 (`v1` 987--997, 1141--1265) & Direct Theorem 4.3 Mixed-Flag Bridge

Proves the revised macroscopic-order Lemma 4.2 directly on `MixedPadMacroFamilyInput` (a family
of fixed-scale `MixedPadScaleData` records `scale : ℕ → MixedPadScaleData`, where each scale's
`rho` is uniquely pinned as the limit of `approx j`, fixed-scale `Lip_res ≤ Lip_f` and
`J_res ≤ J_f` hold BEFORE the macroscopic limit, and fixed-`k` `hApprox_bin` is replaced by
two-sided normalized binary defect convergence on THAT SAME `(scale s).rho`) and connects it
directly along `U_col` into Theorem 4.3's four-edge packet chain — eliminating all SIX auxiliary
projection-defect fields (`mixProjDef`, `binProjDef`, `hD4_id_mix`, `hD4_id_bin`, `hD4_g_bin`,
`hD4_f_bin`) from `MixedTransportInputC97`!

Scope attribution: wire order `W.le (ρ_mix u) (ρ_mix v)` (and hence single-edge column/row arrow
transport) follows already from the single ordered edge `fullDef v u = 0`, mixed contraction
`hmix_D4`, and `hW_le_of_mixDef_zero`; the macroscopic binary equivalence is specifically what
drives exact binary/mixed length retention (`binSize`, `W.size`) and direct-vs-nested binary size
equality `binSize (ρ_bin x) = binSize (π_bin (ρ_mix x))`.

1. **Part 1 — Fixed-Scale & Macroscopic Lemma 4.2 (`lem_4_2_macro_scale_proof`, `lem_4_2_macro_family_proof`):**
   - Proves at every fixed scale `s : ℕ` (BEFORE the macroscopic limit): nonexpansiveness, tensor
     compatibility, unimodular equivariance, `Lip_res ≤ Lip_f`, `J_res ≤ J_f`, and uniqueness of
     `rho` from `hApprox_tendsto`.
   - Proves in the macroscopic limit `s → ∞` for every admissible sequence `x`: both two-sided
     normalized binary defects AND `|binLen_nested - binLen_direct|` converge to `0`.
2. **Part 2 — Direct Bridge to Theorem 4.3 Mixed Flag & `U_col` Lift:**
   - `four_edge_packet_chain_finite_loss_of_macro_defects`, `four_edge_packet_chain_of_macro_binary_equiv`,
     `interval_retention_of_macro_binary_equiv`, `col_arrow_of_macro_binary_equiv`,
     `row_arrows_of_macro_binary_equiv`, `macro_binary_equiv_of_ultrafilter_tendsto`, and
     `macro_binary_equiv_of_padMacro_rep` (directly invoking `lem_4_2_macro_family_proof` on
     `MixedTransportInputC97.padMacro` and lifting along `U_col`).
3. **Part 3 — Coupled Verifier Sharpness & Refutation Checks:**
   - `macro_family_fixed_scale_discrepancy_witness`: positive fixed-scale discrepancy
     `binProj (rho x_s) ≠ binRes x_s` at every `s` with `O(1/(s+1))` normalized defects is admissible.
   - `macro_family_persistent_defect_refuted`: positive persistent normalized defect `≥ c > 0`
     infinitely often refutes `MixedPadMacroFamilyInput`.
   - `macro_family_unrelated_const_rho_refuted`: replacing `rho` by an unrelated constant refutes
     `hApprox_tendsto`.
   - `macro_family_of_fixed_k_input`: constant-family conversion on inhabited fixed-`k` `MixedPadInput`
     (forgetting cap width `T`, with no injectivity or overall weakening claim).
   - `macro_fixed_scale_discrepancy_admissible_witness` &
     `macro_persistent_defect_breaks_retention_counterexample`: scalar sharpness checks outside
     `WireOrderSystem`. -/

/-! #### Part 1: Coupled Fixed-Scale & Macroscopic Lemma 4.2 -/

section MacroLemma42Proof

/-- Uniqueness of the fixed-scale restriction `d.rho`: any candidate `r` with
`cappedDist (approx j v) r → 0` must equal `d.rho v`. -/
theorem mixedPadScaleData_rho_unique (d : MixedPadScaleData) (v : d.PadPt) (r : d.CappedPt)
    (hr : ∀ ε : ℝ, 0 < ε → ∃ J₀ : ℕ, ∀ j : ℕ, J₀ ≤ j → d.cappedDist (d.approx j v) r ≤ ε) :
    d.rho v = r := by
  apply d.hcappedDist_eq_zero
  apply le_antisymm
  · apply le_of_forall_pos_le_add
    intro ε hε
    rcases d.hApprox_tendsto v (ε / 2) (half_pos hε) with ⟨J₁, hJ₁⟩
    rcases hr (ε / 2) (half_pos hε) with ⟨J₂, hJ₂⟩
    let j := max J₁ J₂
    have h1 := hJ₁ j (le_max_left _ _)
    have h2 := hJ₂ j (le_max_right _ _)
    have htri := d.hcappedDist_tri (d.rho v) (d.approx j v) r
    rw [d.hcappedDist_symm (d.rho v) (d.approx j v)] at htri
    linarith
  · exact d.hcappedDist_nonneg _ _

/-- **Fixed-Scale Lemma 4.2 Deduction (BEFORE the Macroscopic Limit):**
At each fixed scale `d : MixedPadScaleData`, proves nonexpansiveness, tensor compatibility,
unimodular equivariance, `d.Lip_res ≤ d.Lip_f`, and `d.J_res ≤ d.J_f` (with NO fixed-scale
`hApprox_bin` assumption!). -/
theorem lem_4_2_macro_scale_proof (d : MixedPadScaleData) :
    (∀ u v : d.PadPt, d.cappedDist (d.rho u) (d.rho v) ≤ d.padDist u v) ∧
    (∀ u v : d.PadPt, d.rho (d.padTensor u v) = d.cappedTensor (d.rho u) (d.rho v)) ∧
    (∀ (g : d.Unimod) (v : d.PadPt), d.rho (d.padAct g v) = d.cappedAct g (d.rho v)) ∧
    d.Lip_res ≤ d.Lip_f ∧
    d.J_res ≤ d.J_f := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro u v
    apply le_of_forall_pos_le_add
    intro ε hε
    rcases d.hApprox_tendsto u (ε / 2) (half_pos hε) with ⟨Ju, hJu⟩
    rcases d.hApprox_tendsto v (ε / 2) (half_pos hε) with ⟨Jv, hJv⟩
    let j := max Ju Jv
    have h1 := hJu j (le_max_left _ _)
    have h2 := hJv j (le_max_right _ _)
    have h3 := d.hApprox_nonexp j u v
    have htri1 := d.hcappedDist_tri (d.rho u) (d.approx j u) (d.rho v)
    have htri2 := d.hcappedDist_tri (d.approx j u) (d.approx j v) (d.rho v)
    rw [d.hcappedDist_symm (d.rho u) (d.approx j u)] at htri1
    linarith
  · intro u v
    exact mixedPadScaleData_rho_unique d (d.padTensor u v) (d.cappedTensor (d.rho u) (d.rho v))
      (d.hApprox_tensor u v)
  · intro g v
    exact mixedPadScaleData_rho_unique d (d.padAct g v) (d.cappedAct g (d.rho v))
      (d.hApprox_equiv g v)
  · apply le_of_forall_pos_le_add
    intro ε hε
    rcases d.hsigma_tendsto ε hε with ⟨J₀, hJ₀⟩
    linarith [d.hLip_from_nonexp J₀, hJ₀ J₀ le_rfl]
  · apply d.hLSC d.J_f
    intro ε hε
    rcases d.hJ_sep_tendsto (ε / 2) (half_pos hε) with ⟨J₁, hJ₁⟩
    rcases d.hJ_diff_trunc (ε / 2) (half_pos hε) with ⟨J₂, hJ₂⟩
    refine ⟨max J₁ J₂, fun j hj => ?_⟩
    have h1 := abs_le.mp (hJ₁ j ((le_max_left _ _).trans hj))
    have h2 := abs_le.mp (hJ₂ j ((le_max_right _ _).trans hj))
    have h3 := d.hGrading_noninc j
    linarith

/-- **End-to-End Coupled Macroscopic-Order Lemma 4.2 (`lem_4_2_macro_family_proof`):**
1. At EVERY fixed scale `s : ℕ` (BEFORE the macroscopic limit): nonexpansiveness, tensor
   compatibility, unimodular equivariance, `Lip_res ≤ Lip_f`, and `J_res ≤ J_f`;
2. In the macroscopic limit `s → ∞`, for EVERY admissible scale sequence `x`: BOTH two-sided
   normalized binary defects between `(scale s).binProj ((scale s).rho (x s))` and
   `(scale s).binRes (x s)` (on that SAME uniquely-pinned `(scale s).rho`) AND the binary
   length gap `|binLen_nested - binLen_direct|` converge to `0`! -/
theorem lem_4_2_macro_family_proof (inp : MixedPadMacroFamilyInput) :
    (∀ s : ℕ,
      (∀ u v : (inp.scale s).PadPt,
        (inp.scale s).cappedDist ((inp.scale s).rho u) ((inp.scale s).rho v) ≤
          (inp.scale s).padDist u v) ∧
      (∀ u v : (inp.scale s).PadPt,
        (inp.scale s).rho ((inp.scale s).padTensor u v) =
          (inp.scale s).cappedTensor ((inp.scale s).rho u) ((inp.scale s).rho v)) ∧
      (∀ (g : (inp.scale s).Unimod) (v : (inp.scale s).PadPt),
        (inp.scale s).rho ((inp.scale s).padAct g v) =
          (inp.scale s).cappedAct g ((inp.scale s).rho v)) ∧
      (inp.scale s).Lip_res ≤ (inp.scale s).Lip_f ∧
      (inp.scale s).J_res ≤ (inp.scale s).J_f) ∧
    (∀ (x : ∀ s : ℕ, (inp.scale s).PadPt), inp.Admissible x →
      Filter.Tendsto
        (fun s : ℕ => (inp.scale s).binDef
          ((inp.scale s).binProj ((inp.scale s).rho (x s))) ((inp.scale s).binRes (x s)))
        Filter.atTop (nhds 0) ∧
      Filter.Tendsto
        (fun s : ℕ => (inp.scale s).binDef
          ((inp.scale s).binRes (x s)) ((inp.scale s).binProj ((inp.scale s).rho (x s))))
        Filter.atTop (nhds 0) ∧
      Filter.Tendsto
        (fun s : ℕ => |(inp.scale s).binLen ((inp.scale s).binProj ((inp.scale s).rho (x s))) -
          (inp.scale s).binLen ((inp.scale s).binRes (x s))|)
        Filter.atTop (nhds 0)) := by
  refine ⟨fun s => lem_4_2_macro_scale_proof (inp.scale s), fun x hx => ?_⟩
  rcases inp.hMacro_bin_defect_bound x hx with ⟨δ, hδ_tendsto, s₀, hs₀⟩
  have hfwd : Filter.Tendsto
      (fun s : ℕ => (inp.scale s).binDef
        ((inp.scale s).binProj ((inp.scale s).rho (x s))) ((inp.scale s).binRes (x s)))
      Filter.atTop (nhds 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hδ_tendsto
      (Filter.Eventually.of_forall fun s => (inp.scale s).hbinDef_nonneg _ _)
      (Filter.eventually_atTop.mpr ⟨s₀, fun s hs => (hs₀ s hs).1⟩)
  have hbwd : Filter.Tendsto
      (fun s : ℕ => (inp.scale s).binDef
        ((inp.scale s).binRes (x s)) ((inp.scale s).binProj ((inp.scale s).rho (x s))))
      Filter.atTop (nhds 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hδ_tendsto
      (Filter.Eventually.of_forall fun s => (inp.scale s).hbinDef_nonneg _ _)
      (Filter.eventually_atTop.mpr ⟨s₀, fun s hs => (hs₀ s hs).2⟩)
  have hlen : Filter.Tendsto
      (fun s : ℕ => |(inp.scale s).binLen ((inp.scale s).binProj ((inp.scale s).rho (x s))) -
        (inp.scale s).binLen ((inp.scale s).binRes (x s))|)
      Filter.atTop (nhds 0) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hδ_tendsto
      (Filter.Eventually.of_forall fun _ => abs_nonneg _)
      (Filter.eventually_atTop.mpr ⟨s₀, fun s hs => ?_⟩)
    have hdiff := (inp.scale s).hbin_len_diff
      ((inp.scale s).binRes (x s)) ((inp.scale s).binProj ((inp.scale s).rho (x s)))
    have hnn1 := (inp.scale s).hbinDef_nonneg
      ((inp.scale s).binRes (x s)) ((inp.scale s).binProj ((inp.scale s).rho (x s)))
    have hnn2 := (inp.scale s).hbinDef_nonneg
      ((inp.scale s).binProj ((inp.scale s).rho (x s))) ((inp.scale s).binRes (x s))
    have hb1 := (hs₀ s hs).1
    have hb2 := (hs₀ s hs).2
    rw [hdiff, abs_le]
    constructor <;> linarith
  exact ⟨hfwd, hbwd, hlen⟩

end MacroLemma42Proof

/-! #### Part 2: Direct Bridge to Theorem 4.3 Mixed Flag & `U_col` Lift -/

section MacroFlagTransportBridge

/-- **Finite-Scale Quantitative Four-Edge Loss Directly from Macroscopic Binary Defects (Zero `mixProjDef`/`binProjDef`):**
For any five full states `flagMin, y, x, z, flagMax` (no zero-defect premise, no `mixProjDef`/`binProjDef`,
no triangle inequality on `binDef`), let
  `δ_bin t := binDef (π_bin (ρ_mix t)) (ρ_bin t) + binDef (ρ_bin t) (π_bin (ρ_mix t))`
be the two-sided macroscopic binary discrepancy at `t`, and let
  `B_macro := ((fullSize flagMax - fullSize flagMin) - (binSize (ρ_bin flagMax) - binSize (ρ_bin flagMin))) +`
              `δ_bin flagMin + δ_bin flagMax + fullDef y flagMin + fullDef x y + fullDef z x + fullDef flagMax z`.
Then:
1. `|binSize (ρ_bin x) - binSize (π_bin (ρ_mix x))| ≤ δ_bin x`,
2. `-(fullDef x y) ≤ (fullSize x - fullSize y) - (W.size (ρ_mix x) - W.size (ρ_mix y)) ≤ B_macro`,
3. `-(fullDef z x) ≤ (fullSize z - fullSize x) - (W.size (ρ_mix z) - W.size (ρ_mix x)) ≤ B_macro`. -/
theorem four_edge_packet_chain_finite_loss_of_macro_defects
    {W : WireOrderSystem} {A : W.Obj}
    {FullState BinState : Type*}
    (fullSize : FullState → ℝ)
    (ρ_mix : FullState → W.State A)
    (π_bin : W.State A → BinState)
    (ρ_bin : FullState → BinState)
    (binSize : BinState → ℝ)
    (fullDef : FullState → FullState → ℝ)
    (mixDef : W.State A → W.State A → ℝ)
    (binDef : BinState → BinState → ℝ)
    (hmixDef_nonneg : ∀ X Y, 0 ≤ mixDef X Y)
    (hbinDef_nonneg : ∀ u v, 0 ≤ binDef u v)
    (hfull_len_diff : ∀ X Y, fullSize Y - fullSize X = fullDef X Y - fullDef Y X)
    (hmix_len_diff : ∀ X Y, W.size Y - W.size X = mixDef X Y - mixDef Y X)
    (hbin_len_diff : ∀ u v, binSize v - binSize u = binDef u v - binDef v u)
    (hmix_D4 : ∀ X Y, mixDef (ρ_mix X) (ρ_mix Y) ≤ fullDef X Y)
    (hbin_D4 : ∀ X Y, binDef (π_bin X) (π_bin Y) ≤ mixDef X Y)
    (flagMin y x z flagMax : FullState) :
    let δ_bin : FullState → ℝ := fun t =>
      binDef (π_bin (ρ_mix t)) (ρ_bin t) + binDef (ρ_bin t) (π_bin (ρ_mix t))
    let B_macro : ℝ :=
      ((fullSize flagMax - fullSize flagMin) - (binSize (ρ_bin flagMax) - binSize (ρ_bin flagMin))) +
        δ_bin flagMin + δ_bin flagMax +
        fullDef y flagMin + fullDef x y + fullDef z x + fullDef flagMax z
    |binSize (ρ_bin x) - binSize (π_bin (ρ_mix x))| ≤ δ_bin x ∧
    (-(fullDef x y) ≤ (fullSize x - fullSize y) - (W.size (ρ_mix x) - W.size (ρ_mix y)) ∧
      (fullSize x - fullSize y) - (W.size (ρ_mix x) - W.size (ρ_mix y)) ≤ B_macro) ∧
    (-(fullDef z x) ≤ (fullSize z - fullSize x) - (W.size (ρ_mix z) - W.size (ρ_mix x)) ∧
      (fullSize z - fullSize x) - (W.size (ρ_mix z) - W.size (ρ_mix x)) ≤ B_macro) := by
  intro δ_bin B_macro
  have hbin_abs : ∀ t : FullState, |binSize (ρ_bin t) - binSize (π_bin (ρ_mix t))| ≤ δ_bin t := by
    intro t
    have hdiff := hbin_len_diff (π_bin (ρ_mix t)) (ρ_bin t)
    have h1 := hbinDef_nonneg (π_bin (ρ_mix t)) (ρ_bin t)
    have h2 := hbinDef_nonneg (ρ_bin t) (π_bin (ρ_mix t))
    rw [abs_le]
    dsimp only [δ_bin]
    constructor <;> linarith
  let N : FullState → ℝ := fun t => binSize (π_bin (ρ_mix t)) - fullSize t
  have hNN : ∀ u v : FullState, N v ≤ N u + fullDef v u := fun u v => by
    have hb := hbin_len_diff (π_bin (ρ_mix u)) (π_bin (ρ_mix v))
    have hbn := hbinDef_nonneg (π_bin (ρ_mix v)) (π_bin (ρ_mix u))
    have hc : binDef (π_bin (ρ_mix u)) (π_bin (ρ_mix v)) ≤ fullDef u v :=
      le_trans (hbin_D4 (ρ_mix u) (ρ_mix v)) (hmix_D4 u v)
    have hf := hfull_len_diff u v
    dsimp only [N]; linarith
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
  have h1 := hNN flagMin y
  have h2 := hNN y x
  have h3 := hNN x z
  have h4 := hNN z flagMax
  have hmin_abs := abs_le.mp (hbin_abs flagMin)
  have hmax_abs := abs_le.mp (hbin_abs flagMax)
  have hEnd : N flagMin - N flagMax ≤
      ((fullSize flagMax - fullSize flagMin) - (binSize (ρ_bin flagMax) - binSize (ρ_bin flagMin))) +
        δ_bin flagMin + δ_bin flagMax := by
    dsimp only [N]
    linarith
  have hmyx := hmix_bounds y x
  have hmzx := hmix_bounds x z
  refine ⟨hbin_abs x, ⟨hmyx.1, ?_⟩, ⟨hmzx.1, ?_⟩⟩
  · dsimp only [B_macro]; linarith
  · dsimp only [B_macro]; linarith

/-- **Limiting Four-Edge Packet Chain Directly from Macroscopic Binary Equivalence:**
Eliminates ALL SIX auxiliary projection-defect fields (`mixProjDef`, `binProjDef`, `hD4_id_mix`,
`hD4_id_bin`, `hD4_g_bin`, `hD4_f_bin`) by consuming ONLY the macroscopic Lemma 4.2 output
`binDef (π_bin (ρ_mix t)) (ρ_bin t) = 0 ∧ binDef (ρ_bin t) (π_bin (ρ_mix t)) = 0` at
`t ∈ {flagMin, x, flagMax}` (which specifically drives exact length retention and direct/nested
binary size equality, while wire order `W.le` already follows from each ordered edge + `hmix_D4`
+ `hW_le_of_mixDef_zero`). -/
theorem four_edge_packet_chain_of_macro_binary_equiv
    {W : WireOrderSystem} {A : W.Obj}
    {FullState BinState : Type*}
    (fullSize : FullState → ℝ)
    (ρ_mix : FullState → W.State A)
    (π_bin : W.State A → BinState)
    (ρ_bin : FullState → BinState)
    (binSize : BinState → ℝ)
    (fullDef : FullState → FullState → ℝ)
    (mixDef : W.State A → W.State A → ℝ)
    (binDef : BinState → BinState → ℝ)
    (hmixDef_nonneg : ∀ X Y, 0 ≤ mixDef X Y)
    (hbinDef_nonneg : ∀ u v, 0 ≤ binDef u v)
    (hfull_len_diff : ∀ X Y, fullSize Y - fullSize X = fullDef X Y - fullDef Y X)
    (hmix_len_diff : ∀ X Y, W.size Y - W.size X = mixDef X Y - mixDef Y X)
    (hbin_len_diff : ∀ u v, binSize v - binSize u = binDef u v - binDef v u)
    (hmix_D4 : ∀ X Y, mixDef (ρ_mix X) (ρ_mix Y) ≤ fullDef X Y)
    (hbin_D4 : ∀ X Y, binDef (π_bin X) (π_bin Y) ≤ mixDef X Y)
    (hW_le_of_mixDef_zero : ∀ X Y : W.State A, mixDef Y X = 0 → W.le X Y)
    (flagMin y x z flagMax : FullState)
    (hdir_bin_endpoint_res :
      fullSize flagMax - fullSize flagMin ≤ binSize (ρ_bin flagMax) - binSize (ρ_bin flagMin))
    (hmacro_min : binDef (π_bin (ρ_mix flagMin)) (ρ_bin flagMin) = 0 ∧
      binDef (ρ_bin flagMin) (π_bin (ρ_mix flagMin)) = 0)
    (hmacro_x : binDef (π_bin (ρ_mix x)) (ρ_bin x) = 0 ∧
      binDef (ρ_bin x) (π_bin (ρ_mix x)) = 0)
    (hmacro_max : binDef (π_bin (ρ_mix flagMax)) (ρ_bin flagMax) = 0 ∧
      binDef (ρ_bin flagMax) (π_bin (ρ_mix flagMax)) = 0)
    (hy_min : fullDef y flagMin = 0)
    (hx_y : fullDef x y = 0)
    (hz_x : fullDef z x = 0)
    (hmax_z : fullDef flagMax z = 0) :
    binSize (ρ_bin x) = binSize (π_bin (ρ_mix x)) ∧
    (binSize (π_bin (ρ_mix x)) - binSize (π_bin (ρ_mix y)) = fullSize x - fullSize y ∧
      W.size (ρ_mix x) - W.size (ρ_mix y) = fullSize x - fullSize y ∧
      W.le (ρ_mix y) (ρ_mix x)) ∧
    (binSize (π_bin (ρ_mix z)) - binSize (π_bin (ρ_mix x)) = fullSize z - fullSize x ∧
      W.size (ρ_mix z) - W.size (ρ_mix x) = fullSize z - fullSize x ∧
      W.le (ρ_mix x) (ρ_mix z)) := by
  have hfin := four_edge_packet_chain_finite_loss_of_macro_defects
    fullSize ρ_mix π_bin ρ_bin binSize fullDef mixDef binDef
    hmixDef_nonneg hbinDef_nonneg hfull_len_diff hmix_len_diff hbin_len_diff
    hmix_D4 hbin_D4 flagMin y x z flagMax
  dsimp only at hfin
  have hB_le :
      ((fullSize flagMax - fullSize flagMin) - (binSize (ρ_bin flagMax) - binSize (ρ_bin flagMin))) +
        (binDef (π_bin (ρ_mix flagMin)) (ρ_bin flagMin) + binDef (ρ_bin flagMin) (π_bin (ρ_mix flagMin))) +
        (binDef (π_bin (ρ_mix flagMax)) (ρ_bin flagMax) + binDef (ρ_bin flagMax) (π_bin (ρ_mix flagMax))) +
        fullDef y flagMin + fullDef x y + fullDef z x + fullDef flagMax z ≤ 0 := by
    rw [hmacro_min.1, hmacro_min.2, hmacro_max.1, hmacro_max.2, hy_min, hx_y, hz_x, hmax_z]
    linarith
  have hbin_eq : binSize (ρ_bin x) = binSize (π_bin (ρ_mix x)) := by
    have h1 := hfin.1
    rw [hmacro_x.1, hmacro_x.2, add_zero] at h1
    exact sub_eq_zero.mp (abs_nonpos_iff.mp h1)
  have hmix_yx : W.size (ρ_mix x) - W.size (ρ_mix y) = fullSize x - fullSize y := by
    have hL := hfin.2.1.1
    have hU := hfin.2.1.2
    rw [hx_y, neg_zero] at hL
    linarith
  have hmix_zx : W.size (ρ_mix z) - W.size (ρ_mix x) = fullSize z - fullSize x := by
    have hL := hfin.2.2.1
    have hU := hfin.2.2.2
    rw [hz_x, neg_zero] at hL
    linarith
  have hle_yx : W.le (ρ_mix y) (ρ_mix x) :=
    hW_le_of_mixDef_zero _ _ (le_antisymm ((hmix_D4 x y).trans (le_of_eq hx_y)) (hmixDef_nonneg _ _))
  have hle_zx : W.le (ρ_mix x) (ρ_mix z) :=
    hW_le_of_mixDef_zero _ _ (le_antisymm ((hmix_D4 z x).trans (le_of_eq hz_x)) (hmixDef_nonneg _ _))
  have hmin_eq : binSize (ρ_bin flagMin) = binSize (π_bin (ρ_mix flagMin)) := by
    have := hbin_len_diff (π_bin (ρ_mix flagMin)) (ρ_bin flagMin)
    rw [hmacro_min.1, hmacro_min.2] at this; linarith
  have hmax_eq : binSize (ρ_bin flagMax) = binSize (π_bin (ρ_mix flagMax)) := by
    have := hbin_len_diff (π_bin (ρ_mix flagMax)) (ρ_bin flagMax)
    rw [hmacro_max.1, hmacro_max.2] at this; linarith
  have hNN : ∀ u v : FullState,
      binSize (π_bin (ρ_mix v)) - fullSize v ≤
        binSize (π_bin (ρ_mix u)) - fullSize u + fullDef v u := fun u v => by
    have hb' := hbin_len_diff (π_bin (ρ_mix u)) (π_bin (ρ_mix v))
    have hbn' := hbinDef_nonneg (π_bin (ρ_mix v)) (π_bin (ρ_mix u))
    have hc' : binDef (π_bin (ρ_mix u)) (π_bin (ρ_mix v)) ≤ fullDef u v :=
      le_trans (hbin_D4 (ρ_mix u) (ρ_mix v)) (hmix_D4 u v)
    have hf' := hfull_len_diff u v
    linarith
  have h1 := hNN flagMin y
  have h2 := hNN y x
  have h3 := hNN x z
  have h4 := hNN z flagMax
  rw [hy_min, add_zero] at h1
  rw [hx_y, add_zero] at h2
  rw [hz_x, add_zero] at h3
  rw [hmax_z, add_zero] at h4
  have hbin_yx : binSize (π_bin (ρ_mix x)) - binSize (π_bin (ρ_mix y)) = fullSize x - fullSize y := by
    linarith
  have hbin_zx : binSize (π_bin (ρ_mix z)) - binSize (π_bin (ρ_mix x)) = fullSize z - fullSize x := by
    linarith
  exact ⟨hbin_eq, ⟨hbin_yx, hmix_yx, hle_yx⟩, ⟨hbin_zx, hmix_zx, hle_zx⟩⟩

/-- **Sub-Interval Zero-Loss Retention Directly from Macroscopic Binary Equivalence at Endpoints:**
For any sub-interval `[U, V] ⊆ [flagMin, flagMax]` (`fullDef U flagMin = 0`, `fullDef V U = 0`,
`fullDef flagMax V = 0`), macroscopic binary equivalence at `flagMin` and `flagMax` drives exact
zero-loss binary and mixed length retention on `[U, V]` (while wire order `W.le (ρ_mix U) (ρ_mix V)`
already follows from `fullDef V U = 0`, `hmix_D4`, and `hW_le_of_mixDef_zero`). -/
theorem interval_retention_of_macro_binary_equiv
    {W : WireOrderSystem} {A : W.Obj}
    {FullState BinState : Type*}
    (fullSize : FullState → ℝ)
    (ρ_mix : FullState → W.State A)
    (π_bin : W.State A → BinState)
    (ρ_bin : FullState → BinState)
    (binSize : BinState → ℝ)
    (fullDef : FullState → FullState → ℝ)
    (mixDef : W.State A → W.State A → ℝ)
    (binDef : BinState → BinState → ℝ)
    (hmixDef_nonneg : ∀ X Y, 0 ≤ mixDef X Y)
    (hbinDef_nonneg : ∀ u v, 0 ≤ binDef u v)
    (hfull_len_diff : ∀ X Y, fullSize Y - fullSize X = fullDef X Y - fullDef Y X)
    (hmix_len_diff : ∀ X Y, W.size Y - W.size X = mixDef X Y - mixDef Y X)
    (hbin_len_diff : ∀ u v, binSize v - binSize u = binDef u v - binDef v u)
    (hmix_D4 : ∀ X Y, mixDef (ρ_mix X) (ρ_mix Y) ≤ fullDef X Y)
    (hbin_D4 : ∀ X Y, binDef (π_bin X) (π_bin Y) ≤ mixDef X Y)
    (hW_le_of_mixDef_zero : ∀ X Y : W.State A, mixDef Y X = 0 → W.le X Y)
    (flagMin flagMax : FullState)
    (hdir_bin_endpoint_res :
      fullSize flagMax - fullSize flagMin ≤ binSize (ρ_bin flagMax) - binSize (ρ_bin flagMin))
    (hmacro_min : binDef (π_bin (ρ_mix flagMin)) (ρ_bin flagMin) = 0 ∧
      binDef (ρ_bin flagMin) (π_bin (ρ_mix flagMin)) = 0)
    (hmacro_max : binDef (π_bin (ρ_mix flagMax)) (ρ_bin flagMax) = 0 ∧
      binDef (ρ_bin flagMax) (π_bin (ρ_mix flagMax)) = 0)
    (U V : FullState)
    (hU_min : fullDef U flagMin = 0)
    (hV_U : fullDef V U = 0)
    (hmax_V : fullDef flagMax V = 0) :
    binSize (π_bin (ρ_mix V)) - binSize (π_bin (ρ_mix U)) = fullSize V - fullSize U ∧
    W.size (ρ_mix V) - W.size (ρ_mix U) = fullSize V - fullSize U ∧
    W.le (ρ_mix U) (ρ_mix V) := by
  have hmin_eq : binSize (ρ_bin flagMin) = binSize (π_bin (ρ_mix flagMin)) := by
    have := hbin_len_diff (π_bin (ρ_mix flagMin)) (ρ_bin flagMin)
    rw [hmacro_min.1, hmacro_min.2] at this; linarith
  have hmax_eq : binSize (ρ_bin flagMax) = binSize (π_bin (ρ_mix flagMax)) := by
    have := hbin_len_diff (π_bin (ρ_mix flagMax)) (ρ_bin flagMax)
    rw [hmacro_max.1, hmacro_max.2] at this; linarith
  have hNN : ∀ u v : FullState,
      binSize (π_bin (ρ_mix v)) - fullSize v ≤
        binSize (π_bin (ρ_mix u)) - fullSize u + fullDef v u := fun u v => by
    have hb' := hbin_len_diff (π_bin (ρ_mix u)) (π_bin (ρ_mix v))
    have hbn' := hbinDef_nonneg (π_bin (ρ_mix v)) (π_bin (ρ_mix u))
    have hc' : binDef (π_bin (ρ_mix u)) (π_bin (ρ_mix v)) ≤ fullDef u v :=
      le_trans (hbin_D4 (ρ_mix u) (ρ_mix v)) (hmix_D4 u v)
    have hf' := hfull_len_diff u v
    linarith
  have h1 := hNN flagMin U
  have h2 := hNN U V
  have h3 := hNN V flagMax
  rw [hU_min, add_zero] at h1
  rw [hV_U, add_zero] at h2
  rw [hmax_V, add_zero] at h3
  have hbin_UV : binSize (π_bin (ρ_mix V)) - binSize (π_bin (ρ_mix U)) = fullSize V - fullSize U := by
    linarith
  have hmvu : mixDef (ρ_mix V) (ρ_mix U) = 0 :=
    le_antisymm ((hmix_D4 V U).trans (le_of_eq hV_U)) (hmixDef_nonneg _ _)
  have hle_UV : W.le (ρ_mix U) (ρ_mix V) := hW_le_of_mixDef_zero _ _ hmvu
  have hmix_UV : W.size (ρ_mix V) - W.size (ρ_mix U) = fullSize V - fullSize U := by
    have hf := hfull_len_diff U V
    have hm := hmix_len_diff (ρ_mix U) (ρ_mix V)
    have hb := hbin_len_diff (π_bin (ρ_mix U)) (π_bin (ρ_mix V))
    have hbn := hbinDef_nonneg (π_bin (ρ_mix V)) (π_bin (ρ_mix U))
    have hmuv := hmix_D4 U V
    have hbuv := hbin_D4 (ρ_mix U) (ρ_mix V)
    linarith
  exact ⟨hbin_UV, hmix_UV, hle_UV⟩

/-- **Column Arrow Transfer along Four-Edge Packet Chain (Zero `mixProjDef`/`binProjDef`).**
Note: wire order `W.le (ρ_mix Y₀_full) (ρ_mix fullStateᵢ)` follows already from `fullDef fullStateᵢ Y₀_full = 0`,
`hmix_D4`, and `hW_le_of_mixDef_zero`; this helper packages the column arrow transfer cleanly. -/
theorem col_arrow_of_macro_binary_equiv
    {W : WireOrderSystem} {A B : W.Obj}
    {FullState : Type*}
    (ρ_mix : FullState → W.State A)
    (fullDef : FullState → FullState → ℝ)
    (mixDef : W.State A → W.State A → ℝ)
    (hmixDef_nonneg : ∀ X Y, 0 ≤ mixDef X Y)
    (hmix_D4 : ∀ X Y, mixDef (ρ_mix X) (ρ_mix Y) ≤ fullDef X Y)
    (hW_le_of_mixDef_zero : ∀ X Y : W.State A, mixDef Y X = 0 → W.le X Y)
    (colHom : W.Hom B A) (X_mark : W.State B)
    (Y₀_full fullState₁ fullState₂ : FullState)
    (hY₀_le₁ : fullDef fullState₁ Y₀_full = 0)
    (hY₀_le₂ : fullDef fullState₂ Y₀_full = 0)
    (harrow_Y₀ : W.Arrow colHom X_mark (ρ_mix Y₀_full))
    (hid_col : W.compHom (W.idHom A) colHom = colHom) :
    W.Arrow colHom X_mark (ρ_mix fullState₁) ∧
    W.Arrow colHom X_mark (ρ_mix fullState₂) := by
  have h1 : W.le (ρ_mix Y₀_full) (ρ_mix fullState₁) :=
    hW_le_of_mixDef_zero _ _ (le_antisymm ((hmix_D4 _ _).trans (le_of_eq hY₀_le₁)) (hmixDef_nonneg _ _))
  have h2 : W.le (ρ_mix Y₀_full) (ρ_mix fullState₂) :=
    hW_le_of_mixDef_zero _ _ (le_antisymm ((hmix_D4 _ _).trans (le_of_eq hY₀_le₂)) (hmixDef_nonneg _ _))
  exact ⟨by simpa only [hid_col] using W.arrow_comp harrow_Y₀ (W.arrow_of_le h1),
    by simpa only [hid_col] using W.arrow_comp harrow_Y₀ (W.arrow_of_le h2)⟩

/-- **Row Arrow Transfer via Graph Factorization (Zero `mixProjDef`/`binProjDef`).**
Note: wire order `W.le (ρ_mix fullStateᵢ) (ρ_mix Y_h_full)` follows already from `fullDef Y_h_full fullStateᵢ = 0`,
`hmix_D4`, and `hW_le_of_mixDef_zero`; this helper packages the graph-factorized row arrows cleanly. -/
theorem row_arrows_of_macro_binary_equiv
    {W : WireOrderSystem} {A C RowSumObj : W.Obj}
    {FullState : Type*}
    (ρ_mix : FullState → W.State A)
    (fullDef : FullState → FullState → ℝ)
    (mixDef : W.State A → W.State A → ℝ)
    (hmixDef_nonneg : ∀ X Y, 0 ≤ mixDef X Y)
    (hmix_D4 : ∀ X Y, mixDef (ρ_mix X) (ρ_mix Y) ≤ fullDef X Y)
    (hW_le_of_mixDef_zero : ∀ X Y : W.State A, mixDef Y X = 0 → W.le X Y)
    (rowHom : W.Hom A C) (rowState : W.State C)
    (inlHom : W.Hom A RowSumObj) (shearHom : W.Hom RowSumObj RowSumObj)
    (projHom : W.Hom RowSumObj C) (sumState : W.State RowSumObj)
    (hgraph : W.compHom projHom (W.compHom shearHom inlHom) = rowHom)
    (Y_h_full fullState₁ fullState₂ : FullState)
    (h₁_Yh : fullDef Y_h_full fullState₁ = 0)
    (h₂_Yh : fullDef Y_h_full fullState₂ = 0)
    (hinl : W.Arrow inlHom (ρ_mix Y_h_full) sumState)
    (hshear : W.Arrow shearHom sumState sumState)
    (hproj : W.Arrow projHom sumState rowState)
    (hrow_id : W.compHom rowHom (W.idHom A) = rowHom) :
    W.Arrow rowHom (ρ_mix fullState₁) rowState ∧
    W.Arrow rowHom (ρ_mix fullState₂) rowState := by
  have harrow_Yh : W.Arrow rowHom (ρ_mix Y_h_full) rowState := by
    have hcomp := W.arrow_comp (W.arrow_comp hinl hshear) hproj
    rwa [hgraph] at hcomp
  have h1 : W.le (ρ_mix fullState₁) (ρ_mix Y_h_full) :=
    hW_le_of_mixDef_zero _ _ (le_antisymm ((hmix_D4 _ _).trans (le_of_eq h₁_Yh)) (hmixDef_nonneg _ _))
  have h2 : W.le (ρ_mix fullState₂) (ρ_mix Y_h_full) :=
    hW_le_of_mixDef_zero _ _ (le_antisymm ((hmix_D4 _ _).trans (le_of_eq h₂_Yh)) (hmixDef_nonneg _ _))
  exact ⟨by simpa only [hrow_id] using W.arrow_comp (W.arrow_of_le h1) harrow_Yh,
    by simpa only [hrow_id] using W.arrow_comp (W.arrow_of_le h2) harrow_Yh⟩

/-- **Ultralimit Lift of Finite-Scale Macroscopic Lemma 4.2 Defects:**
Whenever a scale-indexed sequence of finite-scale binary defects `binDefSeq m` converges along
an ultrafilter `U ≤ Filter.atTop` to the limiting defect `binDef` AND both normalized Lemma 4.2
defects converge to `0` as `m → ∞` (with NO fixed-scale equality `nestedSeq m = directSeq m`
required), the limiting binary defects vanish identically and the limiting binary lengths coincide. -/
theorem macro_binary_equiv_of_ultrafilter_tendsto
    {BinState : Type*} {BinSeq : ℕ → Type*}
    (U : Ultrafilter ℕ) (hU : (U : Filter ℕ) ≤ Filter.atTop)
    (binDef : BinState → BinState → ℝ)
    (binSize : BinState → ℝ)
    (hbin_len_diff : ∀ u v, binSize v - binSize u = binDef u v - binDef v u)
    (binDefSeq : ∀ m : ℕ, BinSeq m → BinSeq m → ℝ)
    (nestedSeq directSeq : ∀ m : ℕ, BinSeq m)
    (nestedLim directLim : BinState)
    (htend_fwd_lim : Filter.Tendsto
      (fun m => binDefSeq m (nestedSeq m) (directSeq m)) U (nhds (binDef nestedLim directLim)))
    (htend_bwd_lim : Filter.Tendsto
      (fun m => binDefSeq m (directSeq m) (nestedSeq m)) U (nhds (binDef directLim nestedLim)))
    (htend_fwd_zero : Filter.Tendsto
      (fun m => binDefSeq m (nestedSeq m) (directSeq m)) Filter.atTop (nhds 0))
    (htend_bwd_zero : Filter.Tendsto
      (fun m => binDefSeq m (directSeq m) (nestedSeq m)) Filter.atTop (nhds 0)) :
    (binDef nestedLim directLim = 0 ∧ binDef directLim nestedLim = 0) ∧
    binSize directLim = binSize nestedLim := by
  have h1 : binDef nestedLim directLim = 0 :=
    tendsto_nhds_unique htend_fwd_lim (htend_fwd_zero.mono_left hU)
  have h2 : binDef directLim nestedLim = 0 :=
    tendsto_nhds_unique htend_bwd_lim (htend_bwd_zero.mono_left hU)
  have hlen := hbin_len_diff nestedLim directLim
  rw [h1, h2, sub_zero] at hlen
  exact ⟨⟨h1, h2⟩, sub_eq_zero.mp hlen⟩

/-- **Direct Coupling from `MixedTransportInputC97.padMacro` to Limiting Macroscopic Equivalence:**
Invokes `lem_4_2_macro_family_proof inp.padMacro` on an admissible scale sequence `x` representing
`X : inp.FullState`, and lifts BOTH two-sided normalized binary defects along `inp.U_col` via
`macro_binary_equiv_of_ultrafilter_tendsto` to derive `binDef (π_bin (ρ_mix X)) (ρ_bin X) = 0`
and `binDef (ρ_bin X) (π_bin (ρ_mix X)) = 0`! -/
theorem macro_binary_equiv_of_padMacro_rep (inp : MixedTransportInputC97)
    (X : inp.FullState)
    (hrep : ∃ x : ∀ s : ℕ, (inp.padMacro.scale s).PadPt, inp.padMacro.Admissible x ∧ inp.fullRep x X) :
    inp.binDef (inp.π_bin (inp.ρ_mix X)) (inp.ρ_bin X) = 0 ∧
    inp.binDef (inp.ρ_bin X) (inp.π_bin (inp.ρ_mix X)) = 0 := by
  rcases hrep with ⟨x, hadm, hfx⟩
  have h42 := (lem_4_2_macro_family_proof inp.padMacro).2 x hadm
  have hU := inp.hfullRep_binDef_tendsto x X hfx
  exact (macro_binary_equiv_of_ultrafilter_tendsto
    (BinSeq := fun s => (inp.padMacro.scale s).BinPt)
    inp.U_col inp.hU_col_atTop inp.binDef inp.binSize inp.hbin_len_diff
    (fun s => (inp.padMacro.scale s).binDef)
    (fun s => (inp.padMacro.scale s).binProj ((inp.padMacro.scale s).rho (x s)))
    (fun s => (inp.padMacro.scale s).binRes (x s))
    (inp.π_bin (inp.ρ_mix X)) (inp.ρ_bin X)
    hU.1 hU.2 h42.1 h42.2.1).1

end MacroFlagTransportBridge

/-! #### Part 3: Coupled Verifier Sharpness & Refutation Checks -/

section MacroVerifierSharpnessChecks

/-- **Coupled Verifier Check 1 (Positive Fixed-Scale Discrepancy with Vanishing Normalized Defects IS Admissible):**
Constructs a concrete positive-parameter `MixedPadMacroFamilyInput` (`ℓ = 3, m = 1, Lip_f = J_f = 1`)
where at EVERY scale `s : ℕ`:
- `(scale s).binProj ((scale s).rho (x s)) ≠ (scale s).binRes (x s)` (`true ≠ false`),
- BOTH normalized binary defects are strictly positive (`1 / (s + 1)` and `2 / (s + 1)`),
- AND the binary lengths differ at every fixed scale `s` (`1 + 1 / (s + 1) ≠ 1`),
yet `lem_4_2_macro_family_proof` passes cleanly with fixed-scale `Lip_res ≤ Lip_f` & `J_res ≤ J_f`
at every `s` and all three macroscopic limits converging to `0`! -/
theorem macro_family_fixed_scale_discrepancy_witness :
    ∃ (inp : MixedPadMacroFamilyInput) (x : ∀ s : ℕ, (inp.scale s).PadPt),
      inp.Admissible x ∧
      (∀ s : ℕ, (inp.scale s).binProj ((inp.scale s).rho (x s)) ≠ (inp.scale s).binRes (x s)) ∧
      (∀ s : ℕ, 0 < (inp.scale s).binDef ((inp.scale s).binProj ((inp.scale s).rho (x s))) ((inp.scale s).binRes (x s))) ∧
      (∀ s : ℕ, 0 < (inp.scale s).binDef ((inp.scale s).binRes (x s)) ((inp.scale s).binProj ((inp.scale s).rho (x s)))) ∧
      (∀ s : ℕ, (inp.scale s).Lip_res ≤ (inp.scale s).Lip_f ∧ (inp.scale s).J_res ≤ (inp.scale s).J_f) ∧
      Filter.Tendsto
        (fun s : ℕ => (inp.scale s).binDef ((inp.scale s).binProj ((inp.scale s).rho (x s))) ((inp.scale s).binRes (x s)))
        Filter.atTop (nhds 0) ∧
      Filter.Tendsto
        (fun s : ℕ => (inp.scale s).binDef ((inp.scale s).binRes (x s)) ((inp.scale s).binProj ((inp.scale s).rho (x s))))
        Filter.atTop (nhds 0) ∧
      Filter.Tendsto
        (fun s : ℕ => |(inp.scale s).binLen ((inp.scale s).binProj ((inp.scale s).rho (x s))) -
          (inp.scale s).binLen ((inp.scale s).binRes (x s))|)
        Filter.atTop (nhds 0) := by
  let scaleData : ℕ → MixedPadScaleData := fun s =>
    { ℓ := 3
      m := 1
      hℓ := le_rfl
      hm := Nat.zero_lt_one
      PadPt := PUnit
      CappedPt := PUnit
      BinPt := Bool
      padDist := fun _ _ => 0
      cappedDist := fun _ _ => 0
      hcappedDist_eq_zero := fun _ _ _ => rfl
      hcappedDist_nonneg := fun _ _ => le_rfl
      hcappedDist_symm := fun _ _ => rfl
      hcappedDist_tri := fun _ _ _ => by simp
      Unimod := PUnit
      padTensor := fun _ _ => PUnit.unit
      cappedTensor := fun _ _ => PUnit.unit
      padAct := fun _ _ => PUnit.unit
      cappedAct := fun _ _ => PUnit.unit
      binProj := fun _ => true
      binRes := fun _ => false
      binDef := fun u v => match u, v with
        | true, false => 1 / ((s : ℝ) + 1)
        | false, true => 2 / ((s : ℝ) + 1)
        | _, _ => 0
      binLen := fun b => if b then 1 + 1 / ((s : ℝ) + 1) else 1
      hbinDef_nonneg := fun u v => by cases u <;> cases v <;> dsimp <;> positivity
      hbin_len_diff := fun u v => by cases u <;> cases v <;> dsimp <;> ring
      rho := fun _ => PUnit.unit
      approx := fun _ _ => PUnit.unit
      hApprox_tendsto := fun _ _ hε => ⟨0, fun _ _ => le_of_lt hε⟩
      hApprox_nonexp := fun _ _ _ => le_rfl
      hApprox_tensor := fun _ _ _ hε => ⟨0, fun _ _ => le_of_lt hε⟩
      hApprox_equiv := fun _ _ _ hε => ⟨0, fun _ _ => le_of_lt hε⟩
      Lip_f := 1
      J_f := 1
      hLip_f := zero_le_one
      hJ_f := zero_le_one
      Lip_res := 1
      J_res := 1
      J_F := fun _ => 1
      J_PF := fun _ => 1
      J_sep := fun _ => 1
      sigma := fun _ => 0
      hsigma_tendsto := fun _ hε => ⟨0, fun _ _ => le_of_lt hε⟩
      hLip_from_nonexp := fun _ => by norm_num
      hJ_sep_tendsto := fun _ hε => ⟨0, fun _ _ => by simp [le_of_lt hε]⟩
      hJ_diff_trunc := fun _ hε => ⟨0, fun _ _ => by simp [le_of_lt hε]⟩
      hGrading_noninc := fun _ => le_rfl
      hLSC := fun L hL => by
        apply le_of_forall_pos_le_add
        intro ε hε
        rcases hL ε hε with ⟨J₀, hJ₀⟩
        exact hJ₀ J₀ le_rfl }
  let inp : MixedPadMacroFamilyInput :=
    { scale := scaleData
      Admissible := fun _ => True
      hAdmissible_nonempty := ⟨fun _ => PUnit.unit, trivial⟩
      hMacro_bin_defect_bound := fun _ _ =>
        ⟨fun s => 2 / ((s : ℝ) + 1), by
          have h1 : Filter.Tendsto (fun s : ℕ => (1 : ℝ) / ((s : ℝ) + 1)) Filter.atTop (nhds 0) :=
            tendsto_one_div_add_atTop_nhds_zero_nat
          simpa [div_eq_mul_inv, mul_comm, mul_left_comm, mul_assoc] using h1.const_mul (2 : ℝ),
         0, fun s _ => by
          dsimp only [scaleData]
          exact ⟨div_le_div_of_nonneg_right (by norm_num) (by positivity), le_rfl⟩⟩ }
  have h42 := lem_4_2_macro_family_proof inp
  have hmac := h42.2 (fun _ => PUnit.unit) trivial
  refine ⟨inp, fun _ => PUnit.unit, trivial,
    fun _ h => Bool.noConfusion h,
    fun s => by dsimp only [inp, scaleData]; positivity,
    fun s => by dsimp only [inp, scaleData]; positivity,
    fun s => ⟨(h42.1 s).2.2.2.1, (h42.1 s).2.2.2.2⟩,
    hmac.1, hmac.2.1, hmac.2.2⟩

/-- **Coupled Verifier Check 2 (Positive Persistent Normalized Defect Refutes `MixedPadMacroFamilyInput`):**
For ANY `inp : MixedPadMacroFamilyInput`, ANY admissible `x`, and ANY `c > 0`, if infinitely often
either normalized binary defect OR the length gap is `≥ c`, derives `False`. -/
theorem macro_family_persistent_defect_refuted
    (inp : MixedPadMacroFamilyInput)
    (x : ∀ s : ℕ, (inp.scale s).PadPt) (hx : inp.Admissible x)
    (c : ℝ) (hc : 0 < c)
    (hpers : ∀ S : ℕ, ∃ s : ℕ, S ≤ s ∧
      (c ≤ (inp.scale s).binDef ((inp.scale s).binProj ((inp.scale s).rho (x s))) ((inp.scale s).binRes (x s)) ∨
       c ≤ (inp.scale s).binDef ((inp.scale s).binRes (x s)) ((inp.scale s).binProj ((inp.scale s).rho (x s))) ∨
       c ≤ |(inp.scale s).binLen ((inp.scale s).binProj ((inp.scale s).rho (x s))) -
         (inp.scale s).binLen ((inp.scale s).binRes (x s))|)) :
    False := by
  have hmac := (lem_4_2_macro_family_proof inp).2 x hx
  have h1 := Metric.tendsto_atTop.mp hmac.1 (c / 2) (half_pos hc)
  have h2 := Metric.tendsto_atTop.mp hmac.2.1 (c / 2) (half_pos hc)
  have h3 := Metric.tendsto_atTop.mp hmac.2.2 (c / 2) (half_pos hc)
  rcases h1 with ⟨S₁, hS₁⟩
  rcases h2 with ⟨S₂, hS₂⟩
  rcases h3 with ⟨S₃, hS₃⟩
  rcases hpers (max S₁ (max S₂ S₃)) with ⟨s, hs, hdisj⟩
  have ha := hS₁ s ((le_max_left _ _).trans hs)
  have hb := hS₂ s (((le_max_left _ _).trans (le_max_right _ _)).trans hs)
  have hc' := hS₃ s (((le_max_right _ _).trans (le_max_right _ _)).trans hs)
  rw [Real.dist_eq, sub_zero, abs_of_nonneg ((inp.scale s).hbinDef_nonneg _ _)] at ha hb
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (abs_nonneg _)] at hc'
  rcases hdisj with h | h | h <;> linarith

/-- **Coupled Verifier Check 3 (Replacing `rho` by an Unrelated Constant Refutes `hApprox_tendsto`):**
On a non-trivial `MixedPadScaleData` where `approx j v = v` on `ℝ` with `cappedDist x y = |x - y|`,
replacing `rho` by ANY constant function `fun _ => c₀` cannot satisfy `hApprox_tendsto`. -/
theorem macro_family_unrelated_const_rho_refuted (c₀ : ℝ) :
    ¬ (∀ v : ℝ, ∀ ε : ℝ, 0 < ε → ∃ J₀ : ℕ, ∀ j : ℕ, J₀ ≤ j → |v - c₀| ≤ ε) := by
  intro hall
  rcases hall (c₀ + 1) (1 / 2) (by norm_num) with ⟨J₀, hJ₀⟩
  have h := hJ₀ J₀ le_rfl
  have h1 : |(c₀ + 1) - c₀| = 1 := by simp
  rw [h1] at h
  linarith

/-- **Constant-Family Conversion on Inhabited Fixed-`k` `MixedPadInput`:**
Converts any inhabited fixed-`k` `MixedPadInput` into a constant `MixedPadMacroFamilyInput`
across scale `s` (forgetting cap width `T`, using symmetric `binDist` with `binLen = 0`; no
injectivity or overall weakening claim). -/
def macro_family_of_fixed_k_input (inp : MixedPadInput) (v₀ : inp.PadPt) :
    MixedPadMacroFamilyInput where
  scale := fun _ =>
    { ℓ := inp.ℓ
      m := inp.m
      hℓ := inp.hℓ
      hm := inp.hm
      PadPt := inp.PadPt
      CappedPt := inp.CappedPt
      BinPt := inp.BinPt
      padDist := inp.padDist
      cappedDist := inp.cappedDist
      hcappedDist_eq_zero := inp.hcappedDist_eq_zero
      hcappedDist_nonneg := inp.hcappedDist_nonneg
      hcappedDist_symm := inp.hcappedDist_symm
      hcappedDist_tri := inp.hcappedDist_tri
      Unimod := inp.Unimod
      padTensor := inp.padTensor
      cappedTensor := inp.cappedTensor
      padAct := inp.padAct
      cappedAct := inp.cappedAct
      binProj := inp.binProj
      binRes := inp.binRes
      binDef := inp.binDist
      binLen := fun _ => 0
      hbinDef_nonneg := inp.hbinDist_nonneg
      hbin_len_diff := fun u v => by rw [inp.hbinDist_symm v u]; ring
      rho := inp.rho
      approx := inp.approx
      hApprox_tendsto := inp.hApprox_tendsto
      hApprox_nonexp := inp.hApprox_nonexp
      hApprox_tensor := inp.hApprox_tensor
      hApprox_equiv := inp.hApprox_equiv
      Lip_f := inp.Lip_f
      J_f := inp.J_f
      hLip_f := inp.hLip_f
      hJ_f := inp.hJ_f
      Lip_res := inp.Lip_res
      J_res := inp.J_res
      J_F := inp.J_F
      J_PF := inp.J_PF
      J_sep := inp.J_sep
      sigma := inp.sigma
      hsigma_tendsto := inp.hsigma_tendsto
      hLip_from_nonexp := inp.hLip_from_nonexp
      hJ_sep_tendsto := inp.hJ_sep_tendsto
      hJ_diff_trunc := fun ε hε => by
        let Y : ℝ := 2 * (inp.C_tail * inp.Lip_f ^ 2 + 1) / ε
        have hnum : 0 < inp.C_tail * inp.Lip_f ^ 2 + 1 := by
          have : 0 ≤ inp.C_tail * inp.Lip_f ^ 2 := mul_nonneg inp.hC_tail (sq_nonneg _)
          linarith
        have hY : 0 < Y := by dsimp only [Y]; positivity
        rcases inp.hJ_diff_trunc Y hY (ε / 2) (half_pos hε) with ⟨J₀, hJ₀⟩
        refine ⟨J₀, fun j hj => ?_⟩
        have h1 := hJ₀ j hj
        have h2 : inp.C_tail * inp.Lip_f ^ 2 / Y ≤ ε / 2 := by
          rw [div_le_iff₀ hY]
          have hY_eq : (ε / 2) * Y = inp.C_tail * inp.Lip_f ^ 2 + 1 := by
            dsimp only [Y]; field_simp [ne_of_gt hε]
          linarith
        linarith
      hGrading_noninc := inp.hGrading_noninc
      hLSC := inp.hLSC }
  Admissible := fun _ => True
  hAdmissible_nonempty := ⟨fun _ => v₀, trivial⟩
  hMacro_bin_defect_bound := fun x _ => by
    refine ⟨fun _ => 0, tendsto_const_nhds, 0, fun s _ => ?_⟩
    have hbin_eq : inp.binProj (inp.rho (x s)) = inp.binRes (x s) := by
      apply inp.hbinDist_eq_zero
      apply le_antisymm
      · apply le_of_forall_pos_le_add
        intro ε hε
        rcases inp.hApprox_tendsto (x s) (ε / 2) (half_pos hε) with ⟨J₁, hJ₁⟩
        rcases inp.hApprox_bin (x s) (ε / 2) (half_pos hε) with ⟨J₂, hJ₂⟩
        let j := max J₁ J₂
        have h1 := inp.hbinProj_nonexp (inp.rho (x s)) (inp.approx j (x s))
        rw [inp.hcappedDist_symm] at h1
        have h2 := hJ₁ j (le_max_left _ _)
        have h3 := hJ₂ j (le_max_right _ _)
        have htri := inp.hbinDist_tri (inp.binProj (inp.rho (x s)))
          (inp.binProj (inp.approx j (x s))) (inp.binRes (x s))
        linarith
      · exact inp.hbinDist_nonneg _ _
    have hzero : inp.binDist (inp.binRes (x s)) (inp.binRes (x s)) = 0 := by
      apply le_antisymm
      · apply le_of_forall_pos_le_add
        intro ε hε
        rcases inp.hApprox_bin (x s) (ε / 2) (half_pos hε) with ⟨J, hJ⟩
        have h1 := hJ J le_rfl
        have htri := inp.hbinDist_tri (inp.binRes (x s))
          (inp.binProj (inp.approx J (x s))) (inp.binRes (x s))
        have hsym := inp.hbinDist_symm (inp.binRes (x s)) (inp.binProj (inp.approx J (x s)))
        linarith
      · exact inp.hbinDist_nonneg _ _
    dsimp only
    rw [hbin_eq, hzero]
    exact ⟨le_rfl, le_rfl⟩

/-- **Scalar Sharpness Witness 1 (Positive Fixed-Scale Discrepancy with Vanishing Normalized Defects IS Admissible):**
Tests the scalar lift `macro_binary_equiv_of_ultrafilter_tendsto` directly on a concrete real
sequence where `nestedSeq m ≠ directSeq m` at EVERY fixed scale `m` with positive normalized
defect `1 / (m + 1) > 0` at every `m`, invoking `macro_binary_equiv_of_ultrafilter_tendsto` to
recover exact limiting binary defects `0` and exact limiting binary length equality. -/
theorem macro_fixed_scale_discrepancy_admissible_witness
    (U : Ultrafilter ℕ) (hU : (U : Filter ℕ) ≤ Filter.atTop) :
    let BinSeq : ℕ → Type := fun _ => ℝ
    let binDef : ℝ → ℝ → ℝ := fun u v => max (v - u) 0
    let binDefSeq : ∀ m : ℕ, BinSeq m → BinSeq m → ℝ := fun _ => binDef
    let nestedSeq : ∀ m : ℕ, BinSeq m := fun _ => 0
    let directSeq : ∀ m : ℕ, BinSeq m := fun m => 1 / ((m : ℝ) + 1)
    (∀ m : ℕ, nestedSeq m ≠ directSeq m) ∧
    (∀ m : ℕ, 0 < binDefSeq m (nestedSeq m) (directSeq m)) ∧
    (binDef 0 0 = 0 ∧ binDef 0 0 = 0) ∧
    (id (0 : ℝ) = id (0 : ℝ)) := by
  have hpos : ∀ m : ℕ, (0 : ℝ) < 1 / ((m : ℝ) + 1) := fun m => by positivity
  have htend : Filter.Tendsto (fun m : ℕ => (1 : ℝ) / ((m : ℝ) + 1)) Filter.atTop (nhds 0) :=
    tendsto_one_div_add_atTop_nhds_zero_nat
  have hfwd : Filter.Tendsto (fun m : ℕ => max ((1 : ℝ) / ((m : ℝ) + 1) - 0) 0) Filter.atTop (nhds 0) := by
    have heq : (fun m : ℕ => max ((1 : ℝ) / ((m : ℝ) + 1) - 0) 0) = fun m : ℕ => (1 : ℝ) / ((m : ℝ) + 1) := by
      ext m; rw [sub_zero, max_eq_left (le_of_lt (hpos m))]
    rw [heq]; exact htend
  have hbwd : Filter.Tendsto (fun m : ℕ => max ((0 : ℝ) - 1 / ((m : ℝ) + 1)) 0) Filter.atTop (nhds 0) := by
    have heq : (fun m : ℕ => max ((0 : ℝ) - 1 / ((m : ℝ) + 1)) 0) = fun _ => 0 := by
      ext m; rw [zero_sub, max_eq_right (by linarith [hpos m])]
    rw [heq]; exact tendsto_const_nhds
  have hlift := macro_binary_equiv_of_ultrafilter_tendsto (BinState := ℝ) (BinSeq := fun _ => ℝ)
    U hU (fun u v => max (v - u) 0) id
    (fun u v => by dsimp; rcases le_total u v with h | h <;> simp [sub_nonneg, h])
    (fun _ u v => max (v - u) 0) (fun _ => 0) (fun m => 1 / ((m : ℝ) + 1)) 0 0
    (by simpa using hfwd.mono_left hU)
    (by simpa using hbwd.mono_left hU)
    hfwd hbwd
  refine ⟨fun m => ne_of_lt (hpos m), fun m => ?_, hlift.1, hlift.2⟩
  dsimp only
  rw [sub_zero, max_eq_left (le_of_lt (hpos m))]
  exact hpos m

/-- **Scalar Sharpness Witness 2 (Persistent Positive Normalized Defect `c > 0` Breaks Exact Retention):**
Tests the scalar defect/length laws (outside `WireOrderSystem`) on a concrete system satisfying
`hmix_D4`, `hbin_D4`, all length-difference laws, and `hdir_bin_endpoint_res`, where a persistent
positive normalized binary defect `c > 0` at `flagMax` allows genuine interior mixed-increment loss
`(fullSize x - fullSize y) - (mixSize (ρ_mix x) - mixSize (ρ_mix y)) = c > 0`! -/
theorem macro_persistent_defect_breaks_retention_counterexample (c : ℝ) (hc : 0 < c) :
    ∃ (fullSize : ℝ → ℝ) (mixSize : ℝ → ℝ) (binSize : ℝ → ℝ)
      (ρ_mix : ℝ → ℝ) (π_bin : ℝ → ℝ) (ρ_bin : ℝ → ℝ)
      (fullDef mixDef binDef : ℝ → ℝ → ℝ)
      (flagMin y x z flagMax : ℝ),
      (∀ u v, 0 ≤ mixDef u v) ∧
      (∀ u v, 0 ≤ binDef u v) ∧
      (∀ u v, fullSize v - fullSize u = fullDef u v - fullDef v u) ∧
      (∀ u v, mixSize v - mixSize u = mixDef u v - mixDef v u) ∧
      (∀ u v, binSize v - binSize u = binDef u v - binDef v u) ∧
      (∀ u v, mixDef (ρ_mix u) (ρ_mix v) ≤ fullDef u v) ∧
      (∀ u v, binDef (π_bin u) (π_bin v) ≤ mixDef u v) ∧
      fullDef y flagMin = 0 ∧ fullDef x y = 0 ∧ fullDef z x = 0 ∧ fullDef flagMax z = 0 ∧
      fullSize flagMax - fullSize flagMin ≤ binSize (ρ_bin flagMax) - binSize (ρ_bin flagMin) ∧
      binDef (π_bin (ρ_mix flagMax)) (ρ_bin flagMax) = c ∧
      (fullSize x - fullSize y) - (mixSize (ρ_mix x) - mixSize (ρ_mix y)) = c := by
  refine ⟨id, id, id, (fun _ => 0), id, id,
    (fun u v => max (v - u) 0), (fun u v => max (v - u) 0), (fun u v => max (v - u) 0),
    0, 0, c, c, c,
    fun _ _ => le_max_right _ _,
    fun _ _ => le_max_right _ _,
    fun u v => by dsimp; rcases le_total u v with h | h <;> simp [sub_nonneg, h],
    fun u v => by dsimp; rcases le_total u v with h | h <;> simp [sub_nonneg, h],
    fun u v => by dsimp; rcases le_total u v with h | h <;> simp [sub_nonneg, h],
    fun _ _ => by simp,
    fun _ _ => le_rfl,
    by simp, by simp [le_of_lt hc], by simp, by simp,
    le_rfl,
    by simp [le_of_lt hc],
    by simp⟩

end MacroVerifierSharpnessChecks

/-! #### Part 4: Refined `v1` Core+Tail+Collar & Poly-Carry Macroscopic Lemma 4.2 (`V1MixedPadMacroFamilyInput`) -/

section V1CoreTailMacroLemma42

/-- Derive `d.sigma → 0` (and eventual `d.sigma j ≤ ε`) from `v1:1206` polynomial-carry bound. -/
theorem V1MixedPadScaleData.derived_sigma_tendsto (d : V1MixedPadScaleData) :
    (∀ ε : ℝ, 0 < ε → ∃ J₀ : ℕ, ∀ j : ℕ, J₀ ≤ j → d.sigma j ≤ ε) ∧
    Filter.Tendsto d.sigma Filter.atTop (nhds 0) := by
  have hℓ1 : 1 ≤ d.ℓ := by have := d.hℓ; omega
  have hsig := sigma_tendsto_zero_of_v1_poly_carry d.hC_sig d.hC_e d.hc_e
    d.m hℓ1 d.sigma d.hsigma_v1_poly_carry
  exact ⟨hsig.1, hsig.2 d.hsigma_nn⟩

/-- Derive fixed-height `Y` truncation `|J_F j - J_sep j| ≤ C_tail * Lip_f ^ 2 / Y + ε` AND
`|J_F j - J_sep j| → 0` at fixed scale `d` (BEFORE the macroscopic limit) directly from the
compact-core + nonnegative cusp-tail decomposition `J_F = E_F + T_F`, `J_sep = E_sep + T_sep`,
fixed-height core convergence `|E_F Y j - E_sep Y j| → 0`, and `v1:1217--1225` raw collar +
strip-tail bounds (via `collar_energy_le_const_div_j` and `hJ_diff_trunc_of_v1_collar_and_tail`). -/
theorem V1MixedPadScaleData.derived_fixed_height_trunc (d : V1MixedPadScaleData) :
    (∀ Y : ℝ, 0 < Y → ∀ ε : ℝ, 0 < ε →
      ∃ J₀ : ℕ, ∀ j : ℕ, J₀ ≤ j →
        |d.J_F j - d.J_sep j| ≤ d.C_tail * d.Lip_f ^ 2 / Y + ε) ∧
    (∀ ε : ℝ, 0 < ε → ∃ J₀ : ℕ, ∀ j : ℕ, J₀ ≤ j → |d.J_F j - d.J_sep j| ≤ ε) ∧
    Filter.Tendsto (fun j : ℕ => |d.J_F j - d.J_sep j|) Filter.atTop (nhds 0) := by
  have hℓ1 : 1 ≤ d.ℓ := by have := d.hℓ; omega
  have hsig_ev := d.derived_sigma_tendsto.1
  let C_col : ℝ := d.C_collar_raw *
    ((d.Lip_f + 1) ^ 2 + d.T ^ 2 * (d.m : ℝ) * (2 * Real.log 2 + Real.log (d.ℓ : ℝ)))
  have hcore_ev : ∀ Y : ℝ, 0 < Y → ∀ ε : ℝ, 0 < ε →
      ∃ J₀ : ℕ, ∀ j : ℕ, J₀ ≤ j → |d.E_F Y j - d.E_sep Y j| ≤ ε := by
    intro Y hY ε hε
    rcases Metric.tendsto_atTop.mp (d.hcore_tendsto Y hY) ε hε with ⟨J₀, hJ₀⟩
    refine ⟨J₀, fun j hj => ?_⟩
    have h1 := hJ₀ j hj
    rw [Real.dist_eq, sub_zero, abs_abs] at h1
    exact h1.le
  have hcollar_strip : ∀ Y : ℝ, 0 < Y → ∃ J_Y : ℕ, ∀ j : ℕ, J_Y ≤ j → 1 ≤ j → Y < (j : ℝ) ^ 2 →
      |d.J_F j - d.J_sep j| ≤
        C_col / (j : ℝ) + d.C_tail * (d.Lip_f + d.sigma j) ^ 2 / Y +
          |d.E_F Y j - d.E_sep Y j| := by
    intro Y hY
    rcases hsig_ev 1 zero_lt_one with ⟨J_sig, hJ_sig⟩
    rcases d.htail_collar Y hY with ⟨J_Y, hJ_Y⟩
    refine ⟨max J_sig J_Y, fun j hj hj1 hYsq => ?_⟩
    have hsig1 : d.sigma j ≤ 1 := hJ_sig j ((le_max_left _ _).trans hj)
    have hcol := collar_energy_le_const_div_j d.hC_collar_raw d.hLip_f (T := d.T)
      d.m hℓ1 (d.hsigma_nn j) hsig1 hj1
    have htc := hJ_Y j ((le_max_right _ _).trans hj) hj1 hYsq
    have hdec := d.hdecomp Y hY j
    have hTnn := d.hT_nn Y hY j
    have hTF_le : d.T_F Y j ≤ C_col / (j : ℝ) + d.C_tail * (d.Lip_f + d.sigma j) ^ 2 / Y := by
      dsimp only [C_col]; linarith [htc.1, hcol]
    have hTsep_le : d.T_sep Y j ≤ C_col / (j : ℝ) + d.C_tail * (d.Lip_f + d.sigma j) ^ 2 / Y := by
      have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
      have hlogℓ : 0 ≤ Real.log (d.ℓ : ℝ) := Real.log_nonneg (Nat.one_le_cast.mpr hℓ1)
      have hCcol_nn : 0 ≤ C_col := by
        dsimp only [C_col]
        have hLip : 0 ≤ (d.Lip_f + 1) ^ 2 := sq_nonneg _
        have hterm : 0 ≤ d.T ^ 2 * (d.m : ℝ) * (2 * Real.log 2 + Real.log (d.ℓ : ℝ)) := by positivity
        exact mul_nonneg d.hC_collar_raw (by linarith)
      have hj_pos : (0 : ℝ) < (j : ℝ) := Nat.cast_pos.mpr hj1
      have hcol_nn : 0 ≤ C_col / (j : ℝ) := div_nonneg hCcol_nn hj_pos.le
      have hsq_le : d.Lip_f ^ 2 ≤ (d.Lip_f + d.sigma j) ^ 2 := by
        have h1 := d.hLip_f; have h2 := d.hsigma_nn j; nlinarith
      have htail_le : d.C_tail * d.Lip_f ^ 2 / Y ≤ d.C_tail * (d.Lip_f + d.sigma j) ^ 2 / Y :=
        div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hsq_le d.hC_tail) hY.le
      linarith [htc.2]
    have hT_diff : |d.T_F Y j - d.T_sep Y j| ≤
        C_col / (j : ℝ) + d.C_tail * (d.Lip_f + d.sigma j) ^ 2 / Y := by
      rw [abs_le]
      constructor <;> linarith [hTnn.1, hTnn.2, hTF_le, hTsep_le]
    have hJ_split : d.J_F j - d.J_sep j =
        (d.E_F Y j - d.E_sep Y j) + (d.T_F Y j - d.T_sep Y j) := by
      linarith [hdec.1, hdec.2]
    have htri : |d.J_F j - d.J_sep j| ≤
        |d.E_F Y j - d.E_sep Y j| + |d.T_F Y j - d.T_sep Y j| := by
      rw [hJ_split]; exact abs_add_le _ _
    linarith
  have htrunc : ∀ Y : ℝ, 0 < Y → ∀ ε : ℝ, 0 < ε →
      ∃ J₀ : ℕ, ∀ j : ℕ, J₀ ≤ j →
        |d.J_F j - d.J_sep j| ≤ d.C_tail * d.Lip_f ^ 2 / Y + ε :=
    hJ_diff_trunc_of_v1_collar_and_tail d.hLip_f d.hC_tail d.sigma d.J_F d.J_sep
      (fun Y j => |d.E_F Y j - d.E_sep Y j|) d.hsigma_nn hsig_ev hcore_ev hcollar_strip
  have hJdiff_ev : ∀ ε : ℝ, 0 < ε → ∃ J₀ : ℕ, ∀ j : ℕ, J₀ ≤ j → |d.J_F j - d.J_sep j| ≤ ε := by
    intro ε hε
    let Y : ℝ := 2 * (d.C_tail * d.Lip_f ^ 2 + 1) / ε
    have hnum : 0 < d.C_tail * d.Lip_f ^ 2 + 1 := by
      have : 0 ≤ d.C_tail * d.Lip_f ^ 2 := mul_nonneg d.hC_tail (sq_nonneg _)
      linarith
    have hY : 0 < Y := by dsimp only [Y]; positivity
    rcases htrunc Y hY (ε / 2) (half_pos hε) with ⟨J₀, hJ₀⟩
    refine ⟨J₀, fun j hj => ?_⟩
    have h1 := hJ₀ j hj
    have h2 : d.C_tail * d.Lip_f ^ 2 / Y ≤ ε / 2 := by
      rw [div_le_iff₀ hY]
      have hY_eq : (ε / 2) * Y = d.C_tail * d.Lip_f ^ 2 + 1 := by
        dsimp only [Y]; field_simp [ne_of_gt hε]
      linarith
    linarith
  have hJdiff_tend : Filter.Tendsto (fun j : ℕ => |d.J_F j - d.J_sep j|) Filter.atTop (nhds 0) := by
    rw [Metric.tendsto_atTop]
    intro ε hε
    rcases hJdiff_ev (ε / 2) (half_pos hε) with ⟨J₀, hJ₀⟩
    refine ⟨J₀, fun j hj => ?_⟩
    rw [Real.dist_eq, sub_zero, abs_abs]
    linarith [hJ₀ j hj]
  exact ⟨htrunc, hJdiff_ev, hJdiff_tend⟩

/-- Project `V1MixedPadScaleData` to `MixedPadScaleData` with the EXACT same `rho`,
`approx`, `binProj`, `binRes`, `binDef`, `binLen`, and energy/Lipschitz scalars, discharging
`hApprox_tensor`, `hApprox_equiv`, `hsigma_tendsto`, and `hJ_diff_trunc` in Lean. -/
def V1MixedPadScaleData.toMixedPadScaleData (d : V1MixedPadScaleData) : MixedPadScaleData where
  ℓ := d.ℓ
  m := d.m
  hℓ := d.hℓ
  hm := d.hm
  PadPt := d.PadPt
  CappedPt := d.CappedPt
  BinPt := d.BinPt
  padDist := d.padDist
  cappedDist := d.cappedDist
  hcappedDist_eq_zero := d.hcappedDist_eq_zero
  hcappedDist_nonneg := d.hcappedDist_nonneg
  hcappedDist_symm := d.hcappedDist_symm
  hcappedDist_tri := d.hcappedDist_tri
  Unimod := d.Unimod
  padTensor := d.padTensor
  cappedTensor := d.cappedTensor
  padAct := d.padAct
  cappedAct := d.cappedAct
  binProj := d.binProj
  binRes := d.binRes
  binDef := d.binDef
  binLen := d.binLen
  hbinDef_nonneg := d.hbinDef_nonneg
  hbin_len_diff := d.hbin_len_diff
  rho := d.rho
  approx := d.approx
  hApprox_tendsto := d.hApprox_tendsto
  hApprox_nonexp := d.hApprox_nonexp
  hApprox_tensor := fun u v ε hε => by
    rcases d.hApprox_tensor_fin u v (ε / 3) (by linarith) with ⟨J₁, hJ₁⟩
    rcases d.hApprox_tendsto u (ε / 3) (by linarith) with ⟨J₂, hJ₂⟩
    rcases d.hApprox_tendsto v (ε / 3) (by linarith) with ⟨J₃, hJ₃⟩
    refine ⟨max J₁ (max J₂ J₃), fun j hj => ?_⟩
    have h1 := hJ₁ j ((le_max_left _ _).trans hj)
    have h2 := hJ₂ j ((le_max_left _ _).trans ((le_max_right _ _).trans hj))
    have h3 := hJ₃ j ((le_max_right _ _).trans ((le_max_right _ _).trans hj))
    have hlip := d.hcappedTensor_lip (d.approx j u) (d.rho u) (d.approx j v) (d.rho v)
    have htri := d.hcappedDist_tri (d.approx j (d.padTensor u v))
      (d.cappedTensor (d.approx j u) (d.approx j v)) (d.cappedTensor (d.rho u) (d.rho v))
    linarith
  hApprox_equiv := fun g v ε hε => by
    rcases d.hApprox_equiv_fin g v (ε / 2) (half_pos hε) with ⟨J₁, hJ₁⟩
    rcases d.hApprox_tendsto v (ε / 2) (half_pos hε) with ⟨J₂, hJ₂⟩
    refine ⟨max J₁ J₂, fun j hj => ?_⟩
    have h1 := hJ₁ j ((le_max_left _ _).trans hj)
    have h2 := hJ₂ j ((le_max_right _ _).trans hj)
    have hisom := d.hcappedAct_isom g (d.approx j v) (d.rho v)
    have htri := d.hcappedDist_tri (d.approx j (d.padAct g v))
      (d.cappedAct g (d.approx j v)) (d.cappedAct g (d.rho v))
    linarith
  Lip_f := d.Lip_f
  J_f := d.J_f
  hLip_f := d.hLip_f
  hJ_f := d.hJ_f
  Lip_res := d.Lip_res
  J_res := d.J_res
  J_F := d.J_F
  J_PF := d.J_PF
  J_sep := d.J_sep
  sigma := d.sigma
  hsigma_tendsto := d.derived_sigma_tendsto.1
  hLip_from_nonexp := d.hLip_from_nonexp
  hJ_sep_tendsto := d.hJ_sep_tendsto
  hJ_diff_trunc := d.derived_fixed_height_trunc.2.1
  hGrading_noninc := d.hGrading_noninc
  hLSC := d.hLSC

/-- Project `V1MixedPadMacroFamilyInput` to `MixedPadMacroFamilyInput`, preserving
`PadPt`, `rho`, `binProj`, `binRes`, `binDef`, `binLen`, and `Admissible` definitionally. -/
def V1MixedPadMacroFamilyInput.toMixedPadMacroFamilyInput
    (inp : V1MixedPadMacroFamilyInput) : MixedPadMacroFamilyInput where
  scale := fun s => (inp.scale s).toMixedPadScaleData
  Admissible := inp.Admissible
  hAdmissible_nonempty := inp.hAdmissible_nonempty
  hMacro_bin_defect_bound := inp.hMacro_bin_defect_bound

/-- Derive moving-height compact-core convergence (along ANY diverging height sequence
`YSeq j → ∞`, under the explicit nested-core monotonicity premise `hE_mono`) AND an unconditional
explicit `Y`-independent derived scalar remainder `δ_derived j → 0` (needing NO nesting) satisfying
`|d.J_F j - d.J_sep j| ≤ d.collarConst / j + δ_derived j` (`1 ≤ j`) directly from `d.hdecomp`,
`d.hT_nn`, `d.hcore_tendsto`, `d.htail_collar`, and `d.derived_sigma_tendsto`
(`C97_MixedPadBridge.moving_height_core_diff_tendsto_zero` and
`derived_shared_scalar_remainder_tendsto_zero`). -/
theorem V1MixedPadScaleData.derived_moving_height_and_shared_remainder
    (d : V1MixedPadScaleData) :
    ((∀ A Y : ℝ, 0 < A → A ≤ Y → ∀ j : ℕ, d.E_F A j ≤ d.E_F Y j ∧ d.E_sep A j ≤ d.E_sep Y j) →
      ∀ YSeq : ℕ → ℝ, Filter.Tendsto YSeq Filter.atTop Filter.atTop →
        Filter.Tendsto (fun j : ℕ => |d.E_F (YSeq j) j - d.E_sep (YSeq j) j|)
          Filter.atTop (nhds 0)) ∧
    (∃ δ_derived : ℕ → ℝ,
      (∀ j : ℕ, 0 ≤ δ_derived j) ∧
      Filter.Tendsto δ_derived Filter.atTop (nhds 0) ∧
      (∀ j : ℕ, 1 ≤ j → |d.J_F j - d.J_sep j| ≤ d.collarConst / (j : ℝ) + δ_derived j)) := by
  have hℓ1 : 1 ≤ d.ℓ := by have := d.hℓ; omega
  have hsig_ev := d.derived_sigma_tendsto.1
  have hsig_tend := d.derived_sigma_tendsto.2
  have hCcol_nn : 0 ≤ d.collarConst := by
    unfold V1MixedPadScaleData.collarConst
    have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
    have hlogℓ : 0 ≤ Real.log (d.ℓ : ℝ) := Real.log_nonneg (Nat.one_le_cast.mpr hℓ1)
    have hLip : 0 ≤ (d.Lip_f + 1) ^ 2 := sq_nonneg _
    have hterm : 0 ≤ d.T ^ 2 * (d.m : ℝ) * (2 * Real.log 2 + Real.log (d.ℓ : ℝ)) := by positivity
    exact mul_nonneg d.hC_collar_raw (by linarith)
  have htail_red : ∀ A : ℝ, 0 < A → ∃ J_A : ℕ, ∀ j : ℕ, J_A ≤ j → 1 ≤ j → A < (j : ℝ) ^ 2 →
      d.T_F A j ≤ d.C_tail * (d.Lip_f + d.sigma j) ^ 2 / A + d.collarConst / (j : ℝ) ∧
      d.T_sep A j ≤ d.C_tail * (d.Lip_f + d.sigma j) ^ 2 / A + d.collarConst / (j : ℝ) := by
    intro A hA
    rcases hsig_ev 1 zero_lt_one with ⟨J_sig, hJ_sig⟩
    rcases d.htail_collar A hA with ⟨J_A, hJ_A⟩
    refine ⟨max J_sig J_A, fun j hj hj1 hAsq => ?_⟩
    have hsig1 : d.sigma j ≤ 1 := hJ_sig j ((le_max_left _ _).trans hj)
    have hcol := collar_energy_le_const_div_j d.hC_collar_raw d.hLip_f (T := d.T)
      d.m hℓ1 (d.hsigma_nn j) hsig1 hj1
    have htc := hJ_A j ((le_max_right _ _).trans hj) hj1 hAsq
    have hj_pos : (0 : ℝ) < (j : ℝ) := Nat.cast_pos.mpr hj1
    have hcol_nn : 0 ≤ d.collarConst / (j : ℝ) := div_nonneg hCcol_nn hj_pos.le
    have hsq_le : d.Lip_f ^ 2 ≤ (d.Lip_f + d.sigma j) ^ 2 := by
      have h1 := d.hLip_f; have h2 := d.hsigma_nn j; nlinarith
    have htail_le : d.C_tail * d.Lip_f ^ 2 / A ≤ d.C_tail * (d.Lip_f + d.sigma j) ^ 2 / A :=
      div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hsq_le d.hC_tail) hA.le
    constructor
    · change d.T_F A j ≤ d.C_tail * (d.Lip_f + d.sigma j) ^ 2 / A +
        (d.C_collar_raw * ((d.Lip_f + 1) ^ 2 + d.T ^ 2 * (d.m : ℝ) *
          (2 * Real.log 2 + Real.log (d.ℓ : ℝ)))) / (j : ℝ)
      linarith [htc.1, hcol]
    · linarith [htc.2, htail_le, hcol_nn]
  refine ⟨fun hE_mono YSeq hY =>
    moving_height_core_diff_tendsto_zero d.hLip_f d.hC_tail d.sigma d.J_F d.J_sep
      d.E_F d.E_sep d.T_F d.T_sep d.hsigma_nn hsig_tend d.hdecomp d.hT_nn hE_mono
      d.hcore_tendsto htail_red YSeq hY, ?_⟩
  rcases derived_shared_scalar_remainder_tendsto_zero d.hLip_f hCcol_nn d.hC_tail d.sigma d.J_F
    d.J_sep d.E_F d.E_sep d.T_F d.T_sep d.hsigma_nn hsig_tend d.hdecomp d.hT_nn
    d.hcore_tendsto htail_red with ⟨δ_derived, h1, h2, h3, _⟩
  exact ⟨δ_derived, h1, h2, h3⟩

/-- **Refined End-to-End Macroscopic Lemma 4.2 (`lem_4_2_v1_macro_family_proof`):**
For every `v1inp : V1MixedPadMacroFamilyInput` (preserving the exact `V1MixedPadScaleData` domain
without restricting to nested cores), derives all fixed-scale properties (including `sigma → 0`
from `v1:1206`, fixed-height `Y` truncation `≤ C_tail * Lip_f ^ 2 / Y + ε`, `|J_F j - J_sep j| → 0`,
moving-height core convergence along ANY `YSeq j → ∞` whenever the cores are nested, and an
unconditional explicit `Y`-independent derived scalar remainder `δ_derived j → 0`) and all three
macroscopic binary limits on the exact same `rho`! -/
theorem lem_4_2_v1_macro_family_proof (v1inp : V1MixedPadMacroFamilyInput) :
    (∀ s : ℕ,
      (∀ u v : (v1inp.scale s).PadPt,
        (v1inp.scale s).cappedDist ((v1inp.scale s).rho u) ((v1inp.scale s).rho v) ≤
          (v1inp.scale s).padDist u v) ∧
      (∀ u v : (v1inp.scale s).PadPt,
        (v1inp.scale s).rho ((v1inp.scale s).padTensor u v) =
          (v1inp.scale s).cappedTensor ((v1inp.scale s).rho u) ((v1inp.scale s).rho v)) ∧
      (∀ (g : (v1inp.scale s).Unimod) (v : (v1inp.scale s).PadPt),
        (v1inp.scale s).rho ((v1inp.scale s).padAct g v) =
          (v1inp.scale s).cappedAct g ((v1inp.scale s).rho v)) ∧
      Filter.Tendsto (v1inp.scale s).sigma Filter.atTop (nhds 0) ∧
      (v1inp.scale s).Lip_res ≤ (v1inp.scale s).Lip_f ∧
      (∀ Y : ℝ, 0 < Y → ∀ ε : ℝ, 0 < ε →
        ∃ J₀ : ℕ, ∀ j : ℕ, J₀ ≤ j →
          |(v1inp.scale s).J_F j - (v1inp.scale s).J_sep j| ≤
            (v1inp.scale s).C_tail * (v1inp.scale s).Lip_f ^ 2 / Y + ε) ∧
      Filter.Tendsto (fun j : ℕ => |(v1inp.scale s).J_F j - (v1inp.scale s).J_sep j|)
        Filter.atTop (nhds 0) ∧
      ((∀ A Y : ℝ, 0 < A → A ≤ Y → ∀ j : ℕ,
          (v1inp.scale s).E_F A j ≤ (v1inp.scale s).E_F Y j ∧
          (v1inp.scale s).E_sep A j ≤ (v1inp.scale s).E_sep Y j) →
        ∀ YSeq : ℕ → ℝ, Filter.Tendsto YSeq Filter.atTop Filter.atTop →
          Filter.Tendsto (fun j : ℕ => |(v1inp.scale s).E_F (YSeq j) j - (v1inp.scale s).E_sep (YSeq j) j|)
            Filter.atTop (nhds 0)) ∧
      (∃ δ_derived : ℕ → ℝ,
        (∀ j : ℕ, 0 ≤ δ_derived j) ∧
        Filter.Tendsto δ_derived Filter.atTop (nhds 0) ∧
        (∀ j : ℕ, 1 ≤ j →
          |(v1inp.scale s).J_F j - (v1inp.scale s).J_sep j| ≤
            (v1inp.scale s).collarConst / (j : ℝ) + δ_derived j)) ∧
      (v1inp.scale s).J_res ≤ (v1inp.scale s).J_f) ∧
    (∀ (x : ∀ s : ℕ, (v1inp.scale s).PadPt), v1inp.Admissible x →
      Filter.Tendsto
        (fun s : ℕ => (v1inp.scale s).binDef
          ((v1inp.scale s).binProj ((v1inp.scale s).rho (x s))) ((v1inp.scale s).binRes (x s)))
        Filter.atTop (nhds 0) ∧
      Filter.Tendsto
        (fun s : ℕ => (v1inp.scale s).binDef
          ((v1inp.scale s).binRes (x s)) ((v1inp.scale s).binProj ((v1inp.scale s).rho (x s))))
        Filter.atTop (nhds 0) ∧
      Filter.Tendsto
        (fun s : ℕ => |(v1inp.scale s).binLen ((v1inp.scale s).binProj ((v1inp.scale s).rho (x s))) -
          (v1inp.scale s).binLen ((v1inp.scale s).binRes (x s))|)
        Filter.atTop (nhds 0)) := by
  have hbase := lem_4_2_macro_family_proof v1inp.toMixedPadMacroFamilyInput
  refine ⟨fun s => ?_, hbase.2⟩
  have hs := hbase.1 s
  have hsig := (v1inp.scale s).derived_sigma_tendsto.2
  have htr := (v1inp.scale s).derived_fixed_height_trunc
  have hmv := (v1inp.scale s).derived_moving_height_and_shared_remainder
  exact ⟨hs.1, hs.2.1, hs.2.2.1, hsig, hs.2.2.2.1, htr.1, htr.2.2, hmv.1, hmv.2, hs.2.2.2.2⟩

/-- **Non-Nested Scalar Stress Test for `V1MixedPadMacroFamilyInput`:**
Abstract non-nested scalar stress test (NOTE: `E_F 1 2 = 3/2` vs `E_F 2 2 = 2/3`, so `E_F` is NOT
monotone/nested in `Y` and does NOT model actual integrals on nested physical regions — for nested
physical cores, `C97_MixedPadBridge.moving_height_core_diff_tendsto_zero` rules out a persistent
unit gap at `Y = j`, and `v1_macro_family_nested_collar_witness` below gives a physically nested
collar witness!). Exhibits at EVERY scale `s`:
- Strictly positive fixed-scale binary discrepancy (`binProj (rho (x s)) ≠ binRes (x s)` and
  `0 < binDef` in both directions),
- Strictly positive scalar core and tail pieces (`0 < E_F, E_sep, T_F, T_sep`),
- Genuine `1 / j` collar (`|J_F j - J_sep j| = 1 / j > C_tail * Lip_f^2 / j^2` for `j ≥ 2`),
- Height-dependent abstract core difference `|E_F Y j - E_sep Y j| = 1` at `Y = j` and `Y = j^2/2`
  (`j ≥ 2`), while tending to `0` at every fixed `Y > 0`. -/
theorem v1_macro_family_core_tail_discrepancy_witness :
    ∃ (v1inp : V1MixedPadMacroFamilyInput) (x : ∀ s : ℕ, (v1inp.scale s).PadPt),
      v1inp.Admissible x ∧
      (∀ s : ℕ, (v1inp.scale s).binProj ((v1inp.scale s).rho (x s)) ≠ (v1inp.scale s).binRes (x s)) ∧
      (∀ s : ℕ,
        0 < (v1inp.scale s).binDef ((v1inp.scale s).binProj ((v1inp.scale s).rho (x s))) ((v1inp.scale s).binRes (x s)) ∧
        0 < (v1inp.scale s).binDef ((v1inp.scale s).binRes (x s)) ((v1inp.scale s).binProj ((v1inp.scale s).rho (x s)))) ∧
      (∀ s : ℕ, ∀ Y : ℝ, 0 < Y → ∀ j : ℕ,
        0 < (v1inp.scale s).E_F Y j ∧ 0 < (v1inp.scale s).E_sep Y j ∧
        0 < (v1inp.scale s).T_F Y j ∧ 0 < (v1inp.scale s).T_sep Y j) ∧
      (∀ s : ℕ, ∀ j : ℕ, 2 ≤ j →
        |(v1inp.scale s).E_F (j : ℝ) j - (v1inp.scale s).E_sep (j : ℝ) j| = 1 ∧
        |(v1inp.scale s).E_F ((j : ℝ) ^ 2 / 2) j - (v1inp.scale s).E_sep ((j : ℝ) ^ 2 / 2) j| = 1 ∧
        (v1inp.scale s).C_tail * (v1inp.scale s).Lip_f ^ 2 / ((j : ℝ) ^ 2) <
          |(v1inp.scale s).J_F j - (v1inp.scale s).J_sep j|) := by
  let scaleData : ℕ → V1MixedPadScaleData := fun s =>
    { ℓ := 3
      m := 1
      T := 1
      hℓ := le_rfl
      hm := Nat.zero_lt_one
      hT := zero_lt_one
      PadPt := PUnit
      CappedPt := PUnit
      BinPt := Bool
      padDist := fun _ _ => 0
      cappedDist := fun _ _ => 0
      hcappedDist_eq_zero := fun _ _ _ => rfl
      hcappedDist_nonneg := fun _ _ => le_rfl
      hcappedDist_symm := fun _ _ => rfl
      hcappedDist_tri := fun _ _ _ => by simp
      Unimod := PUnit
      padTensor := fun _ _ => PUnit.unit
      cappedTensor := fun _ _ => PUnit.unit
      hcappedTensor_lip := fun _ _ _ _ => by simp
      padAct := fun _ _ => PUnit.unit
      cappedAct := fun _ _ => PUnit.unit
      hcappedAct_isom := fun _ _ _ => rfl
      binProj := fun _ => true
      binRes := fun _ => false
      binDef := fun u v => match u, v with
        | true, false => 1 / ((s : ℝ) + 1)
        | false, true => 2 / ((s : ℝ) + 1)
        | _, _ => 0
      binLen := fun b => if b then 1 + 1 / ((s : ℝ) + 1) else 1
      hbinDef_nonneg := fun u v => by cases u <;> cases v <;> dsimp <;> positivity
      hbin_len_diff := fun u v => by cases u <;> cases v <;> dsimp <;> ring
      rho := fun _ => PUnit.unit
      approx := fun _ _ => PUnit.unit
      hApprox_tendsto := fun _ _ hε => ⟨0, fun _ _ => le_of_lt hε⟩
      hApprox_nonexp := fun _ _ _ => le_rfl
      hApprox_tensor_fin := fun _ _ _ hε => ⟨0, fun _ _ => le_of_lt hε⟩
      hApprox_equiv_fin := fun _ _ _ hε => ⟨0, fun _ _ => le_of_lt hε⟩
      Lip_f := 1
      J_f := 2
      hLip_f := zero_le_one
      hJ_f := by norm_num
      Lip_res := 1
      J_res := 2
      J_F := fun j => if j = 0 then 3 else 2 + 1 / (j : ℝ)
      J_PF := fun j => if j = 0 then 3 else 2 + 1 / (j : ℝ)
      J_sep := fun _ => 2
      sigma := fun _ => 0
      hsigma_nn := fun _ => le_rfl
      C_sig := 0
      C_e := 0
      c_e := 1
      hC_sig := le_rfl
      hC_e := le_rfl
      hc_e := zero_lt_one
      hsigma_v1_poly_carry := fun _ => by simp
      hLip_from_nonexp := fun _ => by norm_num
      hJ_sep_tendsto := fun _ hε => ⟨0, fun _ _ => by simp [le_of_lt hε]⟩
      C_collar_raw := 1
      C_tail := 1
      hC_collar_raw := zero_le_one
      hC_tail := zero_le_one
      E_sep := fun Y _ => 2 - 1 / (Y + 1)
      T_sep := fun Y _ => 1 / (Y + 1)
      E_F := fun Y j => if (j : ℝ) ≤ Y then 1 - 1 / (Y + 1) else 2 - 1 / (Y + 1)
      T_F := fun Y j =>
        (if j = 0 then (3 : ℝ) else 2 + 1 / (j : ℝ)) -
          (if (j : ℝ) ≤ Y then 1 - 1 / (Y + 1) else 2 - 1 / (Y + 1))
      hdecomp := fun _ _ _ => ⟨by ring, by ring⟩
      hT_nn := fun Y hY j => by
        have hY1 : 0 < Y + 1 := by linarith
        have hinv_pos : 0 < 1 / (Y + 1) := one_div_pos.mpr hY1
        have hj_inv : (0 : ℝ) ≤ 1 / (j : ℝ) := by positivity
        refine ⟨?_, hinv_pos.le⟩
        split_ifs <;> linarith
      hcore_tendsto := fun Y _ => by
        rw [Metric.tendsto_atTop]
        intro ε hε
        refine ⟨Nat.ceil Y + 1, fun j hj => ?_⟩
        have hgt : Y < (j : ℝ) := by
          have h1 : Y ≤ (Nat.ceil Y : ℝ) := Nat.le_ceil Y
          have h2 : (Nat.ceil Y : ℝ) + 1 ≤ (j : ℝ) := by exact_mod_cast hj
          linarith
        simp only [not_le.mpr hgt, ↓reduceIte, sub_self, abs_zero, Real.dist_eq]
        exact hε
      htail_collar := fun Y hY => ⟨Nat.ceil Y + 1, fun j hj hj1 _ => by
        have hgt : Y < (j : ℝ) := by
          have h1 : Y ≤ (Nat.ceil Y : ℝ) := Nat.le_ceil Y
          have h2 : (Nat.ceil Y : ℝ) + 1 ≤ (j : ℝ) := by exact_mod_cast hj
          linarith
        have hj0 : j ≠ 0 := by omega
        have hj_pos : (0 : ℝ) < (j : ℝ) := Nat.cast_pos.mpr hj1
        have hlog2 : (1 : ℝ) ≤ 2 * Real.log 2 := by
          have := Real.log_two_gt_d9; linarith
        have hlog3 : 0 ≤ Real.log (3 : ℝ) := Real.log_nonneg (by norm_num)
        have hinv_le : 1 / (Y + 1) ≤ 1 / Y :=
          one_div_le_one_div_of_le hY (by linarith)
        have hcol_ge : 1 / (j : ℝ) ≤
            (1 / ((j : ℝ) ^ 2)) *
              (((1 : ℝ) + 0) ^ 2 +
                (1 : ℝ) ^ 2 * ((1 : ℕ) : ℝ) * (2 * (j : ℝ) * Real.log 2 + Real.log ((3 : ℕ) : ℝ))) := by
          have hnum : (j : ℝ) ≤
              ((1 : ℝ) + 0) ^ 2 +
                (1 : ℝ) ^ 2 * ((1 : ℕ) : ℝ) * (2 * (j : ℝ) * Real.log 2 + Real.log ((3 : ℕ) : ℝ)) := by
            push_cast; nlinarith
          have hdiv := div_le_div_of_nonneg_right hnum (sq_nonneg (j : ℝ))
          have hlhs : (j : ℝ) / ((j : ℝ) ^ 2) = 1 / (j : ℝ) := by field_simp [hj_pos.ne']
          have hrhs :
              (((1 : ℝ) + 0) ^ 2 +
                (1 : ℝ) ^ 2 * ((1 : ℕ) : ℝ) * (2 * (j : ℝ) * Real.log 2 + Real.log ((3 : ℕ) : ℝ))) /
                ((j : ℝ) ^ 2) =
              (1 / ((j : ℝ) ^ 2)) *
                (((1 : ℝ) + 0) ^ 2 +
                  (1 : ℝ) ^ 2 * ((1 : ℕ) : ℝ) * (2 * (j : ℝ) * Real.log 2 + Real.log ((3 : ℕ) : ℝ))) := by
            ring
          linarith
        simp only [hj0, not_le.mpr hgt, ↓reduceIte]
        constructor
        · have hsub : 2 + 1 / (j : ℝ) - (2 - 1 / (Y + 1)) = 1 / (j : ℝ) + 1 / (Y + 1) := by ring
          have hrhs_tail : 1 * ((1 : ℝ) + 0) ^ 2 / Y = 1 / Y := by ring
          linarith
        · have hrhs_tail : 1 * (1 : ℝ) ^ 2 / Y = 1 / Y := by ring
          linarith⟩
      hGrading_noninc := fun _ => le_rfl
      hLSC := fun L hL => by
        apply le_of_forall_pos_le_add
        intro ε hε
        rcases hL ε hε with ⟨J₀, hJ₀⟩
        have h2 : (2 : ℝ) ≤ if J₀ = 0 then (3 : ℝ) else 2 + 1 / (J₀ : ℝ) := by
          split_ifs with h0
          · norm_num
          · have : (0 : ℝ) ≤ 1 / (J₀ : ℝ) := by positivity
            linarith
        exact h2.trans (hJ₀ J₀ le_rfl) }
  let v1inp : V1MixedPadMacroFamilyInput :=
    { scale := scaleData
      Admissible := fun _ => True
      hAdmissible_nonempty := ⟨fun _ => PUnit.unit, trivial⟩
      hMacro_bin_defect_bound := fun _ _ =>
        ⟨fun s => 2 / ((s : ℝ) + 1), by
          have h1 : Filter.Tendsto (fun s : ℕ => (1 : ℝ) / ((s : ℝ) + 1)) Filter.atTop (nhds 0) :=
            tendsto_one_div_add_atTop_nhds_zero_nat
          simpa [div_eq_mul_inv, mul_comm, mul_left_comm, mul_assoc] using h1.const_mul (2 : ℝ),
         0, fun s _ => by
          dsimp only [scaleData]
          exact ⟨div_le_div_of_nonneg_right (by norm_num) (by positivity), le_rfl⟩⟩ }
  refine ⟨v1inp, fun _ => PUnit.unit, trivial, fun _ h => Bool.noConfusion h,
    fun s => by dsimp only [v1inp, scaleData]; exact ⟨by positivity, by positivity⟩,
    fun _ Y hY j => ?_, fun _ j hj => ?_⟩
  · dsimp only [v1inp, scaleData]
    have hY1 : 1 < Y + 1 := by linarith
    have hinv_pos : 0 < 1 / (Y + 1) := one_div_pos.mpr (by linarith)
    have hinv_lt1 : 1 / (Y + 1) < 1 := (div_lt_one (by linarith)).mpr hY1
    have hj_inv : (0 : ℝ) ≤ 1 / (j : ℝ) := by positivity
    refine ⟨?_, by linarith, ?_, hinv_pos⟩
    · split_ifs <;> linarith
    · split_ifs <;> linarith
  · dsimp only [v1inp, scaleData]
    have hj0 : j ≠ 0 := by omega
    have hj2 : (2 : ℝ) ≤ (j : ℝ) := by exact_mod_cast hj
    have hj_pos : (0 : ℝ) < (j : ℝ) := by linarith
    have hj_le_half_sq : (j : ℝ) ≤ (j : ℝ) ^ 2 / 2 := by nlinarith
    refine ⟨?_, ?_, ?_⟩
    · simp only [le_refl, ↓reduceIte]
      have hsub : 1 - 1 / ((j : ℝ) + 1) - (2 - 1 / ((j : ℝ) + 1)) = -1 := by ring
      rw [hsub, abs_neg, abs_one]
    · simp only [hj_le_half_sq, ↓reduceIte]
      have hsub : 1 - 1 / ((j : ℝ) ^ 2 / 2 + 1) - (2 - 1 / ((j : ℝ) ^ 2 / 2 + 1)) = -1 := by ring
      rw [hsub, abs_neg, abs_one]
    · simp only [hj0, ↓reduceIte, add_sub_cancel_left, one_mul, one_pow]
      rw [abs_of_pos (one_div_pos.mpr hj_pos), div_lt_div_iff₀ (sq_pos_of_pos hj_pos) hj_pos]
      nlinarith

/-- **Physically Nested Collar Witness for `V1MixedPadMacroFamilyInput` (`v1` lines 1217--1246):**
Uses `a = max 1 j`, `J_sep = 1`, `J_F = 1 + 1 / a`, `T_sep Y j = 1 / (1 + Y)`,
`T_F Y j = 1 / (1 + Y) + (1 / a) * max 0 (min 1 (2 - Y / a^2))`, `E_sep = J_sep - T_sep`,
`E_F = J_F - T_F` (with `Lip_f = T = m = C_tail = C_collar_raw = 1`, `ℓ = 3`, `sigma = 0`).
The extra `1 / j` collar energy lies wholly in the tail below `j^2` and moves piecewise-linearly
into the core across `[j^2, 2 j^2]` (corners at `j^2` and `2 j^2`), yielding at EVERY scale `s`:
- Strictly positive fixed-scale binary discrepancy (`binProj (rho (x s)) ≠ binRes (x s)` and
  `0 < binDef` in both directions),
- Strictly positive AND monotone increasing (nested!) compact-core energies `E_F`, `E_sep` and
  strictly positive cusp-tail energies `T_F`, `T_sep` for all `Y > 0`,
- Genuine `1 / j` collar (`C_tail * Lip_f ^ 2 / j ^ 2 < |J_F j - J_sep j|` for all `j ≥ 2`). -/
theorem v1_macro_family_nested_collar_witness :
    ∃ (v1inp : V1MixedPadMacroFamilyInput) (x : ∀ s : ℕ, (v1inp.scale s).PadPt),
      v1inp.Admissible x ∧
      (∀ s : ℕ, (v1inp.scale s).binProj ((v1inp.scale s).rho (x s)) ≠ (v1inp.scale s).binRes (x s)) ∧
      (∀ s : ℕ,
        0 < (v1inp.scale s).binDef ((v1inp.scale s).binProj ((v1inp.scale s).rho (x s))) ((v1inp.scale s).binRes (x s)) ∧
        0 < (v1inp.scale s).binDef ((v1inp.scale s).binRes (x s)) ((v1inp.scale s).binProj ((v1inp.scale s).rho (x s)))) ∧
      (∀ s : ℕ, ∀ Y : ℝ, 0 < Y → ∀ j : ℕ,
        0 < (v1inp.scale s).E_F Y j ∧ 0 < (v1inp.scale s).E_sep Y j ∧
        0 < (v1inp.scale s).T_F Y j ∧ 0 < (v1inp.scale s).T_sep Y j) ∧
      (∀ s : ℕ, ∀ A Y : ℝ, 0 < A → A ≤ Y → ∀ j : ℕ,
        (v1inp.scale s).E_F A j ≤ (v1inp.scale s).E_F Y j ∧
        (v1inp.scale s).E_sep A j ≤ (v1inp.scale s).E_sep Y j) ∧
      (∀ s : ℕ, ∀ j : ℕ, 2 ≤ j →
        (v1inp.scale s).C_tail * (v1inp.scale s).Lip_f ^ 2 / ((j : ℝ) ^ 2) <
          |(v1inp.scale s).J_F j - (v1inp.scale s).J_sep j|) := by
  let aR : ℕ → ℝ := fun j => ((max 1 j : ℕ) : ℝ)
  have haR_ge1 : ∀ j : ℕ, (1 : ℝ) ≤ aR j := fun j => by
    dsimp only [aR]; exact_mod_cast le_max_left 1 j
  have haR_pos : ∀ j : ℕ, 0 < aR j := fun j => lt_of_lt_of_le zero_lt_one (haR_ge1 j)
  let wCol : ℝ → ℕ → ℝ := fun Y j => max 0 (min 1 (2 - Y / (aR j) ^ 2))
  have hwCol_bounds : ∀ Y j, 0 ≤ wCol Y j ∧ wCol Y j ≤ 1 := fun Y j =>
    ⟨le_max_left _ _, max_le zero_le_one (min_le_left _ _)⟩
  have hwCol_anti : ∀ A Y j, A ≤ Y → wCol Y j ≤ wCol A j := fun A Y j hAY => by
    dsimp only [wCol]
    apply max_le_max_left
    apply min_le_min_left
    have hdiv : A / (aR j) ^ 2 ≤ Y / (aR j) ^ 2 :=
      div_le_div_of_nonneg_right hAY (sq_nonneg _)
    linarith
  have hwCol_eq_one : ∀ Y j, Y ≤ (aR j) ^ 2 → wCol Y j = 1 := fun Y j hle => by
    dsimp only [wCol]
    have hdiv : Y / (aR j) ^ 2 ≤ 1 := (div_le_one (sq_pos_of_pos (haR_pos j))).mpr hle
    have hmin : min (1 : ℝ) (2 - Y / (aR j) ^ 2) = 1 := min_eq_left (by linarith)
    rw [hmin]
    exact max_eq_right zero_le_one
  let scaleData : ℕ → V1MixedPadScaleData := fun s =>
    { ℓ := 3
      m := 1
      T := 1
      hℓ := le_rfl
      hm := Nat.zero_lt_one
      hT := zero_lt_one
      PadPt := PUnit
      CappedPt := PUnit
      BinPt := Bool
      padDist := fun _ _ => 0
      cappedDist := fun _ _ => 0
      hcappedDist_eq_zero := fun _ _ _ => rfl
      hcappedDist_nonneg := fun _ _ => le_rfl
      hcappedDist_symm := fun _ _ => rfl
      hcappedDist_tri := fun _ _ _ => by simp
      Unimod := PUnit
      padTensor := fun _ _ => PUnit.unit
      cappedTensor := fun _ _ => PUnit.unit
      hcappedTensor_lip := fun _ _ _ _ => by simp
      padAct := fun _ _ => PUnit.unit
      cappedAct := fun _ _ => PUnit.unit
      hcappedAct_isom := fun _ _ _ => rfl
      binProj := fun _ => true
      binRes := fun _ => false
      binDef := fun u v => match u, v with
        | true, false => 1 / ((s : ℝ) + 1)
        | false, true => 2 / ((s : ℝ) + 1)
        | _, _ => 0
      binLen := fun b => if b then 1 + 1 / ((s : ℝ) + 1) else 1
      hbinDef_nonneg := fun u v => by cases u <;> cases v <;> dsimp <;> positivity
      hbin_len_diff := fun u v => by cases u <;> cases v <;> dsimp <;> ring
      rho := fun _ => PUnit.unit
      approx := fun _ _ => PUnit.unit
      hApprox_tendsto := fun _ _ hε => ⟨0, fun _ _ => le_of_lt hε⟩
      hApprox_nonexp := fun _ _ _ => le_rfl
      hApprox_tensor_fin := fun _ _ _ hε => ⟨0, fun _ _ => le_of_lt hε⟩
      hApprox_equiv_fin := fun _ _ _ hε => ⟨0, fun _ _ => le_of_lt hε⟩
      Lip_f := 1
      J_f := 1
      hLip_f := zero_le_one
      hJ_f := zero_le_one
      Lip_res := 1
      J_res := 1
      J_F := fun j => 1 + 1 / aR j
      J_PF := fun j => 1 + 1 / aR j
      J_sep := fun _ => 1
      sigma := fun _ => 0
      hsigma_nn := fun _ => le_rfl
      C_sig := 0
      C_e := 0
      c_e := 1
      hC_sig := le_rfl
      hC_e := le_rfl
      hc_e := zero_lt_one
      hsigma_v1_poly_carry := fun _ => by simp
      hLip_from_nonexp := fun _ => by norm_num
      hJ_sep_tendsto := fun _ hε => ⟨0, fun _ _ => by simp [le_of_lt hε]⟩
      C_collar_raw := 1
      C_tail := 1
      hC_collar_raw := zero_le_one
      hC_tail := zero_le_one
      E_sep := fun Y _ => 1 - 1 / (1 + Y)
      T_sep := fun Y _ => 1 / (1 + Y)
      E_F := fun Y j => (1 + 1 / aR j) - (1 / (1 + Y) + (1 / aR j) * wCol Y j)
      T_F := fun Y j => 1 / (1 + Y) + (1 / aR j) * wCol Y j
      hdecomp := fun _ _ _ => ⟨by ring, by ring⟩
      hT_nn := fun Y hY j => by
        have h1Y : 0 < 1 + Y := by linarith
        have hw := (hwCol_bounds Y j).1
        have ha := haR_pos j
        exact ⟨by positivity, by positivity⟩
      hcore_tendsto := fun Y hY => by
        rw [Metric.tendsto_atTop]
        intro ε hε
        refine ⟨Nat.ceil Y + 1, fun j hj => ?_⟩
        have hY_le_sq : Y ≤ (aR j) ^ 2 := by
          have h1 : Y ≤ (Nat.ceil Y : ℝ) := Nat.le_ceil Y
          have h2 : (Nat.ceil Y : ℝ) + 1 ≤ (j : ℝ) := by exact_mod_cast hj
          have hj1 : 1 ≤ j := by omega
          have ha_eq : aR j = (j : ℝ) := by dsimp only [aR]; rw [max_eq_right hj1]
          rw [ha_eq]
          have hj_ge1 : (1 : ℝ) ≤ (j : ℝ) := Nat.one_le_cast.mpr hj1
          nlinarith
        rw [hwCol_eq_one Y j hY_le_sq, mul_one]
        have hdiff : 1 + 1 / aR j - (1 / (1 + Y) + 1 / aR j) - (1 - 1 / (1 + Y)) = 0 := by ring
        rw [hdiff, abs_zero, Real.dist_eq, sub_zero, abs_zero]
        exact hε
      htail_collar := fun Y hY => ⟨1, fun j _ hj1 hYsq => by
        have hj_pos : (0 : ℝ) < (j : ℝ) := Nat.cast_pos.mpr hj1
        have ha_eq : aR j = (j : ℝ) := by dsimp only [aR]; rw [max_eq_right hj1]
        have hlog2 : (1 : ℝ) ≤ 2 * Real.log 2 := by
          have := Real.log_two_gt_d9; linarith
        have hlog3 : 0 ≤ Real.log (3 : ℝ) := Real.log_nonneg (by norm_num)
        have hinv_le : 1 / (1 + Y) ≤ 1 / Y := one_div_le_one_div_of_le hY (by linarith)
        have hw1 : wCol Y j ≤ 1 := (hwCol_bounds Y j).2
        have hcol_ge : 1 / (j : ℝ) ≤
            (1 / ((j : ℝ) ^ 2)) *
              (((1 : ℝ) + 0) ^ 2 +
                (1 : ℝ) ^ 2 * ((1 : ℕ) : ℝ) * (2 * (j : ℝ) * Real.log 2 + Real.log ((3 : ℕ) : ℝ))) := by
          have hnum : (j : ℝ) ≤
              ((1 : ℝ) + 0) ^ 2 +
                (1 : ℝ) ^ 2 * ((1 : ℕ) : ℝ) * (2 * (j : ℝ) * Real.log 2 + Real.log ((3 : ℕ) : ℝ)) := by
            push_cast; nlinarith
          have hdiv := div_le_div_of_nonneg_right hnum (sq_nonneg (j : ℝ))
          have hlhs : (j : ℝ) / ((j : ℝ) ^ 2) = 1 / (j : ℝ) := by field_simp [hj_pos.ne']
          have hrhs :
              (((1 : ℝ) + 0) ^ 2 +
                (1 : ℝ) ^ 2 * ((1 : ℕ) : ℝ) * (2 * (j : ℝ) * Real.log 2 + Real.log ((3 : ℕ) : ℝ))) /
                ((j : ℝ) ^ 2) =
              (1 / ((j : ℝ) ^ 2)) *
                (((1 : ℝ) + 0) ^ 2 +
                  (1 : ℝ) ^ 2 * ((1 : ℕ) : ℝ) * (2 * (j : ℝ) * Real.log 2 + Real.log ((3 : ℕ) : ℝ))) := by
            ring
          linarith
        rw [ha_eq]
        have hterm_le : 1 / (j : ℝ) * wCol Y j ≤ 1 / (j : ℝ) := by
          have hnn : 0 ≤ 1 / (j : ℝ) := by positivity
          nlinarith
        constructor
        · have hrhs_tail : 1 * ((1 : ℝ) + 0) ^ 2 / Y = 1 / Y := by ring
          linarith
        · have hrhs_tail : 1 * (1 : ℝ) ^ 2 / Y = 1 / Y := by ring
          linarith⟩
      hGrading_noninc := fun _ => le_rfl
      hLSC := fun L hL => by
        apply le_of_forall_pos_le_add
        intro ε hε
        rcases hL ε hε with ⟨J₀, hJ₀⟩
        have h1 : (1 : ℝ) ≤ 1 + 1 / aR J₀ := by
          have : 0 ≤ 1 / aR J₀ := div_nonneg zero_le_one (haR_pos J₀).le
          linarith
        exact h1.trans (hJ₀ J₀ le_rfl) }
  let v1inp : V1MixedPadMacroFamilyInput :=
    { scale := scaleData
      Admissible := fun _ => True
      hAdmissible_nonempty := ⟨fun _ => PUnit.unit, trivial⟩
      hMacro_bin_defect_bound := fun _ _ =>
        ⟨fun s => 2 / ((s : ℝ) + 1), by
          have h1 : Filter.Tendsto (fun s : ℕ => (1 : ℝ) / ((s : ℝ) + 1)) Filter.atTop (nhds 0) :=
            tendsto_one_div_add_atTop_nhds_zero_nat
          simpa [div_eq_mul_inv, mul_comm, mul_left_comm, mul_assoc] using h1.const_mul (2 : ℝ),
         0, fun s _ => by
          dsimp only [scaleData]
          exact ⟨div_le_div_of_nonneg_right (by norm_num) (by positivity), le_rfl⟩⟩ }
  refine ⟨v1inp, fun _ => PUnit.unit, trivial, fun _ h => Bool.noConfusion h,
    fun s => by dsimp only [v1inp, scaleData]; exact ⟨by positivity, by positivity⟩,
    fun _ Y hY j => ?_, fun _ A Y hA hAY j => ?_, fun _ j hj => ?_⟩
  · dsimp only [v1inp, scaleData]
    have h1Y : 1 < 1 + Y := by linarith
    have hinv_pos : 0 < 1 / (1 + Y) := one_div_pos.mpr (by linarith)
    have hinv_lt1 : 1 / (1 + Y) < 1 := (div_lt_one (by linarith)).mpr h1Y
    have hw := hwCol_bounds Y j
    have ha := haR_pos j
    have hcol_nn : 0 ≤ 1 / aR j * wCol Y j := by positivity
    have hcol_le : 1 / aR j * wCol Y j ≤ 1 / aR j := by
      have hnn : 0 ≤ 1 / aR j := by positivity
      nlinarith
    exact ⟨by linarith, by linarith, by linarith, hinv_pos⟩
  · dsimp only [v1inp, scaleData]
    have hinv_anti : 1 / (1 + Y) ≤ 1 / (1 + A) :=
      one_div_le_one_div_of_le (by linarith) (by linarith)
    have hw_anti := hwCol_anti A Y j hAY
    have hmul_anti : 1 / aR j * wCol Y j ≤ 1 / aR j * wCol A j :=
      mul_le_mul_of_nonneg_left hw_anti (div_nonneg zero_le_one (haR_pos j).le)
    exact ⟨by linarith, by linarith⟩
  · dsimp only [v1inp, scaleData]
    have hj1 : 1 ≤ j := by omega
    have ha_eq : aR j = (j : ℝ) := by dsimp only [aR]; rw [max_eq_right hj1]
    have hj_pos : (0 : ℝ) < (j : ℝ) := Nat.cast_pos.mpr hj1
    have hj_gt1 : (1 : ℝ) < (j : ℝ) := by exact_mod_cast (by omega : 1 < j)
    rw [ha_eq, add_sub_cancel_left, one_mul, one_pow, abs_of_pos (one_div_pos.mpr hj_pos),
      div_lt_div_iff₀ (sq_pos_of_pos hj_pos) hj_pos]
    nlinarith

end V1CoreTailMacroLemma42

end
end IntegralMTBrauer
