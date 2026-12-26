-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import IntegralMTBrauer.Defs.MixedTransport
public import IntegralMTBrauer.Defs.C97Interfaces
public import IntegralMTBrauer.C97.C97_IndependentGrading
public import IntegralMTBrauer.C97.C97_RowFlagShearAndBinary
public import IntegralMTBrauer.C97.C97_FiniteWireRealization
public import IntegralMTBrauer.C97.C97_WireQuotientConservation
public import IntegralMTBrauer.C97.C97_MixedLatticeOps

import IntegralMTBrauer.Proofs.P1_RadiusAndMixed
import Mathlib.GroupTheory.QuotientGroup.Finite
import Mathlib.Tactic

namespace IntegralMTBrauer

@[expose] public section

/-! ### Track R2: Ultrafilter Capacity Coherence, Weight-Shift Scaled Row Arrows (`2^t e_i`),
Iterative `D_{s_w + u}` Coldness, and Combined Coproduct Size Bounds

1. **Part 1 — Common-Ultrafilter Capacity Coherence (`U_col` vs. Old Late-Upper Test):**
   - `evenScaleAnnihilator_separated`: for `E ⊆ ℕ` and `m ∈ E` with `4 ≤ Q m` and `2 ∣ Q m`,
     the subgroup `H_E m = (2 * L₀ m) • (Fin (2*d) → ZMod (Q m * L₀ m))` is strictly `L₀ m`-separated
     (`L₀ m < torusDist h 0` for every nonzero `h ∈ H_E m`).
   - `capacity_coherence_of_ultrafilter_quotient_grading`: under the common-ultrafilter (`U_col`)
     representative quotient-grading laws on `q_E : AU ↠ G_E`, if `E ∈ U_col` and
     `subgroupLogCardRatio (H_E m) (rScale m) →_{U_col} c_E`, then `c_E ≤ W.size R ≤ W.size (q_E! J)
     ≤ W.logCard G_E` (forcing `W.logCard G_E > 0` whenever `c_E > 0`, and `W.logCard G_E = c_E ∧
     q_E! J = W.hot G_E ∧ R = W.hot G_E` whenever `W.logCard G_E ≤ c_E`).
   - `late_upper_test_allows_complementary_zero_capacity`: by contrast, whenever `Eᶜ` is infinite,
     the old arbitrarily-late upper bound `∀ M, ∃ m ≥ M, g m ≤ 0 + ε` holds trivially on `Eᶜ` even
     when `W.logCard G_E = 0`.
2. **Part 2 — Weight-Shift Scaled Basis Row Arrows (`2^t e_i` for `0 ≤ t ≤ s_w`):**
   - `weightShift_scaled_basis_row_norm_le` & `weightShift_scaled_basis_row_tempered`: for
     `t ≤ s_w`, `2^t e_i` has conjugated shear, inverse, and dual inverse-transpose row sums `≤ 2`,
     extending tempered invariance beyond subpower rows.
   - `scaled_basis_row_arrow_of_mixed_transport`: directly on `MixedTransportInputC97`, derives
     the wire arrow for `2^t e_i` from `ρ_mix (Y_h_full r)` and `ρ_mix Y₀_full` into `rowState r`
     for any `tSeq m ≤ ⌊(rowWeight r / 2) log₂ (kSeq m)⌋`.
   - `rowVec_comp_singleCol_scaled_basis` & `pow2_mul_arrow_of_basis_col_and_scaled_row`:
     composing the standard basis column `e_i` with `2^t e_i` yields `W.Arrow (2^t • id) M Z`.
3. **Part 3 — Exact `2^t`-Torsion Conservation, Iterative Coldness, and `size M ≤ size Z - w`:**
   - `pow2Mul_lowBinSub_exact`: for `t + u ≤ a`, multiplication by `2^t` maps `D_{t+u}` surjectively
     onto `D_u` with exact kernel `D_t`.
   - `cold_torsion_step_of_pow2_arrow` & `cold_torsion_induction_of_pow2_arrows`: bounded-step
     induction from `Z|_{D_u} = cold` yields `M|_{D_{s_w + u}} = cold` and `M|_{D_{s_w}} = cold`.
   - `size_marker_le_size_row_sub_weight`: factoring `2^{s_w} • id` through `2^{s_w} G` with
     kernel `D_{s_w}` yields `W.size M ≤ W.size (W.restrict incl_{2^{s_w} G} Z)` and, when the
     quotient `G / 2^{s_w} G` carries weight `w`, `W.size M ≤ W.size Z - w`.
4. **Part 4 — Coordinate-Projection Peeling & Combined Strict Bound Below Ambient Capacity:**
   - `size_fullSeq_le_sum_coord_proj`: peeling off 2-coordinate factors via `W.size_conservation`
     and `W.arrow_restrict_iff` gives `W.size J ≤ ∑ k : Fin d, W.size (M k)`.
   - `combined_prod_size_lt_ambient_of_weight_shift`: combines `W.size (M k) ≤ W.size Z - w`,
     `W.size Z = 2 * (C + h_idx + 1 / ν)`, `h_idx ≤ R₀`, and `1 ≤ B - R₀` to prove
     `W.size J ≤ 2 * d * (C - w / 2 + h_idx + 1 / ν) < 2 * d * (B + C + 1 / ν)` (ruling out
     `J = W.hot U` directly in Lean). -/

/-! #### Part 1: Ultrafilter Capacity Coherence vs. Complementary Late-Upper Test -/

section UltrafilterCapacityCoherencePart1

/-- Subgroup of `(Fin (2 * d) → ZMod (Q * L₀))` consisting of multiples of `2 * L₀` on `m ∈ E`
and `⊥` on `m ∉ E`. -/
def evenScaleAnnihilator (d : ℕ) (L₀ Q : ℕ → ℕ) (E : Set ℕ) (m : ℕ)
    [Decidable (m ∈ E)] : AddSubgroup (Fin (2 * d) → ZMod (Q m * L₀ m)) :=
  if m ∈ E then
    { carrier := { h | ∀ i, ∃ c : ZMod (Q m * L₀ m), h i = (2 * L₀ m : ℕ) • c }
      zero_mem' := fun _ => ⟨0, by simp⟩
      add_mem' := fun {x y} hx hy i => by
        rcases hx i with ⟨cx, hcx⟩
        rcases hy i with ⟨cy, hcy⟩
        exact ⟨cx + cy, by simp [hcx, hcy, smul_add]⟩
      neg_mem' := fun {x} hx i => by
        rcases hx i with ⟨cx, hcx⟩
        exact ⟨-cx, by simp [hcx, smul_neg]⟩ }
  else
    ⊥

/-- On `m ∈ E`, if `4 ≤ Q m` and `2 ∣ Q m`, every nonzero element of `evenScaleAnnihilator` has
strictly separated torus norm `L₀ m < torusDist h 0`. -/
theorem evenScaleAnnihilator_separated {d : ℕ} {L₀ Q : ℕ → ℕ} {E : Set ℕ} {m : ℕ}
    [Decidable (m ∈ E)] (hmE : m ∈ E) (hL₀ : 0 < L₀ m) (hQ4 : 4 ≤ Q m) (hQ2 : 2 ∣ Q m)
    {h : Fin (2 * d) → ZMod (Q m * L₀ m)}
    (hh : h ∈ evenScaleAnnihilator d L₀ Q E m) (hne : h ≠ 0) :
    L₀ m < torusDist h 0 := by
  have hcoord : ∃ i : Fin (2 * d), h i ≠ 0 := by
    by_contra hall
    push Not at hall
    exact hne (funext hall)
  rcases hcoord with ⟨i, hi⟩
  have hm_all : ∀ j, ∃ c : ZMod (Q m * L₀ m), h j = (2 * L₀ m : ℕ) • c := by
    have hh' : h ∈ (if m ∈ E then
        ({ carrier := { h | ∀ j, ∃ c : ZMod (Q m * L₀ m), h j = (2 * L₀ m : ℕ) • c }
           zero_mem' := fun _ => ⟨0, by simp⟩
           add_mem' := fun {x y} hx hy j => by
             rcases hx j with ⟨cx, hcx⟩; rcases hy j with ⟨cy, hcy⟩
             exact ⟨cx + cy, by simp [hcx, hcy, smul_add]⟩
           neg_mem' := fun {x} hx j => by
             rcases hx j with ⟨cx, hcx⟩; exact ⟨-cx, by simp [hcx, smul_neg]⟩ } :
          AddSubgroup (Fin (2 * d) → ZMod (Q m * L₀ m)))
      else ⊥) := hh
    simp only [hmE, ↓reduceIte] at hh'
    exact hh'
  rcases hm_all i with ⟨c, hc⟩
  have hN_pos : 0 < Q m * L₀ m := Nat.mul_pos (by omega) hL₀
  have : NeZero (Q m * L₀ m) := ⟨hN_pos.ne'⟩
  rcases hQ2 with ⟨qHalf, hqHalf⟩
  have h2L_dvd : 2 * L₀ m ∣ Q m * L₀ m := by
    refine ⟨qHalf, ?_⟩
    rw [hqHalf]; ring
  have hval_dvd : 2 * L₀ m ∣ (h i).val := by
    have hhi_eq : h i = ((2 * L₀ m * c.val : ℕ) : ZMod (Q m * L₀ m)) := by
      rw [Nat.cast_mul, ZMod.natCast_zmod_val, ← nsmul_eq_mul, hc]
    rw [hhi_eq, ZMod.val_natCast]
    exact (Nat.dvd_mod_iff h2L_dvd).mpr (dvd_mul_right _ _)
  have hval_pos : 0 < (h i).val := by
    by_contra h0
    have hv0 : (h i).val = 0 := Nat.eq_zero_of_not_pos h0
    have : h i = 0 := by
      rw [← ZMod.natCast_zmod_val (h i), hv0]; simp
    exact hi this
  have hval_lt : (h i).val < Q m * L₀ m := ZMod.val_lt (h i)
  have hval_ge : 2 * L₀ m ≤ (h i).val := Nat.le_of_dvd hval_pos hval_dvd
  have hrem_dvd : 2 * L₀ m ∣ (Q m * L₀ m - (h i).val) :=
    Nat.dvd_sub h2L_dvd hval_dvd
  have hrem_pos : 0 < Q m * L₀ m - (h i).val := Nat.sub_pos_of_lt hval_lt
  have hrem_ge : 2 * L₀ m ≤ Q m * L₀ m - (h i).val := Nat.le_of_dvd hrem_pos hrem_dvd
  have hneg_val : (-h i).val = Q m * L₀ m - (h i).val := by
    rw [ZMod.neg_val]
    simp [hi]
  have hcoord_ge : 2 * L₀ m ≤ torusCoordDist (h i) 0 := by
    unfold torusCoordDist
    simp only [sub_zero, zero_sub, hneg_val]
    exact le_min hval_ge hrem_ge
  have hle_sup : torusCoordDist (h i) 0 ≤ torusDist h 0 :=
    Finset.le_sup (f := fun j => torusCoordDist (h j) 0) (Finset.mem_univ i)
  omega

/-- **Common-Ultrafilter Capacity Coherence Theorem:**
Under the `U_col`-representative quotient-grading laws for a quotient `q : AU ↠ G`,
if `E ∈ U_col` is any ultrafilter-large set on which the annihilator `H m` is strictly
`L₀ m`-separated and `subgroupLogCardRatio (H m) (rScale m) →_{U_col} c_E`, then the represented
graded state `R` satisfies `W.size R = c_E` and `c_E ≤ W.size (W.pushforward q J) ≤ W.logCard G`!
In particular:
1. If `0 < c_E`, then `W.logCard G ≠ 0` (ruling out any wire capacity computed along a
   complementary ultrafilter supported on `Eᶜ`);
2. If additionally `W.logCard G ≤ c_E`, then `W.logCard G = c_E`, `W.pushforward q J = W.hot G`,
   and `R = W.hot G`. -/
theorem capacity_coherence_of_ultrafilter_quotient_grading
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
    {E : Set ℕ} (hE : E ∈ (U_col : Filter ℕ))
    (hH_sep_on_E : ∀ m ∈ E, ∀ h ∈ H m, h ≠ 0 → L₀ m < torusDist h 0)
    (hrScale_pos_eventually : ∃ m₂ : ℕ, ∀ m : ℕ, m₂ ≤ m → 0 < rScale m)
    (hrScale_tendsto : ∀ R : ℝ, ∃ m₀ : ℕ, ∀ m, m₀ ≤ m → R ≤ rScale m)
    {c_E : ℝ}
    (hH_logCard_tendsto : Filter.Tendsto
      (fun m => subgroupLogCardRatio (Nat.mul_pos (hQ m) (hL₀ m)) (H m) (rScale m))
      (U_col : Filter ℕ) (nhds c_E)) :
    ∃ R : W.State G,
      quotRep (fun m => gradeQuot m ((constructTorusSectionReading (hL₀ m) (hQ m) (H m)).σ)
        (uActual m)) R ∧
      W.size R = c_E ∧
      c_E ≤ W.size (W.pushforward q J) ∧
      c_E ≤ W.logCard G ∧
      (W.logCard G ≤ c_E → W.logCard G = c_E ∧ W.pushforward q J = W.hot G ∧ R = W.hot G) := by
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
  set K : ℝ := pg.C_conv * (pg.C_read * (2 * Real.sqrt (Real.log ((3 ^ (2 * d) : ℕ) : ℝ))))
  have hK_nn : 0 ≤ K := by
    apply mul_nonneg pg.hC_conv
    apply mul_nonneg pg.hC_read_pos.le
    positivity
  have htot : ∀ m : ℕ, m ∈ E → m₂ ≤ m →
      |gActual m - hcard m| ≤ C_qLen * dist_box m + K / Real.sqrt (rScale m) := by
    intro m hmE hm2
    classical
    have : NeZero (Q m) := ⟨(hQ m).ne'⟩
    have : NeZero (Q m * L₀ m) := ⟨(Nat.mul_pos (hQ m) (hL₀ m)).ne'⟩
    have hcond := torus_section_condH_le_log_three_pow (hL₀ m) (hQ m) (H m) (hH_sep_on_E m hmE) (sec m)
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
  have hdiff_U : Filter.Tendsto (fun m => gActual m - hcard m) (U_col : Filter ℕ) (nhds 0) := by
    rw [Metric.tendsto_nhds]
    intro ε hε
    rcases hdist_box_ev (ε / 2) (by positivity) with ⟨M₁, hM₁⟩
    rcases hrScale_tendsto (((K + 1) / (ε / 2)) ^ 2 + 1) with ⟨N₄, hN₄⟩
    have htail : {m : ℕ | max m₂ (max M₁ N₄) ≤ m} ∈ (U_col : Filter ℕ) :=
      hU_atTop (Filter.Ici_mem_atTop _)
    filter_upwards [hE, htail] with m hmE hm
    have hm2 : m₂ ≤ m := le_trans (le_max_left _ _) hm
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
    have htot_m := htot m hmE hm2
    have hdist_m := hM₁ m hmM1
    rw [Real.dist_eq, sub_zero]
    linarith
  have hlim_cE : Filter.Tendsto gActual (U_col : Filter ℕ) (nhds c_E) := by
    have hsum := hdiff_U.add hH_logCard_tendsto
    simpa [hcard, sub_add_cancel, zero_add] using hsum
  have hR_size : W.size R = c_E := tendsto_nhds_unique hlim_R hlim_cE
  have hpush_ge : c_E ≤ W.size (W.pushforward q J) := by
    rw [← hR_size]
    exact W.size_mono hR_le_push
  have hlog_ge : c_E ≤ W.logCard G := by
    calc c_E ≤ W.size (W.pushforward q J) := hpush_ge
      _ ≤ W.size (W.hot G) := W.size_mono (W.le_hot _)
      _ = W.logCard G := W.size_hot G
  refine ⟨R, hR_rep, hR_size, hpush_ge, hlog_ge, ?_⟩
  intro hlog_le
  have hlog_eq : W.logCard G = c_E := le_antisymm hlog_le hlog_ge
  have hR_eq : R = W.hot G :=
    W.eq_of_le_of_size_eq (W.le_hot R) (by rw [hR_size, W.size_hot, hlog_eq])
  have hpush_eq : W.pushforward q J = W.hot G :=
    W.le_antisymm (W.le_hot _) (hR_eq ▸ hR_le_push)
  exact ⟨hlog_eq, hpush_eq, hR_eq⟩

/-- **Strict Separation from the Old Late-Upper Test:**
Whenever `Eᶜ` is unbounded (for example `E = {m | Even m}`), taking `H_E = evenScaleAnnihilator`
gives `H_E m = ⊥` on `Eᶜ`, where `subgroupLogCardRatio = 0` and any `0`-valued grade on `Eᶜ`
trivially passes `∀ ε > 0, ∀ M, ∃ m ≥ M, grade m ≤ 0 + ε` even if `W.logCard G = 0`! -/
theorem late_upper_test_allows_complementary_zero_capacity
    (d : ℕ) (L₀ Q : ℕ → ℕ) (hL₀ : ∀ m, 0 < L₀ m) (hQ : ∀ m, 0 < Q m)
    (rScale : ℕ → ℝ) (E : Set ℕ) [∀ m, Decidable (m ∈ E)]
    (hEc_unbounded : ∀ M : ℕ, ∃ m : ℕ, M ≤ m ∧ m ∉ E) :
    ∀ ε : ℝ, 0 < ε → ∀ M : ℕ, ∃ m : ℕ, M ≤ m ∧
      subgroupLogCardRatio (Nat.mul_pos (hQ m) (hL₀ m))
        (evenScaleAnnihilator d L₀ Q E m) (rScale m) = 0 ∧
      subgroupLogCardRatio (Nat.mul_pos (hQ m) (hL₀ m))
        (evenScaleAnnihilator d L₀ Q E m) (rScale m) ≤ 0 + ε := by
  intro ε hε M
  rcases hEc_unbounded M with ⟨m, hmM, hmEc⟩
  have hbot : evenScaleAnnihilator d L₀ Q E m = ⊥ := by
    simp [evenScaleAnnihilator, hmEc]
  have hratio0 : subgroupLogCardRatio (Nat.mul_pos (hQ m) (hL₀ m))
      (evenScaleAnnihilator d L₀ Q E m) (rScale m) = 0 := by
    rw [hbot]
    unfold subgroupLogCardRatio
    have hcard1 : ∀ (inst : Fintype (⊥ : AddSubgroup (Fin (2 * d) → ZMod (Q m * L₀ m)))),
        @Fintype.card _ inst = 1 := fun inst =>
      (@Fintype.card_eq_one_iff _ inst).mpr
        ⟨⟨0, AddSubgroup.zero_mem _⟩, fun x => Subtype.ext (AddSubgroup.mem_bot.mp x.2)⟩
    rw [hcard1 _]
    simp
  exact ⟨m, hmM, hratio0, by linarith⟩

end UltrafilterCapacityCoherencePart1

/-! #### Part 2: Weight-Shift Scaled Basis Row Arrows (`2^t e_i` for `0 ≤ t ≤ s_w`) -/

section WeightShiftScaledRowPart2

private lemma castHom_row_graph_eq' {W : WireOrderSystem} {kSeq : ℕ → ℝ} {NSeq : ℕ → ℕ} {n : ℕ}
    (real : FiniteWireSeqRealization W kSeq NSeq)
    (rSeq : ℕ → Fin n → ℤ)
    {A RowTgt : W.Obj} (rowHom : W.Hom A RowTgt)
    (hA : A = real.realObj (MixedSubquotSeq.fullSeq (2 * n) NSeq))
    (hRowTgt : RowTgt = real.realObj (MixedSubquotSeq.fullSeq 2 NSeq))
    (hrowHom : W.castHom hA hRowTgt rowHom = real.realHom (rowVecSeqHom (NSeq := NSeq) rSeq)) :
    W.compHom (W.castHom rfl hRowTgt.symm (real.realHom (rowProjSeqHom (n := n) (NSeq := NSeq))))
      (W.compHom (real.realHom (rowShearSeqHom (NSeq := NSeq) rSeq))
        (W.castHom hA.symm rfl (real.realHom (rowInlSeqHom (n := n) (NSeq := NSeq))))) = rowHom := by
  subst hA; subst hRowTgt
  change W.compHom (real.realHom _) (W.compHom (real.realHom _) (real.realHom _)) = rowHom
  change rowHom = real.realHom (rowVecSeqHom (NSeq := NSeq) rSeq) at hrowHom
  rw [← real.realHom_comp, ← real.realHom_comp, hrowHom]
  exact real.realHom_eventual_eq _ _ ⟨0, fun m _ =>
    rowProjSeqHom_comp_rowShearSeqHom_comp_rowInlSeqHom rSeq m⟩

/-- **Uniform Row-Norm Bound `≤ 2` for Weight-Shifted `2^t e_i` (`0 ≤ t ≤ s_w`):**
Even though `2^t e_i` grows like `k_m^{w/2}` (not subpower!), weight-shift conjugation divides by
`2^{s_w}`, keeping the conjugated shear, its inverse, and its dual inverse-transpose uniformly
bounded in row-sum norm by `2`! -/
theorem weightShift_scaled_basis_row_norm_le {n : ℕ} (s_w t : ℕ) (ht : t ≤ s_w) (i : Fin n) :
    let f : Fin n → ℝ := Pi.single i ((2 : ℝ) ^ t)
    (∀ p, ∑ q, |(weightShiftDiag n s_w * rowShearMat f * weightShiftDiagInv n s_w) p q| ≤ 2) ∧
    (∀ p, ∑ q, |(weightShiftDiag n s_w * rowShearMat (-f) * weightShiftDiagInv n s_w) p q| ≤ 2) ∧
    (∀ p, ∑ q, |(weightShiftDiagInv n s_w * (rowShearMat (-f)).transpose * weightShiftDiag n s_w) p q| ≤ 2) := by
  intro f
  have hbd := weightShift_rowShear_norm_le s_w f
  have hsum_f : ∑ j : Fin n, |f j| = (2 : ℝ) ^ t := by
    rw [Finset.sum_eq_single i]
    · simp [f, abs_of_pos (pow_pos (by norm_num : (0 : ℝ) < 2) t)]
    · intro j _ hji; simp [f, Pi.single_eq_of_ne hji]
    · intro hi; exact (hi (Finset.mem_univ i)).elim
  have hratio_le : ((2 : ℝ) ^ s_w)⁻¹ * ∑ j : Fin n, |f j| ≤ 1 := by
    rw [hsum_f]
    have hpow : (2 : ℝ) ^ t ≤ (2 : ℝ) ^ s_w :=
      pow_le_pow_right₀ (by norm_num) ht
    have hpos : (0 : ℝ) < (2 : ℝ) ^ s_w := pow_pos (by norm_num : (0 : ℝ) < 2) s_w
    rw [inv_mul_le_iff₀ hpos, mul_one]
    exact hpow
  refine ⟨fun p => (hbd.2.2.1 p).trans (by linarith),
          fun p => (hbd.2.2.2.1 p).trans (by linarith),
          fun p => (hbd.2.2.2.2 p).trans (by linarith)⟩

/-- Temperedness (`≤ (kSeq m) ^ δ` eventually for every `δ > 0`) of the conjugated `2^t e_i` row
shear and its inverse whenever `tSeq m ≤ sSeq m` and `kSeq m → ∞`. -/
theorem weightShift_scaled_basis_row_tempered {n : ℕ}
    {kSeq : ℕ → ℝ} (hkSeq_tendsto : ∀ M : ℝ, ∃ m₀ : ℕ, ∀ m : ℕ, m₀ ≤ m → M ≤ kSeq m)
    (sSeq tSeq : ℕ → ℕ) (ht_le : ∀ m, tSeq m ≤ sSeq m) (i : Fin n) :
    ∀ δ : ℝ, 0 < δ → ∃ m₀ : ℕ, ∀ m : ℕ, m₀ ≤ m →
      let fR : Fin n → ℝ := fun j => ((Pi.single i ((2 : ℤ) ^ tSeq m) : Fin n → ℤ) j : ℝ)
      let M_fwd := weightShiftDiag n (sSeq m) * rowShearMat fR * weightShiftDiagInv n (sSeq m)
      let M_inv := weightShiftDiag n (sSeq m) * rowShearMat (-fR) * weightShiftDiagInv n (sSeq m)
      (∀ p, ∑ q, |M_fwd p q| ≤ (kSeq m) ^ δ) ∧
      (∀ p, ∑ q, |M_inv p q| ≤ (kSeq m) ^ δ) := by
  intro δ hδ
  rcases hkSeq_tendsto ((2 : ℝ) ^ (1 / δ)) with ⟨m₀, hm₀⟩
  refine ⟨m₀, fun m hm => ?_⟩
  have h2_le : (2 : ℝ) ≤ (kSeq m) ^ δ := by
    have hbase := hm₀ m hm
    have hr := Real.rpow_le_rpow (Real.rpow_nonneg (by norm_num) _) hbase hδ.le
    rw [← Real.rpow_mul (by norm_num)] at hr
    have hexp : (1 / δ) * δ = 1 := by field_simp [hδ.ne']
    rwa [hexp, Real.rpow_one] at hr
  have hf_eq : (fun j : Fin n => ((Pi.single i ((2 : ℤ) ^ tSeq m) : Fin n → ℤ) j : ℝ)) =
      Pi.single i ((2 : ℝ) ^ tSeq m) := by
    funext j
    by_cases hji : j = i
    · subst hji; simp
    · simp [Pi.single_eq_of_ne hji]
  have hbd := weightShift_scaled_basis_row_norm_le (sSeq m) (tSeq m) (ht_le m) i
  dsimp only
  rw [hf_eq]
  exact ⟨fun p => (hbd.1 p).trans h2_le, fun p => (hbd.2.1 p).trans h2_le⟩

/-- **Direct Scaled-Basis Row Arrow on `MixedTransportInputC97` (`2^t e_i`, `0 ≤ t ≤ s_w`):**
For ANY row target `r`, coordinate `i : Fin mt.ambDim`, and exponent sequence `tSeq m ≤ s_w m`,
derives `mt.W.Arrow rowHom_t (mt.ρ_mix (mt.Y_h_full r)) (mt.rowState r)` AND
`mt.W.Arrow rowHom_t (mt.ρ_mix mt.Y₀_full) (mt.rowState r)` directly from `mt.hFullSum_const_inv`,
`mt.hRowShear_equiv`, `mt.hrowSum_proj₁`/`hrowSum_proj₂`/`hrowSum_size_ge`, and the four-edge
packet chain! -/
theorem scaled_basis_row_arrow_of_mixed_transport
    (mt : MixedTransportInputC97) (r : mt.RowIdx) (i : Fin mt.ambDim)
    (tSeq : ℕ → ℕ)
    (ht_le : ∀ m, tSeq m ≤ Nat.floor (((mt.rowWeight r : ℝ) / 2) * Real.logb 2 (mt.kSeq m))) :
    let v : ℕ → Fin mt.ambDim → ℤ := fun m => Pi.single i ((2 : ℤ) ^ tSeq m)
    let rowHom_v : mt.W.Hom mt.A (mt.RowTgt r) :=
      mt.W.castHom (mt.hA_rowReal r).symm (mt.hRowTgt_real r).symm
        ((mt.rowReal r).realHom (rowVecSeqHom v))
    mt.W.Arrow rowHom_v (mt.ρ_mix (mt.Y_h_full r)) (mt.rowState r) ∧
    mt.W.Arrow rowHom_v (mt.ρ_mix mt.Y₀_full) (mt.rowState r) := by
  intro v rowHom_v
  let s_w : ℕ → ℕ := fun m => Nat.floor (((mt.rowWeight r : ℝ) / 2) * Real.logb 2 (mt.kSeq m))
  have hprod_arrows := rowInl_and_rowProj_arrows_of_product_state_cast (mt.rowReal r)
    (mt.hA_rowReal r) (mt.hRowTgt_real r) (mt.ρ_mix (mt.Y_h_full r)) (mt.rowState r)
    (mt.rowSumState r) (mt.hrowSum_proj₁ r) (mt.hrowSum_proj₂ r) (mt.hrowSum_size_ge r)
  let MSeq : ℕ → Matrix (Fin mt.ambDim ⊕ Unit) (Fin mt.ambDim ⊕ Unit) ℝ := fun m =>
    weightShiftDiag mt.ambDim (s_w m) *
      rowShearMat (fun j => (v m j : ℝ)) *
      weightShiftDiagInv mt.ambDim (s_w m)
  let MinvSeq : ℕ → Matrix (Fin mt.ambDim ⊕ Unit) (Fin mt.ambDim ⊕ Unit) ℝ := fun m =>
    weightShiftDiag mt.ambDim (s_w m) *
      rowShearMat (-(fun j => (v m j : ℝ))) *
      weightShiftDiagInv mt.ambDim (s_w m)
  have hinv_left : ∀ m, MinvSeq m * MSeq m = 1 := fun m => by
    have hD := weightShiftDiag_mul_inv mt.ambDim (s_w m)
    have hS := rowShearMat_mul_neg (fun j => (v m j : ℝ))
    calc MinvSeq m * MSeq m
        = weightShiftDiag mt.ambDim (s_w m) * rowShearMat (-(fun j => (v m j : ℝ))) *
            (weightShiftDiagInv mt.ambDim (s_w m) * weightShiftDiag mt.ambDim (s_w m)) *
            rowShearMat (fun j => (v m j : ℝ)) * weightShiftDiagInv mt.ambDim (s_w m) := by
          simp [MSeq, MinvSeq, Matrix.mul_assoc]
      _ = weightShiftDiag mt.ambDim (s_w m) *
            (rowShearMat (-(fun j => (v m j : ℝ))) * rowShearMat (fun j => (v m j : ℝ))) *
            weightShiftDiagInv mt.ambDim (s_w m) := by
          rw [hD.2, Matrix.mul_one]; simp [Matrix.mul_assoc]
      _ = 1 := by rw [hS.2, Matrix.mul_one, hD.1]
  have hinv_right : ∀ m, MSeq m * MinvSeq m = 1 := fun m => by
    have hD := weightShiftDiag_mul_inv mt.ambDim (s_w m)
    have hS := rowShearMat_mul_neg (fun j => (v m j : ℝ))
    calc MSeq m * MinvSeq m
        = weightShiftDiag mt.ambDim (s_w m) * rowShearMat (fun j => (v m j : ℝ)) *
            (weightShiftDiagInv mt.ambDim (s_w m) * weightShiftDiag mt.ambDim (s_w m)) *
            rowShearMat (-(fun j => (v m j : ℝ))) * weightShiftDiagInv mt.ambDim (s_w m) := by
          simp [MSeq, MinvSeq, Matrix.mul_assoc]
      _ = weightShiftDiag mt.ambDim (s_w m) *
            (rowShearMat (fun j => (v m j : ℝ)) * rowShearMat (-(fun j => (v m j : ℝ)))) *
            weightShiftDiagInv mt.ambDim (s_w m) := by
          rw [hD.2, Matrix.mul_one]; simp [Matrix.mul_assoc]
      _ = 1 := by rw [hS.1, Matrix.mul_one, hD.1]
  have htemp := weightShift_scaled_basis_row_tempered mt.hkSeq_tendsto s_w tSeq ht_le i
  have hfull_inv : mt.fullSumAct r MSeq (mt.fullSumState r) = mt.fullSumState r :=
    mt.hFullSum_const_inv r MSeq MinvSeq hinv_left hinv_right htemp
  have hshear_arrow :
      mt.W.Arrow ((mt.rowReal r).realHom (rowShearSeqHom v))
        (mt.rowSumState r) (mt.rowSumState r) := by
    rw [← mt.hρ_sum_eq r]
    exact arrow_rowShearSeqHom_of_mixed_equivariance (mt.rowReal r) v
      (mt.ρ_sum r) (mt.fullSumAct r MSeq) (mt.fullSumState r) hfull_inv
      (mt.hRowShear_equiv r v)
  have hrowHom_v_real :
      mt.W.castHom (mt.hA_rowReal r) (mt.hRowTgt_real r) rowHom_v =
        (mt.rowReal r).realHom (rowVecSeqHom v) := by
    dsimp only [rowHom_v]
    have hcancel : ∀ {A' B' : mt.W.Obj} (h1 : mt.A = A') (h2 : mt.RowTgt r = B') (f : mt.W.Hom A' B'),
        mt.W.castHom h1 h2 (mt.W.castHom h1.symm h2.symm f) = f := by
      intro A' B' h1 h2 f; subst h1; subst h2; rfl
    exact hcancel (mt.hA_rowReal r) (mt.hRowTgt_real r) _
  have hgraph :
      mt.W.compHom
          (mt.W.castHom rfl (mt.hRowTgt_real r).symm
            ((mt.rowReal r).realHom (rowProjSeqHom (n := mt.ambDim))))
          (mt.W.compHom ((mt.rowReal r).realHom (rowShearSeqHom v))
            (mt.W.castHom (mt.hA_rowReal r).symm rfl
              ((mt.rowReal r).realHom (rowInlSeqHom (n := mt.ambDim))))) = rowHom_v :=
    castHom_row_graph_eq' (mt.rowReal r) v rowHom_v
      (mt.hA_rowReal r) (mt.hRowTgt_real r) hrowHom_v_real
  have harrow_Yh : mt.W.Arrow rowHom_v (mt.ρ_mix (mt.Y_h_full r)) (mt.rowState r) := by
    rw [← hgraph]
    exact mt.W.arrow_comp (mt.W.arrow_comp hprod_arrows.1 hshear_arrow) hprod_arrows.2
  have hY0_le_Yh : mt.W.le (mt.ρ_mix mt.Y₀_full) (mt.ρ_mix (mt.Y_h_full r)) := by
    let σ₁ : ∀ m, mt.Packet₁ m := fun m => Classical.choice (mt.hPacket₁_nonempty m)
    have h1 : mt.W.le (mt.ρ_mix mt.Y₀_full) (mt.ρ_mix (mt.fullState₁ σ₁)) :=
      mt.hW_le_of_mixDef_zero _ _ (le_antisymm
        ((mt.hmix_D4 (mt.fullState₁ σ₁) mt.Y₀_full).trans (le_of_eq (mt.hY₀_le₁ σ₁)))
        (mt.hmixDef_nonneg _ _))
    have h2 : mt.W.le (mt.ρ_mix (mt.fullState₁ σ₁)) (mt.ρ_mix (mt.Y_h_full r)) :=
      mt.hW_le_of_mixDef_zero _ _ (le_antisymm
        ((mt.hmix_D4 (mt.Y_h_full r) (mt.fullState₁ σ₁)).trans (le_of_eq (mt.hfullState₁_le_Yh σ₁ r)))
        (mt.hmixDef_nonneg _ _))
    exact mt.W.le_trans h1 h2
  have harrow_Y0 : mt.W.Arrow rowHom_v (mt.ρ_mix mt.Y₀_full) (mt.rowState r) := by
    have hcomp_id := mt.W.compHom_id rowHom_v
    have h := mt.W.arrow_comp (mt.W.arrow_of_le hY0_le_Yh) harrow_Yh
    rwa [hcomp_id] at h
  exact ⟨harrow_Yh, harrow_Y0⟩

/-- Concrete multiplication-by-`2^{tSeq m}` endomorphism on `MixedSubquotSeq.fullSeq 2 NSeq`. -/
noncomputable def pow2MulSeqHom {NSeq : ℕ → ℕ} (tSeq : ℕ → ℕ) (m : ℕ) :
    (MixedSubquotSeq.fullSeq 2 NSeq).carrier m →+
      (MixedSubquotSeq.fullSeq 2 NSeq).carrier m :=
  (2 ^ tSeq m : ℕ) • AddMonoidHom.id _

/-- Composing the standard basis column `e_i` with the scaled basis row `2^t e_i` yields
multiplication by `2^t` on `fullSeq 2 NSeq`. -/
theorem rowVec_comp_singleCol_scaled_basis {n : ℕ} {NSeq : ℕ → ℕ}
    (i : Fin n) (tSeq : ℕ → ℕ) (m : ℕ) :
    (rowVecSeqHom (n := n) (NSeq := NSeq) (fun k => Pi.single i ((2 : ℤ) ^ tSeq k)) m).comp
      (singleColSeqHom (n := n) (NSeq := NSeq) (fun _ => Pi.single i (1 : ℤ)) m) =
      pow2MulSeqHom tSeq m := by
  apply AddMonoidHom.ext
  intro x
  apply (MixedSubquotSeq.fullSeqEquiv 2 NSeq m).symm.injective
  change (MixedSubquotSeq.fullSeqEquiv 2 NSeq m).symm
      ((rowVecSeqHom (fun k => Pi.single i ((2 : ℤ) ^ tSeq k)) m)
        ((singleColSeqHom (fun _ => Pi.single i (1 : ℤ)) m) x)) =
    (MixedSubquotSeq.fullSeqEquiv 2 NSeq m).symm ((2 ^ tSeq m : ℕ) • x)
  rw [map_nsmul]
  funext j
  simp only [rowVecSeqHom, singleColSeqHom, AddMonoidHom.comp_apply, AddEquiv.coe_toAddMonoidHom,
    AddEquiv.symm_apply_apply, AddMonoidHom.coe_mk, ZeroHom.coe_mk, Pi.smul_apply, nsmul_eq_mul]
  fin_cases j
  · simp only [Fin.zero_eta, Fin.isValue, ↓reduceIte]
    rw [Finset.sum_eq_single i]
    · have hi : (i.1 : ℕ) < n := i.2
      simp [hi]
    · intro k _ hki
      simp [Pi.single_eq_of_ne hki]
    · intro hi; exact (hi (Finset.mem_univ i)).elim
  · simp only [Fin.mk_one, Fin.isValue, one_ne_zero, ↓reduceIte]
    rw [Finset.sum_eq_single i]
    · have hi : ¬ (n + i.1 < n) := by omega
      have hsub : n + i.1 - n = i.1 := by omega
      simp [hi, hsub]
    · intro k _ hki
      simp [Pi.single_eq_of_ne hki]
    · intro hi; exact (hi (Finset.mem_univ i)).elim

/-- Composing a standard basis column arrow `e_i : M → Y` with the scaled basis row arrow
`2^t e_i : Y → Z` yields `W.Arrow (realHom (pow2MulSeqHom tSeq)) M Z`. -/
theorem pow2_mul_arrow_of_basis_col_and_scaled_row
    {W : WireOrderSystem} {kSeq : ℕ → ℝ} {NSeq : ℕ → ℕ} {n : ℕ}
    (real : FiniteWireSeqRealization W kSeq NSeq)
    (i : Fin n) (tSeq : ℕ → ℕ)
    (M Z : W.State (real.realObj (MixedSubquotSeq.fullSeq 2 NSeq)))
    (Y : W.State (real.realObj (MixedSubquotSeq.fullSeq (2 * n) NSeq)))
    (hcol : W.Arrow (real.realHom (singleColSeqHom (n := n) (NSeq := NSeq) (fun _ => Pi.single i 1))) M Y)
    (hrow : W.Arrow (real.realHom (rowVecSeqHom (n := n) (NSeq := NSeq) (fun m => Pi.single i ((2 : ℤ) ^ tSeq m)))) Y Z) :
    W.Arrow (real.realHom (pow2MulSeqHom tSeq)) M Z := by
  have hcomp := W.arrow_comp hcol hrow
  rw [← real.realHom_comp] at hcomp
  have heq : real.realHom (fun m =>
      (rowVecSeqHom (n := n) (NSeq := NSeq) (fun k => Pi.single i ((2 : ℤ) ^ tSeq k)) m).comp
        (singleColSeqHom (n := n) (NSeq := NSeq) (fun _ => Pi.single i 1) m)) =
      real.realHom (pow2MulSeqHom tSeq) :=
    real.realHom_eventual_eq _ _ ⟨0, fun m _ => rowVec_comp_singleCol_scaled_basis i tSeq m⟩
  rwa [heq] at hcomp

end WeightShiftScaledRowPart2

/-! #### Part 3: Exact `2^t`-Torsion Conservation, Iterative `D_{s_w + u}` Coldness & `size M ≤ size Z - w` -/

section TorsionColdnessAndWeightSubPart3

/-- Helper: transport `W.size` across an object equality. -/
private lemma wire_size_cast {W : WireOrderSystem} {A B : W.Obj} (h : A = B) (S : W.State A) :
    W.size (h ▸ S) = W.size S := by
  subst h; rfl

/-- General helper: an eventually-bijective realized homomorphism preserves state sizes
(`W.Arrow (realHom φ) A B → W.size A ≤ W.size B`). -/
private lemma real_size_le_of_eventual_bijective_arrow
    {W : WireOrderSystem} {kSeq : ℕ → ℝ} {NSeq : ℕ → ℕ}
    (real : FiniteWireSeqRealization W kSeq NSeq)
    {H₁ H₂ : MixedSubquotSeq NSeq}
    (φ : ∀ m, H₁.carrier m →+ H₂.carrier m)
    (hbij : ∃ m₁ : ℕ, ∀ m : ℕ, m₁ ≤ m → Function.Bijective (φ m))
    (A : W.State (real.realObj H₁)) (B : W.State (real.realObj H₂))
    (harr : W.Arrow (real.realHom φ) A B) :
    W.size A ≤ W.size B := by
  rcases hbij with ⟨m₁, hm₁⟩
  have hsurj_ev : ∃ m₀ : ℕ, ∀ m, m₀ ≤ m → Function.Surjective (φ m) :=
    ⟨m₁, fun m hm => (hm₁ m hm).2⟩
  have hsurj : W.IsSurj (real.realHom φ) := real.realHom_surj φ hsurj_ev
  have hker_log0 : W.logCard (W.kerObj (real.realHom φ)) = 0 := by
    rw [real.real_kerObj φ hsurj_ev]
    apply real.realObj_logCard
    have hcard1 : ∀ m, m₁ ≤ m → Nat.card ((H₁.kerSeq φ).carrier m) = 1 := by
      intro m hm
      have hsub : Subsingleton ((H₁.kerSeq φ).carrier m) := by
        refine ⟨fun x y => ?_⟩
        induction x using QuotientAddGroup.induction_on with | H x =>
        induction y using QuotientAddGroup.induction_on with | H y =>
        have hx0 : φ m (QuotientAddGroup.mk' ((H₁.botSub m).addSubgroupOf (H₁.topSub m))
            ⟨x.1, H₁.kerSub_le_top φ m x.2⟩) = 0 := by
          rcases x.2 with ⟨z, hz0, hzx⟩
          have hzx' : z = ⟨x.1, H₁.kerSub_le_top φ m x.2⟩ := Subtype.ext hzx
          simpa [hzx'] using hz0
        have hy0 : φ m (QuotientAddGroup.mk' ((H₁.botSub m).addSubgroupOf (H₁.topSub m))
            ⟨y.1, H₁.kerSub_le_top φ m y.2⟩) = 0 := by
          rcases y.2 with ⟨z, hz0, hzy⟩
          have hzy' : z = ⟨y.1, H₁.kerSub_le_top φ m y.2⟩ := Subtype.ext hzy
          simpa [hzy'] using hz0
        have heq_q := (hm₁ m hm).1 (hx0.trans hy0.symm)
        have hdiff : -(⟨x.1, H₁.kerSub_le_top φ m x.2⟩ : H₁.topSub m) +
            ⟨y.1, H₁.kerSub_le_top φ m y.2⟩ ∈ (H₁.botSub m).addSubgroupOf (H₁.topSub m) :=
          QuotientAddGroup.eq.mp heq_q
        exact QuotientAddGroup.eq.mpr hdiff
      exact @Nat.card_unique _ ⟨0⟩ hsub
    refine (tendsto_const_nhds (x := (0 : ℝ))).congr' ?_
    rw [Filter.EventuallyEq, Filter.eventually_atTop]
    refine ⟨m₁, fun m hm => ?_⟩
    rw [hcard1 m hm]; simp
  have hker_size0 : W.size (W.kerState (real.realHom φ) A) = 0 := by
    have hle : W.size (W.kerState (real.realHom φ) A) ≤ 0 := by
      calc W.size (W.kerState (real.realHom φ) A)
          ≤ W.size (W.hot _) := W.size_mono (W.le_hot _)
        _ = W.logCard _ := W.size_hot _
        _ = 0 := hker_log0
    have hge : 0 ≤ W.size (W.kerState (real.realHom φ) A) := by
      rw [← W.size_cold]; exact W.size_mono (W.cold_le _)
    exact le_antisymm hle hge
  have hcons := W.size_conservation (real.realHom φ) hsurj A
  rw [hker_size0, zero_add] at hcons
  rw [hcons]
  exact W.size_mono ((W.arrow_iff_pushforward_le (real.realHom φ) hsurj A B).mp harr)

/-- General helper: for an eventually surjective `f : G → K`, `W.kerState (realHom f) X` has the
exact same size as `W.restrict (realHom (G.kerIncl f)) X`. -/
private lemma real_kerState_size_eq_restrict_kerIncl
    {W : WireOrderSystem} {kSeq : ℕ → ℝ} {NSeq : ℕ → ℕ}
    (real : FiniteWireSeqRealization W kSeq NSeq)
    {G K : MixedSubquotSeq NSeq} (f : ∀ m, G.carrier m →+ K.carrier m)
    (hf : ∃ m₀ : ℕ, ∀ m, m₀ ≤ m → Function.Surjective (f m))
    (X : W.State (real.realObj G)) :
    W.size (W.kerState (real.realHom f) X) =
      W.size (W.restrict (real.realHom (G.kerIncl f)) X) := by
  let incl_ker := real.realHom (G.kerIncl f)
  have hincl_ker_inj : W.IsInj incl_ker :=
    real.realHom_inj _ ⟨0, fun m _ => G.subIncl_injective _ _ _ m⟩
  let Kst : W.State (real.realObj (G.kerSeq f)) :=
    real.real_kerObj f hf ▸ W.kerState (real.realHom f) X
  have h1 : W.le (W.restrict incl_ker X) Kst :=
    (real.real_kerState_arrow_iff f hf X (W.restrict incl_ker X)).mpr
      (W.arrow_restrict_incl incl_ker hincl_ker_inj X)
  have h2 : W.le Kst (W.restrict incl_ker X) := by
    apply W.le_of_arrow_id
    rw [W.arrow_restrict_iff incl_ker hincl_ker_inj, W.compHom_id]
    exact (real.real_kerState_arrow_iff f hf X Kst).mp (W.le_refl Kst)
  have heq : W.restrict incl_ker X = Kst := W.le_antisymm h1 h2
  rw [heq]
  exact (wire_size_cast (real.real_kerObj f hf) (W.kerState (real.realHom f) X)).symm

/-- General helper: if `f : G → K` is eventually surjective and `G.kerSub f m = H m` eventually,
then `W.size (W.kerState (realHom f) X) = W.size (W.restrict (realHom (G.subIncl H)) X)`. -/
private lemma real_kerState_size_eq_restrict_subIncl
    {W : WireOrderSystem} {kSeq : ℕ → ℝ} {NSeq : ℕ → ℕ}
    (real : FiniteWireSeqRealization W kSeq NSeq)
    {G K : MixedSubquotSeq NSeq} (f : ∀ m, G.carrier m →+ K.carrier m)
    (hf : ∃ m₀ : ℕ, ∀ m, m₀ ≤ m → Function.Surjective (f m))
    (H : ∀ m, AddSubgroup (Fin G.rank → ZMod (NSeq m)))
    (hbotH : ∀ m, G.botSub m ≤ H m) (hHtop : ∀ m, H m ≤ G.topSub m)
    (hker_ev : ∃ m₁ : ℕ, ∀ m : ℕ, m₁ ≤ m → G.kerSub f m = H m)
    (X : W.State (real.realObj G)) :
    W.size (W.kerState (real.realHom f) X) =
      W.size (W.restrict (real.realHom (G.subIncl H hbotH hHtop)) X) := by
  let ker_seq := G.kerSeq f
  let H_seq := G.subSeq H hbotH hHtop
  let incl_ker := real.realHom (G.kerIncl f)
  let incl_H := real.realHom (G.subIncl H hbotH hHtop)
  have hincl_ker_inj : W.IsInj incl_ker :=
    real.realHom_inj _ ⟨0, fun m _ => G.subIncl_injective _ _ _ m⟩
  have hincl_H_inj : W.IsInj incl_H :=
    real.realHom_inj _ ⟨0, fun m _ => G.subIncl_injective _ _ _ m⟩
  have hsize_ker := real_kerState_size_eq_restrict_kerIncl real f hf X
  rcases hker_ev with ⟨m₁, hm₁⟩
  let φ : ∀ m, ker_seq.carrier m →+ H_seq.carrier m := fun m =>
    if hm : m₁ ≤ m then
      QuotientAddGroup.lift ((G.botSub m).addSubgroupOf (G.kerSub f m))
        { toFun := fun x => QuotientAddGroup.mk' ((G.botSub m).addSubgroupOf (H m))
            ⟨x.1, (hm₁ m hm) ▸ x.2⟩
          map_zero' := by
            change QuotientAddGroup.mk' ((G.botSub m).addSubgroupOf (H m)) 0 = 0
            exact map_zero _
          map_add' := fun x y => by
            change QuotientAddGroup.mk' ((G.botSub m).addSubgroupOf (H m))
              (⟨x.1, (hm₁ m hm) ▸ x.2⟩ + ⟨y.1, (hm₁ m hm) ▸ y.2⟩) = _
            exact map_add _ _ _ }
        (fun x hx => by
          change QuotientAddGroup.mk' ((G.botSub m).addSubgroupOf (H m)) ⟨x.1, (hm₁ m hm) ▸ x.2⟩ = 0
          exact (QuotientAddGroup.eq_zero_iff _).mpr hx)
    else 0
  let ψ : ∀ m, H_seq.carrier m →+ ker_seq.carrier m := fun m =>
    if hm : m₁ ≤ m then
      QuotientAddGroup.lift ((G.botSub m).addSubgroupOf (H m))
        { toFun := fun x => QuotientAddGroup.mk' ((G.botSub m).addSubgroupOf (G.kerSub f m))
            ⟨x.1, (hm₁ m hm).symm ▸ x.2⟩
          map_zero' := by
            change QuotientAddGroup.mk' ((G.botSub m).addSubgroupOf (G.kerSub f m)) 0 = 0
            exact map_zero _
          map_add' := fun x y => by
            change QuotientAddGroup.mk' ((G.botSub m).addSubgroupOf (G.kerSub f m))
              (⟨x.1, (hm₁ m hm).symm ▸ x.2⟩ + ⟨y.1, (hm₁ m hm).symm ▸ y.2⟩) = _
            exact map_add _ _ _ }
        (fun x hx => by
          change QuotientAddGroup.mk' ((G.botSub m).addSubgroupOf (G.kerSub f m))
            ⟨x.1, (hm₁ m hm).symm ▸ x.2⟩ = 0
          exact (QuotientAddGroup.eq_zero_iff _).mpr hx)
    else 0
  have hφ_bij : ∃ m₀, ∀ m, m₀ ≤ m → Function.Bijective (φ m) := by
    refine ⟨m₁, fun m hm => Function.bijective_iff_has_inverse.mpr ⟨ψ m, ?_, ?_⟩⟩
    · intro x
      induction x using QuotientAddGroup.induction_on with | H x =>
      simp only [φ, ψ, hm, ↓reduceDIte]; rfl
    · intro y
      induction y using QuotientAddGroup.induction_on with | H y =>
      simp only [φ, ψ, hm, ↓reduceDIte]; rfl
  have hψ_bij : ∃ m₀, ∀ m, m₀ ≤ m → Function.Bijective (ψ m) := by
    refine ⟨m₁, fun m hm => Function.bijective_iff_has_inverse.mpr ⟨φ m, ?_, ?_⟩⟩
    · intro y
      induction y using QuotientAddGroup.induction_on with | H y =>
      simp only [φ, ψ, hm, ↓reduceDIte]; rfl
    · intro x
      induction x using QuotientAddGroup.induction_on with | H x =>
      simp only [φ, ψ, hm, ↓reduceDIte]; rfl
  have hcomm_φ : W.compHom incl_H (real.realHom φ) = incl_ker := by
    rw [← real.realHom_comp]
    apply real.realHom_eventual_eq
    refine ⟨m₁, fun m hm => ?_⟩
    apply AddMonoidHom.ext; intro x
    induction x using QuotientAddGroup.induction_on with | H x =>
    simp only [φ, hm, ↓reduceDIte]; rfl
  have hcomm_ψ : W.compHom incl_ker (real.realHom ψ) = incl_H := by
    rw [← real.realHom_comp]
    apply real.realHom_eventual_eq
    refine ⟨m₁, fun m hm => ?_⟩
    apply AddMonoidHom.ext; intro y
    induction y using QuotientAddGroup.induction_on with | H y =>
    simp only [ψ, hm, ↓reduceDIte]; rfl
  have harr_φ : W.Arrow (real.realHom φ) (W.restrict incl_ker X) (W.restrict incl_H X) := by
    rw [W.arrow_restrict_iff incl_H hincl_H_inj, hcomm_φ]
    exact W.arrow_restrict_incl incl_ker hincl_ker_inj X
  have harr_ψ : W.Arrow (real.realHom ψ) (W.restrict incl_H X) (W.restrict incl_ker X) := by
    rw [W.arrow_restrict_iff incl_ker hincl_ker_inj, hcomm_ψ]
    exact W.arrow_restrict_incl incl_H hincl_H_inj X
  have hle1 := real_size_le_of_eventual_bijective_arrow real φ hφ_bij _ _ harr_φ
  have hle2 := real_size_le_of_eventual_bijective_arrow real ψ hψ_bij _ _ harr_ψ
  rw [hsize_ker]
  exact le_antisymm hle1 hle2

/-- Helper: in `ZMod (2^(a+b) * ℓ)`, `2^u • y = 0` with `u ≤ a + b` implies
`2^(a + b - u) * ℓ ∣ y.val`. -/
private lemma pow2_mul_ell_dvd_val_of_torsion {a b u ℓ : ℕ} (hℓ : 0 < ℓ) (hu : u ≤ a + b)
    {y : ZMod (2 ^ (a + b) * ℓ)} (hy : (2 ^ u : ℕ) • y = 0) :
    2 ^ (a + b - u) * ℓ ∣ y.val := by
  have hN_pos : 0 < 2 ^ (a + b) * ℓ := Nat.mul_pos (Nat.pow_pos Nat.zero_lt_two) hℓ
  have : NeZero (2 ^ (a + b) * ℓ) := ⟨hN_pos.ne'⟩
  have h0 : ((2 ^ u * y.val : ℕ) : ZMod (2 ^ (a + b) * ℓ)) = 0 := by
    rw [Nat.cast_mul, ZMod.natCast_zmod_val, ← nsmul_eq_mul]
    exact hy
  have hdvd : 2 ^ (a + b) * ℓ ∣ 2 ^ u * y.val := (ZMod.natCast_eq_zero_iff _ _).mp h0
  have hsplit : 2 ^ (a + b) * ℓ = 2 ^ u * (2 ^ (a + b - u) * ℓ) := by
    rw [← mul_assoc, ← pow_add, Nat.add_sub_of_le hu]
  have hdvd' : 2 ^ u * (2 ^ (a + b - u) * ℓ) ∣ 2 ^ u * y.val := hsplit ▸ hdvd
  exact (mul_dvd_mul_iff_left (Nat.pow_pos Nat.zero_lt_two).ne').mp hdvd'

/-- **Exact Finite `2^t`-Torsion Sequence (`D_{t+u} ↠ D_u` with kernel `D_t`):**
For `t + u ≤ a` and `0 < ℓ`, multiplication by `2^t` maps `mixedLowBinSub a b (t + u) ℓ`
surjectively onto `mixedLowBinSub a b u ℓ`, with exact kernel `mixedLowBinSub a b t ℓ`! -/
theorem pow2Mul_lowBinSub_exact {a b t u ℓ : ℕ} (hℓ : 0 < ℓ) (htu : t + u ≤ a) :
    let D_tu := mixedLowBinSub a b (t + u) ℓ
    let D_u := mixedLowBinSub a b u ℓ
    let D_t := mixedLowBinSub a b t ℓ
    (∀ x ∈ D_tu, (2 ^ t : ℕ) • x ∈ D_u) ∧
    (∀ x ∈ D_tu, (2 ^ t : ℕ) • x = 0 ↔ x ∈ D_t) ∧
    (∀ y ∈ D_u, ∃ x ∈ D_tu, (2 ^ t : ℕ) • x = y) := by
  intro D_tu D_u D_t
  have ht_le : t ≤ a := by omega
  have hu_le : u ≤ a := by omega
  have hmin_tu : min (t + u) a = t + u := min_eq_left htu
  have hmin_u : min u a = u := min_eq_left hu_le
  have hmin_t : min t a = t := min_eq_left ht_le
  refine ⟨?_, ?_, ?_⟩
  · intro x hx
    change (2 ^ min u a : ℕ) • ((2 ^ t : ℕ) • x) = 0
    change (2 ^ min (t + u) a : ℕ) • x = 0 at hx
    rw [hmin_u, ← mul_smul, ← pow_add, Nat.add_comm u t, ← hmin_tu]
    exact hx
  · intro x _
    change (2 ^ t : ℕ) • x = 0 ↔ (2 ^ min t a : ℕ) • x = 0
    rw [hmin_t]
  · intro y hy
    have hN_pos : 0 < 2 ^ (a + b) * ℓ := Nat.mul_pos (Nat.pow_pos Nat.zero_lt_two) hℓ
    have : NeZero (2 ^ (a + b) * ℓ) := ⟨hN_pos.ne'⟩
    have hy' : ∀ j : Fin 2, (2 ^ u : ℕ) • y j = 0 := fun j => by
      have h := congrFun hy j
      simpa [hmin_u] using h
    have hdvd_y : ∀ j : Fin 2, 2 ^ t ∣ (y j).val := fun j => by
      have hd1 := pow2_mul_ell_dvd_val_of_torsion hℓ (by omega : u ≤ a + b) (hy' j)
      have hpow_dvd : 2 ^ t ∣ 2 ^ (a + b - u) * ℓ :=
        dvd_mul_of_dvd_left (Nat.pow_dvd_pow 2 (by omega)) ℓ
      exact dvd_trans hpow_dvd hd1
    let x : Fin 2 → ZMod (2 ^ (a + b) * ℓ) := fun j => ((y j).val / 2 ^ t : ℕ)
    have hmul : (2 ^ t : ℕ) • x = y := by
      funext j
      simp only [x, Pi.smul_apply, nsmul_eq_mul]
      have hcast : ((2 ^ t : ℕ) : ZMod (2 ^ (a + b) * ℓ)) *
          (((y j).val / 2 ^ t : ℕ) : ZMod (2 ^ (a + b) * ℓ)) =
          ((2 ^ t * ((y j).val / 2 ^ t) : ℕ) : ZMod (2 ^ (a + b) * ℓ)) := by
        push_cast; rfl
      rw [hcast, Nat.mul_div_cancel' (hdvd_y j), ZMod.natCast_zmod_val]
    have hx_mem : x ∈ D_tu := by
      change (2 ^ min (t + u) a : ℕ) • x = 0
      have hpow_comm : (2 ^ (t + u) : ℕ) = 2 ^ u * 2 ^ t := by rw [Nat.add_comm, pow_add]
      rw [hmin_tu, hpow_comm, mul_smul, hmul]
      change (2 ^ min u a : ℕ) • y = 0 at hy
      rwa [hmin_u] at hy
    exact ⟨x, hx_mem, hmul⟩

/-- **One Conservation Step for `2^t`-Torsion Coldness (`M|_{D_{t+u}}` has same size as `M|_{D_t}`):**
Given `W.Arrow (realHom (pow2MulSeqHom tSeq)) M Z` and `Z` cold on `D(uSeq)`, with
`tSeq m + uSeq m ≤ aSeq m` eventually, proves `W.size (M|_{D(tSeq + uSeq)}) = W.size (M|_{D(tSeq)})`! -/
theorem cold_torsion_step_of_pow2_arrow
    {W : WireOrderSystem} {kSeq : ℕ → ℝ}
    (aSeq bSeq tSeq uSeq ℓSeq : ℕ → ℕ) (hℓ : ∀ m, 0 < ℓSeq m)
    (htu : ∃ m₀ : ℕ, ∀ m : ℕ, m₀ ≤ m → tSeq m + uSeq m ≤ aSeq m)
    (real : FiniteWireSeqRealization W kSeq (fun m => 2 ^ (aSeq m + bSeq m) * ℓSeq m))
    (M Z : W.State (real.realObj (MixedSubquotSeq.fullSeq 2 (fun m => 2 ^ (aSeq m + bSeq m) * ℓSeq m))))
    (harrow : W.Arrow (real.realHom (pow2MulSeqHom tSeq)) M Z)
    (hZ_cold :
      let G := MixedSubquotSeq.fullSeq 2 (fun m => 2 ^ (aSeq m + bSeq m) * ℓSeq m)
      W.size (W.restrict (real.realHom (G.subIncl
        (fun m => mixedLowBinSub (aSeq m) (bSeq m) (uSeq m) (ℓSeq m))
        (fun _ => bot_le) (fun _ => le_top))) Z) = 0) :
    let G := MixedSubquotSeq.fullSeq 2 (fun m => 2 ^ (aSeq m + bSeq m) * ℓSeq m)
    W.size (W.restrict (real.realHom (G.subIncl
      (fun m => mixedLowBinSub (aSeq m) (bSeq m) (tSeq m + uSeq m) (ℓSeq m))
      (fun _ => bot_le) (fun _ => le_top))) M) =
    W.size (W.restrict (real.realHom (G.subIncl
      (fun m => mixedLowBinSub (aSeq m) (bSeq m) (tSeq m) (ℓSeq m))
      (fun _ => bot_le) (fun _ => le_top))) M) := by
  intro G
  let D_tu := fun m => mixedLowBinSub (aSeq m) (bSeq m) (tSeq m + uSeq m) (ℓSeq m)
  let D_u := fun m => mixedLowBinSub (aSeq m) (bSeq m) (uSeq m) (ℓSeq m)
  let D_t := fun m => mixedLowBinSub (aSeq m) (bSeq m) (tSeq m) (ℓSeq m)
  let seq_tu := G.subSeq D_tu (fun _ => bot_le) (fun _ => le_top)
  let seq_u := G.subSeq D_u (fun _ => bot_le) (fun _ => le_top)
  let incl_tu := real.realHom (G.subIncl D_tu (fun _ => bot_le) (fun _ => le_top))
  let incl_u := real.realHom (G.subIncl D_u (fun _ => bot_le) (fun _ => le_top))
  let incl_t := real.realHom (G.subIncl D_t (fun _ => bot_le) (fun _ => le_top))
  have hincl_tu_inj : W.IsInj incl_tu :=
    real.realHom_inj _ ⟨0, fun m _ => G.subIncl_injective D_tu _ _ m⟩
  have hincl_u_inj : W.IsInj incl_u :=
    real.realHom_inj _ ⟨0, fun m _ => G.subIncl_injective D_u _ _ m⟩
  have hincl_t_inj : W.IsInj incl_t :=
    real.realHom_inj _ ⟨0, fun m _ => G.subIncl_injective D_t _ _ m⟩
  rcases htu with ⟨m₀, hm₀⟩
  let f_fin : ∀ m, seq_tu.carrier m →+ seq_u.carrier m := fun m =>
    if hm : m₀ ≤ m then
      QuotientAddGroup.lift ((⊥ : AddSubgroup _).addSubgroupOf (D_tu m))
        { toFun := fun x => QuotientAddGroup.mk' ((⊥ : AddSubgroup _).addSubgroupOf (D_u m))
            ⟨(2 ^ tSeq m : ℕ) • x.1, (pow2Mul_lowBinSub_exact (hℓ m) (hm₀ m hm)).1 x.1 x.2⟩
          map_zero' := by
            have h0 : (⟨(2 ^ tSeq m : ℕ) • (0 : D_tu m).1,
                (pow2Mul_lowBinSub_exact (hℓ m) (hm₀ m hm)).1 (0 : D_tu m).1 (0 : D_tu m).2⟩ : D_u m) = 0 := by
              ext j; simp
            change QuotientAddGroup.mk' ((⊥ : AddSubgroup _).addSubgroupOf (D_u m)) _ = 0
            rw [h0, map_zero]
          map_add' := fun x y => by
            have ha : (⟨(2 ^ tSeq m : ℕ) • (x + y).1,
                (pow2Mul_lowBinSub_exact (hℓ m) (hm₀ m hm)).1 (x + y).1 (x + y).2⟩ : D_u m) =
                ⟨(2 ^ tSeq m : ℕ) • x.1, (pow2Mul_lowBinSub_exact (hℓ m) (hm₀ m hm)).1 x.1 x.2⟩ +
                ⟨(2 ^ tSeq m : ℕ) • y.1, (pow2Mul_lowBinSub_exact (hℓ m) (hm₀ m hm)).1 y.1 y.2⟩ := by
              ext j; simp [smul_add]
            change QuotientAddGroup.mk' ((⊥ : AddSubgroup _).addSubgroupOf (D_u m)) _ =
              QuotientAddGroup.mk' ((⊥ : AddSubgroup _).addSubgroupOf (D_u m)) _ +
              QuotientAddGroup.mk' ((⊥ : AddSubgroup _).addSubgroupOf (D_u m)) _
            rw [ha, map_add] }
        (fun x hx => by
          have hx0 : x.1 = 0 := hx
          have h0 : (⟨(2 ^ tSeq m : ℕ) • x.1,
              (pow2Mul_lowBinSub_exact (hℓ m) (hm₀ m hm)).1 x.1 x.2⟩ : D_u m) = 0 := by
            ext j; simp [hx0]
          change QuotientAddGroup.mk' ((⊥ : AddSubgroup _).addSubgroupOf (D_u m)) _ = 0
          rw [h0, map_zero])
    else 0
  have hcomm : W.compHom incl_u (real.realHom f_fin) =
      W.compHom (real.realHom (pow2MulSeqHom tSeq)) incl_tu := by
    rw [← real.realHom_comp, ← real.realHom_comp]
    apply real.realHom_eventual_eq
    refine ⟨m₀, fun m hm => ?_⟩
    apply AddMonoidHom.ext
    intro x
    induction x using QuotientAddGroup.induction_on with | H x =>
    simp only [f_fin, hm, ↓reduceDIte, pow2MulSeqHom]
    change QuotientAddGroup.mk' ((⊥ : AddSubgroup _).addSubgroupOf (⊤ : AddSubgroup _))
        ⟨(2 ^ tSeq m : ℕ) • x.1, trivial⟩ =
      (2 ^ tSeq m : ℕ) • QuotientAddGroup.mk' ((⊥ : AddSubgroup _).addSubgroupOf (⊤ : AddSubgroup _))
        ⟨x.1, trivial⟩
    rw [← map_nsmul]
    rfl
  have hf_surj_ev : ∃ m₁ : ℕ, ∀ m, m₁ ≤ m → Function.Surjective (f_fin m) := by
    refine ⟨m₀, fun m hm y => ?_⟩
    induction y using QuotientAddGroup.induction_on with | H y =>
    rcases (pow2Mul_lowBinSub_exact (hℓ m) (hm₀ m hm)).2.2 y.1 y.2 with ⟨x, hx, hxy⟩
    refine ⟨QuotientAddGroup.mk' ((⊥ : AddSubgroup _).addSubgroupOf (D_tu m)) ⟨x, hx⟩, ?_⟩
    simp only [f_fin, hm, ↓reduceDIte]
    change QuotientAddGroup.mk' ((⊥ : AddSubgroup _).addSubgroupOf (D_u m))
        ⟨(2 ^ tSeq m : ℕ) • x, _⟩ =
      QuotientAddGroup.mk' ((⊥ : AddSubgroup _).addSubgroupOf (D_u m)) y
    congr 1; exact Subtype.ext hxy
  have hf_surj : W.IsSurj (real.realHom f_fin) := real.realHom_surj f_fin hf_surj_ev
  have hker_eq : ∃ m₁ : ℕ, ∀ m : ℕ, m₁ ≤ m → seq_tu.kerSub f_fin m = D_t m := by
    refine ⟨m₀, fun m hm => ?_⟩
    ext x
    simp only [MixedSubquotSeq.kerSub, AddSubgroup.mem_map, AddSubgroup.mem_comap,
      AddMonoidHom.mem_ker, AddSubgroup.coe_subtype]
    constructor
    · rintro ⟨y, hy0, rfl⟩
      have hfy : f_fin m (QuotientAddGroup.mk' ((⊥ : AddSubgroup _).addSubgroupOf (D_tu m)) y) = 0 := hy0
      simp only [f_fin, hm, ↓reduceDIte] at hfy
      have hmk0 : QuotientAddGroup.mk' ((⊥ : AddSubgroup _).addSubgroupOf (D_u m))
          ⟨(2 ^ tSeq m : ℕ) • y.1, (pow2Mul_lowBinSub_exact (hℓ m) (hm₀ m hm)).1 y.1 y.2⟩ = 0 := hfy
      have hmul0 : (2 ^ tSeq m : ℕ) • y.1 = 0 := (QuotientAddGroup.eq_zero_iff _).mp hmk0
      exact ((pow2Mul_lowBinSub_exact (hℓ m) (hm₀ m hm)).2.1 y.1 y.2).mp hmul0
    · intro hx
      have htu_mem : x ∈ D_tu m := lowBinSub_mono_of_le (Nat.le_add_right (tSeq m) (uSeq m)) hx
      refine ⟨⟨x, htu_mem⟩, ?_, rfl⟩
      change f_fin m (QuotientAddGroup.mk' ((⊥ : AddSubgroup _).addSubgroupOf (D_tu m)) ⟨x, htu_mem⟩) = 0
      simp only [f_fin, hm, ↓reduceDIte]
      have hmul0 : (2 ^ tSeq m : ℕ) • x = 0 :=
        ((pow2Mul_lowBinSub_exact (hℓ m) (hm₀ m hm)).2.1 x htu_mem).mpr hx
      change QuotientAddGroup.mk' ((⊥ : AddSubgroup _).addSubgroupOf (D_u m))
        ⟨(2 ^ tSeq m : ℕ) • x, _⟩ = 0
      exact (QuotientAddGroup.eq_zero_iff _).mpr hmul0
  have hdt_le_dtu : ∀ m, D_t m ≤ D_tu m := fun m => lowBinSub_mono_of_le (Nat.le_add_right _ _)
  let incl_t_tu := real.realHom (seq_tu.subIncl D_t (fun _ => bot_le) hdt_le_dtu)
  have hincl_t_tu_inj : W.IsInj incl_t_tu :=
    real.realHom_inj _ ⟨0, fun m _ => seq_tu.subIncl_injective D_t _ _ m⟩
  have hcomp_t : W.compHom incl_tu incl_t_tu = incl_t := by
    rw [← real.realHom_comp]
    apply real.realHom_eventual_eq
    refine ⟨0, fun m _ => ?_⟩
    apply AddMonoidHom.ext; intro x
    induction x using QuotientAddGroup.induction_on with | H x => rfl
  have harr_res : W.Arrow (real.realHom f_fin) (W.restrict incl_tu M) (W.restrict incl_u Z) := by
    rw [W.arrow_restrict_iff incl_u hincl_u_inj, hcomm]
    exact W.arrow_comp (W.arrow_restrict_incl incl_tu hincl_tu_inj M) harrow
  have hpush_cold : W.size (W.pushforward (real.realHom f_fin) (W.restrict incl_tu M)) = 0 := by
    have hle := (W.arrow_iff_pushforward_le (real.realHom f_fin) hf_surj _ _).mp harr_res
    have hle0 : W.size (W.pushforward (real.realHom f_fin) (W.restrict incl_tu M)) ≤ 0 :=
      (W.size_mono hle).trans_eq hZ_cold
    have hge0 : 0 ≤ W.size (W.pushforward (real.realHom f_fin) (W.restrict incl_tu M)) := by
      rw [← W.size_cold]; exact W.size_mono (W.cold_le _)
    exact le_antisymm hle0 hge0
  have hcons := W.size_conservation (real.realHom f_fin) hf_surj (W.restrict incl_tu M)
  rw [hpush_cold, add_zero] at hcons
  have hker_size := real_kerState_size_eq_restrict_subIncl real f_fin hf_surj_ev D_t
    (fun _ => bot_le) hdt_le_dtu hker_eq (W.restrict incl_tu M)
  have hres_comp : W.restrict incl_t_tu (W.restrict incl_tu M) = W.restrict incl_t M := by
    have hle1 : W.le (W.restrict incl_t_tu (W.restrict incl_tu M)) (W.restrict incl_t M) := by
      apply W.le_of_arrow_id
      change W.Arrow (W.idHom (real.realObj (G.subSeq D_t (fun _ => bot_le) (fun _ => le_top))))
        (W.restrict incl_t_tu (W.restrict incl_tu M)) (W.restrict incl_t M)
      rw [W.arrow_restrict_iff incl_t hincl_t_inj, W.compHom_id, ← hcomp_t]
      exact W.arrow_comp (W.arrow_restrict_incl incl_t_tu hincl_t_tu_inj _)
        (W.arrow_restrict_incl incl_tu hincl_tu_inj M)
    have hle2 : W.le (W.restrict incl_t M) (W.restrict incl_t_tu (W.restrict incl_tu M)) := by
      apply W.le_of_arrow_id
      change W.Arrow (W.idHom (real.realObj (seq_tu.subSeq D_t (fun _ => bot_le) hdt_le_dtu)))
        (W.restrict incl_t M) (W.restrict incl_t_tu (W.restrict incl_tu M))
      rw [W.arrow_restrict_iff incl_t_tu hincl_t_tu_inj, W.compHom_id,
          W.arrow_restrict_iff incl_tu hincl_tu_inj, hcomp_t]
      exact W.arrow_restrict_incl incl_t hincl_t_inj M
    exact W.le_antisymm hle1 hle2
  exact hcons.trans (hker_size.trans (congrArg W.size hres_comp))

/-- Monotonicity of low-binary restriction sizes: `vSeq m ≤ wSeq m` implies
`W.size (M|_{D(vSeq)}) ≤ W.size (M|_{D(wSeq)})`. -/
private lemma size_restrict_lowBinSub_mono
    {W : WireOrderSystem} {kSeq : ℕ → ℝ}
    (aSeq bSeq vSeq wSeq ℓSeq : ℕ → ℕ) (hvw : ∀ m, vSeq m ≤ wSeq m)
    (real : FiniteWireSeqRealization W kSeq (fun m => 2 ^ (aSeq m + bSeq m) * ℓSeq m))
    (M : W.State (real.realObj (MixedSubquotSeq.fullSeq 2 (fun m => 2 ^ (aSeq m + bSeq m) * ℓSeq m)))) :
    let G := MixedSubquotSeq.fullSeq 2 (fun m => 2 ^ (aSeq m + bSeq m) * ℓSeq m)
    W.size (W.restrict (real.realHom (G.subIncl
      (fun m => mixedLowBinSub (aSeq m) (bSeq m) (vSeq m) (ℓSeq m))
      (fun _ => bot_le) (fun _ => le_top))) M) ≤
    W.size (W.restrict (real.realHom (G.subIncl
      (fun m => mixedLowBinSub (aSeq m) (bSeq m) (wSeq m) (ℓSeq m))
      (fun _ => bot_le) (fun _ => le_top))) M) := by
  intro G
  let Dv := fun m => mixedLowBinSub (aSeq m) (bSeq m) (vSeq m) (ℓSeq m)
  let Dw := fun m => mixedLowBinSub (aSeq m) (bSeq m) (wSeq m) (ℓSeq m)
  have hle_sub : ∀ m, Dv m ≤ Dw m := fun m => lowBinSub_mono_of_le (hvw m)
  have hsub := real_quotient_flag_size_sub real G Dv Dw (fun _ => bot_le) hle_sub (fun _ => le_top) M
  have hnn : 0 ≤ W.size (W.restrict (real.realHom ((G.quotSeq Dv (fun _ => bot_le) (fun _ => le_top)).subIncl
      Dw hle_sub (fun _ => le_top)))
      (W.pushforward (real.realHom (G.quotMk Dv (fun _ => bot_le) (fun _ => le_top))) M)) := by
    rw [← W.size_cold]; exact W.size_mono (W.cold_le _)
  linarith [hsub.2.2]

/-- **Bounded-Step Induction for `D_{s_w + u}` and `D_{s_w}` Coldness:**
Given `W.Arrow (pow2MulSeqHom tSeq) M Z` for every `tSeq m ≤ sSeq m`, `Z` cold on `D(uSeq)`,
a constant step count `K : ℕ` with `∀ m, sSeq m ≤ K * uSeq m`, and `sSeq m + uSeq m ≤ aSeq m`
eventually, proves by induction on `k ≤ K` that `M` is cold on `D(sSeq)` AND on `D(sSeq + uSeq)`! -/
theorem cold_torsion_induction_of_pow2_arrows
    {W : WireOrderSystem} {kSeq : ℕ → ℝ}
    (aSeq bSeq sSeq uSeq ℓSeq : ℕ → ℕ) (hℓ : ∀ m, 0 < ℓSeq m)
    (K : ℕ) (hK_cover : ∀ m, sSeq m ≤ K * uSeq m)
    (hsu : ∃ m₀ : ℕ, ∀ m : ℕ, m₀ ≤ m → sSeq m + uSeq m ≤ aSeq m)
    (real : FiniteWireSeqRealization W kSeq (fun m => 2 ^ (aSeq m + bSeq m) * ℓSeq m))
    (M Z : W.State (real.realObj (MixedSubquotSeq.fullSeq 2 (fun m => 2 ^ (aSeq m + bSeq m) * ℓSeq m))))
    (harrows : ∀ tSeq : ℕ → ℕ, (∀ m, tSeq m ≤ sSeq m) →
      W.Arrow (real.realHom (pow2MulSeqHom tSeq)) M Z)
    (hZ_cold :
      let G := MixedSubquotSeq.fullSeq 2 (fun m => 2 ^ (aSeq m + bSeq m) * ℓSeq m)
      W.size (W.restrict (real.realHom (G.subIncl
        (fun m => mixedLowBinSub (aSeq m) (bSeq m) (uSeq m) (ℓSeq m))
        (fun _ => bot_le) (fun _ => le_top))) Z) = 0) :
    let G := MixedSubquotSeq.fullSeq 2 (fun m => 2 ^ (aSeq m + bSeq m) * ℓSeq m)
    W.size (W.restrict (real.realHom (G.subIncl
      (fun m => mixedLowBinSub (aSeq m) (bSeq m) (sSeq m) (ℓSeq m))
      (fun _ => bot_le) (fun _ => le_top))) M) = 0 ∧
    W.size (W.restrict (real.realHom (G.subIncl
      (fun m => mixedLowBinSub (aSeq m) (bSeq m) (sSeq m + uSeq m) (ℓSeq m))
      (fun _ => bot_le) (fun _ => le_top))) M) = 0 := by
  intro G
  have hzero : W.size (W.restrict (real.realHom (G.subIncl
      (fun m => mixedLowBinSub (aSeq m) (bSeq m) 0 (ℓSeq m))
      (fun _ => bot_le) (fun _ => le_top))) M) = 0 := by
    have hlog0 : W.logCard (real.realObj (G.subSeq
        (fun m => mixedLowBinSub (aSeq m) (bSeq m) 0 (ℓSeq m))
        (fun _ => bot_le) (fun _ => le_top))) = 0 := by
      apply real.realObj_logCard
      have hcard1 : ∀ m, Nat.card ((G.subSeq
          (fun m => mixedLowBinSub (aSeq m) (bSeq m) 0 (ℓSeq m))
          (fun _ => bot_le) (fun _ => le_top)).carrier m) = 1 := by
        intro m
        have hsub : Subsingleton ((G.subSeq
            (fun m => mixedLowBinSub (aSeq m) (bSeq m) 0 (ℓSeq m))
            (fun _ => bot_le) (fun _ => le_top)).carrier m) := by
          refine ⟨fun x y => ?_⟩
          induction x using QuotientAddGroup.induction_on with | H x =>
          induction y using QuotientAddGroup.induction_on with | H y =>
          have hx0 : x.1 = 0 := by
            have h := x.2; change (2 ^ min 0 (aSeq m) : ℕ) • x.1 = 0 at h; simpa using h
          have hy0 : y.1 = 0 := by
            have h := y.2; change (2 ^ min 0 (aSeq m) : ℕ) • y.1 = 0 at h; simpa using h
          exact congrArg _ (Subtype.ext (hx0.trans hy0.symm))
        exact @Nat.card_unique _ ⟨0⟩ hsub
      convert (tendsto_const_nhds (x := (0 : ℝ)) (f := Filter.atTop)) using 1
      funext m; rw [hcard1 m]; simp
    have hle : W.size (W.restrict (real.realHom (G.subIncl
        (fun m => mixedLowBinSub (aSeq m) (bSeq m) 0 (ℓSeq m))
        (fun _ => bot_le) (fun _ => le_top))) M) ≤ 0 := by
      calc _ ≤ W.size (W.hot _) := W.size_mono (W.le_hot _)
        _ = W.logCard _ := W.size_hot _
        _ = 0 := hlog0
    have hge : 0 ≤ W.size (W.restrict (real.realHom (G.subIncl
        (fun m => mixedLowBinSub (aSeq m) (bSeq m) 0 (ℓSeq m))
        (fun _ => bot_le) (fun _ => le_top))) M) := by
      rw [← W.size_cold]; exact W.size_mono (W.cold_le _)
    exact le_antisymm hle hge
  have hind : ∀ k : ℕ,
      W.size (W.restrict (real.realHom (G.subIncl
        (fun m => mixedLowBinSub (aSeq m) (bSeq m) (min (sSeq m) (k * uSeq m)) (ℓSeq m))
        (fun _ => bot_le) (fun _ => le_top))) M) = 0 := by
    intro k
    induction k with
    | zero =>
      have h0eq : (fun m => min (sSeq m) (0 * uSeq m)) = (fun _ => 0) := by
        funext m; simp
      have heq_s : (fun m => mixedLowBinSub (aSeq m) (bSeq m) (min (sSeq m) (0 * uSeq m)) (ℓSeq m)) =
          (fun m => mixedLowBinSub (aSeq m) (bSeq m) 0 (ℓSeq m)) := by
        funext m; rw [Nat.zero_mul, Nat.min_zero]
      exact le_antisymm
        ((size_restrict_lowBinSub_mono aSeq bSeq
          (fun m => min (sSeq m) (0 * uSeq m)) (fun _ => 0) ℓSeq (fun m => by simp) real M).trans_eq hzero)
        (by rw [← W.size_cold]; exact W.size_mono (W.cold_le _))
    | succ k ih =>
      let t_k : ℕ → ℕ := fun m => min (sSeq m) (k * uSeq m)
      have ht_le : ∀ m, t_k m ≤ sSeq m := fun m => min_le_left _ _
      have htu_k : ∃ m₀ : ℕ, ∀ m : ℕ, m₀ ≤ m → t_k m + uSeq m ≤ aSeq m := by
        rcases hsu with ⟨m₀, hm₀⟩
        exact ⟨m₀, fun m hm => le_trans (Nat.add_le_add_right (ht_le m) _) (hm₀ m hm)⟩
      have hstep := cold_torsion_step_of_pow2_arrow aSeq bSeq t_k uSeq ℓSeq hℓ htu_k real M Z
        (harrows t_k ht_le) hZ_cold
      have hnext_le : ∀ m, min (sSeq m) ((k + 1) * uSeq m) ≤ t_k m + uSeq m := by
        intro m
        dsimp only [t_k]
        rw [Nat.add_mul, one_mul]
        by_cases h : sSeq m ≤ k * uSeq m
        · rw [min_eq_left h]; exact le_trans (min_le_left _ _) (Nat.le_add_right _ _)
        · rw [min_eq_right (Nat.le_of_not_ge h)]; exact min_le_right _ _
      have hmono := size_restrict_lowBinSub_mono aSeq bSeq
        (fun m => min (sSeq m) ((k + 1) * uSeq m)) (fun m => t_k m + uSeq m) ℓSeq hnext_le real M
      have hge0 : 0 ≤ W.size (W.restrict (real.realHom (G.subIncl
          (fun m => mixedLowBinSub (aSeq m) (bSeq m) (min (sSeq m) ((k + 1) * uSeq m)) (ℓSeq m))
          (fun _ => bot_le) (fun _ => le_top))) M) := by
        rw [← W.size_cold]; exact W.size_mono (W.cold_le _)
      linarith [hstep, ih, hmono]
  have hs_cold : W.size (W.restrict (real.realHom (G.subIncl
      (fun m => mixedLowBinSub (aSeq m) (bSeq m) (sSeq m) (ℓSeq m))
      (fun _ => bot_le) (fun _ => le_top))) M) = 0 := by
    have hle := size_restrict_lowBinSub_mono aSeq bSeq sSeq (fun m => min (sSeq m) (K * uSeq m))
      ℓSeq (fun m => le_min le_rfl (hK_cover m)) real M
    have hge : 0 ≤ W.size (W.restrict (real.realHom (G.subIncl
        (fun m => mixedLowBinSub (aSeq m) (bSeq m) (sSeq m) (ℓSeq m))
        (fun _ => bot_le) (fun _ => le_top))) M) := by
      rw [← W.size_cold]; exact W.size_mono (W.cold_le _)
    linarith [hle, hind K]
  have hsu_step := cold_torsion_step_of_pow2_arrow aSeq bSeq sSeq uSeq ℓSeq hℓ hsu real M Z
    (harrows sSeq (fun _ => le_rfl)) hZ_cold
  exact ⟨hs_cold, hsu_step.trans hs_cold⟩

/-- **Subgroup `2^s G` inside `Fin 2 → ZMod (2^(a+b) * ℓ)`:** -/
def pow2ImageSub (a b s ℓ : ℕ) : AddSubgroup (Fin 2 → ZMod (2 ^ (a + b) * ℓ)) :=
  ((2 ^ s : ℕ) • (AddMonoidHom.id (Fin 2 → ZMod (2 ^ (a + b) * ℓ)))).range

/-- **Weight-Shift Marker Size Bound (`W.size M ≤ W.size Z - w`):**
If `W.Arrow (pow2MulSeqHom sSeq) M Z`, `M` is cold on `D(sSeq)` (with `sSeq m ≤ aSeq m` eventually),
and `Z` projects onto `G / 2^{sSeq} G` with pushforward size `≥ w`, then:
1. `W.size M ≤ W.size (W.restrict incl_{2^{sSeq} G} Z)`, and
2. `W.size M ≤ W.size Z - w`! -/
theorem size_marker_le_size_row_sub_weight
    {W : WireOrderSystem} {kSeq : ℕ → ℝ}
    (aSeq bSeq sSeq ℓSeq : ℕ → ℕ)
    (hs_le : ∃ m₀ : ℕ, ∀ m : ℕ, m₀ ≤ m → sSeq m ≤ aSeq m)
    (real : FiniteWireSeqRealization W kSeq (fun m => 2 ^ (aSeq m + bSeq m) * ℓSeq m))
    (M Z : W.State (real.realObj (MixedSubquotSeq.fullSeq 2 (fun m => 2 ^ (aSeq m + bSeq m) * ℓSeq m))))
    (harrow_s : W.Arrow (real.realHom (pow2MulSeqHom sSeq)) M Z)
    (hM_cold_s :
      let G := MixedSubquotSeq.fullSeq 2 (fun m => 2 ^ (aSeq m + bSeq m) * ℓSeq m)
      W.size (W.restrict (real.realHom (G.subIncl
        (fun m => mixedLowBinSub (aSeq m) (bSeq m) (sSeq m) (ℓSeq m))
        (fun _ => bot_le) (fun _ => le_top))) M) = 0)
    (w : ℝ)
    (hZ_quot_size :
      let G := MixedSubquotSeq.fullSeq 2 (fun m => 2 ^ (aSeq m + bSeq m) * ℓSeq m)
      let Im := fun m => pow2ImageSub (aSeq m) (bSeq m) (sSeq m) (ℓSeq m)
      w ≤ W.size (W.pushforward (real.realHom (G.quotMk Im (fun _ => bot_le) (fun _ => le_top))) Z)) :
    let G := MixedSubquotSeq.fullSeq 2 (fun m => 2 ^ (aSeq m + bSeq m) * ℓSeq m)
    let Im := fun m => pow2ImageSub (aSeq m) (bSeq m) (sSeq m) (ℓSeq m)
    W.size M ≤ W.size (W.restrict (real.realHom (G.subIncl Im (fun _ => bot_le) (fun _ => le_top))) Z) ∧
    W.size M ≤ W.size Z - w := by
  intro G Im
  let im_seq := G.subSeq Im (fun _ => bot_le) (fun _ => le_top)
  let incl_im := real.realHom (G.subIncl Im (fun _ => bot_le) (fun _ => le_top))
  have hincl_im_inj : W.IsInj incl_im :=
    real.realHom_inj _ ⟨0, fun m _ => G.subIncl_injective Im _ _ m⟩
  let surj_im : ∀ m, G.carrier m →+ im_seq.carrier m := fun m =>
    { toFun := fun q =>
        let x := (MixedSubquotSeq.fullSeqEquiv 2 (fun r => 2 ^ (aSeq r + bSeq r) * ℓSeq r) m).symm q
        QuotientAddGroup.mk' ((⊥ : AddSubgroup _).addSubgroupOf (Im m))
          ⟨(2 ^ sSeq m : ℕ) • x, ⟨x, rfl⟩⟩
      map_zero' := by
        have h0 : (⟨(2 ^ sSeq m : ℕ) •
            ((MixedSubquotSeq.fullSeqEquiv 2 (fun r => 2 ^ (aSeq r + bSeq r) * ℓSeq r) m).symm 0),
            ⟨_, rfl⟩⟩ : Im m) = 0 := by
          ext j; simp
        change QuotientAddGroup.mk' ((⊥ : AddSubgroup _).addSubgroupOf (Im m)) _ = 0
        rw [h0, map_zero]
      map_add' := fun q₁ q₂ => by
        have ha : (⟨(2 ^ sSeq m : ℕ) •
            ((MixedSubquotSeq.fullSeqEquiv 2 (fun r => 2 ^ (aSeq r + bSeq r) * ℓSeq r) m).symm (q₁ + q₂)),
            ⟨_, rfl⟩⟩ : Im m) =
            ⟨(2 ^ sSeq m : ℕ) •
              ((MixedSubquotSeq.fullSeqEquiv 2 (fun r => 2 ^ (aSeq r + bSeq r) * ℓSeq r) m).symm q₁),
              ⟨_, rfl⟩⟩ +
            ⟨(2 ^ sSeq m : ℕ) •
              ((MixedSubquotSeq.fullSeqEquiv 2 (fun r => 2 ^ (aSeq r + bSeq r) * ℓSeq r) m).symm q₂),
              ⟨_, rfl⟩⟩ := by
          ext j; simp [map_add, smul_add]
        change QuotientAddGroup.mk' ((⊥ : AddSubgroup _).addSubgroupOf (Im m)) _ =
          QuotientAddGroup.mk' ((⊥ : AddSubgroup _).addSubgroupOf (Im m)) _ +
          QuotientAddGroup.mk' ((⊥ : AddSubgroup _).addSubgroupOf (Im m)) _
        rw [ha, map_add] }
  have hsurj_im_ev : ∃ m₀ : ℕ, ∀ m, m₀ ≤ m → Function.Surjective (surj_im m) := by
    refine ⟨0, fun m _ y => ?_⟩
    induction y using QuotientAddGroup.induction_on with | H y =>
    rcases y.2 with ⟨x, hxy⟩
    refine ⟨(MixedSubquotSeq.fullSeqEquiv 2 (fun r => 2 ^ (aSeq r + bSeq r) * ℓSeq r) m) x, ?_⟩
    change QuotientAddGroup.mk' ((⊥ : AddSubgroup _).addSubgroupOf (Im m))
        ⟨(2 ^ sSeq m : ℕ) •
          ((MixedSubquotSeq.fullSeqEquiv 2 (fun r => 2 ^ (aSeq r + bSeq r) * ℓSeq r) m).symm
            ((MixedSubquotSeq.fullSeqEquiv 2 (fun r => 2 ^ (aSeq r + bSeq r) * ℓSeq r) m) x)),
          _⟩ =
      QuotientAddGroup.mk' ((⊥ : AddSubgroup _).addSubgroupOf (Im m)) y
    congr 1; apply Subtype.ext
    simpa [AddEquiv.symm_apply_apply] using hxy
  have hsurj_im : W.IsSurj (real.realHom surj_im) := real.realHom_surj surj_im hsurj_im_ev
  have hfac : W.compHom incl_im (real.realHom surj_im) = real.realHom (pow2MulSeqHom sSeq) := by
    rw [← real.realHom_comp]
    apply real.realHom_eventual_eq
    refine ⟨0, fun m _ => ?_⟩
    apply AddMonoidHom.ext; intro q
    obtain ⟨x, rfl⟩ := (MixedSubquotSeq.fullSeqEquiv 2 (fun r => 2 ^ (aSeq r + bSeq r) * ℓSeq r) m).surjective q
    change G.subIncl Im (fun _ => bot_le) (fun _ => le_top) m
        (QuotientAddGroup.mk' ((⊥ : AddSubgroup _).addSubgroupOf (Im m))
          ⟨(2 ^ sSeq m : ℕ) •
            ((MixedSubquotSeq.fullSeqEquiv 2 (fun r => 2 ^ (aSeq r + bSeq r) * ℓSeq r) m).symm
              ((MixedSubquotSeq.fullSeqEquiv 2 (fun r => 2 ^ (aSeq r + bSeq r) * ℓSeq r) m) x)), _⟩) =
      (2 ^ sSeq m : ℕ) • (MixedSubquotSeq.fullSeqEquiv 2 (fun r => 2 ^ (aSeq r + bSeq r) * ℓSeq r) m) x
    rw [AddEquiv.symm_apply_apply, ← map_nsmul]
    rfl
  have hker_im : ∃ m₀ : ℕ, ∀ m : ℕ, m₀ ≤ m →
      G.kerSub surj_im m = mixedLowBinSub (aSeq m) (bSeq m) (sSeq m) (ℓSeq m) := by
    rcases hs_le with ⟨m₀, hm₀⟩
    refine ⟨m₀, fun m hm => ?_⟩
    ext x
    simp only [MixedSubquotSeq.kerSub, AddSubgroup.mem_map, AddSubgroup.mem_comap,
      AddMonoidHom.mem_ker, AddSubgroup.coe_subtype]
    constructor
    · rintro ⟨y, hy0, rfl⟩
      have hsy : (MixedSubquotSeq.fullSeqEquiv 2 (fun r => 2 ^ (aSeq r + bSeq r) * ℓSeq r) m).symm
          (QuotientAddGroup.mk' ((⊥ : AddSubgroup _).addSubgroupOf (⊤ : AddSubgroup _)) y) = y.1 :=
        AddEquiv.symm_apply_apply _ y.1
      have hy0' : QuotientAddGroup.mk' ((⊥ : AddSubgroup _).addSubgroupOf (Im m))
          ⟨(2 ^ sSeq m : ℕ) •
            ((MixedSubquotSeq.fullSeqEquiv 2 (fun r => 2 ^ (aSeq r + bSeq r) * ℓSeq r) m).symm
              (QuotientAddGroup.mk' ((⊥ : AddSubgroup _).addSubgroupOf (⊤ : AddSubgroup _)) y)),
            ⟨_, rfl⟩⟩ = 0 := hy0
      have hmul0 : (2 ^ sSeq m : ℕ) •
          ((MixedSubquotSeq.fullSeqEquiv 2 (fun r => 2 ^ (aSeq r + bSeq r) * ℓSeq r) m).symm
            (QuotientAddGroup.mk' ((⊥ : AddSubgroup _).addSubgroupOf (⊤ : AddSubgroup _)) y)) = 0 :=
        (QuotientAddGroup.eq_zero_iff _).mp hy0'
      rw [hsy] at hmul0
      change (2 ^ min (sSeq m) (aSeq m) : ℕ) • y.1 = 0
      rw [min_eq_left (hm₀ m hm)]
      exact hmul0
    · intro hx
      change (2 ^ min (sSeq m) (aSeq m) : ℕ) • x = 0 at hx
      rw [min_eq_left (hm₀ m hm)] at hx
      refine ⟨⟨x, trivial⟩, ?_, rfl⟩
      have hsy : (MixedSubquotSeq.fullSeqEquiv 2 (fun r => 2 ^ (aSeq r + bSeq r) * ℓSeq r) m).symm
          (QuotientAddGroup.mk' ((⊥ : AddSubgroup _).addSubgroupOf (⊤ : AddSubgroup _)) ⟨x, trivial⟩) = x :=
        AddEquiv.symm_apply_apply _ x
      change QuotientAddGroup.mk' ((⊥ : AddSubgroup _).addSubgroupOf (Im m))
          ⟨(2 ^ sSeq m : ℕ) •
            ((MixedSubquotSeq.fullSeqEquiv 2 (fun r => 2 ^ (aSeq r + bSeq r) * ℓSeq r) m).symm
              (QuotientAddGroup.mk' ((⊥ : AddSubgroup _).addSubgroupOf (⊤ : AddSubgroup _)) ⟨x, trivial⟩)),
            _⟩ = 0
      simp only [hsy]
      exact (QuotientAddGroup.eq_zero_iff _).mpr hx
  have harr_im : W.Arrow (real.realHom surj_im) M (W.restrict incl_im Z) := by
    rw [W.arrow_restrict_iff incl_im hincl_im_inj, hfac]
    exact harrow_s
  have hpush_le : W.size (W.pushforward (real.realHom surj_im) M) ≤
      W.size (W.restrict incl_im Z) :=
    W.size_mono ((W.arrow_iff_pushforward_le (real.realHom surj_im) hsurj_im M _).mp harr_im)
  have hcons_M := W.size_conservation (real.realHom surj_im) hsurj_im M
  have hker_M := real_kerState_size_eq_restrict_subIncl real surj_im hsurj_im_ev
    (fun m => mixedLowBinSub (aSeq m) (bSeq m) (sSeq m) (ℓSeq m))
    (fun _ => bot_le) (fun _ => le_top) hker_im M
  have hM_le_res : W.size M ≤ W.size (W.restrict incl_im Z) := by
    linarith [hcons_M, hker_M, hM_cold_s, hpush_le]
  let q_Im_ev : ∃ m₀ : ℕ, ∀ m, m₀ ≤ m → Function.Surjective (G.quotMk Im (fun _ => bot_le) (fun _ => le_top) m) :=
    ⟨0, fun m _ => G.quotMk_surjective Im (fun _ => bot_le) (fun _ => le_top) m⟩
  let q_Im := real.realHom (G.quotMk Im (fun _ => bot_le) (fun _ => le_top))
  have hq_Im_surj : W.IsSurj q_Im := real.realHom_surj _ q_Im_ev
  have hcons_Z := W.size_conservation q_Im hq_Im_surj Z
  have hker_Z := real_kerState_size_eq_restrict_subIncl real
    (G.quotMk Im (fun _ => bot_le) (fun _ => le_top)) q_Im_ev Im (fun _ => bot_le) (fun _ => le_top)
    ⟨0, fun m _ => G.kerSub_quotMk Im (fun _ => bot_le) (fun _ => le_top) m⟩ Z
  exact ⟨hM_le_res, by linarith [hcons_Z, hker_Z, hZ_quot_size]⟩

end TorsionColdnessAndWeightSubPart3

/-! #### Part 4: Coordinate-Projection Peeling & Combined Strict Bound Below Ambient Capacity -/

section CoordinatePeelingAndCombinedBoundPart4

/-- Coordinate-pair projection `fullSeq (2 * d) NSeq →+ fullSeq 2 NSeq` extracting pair `k : Fin d`
from the two-half representation `(Fin d → ZMod N) × (Fin d → ZMod N)` (`x_k, x_{d + k}`). -/
noncomputable def twoCoordProjSeqHom {d : ℕ} {NSeq : ℕ → ℕ} (k : Fin d) (m : ℕ) :
    (MixedSubquotSeq.fullSeq (2 * d) NSeq).carrier m →+
      (MixedSubquotSeq.fullSeq 2 NSeq).carrier m :=
  ((MixedSubquotSeq.fullSeqEquiv 2 NSeq m).toAddMonoidHom.comp
    { toFun := fun x j =>
        if j.1 = 0 then x ⟨k.1, by omega⟩ else x ⟨d + k.1, by omega⟩
      map_zero' := by funext j; split_ifs <;> rfl
      map_add' := fun u v => by funext j; simp only [Pi.add_apply]; split_ifs <;> rfl }).comp
    (MixedSubquotSeq.fullSeqEquiv (2 * d) NSeq m).symm.toAddMonoidHom

/-- Prefix inclusion `fullSeq (2 * d) NSeq ↪ fullSeq (2 * (d + 1)) NSeq` placing zeros at the
last coordinate pair (`d` and `2*d + 1`). -/
noncomputable def twoCoordInitInclSeqHom {d : ℕ} {NSeq : ℕ → ℕ} (m : ℕ) :
    (MixedSubquotSeq.fullSeq (2 * d) NSeq).carrier m →+
      (MixedSubquotSeq.fullSeq (2 * (d + 1)) NSeq).carrier m :=
  ((MixedSubquotSeq.fullSeqEquiv (2 * (d + 1)) NSeq m).toAddMonoidHom.comp
    { toFun := fun x idx =>
        if h1 : idx.1 < d then x ⟨idx.1, by omega⟩
        else if h2 : idx.1 = d then 0
        else if h3 : idx.1 < 2 * d + 1 then x ⟨idx.1 - 1, by omega⟩
        else 0
      map_zero' := by
        funext idx; split_ifs <;> rfl
      map_add' := fun u v => by
        funext idx; simp only [Pi.add_apply]; split_ifs <;> simp }).comp
    (MixedSubquotSeq.fullSeqEquiv (2 * d) NSeq m).symm.toAddMonoidHom

private lemma twoCoordProj_surjective {d : ℕ} {NSeq : ℕ → ℕ} (k : Fin d) (m : ℕ) :
    Function.Surjective (twoCoordProjSeqHom (d := d) (NSeq := NSeq) k m) := by
  intro y
  let yv := (MixedSubquotSeq.fullSeqEquiv 2 NSeq m).symm y
  let xv : Fin (2 * d) → ZMod (NSeq m) := fun idx =>
    if idx.1 = k.1 then yv 0 else if idx.1 = d + k.1 then yv 1 else 0
  refine ⟨(MixedSubquotSeq.fullSeqEquiv (2 * d) NSeq m) xv, ?_⟩
  apply (MixedSubquotSeq.fullSeqEquiv 2 NSeq m).symm.injective
  funext j
  simp only [twoCoordProjSeqHom, AddMonoidHom.comp_apply, AddEquiv.coe_toAddMonoidHom,
    AddEquiv.symm_apply_apply, AddMonoidHom.coe_mk, ZeroHom.coe_mk, xv, yv]
  have hd_pos : 0 < d := Nat.lt_of_le_of_lt (Nat.zero_le _) k.2
  fin_cases j
  · simp
  · have hne : d + k.1 ≠ k.1 := by omega
    simp [hd_pos.ne']

private lemma twoCoordInitIncl_injective {d : ℕ} {NSeq : ℕ → ℕ} (m : ℕ) :
    Function.Injective (twoCoordInitInclSeqHom (d := d) (NSeq := NSeq) m) := by
  intro x₁ x₂ h
  have hv := congrArg (MixedSubquotSeq.fullSeqEquiv (2 * (d + 1)) NSeq m).symm h
  apply (MixedSubquotSeq.fullSeqEquiv (2 * d) NSeq m).symm.injective
  funext idx
  have hidx_lt : idx.1 < 2 * d := idx.2
  by_cases hlt : idx.1 < d
  · have h1 := congrFun hv ⟨idx.1, by omega⟩
    simpa [twoCoordInitInclSeqHom, hlt] using h1
  · have h1 := congrFun hv ⟨idx.1 + 1, by omega⟩
    have hn1 : ¬ idx.1 + 1 < d := by omega
    have hn2 : idx.1 + 1 ≠ d := by omega
    have h3 : idx.1 + 1 < 2 * d + 1 := by omega
    have hsub : idx.1 + 1 - 1 = idx.1 := by omega
    simpa [twoCoordInitInclSeqHom, hn1, hn2, h3, hsub] using h1

private lemma twoCoordProj_comp_initIncl {d : ℕ} {NSeq : ℕ → ℕ} (k : Fin d) (m : ℕ) :
    (twoCoordProjSeqHom (d := d + 1) (NSeq := NSeq) k.castSucc m).comp
      (twoCoordInitInclSeqHom (d := d) (NSeq := NSeq) m) =
    twoCoordProjSeqHom (d := d) (NSeq := NSeq) k m := by
  apply AddMonoidHom.ext; intro x
  apply (MixedSubquotSeq.fullSeqEquiv 2 NSeq m).symm.injective
  funext j
  simp only [AddMonoidHom.comp_apply, twoCoordProjSeqHom, twoCoordInitInclSeqHom,
    AddEquiv.coe_toAddMonoidHom, AddEquiv.symm_apply_apply, AddMonoidHom.coe_mk, ZeroHom.coe_mk,
    Fin.val_castSucc]
  have hk : k.1 < d := k.2
  fin_cases j
  · simp [hk]
  · have hn1 : ¬ (d + 1 + k.1 < d) := by omega
    have hn2 : d + 1 + k.1 ≠ d := by omega
    have h3 : d + 1 + k.1 < 2 * d + 1 := by omega
    have hsub : d + 1 + k.1 - 1 = d + k.1 := by omega
    simp [hn1, hn2, h3, hsub]

/-- **Coordinate-Projection Peeling Inequality (`W.size J ≤ ∑ k : Fin d, W.size (M k)`):**
For ANY dimension `d : ℕ`, state `J` on `fullSeq (2 * d) NSeq`, and coordinate target states
`M : Fin d → State (fullSeq 2 NSeq)` receiving the coordinate-pair projections `twoCoordProjSeqHom k`,
proves `W.size J ≤ ∑ k : Fin d, W.size (M k)` directly by induction on `d` using `W.size_conservation`! -/
theorem size_fullSeq_le_sum_coord_proj
    {W : WireOrderSystem} {kSeq : ℕ → ℝ} {NSeq : ℕ → ℕ}
    (real : FiniteWireSeqRealization W kSeq NSeq) :
    ∀ (d : ℕ)
      (J : W.State (real.realObj (MixedSubquotSeq.fullSeq (2 * d) NSeq)))
      (M : Fin d → W.State (real.realObj (MixedSubquotSeq.fullSeq 2 NSeq))),
      (∀ k : Fin d, W.Arrow (real.realHom (twoCoordProjSeqHom (d := d) (NSeq := NSeq) k)) J (M k)) →
      W.size J ≤ ∑ k : Fin d, W.size (M k) := by
  intro d
  induction d with
  | zero =>
    intro J M _
    simp only [Finset.univ_eq_empty, Finset.sum_empty]
    have hlog0 : W.logCard (real.realObj (MixedSubquotSeq.fullSeq (2 * 0) NSeq)) = 0 := by
      apply real.realObj_logCard
      have hcard1 : ∀ m, Nat.card ((MixedSubquotSeq.fullSeq (2 * 0) NSeq).carrier m) = 1 := by
        intro m
        have hsub : Subsingleton ((MixedSubquotSeq.fullSeq (2 * 0) NSeq).carrier m) := by
          refine ⟨fun x y => ?_⟩
          apply (MixedSubquotSeq.fullSeqEquiv 0 NSeq m).symm.injective
          funext i; exact Fin.elim0 i
        exact @Nat.card_unique _ ⟨0⟩ hsub
      convert (tendsto_const_nhds (x := (0 : ℝ)) (f := Filter.atTop)) using 1
      funext m; rw [hcard1 m]; simp
    calc W.size J ≤ W.size (W.hot _) := W.size_mono (W.le_hot J)
      _ = W.logCard _ := W.size_hot _
      _ = 0 := hlog0
  | succ d ih =>
    intro J M hproj
    let U_next := MixedSubquotSeq.fullSeq (2 * (d + 1)) NSeq
    let U_prev := MixedSubquotSeq.fullSeq (2 * d) NSeq
    let p_last := twoCoordProjSeqHom (d := d + 1) (NSeq := NSeq) (Fin.last d)
    have hp_surj_ev : ∃ m₀ : ℕ, ∀ m, m₀ ≤ m → Function.Surjective (p_last m) :=
      ⟨0, fun m _ => twoCoordProj_surjective (Fin.last d) m⟩
    have hp_surj : W.IsSurj (real.realHom p_last) := real.realHom_surj p_last hp_surj_ev
    let i_init := twoCoordInitInclSeqHom (d := d) (NSeq := NSeq)
    have hi_inj : W.IsInj (real.realHom i_init) :=
      real.realHom_inj i_init ⟨0, fun m _ => twoCoordInitIncl_injective m⟩
    let J_prev : W.State (real.realObj U_prev) := W.restrict (real.realHom i_init) J
    have hproj_prev : ∀ k : Fin d,
        W.Arrow (real.realHom (twoCoordProjSeqHom (d := d) (NSeq := NSeq) k))
          J_prev (M k.castSucc) := by
      intro k
      have hcomp := W.arrow_comp (W.arrow_restrict_incl (real.realHom i_init) hi_inj J)
        (hproj k.castSucc)
      rw [← real.realHom_comp] at hcomp
      have heq : real.realHom (fun m =>
          (twoCoordProjSeqHom (d := d + 1) (NSeq := NSeq) k.castSucc m).comp (i_init m)) =
          real.realHom (twoCoordProjSeqHom (d := d) (NSeq := NSeq) k) :=
        real.realHom_eventual_eq _ _ ⟨0, fun m _ => twoCoordProj_comp_initIncl k m⟩
      rwa [heq] at hcomp
    have hih := ih J_prev (fun k => M k.castSucc) hproj_prev
    let ker_seq := U_next.kerSeq p_last
    let incl_ker := real.realHom (U_next.kerIncl p_last)
    have hincl_ker_inj : W.IsInj incl_ker :=
      real.realHom_inj _ ⟨0, fun m _ => U_next.subIncl_injective _ _ _ m⟩
    have hker_mem : ∀ (m : ℕ) (x : Fin (2 * (d + 1)) → ZMod (NSeq m)),
        x ∈ U_next.kerSub p_last m ↔
          x ⟨d, by omega⟩ = 0 ∧ x ⟨2 * d + 1, by omega⟩ = 0 := by
      intro m x
      constructor
      · rintro ⟨y, hy0, rfl⟩
        let yv : Fin (2 * (d + 1)) → ZMod (NSeq m) := y.1
        have hy0' : p_last m ((MixedSubquotSeq.fullSeqEquiv (2 * (d + 1)) NSeq m) yv) = 0 := hy0
        have hv := congrArg (MixedSubquotSeq.fullSeqEquiv 2 NSeq m).symm hy0'
        have h0 := congrFun hv 0
        have h1 := congrFun hv 1
        refine ⟨?_, ?_⟩
        · simpa [p_last, twoCoordProjSeqHom, Fin.last] using h0
        · have hidx : d + 1 + d = 2 * d + 1 := by omega
          simpa [p_last, twoCoordProjSeqHom, Fin.last, hidx] using h1
      · rintro ⟨hx0, hx1⟩
        refine ⟨⟨x, trivial⟩, ?_, rfl⟩
        change p_last m ((MixedSubquotSeq.fullSeqEquiv (2 * (d + 1)) NSeq m) x) = 0
        apply (MixedSubquotSeq.fullSeqEquiv 2 NSeq m).symm.injective
        funext j
        fin_cases j
        · simpa [p_last, twoCoordProjSeqHom, Fin.last] using hx0
        · have hidx : d + 1 + d = 2 * d + 1 := by omega
          simpa [p_last, twoCoordProjSeqHom, Fin.last, hidx] using hx1
    have hi_in_ker : ∀ (m : ℕ) (q : U_prev.carrier m),
        (MixedSubquotSeq.fullSeqEquiv (2 * (d + 1)) NSeq m).symm (i_init m q) ∈
          U_next.kerSub p_last m := fun m q => by
      rw [hker_mem]
      refine ⟨?_, ?_⟩
      · simp [i_init, twoCoordInitInclSeqHom]
      · have hn1 : ¬ (2 * d + 1 < d) := by omega
        have hn2 : 2 * d + 1 ≠ d := by omega
        simp [i_init, twoCoordInitInclSeqHom, hn1, hn2]
    let φ : ∀ m, U_prev.carrier m →+ ker_seq.carrier m := fun m =>
      { toFun := fun q =>
          QuotientAddGroup.mk' ((⊥ : AddSubgroup _).addSubgroupOf (U_next.kerSub p_last m))
            ⟨(MixedSubquotSeq.fullSeqEquiv (2 * (d + 1)) NSeq m).symm (i_init m q), hi_in_ker m q⟩
        map_zero' := by
          have h0 : (⟨(MixedSubquotSeq.fullSeqEquiv (2 * (d + 1)) NSeq m).symm (i_init m 0),
              hi_in_ker m 0⟩ : U_next.kerSub p_last m) = 0 := by
            apply Subtype.ext
            change (MixedSubquotSeq.fullSeqEquiv (2 * (d + 1)) NSeq m).symm (i_init m 0) = 0
            rw [map_zero, map_zero]
          change QuotientAddGroup.mk' ((⊥ : AddSubgroup _).addSubgroupOf (U_next.kerSub p_last m)) _ = 0
          rw [h0, map_zero]
        map_add' := fun q₁ q₂ => by
          have ha : (⟨(MixedSubquotSeq.fullSeqEquiv (2 * (d + 1)) NSeq m).symm (i_init m (q₁ + q₂)),
              hi_in_ker m (q₁ + q₂)⟩ : U_next.kerSub p_last m) =
              ⟨(MixedSubquotSeq.fullSeqEquiv (2 * (d + 1)) NSeq m).symm (i_init m q₁), hi_in_ker m q₁⟩ +
              ⟨(MixedSubquotSeq.fullSeqEquiv (2 * (d + 1)) NSeq m).symm (i_init m q₂), hi_in_ker m q₂⟩ := by
            apply Subtype.ext
            change (MixedSubquotSeq.fullSeqEquiv (2 * (d + 1)) NSeq m).symm (i_init m (q₁ + q₂)) =
              (MixedSubquotSeq.fullSeqEquiv (2 * (d + 1)) NSeq m).symm (i_init m q₁) +
              (MixedSubquotSeq.fullSeqEquiv (2 * (d + 1)) NSeq m).symm (i_init m q₂)
            rw [map_add, map_add]
          change QuotientAddGroup.mk' ((⊥ : AddSubgroup _).addSubgroupOf (U_next.kerSub p_last m)) _ =
            QuotientAddGroup.mk' ((⊥ : AddSubgroup _).addSubgroupOf (U_next.kerSub p_last m)) _ +
            QuotientAddGroup.mk' ((⊥ : AddSubgroup _).addSubgroupOf (U_next.kerSub p_last m)) _
          rw [ha, map_add] }
    let toPrevVec : ∀ (m : ℕ), (Fin (2 * (d + 1)) → ZMod (NSeq m)) → (Fin (2 * d) → ZMod (NSeq m)) :=
      fun _ y idx =>
        have _ := idx.2
        if idx.1 < d then y ⟨idx.1, by omega⟩ else y ⟨idx.1 + 1, by omega⟩
    let ψ : ∀ m, ker_seq.carrier m →+ U_prev.carrier m := fun m =>
      QuotientAddGroup.lift ((⊥ : AddSubgroup _).addSubgroupOf (U_next.kerSub p_last m))
        { toFun := fun y => (MixedSubquotSeq.fullSeqEquiv (2 * d) NSeq m) (toPrevVec m y.1)
          map_zero' := by
            have h0 : toPrevVec m (0 : Fin (2 * (d + 1)) → ZMod (NSeq m)) = 0 := by
              funext idx; dsimp only [toPrevVec]; split_ifs <;> rfl
            change (MixedSubquotSeq.fullSeqEquiv (2 * d) NSeq m) (toPrevVec m 0) = 0
            rw [h0, map_zero]
          map_add' := fun a b => by
            have ha : toPrevVec m (a + b).1 = toPrevVec m a.1 + toPrevVec m b.1 := by
              funext idx; dsimp only [toPrevVec]; simp only [AddSubgroup.coe_add, Pi.add_apply]; split_ifs <;> rfl
            change (MixedSubquotSeq.fullSeqEquiv (2 * d) NSeq m) (toPrevVec m (a + b).1) = _
            rw [ha, map_add] }
        (fun y hy => by
          have hy0 : y.1 = 0 := hy
          have h0 : toPrevVec m y.1 = 0 := by
            rw [hy0]; funext idx; dsimp only [toPrevVec]; split_ifs <;> rfl
          change (MixedSubquotSeq.fullSeqEquiv (2 * d) NSeq m) (toPrevVec m y.1) = 0
          rw [h0, map_zero])
    have hroundtrip : ∀ (m : ℕ) (y : Fin (2 * (d + 1)) → ZMod (NSeq m)),
        y ⟨d, by omega⟩ = 0 → y ⟨2 * d + 1, by omega⟩ = 0 →
        (MixedSubquotSeq.fullSeqEquiv (2 * (d + 1)) NSeq m).symm
          (i_init m ((MixedSubquotSeq.fullSeqEquiv (2 * d) NSeq m) (toPrevVec m y))) = y := by
      intro m y hy_d hy_2d1
      funext idx
      have hidx_lt : idx.1 < 2 * (d + 1) := idx.2
      simp only [i_init, twoCoordInitInclSeqHom, AddMonoidHom.comp_apply,
        AddEquiv.coe_toAddMonoidHom, AddEquiv.symm_apply_apply, AddMonoidHom.coe_mk, ZeroHom.coe_mk]
      split_ifs with h1 h2 h3
      · simp [h1, toPrevVec]
      · have hidx_eq : idx = ⟨d, by omega⟩ := Fin.ext h2
        rw [hidx_eq, hy_d]
      · dsimp only [toPrevVec]
        split_ifs with hn
        · omega
        · congr 1; exact Fin.ext (by dsimp; omega)
      · have hidx_eq : idx = ⟨2 * d + 1, by omega⟩ := Fin.ext (by dsimp; omega)
        rw [hidx_eq, hy_2d1]
    have hψ_bij : ∃ m₀, ∀ m, m₀ ≤ m → Function.Bijective (ψ m) := by
      refine ⟨0, fun m _ => Function.bijective_iff_has_inverse.mpr ⟨φ m, ?_, ?_⟩⟩
      · intro y
        induction y using QuotientAddGroup.induction_on with | H y =>
        rcases (hker_mem m y.1).mp y.2 with ⟨hy_d, hy_2d1⟩
        change QuotientAddGroup.mk' ((⊥ : AddSubgroup _).addSubgroupOf (U_next.kerSub p_last m)) _ =
          QuotientAddGroup.mk' ((⊥ : AddSubgroup _).addSubgroupOf (U_next.kerSub p_last m)) y
        congr 1; exact Subtype.ext (hroundtrip m y.1 hy_d hy_2d1)
      · intro q
        apply (MixedSubquotSeq.fullSeqEquiv (2 * d) NSeq m).symm.injective
        funext idx
        have hidx_lt : idx.1 < 2 * d := idx.2
        have h1 : (MixedSubquotSeq.fullSeqEquiv (2 * d) NSeq m).symm (ψ m (φ m q)) =
            toPrevVec m ((MixedSubquotSeq.fullSeqEquiv (2 * (d + 1)) NSeq m).symm (i_init m q)) :=
          AddEquiv.symm_apply_apply _ _
        rw [h1]
        dsimp only [toPrevVec]
        by_cases hlt : idx.1 < d
        · simp [hlt, i_init, twoCoordInitInclSeqHom]
        · have hn1 : ¬ (idx.1 + 1 < d) := by omega
          have hn2 : idx.1 + 1 ≠ d := by omega
          have hsub : idx.1 + 1 - 1 = idx.1 := by omega
          simp [hlt, i_init, twoCoordInitInclSeqHom, hn1, hn2, hsub]
    have hcomm_ψ : W.compHom (real.realHom i_init) (real.realHom ψ) = incl_ker := by
      rw [← real.realHom_comp]
      apply real.realHom_eventual_eq
      refine ⟨0, fun m _ => ?_⟩
      apply AddMonoidHom.ext; intro y
      induction y using QuotientAddGroup.induction_on with | H y =>
      rcases (hker_mem m y.1).mp y.2 with ⟨hy_d, hy_2d1⟩
      apply (MixedSubquotSeq.fullSeqEquiv (2 * (d + 1)) NSeq m).symm.injective
      let yv : Fin (2 * (d + 1)) → ZMod (NSeq m) := y.1
      change (MixedSubquotSeq.fullSeqEquiv (2 * (d + 1)) NSeq m).symm
          (i_init m ((MixedSubquotSeq.fullSeqEquiv (2 * d) NSeq m) (toPrevVec m yv))) =
        (MixedSubquotSeq.fullSeqEquiv (2 * (d + 1)) NSeq m).symm
          ((MixedSubquotSeq.fullSeqEquiv (2 * (d + 1)) NSeq m) yv)
      rw [AddEquiv.symm_apply_apply]
      exact hroundtrip m yv hy_d hy_2d1
    have harr_ψ : W.Arrow (real.realHom ψ) (W.restrict incl_ker J) J_prev := by
      rw [W.arrow_restrict_iff (real.realHom i_init) hi_inj, hcomm_ψ]
      exact W.arrow_restrict_incl incl_ker hincl_ker_inj J
    have hker_le_prev : W.size (W.restrict incl_ker J) ≤ W.size J_prev :=
      real_size_le_of_eventual_bijective_arrow real ψ hψ_bij _ _ harr_ψ
    have hker_size_eq : W.size (W.kerState (real.realHom p_last) J) = W.size (W.restrict incl_ker J) :=
      real_kerState_size_eq_restrict_kerIncl real p_last hp_surj_ev J
    have hpush_le_last : W.size (W.pushforward (real.realHom p_last) J) ≤ W.size (M (Fin.last d)) :=
      W.size_mono ((W.arrow_iff_pushforward_le (real.realHom p_last) hp_surj J _).mp (hproj (Fin.last d)))
    have hcons := W.size_conservation (real.realHom p_last) hp_surj J
    rw [Fin.sum_univ_castSucc]
    linarith [hcons, hker_size_eq, hker_le_prev, hih, hpush_le_last]

/-- **Combined Weight-Shift Product & Packet-Increment Size Bounds Below Ambient Capacity:**
Combines coordinate-projection peeling (`size_fullSeq_le_sum_coord_proj`), the weight-shift marker
bound `W.size (M k) ≤ W.size Z - w`, the zero-cut/hot-mod-`ℓ` target size
`W.size Z = 2 * (C + h_idx + 1 / ν)`, `h_idx ≤ R₀`, and unit margin `1 ≤ B - R₀` to prove:
1. `W.size J ≤ d * (W.size Z - w) = 2 * d * (C - w / 2 + h_idx + 1 / ν)`,
2. For `1 ≤ d`, `W.size J < 2 * d * (B + C + 1 / ν)` — strictly below ambient capacity, so
   `J ≠ W.hot U` whenever `W.logCard U = 2 * d * (B + C + 1 / ν)`! -/
theorem combined_prod_size_lt_ambient_of_weight_shift
    {W : WireOrderSystem} {kSeq : ℕ → ℝ} {NSeq : ℕ → ℕ}
    (real : FiniteWireSeqRealization W kSeq NSeq)
    {d : ℕ} (hd : 1 ≤ d)
    {B C R₀ h_idx ν w : ℝ} (hw : 0 ≤ w) (h_le_R₀ : h_idx ≤ R₀) (hunit : 1 ≤ B - R₀)
    (J : W.State (real.realObj (MixedSubquotSeq.fullSeq (2 * d) NSeq)))
    (M : Fin d → W.State (real.realObj (MixedSubquotSeq.fullSeq 2 NSeq)))
    (Z : W.State (real.realObj (MixedSubquotSeq.fullSeq 2 NSeq)))
    (hproj : ∀ k : Fin d, W.Arrow (real.realHom (twoCoordProjSeqHom (d := d) (NSeq := NSeq) k)) J (M k))
    (hM_le : ∀ k : Fin d, W.size (M k) ≤ W.size Z - w)
    (hZ_size : W.size Z = 2 * (C + h_idx + 1 / ν)) :
    W.size J ≤ (d : ℝ) * (W.size Z - w) ∧
    W.size J ≤ 2 * (d : ℝ) * (C - w / 2 + h_idx + 1 / ν) ∧
    W.size J < 2 * (d : ℝ) * (B + C + 1 / ν) ∧
    (W.logCard (real.realObj (MixedSubquotSeq.fullSeq (2 * d) NSeq)) =
      2 * (d : ℝ) * (B + C + 1 / ν) →
      J ≠ W.hot (real.realObj (MixedSubquotSeq.fullSeq (2 * d) NSeq))) := by
  have hpeel := size_fullSeq_le_sum_coord_proj real d J M hproj
  have hsum_le : ∑ k : Fin d, W.size (M k) ≤ (d : ℝ) * (W.size Z - w) := by
    calc ∑ k : Fin d, W.size (M k)
        ≤ ∑ _k : Fin d, (W.size Z - w) := Finset.sum_le_sum fun k _ => hM_le k
      _ = (d : ℝ) * (W.size Z - w) := by simp [mul_sub]
  have h1 : W.size J ≤ (d : ℝ) * (W.size Z - w) := hpeel.trans hsum_le
  have h2 : W.size J ≤ 2 * (d : ℝ) * (C - w / 2 + h_idx + 1 / ν) := by
    calc W.size J ≤ (d : ℝ) * (W.size Z - w) := h1
      _ = 2 * (d : ℝ) * (C - w / 2 + h_idx + 1 / ν) := by rw [hZ_size]; ring
  have hd_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr (Nat.lt_of_lt_of_le Nat.zero_lt_one hd)
  have hgap : C - w / 2 + h_idx + 1 / ν < B + C + 1 / ν := by linarith
  have h3 : W.size J < 2 * (d : ℝ) * (B + C + 1 / ν) :=
    lt_of_le_of_lt h2 (mul_lt_mul_of_pos_left hgap (by positivity))
  refine ⟨h1, h2, h3, fun hlog hhot => ?_⟩
  have hs := congrArg W.size hhot
  rw [W.size_hot, hlog] at hs
  linarith

end CoordinatePeelingAndCombinedBoundPart4

end

end IntegralMTBrauer
