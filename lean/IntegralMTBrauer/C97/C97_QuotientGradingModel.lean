-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import IntegralMTBrauer.Defs.MixedTransport
public import IntegralMTBrauer.Defs.C97Interfaces
public import IntegralMTBrauer.C97.C97_BoxWireModel
public import IntegralMTBrauer.C97.C97_IndependentGrading
public import IntegralMTBrauer.C97.C97_MixedExtensionCore

import Mathlib.Topology.MetricSpace.Basic
import Mathlib.Topology.UniformSpace.Cauchy
import Mathlib.Tactic

namespace IntegralMTBrauer

@[expose] public section

/-! ### Track Q2: Quotient-Grading Universal Domination, Anti-Cheat, Positive-Capacity
`C97_BoxWireModel` Instantiation, and `v1` §§4.1–4.2 Mixed-Pad Cauchy/Energy Bridge

1. **Part 1 — Universal Domination Equivalence, Anti-Cheat & Positive-Capacity Model
   Verification (`WireOrderSystem` + `C97_BoxWireModel`):**
   - `le_pushforward_iff_forall_arrow`: `(∀ Z, W.Arrow q J Z → W.le R Z) ↔ W.le R (W.pushforward q J)`
     for any surjective `q : W.Hom AU G`.
   - `eq_pushforward_iff_arrow_and_forall_arrow`: adding `W.Arrow q J R` characterizes exact
     equality `R = W.pushforward q J`.
   - `pushforward_cold_eq_cold` & `cold_input_forces_cold_rep`: for surjective `q`, universal
     domination on `J = W.cold AU` forces `R = W.cold G` (hence `W.size R = 0 < W.logCard G`
     and `R ≠ W.hot G` whenever `0 < W.logCard G`).
   - `forward_arrow_allows_hot_cheat_on_cold_input`: positive-capacity witness on `C97_BoxWireModel`
     showing `W.Arrow q (W.cold AU) (W.hot G)` holds while `W.pushforward q (W.cold AU) = W.cold G ≠ W.hot G`,
     demonstrating that the forward arrow direction is strictly insufficient.
   - `box_wire_model_positive_capacity_quotient_grading`: positive-capacity (`1 ≤ d`,
     `W.logCard (G / K_sep) = 2 * d > 0`) instantiation on `C97_BoxWireModel` (`Q_m = (m + 16)^2`,
     `L_m = m + 16`, `N_m = (m + 16)^3`) satisfying nonexpansive `gradeQuot`, `1`-Lipschitz
     `quotLen`, `U_col`-ultralimit `quotRep`, universal domination `∀ Z, W.Arrow q_K J Z → W.le R Z`,
     uniform dual-box conditional-entropy calibration (`C97_BoxWireModel.uniform_dual_box_condH_calibration`),
     and separated-kernel pushforward hotness (`C97_BoxWireModel.dual_box_separated_pushforward_hot`).
2. **Part 2 — Next-Deduction Bridge (`v1` §§4.1–4.2 Mixed-Pad Cauchy, Carry & Defect-to-Energy
   Lemmas on `C97_MixedExtensionCore`):**
   - `cauchy_limit_and_tail_of_geom_step`: completeness limit existence and exponential tail bound
     from `C97_MixedExtensionCore.geom_cauchy_dist_le`.
   - `rare_carry_shannonH_and_common_error_le`: explicit `L_j` carry-truncation entropy and
     reading-refinement displacement bound into `v1`'s common error `e_j`, consuming
     `C97_MixedExtensionCore.shannonH_rare_error_le`.
   - `macroscopic_defect_tendsto_of_inner_error`: exact inner-limit convergence `def_j → def_bin`
     from `C97_MixedExtensionCore.inner_defect_error_tendsto_zero`.
   - `oriented_energy_nonneg_mono_and_core_tail_diff`: nonnegativity, monotonicity along nested
     compact-core truncations, and core/tail difference bound for oriented cell energies
     `J_K(v) = E_K(v) + ω(v|_K)` with `|ω(v|_K)| ≤ E_K(v)`.
   - `mixed_pad_energy_and_lip_of_finite_truncation`: derives BOTH `Lip_res ≤ Lip_f` (from
     `inner_defect_error_tendsto_zero`) AND `J_res ≤ J_f` (from concrete finite-scale core/tail
     truncation errors, grading non-increase, separate-action convergence, and lower semicontinuity). -/

/-! #### Part 1: Universal Domination, Anti-Cheat & Positive-Capacity `C97_BoxWireModel` Verification -/

section QuotientGradingPart1

/-- **Universal Domination Equivalence (`WireOrderSystem`):**
For any surjective wire homomorphism `q : W.Hom AU G`, source state `J : W.State AU`, and
candidate quotient state `R : W.State G`, testing `R` below every target `Z` receiving `q : J → Z`
is logically equivalent to `W.le R (W.pushforward q J)`. -/
theorem le_pushforward_iff_forall_arrow
    (W : WireOrderSystem) {AU G : W.Obj} (q : W.Hom AU G) (hq : W.IsSurj q)
    (J : W.State AU) (R : W.State G) :
    (∀ Z : W.State G, W.Arrow q J Z → W.le R Z) ↔ W.le R (W.pushforward q J) := by
  constructor
  · intro hdom
    exact hdom (W.pushforward q J) (W.arrow_pushforward_proj q hq J)
  · intro hle Z hZ
    exact W.le_trans hle ((W.arrow_iff_pushforward_le q hq J Z).mp hZ)

/-- **Exact Pushforward Characterization (`WireOrderSystem`):**
For surjective `q : W.Hom AU G`, `R = W.pushforward q J` if and only if `R` BOTH receives the
forward arrow `W.Arrow q J R` AND dominates below every `Z` receiving `W.Arrow q J Z`. -/
theorem eq_pushforward_iff_arrow_and_forall_arrow
    (W : WireOrderSystem) {AU G : W.Obj} (q : W.Hom AU G) (hq : W.IsSurj q)
    (J : W.State AU) (R : W.State G) :
    (W.Arrow q J R ∧ ∀ Z : W.State G, W.Arrow q J Z → W.le R Z) ↔ R = W.pushforward q J := by
  constructor
  · rintro ⟨harr, hdom⟩
    have hle₁ : W.le R (W.pushforward q J) :=
      (le_pushforward_iff_forall_arrow W q hq J R).mp hdom
    have hle₂ : W.le (W.pushforward q J) R :=
      (W.arrow_iff_pushforward_le q hq J R).mp harr
    exact W.le_antisymm hle₁ hle₂
  · rintro rfl
    exact ⟨W.arrow_pushforward_proj q hq J,
      (le_pushforward_iff_forall_arrow W q hq J (W.pushforward q J)).mpr (W.le_refl _)⟩

/-- **Surjective Pushforward of Cold is Cold:**
For any surjective `q : W.Hom AU G`, `W.pushforward q (W.cold AU) = W.cold G`. -/
theorem pushforward_cold_eq_cold
    (W : WireOrderSystem) {AU G : W.Obj} (q : W.Hom AU G) (hq : W.IsSurj q) :
    W.pushforward q (W.cold AU) = W.cold G := by
  have hcons := W.size_conservation q hq (W.cold AU)
  rw [W.size_cold AU] at hcons
  have hker_nn : 0 ≤ W.size (W.kerState q (W.cold AU)) := by
    rw [← W.size_cold (W.kerObj q)]
    exact W.size_mono (W.cold_le _)
  have hpush_nn : 0 ≤ W.size (W.pushforward q (W.cold AU)) := by
    rw [← W.size_cold G]
    exact W.size_mono (W.cold_le _)
  have hpush_zero : W.size (W.pushforward q (W.cold AU)) = 0 := by linarith
  exact (W.eq_of_le_of_size_eq (W.cold_le (W.pushforward q (W.cold AU)))
    ((W.size_cold G).trans hpush_zero.symm)).symm

/-- **Anti-Cheat Theorem (`cold_input_forces_cold_rep`):**
For any surjective `q : W.Hom AU G`, if `J = W.cold AU` and `R` satisfies universal domination
`∀ Z, W.Arrow q (W.cold AU) Z → W.le R Z`, then `R = W.cold G`. In particular, whenever
`0 < W.logCard G`, `W.size R = 0 < W.logCard G` and `R ≠ W.hot G`, structurally preventing a
representative `R` from returning `W.hot G` on cold input. -/
theorem cold_input_forces_cold_rep
    (W : WireOrderSystem) {AU G : W.Obj} (q : W.Hom AU G) (hq : W.IsSurj q)
    (R : W.State G)
    (hdom : ∀ Z : W.State G, W.Arrow q (W.cold AU) Z → W.le R Z) :
    R = W.cold G ∧
      (0 < W.logCard G → W.size R = 0 ∧ W.size R < W.logCard G ∧ R ≠ W.hot G) := by
  have hle : W.le R (W.cold G) := by
    rw [← pushforward_cold_eq_cold W q hq]
    exact (le_pushforward_iff_forall_arrow W q hq (W.cold AU) R).mp hdom
  have hR : R = W.cold G := W.le_antisymm hle (W.cold_le R)
  refine ⟨hR, fun hpos => ?_⟩
  subst hR
  refine ⟨W.size_cold G, by rw [W.size_cold G]; exact hpos, fun heq => ?_⟩
  have hs := congrArg W.size heq
  rw [W.size_cold G, W.size_hot G] at hs
  linarith

/-! ##### Positive-Capacity `C97_BoxWireModel` Scale Data `(Q_m, L_m, N_m) = ((m + 16)^2, m + 16, (m + 16)^3)` -/

/-- Scale parameter `k_m = m + 16` for the positive-capacity separated-kernel box wire model. -/
def qgK (m : ℕ) : ℝ := (m : ℝ) + 16

/-- Box side `L_m = m + 16 ≥ 16`. -/
def qgL (m : ℕ) : ℕ := m + 16

/-- Box count `Q_m = (m + 16)^2 ≥ 256 ≥ 16`. -/
def qgQ (m : ℕ) : ℕ := (m + 16) ^ 2

/-- Ambient modulus `N_m = Q_m * L_m = (m + 16)^3`. -/
def qgN (m : ℕ) : ℕ := qgQ m * qgL m

lemma qgQ_ge_16 (m : ℕ) : 16 ≤ qgQ m := by
  dsimp [qgQ]
  calc 16 ≤ 16 ^ 2 := by norm_num
    _ ≤ (m + 16) ^ 2 := Nat.pow_le_pow_left (by omega) 2

lemma qgL_ge_16 (m : ℕ) : 16 ≤ qgL m := by
  dsimp [qgL]; omega

lemma qgN_eq_cube (m : ℕ) : qgN m = (m + 16) ^ 3 := by
  dsimp [qgN, qgQ, qgL]; ring

lemma qgN_pos (m : ℕ) : 0 < qgN m := by
  rw [qgN_eq_cube]; positivity

local instance instNeZeroQgQ (m : ℕ) : NeZero (qgQ m) := ⟨by have := qgQ_ge_16 m; omega⟩
local instance instNeZeroQgL (m : ℕ) : NeZero (qgL m) := ⟨by have := qgL_ge_16 m; omega⟩
local instance instNeZeroQgN (m : ℕ) : NeZero (qgN m) := ⟨(qgN_pos m).ne'⟩
local instance instNeZeroQgQL (m : ℕ) : NeZero (qgQ m * qgL m) := ⟨(qgN_pos m).ne'⟩

/-- Concrete `BoxWireScaleData` with `k_m = m + 16`, `Q_m = (m + 16)^2`, `L_m = m + 16`,
`N_m = (m + 16)^3` (`C_mod = 3`), along `U = Ultrafilter.of Filter.atTop`. -/
noncomputable def qgScaleData : BoxWireScaleData where
  U := Ultrafilter.of Filter.atTop
  hU_atTop := Ultrafilter.of_le Filter.atTop
  kSeq := qgK
  NSeq := qgN
  hN_pos := qgN_pos
  hr_tendsto := (Real.tendsto_log_atTop.comp
    (Filter.tendsto_atTop_add_const_right _ 16 tendsto_natCast_atTop_atTop)).mono_left
      (Ultrafilter.of_le Filter.atTop)
  C_mod := 3
  hC_mod := by norm_num
  hN_log_le := Filter.Eventually.of_forall fun m => by
    have hN_cast : (qgN m : ℝ) = (qgK m) ^ 3 := by
      rw [qgN_eq_cube]; dsimp [qgK]; push_cast; ring
    rw [hN_cast, Real.log_pow]; norm_num

/-- Coordinatewise reduction modulo `m + 16` from `Fin p → ZMod ((m + 16)^3)` to
`Fin p → ZMod (m + 16)`. Its kernel has quotient order `(m + 16)^p` and `(m + 16)^2`-separated
Pontryagin annihilator. -/
def qgModRedHom (p m : ℕ) :
    (Fin p → ZMod (qgN m)) →+ (Fin p → ZMod (qgL m)) where
  toFun x i := ZMod.castHom (by rw [qgN_eq_cube]; exact dvd_pow_self (m + 16) (by norm_num))
    (ZMod (qgL m)) (x i)
  map_zero' := by ext i; simp
  map_add' x y := by
    ext i
    exact map_add (ZMod.castHom (by rw [qgN_eq_cube]; exact dvd_pow_self (m + 16) (by norm_num))
      (ZMod (qgL m))) (x i) (y i)

lemma qgModRedHom_surjective (p m : ℕ) : Function.Surjective (qgModRedHom p m) := by
  intro y
  refine ⟨fun i => (y i).val, ?_⟩
  ext i
  change ZMod.castHom (by rw [qgN_eq_cube]; exact dvd_pow_self (m + 16) (by norm_num))
    (ZMod (qgL m)) ((y i).val : ZMod (qgN m)) = y i
  rw [map_natCast, ZMod.natCast_zmod_val]

/-- Concrete separated kernel `K_sep(p, m) := ker(qgModRedHom p m)` inside `Fin p → ZMod (qgN m)`:
consists of vectors whose entries are divisible by `m + 16`, so its quotient is
`(Fin p → ZMod (m + 16))` (normalized log capacity `p`) and its Pontryagin annihilator is
`(m + 16)^2`-separated (`> m + 16 = qgL m`). -/
def qgSepKernel (p m : ℕ) : AddSubgroup (Fin p → ZMod (qgN m)) :=
  (qgModRedHom p m).ker

lemma qgSepKernel_quot_card (p m : ℕ) :
    Nat.card ((Fin p → ZMod (qgN m)) ⧸ qgSepKernel p m) = (qgL m) ^ p := by
  have : NeZero (qgL m) := ⟨by dsimp [qgL]; omega⟩
  have e : ((Fin p → ZMod (qgN m)) ⧸ qgSepKernel p m) ≃+ (Fin p → ZMod (qgL m)) :=
    QuotientAddGroup.quotientKerEquivOfSurjective (qgModRedHom p m) (qgModRedHom_surjective p m)
  rw [Nat.card_congr e.toEquiv, Nat.card_eq_fintype_card, Fintype.card_fun, Fintype.card_fin,
    ZMod.card]

lemma qgSepKernel_annihilator_separated (p m : ℕ) :
    ∀ h ∈ pontryaginAnnihilator (qgSepKernel p m), h ≠ 0 → qgL m < torusDist h 0 := by
  intro h hh hne
  have : NeZero (qgN m) := ⟨(qgN_pos m).ne'⟩
  have hex : ∃ j : Fin p, h j ≠ 0 := by
    by_contra hall
    push Not at hall
    exact hne (funext hall)
  rcases hex with ⟨j, hj⟩
  -- Test `x = Pi.single j (m + 16 : ZMod (qgN m)) ∈ qgSepKernel p m`
  let x : Fin p → ZMod (qgN m) := Pi.single j ((qgL m : ℕ) : ZMod (qgN m))
  have hx : x ∈ qgSepKernel p m := by
    have hdvd : qgL m ∣ qgN m := by
      rw [qgN_eq_cube]; exact dvd_pow_self (m + 16) (by norm_num)
    change qgModRedHom p m x = 0
    ext i
    change ZMod.castHom hdvd (ZMod (qgL m)) (x i) = 0
    by_cases hij : i = j
    · subst hij
      simp [x]
    · simp [x, hij]
  have hdot : Finset.univ.sum (fun i : Fin p => h i * x i) = 0 := hh x hx
  have hmul0 : h j * ((qgL m : ℕ) : ZMod (qgN m)) = 0 := by
    have hsum_single : Finset.univ.sum (fun i : Fin p => h i * x i) =
        h j * ((qgL m : ℕ) : ZMod (qgN m)) := by
      rw [Finset.sum_eq_single j]
      · simp [x]
      · intro i _ hij; simp [x, hij]
      · intro hj_abs; exact (hj_abs (Finset.mem_univ j)).elim
    rwa [← hsum_single]
  -- In `ZMod ((m + 16)^3)`, `h j * (m + 16) = 0` forces `(m + 16)^2 ∣ (h j).val`.
  have hdvd_val : (qgL m) ^ 2 ∣ (h j).val := by
    have hcast0 : (((h j).val * qgL m : ℕ) : ZMod (qgN m)) = 0 := by
      push_cast
      rwa [ZMod.natCast_zmod_val]
    have hdvdN : qgN m ∣ (h j).val * qgL m := (ZMod.natCast_eq_zero_iff _ _).mp hcast0
    have hLpos : 0 < qgL m := by dsimp [qgL]; omega
    have hN_eq : qgN m = (qgL m) ^ 2 * qgL m := by
      rw [qgN_eq_cube]; dsimp [qgL]; ring
    have hdvdN' : (qgL m) ^ 2 * qgL m ∣ (h j).val * qgL m := by
      rwa [← hN_eq]
    exact (Nat.mul_dvd_mul_iff_right hLpos).mp hdvdN'
  have hval_pos : 0 < (h j).val := Nat.pos_of_ne_zero (fun h0 => hj ((ZMod.val_eq_zero _).mp h0))
  have hval_lt : (h j).val < qgN m := ZMod.val_lt (h j)
  have hge1 : (qgL m) ^ 2 ≤ (h j).val := Nat.le_of_dvd hval_pos hdvd_val
  have hneg_val : (-h j).val = qgN m - (h j).val := by
    rw [ZMod.neg_val', Nat.mod_eq_of_lt (Nat.sub_lt (qgN_pos m) hval_pos)]
  have hdvd_neg : (qgL m) ^ 2 ∣ qgN m - (h j).val := by
    have hdvdN2 : (qgL m) ^ 2 ∣ qgN m := by
      rw [qgN_eq_cube]; dsimp [qgL]; exact ⟨m + 16, by ring⟩
    exact Nat.dvd_sub hdvdN2 hdvd_val
  have hge2 : (qgL m) ^ 2 ≤ (-h j).val := by
    rw [hneg_val]
    exact Nat.le_of_dvd (Nat.sub_pos_of_lt hval_lt) hdvd_neg
  have hcoord : (qgL m) ^ 2 ≤ torusCoordDist (h j) 0 := by
    unfold torusCoordDist
    rw [sub_zero, zero_sub]
    exact le_min hge1 hge2
  have hlt : qgL m < (qgL m) ^ 2 := by
    dsimp [qgL]; nlinarith
  exact lt_of_lt_of_le hlt (hcoord.trans (torusCoordDist_le_torusDist h 0 j))

lemma qgSepKernel_logCard (p : ℕ) :
    let W := qgScaleData.toWireOrderSystem
    let real := qgScaleData.toFiniteWireSeqRealization
    let G_seq := MixedSubquotSeq.fullSeq p qgN
    let GmodK := G_seq.quotSeq (qgSepKernel p) (fun _ => bot_le) (fun _ => le_top)
    W.logCard (real.realObj GmodK) = (p : ℝ) := by
  intro W real G_seq GmodK
  apply real.realObj_logCard GmodK (p : ℝ)
  have hconst : (fun m => Real.log (Nat.card (GmodK.carrier m) : ℝ) / Real.log (qgK m)) =
      fun _ => (p : ℝ) := by
    funext m
    have : NeZero (qgN m) := ⟨(qgN_pos m).ne'⟩
    have hlog_pos : 0 < Real.log (qgK m) := Real.log_pos (by dsimp [qgK]; linarith)
    -- `GmodK.carrier m` is canonically bijective to `(Fin p → ZMod (qgN m)) ⧸ qgSepKernel p m`
    let φ : ((Fin p → ZMod (qgN m)) ⧸ qgSepKernel p m) →+ GmodK.carrier m :=
      QuotientAddGroup.lift (qgSepKernel p m)
        ((G_seq.quotMk (qgSepKernel p) (fun _ => bot_le) (fun _ => le_top) m).comp
          (MixedSubquotSeq.fullSeqEquiv p qgN m).toAddMonoidHom)
        (fun x hx => by
          change QuotientAddGroup.mk' ((qgSepKernel p m).addSubgroupOf ⊤) ⟨x, trivial⟩ = 0
          exact (QuotientAddGroup.eq_zero_iff _).mpr hx)
    have hφ_bij : Function.Bijective φ := by
      constructor
      · intro z₁ z₂ hEq
        induction z₁ using QuotientAddGroup.induction_on with | H x₁ =>
        induction z₂ using QuotientAddGroup.induction_on with | H x₂ =>
        change QuotientAddGroup.mk (s := (qgSepKernel p m).addSubgroupOf ⊤)
            (⟨x₁, trivial⟩ : (⊤ : AddSubgroup _)) =
          QuotientAddGroup.mk (s := (qgSepKernel p m).addSubgroupOf ⊤)
            (⟨x₂, trivial⟩ : (⊤ : AddSubgroup _)) at hEq
        have hmem : -(⟨x₁, trivial⟩ : (⊤ : AddSubgroup _)) + ⟨x₂, trivial⟩ ∈
            (qgSepKernel p m).addSubgroupOf ⊤ := (QuotientAddGroup.eq).mp hEq
        exact (QuotientAddGroup.eq).mpr hmem
      · intro y
        induction y using QuotientAddGroup.induction_on with | H v =>
        exact ⟨QuotientAddGroup.mk v.1, rfl⟩
    have hcard : Nat.card (GmodK.carrier m) = (qgL m) ^ p := by
      rw [← Nat.card_congr (Equiv.ofBijective φ hφ_bij), qgSepKernel_quot_card]
    have hL_eq : (qgL m : ℝ) = qgK m := by dsimp [qgL, qgK]; push_cast; ring
    rw [hcard, Nat.cast_pow, hL_eq, Real.log_pow, mul_div_cancel_right₀ _ hlog_pos.ne']
  change Filter.Tendsto (fun m => Real.log (Nat.card (GmodK.carrier m) : ℝ) / Real.log (qgK m))
    Filter.atTop (nhds (p : ℝ))
  rw [hconst]
  exact tendsto_const_nhds

/-- **Forward Arrow Allows Hot Cheat on Cold Input (`forward_arrow_allows_hot_cheat_on_cold_input`):**
Concrete positive-capacity witness (`d ≥ 1`, `W.logCard (G / K_sep) = 2 * d > 0`) on
`C97_BoxWireModel` (`qgScaleData`) demonstrating that `W.Arrow q (W.cold G) (W.hot (G / K_sep))`
holds unconditionally while `W.pushforward q (W.cold G) = W.cold (G / K_sep) ≠ W.hot (G / K_sep)`.
Hence the forward arrow direction `W.Arrow q J R` alone cannot prevent a hot cheat on cold input. -/
theorem forward_arrow_allows_hot_cheat_on_cold_input (d : ℕ) (hd : 1 ≤ d) :
    let G_seq := MixedSubquotSeq.fullSeq (2 * d) qgN
    let GmodK := G_seq.quotSeq (qgSepKernel (2 * d)) (fun _ => bot_le) (fun _ => le_top)
    ∃ (W : WireOrderSystem) (real : FiniteWireSeqRealization W qgK qgN),
      let q := real.realHom (G_seq.quotMk (qgSepKernel (2 * d)) (fun _ => bot_le) (fun _ => le_top))
      W.IsSurj q ∧
      W.logCard (real.realObj GmodK) = 2 * (d : ℝ) ∧
      0 < W.logCard (real.realObj GmodK) ∧
      W.Arrow q (W.cold (real.realObj G_seq)) (W.hot (real.realObj GmodK)) ∧
      W.pushforward q (W.cold (real.realObj G_seq)) = W.cold (real.realObj GmodK) ∧
      W.pushforward q (W.cold (real.realObj G_seq)) ≠ W.hot (real.realObj GmodK) := by
  intro G_seq GmodK
  refine ⟨qgScaleData.toWireOrderSystem, qgScaleData.toFiniteWireSeqRealization, ?_⟩
  set W := qgScaleData.toWireOrderSystem
  set real := qgScaleData.toFiniteWireSeqRealization
  set q := real.realHom (G_seq.quotMk (qgSepKernel (2 * d)) (fun _ => bot_le) (fun _ => le_top))
  have hsurj : W.IsSurj q :=
    real.realHom_surj _ ⟨0, fun m _ => G_seq.quotMk_surjective _ _ _ m⟩
  have hlog : W.logCard (real.realObj GmodK) = 2 * (d : ℝ) := by
    simpa [Nat.cast_mul, Nat.cast_ofNat] using qgSepKernel_logCard (2 * d)
  have hpos : 0 < W.logCard (real.realObj GmodK) := by
    rw [hlog]
    have : (1 : ℝ) ≤ (d : ℝ) := Nat.one_le_cast.mpr hd
    linarith
  have hcold : W.pushforward q (W.cold (real.realObj G_seq)) = W.cold (real.realObj GmodK) :=
    pushforward_cold_eq_cold W q hsurj
  have hne : W.pushforward q (W.cold (real.realObj G_seq)) ≠ W.hot (real.realObj GmodK) := by
    rw [hcold]
    intro heq
    have hs := congrArg W.size heq
    rw [W.size_cold, W.size_hot] at hs
    linarith
  exact ⟨hsurj, hlog, hpos, W.arrow_to_hot q (W.cold (real.realObj G_seq)), hcold, hne⟩

/-- **Concrete Positive-Capacity Quotient-Grading Model on `C97_BoxWireModel`
(`box_wire_model_positive_capacity_quotient_grading`):**
For EVERY `d ≥ 1`, models the Track Q1 common-ultrafilter (`qgScaleData.U`) representation,
universal-domination, and approximate dual-box entropy calibration clauses on `C97_BoxWireModel`
(`Q_m = (m + 16)^2`, `L_m = m + 16`, `N_m = (m + 16)^3`; without constructing an external
`PreQuotientSourceMarkerGrading` `pg` or hybrid chain):
- Concrete source state space `UProdState m` (finite subsets containing `0`), symmetric
  pseudometric `uProdDist m` (supremum over all subgroups `K` of quotient log-cardinality gaps),
  and actual box sequence `uActual m = B(Q_m)` representing `J_box` (`W.logCard G = 6 d`,
  `W.size J_box = 4 d`);
- Concrete quotient state space `QuotState m K`, pseudometric `quotDist m K`, `1`-Lipschitz
  normalized length `quotLen m K` (`C_qLen = 1`), and nonexpansive grading `gradeQuot m K σ`
  (the quotient image `S ↦ q_K(S)`);
- Exact `U_col`-ultralimit representation `quotRep` (`quotLen m (K m) (x m) →_{U_col} W.size R`);
- **Universal domination (`A §D7` order direction):** for EVERY subgroup sequence `K`, section `σ`,
  and represented source `(u, J)`, `gradeQuot` produces a represented quotient state `R` obeying
  `∀ Z, W.Arrow q_K J Z → W.le R Z` (and `W.Arrow q_K J R`);
- **Approximate uniform dual-box conditional-entropy calibration** via
  `C97_BoxWireModel.uniform_dual_box_condH_calibration` (`≤ (2 d log 120) / log k_m`; strict
  before normalization at `K = 0` where raw box log count is `2d log(2Q+1)` vs. `2d log Q`);
- **Positive-capacity separated-kernel pushforward hotness** via
  `C97_BoxWireModel.dual_box_separated_pushforward_hot` on `K_sep` (`W.logCard (G / K_sep) = 2 d > 0`,
  `W.pushforward q_{K_sep} J_box = W.hot (G / K_sep)`). -/
theorem box_wire_model_positive_capacity_quotient_grading (d : ℕ) (hd : 1 ≤ d) :
    let W := qgScaleData.toWireOrderSystem
    let real := qgScaleData.toFiniteWireSeqRealization
    let G_seq := MixedSubquotSeq.fullSeq (2 * d) qgN
    let G_out := Quotient.out (Quotient.mk qgScaleData.objSetoid G_seq)
    let J_box : W.State (real.realObj G_seq) :=
      Quotient.mk (qgScaleData.stateSetoid G_out)
        ((periodicBoxRaw qgScaleData (2 * d) qgQ).imageHom (qgScaleData.castHomAt G_seq G_out))
    ∃ (UProdState : ℕ → Type)
      (uProdDist : ∀ m, UProdState m → UProdState m → ℝ)
      (uActual : ∀ m, UProdState m)
      (QuotState : ∀ m, AddSubgroup (Fin (2 * d) → ZMod (qgN m)) → Type)
      (quotDist : ∀ m K, QuotState m K → QuotState m K → ℝ)
      (quotLen : ∀ m K, QuotState m K → ℝ)
      (C_qLen : ℝ)
      (gradeQuot : ∀ (m : ℕ) (K : AddSubgroup (Fin (2 * d) → ZMod (qgN m))),
        (((Fin (2 * d) → ZMod (qgN m)) ⧸ pontryaginAnnihilator K) →
          (Fin (2 * d) → ZMod (qgN m))) →
        UProdState m → QuotState m K)
      (uProdRep : (∀ m, UProdState m) → W.State (real.realObj G_seq) → Prop)
      (quotRep : ∀ (K : ∀ m, AddSubgroup (Fin (2 * d) → ZMod (qgN m))),
        (∀ m, QuotState m (K m)) →
        W.State (real.realObj (G_seq.quotSeq K (fun _ => bot_le) (fun _ => le_top))) → Prop),
      0 ≤ C_qLen ∧
      (∀ m s, uProdDist m s s = 0) ∧
      (∀ m s₁ s₂ s₃, uProdDist m s₁ s₃ ≤ uProdDist m s₁ s₂ + uProdDist m s₂ s₃) ∧
      (∀ m K x y, |quotLen m K x - quotLen m K y| ≤ C_qLen * quotDist m K x y) ∧
      (∀ m K σ, (∀ z, QuotientAddGroup.mk (s := pontryaginAnnihilator K) (σ z) = z) →
        ∀ s₁ s₂, quotDist m K (gradeQuot m K σ s₁) (gradeQuot m K σ s₂) ≤ uProdDist m s₁ s₂) ∧
      uProdRep uActual J_box ∧
      (∀ K x R, quotRep K x R →
        Filter.Tendsto (fun m => quotLen m (K m) (x m)) qgScaleData.U (nhds (W.size R))) ∧
      (∀ (K : ∀ m, AddSubgroup (Fin (2 * d) → ZMod (qgN m)))
        (σ : ∀ m, ((Fin (2 * d) → ZMod (qgN m)) ⧸ pontryaginAnnihilator (K m)) →
          (Fin (2 * d) → ZMod (qgN m))),
        (∀ m z, QuotientAddGroup.mk (s := pontryaginAnnihilator (K m)) (σ m z) = z) →
        ∀ u J, uProdRep u J →
          let q_K := real.realHom (G_seq.quotMk K (fun _ => bot_le) (fun _ => le_top))
          ∃ R, quotRep K (fun m => gradeQuot m (K m) (σ m) (u m)) R ∧
            (∀ Z, W.Arrow q_K J Z → W.le R Z) ∧ W.Arrow q_K J R) ∧
      (∀ (m : ℕ) (K : AddSubgroup (Fin (2 * d) → ZMod (qgN m)))
        (σ : ((Fin (2 * d) → ZMod (qgN m)) ⧸ pontryaginAnnihilator K) →
          (Fin (2 * d) → ZMod (qgN m)))
        [Fintype ((Fin (2 * d) → ZMod (qgN m)) ⧸ pontryaginAnnihilator K)]
        [DecidableEq ((Fin (2 * d) → ZMod (qgN m)) ⧸ pontryaginAnnihilator K)],
        |quotLen m K (gradeQuot m K σ (uActual m)) -
          condH (torusBoxIdx (k := 2 * d) (qgL m) (qgQ m))
            (QuotientAddGroup.mk' (pontryaginAnnihilator K)) / Real.log (qgK m)| ≤
          ((2 * d : ℝ) * Real.log 120) / Real.log (qgK m)) ∧
      (let K_sep := qgSepKernel (2 * d)
       let GmodK := G_seq.quotSeq K_sep (fun _ => bot_le) (fun _ => le_top)
       let q_K := real.realHom (G_seq.quotMk K_sep (fun _ => bot_le) (fun _ => le_top))
       W.logCard (real.realObj G_seq) = 6 * (d : ℝ) ∧
       W.size J_box = 4 * (d : ℝ) ∧
       W.logCard (real.realObj GmodK) = 2 * (d : ℝ) ∧
       0 < W.logCard (real.realObj GmodK) ∧
       W.pushforward q_K J_box = W.hot (real.realObj GmodK)) := by
  classical
  intro W real G_seq G_out J_box
  -- Concrete finite state spaces and quotient grading map `S ↦ q_K(S)`
  let UProdState : ℕ → Type := fun m =>
    { S : Finset (Fin (2 * d) → ZMod (qgN m)) // 0 ∈ S }
  let QuotState : ∀ m, AddSubgroup (Fin (2 * d) → ZMod (qgN m)) → Type := fun m K =>
    { T : Finset ((Fin (2 * d) → ZMod (qgN m)) ⧸ K) // 0 ∈ T }
  let quotLen : ∀ m K, QuotState m K → ℝ := fun m _ T =>
    Real.log (T.val.card : ℝ) / Real.log (qgK m)
  let quotDist : ∀ m K, QuotState m K → QuotState m K → ℝ := fun m K T₁ T₂ =>
    |quotLen m K T₁ - quotLen m K T₂|
  let gradeQuot : ∀ (m : ℕ) (K : AddSubgroup (Fin (2 * d) → ZMod (qgN m))),
      (((Fin (2 * d) → ZMod (qgN m)) ⧸ pontryaginAnnihilator K) →
        (Fin (2 * d) → ZMod (qgN m))) →
      UProdState m → QuotState m K := fun m K _ S =>
    ⟨S.val.image (QuotientAddGroup.mk' K),
      Finset.mem_image.mpr ⟨0, S.property, map_zero _⟩⟩
  let uProdDist : ∀ m, UProdState m → UProdState m → ℝ := fun m S₁ S₂ =>
    let _ : Fintype (AddSubgroup (Fin (2 * d) → ZMod (qgN m))) := Fintype.ofFinite _
    let f : AddSubgroup (Fin (2 * d) → ZMod (qgN m)) → ℝ := fun K =>
      |Real.log ((S₁.val.image (QuotientAddGroup.mk' K)).card : ℝ) / Real.log (qgK m) -
       Real.log ((S₂.val.image (QuotientAddGroup.mk' K)).card : ℝ) / Real.log (qgK m)|
    Finset.univ.sup' ⟨⊥, Finset.mem_univ _⟩ f
  let uActual : ∀ m, UProdState m := fun m =>
    ⟨periodicBox (p := 2 * d) (N := qgN m) (qgQ m), zero_mem_periodicBox (qgQ m)⟩
  let uProdRep : (∀ m, UProdState m) → W.State (real.realObj G_seq) → Prop := fun u J =>
    ∃ S_raw : qgScaleData.ApproxRaw G_seq,
      J = Quotient.mk (qgScaleData.stateSetoid G_out)
        (S_raw.imageHom (qgScaleData.castHomAt G_seq G_out)) ∧
      ∀ m, S_raw.sets m = (u m).val.image (MixedSubquotSeq.fullSeqEquiv (2 * d) qgN m)
  let quotRep : ∀ (K : ∀ m, AddSubgroup (Fin (2 * d) → ZMod (qgN m))),
      (∀ m, QuotState m (K m)) →
      W.State (real.realObj (G_seq.quotSeq K (fun _ => bot_le) (fun _ => le_top))) → Prop :=
    fun K x R =>
      let GmodK := G_seq.quotSeq K (fun _ => bot_le) (fun _ => le_top)
      let Q_out := Quotient.out (Quotient.mk qgScaleData.objSetoid GmodK)
      ∃ R_raw : qgScaleData.ApproxRaw Q_out,
        R = Quotient.mk (qgScaleData.stateSetoid Q_out) R_raw ∧
        ∀ᶠ m in qgScaleData.U, (R_raw.sets m).card = (x m).val.card
  refine ⟨UProdState, uProdDist, uActual, QuotState, quotDist, quotLen, 1, gradeQuot,
    uProdRep, quotRep, zero_le_one, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · -- `uProdDist m s s = 0`
    intro m s
    let _ : Fintype (AddSubgroup (Fin (2 * d) → ZMod (qgN m))) := Fintype.ofFinite _
    dsimp only [uProdDist]
    apply le_antisymm
    · exact Finset.sup'_le _ _ fun K _ => by simp
    · exact Finset.le_sup'_of_le _ (Finset.mem_univ (⊥ : AddSubgroup _)) (by simp)
  · -- Triangle inequality for `uProdDist`
    intro m s₁ s₂ s₃
    let _ : Fintype (AddSubgroup (Fin (2 * d) → ZMod (qgN m))) := Fintype.ofFinite _
    dsimp only [uProdDist]
    refine Finset.sup'_le _ _ fun K _ => ?_
    have h12 := Finset.le_sup' (f := fun K : AddSubgroup (Fin (2 * d) → ZMod (qgN m)) =>
      |Real.log ((s₁.val.image (QuotientAddGroup.mk' K)).card : ℝ) / Real.log (qgK m) -
       Real.log ((s₂.val.image (QuotientAddGroup.mk' K)).card : ℝ) / Real.log (qgK m)|)
      (Finset.mem_univ K)
    have h23 := Finset.le_sup' (f := fun K : AddSubgroup (Fin (2 * d) → ZMod (qgN m)) =>
      |Real.log ((s₂.val.image (QuotientAddGroup.mk' K)).card : ℝ) / Real.log (qgK m) -
       Real.log ((s₃.val.image (QuotientAddGroup.mk' K)).card : ℝ) / Real.log (qgK m)|)
      (Finset.mem_univ K)
    have htri := abs_sub_le
      (Real.log ((s₁.val.image (QuotientAddGroup.mk' K)).card : ℝ) / Real.log (qgK m))
      (Real.log ((s₂.val.image (QuotientAddGroup.mk' K)).card : ℝ) / Real.log (qgK m))
      (Real.log ((s₃.val.image (QuotientAddGroup.mk' K)).card : ℝ) / Real.log (qgK m))
    linarith
  · -- `1`-Lipschitz `quotLen`
    intro m K x y
    simp only [one_mul, quotDist, le_refl]
  · -- Nonexpansiveness of `gradeQuot`
    intro m K σ _ s₁ s₂
    let _ : Fintype (AddSubgroup (Fin (2 * d) → ZMod (qgN m))) := Fintype.ofFinite _
    dsimp only [uProdDist, quotDist, quotLen, gradeQuot]
    exact Finset.le_sup' (f := fun K' : AddSubgroup (Fin (2 * d) → ZMod (qgN m)) =>
      |Real.log ((s₁.val.image (QuotientAddGroup.mk' K')).card : ℝ) / Real.log (qgK m) -
       Real.log ((s₂.val.image (QuotientAddGroup.mk' K')).card : ℝ) / Real.log (qgK m)|)
      (Finset.mem_univ K)
  · -- `uProdRep uActual J_box`
    exact ⟨periodicBoxRaw qgScaleData (2 * d) qgQ, rfl, fun m => rfl⟩
  · -- `U_col`-ultralimit size for `quotRep`
    intro K x R ⟨R_raw, hR_eq, hcard_ev⟩
    let GmodK := G_seq.quotSeq K (fun _ => bot_le) (fun _ => le_top)
    let Q_out := Quotient.out (Quotient.mk qgScaleData.objSetoid GmodK)
    have hlim_raw : Filter.Tendsto
        (fun m => Real.log ((R_raw.sets m).card : ℝ) / Real.log (qgK m))
        qgScaleData.U (nhds (W.size R)) := by
      rw [hR_eq]
      exact qgScaleData.setSize_tendsto Q_out R_raw.sets
        (BoxWireScaleData.ApproxRaw.nonempty R_raw)
    refine hlim_raw.congr' ?_
    filter_upwards [hcard_ev] with m hm
    dsimp only [quotLen]
    rw [hm]
  · -- Universal domination & representation of `R := W.pushforward q_K J`
    intro K σ _ u J ⟨S_raw, hJ_eq, hS_sets⟩
    let GmodK := G_seq.quotSeq K (fun _ => bot_le) (fun _ => le_top)
    let Q_out := Quotient.out (Quotient.mk qgScaleData.objSetoid GmodK)
    let q_K := real.realHom (G_seq.quotMk K (fun _ => bot_le) (fun _ => le_top))
    have hsurj : W.IsSurj q_K :=
      real.realHom_surj _ ⟨0, fun m _ => G_seq.quotMk_surjective K _ _ m⟩
    refine ⟨W.pushforward q_K J, ?_,
      (le_pushforward_iff_forall_arrow W q_K hsurj J (W.pushforward q_K J)).mpr (W.le_refl _),
      W.arrow_pushforward_proj q_K hsurj J⟩
    let pushRaw : qgScaleData.ApproxRaw Q_out :=
      (S_raw.imageHom (qgScaleData.castHomAt G_seq G_out)).imageHom
        (fun m => (qgScaleData.castHomAt GmodK Q_out m).comp
          ((G_seq.quotMk K (fun _ => bot_le) (fun _ => le_top) m).comp
            (qgScaleData.castHomAt G_out G_seq m)))
    refine ⟨pushRaw, ?_, ?_⟩
    · rw [hJ_eq]; rfl
    · rcases @Quotient.exact _ qgScaleData.objSetoid _ _
        (Quotient.out_eq (Quotient.mk qgScaleData.objSetoid G_seq)) with ⟨mG, hmG⟩
      rcases @Quotient.exact _ qgScaleData.objSetoid _ _
        (Quotient.out_eq (Quotient.mk qgScaleData.objSetoid GmodK)) with ⟨mQ, hmQ⟩
      filter_upwards [qgScaleData.hU_atTop (Filter.Ici_mem_atTop (max mG mQ))] with m hm
      have hmG' : mG ≤ m := (le_max_left _ _).trans hm
      have hmQ' : mQ ≤ m := (le_max_right _ _).trans hm
      let φ_quot : ((Fin (2 * d) → ZMod (qgN m)) ⧸ K m) →+ GmodK.carrier m :=
        QuotientAddGroup.lift (K m)
          ((G_seq.quotMk K (fun _ => bot_le) (fun _ => le_top) m).comp
            (MixedSubquotSeq.fullSeqEquiv (2 * d) qgN m).toAddMonoidHom)
          (fun x hx => by
            change QuotientAddGroup.mk' ((K m).addSubgroupOf ⊤) ⟨x, trivial⟩ = 0
            exact (QuotientAddGroup.eq_zero_iff _).mpr hx)
      have hφ_inj : Function.Injective φ_quot := by
        intro z₁ z₂ hEq
        induction z₁ using QuotientAddGroup.induction_on with | H x₁ =>
        induction z₂ using QuotientAddGroup.induction_on with | H x₂ =>
        change QuotientAddGroup.mk (s := (K m).addSubgroupOf ⊤)
            (⟨x₁, trivial⟩ : (⊤ : AddSubgroup _)) =
          QuotientAddGroup.mk (s := (K m).addSubgroupOf ⊤)
            (⟨x₂, trivial⟩ : (⊤ : AddSubgroup _)) at hEq
        have hmem : -(⟨x₁, trivial⟩ : (⊤ : AddSubgroup _)) + ⟨x₂, trivial⟩ ∈
            (K m).addSubgroupOf ⊤ := (QuotientAddGroup.eq).mp hEq
        exact (QuotientAddGroup.eq).mpr hmem
      let ψ : ((Fin (2 * d) → ZMod (qgN m)) ⧸ K m) →+ Q_out.carrier m :=
        (qgScaleData.castHomAt GmodK Q_out m).comp φ_quot
      have hψ_inj : Function.Injective ψ :=
        (qgScaleData.castHomAt_bijective_of_eq (hmQ m hmQ').symm).1.comp hφ_inj
      have hcancel : ∀ g : G_seq.carrier m,
          qgScaleData.castHomAt G_out G_seq m (qgScaleData.castHomAt G_seq G_out m g) = g := by
        have hc := qgScaleData.castHomAt_comp_of_eq (hmG m hmG').symm (hmG m hmG')
        have hc_self := qgScaleData.castHomAt_self G_seq m
        rw [hc_self] at hc
        exact fun g => DFunLike.congr_fun hc g
      have hpush_eq : pushRaw.sets m = ((u m).val.image (QuotientAddGroup.mk' (K m))).image ψ := by
        ext y
        change y ∈ ((S_raw.sets m).image (qgScaleData.castHomAt G_seq G_out m)).image _ ↔ _
        rw [hS_sets m]
        constructor
        · intro hy
          rcases Finset.mem_image.mp hy with ⟨z, hz, rfl⟩
          rcases Finset.mem_image.mp hz with ⟨w, hw, rfl⟩
          rcases Finset.mem_image.mp hw with ⟨b, hb, rfl⟩
          refine Finset.mem_image.mpr ⟨QuotientAddGroup.mk' (K m) b,
            Finset.mem_image.mpr ⟨b, hb, rfl⟩, ?_⟩
          change qgScaleData.castHomAt GmodK Q_out m (φ_quot (QuotientAddGroup.mk b)) =
            qgScaleData.castHomAt GmodK Q_out m
              (G_seq.quotMk K (fun _ => bot_le) (fun _ => le_top) m
                (qgScaleData.castHomAt G_out G_seq m (qgScaleData.castHomAt G_seq G_out m
                  (MixedSubquotSeq.fullSeqEquiv (2 * d) qgN m b))))
          rw [hcancel]; rfl
        · intro hy
          rcases Finset.mem_image.mp hy with ⟨q_b, hq_b, rfl⟩
          rcases Finset.mem_image.mp hq_b with ⟨b, hb, rfl⟩
          refine Finset.mem_image.mpr
            ⟨qgScaleData.castHomAt G_seq G_out m (MixedSubquotSeq.fullSeqEquiv (2 * d) qgN m b),
             Finset.mem_image.mpr
               ⟨MixedSubquotSeq.fullSeqEquiv (2 * d) qgN m b,
                Finset.mem_image.mpr ⟨b, hb, rfl⟩, rfl⟩, ?_⟩
          change qgScaleData.castHomAt GmodK Q_out m
            (G_seq.quotMk K (fun _ => bot_le) (fun _ => le_top) m
              (qgScaleData.castHomAt G_out G_seq m (qgScaleData.castHomAt G_seq G_out m
                (MixedSubquotSeq.fullSeqEquiv (2 * d) qgN m b)))) =
            qgScaleData.castHomAt GmodK Q_out m (φ_quot (QuotientAddGroup.mk b))
          rw [hcancel]; rfl
      rw [hpush_eq, Finset.card_image_of_injective _ hψ_inj]
  · -- Uniform dual-box conditional-entropy calibration (`C97_BoxWireModel.uniform_dual_box_condH_calibration`)
    intro m K σ instF instD
    dsimp only [quotLen, gradeQuot, uActual]
    have hlog_pos : 0 < Real.log (qgK m) := Real.log_pos (by dsimp [qgK]; linarith)
    rw [← sub_div, abs_div, abs_of_pos hlog_pos]
    refine div_le_div_of_nonneg_right ?_ hlog_pos.le
    have hcal := @uniform_dual_box_condH_calibration (2 * d) (qgQ m) (qgL m)
      (qgQ_ge_16 m) (qgL_ge_16 m) K (Classical.decEq _) instF instD
    dsimp only at hcal
    have hcard_eq :
        ((periodicBox (p := 2 * d) (N := qgN m) (qgQ m)).image
          (QuotientAddGroup.mk' K)).card =
        (@Finset.image _ _ (Classical.decEq _) (QuotientAddGroup.mk' K)
          (periodicBox (p := 2 * d) (N := qgQ m * qgL m) (qgQ m))).card := by
      congr 1
      ext y
      exact Finset.mem_image.trans (@Finset.mem_image _ _ (Classical.decEq _) _ _ _).symm
    have hcast : ((2 * d : ℕ) : ℝ) * Real.log 120 = (2 * (d : ℝ)) * Real.log 120 := by
      push_cast; ring
    rw [hcard_eq, ← hcast]
    exact hcal
  · -- Positive-capacity source/quotient logCards, `W.size J_box = 4 d`, and pushforward hotness!
    dsimp only
    let K_sep := qgSepKernel (2 * d)
    let GmodK := G_seq.quotSeq K_sep (fun _ => bot_le) (fun _ => le_top)
    let q_K := real.realHom (G_seq.quotMk K_sep (fun _ => bot_le) (fun _ => le_top))
    have hlog_G : W.logCard (real.realObj G_seq) = 6 * (d : ℝ) := by
      apply real.realObj_logCard G_seq (6 * (d : ℝ))
      have hconst : (fun m => Real.log (Nat.card (G_seq.carrier m) : ℝ) / Real.log (qgK m)) =
          fun _ => 6 * (d : ℝ) := by
        funext m
        have hlog_pos : 0 < Real.log (qgK m) := Real.log_pos (by dsimp [qgK]; linarith)
        have hcard : Nat.card (G_seq.carrier m) = (qgN m) ^ (2 * d) := by
          rw [← Nat.card_congr (MixedSubquotSeq.fullSeqEquiv (2 * d) qgN m).toEquiv,
            Nat.card_eq_fintype_card, Fintype.card_fun, Fintype.card_fin, ZMod.card]
        have hN_cast : (qgN m : ℝ) = (qgK m) ^ 3 := by
          rw [qgN_eq_cube]; dsimp [qgK]; push_cast; ring
        rw [hcard, Nat.cast_pow, hN_cast, ← pow_mul, Real.log_pow,
          mul_div_cancel_right₀ _ hlog_pos.ne']
        push_cast; ring
      change Filter.Tendsto (fun m => Real.log (Nat.card (G_seq.carrier m) : ℝ) / Real.log (qgK m))
        Filter.atTop (nhds (6 * (d : ℝ)))
      rw [hconst]
      exact tendsto_const_nhds
    have hsize_J : W.size J_box = 4 * (d : ℝ) := by
      let S_raw := (periodicBoxRaw qgScaleData (2 * d) qgQ).imageHom (qgScaleData.castHomAt G_seq G_out)
      have hlim : Filter.Tendsto
          (fun m => Real.log ((S_raw.sets m).card : ℝ) / Real.log (qgK m))
          qgScaleData.U (nhds (W.size J_box)) :=
        qgScaleData.setSize_tendsto G_out S_raw.sets (BoxWireScaleData.ApproxRaw.nonempty S_raw)
      rcases @Quotient.exact _ qgScaleData.objSetoid _ _
        (Quotient.out_eq (Quotient.mk qgScaleData.objSetoid G_seq)) with ⟨mG, hmG⟩
      have hcard_eq : ∀ᶠ m in qgScaleData.U,
          (S_raw.sets m).card = (periodicBox (p := 2 * d) (N := qgN m) (qgQ m)).card := by
        filter_upwards [qgScaleData.hU_atTop (Filter.Ici_mem_atTop mG)] with m hm
        have hcast_inj : Function.Injective (qgScaleData.castHomAt G_seq G_out m) :=
          (qgScaleData.castHomAt_bijective_of_eq (hmG m hm).symm).1
        have hequiv_inj : Function.Injective (MixedSubquotSeq.fullSeqEquiv (2 * d) qgN m) :=
          (MixedSubquotSeq.fullSeqEquiv (2 * d) qgN m).injective
        change (((periodicBox (p := 2 * d) (N := qgN m) (qgQ m)).image
          (MixedSubquotSeq.fullSeqEquiv (2 * d) qgN m)).image
          (qgScaleData.castHomAt G_seq G_out m)).card = _
        exact (Finset.card_image_of_injective _ hcast_inj).trans
          (Finset.card_image_of_injective _ hequiv_inj)
      have hlo : Filter.Tendsto (fun _ : ℕ => 4 * (d : ℝ)) qgScaleData.U (nhds (4 * (d : ℝ))) :=
        tendsto_const_nhds
      have hhi : Filter.Tendsto
          (fun m => 4 * (d : ℝ) + (2 * (d : ℝ)) * Real.log 3 / Real.log (qgK m))
          qgScaleData.U (nhds (4 * (d : ℝ))) := by
        have h0 : Filter.Tendsto (fun m => (2 * (d : ℝ)) * Real.log 3 / Real.log (qgK m))
            qgScaleData.U (nhds 0) :=
          tendsto_const_nhds.div_atTop qgScaleData.hr_tendsto
        simpa using hlo.add h0
      have hge : 4 * (d : ℝ) ≤ W.size J_box := by
        refine le_of_tendsto_of_tendsto hlo hlim ?_
        filter_upwards [hcard_eq] with m hm
        have hlog_pos : 0 < Real.log (qgK m) := Real.log_pos (by dsimp [qgK]; linarith)
        have hbd := (periodicBox_card_bounds (p := 2 * d) (Q := qgQ m) (L := qgL m)
          (by dsimp [qgQ]; positivity) (by dsimp [qgL]; omega)).1
        have hQ_pos : (0 : ℝ) < ((qgQ m : ℝ) ^ (2 * d)) := by dsimp [qgQ]; positivity
        have hR : ((qgQ m : ℝ) ^ (2 * d)) ≤ ((S_raw.sets m).card : ℝ) := by
          rw [hm]; exact_mod_cast hbd
        have hlog_le := Real.log_le_log hQ_pos hR
        have hQ_eq : (qgQ m : ℝ) = (qgK m) ^ 2 := by dsimp [qgQ, qgK]; push_cast; ring
        rw [hQ_eq, ← pow_mul, Real.log_pow] at hlog_le
        have hdiv := div_le_div_of_nonneg_right hlog_le hlog_pos.le
        rw [mul_div_cancel_right₀ _ hlog_pos.ne'] at hdiv
        convert hdiv using 1; push_cast; ring
      have hle : W.size J_box ≤ 4 * (d : ℝ) := by
        refine le_of_tendsto_of_tendsto hlim hhi ?_
        filter_upwards [hcard_eq] with m hm
        have hlog_pos : 0 < Real.log (qgK m) := Real.log_pos (by dsimp [qgK]; linarith)
        have hbd := (periodicBox_card_bounds (p := 2 * d) (Q := qgQ m) (L := qgL m)
          (by dsimp [qgQ]; positivity) (by dsimp [qgL]; omega)).2
        have hpos_card : (0 : ℝ) < ((S_raw.sets m).card : ℝ) := by
          have : NeZero (qgN m) := ⟨(qgN_pos m).ne'⟩
          rw [hm]
          exact Nat.cast_pos.mpr (Finset.card_pos.mpr ⟨0, zero_mem_periodicBox (qgQ m)⟩)
        have h2Q1_le : (2 * qgQ m + 1 : ℝ) ≤ 3 * (qgQ m : ℝ) := by
          have : (1 : ℝ) ≤ (qgQ m : ℝ) := by
            exact_mod_cast (by have := qgQ_ge_16 m; omega : 1 ≤ qgQ m)
          linarith
        have hR : ((S_raw.sets m).card : ℝ) ≤ (3 * (qgQ m : ℝ)) ^ (2 * d) := by
          rw [hm]
          calc ((periodicBox (p := 2 * d) (N := qgN m) (qgQ m)).card : ℝ)
              ≤ ((2 * qgQ m + 1 : ℕ) : ℝ) ^ (2 * d) := by exact_mod_cast hbd
            _ = (2 * (qgQ m : ℝ) + 1) ^ (2 * d) := by push_cast; rfl
            _ ≤ (3 * (qgQ m : ℝ)) ^ (2 * d) := pow_le_pow_left₀ (by positivity) h2Q1_le _
        have hlog_le := Real.log_le_log hpos_card hR
        have hQ_pos : (0 : ℝ) < (qgQ m : ℝ) := by dsimp [qgQ]; positivity
        have hQ_eq : (qgQ m : ℝ) = (qgK m) ^ 2 := by dsimp [qgQ, qgK]; push_cast; ring
        rw [Real.log_pow, Real.log_mul (by norm_num) hQ_pos.ne', hQ_eq, Real.log_pow] at hlog_le
        have hdiv := div_le_div_of_nonneg_right hlog_le hlog_pos.le
        have hrhs : ((2 * d : ℕ) : ℝ) * (Real.log 3 + 2 * Real.log (qgK m)) / Real.log (qgK m) =
            4 * (d : ℝ) + (2 * (d : ℝ)) * Real.log 3 / Real.log (qgK m) := by
          push_cast
          field_simp [hlog_pos.ne']
          ring
        linarith
      exact le_antisymm hle hge
    have hlog_K : W.logCard (real.realObj GmodK) = 2 * (d : ℝ) := by
      simpa [Nat.cast_mul, Nat.cast_ofNat] using qgSepKernel_logCard (2 * d)
    have hpos_K : 0 < W.logCard (real.realObj GmodK) := by
      rw [hlog_K]
      have : (1 : ℝ) ≤ (d : ℝ) := Nat.one_le_cast.mpr hd
      linarith
    have hhot : W.pushforward q_K J_box = W.hot (real.realObj GmodK) :=
      dual_box_separated_pushforward_hot qgScaleData (2 * d) qgQ qgL
        (fun _ => rfl)
        (Filter.Eventually.of_forall qgQ_ge_16)
        (Filter.Eventually.of_forall qgL_ge_16)
        K_sep
        (Filter.Eventually.of_forall (qgSepKernel_annihilator_separated (2 * d)))
    exact ⟨hlog_G, hsize_J, hlog_K, hpos_K, hhot⟩

end QuotientGradingPart1

/-! #### Part 2: `v1` §§4.1–4.2 Mixed-Pad Cauchy, Carry & Defect-to-Energy Bridge -/

section MixedPadBridgePart2

/-- **Cauchy Limit Existence and Exponential Tail Bound (`v1` lines 1048–1055):**
Bridges `C97_MixedExtensionCore.geom_cauchy_dist_le` to complete metric spaces (yielding the
limiting restriction `ρ_{a,b;ℓ} v` and `MixedPadInput.hApprox_tendsto` from consecutive
canonical binary approximant steps `dist (f (k + 1)) (f k) ≤ C₂ * exp(-c₂ * k)`). -/
theorem cauchy_limit_and_tail_of_geom_step {α : Type*} [MetricSpace α] [CompleteSpace α]
    (f : ℕ → α) {C₂ c₂ : ℝ} (hC₂ : 0 ≤ C₂) (hc₂ : 0 < c₂)
    (hstep : ∀ k : ℕ, dist (f (k + 1)) (f k) ≤ C₂ * Real.exp (-c₂ * (k : ℝ))) :
    CauchySeq f ∧
      ∃ x : α, Filter.Tendsto f Filter.atTop (nhds x) ∧
        ∀ j : ℕ, dist (f j) x ≤ (C₂ / (1 - Real.exp (-c₂))) * Real.exp (-c₂ * (j : ℝ)) := by
  have h1mq_pos : 0 < 1 - Real.exp (-c₂) := by
    have : Real.exp (-c₂) < 1 := Real.exp_lt_one_iff.mpr (by linarith)
    linarith
  have htail : ∀ j r : ℕ,
      dist (f j) (f (j + r)) ≤ (C₂ / (1 - Real.exp (-c₂))) * Real.exp (-c₂ * (j : ℝ)) :=
    geom_cauchy_dist_le dist dist_self dist_comm dist_triangle f hC₂ hc₂ hstep
  have hdecay : Filter.Tendsto
      (fun j : ℕ => (C₂ / (1 - Real.exp (-c₂))) * Real.exp (-c₂ * (j : ℝ)))
      Filter.atTop (nhds 0) := by
    have hexp : Filter.Tendsto (fun j : ℕ => Real.exp (-c₂ * (j : ℝ))) Filter.atTop (nhds 0) := by
      have hneg : Filter.Tendsto (fun j : ℕ => -c₂ * (j : ℝ)) Filter.atTop Filter.atBot := by
        simpa [neg_mul] using Filter.Tendsto.const_mul_atTop_of_neg (neg_lt_zero.mpr hc₂)
          tendsto_natCast_atTop_atTop
      exact Real.tendsto_exp_atBot.comp hneg
    simpa using (tendsto_const_nhds (x := C₂ / (1 - Real.exp (-c₂)))).mul hexp
  have hcauchy : CauchySeq f := by
    rw [Metric.cauchySeq_iff]
    intro ε hε
    rcases (Metric.tendsto_atTop.mp hdecay) ε hε with ⟨N, hN⟩
    refine ⟨N, fun m hm n hn => ?_⟩
    have hbd_N : (C₂ / (1 - Real.exp (-c₂))) * Real.exp (-c₂ * (N : ℝ)) < ε := by
      have h := hN N le_rfl
      rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)] at h
      exact h
    wlog hmn : m ≤ n generalizing m n
    · rw [dist_comm]
      exact this n hn m hm (le_of_not_ge hmn)
    have hexp_mono : Real.exp (-c₂ * (m : ℝ)) ≤ Real.exp (-c₂ * (N : ℝ)) :=
      Real.exp_le_exp.mpr (by nlinarith [Nat.cast_le (α := ℝ).mpr hm])
    have h1 := htail m (n - m)
    rw [Nat.add_sub_cancel' hmn] at h1
    have h2 : (C₂ / (1 - Real.exp (-c₂))) * Real.exp (-c₂ * (m : ℝ)) ≤
        (C₂ / (1 - Real.exp (-c₂))) * Real.exp (-c₂ * (N : ℝ)) :=
      mul_le_mul_of_nonneg_left hexp_mono (by positivity)
    linarith
  rcases cauchySeq_tendsto_of_complete hcauchy with ⟨x, hx⟩
  refine ⟨hcauchy, x, hx, fun j => ?_⟩
  have hadd : Filter.Tendsto (fun r : ℕ => j + r) Filter.atTop Filter.atTop := by
    simpa only [add_comm] using Filter.tendsto_add_atTop_nat j
  have hdist_lim : Filter.Tendsto (fun r : ℕ => dist (f j) (f (j + r))) Filter.atTop
      (nhds (dist (f j) x)) :=
    tendsto_const_nhds.dist (hx.comp hadd)
  exact le_of_tendsto hdist_lim (Filter.Eventually.of_forall (htail j))

/-- **Rare-Carry Entropy & Common-Error Displacement Bound (`v1` lines 1066–1095):**
Combines `C97_MixedExtensionCore.shannonH_rare_error_le` with the `L_j` carry-truncation error
fraction `p ≤ C_mat * 2 ^ (-(j - j / 2 : ℤ))` (`matrix_carry_trunc_Lj_card_le`): proves that
for `p ≤ 1 / 2`, `1 ≤ ℓ`, `1 ≤ j`, and alphabet size `K ≤ ℓ ^ m`, the reading-refinement
displacement `2 * T * √(shannonH E)` is bounded by an explicit `C_G * √((1 + j + m log ℓ) * 2^(-j/2))`
matching `C97_MixedExtensionCore.inner_defect_error_tendsto_zero`. -/
theorem rare_carry_shannonH_and_common_error_le
    {Ω : Type*} [Fintype Ω] [Nonempty Ω] {K m ℓ j : ℕ}
    (hK : 0 < K) (hK_le : K ≤ ℓ ^ m) (hℓ : 1 ≤ ℓ) (hj : 1 ≤ j)
    (E : Ω → Fin K)
    {C_mat T : ℝ} (hC_mat : 0 ≤ C_mat) (hT : 0 ≤ T)
    (hp_le_half : ((Finset.univ.filter (fun ω : Ω => E ω ≠ ⟨0, hK⟩)).card : ℝ) /
      (Fintype.card Ω : ℝ) ≤ 1 / 2)
    (hp_carry : ((Finset.univ.filter (fun ω : Ω => E ω ≠ ⟨0, hK⟩)).card : ℝ) /
      (Fintype.card Ω : ℝ) ≤ C_mat * (2 : ℝ) ^ (-((j - j / 2 : ℕ) : ℤ))) :
    shannonH E ≤
      (2 * C_mat * (1 + Real.log (max 1 (1 / C_mat)) + Real.log 2)) *
        ((1 + (j : ℝ) + (m : ℝ) * Real.log (ℓ : ℝ)) * (2 : ℝ) ^ (-(j : ℝ) / 2)) ∧
    2 * T * Real.sqrt (shannonH E) ≤
      (2 * T * Real.sqrt (2 * C_mat * (1 + Real.log (max 1 (1 / C_mat)) + Real.log 2))) *
        Real.sqrt ((1 + (j : ℝ) + (m : ℝ) * Real.log (ℓ : ℝ)) * (2 : ℝ) ^ (-(j : ℝ) / 2)) := by
  let p : ℝ := ((Finset.univ.filter (fun ω : Ω => E ω ≠ ⟨0, hK⟩)).card : ℝ) /
    (Fintype.card Ω : ℝ)
  have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hlogℓ : 0 ≤ Real.log (ℓ : ℝ) := Real.log_nonneg (Nat.one_le_cast.mpr hℓ)
  have hp_nn : 0 ≤ p := by dsimp [p]; positivity
  have hA_nn : 0 ≤ 2 * C_mat * (1 + Real.log (max 1 (1 / C_mat)) + Real.log 2) := by
    have hlogM : 0 ≤ Real.log (max 1 (1 / C_mat)) := Real.log_nonneg (le_max_left _ _)
    positivity
  have hB_nn : 0 ≤ (1 + (j : ℝ) + (m : ℝ) * Real.log (ℓ : ℝ)) * (2 : ℝ) ^ (-(j : ℝ) / 2) := by
    positivity
  suffices hH : shannonH E ≤
      (2 * C_mat * (1 + Real.log (max 1 (1 / C_mat)) + Real.log 2)) *
        ((1 + (j : ℝ) + (m : ℝ) * Real.log (ℓ : ℝ)) * (2 : ℝ) ^ (-(j : ℝ) / 2)) by
    refine ⟨hH, ?_⟩
    calc 2 * T * Real.sqrt (shannonH E)
        ≤ 2 * T * Real.sqrt ((2 * C_mat * (1 + Real.log (max 1 (1 / C_mat)) + Real.log 2)) *
            ((1 + (j : ℝ) + (m : ℝ) * Real.log (ℓ : ℝ)) * (2 : ℝ) ^ (-(j : ℝ) / 2))) :=
          mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hH) (by positivity)
      _ = (2 * T * Real.sqrt (2 * C_mat * (1 + Real.log (max 1 (1 / C_mat)) + Real.log 2))) *
            Real.sqrt ((1 + (j : ℝ) + (m : ℝ) * Real.log (ℓ : ℝ)) * (2 : ℝ) ^ (-(j : ℝ) / 2)) := by
          rw [Real.sqrt_mul hA_nn]; ring
  rcases eq_or_lt_of_le hp_nn with hp0 | hp_pos
  · have hH0 : shannonH E = 0 := (shannonH_rare_error_le hK E).1 hp0.symm
    rw [hH0]
    exact mul_nonneg hA_nn hB_nn
  · have hrare : shannonH E ≤ p * (1 + Real.log (1 / p)) + p * Real.log (K : ℝ) :=
      (shannonH_rare_error_le hK E).2 hp_pos hp_le_half
    have hC_pos : 0 < C_mat := by
      by_contra hle
      have hC0 : C_mat = 0 := le_antisymm (not_lt.mp hle) hC_mat
      rw [hC0, zero_mul] at hp_carry
      linarith
    -- Upper bound `2^(-(j - j/2)) ≤ 2^(-j/2)` since `j ≤ 2 * (j - j / 2)`
    have hpow_le : (2 : ℝ) ^ (-((j - j / 2 : ℕ) : ℤ)) ≤ (2 : ℝ) ^ (-(j : ℝ) / 2) := by
      rw [← Real.rpow_intCast (2 : ℝ), Real.rpow_def_of_pos zero_lt_two,
        Real.rpow_def_of_pos zero_lt_two]
      have hexp : ((-((j - j / 2 : ℕ) : ℤ) : ℤ) : ℝ) ≤ -(j : ℝ) / 2 := by
        have hnat : j ≤ 2 * (j - j / 2) := by omega
        have hR : (j : ℝ) ≤ 2 * ((j - j / 2 : ℕ) : ℝ) := by exact_mod_cast hnat
        push_cast; linarith
      exact Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hexp hlog2.le)
    -- Bound `p ≤ C_mat * 2^(-j/2)` and `q := min (1/2) (C_mat * 2^(-j/2))`
    have hp_le_q : p ≤ min (1 / 2) (C_mat * (2 : ℝ) ^ (-(j : ℝ) / 2)) :=
      le_min hp_le_half (hp_carry.trans (mul_le_mul_of_nonneg_left hpow_le hC_mat))
    set q : ℝ := min (1 / 2) (C_mat * (2 : ℝ) ^ (-(j : ℝ) / 2))
    have hq_pos : 0 < q := lt_of_lt_of_le hp_pos hp_le_q
    have hq_le_half : q ≤ 1 / 2 := min_le_left _ _
    -- Monotonicity of `x ↦ x * (1 + log(1/x))` on `(0, 1/2]` (derivative `log(1/x) > 0`!)
    have hmon : p * (1 + Real.log (1 / p)) ≤ q * (1 + Real.log (1 / q)) := by
      -- Using `log(1/p) = log(1/q) + log(q/p)` and `p * log(q/p) ≤ p * (q/p - 1) = q - p`:
      -- `q * (1 + log(1/q)) - p * (1 + log(1/p)) = (q - p) + (q - p) * log(1/q) - p * log(q/p)
      --   ≥ (q - p) * log(1/q) ≥ 0`!
      have h1q_ge2 : (2 : ℝ) ≤ 1 / q := by
        rw [le_div_iff₀ hq_pos]; linarith
      have hlog1q_nn : 0 ≤ Real.log (1 / q) := Real.log_nonneg (by linarith)
      have hqp_ge1 : 1 ≤ q / p := (one_le_div hp_pos).mpr hp_le_q
      have hlog_qp_nn : 0 ≤ Real.log (q / p) := Real.log_nonneg hqp_ge1
      have hlog_split : Real.log (1 / p) = Real.log (1 / q) + Real.log (q / p) := by
        rw [← Real.log_mul (by positivity) (by positivity)]
        congr 1; field_simp [hp_pos.ne', hq_pos.ne']
      have hlog_qp_le : Real.log (q / p) ≤ q / p - 1 := Real.log_le_sub_one_of_pos (by positivity)
      have hp_log_qp : p * Real.log (q / p) ≤ q - p := by
        have := mul_le_mul_of_nonneg_left hlog_qp_le hp_pos.le
        have heq : p * (q / p - 1) = q - p := by field_simp [hp_pos.ne']
        linarith
      have hdiff_nn : 0 ≤ (q - p) * Real.log (1 / q) :=
        mul_nonneg (by linarith) hlog1q_nn
      rw [hlog_split]
      nlinarith
    -- Now bound `q * (1 + log(1/q))`:
    have hq_le_C : q ≤ C_mat * (2 : ℝ) ^ (-(j : ℝ) / 2) := min_le_right _ _
    have hlog1q_le : Real.log (1 / q) ≤
        Real.log (max 1 (1 / C_mat)) + ((j : ℝ) / 2) * Real.log 2 + Real.log 2 := by
      -- Either `q = 1/2` (then `log(1/q) = log 2`) or `q = C_mat * 2^(-j/2)`
      rcases min_cases (1 / 2 : ℝ) (C_mat * (2 : ℝ) ^ (-(j : ℝ) / 2)) with ⟨hq_eq, _⟩ | ⟨hq_eq, _⟩
      · dsimp only [q]; rw [hq_eq]
        have h1 : (1 : ℝ) / (1 / 2) = 2 := by norm_num
        rw [h1]
        have hlogM : 0 ≤ Real.log (max 1 (1 / C_mat)) := Real.log_nonneg (le_max_left _ _)
        have hj_nn : 0 ≤ ((j : ℝ) / 2) * Real.log 2 := by positivity
        linarith
      · dsimp only [q]; rw [hq_eq]
        have h1 : 1 / (C_mat * (2 : ℝ) ^ (-(j : ℝ) / 2)) = (1 / C_mat) * (2 : ℝ) ^ ((j : ℝ) / 2) := by
          rw [show -(j : ℝ) / 2 = -((j : ℝ) / 2) by ring, Real.rpow_neg zero_lt_two.le]
          field_simp [hC_pos.ne']
        rw [h1, Real.log_mul (by positivity) (by positivity), Real.log_rpow zero_lt_two]
        have hlogM : Real.log (1 / C_mat) ≤ Real.log (max 1 (1 / C_mat)) :=
          Real.log_le_log (by positivity) (le_max_right _ _)
        linarith
    have hlogK_le : Real.log (K : ℝ) ≤ (m : ℝ) * Real.log (ℓ : ℝ) := by
      have hK_pos : (0 : ℝ) < (K : ℝ) := Nat.cast_pos.mpr hK
      have hleR : (K : ℝ) ≤ ((ℓ : ℝ) ^ m) := by exact_mod_cast hK_le
      exact (Real.log_le_log hK_pos hleR).trans_eq (Real.log_pow (ℓ : ℝ) m)
    have hK_term : p * Real.log (K : ℝ) ≤
        (C_mat * (2 : ℝ) ^ (-(j : ℝ) / 2)) * ((m : ℝ) * Real.log (ℓ : ℝ)) := by
      have hp_le_C : p ≤ C_mat * (2 : ℝ) ^ (-(j : ℝ) / 2) := hp_le_q.trans hq_le_C
      calc p * Real.log (K : ℝ)
          ≤ p * ((m : ℝ) * Real.log (ℓ : ℝ)) := mul_le_mul_of_nonneg_left hlogK_le hp_pos.le
        _ ≤ (C_mat * (2 : ℝ) ^ (-(j : ℝ) / 2)) * ((m : ℝ) * Real.log (ℓ : ℝ)) :=
            mul_le_mul_of_nonneg_right hp_le_C (by positivity)
    have hM_ge1 : 1 ≤ 1 + Real.log (max 1 (1 / C_mat)) + Real.log 2 := by
      have hlogM : 0 ≤ Real.log (max 1 (1 / C_mat)) := Real.log_nonneg (le_max_left _ _)
      linarith
    have h1q_bound : 1 + Real.log (1 / q) ≤
        2 * (1 + Real.log (max 1 (1 / C_mat)) + Real.log 2) * (1 + (j : ℝ)) := by
      have hlogM : 0 ≤ Real.log (max 1 (1 / C_mat)) := Real.log_nonneg (le_max_left _ _)
      have hjR : (1 : ℝ) ≤ (j : ℝ) := Nat.one_le_cast.mpr hj
      nlinarith
    have hfirst : q * (1 + Real.log (1 / q)) ≤
        (C_mat * (2 : ℝ) ^ (-(j : ℝ) / 2)) *
          (2 * (1 + Real.log (max 1 (1 / C_mat)) + Real.log 2) * (1 + (j : ℝ))) :=
      mul_le_mul hq_le_C h1q_bound (by
        have : (2 : ℝ) ≤ 1 / q := by rw [le_div_iff₀ hq_pos]; linarith
        have : 0 ≤ Real.log (1 / q) := Real.log_nonneg (by linarith)
        linarith) (by positivity)
    have hsecond : (C_mat * (2 : ℝ) ^ (-(j : ℝ) / 2)) * ((m : ℝ) * Real.log (ℓ : ℝ)) ≤
        (C_mat * (2 : ℝ) ^ (-(j : ℝ) / 2)) *
          (2 * (1 + Real.log (max 1 (1 / C_mat)) + Real.log 2) * ((m : ℝ) * Real.log (ℓ : ℝ))) := by
      have hfac : (1 : ℝ) ≤ 2 * (1 + Real.log (max 1 (1 / C_mat)) + Real.log 2) := by linarith
      have hml_nn : 0 ≤ (m : ℝ) * Real.log (ℓ : ℝ) := by positivity
      have h1 : (m : ℝ) * Real.log (ℓ : ℝ) ≤
          2 * (1 + Real.log (max 1 (1 / C_mat)) + Real.log 2) * ((m : ℝ) * Real.log (ℓ : ℝ)) := by
        nlinarith
      exact mul_le_mul_of_nonneg_left h1 (by positivity)
    have hcomb : shannonH E ≤
        (C_mat * (2 : ℝ) ^ (-(j : ℝ) / 2)) *
          (2 * (1 + Real.log (max 1 (1 / C_mat)) + Real.log 2) * (1 + (j : ℝ))) +
        (C_mat * (2 : ℝ) ^ (-(j : ℝ) / 2)) *
          (2 * (1 + Real.log (max 1 (1 / C_mat)) + Real.log 2) * ((m : ℝ) * Real.log (ℓ : ℝ))) := by
      linarith [hrare, hmon, hK_term, hfirst, hsecond]
    linarith [hcomb]

/-- **Macroscopic Defect Convergence from Inner Defect-Error Vanishing (`v1` lines 1104–1118):**
Consumes `C97_MixedExtensionCore.inner_defect_error_tendsto_zero`: if finite-level mixed-pad
defects `def_j` differ from the binary defect `def_bin` by at most
`C_m * √(2 j log 2 + log ℓ) * e_j`, then `def_j → def_bin` as `j → ∞` (at fixed scale `k, ℓ`). -/
theorem macroscopic_defect_tendsto_of_inner_error
    {C_m C_G c : ℝ} (hC_m : 0 ≤ C_m) (hC_G : 0 ≤ C_G) (hc : 0 < c)
    (m : ℕ) {ℓ : ℕ} (hℓ : 1 ≤ ℓ)
    (defSeq : ℕ → ℝ) (defBin : ℝ)
    (hbound : ∀ j : ℕ,
      |defSeq j - defBin| ≤
        C_m * (Real.sqrt (2 * (j : ℝ) * Real.log 2 + Real.log (ℓ : ℝ)) *
          (C_G * (Real.exp (-c * (j : ℝ)) +
            Real.sqrt ((1 + (j : ℝ) + (m : ℝ) * Real.log (ℓ : ℝ)) *
              (2 : ℝ) ^ (-(j : ℝ) / 2)))))) :
    Filter.Tendsto defSeq Filter.atTop (nhds defBin) := by
  have hinner := inner_defect_error_tendsto_zero hC_G hc m hℓ
  have herr : Filter.Tendsto
      (fun j : ℕ =>
        C_m * (Real.sqrt (2 * (j : ℝ) * Real.log 2 + Real.log (ℓ : ℝ)) *
          (C_G * (Real.exp (-c * (j : ℝ)) +
            Real.sqrt ((1 + (j : ℝ) + (m : ℝ) * Real.log (ℓ : ℝ)) *
              (2 : ℝ) ^ (-(j : ℝ) / 2))))))
      Filter.atTop (nhds 0) := by
    simpa using (tendsto_const_nhds (x := C_m)).mul hinner
  rw [Metric.tendsto_atTop]
  intro ε hε
  rcases Metric.tendsto_atTop.mp herr ε hε with ⟨J₀, hJ₀⟩
  refine ⟨J₀, fun j hj => ?_⟩
  have h1 := hJ₀ j hj
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (by
    have hlogℓ : 0 ≤ Real.log (ℓ : ℝ) := Real.log_nonneg (Nat.one_le_cast.mpr hℓ)
    positivity)] at h1
  rw [Real.dist_eq]
  exact lt_of_le_of_lt (hbound j) h1

/-- **Oriented Cell Energy Nonnegativity, Nested-Core Monotonicity & Core/Tail Split
(`v1` lines 1124–1135):**
For finite triangulation cells `κ` with Dirichlet energy `E κ ≥ 0` and invariant primitive
`|ω κ| ≤ E κ`, the oriented cell energy `J κ = E κ + ω κ` satisfies:
1. `0 ≤ J κ ≤ 2 * E κ`;
2. monotonicity `S_core ⊆ S → ∑ κ ∈ S_core, J κ ≤ ∑ κ ∈ S, J κ`;
3. exact core/tail difference bound for any two fields `(J_F, J_f)` on `S_core ⊆ S`:
   `|∑ κ ∈ S, J_F κ - ∑ κ ∈ S, J_f κ| ≤
     |∑ κ ∈ S_core, J_F κ - ∑ κ ∈ S_core, J_f κ| + ∑ κ ∈ S \ S_core, J_F κ + ∑ κ ∈ S \ S_core, J_f κ`. -/
theorem oriented_energy_nonneg_mono_and_core_tail_diff
    {Cell : Type*} [DecidableEq Cell]
    (E_F ω_F E_f ω_f : Cell → ℝ)
    (hω_F : ∀ κ, |ω_F κ| ≤ E_F κ)
    (hω_f : ∀ κ, |ω_f κ| ≤ E_f κ)
    (S_core S : Finset Cell) (hsub : S_core ⊆ S) :
    let J_F : Cell → ℝ := fun κ => E_F κ + ω_F κ
    let J_f : Cell → ℝ := fun κ => E_f κ + ω_f κ
    (∀ κ, 0 ≤ J_F κ ∧ J_F κ ≤ 2 * E_F κ) ∧
    (∑ κ ∈ S_core, J_F κ ≤ ∑ κ ∈ S, J_F κ) ∧
    |(∑ κ ∈ S, J_F κ) - (∑ κ ∈ S, J_f κ)| ≤
      |(∑ κ ∈ S_core, J_F κ) - (∑ κ ∈ S_core, J_f κ)| +
        (∑ κ ∈ S \ S_core, J_F κ) + (∑ κ ∈ S \ S_core, J_f κ) := by
  intro J_F J_f
  have hJF_cell : ∀ κ, 0 ≤ J_F κ ∧ J_F κ ≤ 2 * E_F κ := fun κ => by
    have h := abs_le.mp (hω_F κ)
    exact ⟨by dsimp [J_F]; linarith, by dsimp [J_F]; linarith⟩
  have hJf_nn : ∀ κ, 0 ≤ J_f κ := fun κ => by
    have h := abs_le.mp (hω_f κ)
    dsimp [J_f]; linarith
  have hsplit_F : ∑ κ ∈ S, J_F κ = (∑ κ ∈ S_core, J_F κ) + ∑ κ ∈ S \ S_core, J_F κ :=
    (Finset.sum_sdiff hsub).symm.trans (add_comm _ _)
  have hsplit_f : ∑ κ ∈ S, J_f κ = (∑ κ ∈ S_core, J_f κ) + ∑ κ ∈ S \ S_core, J_f κ :=
    (Finset.sum_sdiff hsub).symm.trans (add_comm _ _)
  have htail_F_nn : 0 ≤ ∑ κ ∈ S \ S_core, J_F κ :=
    Finset.sum_nonneg (fun κ _ => (hJF_cell κ).1)
  have htail_f_nn : 0 ≤ ∑ κ ∈ S \ S_core, J_f κ :=
    Finset.sum_nonneg (fun κ _ => hJf_nn κ)
  refine ⟨hJF_cell, by linarith [hsplit_F, htail_F_nn], ?_⟩
  rw [hsplit_F, hsplit_f]
  have hrew : ((∑ κ ∈ S_core, J_F κ) + ∑ κ ∈ S \ S_core, J_F κ) -
      ((∑ κ ∈ S_core, J_f κ) + ∑ κ ∈ S \ S_core, J_f κ) =
      ((∑ κ ∈ S_core, J_F κ) - (∑ κ ∈ S_core, J_f κ)) +
        ((∑ κ ∈ S \ S_core, J_F κ) - (∑ κ ∈ S \ S_core, J_f κ)) := by ring
  rw [hrew]
  calc |((∑ κ ∈ S_core, J_F κ) - (∑ κ ∈ S_core, J_f κ)) +
          ((∑ κ ∈ S \ S_core, J_F κ) - (∑ κ ∈ S \ S_core, J_f κ))|
      ≤ |(∑ κ ∈ S_core, J_F κ) - (∑ κ ∈ S_core, J_f κ)| +
          |(∑ κ ∈ S \ S_core, J_F κ) - (∑ κ ∈ S \ S_core, J_f κ)| := abs_add_le _ _
    _ ≤ |(∑ κ ∈ S_core, J_F κ) - (∑ κ ∈ S_core, J_f κ)| +
          (|∑ κ ∈ S \ S_core, J_F κ| + |∑ κ ∈ S \ S_core, J_f κ|) :=
        add_le_add le_rfl (abs_sub _ _)
    _ = |(∑ κ ∈ S_core, J_F κ) - (∑ κ ∈ S_core, J_f κ)| +
          (∑ κ ∈ S \ S_core, J_F κ) + (∑ κ ∈ S \ S_core, J_f κ) := by
        rw [abs_of_nonneg htail_F_nn, abs_of_nonneg htail_f_nn]; ring

/-- **Mixed-Pad Lipschitz & Two-Parameter Energy Bound from Concrete Finite Truncations
(`v1` lines 1120–1165, bridging directly to `MixedPadInput`):**
Derives BOTH `Lip_res ≤ Lip_f` (from `inner_defect_error_tendsto_zero`) AND `J_res ≤ J_f`
from concrete finite-scale mixed-pad core/tail decompositions (`J_F = J_core_F + J_tail_F`,
`J_sep = J_core_sep + J_tail_sep`), vanishing core discrepancy at each fixed truncation height
`Y > 0`, cusp tail bound `J_tail_F Y j + J_tail_sep Y j ≤ C_tail * Lip_f ^ 2 / Y`, grading
non-increase `J_PF j ≤ J_F j`, separate-action energy convergence `J_sep j → J_f`, and lower
semicontinuity `hLSC`. -/
theorem mixed_pad_energy_and_lip_of_finite_truncation
    {C_lip C_G c C_tail Lip_f Lip_res J_f J_res : ℝ}
    (hC_lip : 0 ≤ C_lip) (hC_G : 0 ≤ C_G) (hc : 0 < c) (hC_tail : 0 ≤ C_tail)
    (m : ℕ) {ℓ : ℕ} (hℓ : 1 ≤ ℓ)
    (sigma : ℕ → ℝ)
    (hLip_from_nonexp : ∀ j : ℕ, Lip_res ≤ Lip_f + sigma j)
    (hsigma_le : ∀ j : ℕ,
      sigma j ≤
        C_lip * (Real.sqrt (2 * (j : ℝ) * Real.log 2 + Real.log (ℓ : ℝ)) *
          (C_G * (Real.exp (-c * (j : ℝ)) +
            Real.sqrt ((1 + (j : ℝ) + (m : ℝ) * Real.log (ℓ : ℝ)) *
              (2 : ℝ) ^ (-(j : ℝ) / 2))))))
    (J_F J_PF J_sep : ℕ → ℝ)
    (J_core_F J_tail_F J_core_sep J_tail_sep : ℝ → ℕ → ℝ)
    (hsplit_F : ∀ Y : ℝ, 0 < Y → ∀ j : ℕ, J_F j = J_core_F Y j + J_tail_F Y j)
    (hsplit_sep : ∀ Y : ℝ, 0 < Y → ∀ j : ℕ, J_sep j = J_core_sep Y j + J_tail_sep Y j)
    (htail_nn_F : ∀ Y : ℝ, 0 < Y → ∀ j : ℕ, 0 ≤ J_tail_F Y j)
    (htail_nn_sep : ∀ Y : ℝ, 0 < Y → ∀ j : ℕ, 0 ≤ J_tail_sep Y j)
    (hcore_tendsto : ∀ Y : ℝ, 0 < Y → ∀ ε : ℝ, 0 < ε →
      ∃ J₀ : ℕ, ∀ j : ℕ, J₀ ≤ j → |J_core_F Y j - J_core_sep Y j| ≤ ε)
    (htail_bound : ∀ Y : ℝ, 0 < Y → ∀ j : ℕ,
      J_tail_F Y j + J_tail_sep Y j ≤ C_tail * Lip_f ^ 2 / Y)
    (hGrading_noninc : ∀ j : ℕ, J_PF j ≤ J_F j)
    (hJ_sep_tendsto : ∀ ε : ℝ, 0 < ε → ∃ J₀ : ℕ, ∀ j : ℕ, J₀ ≤ j → |J_sep j - J_f| ≤ ε)
    (hLSC : ∀ L : ℝ,
      (∀ ε : ℝ, 0 < ε → ∃ J₀ : ℕ, ∀ j : ℕ, J₀ ≤ j → J_PF j ≤ L + ε) → J_res ≤ L) :
    Lip_res ≤ Lip_f ∧ J_res ≤ J_f := by
  constructor
  · -- Derive `Lip_res ≤ Lip_f` from `inner_defect_error_tendsto_zero`
    have herr : Filter.Tendsto
        (fun j : ℕ =>
          C_lip * (Real.sqrt (2 * (j : ℝ) * Real.log 2 + Real.log (ℓ : ℝ)) *
            (C_G * (Real.exp (-c * (j : ℝ)) +
              Real.sqrt ((1 + (j : ℝ) + (m : ℝ) * Real.log (ℓ : ℝ)) *
                (2 : ℝ) ^ (-(j : ℝ) / 2))))))
        Filter.atTop (nhds 0) := by
      simpa using (tendsto_const_nhds (x := C_lip)).mul (inner_defect_error_tendsto_zero hC_G hc m hℓ)
    apply le_of_forall_pos_le_add
    intro ε hε
    rcases Metric.tendsto_atTop.mp herr ε hε with ⟨J₀, hJ₀⟩
    have h1 := hJ₀ J₀ le_rfl
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (by
      have hlogℓ : 0 ≤ Real.log (ℓ : ℝ) := Real.log_nonneg (Nat.one_le_cast.mpr hℓ)
      positivity)] at h1
    linarith [hLip_from_nonexp J₀, hsigma_le J₀]
  · -- Derive `J_res ≤ J_f` by choosing truncation height `Y` first, then `j ≥ max J₁ J₂`
    apply hLSC J_f
    intro ε hε
    let Y : ℝ := (C_tail * Lip_f ^ 2 + 1) / (ε / 3)
    have hY_pos : 0 < Y := by positivity
    rcases hcore_tendsto Y hY_pos (ε / 3) (by linarith) with ⟨J₁, hJ₁⟩
    rcases hJ_sep_tendsto (ε / 3) (by linarith) with ⟨J₂, hJ₂⟩
    refine ⟨max J₁ J₂, fun j hj => ?_⟩
    have hcore := hJ₁ j ((le_max_left _ _).trans hj)
    have hsep := hJ₂ j ((le_max_right _ _).trans hj)
    have hdiff_trunc : |J_F j - J_sep j| ≤
        |J_core_F Y j - J_core_sep Y j| + (J_tail_F Y j + J_tail_sep Y j) := by
      rw [hsplit_F Y hY_pos j, hsplit_sep Y hY_pos j]
      have hrew : (J_core_F Y j + J_tail_F Y j) - (J_core_sep Y j + J_tail_sep Y j) =
          (J_core_F Y j - J_core_sep Y j) + (J_tail_F Y j - J_tail_sep Y j) := by ring
      rw [hrew]
      calc |(J_core_F Y j - J_core_sep Y j) + (J_tail_F Y j - J_tail_sep Y j)|
          ≤ |J_core_F Y j - J_core_sep Y j| + |J_tail_F Y j - J_tail_sep Y j| := abs_add_le _ _
        _ ≤ |J_core_F Y j - J_core_sep Y j| + (|J_tail_F Y j| + |J_tail_sep Y j|) :=
            add_le_add le_rfl (abs_sub _ _)
        _ = |J_core_F Y j - J_core_sep Y j| + (J_tail_F Y j + J_tail_sep Y j) := by
            rw [abs_of_nonneg (htail_nn_F Y hY_pos j), abs_of_nonneg (htail_nn_sep Y hY_pos j)]
    have htail_lt : C_tail * Lip_f ^ 2 / Y ≤ ε / 3 := by
      rw [div_le_iff₀ hY_pos]
      have hY_mul : ε / 3 * Y = C_tail * Lip_f ^ 2 + 1 := by
        dsimp [Y]
        field_simp [(by linarith : ε / 3 ≠ 0)]
      linarith
    have hF_le : J_F j ≤ J_sep j + 2 * (ε / 3) := by
      have h1 := (abs_le.mp hdiff_trunc).2
      have h2 := htail_bound Y hY_pos j
      linarith
    have hsep_le : J_sep j ≤ J_f + ε / 3 := (abs_le.mp hsep).2 |> fun h => by linarith
    linarith [hGrading_noninc j]

end MixedPadBridgePart2

end

end IntegralMTBrauer
