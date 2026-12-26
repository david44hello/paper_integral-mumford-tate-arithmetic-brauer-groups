-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import IntegralMTBrauer.Defs.MixedTransport
public import IntegralMTBrauer.Defs.C97Interfaces
public import IntegralMTBrauer.Proofs.P1_RadiusAndMixed
public import Mathlib.LinearAlgebra.Matrix.Rank
public import Mathlib.Analysis.SpecificLimits.Basic
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Data.ZMod.Basic

@[expose] public section

namespace IntegralMTBrauer

/-! ## Pivot #3 (§4.1, Lemma 4.1, `v1` lines 827--865):
Whole-Word Controlled-Translation Permutation Rank Estimate and Single-Letter-Error Obstruction

Proves the finite-word linear-algebraic rank step at `v1` lines 836--845 directly in Mathlib using
`Matrix.rank_le_card_of_support_subset`:
1. `controlledTransMatrix`: permutation matrix of `(w, u) ↦ (w, u + Q w)` on `W × U` over any
   field `𝕜` (for finite word space `W` and finite additive group `U`).
2. `rank_sub_controlledTransMatrix_le` & `normalized_rank_sub_controlledTransMatrix_le`:
   if `Q, Q_hat : W → U` agree off an exceptional word set `E : Finset W`, then
   `rank(M_Q - M_{Q_hat}) ≤ |E| * |U|`, and dividing by `|W × U| = |W| * |U|` cancels the
   independent register factor `|U|` identically:
     `(rank(M_Q - M_{Q_hat}) : ℝ) / |W × U| ≤ |E| / |W|`.
   Also proves the transposed (column-indexed) version via `Matrix.rank_transpose`.
3. `single_letter_error_word_fraction_eq_and_tendsto_one` (`v1` lines 841--843): proves that a
   nonzero single-letter error rate `p ∈ (0, 1)` repeated independently across `L`-letter words
   produces exceptional word fraction `1 - (1 - p)^L → 1` (confirming a whole-word predictor is
   strictly required).
4. `WholeWordBusemannCloudInput` & `lem_4_1_of_whole_word_rank`: derives vanishing ordinary
   normalized permutation rank error from `|E_k| / |W_k| → 0`, invokes the supplied scalar
   implication `hA_secB3_fixes` (representing `A` §B3 state equality from vanishing rank error +
   template control) to derive `hh_UQ_sum`, and chains directly into the first conjunct of
   `Proofs.lem_4_1_mixed_refine_proof`. (The separate relative-permutation `g - 1` rank bound
   `normalized_rank_rel_controlledTransMatrix_sub_one_le` for `adele.pdf` p. 35 is proved
   independently below and is not consumed by `lem_4_1_of_whole_word_rank`.) -/

section WholeWordPermutationRank

variable {W U 𝕜 : Type*} [DecidableEq W] [DecidableEq U] [AddCommGroup U] [Field 𝕜]

/-- Off the exceptional word set `E : Finset W`, the rows of `M_Q - M_{Q_hat}` vanish identically. -/
lemma support_row_sub_controlledTransMatrix_subset
    {Q Q_hat : W → U} {E : Finset W}
    (hagree : ∀ w : W, w ∉ E → Q w = Q_hat w)
    [Fintype U] :
    Function.support (controlledTransMatrix 𝕜 Q - controlledTransMatrix 𝕜 Q_hat).row ⊆
      ((E ×ˢ (Finset.univ : Finset U) : Finset (W × U)) : Set (W × U)) := by
  intro i hi
  rw [Function.mem_support] at hi
  rw [Finset.mem_coe, Finset.mem_product]
  refine ⟨?_, Finset.mem_univ i.2⟩
  by_contra hnotE
  apply hi
  ext j
  change (controlledTransMatrix 𝕜 Q - controlledTransMatrix 𝕜 Q_hat) i j = 0
  simp only [Matrix.sub_apply, controlledTransMatrix, Matrix.of_apply, controlledTransEquiv,
    Equiv.coe_fn_mk, hagree i.1 hnotE]
  exact sub_self _

/-- **Core Rank Bound (`v1` lines 836--840):**
`rank (M_Q - M_{Q_hat}) ≤ E.card * Fintype.card U` via `Matrix.rank_le_card_of_support_subset`. -/
theorem rank_sub_controlledTransMatrix_le
    [Fintype W] [Fintype U]
    {Q Q_hat : W → U} {E : Finset W}
    (hagree : ∀ w : W, w ∉ E → Q w = Q_hat w) :
    (controlledTransMatrix 𝕜 Q - controlledTransMatrix 𝕜 Q_hat).rank ≤
      E.card * Fintype.card U := by
  have hsub := support_row_sub_controlledTransMatrix_subset (𝕜 := 𝕜) hagree
  have hle := Matrix.rank_le_card_of_support_subset
    (controlledTransMatrix 𝕜 Q - controlledTransMatrix 𝕜 Q_hat)
    (E ×ˢ (Finset.univ : Finset U)) hsub
  rwa [Finset.card_product, Finset.card_univ] at hle

/-- **Normalized Rank Bound with Exact Cancellation of the Independent Register `U` (`v1` 838--840):**
`(rank (M_Q - M_{Q_hat}) : ℝ) / Fintype.card (W × U) ≤ E.card / Fintype.card W`. -/
theorem normalized_rank_sub_controlledTransMatrix_le
    [Fintype W] [Fintype U]
    (hW : 0 < Fintype.card W) (hU : 0 < Fintype.card U)
    {Q Q_hat : W → U} {E : Finset W}
    (hagree : ∀ w : W, w ∉ E → Q w = Q_hat w) :
    ((controlledTransMatrix 𝕜 Q - controlledTransMatrix 𝕜 Q_hat).rank : ℝ) /
        (Fintype.card (W × U) : ℝ) ≤
      (E.card : ℝ) / (Fintype.card W : ℝ) := by
  have hrank : ((controlledTransMatrix 𝕜 Q - controlledTransMatrix 𝕜 Q_hat).rank : ℝ) ≤
      (E.card : ℝ) * (Fintype.card U : ℝ) := by
    exact_mod_cast rank_sub_controlledTransMatrix_le (𝕜 := 𝕜) hagree
  have hW_pos : (0 : ℝ) < (Fintype.card W : ℝ) := Nat.cast_pos.mpr hW
  have hU_pos : (0 : ℝ) < (Fintype.card U : ℝ) := Nat.cast_pos.mpr hU
  rw [Fintype.card_prod, Nat.cast_mul]
  calc ((controlledTransMatrix 𝕜 Q - controlledTransMatrix 𝕜 Q_hat).rank : ℝ) /
        ((Fintype.card W : ℝ) * (Fintype.card U : ℝ))
      ≤ ((E.card : ℝ) * (Fintype.card U : ℝ)) /
        ((Fintype.card W : ℝ) * (Fintype.card U : ℝ)) :=
        div_le_div_of_nonneg_right hrank (mul_pos hW_pos hU_pos).le
    _ = (E.card : ℝ) / (Fintype.card W : ℝ) :=
        mul_div_mul_right _ _ hU_pos.ne'

/-- **Column-Indexed (Transposed) Normalized Rank Bound:**
The transposed permutation matrices `(M_Q).transpose - (M_{Q_hat}).transpose` satisfy the exact
same normalized rank bound. -/
theorem normalized_rank_sub_controlledTransMatrix_transpose_le
    [Fintype W] [Fintype U]
    (hW : 0 < Fintype.card W) (hU : 0 < Fintype.card U)
    {Q Q_hat : W → U} {E : Finset W}
    (hagree : ∀ w : W, w ∉ E → Q w = Q_hat w) :
    (((controlledTransMatrix 𝕜 Q).transpose - (controlledTransMatrix 𝕜 Q_hat).transpose).rank : ℝ) /
        (Fintype.card (W × U) : ℝ) ≤
      (E.card : ℝ) / (Fintype.card W : ℝ) := by
  rw [← Matrix.transpose_sub, Matrix.rank_transpose]
  exact normalized_rank_sub_controlledTransMatrix_le (𝕜 := 𝕜) hW hU hagree

/-- Multiplication of controlled-translation permutation matrices adds the translation maps:
`M_Q * M_R = M_{Q + R}`, and `M_Q * M_{-Q} = 1` (`adele.pdf` p. 35 relative-permutation form). -/
lemma controlledTransMatrix_mul [Fintype W] [Fintype U] (Q R : W → U) :
    controlledTransMatrix 𝕜 Q * controlledTransMatrix 𝕜 R =
      controlledTransMatrix 𝕜 (fun w => Q w + R w) := by
  ext i j
  simp only [Matrix.mul_apply, controlledTransMatrix, Matrix.of_apply, controlledTransEquiv,
    Equiv.coe_fn_mk]
  rw [Finset.sum_eq_single (i.1, i.2 + Q i.1)]
  · simp only [↓reduceIte, one_mul, add_assoc]
    rfl
  · intro b _ hb
    simp [hb]
  · intro h; exact absurd (Finset.mem_univ _) h

lemma controlledTransMatrix_zero [Fintype W] [Fintype U] :
    controlledTransMatrix 𝕜 (fun _ : W => (0 : U)) = 1 := by
  ext i j
  simp only [controlledTransMatrix, Matrix.of_apply, controlledTransEquiv, Equiv.coe_fn_mk,
    add_zero, Matrix.one_apply, Prod.mk.eta, eq_comm]

/-- **Relative-Permutation `g - I` Rank Bound (`adele.pdf` p. 35, "Row actions"):**
For the relative permutation `g := M_Q * M_{-Q_hat} = M_{Q - Q_hat}`,
`rank (g - 1) ≤ E.card * Fintype.card U` and `(rank (g - 1) : ℝ) / |W × U| ≤ |E| / |W|`. -/
theorem normalized_rank_rel_controlledTransMatrix_sub_one_le
    [Fintype W] [Fintype U]
    (hW : 0 < Fintype.card W) (hU : 0 < Fintype.card U)
    {Q Q_hat : W → U} {E : Finset W}
    (hagree : ∀ w : W, w ∉ E → Q w = Q_hat w) :
    ((controlledTransMatrix 𝕜 Q * controlledTransMatrix 𝕜 (fun w => -Q_hat w) - 1).rank : ℝ) /
        (Fintype.card (W × U) : ℝ) ≤
      (E.card : ℝ) / (Fintype.card W : ℝ) := by
  rw [controlledTransMatrix_mul, ← controlledTransMatrix_zero (𝕜 := 𝕜) (W := W) (U := U)]
  refine normalized_rank_sub_controlledTransMatrix_le (𝕜 := 𝕜) hW hU (E := E) ?_
  intro w hw
  rw [hagree w hw, add_neg_cancel]

/-- **Whole-Word Sequence Convergence (`v1` lines 838--844):**
If the exceptional whole-word fraction `|E_k| / |W_k|` tends to `0`, then the normalized rank error
`rank(M_{Q_k} - M_{Q_hat_k}) / |W_k × U_k|` tends to `0` (before sending bottom or replicas to ∞). -/
theorem normalized_rank_tendsto_zero_of_exceptional_fraction
    (WSeq USeq : ℕ → Type)
    [∀ k, DecidableEq (WSeq k)] [∀ k, DecidableEq (USeq k)]
    [∀ k, AddCommGroup (USeq k)] [∀ k, Fintype (WSeq k)] [∀ k, Fintype (USeq k)]
    (hW : ∀ k, 0 < Fintype.card (WSeq k)) (hU : ∀ k, 0 < Fintype.card (USeq k))
    (QSeq QHatSeq : ∀ k, WSeq k → USeq k)
    (ESeq : ∀ k, Finset (WSeq k))
    (hagree : ∀ k (w : WSeq k), w ∉ ESeq k → QSeq k w = QHatSeq k w)
    (hfrac : Filter.Tendsto
      (fun k => ((ESeq k).card : ℝ) / (Fintype.card (WSeq k) : ℝ))
      Filter.atTop (nhds 0)) :
    Filter.Tendsto
      (fun k =>
        ((controlledTransMatrix 𝕜 (QSeq k) - controlledTransMatrix 𝕜 (QHatSeq k)).rank : ℝ) /
          (Fintype.card (WSeq k × USeq k) : ℝ))
      Filter.atTop (nhds 0) := by
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hfrac ?_ ?_
  · intro k; positivity
  · intro k
    exact normalized_rank_sub_controlledTransMatrix_le (𝕜 := 𝕜) (hW k) (hU k) (hagree k)

end WholeWordPermutationRank

/-! ### Single-Letter-Error Obstruction (`v1` lines 841--843) -/

/-- **Why Single-Letter Error Repeated Over `L`-Letter Words Fails (`v1` lines 841--843):**
For any finite letter alphabet `A` with nonempty error set `S ⊆ A` (`0 < |S| < |A|`), the fraction
of `L`-letter words `Fin L → A` containing at least one letter from `S` equals `1 - (1 - |S|/|A|)^L`,
which tends to `1` (NOT `0`) as `L → ∞`! -/
theorem single_letter_error_word_fraction_eq_and_tendsto_one
    {A : Type*} [Fintype A] [DecidableEq A]
    (S : Finset A) (hS_pos : 0 < S.card) (hS_lt : S.card < Fintype.card A) :
    let badWords : ∀ L : ℕ, Finset (Fin L → A) := fun L =>
      Finset.univ.filter (fun w : Fin L → A => ∃ i : Fin L, w i ∈ S)
    let p : ℝ := (S.card : ℝ) / (Fintype.card A : ℝ)
    (∀ L : ℕ,
      ((badWords L).card : ℝ) / (Fintype.card (Fin L → A) : ℝ) = 1 - (1 - p) ^ L) ∧
    Filter.Tendsto
      (fun L : ℕ => ((badWords L).card : ℝ) / (Fintype.card (Fin L → A) : ℝ))
      Filter.atTop (nhds 1) := by
  intro badWords p
  have hA_pos : 0 < Fintype.card A := lt_trans hS_pos hS_lt
  have hA_pos_R : (0 : ℝ) < (Fintype.card A : ℝ) := Nat.cast_pos.mpr hA_pos
  have hS_le : S.card ≤ Fintype.card A := hS_lt.le
  have hgood_card : ∀ L : ℕ,
      (Finset.univ.filter (fun w : Fin L → A => ∀ i : Fin L, w i ∉ S)).card =
        (Fintype.card A - S.card) ^ L := by
    intro L
    -- Bijection with `Fin L → {a : A // a ∉ S}`.
    have heq :
        (Finset.univ.filter (fun w : Fin L → A => ∀ i : Fin L, w i ∉ S)) =
          Finset.univ.image (fun f : Fin L → {a : A // a ∉ S} => fun i => (f i).1) := by
      ext w
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
      constructor
      · intro hw; exact ⟨fun i => ⟨w i, hw i⟩, rfl⟩
      · rintro ⟨f, rfl⟩ i; exact (f i).2
    rw [heq, Finset.card_image_of_injective _ (fun f g hfg => by
          funext i; exact Subtype.ext (congrFun hfg i)),
        Finset.card_univ, Fintype.card_fun, Fintype.card_fin]
    have hsub_card : Fintype.card {a : A // a ∉ S} = Fintype.card A - S.card := by
      rw [Fintype.card_subtype_compl, Fintype.card_coe]
    rw [hsub_card]
  have hfrac_eq : ∀ L : ℕ,
      ((badWords L).card : ℝ) / (Fintype.card (Fin L → A) : ℝ) = 1 - (1 - p) ^ L := by
    intro L
    have hdisj : Disjoint (badWords L)
        (Finset.univ.filter (fun w : Fin L → A => ∀ i : Fin L, w i ∉ S)) := by
      rw [Finset.disjoint_filter]
      intro w _ ⟨i, hi⟩ hall
      exact hall i hi
    have hunion : badWords L ∪
        (Finset.univ.filter (fun w : Fin L → A => ∀ i : Fin L, w i ∉ S)) = Finset.univ := by
      ext w
      simp only [badWords, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
      by_cases h : ∃ i : Fin L, w i ∈ S
      · left; exact h
      · right; push Not at h; exact h
    have hsum : (badWords L).card +
        (Finset.univ.filter (fun w : Fin L → A => ∀ i : Fin L, w i ∉ S)).card =
        Fintype.card (Fin L → A) := by
      rw [← Finset.card_union_of_disjoint hdisj, hunion, Finset.card_univ]
    have htot_pos : (0 : ℝ) < (Fintype.card (Fin L → A) : ℝ) := by
      rw [Fintype.card_fun, Fintype.card_fin, Nat.cast_pow]
      exact pow_pos hA_pos_R L
    have hbad_R : ((badWords L).card : ℝ) =
        (Fintype.card (Fin L → A) : ℝ) - ((Fintype.card A - S.card : ℕ) : ℝ) ^ L := by
      have h1 : ((badWords L).card : ℝ) +
          ((Finset.univ.filter (fun w : Fin L → A => ∀ i : Fin L, w i ∉ S)).card : ℝ) =
          (Fintype.card (Fin L → A) : ℝ) := by exact_mod_cast hsum
      rw [hgood_card L, Nat.cast_pow] at h1
      linarith
    rw [hbad_R, sub_div, div_self htot_pos.ne', Fintype.card_fun, Fintype.card_fin,
        Nat.cast_pow, ← div_pow, Nat.cast_sub hS_le, sub_div, div_self hA_pos_R.ne']
  refine ⟨hfrac_eq, ?_⟩
  simp_rw [hfrac_eq]
  have hp_pos : 0 < p := div_pos (Nat.cast_pos.mpr hS_pos) hA_pos_R
  have hp_lt1 : p < 1 := (div_lt_one hA_pos_R).mpr (Nat.cast_lt.mpr hS_lt)
  have hpow0 : Filter.Tendsto (fun L : ℕ => (1 - p) ^ L) Filter.atTop (nhds 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one (by linarith) (by linarith)
  simpa using tendsto_const_nhds.sub hpow0

/-! ### Bridge to `BusemannCloudInput` & `lem_4_1_mixed_refine` (`v1` lines 827--865) -/

/-- Whole-word cloud input for Lemma 4.1 (`v1` lines 827--865):
replaces the directly supplied `hh_UQ_sum` in `BusemannCloudInput` with a finite whole-word
predictor sequence whose exceptional word fraction vanishes (`|E_k| / |W_k| → 0`), deriving
vanishing normalized permutation rank error in Lean before invoking `A` §B3 (`hA_secB3_fixes`)! -/
structure WholeWordBusemannCloudInput where
  L_P : ℝ
  L_Q : ℝ
  hL_P : 0 ≤ L_P
  hL_Q : 0 ≤ L_Q
  t : ℝ
  ht : 0 ≤ t
  dist : ℝ
  hdist_nonneg : 0 ≤ dist
  h_U : ℝ
  h_UQ_sum : ℝ
  h_joint : ℝ
  h_P_Q : ℝ
  hh_U : h_U = -t * L_Q
  -- Finite whole-word sequence with cyclic register `USeq k` and predictor `QHatSeq k` agreeing
  -- with `QSeq k` off exceptional words `ESeq k` with `|ESeq k| / |WSeq k| → 0`.
  WSeq : ℕ → Type
  USeq : ℕ → Type
  instDecW : ∀ k, DecidableEq (WSeq k)
  instDecU : ∀ k, DecidableEq (USeq k)
  instAddU : ∀ k, AddCommGroup (USeq k)
  instFinW : ∀ k, Fintype (WSeq k)
  instFinU : ∀ k, Fintype (USeq k)
  hW_pos : ∀ k, 0 < Fintype.card (WSeq k)
  hU_pos : ∀ k, 0 < Fintype.card (USeq k)
  QSeq : ∀ k, WSeq k → USeq k
  QHatSeq : ∀ k, WSeq k → USeq k
  ESeq : ∀ k, Finset (WSeq k)
  hagree : ∀ k (w : WSeq k), w ∉ ESeq k → QSeq k w = QHatSeq k w
  hfrac_zero : Filter.Tendsto
    (fun k => ((ESeq k).card : ℝ) / (Fintype.card (WSeq k) : ℝ))
    Filter.atTop (nhds 0)
  /-- Paper `A` §B3 + template control (`v1` lines 836--848): once the normalized permutation rank
  difference `rank(M_{Q_k} - M_{Q_hat_k}) / |W_k × U_k|` tends to `0`, the controlled translation
  `U ↦ U + Q` fixes `x = r_P(t) ⊗ r_U(t)` in the cloud limit, giving `h_x(U + Q) = -t L_Q`. -/
  hA_secB3_fixes :
    Filter.Tendsto
      (fun k =>
        let _ := instDecW k; let _ := instDecU k; let _ := instAddU k
        let _ := instFinW k; let _ := instFinU k
        ((controlledTransMatrix ℚ (QSeq k) - controlledTransMatrix ℚ (QHatSeq k)).rank : ℝ) /
          (Fintype.card (WSeq k × USeq k) : ℝ))
      Filter.atTop (nhds 0) →
    h_UQ_sum = -t * L_Q
  h_subadd : h_joint ≤ h_U + h_UQ_sum
  h_prod : h_joint = -t * L_Q + h_P_Q
  h_prop_D6 : dist ^ 2 ≤ t ^ 2 * L_P + t ^ 2 * L_Q + 2 * t * h_P_Q

/-- Construct `BusemannCloudInput` from `WholeWordBusemannCloudInput` by proving vanishing
normalized permutation rank error via `normalized_rank_tendsto_zero_of_exceptional_fraction`. -/
def WholeWordBusemannCloudInput.toBusemannCloudInput
    (inp : WholeWordBusemannCloudInput) : BusemannCloudInput where
  L_P := inp.L_P
  L_Q := inp.L_Q
  hL_P := inp.hL_P
  hL_Q := inp.hL_Q
  t := inp.t
  ht := inp.ht
  dist := inp.dist
  hdist_nonneg := inp.hdist_nonneg
  h_U := inp.h_U
  h_UQ_sum := inp.h_UQ_sum
  h_joint := inp.h_joint
  h_P_Q := inp.h_P_Q
  hh_U := inp.hh_U
  hh_UQ_sum := inp.hA_secB3_fixes (by
    let _ := inp.instDecW; let _ := inp.instDecU; let _ := inp.instAddU
    let _ := inp.instFinW; let _ := inp.instFinU
    exact normalized_rank_tendsto_zero_of_exceptional_fraction (𝕜 := ℚ)
      inp.WSeq inp.USeq inp.hW_pos inp.hU_pos inp.QSeq inp.QHatSeq inp.ESeq
      inp.hagree inp.hfrac_zero)
  h_subadd := inp.h_subadd
  h_prod := inp.h_prod
  h_prop_D6 := inp.h_prop_D6

/-- **Lemma 4.1 (`lem:mixed-refine`) directly from whole-word permutation rank control (`v1` 827--865):** -/
theorem lem_4_1_of_whole_word_rank (inp : WholeWordBusemannCloudInput) :
    inp.dist ^ 2 ≤ inp.t ^ 2 * (inp.L_P - inp.L_Q) :=
  Proofs.lem_4_1_mixed_refine_proof.1 inp.toBusemannCloudInput

/-! ### Factorized Whole-Word Promotion (`WholeWordFactorizedBusemannInput`, `v1` lines 827--865) -/

/-- Construct `BusemannCloudInput` from `WholeWordFactorizedBusemannInput` by proving vanishing
normalized permutation rank error for the predictor `fun w => inp.predFromP k (inp.PSeq k w)`
factoring through `inp.PSeq k`. -/
def WholeWordFactorizedBusemannInput.toBusemannCloudInput
    (inp : WholeWordFactorizedBusemannInput) : BusemannCloudInput where
  L_P := inp.L_P
  L_Q := inp.L_Q
  hL_P := inp.hL_P
  hL_Q := inp.hL_Q
  t := inp.t
  ht := inp.ht
  dist := inp.dist
  hdist_nonneg := inp.hdist_nonneg
  h_U := inp.h_U
  h_UQ_sum := inp.h_UQ_sum
  h_joint := inp.h_joint
  h_P_Q := inp.h_P_Q
  hh_U := inp.hh_U
  hh_UQ_sum := by
    let _ := inp.instDecW; let _ := inp.instDecU; let _ := inp.instAddU
    let _ := inp.instFinW; let _ := inp.instFinU
    have hrank :
        Filter.Tendsto
          (fun k =>
            ((controlledTransMatrix ℚ (inp.QSeq k) -
              controlledTransMatrix ℚ (fun w => inp.predFromP k (inp.PSeq k w))).rank : ℝ) /
              (Fintype.card (inp.WSeq k × inp.USeq k) : ℝ))
          Filter.atTop (nhds 0) :=
      normalized_rank_tendsto_zero_of_exceptional_fraction (𝕜 := ℚ)
        inp.WSeq inp.USeq inp.hW_pos inp.hU_pos
        inp.QSeq (fun k w => inp.predFromP k (inp.PSeq k w)) inp.ESeq
        inp.hagree inp.hfrac_zero
    calc inp.h_UQ_sum
        = inp.evalControl inp.QSeq := inp.hh_UQ_eq
      _ = inp.evalControl (fun k w => inp.predFromP k (inp.PSeq k w)) :=
          inp.hA_secB3_rank_inv inp.QSeq (fun k w => inp.predFromP k (inp.PSeq k w)) hrank
      _ = -inp.t * inp.L_Q := inp.hTemplate_control inp.predFromP
  h_subadd := inp.h_subadd
  h_prod := inp.h_prod
  h_prop_D6 := inp.h_prop_D6

/-- **Promoted Lemma 4.1 (`lem_4_1_whole_word_factorized_proof`, `v1` lines 827--865):**
1. For every `inp : WholeWordFactorizedBusemannInput`, proves `inp.dist ^ 2 ≤ inp.t ^ 2 * (inp.L_P - inp.L_Q)`,
   the pointwise ordinary normalized difference rank bound `≤ |ESeq k| / |WSeq k|` and convergence to `0`,
   AND the pointwise relative-permutation `M_{Q_k} * M_{-(predFromP_k ∘ P_k)} - 1` normalized rank bound
   `≤ |ESeq k| / |WSeq k|` and convergence to `0` (with exact cancellation of `|USeq k|`);
2. Preserves the two-input conditional-entropy / reading triangle bound on
   `WholeWordFactorizedBusemannInput`;
3. Proves the unconditional single-letter-error obstruction `1 - (1 - |S|/|A|)^L → 1` (`v1` 841--843). -/
theorem lem_4_1_whole_word_factorized_proof :
    (∀ inp : WholeWordFactorizedBusemannInput,
      inp.dist ^ 2 ≤ inp.t ^ 2 * (inp.L_P - inp.L_Q) ∧
      (∀ k : ℕ,
        let _ := inp.instDecW k; let _ := inp.instDecU k; let _ := inp.instAddU k
        let _ := inp.instFinW k; let _ := inp.instFinU k
        ((controlledTransMatrix ℚ (inp.QSeq k) -
          controlledTransMatrix ℚ (fun w => inp.predFromP k (inp.PSeq k w))).rank : ℝ) /
          (Fintype.card (inp.WSeq k × inp.USeq k) : ℝ) ≤
          ((inp.ESeq k).card : ℝ) / (Fintype.card (inp.WSeq k) : ℝ)) ∧
      Filter.Tendsto
        (fun k =>
          let _ := inp.instDecW k; let _ := inp.instDecU k; let _ := inp.instAddU k
          let _ := inp.instFinW k; let _ := inp.instFinU k
          ((controlledTransMatrix ℚ (inp.QSeq k) -
            controlledTransMatrix ℚ (fun w => inp.predFromP k (inp.PSeq k w))).rank : ℝ) /
            (Fintype.card (inp.WSeq k × inp.USeq k) : ℝ))
        Filter.atTop (nhds 0) ∧
      (∀ k : ℕ,
        let _ := inp.instDecW k; let _ := inp.instDecU k; let _ := inp.instAddU k
        let _ := inp.instFinW k; let _ := inp.instFinU k
        ((controlledTransMatrix ℚ (inp.QSeq k) *
          controlledTransMatrix ℚ (fun w => -inp.predFromP k (inp.PSeq k w)) - 1).rank : ℝ) /
          (Fintype.card (inp.WSeq k × inp.USeq k) : ℝ) ≤
          ((inp.ESeq k).card : ℝ) / (Fintype.card (inp.WSeq k) : ℝ)) ∧
      Filter.Tendsto
        (fun k =>
          let _ := inp.instDecW k; let _ := inp.instDecU k; let _ := inp.instAddU k
          let _ := inp.instFinW k; let _ := inp.instFinU k
          ((controlledTransMatrix ℚ (inp.QSeq k) *
            controlledTransMatrix ℚ (fun w => -inp.predFromP k (inp.PSeq k w)) - 1).rank : ℝ) /
            (Fintype.card (inp.WSeq k × inp.USeq k) : ℝ))
        Filter.atTop (nhds 0)) ∧
    (∀ (inp₁ inp₂ : WholeWordFactorizedBusemannInput) (d_ST : ℝ),
      inp₁.t = inp₂.t → inp₁.L_P = inp₂.L_P →
      0 ≤ inp₁.L_P - inp₁.L_Q → 0 ≤ inp₂.L_P - inp₂.L_Q →
      d_ST ≤ inp₁.dist + inp₂.dist →
      d_ST ≤ inp₁.t * (Real.sqrt (inp₁.L_P - inp₁.L_Q) + Real.sqrt (inp₂.L_P - inp₂.L_Q))) ∧
    (∀ (A : Type) [Fintype A] [DecidableEq A] (S : Finset A),
      0 < S.card → S.card < Fintype.card A →
      let badWords : ∀ L : ℕ, Finset (Fin L → A) := fun L =>
        Finset.univ.filter (fun w : Fin L → A => ∃ i : Fin L, w i ∈ S)
      let p : ℝ := (S.card : ℝ) / (Fintype.card A : ℝ)
      (∀ L : ℕ,
        ((badWords L).card : ℝ) / (Fintype.card (Fin L → A) : ℝ) = 1 - (1 - p) ^ L) ∧
      Filter.Tendsto
        (fun L : ℕ => ((badWords L).card : ℝ) / (Fintype.card (Fin L → A) : ℝ))
        Filter.atTop (nhds 1)) := by
  refine ⟨fun inp => ?_, fun inp₁ inp₂ d_ST ht hLP h1 h2 htri => ?_,
    fun A _ _ S hS_pos hS_lt => single_letter_error_word_fraction_eq_and_tendsto_one S hS_pos hS_lt⟩
  · let _ := inp.instDecW; let _ := inp.instDecU; let _ := inp.instAddU
    let _ := inp.instFinW; let _ := inp.instFinU
    refine ⟨Proofs.lem_4_1_mixed_refine_proof.1 inp.toBusemannCloudInput,
      fun k => normalized_rank_sub_controlledTransMatrix_le (𝕜 := ℚ)
        (inp.hW_pos k) (inp.hU_pos k) (inp.hagree k),
      normalized_rank_tendsto_zero_of_exceptional_fraction (𝕜 := ℚ)
        inp.WSeq inp.USeq inp.hW_pos inp.hU_pos
        inp.QSeq (fun k w => inp.predFromP k (inp.PSeq k w)) inp.ESeq
        inp.hagree inp.hfrac_zero,
      fun k => normalized_rank_rel_controlledTransMatrix_sub_one_le (𝕜 := ℚ)
        (inp.hW_pos k) (inp.hU_pos k) (inp.hagree k),
      ?_⟩
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds inp.hfrac_zero ?_ ?_
    · intro k; positivity
    · intro k
      exact normalized_rank_rel_controlledTransMatrix_sub_one_le (𝕜 := ℚ)
        (inp.hW_pos k) (inp.hU_pos k) (inp.hagree k)
  · exact Proofs.lem_4_1_mixed_refine_proof.2 inp₁.toBusemannCloudInput inp₂.toBusemannCloudInput
      d_ST ht hLP h1 h2 htri

/-- **Nondivisible Balanced Positive-Error Witness for `WholeWordFactorizedBusemannInput`:**
Uses `WSeq k = Fin (2 * (2 * k + 1))` (cardinality `4k + 2`), `PValSeq k = Fin (2 * k + 1)`
(odd cardinality `2k + 1`, so `|USeq k| = 2 ∤ |PValSeq k| = 2k + 1` at EVERY `k`!),
`USeq k = ZMod 2`, `PSeq k w = ⟨w.1 / 2, _⟩` (each fiber `{2y, 2y + 1}` has exact size `2`),
`QSeq k w = if w.1 < 2 * k + 1 then 0 else 1` (each fiber has exact size `2k + 1`),
`predFromP k y = if y.1 < k then 0 else 1`, and `ESeq k = {⟨2 * k, _⟩}` (one split-pair word):
- Both `PSeq k` and `QSeq k` are genuinely balanced (`cP = 2`, `cQ = 2k + 1`);
- `|USeq k| ∤ |PValSeq k|` at every `k` (directly witnessing Lemma 4.1's nondivisible regime);
- `QSeq k` disagrees with `predFromP k ∘ PSeq k` on `w = 2k` at every `k`;
- `|ESeq k| / |WSeq k| = 1 / (4 * k + 2) → 0`.
Consistency-scope note: `L_P = L_Q = 1` and constant `evalControl := fun _ => -1` are abstract
consistency scalars (not normalized limiting entropies of alphabets of sizes `2k + 1` and `2`). -/
theorem wholeWordFactorizedBusemann_balanced_witness :
    ∃ inp : WholeWordFactorizedBusemannInput,
      (∀ k : ℕ,
        let _ := inp.instFinPVal k; let _ := inp.instFinU k
        ¬ (Fintype.card (inp.USeq k) ∣ Fintype.card (inp.PValSeq k))) ∧
      (∀ k : ℕ, ∃ w : inp.WSeq k, inp.QSeq k w ≠ inp.predFromP k (inp.PSeq k w)) := by
  let splitWord : ∀ k : ℕ, Fin (2 * (2 * k + 1)) := fun k => ⟨2 * k, by omega⟩
  let inp : WholeWordFactorizedBusemannInput :=
    { L_P := 1
      L_Q := 1
      hL_P := zero_le_one
      hL_Q := zero_le_one
      t := 1
      ht := zero_le_one
      dist := 0
      hdist_nonneg := le_rfl
      h_U := -1
      h_UQ_sum := -1
      h_joint := -2
      h_P_Q := -1
      hh_U := by norm_num
      WSeq := fun k => Fin (2 * (2 * k + 1))
      PValSeq := fun k => Fin (2 * k + 1)
      USeq := fun _ => ZMod 2
      instDecW := fun _ => inferInstance
      instDecPVal := fun _ => inferInstance
      instDecU := fun _ => inferInstance
      instAddU := fun _ => inferInstance
      instFinW := fun _ => inferInstance
      instFinPVal := fun _ => inferInstance
      instFinU := fun _ => inferInstance
      hW_pos := fun k => by simp
      hU_pos := fun _ => by simp
      PSeq := fun k w => ⟨w.1 / 2, by have := w.2; omega⟩
      QSeq := fun k w => if w.1 < 2 * k + 1 then (0 : ZMod 2) else 1
      hP_balanced := fun k => ⟨2, fun y => by
        dsimp only
        let φ : Fin 2 → Fin (2 * (2 * k + 1)) := fun b =>
          ⟨2 * y.1 + b.1, by have := y.2; have := b.2; omega⟩
        have hφ_inj : Function.Injective φ := fun b₁ b₂ h => by
          have hv : 2 * y.1 + b₁.1 = 2 * y.1 + b₂.1 := congrArg Fin.val h
          exact Fin.ext (by omega)
        have hEq : Finset.univ.filter
            (fun w : Fin (2 * (2 * k + 1)) => (⟨w.1 / 2, by have := w.2; omega⟩ : Fin (2 * k + 1)) = y) =
            Finset.univ.image φ := by
          ext w
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image, Fin.ext_iff, φ]
          constructor
          · intro hw
            refine ⟨⟨w.1 % 2, Nat.mod_lt _ (by omega)⟩, ?_⟩
            dsimp only
            omega
          · rintro ⟨b, hb⟩
            have hb2 := b.2
            omega
        rw [hEq, Finset.card_image_of_injective _ hφ_inj, Finset.card_univ, Fintype.card_fin]⟩
      hQ_balanced := fun k => ⟨2 * k + 1, fun u => by
        dsimp only
        have hu : u = 0 ∨ u = 1 := by decide +revert
        rcases hu with rfl | rfl
        · let ψ₀ : Fin (2 * k + 1) → Fin (2 * (2 * k + 1)) := fun a =>
            ⟨a.1, by have := a.2; omega⟩
          have hψ₀_inj : Function.Injective ψ₀ := fun a₁ a₂ h =>
            Fin.ext (congrArg (Fin.val (n := 2 * (2 * k + 1))) h)
          have hEq : Finset.univ.filter
              (fun w : Fin (2 * (2 * k + 1)) => (if w.1 < 2 * k + 1 then (0 : ZMod 2) else 1) = 0) =
              Finset.univ.image ψ₀ := by
            ext w
            simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image, ψ₀]
            constructor
            · intro hw
              have hlt : w.1 < 2 * k + 1 := by
                by_contra hge
                simp only [hge, ↓reduceIte] at hw
                exact one_ne_zero hw
              exact ⟨⟨w.1, hlt⟩, Fin.ext rfl⟩
            · rintro ⟨a, rfl⟩
              simp [a.2]
          rw [hEq, Finset.card_image_of_injective _ hψ₀_inj, Finset.card_univ, Fintype.card_fin]
        · let ψ₁ : Fin (2 * k + 1) → Fin (2 * (2 * k + 1)) := fun a =>
            ⟨(2 * k + 1) + a.1, by have := a.2; omega⟩
          have hψ₁_inj : Function.Injective ψ₁ := fun a₁ a₂ h => by
            have hv : (2 * k + 1) + a₁.1 = (2 * k + 1) + a₂.1 := congrArg Fin.val h
            exact Fin.ext (by omega)
          have hEq : Finset.univ.filter
              (fun w : Fin (2 * (2 * k + 1)) => (if w.1 < 2 * k + 1 then (0 : ZMod 2) else 1) = 1) =
              Finset.univ.image ψ₁ := by
            ext w
            simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image, ψ₁]
            constructor
            · intro hw
              have hge : ¬ w.1 < 2 * k + 1 := by
                intro hlt
                simp only [hlt, ↓reduceIte] at hw
                exact zero_ne_one hw
              have hw2 := w.2
              exact ⟨⟨w.1 - (2 * k + 1), by omega⟩, Fin.ext (by dsimp only; omega)⟩
            · rintro ⟨a, rfl⟩
              have hnot : ¬ (2 * k + 1) + a.1 < 2 * k + 1 := by omega
              simp [hnot]
          rw [hEq, Finset.card_image_of_injective _ hψ₁_inj, Finset.card_univ, Fintype.card_fin]⟩
      predFromP := fun k y => if y.1 < k then (0 : ZMod 2) else 1
      ESeq := fun k => {splitWord k}
      hagree := fun k w hw => by
        have hw_ne : w.1 ≠ 2 * k := fun h => hw (Finset.mem_singleton.mpr (Fin.ext h))
        dsimp only
        by_cases hlt : w.1 < 2 * k + 1
        · have hdiv : w.1 / 2 < k := by omega
          simp [hlt, hdiv]
        · have hdiv : ¬ w.1 / 2 < k := by omega
          simp [hlt, hdiv]
      hfrac_zero := by
        have hcard : ∀ k : ℕ,
            (({splitWord k} : Finset (Fin (2 * (2 * k + 1)))).card : ℝ) /
              (Fintype.card (Fin (2 * (2 * k + 1))) : ℝ) ≤ 1 / ((k : ℝ) + 1) := by
          intro k
          rw [Finset.card_singleton, Fintype.card_fin, Nat.cast_one]
          have hk1 : (0 : ℝ) < (k : ℝ) + 1 := by positivity
          have hle : (k : ℝ) + 1 ≤ ((2 * (2 * k + 1) : ℕ) : ℝ) := by push_cast; linarith
          exact one_div_le_one_div_of_le hk1 hle
        refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
          tendsto_one_div_add_atTop_nhds_zero_nat ?_ hcard
        intro k; positivity
      evalControl := fun _ => -1
      hh_UQ_eq := rfl
      hTemplate_control := fun _ => by norm_num
      hA_secB3_rank_inv := fun _ _ _ => rfl
      h_subadd := by norm_num
      h_prod := by norm_num
      h_prop_D6 := by norm_num }
  refine ⟨inp, fun k => ?_, fun k => ⟨⟨2 * k, by omega⟩, ?_⟩⟩
  · change ¬ (Fintype.card (ZMod 2) ∣ Fintype.card (Fin (2 * k + 1)))
    rw [ZMod.card, Fintype.card_fin]
    omega
  · change (if 2 * k < 2 * k + 1 then (0 : ZMod 2) else 1) ≠
      (if (2 * k) / 2 < k then (0 : ZMod 2) else 1)
    have h1 : 2 * k < 2 * k + 1 := by omega
    simp [h1]

/-! ### Concrete Positive-Size Verification Witness -/

/-- Concrete finite verification (`W = Fin 4`, `U = ZMod 3`, dim `12`, `E = {0}` of size `1`):
proves exact rank bound `≤ 3` and normalized rank ratio `≤ 1/4` (with `|U| = 3` cancelling!). -/
theorem whole_word_rank_concrete_witness :
    let Q : Fin 4 → ZMod 3 := fun w => if w = 0 then 1 else 0
    let Q_hat : Fin 4 → ZMod 3 := fun _ => 0
    (controlledTransMatrix ℚ Q - controlledTransMatrix ℚ Q_hat).rank ≤ 3 ∧
    ((controlledTransMatrix ℚ Q - controlledTransMatrix ℚ Q_hat).rank : ℝ) /
      (Fintype.card (Fin 4 × ZMod 3) : ℝ) ≤ 1 / 4 := by
  intro Q Q_hat
  have hagree : ∀ w : Fin 4, w ∉ ({0} : Finset (Fin 4)) → Q w = Q_hat w := by
    intro w hw
    simp only [Finset.mem_singleton] at hw
    dsimp [Q, Q_hat]
    simp only [hw, ↓reduceIte]
  have hr1 := rank_sub_controlledTransMatrix_le (𝕜 := ℚ) hagree
  have hr2 := normalized_rank_sub_controlledTransMatrix_le (𝕜 := ℚ)
    (W := Fin 4) (U := ZMod 3) (by decide) (by decide) hagree
  simp only [Finset.card_singleton, ZMod.card, one_mul, Nat.cast_one, Fintype.card_fin,
    Nat.cast_ofNat] at hr1 hr2
  exact ⟨hr1, hr2⟩

end IntegralMTBrauer
