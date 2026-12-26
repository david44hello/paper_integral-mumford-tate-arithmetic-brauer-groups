-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import IntegralMTBrauer.C97.C97_ColumnGraphArrow
public import IntegralMTBrauer.C97.C97_ProductGradeContraction
public import IntegralMTBrauer.C97.C97_PositiveWeightBoxModel
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Data.ZMod.Basic

import Mathlib.Tactic

namespace IntegralMTBrauer

@[expose] public section

/-! ### Fixed-Axis Product Descent, Product Size Conservation, Positive-Rank Instantiation,
and Rank-1 Twisted-Product Separation (`v1` lines 1421--1474; M §5.1, §9.2d)

1. **Part 1 (Pure Wire-Order Fixed-Axis Descent, Product Size Conservation & Column Arrow):**
   - `restrict_colInl_pushforward_neg_shear`:
       `W.restrict colInl (W.pushforward (colGraphShear (-v)) P) = W.restrict (colGraphIncl v) P`
     proved purely in `WireOrderSystem` via `W.arrow_quot_descend` (`≤`) and
     `W.arrow_pushforward_proj` (`≥`).
   - `col_product_state_identities` (and `_cast` wrapper): from `colFst : P → X`,
     `colSnd : P → Y`, and `W.size X + W.size Y ≤ W.size P`, deduces
     `W.restrict colInl P = X`, `W.pushforward colSnd P = Y`, `W.size P = W.size X + W.size Y`,
     and `W.Arrow colInl X P` (ruling out any marker-only collapse).
   - `col_arrow_of_fixed_axis_rep` (and `_cast` wrapper): derives
     `W.Arrow (singleCol v) X Y` for ANY integral column `v` from ONE shared product `P`,
     equivariant finite representations under general integral shears, vanishing displacement,
     Lipschitz grade stability, a lower tail on `P_m`, and ONE fixed-axis upper comparison
     against `W.restrict colInl Z` (eliminating per-column graph-restriction premises).
   - `product_shear_disp_of_marker_step`: sharp `2 * √(n + 1) * d_step + boxDisp` displacement
     bound for the `(1 + n)`-fold split product `x_m ⊗ x_m^{⊗ n}`.
2. **Part 2 (Positive-Rank `n ≥ 1` Concrete Product Model & Rank-1 Twisted-Product Separation):**
   - **Part 2A (`posWtP_prod n` on `fullSeq (2 + 2 * n) posWtN`, `w = h = 1`, `B = C = 3`, `R₀ = 1`):**
     instantiates `P = X × X^n` of size `7 + 7 * n` (`> 7` for every `n ≥ 1`), proves all
     biproduct arrows, shear invariance `pushforward (colGraphShear (-v)) P = P`,
     `restrict (colGraphIncl v) P = X`, and deduces `X → X^n` (and `X → posWtU_box n`) for every
     subpower column `v` directly through `col_arrow_of_fixed_axis_rep` using genuine finite-scale
     box representations (defined for ALL represented states `Z`, not just on one shear orbit).
   - **Part 2B (Rank-1 Twisted-Product Separation, `n = 1`, `u_m = 2^(posWtS m) + 1`):**
     proves `Nat.Coprime u_m (posWtN m)`, so `Y = u • X` has identical finite subgroup-intersection
     and quotient-image cardinalities AND identical limiting restriction sizes, quotient sizes,
     coldness, and hotness to `X` on EVERY subgroup `H` (including every `mixedLowBinSub` `D_L`).
     Moreover `P = X × Y` has exact size `14 = 7 + 7` with both projections `colFst : P → X` and
     `colSnd : P → Y`, YET its diagonal-graph restriction `restrict (colGraphIncl 1) P` has exact
     size `6 < 7` (dual quotient size `8 > 7`), and NO identity-column arrow `X → Y` holds. -/

/-! #### Part 1: Pure Wire-Order Fixed-Axis Descent, Product Size Conservation & Column Arrow -/

section FixedAxisProductPart1

/-- **Pure Wire-Order Fixed-Axis Descent (`(i_0)^* ((T_{-v})_! P) = (i_v)^* P`):**
Restricting the `-v`-sheared pushforward `(T_{-v})_! P` onto the FIXED first axis `colInl`
equals restricting `P` onto the `v`-graph subgroup `colGraphIncl v`, for EVERY integral column
sequence `v : ℕ → Fin n → ℤ`. -/
theorem restrict_colInl_pushforward_neg_shear
    {W : WireOrderSystem} {kSeq : ℕ → ℝ} {NSeq : ℕ → ℕ} {n : ℕ}
    (real : FiniteWireSeqRealization W kSeq NSeq)
    (v : ℕ → Fin n → ℤ)
    (P : W.State (real.realObj (MixedSubquotSeq.fullSeq (2 + 2 * n) NSeq))) :
    W.restrict (real.realHom (colInlSeqHom (n := n) (NSeq := NSeq)))
      (W.pushforward (real.realHom (colGraphShearSeqHom (NSeq := NSeq) (-v))) P) =
    W.restrict (real.realHom (colGraphInclSeqHom (NSeq := NSeq) v)) P := by
  let i0 := real.realHom (colInlSeqHom (n := n) (NSeq := NSeq))
  let iv := real.realHom (colGraphInclSeqHom (NSeq := NSeq) v)
  let Tv := real.realHom (colGraphShearSeqHom (NSeq := NSeq) v)
  let Tneg := real.realHom (colGraphShearSeqHom (NSeq := NSeq) (-v))
  let Z := W.pushforward Tneg P
  have hi0_inj : W.IsInj i0 :=
    real.realHom_inj _ ⟨0, fun m _ => (col_biproduct_identities m).2.2.2.2.1⟩
  have hiv_inj : W.IsInj iv :=
    real.realHom_inj _ ⟨0, fun m _ => (colGraphInclSeqHom_identities v m).2.2.2.2⟩
  have hTneg_surj : W.IsSurj Tneg :=
    real.realHom_surj _ ⟨0, fun m _ => (colGraphShearSeqHom_bijective (-v) m).2⟩
  have hTv_Tneg : W.compHom Tv Tneg = W.idHom _ := by
    rw [← real.realHom_comp, ← real.realHom_id]
    exact real.realHom_eventual_eq _ _ ⟨0, fun m _ => (colGraphShearSeqHom_comp_neg v m).2.1⟩
  have hTv_i0 : W.compHom Tv i0 = iv := by
    rw [← real.realHom_comp]
    exact real.realHom_eventual_eq _ _ ⟨0, fun _ _ => rfl⟩
  have hTneg_iv : W.compHom Tneg iv = i0 := by
    rw [← real.realHom_comp]
    exact real.realHom_eventual_eq _ _ ⟨0, fun m _ => (colGraphInclSeqHom_identities v m).2.2.1⟩
  have hle : W.le (W.restrict i0 Z) (W.restrict iv P) := by
    have hTv_arr : W.Arrow Tv Z P :=
      W.arrow_quot_descend Tneg hTneg_surj Tv P P
        (by rw [hTv_Tneg]; exact W.arrow_of_le (W.le_refl P))
    have hcomp : W.Arrow iv (W.restrict i0 Z) P := by
      rw [← hTv_i0]
      exact W.arrow_comp (W.arrow_restrict_incl i0 hi0_inj Z) hTv_arr
    have hid_arr : W.Arrow (W.idHom _) (W.restrict i0 Z) (W.restrict iv P) :=
      (W.arrow_restrict_iff iv hiv_inj (W.idHom _) (W.restrict i0 Z) P).mpr
        (by rwa [W.compHom_id])
    exact W.le_of_arrow_id hid_arr
  have hge : W.le (W.restrict iv P) (W.restrict i0 Z) := by
    have hcomp : W.Arrow i0 (W.restrict iv P) Z := by
      rw [← hTneg_iv]
      exact W.arrow_comp (W.arrow_restrict_incl iv hiv_inj P)
        (W.arrow_pushforward_proj Tneg hTneg_surj P)
    have hid_arr : W.Arrow (W.idHom _) (W.restrict iv P) (W.restrict i0 Z) :=
      (W.arrow_restrict_iff i0 hi0_inj (W.idHom _) (W.restrict iv P) Z).mpr
        (by rwa [W.compHom_id])
    exact W.le_of_arrow_id hid_arr
  exact W.le_antisymm hle hge

/-- **Product State Identities (`size X + size Y ≤ size P` Eliminates Marker-Only Collapse):**
Given coordinate projection arrows `colFst : P → X` and `colSnd : P → Y` together with the size
lower bound `W.size X + W.size Y ≤ W.size P`, proves exact first-axis restriction (`restrict colInl P = X`),
exact second-projection pushforward (`pushforward colSnd P = Y`), exact size additivity
(`W.size P = W.size X + W.size Y`), and the first-axis inclusion arrow `W.Arrow colInl X P`. -/
theorem col_product_state_identities
    {W : WireOrderSystem} {kSeq : ℕ → ℝ} {NSeq : ℕ → ℕ} {n : ℕ}
    (real : FiniteWireSeqRealization W kSeq NSeq)
    (X : W.State (real.realObj (MixedSubquotSeq.fullSeq 2 NSeq)))
    (Y : W.State (real.realObj (MixedSubquotSeq.fullSeq (2 * n) NSeq)))
    (P : W.State (real.realObj (MixedSubquotSeq.fullSeq (2 + 2 * n) NSeq)))
    (hfst : W.Arrow (real.realHom (colFstSeqHom (n := n) (NSeq := NSeq))) P X)
    (hsnd : W.Arrow (real.realHom (colSndSeqHom (n := n) (NSeq := NSeq))) P Y)
    (hsize_ge : W.size X + W.size Y ≤ W.size P) :
    W.restrict (real.realHom (colInlSeqHom (n := n) (NSeq := NSeq))) P = X ∧
    W.pushforward (real.realHom (colSndSeqHom (n := n) (NSeq := NSeq))) P = Y ∧
    W.size P = W.size X + W.size Y ∧
    W.Arrow (real.realHom (colInlSeqHom (n := n) (NSeq := NSeq))) X P := by
  let i0 := real.realHom (colInlSeqHom (n := n) (NSeq := NSeq))
  let fst := real.realHom (colFstSeqHom (n := n) (NSeq := NSeq))
  let snd := real.realHom (colSndSeqHom (n := n) (NSeq := NSeq))
  have hi0_inj : W.IsInj i0 :=
    real.realHom_inj _ ⟨0, fun m _ => (col_biproduct_identities m).2.2.2.2.1⟩
  have hsnd_surj : W.IsSurj snd :=
    real.realHom_surj _ ⟨0, fun m _ => (col_biproduct_identities m).2.2.2.2.2.2.2⟩
  have hres_le : W.le (W.restrict i0 P) X := by
    have hcomp := W.arrow_comp (W.arrow_restrict_incl i0 hi0_inj P) hfst
    have hid : W.compHom fst i0 = W.idHom _ := by
      rw [← real.realHom_comp, ← real.realHom_id]
      exact real.realHom_eventual_eq _ _ ⟨0, fun m _ => (col_biproduct_identities m).1⟩
    rw [hid] at hcomp
    exact W.le_of_arrow_id hcomp
  have hpush_le : W.le (W.pushforward snd P) Y :=
    (W.arrow_iff_pushforward_le snd hsnd_surj P Y).mp hsnd
  have hi0_eq : real.realHom (colGraphInclSeqHom (NSeq := NSeq) (0 : ℕ → Fin n → ℤ)) = i0 :=
    real.realHom_eventual_eq _ _ ⟨0, fun m _ => (colGraphInclSeqHom_identities 0 m).2.2.2.1⟩
  have hsnd_eq : real.realHom (colGraphQuotSeqHom (NSeq := NSeq) (-(0 : ℕ → Fin n → ℤ))) = snd := by
    rw [neg_zero]
    exact real.realHom_eventual_eq _ _ ⟨0, fun m _ => (colGraphQuotSeqHom_identities 0 m).2.2.1⟩
  have hker_eq : W.size (W.restrict i0 P) = W.size (W.kerState snd P) := by
    have h := real_restrict_colGraphIncl_size_eq_kerState_colGraphQuot_neg real (0 : ℕ → Fin n → ℤ) P
    rw [hi0_eq, hsnd_eq] at h
    exact h
  have hcons := W.size_conservation snd hsnd_surj P
  have hsz_res_le : W.size (W.restrict i0 P) ≤ W.size X := W.size_mono hres_le
  have hsz_push_le : W.size (W.pushforward snd P) ≤ W.size Y := W.size_mono hpush_le
  have hsz_res_eq : W.size (W.restrict i0 P) = W.size X := by linarith
  have hsz_push_eq : W.size (W.pushforward snd P) = W.size Y := by linarith
  have hsz_P_eq : W.size P = W.size X + W.size Y := by linarith
  have hres_eq : W.restrict i0 P = X := W.eq_of_le_of_size_eq hres_le hsz_res_eq
  have hpush_eq : W.pushforward snd P = Y := W.eq_of_le_of_size_eq hpush_le hsz_push_eq
  have hinl_arr : W.Arrow i0 X P := by
    rw [← hres_eq]
    exact W.arrow_restrict_incl i0 hi0_inj P
  exact ⟨hres_eq, hpush_eq, hsz_P_eq, hinl_arr⟩

/-- Cast-transported wrapper of `col_product_state_identities`. -/
theorem col_product_state_identities_cast
    {W : WireOrderSystem} {kSeq : ℕ → ℝ} {NSeq : ℕ → ℕ} {n : ℕ}
    (real : FiniteWireSeqRealization W kSeq NSeq)
    {ColSrc A : W.Obj}
    (hColSrc : ColSrc = real.realObj (MixedSubquotSeq.fullSeq 2 NSeq))
    (hA : A = real.realObj (MixedSubquotSeq.fullSeq (2 * n) NSeq))
    (X : W.State ColSrc) (Y : W.State A)
    (P : W.State (real.realObj (MixedSubquotSeq.fullSeq (2 + 2 * n) NSeq)))
    (hfst : W.Arrow (W.castHom rfl hColSrc.symm (real.realHom (colFstSeqHom (n := n) (NSeq := NSeq)))) P X)
    (hsnd : W.Arrow (W.castHom rfl hA.symm (real.realHom (colSndSeqHom (n := n) (NSeq := NSeq)))) P Y)
    (hsize_ge : W.size X + W.size Y ≤ W.size P) :
    W.restrict (W.castHom hColSrc.symm rfl (real.realHom (colInlSeqHom (n := n) (NSeq := NSeq)))) P = X ∧
    W.pushforward (W.castHom rfl hA.symm (real.realHom (colSndSeqHom (n := n) (NSeq := NSeq)))) P = Y ∧
    W.size P = W.size X + W.size Y ∧
    W.Arrow (W.castHom hColSrc.symm rfl (real.realHom (colInlSeqHom (n := n) (NSeq := NSeq)))) X P := by
  subst hColSrc; subst hA
  exact col_product_state_identities real X Y P hfst hsnd hsize_ge

/-- **Universal Fixed-Axis Column Arrow Deduction:**
For ANY integral column `v : ℕ → Fin n → ℤ`, derives `W.Arrow (singleColSeqHom v) X Y` from
ONE common product state `P` with `colFst : P → X`, `colSnd : P → Y`, `size X + size Y ≤ size P`,
equivariant finite representations under general integral shears, vanishing shear displacement,
Lipschitz grade stability, a lower tail on `P_m`, and ONE fixed-axis upper bound against
`W.restrict colInl Z` (eliminating per-column graph-restriction hypotheses). -/
theorem col_arrow_of_fixed_axis_rep
    {W : WireOrderSystem} {kSeq : ℕ → ℝ} {NSeq : ℕ → ℕ} {n : ℕ}
    (real : FiniteWireSeqRealization W kSeq NSeq)
    (v : ℕ → Fin n → ℤ)
    (X : W.State (real.realObj (MixedSubquotSeq.fullSeq 2 NSeq)))
    (Y : W.State (real.realObj (MixedSubquotSeq.fullSeq (2 * n) NSeq)))
    (P : W.State (real.realObj (MixedSubquotSeq.fullSeq (2 + 2 * n) NSeq)))
    (hfst : W.Arrow (real.realHom (colFstSeqHom (n := n) (NSeq := NSeq))) P X)
    (hsnd : W.Arrow (real.realHom (colSndSeqHom (n := n) (NSeq := NSeq))) P Y)
    (hsize_ge : W.size X + W.size Y ≤ W.size P)
    {RepState : ℕ → Type*}
    (repShear : ∀ m, (Fin n → ℤ) → RepState m → RepState m)
    (Rep : (∀ m, RepState m) →
      W.State (real.realObj (MixedSubquotSeq.fullSeq (2 + 2 * n) NSeq)) → Prop)
    (P_m : ∀ m, RepState m)
    (hrep_P : Rep P_m P)
    (hrep_shear : ∀ (a : ℕ → Fin n → ℤ) (u : ∀ m, RepState m) (Z),
      Rep u Z →
      Rep (fun m => repShear m (a m) (u m))
        (W.pushforward (real.realHom (colGraphShearSeqHom (NSeq := NSeq) a)) Z))
    (g : ∀ m, RepState m → ℝ)
    {disp : ℕ → ℝ} {C_lip : ℝ} (hC_lip : 0 ≤ C_lip)
    (hdisp_zero : ∀ ε : ℝ, 0 < ε → ∃ m₀ : ℕ, ∀ m : ℕ, m₀ ≤ m → disp m ≤ ε)
    (hlip : ∃ m₁ : ℕ, ∀ m : ℕ, m₁ ≤ m →
      |g m (repShear m (-(v m)) (P_m m)) - g m (P_m m)| ≤ C_lip * disp m)
    (hlower_tail : ∀ ε : ℝ, 0 < ε → ∃ m₀ : ℕ, ∀ m : ℕ, m₀ ≤ m →
      W.size X ≤ g m (P_m m) + ε)
    (hfst_upper : ∀ (u : ∀ m, RepState m) (Z), Rep u Z →
      ∀ (ε : ℝ) (M : ℕ), 0 < ε →
        ∃ m : ℕ, M ≤ m ∧
          g m (u m) ≤ W.size (W.restrict (real.realHom (colInlSeqHom (n := n) (NSeq := NSeq))) Z) + ε) :
    W.Arrow (real.realHom (singleColSeqHom (NSeq := NSeq) v)) X Y := by
  have hprod := col_product_state_identities real X Y P hfst hsnd hsize_ge
  let SnegP_m : ∀ m, RepState m := fun m => repShear m (-(v m)) (P_m m)
  let Z := W.pushforward (real.realHom (colGraphShearSeqHom (NSeq := NSeq) (-v))) P
  have hrep_Z : Rep SnegP_m Z := hrep_shear (-v) P_m P hrep_P
  have hdesc : W.restrict (real.realHom (colInlSeqHom (n := n) (NSeq := NSeq))) Z =
      W.restrict (real.realHom (colGraphInclSeqHom (NSeq := NSeq) v)) P :=
    restrict_colInl_pushforward_neg_shear real v P
  have hreal_late : ∀ (ε : ℝ) (M : ℕ), 0 < ε →
      ∃ m : ℕ, M ≤ m ∧
        W.size X ≤ g m (P_m m) + ε ∧
        g m (SnegP_m m) ≤
          W.size (W.restrict (real.realHom (colGraphInclSeqHom (NSeq := NSeq) v)) P) + ε := by
    intro ε M hε
    rcases hlower_tail ε hε with ⟨m₀, hm₀⟩
    rcases hfst_upper SnegP_m Z hrep_Z ε (max M m₀) hε with ⟨m, hm, hup⟩
    rw [hdesc] at hup
    have hX_lo : W.size X ≤ g m (P_m m) + ε := by
      rw [← hprod.1]
      simpa [hprod.1] using hm₀ m ((le_max_right _ _).trans hm)
    exact ⟨m, (le_max_left _ _).trans hm, hX_lo, hup⟩
  exact (col_arrow_of_graph_subgroup_vanishing_disp real v X Y P hfst hsnd
    g P_m SnegP_m hC_lip hdisp_zero hlip hreal_late).2

/-- Cast-transported wrapper of `col_arrow_of_fixed_axis_rep`. -/
theorem col_arrow_of_fixed_axis_rep_cast
    {W : WireOrderSystem} {kSeq : ℕ → ℝ} {NSeq : ℕ → ℕ} {n : ℕ}
    (real : FiniteWireSeqRealization W kSeq NSeq)
    (v : ℕ → Fin n → ℤ)
    {ColSrc A : W.Obj} (colHom : W.Hom ColSrc A)
    (hColSrc : ColSrc = real.realObj (MixedSubquotSeq.fullSeq 2 NSeq))
    (hA : A = real.realObj (MixedSubquotSeq.fullSeq (2 * n) NSeq))
    (hcolHom : W.castHom hColSrc hA colHom = real.realHom (singleColSeqHom (NSeq := NSeq) v))
    (X : W.State ColSrc) (Y : W.State A)
    (P : W.State (real.realObj (MixedSubquotSeq.fullSeq (2 + 2 * n) NSeq)))
    (hfst : W.Arrow (W.castHom rfl hColSrc.symm (real.realHom (colFstSeqHom (n := n) (NSeq := NSeq)))) P X)
    (hsnd : W.Arrow (W.castHom rfl hA.symm (real.realHom (colSndSeqHom (n := n) (NSeq := NSeq)))) P Y)
    (hsize_ge : W.size X + W.size Y ≤ W.size P)
    {RepState : ℕ → Type*}
    (repShear : ∀ m, (Fin n → ℤ) → RepState m → RepState m)
    (Rep : (∀ m, RepState m) →
      W.State (real.realObj (MixedSubquotSeq.fullSeq (2 + 2 * n) NSeq)) → Prop)
    (P_m : ∀ m, RepState m)
    (hrep_P : Rep P_m P)
    (hrep_shear : ∀ (a : ℕ → Fin n → ℤ) (u : ∀ m, RepState m) (Z),
      Rep u Z →
      Rep (fun m => repShear m (a m) (u m))
        (W.pushforward (real.realHom (colGraphShearSeqHom (NSeq := NSeq) a)) Z))
    (g : ∀ m, RepState m → ℝ)
    {disp : ℕ → ℝ} {C_lip : ℝ} (hC_lip : 0 ≤ C_lip)
    (hdisp_zero : ∀ ε : ℝ, 0 < ε → ∃ m₀ : ℕ, ∀ m : ℕ, m₀ ≤ m → disp m ≤ ε)
    (hlip : ∃ m₁ : ℕ, ∀ m : ℕ, m₁ ≤ m →
      |g m (repShear m (-(v m)) (P_m m)) - g m (P_m m)| ≤ C_lip * disp m)
    (hlower_tail : ∀ ε : ℝ, 0 < ε → ∃ m₀ : ℕ, ∀ m : ℕ, m₀ ≤ m →
      W.size X ≤ g m (P_m m) + ε)
    (hfst_upper : ∀ (u : ∀ m, RepState m) (Z), Rep u Z →
      ∀ (ε : ℝ) (M : ℕ), 0 < ε →
        ∃ m : ℕ, M ≤ m ∧
          g m (u m) ≤ W.size (W.restrict (real.realHom (colInlSeqHom (n := n) (NSeq := NSeq))) Z) + ε) :
    W.Arrow colHom X Y := by
  subst hColSrc; subst hA
  change colHom = _ at hcolHom
  subst hcolHom
  exact col_arrow_of_fixed_axis_rep real v X Y P hfst hsnd hsize_ge
    repShear Rep P_m hrep_P hrep_shear g hC_lip hdisp_zero hlip hlower_tail hfst_upper

/-- **Product-Step `√(n + 1)` Shear Displacement Reduction:**
For an `(n + 1)`-fold split product `P = x ⊗ x^{⊗ n}` approximated by `S = step ⊗ step^{⊗ n}`
with squared product distance `d(P, S)^2 ≤ (n + 1) * d_step^2`, an isometric shear `T`, and
step-product displacement `d(T S, S) ≤ boxDisp`, proves
`d(T P, P) ≤ 2 * √(n + 1) * d_step + boxDisp`. -/
theorem product_shear_disp_of_marker_step {α : Type*} (dist : α → α → ℝ)
    (hdist_nonneg : ∀ a b, 0 ≤ dist a b)
    (hdist_symm : ∀ a b, dist a b = dist b a)
    (hdist_tri : ∀ a b c, dist a c ≤ dist a b + dist b c)
    (n : ℕ) (P S : α) (T : α → α)
    (hT_iso : ∀ a b, dist (T a) (T b) = dist a b)
    {d_step boxDisp : ℝ} (hd_step : 0 ≤ d_step)
    (hprod_sq : dist P S ^ 2 ≤ ((n + 1 : ℕ) : ℝ) * d_step ^ 2)
    (hbox : dist (T S) S ≤ boxDisp) :
    dist (T P) P ≤ 2 * Real.sqrt ((n + 1 : ℕ) : ℝ) * d_step + boxDisp := by
  have hPS : dist P S ≤ Real.sqrt ((n + 1 : ℕ) : ℝ) * d_step := by
    have hrhs_nn : 0 ≤ Real.sqrt ((n + 1 : ℕ) : ℝ) * d_step :=
      mul_nonneg (Real.sqrt_nonneg _) hd_step
    have hsq : dist P S ^ 2 ≤ (Real.sqrt ((n + 1 : ℕ) : ℝ) * d_step) ^ 2 := by
      rw [mul_pow, Real.sq_sqrt (Nat.cast_nonneg (n + 1))]
      exact hprod_sq
    rw [← Real.sqrt_sq (hdist_nonneg P S), ← Real.sqrt_sq hrhs_nn]
    exact Real.sqrt_le_sqrt hsq
  have htri1 := hdist_tri (T P) (T S) P
  have htri2 := hdist_tri (T S) S P
  have hT_PS : dist (T P) (T S) = dist P S := hT_iso P S
  have hSP : dist S P = dist P S := hdist_symm S P
  linarith

end FixedAxisProductPart1

/-! #### Part 2A: Positive-Rank (`n ≥ 1`) Concrete Direct-Product Model in `C97_PositiveWeightBoxModel` -/

section PosWtDirectProductPart2A

/-- Concrete `(2 + 2 * n)`-dimensional direct-product periodic box state `X × X^n` at radius
`posWtRadP` (`w = h = 1`, `B = C = 3`, `R₀ = 1`, size `7 + 7 * n`). -/
noncomputable def posWtP_prod (n : ℕ) :
    posWtBoxData.toWireOrderSystem.State
      (posWtReal.realObj (MixedSubquotSeq.fullSeq (2 + 2 * n) posWtN)) :=
  posWtBoxState (2 + 2 * n) posWtRadP

private lemma posWt_arrow_of_periodicBox_subset {p q : ℕ} {R₁ R₂ : ℕ → ℕ}
    (f : ∀ m, (MixedSubquotSeq.fullSeq p posWtN).carrier m →+
      (MixedSubquotSeq.fullSeq q posWtN).carrier m)
    (hsub : ∀ m (x : Fin p → ZMod (posWtN m)),
      haveI : NeZero (posWtN m) := ⟨(posWtBoxData.hN_pos m).ne'⟩
      x ∈ periodicBox (p := p) (N := posWtN m) (R₁ m) →
      (MixedSubquotSeq.fullSeqEquiv q posWtN m).symm
        (f m (MixedSubquotSeq.fullSeqEquiv p posWtN m x)) ∈
        periodicBox (p := q) (N := posWtN m) (R₂ m)) :
    posWtBoxData.toWireOrderSystem.Arrow (posWtReal.realHom f)
      (posWtBoxState p R₁) (posWtBoxState q R₂) := by
  classical
  apply posWt_arrow_of_smallCover
  refine posWtBoxData.smallCover_of_subset (Filter.Eventually.of_forall fun m z hz => ?_)
  have : NeZero (posWtN m) := ⟨(posWtBoxData.hN_pos m).ne'⟩
  dsimp only [BoxWireScaleData.ApproxRaw.imageHom, periodicBoxRaw] at hz ⊢
  rcases Finset.mem_image.mp hz with ⟨g, hg, rfl⟩
  rcases Finset.mem_image.mp hg with ⟨x, hx, rfl⟩
  refine Finset.mem_image.mpr ⟨(MixedSubquotSeq.fullSeqEquiv q posWtN m).symm
    (f m (MixedSubquotSeq.fullSeqEquiv p posWtN m x)), hsub m x hx, ?_⟩
  exact (MixedSubquotSeq.fullSeqEquiv q posWtN m).apply_symm_apply _

/-- **Positive-Rank (`n ≥ 1`) Concrete Product Size & Biproduct Arrows:**
On `fullSeq (2 + 2 * n) posWtN`, the actual box product `posWtP_prod n = X × X^n` has exact size
`7 + 7 * n = size X + size (X^n)` (strictly `> 7` for every `n ≥ 1`, ruling out any size-7
marker-only collapse), satisfies all four biproduct arrows, and obeys `col_product_state_identities`. -/
theorem posWt_prod_size_and_biproduct_arrows (n : ℕ) :
    let W := posWtBoxData.toWireOrderSystem
    W.size (posWtP_prod n) = 7 + 7 * (n : ℝ) ∧
    W.size posWtP_marker + W.size (posWtP_box n) = W.size (posWtP_prod n) ∧
    (1 ≤ n → (7 : ℝ) < W.size (posWtP_prod n)) ∧
    W.Arrow (posWtReal.realHom (colFstSeqHom (n := n) (NSeq := posWtN)))
      (posWtP_prod n) posWtP_marker ∧
    W.Arrow (posWtReal.realHom (colSndSeqHom (n := n) (NSeq := posWtN)))
      (posWtP_prod n) (posWtP_box n) ∧
    W.Arrow (posWtReal.realHom (colInlSeqHom (n := n) (NSeq := posWtN)))
      posWtP_marker (posWtP_prod n) ∧
    W.Arrow (posWtReal.realHom (colInrSeqHom (n := n) (NSeq := posWtN)))
      (posWtP_box n) (posWtP_prod n) ∧
    W.restrict (posWtReal.realHom (colInlSeqHom (n := n) (NSeq := posWtN)))
      (posWtP_prod n) = posWtP_marker ∧
    W.pushforward (posWtReal.realHom (colSndSeqHom (n := n) (NSeq := posWtN)))
      (posWtP_prod n) = posWtP_box n := by
  intro W
  have hP_sz_raw := posWtBoxState_size_eq (2 + 2 * n) posWtRadP posWtQuotP ((7 : ℝ) / 2)
    posWtRadP_mul_quot (fun m => Nat.mul_pos (Nat.pow_pos Nat.zero_lt_two) (posWtEll_pos m))
    (fun _ => Nat.pow_pos Nat.zero_lt_two) tendsto_log_posWtRadP_div
  have hP_sz : W.size (posWtP_prod n) = 7 + 7 * (n : ℝ) := by
    rw [posWtP_prod, hP_sz_raw]; push_cast; ring
  have h5 := posWt_five_mixed_sizes_and_order n
  have hadd : W.size posWtP_marker + W.size (posWtP_box n) = W.size (posWtP_prod n) := by
    rw [h5.1, h5.2.1, hP_sz]
  have hgt7 : 1 ≤ n → (7 : ℝ) < W.size (posWtP_prod n) := fun hn => by
    rw [hP_sz]
    have hnR : (1 : ℝ) ≤ (n : ℝ) := Nat.one_le_cast.mpr hn
    linarith
  have hfst : W.Arrow (posWtReal.realHom (colFstSeqHom (n := n) (NSeq := posWtN)))
      (posWtP_prod n) posWtP_marker := by
    refine posWt_arrow_of_periodicBox_subset (colFstSeqHom (n := n) (NSeq := posWtN)) fun m x hx => ?_
    have : NeZero (posWtN m) := ⟨(posWtBoxData.hN_pos m).ne'⟩
    dsimp only [colFstSeqHom, AddMonoidHom.comp_apply, AddMonoidHom.coe_mk, ZeroHom.coe_mk]
    simp only [AddEquiv.coe_toAddMonoidHom, AddEquiv.symm_apply_apply]
    rw [mem_periodicBox] at hx ⊢
    unfold torusDist
    rw [Finset.sup_le_iff]
    intro j _
    exact (torusCoordDist_le_torusDist x 0 ⟨j.1, by omega⟩).trans hx
  have hsnd : W.Arrow (posWtReal.realHom (colSndSeqHom (n := n) (NSeq := posWtN)))
      (posWtP_prod n) (posWtP_box n) := by
    refine posWt_arrow_of_periodicBox_subset (colSndSeqHom (n := n) (NSeq := posWtN)) fun m x hx => ?_
    have : NeZero (posWtN m) := ⟨(posWtBoxData.hN_pos m).ne'⟩
    dsimp only [colSndSeqHom, AddMonoidHom.comp_apply, AddMonoidHom.coe_mk, ZeroHom.coe_mk]
    simp only [AddEquiv.coe_toAddMonoidHom, AddEquiv.symm_apply_apply]
    rw [mem_periodicBox] at hx ⊢
    unfold torusDist
    rw [Finset.sup_le_iff]
    intro i _
    exact (torusCoordDist_le_torusDist x 0 ⟨2 + i.1, by omega⟩).trans hx
  have hinr : W.Arrow (posWtReal.realHom (colInrSeqHom (n := n) (NSeq := posWtN)))
      (posWtP_box n) (posWtP_prod n) := by
    refine posWt_arrow_of_periodicBox_subset (colInrSeqHom (n := n) (NSeq := posWtN)) fun m x hx => ?_
    have : NeZero (posWtN m) := ⟨(posWtBoxData.hN_pos m).ne'⟩
    dsimp only [colInrSeqHom, AddMonoidHom.comp_apply, AddMonoidHom.coe_mk, ZeroHom.coe_mk]
    simp only [AddEquiv.coe_toAddMonoidHom, AddEquiv.symm_apply_apply]
    rw [mem_periodicBox] at hx ⊢
    unfold torusDist
    rw [Finset.sup_le_iff]
    intro k _
    by_cases hk : k.1 < 2
    · simp only [hk, ↓reduceDIte, Pi.zero_apply, torusCoordDist_self]; exact Nat.zero_le _
    · simp only [hk, ↓reduceDIte, Pi.zero_apply]
      exact (torusCoordDist_le_torusDist x 0 ⟨k.1 - 2, by omega⟩).trans hx
  have hids := col_product_state_identities posWtReal posWtP_marker (posWtP_box n) (posWtP_prod n)
    hfst hsnd hadd.le
  exact ⟨hP_sz, hadd, hgt7, hfst, hsnd, hids.2.2.2, hinr, hids.1, hids.2.1⟩

private lemma posWt_isSmall_pow_two_mul_add_one (p : ℕ) (K : ℕ → ℕ)
    (hK : ∀ δ : ℝ, 0 < δ → ∃ m₀ : ℕ, ∀ m : ℕ, m₀ ≤ m → (K m : ℝ) ≤ (posWtK m) ^ δ) :
    posWtBoxData.IsSmall (fun m => (2 * K m + 1) ^ p) := by
  rw [BoxWireScaleData.IsSmall, Metric.tendsto_nhds]
  intro ε hε
  by_cases hp0 : p = 0
  · subst hp0; filter_upwards with m; simp [hε]
  · have hp_pos : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hp0)
    have hδ : 0 < ε / (2 * (p : ℝ)) := by positivity
    rcases hK (ε / (2 * (p : ℝ))) hδ with ⟨m₀, hm₀⟩
    have hlog3 : Filter.Tendsto (fun m => (p : ℝ) * Real.log 3 / Real.log (posWtK m))
        (posWtBoxData.U : Filter ℕ) (nhds 0) :=
      tendsto_const_nhds.div_atTop posWtBoxData.hr_tendsto
    filter_upwards [posWtBoxData.hr_pos,
      posWtBoxData.hU_atTop (Filter.Ici_mem_atTop m₀),
      hlog3 (Iio_mem_nhds (half_pos hε))] with m hm hm0 h3
    have hm' : 0 < Real.log (posWtK m) := hm
    have h3' : (p : ℝ) * Real.log 3 / Real.log (posWtK m) < ε / 2 := h3
    have hKm : (K m : ℝ) ≤ (posWtK m) ^ (ε / (2 * (p : ℝ))) := hm₀ m hm0
    have hpow_ge1 : (1 : ℝ) ≤ (posWtK m) ^ (ε / (2 * (p : ℝ))) :=
      Real.one_le_rpow (le_trans (by norm_num) (posWtK_ge_256 m)) hδ.le
    have h2K : ((2 * K m + 1 : ℕ) : ℝ) ≤ 3 * (posWtK m) ^ (ε / (2 * (p : ℝ))) := by
      push_cast; linarith
    have hmax_eq : max (1 : ℝ) (((2 * K m + 1) ^ p : ℕ) : ℝ) = (((2 * K m + 1) ^ p : ℕ) : ℝ) :=
      max_eq_right (by norm_cast; exact Nat.one_le_pow p _ (by omega))
    change dist (Real.log (max (1 : ℝ) (((2 * K m + 1) ^ p : ℕ) : ℝ)) / Real.log (posWtK m)) 0 < ε
    rw [hmax_eq]
    have hnonneg : 0 ≤ Real.log (((2 * K m + 1) ^ p : ℕ) : ℝ) / Real.log (posWtK m) :=
      div_nonneg (Real.log_nonneg (by norm_cast; exact Nat.one_le_pow p _ (by omega))) hm'.le
    have hlog_le : Real.log (((2 * K m + 1) ^ p : ℕ) : ℝ) ≤
        (p : ℝ) * Real.log 3 + (ε / 2) * Real.log (posWtK m) := by
      have hcast : (((2 * K m + 1) ^ p : ℕ) : ℝ) ≤ (3 * (posWtK m) ^ (ε / (2 * (p : ℝ)))) ^ p := by
        rw [Nat.cast_pow]; exact pow_le_pow_left₀ (by positivity) h2K p
      calc Real.log (((2 * K m + 1) ^ p : ℕ) : ℝ)
          ≤ Real.log ((3 * (posWtK m) ^ (ε / (2 * (p : ℝ)))) ^ p) :=
            Real.log_le_log (by positivity) hcast
        _ = (p : ℝ) * Real.log (3 * (posWtK m) ^ (ε / (2 * (p : ℝ)))) := Real.log_pow _ p
        _ = (p : ℝ) * (Real.log 3 + Real.log ((posWtK m) ^ (ε / (2 * (p : ℝ))))) := by
            rw [Real.log_mul (by norm_num) (Real.rpow_pos_of_pos (posWtK_pos m) _).ne']
        _ = (p : ℝ) * Real.log 3 + (p : ℝ) * ((ε / (2 * (p : ℝ))) * Real.log (posWtK m)) := by
            rw [Real.log_rpow (posWtK_pos m)]; ring
        _ = (p : ℝ) * Real.log 3 + (ε / 2) * Real.log (posWtK m) := by
            field_simp [hp_pos.ne']
    have hdiv_lt : Real.log (((2 * K m + 1) ^ p : ℕ) : ℝ) / Real.log (posWtK m) < ε := by
      have hle := div_le_div_of_nonneg_right hlog_le hm'.le
      rw [add_div, mul_div_cancel_right₀ _ hm'.ne'] at hle
      linarith
    rw [Real.dist_eq, sub_zero, abs_of_nonneg hnonneg]
    exact hdiv_lt

private lemma posWt_prod_shear_arrow (n : ℕ) (v : ℕ → Fin n → ℤ)
    (hv_sub : ∀ δ : ℝ, 0 < δ → ∃ m₀ : ℕ, ∀ m : ℕ, m₀ ≤ m →
      ∀ i : Fin n, |(v m i : ℝ)| ≤ (posWtK m) ^ δ) :
    posWtBoxData.toWireOrderSystem.Arrow
      (posWtReal.realHom (colGraphShearSeqHom (NSeq := posWtN) v))
      (posWtP_prod n) (posWtP_prod n) := by
  classical
  apply posWt_arrow_of_smallCover
  let K : ℕ → ℕ := fun m => 1 + Finset.univ.sup (fun i : Fin n => (v m i).natAbs)
  have hK_sub : ∀ δ : ℝ, 0 < δ → ∃ m₀ : ℕ, ∀ m : ℕ, m₀ ≤ m → (K m : ℝ) ≤ (posWtK m) ^ δ := by
    intro δ hδ
    rcases hv_sub (δ / 2) (half_pos hδ) with ⟨m₁, hm₁⟩
    have hpow2 : Filter.Tendsto (fun m => (2 : ℝ) / (posWtK m) ^ (δ / 2))
        Filter.atTop (nhds 0) := by
      have hpow : Filter.Tendsto (fun m => (posWtK m) ^ (δ / 2)) Filter.atTop Filter.atTop := by
        have hexp : Filter.Tendsto (fun m => Real.exp ((δ / 2) * Real.log (posWtK m)))
            Filter.atTop Filter.atTop :=
          Real.tendsto_exp_atTop.comp
            (Filter.Tendsto.const_mul_atTop (half_pos hδ) tendsto_log_posWtK)
        exact hexp.congr fun m => by rw [Real.rpow_def_of_pos (posWtK_pos m), mul_comm]
      exact tendsto_const_nhds.div_atTop hpow
    obtain ⟨m₂, hm₂⟩ := Filter.eventually_atTop.mp (hpow2 (Iio_mem_nhds zero_lt_one))
    refine ⟨max m₁ m₂, fun m hm => ?_⟩
    have hsup : ((Finset.univ.sup (fun i : Fin n => (v m i).natAbs) : ℕ) : ℝ) ≤
        (posWtK m) ^ (δ / 2) := by
      by_cases hn : n = 0
      · subst hn; simp; exact Real.rpow_nonneg (posWtK_pos m).le _
      · have hne : (Finset.univ : Finset (Fin n)).Nonempty :=
          Finset.univ_nonempty_iff.mpr ⟨⟨0, Nat.pos_of_ne_zero hn⟩⟩
        obtain ⟨i₀, _, hi₀⟩ := Finset.exists_mem_eq_sup Finset.univ hne
          (fun i : Fin n => (v m i).natAbs)
        rw [hi₀]
        have hEq : (((v m i₀).natAbs : ℕ) : ℝ) = |(v m i₀ : ℝ)| :=
          ((Int.cast_natCast (v m i₀).natAbs).symm.trans
            (congrArg (Int.cast : ℤ → ℝ) (Int.abs_eq_natAbs (v m i₀)).symm)).trans Int.cast_abs
        rw [hEq]
        exact hm₁ m ((le_max_left _ _).trans hm) i₀
    have hpow_ge1 : (1 : ℝ) ≤ (posWtK m) ^ (δ / 2) :=
      Real.one_le_rpow (le_trans (by norm_num) (posWtK_ge_256 m)) (half_pos hδ).le
    have h2_le : (2 : ℝ) ≤ (posWtK m) ^ (δ / 2) := by
      have hlt : (2 : ℝ) / (posWtK m) ^ (δ / 2) < 1 := hm₂ m ((le_max_right _ _).trans hm)
      rw [div_lt_one (Real.rpow_pos_of_pos (posWtK_pos m) _)] at hlt
      exact hlt.le
    calc (K m : ℝ) = 1 + ((Finset.univ.sup (fun i : Fin n => (v m i).natAbs) : ℕ) : ℝ) := by
          dsimp [K]; push_cast; rfl
      _ ≤ (posWtK m) ^ (δ / 2) + (posWtK m) ^ (δ / 2) := by linarith
      _ = 2 * (posWtK m) ^ (δ / 2) := by ring
      _ ≤ (posWtK m) ^ (δ / 2) * (posWtK m) ^ (δ / 2) :=
          mul_le_mul_of_nonneg_right h2_le (Real.rpow_nonneg (posWtK_pos m).le _)
      _ = (posWtK m) ^ δ := by rw [← Real.rpow_add (posWtK_pos m), add_halves]
  refine ⟨fun m => (2 * K m + 1) ^ (2 + 2 * n),
    posWt_isSmall_pow_two_mul_add_one (2 + 2 * n) K hK_sub,
    Filter.Eventually.of_forall fun m => ?_⟩
  have : NeZero (posWtBoxData.NSeq m) := ⟨(posWtBoxData.hN_pos m).ne'⟩
  let shearMap : (Fin (2 + 2 * n) → ZMod (posWtBoxData.NSeq m)) →+
      (Fin (2 + 2 * n) → ZMod (posWtBoxData.NSeq m)) :=
    { toFun := fun z k =>
        if h : k.1 < 2 then z k
        else if h1 : k.1 - 2 < n then
          z k + (v m ⟨k.1 - 2, h1⟩ : ZMod (posWtBoxData.NSeq m)) * z ⟨0, by omega⟩
        else
          z k + (v m ⟨k.1 - 2 - n, by omega⟩ : ZMod (posWtBoxData.NSeq m)) * z ⟨1, by omega⟩
      map_zero' := by
        funext k; by_cases h : k.1 < 2
        · simp [h]
        · by_cases h1 : k.1 - 2 < n <;> simp [h, h1]
      map_add' := fun a b => by
        funext k; by_cases h : k.1 < 2
        · simp only [h, ↓reduceDIte, Pi.add_apply]
        · by_cases h1 : k.1 - 2 < n
          · simp only [h, h1, ↓reduceDIte, Pi.add_apply, mul_add]; ring
          · simp only [h, h1, ↓reduceDIte, Pi.add_apply, mul_add]; ring }
  have hsub : ((periodicBox (p := 2 + 2 * n) (N := posWtBoxData.NSeq m) (posWtRadP m)).image shearMap) ⊆
      periodicBox (p := 2 + 2 * n) (N := posWtBoxData.NSeq m) (K m * posWtRadP m) := by
    intro y hy
    rcases Finset.mem_image.mp hy with ⟨z, hz, rfl⟩
    rw [mem_periodicBox] at hz ⊢
    unfold torusDist
    rw [Finset.sup_le_iff]
    intro k _
    have hzk : torusCoordDist (z k) 0 ≤ posWtRadP m :=
      (torusCoordDist_le_torusDist z 0 k).trans hz
    dsimp only [shearMap, AddMonoidHom.coe_mk, ZeroHom.coe_mk, Pi.zero_apply]
    by_cases h : k.1 < 2
    · simp only [h, ↓reduceDIte]
      have h1K : 1 ≤ K m := Nat.le_add_right 1 _
      exact hzk.trans (Nat.le_mul_of_pos_left _ h1K)
    · have hadd_le : ∀ (a b : ZMod (posWtBoxData.NSeq m)),
          torusCoordDist (a + b) 0 ≤ torusCoordDist a 0 + torusCoordDist b 0 := fun a b => by
        have htri := torusCoordDist_triangle (a + b) a 0
        have hsh : torusCoordDist (a + b) a = torusCoordDist b 0 := by
          simpa [add_comm, zero_add] using torusCoordDist_add_right b 0 a
        rw [hsh] at htri; omega
      by_cases h1 : k.1 - 2 < n
      · simp only [h, h1, ↓reduceDIte]
        have hvi : (v m ⟨k.1 - 2, h1⟩).natAbs ≤ Finset.univ.sup (fun i : Fin n => (v m i).natAbs) :=
          Finset.le_sup (f := fun i : Fin n => (v m i).natAbs) (Finset.mem_univ _)
        have hz0 : torusCoordDist (z ⟨0, by omega⟩) 0 ≤ posWtRadP m :=
          (torusCoordDist_le_torusDist z 0 ⟨0, by omega⟩).trans hz
        have hmul : torusCoordDist ((v m ⟨k.1 - 2, h1⟩ : ZMod (posWtBoxData.NSeq m)) * z ⟨0, by omega⟩) 0 ≤
            Finset.univ.sup (fun i : Fin n => (v m i).natAbs) * posWtRadP m := by
          rw [← zsmul_eq_mul]
          exact (torusCoordDist_zsmul_zero_le _ _).trans (Nat.mul_le_mul hvi hz0)
        calc torusCoordDist (z k + (v m ⟨k.1 - 2, h1⟩ : ZMod (posWtBoxData.NSeq m)) * z ⟨0, by omega⟩) 0
            ≤ torusCoordDist (z k) 0 +
              torusCoordDist ((v m ⟨k.1 - 2, h1⟩ : ZMod (posWtBoxData.NSeq m)) * z ⟨0, by omega⟩) 0 :=
              hadd_le _ _
          _ ≤ posWtRadP m + Finset.univ.sup (fun i : Fin n => (v m i).natAbs) * posWtRadP m :=
              Nat.add_le_add hzk hmul
          _ = K m * posWtRadP m := by dsimp [K]; ring
      · simp only [h, h1, ↓reduceDIte]
        have hvi : (v m ⟨k.1 - 2 - n, by omega⟩).natAbs ≤
            Finset.univ.sup (fun i : Fin n => (v m i).natAbs) :=
          Finset.le_sup (f := fun i : Fin n => (v m i).natAbs) (Finset.mem_univ _)
        have hz1 : torusCoordDist (z ⟨1, by omega⟩) 0 ≤ posWtRadP m :=
          (torusCoordDist_le_torusDist z 0 ⟨1, by omega⟩).trans hz
        have hmul : torusCoordDist ((v m ⟨k.1 - 2 - n, by omega⟩ : ZMod (posWtBoxData.NSeq m)) * z ⟨1, by omega⟩) 0 ≤
            Finset.univ.sup (fun i : Fin n => (v m i).natAbs) * posWtRadP m := by
          rw [← zsmul_eq_mul]
          exact (torusCoordDist_zsmul_zero_le _ _).trans (Nat.mul_le_mul hvi hz1)
        calc torusCoordDist (z k + (v m ⟨k.1 - 2 - n, by omega⟩ : ZMod (posWtBoxData.NSeq m)) * z ⟨1, by omega⟩) 0
            ≤ torusCoordDist (z k) 0 +
              torusCoordDist ((v m ⟨k.1 - 2 - n, by omega⟩ : ZMod (posWtBoxData.NSeq m)) * z ⟨1, by omega⟩) 0 :=
              hadd_le _ _
          _ ≤ posWtRadP m + Finset.univ.sup (fun i : Fin n => (v m i).natAbs) * posWtRadP m :=
              Nat.add_le_add hzk hmul
          _ = K m * posWtRadP m := by dsimp [K]; ring
  rcases (box_partition_cover_and_subgroup_card (k := K m) (u := posWtRadP m) _ hsub).1 with
    ⟨T, _, hT_card, hT_cov⟩
  have hcov_fin : CoversBy ((2 * K m + 1) ^ (2 + 2 * n))
      ((periodicBox (p := 2 + 2 * n) (N := posWtBoxData.NSeq m) (posWtRadP m)).image shearMap)
      (periodicBox (p := 2 + 2 * n) (N := posWtBoxData.NSeq m) (posWtRadP m)) :=
    ⟨T, hT_card, fun y hy => by
      rcases hT_cov y hy with ⟨t, ht, hyt⟩
      exact ⟨t, ht, y - t, hyt, (add_sub_cancel t y).symm⟩⟩
  have hcov_eq := coversBy_image_hom
    (MixedSubquotSeq.fullSeqEquiv (2 + 2 * n) posWtBoxData.NSeq m).toAddMonoidHom hcov_fin
  have himg_eq : (((periodicBox (p := 2 + 2 * n) (N := posWtBoxData.NSeq m) (posWtRadP m)).image shearMap).image
      (MixedSubquotSeq.fullSeqEquiv (2 + 2 * n) posWtBoxData.NSeq m).toAddMonoidHom) =
      (((periodicBoxRaw posWtBoxData (2 + 2 * n) posWtRadP).imageHom
        (colGraphShearSeqHom (NSeq := posWtBoxData.NSeq) v)).sets m) := by
    ext z
    dsimp only [BoxWireScaleData.ApproxRaw.imageHom, periodicBoxRaw]
    simp only [Finset.mem_image]
    constructor
    · rintro ⟨_, ⟨x, hx, rfl⟩, rfl⟩
      refine ⟨MixedSubquotSeq.fullSeqEquiv (2 + 2 * n) posWtBoxData.NSeq m x, ⟨x, hx, rfl⟩, ?_⟩
      change (MixedSubquotSeq.fullSeqEquiv (2 + 2 * n) posWtBoxData.NSeq m)
        (shearMap ((MixedSubquotSeq.fullSeqEquiv (2 + 2 * n) posWtBoxData.NSeq m).symm
          (MixedSubquotSeq.fullSeqEquiv (2 + 2 * n) posWtBoxData.NSeq m x))) = _
      rw [AddEquiv.symm_apply_apply]; rfl
    · rintro ⟨_, ⟨x, hx, rfl⟩, rfl⟩
      refine ⟨shearMap x, ⟨x, hx, rfl⟩, ?_⟩
      change _ = (MixedSubquotSeq.fullSeqEquiv (2 + 2 * n) posWtBoxData.NSeq m)
        (shearMap ((MixedSubquotSeq.fullSeqEquiv (2 + 2 * n) posWtBoxData.NSeq m).symm
          (MixedSubquotSeq.fullSeqEquiv (2 + 2 * n) posWtBoxData.NSeq m x)))
      rw [AddEquiv.symm_apply_apply]; rfl
  exact himg_eq ▸ hcov_eq

private lemma posWt_box_card_lower {p N R : ℕ} [NeZero N] (hRN : R + 1 ≤ N) :
    (R + 1) ^ p ≤ (periodicBox (p := p) (N := N) R).card := by
  classical
  let ι : (Fin p → Fin (R + 1)) → (Fin p → ZMod N) := fun f i => ((f i).val : ZMod N)
  have hι_inj : Function.Injective ι := fun f₁ f₂ hEq => by
    funext i
    have hi := congrFun hEq i
    have hv : ((f₁ i).val : ZMod N).val = ((f₂ i).val : ZMod N).val := congrArg ZMod.val hi
    rw [ZMod.val_natCast, ZMod.val_natCast,
      Nat.mod_eq_of_lt (lt_of_lt_of_le (f₁ i).isLt hRN),
      Nat.mod_eq_of_lt (lt_of_lt_of_le (f₂ i).isLt hRN)] at hv
    exact Fin.ext hv
  have hι_mem : ∀ f : Fin p → Fin (R + 1), ι f ∈ periodicBox (p := p) (N := N) R := fun f => by
    rw [mem_periodicBox]
    unfold torusDist
    rw [Finset.sup_le_iff]
    intro i _
    unfold torusCoordDist
    refine (min_le_left _ _).trans ?_
    simp only [ι, Pi.zero_apply, sub_zero, ZMod.val_natCast,
      Nat.mod_eq_of_lt (lt_of_lt_of_le (f i).isLt hRN)]
    exact Nat.lt_succ_iff.mp (f i).isLt
  have hsub : Finset.univ.image ι ⊆ periodicBox (p := p) (N := N) R := by
    intro y hy
    rcases Finset.mem_image.mp hy with ⟨f, _, rfl⟩
    exact hι_mem f
  calc (R + 1) ^ p = Fintype.card (Fin p → Fin (R + 1)) := by simp
    _ = (Finset.univ.image ι).card := (Finset.card_image_of_injective _ hι_inj).symm
    _ ≤ (periodicBox (p := p) (N := N) R).card := Finset.card_le_card hsub

private lemma periodicBox_card_congr_l1 {p N₁ N₂ Q : ℕ} (hN : N₁ = N₂)
    [NeZero N₁] [NeZero N₂] :
    (periodicBox (p := p) (N := N₁) Q).card = (periodicBox (p := p) (N := N₂) Q).card := by
  subst hN; rfl

/-- **Positive-Rank Fixed-Axis Instantiation (`n ≥ 1`, Every Subpower Column `v`):**
Proves that `posWtP_prod n` is invariant under every subpower shear `colGraphShearSeqHom (-v)`,
satisfies `restrict (colGraphInclSeqHom v) (posWtP_prod n) = posWtP_marker` via
`restrict_colInl_pushforward_neg_shear`, and derives `posWtP_marker → posWtP_box n` (and hence
`posWtP_marker → posWtU_box n`) directly through `col_arrow_of_fixed_axis_rep` using genuine
finite-scale box representatives defined for ALL represented states `Z`. -/
theorem posWt_prod_fixed_axis_col_arrow (n : ℕ) (v : ℕ → Fin n → ℤ)
    (hv_sub : ∀ δ : ℝ, 0 < δ → ∃ m₀ : ℕ, ∀ m : ℕ, m₀ ≤ m →
      ∀ i : Fin n, |(v m i : ℝ)| ≤ (posWtK m) ^ δ) :
    let W := posWtBoxData.toWireOrderSystem
    W.pushforward (posWtReal.realHom (colGraphShearSeqHom (NSeq := posWtN) (-v)))
      (posWtP_prod n) = posWtP_prod n ∧
    W.restrict (posWtReal.realHom (colGraphInclSeqHom (NSeq := posWtN) v))
      (posWtP_prod n) = posWtP_marker ∧
    W.Arrow (posWtReal.realHom (singleColSeqHom (NSeq := posWtN) v))
      posWtP_marker (posWtP_box n) ∧
    W.Arrow (posWtReal.realHom (singleColSeqHom (NSeq := posWtN) v))
      posWtP_marker (posWtU_box n) := by
  classical
  intro W
  have hneg_sub : ∀ δ : ℝ, 0 < δ → ∃ m₀ : ℕ, ∀ m : ℕ, m₀ ≤ m →
      ∀ i : Fin n, |((-v) m i : ℝ)| ≤ (posWtK m) ^ δ := fun δ hδ => by
    rcases hv_sub δ hδ with ⟨m₀, hm₀⟩
    exact ⟨m₀, fun m hm i => by simpa using hm₀ m hm i⟩
  have hTneg_arr := posWt_prod_shear_arrow n (-v) hneg_sub
  let Tv := posWtReal.realHom (colGraphShearSeqHom (NSeq := posWtN) v)
  let Tneg := posWtReal.realHom (colGraphShearSeqHom (NSeq := posWtN) (-v))
  have hTneg_surj : W.IsSurj Tneg :=
    posWtReal.realHom_surj _ ⟨0, fun m _ => (colGraphShearSeqHom_bijective (-v) m).2⟩
  have hTv_surj : W.IsSurj Tv :=
    posWtReal.realHom_surj _ ⟨0, fun m _ => (colGraphShearSeqHom_bijective v m).2⟩
  have hle : W.le (W.pushforward Tneg (posWtP_prod n)) (posWtP_prod n) :=
    (W.arrow_iff_pushforward_le Tneg hTneg_surj _ _).mp hTneg_arr
  have hid_surj : W.IsSurj (W.idHom (posWtReal.realObj (MixedSubquotSeq.fullSeq (2 + 2 * n) posWtN))) := by
    rw [← posWtReal.realHom_id]
    exact posWtReal.realHom_surj _ ⟨0, fun _ _ => Function.surjective_id⟩
  have hTv_Tneg : W.compHom Tv Tneg = W.idHom _ := by
    rw [← posWtReal.realHom_comp, ← posWtReal.realHom_id]
    exact posWtReal.realHom_eventual_eq _ _ ⟨0, fun m _ => (colGraphShearSeqHom_comp_neg v m).2.1⟩
  have hsz_eq : W.size (W.pushforward Tneg (posWtP_prod n)) = W.size (posWtP_prod n) :=
    wire_pushforward_iso_size W Tneg Tv hTneg_surj hTv_surj hid_surj hTv_Tneg (posWtP_prod n)
  have hinv : W.pushforward Tneg (posWtP_prod n) = posWtP_prod n :=
    W.eq_of_le_of_size_eq hle hsz_eq
  have hprod := posWt_prod_size_and_biproduct_arrows n
  have hres_eq : W.restrict (posWtReal.realHom (colGraphInclSeqHom (NSeq := posWtN) v))
      (posWtP_prod n) = posWtP_marker := by
    rw [← restrict_colInl_pushforward_neg_shear posWtReal v (posWtP_prod n), hinv, hprod.2.2.2.2.2.2.2.1]
  -- Genuine finite-scale `BoxWireModel` instantiation of `col_arrow_of_fixed_axis_rep`:
  let G : MixedSubquotSeq posWtBoxData.NSeq := MixedSubquotSeq.fullSeq (2 + 2 * n) posWtBoxData.NSeq
  let G2 : MixedSubquotSeq posWtBoxData.NSeq := MixedSubquotSeq.fullSeq 2 posWtBoxData.NSeq
  let G_out := Quotient.out (Quotient.mk posWtBoxData.objSetoid G)
  let G2_out := Quotient.out (Quotient.mk posWtBoxData.objSetoid G2)
  rcases @Quotient.exact _ posWtBoxData.objSetoid _ _
    (Quotient.out_eq (Quotient.mk posWtBoxData.objSetoid G)) with ⟨mG, hmG⟩
  rcases @Quotient.exact _ posWtBoxData.objSetoid _ _
    (Quotient.out_eq (Quotient.mk posWtBoxData.objSetoid G2)) with ⟨mG2, hmG2⟩
  let RepState : ℕ → Type := fun m => Finset (G.carrier m)
  let repShear : ∀ m, (Fin n → ℤ) → RepState m → RepState m := fun m a S =>
    S.image (colGraphShearSeqHom (NSeq := posWtBoxData.NSeq) (fun _ => a) m)
  let Rep : (∀ m, RepState m) → W.State (posWtReal.realObj G) → Prop := fun u Z =>
    ∃ S : posWtBoxData.ApproxRaw G, (∀ m, u m = S.sets m) ∧
      Z = posWtBoxData.transportState G G_out (Quotient.mk (posWtBoxData.stateSetoid G) S)
  let g : ∀ m, RepState m → ℝ := fun m S =>
    Real.log ((((finsetAdd S S).filter (fun z =>
      ∃ x : G2.carrier m, colInlSeqHom (n := n) (NSeq := posWtBoxData.NSeq) m x = z)).card : ℕ) : ℝ) /
      Real.log (posWtK m)
  let P_raw : posWtBoxData.ApproxRaw G := periodicBoxRaw posWtBoxData (2 + 2 * n) posWtRadP
  have hrep_P : Rep (fun m => P_raw.sets m) (posWtP_prod n) := ⟨P_raw, fun _ => rfl, rfl⟩
  have hrep_shear : ∀ (a : ℕ → Fin n → ℤ) (u : ∀ m, RepState m) (Z),
      Rep u Z →
      Rep (fun m => repShear m (a m) (u m))
        (W.pushforward (posWtReal.realHom (colGraphShearSeqHom (NSeq := posWtN) a)) Z) := by
    rintro a u Z ⟨S, hu, rfl⟩
    refine ⟨S.imageHom (colGraphShearSeqHom (NSeq := posWtBoxData.NSeq) a), ?_, ?_⟩
    · intro m; dsimp only [repShear]; rw [hu m]; rfl
    · apply Quotient.sound
      have hsub_ev : ∀ m, mG ≤ m →
          (((S.imageHom (posWtBoxData.castHomAt G G_out)).imageHom
            (fun k => (posWtBoxData.castHomAt G G_out k).comp
              ((colGraphShearSeqHom (NSeq := posWtBoxData.NSeq) a k).comp
                (posWtBoxData.castHomAt G_out G k)))).sets m) =
          (((S.imageHom (colGraphShearSeqHom (NSeq := posWtBoxData.NSeq) a)).imageHom
            (posWtBoxData.castHomAt G G_out)).sets m) := fun m hm => by
        have hc := posWtBoxData.castHomAt_comp_of_eq (hmG m hm).symm (hmG m hm)
        rw [posWtBoxData.castHomAt_self G m] at hc
        ext y
        dsimp only [BoxWireScaleData.ApproxRaw.imageHom]
        simp only [Finset.mem_image]
        constructor
        · rintro ⟨_, ⟨x, hx, rfl⟩, rfl⟩
          refine ⟨colGraphShearSeqHom (NSeq := posWtBoxData.NSeq) a m x, ⟨x, hx, rfl⟩, ?_⟩
          exact congrArg (fun w => posWtBoxData.castHomAt G G_out m
            (colGraphShearSeqHom (NSeq := posWtBoxData.NSeq) a m w)) (DFunLike.congr_fun hc x).symm
        · rintro ⟨_, ⟨x, hx, rfl⟩, rfl⟩
          refine ⟨posWtBoxData.castHomAt G G_out m x, ⟨x, hx, rfl⟩, ?_⟩
          exact congrArg (fun w => posWtBoxData.castHomAt G G_out m
            (colGraphShearSeqHom (NSeq := posWtBoxData.NSeq) a m w)) (DFunLike.congr_fun hc x)
      constructor
      · exact posWtBoxData.smallCover_of_subset
          (Filter.mem_of_superset (posWtBoxData.hU_atTop (Filter.Ici_mem_atTop mG))
            fun m hm => (hsub_ev m hm).subset)
      · exact posWtBoxData.smallCover_of_subset
          (Filter.mem_of_superset (posWtBoxData.hU_atTop (Filter.Ici_mem_atTop mG))
            fun m hm => (hsub_ev m hm).symm.subset)
  have hfst_upper : ∀ (u : ∀ m, RepState m) (Z), Rep u Z →
      ∀ (ε : ℝ) (M : ℕ), 0 < ε →
        ∃ m : ℕ, M ≤ m ∧
          g m (u m) ≤ W.size (W.restrict (posWtReal.realHom (colInlSeqHom (n := n) (NSeq := posWtN))) Z) + ε := by
    rintro u Z ⟨S, hu, rfl⟩ ε M hε
    let i_out : ∀ m, G2_out.carrier m →+ G_out.carrier m := fun m =>
      (posWtBoxData.castHomAt G G_out m).comp
        ((colInlSeqHom (n := n) (NSeq := posWtBoxData.NSeq) m).comp
          (posWtBoxData.castHomAt G2_out G2 m))
    let resRaw : posWtBoxData.ApproxRaw G2_out :=
      (S.imageHom (posWtBoxData.castHomAt G G_out)).restrictHom i_out
    have hcard_eq : ∀ m, max mG mG2 ≤ m →
        (resRaw.sets m).card =
          ((finsetAdd (S.sets m) (S.sets m)).filter (fun z =>
            ∃ x : G2.carrier m, colInlSeqHom (n := n) (NSeq := posWtBoxData.NSeq) m x = z)).card :=
      fun m hm => by
        have hG_bij := posWtBoxData.castHomAt_bijective_of_eq (hmG m ((le_max_left _ _).trans hm)).symm
        have hG2_bij := posWtBoxData.castHomAt_bijective_of_eq (hmG2 m ((le_max_right _ _).trans hm))
        have hinl_inj : Function.Injective (colInlSeqHom (n := n) (NSeq := posWtBoxData.NSeq) m) :=
          (col_biproduct_identities m).2.2.2.2.1
        refine Finset.card_bij
          (fun y _ => colInlSeqHom (n := n) (NSeq := posWtBoxData.NSeq) m
            (posWtBoxData.castHomAt G2_out G2 m y)) ?_ ?_ ?_
        · intro y hy
          have hy' := (Finset.mem_filter.mp hy).2
          rcases mem_finsetAdd.mp hy' with ⟨a, ha, b, hb, hEq⟩
          rcases Finset.mem_image.mp ha with ⟨a', ha', rfl⟩
          rcases Finset.mem_image.mp hb with ⟨b', hb', rfl⟩
          rw [← map_add (posWtBoxData.castHomAt G G_out m)] at hEq
          have hinj := hG_bij.1 hEq
          refine Finset.mem_filter.mpr ⟨?_, ⟨posWtBoxData.castHomAt G2_out G2 m y, rfl⟩⟩
          exact mem_finsetAdd.mpr ⟨a', ha', b', hb', hinj⟩
        · intro y₁ _ y₂ _ hEq
          exact hG2_bij.1 (hinl_inj hEq)
        · intro z hz
          rcases Finset.mem_filter.mp hz with ⟨hz2, x, rfl⟩
          rcases hG2_bij.2 x with ⟨y, rfl⟩
          refine ⟨y, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, rfl⟩
          rcases mem_finsetAdd.mp hz2 with ⟨a', ha', b', hb', hEq⟩
          refine mem_finsetAdd.mpr ⟨posWtBoxData.castHomAt G G_out m a',
            Finset.mem_image_of_mem _ ha', posWtBoxData.castHomAt G G_out m b',
            Finset.mem_image_of_mem _ hb', ?_⟩
          change posWtBoxData.castHomAt G G_out m a' + posWtBoxData.castHomAt G G_out m b' =
            posWtBoxData.castHomAt G G_out m
              (colInlSeqHom (n := n) (NSeq := posWtBoxData.NSeq) m (posWtBoxData.castHomAt G2_out G2 m y))
          rw [← map_add, hEq]
    have htend := posWtBoxData.setSize_tendsto G2_out resRaw.sets resRaw.nonempty
    have hev : ∀ᶠ m in (posWtBoxData.U : Filter ℕ),
        M ≤ m ∧
        g m (u m) ≤ W.size (W.restrict (posWtReal.realHom (colInlSeqHom (n := n) (NSeq := posWtN)))
          (posWtBoxData.transportState G G_out (Quotient.mk (posWtBoxData.stateSetoid G) S))) + ε := by
      filter_upwards [posWtBoxData.hU_atTop (Filter.Ici_mem_atTop (max M (max mG mG2))),
        htend (Iio_mem_nhds (lt_add_of_pos_right _ hε))] with m hm hlt
      have hmM : M ≤ m := (le_max_left _ _).trans hm
      have hmGG : max mG mG2 ≤ m := (le_max_right _ _).trans hm
      refine ⟨hmM, ?_⟩
      have hgm : g m (u m) = posWtBoxData.setRatio G2_out resRaw.sets m := by
        dsimp only [g, BoxWireScaleData.setRatio]
        rw [hu m, ← hcard_eq m hmGG]
        rfl
      rw [hgm]
      exact le_of_lt hlt
    exact (Filter.Eventually.exists hev)
  -- Lower tail on `P_raw` and vanishing displacement on `repShear (-v) P_raw`:
  let SnegP_m : ∀ m, RepState m := fun m => repShear m (-(v m)) (P_raw.sets m)
  have hP_lim : Filter.Tendsto (fun m => g m (P_raw.sets m)) Filter.atTop (nhds 7) := by
    have hlo : Filter.Tendsto (fun m => 2 * (Real.log (posWtRadP m : ℝ) / Real.log (posWtK m)))
        Filter.atTop (nhds 7) := by
      have h := (tendsto_const_nhds (x := (2 : ℝ))).mul tendsto_log_posWtRadP_div
      norm_num at h; exact h
    have hhi : Filter.Tendsto
        (fun m => 2 * (Real.log (posWtRadP m : ℝ) / Real.log (posWtK m)) +
          2 * Real.log 5 / Real.log (posWtK m)) Filter.atTop (nhds 7) := by
      have h0 : Filter.Tendsto (fun m => 2 * Real.log 5 / Real.log (posWtK m))
          Filter.atTop (nhds 0) :=
        tendsto_const_nhds.div_atTop tendsto_log_posWtK
      simpa using hlo.add h0
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlo hhi
      (Filter.Eventually.of_forall fun m => ?_) (Filter.Eventually.of_forall fun m => ?_)
    · have : NeZero (posWtBoxData.NSeq m) := ⟨(posWtBoxData.hN_pos m).ne'⟩
      have : NeZero (posWtN m) := ⟨(posWtBoxData.hN_pos m).ne'⟩
      have hr := log_posWtK_pos m
      have hRpos : 0 < posWtRadP m := Nat.mul_pos (Nat.pow_pos Nat.zero_lt_two) (posWtEll_pos m)
      have hQpos : 0 < posWtQuotP m := Nat.pow_pos Nat.zero_lt_two
      have : NeZero (posWtRadP m * posWtQuotP m) := ⟨(Nat.mul_pos hRpos hQpos).ne'⟩
      let F := (finsetAdd (P_raw.sets m) (P_raw.sets m)).filter (fun z =>
        ∃ x : G2.carrier m, colInlSeqHom (n := n) (NSeq := posWtBoxData.NSeq) m x = z)
      let φ : (Fin 2 → ZMod (posWtBoxData.NSeq m)) → G.carrier m := fun x =>
        colInlSeqHom (n := n) (NSeq := posWtBoxData.NSeq) m
          (MixedSubquotSeq.fullSeqEquiv 2 posWtBoxData.NSeq m x)
      have hφ_inj : Function.Injective φ :=
        (col_biproduct_identities (n := n) (NSeq := posWtBoxData.NSeq) m).2.2.2.2.1.comp
          (MixedSubquotSeq.fullSeqEquiv 2 posWtBoxData.NSeq m).injective
      have hsub_F : (periodicBox (p := 2) (N := posWtBoxData.NSeq m) (posWtRadP m)).image φ ⊆ F := by
        intro z hz
        rcases Finset.mem_image.mp hz with ⟨x, hx, rfl⟩
        refine Finset.mem_filter.mpr ⟨mem_finsetAdd.mpr ⟨φ x, ?_, 0, P_raw.zero_mem m, add_zero _⟩,
          ⟨MixedSubquotSeq.fullSeqEquiv 2 posWtBoxData.NSeq m x, rfl⟩⟩
        dsimp only [φ, P_raw, periodicBoxRaw, colInlSeqHom, AddMonoidHom.comp_apply,
          AddMonoidHom.coe_mk, ZeroHom.coe_mk]
        simp only [AddEquiv.coe_toAddMonoidHom, AddEquiv.symm_apply_apply]
        refine Finset.mem_image.mpr ⟨fun k => if h : k.1 < 2 then x ⟨k.1, h⟩ else 0, ?_, rfl⟩
        rw [mem_periodicBox] at hx ⊢
        unfold torusDist; rw [Finset.sup_le_iff]; intro k _
        by_cases hk : k.1 < 2
        · simp only [hk, ↓reduceDIte, Pi.zero_apply]
          exact (torusCoordDist_le_torusDist x 0 ⟨k.1, hk⟩).trans hx
        · simp only [hk, ↓reduceDIte, Pi.zero_apply, torusCoordDist_self]; exact Nat.zero_le _
      have hBge : (posWtRadP m) ^ 2 ≤ F.card := by
        have h1 : (posWtRadP m) ^ 2 ≤
            (periodicBox (p := 2) (N := posWtBoxData.NSeq m) (posWtRadP m)).card := by
          rw [periodicBox_card_congr_l1 (N₁ := posWtBoxData.NSeq m) (posWtRadP_mul_quot m).symm]
          exact (periodicBox_card_bounds (p := 2) hRpos hQpos).1
        calc (posWtRadP m) ^ 2
            ≤ (periodicBox (p := 2) (N := posWtBoxData.NSeq m) (posWtRadP m)).card := h1
          _ = ((periodicBox (p := 2) (N := posWtBoxData.NSeq m) (posWtRadP m)).image φ).card :=
              (Finset.card_image_of_injective _ hφ_inj).symm
          _ ≤ F.card := Finset.card_le_card hsub_F
      have hlog : 2 * Real.log (posWtRadP m : ℝ) ≤ Real.log (F.card : ℝ) := by
        have hR : ((posWtRadP m : ℝ)) ^ 2 ≤ (F.card : ℝ) := by exact_mod_cast hBge
        have hl := Real.log_le_log (pow_pos (Nat.cast_pos.mpr hRpos) 2) hR
        rw [Real.log_pow] at hl
        norm_num at hl
        exact hl
      change 2 * (Real.log (posWtRadP m : ℝ) / Real.log (posWtK m)) ≤ Real.log (F.card : ℝ) / Real.log (posWtK m)
      rw [← mul_div_assoc]
      exact div_le_div_of_nonneg_right hlog hr.le
    · have : NeZero (posWtBoxData.NSeq m) := ⟨(posWtBoxData.hN_pos m).ne'⟩
      have hr := log_posWtK_pos m
      have hRpos : 0 < posWtRadP m := Nat.mul_pos (Nat.pow_pos Nat.zero_lt_two) (posWtEll_pos m)
      let F := (finsetAdd (P_raw.sets m) (P_raw.sets m)).filter (fun z =>
        ∃ x : G2.carrier m, colInlSeqHom (n := n) (NSeq := posWtBoxData.NSeq) m x = z)
      let ψ : G.carrier m → (Fin 2 → ZMod (posWtBoxData.NSeq m)) := fun z =>
        (MixedSubquotSeq.fullSeqEquiv 2 posWtBoxData.NSeq m).symm
          (colFstSeqHom (n := n) (NSeq := posWtBoxData.NSeq) m z)
      have hψ_inj : Set.InjOn ψ F := fun z₁ hz₁ z₂ hz₂ hEq => by
        rcases (Finset.mem_filter.mp hz₁).2 with ⟨x₁, rfl⟩
        rcases (Finset.mem_filter.mp hz₂).2 with ⟨x₂, rfl⟩
        have h1 : colFstSeqHom (n := n) (NSeq := posWtBoxData.NSeq) m
            (colInlSeqHom (n := n) (NSeq := posWtBoxData.NSeq) m x₁) = x₁ :=
          DFunLike.congr_fun (col_biproduct_identities (n := n) (NSeq := posWtBoxData.NSeq) m).1 x₁
        have h2 : colFstSeqHom (n := n) (NSeq := posWtBoxData.NSeq) m
            (colInlSeqHom (n := n) (NSeq := posWtBoxData.NSeq) m x₂) = x₂ :=
          DFunLike.congr_fun (col_biproduct_identities (n := n) (NSeq := posWtBoxData.NSeq) m).1 x₂
        have hx := (MixedSubquotSeq.fullSeqEquiv 2 posWtBoxData.NSeq m).symm.injective hEq
        rw [h1, h2] at hx
        rw [hx]
      have hF_sub : F.image ψ ⊆ periodicBox (p := 2) (N := posWtBoxData.NSeq m) (2 * posWtRadP m) := by
        intro w hw
        rcases Finset.mem_image.mp hw with ⟨z, hz, rfl⟩
        rcases mem_finsetAdd.mp (Finset.mem_filter.mp hz).1 with ⟨a, ha, b, hb, rfl⟩
        rcases Finset.mem_image.mp ha with ⟨a', ha', rfl⟩
        rcases Finset.mem_image.mp hb with ⟨b', hb', rfl⟩
        have h2B := finsetAdd_periodicBox_subset (p := 2 + 2 * n) (N := posWtBoxData.NSeq m)
          (posWtRadP m) (posWtRadP m) (mem_finsetAdd.mpr ⟨a', ha', b', hb', rfl⟩)
        rw [← two_mul, mem_periodicBox] at h2B
        have hψ_val : ψ (MixedSubquotSeq.fullSeqEquiv (2 + 2 * n) posWtBoxData.NSeq m a' +
            MixedSubquotSeq.fullSeqEquiv (2 + 2 * n) posWtBoxData.NSeq m b') =
            fun j : Fin 2 => (a' + b') ⟨j.1, by omega⟩ := by
          rw [← map_add (MixedSubquotSeq.fullSeqEquiv (2 + 2 * n) posWtBoxData.NSeq m)]
          dsimp only [ψ, colFstSeqHom, AddMonoidHom.comp_apply, AddMonoidHom.coe_mk, ZeroHom.coe_mk]
          simp only [AddEquiv.coe_toAddMonoidHom, AddEquiv.symm_apply_apply]
        rw [hψ_val, mem_periodicBox]
        unfold torusDist; rw [Finset.sup_le_iff]; intro j _
        exact (torusCoordDist_le_torusDist (a' + b') 0 ⟨j.1, by omega⟩).trans h2B
      have hF_le : F.card ≤ (5 * posWtRadP m) ^ 2 := by
        calc F.card = (F.image ψ).card := (Finset.card_image_of_injOn hψ_inj).symm
          _ ≤ (periodicBox (p := 2) (N := posWtBoxData.NSeq m) (2 * posWtRadP m)).card :=
              Finset.card_le_card hF_sub
          _ ≤ (2 * (2 * posWtRadP m) + 1) ^ 2 := periodicBox_card_le
          _ ≤ (5 * posWtRadP m) ^ 2 := Nat.pow_le_pow_left (by omega) 2
      have hF_pos : (0 : ℝ) < (F.card : ℝ) := Nat.cast_pos.mpr (Finset.card_pos.mpr
        ⟨0, Finset.mem_filter.mpr ⟨mem_finsetAdd.mpr ⟨0, P_raw.zero_mem m, 0, P_raw.zero_mem m, add_zero 0⟩,
          ⟨0, map_zero _⟩⟩⟩)
      have hlog : Real.log (F.card : ℝ) ≤ 2 * Real.log (posWtRadP m : ℝ) + 2 * Real.log 5 := by
        have hcast : (F.card : ℝ) ≤ (5 * (posWtRadP m : ℝ)) ^ 2 := by exact_mod_cast hF_le
        calc Real.log (F.card : ℝ)
            ≤ Real.log ((5 * (posWtRadP m : ℝ)) ^ 2) := Real.log_le_log hF_pos hcast
          _ = 2 * Real.log (5 * (posWtRadP m : ℝ)) := by rw [Real.log_pow]; norm_num
          _ = 2 * (Real.log 5 + Real.log (posWtRadP m : ℝ)) := by
              rw [Real.log_mul (by norm_num) (Nat.cast_pos.mpr hRpos).ne']
          _ = 2 * Real.log (posWtRadP m : ℝ) + 2 * Real.log 5 := by ring
      change Real.log (F.card : ℝ) / Real.log (posWtK m) ≤
        2 * (Real.log (posWtRadP m : ℝ) / Real.log (posWtK m)) + 2 * Real.log 5 / Real.log (posWtK m)
      rw [← mul_div_assoc, ← add_div]
      exact div_le_div_of_nonneg_right hlog hr.le
  have hSneg_lim : Filter.Tendsto (fun m => g m (SnegP_m m)) Filter.atTop (nhds 7) := by
    let K : ℕ → ℕ := fun m => 1 + Finset.univ.sup (fun i : Fin n => (v m i).natAbs)
    have hK_log_zero : Filter.Tendsto (fun m => Real.log (K m : ℝ) / Real.log (posWtK m))
        Filter.atTop (nhds 0) := by
      rw [Metric.tendsto_nhds]
      intro ε hε
      rcases hv_sub (ε / 2) (half_pos hε) with ⟨m₁, hm₁⟩
      have hpow2 : Filter.Tendsto (fun m => (2 : ℝ) / (posWtK m) ^ (ε / 2)) Filter.atTop (nhds 0) := by
        have hpow : Filter.Tendsto (fun m => (posWtK m) ^ (ε / 2)) Filter.atTop Filter.atTop := by
          have hexp : Filter.Tendsto (fun m => Real.exp ((ε / 2) * Real.log (posWtK m)))
              Filter.atTop Filter.atTop :=
            Real.tendsto_exp_atTop.comp
              (Filter.Tendsto.const_mul_atTop (half_pos hε) tendsto_log_posWtK)
          exact hexp.congr fun m => by rw [Real.rpow_def_of_pos (posWtK_pos m), mul_comm]
        exact tendsto_const_nhds.div_atTop hpow
      obtain ⟨m₂, hm₂⟩ := Filter.eventually_atTop.mp (hpow2 (Iio_mem_nhds zero_lt_one))
      refine Filter.eventually_atTop.mpr ⟨max m₁ m₂, fun m hm => ?_⟩
      have hr := log_posWtK_pos m
      have hK_ge1 : (1 : ℝ) ≤ (K m : ℝ) := by dsimp [K]; exact_mod_cast Nat.le_add_right 1 _
      have hsup : ((Finset.univ.sup (fun i : Fin n => (v m i).natAbs) : ℕ) : ℝ) ≤
          (posWtK m) ^ (ε / 2) := by
        by_cases hn : n = 0
        · subst hn; simp; exact Real.rpow_nonneg (posWtK_pos m).le _
        · have hne : (Finset.univ : Finset (Fin n)).Nonempty :=
            Finset.univ_nonempty_iff.mpr ⟨⟨0, Nat.pos_of_ne_zero hn⟩⟩
          obtain ⟨i₀, _, hi₀⟩ := Finset.exists_mem_eq_sup Finset.univ hne
            (fun i : Fin n => (v m i).natAbs)
          rw [hi₀]
          have hEq : (((v m i₀).natAbs : ℕ) : ℝ) = |(v m i₀ : ℝ)| :=
            ((Int.cast_natCast (v m i₀).natAbs).symm.trans
              (congrArg (Int.cast : ℤ → ℝ) (Int.abs_eq_natAbs (v m i₀)).symm)).trans Int.cast_abs
          rw [hEq]
          exact hm₁ m ((le_max_left _ _).trans hm) i₀
      have hpow_ge1 : (1 : ℝ) ≤ (posWtK m) ^ (ε / 2) :=
        Real.one_le_rpow (le_trans (by norm_num) (posWtK_ge_256 m)) (half_pos hε).le
      have h2_le : (2 : ℝ) ≤ (posWtK m) ^ (ε / 2) := by
        have hlt : (2 : ℝ) / (posWtK m) ^ (ε / 2) < 1 := hm₂ m ((le_max_right _ _).trans hm)
        rw [div_lt_one (Real.rpow_pos_of_pos (posWtK_pos m) _)] at hlt
        exact hlt.le
      have hK_lt : (K m : ℝ) < (posWtK m) ^ ε := by
        have hle : (K m : ℝ) ≤ (posWtK m) ^ (ε / 2) * (posWtK m) ^ (ε / 2) := by
          have h1 : (K m : ℝ) = 1 + ((Finset.univ.sup (fun i : Fin n => (v m i).natAbs) : ℕ) : ℝ) := by
            dsimp [K]; push_cast; rfl
          have h2 : (K m : ℝ) ≤ 2 * (posWtK m) ^ (ε / 2) := by linarith
          exact h2.trans (mul_le_mul_of_nonneg_right h2_le (Real.rpow_nonneg (posWtK_pos m).le _))
        have hle2 : (K m : ℝ) ≤ (posWtK m) ^ ε := by
          rwa [← Real.rpow_add (posWtK_pos m), add_halves] at hle
        -- Use strict bound with `ε / 3`? Simpler: `log K / log k ≤ ε / 2`? Wait: if `K ≤ k^(ε/2) * 2` and `2 < k^(ε/2)` STRICTLY!
        have h2_strict : (2 : ℝ) < (posWtK m) ^ (ε / 2) := by
          have hlt : (2 : ℝ) / (posWtK m) ^ (ε / 2) < 1 := hm₂ m ((le_max_right _ _).trans hm)
          rwa [div_lt_one (Real.rpow_pos_of_pos (posWtK_pos m) _)] at hlt
        have h1 : (K m : ℝ) = 1 + ((Finset.univ.sup (fun i : Fin n => (v m i).natAbs) : ℕ) : ℝ) := by
          dsimp [K]; push_cast; rfl
        have h2 : (K m : ℝ) ≤ 2 * (posWtK m) ^ (ε / 2) := by linarith
        have h3 : 2 * (posWtK m) ^ (ε / 2) < (posWtK m) ^ (ε / 2) * (posWtK m) ^ (ε / 2) :=
          mul_lt_mul_of_pos_right h2_strict (Real.rpow_pos_of_pos (posWtK_pos m) _)
        rw [← Real.rpow_add (posWtK_pos m), add_halves] at h3
        exact lt_of_le_of_lt h2 h3
      have hlog_lt : Real.log (K m : ℝ) / Real.log (posWtK m) < ε := by
        rw [div_lt_iff₀ hr, ← Real.log_rpow (posWtK_pos m)]
        exact Real.log_lt_log (lt_of_lt_of_le zero_lt_one hK_ge1) hK_lt
      rw [Real.dist_eq, sub_zero, abs_of_nonneg (div_nonneg (Real.log_nonneg hK_ge1) hr.le)]
      exact hlog_lt
    have hlo : Filter.Tendsto
        (fun m => 2 * (Real.log (posWtRadP m : ℝ) / Real.log (posWtK m)) -
          2 * (Real.log (K m : ℝ) / Real.log (posWtK m))) Filter.atTop (nhds 7) := by
      have h1 := (tendsto_const_nhds (x := (2 : ℝ))).mul tendsto_log_posWtRadP_div
      have h2 := (tendsto_const_nhds (x := (2 : ℝ))).mul hK_log_zero
      have h3 := h1.sub h2
      norm_num at h3; exact h3
    have hhi : Filter.Tendsto
        (fun m => 2 * (Real.log (posWtRadP m : ℝ) / Real.log (posWtK m)) +
          2 * Real.log 5 / Real.log (posWtK m)) Filter.atTop (nhds 7) := by
      have h1 := (tendsto_const_nhds (x := (2 : ℝ))).mul tendsto_log_posWtRadP_div
      have h2 : Filter.Tendsto (fun m => 2 * Real.log 5 / Real.log (posWtK m))
          Filter.atTop (nhds 0) :=
        tendsto_const_nhds.div_atTop tendsto_log_posWtK
      have h3 := h1.add h2
      norm_num at h3; exact h3
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlo hhi
      (Filter.Eventually.of_forall fun m => ?_) (Filter.Eventually.of_forall fun m => ?_)
    · have : NeZero (posWtBoxData.NSeq m) := ⟨(posWtBoxData.hN_pos m).ne'⟩
      have hr := log_posWtK_pos m
      have hRpos : 0 < posWtRadP m := Nat.mul_pos (Nat.pow_pos Nat.zero_lt_two) (posWtEll_pos m)
      have hKpos : 0 < K m := by dsimp [K]; omega
      let F := (finsetAdd (SnegP_m m) (SnegP_m m)).filter (fun z =>
        ∃ x : G2.carrier m, colInlSeqHom (n := n) (NSeq := posWtBoxData.NSeq) m x = z)
      let r_lo : ℕ := posWtRadP m / K m
      let φ : (Fin 2 → ZMod (posWtBoxData.NSeq m)) → G.carrier m := fun x =>
        colInlSeqHom (n := n) (NSeq := posWtBoxData.NSeq) m
          (MixedSubquotSeq.fullSeqEquiv 2 posWtBoxData.NSeq m x)
      have hφ_inj : Function.Injective φ :=
        (col_biproduct_identities (n := n) (NSeq := posWtBoxData.NSeq) m).2.2.2.2.1.comp
          (MixedSubquotSeq.fullSeqEquiv 2 posWtBoxData.NSeq m).injective
      have hsub_F : (periodicBox (p := 2) (N := posWtBoxData.NSeq m) r_lo).image φ ⊆ F := by
        intro z hz
        rcases Finset.mem_image.mp hz with ⟨x, hx, rfl⟩
        refine Finset.mem_filter.mpr ⟨mem_finsetAdd.mpr ⟨φ x, ?_,
           0, Finset.mem_image.mpr ⟨0, P_raw.zero_mem m, map_zero _⟩, add_zero _⟩,
          ⟨MixedSubquotSeq.fullSeqEquiv 2 posWtBoxData.NSeq m x, rfl⟩⟩
        have hcomp_id := (colGraphInclSeqHom_identities (NSeq := posWtBoxData.NSeq) v m).2.2.1
        have hpt := DFunLike.congr_fun hcomp_id (MixedSubquotSeq.fullSeqEquiv 2 posWtBoxData.NSeq m x)
        change colInlSeqHom (n := n) (NSeq := posWtBoxData.NSeq) m
          (MixedSubquotSeq.fullSeqEquiv 2 posWtBoxData.NSeq m x) ∈ SnegP_m m
        rw [← hpt]
        refine Finset.mem_image.mpr ⟨colGraphInclSeqHom (NSeq := posWtBoxData.NSeq) v m
          (MixedSubquotSeq.fullSeqEquiv 2 posWtBoxData.NSeq m x), ?_, rfl⟩
        dsimp only [P_raw, periodicBoxRaw, colGraphInclSeqHom, colGraphShearSeqHom, colInlSeqHom,
          AddMonoidHom.comp_apply, AddMonoidHom.coe_mk, ZeroHom.coe_mk]
        simp only [AddEquiv.coe_toAddMonoidHom, AddEquiv.symm_apply_apply]
        refine Finset.mem_image.mpr ⟨_, ?_, rfl⟩
        rw [mem_periodicBox] at hx ⊢
        unfold torusDist; rw [Finset.sup_le_iff]; intro k _
        have hr_le : r_lo ≤ posWtRadP m := Nat.div_le_self _ _
        have hK_mul : K m * r_lo ≤ posWtRadP m := by
          rw [mul_comm]; exact Nat.div_mul_le_self _ _
        by_cases hk : k.1 < 2
        · simp only [hk, ↓reduceDIte, Pi.zero_apply]
          exact ((torusCoordDist_le_torusDist x 0 ⟨k.1, hk⟩).trans hx).trans hr_le
        · by_cases h1 : k.1 - 2 < n
          · simp only [hk, h1, ↓reduceDIte, zero_add, Pi.zero_apply]
            have h0 : (0 : ℕ) < 2 := by omega
            simp only [h0, ↓reduceDIte]
            rw [← zsmul_eq_mul]
            have hvi : (v m ⟨k.1 - 2, h1⟩).natAbs ≤ K m :=
              (Finset.le_sup (f := fun i : Fin n => (v m i).natAbs) (Finset.mem_univ _)).trans
                (Nat.le_add_left _ 1)
            have hx0 : torusCoordDist (x ⟨0, h0⟩) 0 ≤ r_lo :=
              (torusCoordDist_le_torusDist x 0 ⟨0, h0⟩).trans hx
            exact ((torusCoordDist_zsmul_zero_le _ _).trans (Nat.mul_le_mul hvi hx0)).trans hK_mul
          · simp only [hk, h1, ↓reduceDIte, zero_add, Pi.zero_apply]
            have h01 : (1 : ℕ) < 2 := by omega
            simp only [h01, ↓reduceDIte]
            rw [← zsmul_eq_mul]
            have hvi : (v m ⟨k.1 - 2 - n, by omega⟩).natAbs ≤ K m :=
              (Finset.le_sup (f := fun i : Fin n => (v m i).natAbs) (Finset.mem_univ _)).trans
                (Nat.le_add_left _ 1)
            have hx1 : torusCoordDist (x ⟨1, h01⟩) 0 ≤ r_lo :=
              (torusCoordDist_le_torusDist x 0 ⟨1, h01⟩).trans hx
            exact ((torusCoordDist_zsmul_zero_le _ _).trans (Nat.mul_le_mul hvi hx1)).trans hK_mul
      have hr_lt_N : r_lo + 1 ≤ posWtBoxData.NSeq m := by
        have h1 : r_lo ≤ posWtRadP m := Nat.div_le_self _ _
        have h2 := two_mul_rad_lt_half_N (m := m) ((posWt_rad_chain m).1.trans
          ((posWt_rad_chain m).2.1.trans (posWt_rad_chain m).2.2))
        change r_lo + 1 ≤ posWtN m
        omega
      have hcard_ge : (r_lo + 1) ^ 2 ≤ F.card :=
        (posWt_box_card_lower hr_lt_N).trans (by
          rw [← Finset.card_image_of_injective _ hφ_inj]
          exact Finset.card_le_card hsub_F)
      have hdiv_le : (posWtRadP m : ℝ) / (K m : ℝ) ≤ ((r_lo + 1 : ℕ) : ℝ) := by
        have hnat : posWtRadP m < (r_lo + 1) * K m := by
          have := Nat.lt_div_mul_add (a := posWtRadP m) hKpos
          rw [add_mul, one_mul]; exact this
        have hR : (posWtRadP m : ℝ) ≤ ((r_lo + 1 : ℕ) : ℝ) * (K m : ℝ) := by
          exact_mod_cast hnat.le
        rwa [div_le_iff₀ (Nat.cast_pos.mpr hKpos)]
      have hlog : 2 * Real.log (posWtRadP m : ℝ) - 2 * Real.log (K m : ℝ) ≤ Real.log (F.card : ℝ) := by
        have hpow : ((posWtRadP m : ℝ) / (K m : ℝ)) ^ 2 ≤ (F.card : ℝ) :=
          (pow_le_pow_left₀ (by positivity) hdiv_le 2).trans (by exact_mod_cast hcard_ge)
        have hlp := Real.log_le_log (pow_pos (by positivity) 2) hpow
        rw [Real.log_pow, Real.log_div (Nat.cast_pos.mpr hRpos).ne' (Nat.cast_pos.mpr hKpos).ne'] at hlp
        push_cast at hlp; linarith
      change 2 * (Real.log (posWtRadP m : ℝ) / Real.log (posWtK m)) -
          2 * (Real.log (K m : ℝ) / Real.log (posWtK m)) ≤
        Real.log (F.card : ℝ) / Real.log (posWtK m)
      have hrew : 2 * (Real.log (posWtRadP m : ℝ) / Real.log (posWtK m)) -
          2 * (Real.log (K m : ℝ) / Real.log (posWtK m)) =
          (2 * Real.log (posWtRadP m : ℝ) - 2 * Real.log (K m : ℝ)) / Real.log (posWtK m) := by ring
      rw [hrew]
      exact div_le_div_of_nonneg_right hlog hr.le
    · have : NeZero (posWtBoxData.NSeq m) := ⟨(posWtBoxData.hN_pos m).ne'⟩
      have hr := log_posWtK_pos m
      have hRpos : 0 < posWtRadP m := Nat.mul_pos (Nat.pow_pos Nat.zero_lt_two) (posWtEll_pos m)
      let F := (finsetAdd (SnegP_m m) (SnegP_m m)).filter (fun z =>
        ∃ x : G2.carrier m, colInlSeqHom (n := n) (NSeq := posWtBoxData.NSeq) m x = z)
      let ψ : G.carrier m → (Fin 2 → ZMod (posWtBoxData.NSeq m)) := fun z =>
        (MixedSubquotSeq.fullSeqEquiv 2 posWtBoxData.NSeq m).symm
          (colFstSeqHom (n := n) (NSeq := posWtBoxData.NSeq) m z)
      have hψ_inj : Set.InjOn ψ F := fun z₁ hz₁ z₂ hz₂ hEq => by
        rcases (Finset.mem_filter.mp hz₁).2 with ⟨x₁, rfl⟩
        rcases (Finset.mem_filter.mp hz₂).2 with ⟨x₂, rfl⟩
        have h1 : colFstSeqHom (n := n) (NSeq := posWtBoxData.NSeq) m
            (colInlSeqHom (n := n) (NSeq := posWtBoxData.NSeq) m x₁) = x₁ :=
          DFunLike.congr_fun (col_biproduct_identities (n := n) (NSeq := posWtBoxData.NSeq) m).1 x₁
        have h2 : colFstSeqHom (n := n) (NSeq := posWtBoxData.NSeq) m
            (colInlSeqHom (n := n) (NSeq := posWtBoxData.NSeq) m x₂) = x₂ :=
          DFunLike.congr_fun (col_biproduct_identities (n := n) (NSeq := posWtBoxData.NSeq) m).1 x₂
        have hx := (MixedSubquotSeq.fullSeqEquiv 2 posWtBoxData.NSeq m).symm.injective hEq
        rw [h1, h2] at hx
        rw [hx]
      have hF_sub : F.image ψ ⊆ periodicBox (p := 2) (N := posWtBoxData.NSeq m) (2 * posWtRadP m) := by
        intro w hw
        rcases Finset.mem_image.mp hw with ⟨z, hz, rfl⟩
        rcases mem_finsetAdd.mp (Finset.mem_filter.mp hz).1 with ⟨sa, hsa, sb, hsb, rfl⟩
        rcases Finset.mem_image.mp hsa with ⟨a, ha, rfl⟩
        rcases Finset.mem_image.mp hsb with ⟨b, hb, rfl⟩
        rcases Finset.mem_image.mp ha with ⟨a', ha', rfl⟩
        rcases Finset.mem_image.mp hb with ⟨b', hb', rfl⟩
        have h2B := finsetAdd_periodicBox_subset (p := 2 + 2 * n) (N := posWtBoxData.NSeq m)
          (posWtRadP m) (posWtRadP m) (mem_finsetAdd.mpr ⟨a', ha', b', hb', rfl⟩)
        rw [← two_mul, mem_periodicBox] at h2B
        have hfst_shear : ∀ y : G.carrier m,
            colFstSeqHom (n := n) (NSeq := posWtBoxData.NSeq) m
              (colGraphShearSeqHom (NSeq := posWtBoxData.NSeq) (fun _ => -(v m)) m y) =
            colFstSeqHom (n := n) (NSeq := posWtBoxData.NSeq) m y := fun y => by
          dsimp only [colFstSeqHom, colGraphShearSeqHom, AddMonoidHom.comp_apply,
            AddMonoidHom.coe_mk, ZeroHom.coe_mk]
          simp only [AddEquiv.coe_toAddMonoidHom, AddEquiv.symm_apply_apply]
          congr 1; funext j; simp [j.2]
        have hψ_val : ψ (colGraphShearSeqHom (NSeq := posWtBoxData.NSeq) (fun _ => -(v m)) m
              (MixedSubquotSeq.fullSeqEquiv (2 + 2 * n) posWtBoxData.NSeq m a') +
            colGraphShearSeqHom (NSeq := posWtBoxData.NSeq) (fun _ => -(v m)) m
              (MixedSubquotSeq.fullSeqEquiv (2 + 2 * n) posWtBoxData.NSeq m b')) =
            fun j : Fin 2 => (a' + b') ⟨j.1, by omega⟩ := by
          dsimp only [ψ]
          rw [map_add (colFstSeqHom (n := n) (NSeq := posWtBoxData.NSeq) m),
            hfst_shear, hfst_shear, ← map_add (colFstSeqHom (n := n) (NSeq := posWtBoxData.NSeq) m),
            ← map_add (MixedSubquotSeq.fullSeqEquiv (2 + 2 * n) posWtBoxData.NSeq m)]
          dsimp only [colFstSeqHom, AddMonoidHom.comp_apply, AddMonoidHom.coe_mk, ZeroHom.coe_mk]
          simp only [AddEquiv.coe_toAddMonoidHom, AddEquiv.symm_apply_apply]
        rw [hψ_val, mem_periodicBox]
        unfold torusDist; rw [Finset.sup_le_iff]; intro j _
        exact (torusCoordDist_le_torusDist (a' + b') 0 ⟨j.1, by omega⟩).trans h2B
      have hF_le : F.card ≤ (5 * posWtRadP m) ^ 2 := by
        calc F.card = (F.image ψ).card := (Finset.card_image_of_injOn hψ_inj).symm
          _ ≤ (periodicBox (p := 2) (N := posWtBoxData.NSeq m) (2 * posWtRadP m)).card :=
              Finset.card_le_card hF_sub
          _ ≤ (2 * (2 * posWtRadP m) + 1) ^ 2 := periodicBox_card_le
          _ ≤ (5 * posWtRadP m) ^ 2 := Nat.pow_le_pow_left (by omega) 2
      have hF_pos : (0 : ℝ) < (F.card : ℝ) := Nat.cast_pos.mpr (Finset.card_pos.mpr
        ⟨0, Finset.mem_filter.mpr
          ⟨mem_finsetAdd.mpr ⟨0, Finset.mem_image.mpr ⟨0, P_raw.zero_mem m, map_zero _⟩,
            0, Finset.mem_image.mpr ⟨0, P_raw.zero_mem m, map_zero _⟩, add_zero 0⟩,
          ⟨0, map_zero _⟩⟩⟩)
      have hlog : Real.log (F.card : ℝ) ≤ 2 * Real.log (posWtRadP m : ℝ) + 2 * Real.log 5 := by
        have hcast : (F.card : ℝ) ≤ (5 * (posWtRadP m : ℝ)) ^ 2 := by exact_mod_cast hF_le
        calc Real.log (F.card : ℝ)
            ≤ Real.log ((5 * (posWtRadP m : ℝ)) ^ 2) := Real.log_le_log hF_pos hcast
          _ = 2 * Real.log (5 * (posWtRadP m : ℝ)) := by rw [Real.log_pow]; norm_num
          _ = 2 * (Real.log 5 + Real.log (posWtRadP m : ℝ)) := by
              rw [Real.log_mul (by norm_num) (Nat.cast_pos.mpr hRpos).ne']
          _ = 2 * Real.log (posWtRadP m : ℝ) + 2 * Real.log 5 := by ring
      change Real.log (F.card : ℝ) / Real.log (posWtK m) ≤
        2 * (Real.log (posWtRadP m : ℝ) / Real.log (posWtK m)) + 2 * Real.log 5 / Real.log (posWtK m)
      rw [← mul_div_assoc, ← add_div]
      exact div_le_div_of_nonneg_right hlog hr.le
  have hdisp_tendsto : Filter.Tendsto (fun m => |g m (SnegP_m m) - g m (P_raw.sets m)|)
      Filter.atTop (nhds 0) := by
    have hsub := hSneg_lim.sub hP_lim
    rw [sub_self] at hsub
    simpa using hsub.abs
  have hdisp_zero : ∀ ε : ℝ, 0 < ε → ∃ m₀ : ℕ, ∀ m : ℕ, m₀ ≤ m →
      |g m (SnegP_m m) - g m (P_raw.sets m)| ≤ ε := fun ε hε => by
    obtain ⟨m₀, hm₀⟩ := Filter.eventually_atTop.mp (hdisp_tendsto (Iio_mem_nhds hε))
    exact ⟨m₀, fun m hm => le_of_lt (hm₀ m hm)⟩
  have h5 := posWt_five_mixed_sizes_and_order n
  have hlower_tail : ∀ ε : ℝ, 0 < ε → ∃ m₀ : ℕ, ∀ m : ℕ, m₀ ≤ m →
      W.size posWtP_marker ≤ g m (P_raw.sets m) + ε := fun ε hε => by
    obtain ⟨m₀, hm₀⟩ := Filter.eventually_atTop.mp
      (hP_lim (Ioi_mem_nhds (sub_lt_self (7 : ℝ) hε)))
    refine ⟨m₀, fun m hm => ?_⟩
    have hlt : 7 - ε < g m (P_raw.sets m) := hm₀ m hm
    rw [h5.1]
    linarith
  have hcol_arr : W.Arrow (posWtReal.realHom (singleColSeqHom (NSeq := posWtN) v))
      posWtP_marker (posWtP_box n) :=
    col_arrow_of_fixed_axis_rep posWtReal v posWtP_marker (posWtP_box n) (posWtP_prod n)
      hprod.2.2.2.1 hprod.2.2.2.2.1 hprod.2.1.le
      repShear Rep (fun m => P_raw.sets m) hrep_P hrep_shear g
      (disp := fun m => |g m (SnegP_m m) - g m (P_raw.sets m)|) (C_lip := 1) zero_le_one
      hdisp_zero ⟨0, fun m _ => by simp [SnegP_m]⟩ hlower_tail hfst_upper
  have hU_arr : W.Arrow (posWtReal.realHom (singleColSeqHom (NSeq := posWtN) v))
      posWtP_marker (posWtU_box n) := by
    have hcomp := W.arrow_comp hcol_arr (W.arrow_of_le (W.le_trans h5.2.2.2.2.2.1 h5.2.2.2.2.2.2))
    have hcomp_eq : W.compHom (W.idHom _) (posWtReal.realHom (singleColSeqHom (NSeq := posWtN) v)) =
        posWtReal.realHom (singleColSeqHom (NSeq := posWtN) v) := by
      rw [← posWtReal.realHom_id, ← posWtReal.realHom_comp]
      exact posWtReal.realHom_eventual_eq _ _ ⟨0, fun _ _ => AddMonoidHom.id_comp _⟩
    rwa [hcomp_eq] at hcomp
  exact ⟨hinv, hres_eq, hcol_arr, hU_arr⟩

end PosWtDirectProductPart2A

/-! #### Part 2B: Rank-1 Twisted-Product Separation (`n = 1`, `X = B(Q)`, `Y = (2^s + 1) • X`) -/

section PosWtTwistedSeparationPart2B

/-- Rank-1 twist multiplier `u_m = 2^(posWtS m) + 1` (odd and `< posWtEll m`, hence a unit in
`ZMod (posWtN m)`). -/
noncomputable def posWtTwistMul (m : ℕ) : ℕ := 2 ^ posWtS m + 1

lemma posWtTwistMul_ge_17 (m : ℕ) : 17 ≤ posWtTwistMul m := by
  dsimp [posWtTwistMul]
  have hs := posWtS_ge_4 m
  have h1 : 16 ≤ 2 ^ posWtS m := by
    calc 16 = 2 ^ 4 := by norm_num
      _ ≤ 2 ^ posWtS m := Nat.pow_le_pow_right (by norm_num) hs
  omega

lemma posWtTwistMul_pos (m : ℕ) : 0 < posWtTwistMul m :=
  lt_of_lt_of_le (by norm_num) (posWtTwistMul_ge_17 m)

lemma posWtTwistMul_lt_ell (m : ℕ) : posWtTwistMul m < posWtEll m := by
  have hs := posWtS_ge_4 m
  have h2s := two_mul_posWtS_le_posWtQ m
  have hQ_le_ell : 2 ^ posWtQ m ≤ posWtEll m := by
    have hfl : (posWtQ m : ℝ) ≤ Real.logb 2 (posWtK m) :=
      Nat.floor_le (by linarith [logb2_posWtK_ge_8 m])
    have hrpow : (2 : ℝ) ^ (posWtQ m : ℝ) ≤ (2 : ℝ) ^ (Real.logb 2 (posWtK m)) :=
      Real.rpow_le_rpow_of_exponent_le (by norm_num) hfl
    rw [Real.rpow_natCast, Real.rpow_logb zero_lt_two (by norm_num) (posWtK_pos m)] at hrpow
    dsimp [posWtK] at hrpow
    exact_mod_cast hrpow
  have hpow_lt : 2 ^ posWtS m + 1 < 2 ^ (2 * posWtS m) := by
    have h16 : 16 ≤ 2 ^ posWtS m := by
      calc 16 = 2 ^ 4 := by norm_num
        _ ≤ 2 ^ posWtS m := Nat.pow_le_pow_right (by norm_num) hs
    have hsq : 2 ^ (2 * posWtS m) = 2 ^ posWtS m * 2 ^ posWtS m := by
      rw [two_mul, pow_add]
    nlinarith
  have h2s_le : 2 ^ (2 * posWtS m) ≤ 2 ^ posWtQ m := Nat.pow_le_pow_right (by norm_num) h2s
  dsimp [posWtTwistMul]
  omega

/-- `u_m = 2^(posWtS m) + 1` is coprime to `posWtN m = 2^(a_m + b_m) * ℓ_m` (odd and `< ℓ_m`). -/
theorem posWtTwistMul_coprime_posWtN (m : ℕ) :
    Nat.Coprime (posWtTwistMul m) (posWtN m) := by
  have hs := posWtS_ge_4 m
  have hcop2 : Nat.Coprime (posWtTwistMul m) 2 := by
    have h2_dvd : 2 ∣ 2 ^ posWtS m := dvd_pow_self 2 (by omega)
    rcases h2_dvd with ⟨t, ht⟩
    rw [Nat.coprime_two_right, Nat.odd_iff]
    dsimp [posWtTwistMul]; omega
  have hcop_pow : Nat.Coprime (posWtTwistMul m) (2 ^ (posWtA m + posWtB m)) :=
    hcop2.pow_right _
  have hcop_ell : Nat.Coprime (posWtTwistMul m) (posWtEll m) := by
    refine ((posWtEll_prime m).coprime_iff_not_dvd.mpr ?_).symm
    intro hdvd
    have hle := Nat.le_of_dvd (posWtTwistMul_pos m) hdvd
    exact absurd hle (not_le_of_gt (posWtTwistMul_lt_ell m))
  exact hcop_pow.mul_right hcop_ell

/-- Explicit modular inverse of `posWtTwistMul m` modulo `posWtN m`. -/
noncomputable def posWtTwistInv (m : ℕ) : ℕ :=
  haveI : NeZero (posWtN m) := ⟨(posWtBoxData.hN_pos m).ne'⟩
  (((ZMod.unitOfCoprime (posWtTwistMul m) (posWtTwistMul_coprime_posWtN m))⁻¹ :
    (ZMod (posWtN m))ˣ) : ZMod (posWtN m)).val

lemma posWtTwistInv_mul_self (m : ℕ) :
    ((posWtTwistInv m : ZMod (posWtN m)) * (posWtTwistMul m : ZMod (posWtN m))) = 1 ∧
    ((posWtTwistMul m : ZMod (posWtN m)) * (posWtTwistInv m : ZMod (posWtN m))) = 1 := by
  have : NeZero (posWtN m) := ⟨(posWtBoxData.hN_pos m).ne'⟩
  let u := ZMod.unitOfCoprime (posWtTwistMul m) (posWtTwistMul_coprime_posWtN m)
  have hu_cast : (u : ZMod (posWtN m)) = (posWtTwistMul m : ZMod (posWtN m)) :=
    ZMod.coe_unitOfCoprime (posWtTwistMul m) (posWtTwistMul_coprime_posWtN m)
  have hinv_cast : (posWtTwistInv m : ZMod (posWtN m)) = ((u⁻¹ : (ZMod (posWtN m))ˣ) : ZMod (posWtN m)) :=
    ZMod.natCast_zmod_val _
  have h1 : (posWtTwistInv m : ZMod (posWtN m)) * (posWtTwistMul m : ZMod (posWtN m)) = 1 := by
    rw [hinv_cast, ← hu_cast, ← Units.val_mul, inv_mul_cancel, Units.val_one]
  exact ⟨h1, by rw [mul_comm, h1]⟩

/-- Scalar-twist automorphism `x ↦ u_m • x` on `fullSeq 2 posWtN` and its exact inverse. -/
noncomputable def posWtTwistSeqHom (m : ℕ) :
    (MixedSubquotSeq.fullSeq 2 posWtN).carrier m →+
      (MixedSubquotSeq.fullSeq 2 posWtN).carrier m :=
  { toFun := fun x => posWtTwistMul m • x
    map_zero' := nsmul_zero _
    map_add' := fun a b => nsmul_add a b _ }

noncomputable def posWtTwistInvSeqHom (m : ℕ) :
    (MixedSubquotSeq.fullSeq 2 posWtN).carrier m →+
      (MixedSubquotSeq.fullSeq 2 posWtN).carrier m :=
  { toFun := fun x => posWtTwistInv m • x
    map_zero' := nsmul_zero _
    map_add' := fun a b => nsmul_add a b _ }

lemma posWtTwistSeqHom_comp_inv (m : ℕ) :
    (posWtTwistInvSeqHom m).comp (posWtTwistSeqHom m) = AddMonoidHom.id _ ∧
    (posWtTwistSeqHom m).comp (posWtTwistInvSeqHom m) = AddMonoidHom.id _ ∧
    Function.Bijective (posWtTwistSeqHom m) ∧
    Function.Bijective (posWtTwistInvSeqHom m) := by
  have h1 : (posWtTwistInvSeqHom m).comp (posWtTwistSeqHom m) = AddMonoidHom.id _ := by
    apply AddMonoidHom.ext; intro x
    dsimp only [posWtTwistInvSeqHom, posWtTwistSeqHom, AddMonoidHom.comp_apply,
      AddMonoidHom.coe_mk, ZeroHom.coe_mk, AddMonoidHom.id_apply]
    conv_rhs => rw [← (MixedSubquotSeq.fullSeqEquiv 2 posWtN m).apply_symm_apply x]
    conv_lhs => rw [← (MixedSubquotSeq.fullSeqEquiv 2 posWtN m).apply_symm_apply x]
    rw [← map_nsmul (MixedSubquotSeq.fullSeqEquiv 2 posWtN m),
      ← map_nsmul (MixedSubquotSeq.fullSeqEquiv 2 posWtN m)]
    congr 1; funext j
    rw [Pi.smul_apply, Pi.smul_apply, nsmul_eq_mul, nsmul_eq_mul, ← mul_assoc,
      (posWtTwistInv_mul_self m).1, one_mul]
  have h2 : (posWtTwistSeqHom m).comp (posWtTwistInvSeqHom m) = AddMonoidHom.id _ := by
    apply AddMonoidHom.ext; intro x
    dsimp only [posWtTwistInvSeqHom, posWtTwistSeqHom, AddMonoidHom.comp_apply,
      AddMonoidHom.coe_mk, ZeroHom.coe_mk, AddMonoidHom.id_apply]
    conv_rhs => rw [← (MixedSubquotSeq.fullSeqEquiv 2 posWtN m).apply_symm_apply x]
    conv_lhs => rw [← (MixedSubquotSeq.fullSeqEquiv 2 posWtN m).apply_symm_apply x]
    rw [← map_nsmul (MixedSubquotSeq.fullSeqEquiv 2 posWtN m),
      ← map_nsmul (MixedSubquotSeq.fullSeqEquiv 2 posWtN m)]
    congr 1; funext j
    rw [Pi.smul_apply, Pi.smul_apply, nsmul_eq_mul, nsmul_eq_mul, ← mul_assoc,
      (posWtTwistInv_mul_self m).2, one_mul]
  exact ⟨h1, h2,
    ⟨Function.LeftInverse.injective (g := posWtTwistInvSeqHom m) (fun x => DFunLike.congr_fun h1 x),
     Function.RightInverse.surjective (g := posWtTwistInvSeqHom m) (fun x => DFunLike.congr_fun h2 x)⟩,
    ⟨Function.LeftInverse.injective (g := posWtTwistSeqHom m) (fun x => DFunLike.congr_fun h2 x),
     Function.RightInverse.surjective (g := posWtTwistSeqHom m) (fun x => DFunLike.congr_fun h1 x)⟩⟩

/-- Product-twist automorphism `(x, y) ↦ (x, u_m • y)` on `fullSeq (2 + 2 * 1) posWtN` and its inverse. -/
noncomputable def posWtTwistProdSeqHom (m : ℕ) :
    (MixedSubquotSeq.fullSeq (2 + 2 * 1) posWtN).carrier m →+
      (MixedSubquotSeq.fullSeq (2 + 2 * 1) posWtN).carrier m :=
  ((MixedSubquotSeq.fullSeqEquiv (2 + 2 * 1) posWtN m).toAddMonoidHom.comp
    { toFun := fun z k => if k.1 < 2 then z k else posWtTwistMul m • z k
      map_zero' := by funext k; by_cases hk : k.1 < 2 <;> simp only [hk, ↓reduceIte, Pi.zero_apply, nsmul_zero]
      map_add' := fun a b => by
        funext k; by_cases hk : k.1 < 2 <;> simp only [hk, ↓reduceIte, Pi.add_apply, nsmul_add] }).comp
    (MixedSubquotSeq.fullSeqEquiv (2 + 2 * 1) posWtN m).symm.toAddMonoidHom

noncomputable def posWtTwistProdInvSeqHom (m : ℕ) :
    (MixedSubquotSeq.fullSeq (2 + 2 * 1) posWtN).carrier m →+
      (MixedSubquotSeq.fullSeq (2 + 2 * 1) posWtN).carrier m :=
  ((MixedSubquotSeq.fullSeqEquiv (2 + 2 * 1) posWtN m).toAddMonoidHom.comp
    { toFun := fun z k => if k.1 < 2 then z k else posWtTwistInv m • z k
      map_zero' := by funext k; by_cases hk : k.1 < 2 <;> simp only [hk, ↓reduceIte, Pi.zero_apply, nsmul_zero]
      map_add' := fun a b => by
        funext k; by_cases hk : k.1 < 2 <;> simp only [hk, ↓reduceIte, Pi.add_apply, nsmul_add] }).comp
    (MixedSubquotSeq.fullSeqEquiv (2 + 2 * 1) posWtN m).symm.toAddMonoidHom

lemma posWtTwistProdSeqHom_comp_inv (m : ℕ) :
    (posWtTwistProdInvSeqHom m).comp (posWtTwistProdSeqHom m) = AddMonoidHom.id _ ∧
    (posWtTwistProdSeqHom m).comp (posWtTwistProdInvSeqHom m) = AddMonoidHom.id _ ∧
    Function.Bijective (posWtTwistProdSeqHom m) ∧
    Function.Bijective (posWtTwistProdInvSeqHom m) := by
  have h1 : (posWtTwistProdInvSeqHom m).comp (posWtTwistProdSeqHom m) = AddMonoidHom.id _ := by
    apply AddMonoidHom.ext; intro z
    dsimp only [posWtTwistProdInvSeqHom, posWtTwistProdSeqHom, AddMonoidHom.comp_apply,
      AddMonoidHom.coe_mk, ZeroHom.coe_mk, AddMonoidHom.id_apply]
    simp only [AddEquiv.coe_toAddMonoidHom, AddEquiv.symm_apply_apply]
    conv_rhs => rw [← (MixedSubquotSeq.fullSeqEquiv (2 + 2 * 1) posWtN m).apply_symm_apply z]
    congr 1; funext k
    by_cases hk : k.1 < 2
    · simp [hk]
    · simp only [hk, ↓reduceIte, nsmul_eq_mul, ← mul_assoc, (posWtTwistInv_mul_self m).1, one_mul]
  have h2 : (posWtTwistProdSeqHom m).comp (posWtTwistProdInvSeqHom m) = AddMonoidHom.id _ := by
    apply AddMonoidHom.ext; intro z
    dsimp only [posWtTwistProdInvSeqHom, posWtTwistProdSeqHom, AddMonoidHom.comp_apply,
      AddMonoidHom.coe_mk, ZeroHom.coe_mk, AddMonoidHom.id_apply]
    simp only [AddEquiv.coe_toAddMonoidHom, AddEquiv.symm_apply_apply]
    conv_rhs => rw [← (MixedSubquotSeq.fullSeqEquiv (2 + 2 * 1) posWtN m).apply_symm_apply z]
    congr 1; funext k
    by_cases hk : k.1 < 2
    · simp [hk]
    · simp only [hk, ↓reduceIte, nsmul_eq_mul, ← mul_assoc, (posWtTwistInv_mul_self m).2, one_mul]
  exact ⟨h1, h2,
    ⟨Function.LeftInverse.injective (g := posWtTwistProdInvSeqHom m) (fun x => DFunLike.congr_fun h1 x),
     Function.RightInverse.surjective (g := posWtTwistProdInvSeqHom m) (fun x => DFunLike.congr_fun h2 x)⟩,
    ⟨Function.LeftInverse.injective (g := posWtTwistProdSeqHom m) (fun x => DFunLike.congr_fun h2 x),
     Function.RightInverse.surjective (g := posWtTwistProdSeqHom m) (fun x => DFunLike.congr_fun h1 x)⟩⟩

/-- Twisted rank-1 target state `Y = (2^s + 1) • X` on `fullSeq 2 posWtN`. -/
noncomputable def posWtTwistedY :
    posWtBoxData.toWireOrderSystem.State
      (posWtReal.realObj (MixedSubquotSeq.fullSeq 2 posWtN)) :=
  posWtBoxData.toWireOrderSystem.pushforward (posWtReal.realHom posWtTwistSeqHom) posWtP_marker

/-- Twisted rank-1 direct-product state `P = X × Y` on `fullSeq (2 + 2 * 1) posWtN`. -/
noncomputable def posWtTwistedProd :
    posWtBoxData.toWireOrderSystem.State
      (posWtReal.realObj (MixedSubquotSeq.fullSeq (2 + 2 * 1) posWtN)) :=
  posWtBoxData.toWireOrderSystem.pushforward (posWtReal.realHom posWtTwistProdSeqHom) (posWtP_prod 1)

/-- **Exact Finite-Scale Subgroup & Quotient Cardinality Invariance Under the Unit Twist `u_m`:**
At EVERY scale `m` and for EVERY subgroup `H ≤ (Fin 2 → ZMod (posWtN m))`, the twisted box
`Y_m = u_m • B_2(Q_m)` has the EXACT same subgroup-intersection, doubled-intersection, and
quotient-image cardinalities as `X_m = B_2(Q_m)`. -/
theorem posWt_twisted_finite_subgroup_and_quotient_cards (m : ℕ)
    (H : AddSubgroup (Fin 2 → ZMod (posWtN m))) [DecidablePred (· ∈ H)]
    [DecidableEq ((Fin 2 → ZMod (posWtN m)) ⧸ H)] :
    haveI : NeZero (posWtN m) := ⟨(posWtBoxData.hN_pos m).ne'⟩
    let X_m := periodicBox (p := 2) (N := posWtN m) (posWtRadP m)
    let Y_m := X_m.image (fun x => posWtTwistMul m • x)
    (Y_m.filter (· ∈ H)).card = (X_m.filter (· ∈ H)).card ∧
    ((finsetAdd Y_m Y_m).filter (· ∈ H)).card = ((finsetAdd X_m X_m).filter (· ∈ H)).card ∧
    (Y_m.image (QuotientAddGroup.mk' H)).card = (X_m.image (QuotientAddGroup.mk' H)).card := by
  classical
  have : NeZero (posWtN m) := ⟨(posWtBoxData.hN_pos m).ne'⟩
  intro X_m Y_m
  let τ : (Fin 2 → ZMod (posWtN m)) →+ (Fin 2 → ZMod (posWtN m)) :=
    { toFun := fun x => posWtTwistMul m • x
      map_zero' := nsmul_zero _
      map_add' := fun a b => nsmul_add a b _ }
  let τ_inv : (Fin 2 → ZMod (posWtN m)) →+ (Fin 2 → ZMod (posWtN m)) :=
    { toFun := fun x => posWtTwistInv m • x
      map_zero' := nsmul_zero _
      map_add' := fun a b => nsmul_add a b _ }
  have hτ_left : ∀ x, τ_inv (τ x) = x := fun x => by
    funext j
    dsimp only [τ, τ_inv, AddMonoidHom.coe_mk, ZeroHom.coe_mk]
    rw [Pi.smul_apply, Pi.smul_apply, nsmul_eq_mul, nsmul_eq_mul, ← mul_assoc,
      (posWtTwistInv_mul_self m).1, one_mul]
  have hτ_right : ∀ x, τ (τ_inv x) = x := fun x => by
    funext j
    dsimp only [τ, τ_inv, AddMonoidHom.coe_mk, ZeroHom.coe_mk]
    rw [Pi.smul_apply, Pi.smul_apply, nsmul_eq_mul, nsmul_eq_mul, ← mul_assoc,
      (posWtTwistInv_mul_self m).2, one_mul]
  have hτ_inj : Function.Injective τ := Function.LeftInverse.injective hτ_left
  have hH_iff : ∀ x, τ x ∈ H ↔ x ∈ H := fun x =>
    ⟨fun hx => by
      have h1 : τ_inv (τ x) ∈ H := H.nsmul_mem hx (posWtTwistInv m)
      rwa [hτ_left x] at h1,
     fun hx => H.nsmul_mem hx (posWtTwistMul m)⟩
  have hcard1 : (Y_m.filter (· ∈ H)).card = (X_m.filter (· ∈ H)).card := by
    refine (Finset.card_bij (fun x _ => τ x) ?_ (fun _ _ _ _ h => hτ_inj h) ?_).symm
    · intro x hx
      rcases Finset.mem_filter.mp hx with ⟨hxX, hxH⟩
      exact Finset.mem_filter.mpr ⟨Finset.mem_image_of_mem _ hxX, (hH_iff x).mpr hxH⟩
    · intro y hy
      rcases Finset.mem_filter.mp hy with ⟨hyY, hyH⟩
      rcases Finset.mem_image.mp hyY with ⟨x, hxX, rfl⟩
      exact ⟨x, Finset.mem_filter.mpr ⟨hxX, (hH_iff x).mp hyH⟩, rfl⟩
  have h2Y : finsetAdd Y_m Y_m = (finsetAdd X_m X_m).image τ := by
    ext z
    dsimp only [Y_m]
    simp only [mem_finsetAdd, Finset.mem_image]
    constructor
    · rintro ⟨_, ⟨a, ha, rfl⟩, _, ⟨b, hb, rfl⟩, rfl⟩
      exact ⟨a + b, ⟨a, ha, b, hb, rfl⟩, map_add τ a b⟩
    · rintro ⟨_, ⟨a, ha, b, hb, rfl⟩, rfl⟩
      exact ⟨τ a, ⟨a, ha, rfl⟩, τ b, ⟨b, hb, rfl⟩, (map_add τ a b).symm⟩
  have hcard2 : ((finsetAdd Y_m Y_m).filter (· ∈ H)).card = ((finsetAdd X_m X_m).filter (· ∈ H)).card := by
    rw [h2Y]
    refine (Finset.card_bij (fun x _ => τ x) ?_ (fun _ _ _ _ h => hτ_inj h) ?_).symm
    · intro x hx
      rcases Finset.mem_filter.mp hx with ⟨hx2, hxH⟩
      exact Finset.mem_filter.mpr ⟨Finset.mem_image_of_mem _ hx2, (hH_iff x).mpr hxH⟩
    · intro y hy
      rcases Finset.mem_filter.mp hy with ⟨hy2, hyH⟩
      rcases Finset.mem_image.mp hy2 with ⟨x, hx2, rfl⟩
      exact ⟨x, Finset.mem_filter.mpr ⟨hx2, (hH_iff x).mp hyH⟩, rfl⟩
  have hcard3 : (Y_m.image (QuotientAddGroup.mk' H)).card = (X_m.image (QuotientAddGroup.mk' H)).card := by
    let τ_Q : ((Fin 2 → ZMod (posWtN m)) ⧸ H) →+ ((Fin 2 → ZMod (posWtN m)) ⧸ H) :=
      QuotientAddGroup.map H H τ (fun x hx => (hH_iff x).mpr hx)
    let τ_Q_inv : ((Fin 2 → ZMod (posWtN m)) ⧸ H) →+ ((Fin 2 → ZMod (posWtN m)) ⧸ H) :=
      QuotientAddGroup.map H H τ_inv (fun x hx => by
        have h : τ (τ_inv x) ∈ H := by rwa [hτ_right x]
        exact (hH_iff _).mp h)
    have hQ_inj : Function.Injective τ_Q := Function.LeftInverse.injective (g := τ_Q_inv) fun q => by
      induction q using QuotientAddGroup.induction_on with | H x =>
      change QuotientAddGroup.mk' H (τ_inv (τ x)) = QuotientAddGroup.mk' H x
      rw [hτ_left x]
    have himg_Q : Y_m.image (QuotientAddGroup.mk' H) = (X_m.image (QuotientAddGroup.mk' H)).image τ_Q := by
      ext q
      dsimp only [Y_m]
      simp only [Finset.mem_image]
      constructor
      · rintro ⟨_, ⟨x, hxX, rfl⟩, rfl⟩
        exact ⟨QuotientAddGroup.mk' H x, ⟨x, hxX, rfl⟩, rfl⟩
      · rintro ⟨_, ⟨x, hxX, rfl⟩, rfl⟩
        exact ⟨τ x, ⟨x, hxX, rfl⟩, rfl⟩
    rw [himg_Q, Finset.card_image_of_injective _ hQ_inj]
  exact ⟨hcard1, hcard2, hcard3⟩

/-- **Exact Limiting Subgroup & Quotient Invariance (`∀ H`, Including `D_L`-Coldness & `D_L`-Hotness):**
In `posWtBoxData.toWireOrderSystem`, for EVERY subgroup sequence `H : ∀ m, AddSubgroup (Fin 2 → ZMod (posWtN m))`
(in particular every binary subgroup `mixedLowBinSub` `D_L` and `mixedFullBinSub`), `posWtTwistedY`
has the EXACT same restriction size, quotient pushforward size, coldness, and hotness as `posWtP_marker`! -/
theorem posWt_twisted_limiting_subgroup_and_quotient_invariance
    (H : ∀ m, AddSubgroup (Fin 2 → ZMod (posWtN m))) :
    let W := posWtBoxData.toWireOrderSystem
    let G2 := MixedSubquotSeq.fullSeq 2 posWtN
    W.size (W.restrict (posWtReal.realHom (G2.subIncl H (fun _ => bot_le) (fun _ => le_top)))
      posWtTwistedY) =
      W.size (W.restrict (posWtReal.realHom (G2.subIncl H (fun _ => bot_le) (fun _ => le_top)))
        posWtP_marker) ∧
    W.size (W.pushforward (posWtReal.realHom (G2.quotMk H (fun _ => bot_le) (fun _ => le_top)))
      posWtTwistedY) =
      W.size (W.pushforward (posWtReal.realHom (G2.quotMk H (fun _ => bot_le) (fun _ => le_top)))
        posWtP_marker) ∧
    (W.restrict (posWtReal.realHom (G2.subIncl H (fun _ => bot_le) (fun _ => le_top)))
      posWtTwistedY = W.cold _ ↔
     W.restrict (posWtReal.realHom (G2.subIncl H (fun _ => bot_le) (fun _ => le_top)))
      posWtP_marker = W.cold _) ∧
    (W.pushforward (posWtReal.realHom (G2.quotMk H (fun _ => bot_le) (fun _ => le_top)))
      posWtTwistedY = W.hot _ ↔
     W.pushforward (posWtReal.realHom (G2.quotMk H (fun _ => bot_le) (fun _ => le_top)))
      posWtP_marker = W.hot _) := by
  intro W G2
  let H_seq := G2.subSeq H (fun _ => bot_le) (fun _ => le_top)
  let Q_seq := G2.quotSeq H (fun _ => bot_le) (fun _ => le_top)
  let τH : ∀ m, H_seq.carrier m →+ H_seq.carrier m := fun m =>
    { toFun := fun x => posWtTwistMul m • x
      map_zero' := nsmul_zero _
      map_add' := fun a b => nsmul_add a b _ }
  let τH_inv : ∀ m, H_seq.carrier m →+ H_seq.carrier m := fun m =>
    { toFun := fun x => posWtTwistInv m • x
      map_zero' := nsmul_zero _
      map_add' := fun a b => nsmul_add a b _ }
  let τQ : ∀ m, Q_seq.carrier m →+ Q_seq.carrier m := fun m =>
    { toFun := fun x => posWtTwistMul m • x
      map_zero' := nsmul_zero _
      map_add' := fun a b => nsmul_add a b _ }
  let τQ_inv : ∀ m, Q_seq.carrier m →+ Q_seq.carrier m := fun m =>
    { toFun := fun x => posWtTwistInv m • x
      map_zero' := nsmul_zero _
      map_add' := fun a b => nsmul_add a b _ }
  have hsmul_inv_sub : ∀ (m : ℕ) (S : MixedSubquotSeq posWtN) (x : S.carrier m),
      posWtTwistInv m • (posWtTwistMul m • x) = x ∧
      posWtTwistMul m • (posWtTwistInv m • x) = x := fun m S x => by
    induction x using QuotientAddGroup.induction_on with | H y =>
    constructor
    · change QuotientAddGroup.mk' _ (posWtTwistInv m • (posWtTwistMul m • y)) = QuotientAddGroup.mk' _ y
      congr 1; apply Subtype.ext; funext j
      rw [AddSubgroup.coe_nsmul, AddSubgroup.coe_nsmul, Pi.smul_apply, Pi.smul_apply,
        nsmul_eq_mul, nsmul_eq_mul, ← mul_assoc, (posWtTwistInv_mul_self m).1, one_mul]
    · change QuotientAddGroup.mk' _ (posWtTwistMul m • (posWtTwistInv m • y)) = QuotientAddGroup.mk' _ y
      congr 1; apply Subtype.ext; funext j
      rw [AddSubgroup.coe_nsmul, AddSubgroup.coe_nsmul, Pi.smul_apply, Pi.smul_apply,
        nsmul_eq_mul, nsmul_eq_mul, ← mul_assoc, (posWtTwistInv_mul_self m).2, one_mul]
  have hτH_left : ∀ m, (τH_inv m).comp (τH m) = AddMonoidHom.id _ := fun m =>
    AddMonoidHom.ext fun x => (hsmul_inv_sub m H_seq x).1
  have hτH_right : ∀ m, (τH m).comp (τH_inv m) = AddMonoidHom.id _ := fun m =>
    AddMonoidHom.ext fun x => (hsmul_inv_sub m H_seq x).2
  have hτQ_left : ∀ m, (τQ_inv m).comp (τQ m) = AddMonoidHom.id _ := fun m =>
    AddMonoidHom.ext fun x => (hsmul_inv_sub m Q_seq x).1
  have hτQ_right : ∀ m, (τQ m).comp (τQ_inv m) = AddMonoidHom.id _ := fun m =>
    AddMonoidHom.ext fun x => (hsmul_inv_sub m Q_seq x).2
  let iH := posWtReal.realHom (G2.subIncl H (fun _ => bot_le) (fun _ => le_top))
  let qH := posWtReal.realHom (G2.quotMk H (fun _ => bot_le) (fun _ => le_top))
  let τ := posWtReal.realHom posWtTwistSeqHom
  let τ_inv := posWtReal.realHom posWtTwistInvSeqHom
  let fH := posWtReal.realHom τH
  let fH_inv := posWtReal.realHom τH_inv
  let fQ := posWtReal.realHom τQ
  let fQ_inv := posWtReal.realHom τQ_inv
  have hiH_inj : W.IsInj iH :=
    posWtReal.realHom_inj _ ⟨0, fun m _ => G2.subIncl_injective H _ _ m⟩
  have hqH_surj : W.IsSurj qH :=
    posWtReal.realHom_surj _ ⟨0, fun m _ => G2.quotMk_surjective H _ _ m⟩
  have hτ_surj : W.IsSurj τ :=
    posWtReal.realHom_surj _ ⟨0, fun m _ => (posWtTwistSeqHom_comp_inv m).2.2.1.2⟩
  have hfH_surj : W.IsSurj fH :=
    posWtReal.realHom_surj _ ⟨0, fun m _ =>
      Function.RightInverse.surjective (g := τH_inv m) (fun x => DFunLike.congr_fun (hτH_right m) x)⟩
  have hfH_inv_surj : W.IsSurj fH_inv :=
    posWtReal.realHom_surj _ ⟨0, fun m _ =>
      Function.RightInverse.surjective (g := τH m) (fun x => DFunLike.congr_fun (hτH_left m) x)⟩
  have hfQ_surj : W.IsSurj fQ :=
    posWtReal.realHom_surj _ ⟨0, fun m _ =>
      Function.RightInverse.surjective (g := τQ_inv m) (fun x => DFunLike.congr_fun (hτQ_right m) x)⟩
  have hfQ_inv_surj : W.IsSurj fQ_inv :=
    posWtReal.realHom_surj _ ⟨0, fun m _ =>
      Function.RightInverse.surjective (g := τQ m) (fun x => DFunLike.congr_fun (hτQ_left m) x)⟩
  have hid_H : W.IsSurj (W.idHom (posWtReal.realObj H_seq)) := by
    rw [← posWtReal.realHom_id]; exact posWtReal.realHom_surj _ ⟨0, fun _ _ => Function.surjective_id⟩
  have hid_Q : W.IsSurj (W.idHom (posWtReal.realObj Q_seq)) := by
    rw [← posWtReal.realHom_id]; exact posWtReal.realHom_surj _ ⟨0, fun _ _ => Function.surjective_id⟩
  -- 1. Subgroup restriction: `pushforward fH (restrict iH X) = restrict iH Y`
  have hcomm_H : W.compHom iH fH = W.compHom τ iH := by
    rw [← posWtReal.realHom_comp, ← posWtReal.realHom_comp]
    refine posWtReal.realHom_eventual_eq _ _ ⟨0, fun m _ => AddMonoidHom.ext fun x => ?_⟩
    exact map_nsmul (G2.subIncl H (fun _ => bot_le) (fun _ => le_top) m) (posWtTwistMul m) x
  have hcomm_H_inv : W.compHom iH fH_inv = W.compHom τ_inv iH := by
    rw [← posWtReal.realHom_comp, ← posWtReal.realHom_comp]
    refine posWtReal.realHom_eventual_eq _ _ ⟨0, fun m _ => AddMonoidHom.ext fun x => ?_⟩
    exact map_nsmul (G2.subIncl H (fun _ => bot_le) (fun _ => le_top) m) (posWtTwistInv m) x
  have hτ_inv_τ : W.compHom τ_inv τ = W.idHom _ := by
    rw [← posWtReal.realHom_comp, ← posWtReal.realHom_id]
    exact posWtReal.realHom_eventual_eq _ _ ⟨0, fun m _ => (posWtTwistSeqHom_comp_inv m).1⟩
  have hfH_inv_fH : W.compHom fH_inv fH = W.idHom _ := by
    rw [← posWtReal.realHom_comp, ← posWtReal.realHom_id]
    exact posWtReal.realHom_eventual_eq _ _ ⟨0, fun m _ => hτH_left m⟩
  have hfH_fH_inv : W.compHom fH fH_inv = W.idHom _ := by
    rw [← posWtReal.realHom_comp, ← posWtReal.realHom_id]
    exact posWtReal.realHom_eventual_eq _ _ ⟨0, fun m _ => hτH_right m⟩
  have hres_le1 : W.le (W.pushforward fH (W.restrict iH posWtP_marker)) (W.restrict iH posWtTwistedY) := by
    apply (W.arrow_iff_pushforward_le fH hfH_surj _ _).mp
    rw [W.arrow_restrict_iff iH hiH_inj, hcomm_H]
    exact W.arrow_comp (W.arrow_restrict_incl iH hiH_inj posWtP_marker)
      (W.arrow_pushforward_proj τ hτ_surj posWtP_marker)
  have hres_le2 : W.le (W.pushforward fH_inv (W.restrict iH posWtTwistedY)) (W.restrict iH posWtP_marker) := by
    apply (W.arrow_iff_pushforward_le fH_inv hfH_inv_surj _ _).mp
    rw [W.arrow_restrict_iff iH hiH_inj, hcomm_H_inv]
    have hτ_inv_arr : W.Arrow τ_inv posWtTwistedY posWtP_marker :=
      W.arrow_quot_descend τ hτ_surj τ_inv posWtP_marker posWtP_marker
        (by rw [hτ_inv_τ]; exact W.arrow_of_le (W.le_refl _))
    exact W.arrow_comp (W.arrow_restrict_incl iH hiH_inj posWtTwistedY) hτ_inv_arr
  have hres_sz : W.size (W.restrict iH posWtTwistedY) = W.size (W.restrict iH posWtP_marker) := by
    have h1 : W.size (W.restrict iH posWtP_marker) ≤ W.size (W.restrict iH posWtTwistedY) := by
      rw [← wire_pushforward_iso_size W fH fH_inv hfH_surj hfH_inv_surj hid_H hfH_inv_fH]
      exact W.size_mono hres_le1
    have h2 : W.size (W.restrict iH posWtTwistedY) ≤ W.size (W.restrict iH posWtP_marker) := by
      rw [← wire_pushforward_iso_size W fH_inv fH hfH_inv_surj hfH_surj hid_H hfH_fH_inv]
      exact W.size_mono hres_le2
    exact le_antisymm h2 h1
  -- 2. Quotient pushforward: `pushforward qH Y = pushforward fQ (pushforward qH X)`
  have hcomm_Q : W.compHom qH τ = W.compHom fQ qH := by
    rw [← posWtReal.realHom_comp, ← posWtReal.realHom_comp]
    refine posWtReal.realHom_eventual_eq _ _ ⟨0, fun m _ => AddMonoidHom.ext fun x => ?_⟩
    exact map_nsmul (G2.quotMk H (fun _ => bot_le) (fun _ => le_top) m) (posWtTwistMul m) x
  have hfQ_inv_fQ : W.compHom fQ_inv fQ = W.idHom _ := by
    rw [← posWtReal.realHom_comp, ← posWtReal.realHom_id]
    exact posWtReal.realHom_eventual_eq _ _ ⟨0, fun m _ => hτQ_left m⟩
  have hquot_eq : W.pushforward qH posWtTwistedY = W.pushforward fQ (W.pushforward qH posWtP_marker) := by
    apply W.le_antisymm
    · refine (W.arrow_iff_pushforward_le qH hqH_surj _ _).mp ?_
      refine W.arrow_quot_descend τ hτ_surj qH posWtP_marker _ ?_
      rw [hcomm_Q]
      exact W.arrow_comp (W.arrow_pushforward_proj qH hqH_surj posWtP_marker)
        (W.arrow_pushforward_proj fQ hfQ_surj _)
    · refine (W.arrow_iff_pushforward_le fQ hfQ_surj _ _).mp ?_
      refine W.arrow_quot_descend qH hqH_surj fQ posWtP_marker _ ?_
      rw [← hcomm_Q]
      exact W.arrow_comp (W.arrow_pushforward_proj τ hτ_surj posWtP_marker)
        (W.arrow_pushforward_proj qH hqH_surj posWtTwistedY)
  have hquot_sz : W.size (W.pushforward qH posWtTwistedY) = W.size (W.pushforward qH posWtP_marker) := by
    rw [hquot_eq]
    exact wire_pushforward_iso_size W fQ fQ_inv hfQ_surj hfQ_inv_surj hid_Q hfQ_inv_fQ _
  have hcold_iff : W.restrict iH posWtTwistedY = W.cold _ ↔ W.restrict iH posWtP_marker = W.cold _ := by
    constructor
    · intro h
      have h0 : W.size (W.restrict iH posWtP_marker) = 0 := by rw [← hres_sz, h, W.size_cold]
      exact (W.eq_of_le_of_size_eq (W.cold_le _) (by rw [W.size_cold, h0])).symm
    · intro h
      have h0 : W.size (W.restrict iH posWtTwistedY) = 0 := by rw [hres_sz, h, W.size_cold]
      exact (W.eq_of_le_of_size_eq (W.cold_le _) (by rw [W.size_cold, h0])).symm
  have hhot_iff : W.pushforward qH posWtTwistedY = W.hot _ ↔ W.pushforward qH posWtP_marker = W.hot _ := by
    constructor
    · intro h
      have hh : W.size (W.pushforward qH posWtP_marker) = W.logCard (posWtReal.realObj Q_seq) := by
        rw [← hquot_sz, h, W.size_hot]
      exact W.eq_of_le_of_size_eq (W.le_hot _) (by rw [hh, W.size_hot])
    · intro h
      have hh : W.size (W.pushforward qH posWtTwistedY) = W.logCard (posWtReal.realObj Q_seq) := by
        rw [hquot_sz, h, W.size_hot]
      exact W.eq_of_le_of_size_eq (W.le_hot _) (by rw [hh, W.size_hot])
  exact ⟨hres_sz, hquot_sz, hcold_iff, hhot_iff⟩

/-- **Twisted Product Sizes & Coordinate Projections (`size P = 14 = 7 + 7`):**
Proves `W.size posWtTwistedY = 7`, `W.size posWtTwistedProd = 14 = 7 + 7`, both projections
`colFst : P → X` and `colSnd : P → Y`, and all product-state identities. -/
theorem posWt_twisted_prod_size_and_projections :
    let W := posWtBoxData.toWireOrderSystem
    W.size posWtTwistedY = 7 ∧
    W.size posWtTwistedProd = 14 ∧
    W.size posWtP_marker + W.size posWtTwistedY = W.size posWtTwistedProd ∧
    W.Arrow (posWtReal.realHom (colFstSeqHom (n := 1) (NSeq := posWtN)))
      posWtTwistedProd posWtP_marker ∧
    W.Arrow (posWtReal.realHom (colSndSeqHom (n := 1) (NSeq := posWtN)))
      posWtTwistedProd posWtTwistedY ∧
    W.restrict (posWtReal.realHom (colInlSeqHom (n := 1) (NSeq := posWtN)))
      posWtTwistedProd = posWtP_marker ∧
    W.pushforward (posWtReal.realHom (colSndSeqHom (n := 1) (NSeq := posWtN)))
      posWtTwistedProd = posWtTwistedY ∧
    W.Arrow (posWtReal.realHom (colInlSeqHom (n := 1) (NSeq := posWtN)))
      posWtP_marker posWtTwistedProd := by
  intro W
  let τ := posWtReal.realHom posWtTwistSeqHom
  let τ_inv := posWtReal.realHom posWtTwistInvSeqHom
  let τP := posWtReal.realHom posWtTwistProdSeqHom
  let τP_inv := posWtReal.realHom posWtTwistProdInvSeqHom
  have hτ_surj : W.IsSurj τ :=
    posWtReal.realHom_surj _ ⟨0, fun m _ => (posWtTwistSeqHom_comp_inv m).2.2.1.2⟩
  have hτ_inv_surj : W.IsSurj τ_inv :=
    posWtReal.realHom_surj _ ⟨0, fun m _ => (posWtTwistSeqHom_comp_inv m).2.2.2.2⟩
  have hτP_surj : W.IsSurj τP :=
    posWtReal.realHom_surj _ ⟨0, fun m _ => (posWtTwistProdSeqHom_comp_inv m).2.2.1.2⟩
  have hτP_inv_surj : W.IsSurj τP_inv :=
    posWtReal.realHom_surj _ ⟨0, fun m _ => (posWtTwistProdSeqHom_comp_inv m).2.2.2.2⟩
  have hid2 : W.IsSurj (W.idHom (posWtReal.realObj (MixedSubquotSeq.fullSeq 2 posWtN))) := by
    rw [← posWtReal.realHom_id]; exact posWtReal.realHom_surj _ ⟨0, fun _ _ => Function.surjective_id⟩
  have hid4 : W.IsSurj (W.idHom (posWtReal.realObj (MixedSubquotSeq.fullSeq (2 + 2 * 1) posWtN))) := by
    rw [← posWtReal.realHom_id]; exact posWtReal.realHom_surj _ ⟨0, fun _ _ => Function.surjective_id⟩
  have hτ_comp : W.compHom τ_inv τ = W.idHom _ := by
    rw [← posWtReal.realHom_comp, ← posWtReal.realHom_id]
    exact posWtReal.realHom_eventual_eq _ _ ⟨0, fun m _ => (posWtTwistSeqHom_comp_inv m).1⟩
  have hτP_comp : W.compHom τP_inv τP = W.idHom _ := by
    rw [← posWtReal.realHom_comp, ← posWtReal.realHom_id]
    exact posWtReal.realHom_eventual_eq _ _ ⟨0, fun m _ => (posWtTwistProdSeqHom_comp_inv m).1⟩
  have h5 := posWt_five_mixed_sizes_and_order 1
  have hprod1 := posWt_prod_size_and_biproduct_arrows 1
  have hY_sz : W.size posWtTwistedY = 7 := by
    rw [posWtTwistedY, wire_pushforward_iso_size W τ τ_inv hτ_surj hτ_inv_surj hid2 hτ_comp, h5.1]
  have hP_sz : W.size posWtTwistedProd = 14 := by
    rw [posWtTwistedProd, wire_pushforward_iso_size W τP τP_inv hτP_surj hτP_inv_surj hid4 hτP_comp,
      hprod1.1]
    norm_num
  have hadd : W.size posWtP_marker + W.size posWtTwistedY = W.size posWtTwistedProd := by
    rw [h5.1, hY_sz, hP_sz]; norm_num
  have hfst : W.Arrow (posWtReal.realHom (colFstSeqHom (n := 1) (NSeq := posWtN)))
      posWtTwistedProd posWtP_marker := by
    refine W.arrow_quot_descend τP hτP_surj _ (posWtP_prod 1) posWtP_marker ?_
    have heq : W.compHom (posWtReal.realHom (colFstSeqHom (n := 1) (NSeq := posWtN))) τP =
        posWtReal.realHom (colFstSeqHom (n := 1) (NSeq := posWtN)) := by
      rw [← posWtReal.realHom_comp]
      refine posWtReal.realHom_eventual_eq _ _ ⟨0, fun m _ => AddMonoidHom.ext fun z => ?_⟩
      dsimp only [colFstSeqHom, posWtTwistProdSeqHom, AddMonoidHom.comp_apply,
        AddMonoidHom.coe_mk, ZeroHom.coe_mk]
      simp only [AddEquiv.coe_toAddMonoidHom, AddEquiv.symm_apply_apply]
      congr 1; funext j; simp [j.2]
    rw [heq]
    exact hprod1.2.2.2.1
  have hsnd : W.Arrow (posWtReal.realHom (colSndSeqHom (n := 1) (NSeq := posWtN)))
      posWtTwistedProd posWtTwistedY := by
    refine W.arrow_quot_descend τP hτP_surj _ (posWtP_prod 1) posWtTwistedY ?_
    have heq : W.compHom (posWtReal.realHom (colSndSeqHom (n := 1) (NSeq := posWtN))) τP =
        W.compHom τ (posWtReal.realHom (colSndSeqHom (n := 1) (NSeq := posWtN))) := by
      rw [← posWtReal.realHom_comp, ← posWtReal.realHom_comp]
      refine posWtReal.realHom_eventual_eq _ _ ⟨0, fun m _ => AddMonoidHom.ext fun z => ?_⟩
      dsimp only [colSndSeqHom, posWtTwistProdSeqHom, posWtTwistSeqHom, AddMonoidHom.comp_apply,
        AddMonoidHom.coe_mk, ZeroHom.coe_mk]
      simp only [AddEquiv.coe_toAddMonoidHom, AddEquiv.symm_apply_apply]
      rw [← map_nsmul (MixedSubquotSeq.fullSeqEquiv (2 * 1) posWtN m)]
      congr 1; funext i
      have hnot : ¬ (2 + i.1 < 2) := by omega
      simp [hnot]
    rw [heq]
    exact W.arrow_comp hprod1.2.2.2.2.1 (W.arrow_pushforward_proj τ hτ_surj posWtP_marker)
  have hids := col_product_state_identities posWtReal posWtP_marker posWtTwistedY posWtTwistedProd
    hfst hsnd hadd.le
  exact ⟨hY_sz, hP_sz, hadd, hfst, hsnd, hids.1, hids.2.1, hids.2.2.2⟩

private lemma torusCoordDist_intCast_zero_of_lt_half {N : ℕ} [NeZero N] {z : ℤ}
    (hz : z.natAbs < N / 2) :
    torusCoordDist (z : ZMod N) 0 = z.natAbs := by
  have hnat : ∀ k : ℕ, k < N / 2 → torusCoordDist (k : ZMod N) 0 = k := fun k hk => by
    unfold torusCoordDist
    rw [sub_zero, zero_sub, ZMod.val_natCast, Nat.mod_eq_of_lt (by omega)]
    by_cases hk0 : k = 0
    · subst hk0; simp
    · have hne : (k : ZMod N) ≠ 0 := by
        intro h0
        have hv : ((k : ZMod N)).val = 0 := by rw [h0, ZMod.val_zero]
        rw [ZMod.val_natCast, Nat.mod_eq_of_lt (by omega)] at hv
        exact hk0 hv
      simp only [ZMod.neg_val, hne, ↓reduceIte, ZMod.val_natCast]
      rw [Nat.mod_eq_of_lt (by omega : k < N)]
      omega
  rcases le_or_gt 0 z with hnn | hneg
  · lift z to ℕ using hnn
    simpa using hnat z hz
  · have hpos : 0 ≤ -z := by omega
    have hrew := torusCoordDist_neg_zero (z : ZMod N)
    rw [← Int.cast_neg] at hrew
    rw [← hrew]
    have hnatAbs : (-z).natAbs = z.natAbs := Int.natAbs_neg z
    lift (-z) to ℕ using hpos with k hk
    have hk_lt : k < N / 2 := by omega
    have hk_eq : k = z.natAbs := by omega
    rw [← hk_eq, Int.cast_natCast]
    exact hnat k hk_lt

private lemma torusCoordDist_nsmul_eq_of_lt_half {u R N : ℕ} [NeZero N]
    (hprod : u * R < N / 2) {a : ZMod N} (ha : torusCoordDist a 0 ≤ R) :
    torusCoordDist (u • a) 0 = u * torusCoordDist a 0 := by
  set c : ℤ := centeredLift a
  have hc_cast : (c : ZMod N) = a := centeredLift_cast_self a
  have hc_abs : c.natAbs = torusCoordDist a 0 := centeredLift_natAbs a
  have hcast : (((u : ℤ) * c : ℤ) : ZMod N) = u • a := by
    rw [Int.cast_mul, Int.cast_natCast, hc_cast, nsmul_eq_mul]
  have hlt : ((u : ℤ) * c).natAbs < N / 2 := by
    rw [Int.natAbs_mul, Int.natAbs_natCast, hc_abs]
    exact lt_of_le_of_lt (Nat.mul_le_mul_left u ha) hprod
  rw [← hcast, torusCoordDist_intCast_zero_of_lt_half hlt, Int.natAbs_mul, Int.natAbs_natCast, hc_abs]

private lemma posWtTwistMul_mul_two_radP_lt_half_N (m : ℕ) :
    posWtTwistMul m * (2 * posWtRadP m) < posWtN m / 2 := by
  have hs := posWtS_le_posWtB m
  have ha := posWtA_ge_24 m
  have hu_le : posWtTwistMul m ≤ 2 ^ (posWtS m + 1) := by
    dsimp [posWtTwistMul]
    have h1 : 1 ≤ 2 ^ posWtS m := Nat.one_le_two_pow
    rw [pow_succ]; omega
  have hmul : 2 ^ (posWtS m + 1) * (2 * posWtRadP m) = 2 ^ (posWtB m + 2) * posWtEll m := by
    dsimp [posWtRadP]
    have h1 : 2 ^ (posWtS m + 1) * (2 * (2 ^ (posWtB m - posWtS m) * posWtEll m)) =
        (2 ^ (posWtS m + 1) * 2 ^ 1 * 2 ^ (posWtB m - posWtS m)) * posWtEll m := by ring
    rw [h1, ← pow_add, ← pow_add]
    congr 2; omega
  have h1 : posWtTwistMul m * (2 * posWtRadP m) ≤ 2 ^ (posWtB m + 2) * posWtEll m :=
    (Nat.mul_le_mul_right _ hu_le).trans_eq hmul
  have h2 : 4 * (2 ^ (posWtB m + 2) * posWtEll m) ≤ posWtN m := by
    dsimp [posWtN]
    have hpow : 4 * 2 ^ (posWtB m + 2) ≤ 2 ^ (posWtA m + posWtB m) := by
      have : 4 * 2 ^ (posWtB m + 2) = 2 ^ (posWtB m + 4) := by
        calc 4 * 2 ^ (posWtB m + 2) = 2 ^ 2 * 2 ^ (posWtB m + 2) := by norm_num
          _ = 2 ^ (2 + (posWtB m + 2)) := (pow_add 2 _ _).symm
          _ = 2 ^ (posWtB m + 4) := by congr 1; omega
      rw [this]
      exact Nat.pow_le_pow_right (by norm_num) (by omega)
    calc 4 * (2 ^ (posWtB m + 2) * posWtEll m)
        = (4 * 2 ^ (posWtB m + 2)) * posWtEll m := by ring
      _ ≤ 2 ^ (posWtA m + posWtB m) * posWtEll m := Nat.mul_le_mul_right _ hpow
  have hpos : 0 < 2 ^ (posWtB m + 2) * posWtEll m :=
    Nat.mul_pos (Nat.pow_pos Nat.zero_lt_two) (posWtEll_pos m)
  omega

/-- Auxiliary diagonal-twist inclusion `b ↦ (u_m • b, b)` on `fullSeq 2 →+ fullSeq 4`. -/
noncomputable def posWtDiagTwistInclSeqHom (m : ℕ) :
    (MixedSubquotSeq.fullSeq 2 posWtN).carrier m →+
      (MixedSubquotSeq.fullSeq (2 + 2 * 1) posWtN).carrier m :=
  ((MixedSubquotSeq.fullSeqEquiv (2 + 2 * 1) posWtN m).toAddMonoidHom.comp
    { toFun := fun b k => if h : k.1 < 2 then posWtTwistMul m • b ⟨k.1, h⟩ else b ⟨k.1 - 2, by omega⟩
      map_zero' := by funext k; by_cases hk : k.1 < 2 <;> simp only [hk, ↓reduceDIte, Pi.zero_apply, nsmul_zero]
      map_add' := fun a c => by
        funext k; by_cases hk : k.1 < 2 <;> simp only [hk, ↓reduceDIte, Pi.add_apply, nsmul_add] }).comp
    (MixedSubquotSeq.fullSeqEquiv 2 posWtN m).symm.toAddMonoidHom

private lemma posWtDiagTwistIncl_identities (m : ℕ) :
    (posWtTwistProdSeqHom m).comp (posWtDiagTwistInclSeqHom m) =
      (colGraphInclSeqHom (n := 1) (NSeq := posWtN) (fun _ _ => (1 : ℤ)) m).comp
        (posWtTwistSeqHom m) ∧
    (colSndSeqHom (n := 1) (NSeq := posWtN) m).comp (posWtDiagTwistInclSeqHom m) =
      AddMonoidHom.id _ ∧
    Function.Injective (posWtDiagTwistInclSeqHom m) := by
  have h1 : (posWtTwistProdSeqHom m).comp (posWtDiagTwistInclSeqHom m) =
      (colGraphInclSeqHom (n := 1) (NSeq := posWtN) (fun _ _ => (1 : ℤ)) m).comp
        (posWtTwistSeqHom m) := by
    apply AddMonoidHom.ext; intro z
    dsimp only [posWtTwistProdSeqHom, posWtDiagTwistInclSeqHom, colGraphInclSeqHom,
      colGraphShearSeqHom, colInlSeqHom, posWtTwistSeqHom, AddMonoidHom.comp_apply,
      AddMonoidHom.coe_mk, ZeroHom.coe_mk]
    simp only [AddEquiv.coe_toAddMonoidHom, AddEquiv.symm_apply_apply]
    have hnsm : (MixedSubquotSeq.fullSeqEquiv 2 posWtN m).symm (posWtTwistMul m • z) =
        posWtTwistMul m • (MixedSubquotSeq.fullSeqEquiv 2 posWtN m).symm z :=
      map_nsmul (MixedSubquotSeq.fullSeqEquiv 2 posWtN m).symm _ z
    rw [hnsm]
    congr 1; funext k
    by_cases hk : k.1 < 2
    · simp only [hk, ↓reduceDIte, ↓reduceIte, Pi.smul_apply]
    · by_cases h1 : k.1 - 2 < 1
      · have hk2 : k.1 = 2 := by omega
        have hk20 : k.1 - 2 = 0 := by omega
        simp only [hk, h1, ↓reduceDIte, ↓reduceIte, zero_add, Int.cast_one, one_mul, Pi.smul_apply]
        have h0 : (0 : ℕ) < 2 := by omega
        simp only [h0, ↓reduceDIte, hk20]
      · have hk3 : k.1 = 3 := by omega
        have hk31 : k.1 - 2 = 1 := by omega
        simp only [hk, h1, ↓reduceDIte, ↓reduceIte, zero_add, Int.cast_one, one_mul, Pi.smul_apply]
        have h01 : (1 : ℕ) < 2 := by omega
        simp only [h01, ↓reduceDIte, hk31]
  have h2 : (colSndSeqHom (n := 1) (NSeq := posWtN) m).comp (posWtDiagTwistInclSeqHom m) =
      AddMonoidHom.id _ := by
    apply AddMonoidHom.ext; intro z
    dsimp only [colSndSeqHom, posWtDiagTwistInclSeqHom, AddMonoidHom.comp_apply,
      AddMonoidHom.coe_mk, ZeroHom.coe_mk, AddMonoidHom.id_apply]
    simp only [AddEquiv.coe_toAddMonoidHom, AddEquiv.symm_apply_apply]
    conv_rhs => rw [← (MixedSubquotSeq.fullSeqEquiv 2 posWtN m).apply_symm_apply z]
    congr 1; funext i
    have hnot : ¬ (2 + i.1 < 2) := by omega
    simp [hnot]
  exact ⟨h1, h2, Function.LeftInverse.injective (g := colSndSeqHom (n := 1) (NSeq := posWtN) m)
    (fun x => DFunLike.congr_fun h2 x)⟩

/-- **Formal Rank-1 Twisted-Product Separation (`size R_1 = 6 < 7`, `size J_{-1} = 8 > 7`, No Arrow `X → Y`):**
Although `Y = (2^s + 1) • X` matches `X` on EVERY subgroup intersection and EVERY quotient image
and `P = X × Y` has additive size `14 = 7 + 7` with both projections `colFst : P → X`,
`colSnd : P → Y`, the diagonal-graph restriction `restrict (colGraphIncl 1) P` has exact size
`6 < 7` (dual graph quotient size `8 > 7`), and NO identity-column arrow `X → Y` exists! -/
theorem posWt_twisted_prod_diag_restrict_size_and_no_id_arrow :
    let W := posWtBoxData.toWireOrderSystem
    let oneCol : ℕ → Fin 1 → ℤ := fun _ _ => 1
    W.size (W.restrict (posWtReal.realHom (colGraphInclSeqHom (NSeq := posWtN) oneCol))
      posWtTwistedProd) = 6 ∧
    W.size (W.restrict (posWtReal.realHom (colGraphInclSeqHom (NSeq := posWtN) oneCol))
      posWtTwistedProd) < W.size posWtP_marker ∧
    W.size (W.pushforward (posWtReal.realHom (colGraphQuotSeqHom (NSeq := posWtN) (-oneCol)))
      posWtTwistedProd) = 8 ∧
    ¬ W.Arrow (posWtReal.realHom (singleColSeqHom (NSeq := posWtN) oneCol))
      posWtP_marker posWtTwistedY ∧
    ¬ W.le posWtP_marker posWtTwistedY ∧
    posWtP_marker ≠ posWtTwistedY := by
  classical
  intro W oneCol
  let τ := posWtReal.realHom posWtTwistSeqHom
  let τ_inv := posWtReal.realHom posWtTwistInvSeqHom
  let τP := posWtReal.realHom posWtTwistProdSeqHom
  let τP_inv := posWtReal.realHom posWtTwistProdInvSeqHom
  let i1 := posWtReal.realHom (colGraphInclSeqHom (NSeq := posWtN) oneCol)
  let kDiag := posWtReal.realHom posWtDiagTwistInclSeqHom
  have hτ_surj : W.IsSurj τ :=
    posWtReal.realHom_surj _ ⟨0, fun m _ => (posWtTwistSeqHom_comp_inv m).2.2.1.2⟩
  have hτ_inv_surj : W.IsSurj τ_inv :=
    posWtReal.realHom_surj _ ⟨0, fun m _ => (posWtTwistSeqHom_comp_inv m).2.2.2.2⟩
  have hτP_surj : W.IsSurj τP :=
    posWtReal.realHom_surj _ ⟨0, fun m _ => (posWtTwistProdSeqHom_comp_inv m).2.2.1.2⟩
  have hi1_inj : W.IsInj i1 :=
    posWtReal.realHom_inj _ ⟨0, fun m _ => (colGraphInclSeqHom_identities oneCol m).2.2.2.2⟩
  have hk_inj : W.IsInj kDiag :=
    posWtReal.realHom_inj _ ⟨0, fun m _ => (posWtDiagTwistIncl_identities m).2.2⟩
  have hid2 : W.IsSurj (W.idHom (posWtReal.realObj (MixedSubquotSeq.fullSeq 2 posWtN))) := by
    rw [← posWtReal.realHom_id]; exact posWtReal.realHom_surj _ ⟨0, fun _ _ => Function.surjective_id⟩
  have hτ_comp : W.compHom τ_inv τ = W.idHom _ := by
    rw [← posWtReal.realHom_comp, ← posWtReal.realHom_id]
    exact posWtReal.realHom_eventual_eq _ _ ⟨0, fun m _ => (posWtTwistSeqHom_comp_inv m).1⟩
  have hτ_comp2 : W.compHom τ τ_inv = W.idHom _ := by
    rw [← posWtReal.realHom_comp, ← posWtReal.realHom_id]
    exact posWtReal.realHom_eventual_eq _ _ ⟨0, fun m _ => (posWtTwistSeqHom_comp_inv m).2.1⟩
  have hτP_comp : W.compHom τP_inv τP = W.idHom _ := by
    rw [← posWtReal.realHom_comp, ← posWtReal.realHom_id]
    exact posWtReal.realHom_eventual_eq _ _ ⟨0, fun m _ => (posWtTwistProdSeqHom_comp_inv m).1⟩
  -- Step 1: Identify `size (restrict i1 posWtTwistedProd) = size (restrict kDiag (posWtP_prod 1))`
  have hcomm1 : W.compHom τP kDiag = W.compHom i1 τ := by
    rw [← posWtReal.realHom_comp, ← posWtReal.realHom_comp]
    exact posWtReal.realHom_eventual_eq _ _ ⟨0, fun m _ => (posWtDiagTwistIncl_identities m).1⟩
  have hcomm2 : W.compHom τP_inv i1 = W.compHom kDiag τ_inv := by
    rw [← posWtReal.realHom_comp, ← posWtReal.realHom_comp]
    refine posWtReal.realHom_eventual_eq _ _ ⟨0, fun m _ => AddMonoidHom.ext fun x => ?_⟩
    have h1 := DFunLike.congr_fun (posWtDiagTwistIncl_identities m).1 (posWtTwistInvSeqHom m x)
    have h2 := DFunLike.congr_fun (posWtTwistSeqHom_comp_inv m).2.1 x
    dsimp only [AddMonoidHom.comp_apply, AddMonoidHom.id_apply] at h1 h2 ⊢
    rw [h2] at h1
    change posWtTwistProdInvSeqHom m (colGraphInclSeqHom (NSeq := posWtN) oneCol m x) =
      posWtDiagTwistInclSeqHom m (posWtTwistInvSeqHom m x)
    rw [← h1]
    exact DFunLike.congr_fun (posWtTwistProdSeqHom_comp_inv m).1 _
  have hsz_diag_eq : W.size (W.restrict i1 posWtTwistedProd) =
      W.size (W.restrict kDiag (posWtP_prod 1)) := by
    have hle1 : W.le (W.pushforward τ (W.restrict kDiag (posWtP_prod 1)))
        (W.restrict i1 posWtTwistedProd) := by
      apply (W.arrow_iff_pushforward_le τ hτ_surj _ _).mp
      rw [W.arrow_restrict_iff i1 hi1_inj, ← hcomm1]
      exact W.arrow_comp (W.arrow_restrict_incl kDiag hk_inj (posWtP_prod 1))
        (W.arrow_pushforward_proj τP hτP_surj (posWtP_prod 1))
    have hle2 : W.le (W.pushforward τ_inv (W.restrict i1 posWtTwistedProd))
        (W.restrict kDiag (posWtP_prod 1)) := by
      apply (W.arrow_iff_pushforward_le τ_inv hτ_inv_surj _ _).mp
      rw [W.arrow_restrict_iff kDiag hk_inj, ← hcomm2]
      have hτP_inv_arr : W.Arrow τP_inv posWtTwistedProd (posWtP_prod 1) :=
        W.arrow_quot_descend τP hτP_surj τP_inv (posWtP_prod 1) (posWtP_prod 1)
          (by rw [hτP_comp]; exact W.arrow_of_le (W.le_refl _))
      exact W.arrow_comp (W.arrow_restrict_incl i1 hi1_inj posWtTwistedProd) hτP_inv_arr
    have h1 : W.size (W.restrict kDiag (posWtP_prod 1)) ≤ W.size (W.restrict i1 posWtTwistedProd) := by
      rw [← wire_pushforward_iso_size W τ τ_inv hτ_surj hτ_inv_surj hid2 hτ_comp]
      exact W.size_mono hle1
    have h2 : W.size (W.restrict i1 posWtTwistedProd) ≤ W.size (W.restrict kDiag (posWtP_prod 1)) := by
      rw [← wire_pushforward_iso_size W τ_inv τ hτ_inv_surj hτ_surj hid2 hτ_comp2]
      exact W.size_mono hle2
    exact le_antisymm h2 h1
  -- Step 2: Compute `W.size (W.restrict kDiag (posWtP_prod 1)) = 6`
  have hk_sz : W.size (W.restrict kDiag (posWtP_prod 1)) = 6 := by
    let G4 : MixedSubquotSeq posWtBoxData.NSeq := MixedSubquotSeq.fullSeq (2 + 2 * 1) posWtBoxData.NSeq
    let G2 : MixedSubquotSeq posWtBoxData.NSeq := MixedSubquotSeq.fullSeq 2 posWtBoxData.NSeq
    let G4_out := Quotient.out (Quotient.mk posWtBoxData.objSetoid G4)
    let G2_out := Quotient.out (Quotient.mk posWtBoxData.objSetoid G2)
    rcases @Quotient.exact _ posWtBoxData.objSetoid _ _
      (Quotient.out_eq (Quotient.mk posWtBoxData.objSetoid G4)) with ⟨mG4, hmG4⟩
    rcases @Quotient.exact _ posWtBoxData.objSetoid _ _
      (Quotient.out_eq (Quotient.mk posWtBoxData.objSetoid G2)) with ⟨mG2, hmG2⟩
    let P_raw := periodicBoxRaw posWtBoxData (2 + 2 * 1) posWtRadP
    let resRaw : posWtBoxData.ApproxRaw G2_out :=
      (P_raw.imageHom (posWtBoxData.castHomAt G4 G4_out)).restrictHom
        (fun m => (posWtBoxData.castHomAt G4 G4_out m).comp
          ((posWtDiagTwistInclSeqHom m).comp (posWtBoxData.castHomAt G2_out G2 m)))
    change posWtBoxData.setSize G2_out resRaw.sets = 6
    -- Asymptotics of `log (posWtRadP m / posWtTwistMul m) / log k_m → 3`:
    have hrate3_lo : Filter.Tendsto
        (fun m => 2 * (Real.log (((posWtRadP m / posWtTwistMul m) + 1 : ℕ) : ℝ) / Real.log (posWtK m)))
        (posWtBoxData.U : Filter ℕ) (nhds 6) := by
      have hlo_atTop : Filter.Tendsto
          (fun m => 2 * (Real.log (posWtRadP m : ℝ) / Real.log (posWtK m)) -
            2 * ((posWtS m : ℝ) * Real.log 2 / Real.log (posWtK m)) -
            2 * Real.log 2 / Real.log (posWtK m)) Filter.atTop (nhds 6) := by
        have h1 := (tendsto_const_nhds (x := (2 : ℝ))).mul tendsto_log_posWtRadP_div
        have h2 := (tendsto_const_nhds (x := (2 : ℝ))).mul tendsto_posWtS_rate
        have h3 : Filter.Tendsto (fun m => 2 * Real.log 2 / Real.log (posWtK m))
            Filter.atTop (nhds 0) :=
          tendsto_const_nhds.div_atTop tendsto_log_posWtK
        have h4 := (h1.sub h2).sub h3
        norm_num at h4; exact h4
      have hhi_atTop : Filter.Tendsto
          (fun m => 2 * (Real.log (posWtRadP m : ℝ) / Real.log (posWtK m)) -
            2 * ((posWtS m : ℝ) * Real.log 2 / Real.log (posWtK m)) +
            2 * Real.log 2 / Real.log (posWtK m)) Filter.atTop (nhds 6) := by
        have h1 := (tendsto_const_nhds (x := (2 : ℝ))).mul tendsto_log_posWtRadP_div
        have h2 := (tendsto_const_nhds (x := (2 : ℝ))).mul tendsto_posWtS_rate
        have h3 : Filter.Tendsto (fun m => 2 * Real.log 2 / Real.log (posWtK m))
            Filter.atTop (nhds 0) :=
          tendsto_const_nhds.div_atTop tendsto_log_posWtK
        have h4 := (h1.sub h2).add h3
        norm_num at h4; exact h4
      refine (tendsto_of_tendsto_of_tendsto_of_le_of_le' hlo_atTop hhi_atTop
        (Filter.Eventually.of_forall fun m => ?_) (Filter.Eventually.of_forall fun m => ?_)).mono_left
        (Ultrafilter.of_le Filter.atTop)
      · have hr := log_posWtK_pos m
        have hRpos : 0 < posWtRadP m := Nat.mul_pos (Nat.pow_pos Nat.zero_lt_two) (posWtEll_pos m)
        have hu_pos := posWtTwistMul_pos m
        have hu_le : (posWtTwistMul m : ℝ) ≤ 2 * (2 : ℝ) ^ posWtS m := by
          dsimp [posWtTwistMul]
          have h1 : (1 : ℝ) ≤ (2 : ℝ) ^ posWtS m := one_le_pow₀ (by norm_num)
          push_cast; linarith
        have hdiv : (posWtRadP m : ℝ) / (2 * (2 : ℝ) ^ posWtS m) ≤
            ((posWtRadP m / posWtTwistMul m + 1 : ℕ) : ℝ) := by
          have h1 : (posWtRadP m : ℝ) / (posWtTwistMul m : ℝ) ≤
              ((posWtRadP m / posWtTwistMul m + 1 : ℕ) : ℝ) := by
            have hnat := Nat.lt_div_mul_add (a := posWtRadP m) hu_pos
            have hnat' : posWtRadP m ≤ (posWtRadP m / posWtTwistMul m + 1) * posWtTwistMul m := by
              rw [add_mul, one_mul]; exact hnat.le
            have hR : (posWtRadP m : ℝ) ≤ ((posWtRadP m / posWtTwistMul m + 1 : ℕ) : ℝ) *
                (posWtTwistMul m : ℝ) := by exact_mod_cast hnat'
            rwa [div_le_iff₀ (Nat.cast_pos.mpr hu_pos)]
          exact (div_le_div_of_nonneg_left (Nat.cast_nonneg _) (Nat.cast_pos.mpr hu_pos) hu_le).trans h1
        have hlog := Real.log_le_log (by positivity) hdiv
        rw [Real.log_div (Nat.cast_pos.mpr hRpos).ne' (by positivity),
          Real.log_mul (by norm_num) (by positivity), Real.log_pow] at hlog
        have h2 : 2 * Real.log (posWtRadP m : ℝ) - 2 * ((posWtS m : ℝ) * Real.log 2) - 2 * Real.log 2 ≤
            2 * Real.log (((posWtRadP m / posWtTwistMul m + 1 : ℕ) : ℝ)) := by linarith
        have hdiv_r := div_le_div_of_nonneg_right h2 hr.le
        have hrewL : (2 * Real.log (posWtRadP m : ℝ) - 2 * ((posWtS m : ℝ) * Real.log 2) - 2 * Real.log 2) /
            Real.log (posWtK m) =
            2 * (Real.log (posWtRadP m : ℝ) / Real.log (posWtK m)) -
              2 * ((posWtS m : ℝ) * Real.log 2 / Real.log (posWtK m)) -
              2 * Real.log 2 / Real.log (posWtK m) := by ring
        have hrewR : (2 * Real.log (((posWtRadP m / posWtTwistMul m + 1 : ℕ) : ℝ))) / Real.log (posWtK m) =
            2 * (Real.log (((posWtRadP m / posWtTwistMul m + 1 : ℕ) : ℝ)) / Real.log (posWtK m)) := by ring
        rwa [hrewL, hrewR] at hdiv_r
      · have hr := log_posWtK_pos m
        have hRpos : 0 < posWtRadP m := Nat.mul_pos (Nat.pow_pos Nat.zero_lt_two) (posWtEll_pos m)
        have h2s_pos : (0 : ℝ) < (2 : ℝ) ^ posWtS m := by positivity
        have hq_ge1 : 1 ≤ posWtRadP m / posWtTwistMul m := by
          have hs := posWtS_le_posWtB m
          have hq := posWtQ_ge_8 m
          have ha := three_mul_posWtQ_le_posWtA m
          have h2s := two_mul_posWtS_le_posWtQ m
          have hle : posWtTwistMul m ≤ posWtRadP m := by
            have h1 : posWtTwistMul m < posWtEll m := posWtTwistMul_lt_ell m
            have h2 : posWtEll m ≤ posWtRadP m := by
              dsimp [posWtRadP]
              exact Nat.le_mul_of_pos_left _ (Nat.pow_pos Nat.zero_lt_two)
            omega
          exact Nat.div_pos hle (posWtTwistMul_pos m)
        have hdiv : ((posWtRadP m / posWtTwistMul m + 1 : ℕ) : ℝ) ≤
            2 * (posWtRadP m : ℝ) / (2 : ℝ) ^ posWtS m := by
          have h1 : ((posWtRadP m / posWtTwistMul m : ℕ) : ℝ) ≤ (posWtRadP m : ℝ) / (2 : ℝ) ^ posWtS m := by
            have hnat : posWtRadP m / posWtTwistMul m ≤ posWtRadP m / 2 ^ posWtS m :=
              Nat.div_le_div_left (by dsimp [posWtTwistMul]; omega) (Nat.pow_pos Nat.zero_lt_two)
            have hcast : ((posWtRadP m / 2 ^ posWtS m : ℕ) : ℝ) ≤ (posWtRadP m : ℝ) / (2 : ℝ) ^ posWtS m := by
              simpa [Nat.cast_pow] using (Nat.cast_div_le (m := posWtRadP m) (n := 2 ^ posWtS m) (α := ℝ))
            exact (by exact_mod_cast hnat : ((posWtRadP m / posWtTwistMul m : ℕ) : ℝ) ≤ _).trans hcast
          have hge1 : (1 : ℝ) ≤ (posWtRadP m : ℝ) / (2 : ℝ) ^ posWtS m :=
            (Nat.one_le_cast.mpr hq_ge1).trans h1
          have hmul2 : 2 * ((posWtRadP m : ℝ) / (2 : ℝ) ^ posWtS m) =
              2 * (posWtRadP m : ℝ) / (2 : ℝ) ^ posWtS m := (mul_div_assoc _ _ _).symm
          push_cast; linarith
        have hlog := Real.log_le_log (by positivity) hdiv
        rw [Real.log_div (by positivity) h2s_pos.ne',
          Real.log_mul (by norm_num) (Nat.cast_pos.mpr hRpos).ne', Real.log_pow] at hlog
        have h2 : 2 * Real.log (((posWtRadP m / posWtTwistMul m + 1 : ℕ) : ℝ)) ≤
            2 * Real.log (posWtRadP m : ℝ) - 2 * ((posWtS m : ℝ) * Real.log 2) + 2 * Real.log 2 := by
          linarith
        have hdiv_r := div_le_div_of_nonneg_right h2 hr.le
        have hrewL : (2 * Real.log (((posWtRadP m / posWtTwistMul m + 1 : ℕ) : ℝ))) / Real.log (posWtK m) =
            2 * (Real.log (((posWtRadP m / posWtTwistMul m + 1 : ℕ) : ℝ)) / Real.log (posWtK m)) := by ring
        have hrewR : (2 * Real.log (posWtRadP m : ℝ) - 2 * ((posWtS m : ℝ) * Real.log 2) + 2 * Real.log 2) /
            Real.log (posWtK m) =
            2 * (Real.log (posWtRadP m : ℝ) / Real.log (posWtK m)) -
              2 * ((posWtS m : ℝ) * Real.log 2 / Real.log (posWtK m)) +
              2 * Real.log 2 / Real.log (posWtK m) := by ring
        rwa [hrewL, hrewR] at hdiv_r
    have hrate3_hi : Filter.Tendsto
        (fun m => 2 * (Real.log (posWtRadP m : ℝ) / Real.log (posWtK m)) -
          2 * ((posWtS m : ℝ) * Real.log 2 / Real.log (posWtK m)) +
          2 * Real.log 5 / Real.log (posWtK m))
        (posWtBoxData.U : Filter ℕ) (nhds 6) := by
      have h1 := (tendsto_const_nhds (x := (2 : ℝ))).mul tendsto_log_posWtRadP_div
      have h2 := (tendsto_const_nhds (x := (2 : ℝ))).mul tendsto_posWtS_rate
      have h3 : Filter.Tendsto (fun m => 2 * Real.log 5 / Real.log (posWtK m))
          Filter.atTop (nhds 0) :=
        tendsto_const_nhds.div_atTop tendsto_log_posWtK
      have h4 := ((h1.sub h2).add h3).mono_left (Ultrafilter.of_le Filter.atTop)
      norm_num at h4; exact h4
    have hlim : Filter.Tendsto (posWtBoxData.setRatio G2_out resRaw.sets)
        (posWtBoxData.U : Filter ℕ) (nhds 6) := by
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hrate3_lo hrate3_hi ?_ ?_
      · filter_upwards [posWtBoxData.hr_pos,
          posWtBoxData.hU_atTop (Filter.Ici_mem_atTop (max mG4 mG2))] with m hrpos hm
        have : NeZero (posWtBoxData.NSeq m) := ⟨(posWtBoxData.hN_pos m).ne'⟩
        have : NeZero (posWtN m) := ⟨(posWtBoxData.hN_pos m).ne'⟩
        have hG2_inv : ∀ y : G2.carrier m,
            posWtBoxData.castHomAt G2_out G2 m (posWtBoxData.castHomAt G2 G2_out m y) = y := by
          have hc := posWtBoxData.castHomAt_comp_of_eq
            (hmG2 m ((le_max_right _ _).trans hm)).symm (hmG2 m ((le_max_right _ _).trans hm))
          rw [posWtBoxData.castHomAt_self G2 m] at hc
          exact fun y => DFunLike.congr_fun hc y
        let r_lo := posWtRadP m / posWtTwistMul m
        let φ : (Fin 2 → ZMod (posWtBoxData.NSeq m)) → G2_out.carrier m := fun b =>
          posWtBoxData.castHomAt G2 G2_out m (MixedSubquotSeq.fullSeqEquiv 2 posWtBoxData.NSeq m b)
        have hφ_inj : Function.Injective φ := fun a b hEq =>
          (MixedSubquotSeq.fullSeqEquiv 2 posWtBoxData.NSeq m).injective
            ((posWtBoxData.castHomAt_bijective_of_eq (hmG2 m ((le_max_right _ _).trans hm)).symm).1 hEq)
        have hφ_sub : (periodicBox (p := 2) (N := posWtBoxData.NSeq m) r_lo).image φ ⊆ resRaw.sets m := by
          intro z hz
          rcases Finset.mem_image.mp hz with ⟨b, hb, rfl⟩
          refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, mem_finsetAdd.mpr ⟨_, ?_, 0,
            (P_raw.imageHom _).zero_mem m, add_zero _⟩⟩
          have hinv_b : posWtBoxData.castHomAt G2_out G2 m (φ b) =
              MixedSubquotSeq.fullSeqEquiv 2 posWtBoxData.NSeq m b :=
            hG2_inv (MixedSubquotSeq.fullSeqEquiv 2 posWtBoxData.NSeq m b)
          change posWtBoxData.castHomAt G4 G4_out m
              (posWtDiagTwistInclSeqHom m (posWtBoxData.castHomAt G2_out G2 m (φ b))) ∈
            (P_raw.imageHom (posWtBoxData.castHomAt G4 G4_out)).sets m
          rw [hinv_b]
          refine Finset.mem_image_of_mem _ ?_
          let b' : Fin 2 → ZMod (posWtN m) := b
          change posWtDiagTwistInclSeqHom m (MixedSubquotSeq.fullSeqEquiv 2 posWtN m b') ∈
            (periodicBox (p := 2 + 2 * 1) (N := posWtN m) (posWtRadP m)).image
              (MixedSubquotSeq.fullSeqEquiv (2 + 2 * 1) posWtN m)
          dsimp only [posWtDiagTwistInclSeqHom, AddMonoidHom.comp_apply,
            AddMonoidHom.coe_mk, ZeroHom.coe_mk]
          simp only [AddEquiv.coe_toAddMonoidHom, AddEquiv.symm_apply_apply]
          refine Finset.mem_image.mpr ⟨_, ?_, rfl⟩
          have hb' : b' ∈ periodicBox (p := 2) (N := posWtN m) r_lo := hb
          rw [mem_periodicBox] at hb' ⊢
          unfold torusDist; rw [Finset.sup_le_iff]; intro k _
          by_cases hk : k.1 < 2
          · simp only [hk, ↓reduceDIte, Pi.zero_apply]
            have hbk : torusCoordDist (b' ⟨k.1, hk⟩) 0 ≤ r_lo :=
              (torusCoordDist_le_torusDist b' 0 ⟨k.1, hk⟩).trans hb'
            have hmul_le : posWtTwistMul m * r_lo ≤ posWtRadP m := by
              rw [mul_comm]; exact Nat.div_mul_le_self _ _
            rw [← natCast_zsmul]
            have hz := torusCoordDist_zsmul_zero_le (posWtTwistMul m : ℤ) (b' ⟨k.1, hk⟩)
            rw [Int.natAbs_natCast] at hz
            exact hz.trans ((Nat.mul_le_mul_left _ hbk).trans hmul_le)
          · simp only [hk, ↓reduceDIte, Pi.zero_apply]
            exact ((torusCoordDist_le_torusDist b' 0 ⟨k.1 - 2, by omega⟩).trans hb').trans
              (Nat.div_le_self _ _)
        have hr_lt_N : r_lo + 1 ≤ posWtBoxData.NSeq m := by
          have h1 : r_lo ≤ posWtRadP m := Nat.div_le_self _ _
          have h2 := two_mul_rad_lt_half_N (m := m) ((posWt_rad_chain m).1.trans
            ((posWt_rad_chain m).2.1.trans (posWt_rad_chain m).2.2))
          change r_lo + 1 ≤ posWtN m
          omega
        have hcard_ge : (r_lo + 1) ^ 2 ≤ (resRaw.sets m).card :=
          (posWt_box_card_lower hr_lt_N).trans (by
            rw [← Finset.card_image_of_injective _ hφ_inj]
            exact Finset.card_le_card hφ_sub)
        have hlog : 2 * Real.log (((r_lo + 1 : ℕ) : ℝ)) ≤ Real.log ((resRaw.sets m).card : ℝ) := by
          have hR : (((r_lo + 1 : ℕ) : ℝ)) ^ 2 ≤ ((resRaw.sets m).card : ℝ) := by exact_mod_cast hcard_ge
          have hl := Real.log_le_log (pow_pos (by positivity) 2) hR
          have h2cast : ((2 : ℕ) : ℝ) = 2 := by norm_num
          rw [Real.log_pow, h2cast] at hl
          exact hl
        have hrpos' : 0 < Real.log (posWtK m) := hrpos
        change 2 * (Real.log (((r_lo + 1 : ℕ) : ℝ)) / Real.log (posWtK m)) ≤
          Real.log ((resRaw.sets m).card : ℝ) / Real.log (posWtK m)
        rw [← mul_div_assoc]
        exact div_le_div_of_nonneg_right hlog hrpos'.le
      · filter_upwards [posWtBoxData.hr_pos,
          posWtBoxData.hU_atTop (Filter.Ici_mem_atTop (max mG4 mG2))] with m hrpos hm
        have : NeZero (posWtBoxData.NSeq m) := ⟨(posWtBoxData.hN_pos m).ne'⟩
        have : NeZero (posWtN m) := ⟨(posWtBoxData.hN_pos m).ne'⟩
        have hG4_bij := posWtBoxData.castHomAt_bijective_of_eq (hmG4 m ((le_max_left _ _).trans hm)).symm
        have hG2_bij := posWtBoxData.castHomAt_bijective_of_eq (hmG2 m ((le_max_right _ _).trans hm))
        let ψ : G2_out.carrier m → (Fin 2 → ZMod (posWtBoxData.NSeq m)) := fun y =>
          (MixedSubquotSeq.fullSeqEquiv 2 posWtBoxData.NSeq m).symm (posWtBoxData.castHomAt G2_out G2 m y)
        have hψ_inj : Function.Injective ψ := fun y₁ y₂ hEq =>
          hG2_bij.1 ((MixedSubquotSeq.fullSeqEquiv 2 posWtBoxData.NSeq m).symm.injective hEq)
        let r_hi := (2 * posWtRadP m) / posWtTwistMul m
        have hψ_sub : (resRaw.sets m).image ψ ⊆ periodicBox (p := 2) (N := posWtBoxData.NSeq m) r_hi := by
          intro b hb
          rcases Finset.mem_image.mp hb with ⟨y, hy, rfl⟩
          rcases mem_finsetAdd.mp (Finset.mem_filter.mp hy).2 with ⟨a, ha, c, hc, hEq⟩
          rcases Finset.mem_image.mp ha with ⟨a', ha', rfl⟩
          rcases Finset.mem_image.mp hc with ⟨c', hc', rfl⟩
          rcases Finset.mem_image.mp ha' with ⟨a'', ha'', rfl⟩
          rcases Finset.mem_image.mp hc' with ⟨c'', hc'', rfl⟩
          rw [← map_add (posWtBoxData.castHomAt G4 G4_out m)] at hEq
          have h4 := hG4_bij.1 hEq
          rw [← map_add (MixedSubquotSeq.fullSeqEquiv (2 + 2 * 1) posWtBoxData.NSeq m)] at h4
          have hvec : a'' + c'' = fun k : Fin (2 + 2 * 1) =>
              if h : k.1 < 2 then posWtTwistMul m • ψ y ⟨k.1, h⟩ else ψ y ⟨k.1 - 2, by omega⟩ := by
            apply (MixedSubquotSeq.fullSeqEquiv (2 + 2 * 1) posWtBoxData.NSeq m).injective
            exact h4
          have h2B := finsetAdd_periodicBox_subset (p := 2 + 2 * 1) (N := posWtBoxData.NSeq m)
            (posWtRadP m) (posWtRadP m) (mem_finsetAdd.mpr ⟨a'', ha'', c'', hc'', rfl⟩)
          have h2R : posWtRadP m + posWtRadP m = 2 * posWtRadP m := (two_mul _).symm
          rw [h2R, mem_periodicBox] at h2B
          rw [mem_periodicBox]
          unfold torusDist; rw [Finset.sup_le_iff]; intro j _
          let a_j : ZMod (posWtN m) := ψ y j
          have hbd_self : torusCoordDist a_j 0 ≤ 2 * posWtRadP m := by
            have hk := (torusCoordDist_le_torusDist (a'' + c'') 0 ⟨2 + j.1, by omega⟩).trans h2B
            have hpt := congrFun hvec ⟨2 + j.1, by omega⟩
            have hnot : ¬ (2 + j.1 < 2) := by omega
            simp only [hnot, ↓reduceDIte, Nat.add_sub_cancel_left] at hpt
            rw [hpt] at hk
            exact hk
          have hbd_mul : torusCoordDist (posWtTwistMul m • a_j) 0 ≤ 2 * posWtRadP m := by
            have hk := (torusCoordDist_le_torusDist (a'' + c'') 0 ⟨j.1, by omega⟩).trans h2B
            have hpt := congrFun hvec ⟨j.1, by omega⟩
            simp only [j.2, ↓reduceDIte] at hpt
            rw [hpt] at hk
            exact hk
          rw [torusCoordDist_nsmul_eq_of_lt_half (posWtTwistMul_mul_two_radP_lt_half_N m) hbd_self] at hbd_mul
          exact (Nat.le_div_iff_mul_le (posWtTwistMul_pos m)).mpr (by rwa [mul_comm])
        have hcard_le : (resRaw.sets m).card ≤ (2 * r_hi + 1) ^ 2 := by
          calc (resRaw.sets m).card = ((resRaw.sets m).image ψ).card :=
                (Finset.card_image_of_injective _ hψ_inj).symm
            _ ≤ (periodicBox (p := 2) (N := posWtBoxData.NSeq m) r_hi).card := Finset.card_le_card hψ_sub
            _ ≤ (2 * r_hi + 1) ^ 2 := periodicBox_card_le
        have hRpos : 0 < posWtRadP m := Nat.mul_pos (Nat.pow_pos Nat.zero_lt_two) (posWtEll_pos m)
        have h2s_pos : (0 : ℝ) < (2 : ℝ) ^ posWtS m := by positivity
        have hr_hi_le : ((2 * r_hi + 1 : ℕ) : ℝ) ≤ 5 * (posWtRadP m : ℝ) / (2 : ℝ) ^ posWtS m := by
          have h1 : (r_hi : ℝ) ≤ (2 * (posWtRadP m : ℝ)) / (2 : ℝ) ^ posWtS m := by
            have hnat : r_hi ≤ (2 * posWtRadP m) / 2 ^ posWtS m :=
              Nat.div_le_div_left (by dsimp [posWtTwistMul]; omega) (Nat.pow_pos Nat.zero_lt_two)
            have hcast : (((2 * posWtRadP m) / 2 ^ posWtS m : ℕ) : ℝ) ≤
                ((2 * posWtRadP m : ℕ) : ℝ) / ((2 ^ posWtS m : ℕ) : ℝ) := Nat.cast_div_le
            push_cast at hcast
            exact (by exact_mod_cast hnat : (r_hi : ℝ) ≤ _).trans hcast
          have hge1 : (1 : ℝ) ≤ (posWtRadP m : ℝ) / (2 : ℝ) ^ posWtS m := by
            rw [one_le_div h2s_pos]
            have hle_ell : 2 ^ posWtS m ≤ posWtEll m := by
              have := posWtTwistMul_lt_ell m; dsimp [posWtTwistMul] at this; omega
            have hle_rad : posWtEll m ≤ posWtRadP m := by
              dsimp [posWtRadP]; exact Nat.le_mul_of_pos_left _ (Nat.pow_pos Nat.zero_lt_two)
            exact_mod_cast hle_ell.trans hle_rad
          have hmul2 : 2 * ((posWtRadP m : ℝ) / (2 : ℝ) ^ posWtS m) =
              2 * (posWtRadP m : ℝ) / (2 : ℝ) ^ posWtS m := (mul_div_assoc _ _ _).symm
          have hmul5 : 5 * ((posWtRadP m : ℝ) / (2 : ℝ) ^ posWtS m) =
              5 * (posWtRadP m : ℝ) / (2 : ℝ) ^ posWtS m := (mul_div_assoc _ _ _).symm
          push_cast; linarith
        have hres_pos : (0 : ℝ) < ((resRaw.sets m).card : ℝ) :=
          Nat.cast_pos.mpr (Finset.card_pos.mpr ⟨0, resRaw.zero_mem m⟩)
        have hlog : Real.log ((resRaw.sets m).card : ℝ) ≤
            2 * Real.log (posWtRadP m : ℝ) - 2 * ((posWtS m : ℝ) * Real.log 2) + 2 * Real.log 5 := by
          have hcast : ((resRaw.sets m).card : ℝ) ≤ (5 * (posWtRadP m : ℝ) / (2 : ℝ) ^ posWtS m) ^ 2 :=
            (by exact_mod_cast hcard_le : ((resRaw.sets m).card : ℝ) ≤ ((2 * r_hi + 1 : ℕ) : ℝ) ^ 2).trans
              (pow_le_pow_left₀ (by positivity) hr_hi_le 2)
          have hlp := Real.log_le_log hres_pos hcast
          rw [Real.log_pow, Real.log_div (by positivity) h2s_pos.ne',
            Real.log_mul (by norm_num) (Nat.cast_pos.mpr hRpos).ne', Real.log_pow] at hlp
          push_cast at hlp; linarith
        have hrpos' : 0 < Real.log (posWtK m) := hrpos
        have hdiv := div_le_div_of_nonneg_right hlog hrpos'.le
        have hrewR : (2 * Real.log (posWtRadP m : ℝ) - 2 * ((posWtS m : ℝ) * Real.log 2) + 2 * Real.log 5) /
            Real.log (posWtK m) =
            2 * (Real.log (posWtRadP m : ℝ) / Real.log (posWtK m)) -
              2 * ((posWtS m : ℝ) * Real.log 2 / Real.log (posWtK m)) +
              2 * Real.log 5 / Real.log (posWtK m) := by ring
        rwa [hrewR] at hdiv
    exact tendsto_nhds_unique (posWtBoxData.setSize_tendsto G2_out resRaw.sets resRaw.nonempty) hlim
  have hR1_sz : W.size (W.restrict i1 posWtTwistedProd) = 6 := hsz_diag_eq.trans hk_sz
  have h5 := posWt_five_mixed_sizes_and_order 1
  have hlt7 : W.size (W.restrict i1 posWtTwistedProd) < W.size posWtP_marker := by
    rw [hR1_sz, h5.1]; norm_num
  have htp := posWt_twisted_prod_size_and_projections
  have hJneg1_sz : W.size (W.pushforward (posWtReal.realHom (colGraphQuotSeqHom (NSeq := posWtN) (-oneCol)))
      posWtTwistedProd) = 8 := by
    have hdual := (dual_graph_size_conservation posWtReal oneCol posWtP_marker posWtTwistedY
      posWtTwistedProd htp.2.2.1.symm).1
    rw [h5.1, hR1_sz, htp.1] at hdual
    linarith
  -- Step 3: Prove `¬ W.le posWtP_marker posWtTwistedY` (and hence no identity-column arrow and `X ≠ Y`)
  have hnot_le : ¬ W.le posWtP_marker posWtTwistedY := by
    intro hle_XY
    have hXY_eq : posWtP_marker = posWtTwistedY :=
      W.eq_of_le_of_size_eq hle_XY (by rw [h5.1, htp.1])
    have hτ_arr : W.Arrow τ posWtP_marker posWtP_marker := by
      have hproj := W.arrow_pushforward_proj τ hτ_surj posWtP_marker
      change W.Arrow τ posWtP_marker posWtTwistedY at hproj
      rwa [← hXY_eq] at hproj
    -- Unpack `SmallCover` for `τ` on `posWtP_marker` to build `W.Arrow kDiag posWtP_marker (posWtP_prod 1)`!
    let G2 : MixedSubquotSeq posWtBoxData.NSeq := MixedSubquotSeq.fullSeq 2 posWtBoxData.NSeq
    let G2_out := Quotient.out (Quotient.mk posWtBoxData.objSetoid G2)
    rcases @Quotient.exact _ posWtBoxData.objSetoid _ _
      (Quotient.out_eq (Quotient.mk posWtBoxData.objSetoid G2)) with ⟨mG2, hmG2⟩
    have hcov_out : posWtBoxData.SmallCover
        (((periodicBoxRaw posWtBoxData 2 posWtRadP).imageHom (posWtBoxData.castHomAt G2 G2_out)).imageHom
          (fun m => (posWtBoxData.castHomAt G2 G2_out m).comp
            ((posWtTwistSeqHom m).comp (posWtBoxData.castHomAt G2_out G2 m)))).sets
        ((periodicBoxRaw posWtBoxData 2 posWtRadP).imageHom (posWtBoxData.castHomAt G2 G2_out)).sets :=
      hτ_arr
    have hcov_back := posWtBoxData.smallCover_image_hom (posWtBoxData.castHomAt G2_out G2) hcov_out
    have hcov_twist : posWtBoxData.SmallCover
        ((periodicBoxRaw posWtBoxData 2 posWtRadP).imageHom posWtTwistSeqHom).sets
        (periodicBoxRaw posWtBoxData 2 posWtRadP).sets := by
      refine posWtBoxData.smallCover_trans ?_ (posWtBoxData.smallCover_trans hcov_back ?_)
      · refine posWtBoxData.smallCover_of_subset
          (Filter.mem_of_superset (posWtBoxData.hU_atTop (Filter.Ici_mem_atTop mG2)) fun m hm y hy => ?_)
        have hc := posWtBoxData.castHomAt_comp_of_eq (hmG2 m hm).symm (hmG2 m hm)
        rw [posWtBoxData.castHomAt_self G2 m] at hc
        have hpt : ∀ u : G2.carrier m,
            posWtBoxData.castHomAt G2_out G2 m (posWtBoxData.castHomAt G2 G2_out m u) = u :=
          fun u => DFunLike.congr_fun hc u
        dsimp only [BoxWireScaleData.ApproxRaw.imageHom] at hy ⊢
        rcases Finset.mem_image.mp hy with ⟨x, hx, rfl⟩
        refine Finset.mem_image.mpr ⟨_, Finset.mem_image.mpr ⟨_, Finset.mem_image.mpr ⟨x, hx, rfl⟩, rfl⟩, ?_⟩
        change posWtBoxData.castHomAt G2_out G2 m
            (posWtBoxData.castHomAt G2 G2_out m
              (posWtTwistSeqHom m (posWtBoxData.castHomAt G2_out G2 m
                (posWtBoxData.castHomAt G2 G2_out m x)))) =
          posWtTwistSeqHom m x
        rw [hpt x, hpt (posWtTwistSeqHom m x)]
      · refine posWtBoxData.smallCover_of_subset
          (Filter.mem_of_superset (posWtBoxData.hU_atTop (Filter.Ici_mem_atTop mG2)) fun m hm y hy => ?_)
        have hc := posWtBoxData.castHomAt_comp_of_eq (hmG2 m hm).symm (hmG2 m hm)
        rw [posWtBoxData.castHomAt_self G2 m] at hc
        have hpt : ∀ u : G2.carrier m,
            posWtBoxData.castHomAt G2_out G2 m (posWtBoxData.castHomAt G2 G2_out m u) = u :=
          fun u => DFunLike.congr_fun hc u
        dsimp only [BoxWireScaleData.ApproxRaw.imageHom] at hy
        rcases Finset.mem_image.mp hy with ⟨z, hz, rfl⟩
        rcases Finset.mem_image.mp hz with ⟨x, hx, rfl⟩
        rw [hpt x]
        exact hx
    rcases hcov_twist with ⟨cSeq, hcSmall, hcEv⟩
    have hk_arr : W.Arrow kDiag posWtP_marker (posWtP_prod 1) := by
      apply posWt_arrow_of_smallCover
      refine ⟨cSeq, hcSmall, Filter.mem_of_superset hcEv fun m hcov_m => ?_⟩
      have : NeZero (posWtBoxData.NSeq m) := ⟨(posWtBoxData.hN_pos m).ne'⟩
      have : NeZero (posWtN m) := ⟨(posWtBoxData.hN_pos m).ne'⟩
      rcases hcov_m with ⟨T, hT_card, hT_cov⟩
      refine ⟨T.image (colInlSeqHom (n := 1) (NSeq := posWtBoxData.NSeq) m),
        Finset.card_image_le.trans hT_card, fun z hz => ?_⟩
      dsimp only [BoxWireScaleData.ApproxRaw.imageHom, periodicBoxRaw] at hz ⊢
      rcases Finset.mem_image.mp hz with ⟨g, hg, rfl⟩
      rcases Finset.mem_image.mp hg with ⟨b, hb, rfl⟩
      have hmem : posWtTwistSeqHom m (MixedSubquotSeq.fullSeqEquiv 2 posWtBoxData.NSeq m b) ∈
          ((periodicBoxRaw posWtBoxData 2 posWtRadP).imageHom posWtTwistSeqHom).sets m :=
        Finset.mem_image.mpr ⟨_, Finset.mem_image.mpr ⟨b, hb, rfl⟩, rfl⟩
      rcases hT_cov _ hmem with ⟨t, ht, y_g, hy_g, hEq⟩
      rcases Finset.mem_image.mp hy_g with ⟨y, hy, rfl⟩
      let p : Fin (2 + 2 * 1) → ZMod (posWtBoxData.NSeq m) := fun k =>
        if h : k.1 < 2 then y ⟨k.1, h⟩ else b ⟨k.1 - 2, by omega⟩
      have hp_mem : p ∈ periodicBox (p := 2 + 2 * 1) (N := posWtBoxData.NSeq m) (posWtRadP m) := by
        rw [mem_periodicBox] at hb hy ⊢
        unfold torusDist; rw [Finset.sup_le_iff]; intro k _
        by_cases hk : k.1 < 2
        · simp only [p, hk, ↓reduceDIte, Pi.zero_apply]
          exact (torusCoordDist_le_torusDist y 0 ⟨k.1, hk⟩).trans hy
        · simp only [p, hk, ↓reduceDIte, Pi.zero_apply]
          exact (torusCoordDist_le_torusDist b 0 ⟨k.1 - 2, by omega⟩).trans hb
      refine ⟨colInlSeqHom (n := 1) (NSeq := posWtBoxData.NSeq) m t, Finset.mem_image_of_mem _ ht,
        MixedSubquotSeq.fullSeqEquiv (2 + 2 * 1) posWtBoxData.NSeq m p,
        Finset.mem_image_of_mem _ hp_mem, ?_⟩
      let b' : Fin 2 → ZMod (posWtN m) := b
      let y' : Fin 2 → ZMod (posWtN m) := y
      let t' : (MixedSubquotSeq.fullSeq 2 posWtN).carrier m := t
      let p' : Fin (2 + 2 * 1) → ZMod (posWtN m) := fun k =>
        if h : k.1 < 2 then y' ⟨k.1, h⟩ else b' ⟨k.1 - 2, by omega⟩
      have hvec_eq : posWtTwistMul m • b' = (MixedSubquotSeq.fullSeqEquiv 2 posWtN m).symm t' + y' := by
        apply (MixedSubquotSeq.fullSeqEquiv 2 posWtN m).injective
        rw [map_add (MixedSubquotSeq.fullSeqEquiv 2 posWtN m),
          AddEquiv.apply_symm_apply, map_nsmul (MixedSubquotSeq.fullSeqEquiv 2 posWtN m)]
        exact hEq
      change posWtDiagTwistInclSeqHom m (MixedSubquotSeq.fullSeqEquiv 2 posWtN m b') =
        colInlSeqHom (n := 1) (NSeq := posWtN) m t' +
          MixedSubquotSeq.fullSeqEquiv (2 + 2 * 1) posWtN m p'
      dsimp only [posWtDiagTwistInclSeqHom, colInlSeqHom, AddMonoidHom.comp_apply,
        AddMonoidHom.coe_mk, ZeroHom.coe_mk]
      simp only [AddEquiv.coe_toAddMonoidHom, AddEquiv.symm_apply_apply]
      rw [← map_add (MixedSubquotSeq.fullSeqEquiv (2 + 2 * 1) posWtN m)]
      congr 1; funext k
      rw [Pi.add_apply]
      by_cases hk : k.1 < 2
      · simp only [p', hk, ↓reduceDIte]
        have := congrFun hvec_eq ⟨k.1, hk⟩
        simpa using this
      · simp only [p', hk, ↓reduceDIte, zero_add]
    have hle_k : W.le posWtP_marker (W.restrict kDiag (posWtP_prod 1)) :=
      W.le_of_arrow_id ((W.arrow_restrict_iff kDiag hk_inj (W.idHom _) posWtP_marker (posWtP_prod 1)).mpr
        (by rwa [W.compHom_id]))
    have hsz_le := W.size_mono hle_k
    rw [h5.1, hk_sz] at hsz_le
    linarith
  have hnot_arr : ¬ W.Arrow (posWtReal.realHom (singleColSeqHom (NSeq := posWtN) oneCol))
      posWtP_marker posWtTwistedY := by
    intro harr
    have hid_eq : posWtReal.realHom (singleColSeqHom (NSeq := posWtN) oneCol) = W.idHom _ := by
      rw [← posWtReal.realHom_id]
      refine posWtReal.realHom_eventual_eq _ _ ⟨0, fun m _ => AddMonoidHom.ext fun z => ?_⟩
      dsimp only [singleColSeqHom, oneCol, AddMonoidHom.comp_apply, AddMonoidHom.coe_mk,
        ZeroHom.coe_mk, AddMonoidHom.id_apply]
      simp only [AddEquiv.coe_toAddMonoidHom]
      conv_rhs => rw [← (MixedSubquotSeq.fullSeqEquiv 2 posWtN m).apply_symm_apply z]
      congr 1; funext i
      fin_cases i <;> simp
    rw [hid_eq] at harr
    exact hnot_le (W.le_of_arrow_id harr)
  have hne : posWtP_marker ≠ posWtTwistedY := fun hEq => hnot_le (by rw [hEq]; exact W.le_refl _)
  exact ⟨hR1_sz, hlt7, hJneg1_sz, hnot_arr, hnot_le, hne⟩

end PosWtTwistedSeparationPart2B

end

end IntegralMTBrauer
