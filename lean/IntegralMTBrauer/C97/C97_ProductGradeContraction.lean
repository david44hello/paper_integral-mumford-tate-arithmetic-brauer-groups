-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import IntegralMTBrauer.Defs.C97Interfaces
public import IntegralMTBrauer.C97.C97_QuotientSeparation
public import IntegralMTBrauer.C97.C97_FiniteWireRealization
public import IntegralMTBrauer.C97.C97_MixedMarkerAndArrows
public import IntegralMTBrauer.C97.C97_BoxWireModel
public import IntegralMTBrauer.C97.C97_ColumnGraphArrow
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Data.ZMod.Basic

import Mathlib.Tactic

namespace IntegralMTBrauer

@[expose] public section

/-! ### Exact Dual-Graph Conservation, Actual Rohlin/Shannon Grade Contraction, and
Simultaneous Dual-Box Quotient & Subgroup Calibration (`v1` lines 1421–1474, M §5.1, §9.2d)

1. **Part 1 (Exact Dual-Graph Size Conservation on `fullSeq (2 + 2 * n)`):**
   - Identifies `ker (colGraphQuotSeqHom (-cSeq)) = im (colGraphInclSeqHom cSeq)` concretely at
     every scale `m` and proves `W.size (W.restrict (realHom (colGraphInclSeqHom cSeq)) P) =
     W.size (W.kerState (realHom (colGraphQuotSeqHom (-cSeq))) P)`.
   - Deduces via `W.size_conservation` for any product state `P` with `W.size P = W.size X + W.size Y`:
       `W.size X - W.size R_c = W.size J_{-c} - W.size Y`
     and the exact equivalence `W.size X ≤ W.size R_c ↔ W.size J_{-c} ≤ W.size Y` (and
     `R_c = X ↔ J_{-c} = Y` when the coordinate projections and inclusions are arrows).
2. **Part 2 (Actual Rohlin/Shannon Grade Contraction — Zero Free Lipschitz Constants):**
   - Defines `mutualI R ξ := shannonH R - condH R ξ`, squared Rohlin distance
     `rohlinDistSq r R S := (condH R S + condH S R) / r`, and `rohlinDist r R S := √(rohlinDistSq r R S)`.
   - Proves the finite conditional-entropy triangle inequality `condH R T ≤ condH R S + condH S T`,
     metric symmetry & triangle inequalities for both `rohlinDistSq` and `rohlinDist`, permutation
     isometry, and independent-product additivity of `rohlinDistSq`.
   - Proves sharp one-sided & symmetric grade contraction directly from the finite Shannon chain rule:
     - `|condH R ξ - condH S ξ| ≤ max (condH R S) (condH S R) ≤ condH R S + condH S R`,
     - `|mutualI R ξ - mutualI S ξ| ≤ max (condH R S) (condH S R) ≤ condH R S + condH S R`,
     - sharp `√(H_max / r) * rohlinDist r R S` Lipschitz bounds whenever grades are bounded by `H_max`,
     - `d`-fold hybrid reading contraction across `R 0, ..., R (Fin.last d)`.
3. **Part 3 (Simultaneous Dual-Box Quotient & Subgroup Restriction Grade Calibration):**
   - Proves the uniform finite subgroup calibration `|Real.log |(B + B) ∩ Δ| - mutualI T (mk' H)| ≤
     a * Real.log 840` for ALL `16 ≤ Q, L` and ALL subgroups `Δ ≤ (Fin a → ZMod (Q * L))` via
     `fiber_card_sandwich` + `uniform_dual_box_condH_calibration`.
   - Proves the exact squared Rohlin shear-displacement identity
     `condH R_P P_f + condH P_f R_P = 2 * D` (and identically for `-f`).
   - Simultaneously calibrates BOTH the projection quotient grade `condH P_f Prod.fst` (within
     `(p + t) * log 120` of `log |f(U) + V|`) AND the first-axis graph-subgroup grade
     `mutualI P_negf Prod.fst` (within `(p + t) * log 840` of `log |(2(U × V)) ∩ graph(f)|`)
     on the SAME product reading `R_P`, together with their sharp `≤ D` grade-stability bounds! -/

/-! #### Part 1: Exact Dual-Graph Conservation (`ker q_{-c} = graph c`) -/

section DualGraphConservationPart1

/-- Restriction along `colGraphInclSeqHom cSeq` has the exact same limiting size as
`kerState (colGraphQuotSeqHom (-cSeq))` (identifying `ker q_{-c} = graph c`). -/
theorem real_restrict_colGraphIncl_size_eq_kerState_colGraphQuot_neg
    {W : WireOrderSystem} {kSeq : ℕ → ℝ} {NSeq : ℕ → ℕ} {n : ℕ}
    (real : FiniteWireSeqRealization W kSeq NSeq)
    (cSeq : ℕ → Fin n → ℤ)
    (P : W.State (real.realObj (MixedSubquotSeq.fullSeq (2 + 2 * n) NSeq))) :
    W.size (W.restrict (real.realHom (colGraphInclSeqHom (NSeq := NSeq) cSeq)) P) =
      W.size (W.kerState (real.realHom (colGraphQuotSeqHom (NSeq := NSeq) (-cSeq))) P) := by
  let G := MixedSubquotSeq.fullSeq (2 + 2 * n) NSeq
  let q := colGraphQuotSeqHom (NSeq := NSeq) (-cSeq)
  let ic := colGraphInclSeqHom (NSeq := NSeq) cSeq
  let fst := colFstSeqHom (n := n) (NSeq := NSeq)
  let K := G.kerSub q
  have hq_surj : ∃ m₀ : ℕ, ∀ m, m₀ ≤ m → Function.Surjective (q m) :=
    ⟨0, fun m _ => (colGraphQuotSeqHom_identities (-cSeq) m).2.2.2⟩
  have hker_mem : ∀ m (x : Fin (2 + 2 * n) → ZMod (NSeq m)),
      x ∈ K m ↔ ∀ i : Fin (2 * n),
        x ⟨2 + i.1, by omega⟩ =
          if h1 : i.1 < n then (cSeq m ⟨i.1, h1⟩ : ZMod (NSeq m)) * x ⟨0, by omega⟩
          else (cSeq m ⟨i.1 - n, by omega⟩ : ZMod (NSeq m)) * x ⟨1, by omega⟩ := by
    intro m x
    constructor
    · rintro ⟨⟨y, _⟩, hy, rfl⟩ i
      let y' : Fin (2 + 2 * n) → ZMod (NSeq m) := y
      have hy' : q m (MixedSubquotSeq.fullSeqEquiv (2 + 2 * n) NSeq m y') = 0 := hy
      dsimp only [q, colGraphQuotSeqHom, colSndSeqHom, colGraphShearSeqHom,
        AddMonoidHom.comp_apply, AddMonoidHom.coe_mk, ZeroHom.coe_mk] at hy'
      simp only [AddEquiv.coe_toAddMonoidHom, AddEquiv.symm_apply_apply] at hy'
      have h0 : (fun r : Fin (2 * n) =>
          if h : 2 + r.1 < 2 then y' ⟨2 + r.1, by omega⟩
          else if h1 : 2 + r.1 - 2 < n then
            y' ⟨2 + r.1, by omega⟩ + ((-cSeq) m ⟨2 + r.1 - 2, h1⟩ : ZMod (NSeq m)) * y' ⟨0, by omega⟩
          else
            y' ⟨2 + r.1, by omega⟩ + ((-cSeq) m ⟨2 + r.1 - 2 - n, by omega⟩ : ZMod (NSeq m)) * y' ⟨1, by omega⟩) = 0 :=
        (MixedSubquotSeq.fullSeqEquiv (2 * n) NSeq m).injective (hy'.trans (map_zero _).symm)
      have hi := congrFun h0 i
      have hnot : ¬ (2 + i.1 < 2) := by omega
      by_cases h1 : i.1 < n
      · simp only [hnot, h1, ↓reduceDIte, Nat.add_sub_cancel_left, Pi.zero_apply,
          Pi.neg_apply, Int.cast_neg, neg_mul] at hi ⊢
        exact eq_of_sub_eq_zero (by simpa [sub_eq_add_neg] using hi)
      · simp only [hnot, h1, ↓reduceDIte, Nat.add_sub_cancel_left, Pi.zero_apply,
          Pi.neg_apply, Int.cast_neg, neg_mul] at hi ⊢
        exact eq_of_sub_eq_zero (by simpa [sub_eq_add_neg] using hi)
    · intro hx
      refine ⟨⟨x, trivial⟩, ?_, rfl⟩
      change q m (MixedSubquotSeq.fullSeqEquiv (2 + 2 * n) NSeq m x) = 0
      dsimp only [q, colGraphQuotSeqHom, colSndSeqHom, colGraphShearSeqHom,
        AddMonoidHom.comp_apply, AddMonoidHom.coe_mk, ZeroHom.coe_mk]
      simp only [AddEquiv.coe_toAddMonoidHom, AddEquiv.symm_apply_apply]
      rw [← map_zero (MixedSubquotSeq.fullSeqEquiv (2 * n) NSeq m)]
      congr 1; funext i
      have hnot : ¬ (2 + i.1 < 2) := by omega
      have hxi := hx i
      by_cases h1 : i.1 < n
      · simp only [hnot, h1, ↓reduceDIte, Nat.add_sub_cancel_left, Pi.zero_apply,
          Pi.neg_apply, Int.cast_neg, neg_mul] at hxi ⊢
        rw [hxi]; ring
      · simp only [hnot, h1, ↓reduceDIte, Nat.add_sub_cancel_left, Pi.zero_apply,
          Pi.neg_apply, Int.cast_neg, neg_mul] at hxi ⊢
        rw [hxi]; ring
  let e_to : ∀ m, (MixedSubquotSeq.fullSeq 2 NSeq).carrier m →+ (G.kerSeq q).carrier m :=
    fun m =>
      (QuotientAddGroup.mk' ((G.botSub m).addSubgroupOf (K m))).comp
        ({ toFun := fun z =>
              let u := (MixedSubquotSeq.fullSeqEquiv 2 NSeq m).symm z
              ⟨fun (k : Fin (2 + 2 * n)) =>
                if h : k.1 < 2 then u ⟨k.1, h⟩
                else if h1 : k.1 - 2 < n then
                  (cSeq m ⟨k.1 - 2, h1⟩ : ZMod (NSeq m)) * u 0
                else
                  (cSeq m ⟨k.1 - 2 - n, by omega⟩ : ZMod (NSeq m)) * u 1,
               (hker_mem m _).mpr (fun i => by
                 have hnot : ¬ (2 + i.1 < 2) := by omega
                 by_cases h1 : i.1 < n <;> simp [hnot, h1])⟩
           map_zero' := by
             apply Subtype.ext; funext (k : Fin (2 + 2 * n))
             by_cases h : k.1 < 2
             · simp only [h, ↓reduceDIte, map_zero, Pi.zero_apply]; rfl
             · by_cases h1 : k.1 - 2 < n
               · simp only [h, h1, ↓reduceDIte, map_zero, Pi.zero_apply, mul_zero]; rfl
               · simp only [h, h1, ↓reduceDIte, map_zero, Pi.zero_apply, mul_zero]; rfl
           map_add' := fun a b => by
             apply Subtype.ext; funext (k : Fin (2 + 2 * n))
             change (if h : k.1 < 2 then (MixedSubquotSeq.fullSeqEquiv 2 NSeq m).symm (a + b) ⟨k.1, h⟩
               else if h1 : k.1 - 2 < n then
                 (cSeq m ⟨k.1 - 2, h1⟩ : ZMod (NSeq m)) * (MixedSubquotSeq.fullSeqEquiv 2 NSeq m).symm (a + b) 0
               else
                 (cSeq m ⟨k.1 - 2 - n, by omega⟩ : ZMod (NSeq m)) * (MixedSubquotSeq.fullSeqEquiv 2 NSeq m).symm (a + b) 1) =
               (if h : k.1 < 2 then (MixedSubquotSeq.fullSeqEquiv 2 NSeq m).symm a ⟨k.1, h⟩
                else if h1 : k.1 - 2 < n then
                  (cSeq m ⟨k.1 - 2, h1⟩ : ZMod (NSeq m)) * (MixedSubquotSeq.fullSeqEquiv 2 NSeq m).symm a 0
                else
                  (cSeq m ⟨k.1 - 2 - n, by omega⟩ : ZMod (NSeq m)) * (MixedSubquotSeq.fullSeqEquiv 2 NSeq m).symm a 1) +
               (if h : k.1 < 2 then (MixedSubquotSeq.fullSeqEquiv 2 NSeq m).symm b ⟨k.1, h⟩
                else if h1 : k.1 - 2 < n then
                  (cSeq m ⟨k.1 - 2, h1⟩ : ZMod (NSeq m)) * (MixedSubquotSeq.fullSeqEquiv 2 NSeq m).symm b 0
                else
                  (cSeq m ⟨k.1 - 2 - n, by omega⟩ : ZMod (NSeq m)) * (MixedSubquotSeq.fullSeqEquiv 2 NSeq m).symm b 1)
             by_cases h : k.1 < 2
             · simp only [h, ↓reduceDIte, map_add, Pi.add_apply]
             · by_cases h1 : k.1 - 2 < n
               · simp only [h, h1, ↓reduceDIte, map_add, Pi.add_apply, mul_add]
               · simp only [h, h1, ↓reduceDIte, map_add, Pi.add_apply, mul_add] })
  let e_inv : ∀ m, (G.kerSeq q).carrier m →+ (MixedSubquotSeq.fullSeq 2 NSeq).carrier m :=
    fun m => (fst m).comp (G.kerIncl q m)
  have he_inv_to : ∀ m, (e_inv m).comp (e_to m) = AddMonoidHom.id _ := by
    intro m; apply AddMonoidHom.ext; intro z
    dsimp only [e_inv, e_to, fst, colFstSeqHom, MixedSubquotSeq.kerIncl, MixedSubquotSeq.subIncl,
      AddMonoidHom.comp_apply, AddMonoidHom.coe_mk, ZeroHom.coe_mk, AddMonoidHom.id_apply]
    let g_z : Fin (2 + 2 * n) → ZMod (NSeq m) := fun k =>
      if h : k.1 < 2 then (MixedSubquotSeq.fullSeqEquiv 2 NSeq m).symm z ⟨k.1, h⟩
      else if h1 : k.1 - 2 < n then
        (cSeq m ⟨k.1 - 2, h1⟩ : ZMod (NSeq m)) * (MixedSubquotSeq.fullSeqEquiv 2 NSeq m).symm z 0
      else
        (cSeq m ⟨k.1 - 2 - n, by omega⟩ : ZMod (NSeq m)) * (MixedSubquotSeq.fullSeqEquiv 2 NSeq m).symm z 1
    change (MixedSubquotSeq.fullSeqEquiv 2 NSeq m)
        (fun j => (MixedSubquotSeq.fullSeqEquiv (2 + 2 * n) NSeq m).symm
          (QuotientAddGroup.mk' ((⊥ : AddSubgroup _).addSubgroupOf ⊤) ⟨g_z, trivial⟩) ⟨j.1, by omega⟩) = z
    have hsymm : (MixedSubquotSeq.fullSeqEquiv (2 + 2 * n) NSeq m).symm
        (QuotientAddGroup.mk' ((⊥ : AddSubgroup _).addSubgroupOf ⊤) ⟨g_z, trivial⟩) = g_z :=
      (MixedSubquotSeq.fullSeqEquiv (2 + 2 * n) NSeq m).symm_apply_apply g_z
    rw [hsymm]
    conv_rhs => rw [← (MixedSubquotSeq.fullSeqEquiv 2 NSeq m).apply_symm_apply z]
    congr 1; funext j; simp only [g_z, j.2, ↓reduceDIte]
  have he_to_inv : ∀ m, (e_to m).comp (e_inv m) = AddMonoidHom.id _ := by
    intro m; apply AddMonoidHom.ext; intro z
    induction z using QuotientAddGroup.induction_on with | H x =>
    let x' : Fin (2 + 2 * n) → ZMod (NSeq m) := x.1
    have hx_graph := (hker_mem m x').mp x.2
    have hsymm2 : (MixedSubquotSeq.fullSeqEquiv (2 + 2 * n) NSeq m).symm
        (QuotientAddGroup.mk' ((⊥ : AddSubgroup _).addSubgroupOf ⊤) ⟨x', trivial⟩) = x' :=
      (MixedSubquotSeq.fullSeqEquiv (2 + 2 * n) NSeq m).symm_apply_apply x'
    change QuotientAddGroup.mk' ((G.botSub m).addSubgroupOf (K m)) _ =
      QuotientAddGroup.mk' ((G.botSub m).addSubgroupOf (K m)) x
    congr 1; apply Subtype.ext; funext (k : Fin (2 + 2 * n))
    dsimp only [e_inv, fst, colFstSeqHom, MixedSubquotSeq.kerIncl, MixedSubquotSeq.subIncl,
      AddMonoidHom.comp_apply, AddMonoidHom.coe_mk, ZeroHom.coe_mk]
    set u_x : Fin 2 → ZMod (NSeq m) := (MixedSubquotSeq.fullSeqEquiv 2 NSeq m).symm
      ((MixedSubquotSeq.fullSeqEquiv 2 NSeq m)
        (fun j => (MixedSubquotSeq.fullSeqEquiv (2 + 2 * n) NSeq m).symm
          (QuotientAddGroup.mk' ((⊥ : AddSubgroup _).addSubgroupOf ⊤) ⟨x', trivial⟩)
          ⟨j.1, by omega⟩))
    have hu_x : u_x = fun j : Fin 2 => x' ⟨j.1, by omega⟩ := by
      dsimp only [u_x]; rw [AddEquiv.symm_apply_apply, hsymm2]
    change (if h : k.1 < 2 then u_x ⟨k.1, h⟩
      else if h1 : k.1 - 2 < n then (cSeq m ⟨k.1 - 2, h1⟩ : ZMod (NSeq m)) * u_x 0
      else (cSeq m ⟨k.1 - 2 - n, by omega⟩ : ZMod (NSeq m)) * u_x 1) = x' k
    rw [hu_x]
    by_cases hk : k.1 < 2
    · simp only [hk, ↓reduceDIte]
    · have hk_lt : k.1 < 2 + 2 * n := k.2
      have hidx : (⟨2 + (k.1 - 2), by omega⟩ : Fin (2 + 2 * n)) = k := Fin.ext (by dsimp; omega)
      have hgi := hx_graph ⟨k.1 - 2, by omega⟩
      rw [hidx] at hgi
      by_cases h1 : k.1 - 2 < n
      · simp only [hk, h1, ↓reduceDIte] at hgi ⊢
        exact hgi.symm
      · simp only [hk, h1, ↓reduceDIte] at hgi ⊢
        exact hgi.symm
  have hic_fac : ∀ m, (G.kerIncl q m).comp (e_to m) = ic m := by
    intro m; apply AddMonoidHom.ext; intro z
    dsimp only [ic, colGraphInclSeqHom, colGraphShearSeqHom, colInlSeqHom, e_to,
      MixedSubquotSeq.kerIncl, MixedSubquotSeq.subIncl, AddMonoidHom.comp_apply,
      AddMonoidHom.coe_mk, ZeroHom.coe_mk]
    simp only [AddEquiv.coe_toAddMonoidHom, AddEquiv.symm_apply_apply]
    change (MixedSubquotSeq.fullSeqEquiv (2 + 2 * n) NSeq m) _ =
      (MixedSubquotSeq.fullSeqEquiv (2 + 2 * n) NSeq m) _
    congr 1; funext (k : Fin (2 + 2 * n))
    change (if h : k.1 < 2 then (MixedSubquotSeq.fullSeqEquiv 2 NSeq m).symm z ⟨k.1, h⟩
      else if h1 : k.1 - 2 < n then
        (cSeq m ⟨k.1 - 2, h1⟩ : ZMod (NSeq m)) * (MixedSubquotSeq.fullSeqEquiv 2 NSeq m).symm z 0
      else
        (cSeq m ⟨k.1 - 2 - n, by omega⟩ : ZMod (NSeq m)) * (MixedSubquotSeq.fullSeqEquiv 2 NSeq m).symm z 1) = _
    by_cases hk : k.1 < 2
    · simp only [hk, ↓reduceDIte]
    · by_cases h1 : k.1 - 2 < n
      · simp only [hk, h1, ↓reduceDIte, zero_add]
        have h0 : (0 : ℕ) < 2 := by omega
        simp only [h0, ↓reduceDIte]
        rfl
      · simp only [hk, h1, ↓reduceDIte, zero_add]
        have h01 : (1 : ℕ) < 2 := by omega
        simp only [h01, ↓reduceDIte]
        rfl
  have hker_fac : ∀ m, (ic m).comp (e_inv m) = G.kerIncl q m := by
    intro m; rw [← hic_fac m, AddMonoidHom.comp_assoc, he_to_inv m, AddMonoidHom.comp_id]
  let φ := real.realHom e_to
  let ψ := real.realHom e_inv
  have hφ_surj : W.IsSurj φ :=
    real.realHom_surj e_to ⟨0, fun m _ =>
      Function.RightInverse.surjective (g := e_inv m) (fun x => DFunLike.congr_fun (he_to_inv m) x)⟩
  have hψ_surj : W.IsSurj ψ :=
    real.realHom_surj e_inv ⟨0, fun m _ =>
      Function.RightInverse.surjective (g := e_to m) (fun x => DFunLike.congr_fun (he_inv_to m) x)⟩
  have hid_src : W.IsSurj (W.idHom (real.realObj (MixedSubquotSeq.fullSeq 2 NSeq))) := by
    rw [← real.realHom_id]; exact real.realHom_surj _ ⟨0, fun _ _ => Function.surjective_id⟩
  have hid_ker : W.IsSurj (W.idHom (real.realObj (G.kerSeq q))) := by
    rw [← real.realHom_id]; exact real.realHom_surj _ ⟨0, fun _ _ => Function.surjective_id⟩
  have hψφ : W.compHom ψ φ = W.idHom _ := by
    rw [← real.realHom_comp, ← real.realHom_id]
    exact real.realHom_eventual_eq _ _ ⟨0, fun m _ => he_inv_to m⟩
  have hφψ : W.compHom φ ψ = W.idHom _ := by
    rw [← real.realHom_comp, ← real.realHom_id]
    exact real.realHom_eventual_eq _ _ ⟨0, fun m _ => he_to_inv m⟩
  have hiker_φ : W.compHom (real.realHom (G.kerIncl q)) φ = real.realHom ic := by
    rw [← real.realHom_comp]
    exact real.realHom_eventual_eq _ _ ⟨0, fun m _ => hic_fac m⟩
  have hic_ψ : W.compHom (real.realHom ic) ψ = real.realHom (G.kerIncl q) := by
    rw [← real.realHom_comp]
    exact real.realHom_eventual_eq _ _ ⟨0, fun m _ => hker_fac m⟩
  have hic_inj : W.IsInj (real.realHom ic) :=
    real.realHom_inj ic ⟨0, fun m _ => (colGraphInclSeqHom_identities cSeq m).2.2.2.2⟩
  have hiker_inj : W.IsInj (real.realHom (G.kerIncl q)) :=
    real.realHom_inj (G.kerIncl q) ⟨0, fun m _ => G.subIncl_injective _ _ _ m⟩
  set Z_ic := W.restrict (real.realHom ic) P
  set Z_ker := W.restrict (real.realHom (G.kerIncl q)) P
  have hle1 : W.le (W.pushforward φ Z_ic) Z_ker := by
    apply (W.arrow_iff_pushforward_le φ hφ_surj Z_ic Z_ker).mp
    rw [W.arrow_restrict_iff (real.realHom (G.kerIncl q)) hiker_inj, hiker_φ]
    exact W.arrow_restrict_incl (real.realHom ic) hic_inj P
  have hle2 : W.le (W.pushforward ψ Z_ker) Z_ic := by
    apply (W.arrow_iff_pushforward_le ψ hψ_surj Z_ker Z_ic).mp
    rw [W.arrow_restrict_iff (real.realHom ic) hic_inj, hic_ψ]
    exact W.arrow_restrict_incl (real.realHom (G.kerIncl q)) hiker_inj P
  have hsize1 : W.size Z_ic ≤ W.size Z_ker := by
    rw [← wire_pushforward_iso_size W φ ψ hφ_surj hψ_surj hid_src hψφ Z_ic]
    exact W.size_mono hle1
  have hsize2 : W.size Z_ker ≤ W.size Z_ic := by
    rw [← wire_pushforward_iso_size W ψ φ hψ_surj hφ_surj hid_ker hφψ Z_ker]
    exact W.size_mono hle2
  rw [le_antisymm hsize1 hsize2]
  exact real_restrict_size_eq_of_eventual_eq_sub real q hq_surj K
    (G.bot_le_kerSub q) (G.kerSub_le_top q) ⟨0, fun _ _ => rfl⟩ P

/-- **Exact Dual-Graph Size Conservation (`size X - size R_c = size J_{-c} - size Y`):**
Whenever product size adds (`W.size P = W.size X + W.size Y`), proves the exact size-conservation
duality between the graph-subgroup restriction `R_c = (i_c)^* P` and the negated graph-quotient
pushforward `J_{-c} = (q_{-c})_! P`, plus equivalence of both size criteria. -/
theorem dual_graph_size_conservation
    {W : WireOrderSystem} {kSeq : ℕ → ℝ} {NSeq : ℕ → ℕ} {n : ℕ}
    (real : FiniteWireSeqRealization W kSeq NSeq)
    (cSeq : ℕ → Fin n → ℤ)
    (X : W.State (real.realObj (MixedSubquotSeq.fullSeq 2 NSeq)))
    (Y : W.State (real.realObj (MixedSubquotSeq.fullSeq (2 * n) NSeq)))
    (P : W.State (real.realObj (MixedSubquotSeq.fullSeq (2 + 2 * n) NSeq)))
    (hsize_prod : W.size P = W.size X + W.size Y) :
    let R_c := W.restrict (real.realHom (colGraphInclSeqHom (NSeq := NSeq) cSeq)) P
    let J_neg := W.pushforward (real.realHom (colGraphQuotSeqHom (NSeq := NSeq) (-cSeq))) P
    W.size X - W.size R_c = W.size J_neg - W.size Y ∧
    (W.size X ≤ W.size R_c ↔ W.size J_neg ≤ W.size Y) := by
  intro R_c J_neg
  have hq_surj : W.IsSurj (real.realHom (colGraphQuotSeqHom (NSeq := NSeq) (-cSeq))) :=
    real.realHom_surj _ ⟨0, fun m _ => (colGraphQuotSeqHom_identities (-cSeq) m).2.2.2⟩
  have hcons := W.size_conservation _ hq_surj P
  rw [← real_restrict_colGraphIncl_size_eq_kerState_colGraphQuot_neg real cSeq P] at hcons
  have heq : W.size X - W.size R_c = W.size J_neg - W.size Y := by linarith
  exact ⟨heq, by constructor <;> intro h <;> linarith⟩

/-- **Exact Equivalence of the Graph-Subgroup and Graph-Quotient State Equalities:**
When `P` has all four biproduct arrows and additive size `W.size P = W.size X + W.size Y`,
`R_c = X ↔ J_{-c} = Y`. -/
theorem col_graph_subgroup_eq_iff_quotient_eq
    {W : WireOrderSystem} {kSeq : ℕ → ℝ} {NSeq : ℕ → ℕ} {n : ℕ}
    (real : FiniteWireSeqRealization W kSeq NSeq)
    (cSeq : ℕ → Fin n → ℤ)
    (X : W.State (real.realObj (MixedSubquotSeq.fullSeq 2 NSeq)))
    (Y : W.State (real.realObj (MixedSubquotSeq.fullSeq (2 * n) NSeq)))
    (P : W.State (real.realObj (MixedSubquotSeq.fullSeq (2 + 2 * n) NSeq)))
    (hfst : W.Arrow (real.realHom (colFstSeqHom (n := n) (NSeq := NSeq))) P X)
    (hsnd : W.Arrow (real.realHom (colSndSeqHom (n := n) (NSeq := NSeq))) P Y)
    (hinl : W.Arrow (real.realHom (colInlSeqHom (n := n) (NSeq := NSeq))) X P)
    (hinr : W.Arrow (real.realHom (colInrSeqHom (n := n) (NSeq := NSeq))) Y P)
    (hsize_prod : W.size P = W.size X + W.size Y) :
    W.restrict (real.realHom (colGraphInclSeqHom (NSeq := NSeq) cSeq)) P = X ↔
      W.pushforward (real.realHom (colGraphQuotSeqHom (NSeq := NSeq) (-cSeq))) P = Y := by
  have hdual := dual_graph_size_conservation real cSeq X Y P hsize_prod
  have hJ0_surj : W.IsSurj (real.realHom (colSndSeqHom (n := n) (NSeq := NSeq))) :=
    real.realHom_surj _ ⟨0, fun m _ => (col_biproduct_identities m).2.2.2.2.2.2.2⟩
  have hJ0_eq_Y : W.pushforward (real.realHom (colSndSeqHom (n := n) (NSeq := NSeq))) P = Y := by
    have hY_le : W.le Y (W.pushforward (real.realHom (colSndSeqHom (n := n) (NSeq := NSeq))) P) := by
      have hcomp := W.arrow_comp hinr (W.arrow_pushforward_proj _ hJ0_surj P)
      have hid : W.compHom (real.realHom (colSndSeqHom (n := n) (NSeq := NSeq)))
          (real.realHom (colInrSeqHom (n := n) (NSeq := NSeq))) =
          W.idHom (real.realObj (MixedSubquotSeq.fullSeq (2 * n) NSeq)) := by
        rw [← real.realHom_comp, ← real.realHom_id]
        exact real.realHom_eventual_eq _ _ ⟨0, fun m _ => (col_biproduct_identities m).2.1⟩
      rw [hid] at hcomp
      exact W.le_of_arrow_id hcomp
    exact W.le_antisymm ((W.arrow_iff_pushforward_le _ hJ0_surj P Y).mp hsnd) hY_le
  constructor
  · intro hRc
    have hle : W.size (W.pushforward (real.realHom (colGraphQuotSeqHom (NSeq := NSeq) (-cSeq))) P) ≤
        W.size (W.pushforward (real.realHom (colSndSeqHom (n := n) (NSeq := NSeq))) P) := by
      rw [hJ0_eq_Y]
      exact hdual.2.mp (by rw [hRc])
    exact (col_arrow_of_graph_quotient_size_le real (-cSeq) X Y P hinl hinr hsnd hle).2.2.1
  · intro hJneg
    have hge : W.size X ≤
        W.size (W.restrict (real.realHom (colGraphInclSeqHom (NSeq := NSeq) cSeq)) P) :=
      hdual.2.mpr (by rw [hJneg])
    exact (col_arrow_of_graph_subgroup_size_ge real cSeq X Y P hfst hsnd hge).2.1

end DualGraphConservationPart1

/-! #### Part 2: Actual Rohlin/Shannon Grade Contraction (Zero Free Lipschitz Constants) -/

section RohlinGradeContractionPart2

variable {Ω α β γ δ : Type*}
  [Fintype Ω] [Fintype α] [Fintype β] [Fintype γ] [Fintype δ]
  [DecidableEq α] [DecidableEq β] [DecidableEq γ] [DecidableEq δ]

/-- Exact finite Shannon mutual information `I(R; ξ) = H(R) - H(R | ξ)`. -/
noncomputable def mutualI (R : Ω → α) (ξ : Ω → γ) : ℝ :=
  shannonH R - condH R ξ

/-- Squared normalized Rohlin / conditional-entropy distance `(H(R | S) + H(S | R)) / r`. -/
noncomputable def rohlinDistSq (r : ℝ) (R : Ω → α) (S : Ω → β) : ℝ :=
  (condH R S + condH S R) / r

/-- Normalized Rohlin / conditional-entropy distance `√((H(R | S) + H(S | R)) / r)`. -/
noncomputable def rohlinDist (r : ℝ) (R : Ω → α) (S : Ω → β) : ℝ :=
  Real.sqrt (rohlinDistSq r R S)

/-- **Conditional-Entropy Triangle Inequality (`H(R | T) ≤ H(R | S) + H(S | T)`):** -/
theorem condH_triangle [Nonempty Ω] (R : Ω → α) (S : Ω → β) (T : Ω → γ) :
    condH R T ≤ condH R S + condH S T := by
  have h1 : 0 ≤ condH S (fun ω => (R ω, T ω)) := condH_nonneg _ _
  have h2 : condH R (fun ω => (S ω, T ω)) ≤ condH R S := condH_pair_right_le R S T
  have heq : shannonH (fun ω => (S ω, (R ω, T ω))) = shannonH (fun ω => (R ω, (S ω, T ω))) := by
    let e : β × (α × γ) ≃ α × (β × γ) :=
      { toFun := fun q => (q.2.1, (q.1, q.2.2))
        invFun := fun q => (q.2.1, (q.1, q.2.2))
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl }
    exact (shannonH_and_condH_of_equiv _ _ e (fun _ => rfl)).1
  unfold condH at h1 h2 ⊢
  rw [heq] at h1
  linarith

/-- Nonnegativity, symmetry, and triangle inequality for `rohlinDistSq` and `rohlinDist`. -/
theorem rohlinDist_metric_laws [Nonempty Ω] {r : ℝ} (hr : 0 < r)
    (R : Ω → α) (S : Ω → β) (T : Ω → γ) :
    0 ≤ rohlinDistSq r R S ∧
    rohlinDistSq r R S = rohlinDistSq r S R ∧
    rohlinDistSq r R T ≤ rohlinDistSq r R S + rohlinDistSq r S T ∧
    0 ≤ rohlinDist r R S ∧
    rohlinDist r R S = rohlinDist r S R ∧
    rohlinDist r R T ≤ rohlinDist r R S + rohlinDist r S T := by
  have hsq_nn : 0 ≤ rohlinDistSq r R S :=
    div_nonneg (add_nonneg (condH_nonneg R S) (condH_nonneg S R)) hr.le
  have hsq_symm : rohlinDistSq r R S = rohlinDistSq r S R := by
    unfold rohlinDistSq; rw [add_comm]
  have hsq_tri : rohlinDistSq r R T ≤ rohlinDistSq r R S + rohlinDistSq r S T := by
    unfold rohlinDistSq
    rw [← add_div]
    refine div_le_div_of_nonneg_right ?_ hr.le
    linarith [condH_triangle R S T, condH_triangle T S R]
  have h_nn : 0 ≤ rohlinDist r R S := Real.sqrt_nonneg _
  have h_symm : rohlinDist r R S = rohlinDist r S R := by unfold rohlinDist; rw [hsq_symm]
  have h_tri : rohlinDist r R T ≤ rohlinDist r R S + rohlinDist r S T := by
    have hRS_nn : 0 ≤ rohlinDistSq r R S := hsq_nn
    have hST_nn : 0 ≤ rohlinDistSq r S T :=
      div_nonneg (add_nonneg (condH_nonneg S T) (condH_nonneg T S)) hr.le
    have hsum_sq : rohlinDistSq r R S + rohlinDistSq r S T ≤
        (Real.sqrt (rohlinDistSq r R S) + Real.sqrt (rohlinDistSq r S T)) ^ 2 := by
      have hsq1 := Real.sq_sqrt hRS_nn
      have hsq2 := Real.sq_sqrt hST_nn
      have hprod : 0 ≤ Real.sqrt (rohlinDistSq r R S) * Real.sqrt (rohlinDistSq r S T) :=
        mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
      nlinarith
    have hcomb : rohlinDistSq r R T ≤
        (Real.sqrt (rohlinDistSq r R S) + Real.sqrt (rohlinDistSq r S T)) ^ 2 :=
      hsq_tri.trans hsum_sq
    have hrhs_nn : 0 ≤ Real.sqrt (rohlinDistSq r R S) + Real.sqrt (rohlinDistSq r S T) :=
      add_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
    unfold rohlinDist
    rw [← Real.sqrt_sq hrhs_nn]
    exact Real.sqrt_le_sqrt hcomb
  exact ⟨hsq_nn, hsq_symm, hsq_tri, h_nn, h_symm, h_tri⟩

/-- Permutations of `Ω` act isometrically on `rohlinDistSq` and `rohlinDist`. -/
theorem rohlinDist_perm_invariant {Ω₁ Ω₂ α β : Type*}
    [Fintype Ω₁] [Fintype Ω₂] [Fintype α] [Fintype β] [DecidableEq α] [DecidableEq β]
    (r : ℝ) (e : Ω₁ ≃ Ω₂) (R : Ω₂ → α) (S : Ω₂ → β) :
    rohlinDistSq r (fun ω => R (e ω)) (fun ω => S (e ω)) = rohlinDistSq r R S ∧
    rohlinDist r (fun ω => R (e ω)) (fun ω => S (e ω)) = rohlinDist r R S := by
  have h1 : condH (fun ω => R (e ω)) (fun ω => S (e ω)) = condH R S := by
    unfold condH
    rw [shannonH_comp_equiv e (fun ω => (R ω, S ω)), shannonH_comp_equiv e S]
  have h2 : condH (fun ω => S (e ω)) (fun ω => R (e ω)) = condH S R := by
    unfold condH
    rw [shannonH_comp_equiv e (fun ω => (S ω, R ω)), shannonH_comp_equiv e R]
  have hsq : rohlinDistSq r (fun ω => R (e ω)) (fun ω => S (e ω)) = rohlinDistSq r R S := by
    unfold rohlinDistSq; rw [h1, h2]
  exact ⟨hsq, by unfold rohlinDist; rw [hsq]⟩

private lemma condH_prod_independent {Ω₁ Ω₂ γ₁ γ₂ δ₁ δ₂ : Type*}
    [Fintype Ω₁] [Fintype Ω₂] [Nonempty Ω₁] [Nonempty Ω₂]
    [Fintype γ₁] [Fintype γ₂] [Fintype δ₁] [Fintype δ₂]
    [DecidableEq γ₁] [DecidableEq γ₂] [DecidableEq δ₁] [DecidableEq δ₂]
    (X₁ : Ω₁ → γ₁) (X₂ : Ω₂ → γ₂) (Y₁ : Ω₁ → δ₁) (Y₂ : Ω₂ → δ₂) :
    condH (fun w : Ω₁ × Ω₂ => (X₁ w.1, X₂ w.2)) (fun w : Ω₁ × Ω₂ => (Y₁ w.1, Y₂ w.2)) =
      condH X₁ Y₁ + condH X₂ Y₂ := by
  unfold condH
  let e : (γ₁ × γ₂) × (δ₁ × δ₂) ≃ (γ₁ × δ₁) × (γ₂ × δ₂) :=
    { toFun := fun q => ((q.1.1, q.2.1), (q.1.2, q.2.2))
      invFun := fun q => ((q.1.1, q.2.1), (q.1.2, q.2.2))
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  have hpair : shannonH (fun w : Ω₁ × Ω₂ => ((X₁ w.1, X₂ w.2), (Y₁ w.1, Y₂ w.2))) =
      shannonH (fun w : Ω₁ × Ω₂ => ((X₁ w.1, Y₁ w.1), (X₂ w.2, Y₂ w.2))) :=
    (shannonH_and_condH_of_equiv _ _ e (fun _ => rfl)).1
  rw [hpair, shannonH_prod_independent (fun ω => (X₁ ω, Y₁ ω)) (fun ω => (X₂ ω, Y₂ ω)),
    shannonH_prod_independent Y₁ Y₂]
  ring

/-- Independent products add squared Rohlin distances identically. -/
theorem rohlinDistSq_prod_independent {Ω₁ Ω₂ α₁ α₂ β₁ β₂ : Type*}
    [Fintype Ω₁] [Fintype Ω₂] [Nonempty Ω₁] [Nonempty Ω₂]
    [Fintype α₁] [Fintype α₂] [Fintype β₁] [Fintype β₂]
    [DecidableEq α₁] [DecidableEq α₂] [DecidableEq β₁] [DecidableEq β₂]
    (r : ℝ) (R₁ : Ω₁ → α₁) (R₂ : Ω₂ → α₂) (S₁ : Ω₁ → β₁) (S₂ : Ω₂ → β₂) :
    rohlinDistSq r (fun w : Ω₁ × Ω₂ => (R₁ w.1, R₂ w.2)) (fun w : Ω₁ × Ω₂ => (S₁ w.1, S₂ w.2)) =
      rohlinDistSq r R₁ S₁ + rohlinDistSq r R₂ S₂ := by
  unfold rohlinDistSq
  rw [condH_prod_independent R₁ R₂ S₁ S₂, condH_prod_independent S₁ S₂ R₁ R₂]
  ring

/-- **Sharp Conditional-Grade Contraction (`|H(R | ξ) - H(S | ξ)| ≤ max (H(R | S)) (H(S | R))`):** -/
theorem abs_condH_sub_le [Nonempty Ω] (R : Ω → α) (S : Ω → β) (ξ : Ω → γ) :
    condH R ξ - condH S ξ ≤ condH R S ∧
    |condH R ξ - condH S ξ| ≤ max (condH R S) (condH S R) ∧
    |condH R ξ - condH S ξ| ≤ condH R S + condH S R := by
  have h1 : condH R ξ - condH S ξ ≤ condH R S := by linarith [condH_triangle R S ξ]
  have h2 : condH S ξ - condH R ξ ≤ condH S R := by linarith [condH_triangle S R ξ]
  have habs : |condH R ξ - condH S ξ| ≤ max (condH R S) (condH S R) := by
    rw [abs_le]
    exact ⟨by linarith [le_max_right (condH R S) (condH S R)],
           h1.trans (le_max_left _ _)⟩
  have hsum : max (condH R S) (condH S R) ≤ condH R S + condH S R :=
    max_le (by linarith [condH_nonneg S R]) (by linarith [condH_nonneg R S])
  exact ⟨h1, habs, habs.trans hsum⟩

/-- Basic symmetry and nonnegativity of `mutualI`: `I(R; ξ) = H(ξ) - H(ξ | R)` and `0 ≤ I(R; ξ)`. -/
theorem mutualI_eq_and_nonneg [Nonempty Ω] (R : Ω → α) (ξ : Ω → γ) :
    mutualI R ξ = shannonH ξ - condH ξ R ∧
    0 ≤ mutualI R ξ ∧
    mutualI R ξ ≤ shannonH R ∧
    mutualI R ξ ≤ shannonH ξ := by
  have hsym : mutualI R ξ = shannonH ξ - condH ξ R := by
    unfold mutualI; linarith [shannon_chain_rule R ξ]
  have hnn : 0 ≤ mutualI R ξ := by
    unfold mutualI
    have hle : condH R ξ ≤ condH R (fun _ : Ω => ()) :=
      condH_le_of_coarsening R ξ (fun _ => ())
    have hunit : condH R (fun _ : Ω => ()) = shannonH R := by
      unfold condH
      have hp : shannonH (fun ω => (R ω, ())) = shannonH R :=
        (shannonH_and_condH_of_equiv (fun ω => (R ω, ())) R (Equiv.prodPUnit α) (fun _ => rfl)).1
      have hu : shannonH (fun _ : Ω => ()) = 0 := by
        unfold shannonH
        simp only [Finset.univ_unique, PUnit.default_eq_unit, Finset.sum_singleton]
        have hp1 : readingProb (fun _ : Ω => ()) () = 1 := by
          unfold readingProb readingFiber
          simp only [Finset.filter_true, Finset.card_univ]
          exact div_self (Nat.cast_ne_zero.mpr Fintype.card_ne_zero)
        rw [hp1, Real.log_one, mul_zero, neg_zero]
      rw [hp, hu, sub_zero]
    linarith
  exact ⟨hsym, hnn, by unfold mutualI; linarith [condH_nonneg R ξ],
    by rw [hsym]; linarith [condH_nonneg ξ R]⟩

private lemma mutualI_sub_le_condH_one {Ω α' β' γ : Type*}
    [Fintype Ω] [Nonempty Ω] [Fintype α'] [Fintype β'] [Fintype γ]
    [DecidableEq α'] [DecidableEq β'] [DecidableEq γ]
    (X : Ω → α') (Y : Ω → β') (ξ : Ω → γ) :
    mutualI X ξ - mutualI Y ξ ≤ condH X Y := by
  have hX := (mutualI_eq_and_nonneg X ξ).1
  have hY := (mutualI_eq_and_nonneg Y ξ).1
  have h1 : condH ξ (fun ω => (X ω, Y ω)) ≤ condH ξ X := condH_pair_right_le ξ X Y
  have h2 : 0 ≤ condH X (fun ω => (ξ ω, Y ω)) := condH_nonneg _ _
  have heq : shannonH (fun ω => (ξ ω, (X ω, Y ω))) = shannonH (fun ω => (X ω, (ξ ω, Y ω))) := by
    let e : γ × (α' × β') ≃ α' × (γ × β') :=
      { toFun := fun q => (q.2.1, (q.1, q.2.2))
        invFun := fun q => (q.2.1, (q.1, q.2.2))
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl }
    exact (shannonH_and_condH_of_equiv _ _ e (fun _ => rfl)).1
  unfold condH at hX hY h1 h2 ⊢
  rw [heq] at h1
  linarith

/-- **Sharp Mutual-Information Grade Contraction (`|I(R; ξ) - I(S; ξ)| ≤ max (H(R | S)) (H(S | R))`):** -/
theorem abs_mutualI_sub_le [Nonempty Ω] (R : Ω → α) (S : Ω → β) (ξ : Ω → γ) :
    mutualI R ξ - mutualI S ξ ≤ condH R S ∧
    |mutualI R ξ - mutualI S ξ| ≤ max (condH R S) (condH S R) ∧
    |mutualI R ξ - mutualI S ξ| ≤ condH R S + condH S R := by
  have h1 := mutualI_sub_le_condH_one R S ξ
  have h2 := mutualI_sub_le_condH_one S R ξ
  have habs : |mutualI R ξ - mutualI S ξ| ≤ max (condH R S) (condH S R) := by
    rw [abs_le]
    exact ⟨by linarith [le_max_right (condH R S) (condH S R)],
           h1.trans (le_max_left _ _)⟩
  have hsum : max (condH R S) (condH S R) ≤ condH R S + condH S R :=
    max_le (by linarith [condH_nonneg S R]) (by linarith [condH_nonneg R S])
  exact ⟨h1, habs, habs.trans hsum⟩

/-- **Sharp `√(H_max / r) * rohlinDist r` Lipschitz Contraction for Both Grades:**
Whenever `|condH R ξ - condH S ξ| ≤ H_max` (e.g. `0 ≤ condH R ξ, condH S ξ ≤ H_max`), proves
`|condH R ξ / r - condH S ξ / r| ≤ Real.sqrt (H_max / r) * rohlinDist r R S`, and identically
for `mutualI`! -/
theorem abs_condH_and_mutualI_div_le_rohlin [Nonempty Ω] {r H_max : ℝ}
    (hr : 0 < r) (hH_nn : 0 ≤ H_max) (R : Ω → α) (S : Ω → β) (ξ : Ω → γ) :
    (|condH R ξ - condH S ξ| ≤ H_max →
      |condH R ξ / r - condH S ξ / r| ≤ Real.sqrt (H_max / r) * rohlinDist r R S) ∧
    (|mutualI R ξ - mutualI S ξ| ≤ H_max →
      |mutualI R ξ / r - mutualI S ξ / r| ≤ Real.sqrt (H_max / r) * rohlinDist r R S) := by
  have hgen : ∀ a : ℝ, 0 ≤ a → a ≤ H_max → a ≤ condH R S + condH S R →
      a / r ≤ Real.sqrt (H_max / r) * rohlinDist r R S := by
    intro a ha haH haD
    have hsq : (a / r) ^ 2 ≤ (H_max / r) * rohlinDistSq r R S := by
      unfold rohlinDistSq
      have hmul : a * a ≤ H_max * (condH R S + condH S R) :=
        mul_le_mul haH haD ha hH_nn
      have hr2 : 0 < r * r := mul_pos hr hr
      have hdiv := div_le_div_of_nonneg_right hmul hr2.le
      calc (a / r) ^ 2 = (a * a) / (r * r) := by ring
        _ ≤ (H_max * (condH R S + condH S R)) / (r * r) := hdiv
        _ = (H_max / r) * ((condH R S + condH S R) / r) := by ring
    unfold rohlinDist
    rw [← Real.sqrt_mul (div_nonneg hH_nn hr.le), ← Real.sqrt_sq (div_nonneg ha hr.le)]
    exact Real.sqrt_le_sqrt hsq
  constructor
  · intro hcap
    have hrew : |condH R ξ / r - condH S ξ / r| = |condH R ξ - condH S ξ| / r := by
      rw [← sub_div, abs_div, abs_of_pos hr]
    rw [hrew]
    exact hgen _ (abs_nonneg _) hcap (abs_condH_sub_le R S ξ).2.2
  · intro hcap
    have hrew : |mutualI R ξ / r - mutualI S ξ / r| = |mutualI R ξ - mutualI S ξ| / r := by
      rw [← sub_div, abs_div, abs_of_pos hr]
    rw [hrew]
    exact hgen _ (abs_nonneg _) hcap (abs_mutualI_sub_le R S ξ).2.2

/-- **Actual `d`-Fold Hybrid-Reading Contraction (Projection, Mutual-Information, and Rohlin Distance):**
For ANY `d`-step hybrid sequence of finite readings `R 0, ..., R (Fin.last d)` on `Ω`:
1. `|condH (R 0) ξ - condH (R (Fin.last d)) ξ| ≤ ∑ k : Fin d, (condH (R k.castSucc) (R k.succ) + condH (R k.succ) (R k.castSucc))`,
2. `|mutualI (R 0) ξ - mutualI (R (Fin.last d)) ξ| ≤ ∑ k : Fin d, (condH (R k.castSucc) (R k.succ) + condH (R k.succ) (R k.castSucc))`,
3. For `0 < r`: `rohlinDist r (R 0) (R (Fin.last d)) ≤ ∑ k : Fin d, rohlinDist r (R k.castSucc) (R k.succ)`. -/
theorem hybrid_reading_grade_contraction [Nonempty Ω] {d : ℕ}
    (Alpha : Fin (d + 1) → Type*)
    [∀ k, Fintype (Alpha k)] [∀ k, DecidableEq (Alpha k)]
    (R : ∀ k : Fin (d + 1), Ω → Alpha k) (ξ : Ω → γ) :
    |condH (R 0) ξ - condH (R (Fin.last d)) ξ| ≤
      ∑ k : Fin d, (condH (R k.castSucc) (R k.succ) + condH (R k.succ) (R k.castSucc)) ∧
    |mutualI (R 0) ξ - mutualI (R (Fin.last d)) ξ| ≤
      ∑ k : Fin d, (condH (R k.castSucc) (R k.succ) + condH (R k.succ) (R k.castSucc)) ∧
    (∀ r : ℝ, 0 < r →
      rohlinDist r (R 0) (R (Fin.last d)) ≤
        ∑ k : Fin d, rohlinDist r (R k.castSucc) (R k.succ)) := by
  induction d with
  | zero =>
    refine ⟨by simp, by simp, fun r _ => ?_⟩
    simp only [Finset.univ_eq_empty, Finset.sum_empty]
    change rohlinDist r (R 0) (R 0) ≤ 0
    unfold rohlinDist rohlinDistSq
    have h0 : condH (R 0) (R 0) = 0 := (condH_of_deterministic_coarsening (R 0) id).2.1
    rw [h0, add_zero, zero_div, Real.sqrt_zero]
  | succ d ih =>
    let Alpha' : Fin (d + 1) → Type _ := fun k => Alpha k.castSucc
    let R' : ∀ k : Fin (d + 1), Ω → Alpha' k := fun k => R k.castSucc
    have hrec := ih Alpha' R'
    have hsum_split : ∀ (f : Fin (d + 1) → ℝ),
        (∑ k : Fin (d + 1), f k) = (∑ k : Fin d, f k.castSucc) + f (Fin.last d) :=
      fun f => Fin.sum_univ_castSucc f
    have hlast_succ : (Fin.last d).succ = Fin.last (d + 1) := rfl
    have hcast_succ : ∀ k : Fin d, k.succ.castSucc = k.castSucc.succ := fun k => by ext; rfl
    refine ⟨?_, ?_, fun r hr => ?_⟩
    · rw [hsum_split]
      have htri := abs_sub_le (condH (R 0) ξ) (condH (R (Fin.last d).castSucc) ξ)
        (condH (R (Fin.last (d + 1))) ξ)
      have hstep := (abs_condH_sub_le (R (Fin.last d).castSucc) (R (Fin.last (d + 1))) ξ).2.2
      have hih : |condH (R 0) ξ - condH (R (Fin.last d).castSucc) ξ| ≤
          ∑ k : Fin d, (condH (R k.castSucc.castSucc) (R k.castSucc.succ) +
            condH (R k.castSucc.succ) (R k.castSucc.castSucc)) := by
        have h := hrec.1
        refine h.trans_eq (Finset.sum_congr rfl fun k _ => ?_)
        have hk := hcast_succ k
        cases hk; rfl
      rw [hlast_succ]
      linarith
    · rw [hsum_split]
      have htri := abs_sub_le (mutualI (R 0) ξ) (mutualI (R (Fin.last d).castSucc) ξ)
        (mutualI (R (Fin.last (d + 1))) ξ)
      have hstep := (abs_mutualI_sub_le (R (Fin.last d).castSucc) (R (Fin.last (d + 1))) ξ).2.2
      have hih : |mutualI (R 0) ξ - mutualI (R (Fin.last d).castSucc) ξ| ≤
          ∑ k : Fin d, (condH (R k.castSucc.castSucc) (R k.castSucc.succ) +
            condH (R k.castSucc.succ) (R k.castSucc.castSucc)) := by
        have h := hrec.2.1
        refine h.trans_eq (Finset.sum_congr rfl fun k _ => ?_)
        have hk := hcast_succ k
        cases hk; rfl
      rw [hlast_succ]
      linarith
    · rw [hsum_split]
      have htri := (rohlinDist_metric_laws hr (R 0) (R (Fin.last d).castSucc)
        (R (Fin.last (d + 1)))).2.2.2.2.2
      have hih : rohlinDist r (R 0) (R (Fin.last d).castSucc) ≤
          ∑ k : Fin d, rohlinDist r (R k.castSucc.castSucc) (R k.castSucc.succ) := by
        have h := hrec.2.2 r hr
        refine h.trans_eq (Finset.sum_congr rfl fun k _ => ?_)
        have hk := hcast_succ k
        cases hk; rfl
      rw [hlast_succ]
      linarith

end RohlinGradeContractionPart2

/-! #### Part 3: Simultaneous Dual-Box Quotient & Subgroup Restriction Grade Calibration -/

section SimultaneousDualBoxCalibrationPart3

/-- **Uniform Dual-Box Subgroup Mutual-Information Calibration (`|log |(B+B) ∩ Δ| - I(T; Z)| ≤ a log 840`):**
For ALL dimensions `a : ℕ`, ALL box scales `16 ≤ Q` and `16 ≤ L`, and ALL subgroups
`Δ ≤ (Fin a → ZMod (Q * L))` with annihilator `H := pontryaginAnnihilator Δ`, doubled-box
subgroup count `K := (finsetAdd B B).filter (· ∈ Δ)`, box reading `T := torusBoxIdx L Q`, and
quotient label `Z := QuotientAddGroup.mk' H`:
  `|Real.log (K.card : ℝ) - mutualI T Z| ≤ (a : ℝ) * Real.log 840`. -/
theorem dual_box_subgroup_mutualI_calibration {a Q L : ℕ}
    (hQ : 16 ≤ Q) (hL : 16 ≤ L)
    (Δ : AddSubgroup (Fin a → ZMod (Q * L)))
    [DecidablePred (· ∈ Δ)]
    [DecidableEq ((Fin a → ZMod (Q * L)) ⧸ Δ)]
    [Fintype ((Fin a → ZMod (Q * L)) ⧸ pontryaginAnnihilator Δ)]
    [DecidableEq ((Fin a → ZMod (Q * L)) ⧸ pontryaginAnnihilator Δ)] :
    haveI : NeZero Q := ⟨by omega⟩
    haveI : NeZero (Q * L) := ⟨(Nat.mul_pos (by omega) (by omega)).ne'⟩
    let B : Finset (Fin a → ZMod (Q * L)) := periodicBox (p := a) (N := Q * L) Q
    let K : Finset (Fin a → ZMod (Q * L)) := (finsetAdd B B).filter (fun g => g ∈ Δ)
    |Real.log (K.card : ℝ) -
      mutualI (torusBoxIdx (k := a) L Q) (QuotientAddGroup.mk' (pontryaginAnnihilator Δ))| ≤
      (a : ℝ) * Real.log 840 := by
  have hQ_pos : 0 < Q := by omega
  have hL_pos : 0 < L := by omega
  have hQL_pos : 0 < Q * L := Nat.mul_pos hQ_pos hL_pos
  have : NeZero Q := ⟨hQ_pos.ne'⟩
  have : NeZero (Q * L) := ⟨hQL_pos.ne'⟩
  intro B K
  -- Step 1: `fiber_card_sandwich` for `QuotientAddGroup.mk' Δ` on symmetric `B`
  have hB_symm : ∀ s ∈ B, -s ∈ B := fun s hs => by
    have hs' := mem_periodicBox.mp hs
    rw [mem_periodicBox]
    have heq : torusDist (-s) 0 = torusDist s 0 := by
      unfold torusDist; congr 1; funext i; exact torusCoordDist_neg_zero (s i)
    rwa [heq]
  have hsand := fiber_card_sandwich (QuotientAddGroup.mk' Δ) B hB_symm
  have hK_eq : (finsetAdd B B).filter (fun g => QuotientAddGroup.mk' Δ g = 0) = K := by
    ext g
    simp only [K, Finset.mem_filter]
    exact and_congr_right fun _ => QuotientAddGroup.eq_zero_iff g
  rw [hK_eq] at hsand
  -- Step 2: `Q^a ≤ |q(B)| * |K| ≤ (7 * Q)^a`
  have hB_lo : Q ^ a ≤ B.card := (periodicBox_card_bounds (p := a) hQ_pos hL_pos).1
  have h3B_hi : (finsetAdd (finsetAdd B B) B).card ≤ (7 * Q) ^ a := by
    have hsub1 : finsetAdd B B ⊆ periodicBox (p := a) (N := Q * L) (Q + Q) :=
      finsetAdd_periodicBox_subset Q Q
    have hsub2 : finsetAdd (finsetAdd B B) B ⊆ periodicBox (p := a) (N := Q * L) (Q + Q + Q) := by
      intro z hz
      rcases mem_finsetAdd.mp hz with ⟨x, hx, y, hy, rfl⟩
      exact finsetAdd_periodicBox_subset (Q + Q) Q (mem_finsetAdd.mpr ⟨x, hsub1 hx, y, hy, rfl⟩)
    calc (finsetAdd (finsetAdd B B) B).card
        ≤ (periodicBox (p := a) (N := Q * L) (Q + Q + Q)).card := Finset.card_le_card hsub2
      _ ≤ (2 * (Q + Q + Q) + 1) ^ a := periodicBox_card_le
      _ ≤ (7 * Q) ^ a := Nat.pow_le_pow_left (by omega) a
  set qB := (B.image (QuotientAddGroup.mk' Δ)).card
  have hqB_pos : (0 : ℝ) < (qB : ℝ) := Nat.cast_pos.mpr (Finset.card_pos.mpr
    ⟨QuotientAddGroup.mk' Δ 0, Finset.mem_image_of_mem _ (zero_mem_periodicBox Q)⟩)
  have hK_pos : (0 : ℝ) < (K.card : ℝ) := Nat.cast_pos.mpr (Finset.card_pos.mpr
    ⟨0, Finset.mem_filter.mpr
      ⟨mem_finsetAdd.mpr ⟨0, zero_mem_periodicBox Q, 0, zero_mem_periodicBox Q, add_zero 0⟩,
       Δ.zero_mem⟩⟩)
  have hQa_pos : (0 : ℝ) < ((Q ^ a : ℕ) : ℝ) := by positivity
  have hlog_lo : (a : ℝ) * Real.log (Q : ℝ) ≤ Real.log (qB : ℝ) + Real.log (K.card : ℝ) := by
    have hR : ((Q ^ a : ℕ) : ℝ) ≤ (qB : ℝ) * (K.card : ℝ) := by
      exact_mod_cast hB_lo.trans hsand.1
    have hl := Real.log_le_log hQa_pos hR
    rw [Nat.cast_pow, Real.log_pow, Real.log_mul hqB_pos.ne' hK_pos.ne'] at hl
    exact hl
  have hlog_hi : Real.log (qB : ℝ) + Real.log (K.card : ℝ) ≤
      (a : ℝ) * Real.log (Q : ℝ) + (a : ℝ) * Real.log 7 := by
    have hR : (qB : ℝ) * (K.card : ℝ) ≤ ((7 * Q : ℕ) : ℝ) ^ a := by
      exact_mod_cast hsand.2.trans h3B_hi
    have hl := Real.log_le_log (mul_pos hqB_pos hK_pos) hR
    rw [Real.log_mul hqB_pos.ne' hK_pos.ne', Real.log_pow, Nat.cast_mul, Nat.cast_ofNat,
      Real.log_mul (by norm_num) (Nat.cast_pos.mpr hQ_pos).ne'] at hl
    linarith
  -- Step 3: Subtract `uniform_dual_box_condH_calibration`
  have hcal_raw := uniform_dual_box_condH_calibration (p := a) (Q := Q) (L := L) hQ hL Δ
  have hcal : |Real.log (qB : ℝ) -
      condH (torusBoxIdx (k := a) L Q) (QuotientAddGroup.mk' (pontryaginAnnihilator Δ))| ≤
      (a : ℝ) * Real.log 120 := by
    convert hcal_raw
  have hHT : shannonH (torusBoxIdx (k := a) L Q) = (a : ℝ) * Real.log (Q : ℝ) :=
    shannonH_torusBoxIdx a L Q hL_pos hQ_pos
  have hlog840 : Real.log 840 = Real.log 120 + Real.log 7 := by
    rw [← Real.log_mul (by norm_num) (by norm_num)]; norm_num
  have hcal_ab := abs_le.mp hcal
  have ha_nn : (0 : ℝ) ≤ (a : ℝ) := Nat.cast_nonneg a
  have hlog7_nn : 0 ≤ Real.log 7 := Real.log_nonneg (by norm_num)
  unfold mutualI
  rw [hHT, hlog840, mul_add, abs_le]
  constructor <;> nlinarith

/-- **Exact Squared Rohlin Shear-Displacement Identity (`condH R_P P_f + condH P_f R_P = 2 * D`):**
For ANY additive homomorphism `f : (Fin p → ZMod (Q * L)) →+ (Fin t → ZMod (Q * L))` (`0 < Q, L`),
setting `R_P(ξ, υ) = (R_A ξ, R_B υ)`, `P_f(ξ, υ) = (R_A (ξ + f^* υ), R_B υ)`,
`P_negf(ξ, υ) = (R_A (ξ - f^* υ), R_B υ)`, and `D = H(R_A ξ | R_A (ξ - f^* υ), R_B υ)`:
1. `condH R_P P_negf = D ∧ condH P_negf R_P = D ∧ condH R_P P_negf + condH P_negf R_P = 2 * D`,
2. `condH R_P P_f = D ∧ condH P_f R_P = D ∧ condH R_P P_f + condH P_f R_P = 2 * D`. -/
theorem dual_box_shear_rohlinDistSq_eq_two_D {p t Q L : ℕ}
    (hQ : 0 < Q) (hL : 0 < L)
    (f : (Fin p → ZMod (Q * L)) →+ (Fin t → ZMod (Q * L))) :
    haveI : NeZero Q := ⟨hQ.ne'⟩
    haveI : NeZero (Q * L) := ⟨(Nat.mul_pos hQ hL).ne'⟩
    let Ω := (Fin p → ZMod (Q * L)) × (Fin t → ZMod (Q * L))
    let R_A : (Fin p → ZMod (Q * L)) → (Fin p → ZMod Q) := torusBoxIdx (k := p) L Q
    let R_B : (Fin t → ZMod (Q * L)) → (Fin t → ZMod Q) := torusBoxIdx (k := t) L Q
    let R_P : Ω → (Fin p → ZMod Q) × (Fin t → ZMod Q) := fun w => (R_A w.1, R_B w.2)
    let P_f : Ω → (Fin p → ZMod Q) × (Fin t → ZMod Q) :=
      fun w => (R_A (w.1 + zmodHomAdjoint f w.2), R_B w.2)
    let P_negf : Ω → (Fin p → ZMod Q) × (Fin t → ZMod Q) :=
      fun w => (R_A (w.1 - zmodHomAdjoint f w.2), R_B w.2)
    let D : ℝ := condH (fun w : Ω => R_A w.1) (fun w : Ω => (R_A (w.1 - zmodHomAdjoint f w.2), R_B w.2))
    (condH R_P P_negf = D ∧ condH P_negf R_P = D ∧ condH R_P P_negf + condH P_negf R_P = 2 * D) ∧
    (condH R_P P_f = D ∧ condH P_f R_P = D ∧ condH R_P P_f + condH P_f R_P = 2 * D) := by
  have : NeZero Q := ⟨hQ.ne'⟩
  have : NeZero (Q * L) := ⟨(Nat.mul_pos hQ hL).ne'⟩
  intro Ω R_A R_B R_P P_f P_negf D
  let Φ : Ω ≃ Ω :=
    { toFun := fun w => (w.1 - zmodHomAdjoint f w.2, w.2)
      invFun := fun w => (w.1 + zmodHomAdjoint f w.2, w.2)
      left_inv := fun ⟨ξ, υ⟩ => by apply Prod.ext <;> simp
      right_inv := fun ⟨z, υ⟩ => by apply Prod.ext <;> simp }
  have hH_Pneg : shannonH P_negf = shannonH R_P := shannonH_comp_equiv Φ R_P
  have hH_Pf : shannonH P_f = shannonH R_P := shannonH_comp_equiv Φ.symm R_P
  have hcond_P_Pneg : condH R_P P_negf = D := by
    unfold condH D
    have hpair : shannonH (fun w : Ω => (R_P w, P_negf w)) =
        shannonH (fun w : Ω => (R_A w.1, (R_A (w.1 - zmodHomAdjoint f w.2), R_B w.2))) := by
      have h1 := (condH_of_deterministic_coarsening
        (fun w : Ω => (R_A w.1, (R_A (w.1 - zmodHomAdjoint f w.2), R_B w.2)))
        (fun q => q.2.2)).1
      let e : ((Fin p → ZMod Q) × (Fin t → ZMod Q)) × ((Fin p → ZMod Q) × (Fin t → ZMod Q)) ≃
          ((Fin p → ZMod Q) × ((Fin p → ZMod Q) × (Fin t → ZMod Q))) × (Fin t → ZMod Q) :=
        { toFun := fun q => ((q.1.1, q.2), q.1.2)
          invFun := fun q => ((q.1.1, q.2), q.1.2)
          left_inv := fun _ => rfl
          right_inv := fun _ => rfl }
      have h2 := (shannonH_and_condH_of_equiv
        (fun w : Ω => (R_P w, P_negf w))
        (fun w : Ω => ((R_A w.1, (R_A (w.1 - zmodHomAdjoint f w.2), R_B w.2)), R_B w.2))
        e (fun _ => rfl)).1
      exact h2.trans h1
    rw [hpair]; rfl
  have hcond_Pneg_P : condH P_negf R_P = D := by
    unfold condH
    rw [shannonH_prod_comm, ← hH_Pneg]
    exact hcond_P_Pneg
  have hpair_Pf : shannonH (fun w : Ω => (R_P w, P_f w)) = shannonH (fun w : Ω => (R_P w, P_negf w)) := by
    have htr : shannonH (fun w : Ω => (P_negf w, R_P w)) =
        shannonH (fun w : Ω => (R_P w, P_f w)) := by
      have heq : (fun w : Ω => (P_negf w, R_P w)) = fun w : Ω => (R_P (Φ w), P_f (Φ w)) := by
        funext ⟨ξ, υ⟩
        simp [P_negf, R_P, P_f, Φ]
      rw [heq]
      exact shannonH_comp_equiv Φ (fun w : Ω => (R_P w, P_f w))
    rw [← htr, shannonH_prod_comm]
  have hcond_P_Pf : condH R_P P_f = D := by
    unfold condH
    rw [hpair_Pf, hH_Pf, ← hH_Pneg]
    exact hcond_P_Pneg
  have hcond_Pf_P : condH P_f R_P = D := by
    unfold condH
    rw [shannonH_prod_comm, hpair_Pf, ← hH_Pneg]
    exact hcond_P_Pneg
  exact ⟨⟨hcond_P_Pneg, hcond_Pneg_P, by linarith⟩,
    ⟨hcond_P_Pf, hcond_Pf_P, by linarith⟩⟩

private lemma zmodHomAdjoint_neg {p t N : ℕ}
    (f : (Fin p → ZMod N) →+ (Fin t → ZMod N)) (υ : Fin t → ZMod N) :
    zmodHomAdjoint (-f) υ = -zmodHomAdjoint f υ := by
  funext j
  change (∑ i : Fin t, υ i * (-f (Pi.single j 1) i)) = -(∑ i : Fin t, υ i * f (Pi.single j 1) i)
  simp only [mul_neg, Finset.sum_neg_distrib]

private def finSumProdAddEquiv (p t N : ℕ) :
    (Fin (p + t) → ZMod N) ≃+ ((Fin p → ZMod N) × (Fin t → ZMod N)) where
  toFun x := (fun j => x ⟨j.1, by omega⟩, fun i => x ⟨p + i.1, by omega⟩)
  invFun w k := if h : k.1 < p then w.1 ⟨k.1, h⟩ else w.2 ⟨k.1 - p, by omega⟩
  left_inv x := by
    funext k
    by_cases h : k.1 < p
    · simp [h]
    · have hsub : p + (k.1 - p) = k.1 := by omega
      simp [h, hsub]
  right_inv w := by
    rcases w with ⟨u, v⟩
    apply Prod.ext
    · funext j; simp [j.2]
    · funext i
      have hnot : ¬ (p + i.1 < p) := by omega
      simp [hnot]
  map_add' _ _ := by ext <;> rfl

private lemma graphQuot_annihilator_eq_ker {p t N : ℕ} [NeZero N]
    (g : (Fin p → ZMod N) →+ (Fin t → ZMod N)) :
    let eProd := finSumProdAddEquiv p t N
    let q_g : (Fin (p + t) → ZMod N) →+ (Fin t → ZMod N) :=
      { toFun := fun x => g (eProd x).1 + (eProd x).2
        map_zero' := by simp
        map_add' := fun x y => by
          change g ((eProd x).1 + (eProd y).1) + ((eProd x).2 + (eProd y).2) = _
          rw [map_add]; abel }
    let Z_g : (Fin (p + t) → ZMod N) →+ (Fin p → ZMod N) :=
      { toFun := fun x => (eProd x).1 - zmodHomAdjoint g (eProd x).2
        map_zero' := by simp
        map_add' := fun x y => by
          change ((eProd x).1 + (eProd y).1) - zmodHomAdjoint g ((eProd x).2 + (eProd y).2) = _
          rw [map_add]; abel }
    Function.Surjective q_g ∧ Function.Surjective Z_g ∧ pontryaginAnnihilator q_g.ker = Z_g.ker := by
  intro eProd q_g Z_g
  refine ⟨fun v => ⟨eProd.symm (0, v), by
      change g (eProd (eProd.symm (0, v))).1 + (eProd (eProd.symm (0, v))).2 = v; simp⟩,
    fun z => ⟨eProd.symm (z, 0), by
      change (eProd (eProd.symm (z, 0))).1 - zmodHomAdjoint g (eProd (eProd.symm (z, 0))).2 = z; simp⟩,
    ?_⟩
  ext x
  simp only [pontryaginAnnihilator, AddSubgroup.mem_mk, AddMonoidHom.mem_ker]
  constructor
  · intro hx
    funext j
    let y := eProd.symm (Pi.single j 1, -g (Pi.single j 1))
    have hy : y ∈ q_g.ker := by
      change g (eProd (eProd.symm _)).1 + (eProd (eProd.symm _)).2 = 0
      rw [eProd.apply_symm_apply]; simp
    have hdot := hx y hy
    have hsplit : (∑ k : Fin (p + t), x k * y k) =
        (∑ r : Fin p, (eProd x).1 r * (eProd y).1 r) +
        (∑ i : Fin t, (eProd x).2 i * (eProd y).2 i) := by
      let eSum : Fin p ⊕ Fin t ≃ Fin (p + t) := finSumFinEquiv
      rw [← Fintype.sum_equiv eSum _ (fun k => x k * y k) (fun _ => rfl), Fintype.sum_sum_type]; rfl
    rw [hsplit] at hdot
    have hy_prod : eProd y = (Pi.single j 1, -g (Pi.single j 1)) := eProd.apply_symm_apply _
    rw [hy_prod] at hdot; dsimp only at hdot
    have h1 : (∑ r : Fin p, (eProd x).1 r * Pi.single (M := fun _ : Fin p => ZMod N) j 1 r) =
        (eProd x).1 j := by
      rw [Finset.sum_eq_single j]
      · simp
      · intro r _ hrj; simp [Pi.single_eq_of_ne hrj]
      · intro hj; exact (hj (Finset.mem_univ j)).elim
    have h2 : (∑ i : Fin t, (eProd x).2 i * (-g (Pi.single j 1)) i) =
        -zmodHomAdjoint g (eProd x).2 j := by
      simp only [Pi.neg_apply, mul_neg, Finset.sum_neg_distrib, zmodHomAdjoint,
        AddMonoidHom.coe_mk, ZeroHom.coe_mk]
    rw [h1, h2] at hdot
    change (eProd x).1 j - zmodHomAdjoint g (eProd x).2 j = 0
    simpa [sub_eq_add_neg] using hdot
  · intro hx y hy
    have hy_eq : (eProd y).2 = -g (eProd y).1 := eq_neg_of_add_eq_zero_right hy
    have hsplit : (∑ k : Fin (p + t), x k * y k) =
        (∑ r : Fin p, (eProd x).1 r * (eProd y).1 r) +
        (∑ i : Fin t, (eProd x).2 i * (eProd y).2 i) := by
      let eSum : Fin p ⊕ Fin t ≃ Fin (p + t) := finSumFinEquiv
      rw [← Fintype.sum_equiv eSum _ (fun k => x k * y k) (fun _ => rfl), Fintype.sum_sum_type]; rfl
    rw [hsplit, hy_eq]
    have h2 : (∑ i : Fin t, (eProd x).2 i * (-g (eProd y).1) i) =
        -(∑ r : Fin p, zmodHomAdjoint g (eProd x).2 r * (eProd y).1 r) := by
      simp only [Pi.neg_apply, mul_neg, Finset.sum_neg_distrib]
      rw [zmodHomAdjoint_dot]
    rw [h2, ← sub_eq_add_neg, ← Finset.sum_sub_distrib]
    have hx_eq : (eProd x).1 = zmodHomAdjoint g (eProd x).2 := sub_eq_zero.mp hx
    rw [hx_eq]; simp

/-- **Simultaneous Dual-Box Quotient & Graph-Subgroup Grade Calibration on One Product Reading:**
For ALL dimensions `p, t : ℕ`, ALL box scales `16 ≤ Q, L`, and ANY additive homomorphism
`f : (Fin p → ZMod (Q * L)) →+ (Fin t → ZMod (Q * L))`, with product box reading
`R_P(ξ, υ) = (R_A ξ, R_B υ)`, forward-sheared reading `P_f(ξ, υ) = R_P(ξ + f^* υ, υ)`,
inverse-sheared reading `P_negf(ξ, υ) = R_P(ξ - f^* υ, υ)`, image sumset `f(U) + V`, and
doubled-box graph subgroup `K_graph := (2 B_{p+t}) ∩ graph(f)`:
1. Both squared Rohlin displacements equal `2 * D`:
   `condH R_P P_f + condH P_f R_P = 2 * D ∧ condH R_P P_negf + condH P_negf R_P = 2 * D`,
2. Exact baseline grades at `f = 0`:
   `condH R_P Prod.fst = t * Real.log Q ∧ mutualI R_P Prod.fst = p * Real.log Q`,
3. Projection quotient grade calibration on `P_f` (within `(p + t) * log 120`):
   `|Real.log |f(U) + V| - condH P_f Prod.fst| ≤ (p + t) * Real.log 120`,
4. First-axis graph-subgroup grade calibration on `P_negf` (within `(p + t) * log 840`):
   `|Real.log |K_graph| - mutualI P_negf Prod.fst| ≤ (p + t) * Real.log 840`,
5. Sharp grade-stability bounds on the SAME reading `R_P`:
   `|condH P_f Prod.fst - condH R_P Prod.fst| ≤ D ∧ |mutualI P_negf Prod.fst - mutualI R_P Prod.fst| ≤ D`. -/
theorem dual_box_simultaneous_quotient_and_subgroup_calibration {p t Q L : ℕ}
    (hQ : 16 ≤ Q) (hL : 16 ≤ L)
    (f : (Fin p → ZMod (Q * L)) →+ (Fin t → ZMod (Q * L))) :
    haveI : NeZero Q := ⟨by omega⟩
    haveI : NeZero (Q * L) := ⟨(Nat.mul_pos (by omega) (by omega)).ne'⟩
    let Ω := (Fin p → ZMod (Q * L)) × (Fin t → ZMod (Q * L))
    let U : Finset (Fin p → ZMod (Q * L)) := periodicBox (p := p) (N := Q * L) Q
    let V : Finset (Fin t → ZMod (Q * L)) := periodicBox (p := t) (N := Q * L) Q
    let fU_add_V : Finset (Fin t → ZMod (Q * L)) := (U ×ˢ V).image (fun uv => f uv.1 + uv.2)
    let B : Finset (Fin (p + t) → ZMod (Q * L)) := periodicBox (p := p + t) (N := Q * L) Q
    let K_graph : Finset (Fin (p + t) → ZMod (Q * L)) :=
      (finsetAdd B B).filter (fun x =>
        (fun i : Fin t => x ⟨p + i.1, by omega⟩) = f (fun j : Fin p => x ⟨j.1, by omega⟩))
    let R_A : (Fin p → ZMod (Q * L)) → (Fin p → ZMod Q) := torusBoxIdx (k := p) L Q
    let R_B : (Fin t → ZMod (Q * L)) → (Fin t → ZMod Q) := torusBoxIdx (k := t) L Q
    let R_P : Ω → (Fin p → ZMod Q) × (Fin t → ZMod Q) := fun w => (R_A w.1, R_B w.2)
    let P_f : Ω → (Fin p → ZMod Q) × (Fin t → ZMod Q) :=
      fun w => (R_A (w.1 + zmodHomAdjoint f w.2), R_B w.2)
    let P_negf : Ω → (Fin p → ZMod Q) × (Fin t → ZMod Q) :=
      fun w => (R_A (w.1 - zmodHomAdjoint f w.2), R_B w.2)
    let D : ℝ := condH (fun w : Ω => R_A w.1) (fun w : Ω => (R_A (w.1 - zmodHomAdjoint f w.2), R_B w.2))
    (condH R_P P_f + condH P_f R_P = 2 * D ∧ condH R_P P_negf + condH P_negf R_P = 2 * D) ∧
    (condH R_P Prod.fst = (t : ℝ) * Real.log (Q : ℝ) ∧
     mutualI R_P Prod.fst = (p : ℝ) * Real.log (Q : ℝ)) ∧
    |Real.log (fU_add_V.card : ℝ) - condH P_f Prod.fst| ≤ ((p + t : ℕ) : ℝ) * Real.log 120 ∧
    |Real.log (K_graph.card : ℝ) - mutualI P_negf Prod.fst| ≤ ((p + t : ℕ) : ℝ) * Real.log 840 ∧
    (|condH P_f Prod.fst - condH R_P Prod.fst| ≤ D ∧
     |mutualI P_negf Prod.fst - mutualI R_P Prod.fst| ≤ D) := by
  classical
  have hQ_pos : 0 < Q := by omega
  have hL_pos : 0 < L := by omega
  have hQL_pos : 0 < Q * L := Nat.mul_pos hQ_pos hL_pos
  have : NeZero Q := ⟨hQ_pos.ne'⟩
  have : NeZero (Q * L) := ⟨hQL_pos.ne'⟩
  intro Ω U V fU_add_V B K_graph R_A R_B R_P P_f P_negf D
  -- (1) Exact Rohlin squared displacements
  have hroh := dual_box_shear_rohlinDistSq_eq_two_D hQ_pos hL_pos f
  -- (2) Exact baseline grades at `f = 0`
  have hbase_cond : condH R_P Prod.fst = (t : ℝ) * Real.log (Q : ℝ) := by
    unfold condH
    have h1 : shannonH (fun w : Ω => (R_P w, w.1)) =
        shannonH (id : (Fin p → ZMod (Q * L)) → _) + shannonH R_B := by
      have hco : shannonH (fun w : Ω => ((w.1, R_B w.2), R_A w.1)) =
          shannonH (fun w : Ω => (w.1, R_B w.2)) :=
        (condH_of_deterministic_coarsening (fun w : Ω => (w.1, R_B w.2)) (fun q => R_A q.1)).1
      let e : ((Fin p → ZMod Q) × (Fin t → ZMod Q)) × (Fin p → ZMod (Q * L)) ≃
          ((Fin p → ZMod (Q * L)) × (Fin t → ZMod Q)) × (Fin p → ZMod Q) :=
        { toFun := fun q => ((q.2, q.1.2), q.1.1)
          invFun := fun q => ((q.2, q.1.2), q.1.1)
          left_inv := fun _ => rfl
          right_inv := fun _ => rfl }
      have hsw := (shannonH_and_condH_of_equiv
        (fun w : Ω => (R_P w, w.1))
        (fun w : Ω => ((w.1, R_B w.2), R_A w.1)) e (fun _ => rfl)).1
      rw [hsw, hco]
      exact shannonH_prod_independent (id : (Fin p → ZMod (Q * L)) → _) R_B
    have h2 : shannonH (Prod.fst : Ω → Fin p → ZMod (Q * L)) =
        shannonH (id : (Fin p → ZMod (Q * L)) → _) := by
      have hp := (shannonH_and_condH_of_equiv (Prod.fst : Ω → Fin p → ZMod (Q * L))
        (fun w : Ω => (id w.1, (fun _ : Fin t → ZMod (Q * L) => ()) w.2))
        (Equiv.prodPUnit _).symm (fun _ => rfl)).1
      have hind_u := shannonH_prod_independent (id : (Fin p → ZMod (Q * L)) → _)
        (fun _ : Fin t → ZMod (Q * L) => ())
      have hu : shannonH (fun _ : Fin t → ZMod (Q * L) => ()) = 0 := by
        unfold shannonH
        simp only [Finset.univ_unique, PUnit.default_eq_unit, Finset.sum_singleton]
        have hp1 : readingProb (fun _ : Fin t → ZMod (Q * L) => ()) () = 1 := by
          unfold readingProb readingFiber
          simp only [Finset.filter_true, Finset.card_univ]
          exact div_self (Nat.cast_ne_zero.mpr Fintype.card_ne_zero)
        rw [hp1, Real.log_one, mul_zero, neg_zero]
      rw [hp, hind_u, hu, add_zero]
    rw [h1, h2, add_sub_cancel_left]
    exact shannonH_torusBoxIdx t L Q hL_pos hQ_pos
  have hbase_mut : mutualI R_P Prod.fst = (p : ℝ) * Real.log (Q : ℝ) := by
    unfold mutualI
    rw [hbase_cond, shannonH_prod_independent R_A R_B,
      shannonH_torusBoxIdx p L Q hL_pos hQ_pos, shannonH_torusBoxIdx t L Q hL_pos hQ_pos]
    ring
  let eProd := finSumProdAddEquiv p t (Q * L)
  let eBox : (Fin (p + t) → ZMod Q) ≃ (Fin p → ZMod Q) × (Fin t → ZMod Q) :=
    (finSumProdAddEquiv p t Q).toEquiv
  -- (3) Projection quotient grade calibration on `P_f`
  have hcal_quot : |Real.log (fU_add_V.card : ℝ) - condH P_f Prod.fst| ≤
      ((p + t : ℕ) : ℝ) * Real.log 120 := by
    let q_f : (Fin (p + t) → ZMod (Q * L)) →+ (Fin t → ZMod (Q * L)) :=
      { toFun := fun x => f (eProd x).1 + (eProd x).2
        map_zero' := by simp
        map_add' := fun x y => by
          change f ((eProd x).1 + (eProd y).1) + ((eProd x).2 + (eProd y).2) = _
          rw [map_add]; abel }
    let Z_f : (Fin (p + t) → ZMod (Q * L)) →+ (Fin p → ZMod (Q * L)) :=
      { toFun := fun x => (eProd x).1 - zmodHomAdjoint f (eProd x).2
        map_zero' := by simp
        map_add' := fun x y => by
          change ((eProd x).1 + (eProd y).1) - zmodHomAdjoint f ((eProd x).2 + (eProd y).2) = _
          rw [map_add]; abel }
    have hka := graphQuot_annihilator_eq_ker f
    have hcard_eq : (B.image (QuotientAddGroup.mk' q_f.ker)).card = fU_add_V.card := by
      let eQ := QuotientAddGroup.quotientKerEquivOfSurjective q_f hka.1
      have hbox_iff : ∀ x : Fin (p + t) → ZMod (Q * L), x ∈ B ↔ eProd x ∈ U ×ˢ V := by
        intro x
        rw [Finset.mem_product]
        simp only [B, periodicBox, U, V, Finset.mem_filter, Finset.mem_univ, true_and,
          torusDist, Finset.sup_le_iff]
        constructor
        · intro hx
          exact ⟨fun j _ => hx ⟨j.1, by omega⟩ trivial, fun i _ => hx ⟨p + i.1, by omega⟩ trivial⟩
        · rintro ⟨hu, hv⟩ k _
          by_cases hk : k.1 < p
          · exact hu ⟨k.1, hk⟩ trivial
          · have hidx : (⟨p + (k.1 - p), by omega⟩ : Fin (p + t)) = k := Fin.ext (by dsimp; omega)
            have h := hv ⟨k.1 - p, by omega⟩ trivial
            rwa [show (eProd x).2 ⟨k.1 - p, by omega⟩ = x k from congrArg x hidx] at h
      refine Finset.card_bij (fun y _ => eQ y) ?_ ?_ ?_
      · intro y hy
        rcases Finset.mem_image.mp hy with ⟨x, hx, rfl⟩
        exact Finset.mem_image.mpr ⟨eProd x, (hbox_iff x).mp hx, rfl⟩
      · intro _ _ _ _ h; exact eQ.injective h
      · intro z hz
        rcases Finset.mem_image.mp hz with ⟨uv, huv, rfl⟩
        refine ⟨QuotientAddGroup.mk' q_f.ker (eProd.symm uv), ?_, ?_⟩
        · exact Finset.mem_image.mpr ⟨eProd.symm uv, (hbox_iff _).mpr (by rwa [eProd.apply_symm_apply]), rfl⟩
        · change f (eProd (eProd.symm uv)).1 + (eProd (eProd.symm uv)).2 = f uv.1 + uv.2
          rw [eProd.apply_symm_apply]
    have hcal_raw := uniform_dual_box_condH_calibration (p := p + t) (Q := Q) (L := L) hQ hL q_f.ker
    have hcal : |Real.log (fU_add_V.card : ℝ) -
        condH (torusBoxIdx (k := p + t) L Q) (QuotientAddGroup.mk' (pontryaginAnnihilator q_f.ker))| ≤
        ((p + t : ℕ) : ℝ) * Real.log 120 := by
      rw [← hcard_eq]; convert hcal_raw
    let eZ : ((Fin (p + t) → ZMod (Q * L)) ⧸ pontryaginAnnihilator q_f.ker) ≃ (Fin p → ZMod (Q * L)) :=
      (QuotientAddGroup.quotientAddEquivOfEq hka.2.2).toEquiv.trans
        (QuotientAddGroup.quotientKerEquivOfSurjective Z_f hka.2.1).toEquiv
    let Φ_f : Ω ≃ Ω :=
      { toFun := fun w => (w.1 + zmodHomAdjoint f w.2, w.2)
        invFun := fun w => (w.1 - zmodHomAdjoint f w.2, w.2)
        left_inv := fun ⟨ξ, υ⟩ => by apply Prod.ext <;> simp
        right_inv := fun ⟨z, υ⟩ => by apply Prod.ext <;> simp }
    have hcond_eq : condH (torusBoxIdx (k := p + t) L Q)
        (QuotientAddGroup.mk' (pontryaginAnnihilator q_f.ker)) = condH P_f Prod.fst := by
      unfold condH
      have hH1 : shannonH (fun x => (torusBoxIdx (k := p + t) L Q x,
            QuotientAddGroup.mk' (pontryaginAnnihilator q_f.ker) x)) =
          shannonH (fun w : Ω => (P_f w, w.1)) := by
        have h1 := (shannonH_and_condH_of_equiv
          (fun x => (torusBoxIdx (k := p + t) L Q x,
            QuotientAddGroup.mk' (pontryaginAnnihilator q_f.ker) x))
          (fun x => (R_P (eProd x), (eProd x).1 - zmodHomAdjoint f (eProd x).2))
          (eBox.prodCongr eZ) (fun _ => rfl)).1
        have h2 := h1.trans (shannonH_comp_equiv eProd.toEquiv
          (fun w : Ω => (R_P w, w.1 - zmodHomAdjoint f w.2)))
        have h3 : shannonH (fun w : Ω => (P_f w, w.1)) =
            shannonH (fun w : Ω => (R_P w, w.1 - zmodHomAdjoint f w.2)) := by
          have heq : (fun w : Ω => (P_f w, w.1)) =
              fun w : Ω => (R_P (Φ_f w), (Φ_f w).1 - zmodHomAdjoint f (Φ_f w).2) := by
            funext ⟨ξ, υ⟩; simp [P_f, R_P, Φ_f]
          conv_lhs => rw [heq]
          exact shannonH_comp_equiv Φ_f (fun w : Ω => (R_P w, w.1 - zmodHomAdjoint f w.2))
        exact h2.trans h3.symm
      have hH2 : shannonH (QuotientAddGroup.mk' (pontryaginAnnihilator q_f.ker)) =
          shannonH (Prod.fst : Ω → Fin p → ZMod (Q * L)) := by
        have h1 := (shannonH_and_condH_of_equiv
          (QuotientAddGroup.mk' (pontryaginAnnihilator q_f.ker))
          (fun x => (eProd x).1 - zmodHomAdjoint f (eProd x).2) eZ (fun _ => rfl)).1
        have h2 := h1.trans (shannonH_comp_equiv eProd.toEquiv
          (fun w : Ω => w.1 - zmodHomAdjoint f w.2))
        have h3 : shannonH (Prod.fst : Ω → Fin p → ZMod (Q * L)) =
            shannonH (fun w : Ω => w.1 - zmodHomAdjoint f w.2) := by
          have heq : (Prod.fst : Ω → Fin p → ZMod (Q * L)) =
              fun w : Ω => (Φ_f w).1 - zmodHomAdjoint f (Φ_f w).2 := by
            funext ⟨ξ, υ⟩; simp [Φ_f]
          conv_lhs => rw [heq]
          exact shannonH_comp_equiv Φ_f (fun w : Ω => w.1 - zmodHomAdjoint f w.2)
        exact h2.trans h3.symm
      rw [hH1, hH2]
    rwa [hcond_eq] at hcal
  -- (4) First-axis graph-subgroup grade calibration on `P_negf`
  have hcal_sub : |Real.log (K_graph.card : ℝ) - mutualI P_negf Prod.fst| ≤
      ((p + t : ℕ) : ℝ) * Real.log 840 := by
    let q_negf : (Fin (p + t) → ZMod (Q * L)) →+ (Fin t → ZMod (Q * L)) :=
      { toFun := fun x => (-f) (eProd x).1 + (eProd x).2
        map_zero' := by simp
        map_add' := fun x y => by
          change (-f) ((eProd x).1 + (eProd y).1) + ((eProd x).2 + (eProd y).2) = _
          rw [map_add]; abel }
    let Z_negf : (Fin (p + t) → ZMod (Q * L)) →+ (Fin p → ZMod (Q * L)) :=
      { toFun := fun x => (eProd x).1 - zmodHomAdjoint (-f) (eProd x).2
        map_zero' := by simp
        map_add' := fun x y => by
          change ((eProd x).1 + (eProd y).1) - zmodHomAdjoint (-f) ((eProd x).2 + (eProd y).2) = _
          rw [map_add]; abel }
    have hka := graphQuot_annihilator_eq_ker (-f)
    have hK_eq : (finsetAdd B B).filter (fun g => g ∈ q_negf.ker) = K_graph := by
      ext x
      simp only [K_graph, Finset.mem_filter, AddMonoidHom.mem_ker]
      refine and_congr_right fun _ => ?_
      change -(f (eProd x).1) + (eProd x).2 = 0 ↔ (eProd x).2 = f (eProd x).1
      constructor
      · intro h0; exact eq_of_sub_eq_zero (by simpa [sub_eq_add_neg, add_comm] using h0)
      · intro heq; rw [heq, neg_add_cancel]
    have hcal_raw := dual_box_subgroup_mutualI_calibration (a := p + t) (Q := Q) (L := L) hQ hL q_negf.ker
    have hcal : |Real.log (K_graph.card : ℝ) -
        mutualI (torusBoxIdx (k := p + t) L Q)
          (QuotientAddGroup.mk' (pontryaginAnnihilator q_negf.ker))| ≤
        ((p + t : ℕ) : ℝ) * Real.log 840 := by
      rw [← hK_eq]; convert hcal_raw
    let eZ : ((Fin (p + t) → ZMod (Q * L)) ⧸ pontryaginAnnihilator q_negf.ker) ≃ (Fin p → ZMod (Q * L)) :=
      (QuotientAddGroup.quotientAddEquivOfEq hka.2.2).toEquiv.trans
        (QuotientAddGroup.quotientKerEquivOfSurjective Z_negf hka.2.1).toEquiv
    let Φ_negf : Ω ≃ Ω :=
      { toFun := fun w => (w.1 - zmodHomAdjoint f w.2, w.2)
        invFun := fun w => (w.1 + zmodHomAdjoint f w.2, w.2)
        left_inv := fun ⟨ξ, υ⟩ => by apply Prod.ext <;> simp
        right_inv := fun ⟨z, υ⟩ => by apply Prod.ext <;> simp }
    have hmut_eq : mutualI (torusBoxIdx (k := p + t) L Q)
        (QuotientAddGroup.mk' (pontryaginAnnihilator q_negf.ker)) = mutualI P_negf Prod.fst := by
      unfold mutualI condH
      have hHT : shannonH (torusBoxIdx (k := p + t) L Q) = shannonH P_negf := by
        have h1 := (shannonH_and_condH_of_equiv (torusBoxIdx (k := p + t) L Q)
          (fun x => R_P (eProd x)) eBox (fun _ => rfl)).1
        have h2 := h1.trans (shannonH_comp_equiv eProd.toEquiv R_P)
        exact h2.trans (shannonH_comp_equiv Φ_negf R_P).symm
      have hH1 : shannonH (fun x => (torusBoxIdx (k := p + t) L Q x,
            QuotientAddGroup.mk' (pontryaginAnnihilator q_negf.ker) x)) =
          shannonH (fun w : Ω => (P_negf w, w.1)) := by
        have h1 := (shannonH_and_condH_of_equiv
          (fun x => (torusBoxIdx (k := p + t) L Q x,
            QuotientAddGroup.mk' (pontryaginAnnihilator q_negf.ker) x))
          (fun x => (R_P (eProd x), (eProd x).1 + zmodHomAdjoint f (eProd x).2))
          (eBox.prodCongr eZ) (fun x => Prod.ext rfl (by
            change Z_negf x = (eProd x).1 + zmodHomAdjoint f (eProd x).2
            dsimp only [Z_negf, AddMonoidHom.coe_mk, ZeroHom.coe_mk]
            rw [zmodHomAdjoint_neg, sub_neg_eq_add]))).1
        have h2 := h1.trans (shannonH_comp_equiv eProd.toEquiv
          (fun w : Ω => (R_P w, w.1 + zmodHomAdjoint f w.2)))
        have h3 : shannonH (fun w : Ω => (P_negf w, w.1)) =
            shannonH (fun w : Ω => (R_P w, w.1 + zmodHomAdjoint f w.2)) := by
          have heq : (fun w : Ω => (P_negf w, w.1)) =
              fun w : Ω => (R_P (Φ_negf w), (Φ_negf w).1 + zmodHomAdjoint f (Φ_negf w).2) := by
            funext ⟨ξ, υ⟩; simp [P_negf, R_P, Φ_negf]
          conv_lhs => rw [heq]
          exact shannonH_comp_equiv Φ_negf (fun w : Ω => (R_P w, w.1 + zmodHomAdjoint f w.2))
        exact h2.trans h3.symm
      have hH2 : shannonH (QuotientAddGroup.mk' (pontryaginAnnihilator q_negf.ker)) =
          shannonH (Prod.fst : Ω → Fin p → ZMod (Q * L)) := by
        have h1 := (shannonH_and_condH_of_equiv
          (QuotientAddGroup.mk' (pontryaginAnnihilator q_negf.ker))
          (fun x => (eProd x).1 + zmodHomAdjoint f (eProd x).2) eZ (fun x => by
            change Z_negf x = (eProd x).1 + zmodHomAdjoint f (eProd x).2
            dsimp only [Z_negf, AddMonoidHom.coe_mk, ZeroHom.coe_mk]
            rw [zmodHomAdjoint_neg, sub_neg_eq_add])).1
        have h2 := h1.trans (shannonH_comp_equiv eProd.toEquiv
          (fun w : Ω => w.1 + zmodHomAdjoint f w.2))
        have h3 : shannonH (Prod.fst : Ω → Fin p → ZMod (Q * L)) =
            shannonH (fun w : Ω => w.1 + zmodHomAdjoint f w.2) := by
          have heq : (Prod.fst : Ω → Fin p → ZMod (Q * L)) =
              fun w : Ω => (Φ_negf w).1 + zmodHomAdjoint f (Φ_negf w).2 := by
            funext ⟨ξ, υ⟩; simp [Φ_negf]
          conv_lhs => rw [heq]
          exact shannonH_comp_equiv Φ_negf (fun w : Ω => w.1 + zmodHomAdjoint f w.2)
        exact h2.trans h3.symm
      rw [hHT, hH1, hH2]
    rwa [hmut_eq] at hcal
  -- (5) Sharp grade-stability bounds (`≤ D`) from Part 2
  have hstab_cond : |condH P_f Prod.fst - condH R_P Prod.fst| ≤ D := by
    have h := (abs_condH_sub_le P_f R_P Prod.fst).2.1
    rw [hroh.2.2.1, hroh.2.1, max_self] at h
    exact h
  have hstab_mut : |mutualI P_negf Prod.fst - mutualI R_P Prod.fst| ≤ D := by
    have h := (abs_mutualI_sub_le P_negf R_P Prod.fst).2.1
    rw [hroh.1.2.1, hroh.1.1, max_self] at h
    exact h
  exact ⟨⟨hroh.2.2.2, hroh.1.2.2⟩, ⟨hbase_cond, hbase_mut⟩, hcal_quot, hcal_sub,
    ⟨hstab_cond, hstab_mut⟩⟩

end SimultaneousDualBoxCalibrationPart3

end

end IntegralMTBrauer
