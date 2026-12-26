-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import IntegralMTBrauer.Defs.C97Interfaces
public import IntegralMTBrauer.C97.C97_QuotientSeparation
public import IntegralMTBrauer.C97.C97_FiniteWireRealization
public import IntegralMTBrauer.C97.C97_MixedMarkerAndArrows
public import IntegralMTBrauer.C97.C97_BoxWireModel
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Data.ZMod.Basic

import Mathlib.Tactic

namespace IntegralMTBrauer

@[expose] public section

/-! ### Column Graph-Quotient & Graph-Subgroup Arrow Deductions + Finite Dual-Box Linear Calibration
(`v1` lines 1421–1474; M §5.1, §9.2d)

1. **Part 1 (Concrete `MixedSubquotSeq` Column Direct-Sum & Graph Maps on `2 + 2 * n`):**
   - `colInlSeqHom : G_2 →+ G_{2+2n}`, `colInrSeqHom : G_{2n} →+ G_{2+2n}`,
     `colFstSeqHom : G_{2+2n} →+ G_2`, `colSndSeqHom : G_{2+2n} →+ G_{2n}`, satisfying all exact
     biproduct identities (`colFst ∘ colInl = id`, `colSnd ∘ colInr = id`, `colFst ∘ colInr = 0`,
     `colSnd ∘ colInl = 0`).
   - `colGraphShearSeqHom cSeq : G_{2+2n} →+ G_{2+2n}` sending `(u, v) ↦ (u, v + c·u)` on both
     real copies (bijective with inverse `colGraphShearSeqHom (-cSeq)` and `0 ↦ id`).
   - `colGraphQuotSeqHom cSeq := colSndSeqHom ∘ colGraphShearSeqHom cSeq` (split surjective,
     `colGraphQuotSeqHom cSeq ∘ colInrSeqHom = id`, `colGraphQuotSeqHom cSeq ∘ colInlSeqHom =
     singleColSeqHom cSeq`).
   - `colGraphInclSeqHom cSeq := colGraphShearSeqHom cSeq ∘ colInlSeqHom` (`u ↦ (u, c·u)`, split
     injective, `colFstSeqHom ∘ colGraphInclSeqHom cSeq = id`, `colSndSeqHom ∘ colGraphInclSeqHom
     cSeq = singleColSeqHom cSeq`).
2. **Part 2 (Abstract Wire-Order Arrow Deductions — Both Quotient & Graph-Subgroup Routes):**
   - **Quotient Route (`col_arrow_of_graph_quotient_size_le`, `col_arrow_of_graph_quotient_vanishing_disp`,
     and cast wrappers):** from a product state `P` on `G_{2+2n}` with `colInl : X → P`,
     `colInr : Y → P`, and `colSnd : P → Y`, proves `Y ≤ J_c := (q_c)_! P`, `J_0 = Y`, and
     `size J_c ≤ size J_0 → J_c = Y → W.Arrow (realHom (singleColSeqHom cSeq)) X Y`, then derives
     `size J_c ≤ size J_0` from vanishing shear displacement + Lipschitz projection grade +
     common-index arbitrarily-late realization comparison.
   - **Graph-Subgroup Route (`col_arrow_of_graph_subgroup_size_ge`,
     `col_arrow_of_graph_subgroup_vanishing_disp`, and cast wrappers):** from a state `P` on
     `G_{2+2n}` with ONLY the two coordinate projections `colFst : P → X` and `colSnd : P → Y`
     (no coordinate inclusions or product size additivity needed), proves `R_c := (i_c)^* P ≤ X`
     and `size X ≤ size R_c → R_c = X → W.Arrow (realHom (singleColSeqHom cSeq)) X Y`, then
     derives `size X ≤ size R_c` from vanishing `-c` shear displacement + Lipschitz subgroup grade
     + common-index arbitrarily-late realization comparison (plus `subpower_neg_colVec`).
3. **Part 3 (Finite Dual-Box Calibration for Arbitrary Linear Maps):**
   - General finite Shannon entropy tools: `shannonH_comp_equiv`, `shannonH_prod_independent`,
     `condH_pair_right_le` (conditioning reduces entropy), and `condH_le_of_coarsening`.
   - For ANY additive homomorphism `f : (Fin p → ZMod (Q * L)) →+ (Fin t → ZMod (Q * L))`
     with `16 ≤ Q`, `16 ≤ L`, radius-`Q` periodic wire boxes `U, V`, adjoint `fAdj`, and
     independent uniform labels `(ξ, υ)` with `Z = ξ - fAdj υ` and
     `D = H(R_A(ξ) | R_A(Z), R_B(υ))`, proves via `uniform_dual_box_condH_calibration`:
       `|Real.log |f(U) + V| - t * Real.log Q - D| ≤ (p + t) * Real.log 120 + p * Real.log 2`. -/

/-! #### Part 1: Concrete `MixedSubquotSeq` Column Direct-Sum & Graph Maps on `2 + 2 * n` -/

section ColumnGraphSeqMapsPart1

/-- Concrete direct-sum first injection `fullSeq 2 NSeq →+ fullSeq (2 + 2 * n) NSeq`
sending `u ↦ (u, 0)`. -/
noncomputable def colInlSeqHom {n : ℕ} {NSeq : ℕ → ℕ} (m : ℕ) :
    (MixedSubquotSeq.fullSeq 2 NSeq).carrier m →+
      (MixedSubquotSeq.fullSeq (2 + 2 * n) NSeq).carrier m :=
  ((MixedSubquotSeq.fullSeqEquiv (2 + 2 * n) NSeq m).toAddMonoidHom.comp
    { toFun := fun u k => if h : k.1 < 2 then u ⟨k.1, h⟩ else 0
      map_zero' := by funext k; by_cases hk : k.1 < 2 <;> simp only [hk, ↓reduceDIte, Pi.zero_apply]
      map_add' := fun a b => by
        funext k; by_cases hk : k.1 < 2 <;> simp only [hk, ↓reduceDIte, Pi.add_apply, add_zero] }).comp
    (MixedSubquotSeq.fullSeqEquiv 2 NSeq m).symm.toAddMonoidHom

/-- Concrete direct-sum second injection `fullSeq (2 * n) NSeq →+ fullSeq (2 + 2 * n) NSeq`
sending `v ↦ (0, v)`. -/
noncomputable def colInrSeqHom {n : ℕ} {NSeq : ℕ → ℕ} (m : ℕ) :
    (MixedSubquotSeq.fullSeq (2 * n) NSeq).carrier m →+
      (MixedSubquotSeq.fullSeq (2 + 2 * n) NSeq).carrier m :=
  ((MixedSubquotSeq.fullSeqEquiv (2 + 2 * n) NSeq m).toAddMonoidHom.comp
    { toFun := fun v k => if h : k.1 < 2 then 0 else v ⟨k.1 - 2, by omega⟩
      map_zero' := by funext k; by_cases hk : k.1 < 2 <;> simp only [hk, ↓reduceDIte, Pi.zero_apply]
      map_add' := fun a b => by
        funext k; by_cases hk : k.1 < 2 <;> simp only [hk, ↓reduceDIte, Pi.add_apply, add_zero] }).comp
    (MixedSubquotSeq.fullSeqEquiv (2 * n) NSeq m).symm.toAddMonoidHom

/-- Concrete direct-sum first projection `fullSeq (2 + 2 * n) NSeq →+ fullSeq 2 NSeq`
sending `(u, v) ↦ u`. -/
noncomputable def colFstSeqHom {n : ℕ} {NSeq : ℕ → ℕ} (m : ℕ) :
    (MixedSubquotSeq.fullSeq (2 + 2 * n) NSeq).carrier m →+
      (MixedSubquotSeq.fullSeq 2 NSeq).carrier m :=
  ((MixedSubquotSeq.fullSeqEquiv 2 NSeq m).toAddMonoidHom.comp
    { toFun := fun z j => z ⟨j.1, by omega⟩
      map_zero' := by funext j; rfl
      map_add' := fun _ _ => by funext j; rfl }).comp
    (MixedSubquotSeq.fullSeqEquiv (2 + 2 * n) NSeq m).symm.toAddMonoidHom

/-- Concrete direct-sum second projection `fullSeq (2 + 2 * n) NSeq →+ fullSeq (2 * n) NSeq`
sending `(u, v) ↦ v`. -/
noncomputable def colSndSeqHom {n : ℕ} {NSeq : ℕ → ℕ} (m : ℕ) :
    (MixedSubquotSeq.fullSeq (2 + 2 * n) NSeq).carrier m →+
      (MixedSubquotSeq.fullSeq (2 * n) NSeq).carrier m :=
  ((MixedSubquotSeq.fullSeqEquiv (2 * n) NSeq m).toAddMonoidHom.comp
    { toFun := fun z i => z ⟨2 + i.1, by omega⟩
      map_zero' := by funext i; rfl
      map_add' := fun _ _ => by funext i; rfl }).comp
    (MixedSubquotSeq.fullSeqEquiv (2 + 2 * n) NSeq m).symm.toAddMonoidHom

/-- Concrete column graph-shear automorphism `fullSeq (2 + 2 * n) NSeq →+ fullSeq (2 + 2 * n) NSeq`
sending `(u, v) ↦ (u, v + singleCol(cSeq m) u)` on both real copies simultaneously. -/
noncomputable def colGraphShearSeqHom {n : ℕ} {NSeq : ℕ → ℕ}
    (cSeq : ℕ → Fin n → ℤ) (m : ℕ) :
    (MixedSubquotSeq.fullSeq (2 + 2 * n) NSeq).carrier m →+
      (MixedSubquotSeq.fullSeq (2 + 2 * n) NSeq).carrier m :=
  ((MixedSubquotSeq.fullSeqEquiv (2 + 2 * n) NSeq m).toAddMonoidHom.comp
    { toFun := fun z k =>
        if h : k.1 < 2 then z k
        else if h1 : k.1 - 2 < n then
          z k + (cSeq m ⟨k.1 - 2, h1⟩ : ZMod (NSeq m)) * z ⟨0, by omega⟩
        else
          z k + (cSeq m ⟨k.1 - 2 - n, by omega⟩ : ZMod (NSeq m)) * z ⟨1, by omega⟩
      map_zero' := by
        funext k
        by_cases h : k.1 < 2
        · simp [h]
        · by_cases h1 : k.1 - 2 < n <;> simp [h, h1]
      map_add' := fun a b => by
        funext k
        by_cases h : k.1 < 2
        · simp only [h, ↓reduceDIte, Pi.add_apply]
        · by_cases h1 : k.1 - 2 < n
          · simp only [h, h1, ↓reduceDIte, Pi.add_apply, mul_add]; ring
          · simp only [h, h1, ↓reduceDIte, Pi.add_apply, mul_add]; ring }).comp
    (MixedSubquotSeq.fullSeqEquiv (2 + 2 * n) NSeq m).symm.toAddMonoidHom

/-- Concrete column graph-quotient map `q_c := colSnd ∘ colGraphShear c : G_{2+2n} →+ G_{2n}`,
sending `(u, v) ↦ v + c · u`. -/
noncomputable def colGraphQuotSeqHom {n : ℕ} {NSeq : ℕ → ℕ}
    (cSeq : ℕ → Fin n → ℤ) (m : ℕ) :
    (MixedSubquotSeq.fullSeq (2 + 2 * n) NSeq).carrier m →+
      (MixedSubquotSeq.fullSeq (2 * n) NSeq).carrier m :=
  (colSndSeqHom (n := n) (NSeq := NSeq) m).comp (colGraphShearSeqHom (NSeq := NSeq) cSeq m)

/-- Concrete column graph-subgroup inclusion `i_c := colGraphShear c ∘ colInl : G_2 →+ G_{2+2n}`,
sending `u ↦ (u, c · u)`. -/
noncomputable def colGraphInclSeqHom {n : ℕ} {NSeq : ℕ → ℕ}
    (cSeq : ℕ → Fin n → ℤ) (m : ℕ) :
    (MixedSubquotSeq.fullSeq 2 NSeq).carrier m →+
      (MixedSubquotSeq.fullSeq (2 + 2 * n) NSeq).carrier m :=
  (colGraphShearSeqHom (NSeq := NSeq) cSeq m).comp (colInlSeqHom (n := n) (NSeq := NSeq) m)

/-- Exact biproduct identities on `fullSeq 2 ⊕ fullSeq (2 * n) ≃ fullSeq (2 + 2 * n)`. -/
theorem col_biproduct_identities {n : ℕ} {NSeq : ℕ → ℕ} (m : ℕ) :
    (colFstSeqHom (n := n) (NSeq := NSeq) m).comp (colInlSeqHom (n := n) (NSeq := NSeq) m) =
      AddMonoidHom.id _ ∧
    (colSndSeqHom (n := n) (NSeq := NSeq) m).comp (colInrSeqHom (n := n) (NSeq := NSeq) m) =
      AddMonoidHom.id _ ∧
    (colSndSeqHom (n := n) (NSeq := NSeq) m).comp (colInlSeqHom (n := n) (NSeq := NSeq) m) = 0 ∧
    (colFstSeqHom (n := n) (NSeq := NSeq) m).comp (colInrSeqHom (n := n) (NSeq := NSeq) m) = 0 ∧
    Function.Injective (colInlSeqHom (n := n) (NSeq := NSeq) m) ∧
    Function.Surjective (colFstSeqHom (n := n) (NSeq := NSeq) m) ∧
    Function.Injective (colInrSeqHom (n := n) (NSeq := NSeq) m) ∧
    Function.Surjective (colSndSeqHom (n := n) (NSeq := NSeq) m) := by
  have h1 : (colFstSeqHom (n := n) (NSeq := NSeq) m).comp (colInlSeqHom (n := n) (NSeq := NSeq) m) =
      AddMonoidHom.id _ := by
    apply AddMonoidHom.ext; intro z
    dsimp only [colFstSeqHom, colInlSeqHom, AddMonoidHom.comp_apply, AddMonoidHom.coe_mk,
      ZeroHom.coe_mk, AddMonoidHom.id_apply]
    simp only [AddEquiv.coe_toAddMonoidHom, AddEquiv.symm_apply_apply]
    conv_rhs => rw [← (MixedSubquotSeq.fullSeqEquiv 2 NSeq m).apply_symm_apply z]
    congr 1; funext j; simp [j.2]
  have h2 : (colSndSeqHom (n := n) (NSeq := NSeq) m).comp (colInrSeqHom (n := n) (NSeq := NSeq) m) =
      AddMonoidHom.id _ := by
    apply AddMonoidHom.ext; intro z
    dsimp only [colSndSeqHom, colInrSeqHom, AddMonoidHom.comp_apply, AddMonoidHom.coe_mk,
      ZeroHom.coe_mk, AddMonoidHom.id_apply]
    simp only [AddEquiv.coe_toAddMonoidHom, AddEquiv.symm_apply_apply]
    conv_rhs => rw [← (MixedSubquotSeq.fullSeqEquiv (2 * n) NSeq m).apply_symm_apply z]
    congr 1; funext i
    have hnot : ¬ (2 + i.1 < 2) := by omega
    simp [hnot]
  have h3 : (colSndSeqHom (n := n) (NSeq := NSeq) m).comp (colInlSeqHom (n := n) (NSeq := NSeq) m) = 0 := by
    apply AddMonoidHom.ext; intro z
    dsimp only [colSndSeqHom, colInlSeqHom, AddMonoidHom.comp_apply, AddMonoidHom.coe_mk,
      ZeroHom.coe_mk, AddMonoidHom.zero_apply]
    simp only [AddEquiv.coe_toAddMonoidHom, AddEquiv.symm_apply_apply]
    rw [← map_zero (MixedSubquotSeq.fullSeqEquiv (2 * n) NSeq m)]
    congr 1; funext i
    have hnot : ¬ (2 + i.1 < 2) := by omega
    simp [hnot]
  have h4 : (colFstSeqHom (n := n) (NSeq := NSeq) m).comp (colInrSeqHom (n := n) (NSeq := NSeq) m) = 0 := by
    apply AddMonoidHom.ext; intro z
    dsimp only [colFstSeqHom, colInrSeqHom, AddMonoidHom.comp_apply, AddMonoidHom.coe_mk,
      ZeroHom.coe_mk, AddMonoidHom.zero_apply]
    simp only [AddEquiv.coe_toAddMonoidHom, AddEquiv.symm_apply_apply]
    rw [← map_zero (MixedSubquotSeq.fullSeqEquiv 2 NSeq m)]
    congr 1; funext j; simp [j.2]
  exact ⟨h1, h2, h3, h4,
    Function.LeftInverse.injective (g := colFstSeqHom (n := n) (NSeq := NSeq) m)
      (fun x => DFunLike.congr_fun h1 x),
    Function.RightInverse.surjective (g := colInlSeqHom (n := n) (NSeq := NSeq) m)
      (fun x => DFunLike.congr_fun h1 x),
    Function.LeftInverse.injective (g := colSndSeqHom (n := n) (NSeq := NSeq) m)
      (fun x => DFunLike.congr_fun h2 x),
    Function.RightInverse.surjective (g := colInrSeqHom (n := n) (NSeq := NSeq) m)
      (fun x => DFunLike.congr_fun h2 x)⟩

/-- Exact two-sided inverse and identity laws for `colGraphShearSeqHom`:
`colGraphShear (-c) ∘ colGraphShear c = id`, `colGraphShear c ∘ colGraphShear (-c) = id`,
and `colGraphShear 0 = id`. -/
theorem colGraphShearSeqHom_comp_neg {n : ℕ} {NSeq : ℕ → ℕ}
    (cSeq : ℕ → Fin n → ℤ) (m : ℕ) :
    (colGraphShearSeqHom (NSeq := NSeq) (-cSeq) m).comp (colGraphShearSeqHom (NSeq := NSeq) cSeq m) =
      AddMonoidHom.id _ ∧
    (colGraphShearSeqHom (NSeq := NSeq) cSeq m).comp (colGraphShearSeqHom (NSeq := NSeq) (-cSeq) m) =
      AddMonoidHom.id _ ∧
    colGraphShearSeqHom (NSeq := NSeq) (0 : ℕ → Fin n → ℤ) m = AddMonoidHom.id _ := by
  have hone : ∀ u : ℕ → Fin n → ℤ,
      (colGraphShearSeqHom (NSeq := NSeq) (-u) m).comp (colGraphShearSeqHom (NSeq := NSeq) u m) =
        AddMonoidHom.id _ := by
    intro u
    apply AddMonoidHom.ext; intro z
    change colGraphShearSeqHom (NSeq := NSeq) (-u) m (colGraphShearSeqHom (NSeq := NSeq) u m z) = z
    dsimp only [colGraphShearSeqHom, AddMonoidHom.comp_apply, AddMonoidHom.coe_mk, ZeroHom.coe_mk]
    simp only [AddEquiv.coe_toAddMonoidHom, AddEquiv.symm_apply_apply]
    conv_rhs => rw [← (MixedSubquotSeq.fullSeqEquiv (2 + 2 * n) NSeq m).apply_symm_apply z]
    congr 1
    generalize (MixedSubquotSeq.fullSeqEquiv (2 + 2 * n) NSeq m).symm z = x
    funext k
    by_cases h : k.1 < 2
    · simp [h]
    · by_cases h1 : k.1 - 2 < n
      · simp [h, h1]
      · simp [h, h1]
  have hzero : colGraphShearSeqHom (NSeq := NSeq) (0 : ℕ → Fin n → ℤ) m = AddMonoidHom.id _ := by
    apply AddMonoidHom.ext; intro z
    dsimp only [colGraphShearSeqHom, AddMonoidHom.comp_apply, AddMonoidHom.coe_mk, ZeroHom.coe_mk,
      AddMonoidHom.id_apply]
    simp only [AddEquiv.coe_toAddMonoidHom]
    conv_rhs => rw [← (MixedSubquotSeq.fullSeqEquiv (2 + 2 * n) NSeq m).apply_symm_apply z]
    congr 1
    generalize (MixedSubquotSeq.fullSeqEquiv (2 + 2 * n) NSeq m).symm z = x
    funext k
    by_cases h : k.1 < 2
    · simp [h]
    · by_cases h1 : k.1 - 2 < n <;> simp [h, h1]
  exact ⟨hone cSeq, by simpa using hone (-cSeq), hzero⟩

/-- `colGraphShearSeqHom cSeq m` is bijective at every scale `m`. -/
theorem colGraphShearSeqHom_bijective {n : ℕ} {NSeq : ℕ → ℕ}
    (cSeq : ℕ → Fin n → ℤ) (m : ℕ) :
    Function.Bijective (colGraphShearSeqHom (NSeq := NSeq) cSeq m) := by
  have h := colGraphShearSeqHom_comp_neg (NSeq := NSeq) cSeq m
  exact ⟨Function.LeftInverse.injective (g := colGraphShearSeqHom (NSeq := NSeq) (-cSeq) m)
      (fun x => DFunLike.congr_fun h.1 x),
    Function.RightInverse.surjective (g := colGraphShearSeqHom (NSeq := NSeq) (-cSeq) m)
      (fun x => DFunLike.congr_fun h.2.1 x)⟩

/-- Exact graph-quotient identities for `colGraphQuotSeqHom cSeq`:
`q_c ∘ colInr = id`, `q_c ∘ colInl = singleColSeqHom cSeq`, `q_0 = colSnd`, and `q_c` is surjective. -/
theorem colGraphQuotSeqHom_identities {n : ℕ} {NSeq : ℕ → ℕ}
    (cSeq : ℕ → Fin n → ℤ) (m : ℕ) :
    (colGraphQuotSeqHom (NSeq := NSeq) cSeq m).comp (colInrSeqHom (n := n) (NSeq := NSeq) m) =
      AddMonoidHom.id _ ∧
    (colGraphQuotSeqHom (NSeq := NSeq) cSeq m).comp (colInlSeqHom (n := n) (NSeq := NSeq) m) =
      singleColSeqHom (NSeq := NSeq) cSeq m ∧
    colGraphQuotSeqHom (NSeq := NSeq) (0 : ℕ → Fin n → ℤ) m =
      colSndSeqHom (n := n) (NSeq := NSeq) m ∧
    Function.Surjective (colGraphQuotSeqHom (NSeq := NSeq) cSeq m) := by
  have h_inr : (colGraphQuotSeqHom (NSeq := NSeq) cSeq m).comp
      (colInrSeqHom (n := n) (NSeq := NSeq) m) = AddMonoidHom.id _ := by
    apply AddMonoidHom.ext; intro z
    dsimp only [colGraphQuotSeqHom, colSndSeqHom, colGraphShearSeqHom, colInrSeqHom,
      AddMonoidHom.comp_apply, AddMonoidHom.coe_mk, ZeroHom.coe_mk, AddMonoidHom.id_apply]
    simp only [AddEquiv.coe_toAddMonoidHom, AddEquiv.symm_apply_apply]
    conv_rhs => rw [← (MixedSubquotSeq.fullSeqEquiv (2 * n) NSeq m).apply_symm_apply z]
    congr 1; funext i
    have hnot : ¬ (2 + i.1 < 2) := by omega
    by_cases h1 : i.1 < n <;> simp [hnot, h1]
  have h_inl : (colGraphQuotSeqHom (NSeq := NSeq) cSeq m).comp
      (colInlSeqHom (n := n) (NSeq := NSeq) m) = singleColSeqHom (NSeq := NSeq) cSeq m := by
    apply AddMonoidHom.ext; intro z
    dsimp only [colGraphQuotSeqHom, colSndSeqHom, colGraphShearSeqHom, colInlSeqHom,
      singleColSeqHom, AddMonoidHom.comp_apply, AddMonoidHom.coe_mk, ZeroHom.coe_mk]
    simp only [AddEquiv.coe_toAddMonoidHom, AddEquiv.symm_apply_apply]
    congr 1; funext i
    have hnot : ¬ (2 + i.1 < 2) := by omega
    by_cases h1 : i.1 < n <;> simp [hnot, h1]
  have h_zero : colGraphQuotSeqHom (NSeq := NSeq) (0 : ℕ → Fin n → ℤ) m =
      colSndSeqHom (n := n) (NSeq := NSeq) m := by
    unfold colGraphQuotSeqHom
    rw [(colGraphShearSeqHom_comp_neg (NSeq := NSeq) cSeq m).2.2, AddMonoidHom.comp_id]
  exact ⟨h_inr, h_inl, h_zero,
    Function.RightInverse.surjective (g := colInrSeqHom (n := n) (NSeq := NSeq) m)
      (fun x => DFunLike.congr_fun h_inr x)⟩

/-- Exact graph-subgroup inclusion identities for `colGraphInclSeqHom cSeq`:
`colFst ∘ i_c = id`, `colSnd ∘ i_c = singleColSeqHom cSeq`, `S_{-c} ∘ i_c = colInl`,
`i_0 = colInl`, and `i_c` is injective. -/
theorem colGraphInclSeqHom_identities {n : ℕ} {NSeq : ℕ → ℕ}
    (cSeq : ℕ → Fin n → ℤ) (m : ℕ) :
    (colFstSeqHom (n := n) (NSeq := NSeq) m).comp (colGraphInclSeqHom (NSeq := NSeq) cSeq m) =
      AddMonoidHom.id _ ∧
    (colSndSeqHom (n := n) (NSeq := NSeq) m).comp (colGraphInclSeqHom (NSeq := NSeq) cSeq m) =
      singleColSeqHom (NSeq := NSeq) cSeq m ∧
    (colGraphShearSeqHom (NSeq := NSeq) (-cSeq) m).comp (colGraphInclSeqHom (NSeq := NSeq) cSeq m) =
      colInlSeqHom (n := n) (NSeq := NSeq) m ∧
    colGraphInclSeqHom (NSeq := NSeq) (0 : ℕ → Fin n → ℤ) m =
      colInlSeqHom (n := n) (NSeq := NSeq) m ∧
    Function.Injective (colGraphInclSeqHom (NSeq := NSeq) cSeq m) := by
  have h_fst : (colFstSeqHom (n := n) (NSeq := NSeq) m).comp
      (colGraphInclSeqHom (NSeq := NSeq) cSeq m) = AddMonoidHom.id _ := by
    apply AddMonoidHom.ext; intro z
    dsimp only [colGraphInclSeqHom, colFstSeqHom, colGraphShearSeqHom, colInlSeqHom,
      AddMonoidHom.comp_apply, AddMonoidHom.coe_mk, ZeroHom.coe_mk, AddMonoidHom.id_apply]
    simp only [AddEquiv.coe_toAddMonoidHom, AddEquiv.symm_apply_apply]
    conv_rhs => rw [← (MixedSubquotSeq.fullSeqEquiv 2 NSeq m).apply_symm_apply z]
    congr 1; funext j; simp [j.2]
  have h_snd : (colSndSeqHom (n := n) (NSeq := NSeq) m).comp
      (colGraphInclSeqHom (NSeq := NSeq) cSeq m) = singleColSeqHom (NSeq := NSeq) cSeq m := by
    simpa [colGraphInclSeqHom, colGraphQuotSeqHom, AddMonoidHom.comp_assoc] using
      (colGraphQuotSeqHom_identities (NSeq := NSeq) cSeq m).2.1
  have h_unshear : (colGraphShearSeqHom (NSeq := NSeq) (-cSeq) m).comp
      (colGraphInclSeqHom (NSeq := NSeq) cSeq m) = colInlSeqHom (n := n) (NSeq := NSeq) m := by
    unfold colGraphInclSeqHom
    rw [← AddMonoidHom.comp_assoc, (colGraphShearSeqHom_comp_neg (NSeq := NSeq) cSeq m).1,
      AddMonoidHom.id_comp]
  have h_zero : colGraphInclSeqHom (NSeq := NSeq) (0 : ℕ → Fin n → ℤ) m =
      colInlSeqHom (n := n) (NSeq := NSeq) m := by
    unfold colGraphInclSeqHom
    rw [(colGraphShearSeqHom_comp_neg (NSeq := NSeq) cSeq m).2.2, AddMonoidHom.id_comp]
  exact ⟨h_fst, h_snd, h_unshear, h_zero,
    Function.LeftInverse.injective (g := colFstSeqHom (n := n) (NSeq := NSeq) m)
      (fun x => DFunLike.congr_fun h_fst x)⟩

end ColumnGraphSeqMapsPart1

/-! #### Part 2: Abstract Wire-Order Column Arrow Deductions (Quotient & Graph-Subgroup Routes) -/

section WireOrderColumnGraphDeductionsPart2

/-- **Graph-Quotient Route (Pure Wire-Order Step):**
Given a product state `P` on `fullSeq (2 + 2 * n)` with `colInl : X → P`, `colInr : Y → P`, and
`colSnd : P → Y`, sets `q_c := realHom (colGraphQuotSeqHom cSeq)`, `J_c := pushforward q_c P`,
`J_0 := pushforward (realHom colSndSeqHom) P`, and proves:
1. `W.le Y J_c` and `J_0 = Y`,
2. If `W.size J_c ≤ W.size J_0`, then `J_c = Y` and
   `W.Arrow (real.realHom (singleColSeqHom cSeq)) X Y`. -/
theorem col_arrow_of_graph_quotient_size_le
    {W : WireOrderSystem} {kSeq : ℕ → ℝ} {NSeq : ℕ → ℕ} {n : ℕ}
    (real : FiniteWireSeqRealization W kSeq NSeq)
    (cSeq : ℕ → Fin n → ℤ)
    (X : W.State (real.realObj (MixedSubquotSeq.fullSeq 2 NSeq)))
    (Y : W.State (real.realObj (MixedSubquotSeq.fullSeq (2 * n) NSeq)))
    (P : W.State (real.realObj (MixedSubquotSeq.fullSeq (2 + 2 * n) NSeq)))
    (hinl : W.Arrow (real.realHom (colInlSeqHom (n := n) (NSeq := NSeq))) X P)
    (hinr : W.Arrow (real.realHom (colInrSeqHom (n := n) (NSeq := NSeq))) Y P)
    (hsnd : W.Arrow (real.realHom (colSndSeqHom (n := n) (NSeq := NSeq))) P Y)
    (hsize : W.size (W.pushforward (real.realHom (colGraphQuotSeqHom (NSeq := NSeq) cSeq)) P) ≤
      W.size (W.pushforward (real.realHom (colSndSeqHom (n := n) (NSeq := NSeq))) P)) :
    let q_c := real.realHom (colGraphQuotSeqHom (NSeq := NSeq) cSeq)
    let J_c := W.pushforward q_c P
    let J_0 := W.pushforward (real.realHom (colSndSeqHom (n := n) (NSeq := NSeq))) P
    W.le Y J_c ∧ J_0 = Y ∧ J_c = Y ∧
      W.Arrow (real.realHom (singleColSeqHom (NSeq := NSeq) cSeq)) X Y := by
  intro q_c J_c J_0
  have hqc_surj : W.IsSurj q_c :=
    real.realHom_surj _ ⟨0, fun m _ => (colGraphQuotSeqHom_identities cSeq m).2.2.2⟩
  have hq0_surj : W.IsSurj (real.realHom (colSndSeqHom (n := n) (NSeq := NSeq))) :=
    real.realHom_surj _ ⟨0, fun m _ => (col_biproduct_identities m).2.2.2.2.2.2.2⟩
  have hY_le_Jc : W.le Y J_c := by
    have hcomp := W.arrow_comp hinr (W.arrow_pushforward_proj q_c hqc_surj P)
    have hid : W.compHom q_c (real.realHom (colInrSeqHom (n := n) (NSeq := NSeq))) =
        W.idHom (real.realObj (MixedSubquotSeq.fullSeq (2 * n) NSeq)) := by
      rw [← real.realHom_comp, ← real.realHom_id]
      exact real.realHom_eventual_eq _ _ ⟨0, fun m _ => (colGraphQuotSeqHom_identities cSeq m).1⟩
    rw [hid] at hcomp
    exact W.le_of_arrow_id hcomp
  have hY_le_J0 : W.le Y J_0 := by
    have hcomp := W.arrow_comp hinr (W.arrow_pushforward_proj _ hq0_surj P)
    have hid : W.compHom (real.realHom (colSndSeqHom (n := n) (NSeq := NSeq)))
        (real.realHom (colInrSeqHom (n := n) (NSeq := NSeq))) =
        W.idHom (real.realObj (MixedSubquotSeq.fullSeq (2 * n) NSeq)) := by
      rw [← real.realHom_comp, ← real.realHom_id]
      exact real.realHom_eventual_eq _ _ ⟨0, fun m _ => (col_biproduct_identities m).2.1⟩
    rw [hid] at hcomp
    exact W.le_of_arrow_id hcomp
  have hJ0_le_Y : W.le J_0 Y :=
    (W.arrow_iff_pushforward_le _ hq0_surj P Y).mp hsnd
  have hJ0_eq_Y : J_0 = Y := W.le_antisymm hJ0_le_Y hY_le_J0
  have hsize_eq : W.size Y = W.size J_c := by
    have h1 : W.size Y ≤ W.size J_c := W.size_mono hY_le_Jc
    have h2 : W.size J_c ≤ W.size Y := hJ0_eq_Y ▸ hsize
    exact le_antisymm h1 h2
  have hJc_eq_Y : J_c = Y := (W.eq_of_le_of_size_eq hY_le_Jc hsize_eq).symm
  have harrow : W.Arrow (real.realHom (singleColSeqHom (NSeq := NSeq) cSeq)) X Y := by
    have hproj : W.Arrow q_c P Y := by
      rw [← hJc_eq_Y]
      exact W.arrow_pushforward_proj q_c hqc_surj P
    have hcomp := W.arrow_comp hinl hproj
    have heq : W.compHom q_c (real.realHom (colInlSeqHom (n := n) (NSeq := NSeq))) =
        real.realHom (singleColSeqHom (NSeq := NSeq) cSeq) := by
      rw [← real.realHom_comp]
      exact real.realHom_eventual_eq _ _ ⟨0, fun m _ => (colGraphQuotSeqHom_identities cSeq m).2.1⟩
    rwa [heq] at hcomp
  exact ⟨hY_le_Jc, hJ0_eq_Y, hJc_eq_Y, harrow⟩

/-- Cast-transported wrapper of `col_arrow_of_graph_quotient_size_le`. -/
theorem col_arrow_of_graph_quotient_size_le_cast
    {W : WireOrderSystem} {kSeq : ℕ → ℝ} {NSeq : ℕ → ℕ} {n : ℕ}
    (real : FiniteWireSeqRealization W kSeq NSeq)
    (cSeq : ℕ → Fin n → ℤ)
    {ColSrc A : W.Obj} (colHom : W.Hom ColSrc A)
    (hColSrc : ColSrc = real.realObj (MixedSubquotSeq.fullSeq 2 NSeq))
    (hA : A = real.realObj (MixedSubquotSeq.fullSeq (2 * n) NSeq))
    (hcolHom : W.castHom hColSrc hA colHom = real.realHom (singleColSeqHom (NSeq := NSeq) cSeq))
    (X : W.State ColSrc) (Y : W.State A)
    (P : W.State (real.realObj (MixedSubquotSeq.fullSeq (2 + 2 * n) NSeq)))
    (hinl : W.Arrow (W.castHom hColSrc.symm rfl (real.realHom (colInlSeqHom (n := n) (NSeq := NSeq)))) X P)
    (hinr : W.Arrow (W.castHom hA.symm rfl (real.realHom (colInrSeqHom (n := n) (NSeq := NSeq)))) Y P)
    (hsnd : W.Arrow (W.castHom rfl hA.symm (real.realHom (colSndSeqHom (n := n) (NSeq := NSeq)))) P Y)
    (hsize : W.size (W.pushforward (real.realHom (colGraphQuotSeqHom (NSeq := NSeq) cSeq)) P) ≤
      W.size (W.pushforward (real.realHom (colSndSeqHom (n := n) (NSeq := NSeq))) P)) :
    W.Arrow colHom X Y := by
  subst hColSrc; subst hA
  change colHom = _ at hcolHom
  subst hcolHom
  exact (col_arrow_of_graph_quotient_size_le real cSeq X Y P hinl hinr hsnd hsize).2.2.2

/-- **Graph-Quotient Route with Vanishing Shear Displacement & Lipschitz Projection Grade:**
Derives `W.size J_c ≤ W.size J_0`, `J_c = Y`, and `W.Arrow (real.realHom (singleColSeqHom cSeq)) X Y`
from vanishing shear displacement `disp m → 0`, Lipschitz normalized projection grade
`|g m (SP_m m) - g m (P_m m)| ≤ C_lip * disp m`, and common-index arbitrarily-late realization
comparison (`∀ ε > 0, ∀ M, ∃ m ≥ M, W.size J_c ≤ g m (SP_m m) + ε ∧ g m (P_m m) ≤ W.size J_0 + ε`). -/
theorem col_arrow_of_graph_quotient_vanishing_disp
    {W : WireOrderSystem} {kSeq : ℕ → ℝ} {NSeq : ℕ → ℕ} {n : ℕ}
    (real : FiniteWireSeqRealization W kSeq NSeq)
    (cSeq : ℕ → Fin n → ℤ)
    (X : W.State (real.realObj (MixedSubquotSeq.fullSeq 2 NSeq)))
    (Y : W.State (real.realObj (MixedSubquotSeq.fullSeq (2 * n) NSeq)))
    (P : W.State (real.realObj (MixedSubquotSeq.fullSeq (2 + 2 * n) NSeq)))
    (hinl : W.Arrow (real.realHom (colInlSeqHom (n := n) (NSeq := NSeq))) X P)
    (hinr : W.Arrow (real.realHom (colInrSeqHom (n := n) (NSeq := NSeq))) Y P)
    (hsnd : W.Arrow (real.realHom (colSndSeqHom (n := n) (NSeq := NSeq))) P Y)
    {RepState : ℕ → Type*} (g : ∀ m, RepState m → ℝ)
    (P_m SP_m : ∀ m, RepState m)
    {disp : ℕ → ℝ} {C_lip : ℝ} (hC_lip : 0 ≤ C_lip)
    (hdisp_zero : ∀ ε : ℝ, 0 < ε → ∃ m₀ : ℕ, ∀ m : ℕ, m₀ ≤ m → disp m ≤ ε)
    (hlip : ∃ m₁ : ℕ, ∀ m : ℕ, m₁ ≤ m → |g m (SP_m m) - g m (P_m m)| ≤ C_lip * disp m)
    (hreal_late : ∀ (ε : ℝ) (M : ℕ), 0 < ε →
      ∃ m : ℕ, M ≤ m ∧
        W.size (W.pushforward (real.realHom (colGraphQuotSeqHom (NSeq := NSeq) cSeq)) P) ≤
          g m (SP_m m) + ε ∧
        g m (P_m m) ≤
          W.size (W.pushforward (real.realHom (colSndSeqHom (n := n) (NSeq := NSeq))) P) + ε) :
    W.pushforward (real.realHom (colGraphQuotSeqHom (NSeq := NSeq) cSeq)) P = Y ∧
    W.Arrow (real.realHom (singleColSeqHom (NSeq := NSeq) cSeq)) X Y := by
  have hsize : W.size (W.pushforward (real.realHom (colGraphQuotSeqHom (NSeq := NSeq) cSeq)) P) ≤
      W.size (W.pushforward (real.realHom (colSndSeqHom (n := n) (NSeq := NSeq))) P) := by
    apply le_of_forall_pos_le_add
    intro ε hε
    let η : ℝ := ε / (3 * (C_lip + 1))
    have hη : 0 < η := by positivity
    rcases hdisp_zero η hη with ⟨m₀, hm₀⟩
    rcases hlip with ⟨m₁, hm₁⟩
    rcases hreal_late (ε / 3) (max m₀ m₁) (by linarith) with ⟨m, hm, hhi, hlo⟩
    have hlip_m := (abs_le.mp (hm₁ m (le_trans (le_max_right _ _) hm))).2
    have hdisp_m := hm₀ m (le_trans (le_max_left _ _) hm)
    have hmul_le : C_lip * disp m ≤ ε / 3 := by
      have h1 : C_lip * disp m ≤ C_lip * η := mul_le_mul_of_nonneg_left hdisp_m hC_lip
      have h2 : C_lip * η ≤ (C_lip + 1) * η := mul_le_mul_of_nonneg_right (by linarith) hη.le
      have h3 : (C_lip + 1) * η = ε / 3 := by
        have hne : C_lip + 1 ≠ 0 := by linarith
        dsimp [η]; field_simp [hne]
      linarith
    linarith
  have h := col_arrow_of_graph_quotient_size_le real cSeq X Y P hinl hinr hsnd hsize
  exact ⟨h.2.2.1, h.2.2.2⟩

/-- Cast-transported wrapper of `col_arrow_of_graph_quotient_vanishing_disp`. -/
theorem col_arrow_of_graph_quotient_vanishing_disp_cast
    {W : WireOrderSystem} {kSeq : ℕ → ℝ} {NSeq : ℕ → ℕ} {n : ℕ}
    (real : FiniteWireSeqRealization W kSeq NSeq)
    (cSeq : ℕ → Fin n → ℤ)
    {ColSrc A : W.Obj} (colHom : W.Hom ColSrc A)
    (hColSrc : ColSrc = real.realObj (MixedSubquotSeq.fullSeq 2 NSeq))
    (hA : A = real.realObj (MixedSubquotSeq.fullSeq (2 * n) NSeq))
    (hcolHom : W.castHom hColSrc hA colHom = real.realHom (singleColSeqHom (NSeq := NSeq) cSeq))
    (X : W.State ColSrc) (Y : W.State A)
    (P : W.State (real.realObj (MixedSubquotSeq.fullSeq (2 + 2 * n) NSeq)))
    (hinl : W.Arrow (W.castHom hColSrc.symm rfl (real.realHom (colInlSeqHom (n := n) (NSeq := NSeq)))) X P)
    (hinr : W.Arrow (W.castHom hA.symm rfl (real.realHom (colInrSeqHom (n := n) (NSeq := NSeq)))) Y P)
    (hsnd : W.Arrow (W.castHom rfl hA.symm (real.realHom (colSndSeqHom (n := n) (NSeq := NSeq)))) P Y)
    {RepState : ℕ → Type*} (g : ∀ m, RepState m → ℝ)
    (P_m SP_m : ∀ m, RepState m)
    {disp : ℕ → ℝ} {C_lip : ℝ} (hC_lip : 0 ≤ C_lip)
    (hdisp_zero : ∀ ε : ℝ, 0 < ε → ∃ m₀ : ℕ, ∀ m : ℕ, m₀ ≤ m → disp m ≤ ε)
    (hlip : ∃ m₁ : ℕ, ∀ m : ℕ, m₁ ≤ m → |g m (SP_m m) - g m (P_m m)| ≤ C_lip * disp m)
    (hreal_late : ∀ (ε : ℝ) (M : ℕ), 0 < ε →
      ∃ m : ℕ, M ≤ m ∧
        W.size (W.pushforward (real.realHom (colGraphQuotSeqHom (NSeq := NSeq) cSeq)) P) ≤
          g m (SP_m m) + ε ∧
        g m (P_m m) ≤
          W.size (W.pushforward (real.realHom (colSndSeqHom (n := n) (NSeq := NSeq))) P) + ε) :
    W.Arrow colHom X Y := by
  subst hColSrc; subst hA
  change colHom = _ at hcolHom
  subst hcolHom
  exact (col_arrow_of_graph_quotient_vanishing_disp real cSeq X Y P hinl hinr hsnd
    g P_m SP_m hC_lip hdisp_zero hlip hreal_late).2

/-- **Graph-Subgroup Route (Pure Wire-Order Step):**
Given a state `P` on `fullSeq (2 + 2 * n)` with ONLY the two coordinate projection arrows
`colFst : P → X` and `colSnd : P → Y` (no coordinate inclusions and no product size additivity!),
sets `i_c := realHom (colGraphInclSeqHom cSeq)` and `R_c := W.restrict i_c P`, and proves:
1. `W.le R_c X`,
2. If `W.size X ≤ W.size R_c`, then `R_c = X` and
   `W.Arrow (real.realHom (singleColSeqHom cSeq)) X Y`. -/
theorem col_arrow_of_graph_subgroup_size_ge
    {W : WireOrderSystem} {kSeq : ℕ → ℝ} {NSeq : ℕ → ℕ} {n : ℕ}
    (real : FiniteWireSeqRealization W kSeq NSeq)
    (cSeq : ℕ → Fin n → ℤ)
    (X : W.State (real.realObj (MixedSubquotSeq.fullSeq 2 NSeq)))
    (Y : W.State (real.realObj (MixedSubquotSeq.fullSeq (2 * n) NSeq)))
    (P : W.State (real.realObj (MixedSubquotSeq.fullSeq (2 + 2 * n) NSeq)))
    (hfst : W.Arrow (real.realHom (colFstSeqHom (n := n) (NSeq := NSeq))) P X)
    (hsnd : W.Arrow (real.realHom (colSndSeqHom (n := n) (NSeq := NSeq))) P Y)
    (hsize : W.size X ≤
      W.size (W.restrict (real.realHom (colGraphInclSeqHom (NSeq := NSeq) cSeq)) P)) :
    let i_c := real.realHom (colGraphInclSeqHom (NSeq := NSeq) cSeq)
    let R_c := W.restrict i_c P
    W.le R_c X ∧ R_c = X ∧
      W.Arrow (real.realHom (singleColSeqHom (NSeq := NSeq) cSeq)) X Y := by
  intro i_c R_c
  have hic_inj : W.IsInj i_c :=
    real.realHom_inj _ ⟨0, fun m _ => (colGraphInclSeqHom_identities cSeq m).2.2.2.2⟩
  have hRc_le_X : W.le R_c X := by
    have hcomp := W.arrow_comp (W.arrow_restrict_incl i_c hic_inj P) hfst
    have hid : W.compHom (real.realHom (colFstSeqHom (n := n) (NSeq := NSeq))) i_c =
        W.idHom (real.realObj (MixedSubquotSeq.fullSeq 2 NSeq)) := by
      rw [← real.realHom_comp, ← real.realHom_id]
      exact real.realHom_eventual_eq _ _ ⟨0, fun m _ => (colGraphInclSeqHom_identities cSeq m).1⟩
    rw [hid] at hcomp
    exact W.le_of_arrow_id hcomp
  have hsize_eq : W.size R_c = W.size X :=
    le_antisymm (W.size_mono hRc_le_X) hsize
  have hRc_eq_X : R_c = X := W.eq_of_le_of_size_eq hRc_le_X hsize_eq
  have harrow : W.Arrow (real.realHom (singleColSeqHom (NSeq := NSeq) cSeq)) X Y := by
    have hincl : W.Arrow i_c X P := by
      rw [← hRc_eq_X]
      exact W.arrow_restrict_incl i_c hic_inj P
    have hcomp := W.arrow_comp hincl hsnd
    have heq : W.compHom (real.realHom (colSndSeqHom (n := n) (NSeq := NSeq))) i_c =
        real.realHom (singleColSeqHom (NSeq := NSeq) cSeq) := by
      rw [← real.realHom_comp]
      exact real.realHom_eventual_eq _ _ ⟨0, fun m _ => (colGraphInclSeqHom_identities cSeq m).2.1⟩
    rwa [heq] at hcomp
  exact ⟨hRc_le_X, hRc_eq_X, harrow⟩

/-- Cast-transported wrapper of `col_arrow_of_graph_subgroup_size_ge`. -/
theorem col_arrow_of_graph_subgroup_size_ge_cast
    {W : WireOrderSystem} {kSeq : ℕ → ℝ} {NSeq : ℕ → ℕ} {n : ℕ}
    (real : FiniteWireSeqRealization W kSeq NSeq)
    (cSeq : ℕ → Fin n → ℤ)
    {ColSrc A : W.Obj} (colHom : W.Hom ColSrc A)
    (hColSrc : ColSrc = real.realObj (MixedSubquotSeq.fullSeq 2 NSeq))
    (hA : A = real.realObj (MixedSubquotSeq.fullSeq (2 * n) NSeq))
    (hcolHom : W.castHom hColSrc hA colHom = real.realHom (singleColSeqHom (NSeq := NSeq) cSeq))
    (X : W.State ColSrc) (Y : W.State A)
    (P : W.State (real.realObj (MixedSubquotSeq.fullSeq (2 + 2 * n) NSeq)))
    (hfst : W.Arrow (W.castHom rfl hColSrc.symm (real.realHom (colFstSeqHom (n := n) (NSeq := NSeq)))) P X)
    (hsnd : W.Arrow (W.castHom rfl hA.symm (real.realHom (colSndSeqHom (n := n) (NSeq := NSeq)))) P Y)
    (hsize : W.size X ≤
      W.size (W.restrict (real.realHom (colGraphInclSeqHom (NSeq := NSeq) cSeq)) P)) :
    W.Arrow colHom X Y := by
  subst hColSrc; subst hA
  change colHom = _ at hcolHom
  subst hcolHom
  exact (col_arrow_of_graph_subgroup_size_ge real cSeq X Y P hfst hsnd hsize).2.2

/-- **Graph-Subgroup Route with Vanishing `-c` Displacement & Lipschitz Subgroup Grade:**
Derives `W.size X ≤ W.size R_c`, `R_c = X`, and `W.Arrow (real.realHom (singleColSeqHom cSeq)) X Y`
from ONLY the two coordinate projections `hfst, hsnd`, vanishing displacement `disp_neg m → 0`,
Lipschitz subgroup grade `|g m (SnegP_m m) - g m (P_m m)| ≤ C_lip * disp_neg m`, and common-index
arbitrarily-late realization comparison (`W.size X ≤ g m (P_m m) + ε` and
`g m (SnegP_m m) ≤ W.size R_c + ε`). -/
theorem col_arrow_of_graph_subgroup_vanishing_disp
    {W : WireOrderSystem} {kSeq : ℕ → ℝ} {NSeq : ℕ → ℕ} {n : ℕ}
    (real : FiniteWireSeqRealization W kSeq NSeq)
    (cSeq : ℕ → Fin n → ℤ)
    (X : W.State (real.realObj (MixedSubquotSeq.fullSeq 2 NSeq)))
    (Y : W.State (real.realObj (MixedSubquotSeq.fullSeq (2 * n) NSeq)))
    (P : W.State (real.realObj (MixedSubquotSeq.fullSeq (2 + 2 * n) NSeq)))
    (hfst : W.Arrow (real.realHom (colFstSeqHom (n := n) (NSeq := NSeq))) P X)
    (hsnd : W.Arrow (real.realHom (colSndSeqHom (n := n) (NSeq := NSeq))) P Y)
    {RepState : ℕ → Type*} (g : ∀ m, RepState m → ℝ)
    (P_m SnegP_m : ∀ m, RepState m)
    {disp_neg : ℕ → ℝ} {C_lip : ℝ} (hC_lip : 0 ≤ C_lip)
    (hdisp_zero : ∀ ε : ℝ, 0 < ε → ∃ m₀ : ℕ, ∀ m : ℕ, m₀ ≤ m → disp_neg m ≤ ε)
    (hlip : ∃ m₁ : ℕ, ∀ m : ℕ, m₁ ≤ m → |g m (SnegP_m m) - g m (P_m m)| ≤ C_lip * disp_neg m)
    (hreal_late : ∀ (ε : ℝ) (M : ℕ), 0 < ε →
      ∃ m : ℕ, M ≤ m ∧
        W.size X ≤ g m (P_m m) + ε ∧
        g m (SnegP_m m) ≤
          W.size (W.restrict (real.realHom (colGraphInclSeqHom (NSeq := NSeq) cSeq)) P) + ε) :
    W.restrict (real.realHom (colGraphInclSeqHom (NSeq := NSeq) cSeq)) P = X ∧
    W.Arrow (real.realHom (singleColSeqHom (NSeq := NSeq) cSeq)) X Y := by
  have hsize : W.size X ≤
      W.size (W.restrict (real.realHom (colGraphInclSeqHom (NSeq := NSeq) cSeq)) P) := by
    apply le_of_forall_pos_le_add
    intro ε hε
    let η : ℝ := ε / (3 * (C_lip + 1))
    have hη : 0 < η := by positivity
    rcases hdisp_zero η hη with ⟨m₀, hm₀⟩
    rcases hlip with ⟨m₁, hm₁⟩
    rcases hreal_late (ε / 3) (max m₀ m₁) (by linarith) with ⟨m, hm, hhi, hlo⟩
    have hlip_m := (abs_le.mp (hm₁ m (le_trans (le_max_right _ _) hm))).1
    have hdisp_m := hm₀ m (le_trans (le_max_left _ _) hm)
    have hmul_le : C_lip * disp_neg m ≤ ε / 3 := by
      have h1 : C_lip * disp_neg m ≤ C_lip * η := mul_le_mul_of_nonneg_left hdisp_m hC_lip
      have h2 : C_lip * η ≤ (C_lip + 1) * η := mul_le_mul_of_nonneg_right (by linarith) hη.le
      have h3 : (C_lip + 1) * η = ε / 3 := by
        have hne : C_lip + 1 ≠ 0 := by linarith
        dsimp [η]; field_simp [hne]
      linarith
    linarith
  have h := col_arrow_of_graph_subgroup_size_ge real cSeq X Y P hfst hsnd hsize
  exact ⟨h.2.1, h.2.2⟩

/-- Cast-transported wrapper of `col_arrow_of_graph_subgroup_vanishing_disp`. -/
theorem col_arrow_of_graph_subgroup_vanishing_disp_cast
    {W : WireOrderSystem} {kSeq : ℕ → ℝ} {NSeq : ℕ → ℕ} {n : ℕ}
    (real : FiniteWireSeqRealization W kSeq NSeq)
    (cSeq : ℕ → Fin n → ℤ)
    {ColSrc A : W.Obj} (colHom : W.Hom ColSrc A)
    (hColSrc : ColSrc = real.realObj (MixedSubquotSeq.fullSeq 2 NSeq))
    (hA : A = real.realObj (MixedSubquotSeq.fullSeq (2 * n) NSeq))
    (hcolHom : W.castHom hColSrc hA colHom = real.realHom (singleColSeqHom (NSeq := NSeq) cSeq))
    (X : W.State ColSrc) (Y : W.State A)
    (P : W.State (real.realObj (MixedSubquotSeq.fullSeq (2 + 2 * n) NSeq)))
    (hfst : W.Arrow (W.castHom rfl hColSrc.symm (real.realHom (colFstSeqHom (n := n) (NSeq := NSeq)))) P X)
    (hsnd : W.Arrow (W.castHom rfl hA.symm (real.realHom (colSndSeqHom (n := n) (NSeq := NSeq)))) P Y)
    {RepState : ℕ → Type*} (g : ∀ m, RepState m → ℝ)
    (P_m SnegP_m : ∀ m, RepState m)
    {disp_neg : ℕ → ℝ} {C_lip : ℝ} (hC_lip : 0 ≤ C_lip)
    (hdisp_zero : ∀ ε : ℝ, 0 < ε → ∃ m₀ : ℕ, ∀ m : ℕ, m₀ ≤ m → disp_neg m ≤ ε)
    (hlip : ∃ m₁ : ℕ, ∀ m : ℕ, m₁ ≤ m → |g m (SnegP_m m) - g m (P_m m)| ≤ C_lip * disp_neg m)
    (hreal_late : ∀ (ε : ℝ) (M : ℕ), 0 < ε →
      ∃ m : ℕ, M ≤ m ∧
        W.size X ≤ g m (P_m m) + ε ∧
        g m (SnegP_m m) ≤
          W.size (W.restrict (real.realHom (colGraphInclSeqHom (NSeq := NSeq) cSeq)) P) + ε) :
    W.Arrow colHom X Y := by
  subst hColSrc; subst hA
  change colHom = _ at hcolHom
  subst hcolHom
  exact (col_arrow_of_graph_subgroup_vanishing_disp real cSeq X Y P hfst hsnd
    g P_m SnegP_m hC_lip hdisp_zero hlip hreal_late).2

/-- Negating an integral column sequence preserves its subpower `ℓ¹` bound identically
(useful when specializing finite shear bounds to `-cSeq` for the graph-subgroup route). -/
theorem subpower_neg_colVec {n : ℕ} {kSeq : ℕ → ℝ} {cSeq : ℕ → Fin n → ℤ}
    (hsub : ∀ δ : ℝ, 0 < δ →
      ∃ m₀ : ℕ, ∀ m : ℕ, m₀ ≤ m → (∑ i : Fin n, (cSeq m i).natAbs : ℝ) ≤ (kSeq m) ^ δ) :
    ∀ δ : ℝ, 0 < δ →
      ∃ m₀ : ℕ, ∀ m : ℕ, m₀ ≤ m → (∑ i : Fin n, ((-cSeq) m i).natAbs : ℝ) ≤ (kSeq m) ^ δ := by
  intro δ hδ
  rcases hsub δ hδ with ⟨m₀, hm₀⟩
  refine ⟨m₀, fun m hm => ?_⟩
  have heq : (∑ i : Fin n, ((-cSeq) m i).natAbs : ℝ) = (∑ i : Fin n, (cSeq m i).natAbs : ℝ) := by
    refine Finset.sum_congr rfl fun i _ => by simp
  rw [heq]
  exact hm₀ m hm

end WireOrderColumnGraphDeductionsPart2

/-! #### Part 3: Finite Dual-Box Calibration for Arbitrary Linear Maps -/

section FiniteDualBoxLinearCalibrationPart3

/-- Transporting a finite reading along a bijection of the uniform sample space preserves
Shannon entropy identically. -/
theorem shannonH_comp_equiv {Ω₁ Ω₂ α : Type*}
    [Fintype Ω₁] [Fintype Ω₂] [Fintype α] [DecidableEq α]
    (e : Ω₁ ≃ Ω₂) (X : Ω₂ → α) :
    shannonH (fun ω => X (e ω)) = shannonH X := by
  have hfib : ∀ a : α, (readingFiber (fun ω => X (e ω)) a).card = (readingFiber X a).card := by
    intro a
    refine Finset.card_bij (fun ω _ => e ω) ?_ ?_ ?_
    · intro ω hω
      simp only [readingFiber, Finset.mem_filter, Finset.mem_univ, true_and] at hω ⊢
      exact hω
    · intro ω₁ _ ω₂ _ h; exact e.injective h
    · intro ω₂ hω₂
      refine ⟨e.symm ω₂, ?_, e.apply_symm_apply ω₂⟩
      simp only [readingFiber, Finset.mem_filter, Finset.mem_univ, true_and] at hω₂ ⊢
      rwa [e.apply_symm_apply]
  unfold shannonH
  congr 1
  refine Finset.sum_congr rfl fun a _ => ?_
  unfold readingProb
  rw [hfib a, Fintype.card_congr e]

/-- Additivity of Shannon entropy for independent coordinates on a finite product space `Ω₁ × Ω₂`:
`H(X(ω₁), Y(ω₂)) = H(X) + H(Y)`. -/
theorem shannonH_prod_independent {Ω₁ Ω₂ α β : Type*}
    [Fintype Ω₁] [Fintype Ω₂] [Nonempty Ω₁] [Nonempty Ω₂]
    [Fintype α] [Fintype β] [DecidableEq α] [DecidableEq β]
    (X : Ω₁ → α) (Y : Ω₂ → β) :
    shannonH (fun w : Ω₁ × Ω₂ => (X w.1, Y w.2)) = shannonH X + shannonH Y := by
  have hprob : ∀ (a : α) (b : β),
      readingProb (fun w : Ω₁ × Ω₂ => (X w.1, Y w.2)) (a, b) =
        readingProb X a * readingProb Y b := by
    intro a b
    have hfib : readingFiber (fun w : Ω₁ × Ω₂ => (X w.1, Y w.2)) (a, b) =
        readingFiber X a ×ˢ readingFiber Y b := by
      ext ⟨w₁, w₂⟩
      simp [readingFiber, Finset.mem_product]
    unfold readingProb
    rw [hfib, Finset.card_product, Fintype.card_prod, Nat.cast_mul, Nat.cast_mul,
      mul_div_mul_comm]
  have hsumX : (∑ a : α, readingProb X a) = 1 := sum_readingProb X
  have hsumY : (∑ b : β, readingProb Y b) = 1 := sum_readingProb Y
  unfold shannonH
  rw [Fintype.sum_prod_type]
  have hterm : ∀ (a : α) (b : β),
      readingProb (fun w : Ω₁ × Ω₂ => (X w.1, Y w.2)) (a, b) *
        Real.log (readingProb (fun w : Ω₁ × Ω₂ => (X w.1, Y w.2)) (a, b)) =
      (readingProb X a * Real.log (readingProb X a)) * readingProb Y b +
        readingProb X a * (readingProb Y b * Real.log (readingProb Y b)) := by
    intro a b
    rw [hprob a b]
    by_cases ha : readingProb X a = 0
    · simp [ha]
    · by_cases hb : readingProb Y b = 0
      · simp [hb]
      · rw [Real.log_mul ha hb]; ring
  have hsum_eq :
      (∑ a : α, ∑ b : β,
        readingProb (fun w : Ω₁ × Ω₂ => (X w.1, Y w.2)) (a, b) *
          Real.log (readingProb (fun w : Ω₁ × Ω₂ => (X w.1, Y w.2)) (a, b))) =
      (∑ a : α, readingProb X a * Real.log (readingProb X a)) +
      (∑ b : β, readingProb Y b * Real.log (readingProb Y b)) := by
    calc (∑ a : α, ∑ b : β,
            readingProb (fun w : Ω₁ × Ω₂ => (X w.1, Y w.2)) (a, b) *
              Real.log (readingProb (fun w : Ω₁ × Ω₂ => (X w.1, Y w.2)) (a, b)))
        = ∑ a : α, ∑ b : β,
            ((readingProb X a * Real.log (readingProb X a)) * readingProb Y b +
              readingProb X a * (readingProb Y b * Real.log (readingProb Y b))) :=
          Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => hterm a b
      _ = (∑ a : α, ∑ b : β, (readingProb X a * Real.log (readingProb X a)) * readingProb Y b) +
          (∑ a : α, ∑ b : β, readingProb X a * (readingProb Y b * Real.log (readingProb Y b))) := by
          simp_rw [Finset.sum_add_distrib]
      _ = (∑ a : α, (readingProb X a * Real.log (readingProb X a)) * (∑ b : β, readingProb Y b)) +
          ((∑ a : α, readingProb X a) * (∑ b : β, readingProb Y b * Real.log (readingProb Y b))) := by
          congr 1
          · refine Finset.sum_congr rfl fun a _ => (Finset.mul_sum _ _ _).symm
          · rw [Finset.sum_mul]
            refine Finset.sum_congr rfl fun a _ => (Finset.mul_sum _ _ _).symm
      _ = (∑ a : α, readingProb X a * Real.log (readingProb X a)) +
          (∑ b : β, readingProb Y b * Real.log (readingProb Y b)) := by
          rw [hsumY, hsumX, one_mul]
          simp
  rw [hsum_eq]; ring

/-- **Conditioning Reduces Entropy (`H(X | Y, Z) ≤ H(X | Y)`):**
Proved directly from `Real.log_le_sub_one_of_pos` (nonnegativity of conditional mutual information). -/
theorem condH_pair_right_le {Ω α β γ : Type*}
    [Fintype Ω] [Nonempty Ω]
    [Fintype α] [Fintype β] [Fintype γ]
    [DecidableEq α] [DecidableEq β] [DecidableEq γ]
    (X : Ω → α) (Y : Ω → β) (Z : Ω → γ) :
    condH X (fun ω => (Y ω, Z ω)) ≤ condH X Y := by
  let pXYZ : α → β → γ → ℝ := fun a b c => readingProb (fun ω => (X ω, (Y ω, Z ω))) (a, (b, c))
  let pXY : α → β → ℝ := fun a b => readingProb (fun ω => (X ω, Y ω)) (a, b)
  let pYZ : β → γ → ℝ := fun b c => readingProb (fun ω => (Y ω, Z ω)) (b, c)
  let pY : β → ℝ := fun b => readingProb Y b
  have hpXYZ_nn : ∀ a b c, 0 ≤ pXYZ a b c := fun a b c => readingProb_nonneg _ _
  have hpXY_nn : ∀ a b, 0 ≤ pXY a b := fun a b => readingProb_nonneg _ _
  have hpYZ_nn : ∀ b c, 0 ≤ pYZ b c := fun b c => readingProb_nonneg _ _
  have hpY_nn : ∀ b, 0 ≤ pY b := fun b => readingProb_nonneg _ _
  have hsum_c : ∀ a b, (∑ c : γ, pXYZ a b c) = pXY a b := by
    intro a b
    unfold pXYZ pXY readingProb
    rw [← Finset.sum_div]
    congr 1
    have hcard := Finset.card_eq_sum_card_fiberwise
      (s := readingFiber (fun ω => (X ω, Y ω)) (a, b))
      (t := (Finset.univ : Finset γ)) (f := Z) (fun ω _ => Finset.mem_univ (Z ω))
    have hnat : (∑ c : γ, (readingFiber (fun ω => (X ω, (Y ω, Z ω))) (a, (b, c))).card) =
        (readingFiber (fun ω => (X ω, Y ω)) (a, b)).card := by
      rw [hcard]
      refine Finset.sum_congr rfl fun c _ => ?_
      congr 1; ext ω
      simp [readingFiber, and_assoc]
    exact_mod_cast hnat
  have hsum_a : ∀ b c, (∑ a : α, pXYZ a b c) = pYZ b c := by
    intro b c
    unfold pXYZ pYZ readingProb
    rw [← Finset.sum_div]
    congr 1
    exact_mod_cast sum_jointFiber_card_left X (fun ω => (Y ω, Z ω)) (b, c)
  have hsum_a_XY : ∀ b, (∑ a : α, pXY a b) = pY b := by
    intro b
    unfold pXY pY readingProb
    rw [← Finset.sum_div]
    congr 1
    exact_mod_cast sum_jointFiber_card_left X Y b
  have hsum_c_YZ : ∀ b, (∑ c : γ, pYZ b c) = pY b := by
    intro b
    unfold pYZ pY readingProb
    rw [← Finset.sum_div]
    congr 1
    have hcard := Finset.card_eq_sum_card_fiberwise
      (s := readingFiber Y b) (t := (Finset.univ : Finset γ)) (f := Z)
      (fun ω _ => Finset.mem_univ (Z ω))
    have hnat : (∑ c : γ, (readingFiber (fun ω => (Y ω, Z ω)) (b, c)).card) =
        (readingFiber Y b).card := by
      rw [hcard]
      refine Finset.sum_congr rfl fun c _ => ?_
      congr 1; ext ω
      simp [readingFiber]
    exact_mod_cast hnat
  have hle_XY : ∀ a b c, pXYZ a b c ≤ pXY a b := fun a b c => by
    rw [← hsum_c a b]
    exact Finset.single_le_sum (fun c' _ => hpXYZ_nn a b c') (Finset.mem_univ c)
  have hle_YZ : ∀ a b c, pXYZ a b c ≤ pYZ b c := fun a b c => by
    rw [← hsum_a b c]
    exact Finset.single_le_sum (fun a' _ => hpXYZ_nn a' b c) (Finset.mem_univ a)
  have hle_Y : ∀ a b c, pXYZ a b c ≤ pY b := fun a b c => by
    refine (hle_XY a b c).trans ?_
    rw [← hsum_a_XY b]
    exact Finset.single_le_sum (fun a' _ => hpXY_nn a' b) (Finset.mem_univ a)
  -- Express `condH X (Y, Z) - condH X Y` as a triple sum
  have hdiff :
      condH X (fun ω => (Y ω, Z ω)) - condH X Y =
        ∑ b : β, ∑ a : α, ∑ c : γ,
          pXYZ a b c * (Real.log (pXY a b) + Real.log (pYZ b c) -
            Real.log (pXYZ a b c) - Real.log (pY b)) := by
    unfold condH shannonH
    have h1 : (∑ x : α × (β × γ),
          readingProb (fun ω => (X ω, (Y ω, Z ω))) x *
            Real.log (readingProb (fun ω => (X ω, (Y ω, Z ω))) x)) =
        ∑ b : β, ∑ a : α, ∑ c : γ, pXYZ a b c * Real.log (pXYZ a b c) := by
      rw [Fintype.sum_prod_type]
      simp_rw [Fintype.sum_prod_type]
      rw [Finset.sum_comm]
    have h2 : (∑ x : β × γ,
          readingProb (fun ω => (Y ω, Z ω)) x *
            Real.log (readingProb (fun ω => (Y ω, Z ω)) x)) =
        ∑ b : β, ∑ a : α, ∑ c : γ, pXYZ a b c * Real.log (pYZ b c) := by
      rw [Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun b _ => ?_
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun c _ => ?_
      rw [← Finset.sum_mul, hsum_a b c]
    have h3 : (∑ x : α × β,
          readingProb (fun ω => (X ω, Y ω)) x *
            Real.log (readingProb (fun ω => (X ω, Y ω)) x)) =
        ∑ b : β, ∑ a : α, ∑ c : γ, pXYZ a b c * Real.log (pXY a b) := by
      rw [Fintype.sum_prod_type_right]
      refine Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun a _ => ?_
      rw [← Finset.sum_mul, hsum_c a b]
    have h4 : (∑ b : β, readingProb Y b * Real.log (readingProb Y b)) =
        ∑ b : β, ∑ a : α, ∑ c : γ, pXYZ a b c * Real.log (pY b) := by
      refine Finset.sum_congr rfl fun b _ => ?_
      have htot : (∑ a : α, ∑ c : γ, pXYZ a b c) = pY b := by
        simp_rw [hsum_c]; exact hsum_a_XY b
      calc readingProb Y b * Real.log (readingProb Y b)
          = (∑ a : α, ∑ c : γ, pXYZ a b c) * Real.log (pY b) := by rw [htot]
        _ = ∑ a : α, (∑ c : γ, pXYZ a b c) * Real.log (pY b) := Finset.sum_mul _ _ _
        _ = ∑ a : α, ∑ c : γ, pXYZ a b c * Real.log (pY b) :=
            Finset.sum_congr rfl fun a _ => Finset.sum_mul _ _ _
    rw [h1, h2, h3, h4]
    have hcomb :
        (∑ b : β, ∑ a : α, ∑ c : γ,
          pXYZ a b c * (Real.log (pXY a b) + Real.log (pYZ b c) -
            Real.log (pXYZ a b c) - Real.log (pY b))) =
        (∑ b : β, ∑ a : α, ∑ c : γ, pXYZ a b c * Real.log (pXY a b)) +
        (∑ b : β, ∑ a : α, ∑ c : γ, pXYZ a b c * Real.log (pYZ b c)) -
        (∑ b : β, ∑ a : α, ∑ c : γ, pXYZ a b c * Real.log (pXYZ a b c)) -
        (∑ b : β, ∑ a : α, ∑ c : γ, pXYZ a b c * Real.log (pY b)) := by
      simp_rw [mul_sub, mul_add, Finset.sum_sub_distrib, Finset.sum_add_distrib]
    rw [hcomb]; ring
  -- Pointwise `log t ≤ t - 1` bound for each `(b, a, c)`
  have hpt : ∀ (b : β) (a : α) (c : γ),
      pXYZ a b c * (Real.log (pXY a b) + Real.log (pYZ b c) -
        Real.log (pXYZ a b c) - Real.log (pY b)) ≤
      pXY a b * pYZ b c / pY b - pXYZ a b c := by
    intro b a c
    rcases lt_or_eq_of_le (hpXYZ_nn a b c) with hpos | hzero
    · have hXY_pos : 0 < pXY a b := lt_of_lt_of_le hpos (hle_XY a b c)
      have hYZ_pos : 0 < pYZ b c := lt_of_lt_of_le hpos (hle_YZ a b c)
      have hY_pos : 0 < pY b := lt_of_lt_of_le hpos (hle_Y a b c)
      have harg : 0 < (pXY a b * pYZ b c) / (pXYZ a b c * pY b) := by positivity
      have hlog := Real.log_le_sub_one_of_pos harg
      have hlog_eq : Real.log ((pXY a b * pYZ b c) / (pXYZ a b c * pY b)) =
          Real.log (pXY a b) + Real.log (pYZ b c) - Real.log (pXYZ a b c) - Real.log (pY b) := by
        rw [Real.log_div (mul_ne_zero hXY_pos.ne' hYZ_pos.ne') (mul_ne_zero hpos.ne' hY_pos.ne'),
          Real.log_mul hXY_pos.ne' hYZ_pos.ne', Real.log_mul hpos.ne' hY_pos.ne']
        ring
      rw [hlog_eq] at hlog
      have hmul := mul_le_mul_of_nonneg_left hlog hpos.le
      have hrhs : pXYZ a b c * ((pXY a b * pYZ b c) / (pXYZ a b c * pY b) - 1) =
          pXY a b * pYZ b c / pY b - pXYZ a b c := by
        field_simp [hpos.ne', hY_pos.ne']
      linarith
    · rw [← hzero, zero_mul, sub_zero]
      exact div_nonneg (mul_nonneg (hpXY_nn a b) (hpYZ_nn b c)) (hpY_nn b)
  have hsum_le : condH X (fun ω => (Y ω, Z ω)) - condH X Y ≤
      ∑ b : β, ∑ a : α, ∑ c : γ, (pXY a b * pYZ b c / pY b - pXYZ a b c) := by
    rw [hdiff]
    exact Finset.sum_le_sum fun b _ => Finset.sum_le_sum fun a _ =>
      Finset.sum_le_sum fun c _ => hpt b a c
  have hsum_zero : (∑ b : β, ∑ a : α, ∑ c : γ, (pXY a b * pYZ b c / pY b - pXYZ a b c)) = 0 := by
    simp_rw [Finset.sum_sub_distrib]
    have hleft : (∑ b : β, ∑ a : α, ∑ c : γ, pXY a b * pYZ b c / pY b) = 1 := by
      have hstep : ∀ b : β, (∑ a : α, ∑ c : γ, pXY a b * pYZ b c / pY b) = pY b := by
        intro b
        calc (∑ a : α, ∑ c : γ, pXY a b * pYZ b c / pY b)
            = ∑ a : α, (pXY a b * (∑ c : γ, pYZ b c)) / pY b := by
              refine Finset.sum_congr rfl fun a _ => ?_
              rw [← Finset.sum_div, ← Finset.mul_sum]
          _ = ((∑ a : α, pXY a b) * pY b) / pY b := by
              rw [hsum_c_YZ b, ← Finset.sum_div, ← Finset.sum_mul]
          _ = (pY b * pY b) / pY b := by rw [hsum_a_XY b]
          _ = pY b := by
              by_cases hb : pY b = 0
              · simp [hb]
              · exact mul_div_cancel_right₀ (pY b) hb
      simp_rw [hstep]
      exact sum_readingProb Y
    have hright : (∑ b : β, ∑ a : α, ∑ c : γ, pXYZ a b c) = 1 := by
      simp_rw [hsum_c, hsum_a_XY]
      exact sum_readingProb Y
    rw [hleft, hright, sub_self]
  linarith

/-- **Data-Processing / Coarsening Inequality (`H(X | Y) ≤ H(X | f(Y))`):** -/
theorem condH_le_of_coarsening {Ω α β γ : Type*}
    [Fintype Ω] [Nonempty Ω]
    [Fintype α] [Fintype β] [Fintype γ]
    [DecidableEq α] [DecidableEq β] [DecidableEq γ]
    (X : Ω → α) (Y : Ω → β) (f : β → γ) :
    condH X Y ≤ condH X (fun ω => f (Y ω)) := by
  have h1 : condH X Y = condH X (fun ω => (f (Y ω), Y ω)) := by
    unfold condH
    have he1 : shannonH (fun ω => (X ω, (f (Y ω), Y ω))) = shannonH (fun ω => (X ω, Y ω)) := by
      have h := condH_of_deterministic_coarsening (fun ω => (X ω, Y ω)) (fun p => f p.2)
      have heq : shannonH (fun ω => (X ω, (f (Y ω), Y ω))) =
          shannonH (fun ω => ((X ω, Y ω), f (Y ω))) := by
        let e : α × (γ × β) ≃ (α × β) × γ :=
          { toFun := fun p => ((p.1, p.2.2), p.2.1)
            invFun := fun q => (q.1.1, (q.2, q.1.2))
            left_inv := fun _ => rfl
            right_inv := fun _ => rfl }
        exact (shannonH_and_condH_of_equiv _ _ e (fun _ => rfl)).1
      rw [heq]
      exact h.1
    have he2 : shannonH (fun ω => (f (Y ω), Y ω)) = shannonH Y := by
      rw [shannonH_prod_comm]
      exact (condH_of_deterministic_coarsening Y f).1
    rw [he1, he2]
  rw [h1]
  exact condH_pair_right_le X (fun ω => f (Y ω)) Y

/-- Adjoint additive homomorphism `f^* : (Fin t → ZMod N) →+ (Fin p → ZMod N)` of an arbitrary
homomorphism `f : (Fin p → ZMod N) →+ (Fin t → ZMod N)` under the standard dot pairing. -/
def zmodHomAdjoint {p t N : ℕ}
    (f : (Fin p → ZMod N) →+ (Fin t → ZMod N)) :
    (Fin t → ZMod N) →+ (Fin p → ZMod N) where
  toFun υ j := ∑ i : Fin t, υ i * f (Pi.single j 1) i
  map_zero' := by funext j; simp
  map_add' υ₁ υ₂ := by funext j; simp [add_mul, Finset.sum_add_distrib]

/-- Exact bilinear adjoint identity `∑ j, f^*(υ)_j * u_j = ∑ i, υ_i * f(u)_i` for every
`AddMonoidHom` `f : (Fin p → ZMod N) →+ (Fin t → ZMod N)`. -/
theorem zmodHomAdjoint_dot {p t N : ℕ} [NeZero N]
    (f : (Fin p → ZMod N) →+ (Fin t → ZMod N))
    (u : Fin p → ZMod N) (υ : Fin t → ZMod N) :
    (∑ j : Fin p, zmodHomAdjoint f υ j * u j) = ∑ i : Fin t, υ i * f u i := by
  have hu_expand : u = ∑ j : Fin p, (u j).val • Pi.single (M := fun _ : Fin p => ZMod N) j 1 := by
    funext k
    rw [Finset.sum_apply, Finset.sum_eq_single k]
    · simp only [Pi.smul_apply, Pi.single_eq_same, nsmul_eq_mul, mul_one]
      exact (ZMod.natCast_zmod_val (u k)).symm
    · intro j _ hjk
      simp [Pi.single_eq_of_ne (Ne.symm hjk)]
    · intro hk; exact (hk (Finset.mem_univ k)).elim
  have hfu : ∀ i : Fin t, f u i = ∑ j : Fin p, f (Pi.single j 1) i * u j := by
    intro i
    conv_lhs => rw [hu_expand]
    rw [map_sum, Finset.sum_apply]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [map_nsmul, Pi.smul_apply, nsmul_eq_mul, mul_comm, ZMod.natCast_zmod_val]
  calc (∑ j : Fin p, zmodHomAdjoint f υ j * u j)
      = ∑ j : Fin p, ∑ i : Fin t, υ i * f (Pi.single j 1) i * u j := by
        refine Finset.sum_congr rfl fun j _ => ?_
        dsimp only [zmodHomAdjoint, AddMonoidHom.coe_mk, ZeroHom.coe_mk]
        rw [Finset.sum_mul]
    _ = ∑ i : Fin t, ∑ j : Fin p, υ i * (f (Pi.single j 1) i * u j) := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
    _ = ∑ i : Fin t, υ i * (∑ j : Fin p, f (Pi.single j 1) i * u j) := by
        refine Finset.sum_congr rfl fun i _ => (Finset.mul_sum _ _ _).symm
    _ = ∑ i : Fin t, υ i * f u i := by
        refine Finset.sum_congr rfl fun i _ => by rw [hfu i]

/-- Single-coordinate box-addition carry bit (`c ∈ {0, 1}`): on `ZMod (Q * L)`, the box index of
`x + y` equals `box(x) + box(y) + c` for some `c : Fin 2`. -/
theorem torusBoxIdx_add_carry_bit {L Q : ℕ} (hL : 0 < L) (hQ : 0 < Q)
    (x y : ZMod (Q * L)) :
    haveI : NeZero Q := ⟨hQ.ne'⟩
    haveI : NeZero (Q * L) := ⟨(Nat.mul_pos hQ hL).ne'⟩
    ∃ c : Fin 2,
      (((x + y).val / L : ℕ) : ZMod Q) =
        ((x.val / L : ℕ) : ZMod Q) + ((y.val / L : ℕ) : ZMod Q) + (c.1 : ZMod Q) := by
  have : NeZero Q := ⟨hQ.ne'⟩
  have : NeZero (Q * L) := ⟨(Nat.mul_pos hQ hL).ne'⟩
  set r₁ := x.val % L
  set r₂ := y.val % L
  set c := (r₁ + r₂) / L
  have hr₁ : r₁ < L := Nat.mod_lt x.val hL
  have hr₂ : r₂ < L := Nat.mod_lt y.val hL
  have hc_lt : c < 2 := Nat.div_lt_of_lt_mul (by omega)
  refine ⟨⟨c, hc_lt⟩, ?_⟩
  have hxy_val : (x + y).val = (x.val + y.val) % (Q * L) := ZMod.val_add x y
  set m := (x.val + y.val) / (Q * L)
  have hsum_eq : x.val + y.val = Q * L * m + (x + y).val := by
    rw [hxy_val]
    exact (Nat.div_add_mod (x.val + y.val) (Q * L)).symm
  have hdiv_lhs : (x.val + y.val) / L = x.val / L + y.val / L + c := by
    have hdecomp : x.val + y.val = L * (x.val / L + y.val / L + c) + (r₁ + r₂) % L := by
      have hx := (Nat.div_add_mod x.val L).symm
      have hy := (Nat.div_add_mod y.val L).symm
      have hr := (Nat.div_add_mod (r₁ + r₂) L).symm
      dsimp only [r₁, r₂, c] at hx hy hr ⊢
      linarith
    rw [hdecomp, Nat.mul_add_div hL, Nat.div_eq_of_lt (Nat.mod_lt _ hL), add_zero]
  have hdiv_rhs : (x.val + y.val) / L = Q * m + (x + y).val / L := by
    have hmul : Q * L * m = L * (Q * m) := by ring
    rw [hsum_eq, hmul, Nat.mul_add_div hL]
  have hnat : Q * m + (x + y).val / L = x.val / L + y.val / L + c := hdiv_rhs.symm.trans hdiv_lhs
  have hcast := congrArg (Nat.cast : ℕ → ZMod Q) hnat
  simp only [Nat.cast_add, Nat.cast_mul, ZMod.natCast_self, zero_mul, zero_add] at hcast
  exact hcast

/-- **Finite Dual-Box Calibration for Arbitrary Linear Maps:**
For ALL dimensions `p, t : ℕ`, ALL box scales `16 ≤ Q` and `16 ≤ L`, and ANY additive
homomorphism `f : (Fin p → ZMod (Q * L)) →+ (Fin t → ZMod (Q * L))`, with radius-`Q` wire boxes
`U, V`, image sumset `f(U) + V`, and independent uniform labels `(ξ, υ)` setting
`Z = ξ - f^*(υ)` and `D = H(R_A(ξ) | R_A(Z), R_B(υ))`:
  `|Real.log |f(U) + V| - t * Real.log Q - D| ≤ (p + t) * Real.log 120 + p * Real.log 2`. -/
theorem dual_box_linear_image_condH_calibration {p t Q L : ℕ}
    (hQ : 16 ≤ Q) (hL : 16 ≤ L)
    (f : (Fin p → ZMod (Q * L)) →+ (Fin t → ZMod (Q * L))) :
    haveI : NeZero Q := ⟨by omega⟩
    haveI : NeZero (Q * L) := ⟨(Nat.mul_pos (by omega) (by omega)).ne'⟩
    let U : Finset (Fin p → ZMod (Q * L)) := periodicBox (p := p) (N := Q * L) Q
    let V : Finset (Fin t → ZMod (Q * L)) := periodicBox (p := t) (N := Q * L) Q
    let fU_add_V : Finset (Fin t → ZMod (Q * L)) := (U ×ˢ V).image (fun uv => f uv.1 + uv.2)
    let R_A : (Fin p → ZMod (Q * L)) → (Fin p → ZMod Q) := torusBoxIdx (k := p) L Q
    let R_B : (Fin t → ZMod (Q * L)) → (Fin t → ZMod Q) := torusBoxIdx (k := t) L Q
    let Z : (Fin p → ZMod (Q * L)) × (Fin t → ZMod (Q * L)) → (Fin p → ZMod (Q * L)) :=
      fun w => w.1 - zmodHomAdjoint f w.2
    let D : ℝ := condH (fun w => R_A w.1) (fun w => (R_A (Z w), R_B w.2))
    |Real.log (fU_add_V.card : ℝ) - (t : ℝ) * Real.log (Q : ℝ) - D| ≤
      ((p + t : ℕ) : ℝ) * Real.log 120 + (p : ℝ) * Real.log 2 := by
  classical
  have hQ_pos : 0 < Q := by omega
  have hL_pos : 0 < L := by omega
  have hQL_pos : 0 < Q * L := Nat.mul_pos hQ_pos hL_pos
  have : NeZero Q := ⟨hQ_pos.ne'⟩
  have : NeZero (Q * L) := ⟨hQL_pos.ne'⟩
  intro U V fU_add_V R_A R_B Z D
  let Ω := (Fin p → ZMod (Q * L)) × (Fin t → ZMod (Q * L))
  -- Splitting equivalence `(Fin (p + t) → ZMod (Q * L)) ≃+ Ω`
  let eProd : (Fin (p + t) → ZMod (Q * L)) ≃+ Ω :=
    { toFun := fun x => (fun j => x ⟨j.1, by omega⟩, fun i => x ⟨p + i.1, by omega⟩)
      invFun := fun w k => if h : k.1 < p then w.1 ⟨k.1, h⟩ else w.2 ⟨k.1 - p, by omega⟩
      left_inv := fun x => by
        funext k
        by_cases h : k.1 < p
        · simp [h]
        · have hsub : p + (k.1 - p) = k.1 := by omega
          simp [h, hsub]
      right_inv := fun ⟨u, v⟩ => by
        apply Prod.ext
        · funext j; simp [j.2]
        · funext i
          have hnot : ¬ (p + i.1 < p) := by omega
          simp [hnot]
      map_add' := fun x y => by ext <;> rfl }
  -- Graph quotient `q_f (u, v) = f u + v` and kernel `Δ = ker q_f`
  let q_f : (Fin (p + t) → ZMod (Q * L)) →+ (Fin t → ZMod (Q * L)) :=
    { toFun := fun x => f (eProd x).1 + (eProd x).2
      map_zero' := by simp
      map_add' := fun x y => by
        change f ((eProd x).1 + (eProd y).1) + ((eProd x).2 + (eProd y).2) = _
        rw [map_add]; abel }
  have hqf_surj : Function.Surjective q_f := fun v =>
    ⟨eProd.symm (0, v), by change f (eProd (eProd.symm (0, v))).1 + (eProd (eProd.symm (0, v))).2 = v; simp⟩
  let Δ : AddSubgroup (Fin (p + t) → ZMod (Q * L)) := q_f.ker
  let H : AddSubgroup (Fin (p + t) → ZMod (Q * L)) := pontryaginAnnihilator Δ
  -- Step 1: `|q_Δ(B_{p+t}(Q))| = |f(U) + V|`
  have hcard_eq :
      ((periodicBox (p := p + t) (N := Q * L) Q).image (QuotientAddGroup.mk' Δ)).card =
        fU_add_V.card := by
    let eQ := QuotientAddGroup.quotientKerEquivOfSurjective q_f hqf_surj
    have hbox_iff : ∀ x : Fin (p + t) → ZMod (Q * L),
        x ∈ periodicBox (p := p + t) (N := Q * L) Q ↔ eProd x ∈ U ×ˢ V := by
      intro x
      rw [Finset.mem_product]
      simp only [periodicBox, U, V, Finset.mem_filter, Finset.mem_univ, true_and,
        torusDist, Finset.sup_le_iff]
      constructor
      · intro hx
        exact ⟨fun j _ => hx ⟨j.1, by omega⟩ trivial,
               fun i _ => hx ⟨p + i.1, by omega⟩ trivial⟩
      · rintro ⟨hu, hv⟩ k _
        by_cases hk : k.1 < p
        · exact hu ⟨k.1, hk⟩ trivial
        · have hidx : (⟨p + (k.1 - p), by omega⟩ : Fin (p + t)) = k := Fin.ext (by dsimp; omega)
          have h := hv ⟨k.1 - p, by omega⟩ trivial
          rwa [show (eProd x).2 ⟨k.1 - p, by omega⟩ = x k from congrArg x hidx] at h
    refine Finset.card_bij (fun y _ => eQ y) ?_ ?_ ?_
    · intro y hy
      rcases Finset.mem_image.mp hy with ⟨x, hx, rfl⟩
      have heQ : eQ (QuotientAddGroup.mk' Δ x) = q_f x := rfl
      rw [heQ]
      exact Finset.mem_image.mpr ⟨eProd x, (hbox_iff x).mp hx, rfl⟩
    · intro y₁ _ y₂ _ h; exact eQ.injective h
    · intro z hz
      rcases Finset.mem_image.mp hz with ⟨uv, huv, rfl⟩
      refine ⟨QuotientAddGroup.mk' Δ (eProd.symm uv), ?_, ?_⟩
      · refine Finset.mem_image.mpr ⟨eProd.symm uv, ?_, rfl⟩
        rw [hbox_iff, eProd.apply_symm_apply]
        exact huv
      · change q_f (eProd.symm uv) = f uv.1 + uv.2
        change f (eProd (eProd.symm uv)).1 + (eProd (eProd.symm uv)).2 = f uv.1 + uv.2
        rw [eProd.apply_symm_apply]
  -- Step 2: `H = pontryaginAnnihilator Δ = ker (Z ∘ eProd)`
  let Z_hom : (Fin (p + t) → ZMod (Q * L)) →+ (Fin p → ZMod (Q * L)) :=
    { toFun := fun x => Z (eProd x)
      map_zero' := by simp [Z]
      map_add' := fun x y => by
        change ((eProd x).1 + (eProd y).1) - zmodHomAdjoint f ((eProd x).2 + (eProd y).2) = _
        rw [map_add]; dsimp only [Z]; abel }
  have hZ_surj : Function.Surjective Z_hom := fun z =>
    ⟨eProd.symm (z, 0), by change Z (eProd (eProd.symm (z, 0))) = z; simp [Z]⟩
  have hH_eq : H = Z_hom.ker := by
    ext x
    simp only [H, pontryaginAnnihilator, AddSubgroup.mem_mk, AddMonoidHom.mem_ker]
    constructor
    · intro hx
      funext j
      let y := eProd.symm (Pi.single j 1, -f (Pi.single j 1))
      have hy : y ∈ Δ := by
        change q_f y = 0
        change f (eProd (eProd.symm _)).1 + (eProd (eProd.symm _)).2 = 0
        rw [eProd.apply_symm_apply]
        simp
      have hdot := hx y hy
      have hsplit : (∑ k : Fin (p + t), x k * y k) =
          (∑ r : Fin p, (eProd x).1 r * (eProd y).1 r) +
          (∑ i : Fin t, (eProd x).2 i * (eProd y).2 i) := by
        let eSum : Fin p ⊕ Fin t ≃ Fin (p + t) := finSumFinEquiv
        rw [← Fintype.sum_equiv eSum _ (fun k => x k * y k) (fun _ => rfl), Fintype.sum_sum_type]
        rfl
      rw [hsplit] at hdot
      have hy_prod : eProd y = (Pi.single j 1, -f (Pi.single j 1)) := eProd.apply_symm_apply _
      rw [hy_prod] at hdot
      dsimp only at hdot
      have h1 : (∑ r : Fin p, (eProd x).1 r * Pi.single (M := fun _ : Fin p => ZMod (Q * L)) j 1 r) =
          (eProd x).1 j := by
        rw [Finset.sum_eq_single j]
        · simp
        · intro r _ hrj; simp [Pi.single_eq_of_ne hrj]
        · intro hj; exact (hj (Finset.mem_univ j)).elim
      have h2 : (∑ i : Fin t, (eProd x).2 i * (-f (Pi.single j 1)) i) =
          -zmodHomAdjoint f (eProd x).2 j := by
        simp only [Pi.neg_apply, mul_neg, Finset.sum_neg_distrib, zmodHomAdjoint,
          AddMonoidHom.coe_mk, ZeroHom.coe_mk]
      rw [h1, h2] at hdot
      change (eProd x).1 j - zmodHomAdjoint f (eProd x).2 j = 0
      simpa [sub_eq_add_neg] using hdot
    · intro hx y hy
      have hy_eq : (eProd y).2 = -f (eProd y).1 := by
        have h0 : f (eProd y).1 + (eProd y).2 = 0 := hy
        exact eq_neg_of_add_eq_zero_right h0
      have hsplit : (∑ k : Fin (p + t), x k * y k) =
          (∑ r : Fin p, (eProd x).1 r * (eProd y).1 r) +
          (∑ i : Fin t, (eProd x).2 i * (eProd y).2 i) := by
        let eSum : Fin p ⊕ Fin t ≃ Fin (p + t) := finSumFinEquiv
        rw [← Fintype.sum_equiv eSum _ (fun k => x k * y k) (fun _ => rfl), Fintype.sum_sum_type]
        rfl
      rw [hsplit, hy_eq]
      have h2 : (∑ i : Fin t, (eProd x).2 i * (-f (eProd y).1) i) =
          -(∑ r : Fin p, zmodHomAdjoint f (eProd x).2 r * (eProd y).1 r) := by
        simp only [Pi.neg_apply, mul_neg, Finset.sum_neg_distrib]
        rw [zmodHomAdjoint_dot]
      rw [h2, ← sub_eq_add_neg, ← Finset.sum_sub_distrib]
      have hx_eq : (eProd x).1 = zmodHomAdjoint f (eProd x).2 := sub_eq_zero.mp hx
      rw [hx_eq]
      simp
  -- Apply `uniform_dual_box_condH_calibration` on `Fin (p + t) → ZMod (Q * L)`
  have hcal_raw := uniform_dual_box_condH_calibration (p := p + t) (Q := Q) (L := L) hQ hL Δ
  have hcal : |Real.log (fU_add_V.card : ℝ) -
      condH (torusBoxIdx (k := p + t) L Q) (QuotientAddGroup.mk' H)| ≤
      ((p + t : ℕ) : ℝ) * Real.log 120 := by
    rw [← hcard_eq]
    convert hcal_raw
  -- Transport `condH (torusBoxIdx L Q) (mk' H)` to `condH (fun w : Ω => (R_A w.1, R_B w.2)) Z`
  let eBox : (Fin (p + t) → ZMod Q) ≃ (Fin p → ZMod Q) × (Fin t → ZMod Q) :=
    { toFun := fun q => (fun j => q ⟨j.1, by omega⟩, fun i => q ⟨p + i.1, by omega⟩)
      invFun := fun ab k => if h : k.1 < p then ab.1 ⟨k.1, h⟩ else ab.2 ⟨k.1 - p, by omega⟩
      left_inv := fun q => by
        funext k; by_cases h : k.1 < p
        · simp [h]
        · have hsub : p + (k.1 - p) = k.1 := by omega
          simp [h, hsub]
      right_inv := fun ⟨a, b⟩ => by
        apply Prod.ext
        · funext j; simp [j.2]
        · funext i
          have hnot : ¬ (p + i.1 < p) := by omega
          simp [hnot] }
  let eZ : ((Fin (p + t) → ZMod (Q * L)) ⧸ H) ≃ (Fin p → ZMod (Q * L)) :=
    (QuotientAddGroup.quotientAddEquivOfEq hH_eq).toEquiv.trans
      (QuotientAddGroup.quotientKerEquivOfSurjective Z_hom hZ_surj).toEquiv
  have hcond_eq : condH (torusBoxIdx (k := p + t) L Q) (QuotientAddGroup.mk' H) =
      condH (fun w : Ω => (R_A w.1, R_B w.2)) Z := by
    unfold condH
    have hH1 : shannonH (fun x => (torusBoxIdx (k := p + t) L Q x, QuotientAddGroup.mk' H x)) =
        shannonH (fun w : Ω => ((R_A w.1, R_B w.2), Z w)) := by
      have h1 := (shannonH_and_condH_of_equiv
        (fun x => (torusBoxIdx (k := p + t) L Q x, QuotientAddGroup.mk' H x))
        (fun x => ((R_A (eProd x).1, R_B (eProd x).2), Z (eProd x)))
        (eBox.prodCongr eZ) (fun _ => rfl)).1
      exact h1.trans (shannonH_comp_equiv eProd.toEquiv (fun w : Ω => ((R_A w.1, R_B w.2), Z w)))
    have hH2 : shannonH (QuotientAddGroup.mk' H) = shannonH Z := by
      have h1 := (shannonH_and_condH_of_equiv (QuotientAddGroup.mk' H) (fun x => Z (eProd x))
        eZ (fun _ => rfl)).1
      exact h1.trans (shannonH_comp_equiv eProd.toEquiv Z)
    rw [hH1, hH2]
  rw [hcond_eq] at hcal
  -- Step 3: `condH (R_A, R_B) Z = t * log Q + h`, where `h := condH R_A (Z, R_B)`
  let h : ℝ := condH (fun w : Ω => R_A w.1) (fun w : Ω => (Z w, R_B w.2))
  let Φ : Ω ≃ Ω :=
    { toFun := fun w => (w.1 - zmodHomAdjoint f w.2, w.2)
      invFun := fun w => (w.1 + zmodHomAdjoint f w.2, w.2)
      left_inv := fun ⟨ξ, υ⟩ => by apply Prod.ext <;> simp
      right_inv := fun ⟨z, υ⟩ => by apply Prod.ext <;> simp }
  have hZ_RB : shannonH (fun w : Ω => (Z w, R_B w.2)) - shannonH Z = (t : ℝ) * Real.log (Q : ℝ) := by
    have h1 : shannonH (fun w : Ω => (Z w, R_B w.2)) =
        shannonH (id : (Fin p → ZMod (Q * L)) → (Fin p → ZMod (Q * L))) + shannonH R_B := by
      rw [← shannonH_prod_independent (id : (Fin p → ZMod (Q * L)) → _) R_B]
      exact (shannonH_comp_equiv Φ (fun w : Ω => (w.1, R_B w.2)))
    have h2 : shannonH Z = shannonH (id : (Fin p → ZMod (Q * L)) → (Fin p → ZMod (Q * L))) := by
      have hid : shannonH (fun w : Ω => (id w.1, (fun _ : Fin t → ZMod (Q * L) => ()) w.2)) =
          shannonH (id : (Fin p → ZMod (Q * L)) → _) + shannonH (fun _ : Fin t → ZMod (Q * L) => ()) :=
        shannonH_prod_independent _ _
      have hunit : shannonH (fun _ : Fin t → ZMod (Q * L) => ()) = 0 := by
        unfold shannonH
        simp only [Finset.univ_unique, PUnit.default_eq_unit, Finset.sum_singleton]
        have hprob1 : readingProb (fun _ : Fin t → ZMod (Q * L) => ()) () = 1 := by
          unfold readingProb readingFiber
          simp only [Finset.filter_true, Finset.card_univ]
          exact div_self (Nat.cast_ne_zero.mpr Fintype.card_ne_zero)
        rw [hprob1, Real.log_one, mul_zero, neg_zero]
      have heq : shannonH Z = shannonH (fun w : Ω => (id w.1, ())) := by
        have htr := shannonH_comp_equiv Φ (fun w : Ω => w.1)
        have hpair := (shannonH_and_condH_of_equiv (fun w : Ω => w.1) (fun w : Ω => (id w.1, ()))
          (Equiv.prodPUnit _).symm (fun _ => rfl)).1
        exact htr.trans hpair
      rw [heq, hid, hunit, add_zero]
    rw [h1, h2, add_sub_cancel_left]
    exact shannonH_torusBoxIdx t L Q hL_pos hQ_pos
  have hstep3 : condH (fun w : Ω => (R_A w.1, R_B w.2)) Z = (t : ℝ) * Real.log (Q : ℝ) + h := by
    dsimp only [h]
    unfold condH
    have hreassoc : shannonH (fun w : Ω => ((R_A w.1, R_B w.2), Z w)) =
        shannonH (fun w : Ω => (R_A w.1, (Z w, R_B w.2))) := by
      let e : ((Fin p → ZMod Q) × (Fin t → ZMod Q)) × (Fin p → ZMod (Q * L)) ≃
          (Fin p → ZMod Q) × ((Fin p → ZMod (Q * L)) × (Fin t → ZMod Q)) :=
        { toFun := fun q => (q.1.1, (q.2, q.1.2))
          invFun := fun q => ((q.1, q.2.2), q.2.1)
          left_inv := fun _ => rfl
          right_inv := fun _ => rfl }
      exact (shannonH_and_condH_of_equiv _ _ e (fun _ => rfl)).1
    rw [hreassoc]
    linarith [hZ_RB]
  -- Step 4: `0 ≤ D - h ≤ p * Real.log 2`
  have hh_le_D : h ≤ D := by
    dsimp only [h, D]
    exact condH_le_of_coarsening (fun w : Ω => R_A w.1) (fun w : Ω => (Z w, R_B w.2))
      (fun p => (R_A p.1, p.2))
  have hD_sub_h_le : D - h ≤ (p : ℝ) * Real.log 2 := by
    let S : Ω → (Fin p → ZMod Q) := fun w => R_A (zmodHomAdjoint f w.2)
    -- (4a) Independence of `z` and `υ`: `H(S | Z, R_B) = H(S | R_A(Z), R_B)`
    have hind : shannonH (fun w : Ω => (S w, (Z w, R_B w.2))) - shannonH (fun w : Ω => (Z w, R_B w.2)) =
        shannonH (fun w : Ω => (S w, (R_A (Z w), R_B w.2))) - shannonH (fun w : Ω => (R_A (Z w), R_B w.2)) := by
      have ha1 : shannonH (fun w : Ω => (S w, (Z w, R_B w.2))) =
          shannonH (id : (Fin p → ZMod (Q * L)) → _) + shannonH (fun υ => (R_A (zmodHomAdjoint f υ), R_B υ)) := by
        let e1 : (Fin p → ZMod Q) × ((Fin p → ZMod (Q * L)) × (Fin t → ZMod Q)) ≃
            (Fin p → ZMod (Q * L)) × ((Fin p → ZMod Q) × (Fin t → ZMod Q)) :=
          { toFun := fun q => (q.2.1, (q.1, q.2.2))
            invFun := fun q => (q.2.1, (q.1, q.2.2))
            left_inv := fun _ => rfl
            right_inv := fun _ => rfl }
        have hswap := (shannonH_and_condH_of_equiv
          (fun w : Ω => (S w, (Z w, R_B w.2)))
          (fun w : Ω => (Z w, (S w, R_B w.2))) e1 (fun _ => rfl)).1
        rw [hswap, ← shannonH_prod_independent (id : (Fin p → ZMod (Q * L)) → _)
          (fun υ => (R_A (zmodHomAdjoint f υ), R_B υ))]
        exact shannonH_comp_equiv Φ (fun w : Ω => (w.1, (R_A (zmodHomAdjoint f w.2), R_B w.2)))
      have ha2 : shannonH (fun w : Ω => (Z w, R_B w.2)) =
          shannonH (id : (Fin p → ZMod (Q * L)) → _) + shannonH R_B := by
        rw [← shannonH_prod_independent (id : (Fin p → ZMod (Q * L)) → _) R_B]
        exact shannonH_comp_equiv Φ (fun w : Ω => (w.1, R_B w.2))
      have hb1 : shannonH (fun w : Ω => (S w, (R_A (Z w), R_B w.2))) =
          shannonH R_A + shannonH (fun υ => (R_A (zmodHomAdjoint f υ), R_B υ)) := by
        let e2 : (Fin p → ZMod Q) × ((Fin p → ZMod Q) × (Fin t → ZMod Q)) ≃
            (Fin p → ZMod Q) × ((Fin p → ZMod Q) × (Fin t → ZMod Q)) :=
          { toFun := fun q => (q.2.1, (q.1, q.2.2))
            invFun := fun q => (q.2.1, (q.1, q.2.2))
            left_inv := fun _ => rfl
            right_inv := fun _ => rfl }
        have hswap := (shannonH_and_condH_of_equiv
          (fun w : Ω => (S w, (R_A (Z w), R_B w.2)))
          (fun w : Ω => (R_A (Z w), (S w, R_B w.2))) e2 (fun _ => rfl)).1
        rw [hswap, ← shannonH_prod_independent R_A (fun υ => (R_A (zmodHomAdjoint f υ), R_B υ))]
        exact shannonH_comp_equiv Φ (fun w : Ω => (R_A w.1, (R_A (zmodHomAdjoint f w.2), R_B w.2)))
      have hb2 : shannonH (fun w : Ω => (R_A (Z w), R_B w.2)) = shannonH R_A + shannonH R_B := by
        rw [← shannonH_prod_independent R_A R_B]
        exact shannonH_comp_equiv Φ (fun w : Ω => (R_A w.1, R_B w.2))
      rw [ha1, ha2, hb1, hb2]; ring
    -- (4b) Data processing: `H(S | R_A(ξ), Z, R_B) ≤ H(S | R_A(ξ), R_A(Z), R_B)`
    have hdp : condH S (fun w : Ω => (R_A w.1, (Z w, R_B w.2))) ≤
        condH S (fun w : Ω => (R_A w.1, (R_A (Z w), R_B w.2))) :=
      condH_le_of_coarsening S (fun w : Ω => (R_A w.1, (Z w, R_B w.2)))
        (fun q => (q.1, (R_A q.2.1, q.2.2)))
    -- (4c) Nonnegativity: `0 ≤ H(R_A(ξ) | S, Z, R_B)`
    have hnn : 0 ≤ condH (fun w : Ω => R_A w.1) (fun w : Ω => (S w, (Z w, R_B w.2))) :=
      condH_nonneg _ _
    -- (4d) Carry-bit bound: `H(R_A(ξ) | S, R_A(Z), R_B) ≤ p * Real.log 2`
    have hcarry : condH (fun w : Ω => R_A w.1) (fun w : Ω => (S w, (R_A (Z w), R_B w.2))) ≤
        (p : ℝ) * Real.log 2 := by
      have hfib_le : ∀ b : (Fin p → ZMod Q) × ((Fin p → ZMod Q) × (Fin t → ZMod Q)),
          ((readingFiber (fun w : Ω => (S w, (R_A (Z w), R_B w.2))) b).image
            (fun w : Ω => R_A w.1)).card ≤ 2 ^ p := by
        intro b
        let cand : (Fin p → Fin 2) → (Fin p → ZMod Q) := fun c j => b.2.1 j + b.1 j + (c j).1
        have hsub : (readingFiber (fun w : Ω => (S w, (R_A (Z w), R_B w.2))) b).image
            (fun w : Ω => R_A w.1) ⊆ Finset.univ.image cand := by
          intro y hy
          rcases Finset.mem_image.mp hy with ⟨w, hw, rfl⟩
          have hwb := (Finset.mem_filter.mp hw).2
          have hSw : S w = b.1 := congrArg Prod.fst hwb
          have hZw : R_A (Z w) = b.2.1 := congrArg (fun q => q.2.1) hwb
          choose c hc using fun j : Fin p =>
            torusBoxIdx_add_carry_bit hL_pos hQ_pos (Z w j) (zmodHomAdjoint f w.2 j)
          refine Finset.mem_image.mpr ⟨c, Finset.mem_univ _, ?_⟩
          funext j
          have hadd : Z w j + zmodHomAdjoint f w.2 j = w.1 j := sub_add_cancel (w.1 j) _
          have hj := hc j
          rw [hadd] at hj
          dsimp only [cand]
          rw [← hZw, ← hSw]
          exact hj.symm
        calc ((readingFiber (fun w : Ω => (S w, (R_A (Z w), R_B w.2))) b).image
              (fun w : Ω => R_A w.1)).card
            ≤ (Finset.univ.image cand).card := Finset.card_le_card hsub
          _ ≤ (Finset.univ : Finset (Fin p → Fin 2)).card := Finset.card_image_le
          _ = 2 ^ p := by simp [Fintype.card_fin]
      have h := condH_le_log_of_bounded_overlap
        (fun w : Ω => R_A w.1) (fun w : Ω => (S w, (R_A (Z w), R_B w.2)))
        (Nat.pow_pos Nat.zero_lt_two) hfib_le
      rwa [Nat.cast_pow, Nat.cast_ofNat, Real.log_pow] at h
    -- Re-associate the 4-tuple entropies to telescope `(4a)–(4d)`
    have hEq_fine : shannonH (fun w : Ω => (S w, (R_A w.1, (Z w, R_B w.2)))) =
        shannonH (fun w : Ω => (R_A w.1, (S w, (Z w, R_B w.2)))) := by
      let e : (Fin p → ZMod Q) × ((Fin p → ZMod Q) × ((Fin p → ZMod (Q * L)) × (Fin t → ZMod Q))) ≃
          (Fin p → ZMod Q) × ((Fin p → ZMod Q) × ((Fin p → ZMod (Q * L)) × (Fin t → ZMod Q))) :=
        { toFun := fun q => (q.2.1, (q.1, q.2.2))
          invFun := fun q => (q.2.1, (q.1, q.2.2))
          left_inv := fun _ => rfl
          right_inv := fun _ => rfl }
      exact (shannonH_and_condH_of_equiv _ _ e (fun _ => rfl)).1
    have hEq_coarse : shannonH (fun w : Ω => (S w, (R_A w.1, (R_A (Z w), R_B w.2)))) =
        shannonH (fun w : Ω => (R_A w.1, (S w, (R_A (Z w), R_B w.2)))) := by
      let e : (Fin p → ZMod Q) × ((Fin p → ZMod Q) × ((Fin p → ZMod Q) × (Fin t → ZMod Q))) ≃
          (Fin p → ZMod Q) × ((Fin p → ZMod Q) × ((Fin p → ZMod Q) × (Fin t → ZMod Q))) :=
        { toFun := fun q => (q.2.1, (q.1, q.2.2))
          invFun := fun q => (q.2.1, (q.1, q.2.2))
          left_inv := fun _ => rfl
          right_inv := fun _ => rfl }
      exact (shannonH_and_condH_of_equiv _ _ e (fun _ => rfl)).1
    unfold condH at hdp hnn hcarry
    dsimp only [D, h]
    unfold condH
    rw [hEq_fine, hEq_coarse] at hdp
    linarith
  -- Combine `hcal`, `hstep3`, `0 ≤ D - h ≤ p log 2`
  rw [hstep3] at hcal
  have h1 := abs_le.mp hcal
  rw [abs_le]
  constructor <;> linarith

end FiniteDualBoxLinearCalibrationPart3

end

end IntegralMTBrauer
