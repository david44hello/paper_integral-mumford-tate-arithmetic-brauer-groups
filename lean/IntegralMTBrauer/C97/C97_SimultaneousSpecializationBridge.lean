-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import IntegralMTBrauer.Defs.CommonFieldAndModel
public import IntegralMTBrauer.Defs.C97Interfaces
public import IntegralMTBrauer.C97.C97_ApplicationWiring
public import IntegralMTBrauer.C97.C97_ArithmeticSteinBaseBridge
public import IntegralMTBrauer.C97.C97_CommonFieldAndModelBridge
public import IntegralMTBrauer.C97.C97_SpecAndBrauerBridge
public import IntegralMTBrauer.C97.C97_TwistedQuotientBrauer
public import IntegralMTBrauer.Proofs.P1_LocalIndexAndAssembly
public import IntegralMTBrauer.Proofs.P2_SemisimpleAndBrauer
public import Mathlib.FieldTheory.Galois.Infinite
public import Mathlib.FieldTheory.KrullTopology
public import Mathlib.GroupTheory.PGroup
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Mathlib.NumberTheory.Padics.RingHoms
public import Mathlib.Topology.Instances.Matrix

import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
import Mathlib.GroupTheory.Sylow
import Mathlib.Tactic

namespace IntegralMTBrauer

@[expose] public section

open scoped Matrix BigOperators

/-! ### Section 7.1 Simultaneous Specialization via `π₁(S)`, Section 2 Pro-`2` Congruence-Mod-`4` Frattini & Section 7.2 Whole-Quotient Maximal-Minor Persistence

Formalizes the Section 7.1 specialization deductions (`v1` lines 2520--2549), the Section 2
conditional pro-`2` congruence-mod-`4` Frattini specialization (`v1` lines 177--196), and the
Section 7.2 invariant-vector maximal-minor persistence step (`v1` lines 2592--2605) cleanly on top
of `Defs.CommonFieldAndModel`, `C97_CommonFieldAndModelBridge`, `C97_SpecAndBrauerBridge`,
`C97_TwistedQuotientBrauer`, and `C97_ApplicationWiring` (cycle-free: zero import of
`Paper.Statements`):

1. **Part 1 — Further Finite Extensions & Degree-by-Degree Persistence (`v1` lines 2521--2528):**
   - `residualMatrixRelations_antitone` & `hasResidualEquationsAt_of_le_sharedModel`: residual
     equations on a larger image hold on every subgroup, and conversely `HasResidualEquationsAt`
     descends upward from any subgroup `H ≤ G ≤ model.M_padic ℓ`.
   - `hasResidualEquationsAt_of_further_ext_pointwise` & `hasResidualEquationsAt_of_degree_dependent_exts_exact_cutoff`:
     pointwise same-prime transfer from any `L ≥ K'` to `K'` at the exact same `(D, ℓ)`, so any
     degree-dependent family `L_D ≥ K'` preserves its exact caller-supplied cutoff `T(D)`.
   - `fixingSubgroup_subgroupOf_index_eq_finrank_extendScalars` & `local_index_persist_under_further_ext`:
     exact Galois degree identity `(L.fixingSubgroup.subgroupOf K'.fixingSubgroup).index =
     Module.finrank K' (IntermediateField.extendScalars hK'L)` via `IntermediateField.finrank_eq_fixingSubgroup_index`
     and `Subgroup.relIndex_mul_index`, giving uniform local index persistence `≤ B * [L : K']` across
     every prime `ℓ` under any further finite extension `L ≥ K'`.
   - `connected_closure_at_two_unchanged_under_further_ext`: exact `↔` preservation of the
     `2`-adic Zariski closure ideal under any further finite extension `L ≥ K'`.
2. **Part 2 — Simultaneous Specialization Across All Primes `ℓ` via `π₁(S)` (`v1` lines 2529--2549):**
   - `SimultaneousSpecializationPi1Input n` and companion lemmas (`genericImage_eq_pi1_range`,
     `specialImageOfExt_le_genericImage_simultaneous`, `specialImageOfExt_eq_conj_raw`,
     `specialImageOfExt_le_restrictedProjImage_of_factorization`,
     `generic_local_index_le_special_local_index`, `generic_residual_equations_of_special`,
     `toFGShared`, `thm_1_1_and_1_2_1_via_pi1_specialization`), now promoted directly onto
     `Theorem11GaloisFieldExtensionInput` in `Defs/CommonFieldAndModel.lean` and
     `C97_CommonFieldAndModelBridge.lean`.
3. **Part 3 — Section 7.2 Invariant-Vector Maximal Minor Persistence (`v1` lines 2592--2605):**
   - `exists_nonzero_maximal_minor_of_injective_rat`, `mod_prime_ker_eq_zero_of_minor_ne_zero`,
     and `invariant_mod_prime_vanishes_of_residual_equations`.
4. **Part 4 — Concrete Nontrivial Specialization & `3 × 2` Minor Witnesses & Counterexample:**
   - `finite_index_alone_creates_extra_residual_eq`, `pi1_simultaneous_specialization_quad_witness`,
     and `invariant_vector_minor_persistence_witness`.
5. **Part 5 — Section 2 Conditional Pro-`2` Congruence-Mod-`4` Frattini Specialization (`v1` lines 177--196):**
   - `finite_two_group_exists_proper_sq_subgroup` & `finite_two_group_frattini_eq_top`: pure Mathlib
     Burnside/Frattini theorem for finite `2`-groups.
   - `dyadicCongruenceSubgroup_mod4_map_isPGroup_two`, `dyadicFrattiniSubgroup_normal_in_C`,
     `sqSubgroup_le_dyadicFrattiniSubgroup`, `mem_dyadicFrattiniSubgroup_of_mem_closure_sq`
     (with pure definitions `dyadicRedPowHom`, `dyadicCongruenceSubgroup`, `sqSubgroup`,
     `dyadicFrattiniSubgroup` in `Defs/CommonFieldAndModel.lean`).
   - `dyadic_mod4_frattini_eq_top`: conditional on closedness and coset coverage over
     `dyadicFrattiniSubgroup C` (no abstract `hFrattini` premise; openness, quotient finiteness,
     and Hilbert point selection remain external), proves full augmented equality `H = C` BEFORE
     Tate projection, plus projected equality & identical `2`-adic Zariski closure.
   - `Theorem11GaloisFieldExtensionInput.special_and_generic_same_dyadic_at_k`: conditional on the
     supplied augmented `2`-adic factorization `ρ_aug_pi1_2`, closedness, and coset coverage at the
     SAME closed point `inp.ι_s` at `k` BEFORE `k'/k`, derives `projOffTate ∘ ρ_aug_pi1_2 = ρ_pi1 2`
     from `hη_gen_surj`, proves exact augmented equality at `k` BEFORE projection, projected equality
     at `k`, and projected `2`-adic Zariski closure equality at `k'` under explicit `[IsGalois inp.k inp.kbar]`,
     `[FiniteDimensional inp.k inp.k']`, containment, generic density in `M`, and Zariski-irreducibility of `M`.
   - `thm_1_1_combined_with_further_ext_and_dyadic_frattini`: outer wrapper preserving the AA
     `Theorem11GaloisFieldExtensionInput` domain while adding Part (1) fixed-extension persistence
     and the conditional §2 dyadic clause on the same `K'` and `inp.ι_s`.
   - `projected_equality_does_not_imply_augmented_equality` (`{1} × {1}` vs `{1} × {±1}` sharpness
     counterexample) and `dyadic_mod4_frattini_sign_group_witness`.
6. **Part 6 — Section 7.2 Whole-Quotient Invariant Vanishing & Unified Theorem 1.2(1)/(2) (`v1` lines 2592--2624):**
   - `exists_rectangular_action_matrix_of_no_M_inv`, `invariant_vec_implies_reduced_matrix_eq_zero`,
     `invariant_mod_prime_vanishes_of_no_M_inv`, `transcendental_quotient_mod_prime_invariants_eq_zero`
     (feeding Kummer-injected torsion vectors directly into the whole-quotient vanishing theorem),
     `finite_galK_invariants_of_large_prime_vanishing`, `thm_1_2_1_via_whole_quotient_minor`,
     `thm_1_2_2_via_whole_quotient_minor`, `quotient_fixed_without_fixed_ambient_lift_witness`,
     and `positiveRankGeometricBrauerWitness`.
7. **Part 7 — Positive-Rank Paired Brauer Witness (`n = 2, transcRank = 1`) & Extra-Coordinate Order-`2` `§2` Test:**
   - `signGroupResShared`, `signGroupFGShared`, `positiveRankGeometricBrauer_paired_witness`,
     `positiveRankGeometricBrauer_fires_thm_1_2_1` (`n = 2, transcRank = 1`, `BrGeom = ZMod 2 × ZMod 3`,
     nonzero `GalK`-invariant `(1, 0)`).
   - `tateSignAugTheorem11Witness_fires_dyadic_frattini` (`n = 0` extra-coordinate order-`2` test
     exercising the conditional §2 augmented clause separately, without constructing the actual
     cyclotomic action or Hilbert point). -/

/-! #### Part 1: Further Finite Extensions & Degree-by-Degree Persistence (`v1` lines 2521--2528) -/

section FurtherFiniteExtPersistencePart1

/-- Passing to a subgroup preserves all residual matrix relations (`v1` lines 2525--2526:
"A residual equation for the original image remains an equation over such a field"). -/
theorem residualMatrixRelations_antitone {n ℓ : ℕ} [Fact ℓ.Prime]
    {H G : Subgroup (Matrix.GeneralLinearGroup (Fin n) ℤ_[ℓ])} (hHG : H ≤ G) (D : ℕ) :
    ResidualMatrixRelations (reducedImage G) D ≤ ResidualMatrixRelations (reducedImage H) D := by
  intro f hf
  refine ⟨hf.1, fun g hg => ?_⟩
  rcases hg with ⟨γ, hγH, rfl⟩
  exact hf.2 _ ⟨γ, hHG hγH, rfl⟩

/-- **Upward Descent of `HasResidualEquationsAt` Along `H ≤ G ≤ model.M_padic ℓ`:**
If `H ≤ G ≤ model.M_padic ℓ` for a `SharedRationalModel n`, then any bounded-degree residual
equation on `G` holds on `H`, hence comes from `IntegralMatrixRelations model.M_complex D`
whenever `HasResidualEquationsAt` holds on `H` (`v1` lines 2525--2526, 2547--2549). -/
theorem hasResidualEquationsAt_of_le_sharedModel {n ℓ : ℕ} [Fact ℓ.Prime]
    (model : SharedRationalModel n)
    {H G : Subgroup (Matrix.GeneralLinearGroup (Fin n) ℤ_[ℓ])}
    (hHG : H ≤ G) (hGM : G ≤ model.M_padic ℓ) (D : ℕ)
    (hResH : HasResidualEquationsAt model.M_complex (reducedImage H) D) :
    HasResidualEquationsAt model.M_complex (reducedImage G) D := by
  intro f
  constructor
  · intro hfG
    have hfH : f ∈ ResidualMatrixRelations (reducedImage H) D :=
      residualMatrixRelations_antitone hHG D hfG
    exact (hResH f).mp hfH
  · rintro ⟨F, hF, rfl⟩
    exact (model.generic_and_special_residual ℓ D hGM (le_trans hHG hGM) F hF).1

/-- **Pointwise Same-Prime Residual-Equation Transfer (`v1` lines 2524--2529):**
At any single degree `D`, any intermediate extension `L ≥ K'` (no finiteness or normality needed),
and any single prime `ℓ`, as long as `restrictedProjImage ρ_aug K' ℓ ≤ model.M_padic ℓ`,
`HasResidualEquationsAt` over `L` at `ℓ` transfers directly to `K'` at that EXACT same prime `ℓ`.
In particular, any degree-dependent family `L_D ≥ K'` preserves its caller-supplied cutoff `T(D)`
verbatim, including at primes below any unspecified eventual threshold. -/
theorem hasResidualEquationsAt_of_further_ext_pointwise
    {K Kbar : Type*} [Field K] [Field Kbar] [Algebra K Kbar]
    {n : ℕ} (model : SharedRationalModel n)
    (ρ_aug : ∀ (ℓ : ℕ) [Fact ℓ.Prime],
      (Kbar ≃ₐ[K] Kbar) →* (Matrix.GeneralLinearGroup (Fin n) ℤ_[ℓ] × ℤ_[ℓ]ˣ))
    (K' L : IntermediateField K Kbar) (hK'L : K' ≤ L)
    (D ℓ : ℕ) [Fact ℓ.Prime]
    (hK'_in_M : restrictedProjImage ρ_aug K' ℓ ≤ model.M_padic ℓ)
    (hRes_at_L : HasResidualEquationsAt model.M_complex
      (reducedImage (restrictedProjImage ρ_aug L ℓ)) D) :
    HasResidualEquationsAt model.M_complex
      (reducedImage (restrictedProjImage ρ_aug K' ℓ)) D := by
  have hle_fix : L.fixingSubgroup ≤ K'.fixingSubgroup :=
    IntermediateField.fixingSubgroup_antitone hK'L
  have hle_img : restrictedProjImage ρ_aug L ℓ ≤ restrictedProjImage ρ_aug K' ℓ := by
    rw [restrictedProjImage_eq_map_comp, restrictedProjImage_eq_map_comp]
    exact Subgroup.map_mono hle_fix
  exact hasResidualEquationsAt_of_le_sharedModel model hle_img hK'_in_M D hRes_at_L

/-- **Degree-by-Degree Varying-Field Persistence Preserving Exact Caller-Supplied Cutoffs
(`v1` lines 2524--2529):**
For any degree-dependent family `L_of_D ≥ K'` and any caller-supplied cutoff function `T : ℕ → ℕ`,
`HasResidualEquationsAt` over `L_of_D D` for all `ℓ ≥ T D` transfers directly to the SINGLE base
field `K'` at the EXACT same cutoff `T D` for every degree `D`. -/
theorem hasResidualEquationsAt_of_degree_dependent_exts_exact_cutoff
    {K Kbar : Type*} [Field K] [Field Kbar] [Algebra K Kbar]
    {n : ℕ} (model : SharedRationalModel n)
    (ρ_aug : ∀ (ℓ : ℕ) [Fact ℓ.Prime],
      (Kbar ≃ₐ[K] Kbar) →* (Matrix.GeneralLinearGroup (Fin n) ℤ_[ℓ] × ℤ_[ℓ]ˣ))
    (K' : IntermediateField K Kbar)
    (hK'_in_M : ∀ (ℓ : ℕ) [Fact ℓ.Prime], restrictedProjImage ρ_aug K' ℓ ≤ model.M_padic ℓ)
    (L_of_D : ℕ → IntermediateField K Kbar)
    (hK'_le_L : ∀ D : ℕ, K' ≤ L_of_D D)
    (T : ℕ → ℕ)
    (hRes_at_L : ∀ D : ℕ, ∀ (ℓ : ℕ) [Fact ℓ.Prime], T D ≤ ℓ →
      HasResidualEquationsAt model.M_complex
        (reducedImage (restrictedProjImage ρ_aug (L_of_D D) ℓ)) D) :
    ∀ D : ℕ, ∀ (ℓ : ℕ) [Fact ℓ.Prime], T D ≤ ℓ →
      HasResidualEquationsAt model.M_complex
        (reducedImage (restrictedProjImage ρ_aug K' ℓ)) D :=
  fun D ℓ _ hℓ =>
    hasResidualEquationsAt_of_further_ext_pointwise model ρ_aug K' (L_of_D D) (hK'_le_L D) D ℓ
      (hK'_in_M ℓ) (hRes_at_L D ℓ hℓ)

/-- **Degree-by-Degree Varying-Field Persistence (`v1` lines 2524--2529):**
Existential-cutoff wrapper over `hasResidualEquationsAt_of_further_ext_pointwise`. -/
theorem hasResidualEquationsAt_of_degree_dependent_exts
    {K Kbar : Type*} [Field K] [Field Kbar] [Algebra K Kbar]
    {n : ℕ} (model : SharedRationalModel n)
    (ρ_aug : ∀ (ℓ : ℕ) [Fact ℓ.Prime],
      (Kbar ≃ₐ[K] Kbar) →* (Matrix.GeneralLinearGroup (Fin n) ℤ_[ℓ] × ℤ_[ℓ]ˣ))
    (K' : IntermediateField K Kbar)
    (hK'_in_M : ∀ (ℓ : ℕ) [Fact ℓ.Prime], restrictedProjImage ρ_aug K' ℓ ≤ model.M_padic ℓ)
    (L_of_D : ℕ → IntermediateField K Kbar)
    (hK'_le_L : ∀ D : ℕ, K' ≤ L_of_D D)
    (hRes_at_L : ∀ D : ℕ, ∃ L_bound : ℕ, ∀ (ℓ : ℕ) [Fact ℓ.Prime], L_bound ≤ ℓ →
      HasResidualEquationsAt model.M_complex
        (reducedImage (restrictedProjImage ρ_aug (L_of_D D) ℓ)) D) :
    ∀ D : ℕ, ∃ L_bound : ℕ, ∀ (ℓ : ℕ) [Fact ℓ.Prime], L_bound ≤ ℓ →
      HasResidualEquationsAt model.M_complex
        (reducedImage (restrictedProjImage ρ_aug K' ℓ)) D := by
  intro D
  obtain ⟨L_bound, hL⟩ := hRes_at_L D
  exact ⟨L_bound, fun ℓ _ hℓ =>
    hasResidualEquationsAt_of_further_ext_pointwise model ρ_aug K' (L_of_D D) (hK'_le_L D) D ℓ
      (hK'_in_M ℓ) (hL ℓ hℓ)⟩

/-- Helper: subgroup index of mapped subgroups is bounded by the source subgroup index. -/
private theorem index_map_subgroupOf_le {G H : Type*} [Group G] [Group H]
    (f : G →* H) {A B : Subgroup G} (_hAB : A ≤ B)
    (hfi : (A.subgroupOf B).FiniteIndex) :
    ((A.map f).subgroupOf (B.map f)).FiniteIndex ∧
    ((A.map f).subgroupOf (B.map f)).index ≤ (A.subgroupOf B).index := by
  let fB : B →* B.map f :=
    { toFun := fun b => ⟨f b.1, ⟨b.1, b.2, rfl⟩⟩
      map_one' := Subtype.ext (map_one f)
      map_mul' := fun x y => Subtype.ext (map_mul f x.1 y.1) }
  have hfB_surj : Function.Surjective fB := by
    rintro ⟨y, x, hxB, rfl⟩
    exact ⟨⟨x, hxB⟩, rfl⟩
  have hle_comap : A.subgroupOf B ≤ ((A.map f).subgroupOf (B.map f)).comap fB := by
    intro b hb
    exact ⟨b.1, hb, rfl⟩
  have hcomap_fi : (((A.map f).subgroupOf (B.map f)).comap fB).FiniteIndex := by
    have h1 : (A.subgroupOf B).index ≠ 0 := hfi.index_ne_zero
    have hdvd : (((A.map f).subgroupOf (B.map f)).comap fB).index ∣ (A.subgroupOf B).index :=
      Subgroup.index_dvd_of_le hle_comap
    exact ⟨fun h0 => h1 (by rw [h0] at hdvd; exact zero_dvd_iff.mp hdvd)⟩
  have hidx_eq : (((A.map f).subgroupOf (B.map f)).comap fB).index =
      ((A.map f).subgroupOf (B.map f)).index :=
    Subgroup.index_comap_of_surjective _ hfB_surj
  have hfi_out : ((A.map f).subgroupOf (B.map f)).FiniteIndex := by
    exact ⟨by rw [← hidx_eq]; exact hcomap_fi.index_ne_zero⟩
  have hle_idx : ((A.map f).subgroupOf (B.map f)).index ≤ (A.subgroupOf B).index := by
    rw [← hidx_eq]
    exact Nat.le_of_dvd (Nat.pos_of_ne_zero hfi.index_ne_zero)
      (Subgroup.index_dvd_of_le hle_comap)
  exact ⟨hfi_out, hle_idx⟩

/-- Helper: multiplicativity of finite subgroup indices along a chain `H ≤ G ≤ M`. -/
private theorem index_subgroupOf_chain_le {Γ : Type*} [Group Γ]
    {H G M : Subgroup Γ} (hHG : H ≤ G) (hGM : G ≤ M)
    (hGM_fi : (G.subgroupOf M).FiniteIndex)
    (hHG_fi : (H.subgroupOf G).FiniteIndex) :
    (H.subgroupOf M).FiniteIndex ∧
    0 < (H.subgroupOf M).index ∧
    (H.subgroupOf M).index = (H.subgroupOf G).index * (G.subgroupOf M).index := by
  have hle_M : H.subgroupOf M ≤ G.subgroupOf M := fun x hx => hHG hx
  have hrel_eq : (H.subgroupOf M).relIndex (G.subgroupOf M) = (H.subgroupOf G).index := by
    let e : ↥(G.subgroupOf M) ≃* G :=
      { toFun := fun x => ⟨x.1.1, x.2⟩
        invFun := fun g => ⟨⟨g.1, hGM g.2⟩, g.2⟩
        left_inv := fun _ => Subtype.ext (Subtype.ext rfl)
        right_inv := fun _ => Subtype.ext rfl
        map_mul' := fun _ _ => Subtype.ext rfl }
    have hcomap : (H.subgroupOf G).comap e.toMonoidHom =
        (H.subgroupOf M).subgroupOf (G.subgroupOf M) := by
      ext x
      rfl
    rw [Subgroup.relIndex, ← hcomap, Subgroup.index_comap_of_surjective _ e.surjective]
  have hmul : (H.subgroupOf M).index = (H.subgroupOf G).index * (G.subgroupOf M).index := by
    rw [← hrel_eq]
    exact (Subgroup.relIndex_mul_index hle_M).symm
  have hpos : 0 < (H.subgroupOf M).index := by
    rw [hmul]
    exact Nat.mul_pos (Nat.pos_of_ne_zero hHG_fi.index_ne_zero)
      (Nat.pos_of_ne_zero hGM_fi.index_ne_zero)
  exact ⟨⟨Nat.ne_of_gt hpos⟩, hpos, hmul⟩

/-- **Exact Relative Galois Degree Identity (`v1` lines 2522--2523):**
For any ambient Galois extension `Kbar / K` (possibly infinite) and any finite intermediate
extension `L / K` containing `K'` via `hK'L : K' ≤ L` (with NO normality assumption on `L / K`
or `L / K'`), the relative fixing-subgroup index `(L.fixingSubgroup.subgroupOf K'.fixingSubgroup).index`
equals the exact field degree `Module.finrank K' (IntermediateField.extendScalars hK'L)` with
respect to the actual inclusion `hK'L`. -/
theorem fixingSubgroup_subgroupOf_index_eq_finrank_extendScalars
    {K Kbar : Type*} [Field K] [Field Kbar] [Algebra K Kbar] [IsGalois K Kbar]
    (K' L : IntermediateField K Kbar) [FiniteDimensional K L] (hK'L : K' ≤ L) :
    (L.fixingSubgroup.subgroupOf K'.fixingSubgroup).index =
      Module.finrank K' (IntermediateField.extendScalars hK'L) := by
  have : FiniteDimensional K K' :=
    FiniteDimensional.of_injective (IntermediateField.inclusion hK'L).toLinearMap
      (IntermediateField.inclusion hK'L).injective
  let eL : (IntermediateField.extendScalars hK'L) ≃ₗ[K] L :=
    { toFun := fun x => ⟨x.1, x.2⟩
      invFun := fun x => ⟨x.1, x.2⟩
      left_inv := fun _ => Subtype.ext rfl
      right_inv := fun _ => Subtype.ext rfl
      map_add' := fun _ _ => Subtype.ext rfl
      map_smul' := fun _ _ => Subtype.ext rfl }
  have : FiniteDimensional K (IntermediateField.extendScalars hK'L) :=
    eL.symm.finiteDimensional
  have : FiniteDimensional K' (IntermediateField.extendScalars hK'L) :=
    FiniteDimensional.right K K' (IntermediateField.extendScalars hK'L)
  have hmul_deg :
      Module.finrank K K' * Module.finrank K' (IntermediateField.extendScalars hK'L) =
        Module.finrank K L := by
    rw [Module.finrank_mul_finrank K K' (IntermediateField.extendScalars hK'L), eL.finrank_eq]
  have hK'_idx : Module.finrank K K' = K'.fixingSubgroup.index :=
    K'.finrank_eq_fixingSubgroup_index
  have hL_idx : Module.finrank K L = L.fixingSubgroup.index :=
    L.finrank_eq_fixingSubgroup_index
  have hrel :
      (L.fixingSubgroup.subgroupOf K'.fixingSubgroup).index * K'.fixingSubgroup.index =
        L.fixingSubgroup.index :=
    Subgroup.relIndex_mul_index (IntermediateField.fixingSubgroup_antitone hK'L)
  have hpos : 0 < Module.finrank K K' := Module.finrank_pos
  apply Nat.eq_of_mul_eq_mul_left hpos
  calc
    Module.finrank K K' * (L.fixingSubgroup.subgroupOf K'.fixingSubgroup).index
        = (L.fixingSubgroup.subgroupOf K'.fixingSubgroup).index * K'.fixingSubgroup.index := by
          rw [hK'_idx, mul_comm]
    _ = L.fixingSubgroup.index := hrel
    _ = Module.finrank K L := hL_idx.symm
    _ = Module.finrank K K' * Module.finrank K' (IntermediateField.extendScalars hK'L) :=
          hmul_deg.symm

/-- **Uniform Local Index Persistence Under Any Further Finite Extension `L ≥ K'` (`v1` lines
2522--2523):**
If `restrictedProjImage ρ_aug K' ℓ ≤ M_padic ℓ` has uniform local index `≤ B` across all primes
`ℓ`, then for ANY further finite extension `L ≥ K'` (`[FiniteDimensional K L]`, `hK'L : K' ≤ L`),
the restricted image over `L` has uniform local index `≤ B * [L : K']` across ALL primes `ℓ`
simultaneously, where `d_ext := Module.finrank K' (IntermediateField.extendScalars hK'L)` equals
`(L.fixingSubgroup.subgroupOf K'.fixingSubgroup).index`! -/
theorem local_index_persist_under_further_ext
    {K Kbar : Type*} [Field K] [Field Kbar] [Algebra K Kbar] [IsGalois K Kbar]
    {n : ℕ}
    (ρ_aug : ∀ (ℓ : ℕ) [Fact ℓ.Prime],
      (Kbar ≃ₐ[K] Kbar) →* (Matrix.GeneralLinearGroup (Fin n) ℤ_[ℓ] × ℤ_[ℓ]ˣ))
    (M_padic : ∀ (ℓ : ℕ) [Fact ℓ.Prime], Subgroup (Matrix.GeneralLinearGroup (Fin n) ℤ_[ℓ]))
    (K' L : IntermediateField K Kbar) [FiniteDimensional K L] (hK'L : K' ≤ L)
    (B : ℕ)
    (hK'_bound : ∀ (ℓ : ℕ) [Fact ℓ.Prime],
      restrictedProjImage ρ_aug K' ℓ ≤ M_padic ℓ ∧
      ((restrictedProjImage ρ_aug K' ℓ).subgroupOf (M_padic ℓ)).FiniteIndex ∧
      0 < ((restrictedProjImage ρ_aug K' ℓ).subgroupOf (M_padic ℓ)).index ∧
      ((restrictedProjImage ρ_aug K' ℓ).subgroupOf (M_padic ℓ)).index ≤ B) :
    let d_ext : ℕ := Module.finrank K' (IntermediateField.extendScalars hK'L)
    0 < d_ext ∧
    (L.fixingSubgroup.subgroupOf K'.fixingSubgroup).index = d_ext ∧
    ∀ (ℓ : ℕ) [Fact ℓ.Prime],
      restrictedProjImage ρ_aug L ℓ ≤ M_padic ℓ ∧
      ((restrictedProjImage ρ_aug L ℓ).subgroupOf (M_padic ℓ)).FiniteIndex ∧
      0 < ((restrictedProjImage ρ_aug L ℓ).subgroupOf (M_padic ℓ)).index ∧
      ((restrictedProjImage ρ_aug L ℓ).subgroupOf (M_padic ℓ)).index ≤ B * d_ext := by
  have hle_fix : L.fixingSubgroup ≤ K'.fixingSubgroup :=
    IntermediateField.fixingSubgroup_antitone hK'L
  have hL_fi : L.fixingSubgroup.FiniteIndex :=
    finite_intermediateField_fixingSubgroup_finiteIndex L
  have hsub_fi : (L.fixingSubgroup.subgroupOf K'.fixingSubgroup).FiniteIndex := by
    have hfin_L : Finite ((Kbar ≃ₐ[K] Kbar) ⧸ L.fixingSubgroup) :=
      @Subgroup.finite_quotient_of_finiteIndex _ _ _ hL_fi
    let f : K'.fixingSubgroup ⧸ (L.fixingSubgroup.subgroupOf K'.fixingSubgroup) →
        (Kbar ≃ₐ[K] Kbar) ⧸ L.fixingSubgroup :=
      Quotient.lift (fun g => (g.1 : (Kbar ≃ₐ[K] Kbar) ⧸ L.fixingSubgroup)) (fun a b hab => by
        have hmem : a⁻¹ * b ∈ L.fixingSubgroup.subgroupOf K'.fixingSubgroup :=
          (QuotientGroup.leftRel_apply (s := L.fixingSubgroup.subgroupOf K'.fixingSubgroup)).mp hab
        exact Quotient.sound
          ((QuotientGroup.leftRel_apply (s := L.fixingSubgroup)).mpr hmem))
    have hf_inj : Function.Injective f := fun q1 q2 hq => by
      induction q1 using Quotient.inductionOn with
      | h a =>
        induction q2 using Quotient.inductionOn with
        | h b =>
          have hrel := Quotient.exact hq
          have hmem : a.1⁻¹ * b.1 ∈ L.fixingSubgroup :=
            (QuotientGroup.leftRel_apply (s := L.fixingSubgroup)).mp hrel
          exact Quotient.sound
            ((QuotientGroup.leftRel_apply (s := L.fixingSubgroup.subgroupOf K'.fixingSubgroup)).mpr hmem)
    have : Finite (K'.fixingSubgroup ⧸ (L.fixingSubgroup.subgroupOf K'.fixingSubgroup)) :=
      Finite.of_injective f hf_inj
    exact Subgroup.finiteIndex_of_finite_quotient
  have hdeg_eq : (L.fixingSubgroup.subgroupOf K'.fixingSubgroup).index =
      Module.finrank K' (IntermediateField.extendScalars hK'L) :=
    fixingSubgroup_subgroupOf_index_eq_finrank_extendScalars K' L hK'L
  have hd_pos : 0 < Module.finrank K' (IntermediateField.extendScalars hK'L) := by
    rw [← hdeg_eq]
    exact Nat.pos_of_ne_zero hsub_fi.index_ne_zero
  refine ⟨hd_pos, hdeg_eq, fun ℓ _ => ?_⟩
  have hK'ℓ := hK'_bound ℓ
  let f : (Kbar ≃ₐ[K] Kbar) →* Matrix.GeneralLinearGroup (Fin n) ℤ_[ℓ] :=
    (projOffTate ℤ_[ℓ]).comp (ρ_aug ℓ)
  have hmap := index_map_subgroupOf_le f hle_fix hsub_fi
  have hle_img : restrictedProjImage ρ_aug L ℓ ≤ restrictedProjImage ρ_aug K' ℓ := by
    rw [restrictedProjImage_eq_map_comp, restrictedProjImage_eq_map_comp]
    exact Subgroup.map_mono hle_fix
  have hfi_img : ((restrictedProjImage ρ_aug L ℓ).subgroupOf
      (restrictedProjImage ρ_aug K' ℓ)).FiniteIndex := by
    rw [restrictedProjImage_eq_map_comp, restrictedProjImage_eq_map_comp]
    exact hmap.1
  have hidx_img_le : ((restrictedProjImage ρ_aug L ℓ).subgroupOf
      (restrictedProjImage ρ_aug K' ℓ)).index ≤
      Module.finrank K' (IntermediateField.extendScalars hK'L) := by
    rw [← hdeg_eq, restrictedProjImage_eq_map_comp, restrictedProjImage_eq_map_comp]
    exact hmap.2
  have hchain := index_subgroupOf_chain_le hle_img hK'ℓ.1 hK'ℓ.2.1 hfi_img
  refine ⟨le_trans hle_img hK'ℓ.1, hchain.1, hchain.2.1, ?_⟩
  rw [hchain.2.2, mul_comm]
  exact Nat.mul_le_mul hK'ℓ.2.2.2 hidx_img_le

/-- **Connected Rational Closure at `2` Unchanged Under Any Further Finite Extension (`v1` lines
2527--2528):**
If `restrictedProjImage ρ_aug K' 2` is Zariski-dense in an irreducible subgroup `M ≤ GL_n(ℤ_[2])`,
then for ANY further finite extension `L ≥ K'` (`[FiniteDimensional K L]`), the vanishing ideal
of `restrictedProjImage ρ_aug L 2` in `MvPolynomial (MatInvVar n) ℤ_[2]` coincides identically
with that of `M` (and of `restrictedProjImage ρ_aug K' 2`). -/
theorem connected_closure_at_two_unchanged_under_further_ext
    {K Kbar : Type*} [Field K] [Field Kbar] [Algebra K Kbar] [IsGalois K Kbar]
    {n : ℕ}
    (ρ_aug : ∀ (ℓ : ℕ) [Fact ℓ.Prime],
      (Kbar ≃ₐ[K] Kbar) →* (Matrix.GeneralLinearGroup (Fin n) ℤ_[ℓ] × ℤ_[ℓ]ˣ))
    (K' L : IntermediateField K Kbar) [FiniteDimensional K L] (hK'L : K' ≤ L)
    (M : Subgroup (Matrix.GeneralLinearGroup (Fin n) ℤ_[2]))
    (hK'M : restrictedProjImage ρ_aug K' 2 ≤ M)
    (hDense : ∀ F : MvPolynomial (MatInvVar n) ℤ_[2],
      (∀ γ ∈ restrictedProjImage ρ_aug K' 2, evalGL F γ = 0) → ∀ m ∈ M, evalGL F m = 0)
    (hIrred : ∀ F₁ F₂ : MvPolynomial (MatInvVar n) ℤ_[2],
      (∀ m ∈ M, evalGL (F₁ * F₂) m = 0) →
      (∀ m ∈ M, evalGL F₁ m = 0) ∨ (∀ m ∈ M, evalGL F₂ m = 0)) :
    ∀ F : MvPolynomial (MatInvVar n) ℤ_[2],
      (∀ γ ∈ restrictedProjImage ρ_aug L 2, evalGL F γ = 0) ↔
      (∀ m ∈ M, evalGL F m = 0) := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have hle_img : restrictedProjImage ρ_aug L 2 ≤ restrictedProjImage ρ_aug K' 2 := by
    rw [restrictedProjImage_eq_map_comp, restrictedProjImage_eq_map_comp]
    exact Subgroup.map_mono (IntermediateField.fixingSubgroup_antitone hK'L)
  intro F
  constructor
  · exact further_finite_ext_preserves_zariski_dense ρ_aug K' L hK'L 2 M hK'M hDense hIrred F
  · intro hM γ hγL
    exact hM γ (hK'M (hle_img hγL))

end FurtherFiniteExtPersistencePart1

/-! #### Part 2: Simultaneous Specialization via Arithmetic Fundamental Group `π₁(S)` (`v1` lines 2529--2549) -/

section SimultaneousSpecializationPi1Part2

/-- **Single-Model Arithmetic Fundamental-Group Specialization Input (`v1` lines 2529--2549):**
Replaces the hand-supplied per-prime containment `hSpecial_le_Generic` across all primes `ℓ` with:
1. Base function field `K ⊆ Kbar` (`[IsGalois K Kbar]`) and ONE continuous finite component
   quotient `compQuot : Gal(Kbar/K) →* CompQ` producing `K' := commonExtField compQuot hcont`;
2. ONE arithmetic fundamental group `Pi1` of the smooth geometrically connected normal model `S`;
3. The normal-model surjection `η_gen : K'.fixingSubgroup →* Pi1` (`Function.Surjective η_gen`,
   `v1` lines 2532--2533);
4. ONE closed point with residue field `k ⊆ kbar` (`[IsGalois k kbar]`) and ONE specialization
   homomorphism `s_pt : (kbar ≃ₐ[k] kbar) →* Pi1` chosen ONCE for all primes `ℓ`;
5. `π₁(S)`-representations `ρ_pi1 ℓ : Pi1 →* GL_n(ℤ_[ℓ])` landing in ONE `SharedRationalModel n`,
   together with étale path conjugation `pathConj ℓ` transporting the raw closed-point lattice into
   the generic integral Betti/étale lattice (`v1` lines 2535--2541).

Lean derives `genericImage ℓ = (ρ_pi1 ℓ).range`, `specialImageOfExt k' ℓ ≤ genericImage ℓ`
simultaneously across ALL primes `ℓ` and ALL intermediate fields `k'/k`, index transfer, and
residual-equation descent! -/
structure SimultaneousSpecializationPi1Input (n : ℕ) where
  K : Type
  instFieldK : Field K
  Kbar : Type
  instFieldKbar : Field Kbar
  instAlgebraKKbar : Algebra K Kbar
  instIsGaloisKKbar : IsGalois K Kbar
  CompQ : Type
  instGroupCompQ : Group CompQ
  instFiniteCompQ : Finite CompQ
  instTopCompQ : TopologicalSpace CompQ
  instDiscreteCompQ : DiscreteTopology CompQ
  compQuot :
    letI := instFieldK
    letI := instFieldKbar
    letI := instAlgebraKKbar
    (Kbar ≃ₐ[K] Kbar) →* CompQ
  hcompQuot_cont :
    letI := instFieldK
    letI := instFieldKbar
    letI := instAlgebraKKbar
    letI := instTopCompQ
    Continuous compQuot
  Pi1 : Type
  instGroupPi1 : Group Pi1
  η_gen :
    letI := instFieldK
    letI := instFieldKbar
    letI := instAlgebraKKbar
    letI := instGroupCompQ
    letI := instTopCompQ
    letI := instDiscreteCompQ
    letI := instGroupPi1
    (commonExtField compQuot hcompQuot_cont).fixingSubgroup →* Pi1
  hη_gen_surj :
    letI := instFieldK
    letI := instFieldKbar
    letI := instAlgebraKKbar
    letI := instGroupCompQ
    letI := instTopCompQ
    letI := instDiscreteCompQ
    letI := instGroupPi1
    Function.Surjective η_gen
  k : Type
  instFieldk : Field k
  kbar : Type
  instFieldkbar : Field kbar
  instAlgebrakkbar : Algebra k kbar
  instIsGaloiskkbar : IsGalois k kbar
  s_pt :
    letI := instFieldk
    letI := instFieldkbar
    letI := instAlgebrakkbar
    letI := instGroupPi1
    (kbar ≃ₐ[k] kbar) →* Pi1
  model : SharedRationalModel n
  ρ_pi1 :
    letI := instGroupPi1
    ∀ (ℓ : ℕ) [Fact ℓ.Prime], Pi1 →* Matrix.GeneralLinearGroup (Fin n) ℤ_[ℓ]
  hρ_pi1_le_M :
    letI := instGroupPi1
    ∀ (ℓ : ℕ) [Fact ℓ.Prime], (ρ_pi1 ℓ).range ≤ model.M_padic ℓ
  pathConj :
    ∀ (ℓ : ℕ) [Fact ℓ.Prime], Matrix.GeneralLinearGroup (Fin n) ℤ_[ℓ]
  ρ_special_raw :
    letI := instFieldk
    letI := instFieldkbar
    letI := instAlgebrakkbar
    ∀ (ℓ : ℕ) [Fact ℓ.Prime], (kbar ≃ₐ[k] kbar) →* Matrix.GeneralLinearGroup (Fin n) ℤ_[ℓ]
  hpath_transport :
    letI := instFieldk
    letI := instFieldkbar
    letI := instAlgebrakkbar
    letI := instGroupPi1
    ∀ (ℓ : ℕ) [Fact ℓ.Prime] (τ : kbar ≃ₐ[k] kbar),
      pathConj ℓ * ρ_special_raw ℓ τ * (pathConj ℓ)⁻¹ = ρ_pi1 ℓ (s_pt τ)

/-- The generic `ℓ`-adic Galois image over `K' = commonExtField compQuot hcompQuot_cont` factored
through `η_gen : K'.fixingSubgroup ↠ Pi1`. -/
noncomputable def SimultaneousSpecializationPi1Input.genericImage {n : ℕ}
    (inp : SimultaneousSpecializationPi1Input n) (ℓ : ℕ) [Fact ℓ.Prime] :
    Subgroup (Matrix.GeneralLinearGroup (Fin n) ℤ_[ℓ]) :=
  letI := inp.instFieldK
  letI := inp.instFieldKbar
  letI := inp.instAlgebraKKbar
  letI := inp.instGroupCompQ
  letI := inp.instTopCompQ
  letI := inp.instDiscreteCompQ
  letI := inp.instGroupPi1
  ((inp.ρ_pi1 ℓ).comp inp.η_gen).range

/-- The transported closed-point `ℓ`-adic Galois image over ANY intermediate field `k' / k`
(taking `k' = ⊥` recovers `Gal(kbar/k)` itself; taking finite `k'/k` handles further finite
extensions of the residue field, `v1` lines 2542--2543). -/
noncomputable def SimultaneousSpecializationPi1Input.specialImageOfExt {n : ℕ}
    (inp : SimultaneousSpecializationPi1Input n)
    (k' :
      letI := inp.instFieldk
      letI := inp.instFieldkbar
      letI := inp.instAlgebrakkbar
      IntermediateField inp.k inp.kbar)
    (ℓ : ℕ) [Fact ℓ.Prime] :
    Subgroup (Matrix.GeneralLinearGroup (Fin n) ℤ_[ℓ]) :=
  letI := inp.instFieldk
  letI := inp.instFieldkbar
  letI := inp.instAlgebrakkbar
  letI := inp.instGroupPi1
  k'.fixingSubgroup.map ((inp.ρ_pi1 ℓ).comp inp.s_pt)

/-- **Normality of the Model `S` (`v1` lines 2532--2533):**
Because `η_gen : K'.fixingSubgroup ↠ Pi1` is surjective, `genericImage ℓ = (ρ_pi1 ℓ).range`
simultaneously for EVERY prime `ℓ`. -/
theorem SimultaneousSpecializationPi1Input.genericImage_eq_pi1_range {n : ℕ}
    (inp : SimultaneousSpecializationPi1Input n) (ℓ : ℕ) [Fact ℓ.Prime] :
    letI := inp.instGroupPi1
    inp.genericImage ℓ = (inp.ρ_pi1 ℓ).range := by
  let _ := inp.instFieldK
  let _ := inp.instFieldKbar
  let _ := inp.instAlgebraKKbar
  let _ := inp.instGroupCompQ
  let _ := inp.instTopCompQ
  let _ := inp.instDiscreteCompQ
  let _ := inp.instGroupPi1
  ext g
  constructor
  · rintro ⟨σ, rfl⟩
    exact ⟨inp.η_gen σ, rfl⟩
  · rintro ⟨γ, rfl⟩
    obtain ⟨σ, rfl⟩ := inp.hη_gen_surj γ
    exact ⟨σ, rfl⟩

/-- **Simultaneous Specialization Containment Across ALL Primes `ℓ` & ALL Extensions `k'/k`
(`v1` lines 2538--2543):**
Derives `specialImageOfExt k' ℓ ≤ genericImage ℓ` simultaneously for EVERY prime `ℓ` and EVERY
intermediate field `k' : IntermediateField k kbar` from `Function.Surjective η_gen` + factoring
through the single arithmetic fundamental group `Pi1`! -/
theorem SimultaneousSpecializationPi1Input.specialImageOfExt_le_genericImage_simultaneous {n : ℕ}
    (inp : SimultaneousSpecializationPi1Input n)
    (k' :
      letI := inp.instFieldk
      letI := inp.instFieldkbar
      letI := inp.instAlgebrakkbar
      IntermediateField inp.k inp.kbar)
    (ℓ : ℕ) [Fact ℓ.Prime] :
    inp.specialImageOfExt k' ℓ ≤ inp.genericImage ℓ := by
  let _ := inp.instFieldK
  let _ := inp.instFieldKbar
  let _ := inp.instAlgebraKKbar
  let _ := inp.instGroupCompQ
  let _ := inp.instTopCompQ
  let _ := inp.instDiscreteCompQ
  let _ := inp.instFieldk
  let _ := inp.instFieldkbar
  let _ := inp.instAlgebrakkbar
  let _ := inp.instGroupPi1
  rw [inp.genericImage_eq_pi1_range ℓ]
  rintro g ⟨τ, _, rfl⟩
  exact ⟨inp.s_pt τ, rfl⟩

/-- Both `genericImage ℓ` and `specialImageOfExt k' ℓ` automatically land inside
`inp.model.M_padic ℓ` for every prime `ℓ` and every `k'/k`. -/
theorem SimultaneousSpecializationPi1Input.images_le_M_padic {n : ℕ}
    (inp : SimultaneousSpecializationPi1Input n)
    (k' :
      letI := inp.instFieldk
      letI := inp.instFieldkbar
      letI := inp.instAlgebrakkbar
      IntermediateField inp.k inp.kbar)
    (ℓ : ℕ) [Fact ℓ.Prime] :
    inp.genericImage ℓ ≤ inp.model.M_padic ℓ ∧
    inp.specialImageOfExt k' ℓ ≤ inp.model.M_padic ℓ := by
  let _ := inp.instGroupPi1
  have hgen : inp.genericImage ℓ ≤ inp.model.M_padic ℓ := by
    rw [inp.genericImage_eq_pi1_range ℓ]
    exact inp.hρ_pi1_le_M ℓ
  exact ⟨hgen, le_trans (inp.specialImageOfExt_le_genericImage_simultaneous k' ℓ) hgen⟩

/-- **Companion Étale Path Transport Identification (`v1` lines 2535--2541):**
Conjugating the raw closed-point image over `k'` by `pathConj ℓ` equals `specialImageOfExt k' ℓ`
simultaneously across all primes `ℓ` (separate companion identity; `toFGShared` works directly on
the factored images). -/
theorem SimultaneousSpecializationPi1Input.specialImageOfExt_eq_conj_raw {n : ℕ}
    (inp : SimultaneousSpecializationPi1Input n)
    (k' :
      letI := inp.instFieldk
      letI := inp.instFieldkbar
      letI := inp.instAlgebrakkbar
      IntermediateField inp.k inp.kbar)
    (ℓ : ℕ) [Fact ℓ.Prime] :
    letI := inp.instFieldk
    letI := inp.instFieldkbar
    letI := inp.instAlgebrakkbar
    (inp.specialImageOfExt k' ℓ : Set (Matrix.GeneralLinearGroup (Fin n) ℤ_[ℓ])) =
      (fun g => inp.pathConj ℓ * g * (inp.pathConj ℓ)⁻¹) ''
        (k'.fixingSubgroup.map (inp.ρ_special_raw ℓ) :
          Set (Matrix.GeneralLinearGroup (Fin n) ℤ_[ℓ])) := by
  let _ := inp.instFieldk
  let _ := inp.instFieldkbar
  let _ := inp.instAlgebrakkbar
  let _ := inp.instGroupPi1
  ext g
  constructor
  · rintro ⟨τ, hτ, rfl⟩
    refine ⟨inp.ρ_special_raw ℓ τ, ⟨τ, hτ, rfl⟩, inp.hpath_transport ℓ τ⟩
  · rintro ⟨_, ⟨τ, hτ, rfl⟩, rfl⟩
    exact ⟨τ, hτ, (inp.hpath_transport ℓ τ).symm⟩

/-- **Link to `restrictedProjImage` (`hSpecial_le_restricted`):**
Whenever an augmented representation `ρ_aug` over `K` agrees after restricting to
`commonExtField compQuot hcompQuot_cont` and projecting off the Tate line with `ρ_pi1 ∘ η_gen`,
`restrictedProjImage ρ_aug K' ℓ = inp.genericImage ℓ` and `inp.specialImageOfExt k' ℓ ≤
restrictedProjImage ρ_aug K' ℓ` hold simultaneously for every prime `ℓ` and every `k'/k`. -/
theorem SimultaneousSpecializationPi1Input.specialImageOfExt_le_restrictedProjImage_of_factorization
    {n : ℕ} (inp : SimultaneousSpecializationPi1Input n)
    (ρ_aug :
      letI := inp.instFieldK
      letI := inp.instFieldKbar
      letI := inp.instAlgebraKKbar
      ∀ (ℓ : ℕ) [Fact ℓ.Prime],
        (inp.Kbar ≃ₐ[inp.K] inp.Kbar) →* (Matrix.GeneralLinearGroup (Fin n) ℤ_[ℓ] × ℤ_[ℓ]ˣ))
    (hfactor :
      letI := inp.instFieldK
      letI := inp.instFieldKbar
      letI := inp.instAlgebraKKbar
      letI := inp.instGroupCompQ
      letI := inp.instTopCompQ
      letI := inp.instDiscreteCompQ
      letI := inp.instGroupPi1
      ∀ (ℓ : ℕ) [Fact ℓ.Prime]
        (σ : (commonExtField inp.compQuot inp.hcompQuot_cont).fixingSubgroup),
        projOffTate ℤ_[ℓ] (ρ_aug ℓ σ.1) = inp.ρ_pi1 ℓ (inp.η_gen σ))
    (k' :
      letI := inp.instFieldk
      letI := inp.instFieldkbar
      letI := inp.instAlgebrakkbar
      IntermediateField inp.k inp.kbar)
    (ℓ : ℕ) [Fact ℓ.Prime] :
    letI := inp.instFieldK
    letI := inp.instFieldKbar
    letI := inp.instAlgebraKKbar
    letI := inp.instGroupCompQ
    letI := inp.instTopCompQ
    letI := inp.instDiscreteCompQ
    restrictedProjImage ρ_aug (commonExtField inp.compQuot inp.hcompQuot_cont) ℓ =
      inp.genericImage ℓ ∧
    inp.specialImageOfExt k' ℓ ≤
      restrictedProjImage ρ_aug (commonExtField inp.compQuot inp.hcompQuot_cont) ℓ := by
  let _ := inp.instFieldK
  let _ := inp.instFieldKbar
  let _ := inp.instAlgebraKKbar
  let _ := inp.instGroupCompQ
  let _ := inp.instTopCompQ
  let _ := inp.instDiscreteCompQ
  let _ := inp.instGroupPi1
  have heq : restrictedProjImage ρ_aug (commonExtField inp.compQuot inp.hcompQuot_cont) ℓ =
      inp.genericImage ℓ := by
    rw [restrictedProjImage_eq_map_comp]
    ext g
    constructor
    · rintro ⟨σ, hσ, rfl⟩
      exact ⟨⟨σ, hσ⟩, (hfactor ℓ ⟨σ, hσ⟩).symm⟩
    · rintro ⟨σ, rfl⟩
      exact ⟨σ.1, σ.2, hfactor ℓ σ⟩
  exact ⟨heq, heq ▸ inp.specialImageOfExt_le_genericImage_simultaneous k' ℓ⟩

/-- **Local Index Transfer from Closed Point to Generic Fiber (`v1` lines 2545--2546):**
"Thus its local index bounds bound the generic indices": for every prime `ℓ`, the generic local
index divides and is bounded by the closed-point local index! -/
theorem SimultaneousSpecializationPi1Input.generic_local_index_le_special_local_index {n : ℕ}
    (inp : SimultaneousSpecializationPi1Input n)
    (k' :
      letI := inp.instFieldk
      letI := inp.instFieldkbar
      letI := inp.instAlgebrakkbar
      IntermediateField inp.k inp.kbar)
    (ℓ : ℕ) [Fact ℓ.Prime] (B : ℕ)
    (hSpec_fi : ((inp.specialImageOfExt k' ℓ).subgroupOf (inp.model.M_padic ℓ)).FiniteIndex)
    (hSpec_le : ((inp.specialImageOfExt k' ℓ).subgroupOf (inp.model.M_padic ℓ)).index ≤ B) :
    ((inp.genericImage ℓ).subgroupOf (inp.model.M_padic ℓ)).FiniteIndex ∧
    0 < ((inp.genericImage ℓ).subgroupOf (inp.model.M_padic ℓ)).index ∧
    ((inp.genericImage ℓ).subgroupOf (inp.model.M_padic ℓ)).index ∣
      ((inp.specialImageOfExt k' ℓ).subgroupOf (inp.model.M_padic ℓ)).index ∧
    ((inp.genericImage ℓ).subgroupOf (inp.model.M_padic ℓ)).index ≤ B := by
  have hle_sg := inp.specialImageOfExt_le_genericImage_simultaneous k' ℓ
  have hle_sub : (inp.specialImageOfExt k' ℓ).subgroupOf (inp.model.M_padic ℓ) ≤
      (inp.genericImage ℓ).subgroupOf (inp.model.M_padic ℓ) :=
    fun m hm => hle_sg hm
  have hdvd : ((inp.genericImage ℓ).subgroupOf (inp.model.M_padic ℓ)).index ∣
      ((inp.specialImageOfExt k' ℓ).subgroupOf (inp.model.M_padic ℓ)).index :=
    Subgroup.index_dvd_of_le hle_sub
  have hpos_s : 0 < ((inp.specialImageOfExt k' ℓ).subgroupOf (inp.model.M_padic ℓ)).index :=
    Nat.pos_of_ne_zero hSpec_fi.index_ne_zero
  have hne_g : ((inp.genericImage ℓ).subgroupOf (inp.model.M_padic ℓ)).index ≠ 0 := by
    intro h0
    rw [h0] at hdvd
    exact Nat.ne_of_gt hpos_s (zero_dvd_iff.mp hdvd)
  have hpos_g : 0 < ((inp.genericImage ℓ).subgroupOf (inp.model.M_padic ℓ)).index :=
    Nat.pos_of_ne_zero hne_g
  exact ⟨⟨hne_g⟩, hpos_g, hdvd, le_trans (Nat.le_of_dvd hpos_s hdvd) hSpec_le⟩

/-- **Residual Equation Transfer from Closed Point to Generic Fiber (`v1` lines 2547--2549):**
"Any bounded-degree residual equation on the generic image holds on this smaller image and
therefore comes from the group, as desired." -/
theorem SimultaneousSpecializationPi1Input.generic_residual_equations_of_special {n : ℕ}
    (inp : SimultaneousSpecializationPi1Input n)
    (k' :
      letI := inp.instFieldk
      letI := inp.instFieldkbar
      letI := inp.instAlgebrakkbar
      IntermediateField inp.k inp.kbar)
    (ℓ : ℕ) [Fact ℓ.Prime] (D : ℕ)
    (hRes_spec : HasResidualEquationsAt inp.model.M_complex
      (reducedImage (inp.specialImageOfExt k' ℓ)) D) :
    HasResidualEquationsAt inp.model.M_complex (reducedImage (inp.genericImage ℓ)) D :=
  hasResidualEquationsAt_of_le_sharedModel inp.model
    (inp.specialImageOfExt_le_genericImage_simultaneous k' ℓ)
    (inp.images_le_M_padic k' ℓ).1 D hRes_spec

/-- **Bridge into `FinitelyGeneratedSpecializationInputFromSharedModel n`:**
Given a `SimultaneousSpecializationPi1Input n` and closed-point residual data matching
`specialImageOfExt k'`, derives `FinitelyGeneratedSpecializationInputFromSharedModel n` (with
`hSpecial_le_Generic` and `hGeneric_le_M` proved simultaneously across all primes `ℓ`!). -/
noncomputable def SimultaneousSpecializationPi1Input.toFGShared {n : ℕ}
    (inp : SimultaneousSpecializationPi1Input n)
    (k' :
      letI := inp.instFieldk
      letI := inp.instFieldkbar
      letI := inp.instAlgebrakkbar
      IntermediateField inp.k inp.kbar)
    (specialRes : ResidualEquationsInputFromSharedModel n)
    (hmodel_eq : specialRes.model = inp.model)
    (hGamma_eq : ∀ (ℓ : ℕ) [Fact ℓ.Prime], specialRes.Gamma ℓ = inp.specialImageOfExt k' ℓ) :
    FinitelyGeneratedSpecializationInputFromSharedModel n where
  specialRes := specialRes
  GammaGeneric := inp.genericImage
  hSpecial_le_Generic := fun ℓ _ => by
    rw [hGamma_eq ℓ]
    exact inp.specialImageOfExt_le_genericImage_simultaneous k' ℓ
  hGeneric_le_M := fun ℓ _ => by
    rw [hmodel_eq]
    exact (inp.images_le_M_padic k' ℓ).1

/-- **End-to-End Firing of Theorem 1.1(1)–(3) & Theorem 1.2(1) Directly from `π₁(S)`
Simultaneous Specialization (`v1` lines 2529--2549):**
Chains `SimultaneousSpecializationPi1Input.toFGShared` directly into `thm_1_1_1_c97`,
`thm_1_1_2_c97`, `thm_1_1_3_c97`, and `thm_1_2_1_c97` without any hand-supplied per-prime
`hSpecial_le_Generic`! -/
theorem thm_1_1_and_1_2_1_via_pi1_specialization {n : ℕ}
    (inp : SimultaneousSpecializationPi1Input n)
    (k' :
      letI := inp.instFieldk
      letI := inp.instFieldkbar
      letI := inp.instAlgebrakkbar
      IntermediateField inp.k inp.kbar)
    (specialRes : ResidualEquationsInputFromSharedModel n)
    (hmodel_eq : specialRes.model = inp.model)
    (hGamma_eq : ∀ (ℓ : ℕ) [Fact ℓ.Prime], specialRes.Gamma ℓ = inp.specialImageOfExt k' ℓ)
    (tor : TorusQuotientInputC97 n specialRes.model.M_padic specialRes.Gamma)
    (ss : SemisimpleReductionInputFromTangentAndBezout n specialRes.model.M_complex
      specialRes.model.M_padic tor.S_padic specialRes.Gamma)
    (alg : SemisimpleAlgebraInputFromSmithProj n specialRes.model.M_complex inp.genericImage)
    (br : GeometricBrauerInputC97 n specialRes.model.M_complex inp.genericImage) :
    (letI := inp.instFieldK
     letI := inp.instFieldKbar
     letI := inp.instAlgebraKKbar
     letI := inp.instGroupCompQ
     letI := inp.instTopCompQ
     letI := inp.instDiscreteCompQ
     FiniteDimensional inp.K (commonExtField inp.compQuot inp.hcompQuot_cont) ∧
     IsGalois inp.K (commonExtField inp.compQuot inp.hcompQuot_cont)) ∧
    (∃ B : ℕ, ∀ (ℓ : ℕ) [Fact ℓ.Prime],
      inp.genericImage ℓ ≤ specialRes.model.M_padic ℓ ∧
      ((inp.genericImage ℓ).subgroupOf (specialRes.model.M_padic ℓ)).FiniteIndex ∧
      0 < ((inp.genericImage ℓ).subgroupOf (specialRes.model.M_padic ℓ)).index ∧
      ((inp.genericImage ℓ).subgroupOf (specialRes.model.M_padic ℓ)).index ≤ B) ∧
    (∀ D : ℕ, ∃ L_D : ℕ, ∀ (ℓ : ℕ) [Fact ℓ.Prime], L_D ≤ ℓ →
      HasResidualEquationsAt specialRes.model.M_complex (reducedImage (inp.genericImage ℓ)) D) ∧
    (∃ L_ss : ℕ, ∀ (ℓ : ℕ) [Fact ℓ.Prime], L_ss ≤ ℓ →
      IsSemisimpleRing (matrixSpanSubalgebra (reducedImage (inp.genericImage ℓ))) ∧
      IsSemisimpleModule (matrixSpanSubalgebra (reducedImage (inp.genericImage ℓ)))
        (Fin n → ZMod ℓ)) ∧
    (letI := br.instAddCommGroup
     letI := br.instGroupGalK
     letI := br.instDistribMulActionK
     Finite { b : br.BrGeom // ∀ g : br.GalK, g • b = b }) := by
  let _ := inp.instFieldK
  let _ := inp.instFieldKbar
  let _ := inp.instAlgebraKKbar
  let _ := inp.instIsGaloisKKbar
  let _ := inp.instGroupCompQ
  let _ := inp.instFiniteCompQ
  let _ := inp.instTopCompQ
  let _ := inp.instDiscreteCompQ
  let fg := inp.toFGShared k' specialRes hmodel_eq hGamma_eq
  exact ⟨commonExtField_finite_and_isGalois inp.compQuot inp.hcompQuot_cont,
    thm_1_1_1_c97 fg.toC97 tor ss,
    fun D => thm_1_1_2_c97 fg.toC97 D,
    thm_1_1_3_c97 fg.toC97 alg,
    thm_1_2_1_c97 fg.toC97 br⟩

end SimultaneousSpecializationPi1Part2

/-! #### Part 3: Section 7.2 Invariant-Vector Maximal Minor Persistence (`v1` lines 2592--2605) -/

section InvariantVectorMaximalMinorPart3

/-- **Existence of a Nonzero Maximal Minor from Rational Injectivity (`v1` lines 2596--2603):**
If an integral matrix `M : Matrix (Fin m) (Fin d) ℤ` defines an injective linear map
`M_ℚ : (Fin d → ℚ) → (Fin m → ℚ)` (representing `W ↪ ⊕ Fun_≤D(M)` when `W^M = 0`), then there
exists a row selection `σ : Fin d → Fin m` whose `d × d` integral minor
`Δ := (M.submatrix σ id).det : ℤ` is NONZERO (`Δ ≠ 0`). -/
theorem exists_nonzero_maximal_minor_of_injective_rat {m d : ℕ}
    (M : Matrix (Fin m) (Fin d) ℤ)
    (hinj : Function.Injective (M.map (Int.castRingHom ℚ)).mulVec) :
    ∃ σ : Fin d → Fin m, (M.submatrix σ id).det ≠ 0 := by
  let MQ : Matrix (Fin m) (Fin d) ℚ := M.map (Int.castRingHom ℚ)
  -- The rows of MQ span Fin d → ℚ
  have hspan : Submodule.span ℚ (Set.range fun i : Fin m => MQ i) = ⊤ := by
    by_contra hne
    have hlt : Submodule.span ℚ (Set.range fun i : Fin m => MQ i) < ⊤ := lt_top_iff_ne_top.mpr hne
    obtain ⟨φ, hφ_ne, hφ_le⟩ := Submodule.exists_le_ker_of_lt_top _ hlt
    let v : Fin d → ℚ := fun j => φ (Pi.single j 1)
    have hv_ne : v ≠ 0 := by
      intro hv0
      apply hφ_ne
      refine LinearMap.ext fun x => ?_
      have hx : x = ∑ j : Fin d, x j • Pi.single j (1 : ℚ) := by
        ext k
        simp [Finset.sum_apply, Pi.single_apply]
      rw [hx, map_sum]
      refine Finset.sum_eq_zero fun j _ => ?_
      rw [map_smul, show φ (Pi.single j 1) = 0 from congrFun hv0 j, smul_zero]
    have hMQv : MQ *ᵥ v = 0 := by
      ext i
      have hrow_in : MQ i ∈ LinearMap.ker φ :=
        hφ_le (Submodule.subset_span ⟨i, rfl⟩)
      have hrow_eq : MQ i = ∑ j : Fin d, MQ i j • Pi.single j (1 : ℚ) := by
        ext k
        simp [Finset.sum_apply, Pi.single_apply]
      have h0 : φ (MQ i) = 0 := hrow_in
      rw [hrow_eq, map_sum] at h0
      simp only [map_smul, smul_eq_mul] at h0
      exact h0
    exact hv_ne (hinj (hMQv.trans (Matrix.mulVec_zero MQ).symm))
  -- Extract a basis of Fin d → ℚ from the finite spanning family of rows
  obtain ⟨I, hI_sub, hI_span, hI_li⟩ :=
    exists_linearIndependent ℚ (Set.range fun i : Fin m => MQ i)
  have hI_top : Submodule.span ℚ I = ⊤ := hI_span.trans hspan
  let b : Module.Basis I ℚ (Fin d → ℚ) := Module.Basis.mk hI_li (by rw [Subtype.range_coe, hI_top])
  have hI_fin : Finite I := Module.Finite.finite_basis b
  let _ : Fintype I := Fintype.ofFinite I
  have hcard : Fintype.card I = d := by
    have h1 := Module.finrank_eq_card_basis b
    rw [Module.finrank_pi, Fintype.card_fin] at h1
    exact h1.symm
  let e : Fin d ≃ I := (Fintype.equivFinOfCardEq hcard).symm
  have hrow_ex : ∀ j : Fin d, ∃ i : Fin m, MQ i = (e j).1 := fun j => hI_sub (e j).2
  choose σ hσ using hrow_ex
  have hli_σ : LinearIndependent ℚ (MQ.submatrix σ id) := by
    have heq : (MQ.submatrix σ id : Fin d → (Fin d → ℚ)) = (fun j : Fin d => (e j).1) := by
      funext j
      exact hσ j
    rw [heq]
    exact hI_li.comp e e.injective
  have hunit_Q : IsUnit (MQ.submatrix σ id) :=
    (Matrix.linearIndependent_row_iff_isUnit (A := MQ.submatrix σ id)).mp hli_σ
  have hdetQ_ne : (MQ.submatrix σ id).det ≠ 0 :=
    (Matrix.isUnit_iff_isUnit_det _).mp hunit_Q |>.ne_zero
  refine ⟨σ, fun hdetZ0 => hdetQ_ne ?_⟩
  change ((Int.castRingHom ℚ).mapMatrix (M.submatrix σ id)).det = 0
  rw [← RingHom.map_det, hdetZ0, map_zero]

/-- **Maximal Minor Persistence Mod `ℓ` (`v1` lines 2602--2603):**
For any integral matrix `M : Matrix (Fin m) (Fin d) ℤ` with a nonzero `d × d` minor
`Δ := (M.submatrix σ id).det ≠ 0`, for EVERY prime `ℓ` with `ℓ > Δ.natAbs` (more generally
`¬ ((ℓ : ℤ) ∣ Δ)`), the reduced matrix `M mod ℓ : Matrix (Fin m) (Fin d) (ZMod ℓ)` has trivial
kernel (`∀ v, M_ℓ *ᵥ v = 0 → v = 0`). -/
theorem mod_prime_ker_eq_zero_of_minor_ne_zero {m d : ℕ}
    (M : Matrix (Fin m) (Fin d) ℤ) (σ : Fin d → Fin m)
    (hΔ_ne : (M.submatrix σ id).det ≠ 0)
    (ℓ : ℕ) [Fact ℓ.Prime] (hℓ : (M.submatrix σ id).det.natAbs < ℓ) :
    ∀ v : Fin d → ZMod ℓ, (M.map (Int.castRingHom (ZMod ℓ))) *ᵥ v = 0 → v = 0 := by
  intro v hv
  let Mℓ : Matrix (Fin m) (Fin d) (ZMod ℓ) := M.map (Int.castRingHom (ZMod ℓ))
  have hndvd : ¬ ((ℓ : ℤ) ∣ (M.submatrix σ id).det) := by
    intro hdvd
    have hnat : ℓ ∣ (M.submatrix σ id).det.natAbs := Int.natCast_dvd.mp hdvd
    have hpos : 0 < (M.submatrix σ id).det.natAbs := Int.natAbs_pos.mpr hΔ_ne
    have hle : ℓ ≤ (M.submatrix σ id).det.natAbs := Nat.le_of_dvd hpos hnat
    omega
  have hdet_mod_ne : (Mℓ.submatrix σ id).det ≠ 0 := by
    change ((Int.castRingHom (ZMod ℓ)).mapMatrix (M.submatrix σ id)).det ≠ 0
    rw [← RingHom.map_det]
    intro h0
    exact hndvd ((ZMod.intCast_zmod_eq_zero_iff_dvd _ ℓ).mp h0)
  have hunit : IsUnit (Mℓ.submatrix σ id) :=
    (Matrix.isUnit_iff_isUnit_det _).mpr (isUnit_iff_ne_zero.mpr hdet_mod_ne)
  have hsubv : (Mℓ.submatrix σ id) *ᵥ v = 0 := by
    ext i
    exact congrFun hv (σ i)
  exact Matrix.mulVec_injective_of_isUnit hunit (hsubv.trans (Matrix.mulVec_zero _).symm)

/-- **Vanishing of `invPred ℓ` from Rational Injectivity + Supplied Invariant-to-Matrix Implication
(`v1` lines 2592--2605):**
Given an integral matrix `M : Matrix (Fin m) (Fin d) ℤ` injective over `ℚ` and the supplied
implication `hinv_implies_mat` converting `invPred ℓ v` (using `HasResidualEquationsAt`) into
`(M mod ℓ) *ᵥ v = 0`, produces an explicit threshold `L_bound = max L_D (Δ.natAbs + 1)` above
which every `v` satisfying `invPred ℓ v` is zero. -/
theorem invariant_mod_prime_vanishes_of_residual_equations
    {n m d D : ℕ}
    (M_complex : Set (Matrix.GeneralLinearGroup (Fin n) ℂ))
    (Gamma : ∀ (ℓ : ℕ) [Fact ℓ.Prime], Subgroup (Matrix.GeneralLinearGroup (Fin n) ℤ_[ℓ]))
    (M : Matrix (Fin m) (Fin d) ℤ)
    (hinj : Function.Injective (M.map (Int.castRingHom ℚ)).mulVec)
    (L_D : ℕ)
    (hRes : ∀ (ℓ : ℕ) [Fact ℓ.Prime], L_D ≤ ℓ →
      HasResidualEquationsAt M_complex (reducedImage (Gamma ℓ)) D)
    (invPred : ∀ (ℓ : ℕ) [Fact ℓ.Prime], (Fin d → ZMod ℓ) → Prop)
    (hinv_implies_mat : ∀ (ℓ : ℕ) [Fact ℓ.Prime], L_D ≤ ℓ →
      HasResidualEquationsAt M_complex (reducedImage (Gamma ℓ)) D →
      ∀ v : Fin d → ZMod ℓ, invPred ℓ v → (M.map (Int.castRingHom (ZMod ℓ))) *ᵥ v = 0) :
    ∃ L_bound : ℕ, ∀ (ℓ : ℕ) [Fact ℓ.Prime], L_bound ≤ ℓ →
      ∀ v : Fin d → ZMod ℓ, invPred ℓ v → v = 0 := by
  obtain ⟨σ, hΔ_ne⟩ := exists_nonzero_maximal_minor_of_injective_rat M hinj
  refine ⟨max L_D ((M.submatrix σ id).det.natAbs + 1), fun ℓ _ hℓ v hv => ?_⟩
  have hℓ1 : L_D ≤ ℓ := le_trans (le_max_left _ _) hℓ
  have hℓ2 : (M.submatrix σ id).det.natAbs < ℓ :=
    Nat.lt_of_succ_le (le_trans (le_max_right _ _) hℓ)
  exact mod_prime_ker_eq_zero_of_minor_ne_zero M σ hΔ_ne ℓ hℓ2 v
    (hinv_implies_mat ℓ hℓ1 (hRes ℓ hℓ1) v hv)

end InvariantVectorMaximalMinorPart3

/-! #### Part 4: Concrete Nontrivial End-to-End Witnesses -/

section ConcreteSpecializationAndMinorWitnessesPart4

/-- Helper: `X^2 - 2` is irreducible over `ℚ`. -/
private theorem poly_X_sq_sub_two_irred_spec :
    Irreducible (Polynomial.X ^ 2 - Polynomial.C (2 : ℚ)) := by
  have hno_root : ∀ q : ℚ, q ^ 2 ≠ 2 := by
    intro q hroot
    have hnum : (q.num : ℤ) ^ 2 = 2 * (q.den : ℤ) ^ 2 := by
      have hq_eq : (q : ℚ) = (q.num : ℚ) / (q.den : ℚ) := (Rat.num_div_den q).symm
      have hden_ne : (q.den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr q.den_nz
      rw [hq_eq, div_pow, div_eq_iff (pow_ne_zero 2 hden_ne)] at hroot
      exact_mod_cast hroot
    have h2dvd_num : (2 : ℤ) ∣ q.num := by
      have h2 : (2 : ℤ) ∣ q.num * q.num := ⟨(q.den : ℤ) ^ 2, by nlinarith⟩
      exact Int.prime_two.dvd_or_dvd h2 |>.elim id id
    obtain ⟨k, hk⟩ := h2dvd_num
    have h2dvd_den : (2 : ℤ) ∣ (q.den : ℤ) := by
      have h2 : (2 : ℤ) ∣ (q.den : ℤ) * (q.den : ℤ) := ⟨k ^ 2, by rw [hk] at hnum; nlinarith⟩
      exact Int.prime_two.dvd_or_dvd h2 |>.elim id id
    have h2dvd_num_nat : 2 ∣ q.num.natAbs := ⟨k.natAbs, by omega⟩
    have h2dvd_den_nat : 2 ∣ q.den := Int.natCast_dvd_natCast.mp h2dvd_den
    have hcop : Nat.Coprime q.num.natAbs q.den := q.reduced
    have h2dvd1 : 2 ∣ 1 := hcop ▸ Nat.dvd_gcd h2dvd_num_nat h2dvd_den_nat
    omega
  set p : Polynomial ℚ := Polynomial.X ^ 2 - Polynomial.C (2 : ℚ)
  have hp_deg : p.natDegree = 2 := by
    change (Polynomial.X ^ 2 - Polynomial.C (2 : ℚ)).natDegree = 2
    compute_degree!
  have hp_ne : p ≠ 0 := fun h0 => by rw [h0] at hp_deg; norm_num at hp_deg
  rw [irreducible_iff]
  refine ⟨fun hu => by have := Polynomial.natDegree_eq_zero_of_isUnit hu; omega, ?_⟩
  intro a b hab
  have ha_ne : a ≠ 0 := fun h0 => hp_ne (by rw [hab, h0, zero_mul])
  have hb_ne : b ≠ 0 := fun h0 => hp_ne (by rw [hab, h0, mul_zero])
  have hdeg_sum : a.natDegree + b.natDegree = 2 := by
    rw [← Polynomial.natDegree_mul ha_ne hb_ne, ← hab, hp_deg]
  by_cases ha0 : a.natDegree = 0
  · left
    rw [Polynomial.isUnit_iff_degree_eq_zero, Polynomial.degree_eq_natDegree ha_ne, ha0]
    rfl
  · by_cases hb0 : b.natDegree = 0
    · right
      rw [Polynomial.isUnit_iff_degree_eq_zero, Polynomial.degree_eq_natDegree hb_ne, hb0]
      rfl
    · exfalso
      have ha1 : a.natDegree = 1 := by omega
      have hlc_ne : a.leadingCoeff ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr ha_ne
      let r0 : ℚ := -a.coeff 0 / a.leadingCoeff
      have har0 : a.eval r0 = 0 := by
        have ha_deg_le : a.degree ≤ 1 := by
          rw [Polynomial.degree_eq_natDegree ha_ne, ha1]; exact le_rfl
        have ha_eq : a = Polynomial.C a.leadingCoeff * Polynomial.X + Polynomial.C (a.coeff 0) := by
          have h1 := Polynomial.eq_X_add_C_of_degree_le_one ha_deg_le
          have hlc : a.coeff 1 = a.leadingCoeff := by rw [Polynomial.leadingCoeff, ha1]
          rwa [hlc] at h1
        rw [ha_eq]
        simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C,
          Polynomial.eval_X, r0]
        field_simp [hlc_ne]
        ring
      have hpr0 : p.eval r0 = 0 := by rw [hab, Polynomial.eval_mul, har0, zero_mul]
      have hr0_sq : r0 ^ 2 = 2 := by
        have hpr0' : (Polynomial.X ^ 2 - Polynomial.C (2 : ℚ)).eval r0 = 0 := hpr0
        simp only [Polynomial.eval_sub, Polynomial.eval_pow, Polynomial.eval_X,
          Polynomial.eval_C, sub_eq_zero] at hpr0'
        exact hpr0'
      exact hno_root r0 hr0_sq

/-- Diagonal sign embedding `Rˣ →* GL_2(R)` (`u ↦ diag(u, 1)`). -/
def specDiagSignGL {R : Type*} [CommRing R] (u : Rˣ) :
    Matrix.GeneralLinearGroup (Fin 2) R where
  val := Matrix.diagonal ![u.val, 1]
  inv := Matrix.diagonal ![u.inv, 1]
  val_inv := by rw [Matrix.diagonal_mul_diagonal]; ext i j; fin_cases i <;> fin_cases j <;> simp
  inv_val := by rw [Matrix.diagonal_mul_diagonal]; ext i j; fin_cases i <;> fin_cases j <;> simp

/-- Diagonal sign group homomorphism `Rˣ →* GL_2(R)`. -/
def specDiagSignHom (R : Type*) [CommRing R] :
    Rˣ →* Matrix.GeneralLinearGroup (Fin 2) R where
  toFun := specDiagSignGL
  map_one' := by apply Units.ext; ext i j; fin_cases i <;> fin_cases j <;> simp [specDiagSignGL]
  map_mul' u v := by
    apply Units.ext; ext i j
    fin_cases i <;> fin_cases j <;> simp [specDiagSignGL, Matrix.mul_apply]

/-- Defining equations for the 2-element diagonal sign group `{diag(±1, 1)} ≤ GL_2`. -/
noncomputable def signGroupDefEqs : Set (MvPolynomial (MatInvVar 2) ℚ) :=
  { MvPolynomial.X (Sum.inl (0, 0)) ^ 2 - 1,
    MvPolynomial.X (Sum.inl (0, 1)),
    MvPolynomial.X (Sum.inl (1, 0)),
    MvPolynomial.X (Sum.inl (1, 1)) - 1 }

/-- Concrete `SharedRationalModel 2` for the 2-element diagonal sign group `{diag(±1, 1)}`. -/
noncomputable def signGroupSharedModel : SharedRationalModel 2 where
  defEqs := signGroupDefEqs
  M_complex := { g | g = 1 ∨ g = specDiagSignGL (-1 : ℂˣ) }
  M_padic := fun ℓ _ => ((specDiagSignHom ℤ_[ℓ]).comp (Units.map (Int.castRingHom ℤ_[ℓ]).toMonoidHom)).range
  hM_complex_iff_defEqs := by
    intro g
    constructor
    · rintro (rfl | rfl) P hP
      · rcases hP with rfl | rfl | rfl | rfl <;>
          simp [evalGL, evalMatInv]
      · rcases hP with rfl | rfl | rfl | rfl
        · simp [evalGL, evalMatInv, specDiagSignGL]
        · unfold evalGL evalMatInv specDiagSignGL
          rw [MvPolynomial.map_X, MvPolynomial.eval_X]
          exact Matrix.diagonal_apply_ne (![(-1 : ℂ), 1]) (by decide)
        · unfold evalGL evalMatInv specDiagSignGL
          rw [MvPolynomial.map_X, MvPolynomial.eval_X]
          exact Matrix.diagonal_apply_ne (![(-1 : ℂ), 1]) (by decide)
        · simp [evalGL, evalMatInv, specDiagSignGL]
    · intro hg
      have h00 : g.val 0 0 ^ 2 = 1 := by
        have h := hg (MvPolynomial.X (Sum.inl (0, 0)) ^ 2 - 1) (by simp [signGroupDefEqs])
        simpa [evalGL, evalMatInv, sub_eq_zero] using h
      have h01 : g.val 0 1 = 0 := by
        have h := hg (MvPolynomial.X (Sum.inl (0, 1))) (by simp [signGroupDefEqs])
        simpa [evalGL, evalMatInv] using h
      have h10 : g.val 1 0 = 0 := by
        have h := hg (MvPolynomial.X (Sum.inl (1, 0))) (by simp [signGroupDefEqs])
        simpa [evalGL, evalMatInv] using h
      have h11 : g.val 1 1 = 1 := by
        have h := hg (MvPolynomial.X (Sum.inl (1, 1)) - 1) (by simp [signGroupDefEqs])
        simpa [evalGL, evalMatInv, sub_eq_zero] using h
      rcases sq_eq_one_iff.mp h00 with h1 | hm1
      · left; apply Units.ext; ext i j
        fin_cases i <;> fin_cases j <;> simp [h1, h01, h10, h11]
      · right; apply Units.ext; ext i j
        fin_cases i <;> fin_cases j
        · change g.val 0 0 = -1; exact hm1
        · change g.val 0 1 = 0; exact h01
        · change g.val 1 0 = 0; exact h10
        · change g.val 1 1 = 1; exact h11
  hM_padic_iff_defEqs := by
    intro ℓ _ g
    constructor
    · rintro ⟨u, rfl⟩ P hP
      have hu : u = 1 ∨ u = -1 := Int.units_eq_one_or u
      rcases hu with rfl | rfl
      · rcases hP with rfl | rfl | rfl | rfl
        · simp [evalGL, evalMatInv, padicGLToQℓ, specDiagSignHom, specDiagSignGL]
        · unfold evalGL evalMatInv padicGLToQℓ specDiagSignHom specDiagSignGL
          rw [MvPolynomial.map_X, MvPolynomial.eval_X]
          change ((Matrix.diagonal ![(1 : ℤ_[ℓ]), 1] (0 : Fin 2) (1 : Fin 2) : ℤ_[ℓ]) : ℚ_[ℓ]) = 0
          rw [Matrix.diagonal_apply_ne (![(1 : ℤ_[ℓ]), 1]) (by decide)]
          exact PadicInt.coe_zero
        · unfold evalGL evalMatInv padicGLToQℓ specDiagSignHom specDiagSignGL
          rw [MvPolynomial.map_X, MvPolynomial.eval_X]
          change ((Matrix.diagonal ![(1 : ℤ_[ℓ]), 1] (1 : Fin 2) (0 : Fin 2) : ℤ_[ℓ]) : ℚ_[ℓ]) = 0
          rw [Matrix.diagonal_apply_ne (![(1 : ℤ_[ℓ]), 1]) (by decide)]
          exact PadicInt.coe_zero
        · simp [evalGL, evalMatInv, padicGLToQℓ, specDiagSignHom, specDiagSignGL]
      · have hneg1_u : Units.map (Int.castRingHom ℤ_[ℓ]).toMonoidHom (-1) = (-1 : ℤ_[ℓ]ˣ) := by
          apply Units.ext; simp
        have hmat_eq : ((specDiagSignHom ℤ_[ℓ]).comp
            (Units.map (Int.castRingHom ℤ_[ℓ]).toMonoidHom)) (-1) =
            specDiagSignGL (-1 : ℤ_[ℓ]ˣ) := by
          change specDiagSignGL (Units.map (Int.castRingHom ℤ_[ℓ]).toMonoidHom (-1)) = _
          rw [hneg1_u]
        rw [hmat_eq]
        rcases hP with rfl | rfl | rfl | rfl
        · simp only [map_sub, map_pow, MvPolynomial.map_X, map_one, evalGL, evalMatInv,
            padicGLToQℓ, MvPolynomial.eval_X, specDiagSignGL, Units.val_neg, Units.val_one]
          change ((-1 : ℤ_[ℓ]) : ℚ_[ℓ]) ^ 2 - 1 = 0
          rw [PadicInt.coe_neg, PadicInt.coe_one]
          norm_num
        · unfold evalGL evalMatInv padicGLToQℓ specDiagSignGL
          rw [MvPolynomial.map_X, MvPolynomial.eval_X]
          change ((Matrix.diagonal ![(-1 : ℤ_[ℓ]), 1] (0 : Fin 2) (1 : Fin 2) : ℤ_[ℓ]) : ℚ_[ℓ]) = 0
          rw [Matrix.diagonal_apply_ne (![(-1 : ℤ_[ℓ]), 1]) (by decide)]
          exact PadicInt.coe_zero
        · unfold evalGL evalMatInv padicGLToQℓ specDiagSignGL
          rw [MvPolynomial.map_X, MvPolynomial.eval_X]
          change ((Matrix.diagonal ![(-1 : ℤ_[ℓ]), 1] (1 : Fin 2) (0 : Fin 2) : ℤ_[ℓ]) : ℚ_[ℓ]) = 0
          rw [Matrix.diagonal_apply_ne (![(-1 : ℤ_[ℓ]), 1]) (by decide)]
          exact PadicInt.coe_zero
        · simp [evalGL, evalMatInv, padicGLToQℓ, specDiagSignGL]
    · intro hg
      have h00Q : ((g.val 0 0 : ℤ_[ℓ]) : ℚ_[ℓ]) ^ 2 = 1 := by
        have h := hg (MvPolynomial.X (Sum.inl (0, 0)) ^ 2 - 1) (by simp [signGroupDefEqs])
        simp only [map_sub, map_pow, MvPolynomial.map_X, map_one, evalGL, evalMatInv,
          padicGLToQℓ, MvPolynomial.eval_X, sub_eq_zero] at h
        exact h
      have h01 : g.val 0 1 = 0 := by
        have h := hg (MvPolynomial.X (Sum.inl (0, 1))) (by simp [signGroupDefEqs])
        have hQ : ((g.val 0 1 : ℤ_[ℓ]) : ℚ_[ℓ]) = 0 := by
          unfold evalGL evalMatInv padicGLToQℓ at h
          rw [MvPolynomial.map_X, MvPolynomial.eval_X] at h
          exact h
        exact PadicInt.coe_inj.mp (hQ.trans PadicInt.coe_zero.symm)
      have h10 : g.val 1 0 = 0 := by
        have h := hg (MvPolynomial.X (Sum.inl (1, 0))) (by simp [signGroupDefEqs])
        have hQ : ((g.val 1 0 : ℤ_[ℓ]) : ℚ_[ℓ]) = 0 := by
          unfold evalGL evalMatInv padicGLToQℓ at h
          rw [MvPolynomial.map_X, MvPolynomial.eval_X] at h
          exact h
        exact PadicInt.coe_inj.mp (hQ.trans PadicInt.coe_zero.symm)
      have h11 : g.val 1 1 = 1 := by
        have h := hg (MvPolynomial.X (Sum.inl (1, 1)) - 1) (by simp [signGroupDefEqs])
        have hQ : ((g.val 1 1 : ℤ_[ℓ]) : ℚ_[ℓ]) = 1 := by
          simp only [map_sub, MvPolynomial.map_X, map_one, evalGL, evalMatInv,
            padicGLToQℓ, MvPolynomial.eval_X, sub_eq_zero] at h
          exact h
        exact PadicInt.coe_inj.mp (hQ.trans PadicInt.coe_one.symm)
      rcases sq_eq_one_iff.mp h00Q with h1Q | hm1Q
      · have h1 : g.val 0 0 = 1 := PadicInt.coe_inj.mp (h1Q.trans PadicInt.coe_one.symm)
        refine ⟨1, ?_⟩
        apply Units.ext; ext i j
        fin_cases i <;> fin_cases j <;> simp [specDiagSignHom, specDiagSignGL, h1, h01, h10, h11]
      · have hm1 : g.val 0 0 = -1 := PadicInt.coe_inj.mp (hm1Q.trans (by simp))
        have hneg1_u : Units.map (Int.castRingHom ℤ_[ℓ]).toMonoidHom (-1) = (-1 : ℤ_[ℓ]ˣ) := by
          apply Units.ext; simp
        refine ⟨-1, ?_⟩
        change specDiagSignGL (Units.map (Int.castRingHom ℤ_[ℓ]).toMonoidHom (-1)) = g
        rw [hneg1_u]
        apply Units.ext
        apply Matrix.ext
        intro i j
        fin_cases i <;> fin_cases j
        · change (-1 : ℤ_[ℓ]) = g.val 0 0; exact hm1.symm
        · change (0 : ℤ_[ℓ]) = g.val 0 1; exact h01.symm
        · change (0 : ℤ_[ℓ]) = g.val 1 0; exact h10.symm
        · change (1 : ℤ_[ℓ]) = g.val 1 1; exact h11.symm

/-- **Sharp Counterexample: Finite Index Alone Does NOT Preserve Equality of Residual Relation
Spaces (`v1` lines 2524--2529):**
Passing from `G = {diag(±1, 1)}` to its index-2 subgroup `H = {1}` creates the extra degree-1
residual equation `X_{0,0} - 1` at EVERY odd prime `ℓ` (`∈ ResidualMatrixRelations (reducedImage H) 1`,
`∉ ResidualMatrixRelations (reducedImage G) 1`). Thus downward inclusion carries original equations
down (`residualMatrixRelations_antitone`), while equality requires the number-field residual
equation assertion on the smaller image (`hasResidualEquationsAt_of_le_sharedModel`). -/
theorem finite_index_alone_creates_extra_residual_eq (ℓ : ℕ) [Fact ℓ.Prime] (hℓ2 : ℓ ≠ 2) :
    let G := signGroupSharedModel.M_padic ℓ
    let H : Subgroup (Matrix.GeneralLinearGroup (Fin 2) ℤ_[ℓ]) := ⊥
    let p : MvPolynomial (MatInvVar 2) (ZMod ℓ) := MvPolynomial.X (Sum.inl (0, 0)) - 1
    H ≤ G ∧
    p ∈ ResidualMatrixRelations (reducedImage H) 1 ∧
    p ∉ ResidualMatrixRelations (reducedImage G) 1 := by
  let G := signGroupSharedModel.M_padic ℓ
  let H : Subgroup (Matrix.GeneralLinearGroup (Fin 2) ℤ_[ℓ]) := ⊥
  let p : MvPolynomial (MatInvVar 2) (ZMod ℓ) := MvPolynomial.X (Sum.inl (0, 0)) - 1
  refine ⟨bot_le, ?_, ?_⟩
  · refine ⟨?_, ?_⟩
    · refine le_trans (MvPolynomial.totalDegree_sub _ _) (max_le ?_ ?_)
      · simp [MvPolynomial.totalDegree_X]
      · simp
    · rintro _ ⟨γ, hγ, rfl⟩
      have hγ1 : γ = 1 := hγ
      subst hγ1
      simp [evalGL, evalMatInv]
  · intro hpG
    have hmemG : specDiagSignGL (-1 : ℤ_[ℓ]ˣ) ∈ G := by
      change specDiagSignGL (-1 : ℤ_[ℓ]ˣ) ∈
        ((specDiagSignHom ℤ_[ℓ]).comp (Units.map (Int.castRingHom ℤ_[ℓ]).toMonoidHom)).range
      refine ⟨-1, ?_⟩
      change specDiagSignGL (Units.map (Int.castRingHom ℤ_[ℓ]).toMonoidHom (-1)) =
        specDiagSignGL (-1 : ℤ_[ℓ]ˣ)
      exact congrArg specDiagSignGL (Units.ext (by simp))
    have h0 := hpG.2 _ ⟨specDiagSignGL (-1 : ℤ_[ℓ]ˣ), hmemG, rfl⟩
    have hneg1 : (-1 : ZMod ℓ) - 1 = 0 := by
      simpa [p, evalGL, evalMatInv, padicReductionHom, specDiagSignGL] using h0
    have h2zero : (2 : ZMod ℓ) = 0 := by linear_combination -hneg1
    have hdvd : ℓ ∣ 2 := (ZMod.natCast_eq_zero_iff 2 ℓ).mp h2zero
    have hprime : Nat.Prime ℓ := Fact.out
    have hle : ℓ ≤ 2 := Nat.le_of_dvd (by norm_num) hdvd
    have hge : 2 ≤ ℓ := hprime.two_le
    omega

/-- **Concrete Nontrivial `π₁(S)` Simultaneous Specialization Witness (`ℚ ⊂ ℚ(√2) ⊂ ℚ̄`):**
Inhabits `SimultaneousSpecializationPi1Input 2` with `K = k = ℚ`, `Kbar = kbar = AlgebraicClosure ℚ`,
`Pi1 = Gal(ℚ(√2)/ℚ)` (order `2`), surjective normal-model map `η_gen`, closed-point map `s_pt`,
proper finite extension `k' = ℚ(√2)` (`Module.finrank ℚ k' = 2`), and nontrivial `diag(±1, 1)`
representations `ρ_pi1 ℓ`, exporting across ALL primes `ℓ`:
- `specialImageOfExt ⊥ ℓ = genericImage ℓ`,
- `genericImage ℓ = signGroupSharedModel.M_padic ℓ` (hence index `1 ≤ 2` directly),
- `specialImageOfExt k' ℓ ≤ genericImage ℓ`, and at every odd prime `ℓ`, strict inclusion
  `specialImageOfExt k' ℓ < genericImage ℓ`.
*(Scope note: this witness tests simultaneous `π₁(S)` factoring and strict finite-extension
inclusion; it does not invoke the separate residual-equation or index-transfer theorems.)* -/
theorem pi1_simultaneous_specialization_quad_witness :
    ∃ (inp : SimultaneousSpecializationPi1Input 2),
      inp.K = ℚ ∧ inp.k = ℚ ∧
      ∃ (k' :
          letI := inp.instFieldk
          letI := inp.instFieldkbar
          letI := inp.instAlgebrakkbar
          IntermediateField inp.k inp.kbar),
        (letI := inp.instFieldk
         letI := inp.instFieldkbar
         letI := inp.instAlgebrakkbar
         Module.finrank inp.k k' = 2) ∧
        (∀ (ℓ : ℕ) [Fact ℓ.Prime],
          inp.specialImageOfExt ⊥ ℓ = inp.genericImage ℓ ∧
          inp.specialImageOfExt k' ℓ ≤ inp.genericImage ℓ ∧
          inp.genericImage ℓ = signGroupSharedModel.M_padic ℓ ∧
          ((inp.genericImage ℓ).subgroupOf (inp.model.M_padic ℓ)).index ≤ 2) ∧
        (∀ (ℓ : ℕ) [Fact ℓ.Prime], ℓ ≠ 2 →
          inp.specialImageOfExt k' ℓ < inp.genericImage ℓ) := by
  let f : Polynomial ℚ := Polynomial.X ^ 2 - Polynomial.C 2
  have hf_irred : Irreducible f := poly_X_sq_sub_two_irred_spec
  have hf_monic : f.Monic := by
    change (Polynomial.X ^ 2 - Polynomial.C (2 : ℚ)).Monic
    monicity!
  have hf_deg : f.degree ≠ 0 := by
    have hnd : f.natDegree = 2 := by
      change (Polynomial.X ^ 2 - Polynomial.C (2 : ℚ)).natDegree = 2
      compute_degree!
    rw [Polynomial.degree_eq_natDegree hf_monic.ne_zero, hnd]
    decide
  obtain ⟨r, hr⟩ := IsAlgClosed.exists_root (f.map (algebraMap ℚ (AlgebraicClosure ℚ))) (by
    rwa [Polynomial.degree_map])
  have hr_sq : r ^ 2 = 2 := by
    rw [Polynomial.IsRoot, Polynomial.eval_map] at hr
    simpa [f, sub_eq_zero] using hr
  have hr_minpoly : minpoly ℚ r = f := by
    refine (minpoly.eq_of_irreducible_of_monic hf_irred ?_ hf_monic).symm
    change Polynomial.aeval r (Polynomial.X ^ 2 - Polynomial.C (2 : ℚ)) = 0
    simp [hr_sq]
  let L : IntermediateField ℚ (AlgebraicClosure ℚ) := IntermediateField.adjoin ℚ {r}
  have hr_int : IsIntegral ℚ r := ⟨f, hf_monic, by
    change Polynomial.aeval r (Polynomial.X ^ 2 - Polynomial.C (2 : ℚ)) = 0
    simp [hr_sq]⟩
  have hL_fin : FiniteDimensional ℚ L := IntermediateField.adjoin.finiteDimensional hr_int
  have hL_finrank : Module.finrank ℚ L = 2 := by
    rw [IntermediateField.adjoin.finrank hr_int, hr_minpoly]
    change (Polynomial.X ^ 2 - Polynomial.C (2 : ℚ)).natDegree = 2
    compute_degree!
  have hL_normal : Normal ℚ L := by
    refine normal_iff.mpr fun x => ⟨Algebra.IsIntegral.isIntegral x, ?_⟩
    have hdeg_le : (minpoly ℚ (x : L)).natDegree ≤ 2 := by
      have hxi : IsIntegral ℚ x := Algebra.IsIntegral.isIntegral x
      have h := IntermediateField.adjoin.finrank hxi
      have hle : Module.finrank ℚ (IntermediateField.adjoin ℚ ({x} : Set L)) ≤
          Module.finrank ℚ L :=
        Submodule.finrank_le (IntermediateField.adjoin ℚ ({x} : Set L)).toSubalgebra.toSubmodule
      omega
    have hxi : IsIntegral ℚ x := Algebra.IsIntegral.isIntegral x
    have hne : minpoly ℚ x ≠ 0 := minpoly.ne_zero hxi
    have hrootx : Polynomial.aeval x (minpoly ℚ x) = 0 := minpoly.aeval ℚ x
    have hX_sub_dvd : (Polynomial.X - Polynomial.C x) ∣
        (minpoly ℚ x).map (algebraMap ℚ L) := by
      rw [Polynomial.dvd_iff_isRoot, Polynomial.IsRoot, Polynomial.eval_map]
      exact hrootx
    rcases hX_sub_dvd with ⟨q, hq⟩
    have hq_deg : q.natDegree ≤ 1 := by
      have hmap_ne : (minpoly ℚ x).map (algebraMap ℚ L) ≠ 0 :=
        Polynomial.map_ne_zero hne
      have hq_ne : q ≠ 0 := fun h0 => hmap_ne (by rw [hq, h0, mul_zero])
      have hnd_mul : ((minpoly ℚ x).map (algebraMap ℚ L)).natDegree =
          (Polynomial.X - Polynomial.C x).natDegree + q.natDegree := by
        rw [hq, Polynomial.natDegree_mul (Polynomial.X_sub_C_ne_zero x) hq_ne]
      rw [Polynomial.natDegree_map, Polynomial.natDegree_X_sub_C] at hnd_mul
      omega
    rw [hq]
    exact (Polynomial.Splits.X_sub_C _).mul (Polynomial.Splits.of_natDegree_le_one hq_deg)
  have hL_gal : IsGalois ℚ L := { to_isSeparable := inferInstance, to_normal := hL_normal }
  let restrictL : (AlgebraicClosure ℚ ≃ₐ[ℚ] AlgebraicClosure ℚ) →* (L ≃ₐ[ℚ] L) :=
    AlgEquiv.restrictNormalHom L
  have hrestrictL_surj : Function.Surjective restrictL := AlgEquiv.restrictNormalHom_surjective _
  have hcard_L : Nat.card (L ≃ₐ[ℚ] L) = 2 := by
    rw [IsGalois.card_aut_eq_finrank, hL_finrank]
  have : Finite (L ≃ₐ[ℚ] L) := Nat.finite_of_card_ne_zero (by omega)
  have hex_sgn : ∃ (τ₀ : L ≃ₐ[ℚ] L) (sgn : (L ≃ₐ[ℚ] L) →* ℤˣ),
      τ₀ ≠ 1 ∧ sgn τ₀ = -1 ∧ ∀ τ, sgn τ = 1 ↔ τ = 1 := by
    classical
    let _ : Fintype (L ≃ₐ[ℚ] L) := Fintype.ofFinite _
    have hcardF : Fintype.card (L ≃ₐ[ℚ] L) = 2 := by rwa [← Nat.card_eq_fintype_card]
    have hnt : Nontrivial (L ≃ₐ[ℚ] L) := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
    obtain ⟨τ₀, hτ₀⟩ := exists_ne (1 : L ≃ₐ[ℚ] L)
    have hcases : ∀ τ : L ≃ₐ[ℚ] L, τ = 1 ∨ τ = τ₀ := fun τ => by
      have hsub : ({1, τ₀} : Finset (L ≃ₐ[ℚ] L)) = Finset.univ := by
        apply Finset.eq_of_subset_of_card_le (Finset.subset_univ _)
        rw [Finset.card_pair hτ₀.symm, Finset.card_univ, hcardF]
      have hmem : τ ∈ ({1, τ₀} : Finset (L ≃ₐ[ℚ] L)) := hsub ▸ Finset.mem_univ τ
      simpa using hmem
    have hτ₀_sq : τ₀ * τ₀ = 1 := by
      rcases hcases (τ₀ * τ₀) with h1 | h2
      · exact h1
      · exfalso; exact hτ₀ (mul_left_cancel (h2.trans (mul_one τ₀).symm))
    let sgn : (L ≃ₐ[ℚ] L) →* ℤˣ :=
      { toFun := fun τ => if τ = 1 then 1 else -1
        map_one' := by simp
        map_mul' := fun a b => by
          rcases hcases a with rfl | rfl <;> rcases hcases b with rfl | rfl <;>
            simp [hτ₀, hτ₀_sq] }
    exact ⟨τ₀, sgn, hτ₀, by simp [sgn, hτ₀], fun τ => by
      rcases hcases τ with rfl | rfl <;> simp [sgn, hτ₀]⟩
  obtain ⟨τ₀, sgn, hτ₀, hsgn_τ₀, hsgn_iff⟩ := hex_sgn
  -- Trivial CompQ = PUnit gives commonExtField = ⊥, fixingSubgroup = ⊤
  let compTriv : (AlgebraicClosure ℚ ≃ₐ[ℚ] AlgebraicClosure ℚ) →* PUnit := 1
  have hcont_triv : Continuous compTriv := continuous_const
  let η_gen : (commonExtField compTriv hcont_triv).fixingSubgroup →* (L ≃ₐ[ℚ] L) :=
    restrictL.comp (commonExtField compTriv hcont_triv).fixingSubgroup.subtype
  have hη_surj : Function.Surjective η_gen := by
    intro τ
    obtain ⟨σ, rfl⟩ := hrestrictL_surj τ
    have hmem : σ ∈ (commonExtField compTriv hcont_triv).fixingSubgroup := by
      rw [commonExtField_fixingSubgroup compTriv hcont_triv]
      rfl
    exact ⟨⟨σ, hmem⟩, rfl⟩
  let ρ_pi1 : ∀ (ℓ : ℕ) [Fact ℓ.Prime], (L ≃ₐ[ℚ] L) →* Matrix.GeneralLinearGroup (Fin 2) ℤ_[ℓ] :=
    fun ℓ _ => ((specDiagSignHom ℤ_[ℓ]).comp (Units.map (Int.castRingHom ℤ_[ℓ]).toMonoidHom)).comp sgn
  let inp : SimultaneousSpecializationPi1Input 2 :=
    { K := ℚ
      instFieldK := inferInstance
      Kbar := AlgebraicClosure ℚ
      instFieldKbar := inferInstance
      instAlgebraKKbar := inferInstance
      instIsGaloisKKbar := inferInstance
      CompQ := PUnit
      instGroupCompQ := inferInstance
      instFiniteCompQ := inferInstance
      instTopCompQ := inferInstance
      instDiscreteCompQ := inferInstance
      compQuot := compTriv
      hcompQuot_cont := hcont_triv
      Pi1 := L ≃ₐ[ℚ] L
      instGroupPi1 := inferInstance
      η_gen := η_gen
      hη_gen_surj := hη_surj
      k := ℚ
      instFieldk := inferInstance
      kbar := AlgebraicClosure ℚ
      instFieldkbar := inferInstance
      instAlgebrakkbar := inferInstance
      instIsGaloiskkbar := inferInstance
      s_pt := restrictL
      model := signGroupSharedModel
      ρ_pi1 := ρ_pi1
      hρ_pi1_le_M := fun ℓ _ => by
        rintro _ ⟨τ, rfl⟩
        change ρ_pi1 ℓ τ ∈
          ((specDiagSignHom ℤ_[ℓ]).comp (Units.map (Int.castRingHom ℤ_[ℓ]).toMonoidHom)).range
        exact ⟨sgn τ, rfl⟩
      pathConj := fun _ _ => 1
      ρ_special_raw := fun ℓ _ => (ρ_pi1 ℓ).comp restrictL
      hpath_transport := fun _ _ _ => by simp }
  refine ⟨inp, rfl, rfl, L, hL_finrank, ?_, ?_⟩
  · intro ℓ _
    have hgen_eq : inp.genericImage ℓ = signGroupSharedModel.M_padic ℓ := by
      rw [inp.genericImage_eq_pi1_range ℓ]
      ext g
      constructor
      · rintro ⟨τ, rfl⟩
        change inp.ρ_pi1 ℓ τ ∈
          ((specDiagSignHom ℤ_[ℓ]).comp (Units.map (Int.castRingHom ℤ_[ℓ]).toMonoidHom)).range
        exact ⟨sgn τ, rfl⟩
      · intro hg
        change g ∈ ((specDiagSignHom ℤ_[ℓ]).comp (Units.map (Int.castRingHom ℤ_[ℓ]).toMonoidHom)).range at hg
        rcases hg with ⟨u, rfl⟩
        rcases Int.units_eq_one_or u with rfl | rfl
        · exact ⟨1, by simp [inp, ρ_pi1]⟩
        · exact ⟨τ₀, by simp [inp, ρ_pi1, hsgn_τ₀]⟩
    have hbot_eq : inp.specialImageOfExt ⊥ ℓ = inp.genericImage ℓ := by
      rw [inp.genericImage_eq_pi1_range ℓ]
      ext g
      constructor
      · rintro ⟨σ, _, rfl⟩
        exact ⟨restrictL σ, rfl⟩
      · rintro ⟨τ, rfl⟩
        obtain ⟨σ, rfl⟩ := hrestrictL_surj τ
        exact ⟨σ, by simp, rfl⟩
    refine ⟨hbot_eq, inp.specialImageOfExt_le_genericImage_simultaneous L ℓ, hgen_eq, ?_⟩
    have htop : (inp.genericImage ℓ).subgroupOf (inp.model.M_padic ℓ) = ⊤ := by
      ext x
      simp only [Subgroup.mem_subgroupOf, Subgroup.mem_top, iff_true]
      rw [hgen_eq]
      exact x.2
    rw [htop, Subgroup.index_top]
    omega
  · intro ℓ _ hℓ2
    refine lt_of_le_of_ne (inp.specialImageOfExt_le_genericImage_simultaneous L ℓ) ?_
    intro heq
    have hneg1_in_gen : specDiagSignGL (-1 : ℤ_[ℓ]ˣ) ∈ inp.genericImage ℓ := by
      rw [inp.genericImage_eq_pi1_range ℓ]
      refine ⟨τ₀, ?_⟩
      change specDiagSignGL (Units.map (Int.castRingHom ℤ_[ℓ]).toMonoidHom (sgn τ₀)) =
        specDiagSignGL (-1 : ℤ_[ℓ]ˣ)
      rw [hsgn_τ₀]
      exact congrArg specDiagSignGL (Units.ext (by simp))
    rw [← heq] at hneg1_in_gen
    rcases hneg1_in_gen with ⟨σ, hσL, hmat⟩
    have hrest1 : restrictL σ = 1 := by
      ext x
      change (AlgEquiv.restrictNormalHom L σ x : AlgebraicClosure ℚ) = x.1
      rw [AlgEquiv.restrictNormalHom_apply]
      exact hσL x
    have h1eq : (1 : Matrix.GeneralLinearGroup (Fin 2) ℤ_[ℓ]) = specDiagSignGL (-1 : ℤ_[ℓ]ˣ) := by
      simpa [inp, ρ_pi1, hrest1] using hmat
    have h1val : (1 : Matrix (Fin 2) (Fin 2) ℤ_[ℓ]) = (specDiagSignGL (-1 : ℤ_[ℓ]ˣ)).val :=
      congrArg Units.val h1eq
    have h00 : (1 : ℤ_[ℓ]) = -1 := by
      have := congrFun (congrFun h1val 0) 0
      simpa [specDiagSignGL] using this
    have h2zero : (2 : ℤ_[ℓ]) = 0 := by linear_combination h00
    have h2Q : ((2 : ℤ_[ℓ]) : ℚ_[ℓ]) = 0 := by rw [h2zero]; exact PadicInt.coe_zero
    simp at h2Q

/-- **Concrete Nontrivial Section 7.2 Maximal-Minor Persistence Witness (`d = 2, m = 3`):**
For the `3 × 2` integral matrix `M = [[2, 1], [1, 2], [1, -1]]`:
1. `M` is injective over `ℚ`, with nonzero `2 × 2` minor `Δ = det [[2, 1], [1, 2]] = 3 ≠ 0`,
2. For EVERY prime `ℓ > 3`, `ker(M mod ℓ) = ⊥` (`mod_prime_ker_eq_zero_of_minor_ne_zero`),
3. At `ℓ = 3`, `(1, 1) ∈ ker(M mod 3)` is NONZERO (proving sharpness of the `ℓ > Δ.natAbs` bound). -/
theorem invariant_vector_minor_persistence_witness :
    let M : Matrix (Fin 3) (Fin 2) ℤ := ![![2, 1], ![1, 2], ![1, -1]]
    Function.Injective (M.map (Int.castRingHom ℚ)).mulVec ∧
    (∃ σ : Fin 2 → Fin 3, (M.submatrix σ id).det = 3) ∧
    (∀ (ℓ : ℕ) [Fact ℓ.Prime], 3 < ℓ →
      ∀ v : Fin 2 → ZMod ℓ, (M.map (Int.castRingHom (ZMod ℓ))) *ᵥ v = 0 → v = 0) ∧
    (∃ v : Fin 2 → ZMod 3, v ≠ 0 ∧ (M.map (Int.castRingHom (ZMod 3))) *ᵥ v = 0) := by
  let M : Matrix (Fin 3) (Fin 2) ℤ := ![![2, 1], ![1, 2], ![1, -1]]
  let σ : Fin 2 → Fin 3 := ![0, 1]
  have hdet : (M.submatrix σ id).det = 3 := by
    rw [Matrix.det_fin_two]
    decide
  have hinj : Function.Injective (M.map (Int.castRingHom ℚ)).mulVec := by
    intro u v huv
    have h0 := congrFun huv 0
    have h1 := congrFun huv 1
    simp only [M, Matrix.mulVec, dotProduct, Fin.sum_univ_two] at h0 h1
    change (2 : ℚ) * u 0 + 1 * u 1 = 2 * v 0 + 1 * v 1 at h0
    change (1 : ℚ) * u 0 + 2 * u 1 = 1 * v 0 + 2 * v 1 at h1
    ext i
    fin_cases i
    · change u 0 = v 0; linarith
    · change u 1 = v 1; linarith
  refine ⟨hinj, ⟨σ, hdet⟩, ?_, ?_⟩
  · intro ℓ _ hℓ v hv
    have hΔ_ne : (M.submatrix σ id).det ≠ 0 := by rw [hdet]; decide
    have hℓ' : (M.submatrix σ id).det.natAbs < ℓ := by rw [hdet]; exact hℓ
    exact mod_prime_ker_eq_zero_of_minor_ne_zero M σ hΔ_ne ℓ hℓ' v hv
  · refine ⟨![1, 1], by decide, ?_⟩
    ext i
    fin_cases i <;> decide

end ConcreteSpecializationAndMinorWitnessesPart4

/-! #### Part 5: Section 2 Conditional Pro-`2` Congruence-Mod-`4` Frattini Specialization (`v1` lines 177--196) -/

section DyadicPro2FrattiniPart5

/-- In any finite `2`-group `Q`, every proper subgroup `H < ⊤` is contained in a proper subgroup
`M < ⊤` containing every square `q ^ 2` (`q : Q`). Proved directly by strong induction on
`Nat.card Q` via nontriviality of the center (`IsPGroup.bot_lt_center`) and Cauchy's theorem. -/
theorem finite_two_group_exists_proper_sq_subgroup.{u}
    {Q : Type u} [Group Q] [Finite Q] (hQ : IsPGroup 2 Q)
    (H : Subgroup Q) (hH : H < ⊤) :
    ∃ M : Subgroup Q, H ≤ M ∧ M < ⊤ ∧ ∀ q : Q, q ^ 2 ∈ M := by
  have haux : ∀ (k : ℕ) (G : Type u) [Group G] [Finite G],
      Nat.card G = k → IsPGroup 2 G →
      ∀ (K : Subgroup G), K < ⊤ →
        ∃ M : Subgroup G, K ≤ M ∧ M < ⊤ ∧ ∀ g : G, g ^ 2 ∈ M := by
    intro k
    induction k using Nat.strong_induction_on with
    | h k ih =>
      intro G _ _ hcard hG K hK
      have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
      have hnt : Nontrivial G := by
        rcases IsConcreteLE.exists_of_lt hK with ⟨g, _, hgK⟩
        exact ⟨⟨g, 1, fun h => hgK (h ▸ K.one_mem)⟩⟩
      have hZ_lt : (⊥ : Subgroup G) < Subgroup.center G := hG.bot_lt_center
      have hZ_nt : Nontrivial (Subgroup.center G) := by
        rcases IsConcreteLE.exists_of_lt hZ_lt with ⟨z, hz, hz1⟩
        exact ⟨⟨⟨z, hz⟩, 1, fun h => hz1 (congrArg Subtype.val h)⟩⟩
      have hZ_p : IsPGroup 2 (Subgroup.center G) := hG.to_subgroup (Subgroup.center G)
      have h2_dvd_Z : 2 ∣ Nat.card (Subgroup.center G) := by
        rcases hZ_p.card_eq_or_dvd with h1 | hdvd
        · exfalso
          have hcard_gt : 1 < Nat.card (Subgroup.center G) := Finite.one_lt_card
          omega
        · exact hdvd
      let _ : Fintype (Subgroup.center G) := Fintype.ofFinite _
      have h2_dvd_Z' : 2 ∣ Fintype.card (Subgroup.center G) := by
        rwa [← Nat.card_eq_fintype_card]
      obtain ⟨z, hz_ord⟩ := exists_prime_orderOf_dvd_card 2 h2_dvd_Z'
      let N : Subgroup G := Subgroup.zpowers z.1
      have hz_center : z.1 ∈ Subgroup.center G := z.2
      have hN_normal : N.Normal := by
        constructor
        intro n hn g
        rcases Subgroup.mem_zpowers_iff.mp hn with ⟨m, rfl⟩
        have hcomm : g * z.1 ^ m * g⁻¹ = z.1 ^ m := by
          have hz_comm : Commute g z.1 := Subgroup.mem_center_iff.mp hz_center g
          have hpow : g * z.1 ^ m = z.1 ^ m * g := hz_comm.zpow_right m
          rw [hpow, mul_inv_cancel_right]
        rw [hcomm]
        exact Subgroup.mem_zpowers_iff.mpr ⟨m, rfl⟩
      have hord_val : orderOf z.1 = 2 := by
        rw [Subgroup.orderOf_coe]
        exact hz_ord
      have hN_card : Nat.card N = 2 := by
        rw [Nat.card_zpowers, hord_val]
      by_cases hKN : K ⊔ N < ⊤
      · let Q' := G ⧸ N
        have hQ'_p : IsPGroup 2 Q' := hG.to_quotient N
        have hmul_card : Nat.card Q' * Nat.card N = Nat.card G := by
          have hlag := Subgroup.card_mul_index N
          rw [mul_comm] at hlag
          simpa [Q', Subgroup.index_eq_card] using hlag
        have hQ'_lt : Nat.card Q' < k := by
          rw [hN_card, hcard] at hmul_card
          have hpos : 0 < Nat.card Q' := Nat.card_pos
          omega
        let K' : Subgroup Q' := (K ⊔ N).map (QuotientGroup.mk' N)
        have hK'_lt : K' < ⊤ := by
          rw [lt_top_iff_ne_top]
          intro htop
          apply (lt_top_iff_ne_top.mp hKN)
          rw [eq_top_iff]
          intro g _
          have hmem : QuotientGroup.mk' N g ∈ K' := by rw [htop]; trivial
          rcases hmem with ⟨x, hx, hxq⟩
          have hker : x⁻¹ * g ∈ N := by
            have h1 : QuotientGroup.mk' N (x⁻¹ * g) = 1 := by
              rw [map_mul, map_inv, hxq, inv_mul_cancel]
            exact (QuotientGroup.eq_one_iff _).mp h1
          have hprod : x * (x⁻¹ * g) ∈ K ⊔ N :=
            (K ⊔ N).mul_mem hx (Subgroup.mem_sup_right hker)
          simpa [mul_assoc] using hprod
        obtain ⟨M', hK'M', hM'_lt, hM'_sq⟩ :=
          ih (Nat.card Q') hQ'_lt Q' rfl hQ'_p K' hK'_lt
        let M : Subgroup G := M'.comap (QuotientGroup.mk' N)
        refine ⟨M, ?_, ?_, ?_⟩
        · intro x hx
          exact hK'M' ⟨x, Subgroup.mem_sup_left hx, rfl⟩
        · rw [lt_top_iff_ne_top]
          intro hMtop
          apply (lt_top_iff_ne_top.mp hM'_lt)
          rw [eq_top_iff]
          intro q _
          obtain ⟨g, rfl⟩ := QuotientGroup.mk'_surjective N q
          have hgM : g ∈ M := by rw [hMtop]; trivial
          exact hgM
        · intro g
          change QuotientGroup.mk' N (g ^ 2) ∈ M'
          rw [map_pow]
          exact hM'_sq (QuotientGroup.mk' N g)
      · have hKN_top : K ⊔ N = ⊤ := by
          by_contra hne
          exact hKN (lt_top_iff_ne_top.mpr hne)
        let KNprod : Subgroup G :=
          { carrier := { x | ∃ k ∈ K, ∃ n ∈ N, k * n = x }
            mul_mem' := by
              rintro _ _ ⟨k₁, hk₁, n₁, hn₁, rfl⟩ ⟨k₂, hk₂, n₂, hn₂, rfl⟩
              have hcomm : n₁ * k₂ = k₂ * n₁ := by
                rcases Subgroup.mem_zpowers_iff.mp hn₁ with ⟨m, rfl⟩
                have hc : Commute z.1 k₂ := (Subgroup.mem_center_iff.mp hz_center k₂).symm
                exact hc.zpow_left m
              exact ⟨k₁ * k₂, K.mul_mem hk₁ hk₂, n₁ * n₂, N.mul_mem hn₁ hn₂,
                by calc (k₁ * k₂) * (n₁ * n₂) = k₁ * (k₂ * n₁) * n₂ := by group
                  _ = k₁ * (n₁ * k₂) * n₂ := by rw [← hcomm]
                  _ = (k₁ * n₁) * (k₂ * n₂) := by group⟩
            one_mem' := ⟨1, K.one_mem, 1, N.one_mem, mul_one 1⟩
            inv_mem' := by
              rintro _ ⟨k, hk, n, hn, rfl⟩
              have hcomm : n⁻¹ * k⁻¹ = k⁻¹ * n⁻¹ := by
                rcases Subgroup.mem_zpowers_iff.mp hn with ⟨m, rfl⟩
                have hc : Commute z.1 k⁻¹ := (Subgroup.mem_center_iff.mp hz_center k⁻¹).symm
                exact (hc.zpow_left m).inv_left
              exact ⟨k⁻¹, K.inv_mem hk, n⁻¹, N.inv_mem hn, by rw [mul_inv_rev, hcomm]⟩ }
        have hKN_le_prod : K ⊔ N ≤ KNprod :=
          sup_le (fun a ha => ⟨a, ha, 1, N.one_mem, mul_one a⟩)
            (fun b hb => ⟨1, K.one_mem, b, hb, one_mul b⟩)
        refine ⟨K, le_rfl, hK, fun g => ?_⟩
        have hg_mem : g ∈ KNprod := hKN_le_prod (by rw [hKN_top]; trivial)
        rcases hg_mem with ⟨k, hk, n, hn, rfl⟩
        have hn_comm : n * k = k * n := by
          rcases Subgroup.mem_zpowers_iff.mp hn with ⟨m, rfl⟩
          have hc : Commute z.1 k := (Subgroup.mem_center_iff.mp hz_center k).symm
          exact hc.zpow_left m
        have hn2 : n ^ 2 = 1 := by
          rcases Subgroup.mem_zpowers_iff.mp hn with ⟨m, rfl⟩
          have hz2 : z.1 ^ 2 = 1 := by rw [← hord_val]; exact pow_orderOf_eq_one z.1
          rw [← zpow_natCast, ← zpow_mul, mul_comm, zpow_mul, zpow_natCast, hz2, one_zpow]
        have hsq_eq : (k * n) ^ 2 = k * k := by
          calc (k * n) ^ 2 = (k * n) * (k * n) := sq _
            _ = k * (n * k) * n := by group
            _ = k * (k * n) * n := by rw [hn_comm]
            _ = (k * k) * (n ^ 2) := by rw [sq]; group
            _ = k * k := by rw [hn2, mul_one]
        rw [hsq_eq]
        exact K.mul_mem hk hk
  exact haux (Nat.card Q) Q rfl hQ H hH

/-- **Finite `2`-Group Frattini Theorem (Burnside Basis Principle, pure Mathlib):**
In any finite `2`-group `Q`, if `H ≤ Q` surjects onto `Q / closure { x | ∃ u : Q, u ^ 2 = x }`,
then `H = ⊤`! -/
theorem finite_two_group_frattini_eq_top
    {Q : Type*} [Group Q] [Finite Q] (hQ : IsPGroup 2 Q)
    (H : Subgroup Q)
    (hSurj : ∀ q : Q, ∃ h ∈ H, h⁻¹ * q ∈ Subgroup.closure { x : Q | ∃ u : Q, u ^ 2 = x }) :
    H = ⊤ := by
  by_contra hne
  obtain ⟨M, hHM, hM_lt, hM_sq⟩ :=
    finite_two_group_exists_proper_sq_subgroup hQ H (lt_top_iff_ne_top.mpr hne)
  have hsq_le : Subgroup.closure { x : Q | ∃ u : Q, u ^ 2 = x } ≤ M := by
    rw [Subgroup.closure_le]
    rintro x ⟨u, rfl⟩
    exact hM_sq u
  apply (lt_top_iff_ne_top.mp hM_lt)
  rw [eq_top_iff]
  intro q _
  rcases hSurj q with ⟨h, hhH, hφ⟩
  have hq : h * (h⁻¹ * q) ∈ M := M.mul_mem (hHM hhH) (hsq_le hφ)
  simpa [mul_assoc] using hq

/-- Pure ring squaring lemma: if `a = 1 + 2^k * b` with `k ≥ 1`, then for every `m : ℕ` there
exists `c` such that `a ^ (2 ^ m) = 1 + 2^(k + m) * c`. -/
private lemma ring_pow_two_pow_of_one_add_two_pow {R : Type*} [Ring R]
    {a : R} {k : ℕ} (hk : 1 ≤ k) (h : ∃ b : R, a = 1 + (2 : R) ^ k * b) :
    ∀ m : ℕ, ∃ c : R, a ^ (2 ^ m) = 1 + (2 : R) ^ (k + m) * c := by
  intro m
  induction m with
  | zero =>
    simpa using h
  | succ m ih =>
    rcases ih with ⟨c, hc⟩
    have hpow_step : (2 : R) ^ (k + m) * (2 : R) ^ (k + m) =
        (2 : R) ^ (k + (m + 1)) * (2 : R) ^ (k + m - 1) := by
      rw [← pow_add, ← pow_add]
      congr 1
      omega
    refine ⟨c + (2 : R) ^ (k + m - 1) * (c * c), ?_⟩
    rw [pow_succ, pow_mul, hc]
    have hcomm : (2 : R) ^ (k + m) * c = c * (2 : R) ^ (k + m) :=
      Commute.pow_left (Commute.ofNat_left 2 c) (k + m)
    have hterm1 : (2 : R) ^ (k + m) * c + (2 : R) ^ (k + m) * c = (2 : R) ^ (k + (m + 1)) * c := by
      rw [show k + (m + 1) = (k + m) + 1 by omega, pow_succ', two_mul, add_mul]
    have hterm2 : ((2 : R) ^ (k + m) * c) * ((2 : R) ^ (k + m) * c) =
        (2 : R) ^ (k + (m + 1)) * ((2 : R) ^ (k + m - 1) * (c * c)) := by
      calc ((2 : R) ^ (k + m) * c) * ((2 : R) ^ (k + m) * c)
          = (2 : R) ^ (k + m) * (c * (2 : R) ^ (k + m)) * c := by simp only [mul_assoc]
        _ = (2 : R) ^ (k + m) * ((2 : R) ^ (k + m) * c) * c := by rw [← hcomm]
        _ = ((2 : R) ^ (k + m) * (2 : R) ^ (k + m)) * (c * c) := by simp only [mul_assoc]
        _ = (2 : R) ^ (k + (m + 1)) * ((2 : R) ^ (k + m - 1) * (c * c)) := by
              rw [hpow_step, mul_assoc]
    calc (1 + (2 : R) ^ (k + m) * c) ^ 2
        = (1 + (2 : R) ^ (k + m) * c) * (1 + (2 : R) ^ (k + m) * c) := sq _
      _ = 1 + ((2 : R) ^ (k + m) * c + (2 : R) ^ (k + m) * c) +
            ((2 : R) ^ (k + m) * c) * ((2 : R) ^ (k + m) * c) := by
          rw [add_mul, mul_add, mul_add, one_mul, one_mul, mul_one, ← add_assoc, add_assoc (1 : R)]
      _ = 1 + (2 : R) ^ (k + (m + 1)) * c +
            (2 : R) ^ (k + (m + 1)) * ((2 : R) ^ (k + m - 1) * (c * c)) := by
          rw [hterm1, hterm2]
      _ = 1 + (2 : R) ^ (k + (m + 1)) * (c + (2 : R) ^ (k + m - 1) * (c * c)) := by
          rw [add_assoc, ← mul_add]

/-- **Every finite congruence quotient of `K_2` (`mod 4`) is a finite `2`-group (`v1` line 181):**
For every `r : ℕ`, the image `(dyadicCongruenceSubgroup n 2).map (dyadicRedPowHom n r)` in
`GL_n(ZMod (2 ^ r)) × (ZMod (2 ^ r))ˣ` is a `2`-group (`IsPGroup 2`). -/
theorem dyadicCongruenceSubgroup_mod4_map_isPGroup_two (n r : ℕ) :
    IsPGroup 2 ((dyadicCongruenceSubgroup n 2).map (dyadicRedPowHom n r)) := by
  let _ : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  rw [isPGroup_iff_pow_pow_eq_one]
  rintro ⟨x, g, hg_ker, rfl⟩
  refine ⟨r, ?_⟩
  apply Subtype.ext
  change (dyadicRedPowHom n r g) ^ (2 ^ r) = 1
  have hg1 : (dyadicRedPowHom n 2 g).1 = 1 := congrArg Prod.fst hg_ker
  have hg2 : (dyadicRedPowHom n 2 g).2 = 1 := congrArg Prod.snd hg_ker
  have hmat_dvd : ∀ i j : Fin n,
      (2 : ℤ_[2]) ^ 2 ∣ (g.1.val i j - (1 : Matrix (Fin n) (Fin n) ℤ_[2]) i j) := by
    intro i j
    have hij : PadicInt.toZModPow 2 (g.1.val i j) =
        (1 : Matrix (Fin n) (Fin n) (ZMod (2 ^ 2))) i j := by
      have hval1 : ((dyadicRedPowHom n 2 g).1 : Matrix (Fin n) (Fin n) (ZMod (2 ^ 2))) = 1 :=
        congrArg Units.val hg1
      exact congrFun (congrFun hval1 i) j
    have hsub0 : PadicInt.toZModPow 2 (g.1.val i j - (1 : Matrix (Fin n) (Fin n) ℤ_[2]) i j) = 0 := by
      rw [map_sub, hij]
      by_cases h : i = j
      · subst h; simp [Matrix.one_apply_eq]
      · simp [Matrix.one_apply_ne h]
    have hker : g.1.val i j - (1 : Matrix (Fin n) (Fin n) ℤ_[2]) i j ∈
        RingHom.ker (PadicInt.toZModPow (p := 2) 2) := hsub0
    rw [PadicInt.ker_toZModPow, Ideal.mem_span_singleton] at hker
    exact hker
  choose B hB using hmat_dvd
  let Bmat : Matrix (Fin n) (Fin n) (ZMod (2 ^ r)) :=
    Matrix.of fun i j => PadicInt.toZModPow r (B i j)
  have hA_eq : (dyadicRedPowHom n r g).1.val =
      1 + (2 : Matrix (Fin n) (Fin n) (ZMod (2 ^ r))) ^ 2 * Bmat := by
    ext i j
    have h1 : g.1.val i j = (1 : Matrix (Fin n) (Fin n) ℤ_[2]) i j + (2 : ℤ_[2]) ^ 2 * B i j :=
      eq_add_of_sub_eq' (hB i j)
    have h2 : PadicInt.toZModPow r (g.1.val i j) =
        (1 : Matrix (Fin n) (Fin n) (ZMod (2 ^ r))) i j +
          (2 : ZMod (2 ^ r)) ^ 2 * PadicInt.toZModPow r (B i j) := by
      rw [h1, map_add, map_mul, map_pow, map_ofNat]
      congr 1
      by_cases h : i = j
      · subst h; simp [Matrix.one_apply_eq]
      · simp [Matrix.one_apply_ne h]
    change PadicInt.toZModPow r (g.1.val i j) = _
    rw [h2]
    have hsc : ((2 : Matrix (Fin n) (Fin n) (ZMod (2 ^ r))) ^ 2 * Bmat) i j =
        (2 : ZMod (2 ^ r)) ^ 2 * Bmat i j := by
      have hmul2 : ∀ X : Matrix (Fin n) (Fin n) (ZMod (2 ^ r)),
          (2 : Matrix (Fin n) (Fin n) (ZMod (2 ^ r))) * X = X + X := fun X => by
        rw [two_mul]
      rw [sq, Matrix.mul_assoc, hmul2, hmul2, Matrix.add_apply, Matrix.add_apply]
      ring
    rw [Matrix.add_apply, hsc]
    rfl
  obtain ⟨Cmat, hCmat⟩ := ring_pow_two_pow_of_one_add_two_pow (k := 2) (by omega) ⟨Bmat, hA_eq⟩ r
  have hA_pow : ((dyadicRedPowHom n r g).1.val) ^ (2 ^ r) = 1 := by
    rw [hCmat]
    have h2diag : (2 : Matrix (Fin n) (Fin n) (ZMod (2 ^ r))) =
        Matrix.diagonal (fun _ => (2 : ZMod (2 ^ r))) := by
      have h2eq : (2 : Matrix (Fin n) (Fin n) (ZMod (2 ^ r))) = 1 + 1 := by norm_num
      rw [h2eq]
      ext i j
      by_cases h : i = j
      · subst h; simp [Matrix.add_apply, Matrix.one_apply_eq]; norm_num
      · simp [Matrix.add_apply, Matrix.one_apply_ne h, h]
    have hzero : (2 : Matrix (Fin n) (Fin n) (ZMod (2 ^ r))) ^ (2 + r) = 0 := by
      rw [h2diag, Matrix.diagonal_pow]
      have h2r0 : (2 : ZMod (2 ^ r)) ^ (2 + r) = 0 := by
        rw [pow_add]
        have hc : ((2 ^ r : ℕ) : ZMod (2 ^ r)) = 0 := CharP.cast_eq_zero _ _
        have hpow : (2 : ZMod (2 ^ r)) ^ r = 0 := by exact_mod_cast hc
        rw [hpow, mul_zero]
      ext i j
      by_cases h : i = j <;> simp [h, h2r0]
    rw [hzero, zero_mul, add_zero]
  have hu_dvd : (2 : ℤ_[2]) ^ 2 ∣ (g.2.val - 1) := by
    have hu1 : PadicInt.toZModPow 2 g.2.val = 1 := congrArg Units.val hg2
    have hsub0 : PadicInt.toZModPow 2 (g.2.val - 1) = 0 := by rw [map_sub, hu1, map_one, sub_self]
    have hker : g.2.val - 1 ∈ RingHom.ker (PadicInt.toZModPow (p := 2) 2) := hsub0
    rw [PadicInt.ker_toZModPow, Ideal.mem_span_singleton] at hker
    exact hker
  rcases hu_dvd with ⟨bu, hbu⟩
  have hu_eq : (dyadicRedPowHom n r g).2.val =
      1 + (2 : ZMod (2 ^ r)) ^ 2 * PadicInt.toZModPow r bu := by
    have h1 : g.2.val = 1 + (2 : ℤ_[2]) ^ 2 * bu := eq_add_of_sub_eq' hbu
    change PadicInt.toZModPow r g.2.val = _
    rw [h1, map_add, map_one, map_mul, map_pow, map_ofNat]
  obtain ⟨cu, hcu⟩ := ring_pow_two_pow_of_one_add_two_pow (k := 2) (by omega) ⟨_, hu_eq⟩ r
  have hu_pow : ((dyadicRedPowHom n r g).2.val) ^ (2 ^ r) = 1 := by
    rw [hcu]
    have h2r0 : (2 : ZMod (2 ^ r)) ^ (2 + r) = 0 := by
      rw [pow_add]
      have hcast : ((2 ^ r : ℕ) : ZMod (2 ^ r)) = 0 := CharP.cast_eq_zero _ _
      have hpow : (2 : ZMod (2 ^ r)) ^ r = 0 := by exact_mod_cast hcast
      rw [hpow, mul_zero]
    rw [h2r0, zero_mul, add_zero]
  apply Prod.ext
  · apply Units.ext
    simpa [Units.val_pow_eq_pow_val] using hA_pow
  · apply Units.ext
    simpa [Units.val_pow_eq_pow_val] using hu_pow

theorem sqSubgroup_le {G : Type*} [Group G] (U : Subgroup G) : sqSubgroup U ≤ U := by
  rw [sqSubgroup, Subgroup.closure_le]
  rintro x ⟨u, hu, rfl⟩
  exact U.pow_mem hu 2

theorem dyadicFrattiniSubgroup_le_mod4 {n : ℕ}
    (C : Subgroup (Matrix.GeneralLinearGroup (Fin n) ℤ_[2] × ℤ_[2]ˣ)) :
    dyadicFrattiniSubgroup C ≤ C ⊓ dyadicCongruenceSubgroup n 2 :=
  fun _ hx => hx.1

/-- `dyadicFrattiniSubgroup C` is NORMAL in `C` (`v1` line 184). -/
theorem dyadicFrattiniSubgroup_normal_in_C {n : ℕ}
    (C : Subgroup (Matrix.GeneralLinearGroup (Fin n) ℤ_[2] × ℤ_[2]ˣ)) :
    ((dyadicFrattiniSubgroup C).subgroupOf C).Normal := by
  constructor
  intro a ha c
  change c.1 * a.1 * c.1⁻¹ ∈ dyadicFrattiniSubgroup C
  have ha' : a.1 ∈ dyadicFrattiniSubgroup C := ha
  have hU_conj : ∀ x ∈ C ⊓ dyadicCongruenceSubgroup n 2,
      c.1 * x * c.1⁻¹ ∈ C ⊓ dyadicCongruenceSubgroup n 2 := fun x hx => by
    refine ⟨C.mul_mem (C.mul_mem c.2 hx.1) (C.inv_mem c.2), ?_⟩
    change dyadicRedPowHom n 2 (c.1 * x * c.1⁻¹) = 1
    rw [map_mul, map_mul, map_inv, show dyadicRedPowHom n 2 x = 1 from hx.2, mul_one,
      mul_inv_cancel]
  refine ⟨hU_conj a.1 ha'.1, fun r => ?_⟩
  rw [map_mul, map_mul, map_inv]
  let cr := dyadicRedPowHom n r c.1
  let Ur := (C ⊓ dyadicCongruenceSubgroup n 2).map (dyadicRedPowHom n r)
  have hUr_conj : ∀ y ∈ Ur, cr * y * cr⁻¹ ∈ Ur := by
    rintro y ⟨x, hxU, rfl⟩
    exact ⟨c.1 * x * c.1⁻¹, hU_conj x hxU, by rw [map_mul, map_mul, map_inv]⟩
  have hmem := ha'.2 r
  change dyadicRedPowHom n r a.1 ∈ sqSubgroup Ur at hmem
  refine Subgroup.closure_induction
    (p := fun y _ => cr * y * cr⁻¹ ∈ sqSubgroup Ur)
    (fun y hy => ?_)
    (by rw [mul_one, mul_inv_cancel]; exact Subgroup.one_mem _)
    (fun x y _ _ hx hy => by
      have h1 : cr * (x * y) * cr⁻¹ = (cr * x * cr⁻¹) * (cr * y * cr⁻¹) := by group
      rw [h1]
      exact Subgroup.mul_mem _ hx hy)
    (fun x _ hx => by
      have h1 : cr * x⁻¹ * cr⁻¹ = (cr * x * cr⁻¹)⁻¹ := by group
      rw [h1]
      exact Subgroup.inv_mem _ hx)
    hmem
  rcases hy with ⟨u, huUr, rfl⟩
  apply Subgroup.subset_closure
  refine ⟨cr * u * cr⁻¹, hUr_conj u huUr, ?_⟩
  rw [sq, sq]; group

theorem sqSubgroup_le_dyadicFrattiniSubgroup {n : ℕ}
    (C : Subgroup (Matrix.GeneralLinearGroup (Fin n) ℤ_[2] × ℤ_[2]ˣ)) :
    sqSubgroup (C ⊓ dyadicCongruenceSubgroup n 2) ≤ dyadicFrattiniSubgroup C := by
  rw [sqSubgroup, Subgroup.closure_le]
  rintro x ⟨u, hu, rfl⟩
  refine ⟨(C ⊓ dyadicCongruenceSubgroup n 2).pow_mem hu 2, fun r => ?_⟩
  apply Subgroup.subset_closure
  refine ⟨dyadicRedPowHom n r u, ⟨u, hu, rfl⟩, (map_pow (dyadicRedPowHom n r) u 2).symm⟩

/-- Any element `x ∈ U := C ⊓ K_2` whose matrix-and-unit coordinates lie in the `2`-adic
topological closure of `sqSubgroup U` belongs to `dyadicFrattiniSubgroup C`. -/
theorem mem_dyadicFrattiniSubgroup_of_mem_closure_sq {n : ℕ}
    (C : Subgroup (Matrix.GeneralLinearGroup (Fin n) ℤ_[2] × ℤ_[2]ˣ))
    (x : Matrix.GeneralLinearGroup (Fin n) ℤ_[2] × ℤ_[2]ˣ)
    (hxU : x ∈ C ⊓ dyadicCongruenceSubgroup n 2)
    (hclos : (x.1.val, x.2.val) ∈
      closure { p : Matrix (Fin n) (Fin n) ℤ_[2] × ℤ_[2] |
        ∃ g ∈ sqSubgroup (C ⊓ dyadicCongruenceSubgroup n 2), (g.1.val, g.2.val) = p }) :
    x ∈ dyadicFrattiniSubgroup C := by
  let _ : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  refine ⟨hxU, fun r => ?_⟩
  let ε : ℝ := (2 : ℝ)⁻¹ ^ r
  have hε_pos : 0 < ε := pow_pos (by norm_num) r
  have hpow_eq : ((2 : ℕ) : ℝ) ^ (-(r : ℤ)) = ε := by
    rw [Nat.cast_ofNat, zpow_neg, zpow_natCast, ← inv_pow]
  let Umat : Set (Matrix (Fin n) (Fin n) ℤ_[2]) :=
    { A | ∀ i j : Fin n, dist (A i j) (x.1.val i j) < ε }
  let Uunit : Set ℤ_[2] := { u | dist u x.2.val < ε }
  have hUmat_open : IsOpen Umat := by
    have heq : Umat = ⋂ i : Fin n, ⋂ j : Fin n,
        (fun A : Matrix (Fin n) (Fin n) ℤ_[2] => A i j) ⁻¹' Metric.ball (x.1.val i j) ε := by
      ext A; simp [Umat, Metric.mem_ball]
    rw [heq]
    exact isOpen_iInter_of_finite fun i => isOpen_iInter_of_finite fun j =>
      Metric.isOpen_ball.preimage ((continuous_apply j).comp (continuous_apply i))
  have hUunit_open : IsOpen Uunit := Metric.isOpen_ball
  have hx_in : (x.1.val, x.2.val) ∈ Umat ×ˢ Uunit :=
    ⟨fun i j => by simpa [Umat] using hε_pos, by simpa [Uunit] using hε_pos⟩
  rcases mem_closure_iff.mp hclos (Umat ×ˢ Uunit) (hUmat_open.prod hUunit_open) hx_in with
    ⟨p, ⟨hpU, g, hg_sq, rfl⟩⟩
  have hred_eq : dyadicRedPowHom n r g = dyadicRedPowHom n r x := by
    apply Prod.ext
    · apply Units.ext
      ext i j
      have hle : ‖g.1.val i j - x.1.val i j‖ ≤ ((2 : ℕ) : ℝ) ^ (-(r : ℤ)) := by
        rw [hpow_eq, ← dist_eq_norm]; exact le_of_lt (hpU.1 i j)
      have hdvd : (2 : ℤ_[2]) ^ r ∣ (g.1.val i j - x.1.val i j) := by
        rw [← Ideal.mem_span_singleton]
        exact (PadicInt.norm_le_pow_iff_mem_span_pow _ r).mp hle
      have hker : g.1.val i j - x.1.val i j ∈ RingHom.ker (PadicInt.toZModPow (p := 2) r) := by
        rw [PadicInt.ker_toZModPow, Ideal.mem_span_singleton]; exact hdvd
      have hsub0 : PadicInt.toZModPow r (g.1.val i j) - PadicInt.toZModPow r (x.1.val i j) = 0 := by
        rw [← map_sub]; exact hker
      exact sub_eq_zero.mp hsub0
    · apply Units.ext
      have hle : ‖g.2.val - x.2.val‖ ≤ ((2 : ℕ) : ℝ) ^ (-(r : ℤ)) := by
        rw [hpow_eq, ← dist_eq_norm]; exact le_of_lt hpU.2
      have hdvd : (2 : ℤ_[2]) ^ r ∣ (g.2.val - x.2.val) := by
        rw [← Ideal.mem_span_singleton]
        exact (PadicInt.norm_le_pow_iff_mem_span_pow _ r).mp hle
      have hker : g.2.val - x.2.val ∈ RingHom.ker (PadicInt.toZModPow (p := 2) r) := by
        rw [PadicInt.ker_toZModPow, Ideal.mem_span_singleton]; exact hdvd
      have hsub0 : PadicInt.toZModPow r g.2.val - PadicInt.toZModPow r x.2.val = 0 := by
        rw [← map_sub]; exact hker
      exact sub_eq_zero.mp hsub0
  rw [← hred_eq]
  exact (sqSubgroup_le_dyadicFrattiniSubgroup C hg_sq).2 r

/-- **Section 2 Conditional Pro-`2` Congruence-Mod-`4` Frattini Theorem (`v1` lines 177--196):**
Let `C ≤ GL_n(ℤ_[2]) × ℤ_[2]ˣ` be the FULL augmented `2`-adic image (including the Tate coordinate
BEFORE projection), and let `Φ := dyadicFrattiniSubgroup C` (proved normal in `C`).
For ANY subgroup `H ≤ C` that is closed in `Mat_n(ℤ_[2]) × ℤ_[2]`, if `H` surjects onto `C / Φ`
(equivalently onto the quotient group `C ⧸ Φ.subgroupOf C`), then:
1. `H = C` (full augmented `2`-adic equality BEFORE Tate projection — ZERO abstract `hFrattini` premise!),
2. Projected corollary: `H.map (projOffTate ℤ_[2]) = C.map (projOffTate ℤ_[2])`,
3. Identical projected `2`-adic Zariski closure (`∀ F, (∀ g ∈ H_proj, evalGL F g = 0) ↔ (∀ g ∈ C_proj, evalGL F g = 0)`). -/
theorem dyadic_mod4_frattini_eq_top {n : ℕ}
    (C H : Subgroup (Matrix.GeneralLinearGroup (Fin n) ℤ_[2] × ℤ_[2]ˣ))
    (hHC : H ≤ C)
    (hH_closed : IsClosed { p : Matrix (Fin n) (Fin n) ℤ_[2] × ℤ_[2] |
      ∃ g ∈ H, (g.1.val, g.2.val) = p })
    (hSurj : ∀ c ∈ C, ∃ h ∈ H, h⁻¹ * c ∈ dyadicFrattiniSubgroup C) :
    H = C ∧
    H.map (projOffTate ℤ_[2]) = C.map (projOffTate ℤ_[2]) ∧
    (∀ F : MvPolynomial (MatInvVar n) ℤ_[2],
      (∀ g ∈ H.map (projOffTate ℤ_[2]), evalGL F g = 0) ↔
      (∀ g ∈ C.map (projOffTate ℤ_[2]), evalGL F g = 0)) := by
  let _ : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  set U : Subgroup (Matrix.GeneralLinearGroup (Fin n) ℤ_[2] × ℤ_[2]ˣ) :=
    C ⊓ dyadicCongruenceSubgroup n 2
  have hΦU : dyadicFrattiniSubgroup C ≤ U := dyadicFrattiniSubgroup_le_mod4 C
  have hHU_surj : ∀ u ∈ U, ∃ h ∈ H ⊓ U, h⁻¹ * u ∈ dyadicFrattiniSubgroup C := by
    intro u hu
    rcases hSurj u hu.1 with ⟨h, hhH, hφ⟩
    have hφU : h⁻¹ * u ∈ U := hΦU hφ
    have hhU : h ∈ U := by
      have hprod : u * (h⁻¹ * u)⁻¹ ∈ U := U.mul_mem hu (U.inv_mem hφU)
      simpa [mul_assoc] using hprod
    exact ⟨h, ⟨hhH, hhU⟩, hφ⟩
  have hmod_eq : ∀ r : ℕ, ∀ u ∈ U, ∃ h ∈ H ⊓ U, dyadicRedPowHom n r h = dyadicRedPowHom n r u := by
    intro r u hu
    let Q := U.map (dyadicRedPowHom n r)
    have hQ_p : IsPGroup 2 Q :=
      (dyadicCongruenceSubgroup_mod4_map_isPGroup_two n r).to_le
        (Subgroup.map_mono inf_le_right)
    let HQ : Subgroup Q :=
      ((H ⊓ U).map (dyadicRedPowHom n r)).subgroupOf Q
    have hHQ_top : HQ = ⊤ := by
      apply finite_two_group_frattini_eq_top hQ_p HQ
      rintro ⟨y, v, hvU, rfl⟩
      rcases hHU_surj v hvU with ⟨h, hhHU, hφ⟩
      refine ⟨⟨dyadicRedPowHom n r h, ⟨h, hhHU.2, rfl⟩⟩, ⟨h, hhHU, rfl⟩, ?_⟩
      have hmul : (⟨dyadicRedPowHom n r h, ⟨h, hhHU.2, rfl⟩⟩ : Q)⁻¹ *
          ⟨dyadicRedPowHom n r v, ⟨v, hvU, rfl⟩⟩ =
          ⟨dyadicRedPowHom n r (h⁻¹ * v), ⟨h⁻¹ * v, hΦU hφ, rfl⟩⟩ := by
        apply Subtype.ext
        change (dyadicRedPowHom n r h)⁻¹ * dyadicRedPowHom n r v = dyadicRedPowHom n r (h⁻¹ * v)
        rw [map_mul, map_inv]
      rw [hmul]
      have hmem_amb : dyadicRedPowHom n r (h⁻¹ * v) ∈ sqSubgroup Q := hφ.2 r
      -- Lift membership in ambient `sqSubgroup Q` into `Subgroup.closure {x : Q | ∃ u : Q, u ^ 2 = x}`
      have hsq_lift : ∀ z ∈ sqSubgroup Q,
          ∀ hzQ : z ∈ Q, (⟨z, hzQ⟩ : Q) ∈ Subgroup.closure { x : Q | ∃ w : Q, w ^ 2 = x } := by
        intro z hz
        refine Subgroup.closure_induction
          (p := fun w _ => ∀ hwQ : w ∈ Q,
            (⟨w, hwQ⟩ : Q) ∈ Subgroup.closure { x : Q | ∃ u' : Q, u' ^ 2 = x })
          (fun w hw hwQ => ?_)
          (fun _ => Subgroup.one_mem _)
          (fun a b ha hb iha ihb habQ => by
            have haQ : a ∈ Q := sqSubgroup_le Q ha
            have hbQ : b ∈ Q := sqSubgroup_le Q hb
            have hm : (⟨a * b, habQ⟩ : Q) = ⟨a, haQ⟩ * ⟨b, hbQ⟩ := rfl
            rw [hm]
            exact Subgroup.mul_mem _ (iha haQ) (ihb hbQ))
          (fun a ha iha ha'Q => by
            have haQ : a ∈ Q := sqSubgroup_le Q ha
            have hi : (⟨a⁻¹, ha'Q⟩ : Q) = (⟨a, haQ⟩)⁻¹ := rfl
            rw [hi]
            exact Subgroup.inv_mem _ (iha haQ))
          hz
        rcases hw with ⟨u', hu'Q, rfl⟩
        apply Subgroup.subset_closure
        exact ⟨⟨u', hu'Q⟩, rfl⟩
      exact hsq_lift _ hmem_amb ⟨h⁻¹ * v, hΦU hφ, rfl⟩
    have hu_in : (⟨dyadicRedPowHom n r u, ⟨u, hu, rfl⟩⟩ : Q) ∈ HQ := by rw [hHQ_top]; trivial
    rcases hu_in with ⟨h, hhHU, hh_eq⟩
    exact ⟨h, hhHU, hh_eq⟩
  have hU_le_H : U ≤ H := by
    intro u hu
    choose seq hseq_mem hseq_red using fun r : ℕ => hmod_eq r u hu
    have htendsto_mat : Filter.Tendsto (fun r => (seq r).1.val) Filter.atTop (nhds u.1.val) := by
      change Filter.Tendsto (fun r (i : Fin n) (j : Fin n) => (seq r).1.val i j)
        Filter.atTop (nhds (fun i j => u.1.val i j))
      rw [tendsto_pi_nhds]; intro i; rw [tendsto_pi_nhds]; intro j
      rw [Metric.tendsto_atTop]
      intro ε hε
      have hpow0 := tendsto_pow_atTop_nhds_zero_of_lt_one (r := (2 : ℝ)⁻¹) (by norm_num) (by norm_num)
      rcases (Metric.tendsto_atTop.mp hpow0 ε hε) with ⟨R, hR⟩
      refine ⟨R, fun r hr => ?_⟩
      have hred_ij : PadicInt.toZModPow r ((seq r).1.val i j) = PadicInt.toZModPow r (u.1.val i j) :=
        congrFun (congrFun (congrArg (fun p => p.1.val) (hseq_red r)) i) j
      have hker : (seq r).1.val i j - u.1.val i j ∈ RingHom.ker (PadicInt.toZModPow (p := 2) r) := by
        change PadicInt.toZModPow r ((seq r).1.val i j - u.1.val i j) = 0
        rw [map_sub, hred_ij, sub_self]
      rw [PadicInt.ker_toZModPow] at hker
      have hnorm : ‖(seq r).1.val i j - u.1.val i j‖ ≤ ((2 : ℕ) : ℝ) ^ (-(r : ℤ)) :=
        (PadicInt.norm_le_pow_iff_mem_span_pow _ r).mpr hker
      have hpow_eq : ((2 : ℕ) : ℝ) ^ (-(r : ℤ)) = (2 : ℝ)⁻¹ ^ r := by
        rw [zpow_neg, zpow_natCast, ← inv_pow]; norm_num
      rw [hpow_eq] at hnorm
      rw [dist_eq_norm]
      have hR' := hR r hr
      rw [Real.dist_eq, sub_zero, abs_of_nonneg (pow_nonneg (by norm_num) r)] at hR'
      exact lt_of_le_of_lt hnorm hR'
    have htendsto_unit : Filter.Tendsto (fun r => (seq r).2.val) Filter.atTop (nhds u.2.val) := by
      rw [Metric.tendsto_atTop]
      intro ε hε
      have hpow0 := tendsto_pow_atTop_nhds_zero_of_lt_one (r := (2 : ℝ)⁻¹) (by norm_num) (by norm_num)
      rcases (Metric.tendsto_atTop.mp hpow0 ε hε) with ⟨R, hR⟩
      refine ⟨R, fun r hr => ?_⟩
      have hred_u : PadicInt.toZModPow r ((seq r).2.val) = PadicInt.toZModPow r (u.2.val) :=
        congrArg (fun p => p.2.val) (hseq_red r)
      have hker : (seq r).2.val - u.2.val ∈ RingHom.ker (PadicInt.toZModPow (p := 2) r) := by
        change PadicInt.toZModPow r ((seq r).2.val - u.2.val) = 0
        rw [map_sub, hred_u, sub_self]
      rw [PadicInt.ker_toZModPow] at hker
      have hnorm : ‖(seq r).2.val - u.2.val‖ ≤ ((2 : ℕ) : ℝ) ^ (-(r : ℤ)) :=
        (PadicInt.norm_le_pow_iff_mem_span_pow _ r).mpr hker
      have hpow_eq : ((2 : ℕ) : ℝ) ^ (-(r : ℤ)) = (2 : ℝ)⁻¹ ^ r := by
        rw [zpow_neg, zpow_natCast, ← inv_pow]; norm_num
      rw [hpow_eq] at hnorm
      rw [dist_eq_norm]
      have hR' := hR r hr
      rw [Real.dist_eq, sub_zero, abs_of_nonneg (pow_nonneg (by norm_num) r)] at hR'
      exact lt_of_le_of_lt hnorm hR'
    have hmem_clos : (u.1.val, u.2.val) ∈
        { p : Matrix (Fin n) (Fin n) ℤ_[2] × ℤ_[2] | ∃ g ∈ H, (g.1.val, g.2.val) = p } :=
      hH_closed.mem_of_tendsto (htendsto_mat.prodMk_nhds htendsto_unit)
        (Filter.Eventually.of_forall fun r => ⟨seq r, (hseq_mem r).1, rfl⟩)
    rcases hmem_clos with ⟨g, hgH, hgeq⟩
    have hgu : g = u := Prod.ext (Units.ext (congrArg Prod.fst hgeq)) (Units.ext (congrArg Prod.snd hgeq))
    rwa [← hgu]
  have hEq : H = C := by
    apply le_antisymm hHC
    intro c hc
    rcases hSurj c hc with ⟨h, hhH, hφ⟩
    have hc_mem : h * (h⁻¹ * c) ∈ H := H.mul_mem hhH (hU_le_H (hΦU hφ))
    simpa [mul_assoc] using hc_mem
  refine ⟨hEq, by rw [hEq], fun F => by rw [hEq]⟩

/-- **Linking Section 2 Augmented Dyadic Frattini Directly to the SAME Closed Point `inp.ι_s` at `k`
BEFORE Passing to `k'/k` (`v1` lines 177--196 & 2535--2546):**
Given a `Theorem11GaloisFieldExtensionInput n` with an augmented `2`-adic `π₁(S)` factorization
`ρ_aug_pi1_2 : inp.Pi1 →* GL_n(ℤ_[2]) × ℤ_[2]ˣ` (including the Tate coordinate BEFORE projection),
if the closed-point augmented image `H_k := (ρ_aug_pi1_2.comp inp.ι_s).range` at `k` (BEFORE
passing to `k'/k`) is closed in `Mat_n(ℤ_[2]) × ℤ_[2]` and surjects onto `C / Φ(C ⊓ K_2)`, then:
1. `H_k = restrictedAugImage inp.ρ_aug K' 2` (EXACT augmented equality at `k` BEFORE projection!),
2. Projected equality at `k`: `H_k.map (projOffTate ℤ_[2]) = restrictedProjImage inp.ρ_aug K' 2`,
3. Identical `2`-adic Zariski closure at `k` (and after passing to `k'/k` when `[IsGalois k kbar]`,
   `[FiniteDimensional k k']`, and `M` is Zariski-irreducible with the generic image dense in `M`,
   `inp.specialRes.Gamma 2` has the EXACT same `2`-adic Zariski closure in `M` as the generic image!). -/
theorem Theorem11GaloisFieldExtensionInput.special_and_generic_same_dyadic_at_k {n : ℕ}
    (inp : Theorem11GaloisFieldExtensionInput n)
    (ρ_aug_pi1_2 :
      letI := inp.instGroupPi1
      inp.Pi1 →* (Matrix.GeneralLinearGroup (Fin n) ℤ_[2] × ℤ_[2]ˣ))
    (hρ_aug_2_factor :
      letI := inp.instFieldK
      letI := inp.instFieldKbar
      letI := inp.instAlgebraKKbar
      letI := inp.instGroupCompQ
      letI := inp.instTopCompQ
      letI := inp.instDiscreteCompQ
      letI := inp.instGroupPi1
      ∀ σ : (commonExtField inp.compQuot inp.hcompQuot_cont).fixingSubgroup,
        inp.ρ_aug 2 σ.1 = ρ_aug_pi1_2 (inp.η_gen σ))
    (hH_closed :
      letI := inp.instFieldk
      letI := inp.instFieldkbar
      letI := inp.instAlgebrakkbar
      letI := inp.instGroupPi1
      IsClosed { p : Matrix (Fin n) (Fin n) ℤ_[2] × ℤ_[2] |
        ∃ g ∈ (ρ_aug_pi1_2.comp inp.ι_s).range, (g.1.val, g.2.val) = p })
    (hSurj :
      letI := inp.instFieldK
      letI := inp.instFieldKbar
      letI := inp.instAlgebraKKbar
      letI := inp.instGroupCompQ
      letI := inp.instTopCompQ
      letI := inp.instDiscreteCompQ
      letI := inp.instFieldk
      letI := inp.instFieldkbar
      letI := inp.instAlgebrakkbar
      letI := inp.instGroupPi1
      ∀ c ∈ restrictedAugImage inp.ρ_aug (commonExtField inp.compQuot inp.hcompQuot_cont) 2,
        ∃ h ∈ (ρ_aug_pi1_2.comp inp.ι_s).range,
          h⁻¹ * c ∈ dyadicFrattiniSubgroup
            (restrictedAugImage inp.ρ_aug (commonExtField inp.compQuot inp.hcompQuot_cont) 2)) :
    letI := inp.instFieldK
    letI := inp.instFieldKbar
    letI := inp.instAlgebraKKbar
    letI := inp.instGroupCompQ
    letI := inp.instTopCompQ
    letI := inp.instDiscreteCompQ
    letI := inp.instFieldk
    letI := inp.instFieldkbar
    letI := inp.instAlgebrakkbar
    letI := inp.instGroupPi1
    let C := restrictedAugImage inp.ρ_aug (commonExtField inp.compQuot inp.hcompQuot_cont) 2
    let H_k := (ρ_aug_pi1_2.comp inp.ι_s).range
    H_k = C ∧
    H_k.map (projOffTate ℤ_[2]) =
      restrictedProjImage inp.ρ_aug (commonExtField inp.compQuot inp.hcompQuot_cont) 2 ∧
    (∀ [IsGalois inp.k inp.kbar] [FiniteDimensional inp.k inp.k']
      (M : Subgroup (Matrix.GeneralLinearGroup (Fin n) ℤ_[2])),
      restrictedProjImage inp.ρ_aug (commonExtField inp.compQuot inp.hcompQuot_cont) 2 ≤ M →
      (∀ F : MvPolynomial (MatInvVar n) ℤ_[2],
        (∀ γ ∈ restrictedProjImage inp.ρ_aug (commonExtField inp.compQuot inp.hcompQuot_cont) 2,
          evalGL F γ = 0) →
        ∀ m ∈ M, evalGL F m = 0) →
      (∀ F₁ F₂ : MvPolynomial (MatInvVar n) ℤ_[2],
        (∀ m ∈ M, evalGL (F₁ * F₂) m = 0) →
        (∀ m ∈ M, evalGL F₁ m = 0) ∨ (∀ m ∈ M, evalGL F₂ m = 0)) →
      ∀ F : MvPolynomial (MatInvVar n) ℤ_[2],
        (∀ γ ∈ inp.specialRes.Gamma 2, evalGL F γ = 0) ↔
        (∀ γ ∈ restrictedProjImage inp.ρ_aug (commonExtField inp.compQuot inp.hcompQuot_cont) 2,
          evalGL F γ = 0)) := by
  let _ := inp.instFieldK
  let _ := inp.instFieldKbar
  let _ := inp.instAlgebraKKbar
  let _ := inp.instGroupCompQ
  let _ := inp.instTopCompQ
  let _ := inp.instDiscreteCompQ
  let _ := inp.instFieldk
  let _ := inp.instFieldkbar
  let _ := inp.instAlgebrakkbar
  let _ := inp.instGroupPi1
  let _ : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  -- Derived automatically from `hη_gen_surj`, `hρ_aug_2_factor`, and `inp.hρ_aug_factor 2`!
  have hρ_aug_2_proj : ∀ γ : inp.Pi1, projOffTate ℤ_[2] (ρ_aug_pi1_2 γ) = inp.ρ_pi1 2 γ := by
    intro γ
    rcases inp.hη_gen_surj γ with ⟨σ, rfl⟩
    rw [← hρ_aug_2_factor σ]
    exact inp.hρ_aug_factor 2 σ
  set K' := commonExtField inp.compQuot inp.hcompQuot_cont
  set C := restrictedAugImage inp.ρ_aug K' 2
  set H_k := (ρ_aug_pi1_2.comp inp.ι_s).range
  have hC_eq_range : C = ρ_aug_pi1_2.range := by
    ext g
    constructor
    · rintro ⟨σ, hσ, rfl⟩
      exact ⟨inp.η_gen ⟨σ, hσ⟩, (hρ_aug_2_factor ⟨σ, hσ⟩).symm⟩
    · rintro ⟨γ, rfl⟩
      rcases inp.hη_gen_surj γ with ⟨σ, rfl⟩
      exact ⟨σ.1, σ.2, hρ_aug_2_factor σ⟩
  have hHC : H_k ≤ C := by
    rw [hC_eq_range]
    rintro g ⟨τ, rfl⟩
    exact ⟨inp.ι_s τ, rfl⟩
  have hFrat := dyadic_mod4_frattini_eq_top C H_k hHC hH_closed hSurj
  refine ⟨hFrat.1, hFrat.2.1, ?_⟩
  intro hGal_k hFin_k' M hCM hDense hIrred F
  constructor
  · intro hF_spec
    have hsp_eq : inp.specialRes.Gamma 2 =
        inp.k'.fixingSubgroup.map ((inp.ρ_pi1 2).comp inp.ι_s) := by
      rw [inp.hspecialRes_eq 2]
      ext g
      constructor
      · rintro ⟨_, ⟨τ, hτ, rfl⟩, rfl⟩
        exact ⟨τ, hτ, (inp.hpath_transport 2 τ).symm⟩
      · rintro ⟨τ, hτ, rfl⟩
        refine ⟨inp.ρ_special_raw 2 τ, ⟨τ, hτ, rfl⟩, inp.hpath_transport 2 τ⟩
    have hproj_k : H_k.map (projOffTate ℤ_[2]) = ((inp.ρ_pi1 2).comp inp.ι_s).range := by
      ext g
      constructor
      · rintro ⟨_, ⟨τ, rfl⟩, rfl⟩
        exact ⟨τ, (hρ_aug_2_proj (inp.ι_s τ)).symm⟩
      · rintro ⟨τ, rfl⟩
        exact ⟨ρ_aug_pi1_2 (inp.ι_s τ), ⟨τ, rfl⟩, hρ_aug_2_proj (inp.ι_s τ)⟩
    have hgen_eq_range : restrictedProjImage inp.ρ_aug K' 2 = ((inp.ρ_pi1 2).comp inp.ι_s).range := by
      change C.map (projOffTate ℤ_[2]) = ((inp.ρ_pi1 2).comp inp.ι_s).range
      rw [← hFrat.2.1, hproj_k]
    have hfi_k' : inp.k'.fixingSubgroup.FiniteIndex :=
      finite_intermediateField_fixingSubgroup_finiteIndex inp.k'
    have hfi_sub : (inp.k'.fixingSubgroup.subgroupOf (⊤ : Subgroup (inp.kbar ≃ₐ[inp.k] inp.kbar))).FiniteIndex := by
      have : Finite ((inp.kbar ≃ₐ[inp.k] inp.kbar) ⧸ inp.k'.fixingSubgroup) :=
        Subgroup.finite_quotient_of_finiteIndex
      let e := Subgroup.topEquiv (G := inp.kbar ≃ₐ[inp.k] inp.kbar)
      have hcomap : (inp.k'.fixingSubgroup.subgroupOf ⊤) = inp.k'.fixingSubgroup.comap e.toMonoidHom := rfl
      have hidx : (inp.k'.fixingSubgroup.subgroupOf ⊤).index = inp.k'.fixingSubgroup.index := by
        rw [hcomap]
        exact Subgroup.index_comap_of_surjective _ e.surjective
      exact ⟨by rw [hidx]; exact hfi_k'.index_ne_zero⟩
    have hmap_fi := index_map_subgroupOf_le ((inp.ρ_pi1 2).comp inp.ι_s) le_top hfi_sub
    have htop_map : (⊤ : Subgroup (inp.kbar ≃ₐ[inp.k] inp.kbar)).map ((inp.ρ_pi1 2).comp inp.ι_s) =
        ((inp.ρ_pi1 2).comp inp.ι_s).range := Subgroup.map_top _
    have hfi_img : ((inp.specialRes.Gamma 2).subgroupOf (restrictedProjImage inp.ρ_aug K' 2)).FiniteIndex := by
      rw [hsp_eq, hgen_eq_range, ← htop_map]
      exact hmap_fi.1
    have hF_M := finite_index_zariski_dense_in_irreducible (inp.specialRes.Gamma 2)
      (restrictedProjImage inp.ρ_aug K' 2) M (inp.specialRes_le_restrictedProjImage 2) hCM
      hfi_img hDense hIrred F hF_spec
    exact fun γ hγ => hF_M γ (hCM hγ)
  · intro hF_gen γ hγ
    exact hF_gen γ (inp.specialRes_le_restrictedProjImage 2 hγ)

/-- **Sharpness Counterexample (`v1` Section 2, necessity of keeping the Tate coordinate before projection):**
The subgroups `H = {1} × {1}` and `C = {1} × {±1}` of `GL_1(ℤ_[2]) × ℤ_[2]ˣ` have IDENTICAL
projected images (`⊥ = ⊥`), yet `H ≠ C` even modulo `4` (`dyadicRedPowHom 1 2`)! -/
theorem projected_equality_does_not_imply_augmented_equality :
    let H : Subgroup (Matrix.GeneralLinearGroup (Fin 1) ℤ_[2] × ℤ_[2]ˣ) := ⊥
    let C : Subgroup (Matrix.GeneralLinearGroup (Fin 1) ℤ_[2] × ℤ_[2]ˣ) :=
      ((MonoidHom.inr (Matrix.GeneralLinearGroup (Fin 1) ℤ_[2]) ℤ_[2]ˣ).comp
        (Units.map (Int.castRingHom ℤ_[2]).toMonoidHom)).range
    H ≤ C ∧
    H.map (projOffTate ℤ_[2]) = C.map (projOffTate ℤ_[2]) ∧
    H.map (dyadicRedPowHom 1 2) ≠ C.map (dyadicRedPowHom 1 2) ∧
    H ≠ C := by
  let _ : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  intro H C
  have hproj : H.map (projOffTate ℤ_[2]) = C.map (projOffTate ℤ_[2]) := by
    ext g
    constructor
    · rintro ⟨x, hx, rfl⟩
      rw [Subgroup.mem_bot.mp hx, map_one]
      exact Subgroup.one_mem _
    · rintro ⟨_, ⟨u, rfl⟩, rfl⟩
      exact ⟨1, Subgroup.one_mem _, rfl⟩
  have hmod4_ne : H.map (dyadicRedPowHom 1 2) ≠ C.map (dyadicRedPowHom 1 2) := by
    intro heq
    have hmemC : dyadicRedPowHom 1 2 (1, (-1 : ℤ_[2]ˣ)) ∈ C.map (dyadicRedPowHom 1 2) :=
      ⟨(1, (-1 : ℤ_[2]ˣ)), ⟨-1, Prod.ext rfl (Units.ext (by simp))⟩, rfl⟩
    rw [← heq] at hmemC
    rcases hmemC with ⟨x, hx, hxe⟩
    rw [Subgroup.mem_bot.mp hx, map_one] at hxe
    have h2 : PadicInt.toZModPow 2 ((-1 : ℤ_[2])) = (1 : ZMod (2 ^ 2)) := by
      have h := congrArg (fun p => p.2.val) hxe.symm
      simpa [dyadicRedPowHom] using h
    rw [map_neg, map_one] at h2
    revert h2
    decide
  exact ⟨bot_le, hproj, hmod4_ne, fun h => hmod4_ne (congrArg (fun S => S.map (dyadicRedPowHom 1 2)) h)⟩

/-- **Concrete Nontrivial Witness for `dyadic_mod4_frattini_eq_top`:**
On `C = { (diag(±1, 1), 1) } ≤ GL_2(ℤ_[2]) × ℤ_[2]ˣ`, `C ⊓ K_2 = ⊥` (since `diag(-1, 1) ≢ 1 mod 4`),
and any closed subgroup `H ≤ C` surjecting onto `C / dyadicFrattiniSubgroup C` equals `C` identically. -/
theorem dyadic_mod4_frattini_sign_group_witness :
    let C : Subgroup (Matrix.GeneralLinearGroup (Fin 2) ℤ_[2] × ℤ_[2]ˣ) :=
      ((MonoidHom.inl (Matrix.GeneralLinearGroup (Fin 2) ℤ_[2]) ℤ_[2]ˣ).comp
        ((specDiagSignHom ℤ_[2]).comp (Units.map (Int.castRingHom ℤ_[2]).toMonoidHom))).range
    C ⊓ dyadicCongruenceSubgroup 2 2 = ⊥ ∧
    ∀ H ≤ C,
      IsClosed { p : Matrix (Fin 2) (Fin 2) ℤ_[2] × ℤ_[2] | ∃ g ∈ H, (g.1.val, g.2.val) = p } →
      (∀ c ∈ C, ∃ h ∈ H, h⁻¹ * c ∈ dyadicFrattiniSubgroup C) →
      H = C := by
  let _ : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  intro C
  have hbot : C ⊓ dyadicCongruenceSubgroup 2 2 = ⊥ := by
    rw [eq_bot_iff]
    rintro x ⟨⟨u, rfl⟩, hx_ker⟩
    rcases Int.units_eq_one_or u with rfl | rfl
    · simp [Subgroup.mem_bot]
    · exfalso
      have h00 : PadicInt.toZModPow 2 ((-1 : ℤ_[2])) = (1 : ZMod (2 ^ 2)) := by
        have h1 := congrFun (congrFun (congrArg (fun p => p.1.val) hx_ker) 0) 0
        simpa [dyadicRedPowHom, specDiagSignHom, specDiagSignGL] using h1
      rw [map_neg, map_one] at h00
      revert h00
      decide
  exact ⟨hbot, fun H hHC hH_closed hSurj =>
    (dyadic_mod4_frattini_eq_top C H hHC hH_closed hSurj).1⟩

end DyadicPro2FrattiniPart5

/-! #### Part 6: Section 7.2 Whole-Quotient Invariant Vanishing via Maximal-Minor Persistence (`v1` lines 2592--2605) -/

section WholeQuotientMaximalMinorPart6

/-- **Constructing the Rectangular Integral Action Matrix `W → ⊕_{i=1}^r Fun_{≤ D}(M)` from `W^M = 0`
(`v1` lines 2596--2603):**
Given degree-`≤ D_Br` integral action polynomials `actPoly : Fin r → Fin r → MvPolynomial (MatInvVar n) ℤ`
with vanishing characteristic-0 `M`-invariants `W^M = 0`, constructs an explicit `m : ℕ` (dimension
of `Fun_{≤ D_Br}(M)` over `ℚ`), denominator-cleared `ℤ`-linear coordinate functionals
`coordProj : Fin m → MvPolynomial (MatInvVar n) ℤ →ₗ[ℤ] ℤ` vanishing on every
`F ∈ IntegralMatrixRelations M_complex D_Br`, and proves that the full `(r * m) × r` rectangular
integral matrix `M : Matrix (Fin (r * m)) (Fin r) ℤ` (`(i, t) ↦ coordProj t (actPoly i j)`) is
INJECTIVE over `ℚ`! -/
theorem exists_rectangular_action_matrix_of_no_M_inv
    {n r D_Br : ℕ}
    (M_complex : Set (Matrix.GeneralLinearGroup (Fin n) ℂ))
    (actPoly : Fin r → Fin r → MvPolynomial (MatInvVar n) ℤ)
    (hactPoly_deg : ∀ i j, (actPoly i j).totalDegree ≤ D_Br)
    (hNo_M_inv :
      ∀ w : Fin r → ℂ,
        (∀ g ∈ M_complex, ∀ i : Fin r,
          Finset.univ.sum (fun j : Fin r =>
            evalGL (MvPolynomial.map (Int.castRingHom ℂ) (actPoly i j)) g * w j) = 0) →
        w = 0) :
    ∃ (m : ℕ) (coordProj : Fin m → MvPolynomial (MatInvVar n) ℤ →ₗ[ℤ] ℤ),
      (∀ (t : Fin m) (F : MvPolynomial (MatInvVar n) ℤ),
        F ∈ IntegralMatrixRelations M_complex D_Br → coordProj t F = 0) ∧
      Function.Injective
        ((Matrix.of fun (p : Fin (r * m)) (j : Fin r) =>
          coordProj (finProdFinEquiv.symm p).2 (actPoly (finProdFinEquiv.symm p).1 j)).map
          (Int.castRingHom ℚ)).mulVec := by
  classical
  let S_mon : Finset (MatInvVar n →₀ ℕ) :=
    (Finset.univ.image (fun f : MatInvVar n → Fin (D_Br + 1) =>
      Finsupp.equivFunOnFinite.symm (fun v => (f v).val))).filter
      (fun μ => μ.sum (fun _ k => k) ≤ D_Br)
  have hS_mem : ∀ (F : MvPolynomial (MatInvVar n) ℤ), F.totalDegree ≤ D_Br →
      ∀ μ ∈ F.support, μ ∈ S_mon := by
    intro F hFdeg μ hμ
    have hsum : μ.sum (fun _ k => k) ≤ D_Br :=
      (Finset.le_sup (f := fun s : MatInvVar n →₀ ℕ => s.sum fun _ k => k) hμ).trans hFdeg
    refine Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨fun v => ⟨μ v, ?_⟩, Finset.mem_univ _, ?_⟩, hsum⟩
    · have hle : μ v ≤ μ.sum (fun _ k => k) := by
        by_cases hv : v ∈ μ.support
        · exact Finset.single_le_sum (f := fun x => μ x) (fun _ _ => Nat.zero_le _) hv
        · have h0 : μ v = 0 := Finsupp.notMem_support_iff.mp hv
          omega
      omega
    · ext v; simp [Finsupp.equivFunOnFinite]
  let polyOfCoeffQ : (S_mon → ℚ) →ₗ[ℚ] MvPolynomial (MatInvVar n) ℚ :=
    { toFun := fun c => Finset.univ.sum (fun μ : S_mon => MvPolynomial.monomial μ.1 (c μ))
      map_add' := fun c₁ c₂ => by simp only [Pi.add_apply, map_add, Finset.sum_add_distrib]
      map_smul' := fun a c => by
        simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply]
        rw [Finset.smul_sum]
        refine Finset.sum_congr rfl fun μ _ => by rw [MvPolynomial.smul_monomial, smul_eq_mul] }
  have hrecon : ∀ (F : MvPolynomial (MatInvVar n) ℤ), F.totalDegree ≤ D_Br →
      MvPolynomial.map (Rat.castHom ℂ) (polyOfCoeffQ (fun μ => (F.coeff μ.1 : ℚ))) =
        MvPolynomial.map (Int.castRingHom ℂ) F := by
    intro F hFdeg
    apply MvPolynomial.ext
    intro s
    rw [MvPolynomial.coeff_map, MvPolynomial.coeff_map]
    simp only [polyOfCoeffQ, LinearMap.coe_mk, AddHom.coe_mk, MvPolynomial.coeff_sum,
      MvPolynomial.coeff_monomial, map_sum]
    by_cases hs : s ∈ S_mon
    · rw [Finset.sum_eq_single (⟨s, hs⟩ : S_mon)]
      · simp
      · intro μ _ hμne
        have hne : μ.1 ≠ s := fun h => hμne (Subtype.ext h)
        simp [hne]
      · intro hmem; exact absurd (Finset.mem_univ _) hmem
    · have hnot : s ∉ F.support := fun h => hs (hS_mem F hFdeg s h)
      have h0 : F.coeff s = 0 := MvPolynomial.notMem_support_iff.mp hnot
      rw [h0, map_zero]
      apply Finset.sum_eq_zero
      intro μ _
      have hne : μ.1 ≠ s := fun h => hs (h ▸ μ.2)
      simp [hne]
  let E_Q : Submodule ℚ (S_mon → ℚ) :=
    { carrier := { c | ∀ g ∈ M_complex,
        evalGL (MvPolynomial.map (Rat.castHom ℂ) (polyOfCoeffQ c)) g = 0 }
      zero_mem' := fun g _ => by simp [evalGL, evalMatInv]
      add_mem' := fun {c₁ c₂} h₁ h₂ g hg => by
        have ha := h₁ g hg; have hb := h₂ g hg
        rw [map_add, map_add]
        simp only [evalGL, evalMatInv, map_add] at ha hb ⊢
        rw [ha, hb, add_zero]
      smul_mem' := fun a {c} hc g hg => by
        have h1 := hc g hg
        rw [map_smul, MvPolynomial.smul_eq_C_mul, map_mul, MvPolynomial.map_C]
        simp only [evalGL, evalMatInv, map_mul, MvPolynomial.eval_C] at h1 ⊢
        rw [h1, mul_zero] }
  let Q_ℚ := (S_mon → ℚ) ⧸ E_Q
  let bQ := Module.finBasis ℚ Q_ℚ
  let m : ℕ := Module.finrank ℚ Q_ℚ
  let φ : Fin m → (S_mon → ℚ) →ₗ[ℚ] ℚ := fun t =>
    (Finsupp.lapply t).comp (bQ.repr.toLinearMap.comp E_Q.mkQ)
  let D_den : Fin m → ℕ := fun t =>
    Finset.univ.prod (fun μ : S_mon => (φ t (Pi.single μ 1)).den)
  have hD_pos : ∀ t : Fin m, 0 < D_den t := fun t =>
    Finset.prod_pos (fun μ _ => (φ t (Pi.single μ 1)).den_pos)
  let α : Fin m → S_mon → ℤ := fun t μ =>
    (φ t (Pi.single μ 1)).num * ((D_den t / (φ t (Pi.single μ 1)).den : ℕ) : ℤ)
  have hα_cast : ∀ (t : Fin m) (μ : S_mon),
      (α t μ : ℚ) = (D_den t : ℚ) * φ t (Pi.single μ 1) := by
    intro t μ
    set q : ℚ := φ t (Pi.single μ 1)
    have hdvd : q.den ∣ D_den t := Finset.dvd_prod_of_mem _ (Finset.mem_univ μ)
    have hmul : q * (q.den : ℚ) = (q.num : ℚ) := Rat.mul_den_eq_num q
    have hdiv_cast : ((D_den t / q.den : ℕ) : ℚ) * (q.den : ℚ) = (D_den t : ℚ) := by
      exact_mod_cast Nat.div_mul_cancel hdvd
    change ((q.num * ((D_den t / q.den : ℕ) : ℤ) : ℤ) : ℚ) = (D_den t : ℚ) * q
    push_cast
    calc (q.num : ℚ) * ((D_den t / q.den : ℕ) : ℚ)
        = (q * (q.den : ℚ)) * ((D_den t / q.den : ℕ) : ℚ) := by rw [hmul]
      _ = (((D_den t / q.den : ℕ) : ℚ) * (q.den : ℚ)) * q := by ring
      _ = (D_den t : ℚ) * q := by rw [hdiv_cast]
  let coordProj : Fin m → MvPolynomial (MatInvVar n) ℤ →ₗ[ℤ] ℤ := fun t =>
    { toFun := fun F => Finset.univ.sum (fun μ : S_mon => α t μ * F.coeff μ.1)
      map_add' := fun F₁ F₂ => by
        have hadd : ∀ μ : S_mon, (F₁ + F₂).coeff μ.1 = F₁.coeff μ.1 + F₂.coeff μ.1 := fun μ => by
          rw [AddMonoidAlgebra.coeff_add]; rfl
        simp only [hadd, mul_add, Finset.sum_add_distrib]
      map_smul' := fun a F => by
        simp only [MvPolynomial.coeff_smul, smul_eq_mul, RingHom.id_apply, Finset.mul_sum]
        refine Finset.sum_congr rfl fun μ _ => by ring }
  have hcoordProj_cast : ∀ (t : Fin m) (F : MvPolynomial (MatInvVar n) ℤ),
      (coordProj t F : ℚ) = (D_den t : ℚ) * φ t (fun μ : S_mon => (F.coeff μ.1 : ℚ)) := by
    intro t F
    have hc_decomp : (fun μ : S_mon => (F.coeff μ.1 : ℚ)) =
        Finset.univ.sum (fun μ : S_mon => (F.coeff μ.1 : ℚ) • Pi.single μ (1 : ℚ)) := by
      ext ν; simp [Finset.sum_apply, Pi.single_apply]
    conv_rhs => rw [hc_decomp, map_sum]
    simp only [coordProj, LinearMap.coe_mk, AddHom.coe_mk, map_smul, smul_eq_mul]
    push_cast
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun μ _ => by rw [hα_cast t μ]; ring
  have hcoordProj_vanish : ∀ (t : Fin m) (F : MvPolynomial (MatInvVar n) ℤ),
      F ∈ IntegralMatrixRelations M_complex D_Br → coordProj t F = 0 := by
    intro t F hF
    have hcE : (fun μ : S_mon => (F.coeff μ.1 : ℚ)) ∈ E_Q := by
      intro g hg; rw [hrecon F hF.1]; exact hF.2 g hg
    have hφ0 : φ t (fun μ : S_mon => (F.coeff μ.1 : ℚ)) = 0 := by
      have hmk0 : E_Q.mkQ (fun μ : S_mon => (F.coeff μ.1 : ℚ)) = 0 :=
        (Submodule.Quotient.mk_eq_zero E_Q).mpr hcE
      change (bQ.repr (E_Q.mkQ (fun μ : S_mon => (F.coeff μ.1 : ℚ)))) t = 0
      rw [hmk0, map_zero, Finsupp.zero_apply]
    exact Int.cast_eq_zero.mp (by rw [hcoordProj_cast t F, hφ0, mul_zero])
  refine ⟨m, coordProj, hcoordProj_vanish, ?_⟩
  let M_rect : Matrix (Fin (r * m)) (Fin r) ℤ :=
    Matrix.of fun p j => coordProj (finProdFinEquiv.symm p).2 (actPoly (finProdFinEquiv.symm p).1 j)
  have hker0 : ∀ w : Fin r → ℚ, (M_rect.map (Int.castRingHom ℚ)) *ᵥ w = 0 → w = 0 := by
    intro w hw
    have hlinE : ∀ i : Fin r,
        (Finset.univ.sum (fun j : Fin r => w j • (fun μ : S_mon => ((actPoly i j).coeff μ.1 : ℚ)))) ∈ E_Q := by
      intro i
      rw [← Submodule.Quotient.mk_eq_zero E_Q]
      apply bQ.repr.injective
      rw [map_zero]
      ext t
      rw [Finsupp.zero_apply]
      have hDt_ne : (D_den t : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (hD_pos t).ne'
      have hrow0 : Finset.univ.sum (fun j : Fin r =>
          (coordProj t (actPoly i j) : ℚ) * w j) = 0 := by
        have h := congrFun hw (finProdFinEquiv (i, t))
        change (Finset.univ.sum fun j : Fin r =>
          ((coordProj (finProdFinEquiv.symm (finProdFinEquiv (i, t))).2
            (actPoly (finProdFinEquiv.symm (finProdFinEquiv (i, t))).1 j) : ℤ) : ℚ) * w j) = 0 at h
        rw [Equiv.symm_apply_apply] at h
        exact h
      have h1 : (D_den t : ℚ) *
          φ t (Finset.univ.sum (fun j : Fin r => w j • (fun μ : S_mon => ((actPoly i j).coeff μ.1 : ℚ)))) = 0 := by
        rw [map_sum, Finset.mul_sum]
        convert hrow0 using 2 with j _
        rw [map_smul, smul_eq_mul, hcoordProj_cast t (actPoly i j)]
        ring
      exact (mul_eq_zero.mp h1).resolve_left hDt_ne
    have hM0 : ∀ g ∈ M_complex, ∀ i : Fin r,
        Finset.univ.sum (fun j : Fin r =>
          evalGL (MvPolynomial.map (Int.castRingHom ℂ) (actPoly i j)) g * (w j : ℂ)) = 0 := by
      intro g hg i
      have h1 := hlinE i g hg
      rw [map_sum, map_sum] at h1
      simp only [evalGL, evalMatInv, map_sum] at h1 ⊢
      convert h1 using 2 with j _
      rw [map_smul, MvPolynomial.smul_eq_C_mul, map_mul, MvPolynomial.map_C, map_mul,
        MvPolynomial.eval_C]
      rw [hrecon (actPoly i j) (hactPoly_deg i j), mul_comm]
      rfl
    have hwC : (fun j : Fin r => (w j : ℂ)) = 0 := hNo_M_inv (fun j => (w j : ℂ)) hM0
    funext j
    exact Rat.cast_eq_zero.mp (congrFun hwC j)
  intro u v huv
  have hsub : (M_rect.map (Int.castRingHom ℚ)) *ᵥ (u - v) = 0 := by
    rw [Matrix.mulVec_sub, huv, sub_self]
  exact sub_eq_zero.mp (hker0 (u - v) hsub)

/-- **Deriving `(M mod ℓ) *ᵥ v = 0` Directly from `HasResidualEquationsAt` + `Proofs.reducePolyLin`
(Eliminating Abstract `hinv_implies_mat`):** -/
theorem invariant_vec_implies_reduced_matrix_eq_zero
    {n m r D_Br ℓ : ℕ} [Fact ℓ.Prime]
    (M_complex : Set (Matrix.GeneralLinearGroup (Fin n) ℂ))
    (Gamma : Subgroup (Matrix.GeneralLinearGroup (Fin n) ℤ_[ℓ]))
    (actPoly : Fin r → Fin r → MvPolynomial (MatInvVar n) ℤ)
    (hactPoly_deg : ∀ i j, (actPoly i j).totalDegree ≤ D_Br)
    (coordProj : Fin m → MvPolynomial (MatInvVar n) ℤ →ₗ[ℤ] ℤ)
    (hcoord_van : ∀ (t : Fin m) (F : MvPolynomial (MatInvVar n) ℤ),
      F ∈ IntegralMatrixRelations M_complex D_Br → coordProj t F = 0)
    (hRes : HasResidualEquationsAt M_complex (reducedImage Gamma) D_Br)
    (v : Fin r → ZMod ℓ)
    (hinv : ∀ (i : Fin r), ∀ g ∈ reducedImage Gamma,
      evalGL (Finset.univ.sum fun j : Fin r =>
        MvPolynomial.C (v j) * redMatInvPoly ℓ (actPoly i j)) g = 0) :
    ((Matrix.of fun (p : Fin (r * m)) (j : Fin r) =>
        coordProj (finProdFinEquiv.symm p).2 (actPoly (finProdFinEquiv.symm p).1 j)).map
        (Int.castRingHom (ZMod ℓ))) *ᵥ v = 0 := by
  ext p
  set i : Fin r := (finProdFinEquiv.symm p).1
  set t : Fin m := (finProdFinEquiv.symm p).2
  have hmem :
      Finset.univ.sum (fun j : Fin r =>
        MvPolynomial.C (v j) * redMatInvPoly ℓ (actPoly i j)) ∈
      ResidualMatrixRelations (reducedImage Gamma) D_Br := by
    refine ⟨?_, fun g hg => hinv i g hg⟩
    exact (MvPolynomial.totalDegree_finsetSum _ _).trans
      (Finset.sup_le fun j _ => by
        calc (MvPolynomial.C (v j) * redMatInvPoly ℓ (actPoly i j)).totalDegree
            ≤ (MvPolynomial.C (v j)).totalDegree + (redMatInvPoly ℓ (actPoly i j)).totalDegree :=
              MvPolynomial.totalDegree_mul _ _
          _ = 0 + (redMatInvPoly ℓ (actPoly i j)).totalDegree := by rw [MvPolynomial.totalDegree_C]
          _ = (redMatInvPoly ℓ (actPoly i j)).totalDegree := zero_add _
          _ ≤ (actPoly i j).totalDegree := by
                unfold redMatInvPoly MvPolynomial.totalDegree
                refine Finset.sup_mono (fun μ hμ => ?_)
                rw [MvPolynomial.mem_support_iff] at hμ ⊢
                rw [MvPolynomial.coeff_map] at hμ
                exact fun h0 => hμ (by simp [h0])
          _ ≤ D_Br := hactPoly_deg i j)
  obtain ⟨F, hF_int, hF_red⟩ := (hRes _).mp hmem
  have hzero_F : reducePolyLin ℓ (coordProj t) (redMatInvPoly ℓ F) = 0 := by
    rw [Proofs.reducePolyLin_red, hcoord_van t F hF_int, Int.cast_zero]
  rw [hF_red, Proofs.reducePolyLin_sum] at hzero_F
  have hrew : Finset.univ.sum (fun j : Fin r =>
      reducePolyLin ℓ (coordProj t)
        (MvPolynomial.C (v j) * redMatInvPoly ℓ (actPoly i j))) =
      (((Matrix.of fun (p' : Fin (r * m)) (j : Fin r) =>
          coordProj (finProdFinEquiv.symm p').2 (actPoly (finProdFinEquiv.symm p').1 j)).map
          (Int.castRingHom (ZMod ℓ))) *ᵥ v) p := by
    simp only [Matrix.mulVec, dotProduct, Matrix.map_apply, Matrix.of_apply]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Proofs.reducePolyLin_C_mul, Proofs.reducePolyLin_red, mul_comm]
    rfl
  rw [← hrew]
  exact hzero_F

/-- **End-to-End Whole-Quotient Large-Prime Invariant Vanishing via Maximal-Minor Persistence
(ZERO Abstract `hinv_implies_mat`!):**
Chains `exists_rectangular_action_matrix_of_no_M_inv` → `exists_nonzero_maximal_minor_of_injective_rat`
→ `invariant_vec_implies_reduced_matrix_eq_zero` → `mod_prime_ker_eq_zero_of_minor_ne_zero`! -/
theorem invariant_mod_prime_vanishes_of_no_M_inv
    {n r D_Br : ℕ}
    (M_complex : Set (Matrix.GeneralLinearGroup (Fin n) ℂ))
    (Gamma : ∀ (ℓ : ℕ) [Fact ℓ.Prime], Subgroup (Matrix.GeneralLinearGroup (Fin n) ℤ_[ℓ]))
    (actPoly : Fin r → Fin r → MvPolynomial (MatInvVar n) ℤ)
    (hactPoly_deg : ∀ i j, (actPoly i j).totalDegree ≤ D_Br)
    (hNo_M_inv :
      ∀ w : Fin r → ℂ,
        (∀ g ∈ M_complex, ∀ i : Fin r,
          Finset.univ.sum (fun j : Fin r =>
            evalGL (MvPolynomial.map (Int.castRingHom ℂ) (actPoly i j)) g * w j) = 0) →
        w = 0)
    (L_D : ℕ)
    (hRes : ∀ (ℓ : ℕ) [Fact ℓ.Prime], L_D ≤ ℓ →
      HasResidualEquationsAt M_complex (reducedImage (Gamma ℓ)) D_Br) :
    ∃ L_bound : ℕ, ∀ (ℓ : ℕ) [Fact ℓ.Prime], L_bound ≤ ℓ →
      ∀ v : Fin r → ZMod ℓ,
        (∀ (i : Fin r), ∀ g ∈ reducedImage (Gamma ℓ),
          evalGL (Finset.univ.sum fun j : Fin r =>
            MvPolynomial.C (v j) * redMatInvPoly ℓ (actPoly i j)) g = 0) →
        v = 0 := by
  obtain ⟨m, coordProj, hcoord_van, hinj⟩ :=
    exists_rectangular_action_matrix_of_no_M_inv M_complex actPoly hactPoly_deg hNo_M_inv
  let M_rect : Matrix (Fin (r * m)) (Fin r) ℤ :=
    Matrix.of fun p j => coordProj (finProdFinEquiv.symm p).2 (actPoly (finProdFinEquiv.symm p).1 j)
  exact invariant_mod_prime_vanishes_of_residual_equations M_complex Gamma M_rect hinj L_D hRes
    (fun ℓ _ v => ∀ (i : Fin r), ∀ g ∈ reducedImage (Gamma ℓ),
      evalGL (Finset.univ.sum fun j : Fin r =>
        MvPolynomial.C (v j) * redMatInvPoly ℓ (actPoly i j)) g = 0)
    (fun ℓ _ _ hResℓ v hv =>
      invariant_vec_implies_reduced_matrix_eq_zero M_complex (Gamma ℓ) actPoly hactPoly_deg
        coordProj hcoord_van hResℓ v hv)

/-- **Whole-Quotient `(L / ℓ L)^{Γ_ℓ} = 0` Theorem on `GeometricBrauerInputC97` (`v1` line 2604):**
Proves vanishing for **EVERY** reduced quotient vector `w : Fin br.transcRank → ZMod ℓ` whose
projected twisted displacement `P_mod *ᵥ (twistedAmbientActionMod t τ g (S_mod *ᵥ w) - S_mod *ᵥ w)`
vanishes for all `g ∈ reducedImage (fg.GammaGeneric ℓ)` — WITHOUT assuming `w` comes via the Kummer
injection `φ`, WITHOUT requiring a fixed ambient lift, and WITHOUT adding `hinv_implies_mat` to
`GeometricBrauerInputC97`! Also derives `BrGeom[ℓ]^{GalK'} = 0` as a direct corollary. -/
theorem transcendental_quotient_mod_prime_invariants_eq_zero
    {n : ℕ}
    (fg : FinitelyGeneratedSpecializationInputFromSharedModel n)
    (br : GeometricBrauerInputC97 n fg.specialRes.model.M_complex fg.GammaGeneric) :
    letI := br.instAddCommGroup
    letI := br.instGroupGalK'
    letI := br.instDistribMulActionK'
    ∃ L_all : ℕ, ∀ (ℓ : ℕ) [Fact ℓ.Prime], L_all ≤ ℓ →
      let P_mod : Matrix (Fin br.transcRank) (Fin n) (ZMod ℓ) :=
        br.P_quot.map (Int.castRingHom (ZMod ℓ))
      let S_mod : Matrix (Fin n) (Fin br.transcRank) (ZMod ℓ) :=
        br.S_sec.map (Int.castRingHom (ZMod ℓ))
      (∀ w : Fin br.transcRank → ZMod ℓ,
        (∀ g ∈ reducedImage (fg.GammaGeneric ℓ),
          P_mod.mulVec (twistedAmbientActionMod br.t_tate br.τ_tate g (S_mod.mulVec w) -
            S_mod.mulVec w) = 0) →
        w = 0) ∧
      (∀ b : br.BrGeom, ℓ • b = 0 → (∀ g : br.GalK', g • b = b) → b = 0) := by
  let _ := br.instAddCommGroup
  let _ := br.instGroupGalK'
  let _ := br.instDistribMulActionK'
  let actPoly := twistedQuotActPoly br.P_quot br.S_sec br.t_tate br.τ_tate
  have hactPoly_deg : ∀ i j, (actPoly i j).totalDegree ≤ 2 :=
    twistedQuotActPoly_totalDegree_le_two br.P_quot br.S_sec br.t_tate br.τ_tate
  have hKerP_stable :
      ∀ g ∈ fg.specialRes.model.M_complex,
        ∀ v ∈ LinearMap.ker (Matrix.toLin' (br.P_quot.map (Int.castRingHom ℂ))),
          twistedAmbientAction br.t_tate br.τ_tate g v ∈
            LinearMap.ker (Matrix.toLin' (br.P_quot.map (Int.castRingHom ℂ))) := fun g hg v hv => by
    rw [(br.hLefschetz v).mp hv g hg]
    exact hv
  have hNo_M_inv :
      ∀ w : Fin br.transcRank → ℂ,
        (∀ g ∈ fg.specialRes.model.M_complex, ∀ i : Fin br.transcRank,
          Finset.univ.sum (fun j : Fin br.transcRank =>
            evalGL (MvPolynomial.map (Int.castRingHom ℂ) (actPoly i j)) g * w j) = 0) →
        w = 0 :=
    twistedQuotient_no_M_inv fg.specialRes.model.M_complex br.P_quot br.S_sec br.hPS
      br.t_tate br.τ_tate hKerP_stable br.W_transc br.hCompl br.hW_stable br.hLefschetz
  obtain ⟨L_D, hLD⟩ := thm_1_1_2_c97 fg.toC97 2
  obtain ⟨L_minor, hL_minor⟩ :=
    invariant_mod_prime_vanishes_of_no_M_inv fg.specialRes.model.M_complex fg.GammaGeneric
      actPoly hactPoly_deg hNo_M_inv L_D hLD
  refine ⟨max br.L_Br L_minor, fun ℓ _ hℓ => ?_⟩
  have hℓ_Br : br.L_Br ≤ ℓ := le_trans (le_max_left _ _) hℓ
  have hℓ_minor : L_minor ≤ ℓ := le_trans (le_max_right _ _) hℓ
  let P_mod : Matrix (Fin br.transcRank) (Fin n) (ZMod ℓ) :=
    br.P_quot.map (Int.castRingHom (ZMod ℓ))
  let S_mod : Matrix (Fin n) (Fin br.transcRank) (ZMod ℓ) :=
    br.S_sec.map (Int.castRingHom (ZMod ℓ))
  have hPS_mod : P_mod * S_mod = 1 := by
    ext i j
    have hij := congrArg (Int.castRingHom (ZMod ℓ)) (congrFun (congrFun br.hPS i) j)
    rw [Matrix.mul_apply, map_sum] at hij
    rw [Matrix.mul_apply]
    have h1 : (Finset.univ.sum fun k : Fin n => P_mod i k * S_mod k j) =
        Finset.univ.sum fun k : Fin n => (Int.castRingHom (ZMod ℓ)) (br.P_quot i k * br.S_sec k j) :=
      Finset.sum_congr rfl fun k _ => by simp [P_mod, S_mod, map_mul]
    rw [h1, hij]
    by_cases h : i = j
    · subst h; simp [Matrix.one_apply_eq]
    · simp [Matrix.one_apply_ne h]
  have hPS_vec : ∀ w : Fin br.transcRank → ZMod ℓ, P_mod.mulVec (S_mod.mulVec w) = w := fun w => by
    rw [Matrix.mulVec_mulVec, hPS_mod, Matrix.one_mulVec]
  have heval_eq : ∀ (w : Fin br.transcRank → ZMod ℓ)
      (g : Matrix.GeneralLinearGroup (Fin n) (ZMod ℓ)), g ∈ reducedImage (fg.GammaGeneric ℓ) →
      ∀ i : Fin br.transcRank,
        evalGL (Finset.univ.sum fun j : Fin br.transcRank =>
          MvPolynomial.C (w j) * redMatInvPoly ℓ (actPoly i j)) g =
        (P_mod.mulVec (twistedAmbientActionMod br.t_tate br.τ_tate g (S_mod.mulVec w) -
          S_mod.mulVec w)) i := by
    intro w g hg i
    have hB_zero : ∀ k : Fin n,
        evalGL (redMatInvPoly ℓ (twistedQuotKernelPoly br.P_quot br.S_sec br.t_tate br.τ_tate i k)) g = 0 :=
      fun k =>
        (fg.toC97.hGeneric_integral_vanish ℓ 2
          (twistedQuotKernelPoly br.P_quot br.S_sec br.t_tate br.τ_tate i k)
          (twistedQuotKernelPoly_mem_integralRelations fg.specialRes.model.M_complex br.P_quot
            br.S_sec br.hPS br.t_tate br.τ_tate hKerP_stable i k)).2 g hg
    have heval := evalGL_red_twistedQuotActPoly_eq_mod br.P_quot br.S_sec br.t_tate br.τ_tate
      g i hB_zero (S_mod.mulVec w)
    have hrew : ∀ j : Fin br.transcRank,
        (br.P_quot.map (Int.castRingHom (ZMod ℓ))).mulVec (S_mod.mulVec w) j = w j :=
      fun j => congrFun (hPS_vec w) j
    have hsum : (Finset.univ.sum fun j : Fin br.transcRank =>
        MvPolynomial.C (w j) * redMatInvPoly ℓ (actPoly i j)) =
        Finset.univ.sum fun j : Fin br.transcRank =>
          MvPolynomial.C ((br.P_quot.map (Int.castRingHom (ZMod ℓ))).mulVec (S_mod.mulVec w) j) *
            redMatInvPoly ℓ (twistedQuotActPoly br.P_quot br.S_sec br.t_tate br.τ_tate i j) :=
      Finset.sum_congr rfl fun j _ => by rw [hrew j]
    rw [hsum]
    exact heval
  have hWholeQuot : ∀ w : Fin br.transcRank → ZMod ℓ,
      (∀ g ∈ reducedImage (fg.GammaGeneric ℓ),
        P_mod.mulVec (twistedAmbientActionMod br.t_tate br.τ_tate g (S_mod.mulVec w) -
          S_mod.mulVec w) = 0) →
      w = 0 := by
    intro w hw
    refine hL_minor ℓ hℓ_minor w (fun i g hg => ?_)
    rw [heval_eq w g hg i, hw g hg]
    rfl
  refine ⟨hWholeQuot, ?_⟩
  -- Actual dependence: feed the Kummer-injected torsion vectors directly into `hWholeQuot`!
  intro b hb_tor hb_inv
  let br' := br.toGeometricBrauerInput fg.toC97.hGeneric_integral_vanish
  obtain ⟨φ, hφ_inj, hφ_van⟩ := br'.hKummer_inject ℓ hℓ_Br
  let bSub : { x : br.BrGeom // ℓ • x = 0 ∧ ∀ g : br.GalK', g • x = x } := ⟨b, hb_tor, hb_inv⟩
  let bZero : { x : br.BrGeom // ℓ • x = 0 ∧ ∀ g : br.GalK', g • x = x } :=
    ⟨0, smul_zero _, fun g => smul_zero g⟩
  have hφ_quot_inv : ∀ x : { x : br.BrGeom // ℓ • x = 0 ∧ ∀ g : br.GalK', g • x = x },
      ∀ g ∈ reducedImage (fg.GammaGeneric ℓ),
        P_mod.mulVec (twistedAmbientActionMod br.t_tate br.τ_tate g (S_mod.mulVec (φ x)) -
          S_mod.mulVec (φ x)) = 0 := fun x g hg => by
    ext i
    rw [← heval_eq (φ x) g hg i]
    exact hφ_van x i g hg
  have hb_zero : φ bSub = 0 := hWholeQuot (φ bSub) (hφ_quot_inv bSub)
  have h0_zero : φ bZero = 0 := hWholeQuot (φ bZero) (hφ_quot_inv bZero)
  exact congrArg Subtype.val (hφ_inj (hb_zero.trans h0_zero.symm))

/-- **Steps 2–4 of Theorem 1.2(1) (Small-Prime König + Prime-Power Bézout Splitting + Descent to
Original `GalK`):**
Given large-prime vanishing `hlarge_ell` above `L_all` and König finiteness of every `ℓ`-primary
`GalK'`-invariant subgroup, derives `Finite { b : br.BrGeom // ∀ g : br.GalK, g • b = b }`. -/
theorem finite_galK_invariants_of_large_prime_vanishing
    {n : ℕ}
    {M_complex : Set (Matrix.GeneralLinearGroup (Fin n) ℂ)}
    {Gamma : ∀ (ℓ : ℕ) [Fact ℓ.Prime], Subgroup (Matrix.GeneralLinearGroup (Fin n) ℤ_[ℓ])}
    (br : GeometricBrauerInputC97 n M_complex Gamma)
    (L_all : ℕ)
    (hlarge_ell :
      letI := br.instAddCommGroup
      letI := br.instGroupGalK'
      letI := br.instDistribMulActionK'
      ∀ (ℓ : ℕ), Nat.Prime ℓ → L_all ≤ ℓ →
        ∀ b : br.BrGeom, ℓ • b = 0 → (∀ g : br.GalK', g • b = b) → b = 0)
    (hKonig :
      letI := br.instAddCommGroup
      letI := br.instGroupGalK'
      letI := br.instDistribMulActionK'
      ∀ ℓ : ℕ, Nat.Prime ℓ →
        Finite { b : br.BrGeom // (∃ a : ℕ, (ℓ ^ a) • b = 0) ∧ ∀ g : br.GalK', g • b = b }) :
    letI := br.instAddCommGroup
    letI := br.instGroupGalK
    letI := br.instDistribMulActionK
    Finite { b : br.BrGeom // ∀ g : br.GalK, g • b = b } := by
  classical
  let _ := br.instAddCommGroup
  let _ := br.instGroupGalK
  let _ := br.instDistribMulActionK
  let _ := br.instGroupGalK'
  let _ := br.instDistribMulActionK'
  have hsmall_kill : ∀ (m : ℕ) (b : br.BrGeom), 0 < m → m • b = 0 →
      (∀ g : br.GalK', g • b = b) →
      (∀ p ∈ m.primeFactors, L_all ≤ p) → b = 0 := by
    intro m
    induction m using Nat.strong_induction_on with
    | h m ih =>
      intro b hm_pos hb hinv hbig
      by_cases hm1 : m = 1
      · subst hm1; simpa using hb
      · obtain ⟨p, hp_prime, hp_dvd⟩ := Nat.exists_prime_and_dvd hm1
        have hp_mem : p ∈ m.primeFactors := Nat.mem_primeFactors.mpr ⟨hp_prime, hp_dvd, hm_pos.ne'⟩
        have hp_big : L_all ≤ p := hbig p hp_mem
        obtain ⟨q, hq⟩ := hp_dvd
        have hq_pos : 0 < q := by
          by_contra h0; have : q = 0 := Nat.eq_zero_of_not_pos h0; subst this; simp at hq; omega
        have hq_lt : q < m := by rw [hq]; exact lt_mul_of_one_lt_left hq_pos hp_prime.one_lt
        have hqb_tor : p • (q • b) = 0 := by rw [← mul_nsmul', ← hq]; exact hb
        have hqb_inv : ∀ g : br.GalK', g • (q • b) = q • b := fun g => by rw [smul_comm, hinv g]
        have hqb_zero : q • b = 0 := hlarge_ell p hp_prime hp_big _ hqb_tor hqb_inv
        refine ih q hq_lt b hq_pos hqb_zero hinv (fun r hr => hbig r ?_)
        have hr' := Nat.mem_primeFactors.mp hr
        exact Nat.mem_primeFactors.mpr ⟨hr'.1, hr'.2.1.trans (hq ▸ dvd_mul_left q p), hm_pos.ne'⟩
  let SmallPrime := { p : Fin L_all // Nat.Prime p.1 }
  let PrimGrp : SmallPrime → Type := fun p =>
    { b : br.BrGeom // (∃ a : ℕ, (p.1.1 ^ a) • b = 0) ∧ ∀ g : br.GalK', g • b = b }
  have : ∀ p : SmallPrime, Finite (PrimGrp p) := fun p => hKonig p.1.1 p.2
  have : Finite (∀ p : SmallPrime, PrimGrp p) := inferInstance
  let sumMap : (∀ p : SmallPrime, PrimGrp p) → { b : br.BrGeom // ∀ g : br.GalK', g • b = b } :=
    fun f => ⟨Finset.univ.sum (fun p : SmallPrime => (f p).1), fun g => by
      rw [Finset.smul_sum]
      refine Finset.sum_congr rfl (fun p _ => (f p).2.2 g)⟩
  have hsum_surj : Function.Surjective sumMap := by
    rintro ⟨b, hb_inv⟩
    obtain ⟨m, hm_pos, hm_kill⟩ := br.hTorsion b
    have hsplit_aux : ∀ (S : Finset SmallPrime) (e : SmallPrime → ℕ) (m_big : ℕ) (x : br.BrGeom),
        0 < m_big → (∀ r ∈ m_big.primeFactors, L_all ≤ r) →
        (∀ g : br.GalK', g • x = x) →
        ((S.prod (fun p => p.1.1 ^ e p) * m_big) • x = 0) →
        ∃ f : SmallPrime → br.BrGeom,
          (∀ p, p ∉ S → f p = 0) ∧
          (∀ p ∈ S, (p.1.1 ^ e p) • f p = 0 ∧ ∀ g : br.GalK', g • f p = f p) ∧
          x = S.sum f := by
      intro S
      induction S using Finset.induction_on with
      | empty =>
        intro e m_big x hm_big_pos hbig hx_inv hx_kill
        simp only [Finset.prod_empty, one_mul] at hx_kill
        have hx0 : x = 0 := hsmall_kill m_big x hm_big_pos hx_kill hx_inv hbig
        exact ⟨fun _ => 0, fun _ _ => rfl, fun _ h => (Finset.notMem_empty _ h).elim, by simp [hx0]⟩
      | insert a s ha ih =>
        intro e m_big x hm_big_pos hbig hx_inv hx_kill
        rw [Finset.prod_insert ha, mul_assoc] at hx_kill
        let A := a.1.1 ^ e a
        let B := s.prod (fun p => p.1.1 ^ e p) * m_big
        have hcop : Nat.Coprime A B := by
          refine Nat.Coprime.mul_right ?_ ?_
          · refine Nat.Coprime.prod_right (fun p hp => ?_)
            have hne : a.1.1 ≠ p.1.1 := fun heq => ha (by
              have : a = p := Subtype.ext (Fin.ext heq); rwa [this])
            exact ((Nat.coprime_primes a.2 p.2).mpr hne).pow _ _
          · refine Nat.Coprime.pow_left _ ?_
            rw [Nat.Prime.coprime_iff_not_dvd a.2]
            intro hdvd
            have := hbig a.1.1 (Nat.mem_primeFactors.mpr ⟨a.2, hdvd, hm_big_pos.ne'⟩)
            omega
        have hbez := Nat.gcd_eq_gcd_ab A B
        rw [hcop.gcd_eq_one] at hbez
        let u : ℤ := Nat.gcdA A B
        let v : ℤ := Nat.gcdB A B
        let x_a : br.BrGeom := (v * (B : ℤ)) • x
        let x_s : br.BrGeom := (u * (A : ℤ)) • x
        have hx_sum : x = x_a + x_s := by
          have h1 : (1 : ℤ) = v * (B : ℤ) + u * (A : ℤ) := by
            have hbez' : (1 : ℤ) = (A : ℤ) * u + (B : ℤ) * v := by simpa using hbez
            linarith
          calc x = (1 : ℤ) • x := (one_zsmul x).symm
            _ = (v * (B : ℤ) + u * (A : ℤ)) • x := by rw [h1]
            _ = x_a + x_s := add_zsmul x _ _
        have hxa_kill : A • x_a = 0 := by
          have h1 : A • x_a = (v * ((A * B : ℕ) : ℤ)) • x := by
            rw [← natCast_zsmul, ← mul_zsmul]
            congr 1; push_cast; ring
          rw [h1, mul_zsmul, natCast_zsmul, hx_kill, zsmul_zero]
        have hxs_kill : B • x_s = 0 := by
          have h1 : B • x_s = (u * ((A * B : ℕ) : ℤ)) • x := by
            rw [← natCast_zsmul, ← mul_zsmul]
            congr 1; push_cast; ring
          rw [h1, mul_zsmul, natCast_zsmul, hx_kill, zsmul_zero]
        have hxa_inv : ∀ g : br.GalK', g • x_a = x_a := fun g => by simp only [x_a, smul_comm, hx_inv g]
        have hxs_inv : ∀ g : br.GalK', g • x_s = x_s := fun g => by simp only [x_s, smul_comm, hx_inv g]
        obtain ⟨f, hf_out, hf_in, hxs_eq⟩ := ih e m_big x_s hm_big_pos hbig hxs_inv hxs_kill
        refine ⟨Function.update f a x_a, ?_, ?_, ?_⟩
        · intro p hp
          have hpa : p ≠ a := fun h => hp (h ▸ Finset.mem_insert_self a s)
          have hps : p ∉ s := fun h => hp (Finset.mem_insert_of_mem h)
          rw [Function.update_of_ne hpa]; exact hf_out p hps
        · intro p hp
          rcases Finset.mem_insert.mp hp with rfl | hps
          · rw [Function.update_self]; exact ⟨hxa_kill, hxa_inv⟩
          · have hpa : p ≠ a := fun h => ha (h ▸ hps)
            rw [Function.update_of_ne hpa]; exact hf_in p hps
        · rw [Finset.sum_insert ha, Function.update_self, hx_sum]
          congr 1; rw [hxs_eq]
          refine Finset.sum_congr rfl (fun p hp => ?_)
          have hpa : p ≠ a := fun h => ha (h ▸ hp)
          rw [Function.update_of_ne hpa]
    let P_small := Finset.univ.prod (fun p : SmallPrime => p.1.1 ^ m.factorization p.1.1)
    have hP_dvd : P_small ∣ m := by
      have hgen : ∀ T : Finset SmallPrime, (T.prod (fun p => p.1.1 ^ m.factorization p.1.1)) ∣ m := by
        intro T
        induction T using Finset.induction_on with
        | empty => simp
        | insert a s ha ih =>
          rw [Finset.prod_insert ha]
          have hcop : Nat.Coprime (a.1.1 ^ m.factorization a.1.1)
              (s.prod (fun p => p.1.1 ^ m.factorization p.1.1)) := by
            refine Nat.Coprime.prod_right (fun p hp => ?_)
            have hne : a.1.1 ≠ p.1.1 := fun heq => ha (by
              have : a = p := Subtype.ext (Fin.ext heq); rwa [this])
            exact ((Nat.coprime_primes a.2 p.2).mpr hne).pow _ _
          exact hcop.mul_dvd_of_dvd_of_dvd (Nat.ordProj_dvd m a.1.1) ih
      exact hgen Finset.univ
    let m_big := m / P_small
    have hm_eq : P_small * m_big = m := Nat.mul_div_cancel' hP_dvd
    have hm_big_pos : 0 < m_big := by
      by_contra h0; have : m_big = 0 := Nat.eq_zero_of_not_pos h0; rw [this, mul_zero] at hm_eq; omega
    have hm_big_primes : ∀ r ∈ m_big.primeFactors, L_all ≤ r := by
      intro r hr
      have hr' := Nat.mem_primeFactors.mp hr
      by_contra hlt
      have hr_lt : r < L_all := Nat.lt_of_not_le hlt
      let rp : SmallPrime := ⟨⟨r, hr_lt⟩, hr'.1⟩
      have hdvd_P : r ^ m.factorization r ∣ P_small :=
        Finset.dvd_prod_of_mem (fun p : SmallPrime => p.1.1 ^ m.factorization p.1.1) (Finset.mem_univ rp)
      have hdvd_mul : r ^ (m.factorization r + 1) ∣ m := by
        have h1 : r ^ (m.factorization r + 1) ∣ P_small * m_big := by
          rw [pow_succ]; exact mul_dvd_mul hdvd_P hr'.2.1
        rwa [hm_eq] at h1
      have hle := (hr'.1.pow_dvd_iff_le_factorization hm_pos.ne').mp hdvd_mul
      omega
    obtain ⟨f, _, hf_in, hb_eq⟩ := hsplit_aux Finset.univ (fun p => m.factorization p.1.1)
      m_big b hm_big_pos hm_big_primes hb_inv (by rw [hm_eq]; exact hm_kill)
    refine ⟨fun p => ⟨f p, ⟨m.factorization p.1.1, (hf_in p (Finset.mem_univ p)).1⟩,
      (hf_in p (Finset.mem_univ p)).2⟩, Subtype.ext hb_eq.symm⟩
  have : Finite { b : br.BrGeom // ∀ g : br.GalK', g • b = b } :=
    Finite.of_surjective sumMap hsum_surj
  let descMap : { b : br.BrGeom // ∀ g : br.GalK, g • b = b } →
      { b : br.BrGeom // ∀ g : br.GalK', g • b = b } :=
    fun x => ⟨x.1, fun g => by rw [br.hresGal_compat g x.1]; exact x.2 (br.resGal g)⟩
  have hdesc_inj : Function.Injective descMap := fun _ _ h => Subtype.ext (congrArg (fun t => t.1) h)
  exact Finite.of_injective descMap hdesc_inj

/-- **Mapped Theorem 1.2(1) via Unified Whole-Quotient Maximal-Minor Chain (`v1` lines 2592--2624):**
Replaces Step 1 of `Proofs.thm_1_2_1_proof` with `transcendental_quotient_mod_prime_invariants_eq_zero`
(feeding Kummer-injected torsion classes directly into the whole-quotient vanishing theorem),
then applies König inverse-limit finiteness, prime-power Bézout splitting, and descent to the
original field `K`. Exports BOTH `Finite (BrGeom)^{GalK}` AND whole-quotient `(L / ℓ L)^{Γ_ℓ} = 0`! -/
theorem thm_1_2_1_via_whole_quotient_minor
    {n : ℕ}
    (fg : FinitelyGeneratedSpecializationInputFromSharedModel n)
    (br : GeometricBrauerInputC97 n fg.specialRes.model.M_complex fg.GammaGeneric) :
    letI := br.instAddCommGroup
    letI := br.instGroupGalK
    letI := br.instDistribMulActionK
    Finite { b : br.BrGeom // ∀ g : br.GalK, g • b = b } ∧
    ∃ L_all : ℕ, ∀ (ℓ : ℕ) [Fact ℓ.Prime], L_all ≤ ℓ →
      let P_mod : Matrix (Fin br.transcRank) (Fin n) (ZMod ℓ) :=
        br.P_quot.map (Int.castRingHom (ZMod ℓ))
      let S_mod : Matrix (Fin n) (Fin br.transcRank) (ZMod ℓ) :=
        br.S_sec.map (Int.castRingHom (ZMod ℓ))
      ∀ w : Fin br.transcRank → ZMod ℓ,
        (∀ g ∈ reducedImage (fg.GammaGeneric ℓ),
          P_mod.mulVec (twistedAmbientActionMod br.t_tate br.τ_tate g (S_mod.mulVec w) -
            S_mod.mulVec w) = 0) →
        w = 0 := by
  let _ := br.instAddCommGroup
  let _ := br.instGroupGalK
  let _ := br.instDistribMulActionK
  let _ := br.instGroupGalK'
  let _ := br.instDistribMulActionK'
  obtain ⟨L_all, hL_all⟩ := transcendental_quotient_mod_prime_invariants_eq_zero fg br
  let br' := br.toGeometricBrauerInput fg.toC97.hGeneric_integral_vanish
  have hKonig : ∀ ℓ : ℕ, Nat.Prime ℓ →
      Finite { b : br.BrGeom // (∃ a : ℕ, (ℓ ^ a) • b = 0) ∧ ∀ g : br.GalK', g • b = b } :=
    fun ℓ hℓ =>
      have : Fact ℓ.Prime := ⟨hℓ⟩
      konig_inverse_limit_torsion (fun a ha => br'.hFinite_torsion ℓ a hℓ ha)
        (br'.hNo_tate_inv ℓ hℓ)
  have hFin : Finite { b : br.BrGeom // ∀ g : br.GalK, g • b = b } :=
    finite_galK_invariants_of_large_prime_vanishing br L_all
      (fun ℓ hℓp hℓ =>
        have : Fact ℓ.Prime := ⟨hℓp⟩
        (hL_all ℓ hℓ).2)
      hKonig
  exact ⟨hFin, L_all, fun ℓ _ hℓ => (hL_all ℓ hℓ).1⟩

/-- **Mapped Theorem 1.2(2) Aligned with `thm_1_2_1_via_whole_quotient_minor`:**
Passes `(thm_1_2_1_via_whole_quotient_minor fg br).1` directly into `Proofs.thm_1_2_2_proof`
alongside the proved `AlgebraicGeometry.Scheme` Stein base record `ar`. -/
theorem thm_1_2_2_via_whole_quotient_minor
    {n : ℕ}
    (fg : FinitelyGeneratedSpecializationInputFromSharedModel n)
    (br : GeometricBrauerInputC97 n fg.specialRes.model.M_complex fg.GammaGeneric)
    (ar : ArithmeticBrauerSchemeInput)
    (hGeom_inj :
      letI := br.instAddCommGroup
      letI := br.instGroupGalK
      letI := br.instDistribMulActionK
      ∃ ι : ar.BrGeomInvY → { b : br.BrGeom // ∀ g : br.GalK, g • b = b },
        Function.Injective ι) :
    Finite ar.BrX := by
  let ar' := ar.toArithmeticBrauerFromAlterationInput
  let _ := ar'.instAddCommGroupX
  exact Proofs.thm_1_2_2_proof fg.toC97.toFG
    (br.toGeometricBrauerInput fg.toC97.hGeneric_integral_vanish)
    ar'.toArithmeticBrauerInput
    (thm_1_2_1_via_whole_quotient_minor fg br).1 hGeom_inj
    (finite_d_torsion_of_prime_torsion ar'.hQin_prop_2_2 ar'.halterationDeg_pos)

/-- **Mapped Theorem 1.1 (Combined) Outer Wrapper with §7.1 Further-Extension Persistence &
Quantified §2 Conditional Pro-`2` Congruence-Mod-`4` Frattini Implication:**
Preserves the exact `Theorem11GaloisFieldExtensionInput n` interface unchanged (zero extra
hypotheses), and strengthens the combined conclusion on the single common finite Galois field
`K' = commonExtField inp.compQuot inp.hcompQuot_cont` with:
1. Fixed-extension local-index persistence `≤ B * d_ext` for every finite `L ≥ K'` with exact
   Galois degree identity `d_ext := Module.finrank K' (IntermediateField.extendScalars hK'L) =
   (L.fixingSubgroup.subgroupOf K'.fixingSubgroup).index` (`v1:2521--2523`, via
   `local_index_persist_under_further_ext`),
2. Pointwise same-prime residual-equation transfer from any `L ≥ K'` to `K'` at the exact same
   `(D, ℓ)`, preserving caller-supplied degree-dependent cutoffs `T(D)` (`v1:2524--2529`, via
   `hasResidualEquationsAt_of_further_ext_pointwise`),
3. Quantified §2 augmented dyadic Frattini equality at the same closed point `inp.ι_s` at `k`
   BEFORE Tate projection & BEFORE `k'/k`, plus projected `2`-adic Zariski closure equality at `k'`
   under explicit `[IsGalois inp.k inp.kbar]`, `[FiniteDimensional inp.k inp.k']`, containment,
   generic density, and irreducibility of `M` (`v1:177--196`, via `special_and_generic_same_dyadic_at_k`),
4. Connected rational closure at `2` unchanged under any further finite extension `L ≥ K'`
   (`v1:167--175, 2527--2529`, via `connected_closure_at_two_unchanged_under_further_ext`). -/
theorem thm_1_1_combined_with_further_ext_and_dyadic_frattini
    {n : ℕ} (inp : Theorem11GaloisFieldExtensionInput n) :
    letI := inp.instFieldK
    letI := inp.instFieldKbar
    letI := inp.instAlgebraKKbar
    letI := inp.instGroupCompQ
    letI := inp.instTopCompQ
    letI := inp.instDiscreteCompQ
    letI := inp.instFieldk
    letI := inp.instFieldkbar
    letI := inp.instAlgebrakkbar
    letI := inp.instGroupPi1
    ∃ K' : IntermediateField inp.K inp.Kbar,
      K' = commonExtField inp.compQuot inp.hcompQuot_cont ∧
      FiniteDimensional inp.K K' ∧
      IsGalois inp.K K' ∧
      (∃ B : ℕ,
        (∀ (ℓ : ℕ) [Fact ℓ.Prime],
          restrictedProjImage inp.ρ_aug K' ℓ ≤ inp.specialRes.model.M_padic ℓ ∧
          ((restrictedProjImage inp.ρ_aug K' ℓ).subgroupOf
            (inp.specialRes.model.M_padic ℓ)).FiniteIndex ∧
          0 < ((restrictedProjImage inp.ρ_aug K' ℓ).subgroupOf
            (inp.specialRes.model.M_padic ℓ)).index ∧
          ((restrictedProjImage inp.ρ_aug K' ℓ).subgroupOf
            (inp.specialRes.model.M_padic ℓ)).index ≤ B) ∧
        (∀ (L : IntermediateField inp.K inp.Kbar) [FiniteDimensional inp.K L] (hK'L : K' ≤ L),
          let d_ext : ℕ := Module.finrank K' (IntermediateField.extendScalars hK'L)
          0 < d_ext ∧
          (L.fixingSubgroup.subgroupOf K'.fixingSubgroup).index = d_ext ∧
          ∀ (ℓ : ℕ) [Fact ℓ.Prime],
            restrictedProjImage inp.ρ_aug L ℓ ≤ inp.specialRes.model.M_padic ℓ ∧
            ((restrictedProjImage inp.ρ_aug L ℓ).subgroupOf
              (inp.specialRes.model.M_padic ℓ)).FiniteIndex ∧
            0 < ((restrictedProjImage inp.ρ_aug L ℓ).subgroupOf
              (inp.specialRes.model.M_padic ℓ)).index ∧
            ((restrictedProjImage inp.ρ_aug L ℓ).subgroupOf
              (inp.specialRes.model.M_padic ℓ)).index ≤ B * d_ext)) ∧
      ((∀ D : ℕ, ∃ L_D : ℕ, ∀ (ℓ : ℕ) [Fact ℓ.Prime], L_D ≤ ℓ →
        HasResidualEquationsAt inp.specialRes.model.M_complex
          (reducedImage (restrictedProjImage inp.ρ_aug K' ℓ)) D) ∧
       (∀ (D : ℕ) (L : IntermediateField inp.K inp.Kbar), K' ≤ L →
        ∀ (ℓ : ℕ) [Fact ℓ.Prime],
          HasResidualEquationsAt inp.specialRes.model.M_complex
            (reducedImage (restrictedProjImage inp.ρ_aug L ℓ)) D →
          HasResidualEquationsAt inp.specialRes.model.M_complex
            (reducedImage (restrictedProjImage inp.ρ_aug K' ℓ)) D)) ∧
      (∃ L_ss : ℕ, ∀ (ℓ : ℕ) [Fact ℓ.Prime], L_ss ≤ ℓ →
        IsSemisimpleRing
          (matrixSpanSubalgebra (reducedImage (restrictedProjImage inp.ρ_aug K' ℓ))) ∧
        IsSemisimpleModule
          (matrixSpanSubalgebra (reducedImage (restrictedProjImage inp.ρ_aug K' ℓ)))
          (Fin n → ZMod ℓ)) ∧
      (∀ (ρ_aug_pi1_2 : inp.Pi1 →* (Matrix.GeneralLinearGroup (Fin n) ℤ_[2] × ℤ_[2]ˣ)),
        (∀ σ : (commonExtField inp.compQuot inp.hcompQuot_cont).fixingSubgroup,
          inp.ρ_aug 2 σ.1 = ρ_aug_pi1_2 (inp.η_gen σ)) →
        IsClosed { p : Matrix (Fin n) (Fin n) ℤ_[2] × ℤ_[2] |
          ∃ g ∈ (ρ_aug_pi1_2.comp inp.ι_s).range, (g.1.val, g.2.val) = p } →
        (∀ c ∈ restrictedAugImage inp.ρ_aug K' 2,
          ∃ h ∈ (ρ_aug_pi1_2.comp inp.ι_s).range,
            h⁻¹ * c ∈ dyadicFrattiniSubgroup (restrictedAugImage inp.ρ_aug K' 2)) →
        (ρ_aug_pi1_2.comp inp.ι_s).range = restrictedAugImage inp.ρ_aug K' 2 ∧
        (ρ_aug_pi1_2.comp inp.ι_s).range.map (projOffTate ℤ_[2]) = restrictedProjImage inp.ρ_aug K' 2 ∧
        (∀ [IsGalois inp.k inp.kbar] [FiniteDimensional inp.k inp.k']
          (M : Subgroup (Matrix.GeneralLinearGroup (Fin n) ℤ_[2])),
          restrictedProjImage inp.ρ_aug K' 2 ≤ M →
          (∀ F : MvPolynomial (MatInvVar n) ℤ_[2],
            (∀ γ ∈ restrictedProjImage inp.ρ_aug K' 2, evalGL F γ = 0) →
            ∀ m ∈ M, evalGL F m = 0) →
          (∀ F₁ F₂ : MvPolynomial (MatInvVar n) ℤ_[2],
            (∀ m ∈ M, evalGL (F₁ * F₂) m = 0) →
            (∀ m ∈ M, evalGL F₁ m = 0) ∨ (∀ m ∈ M, evalGL F₂ m = 0)) →
          ∀ F : MvPolynomial (MatInvVar n) ℤ_[2],
            (∀ γ ∈ inp.specialRes.Gamma 2, evalGL F γ = 0) ↔
            (∀ γ ∈ restrictedProjImage inp.ρ_aug K' 2, evalGL F γ = 0))) ∧
      (∀ (L : IntermediateField inp.K inp.Kbar) [FiniteDimensional inp.K L], K' ≤ L →
        ∀ (M : Subgroup (Matrix.GeneralLinearGroup (Fin n) ℤ_[2])),
          restrictedProjImage inp.ρ_aug K' 2 ≤ M →
          (∀ F : MvPolynomial (MatInvVar n) ℤ_[2],
            (∀ γ ∈ restrictedProjImage inp.ρ_aug K' 2, evalGL F γ = 0) →
            ∀ m ∈ M, evalGL F m = 0) →
          (∀ F₁ F₂ : MvPolynomial (MatInvVar n) ℤ_[2],
            (∀ m ∈ M, evalGL (F₁ * F₂) m = 0) →
            (∀ m ∈ M, evalGL F₁ m = 0) ∨ (∀ m ∈ M, evalGL F₂ m = 0)) →
          ∀ F : MvPolynomial (MatInvVar n) ℤ_[2],
            (∀ γ ∈ restrictedProjImage inp.ρ_aug L 2, evalGL F γ = 0) ↔
            (∀ m ∈ M, evalGL F m = 0)) := by
  let _ := inp.instFieldK
  let _ := inp.instFieldKbar
  let _ := inp.instAlgebraKKbar
  let _ := inp.instIsGaloisKKbar
  let _ := inp.instGroupCompQ
  let _ := inp.instFiniteCompQ
  let _ := inp.instTopCompQ
  let _ := inp.instDiscreteCompQ
  let _ := inp.instFieldk
  let _ := inp.instFieldkbar
  let _ := inp.instAlgebrakkbar
  let _ := inp.instGroupPi1
  obtain ⟨K', hK'_eq, hK'_fin, hK'_gal, ⟨B, hB⟩, hPart2, hPart3⟩ :=
    thm_1_1_integral_mumford_tate_over_actual_finite_galois_field inp
  refine ⟨K', hK'_eq, hK'_fin, hK'_gal,
    ⟨B, hB, fun L _ hK'L =>
      local_index_persist_under_further_ext inp.ρ_aug inp.specialRes.model.M_padic K' L hK'L B hB⟩,
    ⟨hPart2, fun D L hK'L ℓ _ hResL =>
      hasResidualEquationsAt_of_further_ext_pointwise inp.specialRes.model inp.ρ_aug K' L hK'L D ℓ
        (hB ℓ).1 hResL⟩,
    hPart3,
    ?_,
    fun L _ hK'L M hK'M hDense hIrred =>
      connected_closure_at_two_unchanged_under_further_ext inp.ρ_aug K' L hK'L M hK'M hDense hIrred⟩
  subst hK'_eq
  intro ρ_aug_pi1_2 hfac hclos hsurj
  exact inp.special_and_generic_same_dyadic_at_k ρ_aug_pi1_2 hfac hclos hsurj

/-- **Sharpness Example (Quotient-Fixed Vector Without Any Fixed Ambient Lift):**
Over `ZMod ℓ` (`ℓ` prime), for the `2 × 2` upper-triangular unipotent matrix `g = [[1, 1], [0, 1]]`,
projection `P = [0, 1]`, section `S = [0, 1]ᵀ`, and Tate line `t = τ = e_0` (`g e_0 = e_0`):
1. The nonzero quotient class `w = ![1]` is quotient-invariant:
   `P_mod *ᵥ (twistedAmbientActionMod t τ g (S_mod *ᵥ w) - S_mod *ᵥ w) = 0`,
2. Yet EVERY ambient lift `u : Fin 2 → ZMod ℓ` with `P_mod *ᵥ u = w` has NONZERO ambient
   displacement `twistedAmbientActionMod t τ g u - u = ![1, 0] ≠ 0`! -/
theorem quotient_fixed_without_fixed_ambient_lift_witness (ℓ : ℕ) [Fact ℓ.Prime] :
    let g : Matrix.GeneralLinearGroup (Fin 2) (ZMod ℓ) :=
      { val := Matrix.of ![![1, 1], ![0, 1]]
        inv := Matrix.of ![![1, -1], ![0, 1]]
        val_inv := by
          ext i j; fin_cases i <;> fin_cases j <;>
            simp [Matrix.mul_apply, Fin.sum_univ_two]
        inv_val := by
          ext i j; fin_cases i <;> fin_cases j <;>
            simp [Matrix.mul_apply, Fin.sum_univ_two] }
    let P_mod : Matrix (Fin 1) (Fin 2) (ZMod ℓ) := ![![0, 1]]
    let S_mod : Matrix (Fin 2) (Fin 1) (ZMod ℓ) := ![![0], ![1]]
    let t_tate : Fin 2 → ℤ := ![1, 0]
    let τ_tate : Fin 2 → ℤ := ![1, 0]
    let w : Fin 1 → ZMod ℓ := ![1]
    P_mod.mulVec (twistedAmbientActionMod t_tate τ_tate g (S_mod.mulVec w) - S_mod.mulVec w) = 0 ∧
    ∀ u : Fin 2 → ZMod ℓ, P_mod.mulVec u = w →
      twistedAmbientActionMod t_tate τ_tate g u - u ≠ 0 := by
  intro g P_mod S_mod t_tate τ_tate w
  have htate1 : tateInvCharValMod t_tate τ_tate g = (1 : ZMod ℓ) := by
    simp [tateInvCharValMod, t_tate, τ_tate, g, Fin.sum_univ_two]
  refine ⟨?_, ?_⟩
  · ext i; fin_cases i
    simp [P_mod, S_mod, w, twistedAmbientActionMod, htate1, g, Matrix.mulVec, dotProduct,
      Fin.sum_univ_two]
  · intro u hu h0
    have hu1 : u 1 = 1 := by
      have := congrFun hu 0
      simpa [P_mod, w, Matrix.mulVec, dotProduct, Fin.sum_univ_two] using this
    have hdisp0 := congrFun h0 0
    simp only [Pi.sub_apply, Pi.zero_apply, twistedAmbientActionMod, htate1, one_smul, g,
      Matrix.mulVec, dotProduct, Fin.sum_univ_two, Matrix.of_apply, Matrix.cons_val_zero,
      Matrix.cons_val_one, one_mul, hu1] at hdisp0
    have h10 : (1 : ZMod ℓ) = 0 := by linear_combination hdisp0
    exact one_ne_zero h10

/-- **Positive-Rank (`n = 2, transcRank = 1`) Concrete Witness for `GeometricBrauerInputC97`:**
Inhabits `GeometricBrauerInputC97 2 signGroupSharedModel.M_complex signGroupSharedModel.M_padic`
with `transcRank = 1`, `W_transc = ℂ · e_0`, `P_quot = [1, 0]`, `S_sec = [1, 0]ᵀ`, `t_tate = τ_tate = e_1`,
`twistedQuotActPoly 0 0 = X_{0,0} Y_{1,1} - 1`, `BrGeom = ZMod 2 × ZMod 3`, `L_Br = 3`,
nontrivial `BrGeom[3] = ZMod 3` with `U = id` on `(ZMod 3)^2`, and nonzero `GalK`-invariant `(1, 0)`! -/
noncomputable def positiveRankGeometricBrauerWitness :
    GeometricBrauerInputC97 2 signGroupSharedModel.M_complex signGroupSharedModel.M_padic where
  BrGeom := ZMod 2 × ZMod 3
  instAddCommGroup := inferInstance
  GalK := Multiplicative (ZMod 2)
  instGroupGalK := inferInstance
  instDistribMulActionK :=
    { smul := fun g x => if Multiplicative.toAdd g = 0 then x else (x.1, -x.2)
      one_smul := fun x => by change (if (0 : ZMod 2) = 0 then x else (x.1, -x.2)) = x; simp
      mul_smul := fun g h x => by
        generalize ha : Multiplicative.toAdd g = a
        generalize hb : Multiplicative.toAdd h = b
        have hm : Multiplicative.toAdd (g * h) = a + b := by rw [toAdd_mul, ha, hb]
        change (if Multiplicative.toAdd (g * h) = 0 then x else (x.1, -x.2)) =
          (if Multiplicative.toAdd g = 0 then (if Multiplicative.toAdd h = 0 then x else (x.1, -x.2))
           else ((if Multiplicative.toAdd h = 0 then x else (x.1, -x.2)).1,
                 -(if Multiplicative.toAdd h = 0 then x else (x.1, -x.2)).2))
        rw [hm, ha, hb]
        have ha' : a = 0 ∨ a = 1 := by fin_cases a <;> [exact Or.inl rfl; exact Or.inr rfl]
        have hb' : b = 0 ∨ b = 1 := by fin_cases b <;> [exact Or.inl rfl; exact Or.inr rfl]
        rcases ha' with rfl | rfl <;> rcases hb' with rfl | rfl
        · simp
        · simp
        · simp
        · have h11 : (1 : ZMod 2) + 1 = 0 := by decide
          simp [h11]
      smul_zero := fun g => by
        change (if Multiplicative.toAdd g = 0 then (0 : ZMod 2 × ZMod 3) else ((0 : ZMod 2), -(0 : ZMod 3))) = 0
        by_cases h : Multiplicative.toAdd g = 0 <;> simp [h]
      smul_add := fun g x y => by
        change (if Multiplicative.toAdd g = 0 then x + y else ((x + y).1, -(x + y).2)) =
          (if Multiplicative.toAdd g = 0 then x else (x.1, -x.2)) +
          (if Multiplicative.toAdd g = 0 then y else (y.1, -y.2))
        by_cases h : Multiplicative.toAdd g = 0
        · simp [h]
        · simp [h]; ring }
  GalK' := Multiplicative (ZMod 2)
  instGroupGalK' := inferInstance
  instDistribMulActionK' :=
    { smul := fun g x => if Multiplicative.toAdd g = 0 then x else (x.1, -x.2)
      one_smul := fun x => by change (if (0 : ZMod 2) = 0 then x else (x.1, -x.2)) = x; simp
      mul_smul := fun g h x => by
        generalize ha : Multiplicative.toAdd g = a
        generalize hb : Multiplicative.toAdd h = b
        have hm : Multiplicative.toAdd (g * h) = a + b := by rw [toAdd_mul, ha, hb]
        change (if Multiplicative.toAdd (g * h) = 0 then x else (x.1, -x.2)) =
          (if Multiplicative.toAdd g = 0 then (if Multiplicative.toAdd h = 0 then x else (x.1, -x.2))
           else ((if Multiplicative.toAdd h = 0 then x else (x.1, -x.2)).1,
                 -(if Multiplicative.toAdd h = 0 then x else (x.1, -x.2)).2))
        rw [hm, ha, hb]
        have ha' : a = 0 ∨ a = 1 := by fin_cases a <;> [exact Or.inl rfl; exact Or.inr rfl]
        have hb' : b = 0 ∨ b = 1 := by fin_cases b <;> [exact Or.inl rfl; exact Or.inr rfl]
        rcases ha' with rfl | rfl <;> rcases hb' with rfl | rfl
        · simp
        · simp
        · simp
        · have h11 : (1 : ZMod 2) + 1 = 0 := by decide
          simp [h11]
      smul_zero := fun g => by
        change (if Multiplicative.toAdd g = 0 then (0 : ZMod 2 × ZMod 3) else ((0 : ZMod 2), -(0 : ZMod 3))) = 0
        by_cases h : Multiplicative.toAdd g = 0 <;> simp [h]
      smul_add := fun g x y => by
        change (if Multiplicative.toAdd g = 0 then x + y else ((x + y).1, -(x + y).2)) =
          (if Multiplicative.toAdd g = 0 then x else (x.1, -x.2)) +
          (if Multiplicative.toAdd g = 0 then y else (y.1, -y.2))
        by_cases h : Multiplicative.toAdd g = 0
        · simp [h]
        · simp [h]; ring }
  resGal := MonoidHom.id _
  hresGal_compat := fun _ _ => rfl
  hTorsion := fun b => ⟨6, by omega, by
    rcases b with ⟨a, c⟩
    change (6 • a, 6 • c) = (0, 0)
    fin_cases a <;> fin_cases c <;> decide⟩
  transcRank := 1
  L_Br := 3
  P_quot := ![![1, 0]]
  S_sec := ![![1], ![0]]
  hPS := by decide
  t_tate := ![0, 1]
  τ_tate := ![0, 1]
  hTate_dot := fun _ => by decide
  hTate_eig := by
    rintro g (rfl | rfl)
    · refine ⟨1, ?_⟩; ext i; fin_cases i <;> simp [Matrix.mulVec, dotProduct]
    · refine ⟨1, ?_⟩; ext i; fin_cases i <;> simp [specDiagSignGL, Matrix.mulVec, dotProduct]
  W_transc := Submodule.span ℂ { ![1, 0] }
  hCompl := by
    have hker : LinearMap.ker (Matrix.toLin' (Matrix.map (![![1, 0]] : Matrix (Fin 1) (Fin 2) ℤ)
        (Int.castRingHom ℂ))) = Submodule.span ℂ { ![(0 : ℂ), 1] } := by
      ext v
      simp only [LinearMap.mem_ker, Matrix.toLin'_apply, Submodule.mem_span_singleton]
      constructor
      · intro hv
        have h0 : v 0 = 0 := by
          have := congrFun hv 0
          dsimp [Matrix.map] at this
          simpa [Matrix.mulVec, dotProduct, Fin.sum_univ_two] using this
        refine ⟨v 1, ?_⟩
        ext i; fin_cases i <;> simp [h0]
      · rintro ⟨c, rfl⟩
        ext i; fin_cases i
        dsimp [Matrix.map]
        simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two]
    rw [hker]
    refine ⟨?_, ?_⟩
    · rw [disjoint_iff, Submodule.eq_bot_iff]
      rintro v ⟨hv1, hv2⟩
      rcases Submodule.mem_span_singleton.mp hv1 with ⟨a, rfl⟩
      rcases Submodule.mem_span_singleton.mp hv2 with ⟨b, hb⟩
      have ha : a = 0 := by
        have := congrFun hb 1
        simpa using this.symm
      subst ha; simp
    · rw [codisjoint_iff, eq_top_iff]
      intro v _
      have hv : v = v 1 • ![(0 : ℂ), 1] + v 0 • ![(1 : ℂ), 0] := by
        ext i; fin_cases i <;> simp
      rw [hv]
      exact Submodule.add_mem _
        (Submodule.mem_sup_left (Submodule.smul_mem _ _ (Submodule.subset_span rfl)))
        (Submodule.mem_sup_right (Submodule.smul_mem _ _ (Submodule.subset_span rfl)))
  hW_stable := by
    rintro g (rfl | rfl) v hv
    · rcases Submodule.mem_span_singleton.mp hv with ⟨c, rfl⟩
      refine Submodule.mem_span_singleton.mpr ⟨c, ?_⟩
      ext i; fin_cases i <;> simp [twistedAmbientAction, tateInvCharVal, Fin.sum_univ_two]
    · rcases Submodule.mem_span_singleton.mp hv with ⟨c, rfl⟩
      refine Submodule.mem_span_singleton.mpr ⟨-c, ?_⟩
      ext i; fin_cases i <;> simp [twistedAmbientAction, tateInvCharVal, specDiagSignGL,
        Matrix.mulVec, dotProduct, Fin.sum_univ_two]
  hLefschetz := by
    intro v
    constructor
    · intro hv g hg
      have hv0 : v 0 = 0 := by
        have := congrFun (LinearMap.mem_ker.mp hv) 0
        dsimp [Matrix.toLin'_apply, Matrix.map] at this
        simpa [Matrix.mulVec, dotProduct, Fin.sum_univ_two] using this
      rcases hg with rfl | rfl
      · ext i; fin_cases i <;> simp [twistedAmbientAction, tateInvCharVal, Fin.sum_univ_two]
      · ext i; fin_cases i <;> simp [twistedAmbientAction, tateInvCharVal, specDiagSignGL,
          Matrix.mulVec, dotProduct, Fin.sum_univ_two, hv0]
    · intro hfix
      have hneg := hfix (specDiagSignGL (-1 : ℂˣ)) (Or.inr rfl)
      have h0 := congrFun hneg 0
      simp only [twistedAmbientAction, tateInvCharVal, specDiagSignGL, LinearMap.smul_apply,
        Matrix.toLin'_apply, Pi.smul_apply, smul_eq_mul, Matrix.mulVec, dotProduct,
        Fin.sum_univ_two, Matrix.diagonal_apply_eq, Matrix.diagonal_apply_ne, ne_eq,
        zero_ne_one, not_false_eq_true, Matrix.cons_val_zero, Matrix.cons_val_one,
        Int.cast_zero, Int.cast_one, mul_zero, zero_mul, add_zero, zero_add,
        one_mul, Units.val_neg, Units.val_one, neg_mul] at h0
      have hv0 : v 0 = 0 := by
        have h2 : (2 : ℂ) * v 0 = 0 := by linear_combination -h0
        exact (mul_eq_zero.mp h2).resolve_left (by norm_num)
      change (Matrix.toLin' (Matrix.map (![![1, 0]] : Matrix (Fin 1) (Fin 2) ℤ) (Int.castRingHom ℂ))) v = 0
      ext i; fin_cases i
      dsimp [Matrix.toLin'_apply, Matrix.map]
      simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two, hv0]
  hKummer_system := by
    intro P_C actPoly ℓ hℓ
    let _ : Fact ℓ.Prime := ⟨hℓ⟩
    let instAct : DistribMulAction (Multiplicative (ZMod 2)) (ZMod 2 × ZMod 3) :=
      { smul := fun g x => if Multiplicative.toAdd g = 0 then x else (x.1, -x.2)
        one_smul := fun x => by change (if (0 : ZMod 2) = 0 then x else (x.1, -x.2)) = x; simp
        mul_smul := fun g h x => by
          generalize ha : Multiplicative.toAdd g = a
          generalize hb : Multiplicative.toAdd h = b
          have hm : Multiplicative.toAdd (g * h) = a + b := by rw [toAdd_mul, ha, hb]
          change (if Multiplicative.toAdd (g * h) = 0 then x else (x.1, -x.2)) =
            (if Multiplicative.toAdd g = 0 then (if Multiplicative.toAdd h = 0 then x else (x.1, -x.2))
             else ((if Multiplicative.toAdd h = 0 then x else (x.1, -x.2)).1,
                   -(if Multiplicative.toAdd h = 0 then x else (x.1, -x.2)).2))
          rw [hm, ha, hb]
          have ha' : a = 0 ∨ a = 1 := by fin_cases a <;> [exact Or.inl rfl; exact Or.inr rfl]
          have hb' : b = 0 ∨ b = 1 := by fin_cases b <;> [exact Or.inl rfl; exact Or.inr rfl]
          rcases ha' with rfl | rfl <;> rcases hb' with rfl | rfl
          · simp
          · simp
          · simp
          · have h11 : (1 : ZMod 2) + 1 = 0 := by decide
            simp [h11]
        smul_zero := fun g => by
          change (if Multiplicative.toAdd g = 0 then (0 : ZMod 2 × ZMod 3) else ((0 : ZMod 2), -(0 : ZMod 3))) = 0
          by_cases h : Multiplicative.toAdd g = 0 <;> simp [h]
        smul_add := fun g x y => by
          change (if Multiplicative.toAdd g = 0 then x + y else ((x + y).1, -(x + y).2)) =
            (if Multiplicative.toAdd g = 0 then x else (x.1, -x.2)) +
            (if Multiplicative.toAdd g = 0 then y else (y.1, -y.2))
          by_cases h : Multiplicative.toAdd g = 0
          · simp [h]
          · simp [h]; ring }
    let NS_mod : ℕ → Type := fun k => ZMod (ℓ ^ (k + 1))
    let H2_mod : ℕ → Type := fun k =>
      nsmulTorsionSubgroup (B := ZMod 2 × ZMod 3) (ℓ ^ (k + 1)) × ZMod (ℓ ^ (k + 1))
    let instNS : ∀ k, AddCommGroup (NS_mod k) := fun k => inferInstance
    let instH2 : ∀ k, AddCommGroup (H2_mod k) := fun k => inferInstance
    have hH2_fin : ∀ k, Finite (H2_mod k) := fun k => by
      have : NeZero (ℓ ^ (k + 1)) := ⟨pow_ne_zero _ hℓ.ne_zero⟩
      infer_instance
    let actH2 : ∀ k, DistribMulAction (Multiplicative (ZMod 2)) (H2_mod k) := fun k =>
      { smul := fun g p =>
          (⟨g • p.1.1, by
              have hmem := p.1.2
              change (ℓ ^ (k + 1)) • (g • p.1.1) = 0
              rw [smul_comm, hmem, smul_zero]⟩, p.2)
        one_smul := fun p => Prod.ext (Subtype.ext (one_smul _ _)) rfl
        mul_smul := fun g h p => Prod.ext (Subtype.ext (mul_smul _ _ _)) rfl
        smul_zero := fun g => Prod.ext (Subtype.ext (smul_zero _)) rfl
        smul_add := fun g p q => Prod.ext (Subtype.ext (smul_add _ _ _)) rfl }
    let i_kum : ∀ k, NS_mod k →+ H2_mod k := fun k =>
      { toFun := fun y => (0, y)
        map_zero' := rfl
        map_add' := fun _ _ => Prod.ext (add_zero 0).symm rfl }
    let π_kum : ∀ k, H2_mod k →+ nsmulTorsionSubgroup (B := ZMod 2 × ZMod 3) (ℓ ^ (k + 1)) :=
      fun k => AddMonoidHom.fst _ _
    let redNS : ∀ k, NS_mod (k + 1) →+ NS_mod k := fun k =>
      (ZMod.castHom (pow_dvd_pow ℓ (Nat.le_succ (k + 1))) (ZMod (ℓ ^ (k + 1)))).toAddMonoidHom
    let redH2 : ∀ k, H2_mod (k + 1) →+ H2_mod k := fun k =>
      { toFun := fun p =>
          (⟨ℓ • p.1.1, by
            change (ℓ ^ (k + 1)) • (ℓ • p.1.1) = 0
            rw [← mul_smul, ← pow_succ]
            exact p.1.2⟩, redNS k p.2)
        map_zero' := Prod.ext (Subtype.ext (smul_zero ℓ)) (map_zero (redNS k))
        map_add' := fun p q =>
          Prod.ext (Subtype.ext (smul_add ℓ p.1.1 q.1.1)) (map_add (redNS k) p.2 q.2) }
    let ρ_C : Multiplicative (ZMod 2) → Matrix.GeneralLinearGroup (Fin 2) ℂ := fun g =>
      if Multiplicative.toAdd g = 0 then 1 else specDiagSignGL (-1 : ℂˣ)
    refine ⟨NS_mod, H2_mod, instNS, instH2, hH2_fin, actH2, i_kum, π_kum, redNS, redH2,
      ρ_C, fun _ => 0, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro k y₁ y₂ h; exact congrArg Prod.snd h
    · intro k b; exact ⟨(b, 0), rfl⟩
    · intro k p
      constructor
      · intro hp; exact ⟨p.2, Prod.ext hp.symm rfl⟩
      · rintro ⟨y, rfl⟩; rfl
    · intro k
      exact ZMod.castHom_surjective (pow_dvd_pow ℓ (Nat.le_succ (k + 1)))
    · intro k y; exact Prod.ext (Subtype.ext (smul_zero ℓ)) rfl
    · intro k p; rfl
    · intro k g p; rfl
    · intro k g p
      exact Prod.ext (Subtype.ext (smul_comm ℓ g p.1.1)) rfl
    · intro y _; simp
    · intro h hh _
      refine ⟨6, fun k => 6 • (h k).2, by omega,
        fun k => by
          change redNS k (6 • (h (k + 1)).2) = 6 • (h k).2
          rw [map_nsmul]
          exact congrArg (fun x => 6 • x) (congrArg Prod.snd (hh k)), fun k => ?_⟩
      apply Prod.ext
      · apply Subtype.ext
        change (0 : ZMod 2 × ZMod 3) = 6 • (h k).1.1
        rcases (h k).1.1 with ⟨a, c⟩
        change (0 : ZMod 2 × ZMod 3) = (6 • a, 6 • c)
        fin_cases a <;> fin_cases c <;> decide
      · rfl
    · intro g
      by_cases h : g = 1
      · left; simp [ρ_C, h]
      · right; simp [ρ_C, h]
    · intro h _ g; simp [twistedAmbientAction]
    · intro w i hw g hg
      rcases hg with rfl | rfl
      · simpa [ρ_C] using hw (Multiplicative.ofAdd (0 : ZMod 2))
      · simpa [ρ_C] using hw (Multiplicative.ofAdd (1 : ZMod 2))
    · intro hℓ3
      let e0 : ZMod (ℓ ^ (0 + 1)) ≃+* ZMod ℓ := ZMod.ringEquivCongr (pow_one ℓ)
      by_cases h3 : ℓ = 3
      · subst h3
        let U : H2_mod 0 →+ (Fin 2 → ZMod 3) :=
          { toFun := fun p => ![p.1.1.2, e0 p.2]
            map_zero' := by
              ext i; fin_cases i
              · rfl
              · exact map_zero e0
            map_add' := fun p q => by
              ext i; fin_cases i
              · rfl
              · exact map_add e0 p.2 q.2 }
        refine ⟨U, ?_, ?_⟩
        · intro p
          constructor
          · intro hP
            rcases p with ⟨⟨⟨a, b⟩, htor⟩, y⟩
            have hb0 : b = 0 := by
              have h0 := congrFun hP 0
              dsimp [U, Matrix.map] at h0
              simpa [Matrix.mulVec, dotProduct, Fin.sum_univ_two] using h0
            have ha0 : a = 0 := by
              have h3p : (3 ^ 1) • (a, b) = (0, 0) := htor
              have h3a : (3 : ℕ) • a = 0 := congrArg Prod.fst h3p
              fin_cases a
              · rfl
              · exact absurd h3a (by decide)
            exact ⟨y, Prod.ext (Subtype.ext (Prod.ext ha0.symm hb0.symm)) rfl⟩
          · rintro ⟨y, rfl⟩
            ext i; fin_cases i
            dsimp [U, i_kum, Matrix.map]
            simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two]
        · rintro g ⟨γ, ⟨u, rfl⟩, rfl⟩
          have htate1 : ∀ s : ℤˣ, tateInvCharValMod ![0, 1] ![0, 1]
              (padicReductionHom (specDiagSignGL (Units.map (Int.castRingHom ℤ_[3]).toMonoidHom s))) = 1 := by
            intro s
            unfold tateInvCharValMod
            simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one,
              Int.cast_zero, Int.cast_one, mul_zero, zero_mul, zero_add, one_mul]
            change PadicInt.toZMod ((specDiagSignGL (Units.map (Int.castRingHom ℤ_[3]).toMonoidHom s)).inv 1 1) = 1
            simp [specDiagSignGL]
          have hval_red : ∀ (s : ℤ_[3]ˣ) (i j : Fin 2),
              (padicReductionHom (specDiagSignGL s)).val i j =
                Matrix.diagonal ![PadicInt.toZMod s.val, 1] i j := by
            intro s i j
            change PadicInt.toZMod ((specDiagSignGL s).val i j) = _
            fin_cases i <;> fin_cases j <;> simp [specDiagSignGL]
          rcases Int.units_eq_one_or u with rfl | rfl
          · refine ⟨Multiplicative.ofAdd (0 : ZMod 2), fun p => ?_⟩
            ext i; fin_cases i
            · change p.1.1.2 - p.1.1.2 =
                (twistedAmbientActionMod ![0, 1] ![0, 1]
                  (padicReductionHom (specDiagSignGL (Units.map (Int.castRingHom ℤ_[3]).toMonoidHom 1)))
                  ![p.1.1.2, e0 p.2]) 0 - p.1.1.2
              rw [twistedAmbientActionMod, htate1 1, one_smul]
              simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two, hval_red]
            · change e0 (p.2 - p.2) =
                (twistedAmbientActionMod ![0, 1] ![0, 1]
                  (padicReductionHom (specDiagSignGL (Units.map (Int.castRingHom ℤ_[3]).toMonoidHom 1)))
                  ![p.1.1.2, e0 p.2]) 1 - e0 p.2
              rw [twistedAmbientActionMod, htate1 1, one_smul]
              simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two, hval_red]
          · refine ⟨Multiplicative.ofAdd (1 : ZMod 2), fun p => ?_⟩
            have hne0 : Multiplicative.toAdd (Multiplicative.ofAdd (1 : ZMod 2)) ≠ 0 := by decide
            ext i; fin_cases i
            · change (if Multiplicative.toAdd (Multiplicative.ofAdd (1 : ZMod 2)) = 0
                then p.1.1.2 else -p.1.1.2) - p.1.1.2 =
                (twistedAmbientActionMod ![0, 1] ![0, 1]
                  (padicReductionHom (specDiagSignGL (Units.map (Int.castRingHom ℤ_[3]).toMonoidHom (-1))))
                  ![p.1.1.2, e0 p.2]) 0 - p.1.1.2
              simp only [hne0, ↓reduceIte]
              rw [twistedAmbientActionMod, htate1 (-1), one_smul]
              simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two, hval_red]
            · change e0 (p.2 - p.2) =
                (twistedAmbientActionMod ![0, 1] ![0, 1]
                  (padicReductionHom (specDiagSignGL (Units.map (Int.castRingHom ℤ_[3]).toMonoidHom (-1))))
                  ![p.1.1.2, e0 p.2]) 1 - e0 p.2
              rw [twistedAmbientActionMod, htate1 (-1), one_smul]
              simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two, hval_red]
      · have hℓ_gt3 : 3 < ℓ := by omega
        let U : H2_mod 0 →+ (Fin 2 → ZMod ℓ) :=
          { toFun := fun p => ![0, e0 p.2]
            map_zero' := by
              ext i; fin_cases i
              · rfl
              · exact map_zero e0
            map_add' := fun p q => by
              ext i; fin_cases i
              · exact (add_zero (0 : ZMod ℓ)).symm
              · exact map_add e0 p.2 q.2 }
        have htor0 : ∀ p : nsmulTorsionSubgroup (B := ZMod 2 × ZMod 3) (ℓ ^ 1), p = 0 := by
          rintro ⟨⟨a, b⟩, htor⟩
          apply Subtype.ext
          have hp : ℓ • (a, b) = (0, 0) := by
            have h1 : (ℓ ^ 1) • (a, b) = (0, 0) := htor
            rwa [pow_one] at h1
          have hp1 : ℓ • a = 0 := congrArg Prod.fst hp
          have hp2 : ℓ • b = 0 := congrArg Prod.snd hp
          have hcop2 : Nat.Coprime ℓ 2 := hℓ.coprime_iff_not_dvd.mpr (by
            intro hd; have := Nat.le_of_dvd (by omega) hd; omega)
          have hcop3 : Nat.Coprime ℓ 3 := hℓ.coprime_iff_not_dvd.mpr (by
            intro hd; have := Nat.le_of_dvd (by omega) hd; omega)
          apply Prod.ext
          · fin_cases a
            · rfl
            · exfalso
              have h2dvd : 2 ∣ ℓ := by
                have h1 : (ℓ : ZMod 2) = 0 := by
                  have h := hp1
                  change (ℓ : ℕ) • (1 : ZMod 2) = 0 at h
                  rwa [nsmul_eq_mul, mul_one] at h
                exact (ZMod.natCast_eq_zero_iff ℓ 2).mp h1
              have := Nat.dvd_gcd h2dvd dvd_rfl
              rw [hcop2.gcd_eq_one] at this; omega
          · fin_cases b
            · rfl
            · exfalso
              have h3dvd : 3 ∣ ℓ := by
                have h1 : (ℓ : ZMod 3) = 0 := by
                  have h := hp2
                  change (ℓ : ℕ) • (1 : ZMod 3) = 0 at h
                  rwa [nsmul_eq_mul, mul_one] at h
                exact (ZMod.natCast_eq_zero_iff ℓ 3).mp h1
              have := Nat.dvd_gcd h3dvd dvd_rfl
              rw [hcop3.gcd_eq_one] at this; omega
            · exfalso
              have h3dvd : 3 ∣ ℓ * 2 := by
                have h1 : (ℓ : ZMod 3) * 2 = 0 := by
                  have h := hp2
                  change (ℓ : ℕ) • (2 : ZMod 3) = 0 at h
                  rwa [nsmul_eq_mul] at h
                have hcast : ((ℓ * 2 : ℕ) : ZMod 3) = 0 := by push_cast; exact h1
                exact (ZMod.natCast_eq_zero_iff (ℓ * 2) 3).mp hcast
              have h3dvd' : 3 ∣ ℓ := (Nat.prime_three.dvd_mul.mp h3dvd).resolve_right (by decide)
              have := Nat.dvd_gcd h3dvd' dvd_rfl
              rw [hcop3.gcd_eq_one] at this; omega
        refine ⟨U, ?_, ?_⟩
        · intro p
          constructor
          · intro _; exact ⟨p.2, Prod.ext (htor0 p.1).symm rfl⟩
          · rintro ⟨y, rfl⟩
            ext i; fin_cases i
            dsimp [U, i_kum, Matrix.map]
            simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two]
        · rintro g ⟨γ, ⟨u, rfl⟩, rfl⟩
          have htate1 : ∀ s : ℤˣ, tateInvCharValMod ![0, 1] ![0, 1]
              (padicReductionHom (specDiagSignGL (Units.map (Int.castRingHom ℤ_[ℓ]).toMonoidHom s))) = 1 := by
            intro s
            unfold tateInvCharValMod
            simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one,
              Int.cast_zero, Int.cast_one, mul_zero, zero_mul, zero_add, one_mul]
            change PadicInt.toZMod ((specDiagSignGL (Units.map (Int.castRingHom ℤ_[ℓ]).toMonoidHom s)).inv 1 1) = 1
            simp [specDiagSignGL]
          have hval_red : ∀ (s : ℤ_[ℓ]ˣ) (i j : Fin 2),
              (padicReductionHom (specDiagSignGL s)).val i j =
                Matrix.diagonal ![PadicInt.toZMod s.val, 1] i j := by
            intro s i j
            change PadicInt.toZMod ((specDiagSignGL s).val i j) = _
            fin_cases i <;> fin_cases j <;> simp [specDiagSignGL]
          refine ⟨1, fun p => ?_⟩
          rcases Int.units_eq_one_or u with rfl | rfl
          · ext i; fin_cases i
            · change (0 : ZMod ℓ) =
                (twistedAmbientActionMod ![0, 1] ![0, 1]
                  (padicReductionHom (specDiagSignGL (Units.map (Int.castRingHom ℤ_[ℓ]).toMonoidHom 1)))
                  ![0, e0 p.2]) 0 - 0
              rw [twistedAmbientActionMod, htate1 1, one_smul]
              simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two, hval_red]
            · change e0 (p.2 - p.2) =
                (twistedAmbientActionMod ![0, 1] ![0, 1]
                  (padicReductionHom (specDiagSignGL (Units.map (Int.castRingHom ℤ_[ℓ]).toMonoidHom 1)))
                  ![0, e0 p.2]) 1 - e0 p.2
              rw [twistedAmbientActionMod, htate1 1, one_smul]
              simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two, hval_red]
          · ext i; fin_cases i
            · change (0 : ZMod ℓ) =
                (twistedAmbientActionMod ![0, 1] ![0, 1]
                  (padicReductionHom (specDiagSignGL (Units.map (Int.castRingHom ℤ_[ℓ]).toMonoidHom (-1))))
                  ![0, e0 p.2]) 0 - 0
              rw [twistedAmbientActionMod, htate1 (-1), one_smul]
              simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two, hval_red]
            · change e0 (p.2 - p.2) =
                (twistedAmbientActionMod ![0, 1] ![0, 1]
                  (padicReductionHom (specDiagSignGL (Units.map (Int.castRingHom ℤ_[ℓ]).toMonoidHom (-1))))
                  ![0, e0 p.2]) 1 - e0 p.2
              rw [twistedAmbientActionMod, htate1 (-1), one_smul]
              simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two, hval_red]

/-- Verify that `positiveRankGeometricBrauerWitness` has `transcRank = 1` and a nonzero
`GalK`-invariant `(1, 0) ∈ ZMod 2 × ZMod 3`. -/
theorem positiveRankGeometricBrauerWitness_nontrivial :
    positiveRankGeometricBrauerWitness.transcRank = 1 ∧
    letI := positiveRankGeometricBrauerWitness.instAddCommGroup
    letI := positiveRankGeometricBrauerWitness.instGroupGalK
    letI := positiveRankGeometricBrauerWitness.instDistribMulActionK
    ∃ b : positiveRankGeometricBrauerWitness.BrGeom,
      b ≠ 0 ∧ ∀ g : positiveRankGeometricBrauerWitness.GalK, g • b = b := by
  refine ⟨rfl, ((1 : ZMod 2), (0 : ZMod 3)),
    fun h => one_ne_zero (congrArg Prod.fst h), fun g => ?_⟩
  let g' : Multiplicative (ZMod 2) := g
  change (if Multiplicative.toAdd g' = 0 then ((1 : ZMod 2), (0 : ZMod 3))
    else ((1 : ZMod 2), -(0 : ZMod 3))) = ((1 : ZMod 2), (0 : ZMod 3))
  by_cases h : Multiplicative.toAdd g' = 0 <;> simp [h]

end WholeQuotientMaximalMinorPart6

/-! #### Part 7: Positive-Rank Paired Brauer Witness (`n = 2, transcRank = 1`) & Extra-Coordinate Order-2 `§2` Frattini Witness -/

section PositiveRankAndTateAugWitnessesPart7

noncomputable def signDiagMonoSet (D : ℕ) : Finset (MatInvVar 2 →₀ ℕ) :=
  (Finset.range (D + 1)).biUnion fun a0 =>
    (Finset.range (D + 1)).biUnion fun a1 =>
      (Finset.range (D + 1)).biUnion fun b0 =>
        (Finset.range (D + 1)).image fun b1 =>
          Finsupp.single (Sum.inl ((0 : Fin 2), (0 : Fin 2))) a0 +
          Finsupp.single (Sum.inl ((1 : Fin 2), (1 : Fin 2))) a1 +
          Finsupp.single (Sum.inr ((0 : Fin 2), (0 : Fin 2))) b0 +
          Finsupp.single (Sum.inr ((1 : Fin 2), (1 : Fin 2))) b1

noncomputable def signDiagMonoValid (D : ℕ) : Finset (MatInvVar 2 →₀ ℕ) :=
  (signDiagMonoSet D).filter fun m => m.sum (fun _ e => e) ≤ D

def signTrivStableKernel (k : ℕ) : StableKernelInputFromTorusSeparation k where
  lam := 0
  rowSpace := ⊥
  numGamma := 0
  γMat := fun j => Fin.elim0 j
  γInv := fun j => Fin.elim0 j
  hγ_inv := fun j => Fin.elim0 j
  hRowSpace_in_gamma_span_Q2 := fun f hf =>
    ⟨fun j => Fin.elim0 j, fun r => by rw [(Submodule.mem_bot ℚ).mp hf]; simp⟩
  GalIdx := fun _ => PUnit
  galOp := fun _ _ => LinearMap.id
  degE := 1
  hdegE := Nat.zero_lt_one
  weight := 0
  B_res := 1
  C_res := 1
  hB_res := zero_lt_one
  hC_res := by norm_num
  hContainer_and_torus_sep := fun _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ jSeq _ _ _ _ =>
    Fin.elim0 (jSeq 0)

private theorem signDiag_supp {D : ℕ} {m : MatInvVar 2 →₀ ℕ} (hm : m ∈ signDiagMonoValid D) :
    ∀ v ∈ m.support,
      v = Sum.inl (0, 0) ∨ v = Sum.inl (1, 1) ∨ v = Sum.inr (0, 0) ∨ v = Sum.inr (1, 1) := by
  rw [signDiagMonoValid, Finset.mem_filter] at hm
  rcases Finset.mem_biUnion.mp hm.1 with ⟨a0, _, h1⟩
  rcases Finset.mem_biUnion.mp h1 with ⟨a1, _, h2⟩
  rcases Finset.mem_biUnion.mp h2 with ⟨b0, _, h3⟩
  rcases Finset.mem_image.mp h3 with ⟨b1, _, rfl⟩
  intro v hv
  rw [Finsupp.mem_support_iff] at hv
  by_contra hnot
  push Not at hnot
  apply hv
  simp [Ne.symm hnot.1, Ne.symm hnot.2.1, Ne.symm hnot.2.2.1, Ne.symm hnot.2.2.2]

private theorem signDiag_mem_valid {D : ℕ} {m : MatInvVar 2 →₀ ℕ}
    (hdeg : m.sum (fun _ e => e) ≤ D)
    (hdiag : ∀ v ∈ m.support,
      v = Sum.inl (0, 0) ∨ v = Sum.inl (1, 1) ∨ v = Sum.inr (0, 0) ∨ v = Sum.inr (1, 1)) :
    m ∈ signDiagMonoValid D := by
  rw [signDiagMonoValid, Finset.mem_filter]
  refine ⟨?_, hdeg⟩
  have hle : ∀ v : MatInvVar 2, m v < D + 1 := fun v => by
    by_cases hv : v ∈ m.support
    · have := Finset.single_le_sum (f := fun x => m x) (fun _ _ => Nat.zero_le _) hv
      change m v ≤ m.sum (fun _ e => e) at this
      omega
    · rw [Finsupp.notMem_support_iff.mp hv]; omega
  rw [signDiagMonoSet, Finset.mem_biUnion]
  refine ⟨m (Sum.inl (0, 0)), Finset.mem_range.mpr (hle _), Finset.mem_biUnion.mpr ?_⟩
  refine ⟨m (Sum.inl (1, 1)), Finset.mem_range.mpr (hle _), Finset.mem_biUnion.mpr ?_⟩
  refine ⟨m (Sum.inr (0, 0)), Finset.mem_range.mpr (hle _), Finset.mem_image.mpr ?_⟩
  refine ⟨m (Sum.inr (1, 1)), Finset.mem_range.mpr (hle _), ?_⟩
  ext v
  rcases v with ⟨i, j⟩ | ⟨i, j⟩ <;> fin_cases i <;> fin_cases j
  · simp
  · have h0 : m (Sum.inl (0, 1)) = 0 := by
      by_contra hne
      rcases hdiag _ (Finsupp.mem_support_iff.mpr hne) with h | h | h | h <;> simp at h
    simp [h0]
  · have h0 : m (Sum.inl (1, 0)) = 0 := by
      by_contra hne
      rcases hdiag _ (Finsupp.mem_support_iff.mpr hne) with h | h | h | h <;> simp at h
    simp [h0]
  · simp
  · simp
  · have h0 : m (Sum.inr (0, 1)) = 0 := by
      by_contra hne
      rcases hdiag _ (Finsupp.mem_support_iff.mpr hne) with h | h | h | h <;> simp at h
    simp [h0]
  · have h0 : m (Sum.inr (1, 0)) = 0 := by
      by_contra hne
      rcases hdiag _ (Finsupp.mem_support_iff.mpr hne) with h | h | h | h <;> simp at h
    simp [h0]
  · simp

private theorem signDiag_proj_monomial {R : Type} [CommRing R] (m : MatInvVar 2 →₀ ℕ) (c : R) :
    diagBlockProj (fun i : Fin 2 => i.val) (MvPolynomial.monomial m c) =
      if ∀ v ∈ m.support,
          v = Sum.inl (0, 0) ∨ v = Sum.inl (1, 1) ∨ v = Sum.inr (0, 0) ∨ v = Sum.inr (1, 1) then
        MvPolynomial.monomial m c
      else 0 := by
  unfold diagBlockProj
  rw [MvPolynomial.eval₂Hom_monomial]
  split_ifs with hdiag
  · have hprod : (m.prod fun v e => (blockVarMap (R := R) (fun i : Fin 2 => i.val) v) ^ e) =
        MvPolynomial.monomial m 1 := by
      rw [Finsupp.prod]
      have hterm : ∀ v ∈ m.support,
          (blockVarMap (R := R) (fun i : Fin 2 => i.val) v) ^ m v =
            MvPolynomial.monomial (Finsupp.single v (m v)) 1 := by
        intro v hv
        rcases hdiag v hv with rfl | rfl | rfl | rfl <;>
          simp [blockVarMap, MvPolynomial.X_pow_eq_monomial]
      rw [Finset.prod_congr rfl hterm]
      have hfp : ∀ (s : Finset (MatInvVar 2)) (f : MatInvVar 2 → (MatInvVar 2 →₀ ℕ)),
          (∏ v ∈ s, MvPolynomial.monomial (f v) (1 : R)) =
            MvPolynomial.monomial (∑ v ∈ s, f v) 1 := by
        intro s f
        induction s using Finset.induction_on with
        | empty => simp [MvPolynomial.monomial_zero']
        | @insert a s ha ih =>
          rw [Finset.prod_insert ha, Finset.sum_insert ha, ih,
            MvPolynomial.monomial_mul_monomial, one_mul]
      rw [hfp]
      change MvPolynomial.monomial (m.sum Finsupp.single) (1 : R) = MvPolynomial.monomial m 1
      rw [Finsupp.sum_single]
    rw [hprod, MvPolynomial.C_mul_monomial, mul_one]
  · push Not at hdiag
    rcases hdiag with ⟨v, hv, hnot⟩
    have hmv_ne : m v ≠ 0 := Finsupp.mem_support_iff.mp hv
    have hzero : (blockVarMap (R := R) (fun i : Fin 2 => i.val) v) ^ m v = 0 := by
      rcases v with ⟨i, j⟩ | ⟨i, j⟩ <;> fin_cases i <;> fin_cases j <;>
        simp_all [blockVarMap]
    rw [Finsupp.prod, Finset.prod_eq_zero hv hzero, mul_zero]

/-- Parity of the `(0, 0)`-entry + `(0, 0)`-inverse-entry exponent of a monomial `m`. -/
def signMonoParity (m : MatInvVar 2 →₀ ℕ) : ℕ :=
  m (Sum.inl (0, 0)) + m (Sum.inr (0, 0))

/-- Integral relation generators for `signGroupSharedModel` (`{1, diag(-1, 1)}`):
`m - 1` when `signMonoParity m` is even (yielding `0` on the constant monomial), and
`m - X_{0,0}` when `signMonoParity m` is odd (yielding `0` on `X_{0,0}`). The parity argument
uses spanning of the diagonal-block projection rather than linear independence. -/
noncomputable def signGroupBasis (m : MatInvVar 2 →₀ ℕ) : MvPolynomial (MatInvVar 2) ℤ :=
  if Even (signMonoParity m) then MvPolynomial.monomial m 1 - 1
  else MvPolynomial.monomial m 1 - MvPolynomial.X (Sum.inl (0, 0))

private theorem signGroupBasis_deg {D : ℕ} {m : MatInvVar 2 →₀ ℕ} (hm : m ∈ signDiagMonoValid D) :
    (signGroupBasis m).totalDegree ≤ D := by
  have hdeg : m.sum (fun _ e => e) ≤ D := (Finset.mem_filter.mp hm).2
  unfold signGroupBasis
  split_ifs with hev
  · refine (MvPolynomial.totalDegree_sub _ _).trans (max_le ?_ (by simp))
    rw [MvPolynomial.totalDegree_monomial _ one_ne_zero]
    exact hdeg
  · have hpos : 1 ≤ signMonoParity m := by
      by_contra h0
      have hzero : signMonoParity m = 0 := by omega
      exact hev (by rw [hzero]; exact ⟨0, rfl⟩)
    have hD1 : 1 ≤ D := by
      have hle_sum : signMonoParity m ≤ m.sum (fun _ e => e) := by
        unfold signMonoParity
        have h1 : m (Sum.inl (0, 0)) + m (Sum.inr (0, 0)) =
            ({Sum.inl ((0 : Fin 2), (0 : Fin 2)), Sum.inr ((0 : Fin 2), (0 : Fin 2))} :
              Finset (MatInvVar 2)).sum (fun v => m v) := by
          rw [Finset.sum_pair (by decide)]
        rw [h1]
        have hsub : ({Sum.inl ((0 : Fin 2), (0 : Fin 2)), Sum.inr ((0 : Fin 2), (0 : Fin 2))} :
            Finset (MatInvVar 2)).filter (fun v => v ∈ m.support) ⊆ m.support :=
          fun v hv => (Finset.mem_filter.mp hv).2
        calc ({Sum.inl ((0 : Fin 2), (0 : Fin 2)), Sum.inr ((0 : Fin 2), (0 : Fin 2))} :
              Finset (MatInvVar 2)).sum (fun v => m v)
            = (({Sum.inl ((0 : Fin 2), (0 : Fin 2)), Sum.inr ((0 : Fin 2), (0 : Fin 2))} :
                Finset (MatInvVar 2)).filter (fun v => v ∈ m.support)).sum (fun v => m v) := by
              rw [Finset.sum_filter]
              refine Finset.sum_congr rfl fun v _ => ?_
              by_cases hv : v ∈ m.support
              · simp [hv]
              · simp [hv, Finsupp.notMem_support_iff.mp hv]
          _ ≤ m.support.sum (fun v => m v) := Finset.sum_le_sum_of_subset hsub
          _ = m.sum (fun _ e => e) := rfl
      omega
    refine (MvPolynomial.totalDegree_sub _ _).trans (max_le ?_ ?_)
    · rw [MvPolynomial.totalDegree_monomial _ one_ne_zero]
      exact hdeg
    · rw [MvPolynomial.totalDegree_X]
      exact hD1

private theorem signGroup_eval_monomial {R : Type*} [CommRing R]
    (m : MatInvVar 2 →₀ ℕ)
    (hdiag : ∀ v ∈ m.support,
      v = Sum.inl (0, 0) ∨ v = Sum.inl (1, 1) ∨ v = Sum.inr (0, 0) ∨ v = Sum.inr (1, 1)) :
    evalGL (MvPolynomial.monomial m (1 : R)) (1 : Matrix.GeneralLinearGroup (Fin 2) R) = 1 ∧
    evalGL (MvPolynomial.monomial m (1 : R)) (specDiagSignGL (-1 : Rˣ)) =
      if Even (signMonoParity m) then (1 : R) else (-1 : R) := by
  constructor
  · unfold evalGL evalMatInv
    rw [MvPolynomial.eval_monomial, one_mul, Finsupp.prod]
    refine Finset.prod_eq_one fun v hv => ?_
    rcases hdiag v hv with rfl | rfl | rfl | rfl <;> simp
  · unfold evalGL evalMatInv
    rw [MvPolynomial.eval_monomial, one_mul, Finsupp.prod]
    trans (∏ v ∈ m.support, if v = Sum.inl (0, 0) ∨ v = Sum.inr (0, 0) then (-1 : R) ^ m v else 1)
    · refine Finset.prod_congr rfl fun v hv => ?_
      rcases hdiag v hv with rfl | rfl | rfl | rfl <;> simp [specDiagSignGL]
    · let p0 : Finset (MatInvVar 2) := {Sum.inl (0, 0), Sum.inr (0, 0)}
      have hsub_prod : (∏ v ∈ m.support, if v = Sum.inl (0, 0) ∨ v = Sum.inr (0, 0) then (-1 : R) ^ m v else 1) =
          ∏ v ∈ p0, (-1 : R) ^ m v := by
        rw [← Finset.prod_filter]
        have h1 : (m.support.filter fun v => v = Sum.inl (0, 0) ∨ v = Sum.inr (0, 0)) ⊆ p0 := by
          intro v hv
          rcases (Finset.mem_filter.mp hv).2 with rfl | rfl <;> simp [p0]
        refine Finset.prod_subset h1 fun v hvp hvnot => ?_
        have hnotm : v ∉ m.support := by
          intro hvm
          apply hvnot
          refine Finset.mem_filter.mpr ⟨hvm, ?_⟩
          rcases Finset.mem_insert.mp hvp with rfl | hv2
          · exact Or.inl rfl
          · exact Or.inr (Finset.mem_singleton.mp hv2)
        rw [Finsupp.notMem_support_iff.mp hnotm, pow_zero]
      rw [hsub_prod, Finset.prod_pair (by decide), ← pow_add]
      change (-1 : R) ^ signMonoParity m = if Even (signMonoParity m) then (1 : R) else (-1 : R)
      split_ifs with hev
      · exact hev.neg_one_pow
      · exact (Nat.not_even_iff_odd.mp hev).neg_one_pow

private theorem signGroup_eval_basis {R : Type*} [CommRing R]
    (m : MatInvVar 2 →₀ ℕ)
    (hdiag : ∀ v ∈ m.support,
      v = Sum.inl (0, 0) ∨ v = Sum.inl (1, 1) ∨ v = Sum.inr (0, 0) ∨ v = Sum.inr (1, 1)) :
    evalGL (MvPolynomial.map (Int.castRingHom R) (signGroupBasis m))
      (1 : Matrix.GeneralLinearGroup (Fin 2) R) = 0 ∧
    evalGL (MvPolynomial.map (Int.castRingHom R) (signGroupBasis m))
      (specDiagSignGL (-1 : Rˣ)) = 0 := by
  have hev := signGroup_eval_monomial (R := R) m hdiag
  unfold signGroupBasis
  split_ifs with h
  · have hmap : MvPolynomial.map (Int.castRingHom R) (MvPolynomial.monomial m (1 : ℤ) - 1) =
        MvPolynomial.monomial m (1 : R) - 1 := by
      rw [map_sub, MvPolynomial.map_monomial, (Int.castRingHom R).map_one,
        (MvPolynomial.map (Int.castRingHom R)).map_one]
    rw [hmap]
    constructor
    · have hsub : evalGL (MvPolynomial.monomial m (1 : R) - 1) (1 : Matrix.GeneralLinearGroup (Fin 2) R) =
          evalGL (MvPolynomial.monomial m (1 : R)) (1 : Matrix.GeneralLinearGroup (Fin 2) R) -
          evalGL (1 : MvPolynomial (MatInvVar 2) R) (1 : Matrix.GeneralLinearGroup (Fin 2) R) := by
        unfold evalGL evalMatInv; exact map_sub _ _ _
      have hone : evalGL (1 : MvPolynomial (MatInvVar 2) R) (1 : Matrix.GeneralLinearGroup (Fin 2) R) = 1 := by
        unfold evalGL evalMatInv; exact map_one _
      rw [hsub, hev.1, hone, sub_self]
    · have hsub : evalGL (MvPolynomial.monomial m (1 : R) - 1) (specDiagSignGL (-1 : Rˣ)) =
          evalGL (MvPolynomial.monomial m (1 : R)) (specDiagSignGL (-1 : Rˣ)) -
          evalGL (1 : MvPolynomial (MatInvVar 2) R) (specDiagSignGL (-1 : Rˣ)) := by
        unfold evalGL evalMatInv; exact map_sub _ _ _
      have hone : evalGL (1 : MvPolynomial (MatInvVar 2) R) (specDiagSignGL (-1 : Rˣ)) = 1 := by
        unfold evalGL evalMatInv; exact map_one _
      have h2 : evalGL (MvPolynomial.monomial m (1 : R)) (specDiagSignGL (-1 : Rˣ)) = 1 := by
        simpa [h] using hev.2
      rw [hsub, h2, hone, sub_self]
  · have hmap : MvPolynomial.map (Int.castRingHom R)
        (MvPolynomial.monomial m (1 : ℤ) - MvPolynomial.X (Sum.inl (0, 0))) =
        MvPolynomial.monomial m (1 : R) - MvPolynomial.X (Sum.inl (0, 0)) := by
      rw [map_sub, MvPolynomial.map_monomial, (Int.castRingHom R).map_one, MvPolynomial.map_X]
    rw [hmap]
    constructor
    · have hsub : evalGL (MvPolynomial.monomial m (1 : R) - MvPolynomial.X (Sum.inl (0, 0)))
          (1 : Matrix.GeneralLinearGroup (Fin 2) R) =
          evalGL (MvPolynomial.monomial m (1 : R)) (1 : Matrix.GeneralLinearGroup (Fin 2) R) -
          evalGL (MvPolynomial.X (Sum.inl (0, 0)) : MvPolynomial (MatInvVar 2) R)
            (1 : Matrix.GeneralLinearGroup (Fin 2) R) := by
        unfold evalGL evalMatInv; exact map_sub _ _ _
      have hx1 : evalGL (MvPolynomial.X (Sum.inl (0, 0)) : MvPolynomial (MatInvVar 2) R)
          (1 : Matrix.GeneralLinearGroup (Fin 2) R) = 1 := by
        simp [evalGL, evalMatInv]
      rw [hsub, hev.1, hx1, sub_self]
    · have hsub : evalGL (MvPolynomial.monomial m (1 : R) - MvPolynomial.X (Sum.inl (0, 0)))
          (specDiagSignGL (-1 : Rˣ)) =
          evalGL (MvPolynomial.monomial m (1 : R)) (specDiagSignGL (-1 : Rˣ)) -
          evalGL (MvPolynomial.X (Sum.inl (0, 0)) : MvPolynomial (MatInvVar 2) R)
            (specDiagSignGL (-1 : Rˣ)) := by
        unfold evalGL evalMatInv; exact map_sub _ _ _
      have hxm1 : evalGL (MvPolynomial.X (Sum.inl (0, 0)) : MvPolynomial (MatInvVar 2) R)
          (specDiagSignGL (-1 : Rˣ)) = -1 := by
        simp [evalGL, evalMatInv, specDiagSignGL]
      have h2 : evalGL (MvPolynomial.monomial m (1 : R)) (specDiagSignGL (-1 : Rˣ)) = -1 := by
        simpa [h] using hev.2
      rw [hsub, h2, hxm1, sub_self]

/-- Concrete `ResidualEquationsInputFromSharedModel 2` on `signGroupSharedModel`
(`M_complex = {1, diag(-1, 1)}`, `Gamma ℓ = signGroupSharedModel.M_padic ℓ`, `badFrobFactor = 2`). -/
noncomputable def signGroupResShared : ResidualEquationsInputFromSharedModel 2 where
  model := signGroupSharedModel
  Gamma := signGroupSharedModel.M_padic
  hGamma_le_M := fun _ _ => le_rfl
  weights := fun _ => {0}
  badFrobFactor := fun _ => 2
  hbadFrobFactor_pos := fun _ => by omega
  frobCharPoly := fun _ _ => Polynomial.X - 1
  hfrob_coprime := fun _ i j hi hj hne => by
    simp only [Finset.mem_singleton] at hi hj; exact absurd (hi.trans hj.symm) hne
  frobOp := fun _ _ _ _ => LinearMap.id
  hfrobOp_preserves := fun _ _ _ _ _ hf => hf
  hfrobOp_annihil := fun _ _ _ _ _ _ => by simp
  auxRank := fun D _ => (signDiagMonoValid D).card
  auxInput := fun D _ => signTrivStableKernel (signDiagMonoValid D).card
  auxMinor := fun _ _ => 1
  hauxMinor_ne := fun _ _ _ => one_ne_zero
  psi := fun D _ =>
    let e := (signDiagMonoValid D).equivFin
    { toFun := fun v => Finset.univ.sum fun i : Fin (signDiagMonoValid D).card =>
        MvPolynomial.C (v i) * signGroupBasis (e.symm i).1
      map_add' := fun v w => by
        simp only [Pi.add_apply, map_add, add_mul, Finset.sum_add_distrib]
      map_smul' := fun c v => by
        simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, map_mul, mul_assoc,
          ← Finset.mul_sum, MvPolynomial.smul_eq_C_mul] }
  hpsi_lam := fun D _ v => by
    dsimp only [signTrivStableKernel, LinearMap.zero_apply, LinearMap.coe_mk, AddHom.coe_mk]
    symm
    unfold evalMatInv
    rw [map_sum]
    refine Finset.sum_eq_zero fun i _ => ?_
    rw [map_mul]
    have h1Z : evalGL (signGroupBasis (((signDiagMonoValid D).equivFin.symm i).1))
        (1 : Matrix.GeneralLinearGroup (Fin 2) ℤ) = 0 := by
      have h := (signGroup_eval_basis (R := ℤ) (((signDiagMonoValid D).equivFin.symm i).1)
        (signDiag_supp (((signDiagMonoValid D).equivFin.symm i).2))).1
      have hid : MvPolynomial.map (Int.castRingHom ℤ)
          (signGroupBasis (((signDiagMonoValid D).equivFin.symm i).1)) =
          signGroupBasis (((signDiagMonoValid D).equivFin.symm i).1) := by
        have hrid : Int.castRingHom ℤ = RingHom.id ℤ := by ext; simp
        rw [hrid, MvPolynomial.map_id]
      rwa [hid] at h
    change MvPolynomial.eval _ (MvPolynomial.C (v i)) *
      evalGL (signGroupBasis (((signDiagMonoValid D).equivFin.symm i).1)) 1 = 0
    rw [h1Z, mul_zero]
  hpsi_annihilator := fun D _ _ v _ => by
    refine ⟨?_, ?_⟩
    · refine (MvPolynomial.totalDegree_finsetSum _ _).trans ?_
      rw [Finset.sup_le_iff]
      intro i _
      refine (MvPolynomial.totalDegree_mul _ _).trans ?_
      rw [MvPolynomial.totalDegree_C, zero_add]
      exact signGroupBasis_deg (((signDiagMonoValid D).equivFin.symm i).2)
    · rintro g (rfl | rfl)
      · simp only [LinearMap.coe_mk, AddHom.coe_mk, evalGL, evalMatInv, map_sum, map_mul]
        refine Finset.sum_eq_zero fun i _ => ?_
        have h1C := (signGroup_eval_basis (R := ℂ) (((signDiagMonoValid D).equivFin.symm i).1)
          (signDiag_supp (((signDiagMonoValid D).equivFin.symm i).2))).1
        change _ * evalGL (MvPolynomial.map (Int.castRingHom ℂ) _) 1 = 0
        rw [h1C, mul_zero]
      · simp only [LinearMap.coe_mk, AddHom.coe_mk, evalGL, evalMatInv, map_sum, map_mul]
        refine Finset.sum_eq_zero fun i _ => ?_
        have hmC := (signGroup_eval_basis (R := ℂ) (((signDiagMonoValid D).equivFin.symm i).1)
          (signDiag_supp (((signDiagMonoValid D).equivFin.symm i).2))).2
        change _ * evalGL (MvPolynomial.map (Int.castRingHom ℂ) _) (specDiagSignGL (-1 : ℂˣ)) = 0
        rw [hmC, mul_zero]
  blockId := fun i => i.val
  hOffBlock_vanish := fun a b hab g hg => by
    rcases hg with rfl | rfl <;> (fin_cases a <;> fin_cases b <;> simp_all [specDiagSignGL])
  hpsi_deg := fun D _ _ i => by
    simp only [LinearMap.coe_mk, AddHom.coe_mk]
    rw [Finset.sum_eq_single i]
    · simp only [Pi.single_eq_same, map_one, one_mul]
      exact signGroupBasis_deg (((signDiagMonoValid D).equivFin.symm i).2)
    · intro j _ hji
      simp [Pi.single_eq_of_ne hji]
    · intro hi; exact (hi (Finset.mem_univ i)).elim
  hpsi_block_proj_surj := fun D _ _ ℓ hℓFact hndvd _ _ f hf _ => by
    let e := (signDiagMonoValid D).equivFin
    set g := diagBlockProj (fun i : Fin 2 => i.val) f
    have hg_eq : g = f.support.sum fun m =>
        if ∀ v ∈ m.support,
            v = Sum.inl (0, 0) ∨ v = Sum.inl (1, 1) ∨
            v = Sum.inr (0, 0) ∨ v = Sum.inr (1, 1) then
          MvPolynomial.monomial m (f.coeff m)
        else 0 := by
      dsimp only [g]
      conv_lhs => rw [MvPolynomial.as_sum f]
      rw [map_sum]
      refine Finset.sum_congr rfl fun m _ => signDiag_proj_monomial m (f.coeff m)
    have hg_sub : g.support ⊆ signDiagMonoValid D := by
      intro m hm
      rw [hg_eq] at hm
      have hmem := MvPolynomial.support_sum hm
      rw [Finset.mem_biUnion] at hmem
      rcases hmem with ⟨m', hm', hm_in⟩
      split_ifs at hm_in with hdiag
      · have hmeq : m = m' := Finset.mem_singleton.mp (MvPolynomial.support_monomial_subset hm_in)
        subst hmeq
        have hm_deg : m.sum (fun _ e => e) ≤ D :=
          (Finset.le_sup (f := fun s : MatInvVar 2 →₀ ℕ => s.sum fun _ e => e) hm').trans hf.1
        exact signDiag_mem_valid hm_deg hdiag
      · simp at hm_in
    have hdiag_eval_eq : ∀ u : (ZMod ℓ)ˣ,
        evalGL g (specDiagSignGL u) = evalGL f (specDiagSignGL u) := by
      intro u
      rw [hg_eq]
      conv_rhs => rw [MvPolynomial.as_sum f]
      unfold evalGL evalMatInv
      rw [map_sum, map_sum]
      refine Finset.sum_congr rfl fun m _ => ?_
      split_ifs with hdiag
      · rfl
      · rw [map_zero, MvPolynomial.eval_monomial]
        push Not at hdiag
        rcases hdiag with ⟨v, hv, hnot⟩
        have hmv_ne : m v ≠ 0 := Finsupp.mem_support_iff.mp hv
        rw [Finsupp.prod, Finset.prod_eq_zero hv, mul_zero]
        rcases v with ⟨i, j⟩ | ⟨i, j⟩ <;> fin_cases i <;> fin_cases j
        · exact (hnot.1 rfl).elim
        · change (specDiagSignGL u).val 0 1 ^ m (Sum.inl (0, 1)) = 0
          rw [show (specDiagSignGL u).val 0 1 = 0 from Matrix.diagonal_apply_ne _ (by decide)]
          exact zero_pow hmv_ne
        · change (specDiagSignGL u).val 1 0 ^ m (Sum.inl (1, 0)) = 0
          rw [show (specDiagSignGL u).val 1 0 = 0 from Matrix.diagonal_apply_ne _ (by decide)]
          exact zero_pow hmv_ne
        · exact (hnot.2.1 rfl).elim
        · exact (hnot.2.2.1 rfl).elim
        · change (specDiagSignGL u).inv 0 1 ^ m (Sum.inr (0, 1)) = 0
          rw [show (specDiagSignGL u).inv 0 1 = 0 from Matrix.diagonal_apply_ne _ (by decide)]
          exact zero_pow hmv_ne
        · change (specDiagSignGL u).inv 1 0 ^ m (Sum.inr (1, 0)) = 0
          rw [show (specDiagSignGL u).inv 1 0 = 0 from Matrix.diagonal_apply_ne _ (by decide)]
          exact zero_pow hmv_ne
        · exact (hnot.2.2.2 rfl).elim
    have h1_in : (1 : Matrix.GeneralLinearGroup (Fin 2) (ZMod ℓ)) ∈
        reducedImage (signGroupSharedModel.M_padic ℓ) :=
      ⟨1, (signGroupSharedModel.M_padic ℓ).one_mem, map_one _⟩
    have hm1_in : specDiagSignGL (-1 : (ZMod ℓ)ˣ) ∈
        reducedImage (signGroupSharedModel.M_padic ℓ) := by
      refine ⟨specDiagSignGL (Units.map (Int.castRingHom ℤ_[ℓ]).toMonoidHom (-1)),
        ⟨-1, rfl⟩, ?_⟩
      apply Units.ext; ext i j
      change PadicInt.toZMod ((specDiagSignGL (Units.map (Int.castRingHom ℤ_[ℓ]).toMonoidHom (-1))).val i j) = _
      fin_cases i <;> fin_cases j <;> simp [specDiagSignGL]
    have hg1 : evalGL g (1 : Matrix.GeneralLinearGroup (Fin 2) (ZMod ℓ)) = 0 := by
      have hspec1 : specDiagSignGL (1 : (ZMod ℓ)ˣ) = 1 := by
        apply Units.ext; ext i j; fin_cases i <;> fin_cases j <;> simp [specDiagSignGL]
      rw [← hspec1, hdiag_eval_eq 1, hspec1]
      exact hf.2 1 h1_in
    have hgm1 : evalGL g (specDiagSignGL (-1 : (ZMod ℓ)ˣ)) = 0 := by
      rw [hdiag_eval_eq (-1)]
      exact hf.2 _ hm1_in
    set S_even : ZMod ℓ := Finset.univ.sum fun m : signDiagMonoValid D =>
      if Even (signMonoParity m.1) then g.coeff m.1 else 0
    set S_odd : ZMod ℓ := Finset.univ.sum fun m : signDiagMonoValid D =>
      if Even (signMonoParity m.1) then 0 else g.coeff m.1
    have hg_as_univ : g = Finset.univ.sum fun m : signDiagMonoValid D =>
        MvPolynomial.monomial m.1 (g.coeff m.1) := by
      have hattach : (Finset.univ.sum fun m : signDiagMonoValid D =>
          MvPolynomial.monomial m.1 (g.coeff m.1)) =
          (signDiagMonoValid D).sum fun m => MvPolynomial.monomial m (g.coeff m) := by
        rw [Finset.univ_eq_attach]
        exact Finset.sum_attach (signDiagMonoValid D) (fun m => MvPolynomial.monomial m (g.coeff m))
      rw [hattach]
      conv_lhs => rw [MvPolynomial.as_sum g]
      refine Finset.sum_subset hg_sub fun m _ hmnot => ?_
      rw [MvPolynomial.notMem_support_iff.mp hmnot]
      simp
    have hsum_add : S_even + S_odd = 0 := by
      have h1 : evalGL g (1 : Matrix.GeneralLinearGroup (Fin 2) (ZMod ℓ)) = S_even + S_odd := by
        conv_lhs => rw [hg_as_univ]
        unfold evalGL evalMatInv
        rw [map_sum, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun m _ => ?_
        have hm1 := (signGroup_eval_monomial (R := ZMod ℓ) m.1 (signDiag_supp m.2)).1
        have hcm : evalGL (MvPolynomial.monomial m.1 (g.coeff m.1))
            (1 : Matrix.GeneralLinearGroup (Fin 2) (ZMod ℓ)) = g.coeff m.1 := by
          have hmon : MvPolynomial.monomial m.1 (g.coeff m.1) =
              MvPolynomial.C (g.coeff m.1) * MvPolynomial.monomial m.1 1 := by
            rw [MvPolynomial.C_mul_monomial, mul_one]
          rw [hmon]
          unfold evalGL evalMatInv
          rw [map_mul, MvPolynomial.eval_C]
          exact (congrArg (g.coeff m.1 * ·) hm1).trans (mul_one _)
        change evalGL (MvPolynomial.monomial m.1 (g.coeff m.1))
            (1 : Matrix.GeneralLinearGroup (Fin 2) (ZMod ℓ)) = _
        rw [hcm]
        split_ifs <;> simp
      rw [← h1, hg1]
    have hsum_sub : S_even - S_odd = 0 := by
      have h2 : evalGL g (specDiagSignGL (-1 : (ZMod ℓ)ˣ)) = S_even - S_odd := by
        conv_lhs => rw [hg_as_univ]
        unfold evalGL evalMatInv
        rw [map_sum, ← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun m _ => ?_
        have hmm := (signGroup_eval_monomial (R := ZMod ℓ) m.1 (signDiag_supp m.2)).2
        have hcm : evalGL (MvPolynomial.monomial m.1 (g.coeff m.1))
            (specDiagSignGL (-1 : (ZMod ℓ)ˣ)) =
            g.coeff m.1 * (if Even (signMonoParity m.1) then 1 else -1) := by
          have hmon : MvPolynomial.monomial m.1 (g.coeff m.1) =
              MvPolynomial.C (g.coeff m.1) * MvPolynomial.monomial m.1 1 := by
            rw [MvPolynomial.C_mul_monomial, mul_one]
          rw [hmon]
          unfold evalGL evalMatInv
          rw [map_mul, MvPolynomial.eval_C]
          exact congrArg (g.coeff m.1 * ·) hmm
        change evalGL (MvPolynomial.monomial m.1 (g.coeff m.1))
            (specDiagSignGL (-1 : (ZMod ℓ)ˣ)) = _
        rw [hcm]
        split_ifs <;> ring
      rw [← h2, hgm1]
    have h2ne : (2 : ZMod ℓ) ≠ 0 := by
      intro h0
      have h2dvd : ℓ ∣ 2 := (ZMod.natCast_eq_zero_iff 2 ℓ).mp (by simpa using h0)
      exact hndvd h2dvd
    have hSev0 : S_even = 0 := by
      have h2s : (2 : ZMod ℓ) * S_even = 0 := by linear_combination hsum_add + hsum_sub
      exact (mul_eq_zero.mp h2s).resolve_left h2ne
    have hSodd0 : S_odd = 0 := by linear_combination hsum_add - hSev0
    refine ⟨fun i => g.coeff (e.symm i).1, ?_⟩
    have hpsi_single : ∀ i : Fin (signDiagMonoValid D).card,
        Finset.univ.sum (fun j : Fin (signDiagMonoValid D).card =>
          MvPolynomial.C ((Pi.single i (1 : ℤ) : Fin (signDiagMonoValid D).card → ℤ) j) *
            signGroupBasis (e.symm j).1) = signGroupBasis (e.symm i).1 := fun i => by
      rw [Finset.sum_eq_single i]
      · simp
      · intro j _ hji; simp [Pi.single_eq_of_ne hji]
      · intro hi; exact (hi (Finset.mem_univ i)).elim
    have hrhs_eq :
        (Finset.univ.sum fun i : Fin (signDiagMonoValid D).card =>
          MvPolynomial.C (g.coeff (e.symm i).1) *
            redMatInvPoly ℓ (Finset.univ.sum fun j : Fin (signDiagMonoValid D).card =>
              MvPolynomial.C ((Pi.single i (1 : ℤ) : Fin (signDiagMonoValid D).card → ℤ) j) *
                signGroupBasis (e.symm j).1)) =
        Finset.univ.sum fun i : Fin (signDiagMonoValid D).card =>
          MvPolynomial.C (g.coeff (e.symm i).1) * redMatInvPoly ℓ (signGroupBasis (e.symm i).1) :=
      Finset.sum_congr rfl fun i _ => by rw [hpsi_single i]
    change g = Finset.univ.sum fun i : Fin (signDiagMonoValid D).card =>
      MvPolynomial.C (g.coeff (e.symm i).1) *
        redMatInvPoly ℓ (Finset.univ.sum fun j : Fin (signDiagMonoValid D).card =>
          MvPolynomial.C ((Pi.single i (1 : ℤ) : Fin (signDiagMonoValid D).card → ℤ) j) *
            signGroupBasis (e.symm j).1)
    rw [hrhs_eq]
    have hrew : (Finset.univ.sum fun i : Fin (signDiagMonoValid D).card =>
        MvPolynomial.C (g.coeff (e.symm i).1) * redMatInvPoly ℓ (signGroupBasis (e.symm i).1)) =
        Finset.univ.sum fun m : signDiagMonoValid D =>
          MvPolynomial.C (g.coeff m.1) * redMatInvPoly ℓ (signGroupBasis m.1) := by
      refine Fintype.sum_equiv e.symm _ _ fun i => rfl
    rw [hrew]
    have hsplit : (Finset.univ.sum fun m : signDiagMonoValid D =>
        MvPolynomial.C (g.coeff m.1) * redMatInvPoly ℓ (signGroupBasis m.1)) =
        (Finset.univ.sum fun m : signDiagMonoValid D => MvPolynomial.monomial m.1 (g.coeff m.1)) -
        MvPolynomial.C S_even -
        MvPolynomial.C S_odd * MvPolynomial.X (Sum.inl (0, 0)) := by
      have hterm : ∀ m : signDiagMonoValid D,
          MvPolynomial.C (g.coeff m.1) * redMatInvPoly ℓ (signGroupBasis m.1) =
            MvPolynomial.monomial m.1 (g.coeff m.1) -
            MvPolynomial.C (if Even (signMonoParity m.1) then g.coeff m.1 else 0) -
            MvPolynomial.C (if Even (signMonoParity m.1) then 0 else g.coeff m.1) *
              MvPolynomial.X (Sum.inl (0, 0)) := by
        intro m
        unfold signGroupBasis redMatInvPoly
        split_ifs with hev
        · rw [map_sub, MvPolynomial.map_monomial, (Int.castRingHom (ZMod ℓ)).map_one,
            (MvPolynomial.map (Int.castRingHom (ZMod ℓ))).map_one, mul_sub, mul_one,
            MvPolynomial.C_mul_monomial, mul_one, map_zero, zero_mul, sub_zero]
        · rw [map_sub, MvPolynomial.map_monomial, (Int.castRingHom (ZMod ℓ)).map_one,
            MvPolynomial.map_X, mul_sub, MvPolynomial.C_mul_monomial, mul_one, map_zero, sub_zero]
      rw [Finset.sum_congr rfl fun m _ => hterm m, Finset.sum_sub_distrib, Finset.sum_sub_distrib]
      have hCev : (Finset.univ.sum fun m : signDiagMonoValid D =>
          (MvPolynomial.C (σ := MatInvVar 2)) (if Even (signMonoParity m.1) then g.coeff m.1 else 0)) =
          (MvPolynomial.C (σ := MatInvVar 2)) S_even :=
        (map_sum (MvPolynomial.C (σ := MatInvVar 2)) _ _).symm
      have hCodd : (Finset.univ.sum fun m : signDiagMonoValid D =>
          (MvPolynomial.C (σ := MatInvVar 2)) (if Even (signMonoParity m.1) then 0 else g.coeff m.1) *
            MvPolynomial.X (Sum.inl (0, 0))) =
          (MvPolynomial.C (σ := MatInvVar 2)) S_odd * MvPolynomial.X (Sum.inl (0, 0)) := by
        rw [← Finset.sum_mul, ← map_sum]
      rw [hCev, hCodd]
    rw [hsplit, hSev0, hSodd0, map_zero, zero_mul, sub_zero, sub_zero]
    exact hg_as_univ
  hpsi_equivariant := fun _ _ _ _ _ _ =>
    ⟨1, 1, ⟨1, (signGroupSharedModel.M_padic _).one_mem, map_one _⟩,
      fun _ _ => by simp [signTrivStableKernel]⟩

/-- Concrete `FinitelyGeneratedSpecializationInputFromSharedModel 2` on `signGroupSharedModel`
(`M_complex = {1, diag(-1, 1)}`, `GammaGeneric = M_padic`). -/
noncomputable def signGroupFGShared : FinitelyGeneratedSpecializationInputFromSharedModel 2 where
  specialRes := signGroupResShared
  GammaGeneric := signGroupSharedModel.M_padic
  hSpecial_le_Generic := fun _ _ => le_rfl
  hGeneric_le_M := fun _ _ => le_rfl

/-- **Positive-Rank (`n = 2, transcRank = 1`) Paired `fg` + `br` Witness (for `nonvacuity_witnesses`
clause 13 and firing `thm_1_2_1_via_whole_quotient_minor`):**
Pairs `signGroupFGShared` (`n = 2`, `M_complex = {1, diag(-1, 1)}`) directly with
`positiveRankGeometricBrauerWitness` (`transcRank = 1`, `W_transc = ℂ · e_0`, `BrGeom = ZMod 2 × ZMod 3`,
`L_Br = 3`, `U = id` at `ℓ = 3`, nonzero `GalK`-invariant `(1, 0)`). -/
theorem positiveRankGeometricBrauer_paired_witness :
    ∃ (fg : FinitelyGeneratedSpecializationInputFromSharedModel 2)
      (br : GeometricBrauerInputC97 2 fg.specialRes.model.M_complex fg.GammaGeneric),
      br.transcRank = 1 ∧
      let _ := br.instAddCommGroup
      let _ := br.instGroupGalK
      let _ := br.instDistribMulActionK
      ∃ b : br.BrGeom, b ≠ 0 ∧ ∀ g : br.GalK, g • b = b :=
  ⟨signGroupFGShared, positiveRankGeometricBrauerWitness,
    positiveRankGeometricBrauerWitness_nontrivial.1,
    positiveRankGeometricBrauerWitness_nontrivial.2⟩

/-- Direct firing of `thm_1_2_1_via_whole_quotient_minor` on the positive-rank `n = 2, transcRank = 1`
pair `(signGroupFGShared, positiveRankGeometricBrauerWitness)`. -/
theorem positiveRankGeometricBrauer_fires_thm_1_2_1 :
    let br := positiveRankGeometricBrauerWitness
    let _ := br.instAddCommGroup
    let _ := br.instGroupGalK
    let _ := br.instDistribMulActionK
    Finite { b : br.BrGeom // ∀ g : br.GalK, g • b = b } ∧
    ∃ L_all : ℕ, ∀ (ℓ : ℕ) [Fact ℓ.Prime], L_all ≤ ℓ →
      let P_mod : Matrix (Fin br.transcRank) (Fin 2) (ZMod ℓ) :=
        br.P_quot.map (Int.castRingHom (ZMod ℓ))
      let S_mod : Matrix (Fin 2) (Fin br.transcRank) (ZMod ℓ) :=
        br.S_sec.map (Int.castRingHom (ZMod ℓ))
      ∀ w : Fin br.transcRank → ZMod ℓ,
        (∀ g ∈ reducedImage (signGroupFGShared.GammaGeneric ℓ),
          P_mod.mulVec (twistedAmbientActionMod br.t_tate br.τ_tate g (S_mod.mulVec w) -
            S_mod.mulVec w) = 0) →
        w = 0 :=
  thm_1_2_1_via_whole_quotient_minor signGroupFGShared positiveRankGeometricBrauerWitness

/-- **Extra-Coordinate Order-`2` Augmented Witness (`Theorem11GaloisFieldExtensionInput 0`) Non-Vacuously
Firing the Quantified §2 Augmented Dyadic Frattini Clause (`v1:177--196`):**
Constructs a `Theorem11GaloisFieldExtensionInput 0` with `K = K' = ℚ`, `Pi1 = Gal(ℚ(√2)/ℚ)` (order `2`),
order-`2` action PURELY in the extra Tate coordinate `ℤ_[ℓ]ˣ` (`ρ_aug ℓ σ = (1, ±1)`), and trivial
projection (`projOffTate = 1`, compatible with `hExceptional_semisimple` at `ℓ = 2`).
Proves:
1. `restrictedAugImage inp.ρ_aug K' 2 ≠ ⊥` (nontrivial order-`2` augmented `2`-adic image BEFORE projection),
2. `restrictedProjImage inp.ρ_aug K' 2 = ⊥` (trivial projected image),
3. Non-vacuously instantiates the quantified §2 Frattini clause of
   `thm_1_1_combined_with_further_ext_and_dyadic_frattini inp` at `k = ℚ`! -/
theorem tateSignAugTheorem11Witness_fires_dyadic_frattini :
    ∃ (inp : Theorem11GaloisFieldExtensionInput 0),
      letI := inp.instFieldK
      letI := inp.instFieldKbar
      letI := inp.instAlgebraKKbar
      letI := inp.instGroupCompQ
      letI := inp.instTopCompQ
      letI := inp.instDiscreteCompQ
      letI := inp.instFieldk
      letI := inp.instFieldkbar
      letI := inp.instAlgebrakkbar
      letI := inp.instGroupPi1
      let K' := commonExtField inp.compQuot inp.hcompQuot_cont
      restrictedAugImage inp.ρ_aug K' 2 ≠ ⊥ ∧
      restrictedProjImage inp.ρ_aug K' 2 = ⊥ ∧
      ∃ (ρ_aug_pi1_2 : inp.Pi1 →* (Matrix.GeneralLinearGroup (Fin 0) ℤ_[2] × ℤ_[2]ˣ)),
        (ρ_aug_pi1_2.comp inp.ι_s).range = restrictedAugImage inp.ρ_aug K' 2 ∧
        (ρ_aug_pi1_2.comp inp.ι_s).range.map (projOffTate ℤ_[2]) = restrictedProjImage inp.ρ_aug K' 2 := by
  classical
  let f : Polynomial ℚ := Polynomial.X ^ 2 - Polynomial.C 2
  have hf_irred : Irreducible f := poly_X_sq_sub_two_irred_spec
  have hf_monic : f.Monic := by
    change (Polynomial.X ^ 2 - Polynomial.C (2 : ℚ)).Monic; monicity!
  have hf_deg : f.degree ≠ 0 := by
    have hnd : f.natDegree = 2 := by
      change (Polynomial.X ^ 2 - Polynomial.C (2 : ℚ)).natDegree = 2; compute_degree!
    rw [Polynomial.degree_eq_natDegree hf_monic.ne_zero, hnd]; decide
  obtain ⟨r, hr⟩ := IsAlgClosed.exists_root (f.map (algebraMap ℚ (AlgebraicClosure ℚ))) (by
    rwa [Polynomial.degree_map])
  have hr_sq : r ^ 2 = 2 := by
    rw [Polynomial.IsRoot, Polynomial.eval_map] at hr
    simpa [f, sub_eq_zero] using hr
  have hr_minpoly : minpoly ℚ r = f := by
    refine (minpoly.eq_of_irreducible_of_monic hf_irred ?_ hf_monic).symm
    change Polynomial.aeval r (Polynomial.X ^ 2 - Polynomial.C (2 : ℚ)) = 0
    simp [hr_sq]
  let L : IntermediateField ℚ (AlgebraicClosure ℚ) := IntermediateField.adjoin ℚ {r}
  have hr_int : IsIntegral ℚ r := ⟨f, hf_monic, by
    change Polynomial.aeval r (Polynomial.X ^ 2 - Polynomial.C (2 : ℚ)) = 0; simp [hr_sq]⟩
  have hL_fin : FiniteDimensional ℚ L := IntermediateField.adjoin.finiteDimensional hr_int
  have hL_finrank : Module.finrank ℚ L = 2 := by
    rw [IntermediateField.adjoin.finrank hr_int, hr_minpoly]
    change (Polynomial.X ^ 2 - Polynomial.C (2 : ℚ)).natDegree = 2; compute_degree!
  have hL_normal : Normal ℚ L := by
    refine normal_iff.mpr fun x => ⟨Algebra.IsIntegral.isIntegral x, ?_⟩
    have hdeg_le : (minpoly ℚ (x : L)).natDegree ≤ 2 := by
      have hxi : IsIntegral ℚ x := Algebra.IsIntegral.isIntegral x
      have h := IntermediateField.adjoin.finrank hxi
      have hle : Module.finrank ℚ (IntermediateField.adjoin ℚ ({x} : Set L)) ≤
          Module.finrank ℚ L :=
        Submodule.finrank_le (IntermediateField.adjoin ℚ ({x} : Set L)).toSubalgebra.toSubmodule
      omega
    have hxi : IsIntegral ℚ x := Algebra.IsIntegral.isIntegral x
    have hne : minpoly ℚ x ≠ 0 := minpoly.ne_zero hxi
    have hrootx : Polynomial.aeval x (minpoly ℚ x) = 0 := minpoly.aeval ℚ x
    have hX_sub_dvd : (Polynomial.X - Polynomial.C x) ∣
        (minpoly ℚ x).map (algebraMap ℚ L) := by
      rw [Polynomial.dvd_iff_isRoot, Polynomial.IsRoot, Polynomial.eval_map]
      exact hrootx
    rcases hX_sub_dvd with ⟨q, hq⟩
    have hq_deg : q.natDegree ≤ 1 := by
      have hmap_ne : (minpoly ℚ x).map (algebraMap ℚ L) ≠ 0 := Polynomial.map_ne_zero hne
      have hq_ne : q ≠ 0 := fun h0 => hmap_ne (by rw [hq, h0, mul_zero])
      have hnd_mul : ((minpoly ℚ x).map (algebraMap ℚ L)).natDegree =
          (Polynomial.X - Polynomial.C x).natDegree + q.natDegree := by
        rw [hq, Polynomial.natDegree_mul (Polynomial.X_sub_C_ne_zero x) hq_ne]
      rw [Polynomial.natDegree_map, Polynomial.natDegree_X_sub_C] at hnd_mul
      omega
    rw [hq]
    exact (Polynomial.Splits.X_sub_C _).mul (Polynomial.Splits.of_natDegree_le_one hq_deg)
  have hL_gal : IsGalois ℚ L := { to_isSeparable := inferInstance, to_normal := hL_normal }
  have hcard_L : Nat.card (L ≃ₐ[ℚ] L) = 2 := by
    rw [IsGalois.card_aut_eq_finrank, hL_finrank]
  have : Finite (L ≃ₐ[ℚ] L) := Nat.finite_of_card_ne_zero (by omega)
  have hcard_ne1 : ∃ τ₀ : L ≃ₐ[ℚ] L, τ₀ ≠ 1 := by
    by_contra hall; push Not at hall
    have : Subsingleton (L ≃ₐ[ℚ] L) := ⟨fun a b => by rw [hall a, hall b]⟩
    have h1 : Nat.card (L ≃ₐ[ℚ] L) = 1 := Nat.card_unique
    omega
  rcases hcard_ne1 with ⟨τ₀, hτ₀⟩
  have hcases : ∀ τ : L ≃ₐ[ℚ] L, τ = 1 ∨ τ = τ₀ := by
    intro τ; by_contra hneither; push Not at hneither
    have hge3 : 3 ≤ Nat.card (L ≃ₐ[ℚ] L) := by
      let _ : Fintype (L ≃ₐ[ℚ] L) := Fintype.ofFinite _
      rw [Nat.card_eq_fintype_card]
      have hc := Finset.card_le_card (Finset.subset_univ ({1, τ₀, τ} : Finset (L ≃ₐ[ℚ] L)))
      rw [Finset.card_univ] at hc
      have h3 : ({1, τ₀, τ} : Finset (L ≃ₐ[ℚ] L)).card = 3 := by
        rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_singleton]
        · simp [hneither.2.symm]
        · simp [hτ₀.symm, hneither.1.symm]
      omega
    omega
  have hτ₀_sq : τ₀ * τ₀ = 1 := by
    rcases hcases (τ₀ * τ₀) with h1 | h2
    · exact h1
    · exfalso; exact hτ₀ (mul_left_cancel (h2.trans (mul_one τ₀).symm))
  let sgn : (L ≃ₐ[ℚ] L) →* ℤˣ :=
    { toFun := fun τ => if τ = 1 then 1 else -1
      map_one' := by simp
      map_mul' := fun a b => by
        rcases hcases a with rfl | rfl <;> rcases hcases b with rfl | rfl <;>
          simp [hτ₀, hτ₀_sq] }
  let restrictL : (AlgebraicClosure ℚ ≃ₐ[ℚ] AlgebraicClosure ℚ) →* (L ≃ₐ[ℚ] L) :=
    AlgEquiv.restrictNormalHom (K₁ := AlgebraicClosure ℚ) L
  have hrestrictL_surj : Function.Surjective restrictL :=
    AlgEquiv.restrictNormalHom_surjective (AlgebraicClosure ℚ)
  let _ : TopologicalSpace PUnit := ⊥
  have : DiscreteTopology PUnit := ⟨rfl⟩
  let compQuot : (AlgebraicClosure ℚ ≃ₐ[ℚ] AlgebraicClosure ℚ) →* PUnit := 1
  have hcomp_cont : Continuous compQuot := continuous_const
  have hK'_fix_top : (commonExtField compQuot hcomp_cont).fixingSubgroup = ⊤ := by
    rw [commonExtField_fixingSubgroup compQuot hcomp_cont]
    ext σ; simp [compQuot]
  let model0 : SharedRationalModel 0 :=
    { defEqs := ∅
      M_complex := {1}
      M_padic := fun _ _ => ⊥
      hM_complex_iff_defEqs := fun g => ⟨fun _ _ h => h.elim, fun _ => Subsingleton.elim g 1⟩
      hM_padic_iff_defEqs := fun _ _ g => ⟨fun _ _ h => h.elim, fun _ => Subsingleton.elim g 1⟩ }
  let res0 : ResidualEquationsInputFromSharedModel 0 :=
    { model := model0
      Gamma := fun _ _ => ⊥
      hGamma_le_M := fun _ _ => le_rfl
      weights := fun _ => {0}
      badFrobFactor := fun _ => 1
      hbadFrobFactor_pos := fun _ => Nat.zero_lt_one
      frobCharPoly := fun _ _ => Polynomial.X - 1
      hfrob_coprime := fun _ i j hi hj hne => by
        simp only [Finset.mem_singleton] at hi hj; exact absurd (hi.trans hj.symm) hne
      frobOp := fun _ _ _ _ => LinearMap.id
      hfrobOp_preserves := fun _ _ _ _ _ hf => hf
      hfrobOp_annihil := fun _ _ _ _ _ _ => by simp
      auxRank := fun _ _ => 0
      auxInput := fun _ _ => signTrivStableKernel 0
      auxMinor := fun _ _ => 1
      hauxMinor_ne := fun _ _ _ => one_ne_zero
      psi := fun _ _ => 0
      hpsi_lam := fun _ _ _ => by simp [signTrivStableKernel, evalMatInv]
      hpsi_annihilator := fun _ _ _ _ _ => ⟨by simp, fun _ _ => by simp [evalGL, evalMatInv]⟩
      blockId := fun i => Fin.elim0 i
      hOffBlock_vanish := fun a => Fin.elim0 a
      hpsi_deg := fun _ _ _ i => Fin.elim0 i
      hpsi_block_proj_surj := fun _ _ _ ℓ _ _ _ _ f hf _ => by
        refine ⟨fun i => Fin.elim0 i, ?_⟩
        have hf0 : f = 0 := by
          have hC : f = MvPolynomial.C (f.coeff 0) := by
            apply MvPolynomial.ext
            intro s
            have hs0 : s = 0 := by ext v; rcases v with ⟨a, _⟩ | ⟨a, _⟩ <;> exact Fin.elim0 a
            subst hs0
            simp [MvPolynomial.coeff_C]
          have hev : evalGL f (1 : Matrix.GeneralLinearGroup (Fin 0) (ZMod ℓ)) = 0 :=
            hf.2 1 ⟨1, rfl, map_one _⟩
          have hc0 : f.coeff 0 = 0 := by
            conv_lhs at hev => rw [hC]
            simpa [evalGL, evalMatInv] using hev
          rw [hC, hc0, map_zero]
        simp [hf0]
      hpsi_equivariant := fun _ _ _ _ _ _ => ⟨1, 1, ⟨1, rfl, map_one _⟩, fun _ _ => by simp⟩ }
  let tor0 : TorusQuotientInputC97 0 model0.M_padic (fun _ _ => ⊥) :=
    { dimT := 0
      S_padic := fun _ _ => ⊥
      hS_le_M := fun _ _ => le_rfl
      T_padic := fun _ _ => PUnit
      instGroupT := fun _ _ => inferInstance
      instTopT := fun _ _ => ⊥
      instTopGroupT := fun _ _ =>
        let _ : TopologicalSpace PUnit := ⊥
        { continuous_mul := continuous_of_discreteTopology
          continuous_inv := continuous_of_discreteTopology }
      instCompactT := fun _ _ => Finite.compactSpace
      quotHom := fun _ _ => 1
      hquotHom_ker := fun _ _ => by
        ext ⟨x, hx⟩
        have hx1 : x = 1 := hx
        subst hx1
        exact iff_of_true rfl rfl
      b_split := 1
      hb_split := Nat.zero_lt_one
      L_T := 2
      C_CM := 1
      hC_CM := Nat.zero_lt_one
      hTorus_good := fun _ _ _ _ =>
        ⟨PUnit, inferInstance, ⊤, 1, 1, PUnit, inferInstance, inferInstance, 1, ℚ, inferInstance,
          { toFun := fun _ => Fin.elim0
            map_one' := by ext i; exact Fin.elim0 i
            map_mul' := fun _ _ => by ext i; exact Fin.elim0 i },
          inferInstance, by simp, by intro x _; simp, fun _ => ⟨PUnit.unit, rfl⟩,
          fun _ => rfl, isClosed_discrete _, fun _ _ => by simp,
          fun _ _ _ => rfl⟩
      hTorus_bad := fun _ _ _ =>
        ⟨PUnit, inferInstance, ⊤, 1, inferInstance, isOpen_discrete _, by intro x _; simp⟩ }
  let ss0 : SemisimpleReductionInputFromTangentAndBezout 0 model0.M_complex model0.M_padic
      tor0.S_padic (fun _ _ => ⊥) :=
    { dimS := 0
      C_S := 1
      hC_S := Nat.zero_lt_one
      E_def := 1
      J_jordan := 1
      hJ_jordan_pos := le_rfl
      L_S := 5
      hE_lt_LS := by decide
      hJ_lt_LS := by decide
      D_ss := 2
      hD_ss := by decide
      hComm_in_S := fun _ _ _ _ _ _ _ => Subsingleton.elim _ 1
      hNoether_card := fun ℓ _ _ => by
        have : Subsingleton (reducedImage (tor0.S_padic ℓ)) :=
          ⟨fun a b => Subtype.ext (Subsingleton.elim a.1 b.1)⟩
        rw [Nat.card_unique]; simp
      hJordan_complex := fun m hm G _ => by
        have hm0 : m = 0 := Nat.eq_zero_of_le_zero hm
        subst hm0
        refine ⟨⊤, inferInstance, fun x y => ?_, by simp⟩
        apply Subtype.ext; apply Subtype.ext; apply Units.ext; ext i; exact Fin.elim0 i
      hGamma_closed := fun ℓ _ _ _ => by
        have heq : { A : Matrix (Fin 0) (Fin 0) ℤ_[ℓ] |
            ∃ g ∈ (⊥ : Subgroup (Matrix.GeneralLinearGroup (Fin 0) ℤ_[ℓ])), g.val = A } = {1} := by
          ext A; constructor
          · intro _; exact Subsingleton.elim A 1
          · intro _; exact ⟨1, Subgroup.one_mem _, Subsingleton.elim _ _⟩
        rw [heq]; exact isClosed_singleton
      hLie_tangent := fun ℓ _ _ _ _ =>
        ⟨∅, ∅, ⊥, ⊥, by simp, fun _ h => h.elim, fun _ h => h.elim,
          fun Y _ => Subsingleton.elim Y 0, fun _ hY _ => hY,
          fun _ _ X _ => by simp [Subsingleton.elim X 0],
          fun F hF Y _ => by
            have h0 : Y = 0 := Subsingleton.elim Y 0
            subst h0
            have hC : redMatInvPoly ℓ F = MvPolynomial.C ((redMatInvPoly ℓ F).coeff 0) := by
              apply MvPolynomial.ext; intro s
              have hs0 : s = 0 := by ext v; rcases v with ⟨a, _⟩ | ⟨a, _⟩ <;> exact Fin.elim0 a
              subst hs0; simp [MvPolynomial.coeff_C]
            rw [evalDualTangent, hC]
            simp [evalGL, evalMatInv],
          by simp, fun _ h => h.elim, fun Y _ => Subsingleton.elim Y 0⟩
      hExceptional_semisimple := fun ℓ _ _ => by
        refine ⟨?_, ?_, ?_, ?_⟩
        · have heq : ((tor0.S_padic ℓ : Subgroup (Matrix.GeneralLinearGroup (Fin 0) ℤ_[ℓ])) :
              Set (Matrix.GeneralLinearGroup (Fin 0) ℤ_[ℓ])) = {1} := by
            ext g; exact iff_of_true (Subsingleton.elim g 1 ▸ Subgroup.one_mem _) (Subsingleton.elim g 1)
          rw [heq]; exact isClosed_singleton
        · have heq : ((⊥ : Subgroup (Matrix.GeneralLinearGroup (Fin 0) ℤ_[ℓ])) :
              Set (Matrix.GeneralLinearGroup (Fin 0) ℤ_[ℓ])) = {1} := by
            ext g; simp [Subsingleton.elim g 1]
          rw [heq]; exact isClosed_singleton
        · have hbot : padicTangentLieSubmodule ((tor0.S_padic ℓ).map (padicGLToQℓ 0 ℓ)) = ⊥ :=
            (Submodule.eq_bot_iff _).mpr fun X _ => Subsingleton.elim X 0
          rw [hbot]; simp
        · intro Γ₀ _ B a hB g hg
          rcases hg with ⟨x, _, rfl⟩
          have hx1 : x = 1 := Subsingleton.elim x 1
          subst hx1
          simpa using hB 1 Γ₀.one_mem }
  let alg0 : SemisimpleAlgebraInputFromSmithProj 0 model0.M_complex
      (restrictedProjImage (fun ℓ _ => MonoidHom.prod 1
        ((Units.map (Int.castRingHom ℤ_[ℓ]).toMonoidHom).comp (sgn.comp restrictL)))
        (commonExtField compQuot hcomp_cont)) :=
    { algQ := ⊥
      hNatural_semisimple_Q := by
        rw [isSemisimpleModule_iff]
        refine ⟨fun N => ⟨⊥, ?_⟩⟩
        rw [isCompl_iff]
        refine ⟨disjoint_bot_right, ?_⟩
        rw [codisjoint_iff, eq_top_iff]
        intro v _
        have hv0 : v = 0 := Subsingleton.elim v 0
        rw [hv0]; exact Submodule.zero_mem _
      hAnn_iff := fun y => ⟨fun _ _ _ => by simp, fun _ _ _ => by simp⟩ }
  let ρ_aug : ∀ (ℓ : ℕ) [Fact ℓ.Prime],
      (AlgebraicClosure ℚ ≃ₐ[ℚ] AlgebraicClosure ℚ) →*
        (Matrix.GeneralLinearGroup (Fin 0) ℤ_[ℓ] × ℤ_[ℓ]ˣ) := fun ℓ _ =>
    MonoidHom.prod 1 ((Units.map (Int.castRingHom ℤ_[ℓ]).toMonoidHom).comp (sgn.comp restrictL))
  let η_gen : (commonExtField compQuot hcomp_cont).fixingSubgroup →* (L ≃ₐ[ℚ] L) :=
    restrictL.comp (commonExtField compQuot hcomp_cont).fixingSubgroup.subtype
  have hη_gen_surj : Function.Surjective η_gen := by
    intro τ
    rcases hrestrictL_surj τ with ⟨σ, rfl⟩
    exact ⟨⟨σ, by rw [hK'_fix_top]; trivial⟩, rfl⟩
  let inp : Theorem11GaloisFieldExtensionInput 0 :=
    { K := ℚ
      instFieldK := inferInstance
      Kbar := AlgebraicClosure ℚ
      instFieldKbar := inferInstance
      instAlgebraKKbar := inferInstance
      instIsGaloisKKbar := inferInstance
      CompQ := PUnit
      instGroupCompQ := inferInstance
      instFiniteCompQ := inferInstance
      instTopCompQ := ⊥
      instDiscreteCompQ := ⟨rfl⟩
      compQuot := compQuot
      hcompQuot_cont := hcomp_cont
      ρ_aug := ρ_aug
      M_aug_full := fun ℓ _ => (ρ_aug ℓ).range
      M_aug_id := fun ℓ _ => (ρ_aug ℓ).range
      hρ_aug_in_full := fun ℓ _ σ => ⟨σ, rfl⟩
      compMap := fun _ _ => 1
      hcompMap_ker := fun ℓ _ => by ext x; simp
      hcompMap_comm := fun _ _ _ => rfl
      specialRes := res0
      hM_aug_proj_le := fun ℓ _ => by
        rintro g _; exact Subsingleton.elim g 1
      k := ℚ
      instFieldk := inferInstance
      kbar := AlgebraicClosure ℚ
      instFieldkbar := inferInstance
      instAlgebrakkbar := inferInstance
      k' := ⊥
      Pi1 := L ≃ₐ[ℚ] L
      instGroupPi1 := inferInstance
      η_gen := η_gen
      hη_gen_surj := hη_gen_surj
      ι_s := restrictL
      ρ_pi1 := fun _ _ => 1
      hρ_aug_factor := fun _ _ _ => rfl
      ρ_special_raw := fun _ _ => 1
      pathMat := fun _ _ => 1
      hpath_transport := fun _ _ _ => by simp
      hspecialRes_eq := fun ℓ _ => by
        change (⊥ : Subgroup (Matrix.GeneralLinearGroup (Fin 0) ℤ_[ℓ])) = _
        symm
        rw [Subgroup.eq_bot_iff_forall]
        rintro g _; exact Subsingleton.elim g 1
      tor := tor0
      ss := ss0
      alg := alg0 }
  let _ : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  let ρ_aug_pi1_2 : (L ≃ₐ[ℚ] L) →* (Matrix.GeneralLinearGroup (Fin 0) ℤ_[2] × ℤ_[2]ˣ) :=
    MonoidHom.prod 1 ((Units.map (Int.castRingHom ℤ_[2]).toMonoidHom).comp sgn)
  have haug_ne_bot : restrictedAugImage inp.ρ_aug (commonExtField compQuot hcomp_cont) 2 ≠ ⊥ := by
    intro hbot
    rcases hrestrictL_surj τ₀ with ⟨σ, hσ⟩
    have hmem : inp.ρ_aug 2 σ ∈ restrictedAugImage inp.ρ_aug (commonExtField compQuot hcomp_cont) 2 :=
      ⟨σ, by rw [hK'_fix_top]; trivial, rfl⟩
    rw [hbot, Subgroup.mem_bot] at hmem
    have h2 : ((inp.ρ_aug 2 σ).2 : ℤ_[2]) = 1 := congrArg (fun p => p.2.val) hmem
    have hneg : (-1 : ℤ_[2]) = 1 := by simpa [inp, ρ_aug, sgn, hσ, hτ₀] using h2
    have h20 : (2 : ℤ_[2]) = 0 := by linear_combination hneg.symm
    exact (by norm_num : (2 : ℤ_[2]) ≠ 0) h20
  have hproj_eq_bot : restrictedProjImage inp.ρ_aug (commonExtField compQuot hcomp_cont) 2 = ⊥ := by
    rw [Subgroup.eq_bot_iff_forall]
    rintro g _; exact Subsingleton.elim g 1
  have hH_closed : IsClosed { p : Matrix (Fin 0) (Fin 0) ℤ_[2] × ℤ_[2] |
      ∃ g ∈ (ρ_aug_pi1_2.comp restrictL).range, (g.1.val, g.2.val) = p } := by
    have hset : { p : Matrix (Fin 0) (Fin 0) ℤ_[2] × ℤ_[2] |
        ∃ g ∈ (ρ_aug_pi1_2.comp restrictL).range, (g.1.val, g.2.val) = p } =
        { ((1 : Matrix (Fin 0) (Fin 0) ℤ_[2]), (1 : ℤ_[2])) } ∪
        { ((1 : Matrix (Fin 0) (Fin 0) ℤ_[2]), (-1 : ℤ_[2])) } := by
      ext p
      constructor
      · rintro ⟨_, ⟨σ, rfl⟩, rfl⟩
        rcases hcases (restrictL σ) with h1 | h2
        · left; simp [ρ_aug_pi1_2, sgn, h1]
        · right; simp [ρ_aug_pi1_2, sgn, h2, hτ₀]
      · rintro (rfl | rfl)
        · exact ⟨(1, 1), ⟨1, by simp [ρ_aug_pi1_2, sgn]⟩, rfl⟩
        · rcases hrestrictL_surj τ₀ with ⟨σ, hσ⟩
          refine ⟨ρ_aug_pi1_2 (restrictL σ), ⟨σ, rfl⟩, ?_⟩
          simp [ρ_aug_pi1_2, sgn, hσ, hτ₀]
    rw [hset]
    exact isClosed_singleton.union isClosed_singleton
  have hcomb := thm_1_1_combined_with_further_ext_and_dyadic_frattini inp
  rcases hcomb with ⟨K', hK'_eq, _, _, ⟨B, _, hPersist⟩, ⟨_, hPointwise⟩, _, hFrat_clause, hConn2⟩
  subst hK'_eq
  -- Local checks of the three §7.1 projections on the proper degree-2 extension `L = ℚ(√2) ≥ K'`
  -- (at `n = 0` the projected groups are trivial while only the extra coordinate sees a change in image):
  have hker_eq : inp.compQuot.ker = (⊥ : IntermediateField ℚ (AlgebraicClosure ℚ)).fixingSubgroup := by
    ext g
    constructor
    · intro _
      rintro ⟨_, q, rfl⟩
      exact g.commutes q
    · intro _
      exact Subsingleton.elim _ _
  have hK'_eq_bot : commonExtField inp.compQuot inp.hcompQuot_cont = ⊥ := by
    change IntermediateField.fixedField inp.compQuot.ker = ⊥
    rw [hker_eq]
    exact InfiniteGalois.fixedField_fixingSubgroup (⊥ : IntermediateField ℚ (AlgebraicClosure ℚ))
  have hK'L : commonExtField inp.compQuot inp.hcompQuot_cont ≤ L := by
    rw [hK'_eq_bot]; exact bot_le
  have hPersL := hPersist L hK'L
  have _hPersL_deg : Module.finrank (commonExtField inp.compQuot inp.hcompQuot_cont)
      (IntermediateField.extendScalars hK'L) = 2 := by
    have hbot_deg : Module.finrank ℚ (commonExtField inp.compQuot inp.hcompQuot_cont) = 1 := by
      rw [hK'_eq_bot]; exact IntermediateField.finrank_bot
    have hmul : Module.finrank ℚ (commonExtField inp.compQuot inp.hcompQuot_cont) *
        Module.finrank (commonExtField inp.compQuot inp.hcompQuot_cont)
          (IntermediateField.extendScalars hK'L) = Module.finrank ℚ L := by
      let eL : (IntermediateField.extendScalars hK'L) ≃ₗ[ℚ] L :=
        { toFun := fun x => ⟨x.1, x.2⟩
          invFun := fun x => ⟨x.1, x.2⟩
          left_inv := fun _ => Subtype.ext rfl
          right_inv := fun _ => Subtype.ext rfl
          map_add' := fun _ _ => Subtype.ext rfl
          map_smul' := fun _ _ => Subtype.ext rfl }
      have : FiniteDimensional ℚ (commonExtField inp.compQuot inp.hcompQuot_cont) :=
        FiniteDimensional.of_injective (IntermediateField.inclusion hK'L).toLinearMap
          (IntermediateField.inclusion hK'L).injective
      have : FiniteDimensional ℚ (IntermediateField.extendScalars hK'L) :=
        eL.symm.finiteDimensional
      have : FiniteDimensional (commonExtField inp.compQuot inp.hcompQuot_cont)
          (IntermediateField.extendScalars hK'L) :=
        FiniteDimensional.right ℚ (commonExtField inp.compQuot inp.hcompQuot_cont)
          (IntermediateField.extendScalars hK'L)
      rw [Module.finrank_mul_finrank ℚ (commonExtField inp.compQuot inp.hcompQuot_cont)
        (IntermediateField.extendScalars hK'L), eL.finrank_eq]
    rw [hbot_deg, one_mul, hL_finrank] at hmul
    exact hmul
  have _hPersL_idx : (L.fixingSubgroup.subgroupOf
      (commonExtField inp.compQuot inp.hcompQuot_cont).fixingSubgroup).index = 2 :=
    hPersL.2.1.trans _hPersL_deg
  have hpoly_const : ∀ {R : Type} [CommRing R] (p : MvPolynomial (MatInvVar 0) R),
      p = MvPolynomial.C (p.coeff 0) := fun p => by
    ext m
    have hm0 : m = 0 := by ext v; exact v.elim (fun a => a.1.elim0) (fun a => a.1.elim0)
    subst hm0
    simp
  have hResL_triv : HasResidualEquationsAt inp.specialRes.model.M_complex
      (reducedImage (restrictedProjImage inp.ρ_aug L 2)) 0 := by
    intro f
    rw [hpoly_const f]
    constructor
    · rintro ⟨_, hf⟩
      have hc : f.coeff 0 = 0 := by simpa [evalGL, evalMatInv] using hf 1 (Subgroup.one_mem _)
      refine ⟨0, ⟨by simp, fun g _ => by simp [evalGL, evalMatInv]⟩, ?_⟩
      simp [hc, redMatInvPoly]
    · rintro ⟨F, ⟨_, hFM⟩, hred⟩
      have hF_eq := hpoly_const F
      have hFc : (F.coeff 0 : ℂ) = 0 := by
        have h1 := hFM 1 rfl
        rw [hF_eq, MvPolynomial.map_C] at h1
        simpa [evalGL, evalMatInv] using h1
      have hF0 : F = 0 := by
        rw [hF_eq, Int.cast_eq_zero.mp hFc, map_zero]
      rw [hF0, map_zero] at hred
      rw [← hred]
      exact ⟨by simp, fun g _ => by simp [evalGL, evalMatInv]⟩
  have _hPt_applied : HasResidualEquationsAt inp.specialRes.model.M_complex
      (reducedImage (restrictedProjImage inp.ρ_aug
        (commonExtField inp.compQuot inp.hcompQuot_cont) 2)) 0 :=
    hPointwise 0 L hK'L 2 hResL_triv
  have _hConn_fired := hConn2 L hK'L ⊤ (fun _ _ => trivial)
    (fun F hF m _ => hF m (by
      have hm1 : m = 1 := Subsingleton.elim m 1
      rw [hm1]; exact Subgroup.one_mem _))
    (fun F₁ F₂ hmul => by
      have h1 : evalGL F₁ (1 : Matrix.GeneralLinearGroup (Fin 0) ℤ_[2]) = 0 ∨
          evalGL F₂ (1 : Matrix.GeneralLinearGroup (Fin 0) ℤ_[2]) = 0 := by
        simpa [evalGL, evalMatInv, map_mul] using hmul 1 trivial
      rcases h1 with hF1 | hF2
      · left; intro m _; rw [Subsingleton.elim m 1]; exact hF1
      · right; intro m _; rw [Subsingleton.elim m 1]; exact hF2)
  have hFrat_fired := hFrat_clause ρ_aug_pi1_2 (fun _ => rfl) hH_closed (fun c hc => by
    rcases hc with ⟨σ, _, rfl⟩
    refine ⟨ρ_aug_pi1_2 (restrictL σ), ⟨σ, rfl⟩, ?_⟩
    have h1 : (ρ_aug_pi1_2 (restrictL σ))⁻¹ * inp.ρ_aug 2 σ = 1 := inv_mul_cancel _
    rw [h1]
    exact Subgroup.one_mem _)
  exact ⟨inp, haug_ne_bot, hproj_eq_bot, ρ_aug_pi1_2, hFrat_fired.1, hFrat_fired.2.1⟩

end PositiveRankAndTateAugWitnessesPart7

end

end IntegralMTBrauer

