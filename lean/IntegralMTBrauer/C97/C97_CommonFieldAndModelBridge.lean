-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import IntegralMTBrauer.Defs.CommonFieldAndModel
public import IntegralMTBrauer.Defs.C97Interfaces
public import IntegralMTBrauer.C97.C97_ApplicationWiring
public import IntegralMTBrauer.C97.C97_BrauerKummerDescent
public import IntegralMTBrauer.C97.C97_WittLiftJordan
public import Mathlib.FieldTheory.Galois.Infinite
public import Mathlib.FieldTheory.KrullTopology
public import Mathlib.Topology.Algebra.Group.ClosedSubgroup

import Mathlib.Data.Matrix.Block
import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
import Mathlib.Tactic

namespace IntegralMTBrauer

@[expose] public section

/-! ### Section 2 Common Finite Galois Field Extension & Shared Rational Model Proofs & Witness

Cycle-free proof and witness module for Section 2 (`v1` lines 133--175), with pure definitions
split into `IntegralMTBrauer.Defs.CommonFieldAndModel` and zero imports from `Paper.Statements` or
`C97_PositiveRankWitness`:

1. **Part 1 — Actual Finite Galois Intermediate Field `K'/K` (`InfiniteGalois`):**
   Proves `compQuot.ker` is open, closed, normal, and of finite index in the Krull topology, and
   that `commonExtField compQuot hcont` satisfies `fixingSubgroup = compQuot.ker`,
   `FiniteDimensional K K' ∧ IsGalois K K'`, and finite-index preservation under further finite
   extensions.
2. **Part 2 — Augmented Joint Family Restricted Before Projection, Zariski Density & Frattini:**
   Proves `blockEmbedTate_injective`, `restrictedProjImage_le_of_aug_le`,
   `restrictedProjImage_further_ext_finiteIndex`, `finite_index_zariski_dense_in_irreducible`,
   `further_finite_ext_preserves_zariski_dense`, and `frattini_closed_surj_eq_top`.
3. **Part 3 — Shared Rational Model Functorial Evaluation (Zero Nullstellensatz):**
   Proves `sharedRationalModel_empty_defEqs_eq_top`, `SharedRationalModel.integral_vanish_on_padic`,
   `SharedRationalModel.generic_and_special_residual`,
   `SharedRationalModel.psi_annihilator_from_dyadic_orbit`, and the `n = 1` counterexample
   `containment_alone_refutes_reduction_vanishing_n1`.
4. **Part 4 — Main-Path Bridges Firing `C97_ApplicationWiring` Directly:**
   Provides `ResidualEquationsInputFromSharedModel.toBlockProj`,
   `FinitelyGeneratedSpecializationInputFromSharedModel.toC97`,
   `restrictedAugImage_le_identity_component`, `thm_1_1_at_commonExtField`,
   `thm_1_1_integral_mumford_tate_over_actual_finite_galois_field`, and
   `thm_1_1_combined_via_galois_field_input` (all calling `C97_ApplicationWiring` directly).
5. **Part 5 — Genuine Infinite Galois Tower Witness `ℚ ⊂ ℚ(√2) ⊂ AlgebraicClosure ℚ`:**
   `actual_galois_field_quad_tate_witness` inhabits `Theorem11GaloisFieldExtensionInput 2` with
   `K' = commonExtField compQuot hcomp_cont = ℚ(√2)` (`Module.finrank ℚ K' = 2`, `K' ≠ ⊥`),
   pre-extension failure over `ℚ` at every odd prime `ℓ`, and all three Theorem 1.1 conclusions on
   one single binder `K'`. *(The positive-rank torus `SharedRationalModel 2` witness belongs
   downstream with `C97_PositiveRankWitness` so this module stays cycle-free.)* -/


/-! #### Part 1: Actual Finite Galois Intermediate Field `K'/K` via `InfiniteGalois` -/

section CommonGaloisFieldPart1

/-- Any group homomorphism from a topological group into a discrete group whose kernel is open is
continuous. -/
theorem continuous_monoidHom_to_discrete_of_isOpen_ker
    {G Q : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [Group Q] [TopologicalSpace Q] [DiscreteTopology Q]
    (φ : G →* Q) (hker : IsOpen (φ.ker : Set G)) : Continuous φ := by
  rw [continuous_discrete_rng]
  intro q
  by_cases hne : (φ ⁻¹' {q}).Nonempty
  · rcases hne with ⟨g₀, hg₀⟩
    have hpre : φ ⁻¹' {q} = (fun g => g₀ * g) '' (φ.ker : Set G) := by
      ext g
      constructor
      · intro hg
        refine ⟨g₀⁻¹ * g, ?_, by simp⟩
        change φ (g₀⁻¹ * g) = 1
        have hq0 : φ g₀ = q := hg₀
        have hqg : φ g = q := hg
        rw [map_mul, map_inv, hq0, hqg, inv_mul_cancel]
      · rintro ⟨k, hk, rfl⟩
        change φ (g₀ * k) = q
        have hq0 : φ g₀ = q := hg₀
        have hk1 : φ k = 1 := hk
        rw [map_mul, hq0, hk1, mul_one]
    rw [hpre]
    exact (Homeomorph.mulLeft g₀).isOpenMap _ hker
  · rw [Set.not_nonempty_iff_eq_empty.mp hne]
    exact isOpen_empty

/-- The kernel of a continuous homomorphism from `Gal(Kbar/K)` to a discrete group `CompQ` is
open in the Krull topology. -/
theorem compQuot_ker_isOpen
    {K Kbar CompQ : Type*} [Field K] [Field Kbar] [Algebra K Kbar]
    [Group CompQ] [TopologicalSpace CompQ] [DiscreteTopology CompQ]
    (compQuot : (Kbar ≃ₐ[K] Kbar) →* CompQ) (hcont : Continuous compQuot) :
    IsOpen (compQuot.ker : Set (Kbar ≃ₐ[K] Kbar)) := by
  have hpre : (compQuot.ker : Set (Kbar ≃ₐ[K] Kbar)) = compQuot ⁻¹' {1} := rfl
  rw [hpre]
  exact (isOpen_discrete ({1} : Set CompQ)).preimage hcont

/-- The kernel of a continuous homomorphism from `Gal(Kbar/K)` to a discrete group `CompQ` is
closed in the Krull topology. -/
theorem compQuot_ker_isClosed
    {K Kbar CompQ : Type*} [Field K] [Field Kbar] [Algebra K Kbar]
    [Group CompQ] [TopologicalSpace CompQ] [DiscreteTopology CompQ]
    (compQuot : (Kbar ≃ₐ[K] Kbar) →* CompQ) (hcont : Continuous compQuot) :
    IsClosed (compQuot.ker : Set (Kbar ≃ₐ[K] Kbar)) := by
  have hpre : (compQuot.ker : Set (Kbar ≃ₐ[K] Kbar)) = compQuot ⁻¹' {1} := rfl
  rw [hpre]
  exact (isClosed_discrete ({1} : Set CompQ)).preimage hcont

/-- Package `compQuot.ker` as a `ClosedSubgroup (Kbar ≃ₐ[K] Kbar)`. -/
def commonExtClosedSubgroup
    {K Kbar CompQ : Type*} [Field K] [Field Kbar] [Algebra K Kbar]
    [Group CompQ] [TopologicalSpace CompQ] [DiscreteTopology CompQ]
    (compQuot : (Kbar ≃ₐ[K] Kbar) →* CompQ) (hcont : Continuous compQuot) :
    ClosedSubgroup (Kbar ≃ₐ[K] Kbar) where
  toSubgroup := compQuot.ker
  isClosed' := compQuot_ker_isClosed compQuot hcont



/-- By `InfiniteGalois.fixingSubgroup_fixedField`, the fixing subgroup of `commonExtField` is
EXACTLY `compQuot.ker`. -/
theorem commonExtField_fixingSubgroup
    {K Kbar CompQ : Type*} [Field K] [Field Kbar] [Algebra K Kbar] [IsGalois K Kbar]
    [Group CompQ] [TopologicalSpace CompQ] [DiscreteTopology CompQ]
    (compQuot : (Kbar ≃ₐ[K] Kbar) →* CompQ) (hcont : Continuous compQuot) :
    (commonExtField compQuot hcont).fixingSubgroup = compQuot.ker :=
  InfiniteGalois.fixingSubgroup_fixedField (commonExtClosedSubgroup compQuot hcont)

/-- By `InfiniteGalois.isOpen_and_normal_iff_finite_and_isGalois`, `commonExtField` is a genuine
finite-dimensional Galois intermediate field over `K`. -/
theorem commonExtField_finite_and_isGalois
    {K Kbar CompQ : Type*} [Field K] [Field Kbar] [Algebra K Kbar] [IsGalois K Kbar]
    [Group CompQ] [TopologicalSpace CompQ] [DiscreteTopology CompQ]
    (compQuot : (Kbar ≃ₐ[K] Kbar) →* CompQ) (hcont : Continuous compQuot) :
    FiniteDimensional K (commonExtField compQuot hcont) ∧
    IsGalois K (commonExtField compQuot hcont) := by
  rw [← InfiniteGalois.isOpen_and_normal_iff_finite_and_isGalois]
  have hfix := commonExtField_fixingSubgroup compQuot hcont
  refine ⟨?_, ?_⟩
  · change IsOpen ((commonExtField compQuot hcont).fixingSubgroup : Set (Kbar ≃ₐ[K] Kbar))
    rw [hfix]
    exact compQuot_ker_isOpen compQuot hcont
  · rw [hfix]
    exact MonoidHom.normal_ker compQuot

/-- The fixing subgroup of `commonExtField` has finite index in `Gal(Kbar/K)` (bounded by `|CompQ|`)
when `CompQ` is finite. -/
theorem commonExtField_fixingSubgroup_finiteIndex
    {K Kbar CompQ : Type*} [Field K] [Field Kbar] [Algebra K Kbar] [IsGalois K Kbar]
    [Group CompQ] [Finite CompQ] [TopologicalSpace CompQ] [DiscreteTopology CompQ]
    (compQuot : (Kbar ≃ₐ[K] Kbar) →* CompQ) (hcont : Continuous compQuot) :
    (commonExtField compQuot hcont).fixingSubgroup.FiniteIndex := by
  rw [commonExtField_fixingSubgroup compQuot hcont]
  have : Finite (compQuot.range) := Subtype.finite
  have e := QuotientGroup.quotientKerEquivRange compQuot
  have : Finite ((Kbar ≃ₐ[K] Kbar) ⧸ compQuot.ker) := Finite.of_equiv compQuot.range e.symm.toEquiv
  exact Subgroup.finiteIndex_of_finite_quotient

/-- Helper: if `H : Subgroup G` has finite index in `G`, then `H.subgroupOf M` has finite index in
any subgroup `M : Subgroup G`. -/
private theorem finiteIndex_subgroupOf_aux {G : Type*} [Group G] (H M : Subgroup G)
    [H.FiniteIndex] : (H.subgroupOf M).FiniteIndex := by
  have : Finite (G ⧸ H) := Subgroup.finite_quotient_of_finiteIndex
  let f : (M ⧸ H.subgroupOf M) → (G ⧸ H) := fun q =>
    Quotient.liftOn' q (fun x : M => QuotientGroup.mk (s := H) x.1) (by
      intro a b hab
      rw [QuotientGroup.leftRel_apply] at hab
      rw [QuotientGroup.eq]
      exact hab)
  have hf_inj : Function.Injective f := by
    intro q₁ q₂ hq
    refine Quotient.inductionOn₂' q₁ q₂ (fun a b hab => ?_) hq
    change QuotientGroup.mk (s := H) a.1 = QuotientGroup.mk (s := H) b.1 at hab
    rw [QuotientGroup.eq] at hab
    rw [QuotientGroup.eq]
    exact hab
  have : Finite (M ⧸ H.subgroupOf M) := Finite.of_injective f hf_inj
  exact Subgroup.finiteIndex_of_finite_quotient

/-- Any finite intermediate field `L` over `K` inside `Kbar` has finite-index fixing subgroup in
`Gal(Kbar/K)`. -/
theorem finite_intermediateField_fixingSubgroup_finiteIndex
    {K Kbar : Type*} [Field K] [Field Kbar] [Algebra K Kbar] [IsGalois K Kbar]
    (L : IntermediateField K Kbar) [FiniteDimensional K L] :
    L.fixingSubgroup.FiniteIndex := by
  let L' : IntermediateField K Kbar := IntermediateField.normalClosure K L Kbar
  have : FiniteDimensional K L' := normalClosure.is_finiteDimensional K L Kbar
  have : Normal K L' := normalClosure.normal K L Kbar
  have : IsGalois K L' := { to_isSeparable := inferInstance, to_normal := inferInstance }
  have hcard_pos : 0 < Nat.card (L' ≃ₐ[K] L') := by
    rw [IsGalois.card_aut_eq_finrank]
    exact Module.finrank_pos
  have : Finite (L' ≃ₐ[K] L') := Nat.finite_of_card_ne_zero (Nat.ne_of_gt hcard_pos)
  let φ : (Kbar ≃ₐ[K] Kbar) →* (L' ≃ₐ[K] L') :=
    AlgEquiv.restrictNormalHom (K₁ := Kbar) L'
  have hker : φ.ker = L'.fixingSubgroup := L'.restrictNormalHom_ker
  have hfin_range : Finite φ.range := Subtype.finite
  have hfin_ker : Finite ((Kbar ≃ₐ[K] Kbar) ⧸ φ.ker) :=
    @Finite.of_equiv _ _ hfin_range (QuotientGroup.quotientKerEquivRange φ).symm.toEquiv
  have hL'_fi : L'.fixingSubgroup.FiniteIndex := by
    rw [← hker]
    exact @Subgroup.finiteIndex_of_finite_quotient _ _ _ hfin_ker
  have hle : L'.fixingSubgroup ≤ L.fixingSubgroup :=
    IntermediateField.fixingSubgroup_antitone (IntermediateField.le_normalClosure L)
  exact Subgroup.finiteIndex_of_le hle

/-- For any further finite extension `L ≥ commonExtField` (`v1` lines 168--172), `L.fixingSubgroup`
is a finite-index subgroup of `commonExtField.fixingSubgroup`. -/
theorem further_finite_ext_fixingSubgroup_le_and_finiteIndex
    {K Kbar CompQ : Type*} [Field K] [Field Kbar] [Algebra K Kbar] [IsGalois K Kbar]
    [Group CompQ] [TopologicalSpace CompQ] [DiscreteTopology CompQ]
    (compQuot : (Kbar ≃ₐ[K] Kbar) →* CompQ) (hcont : Continuous compQuot)
    (L : IntermediateField K Kbar) [FiniteDimensional K L]
    (hKL : commonExtField compQuot hcont ≤ L) :
    L.fixingSubgroup ≤ (commonExtField compQuot hcont).fixingSubgroup ∧
    (L.fixingSubgroup.subgroupOf (commonExtField compQuot hcont).fixingSubgroup).FiniteIndex := by
  have hle : L.fixingSubgroup ≤ (commonExtField compQuot hcont).fixingSubgroup :=
    IntermediateField.fixingSubgroup_antitone hKL
  have : L.fixingSubgroup.FiniteIndex :=
    finite_intermediateField_fixingSubgroup_finiteIndex L
  exact ⟨hle, finiteIndex_subgroupOf_aux L.fixingSubgroup _⟩

end CommonGaloisFieldPart1

/-! #### Part 2: Augmented Joint Family (`V ⊕ ℚ(1)` & `V ⊕ Y ⊕ ℚ(1)`) Restricted Before Projection -/

section AugmentedTateProjectionPart2


theorem blockEmbedTate_injective {n : ℕ} (R : Type*) [CommRing R] :
    Function.Injective (blockEmbedTate (n := n) R) := by
  intro p q h
  have hval : (blockEmbedTate R p).val = (blockEmbedTate R q).val := congrArg Units.val h
  have h1 : p.1 = q.1 := by
    apply Units.ext
    ext i j
    have hij := congrFun (congrFun hval (Sum.inl i)) (Sum.inl j)
    simpa [blockEmbedTate] using hij
  have h2 : p.2 = q.2 := by
    apply Units.ext
    have hu := congrFun (congrFun hval (Sum.inr ())) (Sum.inr ())
    simpa [blockEmbedTate] using hu
  exact Prod.ext h1 h2



theorem restrictedProjImage_eq_map_comp
    {K Kbar : Type*} [Field K] [Field Kbar] [Algebra K Kbar] {n : ℕ}
    (ρ_aug : ∀ (ℓ : ℕ) [Fact ℓ.Prime],
      (Kbar ≃ₐ[K] Kbar) →* (Matrix.GeneralLinearGroup (Fin n) ℤ_[ℓ] × ℤ_[ℓ]ˣ))
    (L : IntermediateField K Kbar) (ℓ : ℕ) [Fact ℓ.Prime] :
    restrictedProjImage ρ_aug L ℓ =
      L.fixingSubgroup.map ((projOffTate ℤ_[ℓ]).comp (ρ_aug ℓ)) := by
  simp [restrictedProjImage, restrictedAugImage, Subgroup.map_map]

theorem restrictedProjImage_le_of_aug_le
    {K Kbar : Type*} [Field K] [Field Kbar] [Algebra K Kbar] {n : ℕ}
    (ρ_aug : ∀ (ℓ : ℕ) [Fact ℓ.Prime],
      (Kbar ≃ₐ[K] Kbar) →* (Matrix.GeneralLinearGroup (Fin n) ℤ_[ℓ] × ℤ_[ℓ]ˣ))
    (L : IntermediateField K Kbar) (ℓ : ℕ) [Fact ℓ.Prime]
    {M_aug : Subgroup (Matrix.GeneralLinearGroup (Fin n) ℤ_[ℓ] × ℤ_[ℓ]ˣ)}
    {M_padic : Subgroup (Matrix.GeneralLinearGroup (Fin n) ℤ_[ℓ])}
    (hAug : restrictedAugImage ρ_aug L ℓ ≤ M_aug)
    (hProj : M_aug.map (projOffTate ℤ_[ℓ]) ≤ M_padic) :
    restrictedProjImage ρ_aug L ℓ ≤ M_padic :=
  le_trans (Subgroup.map_mono hAug) hProj

/-- Passing to any further finite extension `L' ≥ L` yields a finite-index subgroup of the
projected `ℓ`-adic image (`v1` lines 168--172). -/
theorem restrictedProjImage_further_ext_finiteIndex
    {K Kbar : Type*} [Field K] [Field Kbar] [Algebra K Kbar] [IsGalois K Kbar] {n : ℕ}
    (ρ_aug : ∀ (ℓ : ℕ) [Fact ℓ.Prime],
      (Kbar ≃ₐ[K] Kbar) →* (Matrix.GeneralLinearGroup (Fin n) ℤ_[ℓ] × ℤ_[ℓ]ˣ))
    (L L' : IntermediateField K Kbar) [FiniteDimensional K L']
    (hLL' : L ≤ L') (ℓ : ℕ) [Fact ℓ.Prime] :
    restrictedProjImage ρ_aug L' ℓ ≤ restrictedProjImage ρ_aug L ℓ ∧
    ((restrictedProjImage ρ_aug L' ℓ).subgroupOf (restrictedProjImage ρ_aug L ℓ)).FiniteIndex := by
  have hle_fix : L'.fixingSubgroup ≤ L.fixingSubgroup :=
    IntermediateField.fixingSubgroup_antitone hLL'
  have hle_img : restrictedProjImage ρ_aug L' ℓ ≤ restrictedProjImage ρ_aug L ℓ := by
    rw [restrictedProjImage_eq_map_comp, restrictedProjImage_eq_map_comp]
    exact Subgroup.map_mono hle_fix
  refine ⟨hle_img, ?_⟩
  let f : (Kbar ≃ₐ[K] Kbar) →* Matrix.GeneralLinearGroup (Fin n) ℤ_[ℓ] :=
    (projOffTate ℤ_[ℓ]).comp (ρ_aug ℓ)
  have : L'.fixingSubgroup.FiniteIndex :=
    finite_intermediateField_fixingSubgroup_finiteIndex L'
  have : (L'.fixingSubgroup.subgroupOf L.fixingSubgroup).FiniteIndex :=
    finiteIndex_subgroupOf_aux L'.fixingSubgroup L.fixingSubgroup
  let g : L.fixingSubgroup →* restrictedProjImage ρ_aug L ℓ :=
    { toFun := fun σ =>
        ⟨f σ.1, by
          rw [restrictedProjImage_eq_map_comp]
          exact ⟨σ.1, σ.2, rfl⟩⟩
      map_one' := Subtype.ext (map_one f)
      map_mul' := fun σ τ => Subtype.ext (map_mul f σ.1 τ.1) }
  have hg_surj : Function.Surjective g := by
    rintro ⟨y, hy⟩
    rw [restrictedProjImage_eq_map_comp] at hy
    rcases hy with ⟨σ, hσ, rfl⟩
    exact ⟨⟨σ, hσ⟩, rfl⟩
  let H₁ : Subgroup L.fixingSubgroup := L'.fixingSubgroup.subgroupOf L.fixingSubgroup
  let H₂ : Subgroup (restrictedProjImage ρ_aug L ℓ) :=
    (restrictedProjImage ρ_aug L' ℓ).subgroupOf (restrictedProjImage ρ_aug L ℓ)
  let qMap : (L.fixingSubgroup ⧸ H₁) → (restrictedProjImage ρ_aug L ℓ ⧸ H₂) := fun q =>
    Quotient.liftOn' q (fun σ : L.fixingSubgroup => QuotientGroup.mk (s := H₂) (g σ)) (by
      intro a b hab
      rw [QuotientGroup.leftRel_apply] at hab
      rw [QuotientGroup.eq]
      change ((g a)⁻¹ * g b).1 ∈ restrictedProjImage ρ_aug L' ℓ
      rw [← map_inv, ← map_mul]
      change f (a⁻¹ * b).1 ∈ restrictedProjImage ρ_aug L' ℓ
      rw [restrictedProjImage_eq_map_comp]
      exact ⟨(a⁻¹ * b).1, hab, rfl⟩)
  have hquot_surj : Function.Surjective qMap := by
    intro q
    refine Quotient.inductionOn' q (fun y => ?_)
    rcases hg_surj y with ⟨x, rfl⟩
    exact ⟨QuotientGroup.mk x, rfl⟩
  have : Finite (L.fixingSubgroup ⧸ H₁) :=
    Subgroup.finite_quotient_of_finiteIndex
  have : Finite ((restrictedProjImage ρ_aug L ℓ) ⧸ H₂) :=
    Finite.of_surjective qMap hquot_surj
  exact Subgroup.finiteIndex_of_finite_quotient

/-- Right-translation of a matrix/inverse polynomial by `g ∈ GL_n(R)`:
`(rightTranslatePoly g F)(x) = F(x * g⁻¹)` (`v1` lines 168--172). -/
noncomputable def rightTranslatePoly {n : ℕ} {R : Type*} [CommRing R]
    (g : Matrix.GeneralLinearGroup (Fin n) R) (F : MvPolynomial (MatInvVar n) R) :
    MvPolynomial (MatInvVar n) R :=
  MvPolynomial.bind₁
    (fun v : MatInvVar n =>
      match v with
      | Sum.inl (i, j) =>
          Finset.univ.sum fun k : Fin n => MvPolynomial.X (Sum.inl (i, k)) * MvPolynomial.C (g.inv k j)
      | Sum.inr (i, j) =>
          Finset.univ.sum fun k : Fin n => MvPolynomial.C (g.val i k) * MvPolynomial.X (Sum.inr (k, j)))
    F

theorem evalGL_rightTranslatePoly {n : ℕ} {R : Type*} [CommRing R]
    (g x : Matrix.GeneralLinearGroup (Fin n) R) (F : MvPolynomial (MatInvVar n) R) :
    evalGL (rightTranslatePoly g F) x = evalGL F (x * g⁻¹) := by
  unfold rightTranslatePoly evalGL evalMatInv
  induction F using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq =>
    rw [map_add, map_add, map_add, hp, hq]
  | mul_X p v hp =>
    simp only [map_mul, hp, MvPolynomial.bind₁_X_right, MvPolynomial.eval_X]
    congr 1
    cases v with
    | inl ij =>
      simp only [map_sum, map_mul, MvPolynomial.eval_X, MvPolynomial.eval_C]
      change (Finset.univ.sum fun k : Fin n => x.val ij.1 k * g.inv k ij.2) =
        (x.val * g.inv) ij.1 ij.2
      rw [Matrix.mul_apply]
    | inr ij =>
      simp only [map_sum, map_mul, MvPolynomial.eval_X, MvPolynomial.eval_C]
      change (Finset.univ.sum fun k : Fin n => g.val ij.1 k * x.inv k ij.2) =
        (g.val * x.inv) ij.1 ij.2
      rw [Matrix.mul_apply]

/-- **Finite-Index Preservation of Zariski Density (`v1` lines 168--172):**
If `H ≤ Γ ≤ M ≤ GL_n(R)`, `H` has finite index in `Γ`, `Γ` is Zariski-dense in `M`, and `M` is
Zariski-irreducible (every product `F₁ * F₂` vanishing on `M` has `F₁` or `F₂` vanishing on `M`),
then `H` is also Zariski-dense in `M`. -/
theorem finite_index_zariski_dense_in_irreducible {n : ℕ} {R : Type*} [CommRing R]
    (H Γ M : Subgroup (Matrix.GeneralLinearGroup (Fin n) R))
    (_hHΓ : H ≤ Γ) (hΓM : Γ ≤ M)
    (hfi : (H.subgroupOf Γ).FiniteIndex)
    (hDense : ∀ F : MvPolynomial (MatInvVar n) R,
      (∀ γ ∈ Γ, evalGL F γ = 0) → ∀ m ∈ M, evalGL F m = 0)
    (hIrred : ∀ F₁ F₂ : MvPolynomial (MatInvVar n) R,
      (∀ m ∈ M, evalGL (F₁ * F₂) m = 0) →
      (∀ m ∈ M, evalGL F₁ m = 0) ∨ (∀ m ∈ M, evalGL F₂ m = 0)) :
    ∀ F : MvPolynomial (MatInvVar n) R,
      (∀ h ∈ H, evalGL F h = 0) → ∀ m ∈ M, evalGL F m = 0 := by
  classical
  have : Finite (Γ ⧸ H.subgroupOf Γ) := Subgroup.finite_quotient_of_finiteIndex
  let _ : Fintype (Γ ⧸ H.subgroupOf Γ) := Fintype.ofFinite _
  let rep : (Γ ⧸ H.subgroupOf Γ) → Matrix.GeneralLinearGroup (Fin n) R :=
    fun q => (Quotient.out q : Γ).1
  have hrep_mem : ∀ q, rep q ∈ Γ := fun q => (Quotient.out q : Γ).2
  intro F hFH
  let prodF : MvPolynomial (MatInvVar n) R :=
    Finset.univ.prod fun q : Γ ⧸ H.subgroupOf Γ => rightTranslatePoly (rep q)⁻¹ F
  have hprod_vanish_Γ : ∀ γ ∈ Γ, evalGL prodF γ = 0 := by
    intro γ hγ
    let q : Γ ⧸ H.subgroupOf Γ := QuotientGroup.mk (⟨γ, hγ⟩⁻¹ : Γ)
    have hmem_H : γ * rep q ∈ H := by
      have hrel : (Quotient.out q : Γ)⁻¹ * (⟨γ, hγ⟩⁻¹ : Γ) ∈ H.subgroupOf Γ := by
        rw [← QuotientGroup.eq]
        exact Quotient.out_eq q
      have hinv : ((Quotient.out q : Γ)⁻¹ * (⟨γ, hγ⟩⁻¹ : Γ))⁻¹ ∈ H.subgroupOf Γ :=
        (H.subgroupOf Γ).inv_mem hrel
      rw [mul_inv_rev, inv_inv, inv_inv] at hinv
      exact hinv
    have hev_prod : evalGL prodF γ =
        Finset.univ.prod fun q' : Γ ⧸ H.subgroupOf Γ => evalGL (rightTranslatePoly (rep q')⁻¹ F) γ := by
      unfold prodF evalGL evalMatInv
      rw [map_prod]
    rw [hev_prod]
    refine Finset.prod_eq_zero (Finset.mem_univ q) ?_
    rw [evalGL_rightTranslatePoly, inv_inv]
    exact hFH (γ * rep q) hmem_H
  have hprod_vanish_M : ∀ m ∈ M, evalGL prodF m = 0 := hDense prodF hprod_vanish_Γ
  have hprod_irred : ∀ (s : Finset (Γ ⧸ H.subgroupOf Γ)),
      (∀ m ∈ M, evalGL (s.prod fun q => rightTranslatePoly (rep q)⁻¹ F) m = 0) →
      s.Nonempty →
      ∃ q ∈ s, ∀ m ∈ M, evalGL (rightTranslatePoly (rep q)⁻¹ F) m = 0 := by
    intro s
    induction s using Finset.induction_on with
    | empty => intro _ hne; exact (Finset.not_nonempty_empty hne).elim
    | @insert a s ha ih =>
      intro hvan _
      rw [Finset.prod_insert ha] at hvan
      rcases hIrred _ _ hvan with ha0 | hs0
      · exact ⟨a, Finset.mem_insert_self a s, ha0⟩
      · by_cases hsne : s.Nonempty
        · rcases ih hs0 hsne with ⟨q, hq, hq0⟩
          exact ⟨q, Finset.mem_insert_of_mem hq, hq0⟩
        · rw [Finset.not_nonempty_iff_eq_empty.mp hsne, Finset.prod_empty] at hs0
          have h1 : evalGL (1 : MvPolynomial (MatInvVar n) R) (1 : Matrix.GeneralLinearGroup (Fin n) R) = 0 :=
            hs0 1 M.one_mem
          have h1' : (1 : R) = 0 := by simpa [evalGL, evalMatInv] using h1
          have : Subsingleton R := subsingleton_of_zero_eq_one h1'.symm
          exact ⟨a, Finset.mem_insert_self a s, fun m _ => Subsingleton.elim _ _⟩
  have huniv_ne : (Finset.univ : Finset (Γ ⧸ H.subgroupOf Γ)).Nonempty :=
    ⟨QuotientGroup.mk 1, Finset.mem_univ _⟩
  rcases hprod_irred Finset.univ hprod_vanish_M huniv_ne with ⟨q₀, _, hq₀⟩
  intro m hm
  have hmq_mem : m * (rep q₀)⁻¹ ∈ M := M.mul_mem hm (M.inv_mem (hΓM (hrep_mem q₀)))
  have h0 := hq₀ (m * (rep q₀)⁻¹) hmq_mem
  rw [evalGL_rightTranslatePoly, inv_inv, mul_assoc, inv_mul_cancel, mul_one] at h0
  exact h0

/-- Combining `restrictedProjImage_further_ext_finiteIndex` and
`finite_index_zariski_dense_in_irreducible` (`v1` lines 168--172): passing to any further finite
extension `L' ≥ L` preserves Zariski density of the projected `ℓ`-adic image in any irreducible
algebraic group `M`. -/
theorem further_finite_ext_preserves_zariski_dense
    {K Kbar : Type*} [Field K] [Field Kbar] [Algebra K Kbar] [IsGalois K Kbar] {n : ℕ}
    (ρ_aug : ∀ (ℓ : ℕ) [Fact ℓ.Prime],
      (Kbar ≃ₐ[K] Kbar) →* (Matrix.GeneralLinearGroup (Fin n) ℤ_[ℓ] × ℤ_[ℓ]ˣ))
    (L L' : IntermediateField K Kbar) [FiniteDimensional K L']
    (hLL' : L ≤ L') (ℓ : ℕ) [Fact ℓ.Prime]
    (M : Subgroup (Matrix.GeneralLinearGroup (Fin n) ℤ_[ℓ]))
    (hLM : restrictedProjImage ρ_aug L ℓ ≤ M)
    (hDense : ∀ F : MvPolynomial (MatInvVar n) ℤ_[ℓ],
      (∀ γ ∈ restrictedProjImage ρ_aug L ℓ, evalGL F γ = 0) → ∀ m ∈ M, evalGL F m = 0)
    (hIrred : ∀ F₁ F₂ : MvPolynomial (MatInvVar n) ℤ_[ℓ],
      (∀ m ∈ M, evalGL (F₁ * F₂) m = 0) →
      (∀ m ∈ M, evalGL F₁ m = 0) ∨ (∀ m ∈ M, evalGL F₂ m = 0)) :
    ∀ F : MvPolynomial (MatInvVar n) ℤ_[ℓ],
      (∀ h ∈ restrictedProjImage ρ_aug L' ℓ, evalGL F h = 0) → ∀ m ∈ M, evalGL F m = 0 := by
  have hfi := restrictedProjImage_further_ext_finiteIndex ρ_aug L L' hLL' ℓ
  exact finite_index_zariski_dense_in_irreducible _ _ M hfi.1 hLM hfi.2 hDense hIrred

/-- **Section 2 Specialization Frattini Deduction (`v1` lines 177--195):**
Given a topological group `C`, subgroup `U ≤ C`, and subgroup `Φ ≤ U` satisfying the
closed-subgroup Frattini property on `U` (any closed `H ≤ C` for which `H ⊓ U` surjects onto
`U / Φ` contains `U`), ANY closed subgroup `H ≤ C` surjecting onto `C / Φ` equals all of `C`. -/
theorem frattini_closed_surj_eq_top
    {C : Type*} [Group C] [TopologicalSpace C]
    (U Φ H : Subgroup C) (hΦU : Φ ≤ U)
    (hH_closed : IsClosed (H : Set C))
    (hFrattini : ∀ K : Subgroup C, IsClosed (K : Set C) →
      (∀ u ∈ U, ∃ k ∈ K ⊓ U, k⁻¹ * u ∈ Φ) → U ≤ K)
    (hSurj : ∀ c : C, ∃ h ∈ H, h⁻¹ * c ∈ Φ) :
    H = ⊤ := by
  have hU_le_H : U ≤ H := by
    apply hFrattini H hH_closed
    intro u hu
    rcases hSurj u with ⟨h, hhH, hφ⟩
    have hφU : h⁻¹ * u ∈ U := hΦU hφ
    have hhU : h ∈ U := by
      have hinv : (h⁻¹ * u)⁻¹ ∈ U := U.inv_mem hφU
      have hprod : u * (h⁻¹ * u)⁻¹ ∈ U := U.mul_mem hu hinv
      simpa [mul_assoc] using hprod
    exact ⟨h, ⟨hhH, hhU⟩, hφ⟩
  rw [eq_top_iff]
  intro c _
  rcases hSurj c with ⟨h, hhH, hφ⟩
  have hφH : h⁻¹ * c ∈ H := hU_le_H (hΦU hφ)
  have hc : h * (h⁻¹ * c) ∈ H := H.mul_mem hhH hφH
  simpa [mul_assoc] using hc

/-- Enlarged-system sublist projection (`v1` lines 151--165): projecting an enlarged
`V ⊕ Y ⊕ ℚ(1)` subgroup onto `V` preserves containment in the projected algebraic group. -/
theorem sublist_projected_image_le
    {K Kbar : Type*} [Field K] [Field Kbar] [Algebra K Kbar] {n m : ℕ}
    (ρ_enl : ∀ (ℓ : ℕ) [Fact ℓ.Prime],
      (Kbar ≃ₐ[K] Kbar) →*
        (Matrix.GeneralLinearGroup (Fin n) ℤ_[ℓ] ×
         Matrix.GeneralLinearGroup (Fin m) ℤ_[ℓ] × ℤ_[ℓ]ˣ))
    (L : IntermediateField K Kbar) (ℓ : ℕ) [Fact ℓ.Prime]
    {M_enl : Subgroup (Matrix.GeneralLinearGroup (Fin n) ℤ_[ℓ] ×
      Matrix.GeneralLinearGroup (Fin m) ℤ_[ℓ] × ℤ_[ℓ]ˣ)}
    {M_V : Subgroup (Matrix.GeneralLinearGroup (Fin n) ℤ_[ℓ])}
    (hEnl : L.fixingSubgroup.map (ρ_enl ℓ) ≤ M_enl)
    (hProj : M_enl.map (projSublist ℤ_[ℓ]) ≤ M_V) :
    (L.fixingSubgroup.map (ρ_enl ℓ)).map (projSublist ℤ_[ℓ]) ≤ M_V :=
  le_trans (Subgroup.map_mono hEnl) hProj

end AugmentedTateProjectionPart2

/-! #### Part 3: Shared Rational Model & Functorial `MvPolynomial` Evaluation -/

section SharedRationalModelPart3


/-- Exact `↔` rules out shrunk local stabilizers: when `defEqs = ∅`, `model.M_padic ℓ` MUST equal
all of `GL_n(ℤ_[ℓ])` (in particular, at `n = 1, ℓ = 3`, `model.M_padic 3 ≠ ⊥`). -/
theorem sharedRationalModel_empty_defEqs_eq_top {n : ℕ} (model : SharedRationalModel n)
    (hempty : model.defEqs = ∅) (ℓ : ℕ) [Fact ℓ.Prime] :
    model.M_padic ℓ = ⊤ := by
  ext g
  rw [model.hM_padic_iff_defEqs ℓ g, hempty]
  simp

/-- Helper: functoriality of `evalGL` along a ring homomorphism `φ : R →+* S` applied to matrix
and inverse entries. -/
private theorem evalGL_map_ringHom {n : ℕ} {A R S : Type*}
    [CommRing A] [CommRing R] [CommRing S]
    (iA : A →+* R) (φ : R →+* S)
    (F : MvPolynomial (MatInvVar n) A)
    (g : Matrix.GeneralLinearGroup (Fin n) R)
    (gS : Matrix.GeneralLinearGroup (Fin n) S)
    (hval : ∀ i j, gS.val i j = φ (g.val i j))
    (hinv : ∀ i j, gS.inv i j = φ (g.inv i j)) :
    φ (evalGL (MvPolynomial.map iA F) g) =
      evalGL (MvPolynomial.map (φ.comp iA) F) gS := by
  unfold evalGL evalMatInv
  rw [MvPolynomial.eval_map, MvPolynomial.eval_map, MvPolynomial.hom_eval₂]
  congr 1
  funext v
  cases v with
  | inl p => exact (hval p.1 p.2).symm
  | inr p => exact (hinv p.1 p.2).symm

/-- **Shared Rational Model Integral Vanishing (Zero Nullstellensatz):**
For ANY `SharedRationalModel n`, EVERY prime `ℓ`, EVERY degree `D`, EVERY integral relation
`F ∈ IntegralMatrixRelations model.M_complex D`, and EVERY `g ∈ model.M_padic ℓ`, `F` vanishes at
`g` in `ℤ_[ℓ]`. Proved directly by embedding the finitely generated `ℚ`-subfield `E ⊆ ℚ_[ℓ]` of
the entries of `g` and `g⁻¹` into `ℂ` via `exists_ringHom_adjoin_finset_complex` and transporting
both `defEqs` and `F` functorially via `MvPolynomial.hom_eval₂`. -/
theorem SharedRationalModel.integral_vanish_on_padic {n : ℕ}
    (model : SharedRationalModel n) (ℓ : ℕ) [Fact ℓ.Prime] (D : ℕ)
    (F : MvPolynomial (MatInvVar n) ℤ)
    (hF : F ∈ IntegralMatrixRelations model.M_complex D)
    (g : Matrix.GeneralLinearGroup (Fin n) ℤ_[ℓ]) (hg : g ∈ model.M_padic ℓ) :
    evalGL (MvPolynomial.map (Int.castRingHom ℤ_[ℓ]) F) g = 0 := by
  classical
  let entriesVal : Finset ℚ_[ℓ] :=
    (Finset.univ : Finset (Fin n × Fin n)).image fun p => ((g.val p.1 p.2 : ℤ_[ℓ]) : ℚ_[ℓ])
  let entriesInv : Finset ℚ_[ℓ] :=
    (Finset.univ : Finset (Fin n × Fin n)).image fun p => ((g.inv p.1 p.2 : ℤ_[ℓ]) : ℚ_[ℓ])
  let S : Finset ℚ_[ℓ] := entriesVal ∪ entriesInv
  let E := IntermediateField.adjoin ℚ (S : Set ℚ_[ℓ])
  rcases exists_ringHom_adjoin_finset_complex S with ⟨φ⟩
  have hval_mem : ∀ i j : Fin n, ((g.val i j : ℤ_[ℓ]) : ℚ_[ℓ]) ∈ E := fun i j =>
    IntermediateField.subset_adjoin ℚ (S : Set ℚ_[ℓ])
      (Finset.mem_coe.mpr (Finset.mem_union_left _
        (Finset.mem_image.mpr ⟨(i, j), Finset.mem_univ _, rfl⟩)))
  have hinv_mem : ∀ i j : Fin n, ((g.inv i j : ℤ_[ℓ]) : ℚ_[ℓ]) ∈ E := fun i j =>
    IntermediateField.subset_adjoin ℚ (S : Set ℚ_[ℓ])
      (Finset.mem_coe.mpr (Finset.mem_union_right _
        (Finset.mem_image.mpr ⟨(i, j), Finset.mem_univ _, rfl⟩)))
  let matE : Matrix (Fin n) (Fin n) E := fun i j => ⟨((g.val i j : ℤ_[ℓ]) : ℚ_[ℓ]), hval_mem i j⟩
  let invE : Matrix (Fin n) (Fin n) E := fun i j => ⟨((g.inv i j : ℤ_[ℓ]) : ℚ_[ℓ]), hinv_mem i j⟩
  let gE : Matrix.GeneralLinearGroup (Fin n) E :=
    { val := matE
      inv := invE
      val_inv := Matrix.ext fun i j => Subtype.ext <| by
        have hmul : (g.val * g.inv) i j = (1 : Matrix (Fin n) (Fin n) ℤ_[ℓ]) i j :=
          congrFun (congrFun g.val_inv i) j
        have hmulQ := congrArg (fun x : ℤ_[ℓ] => (x : ℚ_[ℓ])) hmul
        change ((matE * invE) i j : ℚ_[ℓ]) = ((1 : Matrix (Fin n) (Fin n) E) i j : ℚ_[ℓ])
        rw [Matrix.mul_apply]
        simp only [AddSubmonoidClass.coe_finsetSum, MulMemClass.coe_mul, matE, invE]
        by_cases hij : i = j
        · subst hij
          simpa [Matrix.mul_apply, Matrix.one_apply, PadicInt.coe_sum, PadicInt.coe_mul,
            PadicInt.coe_one] using hmulQ
        · simpa [Matrix.mul_apply, Matrix.one_apply, hij, PadicInt.coe_sum, PadicInt.coe_mul,
            PadicInt.coe_zero] using hmulQ
      inv_val := Matrix.ext fun i j => Subtype.ext <| by
        have hmul : (g.inv * g.val) i j = (1 : Matrix (Fin n) (Fin n) ℤ_[ℓ]) i j :=
          congrFun (congrFun g.inv_val i) j
        have hmulQ := congrArg (fun x : ℤ_[ℓ] => (x : ℚ_[ℓ])) hmul
        change ((invE * matE) i j : ℚ_[ℓ]) = ((1 : Matrix (Fin n) (Fin n) E) i j : ℚ_[ℓ])
        rw [Matrix.mul_apply]
        simp only [AddSubmonoidClass.coe_finsetSum, MulMemClass.coe_mul, matE, invE]
        by_cases hij : i = j
        · subst hij
          simpa [Matrix.mul_apply, Matrix.one_apply, PadicInt.coe_sum, PadicInt.coe_mul,
            PadicInt.coe_one] using hmulQ
        · simpa [Matrix.mul_apply, Matrix.one_apply, hij, PadicInt.coe_sum, PadicInt.coe_mul,
            PadicInt.coe_zero] using hmulQ }
  let gC : Matrix.GeneralLinearGroup (Fin n) ℂ :=
    { val := fun i j => φ (gE.val i j)
      inv := fun i j => φ (gE.inv i j)
      val_inv := by
        ext i j
        have hmul : (gE.val * gE.inv) i j = (1 : Matrix (Fin n) (Fin n) E) i j :=
          congrFun (congrFun gE.val_inv i) j
        have hmulC := congrArg φ hmul
        change (Finset.univ.sum fun k : Fin n => φ (gE.val i k) * φ (gE.inv k j)) =
          (1 : Matrix (Fin n) (Fin n) ℂ) i j
        simpa [Matrix.mul_apply, Matrix.one_apply, map_sum, map_mul, map_one, map_zero] using hmulC
      inv_val := by
        ext i j
        have hmul : (gE.inv * gE.val) i j = (1 : Matrix (Fin n) (Fin n) E) i j :=
          congrFun (congrFun gE.inv_val i) j
        have hmulC := congrArg φ hmul
        change (Finset.univ.sum fun k : Fin n => φ (gE.inv i k) * φ (gE.val k j)) =
          (1 : Matrix (Fin n) (Fin n) ℂ) i j
        simpa [Matrix.mul_apply, Matrix.one_apply, map_sum, map_mul, map_one, map_zero] using hmulC }
  let eVal : E →+* ℚ_[ℓ] := E.val.toRingHom
  -- Step 1: `gC ∈ model.M_complex` because `gE` satisfies every `P ∈ model.defEqs`.
  have hgC_mem : gC ∈ model.M_complex := by
    rw [model.hM_complex_iff_defEqs gC]
    intro P hP
    have hPQℓ : evalGL (MvPolynomial.map (Rat.castHom ℚ_[ℓ]) P) (padicGLToQℓ n ℓ g) = 0 :=
      (model.hM_padic_iff_defEqs ℓ g).mp hg P hP
    have hcomp_val : eVal.comp (Rat.castHom E) = Rat.castHom ℚ_[ℓ] := by
      ext q; simp [eVal]
    have hPE_val : eVal (evalGL (MvPolynomial.map (Rat.castHom E) P) gE) = 0 := by
      have h1 := evalGL_map_ringHom (Rat.castHom E) eVal P gE (padicGLToQℓ n ℓ g)
        (fun i j => rfl) (fun i j => rfl)
      rw [hcomp_val] at h1
      exact h1.trans hPQℓ
    have hPE : evalGL (MvPolynomial.map (Rat.castHom E) P) gE = 0 :=
      E.val.injective (hPE_val.trans (map_zero eVal).symm)
    have hcomp_φ : φ.comp (Rat.castHom E) = Rat.castHom ℂ := by
      ext q; simp
    have h2 := evalGL_map_ringHom (Rat.castHom E) φ P gE gC (fun i j => rfl) (fun i j => rfl)
    rw [hcomp_φ, hPE, map_zero] at h2
    exact h2.symm
  -- Step 2: `F` vanishes at `gC`, hence at `gE`, hence at `padicGLToQℓ n ℓ g`, hence at `g`.
  have hFC : evalGL (MvPolynomial.map (Int.castRingHom ℂ) F) gC = 0 := hF.2 gC hgC_mem
  have hcomp_int_φ : φ.comp (Int.castRingHom E) = Int.castRingHom ℂ := by
    ext k; simp
  have hFE_φ : φ (evalGL (MvPolynomial.map (Int.castRingHom E) F) gE) = 0 := by
    have h1 := evalGL_map_ringHom (Int.castRingHom E) φ F gE gC (fun i j => rfl) (fun i j => rfl)
    rw [hcomp_int_φ] at h1
    exact h1.trans hFC
  have hFE : evalGL (MvPolynomial.map (Int.castRingHom E) F) gE = 0 :=
    φ.injective (hFE_φ.trans (map_zero φ).symm)
  have hcomp_int_val : eVal.comp (Int.castRingHom E) = Int.castRingHom ℚ_[ℓ] := by
    ext k; simp [eVal]
  have hFQℓ : evalGL (MvPolynomial.map (Int.castRingHom ℚ_[ℓ]) F) (padicGLToQℓ n ℓ g) = 0 := by
    have h1 := evalGL_map_ringHom (Int.castRingHom E) eVal F gE (padicGLToQℓ n ℓ g)
      (fun i j => rfl) (fun i j => rfl)
    rw [hcomp_int_val, hFE, map_zero] at h1
    exact h1.symm
  let coeHom : ℤ_[ℓ] →+* ℚ_[ℓ] :=
    { toFun := fun x => (x : ℚ_[ℓ])
      map_one' := PadicInt.coe_one
      map_mul' := PadicInt.coe_mul
      map_zero' := PadicInt.coe_zero
      map_add' := PadicInt.coe_add }
  have hcomp_coe : coeHom.comp (Int.castRingHom ℤ_[ℓ]) = Int.castRingHom ℚ_[ℓ] := by
    ext k; simp [coeHom]
  have hFcoe : coeHom (evalGL (MvPolynomial.map (Int.castRingHom ℤ_[ℓ]) F) g) = 0 := by
    have h1 := evalGL_map_ringHom (Int.castRingHom ℤ_[ℓ]) coeHom F g (padicGLToQℓ n ℓ g)
      (fun i j => rfl) (fun i j => rfl)
    rw [hcomp_coe] at h1
    exact h1.trans hFQℓ
  exact PadicInt.coe_inj.mp (hFcoe.trans PadicInt.coe_zero.symm)

/-- **Functorial Residual Vanishing for Both Generic and Specialized Images:**
Chains `SharedRationalModel.integral_vanish_on_padic` directly into
`generic_and_special_residual_of_model_subset` (`C97_BrauerKummerDescent`), deriving BOTH
`hGeneric_integral_vanish` and `hIntegral_vanishes_on_red` simultaneously for every prime `ℓ` and
every degree `D`. -/
theorem SharedRationalModel.generic_and_special_residual {n : ℕ}
    (model : SharedRationalModel n) (ℓ : ℕ) [Fact ℓ.Prime] (D : ℕ)
    {GammaGeneric GammaSpecial : Subgroup (Matrix.GeneralLinearGroup (Fin n) ℤ_[ℓ])}
    (hGen_le : GammaGeneric ≤ model.M_padic ℓ)
    (hSpec_le : GammaSpecial ≤ model.M_padic ℓ) :
    ∀ F ∈ IntegralMatrixRelations model.M_complex D,
      redMatInvPoly ℓ F ∈ ResidualMatrixRelations (reducedImage GammaGeneric) D ∧
      redMatInvPoly ℓ F ∈ ResidualMatrixRelations (reducedImage GammaSpecial) D :=
  generic_and_special_residual_of_model_subset hGen_le hSpec_le
    (fun F hF g hg => model.integral_vanish_on_padic ℓ D F hF g hg)

/-- Companion constructor for `hpsi_annihilator` inside `ResidualEquationsInputFromSharedModel`:
wires `psi_annihilator_of_dyadic_orbit` (`C97_BrauerKummerDescent`) directly against
`model.M_complex` from dyadic orbit containment and degree-`≤ D` Zariski density. -/
theorem SharedRationalModel.psi_annihilator_from_dyadic_orbit {n r D : ℕ}
    (model : SharedRationalModel n)
    {rowSpace : Submodule ℚ ((Fin r → ℚ) →ₗ[ℚ] ℚ)}
    (psi : (Fin r → ℤ) →ₗ[ℤ] MvPolynomial (MatInvVar n) ℤ)
    (hpsi_deg : ∀ i : Fin r, (psi (Pi.single i 1)).totalDegree ≤ D)
    (gammaOrbit : Set (Matrix.GeneralLinearGroup (Fin n) ℤ_[2]))
    (hOrbit_in_rowSpace :
      ∀ γ ∈ gammaOrbit,
        ∃ (k : ℕ) (c : Fin k → ℚ_[2]) (p : Fin k → ((Fin r → ℚ) →ₗ[ℚ] ℚ)),
          (∀ t, p t ∈ rowSpace) ∧
          ∀ v : Fin r → ℤ,
            ((evalGL (MvPolynomial.map (Int.castRingHom ℤ_[2]) (psi v)) γ : ℤ_[2]) : ℚ_[2]) =
              Finset.univ.sum fun t : Fin k => c t * (p t (intVecToRat v) : ℚ_[2]))
    (hZariski_dense :
      ∀ f : MvPolynomial (MatInvVar n) ℤ, f.totalDegree ≤ D →
        (∀ γ ∈ gammaOrbit, evalGL (MvPolynomial.map (Int.castRingHom ℤ_[2]) f) γ = 0) →
        ∀ g ∈ model.M_complex, evalGL (MvPolynomial.map (Int.castRingHom ℂ) f) g = 0) :
    ∀ v ∈ saturatedLattice (rowSpaceAnnihilator rowSpace),
      psi v ∈ IntegralMatrixRelations model.M_complex D :=
  psi_annihilator_of_dyadic_orbit psi hpsi_deg gammaOrbit hOrbit_in_rowSpace hZariski_dense

/-- **Sharp Counterexample (Necessity of Shared Rational Equations):**
At `n = 1` with `M_complex = {1}` and `M_padic 3 = Gamma 3 = ⊤`, containment `Gamma 3 ≤ M_padic 3`
holds trivially, yet `F = X_{0,0} - 1 ∈ IntegralMatrixRelations M_complex 1` fails to vanish on
`reducedImage (Gamma 3)` (evaluated at `-1 ∈ GL_1(ℤ_[3])`). -/
theorem containment_alone_refutes_reduction_vanishing_n1 :
    let _ : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
    let M_complex : Set (Matrix.GeneralLinearGroup (Fin 1) ℂ) := {1}
    let M_padic : Subgroup (Matrix.GeneralLinearGroup (Fin 1) ℤ_[3]) := ⊤
    let Gamma : Subgroup (Matrix.GeneralLinearGroup (Fin 1) ℤ_[3]) := ⊤
    let F : MvPolynomial (MatInvVar 1) ℤ := MvPolynomial.X (Sum.inl (0, 0)) - 1
    Gamma ≤ M_padic ∧
    F ∈ IntegralMatrixRelations M_complex 1 ∧
    redMatInvPoly 3 F ∉ ResidualMatrixRelations (reducedImage Gamma) 1 := by
  let _ : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  refine ⟨le_rfl, ?_, ?_⟩
  · refine ⟨?_, ?_⟩
    · refine (MvPolynomial.totalDegree_sub _ _).trans (max_le ?_ ?_)
      · rw [MvPolynomial.totalDegree_X]
      · simp
    · intro g hg
      have hg1 : g = 1 := hg
      subst hg1
      simp [evalGL, evalMatInv]
  · intro hmem
    have hneg_mem : (-1 : Matrix.GeneralLinearGroup (Fin 1) ℤ_[3]) ∈
        (⊤ : Subgroup (Matrix.GeneralLinearGroup (Fin 1) ℤ_[3])) := trivial
    have hred_mem : padicReductionHom (-1 : Matrix.GeneralLinearGroup (Fin 1) ℤ_[3]) ∈
        reducedImage (⊤ : Subgroup (Matrix.GeneralLinearGroup (Fin 1) ℤ_[3])) :=
      ⟨-1, hneg_mem, rfl⟩
    have h0 := hmem.2 _ hred_mem
    have hval : evalGL (redMatInvPoly 3 (MvPolynomial.X (Sum.inl (0, 0)) - 1))
        (padicReductionHom (-1 : Matrix.GeneralLinearGroup (Fin 1) ℤ_[3])) = (-2 : ZMod 3) := by
      unfold evalGL evalMatInv redMatInvPoly
      simp only [map_sub, MvPolynomial.map_X, map_one, MvPolynomial.eval_X]
      have hneg1 : (padicReductionHom (-1 : Matrix.GeneralLinearGroup (Fin 1) ℤ_[3])).val 0 0 =
          (-1 : ZMod 3) := by
        change PadicInt.toZMod ((-1 : Matrix (Fin 1) (Fin 1) ℤ_[3]) 0 0) = (-1 : ZMod 3)
        simp
      rw [hneg1]
      ring
    rw [hval] at h0
    revert h0
    decide

end SharedRationalModelPart3

/-! #### Part 4: Main-Path Bridges into `Theorem 1.1` Without `ExtIdx` or Duplicated Reduction Vanishing -/

section MainPathBridgesPart4

/-- Convert `ResidualEquationsInputFromSharedModel` into `ResidualEquationsInputFromBlockProj`,
deriving `hIntegral_vanishes_on_red` functorially from `model`. -/
def ResidualEquationsInputFromSharedModel.toBlockProj {n : ℕ}
    (inp : ResidualEquationsInputFromSharedModel n) :
    ResidualEquationsInputFromBlockProj n where
  M_complex := inp.model.M_complex
  M_padic := inp.model.M_padic
  Gamma := inp.Gamma
  hGamma_le_M := inp.hGamma_le_M
  hIntegral_vanishes_on_red := fun ℓ _ D F hF =>
    (inp.model.generic_and_special_residual ℓ D (inp.hGamma_le_M ℓ) (inp.hGamma_le_M ℓ) F hF).2
  weights := inp.weights
  badFrobFactor := inp.badFrobFactor
  hbadFrobFactor_pos := inp.hbadFrobFactor_pos
  frobCharPoly := inp.frobCharPoly
  hfrob_coprime := inp.hfrob_coprime
  frobOp := inp.frobOp
  hfrobOp_preserves := inp.hfrobOp_preserves
  hfrobOp_annihil := inp.hfrobOp_annihil
  auxRank := inp.auxRank
  auxInput := inp.auxInput
  auxMinor := inp.auxMinor
  hauxMinor_ne := inp.hauxMinor_ne
  psi := inp.psi
  hpsi_lam := inp.hpsi_lam
  hpsi_annihilator := inp.hpsi_annihilator
  blockId := inp.blockId
  hOffBlock_vanish := inp.hOffBlock_vanish
  hpsi_deg := inp.hpsi_deg
  hpsi_block_proj_surj := inp.hpsi_block_proj_surj
  hpsi_equivariant := inp.hpsi_equivariant


/-- Convert `FinitelyGeneratedSpecializationInputFromSharedModel` into
`FinitelyGeneratedSpecializationInputC97`, deriving both `hGeneric_integral_vanish` and
`hIntegral_vanishes_on_red` via `SharedRationalModel.generic_and_special_residual`. -/
def FinitelyGeneratedSpecializationInputFromSharedModel.toC97 {n : ℕ}
    (fg : FinitelyGeneratedSpecializationInputFromSharedModel n) :
    FinitelyGeneratedSpecializationInputC97 n where
  specialRes := fg.specialRes.toBlockProj
  GammaGeneric := fg.GammaGeneric
  hSpecial_le_Generic := fg.hSpecial_le_Generic
  hGeneric_le_M := fg.hGeneric_le_M
  hGeneric_integral_vanish := fun ℓ _ D F hF =>
    (fg.specialRes.model.generic_and_special_residual ℓ D
      (fg.hGeneric_le_M ℓ) (fg.specialRes.hGamma_le_M ℓ) F hF).1

/-- **Pre-Extension Component Compatibility Derives Post-Restriction Identity-Component Containment:**
Given a pre-extension augmented representation `ρ_aug ℓ : Gal(Kbar/K) →* GL_n(ℤ_[ℓ]) × ℤ_[ℓ]ˣ`
landing in `M_aug_full ℓ` and a component homomorphism `compMap ℓ : M_aug_full ℓ →* CompQ` with
`ker (compMap ℓ) = M_aug_id ℓ` commuting with the single continuous component quotient `compQuot`
BEFORE restricting (`compMap ℓ (ρ_aug ℓ σ) = compQuot σ` for all `σ`), restricting `ρ_aug ℓ` to
`commonExtField compQuot hcont` automatically lands in `M_aug_id ℓ`! -/
theorem restrictedAugImage_le_identity_component
    {K Kbar CompQ : Type*} [Field K] [Field Kbar] [Algebra K Kbar] [IsGalois K Kbar]
    [Group CompQ] [TopologicalSpace CompQ] [DiscreteTopology CompQ]
    {n : ℕ}
    (compQuot : (Kbar ≃ₐ[K] Kbar) →* CompQ) (hcont : Continuous compQuot)
    (ρ_aug : ∀ (ℓ : ℕ) [Fact ℓ.Prime],
      (Kbar ≃ₐ[K] Kbar) →* (Matrix.GeneralLinearGroup (Fin n) ℤ_[ℓ] × ℤ_[ℓ]ˣ))
    (M_aug_full M_aug_id : ∀ (ℓ : ℕ) [Fact ℓ.Prime],
      Subgroup (Matrix.GeneralLinearGroup (Fin n) ℤ_[ℓ] × ℤ_[ℓ]ˣ))
    (hρ_in_full : ∀ (ℓ : ℕ) [Fact ℓ.Prime] (σ : Kbar ≃ₐ[K] Kbar), ρ_aug ℓ σ ∈ M_aug_full ℓ)
    (compMap : ∀ (ℓ : ℕ) [Fact ℓ.Prime], M_aug_full ℓ →* CompQ)
    (hcompMap_ker : ∀ (ℓ : ℕ) [Fact ℓ.Prime],
      (compMap ℓ).ker = (M_aug_id ℓ).subgroupOf (M_aug_full ℓ))
    (hcompMap_comm : ∀ (ℓ : ℕ) [Fact ℓ.Prime] (σ : Kbar ≃ₐ[K] Kbar),
      compMap ℓ ⟨ρ_aug ℓ σ, hρ_in_full ℓ σ⟩ = compQuot σ)
    (ℓ : ℕ) [Fact ℓ.Prime] :
    restrictedAugImage ρ_aug (commonExtField compQuot hcont) ℓ ≤ M_aug_id ℓ := by
  rintro x ⟨σ, hσ, rfl⟩
  rw [commonExtField_fixingSubgroup compQuot hcont] at hσ
  have hq1 : compQuot σ = 1 := hσ
  have hker_mem : (⟨ρ_aug ℓ σ, hρ_in_full ℓ σ⟩ : M_aug_full ℓ) ∈ (compMap ℓ).ker := by
    change compMap ℓ ⟨ρ_aug ℓ σ, hρ_in_full ℓ σ⟩ = 1
    rw [hcompMap_comm ℓ σ, hq1]
  rw [hcompMap_ker ℓ] at hker_mem
  exact hker_mem

/-- Derived post-restriction identity-component containment on `Theorem11GaloisFieldExtensionInput`. -/
theorem Theorem11GaloisFieldExtensionInput.restrictedAugImage_le_M_aug_id {n : ℕ}
    (inp : Theorem11GaloisFieldExtensionInput n) (ℓ : ℕ) [Fact ℓ.Prime] :
    letI := inp.instFieldK
    letI := inp.instFieldKbar
    letI := inp.instAlgebraKKbar
    letI := inp.instGroupCompQ
    letI := inp.instTopCompQ
    letI := inp.instDiscreteCompQ
    restrictedAugImage inp.ρ_aug (commonExtField inp.compQuot inp.hcompQuot_cont) ℓ ≤
      inp.M_aug_id ℓ := by
  let _ := inp.instFieldK
  let _ := inp.instFieldKbar
  let _ := inp.instAlgebraKKbar
  let _ := inp.instIsGaloisKKbar
  let _ := inp.instGroupCompQ
  let _ := inp.instTopCompQ
  let _ := inp.instDiscreteCompQ
  exact restrictedAugImage_le_identity_component inp.compQuot inp.hcompQuot_cont inp.ρ_aug
    inp.M_aug_full inp.M_aug_id inp.hρ_aug_in_full inp.compMap inp.hcompMap_ker inp.hcompMap_comm ℓ

/-- **Derived `π₁(S)` Simultaneous Specialization Inclusion (`v1` lines 2529--2546):**
Derives `inp.specialRes.Gamma ℓ ≤ restrictedProjImage inp.ρ_aug K' ℓ` simultaneously at EVERY
prime `ℓ` directly from the post-extension surjection `inp.hη_gen_surj`, the factorization
`inp.hρ_aug_factor` of the same augmented family `inp.ρ_aug`, étale path transport
`inp.hpath_transport`, and the closed-point identification `inp.hspecialRes_eq` (replacing raw
supplied `hSpecial_le_restricted`). -/
theorem Theorem11GaloisFieldExtensionInput.specialRes_le_restrictedProjImage {n : ℕ}
    (inp : Theorem11GaloisFieldExtensionInput n) (ℓ : ℕ) [Fact ℓ.Prime] :
    letI := inp.instFieldK
    letI := inp.instFieldKbar
    letI := inp.instAlgebraKKbar
    letI := inp.instGroupCompQ
    letI := inp.instTopCompQ
    letI := inp.instDiscreteCompQ
    inp.specialRes.Gamma ℓ ≤
      restrictedProjImage inp.ρ_aug (commonExtField inp.compQuot inp.hcompQuot_cont) ℓ := by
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
  intro g hg
  rw [inp.hspecialRes_eq ℓ] at hg
  rcases hg with ⟨_, ⟨τ, _, rfl⟩, rfl⟩
  change (inp.pathMat ℓ) * (inp.ρ_special_raw ℓ τ) * (inp.pathMat ℓ)⁻¹ ∈
    restrictedProjImage inp.ρ_aug (commonExtField inp.compQuot inp.hcompQuot_cont) ℓ
  rw [inp.hpath_transport ℓ τ, restrictedProjImage_eq_map_comp]
  rcases inp.hη_gen_surj (inp.ι_s τ) with ⟨σ, hσ⟩
  refine ⟨σ.1, σ.2, ?_⟩
  change projOffTate ℤ_[ℓ] (inp.ρ_aug ℓ σ.1) = inp.ρ_pi1 ℓ (inp.ι_s τ)
  rw [inp.hρ_aug_factor ℓ σ, hσ]

/-- Lift `Theorem11GaloisFieldExtensionInput` directly into `Theorem11CommonExtensionInput` with
`ExtIdx := { L : IntermediateField K Kbar // FiniteDimensional K L ∧ IsGalois K L }` and
`GammaOfExt L := restrictedProjImage ρ_aug L.1`. -/
noncomputable def Theorem11GaloisFieldExtensionInput.toTheorem11CommonExtensionInput {n : ℕ}
    (inp : Theorem11GaloisFieldExtensionInput n) : Theorem11CommonExtensionInput n := by
  letI := inp.instFieldK
  letI := inp.instFieldKbar
  letI := inp.instAlgebraKKbar
  letI := inp.instIsGaloisKKbar
  letI := inp.instGroupCompQ
  letI := inp.instFiniteCompQ
  letI := inp.instTopCompQ
  letI := inp.instDiscreteCompQ
  let K' : IntermediateField inp.K inp.Kbar := commonExtField inp.compQuot inp.hcompQuot_cont
  have hK' : FiniteDimensional inp.K K' ∧ IsGalois inp.K K' :=
    commonExtField_finite_and_isGalois inp.compQuot inp.hcompQuot_cont
  let fgShared : FinitelyGeneratedSpecializationInputFromSharedModel n :=
    { specialRes := inp.specialRes
      GammaGeneric := restrictedProjImage inp.ρ_aug K'
      hSpecial_le_Generic := inp.specialRes_le_restrictedProjImage
      hGeneric_le_M := fun ℓ _ =>
        restrictedProjImage_le_of_aug_le inp.ρ_aug K' ℓ
          (inp.restrictedAugImage_le_M_aug_id ℓ) (inp.hM_aug_proj_le ℓ) }
  exact
    { ExtIdx := { L : IntermediateField inp.K inp.Kbar //
        FiniteDimensional inp.K L ∧ IsGalois inp.K L }
      GammaOfExt := fun L ℓ _ => restrictedProjImage inp.ρ_aug L.1 ℓ
      M_complex := inp.specialRes.model.M_complex
      M_padic := inp.specialRes.model.M_padic
      exists_common_ext :=
        ⟨⟨K', hK'⟩, fgShared.toC97, inp.tor, inp.ss, inp.alg, rfl, fun _ _ => rfl,
          fun _ _ => rfl⟩ }

/-- Direct invocation of `C97_ApplicationWiring`'s `thm_1_1_combined_c97` on
`inp.toTheorem11CommonExtensionInput`. -/
theorem thm_1_1_combined_via_galois_field_input {n : ℕ}
    (inp : Theorem11GaloisFieldExtensionInput n) :
    letI := inp.instFieldK
    letI := inp.instFieldKbar
    letI := inp.instAlgebraKKbar
    ∃ L : { L : IntermediateField inp.K inp.Kbar // FiniteDimensional inp.K L ∧ IsGalois inp.K L },
      (∃ B : ℕ, ∀ (ℓ : ℕ) [Fact ℓ.Prime],
        restrictedProjImage inp.ρ_aug L.1 ℓ ≤ inp.specialRes.model.M_padic ℓ ∧
        ((restrictedProjImage inp.ρ_aug L.1 ℓ).subgroupOf
          (inp.specialRes.model.M_padic ℓ)).FiniteIndex ∧
        0 < ((restrictedProjImage inp.ρ_aug L.1 ℓ).subgroupOf
          (inp.specialRes.model.M_padic ℓ)).index ∧
        ((restrictedProjImage inp.ρ_aug L.1 ℓ).subgroupOf
          (inp.specialRes.model.M_padic ℓ)).index ≤ B) ∧
      (∀ D : ℕ, ∃ L_D : ℕ, ∀ (ℓ : ℕ) [Fact ℓ.Prime], L_D ≤ ℓ →
        HasResidualEquationsAt inp.specialRes.model.M_complex
          (reducedImage (restrictedProjImage inp.ρ_aug L.1 ℓ)) D) ∧
      (∃ L_ss : ℕ, ∀ (ℓ : ℕ) [Fact ℓ.Prime], L_ss ≤ ℓ →
        IsSemisimpleRing
          (matrixSpanSubalgebra (reducedImage (restrictedProjImage inp.ρ_aug L.1 ℓ))) ∧
        IsSemisimpleModule
          (matrixSpanSubalgebra (reducedImage (restrictedProjImage inp.ρ_aug L.1 ℓ)))
          (Fin n → ZMod ℓ)) :=
  thm_1_1_combined_c97 inp.toTheorem11CommonExtensionInput

/-- **Theorem 1.1 (Combined) Explicitly at `K' = commonExtField inp.compQuot inp.hcompQuot_cont`:**
Proves that the SPECIFIC common finite Galois intermediate field
`K' := commonExtField inp.compQuot inp.hcompQuot_cont` satisfies `FiniteDimensional K K'`,
`IsGalois K K'`, AND all three parts `(1) ∧ (2) ∧ (3)` of Theorem 1.1 simultaneously (before
every degree `D` and every prime `ℓ`) on its restricted, projected image
`restrictedProjImage inp.ρ_aug K' ℓ`, with zero abstract `ExtIdx`, zero supplied
reduction-vanishing hypotheses, and derived post-restriction containment. -/
theorem thm_1_1_at_commonExtField {n : ℕ}
    (inp : Theorem11GaloisFieldExtensionInput n) :
    letI := inp.instFieldK
    letI := inp.instFieldKbar
    letI := inp.instAlgebraKKbar
    letI := inp.instGroupCompQ
    letI := inp.instTopCompQ
    letI := inp.instDiscreteCompQ
    let K' : IntermediateField inp.K inp.Kbar :=
      commonExtField inp.compQuot inp.hcompQuot_cont
    FiniteDimensional inp.K K' ∧
    IsGalois inp.K K' ∧
    (∃ B : ℕ, ∀ (ℓ : ℕ) [Fact ℓ.Prime],
      restrictedProjImage inp.ρ_aug K' ℓ ≤ inp.specialRes.model.M_padic ℓ ∧
      ((restrictedProjImage inp.ρ_aug K' ℓ).subgroupOf
        (inp.specialRes.model.M_padic ℓ)).FiniteIndex ∧
      0 < ((restrictedProjImage inp.ρ_aug K' ℓ).subgroupOf
        (inp.specialRes.model.M_padic ℓ)).index ∧
      ((restrictedProjImage inp.ρ_aug K' ℓ).subgroupOf
        (inp.specialRes.model.M_padic ℓ)).index ≤ B) ∧
    (∀ D : ℕ, ∃ L_D : ℕ, ∀ (ℓ : ℕ) [Fact ℓ.Prime], L_D ≤ ℓ →
      HasResidualEquationsAt inp.specialRes.model.M_complex
        (reducedImage (restrictedProjImage inp.ρ_aug K' ℓ)) D) ∧
    (∃ L_ss : ℕ, ∀ (ℓ : ℕ) [Fact ℓ.Prime], L_ss ≤ ℓ →
      IsSemisimpleRing
        (matrixSpanSubalgebra (reducedImage (restrictedProjImage inp.ρ_aug K' ℓ))) ∧
      IsSemisimpleModule
        (matrixSpanSubalgebra (reducedImage (restrictedProjImage inp.ρ_aug K' ℓ)))
        (Fin n → ZMod ℓ)) := by
  let _ := inp.instFieldK
  let _ := inp.instFieldKbar
  let _ := inp.instAlgebraKKbar
  let _ := inp.instIsGaloisKKbar
  let _ := inp.instGroupCompQ
  let _ := inp.instFiniteCompQ
  let _ := inp.instTopCompQ
  let _ := inp.instDiscreteCompQ
  let K' : IntermediateField inp.K inp.Kbar :=
    commonExtField inp.compQuot inp.hcompQuot_cont
  have hK' : FiniteDimensional inp.K K' ∧ IsGalois inp.K K' :=
    commonExtField_finite_and_isGalois inp.compQuot inp.hcompQuot_cont
  let fgShared : FinitelyGeneratedSpecializationInputFromSharedModel n :=
    { specialRes := inp.specialRes
      GammaGeneric := restrictedProjImage inp.ρ_aug K'
      hSpecial_le_Generic := inp.specialRes_le_restrictedProjImage
      hGeneric_le_M := fun ℓ _ =>
        restrictedProjImage_le_of_aug_le inp.ρ_aug K' ℓ
          (inp.restrictedAugImage_le_M_aug_id ℓ) (inp.hM_aug_proj_le ℓ) }
  exact ⟨hK'.1, hK'.2,
    thm_1_1_1_c97 fgShared.toC97 inp.tor inp.ss,
    fun D => thm_1_1_2_c97 fgShared.toC97 D,
    thm_1_1_3_c97 fgShared.toC97 inp.alg⟩

/-- **Theorem 1.1 (Combined) Over an Actual Finite Galois Field Extension `K'/K`:**
Produces ONE actual finite Galois intermediate field `K' : IntermediateField inp.K inp.Kbar`
EXPLICITLY identified as `K' = commonExtField inp.compQuot inp.hcompQuot_cont` with
`FiniteDimensional K K' ∧ IsGalois K K'` BEFORE every degree `D` and every prime `ℓ`, such that
its restricted, projected joint `ℓ`-adic image `restrictedProjImage inp.ρ_aug K' ℓ` satisfies
parts `(1)` (individual local indices only), `(2)` (residual equations), and `(3)` (residual
semisimplicity) simultaneously (matching `thm_1_1_combined_c97` on
`inp.toTheorem11CommonExtensionInput`). -/
theorem thm_1_1_integral_mumford_tate_over_actual_finite_galois_field {n : ℕ}
    (inp : Theorem11GaloisFieldExtensionInput n) :
    letI := inp.instFieldK
    letI := inp.instFieldKbar
    letI := inp.instAlgebraKKbar
    letI := inp.instGroupCompQ
    letI := inp.instTopCompQ
    letI := inp.instDiscreteCompQ
    ∃ K' : IntermediateField inp.K inp.Kbar,
      K' = commonExtField inp.compQuot inp.hcompQuot_cont ∧
      FiniteDimensional inp.K K' ∧
      IsGalois inp.K K' ∧
      (∃ B : ℕ, ∀ (ℓ : ℕ) [Fact ℓ.Prime],
        restrictedProjImage inp.ρ_aug K' ℓ ≤ inp.specialRes.model.M_padic ℓ ∧
        ((restrictedProjImage inp.ρ_aug K' ℓ).subgroupOf
          (inp.specialRes.model.M_padic ℓ)).FiniteIndex ∧
        0 < ((restrictedProjImage inp.ρ_aug K' ℓ).subgroupOf
          (inp.specialRes.model.M_padic ℓ)).index ∧
        ((restrictedProjImage inp.ρ_aug K' ℓ).subgroupOf
          (inp.specialRes.model.M_padic ℓ)).index ≤ B) ∧
      (∀ D : ℕ, ∃ L_D : ℕ, ∀ (ℓ : ℕ) [Fact ℓ.Prime], L_D ≤ ℓ →
        HasResidualEquationsAt inp.specialRes.model.M_complex
          (reducedImage (restrictedProjImage inp.ρ_aug K' ℓ)) D) ∧
      (∃ L_ss : ℕ, ∀ (ℓ : ℕ) [Fact ℓ.Prime], L_ss ≤ ℓ →
        IsSemisimpleRing
          (matrixSpanSubalgebra (reducedImage (restrictedProjImage inp.ρ_aug K' ℓ))) ∧
        IsSemisimpleModule
          (matrixSpanSubalgebra (reducedImage (restrictedProjImage inp.ρ_aug K' ℓ)))
          (Fin n → ZMod ℓ)) := by
  let _ := inp.instFieldK
  let _ := inp.instFieldKbar
  let _ := inp.instAlgebraKKbar
  let _ := inp.instGroupCompQ
  let _ := inp.instTopCompQ
  let _ := inp.instDiscreteCompQ
  have h := thm_1_1_at_commonExtField inp
  exact ⟨commonExtField inp.compQuot inp.hcompQuot_cont, rfl, h⟩

end MainPathBridgesPart4

section ConcreteWitnessesPart5

/-! #### Part 5: Genuine Infinite Galois Tower Witness `ℚ ⊂ ℚ(√2) ⊂ AlgebraicClosure ℚ` -/


/-- Minimal zero-generator `StableKernelInputFromTorusSeparation` helper (keeps this module free of
downstream witness imports). -/

private def quadDiagTorusGL {R : Type*} [CommRing R] (u : Rˣ) :
    Matrix.GeneralLinearGroup (Fin 2) R where
  val := Matrix.diagonal ![u.val, 1]
  inv := Matrix.diagonal ![u.inv, 1]
  val_inv := by
    rw [Matrix.diagonal_mul_diagonal]
    ext i j
    fin_cases i <;> fin_cases j <;> simp
  inv_val := by
    rw [Matrix.diagonal_mul_diagonal]
    ext i j
    fin_cases i <;> fin_cases j <;> simp

private def quadDiagTorusHom (R : Type*) [CommRing R] :
    Rˣ →* Matrix.GeneralLinearGroup (Fin 2) R where
  toFun := quadDiagTorusGL
  map_one' := by
    apply Units.ext
    ext i j
    fin_cases i <;> fin_cases j <;> simp [quadDiagTorusGL]
  map_mul' u v := by
    apply Units.ext
    ext i j
    fin_cases i <;> fin_cases j <;> simp [quadDiagTorusGL, Matrix.mul_apply]

private noncomputable def quadDiagMonoSet (D : ℕ) : Finset (MatInvVar 2 →₀ ℕ) :=
  (Finset.range (D + 1)).biUnion fun a0 =>
    (Finset.range (D + 1)).biUnion fun a1 =>
      (Finset.range (D + 1)).biUnion fun b0 =>
        (Finset.range (D + 1)).image fun b1 =>
          Finsupp.single (Sum.inl ((0 : Fin 2), (0 : Fin 2))) a0 +
          Finsupp.single (Sum.inl ((1 : Fin 2), (1 : Fin 2))) a1 +
          Finsupp.single (Sum.inr ((0 : Fin 2), (0 : Fin 2))) b0 +
          Finsupp.single (Sum.inr ((1 : Fin 2), (1 : Fin 2))) b1

private noncomputable def quadDiagMonoValid (D : ℕ) : Finset (MatInvVar 2 →₀ ℕ) :=
  (quadDiagMonoSet D).filter fun m => m.sum (fun _ e => e) ≤ D

private def trivStableKernelWitness (k : ℕ) : StableKernelInputFromTorusSeparation k where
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

/-! ##### Genuine Infinite Galois Tower Witness: `ℚ ⊂ ℚ(√2) ⊂ AlgebraicClosure ℚ` -/

private theorem poly_X_sq_sub_two_irreducible :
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
  have hp_deg : p.natDegree = 2 := by change (Polynomial.X ^ 2 - Polynomial.C (2 : ℚ)).natDegree = 2; compute_degree!
  have hp_ne : p ≠ 0 := fun h0 => by rw [h0] at hp_deg; norm_num at hp_deg
  rw [irreducible_iff]
  refine ⟨?_, ?_⟩
  · intro hu
    have h0 := Polynomial.natDegree_eq_zero_of_isUnit hu
    omega
  · intro a b hab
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
            rw [Polynomial.degree_eq_natDegree ha_ne, ha1]
            exact le_rfl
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

/-- Concrete `SharedRationalModel 2` for the trivial connected group `M = {1} ≤ GL_2` cut out by
`{X_{0,0} - 1, X_{0,1}, X_{1,0}, X_{1,1} - 1}`. -/
noncomputable def trivialGL2DefEqs : Set (MvPolynomial (MatInvVar 2) ℚ) :=
  { MvPolynomial.X (Sum.inl (0, 0)) - 1,
    MvPolynomial.X (Sum.inl (0, 1)),
    MvPolynomial.X (Sum.inl (1, 0)),
    MvPolynomial.X (Sum.inl (1, 1)) - 1 }

noncomputable def trivialGL2SharedModel : SharedRationalModel 2 where
  defEqs := trivialGL2DefEqs
  M_complex := {1}
  M_padic := fun _ _ => ⊥
  hM_complex_iff_defEqs := by
    intro g
    constructor
    · intro hg
      have hg1 : g = 1 := hg
      subst hg1
      intro P hP
      rcases hP with rfl | rfl | rfl | rfl <;> simp [evalGL, evalMatInv]
    · intro hg
      have h00 : g.val 0 0 = 1 := by
        have h := hg (MvPolynomial.X (Sum.inl (0, 0)) - 1) (by simp [trivialGL2DefEqs])
        simp only [map_sub, MvPolynomial.map_X, map_one, evalGL, evalMatInv,
          MvPolynomial.eval_X, sub_eq_zero] at h
        exact h
      have h01 : g.val 0 1 = 0 := by
        have h := hg (MvPolynomial.X (Sum.inl (0, 1))) (by simp [trivialGL2DefEqs])
        simpa [evalGL, evalMatInv] using h
      have h10 : g.val 1 0 = 0 := by
        have h := hg (MvPolynomial.X (Sum.inl (1, 0))) (by simp [trivialGL2DefEqs])
        simpa [evalGL, evalMatInv] using h
      have h11 : g.val 1 1 = 1 := by
        have h := hg (MvPolynomial.X (Sum.inl (1, 1)) - 1) (by simp [trivialGL2DefEqs])
        simp only [map_sub, MvPolynomial.map_X, map_one, evalGL, evalMatInv,
          MvPolynomial.eval_X, sub_eq_zero] at h
        exact h
      change g = 1
      apply Units.ext
      ext i j
      fin_cases i <;> fin_cases j <;> simp [h00, h01, h10, h11]
  hM_padic_iff_defEqs := by
    intro ℓ _ g
    constructor
    · intro hg P hP
      have hg1 : g = 1 := hg
      subst hg1
      rcases hP with rfl | rfl | rfl | rfl <;> simp [evalGL, evalMatInv, padicGLToQℓ]
    · intro hg
      have h00 : g.val 0 0 = 1 := by
        have h := hg (MvPolynomial.X (Sum.inl (0, 0)) - 1) (by simp [trivialGL2DefEqs])
        have hQ : ((g.val 0 0 : ℤ_[ℓ]) : ℚ_[ℓ]) = 1 := by
          simp only [map_sub, MvPolynomial.map_X, map_one, evalGL, evalMatInv, padicGLToQℓ,
            MvPolynomial.eval_X, sub_eq_zero] at h
          exact h
        exact PadicInt.coe_inj.mp (hQ.trans PadicInt.coe_one.symm)
      have h01 : g.val 0 1 = 0 := by
        have h := hg (MvPolynomial.X (Sum.inl (0, 1))) (by simp [trivialGL2DefEqs])
        have hQ : ((g.val 0 1 : ℤ_[ℓ]) : ℚ_[ℓ]) = 0 := by
          unfold evalGL evalMatInv padicGLToQℓ at h
          rw [MvPolynomial.map_X, MvPolynomial.eval_X] at h
          exact h
        exact PadicInt.coe_inj.mp (hQ.trans PadicInt.coe_zero.symm)
      have h10 : g.val 1 0 = 0 := by
        have h := hg (MvPolynomial.X (Sum.inl (1, 0))) (by simp [trivialGL2DefEqs])
        have hQ : ((g.val 1 0 : ℤ_[ℓ]) : ℚ_[ℓ]) = 0 := by
          unfold evalGL evalMatInv padicGLToQℓ at h
          rw [MvPolynomial.map_X, MvPolynomial.eval_X] at h
          exact h
        exact PadicInt.coe_inj.mp (hQ.trans PadicInt.coe_zero.symm)
      have h11 : g.val 1 1 = 1 := by
        have h := hg (MvPolynomial.X (Sum.inl (1, 1)) - 1) (by simp [trivialGL2DefEqs])
        have hQ : ((g.val 1 1 : ℤ_[ℓ]) : ℚ_[ℓ]) = 1 := by
          simp only [map_sub, MvPolynomial.map_X, map_one, evalGL, evalMatInv, padicGLToQℓ,
            MvPolynomial.eval_X, sub_eq_zero] at h
          exact h
        exact PadicInt.coe_inj.mp (hQ.trans PadicInt.coe_one.symm)
      change g = 1
      apply Units.ext
      ext i j
      fin_cases i <;> fin_cases j <;> simp [h00, h01, h10, h11]

private noncomputable def trivBasis (m : MatInvVar 2 →₀ ℕ) : MvPolynomial (MatInvVar 2) ℤ :=
  MvPolynomial.monomial m 1 - 1

private theorem triv_diag_supp {D : ℕ} {m : MatInvVar 2 →₀ ℕ} (hm : m ∈ quadDiagMonoValid D) :
    ∀ v ∈ m.support,
      v = Sum.inl (0, 0) ∨ v = Sum.inl (1, 1) ∨ v = Sum.inr (0, 0) ∨ v = Sum.inr (1, 1) := by
  rw [quadDiagMonoValid, Finset.mem_filter] at hm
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

private theorem triv_eval1_diag {R : Type} [CommRing R] (m : MatInvVar 2 →₀ ℕ)
    (hdiag : ∀ v ∈ m.support,
      v = Sum.inl (0, 0) ∨ v = Sum.inl (1, 1) ∨ v = Sum.inr (0, 0) ∨ v = Sum.inr (1, 1)) :
    evalGL (MvPolynomial.monomial m (1 : R)) (1 : Matrix.GeneralLinearGroup (Fin 2) R) = 1 := by
  unfold evalGL evalMatInv
  rw [MvPolynomial.eval_monomial, one_mul, Finsupp.prod]
  refine Finset.prod_eq_one fun v hv => ?_
  rcases hdiag v hv with rfl | rfl | rfl | rfl <;> simp

private theorem triv_eval1_basis {R : Type} [CommRing R] (m : MatInvVar 2 →₀ ℕ)
    (hdiag : ∀ v ∈ m.support,
      v = Sum.inl (0, 0) ∨ v = Sum.inl (1, 1) ∨ v = Sum.inr (0, 0) ∨ v = Sum.inr (1, 1)) :
    evalGL (MvPolynomial.map (Int.castRingHom R) (trivBasis m))
      (1 : Matrix.GeneralLinearGroup (Fin 2) R) = 0 := by
  have hmap : MvPolynomial.map (Int.castRingHom R) (trivBasis m) =
      MvPolynomial.monomial m (1 : R) - 1 := by
    unfold trivBasis
    rw [map_sub, MvPolynomial.map_monomial, (Int.castRingHom R).map_one,
      (MvPolynomial.map (Int.castRingHom R)).map_one]
  rw [hmap]
  have hsub : evalGL (MvPolynomial.monomial m (1 : R) - 1)
      (1 : Matrix.GeneralLinearGroup (Fin 2) R) =
      evalGL (MvPolynomial.monomial m (1 : R)) (1 : Matrix.GeneralLinearGroup (Fin 2) R) -
      evalGL (1 : MvPolynomial (MatInvVar 2) R) (1 : Matrix.GeneralLinearGroup (Fin 2) R) := by
    unfold evalGL evalMatInv; exact map_sub _ _ _
  have hone : evalGL (1 : MvPolynomial (MatInvVar 2) R)
      (1 : Matrix.GeneralLinearGroup (Fin 2) R) = 1 := by
    unfold evalGL evalMatInv; exact map_one _
  rw [hsub, triv_eval1_diag (R := R) m hdiag, hone, sub_self]

private theorem triv_mem_diagValid {D : ℕ} {m : MatInvVar 2 →₀ ℕ}
    (hdeg : m.sum (fun _ e => e) ≤ D)
    (hdiag : ∀ v ∈ m.support,
      v = Sum.inl (0, 0) ∨ v = Sum.inl (1, 1) ∨ v = Sum.inr (0, 0) ∨ v = Sum.inr (1, 1)) :
    m ∈ quadDiagMonoValid D := by
  rw [quadDiagMonoValid, Finset.mem_filter]
  refine ⟨?_, hdeg⟩
  have hle : ∀ v : MatInvVar 2, m v < D + 1 := fun v => by
    by_cases hv : v ∈ m.support
    · have := Finset.single_le_sum (f := fun x => m x) (fun _ _ => Nat.zero_le _) hv
      change m v ≤ m.sum (fun _ e => e) at this
      omega
    · rw [Finsupp.notMem_support_iff.mp hv]; omega
  rw [quadDiagMonoSet, Finset.mem_biUnion]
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

private theorem trivBasis_deg {D : ℕ} {m : MatInvVar 2 →₀ ℕ} (hm : m ∈ quadDiagMonoValid D) :
    (trivBasis m).totalDegree ≤ D := by
  have hdeg : m.sum (fun _ e => e) ≤ D := (Finset.mem_filter.mp hm).2
  refine (MvPolynomial.totalDegree_sub _ _).trans (max_le ?_ (by simp))
  rw [MvPolynomial.totalDegree_monomial _ one_ne_zero]
  exact hdeg

private theorem triv_diagProj_monomial {R : Type} [CommRing R] (m : MatInvVar 2 →₀ ℕ) (c : R) :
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

private noncomputable def trivGL2ResShared : ResidualEquationsInputFromSharedModel 2 where
  model := trivialGL2SharedModel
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
  auxRank := fun D _ => (quadDiagMonoValid D).card
  auxInput := fun D _ => trivStableKernelWitness (quadDiagMonoValid D).card
  auxMinor := fun _ _ => 1
  hauxMinor_ne := fun _ _ _ => one_ne_zero
  psi := fun D _ =>
    let e := (quadDiagMonoValid D).equivFin
    { toFun := fun v => Finset.univ.sum fun i : Fin (quadDiagMonoValid D).card =>
        MvPolynomial.C (v i) * trivBasis (e.symm i).1
      map_add' := fun v w => by
        simp only [Pi.add_apply, map_add, add_mul, Finset.sum_add_distrib]
      map_smul' := fun c v => by
        simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, map_mul, mul_assoc,
          ← Finset.mul_sum, MvPolynomial.smul_eq_C_mul] }
  hpsi_lam := fun D _ v => by
    dsimp only [trivStableKernelWitness, LinearMap.zero_apply, LinearMap.coe_mk,
      AddHom.coe_mk]
    symm
    unfold evalMatInv
    rw [map_sum]
    refine Finset.sum_eq_zero fun i _ => ?_
    rw [map_mul]
    have h1Z : evalGL (trivBasis (((quadDiagMonoValid D).equivFin.symm i).1))
        (1 : Matrix.GeneralLinearGroup (Fin 2) ℤ) = 0 := by
      have h := triv_eval1_basis (R := ℤ) (((quadDiagMonoValid D).equivFin.symm i).1)
        (triv_diag_supp (((quadDiagMonoValid D).equivFin.symm i).2))
      have hid : MvPolynomial.map (Int.castRingHom ℤ)
          (trivBasis (((quadDiagMonoValid D).equivFin.symm i).1)) =
          trivBasis (((quadDiagMonoValid D).equivFin.symm i).1) := by
        have hrid : Int.castRingHom ℤ = RingHom.id ℤ := by ext; simp
        rw [hrid, MvPolynomial.map_id]
      rwa [hid] at h
    change MvPolynomial.eval _ (MvPolynomial.C (v i)) *
      evalGL (trivBasis (((quadDiagMonoValid D).equivFin.symm i).1)) 1 = 0
    rw [h1Z, mul_zero]
  hpsi_annihilator := fun D _ _ v _ => by
    refine ⟨?_, ?_⟩
    · refine (MvPolynomial.totalDegree_finsetSum _ _).trans ?_
      rw [Finset.sup_le_iff]
      intro i _
      refine (MvPolynomial.totalDegree_mul _ _).trans ?_
      rw [MvPolynomial.totalDegree_C, zero_add]
      exact trivBasis_deg (((quadDiagMonoValid D).equivFin.symm i).2)
    · intro g hg
      have hg1 : g = 1 := hg
      subst hg1
      simp only [LinearMap.coe_mk, AddHom.coe_mk, evalGL, evalMatInv, map_sum, map_mul]
      refine Finset.sum_eq_zero fun i _ => ?_
      have h1C : evalGL (MvPolynomial.map (Int.castRingHom ℂ)
          (trivBasis (((quadDiagMonoValid D).equivFin.symm i).1)))
          (1 : Matrix.GeneralLinearGroup (Fin 2) ℂ) = 0 :=
        triv_eval1_basis (R := ℂ) (((quadDiagMonoValid D).equivFin.symm i).1)
          (triv_diag_supp (((quadDiagMonoValid D).equivFin.symm i).2))
      change _ * evalGL (MvPolynomial.map (Int.castRingHom ℂ) _) 1 = 0
      rw [h1C, mul_zero]
  blockId := fun i => i.val
  hOffBlock_vanish := fun a b hab g hg => by
    have hg1 : g = 1 := hg
    subst hg1
    fin_cases a <;> fin_cases b <;> simp_all
  hpsi_deg := fun D _ _ i => by
    simp only [LinearMap.coe_mk, AddHom.coe_mk]
    rw [Finset.sum_eq_single i]
    · simp only [Pi.single_eq_same, map_one, one_mul]
      exact trivBasis_deg (((quadDiagMonoValid D).equivFin.symm i).2)
    · intro j _ hji
      simp [Pi.single_eq_of_ne hji]
    · intro hi; exact (hi (Finset.mem_univ i)).elim
  hpsi_block_proj_surj := fun D _ _ ℓ _ _ _ _ f hf _ => by
    let e := (quadDiagMonoValid D).equivFin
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
      refine Finset.sum_congr rfl fun m _ => triv_diagProj_monomial m (f.coeff m)
    have hg_sub : g.support ⊆ quadDiagMonoValid D := by
      intro m hm
      rw [hg_eq] at hm
      have hmem := MvPolynomial.support_sum hm
      rw [Finset.mem_biUnion] at hmem
      rcases hmem with ⟨m', hm', hm_in⟩
      split_ifs at hm_in with hdiag
      · have hmeq : m = m' := by
          have hsub' := MvPolynomial.support_monomial_subset hm_in
          exact Finset.mem_singleton.mp hsub'
        subst hmeq
        have hm_deg : m.sum (fun _ e => e) ≤ D :=
          (Finset.le_sup (f := fun s : MatInvVar 2 →₀ ℕ => s.sum fun _ e => e) hm').trans hf.1
        exact triv_mem_diagValid hm_deg hdiag
      · simp at hm_in
    have hf1 : evalGL f (1 : Matrix.GeneralLinearGroup (Fin 2) (ZMod ℓ)) = 0 :=
      hf.2 1 ⟨1, rfl, map_one _⟩
    have hg1 : evalGL g (1 : Matrix.GeneralLinearGroup (Fin 2) (ZMod ℓ)) = 0 := by
      have heq1 : evalGL g (1 : Matrix.GeneralLinearGroup (Fin 2) (ZMod ℓ)) =
          evalGL f (1 : Matrix.GeneralLinearGroup (Fin 2) (ZMod ℓ)) := by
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
          rcases v with ⟨i, j⟩ | ⟨i, j⟩ <;> fin_cases i <;> fin_cases j <;>
            simp_all
      exact heq1.trans hf1
    have hsum_coeff0 : (Finset.univ.sum fun m : quadDiagMonoValid D => g.coeff m.1) = 0 := by
      have hge : evalGL g (1 : Matrix.GeneralLinearGroup (Fin 2) (ZMod ℓ)) =
          Finset.univ.sum fun m : quadDiagMonoValid D => g.coeff m.1 := by
        have hattach : (Finset.univ.sum fun m : quadDiagMonoValid D => g.coeff m.1) =
            (quadDiagMonoValid D).sum fun m => g.coeff m := by
          rw [Finset.univ_eq_attach]
          exact Finset.sum_attach (quadDiagMonoValid D) (fun m => g.coeff m)
        rw [hattach]
        unfold evalGL evalMatInv
        conv_lhs => rw [MvPolynomial.as_sum g]
        rw [map_sum]
        rw [Finset.sum_subset hg_sub]
        · refine Finset.sum_congr rfl fun m hm => ?_
          rw [MvPolynomial.eval_monomial]
          have h1 := triv_eval1_diag (R := ZMod ℓ) m (triv_diag_supp hm)
          unfold evalGL evalMatInv at h1
          rw [MvPolynomial.eval_monomial, one_mul] at h1
          rw [h1, mul_one]
        · intro m _ hm_not
          simp [MvPolynomial.notMem_support_iff.mp hm_not]
      exact hge.symm.trans hg1
    refine ⟨fun i => g.coeff (e.symm i).1, ?_⟩
    have hpsi_single : ∀ i : Fin (quadDiagMonoValid D).card,
        (Finset.univ.sum fun j : Fin (quadDiagMonoValid D).card =>
          MvPolynomial.C (Pi.single (M := fun _ => ℤ) i (1 : ℤ) j) * trivBasis (e.symm j).1) =
          trivBasis (e.symm i).1 := fun i => by
      rw [Finset.sum_eq_single i]
      · simp
      · intro j _ hji
        rw [Pi.single_eq_of_ne hji, map_zero, zero_mul]
      · intro hi; exact (hi (Finset.mem_univ i)).elim
    simp only [LinearMap.coe_mk, AddHom.coe_mk]
    have hreidx : (Finset.univ.sum fun i : Fin (quadDiagMonoValid D).card =>
        MvPolynomial.C (g.coeff (e.symm i).1) *
          redMatInvPoly ℓ (Finset.univ.sum fun j : Fin (quadDiagMonoValid D).card =>
            MvPolynomial.C (Pi.single (M := fun _ => ℤ) i (1 : ℤ) j) * trivBasis (e.symm j).1)) =
        Finset.univ.sum fun m : quadDiagMonoValid D =>
          MvPolynomial.C (g.coeff m.1) * redMatInvPoly ℓ (trivBasis m.1) := by
      simp_rw [hpsi_single]
      exact Fintype.sum_equiv e.symm _ _ fun _ => rfl
    rw [hreidx]
    have hred : ∀ m : quadDiagMonoValid D,
        redMatInvPoly ℓ (trivBasis m.1) = MvPolynomial.monomial m.1 (1 : ZMod ℓ) - 1 := fun m => by
      unfold redMatInvPoly trivBasis
      rw [map_sub, MvPolynomial.map_monomial]
      simp
    simp_rw [hred, mul_sub, mul_one, Finset.sum_sub_distrib, ← map_sum, hsum_coeff0,
      map_zero, sub_zero]
    have hattach : (Finset.univ.sum fun m : quadDiagMonoValid D =>
        MvPolynomial.C (g.coeff m.1) * MvPolynomial.monomial m.1 (1 : ZMod ℓ)) =
        (quadDiagMonoValid D).sum fun m =>
          MvPolynomial.C (g.coeff m) * MvPolynomial.monomial m (1 : ZMod ℓ) := by
      rw [Finset.univ_eq_attach]
      exact Finset.sum_attach (quadDiagMonoValid D)
        (fun m => MvPolynomial.C (g.coeff m) * MvPolynomial.monomial m (1 : ZMod ℓ))
    rw [hattach]
    conv_lhs => rw [MvPolynomial.as_sum g]
    rw [Finset.sum_subset hg_sub]
    · refine Finset.sum_congr rfl fun m _ => by rw [MvPolynomial.C_mul_monomial, mul_one]
    · intro m _ hm_not
      simp [MvPolynomial.notMem_support_iff.mp hm_not]
  hpsi_equivariant := fun _ _ _ _ _ _ => ⟨1, 1, ⟨1, rfl, map_one _⟩, fun _ _ => by simp [trivStableKernelWitness]⟩

private noncomputable def trivGL2Tor :
    TorusQuotientInputC97 2 trivialGL2SharedModel.M_padic (fun _ _ => ⊥) where
  dimT := 0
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
    ⟨PUnit, inferInstance, ⊤, 1, inferInstance, isOpen_discrete _, by intro x _; simp⟩

private noncomputable def trivGL2SS :
    SemisimpleReductionInputFromTangentAndBezout 2 trivialGL2SharedModel.M_complex
      trivialGL2SharedModel.M_padic trivGL2Tor.S_padic (fun _ _ => ⊥) where
  dimS := 0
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
  hComm_in_S := fun _ _ _ g h hg hh => by
    have hg1 : g = 1 := hg
    have hh1 : h = 1 := hh
    subst hg1; subst hh1; simp [trivGL2Tor]
  hNoether_card := fun ℓ _ _ => by
    have hsub : Subsingleton (reducedImage (trivGL2Tor.S_padic ℓ)) :=
      ⟨fun a b => by
        rcases a with ⟨_, ⟨x, hx, rfl⟩⟩
        rcases b with ⟨_, ⟨y, hy, rfl⟩⟩
        have hx1 : x = 1 := hx
        have hy1 : y = 1 := hy
        subst hx1; subst hy1; rfl⟩
    rw [Nat.card_unique]; simp
  hJordan_complex := fun m hm G _ => by
    have hm0 : m = 0 := Nat.eq_zero_of_le_zero hm
    subst hm0
    refine ⟨⊤, inferInstance, fun x y => ?_, by simp⟩
    apply Subtype.ext; apply Subtype.ext; apply Units.ext; ext i; exact Fin.elim0 i
  hGamma_closed := fun ℓ _ _ _ => by
    have heq : { A : Matrix (Fin 2) (Fin 2) ℤ_[ℓ] |
        ∃ g ∈ (⊥ : Subgroup (Matrix.GeneralLinearGroup (Fin 2) ℤ_[ℓ])), g.val = A } = {1} := by
      ext A; simp [eq_comm]
    rw [heq]; exact isClosed_singleton
  hLie_tangent := fun ℓ _ _ _ _ => by
    refine ⟨{ MvPolynomial.X (Sum.inl (0, 0)) - 1, MvPolynomial.X (Sum.inl (0, 1)),
              MvPolynomial.X (Sum.inl (1, 0)), MvPolynomial.X (Sum.inl (1, 1)) - 1 },
            { MvPolynomial.X (Sum.inl (0, 0)) - 1, MvPolynomial.X (Sum.inl (0, 1)),
              MvPolynomial.X (Sum.inl (1, 0)), MvPolynomial.X (Sum.inl (1, 1)) - 1 },
            ⊥, ⊥, by simp, ?_, ?_, ?_, fun _ hY _ => hY, fun _ _ X hX => by
              have h0 : X = 0 := hX; subst h0; simp,
            fun F _ Y hY => by
              have h0 : Y = 0 := hY; subst h0
              unfold evalDualTangent
              have hdg1 : dualTangentGL (0 : Matrix (Fin 2) (Fin 2) (ZMod ℓ)) = 1 := by
                apply Units.ext
                ext i j
                · fin_cases i <;> fin_cases j <;> simp [dualTangentGL, dualTangentMat]
                · fin_cases i <;> fin_cases j <;> simp [dualTangentGL, dualTangentMat]
              rw [hdg1]
              have hcomm := evalGL_map_ringHom (RingHom.id (ZMod ℓ))
                (TrivSqZeroExt.inlHom (ZMod ℓ) (ZMod ℓ)) (redMatInvPoly ℓ F)
                (1 : Matrix.GeneralLinearGroup (Fin 2) (ZMod ℓ))
                (1 : Matrix.GeneralLinearGroup (Fin 2) (DualNumber (ZMod ℓ)))
                (fun i j => by by_cases hij : i = j <;> simp [hij])
                (fun i j => by by_cases hij : i = j <;> simp [hij])
              rw [MvPolynomial.map_id, RingHom.comp_id] at hcomm
              rw [← hcomm]
              simp,
            by simp, ?_, ?_⟩
    · intro f hf
      rcases hf with rfl | rfl | rfl | rfl
      · exact (MvPolynomial.totalDegree_sub _ _).trans (max_le (by rw [MvPolynomial.totalDegree_X]) (by simp))
      · rw [MvPolynomial.totalDegree_X]
      · rw [MvPolynomial.totalDegree_X]
      · exact (MvPolynomial.totalDegree_sub _ _).trans (max_le (by rw [MvPolynomial.totalDegree_X]) (by simp))
    · intro f hf h hh
      rcases hh with ⟨g, hg, rfl⟩
      have hg1 : g = 1 := hg
      subst hg1
      rcases hf with rfl | rfl | rfl | rfl <;> simp [evalGL, evalMatInv]
    · intro Y hY
      have h00 : Y 0 0 = 0 := by
        have h := hY (MvPolynomial.X (Sum.inl (0, 0)) - 1) (by simp)
        simpa [evalDualTangent, evalGL, evalMatInv, dualTangentGL, dualTangentMat] using h
      have h01 : Y 0 1 = 0 := by
        have h := hY (MvPolynomial.X (Sum.inl (0, 1))) (by simp)
        simpa [evalDualTangent, evalGL, evalMatInv, dualTangentGL, dualTangentMat] using h
      have h10 : Y 1 0 = 0 := by
        have h := hY (MvPolynomial.X (Sum.inl (1, 0))) (by simp)
        simpa [evalDualTangent, evalGL, evalMatInv, dualTangentGL, dualTangentMat] using h
      have h11 : Y 1 1 = 0 := by
        have h := hY (MvPolynomial.X (Sum.inl (1, 1)) - 1) (by simp)
        simpa [evalDualTangent, evalGL, evalMatInv, dualTangentGL, dualTangentMat] using h
      ext i j; fin_cases i <;> fin_cases j <;> simp [h00, h01, h10, h11]
    · intro F hF y hy
      have hy1 : y = 1 := hy
      subst hy1
      rcases hF with rfl | rfl | rfl | rfl <;> simp [evalGL, evalMatInv]
    · intro Y hY
      have h00 : Y 0 0 = 0 := by
        have h := hY (MvPolynomial.X (Sum.inl (0, 0)) - 1) (by simp)
        simpa [redMatInvPoly, evalDualTangent, evalGL, evalMatInv, dualTangentGL, dualTangentMat] using h
      have h01 : Y 0 1 = 0 := by
        have h := hY (MvPolynomial.X (Sum.inl (0, 1))) (by simp)
        simpa [redMatInvPoly, evalDualTangent, evalGL, evalMatInv, dualTangentGL, dualTangentMat] using h
      have h10 : Y 1 0 = 0 := by
        have h := hY (MvPolynomial.X (Sum.inl (1, 0))) (by simp)
        simpa [redMatInvPoly, evalDualTangent, evalGL, evalMatInv, dualTangentGL, dualTangentMat] using h
      have h11 : Y 1 1 = 0 := by
        have h := hY (MvPolynomial.X (Sum.inl (1, 1)) - 1) (by simp)
        simpa [redMatInvPoly, evalDualTangent, evalGL, evalMatInv, dualTangentGL, dualTangentMat] using h
      ext i j; fin_cases i <;> fin_cases j <;> simp [h00, h01, h10, h11]
  hExceptional_semisimple := fun ℓ _ _ => by
    refine ⟨?_, ?_, ?_, ?_⟩
    · have heq : ((trivGL2Tor.S_padic ℓ : Subgroup (Matrix.GeneralLinearGroup (Fin 2) ℤ_[ℓ])) :
          Set (Matrix.GeneralLinearGroup (Fin 2) ℤ_[ℓ])) = {1} := by ext g; simp [trivGL2Tor]
      rw [heq]; exact isClosed_singleton
    · have heq : ((⊥ : Subgroup (Matrix.GeneralLinearGroup (Fin 2) ℤ_[ℓ])) :
          Set (Matrix.GeneralLinearGroup (Fin 2) ℤ_[ℓ])) = {1} := by ext g; simp
      rw [heq]; exact isClosed_singleton
    · have hbot : padicTangentLieSubmodule ((trivGL2Tor.S_padic ℓ).map (padicGLToQℓ 2 ℓ)) = ⊥ := by
        rw [eq_bot_iff]
        unfold padicTangentLieSubmodule
        rw [Submodule.span_le]
        intro X hX
        rcases hX with ⟨c, gseq, _, _, hg_mem, htend⟩
        change X = 0
        have h1 : ∀ k, gseq k = 1 := fun k => by
          rcases hg_mem k with ⟨g, hg, hge⟩
          have hg1 : g = 1 := hg
          subst hg1
          exact hge.symm.trans (map_one _)
        have hconst : Filter.Tendsto (fun k : ℕ => (c k)⁻¹ • ((gseq k).val - 1))
            Filter.atTop (nhds 0) := by
          have hz : (fun k : ℕ => (c k)⁻¹ • ((gseq k).val - 1)) = fun _ => 0 := by
            ext k; rw [h1 k]; simp
          rw [hz]; exact tendsto_const_nhds
        exact tendsto_nhds_unique htend hconst
      rw [hbot]; simp
    · intro Γ₀ _ B a hB g hg
      rcases hg with ⟨x, hx, rfl⟩
      have hx1 : x = 1 := hx
      subst hx1
      simpa using hB 1 Γ₀.one_mem

private noncomputable def trivGL2Alg
    (Gamma : ∀ (ℓ : ℕ) [Fact ℓ.Prime], Subgroup (Matrix.GeneralLinearGroup (Fin 2) ℤ_[ℓ])) :
    SemisimpleAlgebraInputFromSmithProj 2 trivialGL2SharedModel.M_complex Gamma where
  algQ := ⊥
  hNatural_semisimple_Q := by
    rw [isSemisimpleModule_iff]
    refine ⟨fun N => ?_⟩
    let NQ : Submodule ℚ (Fin 2 → ℚ) :=
      { carrier := (N : Set (Fin 2 → ℚ))
        add_mem' := fun ha hb => N.add_mem ha hb
        zero_mem' := N.zero_mem
        smul_mem' := fun q v hv => by
          have hmem : algebraMap ℚ (Matrix (Fin 2) (Fin 2) ℚ) q ∈
              (⊥ : Subalgebra ℚ (Matrix (Fin 2) (Fin 2) ℚ)) :=
            Subalgebra.algebraMap_mem _ q
          have hsm : (⟨algebraMap ℚ (Matrix (Fin 2) (Fin 2) ℚ) q, hmem⟩ :
              (⊥ : Subalgebra ℚ (Matrix (Fin 2) (Fin 2) ℚ))) • v ∈ N := N.smul_mem _ hv
          have heq : (⟨algebraMap ℚ (Matrix (Fin 2) (Fin 2) ℚ) q, hmem⟩ :
              (⊥ : Subalgebra ℚ (Matrix (Fin 2) (Fin 2) ℚ))) • v = q • v := by
            ext i
            change (Matrix.mulVec (algebraMap ℚ (Matrix (Fin 2) (Fin 2) ℚ) q) v) i = q * v i
            simp [Algebra.algebraMap_eq_smul_one, Matrix.smul_mulVec]
          rwa [heq] at hsm }
    rcases Submodule.exists_isCompl NQ with ⟨MQ, hcompl⟩
    let M : Submodule (⊥ : Subalgebra ℚ (Matrix (Fin 2) (Fin 2) ℚ)) (Fin 2 → ℚ) :=
      { carrier := (MQ : Set (Fin 2 → ℚ))
        add_mem' := fun ha hb => MQ.add_mem ha hb
        zero_mem' := MQ.zero_mem
        smul_mem' := fun a v hv => by
          rcases Algebra.mem_bot.mp a.2 with ⟨q, hq⟩
          have heq : a • v = q • v := by
            ext i
            change (Matrix.mulVec a.1 v) i = q * v i
            rw [← hq]
            simp [Algebra.algebraMap_eq_smul_one, Matrix.smul_mulVec]
          rw [heq]
          exact MQ.smul_mem q hv }
    refine ⟨M, ?_⟩
    rw [isCompl_iff]
    constructor
    · rw [disjoint_iff, eq_bot_iff]
      intro v hv
      exact hcompl.disjoint.le_bot hv
    · rw [codisjoint_iff, eq_top_iff]
      intro v _
      have hv' : v ∈ NQ ⊔ MQ := by rw [hcompl.sup_eq_top]; trivial
      rcases Submodule.mem_sup.mp hv' with ⟨a, ha, b, hb, rfl⟩
      exact Submodule.add_mem_sup ha hb
  hAnn_iff := fun y => by
    constructor
    · intro h g hg
      have hg1 : g = 1 := hg
      subst hg1
      have h1 := h 1 (Subalgebra.one_mem _)
      have h1C := congrArg (algebraMap ℚ ℂ) h1
      have hterm : ∀ p : Fin 2 × Fin 2,
          algebraMap ℚ ℂ ((y p : ℚ) * (1 : Matrix (Fin 2) (Fin 2) ℚ) p.1 p.2) =
          (y p : ℂ) * (1 : Matrix (Fin 2) (Fin 2) ℂ) p.1 p.2 := fun p => by
        by_cases hp : p.1 = p.2 <;> simp [Matrix.one_apply, hp]
      rw [map_sum, map_zero] at h1C
      simpa [hterm] using h1C
    · intro h M hM
      rw [Algebra.mem_bot] at hM
      rcases hM with ⟨q, rfl⟩
      have h1 := h 1 rfl
      have h1Q : Finset.univ.sum (fun p : Fin 2 × Fin 2 =>
          (y p : ℚ) * (1 : Matrix (Fin 2) (Fin 2) ℚ) p.1 p.2) = 0 := by
        have hterm : ∀ p : Fin 2 × Fin 2,
            algebraMap ℚ ℂ ((y p : ℚ) * (1 : Matrix (Fin 2) (Fin 2) ℚ) p.1 p.2) =
            (y p : ℂ) * (1 : Matrix (Fin 2) (Fin 2) ℂ) p.1 p.2 := fun p => by
          by_cases hp : p.1 = p.2 <;> simp [Matrix.one_apply, hp]
        have hcast : algebraMap ℚ ℂ (Finset.univ.sum fun p : Fin 2 × Fin 2 =>
            (y p : ℚ) * (1 : Matrix (Fin 2) (Fin 2) ℚ) p.1 p.2) = 0 := by
          rw [map_sum]
          simpa [hterm] using h1
        exact (algebraMap ℚ ℂ).injective (hcast.trans (map_zero _).symm)
      have hq : Finset.univ.sum (fun p : Fin 2 × Fin 2 =>
          (y p : ℚ) * (algebraMap ℚ (Matrix (Fin 2) (Fin 2) ℚ) q) p.1 p.2) =
          q * Finset.univ.sum (fun p : Fin 2 × Fin 2 =>
            (y p : ℚ) * (1 : Matrix (Fin 2) (Fin 2) ℚ) p.1 p.2) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun p _ => ?_
        simp [Algebra.algebraMap_eq_smul_one]
        ring
      rw [hq, h1Q, mul_zero]

/-- **Genuine Infinite-Galois-Tower (`ℚ ⊂ ℚ(√2) ⊂ AlgebraicClosure ℚ`) End-to-End Witness:**
Constructs a genuine degree-2 Galois intermediate field `L = ℚ(√2)` inside `AlgebraicClosure ℚ`,
takes the continuous Krull-topology component quotient `compQuot := restrictNormalHom L` onto
`CompQ = (L ≃ₐ[ℚ] L)` (of cardinality `2`), defines an augmented `ℓ`-adic Galois representation
`ρ_aug ℓ : Gal(ℚ̄/ℚ) →* GL_2(ℤ_[ℓ]) × ℤ_[ℓ]ˣ` with a nontrivial `±1` action on BOTH `V`
(`diag(-1, 1)`) and the extra `ℤ_[ℓ]ˣ` coordinate (testing coordinate projection; not the `ℓ`-adic
cyclotomic Tate character) — so `restrictedProjImage ρ_aug ⊥ ℓ ≰ M_padic ℓ` at every odd prime `ℓ`
(showing passing to `K'` is genuinely necessary!) — and proves on **ONE SINGLE BINDER `K'`**
(explicitly identified as `K' = commonExtField inp.compQuot inp.hcompQuot_cont`, with
`Module.finrank inp.K K' = 2` and `K' ≠ ⊥`) that `FiniteDimensional`, `IsGalois`, AND all three
Theorem 1.1 conclusions hold simultaneously for that exact degree-2 field `K' = ℚ(√2)`! -/
theorem actual_galois_field_quad_tate_witness :
    ∃ (inp : Theorem11GaloisFieldExtensionInput 2),
      inp.K = ℚ ∧
      inp.Kbar = AlgebraicClosure ℚ ∧
      (∀ (ℓ : ℕ) [Fact ℓ.Prime], ℓ ≠ 2 →
        letI := inp.instFieldK
        letI := inp.instFieldKbar
        letI := inp.instAlgebraKKbar
        ¬ (restrictedProjImage inp.ρ_aug ⊥ ℓ ≤ inp.specialRes.model.M_padic ℓ)) ∧
      (letI := inp.instFieldK
       letI := inp.instFieldKbar
       letI := inp.instAlgebraKKbar
       letI := inp.instGroupCompQ
       letI := inp.instTopCompQ
       letI := inp.instDiscreteCompQ
       ∃ K' : IntermediateField inp.K inp.Kbar,
         K' = commonExtField inp.compQuot inp.hcompQuot_cont ∧
         FiniteDimensional inp.K K' ∧
         IsGalois inp.K K' ∧
         Module.finrank inp.K K' = 2 ∧
         K' ≠ ⊥ ∧
         (∃ B : ℕ, ∀ (ℓ : ℕ) [Fact ℓ.Prime],
           restrictedProjImage inp.ρ_aug K' ℓ ≤ inp.specialRes.model.M_padic ℓ ∧
           ((restrictedProjImage inp.ρ_aug K' ℓ).subgroupOf
             (inp.specialRes.model.M_padic ℓ)).FiniteIndex ∧
           0 < ((restrictedProjImage inp.ρ_aug K' ℓ).subgroupOf
             (inp.specialRes.model.M_padic ℓ)).index ∧
           ((restrictedProjImage inp.ρ_aug K' ℓ).subgroupOf
             (inp.specialRes.model.M_padic ℓ)).index ≤ B) ∧
         (∀ D : ℕ, ∃ L_D : ℕ, ∀ (ℓ : ℕ) [Fact ℓ.Prime], L_D ≤ ℓ →
           HasResidualEquationsAt inp.specialRes.model.M_complex
             (reducedImage (restrictedProjImage inp.ρ_aug K' ℓ)) D) ∧
         (∃ L_ss : ℕ, ∀ (ℓ : ℕ) [Fact ℓ.Prime], L_ss ≤ ℓ →
           IsSemisimpleRing
             (matrixSpanSubalgebra (reducedImage (restrictedProjImage inp.ρ_aug K' ℓ))) ∧
           IsSemisimpleModule
             (matrixSpanSubalgebra (reducedImage (restrictedProjImage inp.ρ_aug K' ℓ)))
             (Fin 2 → ZMod ℓ))) := by
  classical
  -- Step 1: Build `L = ℚ(√2) : IntermediateField ℚ (AlgebraicClosure ℚ)` with `finrank = 2` and `IsGalois`.
  let f : Polynomial ℚ := Polynomial.X ^ 2 - Polynomial.C (2 : ℚ)
  have hf_irred : Irreducible f := poly_X_sq_sub_two_irreducible
  have hf_monic : f.Monic := by
    unfold f
    exact Polynomial.monic_X_pow_sub_C 2 (by decide)
  have hf_deg : f.degree ≠ 0 := by
    have hnd : f.natDegree = 2 := by unfold f; compute_degree!
    rw [Polynomial.degree_eq_natDegree hf_monic.ne_zero, hnd]
    decide
  rcases IsAlgClosed.exists_root (f.map (algebraMap ℚ (AlgebraicClosure ℚ))) (by
    rw [Polynomial.degree_map]; exact hf_deg) with ⟨r, hr⟩
  have hr_sq : r ^ 2 = 2 := by
    have hr' : (Polynomial.X ^ 2 - Polynomial.C (2 : ℚ)).aeval r = 0 := by
      simpa [f, Polynomial.IsRoot, Polynomial.aeval_def, Polynomial.eval_map] using hr
    simpa [sub_eq_zero] using hr'
  have hr_minpoly : minpoly ℚ r = f := by
    refine (minpoly.eq_of_irreducible_of_monic hf_irred ?_ hf_monic).symm
    simp [f, hr_sq]
  let L : IntermediateField ℚ (AlgebraicClosure ℚ) := IntermediateField.adjoin ℚ ({r} : Set _)
  have hr_int : IsIntegral ℚ r :=
    ⟨f, hf_monic, by simp [f, hr_sq]⟩
  have hL_fin : FiniteDimensional ℚ L :=
    IntermediateField.adjoin.finiteDimensional hr_int
  have hL_finrank : Module.finrank ℚ L = 2 := by
    have h1 := IntermediateField.adjoin.finrank hr_int
    rw [hr_minpoly] at h1
    have hnd : f.natDegree = 2 := by unfold f; compute_degree!
    rw [hnd] at h1
    exact h1
  have hL_ne_bot : L ≠ ⊥ := by
    intro hbot
    have h1 : Module.finrank ℚ (⊥ : IntermediateField ℚ (AlgebraicClosure ℚ)) = 1 :=
      IntermediateField.finrank_bot
    rw [hbot] at hL_finrank
    omega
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
  -- Step 2: Continuous Krull component quotient `compQuot = restrictNormalHom L` of order 2.
  let _ : TopologicalSpace (L ≃ₐ[ℚ] L) := ⊥
  have : DiscreteTopology (L ≃ₐ[ℚ] L) := ⟨rfl⟩
  let compQuot : (AlgebraicClosure ℚ ≃ₐ[ℚ] AlgebraicClosure ℚ) →* (L ≃ₐ[ℚ] L) :=
    AlgEquiv.restrictNormalHom (K₁ := AlgebraicClosure ℚ) L
  have hcomp_cont : Continuous compQuot := by
    apply continuous_monoidHom_to_discrete_of_isOpen_ker
    have hker : compQuot.ker = L.fixingSubgroup := L.restrictNormalHom_ker
    rw [hker]
    exact IntermediateField.fixingSubgroup_isOpen L
  have hcard_L : Nat.card (L ≃ₐ[ℚ] L) = 2 := by
    rw [IsGalois.card_aut_eq_finrank, hL_finrank]
  have : Finite (L ≃ₐ[ℚ] L) := Nat.finite_of_card_ne_zero (by omega)
  -- Step 3: Augmented representation `ρ_aug ℓ : Gal(ℚ̄/ℚ) →* GL_2(ℤ_[ℓ]) × ℤ_[ℓ]ˣ` landing in the
  -- disconnected 2-component ambient group `M_aug_full ℓ := (ρ_aug ℓ).range` with commuting
  -- component homomorphism `compMap ℓ : M_aug_full ℓ →* (L ≃ₐ[ℚ] L)` BEFORE restricting!
  have hsgn_data : ∃ (τ₀ : L ≃ₐ[ℚ] L) (sgn : (L ≃ₐ[ℚ] L) →* ℤˣ),
      τ₀ ≠ 1 ∧ τ₀ * τ₀ = 1 ∧ (∀ τ : L ≃ₐ[ℚ] L, τ = 1 ∨ τ = τ₀) ∧
      (∀ τ : L ≃ₐ[ℚ] L, sgn τ = if τ = 1 then 1 else -1) := by
    have hcard_ne1 : ∃ τ₀ : L ≃ₐ[ℚ] L, τ₀ ≠ 1 := by
      by_contra hall
      push Not at hall
      have : Subsingleton (L ≃ₐ[ℚ] L) := ⟨fun a b => by rw [hall a, hall b]⟩
      have h1 : Nat.card (L ≃ₐ[ℚ] L) = 1 := Nat.card_unique
      omega
    rcases hcard_ne1 with ⟨τ₀, hτ₀⟩
    have hcases : ∀ τ : L ≃ₐ[ℚ] L, τ = 1 ∨ τ = τ₀ := by
      intro τ
      by_contra hneither
      push Not at hneither
      have hge3 : 3 ≤ Nat.card (L ≃ₐ[ℚ] L) := by
        let _ : Fintype (L ≃ₐ[ℚ] L) := Fintype.ofFinite _
        rw [Nat.card_eq_fintype_card]
        have hsub : ({1, τ₀, τ} : Finset (L ≃ₐ[ℚ] L)) ⊆ Finset.univ := Finset.subset_univ _
        have hc := Finset.card_le_card hsub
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
    exact ⟨τ₀, sgn, hτ₀, hτ₀_sq, hcases, fun _ => rfl⟩
  rcases hsgn_data with ⟨τ₀, sgn, hτ₀, hτ₀_sq, hcases, hsgn_def⟩
  have hsgn_iff : ∀ τ : L ≃ₐ[ℚ] L, sgn τ = 1 ↔ τ = 1 := fun τ => by
    rcases hcases τ with rfl | rfl <;> simp [hsgn_def, hτ₀]
  let ρ_aug : ∀ (ℓ : ℕ) [Fact ℓ.Prime],
      (AlgebraicClosure ℚ ≃ₐ[ℚ] AlgebraicClosure ℚ) →*
        (Matrix.GeneralLinearGroup (Fin 2) ℤ_[ℓ] × ℤ_[ℓ]ˣ) := fun ℓ _ =>
    MonoidHom.prod
      ((quadDiagTorusHom ℤ_[ℓ]).comp
        ((Units.map (Int.castRingHom ℤ_[ℓ]).toMonoidHom).comp (sgn.comp compQuot)))
      ((Units.map (Int.castRingHom ℤ_[ℓ]).toMonoidHom).comp (sgn.comp compQuot))
  -- Note `(-1 : ℤ_[ℓ]) ≠ 1` for every prime `ℓ` (even `ℓ = 2` since `ℤ_[2]` has characteristic `0`!).
  have hneg1_ne_one : ∀ (ℓ : ℕ) [Fact ℓ.Prime], (-1 : ℤ_[ℓ]) ≠ 1 := fun ℓ _ h => by
    have h2 : (2 : ℤ_[ℓ]) = 0 := by linear_combination h.symm
    exact (by norm_num : (2 : ℤ_[ℓ]) ≠ 0) h2
  let M_aug_full : ∀ (ℓ : ℕ) [Fact ℓ.Prime],
      Subgroup (Matrix.GeneralLinearGroup (Fin 2) ℤ_[ℓ] × ℤ_[ℓ]ˣ) := fun ℓ _ => (ρ_aug ℓ).range
  let compMap : ∀ (ℓ : ℕ) [Fact ℓ.Prime], M_aug_full ℓ →* (L ≃ₐ[ℚ] L) := fun ℓ _ =>
    { toFun := fun x => if x.1 = 1 then 1 else τ₀
      map_one' := by simp
      map_mul' := fun x y => by
        rcases x.2 with ⟨σ, hσ⟩
        rcases y.2 with ⟨ρ, hρ⟩
        have hxy : (x * y).1 = ρ_aug ℓ (σ * ρ) := by
          change x.1 * y.1 = ρ_aug ℓ (σ * ρ)
          rw [map_mul, hσ, hρ]
        have hiff : ∀ γ : AlgebraicClosure ℚ ≃ₐ[ℚ] AlgebraicClosure ℚ,
            ρ_aug ℓ γ = 1 ↔ compQuot γ = 1 := fun γ => by
          constructor
          · intro h1
            rcases hcases (compQuot γ) with hq | hq
            · exact hq
            · exfalso
              have h2 : (ρ_aug ℓ γ).2 = 1 := congrArg Prod.snd h1
              have hval : ((ρ_aug ℓ γ).2 : ℤ_[ℓ]) = 1 := congrArg Units.val h2
              have hneg : (-1 : ℤ_[ℓ]) = 1 := by
                simpa [ρ_aug, hsgn_def, hq, hτ₀] using hval
              exact hneg1_ne_one ℓ hneg
          · intro hq
            simp [ρ_aug, hq]
        have hx : (if x.1 = 1 then (1 : L ≃ₐ[ℚ] L) else τ₀) = compQuot σ := by
          rw [← hσ]
          rcases hcases (compQuot σ) with hq | hq
          · simp [hiff σ, hq]
          · have hne : ρ_aug ℓ σ ≠ 1 := fun h1 => hτ₀ (hq.symm.trans ((hiff σ).mp h1))
            simp [hne, hq]
        have hy : (if y.1 = 1 then (1 : L ≃ₐ[ℚ] L) else τ₀) = compQuot ρ := by
          rw [← hρ]
          rcases hcases (compQuot ρ) with hq | hq
          · simp [hiff ρ, hq]
          · have hne : ρ_aug ℓ ρ ≠ 1 := fun h1 => hτ₀ (hq.symm.trans ((hiff ρ).mp h1))
            simp [hne, hq]
        have hxy' : (if (x * y).1 = 1 then (1 : L ≃ₐ[ℚ] L) else τ₀) = compQuot (σ * ρ) := by
          rw [hxy]
          rcases hcases (compQuot (σ * ρ)) with hq | hq
          · have h1 : ρ_aug ℓ (σ * ρ) = 1 := (hiff (σ * ρ)).mpr hq
            simp only [h1, ↓reduceIte, hq]
          · have hne : ρ_aug ℓ (σ * ρ) ≠ 1 := fun h1 => hτ₀ (hq.symm.trans ((hiff (σ * ρ)).mp h1))
            simp only [hne, ↓reduceIte, hq]
        rw [hx, hy, hxy', map_mul] }
  have hcompMap_ker : ∀ (ℓ : ℕ) [Fact ℓ.Prime],
      (compMap ℓ).ker = (⊥ : Subgroup (Matrix.GeneralLinearGroup (Fin 2) ℤ_[ℓ] × ℤ_[ℓ]ˣ)).subgroupOf
        (M_aug_full ℓ) := by
    intro ℓ _
    ext x
    change (if x.1 = 1 then (1 : L ≃ₐ[ℚ] L) else τ₀) = 1 ↔ x.1 = 1
    by_cases hx1 : x.1 = 1
    · simp [hx1]
    · simp [hx1, hτ₀]
  have hcompMap_comm : ∀ (ℓ : ℕ) [Fact ℓ.Prime] (σ : AlgebraicClosure ℚ ≃ₐ[ℚ] AlgebraicClosure ℚ),
      compMap ℓ ⟨ρ_aug ℓ σ, ⟨σ, rfl⟩⟩ = compQuot σ := by
    intro ℓ _ σ
    change (if ρ_aug ℓ σ = 1 then (1 : L ≃ₐ[ℚ] L) else τ₀) = compQuot σ
    rcases hcases (compQuot σ) with hq | hq
    · have h1 : ρ_aug ℓ σ = 1 := by simp [ρ_aug, hq]
      simp [h1, hq]
    · have hne : ρ_aug ℓ σ ≠ 1 := by
        intro h1
        have hval : ((ρ_aug ℓ σ).2 : ℤ_[ℓ]) = 1 := congrArg (fun p => (p.2 : ℤ_[ℓ])) h1
        have hneg : (-1 : ℤ_[ℓ]) = 1 := by simpa [ρ_aug, hsgn_def, hq, hτ₀] using hval
        exact hneg1_ne_one ℓ hneg
      simp [hne, hq]
  let inp : Theorem11GaloisFieldExtensionInput 2 :=
    { K := ℚ
      instFieldK := inferInstance
      Kbar := AlgebraicClosure ℚ
      instFieldKbar := inferInstance
      instAlgebraKKbar := inferInstance
      instIsGaloisKKbar := inferInstance
      CompQ := L ≃ₐ[ℚ] L
      instGroupCompQ := inferInstance
      instFiniteCompQ := inferInstance
      instTopCompQ := ⊥
      instDiscreteCompQ := ⟨rfl⟩
      compQuot := compQuot
      hcompQuot_cont := hcomp_cont
      ρ_aug := ρ_aug
      M_aug_full := M_aug_full
      M_aug_id := fun _ _ => ⊥
      hρ_aug_in_full := fun ℓ _ σ => ⟨σ, rfl⟩
      compMap := compMap
      hcompMap_ker := hcompMap_ker
      hcompMap_comm := hcompMap_comm
      specialRes := trivGL2ResShared
      hM_aug_proj_le := fun _ _ => by simp [trivGL2ResShared, trivialGL2SharedModel]
      k := ℚ
      instFieldk := inferInstance
      kbar := AlgebraicClosure ℚ
      instFieldkbar := inferInstance
      instAlgebrakkbar := inferInstance
      k' := ⊥
      Pi1 := PUnit
      instGroupPi1 := inferInstance
      η_gen := 1
      hη_gen_surj := fun _ => ⟨1, rfl⟩
      ι_s := 1
      ρ_pi1 := fun _ _ => 1
      hρ_aug_factor := fun ℓ _ σ => by
        have hker : σ.1 ∈ compQuot.ker := by
          have hfix := commonExtField_fixingSubgroup compQuot hcomp_cont
          rw [← hfix]
          exact σ.2
        have hq1 : compQuot σ.1 = 1 := hker
        simp [projOffTate, ρ_aug, hq1]
      ρ_special_raw := fun _ _ => 1
      pathMat := fun _ _ => 1
      hpath_transport := fun _ _ _ => by simp
      hspecialRes_eq := fun ℓ _ => by
        change (⊥ : Subgroup (Matrix.GeneralLinearGroup (Fin 2) ℤ_[ℓ])) = _
        symm
        rw [Subgroup.eq_bot_iff_forall]
        rintro g ⟨_, ⟨τ, _, rfl⟩, rfl⟩
        simp
      tor := trivGL2Tor
      ss := trivGL2SS
      alg := trivGL2Alg (restrictedProjImage ρ_aug (commonExtField compQuot hcomp_cont)) }
  have hpre_fails : ∀ (ℓ : ℕ) [Fact ℓ.Prime], ℓ ≠ 2 →
      ¬ (restrictedProjImage ρ_aug ⊥ ℓ ≤ trivialGL2SharedModel.M_padic ℓ) := by
    intro ℓ hℓ hℓ2 hle
    have hcard_ne1 : ∃ τ₀ : L ≃ₐ[ℚ] L, τ₀ ≠ 1 := by
      by_contra hall
      push Not at hall
      have : Subsingleton (L ≃ₐ[ℚ] L) := ⟨fun a b => by rw [hall a, hall b]⟩
      have h1 : Nat.card (L ≃ₐ[ℚ] L) = 1 := Nat.card_unique
      omega
    rcases hcard_ne1 with ⟨τ₀, hτ₀⟩
    have hsurj : Function.Surjective compQuot :=
      AlgEquiv.restrictNormalHom_surjective (AlgebraicClosure ℚ)
    rcases hsurj τ₀ with ⟨σ, hσ⟩
    have hmem_bot : σ ∈ (⊥ : IntermediateField ℚ (AlgebraicClosure ℚ)).fixingSubgroup := by
      intro x
      rcases IntermediateField.mem_bot.mp x.2 with ⟨q, hq⟩
      change σ x.1 = x.1
      rw [← hq, AlgEquiv.commutes]
    have hmem_img : ((projOffTate ℤ_[ℓ]).comp (ρ_aug ℓ)) σ ∈ restrictedProjImage ρ_aug ⊥ ℓ := by
      rw [restrictedProjImage_eq_map_comp]
      exact ⟨σ, hmem_bot, rfl⟩
    have h1 : ((projOffTate ℤ_[ℓ]).comp (ρ_aug ℓ)) σ = 1 := hle hmem_img
    have hsgn_ne1 : sgn (compQuot σ) ≠ 1 := by
      rw [hσ]
      intro h1s
      exact hτ₀ ((hsgn_iff τ₀).mp h1s)
    have hsgn_neg1 : sgn (compQuot σ) = -1 := by
      rcases Int.units_eq_one_or (sgn (compQuot σ)) with h | h
      · exact absurd h hsgn_ne1
      · exact h
    have h00 : (((projOffTate ℤ_[ℓ]).comp (ρ_aug ℓ)) σ).val 0 0 = (1 : ℤ_[ℓ]) := by
      have hm := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℤ_[ℓ] => M 0 0) (congrArg Units.val h1)
      simpa using hm
    have hneg_eq1 : (-1 : ℤ_[ℓ]) = 1 := by
      simpa [projOffTate, ρ_aug, quadDiagTorusHom, quadDiagTorusGL, hsgn_neg1] using h00
    have h2zero : (2 : ℤ_[ℓ]) = 0 := by
      linear_combination hneg_eq1.symm
    have h2mod : (2 : ZMod ℓ) = 0 := by
      have h := congrArg (PadicInt.toZMod (p := ℓ)) h2zero
      rw [map_ofNat, map_zero] at h
      exact h
    have hdvd : ℓ ∣ 2 := (ZMod.natCast_eq_zero_iff 2 ℓ).mp (by simpa using h2mod)
    have hℓ_le : ℓ ≤ 2 := Nat.le_of_dvd (by decide) hdvd
    have hℓ_ge : 2 ≤ ℓ := hℓ.out.two_le
    omega
  have hcommon_eq_L : commonExtField compQuot hcomp_cont = L := by
    unfold commonExtField
    have hker : compQuot.ker = L.fixingSubgroup := L.restrictNormalHom_ker
    rw [hker]
    exact InfiniteGalois.fixedField_fixingSubgroup L
  have hmain := thm_1_1_at_commonExtField inp
  refine ⟨inp, rfl, rfl, hpre_fails,
    commonExtField compQuot hcomp_cont, rfl, hmain.1, hmain.2.1,
    by change Module.finrank ℚ (commonExtField compQuot hcomp_cont) = 2
       rw [hcommon_eq_L]; exact hL_finrank,
    by change commonExtField compQuot hcomp_cont ≠ ⊥
       rw [hcommon_eq_L]; exact hL_ne_bot,
    hmain.2.2⟩

end ConcreteWitnessesPart5

end

end IntegralMTBrauer
