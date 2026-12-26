-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import IntegralMTBrauer.Defs.ArithmeticSteinBase
public import IntegralMTBrauer.Defs.C97Interfaces
public import IntegralMTBrauer.C97.C97_ApplicationWiring
public import Mathlib.AlgebraicGeometry.Limits
public import Mathlib.AlgebraicGeometry.Morphisms.ClosedImmersion
public import Mathlib.AlgebraicGeometry.Morphisms.Finite
public import Mathlib.AlgebraicGeometry.Morphisms.Flat
public import Mathlib.AlgebraicGeometry.Morphisms.IsIso
public import Mathlib.AlgebraicGeometry.Morphisms.Preimmersion
public import Mathlib.AlgebraicGeometry.Morphisms.Proper
public import Mathlib.AlgebraicGeometry.Morphisms.Separated
public import Mathlib.AlgebraicGeometry.Morphisms.UniversallyClosed
public import Mathlib.Data.ZMod.Basic
public import Mathlib.NumberTheory.NumberField.Basic
public import Mathlib.NumberTheory.Zsqrtd.GaussianInt
public import Mathlib.RingTheory.DedekindDomain.Dvr
public import Mathlib.RingTheory.Flat.TorsionFree

import Mathlib.Topology.Sheaves.SheafCondition.UniqueGluing
import Mathlib.Tactic

namespace IntegralMTBrauer

@[expose] public section

open CategoryTheory AlgebraicGeometry Opposite

/-! ### Section 7.2 Arithmetic Brauer Stein Base Proofs & Witnesses (`v1` lines 2637--2668)

Proves the scheme-theoretic arithmetic Stein-base deductions of `v1` Section 7.2 directly on
`AlgebraicGeometry.Scheme` over `Spec (CommRingCat.of ℤ)` (pure definitions split into
`IntegralMTBrauer.Defs.ArithmeticSteinBase`; cycle-free, importing `C97_ApplicationWiring`
rather than `Paper.Statements`):

1. **Part 1 — Clopen Open Immersion, Closed Immersion & Connected Isomorphism (`v1` lines 2644--2647):**
   - `proper_openImmersion_isClosedMap_and_clopen`: an open immersion `ι : Y ⟶ P` from a proper
     `S`-scheme `Y` into a separated `S`-scheme `P` is proper (`IsProper.of_comp`), open, closed,
     and has clopen range (`IsClopen (Set.range ι)`).
   - `proper_openImmersion_isClosedImmersion`: WITHOUT assuming connectedness of `P`, an open
     immersion with closed range is `IsClosedImmersion ι` (`Preimmersion.lean:50` +
     `ClosedImmersion.lean:61`).
   - `proper_openImmersion_isIso_of_connected`: when `P` is connected and `Y` is nonempty, `ι` is
     surjective and hence `IsIso ι` (`IsIso ι` alone does not establish projectivity of `P` or of
     the generic fiber).
2. **Part 2 — Global Sections `Γ(Y, ⊤) ≃+* 𝒪_F`, `steinMap`, Properness, Fiber-Product Closed
   Immersion, Stalk Injectivity & Flatness (`v1` lines 2648--2659):**
   - `globalSections_mem_integralClosure_Z` (`Proper.lean:137`),
     `exists_globalSection_of_mem_integralClosure_Z` (affine-open normality + sheaf gluing),
     `globalSectionsEquivIntegralClosure`, and `globalSectionsEquivRingOfIntegers : Γ(Y, ⊤) ≃+* 𝒪_F`.
   - `steinMap Y π_Y hNorm := steinMapOfEquiv Y (globalSectionsEquivRingOfIntegers Y π_Y hNorm)`.
   - `steinMap_comp_baseMap_eq`: `steinMap ≫ Spec.map (ℤ → 𝒪_F) = π_Y` via `specZIsTerminal`
     (`AlgebraicGeometry/Limits.lean:45`).
   - `steinMap_isProper`: `IsProper (steinMap Y π_Y hNorm)` via `IsProper.of_comp`
     (`Proper.lean:123`) and separatedness of `Spec 𝒪_F ⟶ Spec ℤ`.
   - `proper_openImmersion_fiberProduct_isClosedImmersion`: the lifted map
     `Y ⟶ P ×_{Spec ℤ} Spec 𝒪_F` is `IsClosedImmersion` via `IsClosedImmersion.of_comp`
     (`Separated.lean:238`), without assuming connectedness of `P`.
   - `steinMap_ΓSpecIso_inv_appTop`, `steinMap_stalkMap_injective`, `steinMap_flat`, and
     `steinMap_flat_of_numberField`.
3. **Part 3 — Bridge into `ArithmeticBrauerFromAlterationInput` & Theorem 1.2(2):**
   - `ArithmeticBrauerSchemeInput.toArithmeticBrauerFromAlterationInput`: specializes
     `hQin_exact_subquotient` to `eΓ := globalSectionsEquivRingOfIntegers Y π_Y hNorm`, passes the
     directly proved `IsProper steinMap`, `Flat steinMap`, and `IsClopen (Set.range ι)`,
     instantiates the target `Sha` field by the supplied subgroup `S_sub ≤ inp.Sha`
     (`Subtype.finite`), and constructs `ArithmeticBrauerFromAlterationInput`.
   - `thm_1_2_2_of_scheme_stein_base`: chains directly into `thm_1_2_2_c97`.
4. **Part 4 — Concrete `Spec ℤ[i]` (`GaussianInt`) Witnesses (Geometry + Full Arithmetic Record):**
   - `gaussianInt_stein_base_witness`: nontrivial degree-2 arithmetic scheme `Y = Spec ℤ[i]`
     proving `IsClopen`, `IsClosedImmersion`, `Module.finrank ℚ F = 2`, `Γ(Y, ⊤) ≃+* 𝒪_F`,
     `IsProper steinMap`, and `Flat steinMap`.
   - `gaussianInt_full_arithmetic_scheme_input_witness`: concretely instantiates the FULL
     `ArithmeticBrauerSchemeInput` record on `Y = P = Spec ℤ[i]` with `BrX = ZMod 2`,
     `BrY = Sha = ZMod 4`, proper subgroup `S_sub = {0, 2} < Sha`, `Q = ZMod 2`,
     `BrGeomInvY = PUnit`, and `alterationDeg = 2` (clearly labeled as testing consistency of the
     abstract group fields on the `Spec ℤ[i]` scheme, NOT the actual Brauer group of `Spec ℤ[i]`). -/

/-! #### Part 1: Clopen Open Immersion, Closed Immersion & Connected Isomorphism on `Scheme` -/

section ClopenAndClosedImmersionPart1

/-- **Proper Open Immersion into a Separated Scheme is Closed & Clopen (`v1` lines 2644--2647):**
If `Y` is proper over `S`, `P` is separated over `S`, and `ι : Y ⟶ P` is an open immersion
commuting with the structure morphisms (`ι ≫ π_P = π_Y`), then `ι` is proper, universally closed,
both open and closed as a continuous map, and `Set.range ι` is clopen in `P`. -/
theorem proper_openImmersion_isClosedMap_and_clopen
    {Y P S : Scheme.{0}}
    (π_Y : Y ⟶ S) (π_P : P ⟶ S) (ι : Y ⟶ P)
    [IsProper π_Y] [IsSeparated π_P] [IsOpenImmersion ι]
    (hcomm : ι ≫ π_P = π_Y) :
    IsProper ι ∧
    IsOpenMap ι ∧
    IsClosedMap ι ∧
    IsClopen (Set.range ι) := by
  have hproper_comp : IsProper (ι ≫ π_P) := hcomm ▸ ‹IsProper π_Y›
  have hproper_ι : IsProper ι := @IsProper.of_comp _ _ _ ι π_P hproper_comp ‹IsSeparated π_P›
  have hclosed_ι : IsClosedMap ι := ι.isClosedMap
  have hopen_ι : IsOpenMap ι := ι.isOpenEmbedding.isOpenMap
  refine ⟨hproper_ι, hopen_ι, hclosed_ι, ?_, ?_⟩
  · exact hclosed_ι.isClosed_range
  · exact hopen_ι.isOpen_range

/-- **Closed Immersion Without Connectedness (`Preimmersion.lean:50`, `ClosedImmersion.lean:61`):**
An open immersion `ι : Y ⟶ P` from a proper `S`-scheme `Y` into a separated `S`-scheme `P` is
automatically `IsClosedImmersion ι`, without requiring `ConnectedSpace P`. -/
theorem proper_openImmersion_isClosedImmersion
    {Y P S : Scheme.{0}}
    (π_Y : Y ⟶ S) (π_P : P ⟶ S) (ι : Y ⟶ P)
    [IsProper π_Y] [IsSeparated π_P] [IsOpenImmersion ι]
    (hcomm : ι ≫ π_P = π_Y) :
    IsClosedImmersion ι :=
  IsClosedImmersion.of_isPreimmersion ι
    (proper_openImmersion_isClosedMap_and_clopen π_Y π_P ι hcomm).2.2.2.1

/-- If additionally `P` is connected and `Y` is nonempty, a proper open immersion `ι : Y ⟶ P`
into a separated `S`-scheme is surjective and hence an isomorphism of schemes (`IsIso ι`).
*(This establishes `Y ≅ P` from clopenness + connectedness; projectivity of `P` itself is an
external hypothesis.)* -/
theorem proper_openImmersion_isIso_of_connected
    {Y P S : Scheme.{0}}
    (π_Y : Y ⟶ S) (π_P : P ⟶ S) (ι : Y ⟶ P)
    [IsProper π_Y] [IsSeparated π_P] [IsOpenImmersion ι]
    [ConnectedSpace P] [Nonempty Y]
    (hcomm : ι ≫ π_P = π_Y) :
    Function.Surjective ι ∧ IsIso ι := by
  have hclopen := (proper_openImmersion_isClosedMap_and_clopen π_Y π_P ι hcomm).2.2.2
  have hne : (Set.range ι).Nonempty := Set.range_nonempty ι
  have huniv : Set.range ι = Set.univ := isClopen_iff.mp hclopen |>.resolve_left hne.ne_empty
  have hsurj : Function.Surjective ι := Set.range_eq_univ.mp huniv
  have : Surjective ι := ⟨hsurj⟩
  exact ⟨hsurj, (isIso_iff_isOpenImmersion_and_surjective ι).mpr ⟨‹IsOpenImmersion ι›, this⟩⟩

end ClopenAndClosedImmersionPart1

/-! #### Part 2: Global Sections `Γ(Y, ⊤) ≃+* 𝒪_F`, `steinMap`, Properness, Closed Immersion & Flatness -/

section GlobalSectionsAndSteinMapPart2

/-- Canonical ring isomorphism identifying `integralClosure ℤ Y.functionField` with
`𝒪_F = integralClosure ℤ (algebraicConstantsField Y)`. -/
noncomputable def integralClosureZEquivRingOfIntegers (Y : Scheme.{0}) [IsIntegral Y]
    [CharZero Y.functionField] :
    integralClosure ℤ Y.functionField ≃+* algebraicConstantsRingOfIntegers Y where
  toFun x :=
    let xF : algebraicConstantsField Y := ⟨x.1, x.2.tower_top⟩
    ⟨xF, by
      obtain ⟨P, hPm, hP⟩ := x.2
      refine ⟨P, hPm, ?_⟩
      apply Subtype.ext
      let subHom : algebraicConstantsField Y →+* Y.functionField :=
        (algebraicConstantsField Y).toSubring.subtype
      have hcomm : subHom.comp (Int.castRingHom (algebraicConstantsField Y)) =
          Int.castRingHom Y.functionField := by ext k; simp [subHom]
      have hev := Polynomial.hom_eval₂ P (Int.castRingHom (algebraicConstantsField Y)) subHom xF
      change subHom (Polynomial.eval₂ (Int.castRingHom (algebraicConstantsField Y)) xF P) = 0
      rw [hev, hcomm]
      exact hP⟩
  invFun y :=
    ⟨y.1.1, by
      obtain ⟨P, hPm, hP⟩ := y.2
      refine ⟨P, hPm, ?_⟩
      let subHom : algebraicConstantsField Y →+* Y.functionField :=
        (algebraicConstantsField Y).toSubring.subtype
      have hcomm : subHom.comp (Int.castRingHom (algebraicConstantsField Y)) =
          Int.castRingHom Y.functionField := by ext k; simp [subHom]
      have h0 := congrArg subHom hP
      change subHom (Polynomial.eval₂ (Int.castRingHom (algebraicConstantsField Y)) y.1 P) = subHom 0 at h0
      rw [Polynomial.hom_eval₂, hcomm, map_zero] at h0
      exact h0⟩
  left_inv _ := Subtype.ext rfl
  right_inv _ := Subtype.ext (Subtype.ext rfl)
  map_mul' _ _ := Subtype.ext (Subtype.ext rfl)
  map_add' _ _ := Subtype.ext (Subtype.ext rfl)

/-- **Properness Inclusion `Γ(Y, ⊤) ⊆ 𝒪_F` (`v1` lines 2649--2650, `Proper.lean:137`):**
For an integral scheme `Y` that is universally closed (in particular proper) over `Spec ℤ`,
every global section `s : Γ(Y, ⊤)` maps under `Y.germToFunctionField ⊤` into
`integralClosure ℤ Y.functionField`. -/
theorem globalSections_mem_integralClosure_Z
    (Y : Scheme.{0}) [IsIntegral Y]
    (π_Y : Y ⟶ Spec (CommRingCat.of ℤ)) [UniversallyClosed π_Y]
    (s : Γ(Y, ⊤)) :
    Y.germToFunctionField ⊤ s ∈ integralClosure ℤ Y.functionField := by
  have hint_top : π_Y.appTop.hom.IsIntegral :=
    isIntegral_appTop_of_universallyClosed π_Y
  have hint_comp : ((Scheme.ΓSpecIso (CommRingCat.of ℤ)).inv ≫ π_Y.appTop).hom.IsIntegral := by
    apply RingHom.isIntegral_respectsIso.2
      (e := (Scheme.ΓSpecIso (CommRingCat.of ℤ)).symm.commRingCatIsoToRingEquiv)
    exact hint_top
  have huniq : ((Scheme.ΓSpecIso (CommRingCat.of ℤ)).inv ≫ π_Y.appTop).hom =
      Int.castRingHom Γ(Y, ⊤) := by
    ext k; simp
  rw [huniq] at hint_comp
  obtain ⟨P, hPm, hP⟩ := hint_comp s
  refine ⟨P, hPm, ?_⟩
  have hmap := congrArg (Y.germToFunctionField ⊤).hom hP
  have hcomm : (Y.germToFunctionField ⊤).hom.comp (Int.castRingHom Γ(Y, ⊤)) =
      Int.castRingHom Y.functionField := by
    ext k; simp
  rw [Polynomial.hom_eval₂, hcomm, map_zero] at hmap
  exact hmap

/-- Helper: on an integral scheme, `germToFunctionField` commutes with presheaf restriction. -/
private theorem germToFunctionField_res
    (Y : Scheme.{0}) [IsIntegral Y]
    {U V : Y.Opens} [Nonempty U] [Nonempty V] (hUV : U ≤ V) (s : Γ(Y, V)) :
    Y.germToFunctionField U (Y.presheaf.map (homOfLE hUV).op s) =
      Y.germToFunctionField V s := by
  change (Y.presheaf.map (homOfLE hUV).op ≫ Y.germToFunctionField U) s =
    Y.germToFunctionField V s
  unfold Scheme.germToFunctionField
  rw [TopCat.Presheaf.germ_res]

/-- **Normality + Sheaf-Gluing Inclusion `𝒪_F ⊆ Γ(Y, ⊤)` (`v1` lines 2650--2651):**
For an integral scheme `Y` whose affine opens are normal, every element
`α ∈ integralClosure ℤ Y.functionField` is the image of a (unique) global section `s : Γ(Y, ⊤)`. -/
theorem exists_globalSection_of_mem_integralClosure_Z
    (Y : Scheme.{0}) [IsIntegral Y]
    (hNorm : ∀ U : Y.Opens, IsAffineOpen U → IsIntegrallyClosed Γ(Y, U))
    {α : Y.functionField} (hα : α ∈ integralClosure ℤ Y.functionField) :
    ∃ s : Γ(Y, ⊤), Y.germToFunctionField ⊤ s = α := by
  have hex_aff : ∀ x : Y, ∃ U : Y.Opens, IsAffineOpen U ∧ x ∈ U := fun x => by
    obtain ⟨_, ⟨U, hU, rfl⟩, hxU, -⟩ :=
      Y.isBasis_affineOpens.exists_subset_of_mem_open (Set.mem_univ x) isOpen_univ
    exact ⟨U, hU, hxU⟩
  choose U hU_aff hxU using hex_aff
  have hU_ne : ∀ x : Y, Nonempty (U x) := fun x => ⟨⟨x, hxU x⟩⟩
  have hex_sec : ∀ x : Y, ∃ s : Γ(Y, U x), Y.germToFunctionField (U x) s = α := fun x => by
    have : Nonempty (U x) := hU_ne x
    have : IsFractionRing Γ(Y, U x) Y.functionField :=
      functionField_isFractionRing_of_isAffineOpen (X := Y) (U x) (hU_aff x)
    have : IsIntegrallyClosed Γ(Y, U x) := hNorm (U x) (hU_aff x)
    have hint_U : IsIntegral Γ(Y, U x) α := by
      obtain ⟨P, hPm, hP⟩ := hα
      refine ⟨P.map (Int.castRingHom Γ(Y, U x)), hPm.map _, ?_⟩
      have hcomm : (algebraMap Γ(Y, U x) Y.functionField).comp (Int.castRingHom Γ(Y, U x)) =
          Int.castRingHom Y.functionField := by
        ext k; simp
      rw [Polynomial.eval₂_map, hcomm]
      exact hP
    obtain ⟨s, hs⟩ := IsIntegrallyClosed.algebraMap_eq_of_integral (K := Y.functionField) hint_U
    exact ⟨s, hs⟩
  choose sf hsf using hex_sec
  have hcompat : TopCat.Presheaf.IsCompatible Y.sheaf.1 U sf := by
    intro x y
    have hgen_mem : genericPoint Y ∈ U x ⊓ U y := by
      have hx_gen : genericPoint Y ∈ U x :=
        ((genericPoint_spec Y).mem_open_set_iff (U x).isOpen).mpr ⟨x, trivial, hxU x⟩
      have hy_gen : genericPoint Y ∈ U y :=
        ((genericPoint_spec Y).mem_open_set_iff (U y).isOpen).mpr ⟨y, trivial, hxU y⟩
      exact ⟨hx_gen, hy_gen⟩
    have : Nonempty (U x ⊓ U y : Y.Opens) := ⟨⟨genericPoint Y, hgen_mem⟩⟩
    have : Nonempty (U x) := hU_ne x
    have : Nonempty (U y) := hU_ne y
    apply Y.germToFunctionField_injective (U x ⊓ U y)
    have h1 := germToFunctionField_res Y (U := U x ⊓ U y) (V := U x) inf_le_left (sf x)
    have h2 := germToFunctionField_res Y (U := U x ⊓ U y) (V := U y) inf_le_right (sf y)
    exact h1.trans ((hsf x).trans ((hsf y).symm.trans h2.symm))
  have hcover : (⊤ : TopologicalSpace.Opens Y) ≤ iSup U := by
    intro x _
    rw [TopologicalSpace.Opens.mem_iSup]
    exact ⟨x, hxU x⟩
  obtain ⟨s, hs_glue, _⟩ :=
    TopCat.Sheaf.existsUnique_gluing' Y.sheaf U (⊤ : TopologicalSpace.Opens Y)
      (fun x => homOfLE le_top) hcover sf hcompat
  have x₀ : Y := Nonempty.some inferInstance
  have : Nonempty (U x₀) := hU_ne x₀
  refine ⟨s, ?_⟩
  have hres : Y.presheaf.map (homOfLE le_top).op s = sf x₀ := hs_glue x₀
  have h1 := germToFunctionField_res Y (U := U x₀) (V := ⊤) le_top s
  rw [hres, hsf x₀] at h1
  exact h1.symm

/-- **Ring Isomorphism `Γ(Y, ⊤) ≃+* integralClosure ℤ Y.functionField` (`v1` lines 2648--2652).** -/
noncomputable def globalSectionsEquivIntegralClosure
    (Y : Scheme.{0}) [IsIntegral Y]
    (π_Y : Y ⟶ Spec (CommRingCat.of ℤ)) [UniversallyClosed π_Y]
    (hNorm : ∀ U : Y.Opens, IsAffineOpen U → IsIntegrallyClosed Γ(Y, U)) :
    Γ(Y, ⊤) ≃+* integralClosure ℤ Y.functionField :=
  RingEquiv.ofBijective
    ({ toFun := fun s =>
        ⟨Y.germToFunctionField ⊤ s, globalSections_mem_integralClosure_Z Y π_Y s⟩
       map_one' := Subtype.ext (map_one (Y.germToFunctionField ⊤).hom)
       map_mul' := fun a b => Subtype.ext (map_mul (Y.germToFunctionField ⊤).hom a b)
       map_zero' := Subtype.ext (map_zero (Y.germToFunctionField ⊤).hom)
       map_add' := fun a b => Subtype.ext (map_add (Y.germToFunctionField ⊤).hom a b) } :
      Γ(Y, ⊤) →+* integralClosure ℤ Y.functionField)
    ⟨fun a b h => Y.germToFunctionField_injective ⊤ (congrArg Subtype.val h),
     fun ⟨α, hα⟩ => by
       obtain ⟨s, hs⟩ := exists_globalSection_of_mem_integralClosure_Z Y hNorm hα
       exact ⟨s, Subtype.ext hs⟩⟩

/-- **Ring Isomorphism `Γ(Y, ⊤) ≃+* 𝒪_F` (`v1` lines 2648--2652).** -/
noncomputable def globalSectionsEquivRingOfIntegers
    (Y : Scheme.{0}) [IsIntegral Y] [CharZero Y.functionField]
    (π_Y : Y ⟶ Spec (CommRingCat.of ℤ)) [UniversallyClosed π_Y]
    (hNorm : ∀ U : Y.Opens, IsAffineOpen U → IsIntegrallyClosed Γ(Y, U)) :
    Γ(Y, ⊤) ≃+* algebraicConstantsRingOfIntegers Y :=
  (globalSectionsEquivIntegralClosure Y π_Y hNorm).trans
    (integralClosureZEquivRingOfIntegers Y)

/-- The canonical Stein morphism `steinMap : Y ⟶ Spec (CommRingCat.of 𝒪_F)` obtained by
specializing `steinMapOfEquiv` to `globalSectionsEquivRingOfIntegers` (`v1` lines 2649--2655). -/
noncomputable def steinMap
    (Y : Scheme.{0}) [IsIntegral Y] [CharZero Y.functionField]
    (π_Y : Y ⟶ Spec (CommRingCat.of ℤ)) [UniversallyClosed π_Y]
    (hNorm : ∀ U : Y.Opens, IsAffineOpen U → IsIntegrallyClosed Γ(Y, U)) :
    Y ⟶ steinBaseScheme Y :=
  steinMapOfEquiv Y (globalSectionsEquivRingOfIntegers Y π_Y hNorm)

/-- **Factorization of `π_Y` Through `steinMap` (`AlgebraicGeometry/Limits.lean:45`):**
Because `Spec (CommRingCat.of ℤ)` is terminal in `Scheme` (`AlgebraicGeometry.specZIsTerminal`),
`steinMap ≫ Spec.map (ℤ → 𝒪_F) = π_Y`. -/
theorem steinMap_comp_baseMap_eq
    (Y : Scheme.{0}) [IsIntegral Y] [CharZero Y.functionField]
    (π_Y : Y ⟶ Spec (CommRingCat.of ℤ)) [UniversallyClosed π_Y]
    (hNorm : ∀ U : Y.Opens, IsAffineOpen U → IsIntegrallyClosed Γ(Y, U)) :
    steinMap Y π_Y hNorm ≫
      Spec.map (CommRingCat.ofHom (Int.castRingHom (algebraicConstantsRingOfIntegers Y))) =
      π_Y :=
  AlgebraicGeometry.specZIsTerminal.hom_ext _ _

/-- **Direct Scheme-Theoretic Properness of `steinMap : Y ⟶ Spec 𝒪_F` (`Proper.lean:123`):**
Since `steinMap ≫ (Spec 𝒪_F ⟶ Spec ℤ) = π_Y` is proper and the affine base morphism
`Spec 𝒪_F ⟶ Spec ℤ` is separated, `IsProper.of_comp` yields `IsProper (steinMap Y π_Y hNorm)`. -/
theorem steinMap_isProper
    (Y : Scheme.{0}) [IsIntegral Y] [CharZero Y.functionField]
    (π_Y : Y ⟶ Spec (CommRingCat.of ℤ)) [IsProper π_Y]
    (hNorm : ∀ U : Y.Opens, IsAffineOpen U → IsIntegrallyClosed Γ(Y, U)) :
    IsProper (steinMap Y π_Y hNorm) := by
  let baseMap : Spec (CommRingCat.of (algebraicConstantsRingOfIntegers Y)) ⟶
      Spec (CommRingCat.of ℤ) :=
    Spec.map (CommRingCat.ofHom (Int.castRingHom (algebraicConstantsRingOfIntegers Y)))
  have hsep : IsSeparated baseMap := inferInstance
  have hcomp : IsProper (steinMap Y π_Y hNorm ≫ baseMap) := by
    rw [steinMap_comp_baseMap_eq]
    exact ‹IsProper π_Y›
  exact @IsProper.of_comp _ _ _ (steinMap Y π_Y hNorm) baseMap hcomp hsep

/-- **Closed Immersion into the Fiber Product `P ×_{Spec ℤ} Spec 𝒪_F` (`v1` lines 2649--2658,
`Separated.lean:238`):**
Without assuming connectedness of `P`, the lifted morphism
`(ι, steinMap) : Y ⟶ P ×_{Spec ℤ} Spec 𝒪_F` satisfies `IsClosedImmersion`: its composite with the
first projection is `ι` (already `IsClosedImmersion`), and the first projection is separated by
base change from the affine morphism `Spec 𝒪_F ⟶ Spec ℤ`. -/
theorem proper_openImmersion_fiberProduct_isClosedImmersion
    {Y P : Scheme.{0}} [IsIntegral Y] [CharZero Y.functionField]
    (π_Y : Y ⟶ Spec (CommRingCat.of ℤ)) [IsProper π_Y]
    (π_P : P ⟶ Spec (CommRingCat.of ℤ)) [IsSeparated π_P]
    (ι : Y ⟶ P) [IsOpenImmersion ι]
    (hcomm : ι ≫ π_P = π_Y)
    (hNorm : ∀ U : Y.Opens, IsAffineOpen U → IsIntegrallyClosed Γ(Y, U)) :
    let baseMap : Spec (CommRingCat.of (algebraicConstantsRingOfIntegers Y)) ⟶
        Spec (CommRingCat.of ℤ) :=
      Spec.map (CommRingCat.ofHom (Int.castRingHom (algebraicConstantsRingOfIntegers Y)))
    let f : Y ⟶ Spec (CommRingCat.of (algebraicConstantsRingOfIntegers Y)) :=
      steinMap Y π_Y hNorm
    IsClosedImmersion
      (Limits.pullback.lift ι f
        (hcomm.trans (steinMap_comp_baseMap_eq Y π_Y hNorm).symm) :
        Y ⟶ Limits.pullback π_P baseMap) := by
  let baseMap : Spec (CommRingCat.of (algebraicConstantsRingOfIntegers Y)) ⟶
      Spec (CommRingCat.of ℤ) :=
    Spec.map (CommRingCat.ofHom (Int.castRingHom (algebraicConstantsRingOfIntegers Y)))
  let f : Y ⟶ Spec (CommRingCat.of (algebraicConstantsRingOfIntegers Y)) :=
    steinMap Y π_Y hNorm
  let φ : Y ⟶ Limits.pullback π_P baseMap :=
    Limits.pullback.lift ι f (hcomm.trans (steinMap_comp_baseMap_eq Y π_Y hNorm).symm)
  have hsep_base : IsSeparated baseMap := inferInstance
  have hsep_fst : IsSeparated (Limits.pullback.fst π_P baseMap) := inferInstance
  have hcl_ι : IsClosedImmersion ι := proper_openImmersion_isClosedImmersion π_Y π_P ι hcomm
  have hlift : φ ≫ Limits.pullback.fst π_P baseMap = ι :=
    Limits.pullback.lift_fst ι f (hcomm.trans (steinMap_comp_baseMap_eq Y π_Y hNorm).symm)
  have hcomp_cl : IsClosedImmersion (φ ≫ Limits.pullback.fst π_P baseMap) := by
    rw [hlift]
    exact hcl_ι
  exact @IsClosedImmersion.of_comp _ _ _ φ (Limits.pullback.fst π_P baseMap) hcomp_cl hsep_fst

/-- Computing `steinMap.appTop` composed with `(Scheme.ΓSpecIso _).inv` recovers
`globalSectionsEquivRingOfIntegers.symm`. -/
theorem steinMap_ΓSpecIso_inv_appTop
    (Y : Scheme.{0}) [IsIntegral Y] [CharZero Y.functionField]
    (π_Y : Y ⟶ Spec (CommRingCat.of ℤ)) [UniversallyClosed π_Y]
    (hNorm : ∀ U : Y.Opens, IsAffineOpen U → IsIntegrallyClosed Γ(Y, U))
    (a : algebraicConstantsRingOfIntegers Y) :
    ((Scheme.ΓSpecIso (CommRingCat.of (algebraicConstantsRingOfIntegers Y))).inv ≫
      (steinMap Y π_Y hNorm).appTop) a =
      (globalSectionsEquivRingOfIntegers Y π_Y hNorm).symm a := by
  have hcomp : (Scheme.ΓSpecIso (CommRingCat.of (algebraicConstantsRingOfIntegers Y))).inv ≫
      (steinMap Y π_Y hNorm).appTop =
      CommRingCat.ofHom (globalSectionsEquivRingOfIntegers Y π_Y hNorm).symm.toRingHom := by
    change (Scheme.ΓSpecIso (CommRingCat.of (algebraicConstantsRingOfIntegers Y))).inv ≫
      (Y.toSpecΓ ≫
        Spec.map (CommRingCat.ofHom (globalSectionsEquivRingOfIntegers Y π_Y hNorm).symm.toRingHom)).appTop = _
    rw [Scheme.Hom.comp_appTop]
    have hnat := Scheme.ΓSpecIso_inv_naturality
      (CommRingCat.ofHom (globalSectionsEquivRingOfIntegers Y π_Y hNorm).symm.toRingHom)
    rw [← Category.assoc, ← hnat, Category.assoc]
    have htop : (Scheme.ΓSpecIso Γ(Y, ⊤)).inv ≫ Y.toSpecΓ.appTop = 𝟙 Γ(Y, ⊤) := by
      rw [Scheme.toSpecΓ_appTop, Iso.inv_hom_id]
    change _ ≫ (Scheme.ΓSpecIso Γ(Y, ⊤)).inv ≫ Y.toSpecΓ.appTop = _
    rw [htop, Category.comp_id]
  rw [hcomp]
  rfl

/-- **Stalk-Map Injectivity at EVERY Point `y : Y` (`v1` lines 2655--2659):**
For every `y : Y` (closed or generic), `(steinMap.stalkMap y).hom` from the localized Stein base
stalk `𝒪_{F, 𝔭}` into `𝒪_{Y, y}` is INJECTIVE. -/
theorem steinMap_stalkMap_injective
    (Y : Scheme.{0}) [IsIntegral Y] [CharZero Y.functionField]
    (π_Y : Y ⟶ Spec (CommRingCat.of ℤ)) [UniversallyClosed π_Y]
    (hNorm : ∀ U : Y.Opens, IsAffineOpen U → IsIntegrallyClosed Γ(Y, U))
    (y : Y) :
    Function.Injective ((steinMap Y π_Y hNorm).stalkMap y).hom := by
  let R : CommRingCat.{0} := CommRingCat.of (algebraicConstantsRingOfIntegers Y)
  let f : Y ⟶ Spec R := steinMap Y π_Y hNorm
  let p : PrimeSpectrum (algebraicConstantsRingOfIntegers Y) := f y
  change Function.Injective (f.stalkMap y).hom
  let _ : Algebra (algebraicConstantsRingOfIntegers Y) ((Spec R).presheaf.stalk p) :=
    (StructureSheaf.toStalk (algebraicConstantsRingOfIntegers Y) p).hom.toAlgebra
  have : IsLocalization.AtPrime ((Spec R).presheaf.stalk p) p.asIdeal :=
    StructureSheaf.IsLocalization.to_stalk (algebraicConstantsRingOfIntegers Y) p
  rw [injective_iff_map_eq_zero]
  intro z hz
  obtain ⟨⟨a, s⟩, hzs⟩ := IsLocalization.surj p.asIdeal.primeCompl (z : (Spec R).presheaf.stalk p)
  have htoStalk_eq : ∀ r : algebraicConstantsRingOfIntegers Y,
      algebraMap (algebraicConstantsRingOfIntegers Y) ((Spec R).presheaf.stalk p) r =
        (Spec R).presheaf.germ ⊤ p trivial ((Scheme.ΓSpecIso R).inv r) := fun r => by
    change (StructureSheaf.toStalk (algebraicConstantsRingOfIntegers Y) p) r = _
    rfl
  have hmul0 : (f.stalkMap y).hom
      (algebraMap (algebraicConstantsRingOfIntegers Y) ((Spec R).presheaf.stalk p) a) = 0 := by
    rw [← hzs, map_mul, hz, zero_mul]
  rw [htoStalk_eq a] at hmul0
  have hgerm_comm : (f.stalkMap y).hom
      ((Spec R).presheaf.germ ⊤ p trivial ((Scheme.ΓSpecIso R).inv a)) =
      Y.presheaf.germ ⊤ y trivial (f.appTop ((Scheme.ΓSpecIso R).inv a)) :=
    Scheme.Hom.germ_stalkMap_apply f ⊤ y trivial ((Scheme.ΓSpecIso R).inv a)
  rw [hgerm_comm] at hmul0
  have happ0 : f.appTop ((Scheme.ΓSpecIso R).inv a) = 0 :=
    germ_injective_of_isIntegral Y (U := ⊤) y trivial (hmul0.trans (map_zero _).symm)
  have hsymm0 : (globalSectionsEquivRingOfIntegers Y π_Y hNorm).symm a = 0 := by
    rw [← steinMap_ΓSpecIso_inv_appTop Y π_Y hNorm a]
    exact happ0
  have ha0 : a = 0 :=
    (globalSectionsEquivRingOfIntegers Y π_Y hNorm).symm.injective
      (hsymm0.trans (map_zero _).symm)
  rw [ha0, map_zero] at hzs
  have hs_unit : IsUnit (algebraMap (algebraicConstantsRingOfIntegers Y)
      ((Spec R).presheaf.stalk p) s.1) :=
    IsLocalization.map_units ((Spec R).presheaf.stalk p) s
  exact hs_unit.mul_left_eq_zero.mp hzs

/-- **Actual Scheme-Theoretic Flatness of `steinMap : Y ⟶ Spec 𝒪_F` (`v1` lines 2655--2659):**
Whenever `𝒪_F = algebraicConstantsRingOfIntegers Y` is a Dedekind domain, the Stein morphism
`steinMap : Y ⟶ Spec (CommRingCat.of 𝒪_F)` is `Flat` as a morphism of `Scheme`s. -/
theorem steinMap_flat
    (Y : Scheme.{0}) [IsIntegral Y] [CharZero Y.functionField]
    (π_Y : Y ⟶ Spec (CommRingCat.of ℤ)) [UniversallyClosed π_Y]
    (hNorm : ∀ U : Y.Opens, IsAffineOpen U → IsIntegrallyClosed Γ(Y, U))
    [IsDedekindDomain (algebraicConstantsRingOfIntegers Y)] :
    Flat (steinMap Y π_Y hNorm) := by
  rw [Flat.iff_flat_stalkMap]
  intro y
  let R : CommRingCat.{0} := CommRingCat.of (algebraicConstantsRingOfIntegers Y)
  let f : Y ⟶ Spec R := steinMap Y π_Y hNorm
  let p : PrimeSpectrum (algebraicConstantsRingOfIntegers Y) := f y
  let _ : Algebra (algebraicConstantsRingOfIntegers Y) ((Spec R).presheaf.stalk p) :=
    (StructureSheaf.toStalk (algebraicConstantsRingOfIntegers Y) p).hom.toAlgebra
  have : IsLocalization.AtPrime ((Spec R).presheaf.stalk p) p.asIdeal :=
    StructureSheaf.IsLocalization.to_stalk (algebraicConstantsRingOfIntegers Y) p
  have : IsDedekindDomain ((Spec R).presheaf.stalk p) :=
    IsLocalization.AtPrime.isDedekindDomain (algebraicConstantsRingOfIntegers Y) p.asIdeal _
  have : IsDomain (Y.presheaf.stalk y) :=
    Function.Injective.isDomain (algebraMap (Y.presheaf.stalk y) Y.functionField)
      (IsFractionRing.injective (Y.presheaf.stalk y) Y.functionField)
  have hinj : Function.Injective (f.stalkMap y).hom :=
    steinMap_stalkMap_injective Y π_Y hNorm y
  let _ : Algebra ((Spec R).presheaf.stalk p) (Y.presheaf.stalk y) :=
    (f.stalkMap y).hom.toAlgebra
  have : Module.IsTorsionFree ((Spec R).presheaf.stalk p) (Y.presheaf.stalk y) := by
    refine Module.IsTorsionFree.of_smul_eq_zero ?_
    intro r m hrm
    change (f.stalkMap y).hom r * m = 0 at hrm
    rcases mul_eq_zero.mp hrm with hr0 | hm0
    · left
      exact hinj (hr0.trans (map_zero (f.stalkMap y).hom).symm)
    · exact Or.inr hm0
  change Module.Flat ((Spec R).presheaf.stalk p) (Y.presheaf.stalk y)
  infer_instance

/-- When `algebraicConstantsField Y` is a `NumberField`, `𝒪_F` is automatically a Dedekind domain,
hence `Flat steinMap`. -/
theorem steinMap_flat_of_numberField
    (Y : Scheme.{0}) [IsIntegral Y] [CharZero Y.functionField]
    (π_Y : Y ⟶ Spec (CommRingCat.of ℤ)) [UniversallyClosed π_Y]
    (hNorm : ∀ U : Y.Opens, IsAffineOpen U → IsIntegrallyClosed Γ(Y, U))
    [NumberField (algebraicConstantsField Y)] :
    Flat (steinMap Y π_Y hNorm) := by
  have : IsDedekindDomain (algebraicConstantsRingOfIntegers Y) :=
    inferInstanceAs (IsDedekindDomain (NumberField.RingOfIntegers (algebraicConstantsField Y)))
  exact steinMap_flat Y π_Y hNorm

end GlobalSectionsAndSteinMapPart2

/-! #### Part 3: Bridge into `ArithmeticBrauerFromAlterationInput` & Theorem 1.2(2) -/

section ArithmeticBrauerBridgePart3

/-- Convert `ArithmeticBrauerSchemeInput` directly into `ArithmeticBrauerFromAlterationInput`:
- Specializes `inp.hQin_exact_subquotient` to `eΓ := globalSectionsEquivRingOfIntegers`, passing
  the directly proved `IsProper steinMap`, `Flat steinMap`, and `IsClopen (Set.range ι)`.
- Instantiates the `Sha` field of `ArithmeticBrauerFromAlterationInput` by the supplied subgroup
  `S_sub ≤ inp.Sha` with inherited finiteness (`Subtype.finite`).
- Supplies the actual Scheme stalks `(Spec 𝒪_F)_𝔭 → 𝒪_{Y, y}`, `steinMap_stalkMap_injective`,
  `ι.isOpenEmbedding.isOpenMap`, and `ι.isClosedMap`. -/
noncomputable def ArithmeticBrauerSchemeInput.toArithmeticBrauerFromAlterationInput
    (inp : ArithmeticBrauerSchemeInput) : ArithmeticBrauerFromAlterationInput := by
  letI := inp.instIntegralY
  letI := inp.instCharZeroY
  letI := inp.instProperY
  letI := inp.instSepP
  letI := inp.instOpenImm
  letI := inp.instDedekindROI
  letI := inp.instAddCommGroupSha
  letI := inp.instAddCommGroupY
  letI := inp.instAddCommGroupGeomY
  have hcl := proper_openImmersion_isClosedMap_and_clopen inp.π_Y inp.π_P inp.ι inp.hcomm
  let eΓ : Γ(inp.Y, ⊤) ≃+* algebraicConstantsRingOfIntegers inp.Y :=
    globalSectionsEquivRingOfIntegers inp.Y inp.π_Y inp.hNorm
  have hproper : IsProper (steinMapOfEquiv inp.Y eΓ) :=
    steinMap_isProper inp.Y inp.π_Y inp.hNorm
  have hflat : Flat (steinMapOfEquiv inp.Y eΓ) :=
    steinMap_flat inp.Y inp.π_Y inp.hNorm
  have hQin := inp.hQin_exact_subquotient eΓ hproper hflat hcl.2.2.2
  let K₁ : AddSubgroup inp.BrY := Classical.choose hQin
  have hQin1 := Classical.choose_spec hQin
  let K₂ : AddSubgroup inp.BrY := Classical.choose hQin1
  have hQin2 := Classical.choose_spec hQin1
  let S_sub : AddSubgroup inp.Sha := Classical.choose hQin2
  have hQin3 := Classical.choose_spec hQin2
  let Q : Type := Classical.choose hQin3
  have hQin4 := Classical.choose_spec hQin3
  let instQ : AddCommGroup Q := Classical.choose hQin4
  have hQin5 := Classical.choose_spec hQin4
  let π : ↥S_sub →+ Q := Classical.choose hQin5
  have hQin6 := Classical.choose_spec hQin5
  let ψ : ↥K₂ →+ Q := Classical.choose hQin6
  have hQinSpec := Classical.choose_spec hQin6
  have hSsub_fin : Finite ↥S_sub := @Subtype.finite inp.Sha inp.hSha_finite (fun z => z ∈ S_sub)
  let R : CommRingCat.{0} := CommRingCat.of (algebraicConstantsRingOfIntegers inp.Y)
  let f : inp.Y ⟶ Spec R := steinMap inp.Y inp.π_Y inp.hNorm
  exact
    { BrX := inp.BrX
      instAddCommGroupX := inp.instAddCommGroupX
      BrY := inp.BrY
      instAddCommGroupY := inp.instAddCommGroupY
      BrKX := inp.BrKX
      instAddCommGroupKX := inp.instAddCommGroupKX
      BrKY := inp.BrKY
      instAddCommGroupKY := inp.instAddCommGroupKY
      Sha := ↥S_sub
      instAddCommGroupSha := inferInstance
      BrGeomInvY := inp.BrGeomInvY
      instAddCommGroupGeomY := inp.instAddCommGroupGeomY
      pullback := inp.pullback
      ιX := inp.ιX
      hιX_inj := inp.hιX_inj
      ιY := inp.ιY
      gres := inp.gres
      cor := inp.cor
      hcomm_generic := inp.hcomm_generic
      alterationDeg := inp.alterationDeg
      halterationDeg_pos := inp.halterationDeg_pos
      hcor_gres := inp.hcor_gres
      StalkIdx := inp.Y
      SteinBase := fun y => (Spec R).presheaf.stalk (f y)
      instCommRingStein := fun y => inferInstance
      instDedekindStein := fun y => by
        let p : PrimeSpectrum (algebraicConstantsRingOfIntegers inp.Y) := f y
        let _ : Algebra (algebraicConstantsRingOfIntegers inp.Y) ((Spec R).presheaf.stalk p) :=
          (StructureSheaf.toStalk (algebraicConstantsRingOfIntegers inp.Y) p).hom.toAlgebra
        have : IsLocalization.AtPrime ((Spec R).presheaf.stalk p) p.asIdeal :=
          StructureSheaf.IsLocalization.to_stalk (algebraicConstantsRingOfIntegers inp.Y) p
        exact IsLocalization.AtPrime.isDedekindDomain
          (algebraicConstantsRingOfIntegers inp.Y) p.asIdeal _
      StalkDom := fun y => inp.Y.presheaf.stalk y
      instCommRingStalk := fun y => inferInstance
      instDomainStalk := fun y =>
        Function.Injective.isDomain (algebraMap (inp.Y.presheaf.stalk y) inp.Y.functionField)
          (IsFractionRing.injective (inp.Y.presheaf.stalk y) inp.Y.functionField)
      instAlgebraStein := fun y => (f.stalkMap y).hom.toAlgebra
      hStein_inj := fun y => steinMap_stalkMap_injective inp.Y inp.π_Y inp.hNorm y
      YTop := inp.Y
      PTop := inp.P
      instTopY := inferInstance
      instTopP := inferInstance
      openImm := inp.ι
      hopenImm_open := hcl.2.1
      hopenImm_closed := hcl.2.2.1
      hQin_prop_2_2 := inp.hQin_prop_2_2
      qinBeta := inp.qinBeta
      hQin_exact_subquotient := fun _ _ =>
        ⟨K₁, K₂, Q, instQ, π, ψ,
          hQinSpec.1,
          hQinSpec.2.1,
          hQinSpec.2.2.1,
          hQinSpec.2.2.2.1,
          hQinSpec.2.2.2.2.1,
          hQinSpec.2.2.2.2.2⟩
      hSha_finite := hSsub_fin }

/-- **Theorem 1.2 (Arithmetic) Directly on `ArithmeticBrauerSchemeInput`:**
Chains `toArithmeticBrauerFromAlterationInput` directly into `thm_1_2_2_c97`. -/
theorem thm_1_2_2_of_scheme_stein_base
    {n : ℕ}
    (fg : FinitelyGeneratedSpecializationInputC97 n)
    (br : GeometricBrauerInputC97 n fg.specialRes.M_complex fg.GammaGeneric)
    (ar : ArithmeticBrauerSchemeInput)
    (hGeom_inj :
      letI := br.instAddCommGroup
      letI := br.instGroupGalK
      letI := br.instDistribMulActionK
      ∃ ι : ar.BrGeomInvY → { b : br.BrGeom // ∀ g : br.GalK, g • b = b },
        Function.Injective ι) :
    Finite ar.BrX :=
  thm_1_2_2_c97 fg br ar.toArithmeticBrauerFromAlterationInput hGeom_inj

end ArithmeticBrauerBridgePart3

/-! #### Part 4: Concrete `Spec ℤ[i]` (`GaussianInt`) Witnesses (Geometry + Full Arithmetic Record) -/

section ConcreteGaussianIntWitnessesPart4

/-- Helper: every affine open of `Spec R` for an integrally closed domain `R` has integrally
closed sections. -/
private theorem isIntegrallyClosed_of_isAffineOpen_spec_normal
    (R : Type) [CommRing R] [IsDomain R] [IsIntegrallyClosed R]
    (U : (Spec (CommRingCat.of R)).Opens) (hU : IsAffineOpen U) :
    IsIntegrallyClosed Γ(Spec (CommRingCat.of R), U) := by
  by_cases hne : Nonempty U
  · have : IsFractionRing Γ(Spec (CommRingCat.of R), U) (Spec (CommRingCat.of R)).functionField :=
      functionField_isFractionRing_of_isAffineOpen (X := Spec (CommRingCat.of R)) U hU
    rw [isIntegrallyClosed_iff (Spec (CommRingCat.of R)).functionField]
    intro x hx
    have hex_basic : ∀ p : U, ∃ f : R, p.1 ∈ PrimeSpectrum.basicOpen f ∧
        PrimeSpectrum.basicOpen f ≤ U := fun p => by
      obtain ⟨_, ⟨f, rfl⟩, hfp, hfU⟩ :=
        PrimeSpectrum.isTopologicalBasis_basic_opens.exists_subset_of_mem_open p.2 U.isOpen
      exact ⟨f, hfp, hfU⟩
    choose f hpf hfU using hex_basic
    let r_of : U → Γ(Spec (CommRingCat.of R), ⊤) := fun p =>
      (Scheme.ΓSpecIso (CommRingCat.of R)).inv (f p)
    let B : U → (Spec (CommRingCat.of R)).Opens := fun p =>
      (Spec (CommRingCat.of R)).basicOpen (r_of p)
    have hB_eq : ∀ p : U, B p = PrimeSpectrum.basicOpen (f p) := fun p =>
      basicOpen_eq_of_affine (R := CommRingCat.of R) (f p)
    have hpf' : ∀ p : U, p.1 ∈ B p := fun p => (hB_eq p).symm ▸ hpf p
    have hfU' : ∀ p : U, B p ≤ U := fun p => (hB_eq p).symm ▸ hfU p
    have hB_ne : ∀ p : U, Nonempty (B p) := fun p => ⟨⟨p.1, hpf' p⟩⟩
    have hΓtop_ic : IsIntegrallyClosed Γ(Spec (CommRingCat.of R), ⊤) :=
      IsIntegrallyClosed.of_equiv (Scheme.ΓSpecIso (CommRingCat.of R)).symm.commRingCatIsoToRingEquiv
    have hΓtop_dom : IsDomain Γ(Spec (CommRingCat.of R), ⊤) :=
      (Scheme.ΓSpecIso (CommRingCat.of R)).commRingCatIsoToRingEquiv.injective.isDomain
    have hex_sec : ∀ p : U, ∃ s : Γ(Spec (CommRingCat.of R), B p),
        (Spec (CommRingCat.of R)).germToFunctionField (B p) s = x := fun p => by
      have : Nonempty (B p) := hB_ne p
      have hB_aff : IsAffineOpen (B p) :=
        (isAffineOpen_top (Spec (CommRingCat.of R))).basicOpen (r_of p)
      have : IsFractionRing Γ(Spec (CommRingCat.of R), B p)
          (Spec (CommRingCat.of R)).functionField :=
        functionField_isFractionRing_of_isAffineOpen (X := Spec (CommRingCat.of R)) (B p) hB_aff
      have hloc_rp : IsLocalization.Away (r_of p) Γ(Spec (CommRingCat.of R), B p) :=
        (isAffineOpen_top (Spec (CommRingCat.of R))).isLocalization_basicOpen (r_of p)
      have hrp_ne : r_of p ≠ 0 := by
        intro h0
        have hfp0 : f p = 0 := by
          have := congrArg (Scheme.ΓSpecIso (CommRingCat.of R)).hom h0
          simpa [r_of] using this
        have hp_mem : p.1 ∈ PrimeSpectrum.basicOpen (0 : R) := hfp0 ▸ hpf p
        simp at hp_mem
        exact hp_mem
      have hsub_nzd : Submonoid.powers (r_of p) ≤ nonZeroDivisors Γ(Spec (CommRingCat.of R), ⊤) := by
        rintro _ ⟨k, rfl⟩
        exact pow_mem (mem_nonZeroDivisors_of_ne_zero hrp_ne) k
      have : IsIntegrallyClosed Γ(Spec (CommRingCat.of R), B p) :=
        isIntegrallyClosed_of_isLocalization (R := Γ(Spec (CommRingCat.of R), ⊤))
          (S := Γ(Spec (CommRingCat.of R), B p)) (Submonoid.powers (r_of p)) hsub_nzd
      have hint_B : IsIntegral Γ(Spec (CommRingCat.of R), B p) x := by
        obtain ⟨P, hPm, hP⟩ := hx
        refine ⟨P.map ((Spec (CommRingCat.of R)).presheaf.map (homOfLE (hfU' p)).op).hom, hPm.map _, ?_⟩
        have hcomm : (algebraMap Γ(Spec (CommRingCat.of R), B p)
            (Spec (CommRingCat.of R)).functionField).comp
            ((Spec (CommRingCat.of R)).presheaf.map (homOfLE (hfU' p)).op).hom =
            algebraMap Γ(Spec (CommRingCat.of R), U) (Spec (CommRingCat.of R)).functionField := by
          ext s
          exact germToFunctionField_res (Spec (CommRingCat.of R)) (hfU' p) s
        have hev : Polynomial.eval₂ (algebraMap Γ(Spec (CommRingCat.of R), B p)
            (Spec (CommRingCat.of R)).functionField) x
            (P.map ((Spec (CommRingCat.of R)).presheaf.map (homOfLE (hfU' p)).op).hom) =
            Polynomial.eval₂ (algebraMap Γ(Spec (CommRingCat.of R), U)
              (Spec (CommRingCat.of R)).functionField) x P := by
          rw [Polynomial.eval₂_map, hcomm]
        exact hev.trans hP
      obtain ⟨s, hs⟩ := IsIntegrallyClosed.algebraMap_eq_of_integral
        (K := (Spec (CommRingCat.of R)).functionField) hint_B
      exact ⟨s, hs⟩
    choose sf hsf using hex_sec
    have hcompat : TopCat.Presheaf.IsCompatible (Spec (CommRingCat.of R)).sheaf.1 B sf := by
      intro p q
      have hgen : genericPoint (Spec (CommRingCat.of R)) ∈ B p ⊓ B q := by
        have hp_gen : genericPoint (Spec (CommRingCat.of R)) ∈ B p :=
          ((genericPoint_spec (Spec (CommRingCat.of R))).mem_open_set_iff (B p).isOpen).mpr
            ⟨p.1, trivial, hpf' p⟩
        have hq_gen : genericPoint (Spec (CommRingCat.of R)) ∈ B q :=
          ((genericPoint_spec (Spec (CommRingCat.of R))).mem_open_set_iff (B q).isOpen).mpr
            ⟨q.1, trivial, hpf' q⟩
        exact ⟨hp_gen, hq_gen⟩
      have : Nonempty (B p ⊓ B q : (Spec (CommRingCat.of R)).Opens) :=
        ⟨⟨genericPoint (Spec (CommRingCat.of R)), hgen⟩⟩
      have : Nonempty (B p) := hB_ne p
      have : Nonempty (B q) := hB_ne q
      apply (Spec (CommRingCat.of R)).germToFunctionField_injective (B p ⊓ B q)
      have h1 := germToFunctionField_res (Spec (CommRingCat.of R))
        (U := B p ⊓ B q) (V := B p) inf_le_left (sf p)
      have h2 := germToFunctionField_res (Spec (CommRingCat.of R))
        (U := B p ⊓ B q) (V := B q) inf_le_right (sf q)
      exact h1.trans ((hsf p).trans ((hsf q).symm.trans h2.symm))
    have hcover : (U : TopologicalSpace.Opens (Spec (CommRingCat.of R))) ≤ iSup B := by
      intro p hp
      rw [TopologicalSpace.Opens.mem_iSup]
      exact ⟨⟨p, hp⟩, hpf' ⟨p, hp⟩⟩
    obtain ⟨s, hs_glue, _⟩ :=
      TopCat.Sheaf.existsUnique_gluing' (Spec (CommRingCat.of R)).sheaf B U
        (fun p => homOfLE (hfU' p)) hcover sf hcompat
    let p₀ : U := hne.some
    have : Nonempty (B p₀) := hB_ne p₀
    refine ⟨s, ?_⟩
    have hres : (Spec (CommRingCat.of R)).presheaf.map (homOfLE (hfU' p₀)).op s = sf p₀ :=
      hs_glue p₀
    have h1 := germToFunctionField_res (Spec (CommRingCat.of R))
      (U := B p₀) (V := U) (hfU' p₀) s
    exact (h1.symm.trans (congrArg ((Spec (CommRingCat.of R)).germToFunctionField (B p₀)) hres)).trans
      (hsf p₀)
  · have hbot : U = ⊥ := by
      ext p
      change p ∈ U ↔ False
      exact ⟨fun hp => hne ⟨⟨p, hp⟩⟩, False.elim⟩
    subst hbot
    rw [isIntegrallyClosed_iff (FractionRing Γ(Spec (CommRingCat.of R), ⊥))]
    intro x _
    exact ⟨0, Subsingleton.elim _ _⟩

private theorem gaussianInt_functionField_facts (R : CommRingCat.{0}) [IsDomain R]
    (e : R ≃+* GaussianInt) :
    ∃ hCZ : CharZero (Spec R).functionField,
      letI := hCZ
      Module.finrank ℚ (Spec R).functionField = 2 := by
  have hinj : Function.Injective (algebraMap R (Spec R).functionField) :=
    IsFractionRing.injective R (Spec R).functionField
  have hCZ : CharZero (Spec R).functionField := ⟨fun a b hab => by
    have hab' : algebraMap R (Spec R).functionField (a : R) =
        algebraMap R (Spec R).functionField (b : R) := by simpa using hab
    have hR : (a : R) = (b : R) := hinj hab'
    have hG : (a : GaussianInt) = (b : GaussianInt) := by
      have := congrArg e hR
      simpa using this
    exact Nat.cast_injective hG⟩
  refine ⟨hCZ, ?_⟩
  let e1 : (Spec R).functionField := 1
  let ei : (Spec R).functionField := algebraMap R (Spec R).functionField (e.symm ⟨0, 1⟩)
  have hli : LinearIndependent ℚ ![e1, ei] := by
    rw [Fintype.linearIndependent_iff]
    intro c hc
    rw [Fin.sum_univ_two] at hc
    have hc' : (c 0 : (Spec R).functionField) + (c 1 : (Spec R).functionField) * ei = 0 := by
      simpa [e1, Algebra.smul_def] using hc
    let D : ℤ := (c 0).den * (c 1).den
    have hD_ne : (D : ℚ) ≠ 0 := by
      have h0 : ((c 0).den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (c 0).den_nz
      have h1 : ((c 1).den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (c 1).den_nz
      simp [D, h0, h1]
    let a : ℤ := (c 0).num * (c 1).den
    let b : ℤ := (c 1).num * (c 0).den
    have ha : (D : ℚ) * c 0 = (a : ℚ) := by
      have h0 := Rat.mul_den_eq_num (c 0)
      calc (D : ℚ) * c 0 = ((c 1).den : ℚ) * (c 0 * ((c 0).den : ℚ)) := by push_cast [D]; ring
        _ = ((c 1).den : ℚ) * ((c 0).num : ℚ) := by rw [h0]
        _ = (a : ℚ) := by push_cast [a]; ring
    have hb : (D : ℚ) * c 1 = (b : ℚ) := by
      have h1 := Rat.mul_den_eq_num (c 1)
      calc (D : ℚ) * c 1 = ((c 0).den : ℚ) * (c 1 * ((c 1).den : ℚ)) := by push_cast [D]; ring
        _ = ((c 0).den : ℚ) * ((c 1).num : ℚ) := by rw [h1]
        _ = (b : ℚ) := by push_cast [b]; ring
    have hmulD : (a : (Spec R).functionField) + (b : (Spec R).functionField) * ei = 0 := by
      have h0 := congrArg (fun x : (Spec R).functionField =>
        ((D : ℚ) : (Spec R).functionField) * x) hc'
      have haK : ((D : ℚ) : (Spec R).functionField) * (c 0 : (Spec R).functionField) =
          (a : (Spec R).functionField) := by exact_mod_cast ha
      have hbK : ((D : ℚ) : (Spec R).functionField) * (c 1 : (Spec R).functionField) =
          (b : (Spec R).functionField) := by exact_mod_cast hb
      rw [mul_add, ← mul_assoc, haK, hbK, mul_zero] at h0
      exact h0
    have hg0 : algebraMap R (Spec R).functionField (e.symm ⟨a, b⟩) = 0 := by
      have hsplit : (⟨a, b⟩ : GaussianInt) = (a : GaussianInt) + (b : GaussianInt) * ⟨0, 1⟩ := by
        ext <;> simp
      rw [hsplit, map_add, map_mul, map_intCast, map_intCast, map_add, map_mul, map_intCast,
        map_intCast]
      exact hmulD
    have habR : e.symm ⟨a, b⟩ = 0 := hinj (hg0.trans (map_zero _).symm)
    have hab0 : (⟨a, b⟩ : GaussianInt) = 0 := e.symm.injective (habR.trans (map_zero _).symm)
    have ha0 : a = 0 := congrArg Zsqrtd.re hab0
    have hb0 : b = 0 := congrArg Zsqrtd.im hab0
    intro idx
    fin_cases idx
    · rw [ha0, Int.cast_zero] at ha
      exact (mul_eq_zero.mp ha).resolve_left hD_ne
    · rw [hb0, Int.cast_zero] at hb
      exact (mul_eq_zero.mp hb).resolve_left hD_ne
  have hsp : ⊤ ≤ Submodule.span ℚ (Set.range ![e1, ei]) := by
    intro x _
    obtain ⟨⟨z, d⟩, hzd⟩ := IsLocalization.surj (nonZeroDivisors R) x
    have hd_ne : e d.1 ≠ 0 := by
      intro h0
      exact nonZeroDivisors.ne_zero d.2 (e.injective (h0.trans (map_zero _).symm))
    let N : ℤ := (e d.1).re * (e d.1).re + (e d.1).im * (e d.1).im
    have hN_ne : N ≠ 0 := by
      intro h0
      have hre : (e d.1).re = 0 := by dsimp only [N] at h0; nlinarith
      have him : (e d.1).im = 0 := by dsimp only [N] at h0; nlinarith
      exact hd_ne (by ext <;> simp [hre, him])
    let dbar : GaussianInt := ⟨(e d.1).re, -(e d.1).im⟩
    let w : GaussianInt := e z * dbar
    have hdw : d.1 * e.symm dbar = (N : R) := by
      apply e.injective
      rw [map_mul, e.apply_symm_apply, map_intCast]
      ext
      · simp [dbar, N]
      · simp [dbar, N]; ring
    have hxN : x * (N : (Spec R).functionField) =
        algebraMap R (Spec R).functionField (e.symm w) := by
      have h1 := congrArg (fun t => t * algebraMap R (Spec R).functionField (e.symm dbar)) hzd
      rw [mul_assoc, ← map_mul, hdw, map_intCast, ← map_mul] at h1
      have hzw : z * e.symm dbar = e.symm w := by
        apply e.injective
        rw [map_mul, e.apply_symm_apply, e.apply_symm_apply]
      rwa [hzw] at h1
    have hNK_ne : (N : (Spec R).functionField) ≠ 0 := Int.cast_ne_zero.mpr hN_ne
    have hx_eq : x = ((w.re : ℚ) / (N : ℚ)) • e1 + ((w.im : ℚ) / (N : ℚ)) • ei := by
      have hw_split : w = (w.re : GaussianInt) + (w.im : GaussianInt) * ⟨0, 1⟩ := by
        ext <;> simp
      have hxN' : x * (N : (Spec R).functionField) =
          (w.re : (Spec R).functionField) + (w.im : (Spec R).functionField) * ei := by
        conv_lhs => rw [hxN, hw_split]
        simp only [map_add, map_mul, map_intCast, ei]
      apply mul_right_cancel₀ hNK_ne
      rw [hxN', add_mul]
      simp only [e1, Algebra.smul_def, map_div₀, map_intCast]
      field_simp [hNK_ne]
    rw [hx_eq]
    exact Submodule.add_mem _
      (Submodule.smul_mem _ _ (Submodule.subset_span ⟨0, rfl⟩))
      (Submodule.smul_mem _ _ (Submodule.subset_span ⟨1, rfl⟩))
  let b : Module.Basis (Fin 2) ℚ (Spec R).functionField := Module.Basis.mk hli hsp
  rw [Module.finrank_eq_card_basis b, Fintype.card_fin]

/-- Helper packaging the verified geometric data for `Y = Spec ℤ[i]` over `Spec ℤ`. -/
private theorem gaussianInt_spec_geometry :
    let R : CommRingCat.{0} := CommRingCat.of GaussianInt
    let π_Y : Spec R ⟶ Spec (CommRingCat.of ℤ) :=
      Spec.map (CommRingCat.ofHom (Int.castRingHom GaussianInt))
    ∃ (hInt : IsIntegral (Spec R))
      (hCZ : CharZero (Spec R).functionField)
      (hProp : IsProper π_Y),
      (∀ U : (Spec R).Opens, IsAffineOpen U → IsIntegrallyClosed Γ(Spec R, U)) ∧
      letI := hInt
      letI := hCZ
      letI := hProp
      IsDedekindDomain (algebraicConstantsRingOfIntegers (Spec R)) ∧
      Module.finrank ℚ (algebraicConstantsField (Spec R)) = 2 := by
  let R : CommRingCat.{0} := CommRingCat.of GaussianInt
  let π_Y : Spec R ⟶ Spec (CommRingCat.of ℤ) :=
    Spec.map (CommRingCat.ofHom (Int.castRingHom GaussianInt))
  have hInt : IsIntegral (Spec R) := inferInstance
  rcases gaussianInt_functionField_facts R (RingEquiv.refl GaussianInt) with ⟨hCZ, hfin2_K⟩
  have hFin : IsFinite π_Y := by
    rw [IsFinite.SpecMap_iff]
    change (Int.castRingHom GaussianInt).Finite
    rw [RingHom.Finite]
    have hfg : Submodule.FG (⊤ : Submodule ℤ GaussianInt) := by
      refine ⟨{1, ⟨0, 1⟩}, ?_⟩
      rw [eq_top_iff]
      intro z _
      have hz : z = z.re • (1 : GaussianInt) + z.im • (⟨0, 1⟩ : GaussianInt) := by
        ext <;> simp
      rw [hz]
      exact Submodule.add_mem _
        (Submodule.smul_mem _ z.re (Submodule.subset_span (by simp)))
        (Submodule.smul_mem _ z.im (Submodule.subset_span (by simp)))
    have hmod : Module.Finite ℤ GaussianInt := Module.Finite.of_fg_top hfg
    have heqMod : (Int.castRingHom GaussianInt).toAlgebra.toModule =
        AddCommGroup.toIntModule GaussianInt := by
      refine Module.ext (funext₂ fun n z => ?_)
      change (Int.castRingHom GaussianInt n) * z = n • z
      rw [zsmul_eq_mul]
      rfl
    rw [heqMod]
    exact hmod
  have hProp : IsProper π_Y := inferInstance
  have hNorm : ∀ U : (Spec R).Opens, IsAffineOpen U → IsIntegrallyClosed Γ(Spec R, U) :=
    fun U hU => isIntegrallyClosed_of_isAffineOpen_spec_normal GaussianInt U hU
  have hfd_K : FiniteDimensional ℚ (Spec R).functionField :=
    Module.finite_of_finrank_pos (by omega)
  have htop_F : algebraicConstantsField (Spec R) = ⊤ := by
    rw [eq_top_iff]
    intro x _
    exact Algebra.IsIntegral.isIntegral x
  let fHom : algebraicConstantsField (Spec R) →+* (Spec R).functionField :=
    (algebraicConstantsField (Spec R)).toSubring.subtype
  let eFK : algebraicConstantsField (Spec R) ≃ₗ[ℚ] (Spec R).functionField :=
    { toFun := Subtype.val
      map_add' := fun _ _ => rfl
      map_smul' := fun q x => by
        change fHom (algebraMap ℚ (algebraicConstantsField (Spec R)) q * x) = q • x.1
        rw [map_mul, Algebra.smul_def]
        congr 1
        exact map_ratCast fHom q
      invFun := fun x => ⟨x, by rw [htop_F]; trivial⟩
      left_inv := fun _ => Subtype.ext rfl
      right_inv := fun _ => rfl }
  have hfin2_F : Module.finrank ℚ (algebraicConstantsField (Spec R)) = 2 := by
    rw [eFK.finrank_eq, hfin2_K]
  have : NumberField (algebraicConstantsField (Spec R)) :=
    { to_charZero := inferInstance
      to_finiteDimensional := Module.finite_of_finrank_pos (by omega) }
  have hDed : IsDedekindDomain (algebraicConstantsRingOfIntegers (Spec R)) :=
    inferInstanceAs (IsDedekindDomain (NumberField.RingOfIntegers (algebraicConstantsField (Spec R))))
  exact ⟨hInt, hCZ, hProp, hNorm, hDed, hfin2_F⟩

/-- **Concrete Nontrivial Degree-2 Scheme Geometry Witness (`Y = Spec ℤ[i]`):**
Verifies `IsClopen`, `IsClosedImmersion`, `Module.finrank ℚ F = 2`, `Γ(Y, ⊤) ≃+* 𝒪_F`,
`IsProper steinMap`, and `Flat steinMap` on `Spec (CommRingCat.of GaussianInt)`. -/
theorem gaussianInt_stein_base_witness :
    let R : CommRingCat.{0} := CommRingCat.of GaussianInt
    let π_Y : Spec R ⟶ Spec (CommRingCat.of ℤ) :=
      Spec.map (CommRingCat.ofHom (Int.castRingHom GaussianInt))
    ∃ (hInt : IsIntegral (Spec R))
      (hCZ : CharZero (Spec R).functionField)
      (hProp : IsProper π_Y)
      (hNorm : ∀ U : (Spec R).Opens, IsAffineOpen U → IsIntegrallyClosed Γ(Spec R, U)),
      letI := hInt
      letI := hCZ
      letI := hProp
      IsClopen (Set.range (𝟙 (Spec R))) ∧
      IsClosedImmersion (𝟙 (Spec R)) ∧
      Module.finrank ℚ (algebraicConstantsField (Spec R)) = 2 ∧
      Nonempty (Γ(Spec R, ⊤) ≃+* algebraicConstantsRingOfIntegers (Spec R)) ∧
      IsProper (steinMap (Spec R) π_Y hNorm) ∧
      Flat (steinMap (Spec R) π_Y hNorm) := by
  let R : CommRingCat.{0} := CommRingCat.of GaussianInt
  let π_Y : Spec R ⟶ Spec (CommRingCat.of ℤ) :=
    Spec.map (CommRingCat.ofHom (Int.castRingHom GaussianInt))
  rcases gaussianInt_spec_geometry with ⟨hInt, hCZ, hProp, hNorm, hDed, hfin2_F⟩
  have hcl := proper_openImmersion_isClosedMap_and_clopen π_Y π_Y (𝟙 (Spec R)) (Category.id_comp π_Y)
  have hci : IsClosedImmersion (𝟙 (Spec R)) :=
    proper_openImmersion_isClosedImmersion π_Y π_Y (𝟙 (Spec R)) (Category.id_comp π_Y)
  have hproper : IsProper (steinMap (Spec R) π_Y hNorm) :=
    steinMap_isProper (Spec R) π_Y hNorm
  have hflat : Flat (steinMap (Spec R) π_Y hNorm) :=
    steinMap_flat (Spec R) π_Y hNorm
  exact ⟨hInt, hCZ, hProp, hNorm, hcl.2.2.2, hci, hfin2_F,
    ⟨globalSectionsEquivRingOfIntegers (Spec R) π_Y hNorm⟩, hproper, hflat⟩

/-- Helper computable additive homomorphism `ZMod 2 →+ ZMod 4` sending `x ↦ 2 * x.val`. -/
private def mulTwoZMod2To4 : ZMod 2 →+ ZMod 4 where
  toFun x := ((2 * x.val : ℕ) : ZMod 4)
  map_zero' := by decide
  map_add' x y := by fin_cases x <;> fin_cases y <;> decide

/-- Helper computable additive homomorphism `ZMod 4 →+ ZMod 2` (`x ↦ x.val mod 2`). -/
private def redZMod4To2 : ZMod 4 →+ ZMod 2 where
  toFun x := (x.val : ZMod 2)
  map_zero' := by decide
  map_add' x y := by fin_cases x <;> fin_cases y <;> decide

/-- Helper proper index-2 subgroup `{0, 2} ≤ ZMod 4`. -/
private def evenSubgroupZMod4 : AddSubgroup (ZMod 4) where
  carrier := {z | z = 0 ∨ z = 2}
  zero_mem' := Or.inl rfl
  add_mem' {a b} ha hb := by
    rcases ha with rfl | rfl <;> rcases hb with rfl | rfl <;> decide
  neg_mem' {a} ha := by
    rcases ha with rfl | rfl <;> decide

/-- Helper isomorphism `{0, 2} →+ ZMod 2` sending `0 ↦ 0` and `2 ↦ 1`. -/
private def halfEvenZMod4To2 : ↥evenSubgroupZMod4 →+ ZMod 2 where
  toFun x := if x.1 = 0 then 0 else 1
  map_zero' := by decide
  map_add' := by
    rintro ⟨a, ha⟩ ⟨b, hb⟩
    rcases ha with rfl | rfl <;> rcases hb with rfl | rfl <;> decide

/-- **Concrete Full `ArithmeticBrauerSchemeInput` Consistency Witness on `Y = P = Spec ℤ[i]`:**
Instantiates the ENTIRE `ArithmeticBrauerSchemeInput` record with `Y = P = Spec ℤ[i]`
(`finrank ℚ F = 2`), `BrX = ZMod 2`, `BrY = Sha = ZMod 4`, `BrGeomInvY = PUnit`, and
`alterationDeg = 2`. The exported signature uses only pure `Defs` symbols (suitable for a
definition-only statement/challenge interface without pulling in proof-side conversions).
*(Scope note: this tests consistency of the abstract group fields alongside the genuine `Spec ℤ[i]`
scheme geometry; it is NOT a calculation of the actual Brauer group of `Spec ℤ[i]`. The premise
proof exhibits the even subgroup `{0, 2} < ZMod 4`, whereas `toArithmeticBrauerFromAlterationInput`
uses `Classical.choose` and only guarantees finiteness of its chosen subgroup.)* -/
theorem gaussianInt_full_arithmetic_scheme_input_witness :
    ∃ (ar : ArithmeticBrauerSchemeInput),
      ar.Y = Spec (CommRingCat.of GaussianInt) ∧
      ar.BrX = ZMod 2 ∧
      ar.BrY = ZMod 4 ∧
      ar.Sha = ZMod 4 ∧
      ar.BrGeomInvY = PUnit ∧
      ar.alterationDeg = 2 ∧
      (letI := ar.instIntegralY
       letI := ar.instCharZeroY
       Module.finrank ℚ (algebraicConstantsField ar.Y) = 2) := by
  let R : CommRingCat.{0} := CommRingCat.of GaussianInt
  let π_Y : Spec R ⟶ Spec (CommRingCat.of ℤ) :=
    Spec.map (CommRingCat.ofHom (Int.castRingHom GaussianInt))
  rcases gaussianInt_spec_geometry with ⟨hInt, hCZ, hProp, hNorm, hDed, hfin2_F⟩
  have hhalf_surj : Function.Surjective halfEvenZMod4To2 := by
    intro q
    fin_cases q
    · exact ⟨⟨0, Or.inl rfl⟩, rfl⟩
    · refine ⟨⟨2, Or.inr rfl⟩, ?_⟩
      change (if (2 : ZMod 4) = 0 then (0 : ZMod 2) else 1) = 1
      decide
  have hhalf_inj : ∀ x y : ↥evenSubgroupZMod4,
      halfEvenZMod4To2 x = halfEvenZMod4To2 y →
        (x : ZMod 4) - (y : ZMod 4) ∈ (⊥ : AddSubgroup (ZMod 4)) := by
    rintro ⟨a, ha⟩ ⟨b, hb⟩ hab
    change a - b = 0
    rcases ha with rfl | rfl <;> rcases hb with rfl | rfl
    · decide
    · exfalso; exact absurd hab (by decide)
    · exfalso; exact absurd hab (by decide)
    · decide
  let ar : ArithmeticBrauerSchemeInput :=
    { Y := Spec R
      instIntegralY := hInt
      instCharZeroY := hCZ
      P := Spec R
      π_Y := π_Y
      instProperY := hProp
      π_P := π_Y
      instSepP := inferInstance
      ι := 𝟙 (Spec R)
      instOpenImm := inferInstance
      hcomm := Category.id_comp π_Y
      hNorm := hNorm
      instDedekindROI := hDed
      BrX := ZMod 2
      instAddCommGroupX := inferInstance
      BrY := ZMod 4
      instAddCommGroupY := inferInstance
      BrKX := ZMod 2
      instAddCommGroupKX := inferInstance
      BrKY := ZMod 4
      instAddCommGroupKY := inferInstance
      Sha := ZMod 4
      instAddCommGroupSha := inferInstance
      BrGeomInvY := PUnit
      instAddCommGroupGeomY := inferInstance
      pullback := mulTwoZMod2To4
      ιX := AddMonoidHom.id (ZMod 2)
      hιX_inj := Function.injective_id
      ιY := AddMonoidHom.id (ZMod 4)
      gres := mulTwoZMod2To4
      cor := redZMod4To2
      hcomm_generic := fun _ => rfl
      alterationDeg := 2
      halterationDeg_pos := by norm_num
      hcor_gres := fun g => by fin_cases g <;> decide
      hQin_prop_2_2 := fun _ _ => inferInstance
      qinBeta := 0
      hQin_exact_subquotient := fun _ _ _ _ =>
        ⟨⊥, evenSubgroupZMod4, evenSubgroupZMod4, ZMod 2, inferInstance,
          halfEvenZMod4To2, halfEvenZMod4To2,
          bot_le, fun _ _ => rfl, inferInstance,
          ⟨{0, 1}, fun y _ => by
            fin_cases y
            · exact ⟨0, by simp, Or.inl (by decide)⟩
            · exact ⟨1, by simp, Or.inl (by decide)⟩
            · exact ⟨0, by simp, Or.inr (by decide)⟩
            · exact ⟨1, by simp, Or.inr (by decide)⟩⟩,
          hhalf_surj, hhalf_inj⟩
      hSha_finite := inferInstance }
  exact ⟨ar, rfl, rfl, rfl, rfl, rfl, rfl, hfin2_F⟩

end ConcreteGaussianIntWitnessesPart4

end

end IntegralMTBrauer
