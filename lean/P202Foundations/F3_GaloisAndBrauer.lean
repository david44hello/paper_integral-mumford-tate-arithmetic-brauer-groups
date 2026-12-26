-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import Mathlib.Algebra.Category.Grp.AB
public import Mathlib.Algebra.Category.Grp.Basic
public import Mathlib.Algebra.Category.Ring.Basic
public import Mathlib.Algebra.Homology.DerivedCategory.Ext.Map
public import Mathlib.Algebra.Polynomial.Eval.Defs
public import Mathlib.AlgebraicGeometry.GammaSpecAdjunction
public import Mathlib.AlgebraicGeometry.Limits
public import Mathlib.AlgebraicGeometry.Morphisms.Flat
public import Mathlib.AlgebraicGeometry.Morphisms.Proper
public import Mathlib.AlgebraicGeometry.Sites.AffineEtale
public import Mathlib.AlgebraicGeometry.Sites.ElladicCohomology
public import Mathlib.AlgebraicGeometry.Sites.Etale
public import Mathlib.AlgebraicGeometry.Sites.Fpqc
public import Mathlib.AlgebraicGeometry.Sites.Proetale
public import Mathlib.CategoryTheory.Abelian.GrothendieckCategory.HasExt
public import Mathlib.CategoryTheory.Sites.ConstantSheaf
public import Mathlib.CategoryTheory.Sites.SheafCohomology.Basic
public import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
public import Mathlib.RingTheory.Ideal.Cotangent
public import Mathlib.RingTheory.KrullDimension.Basic
public import Mathlib.RingTheory.KrullDimension.Field
public import Mathlib.RingTheory.KrullDimension.PID
public import Mathlib.RingTheory.Noetherian.Defs

@[expose] public noncomputable section

/-!
# F3: Cohomological Brauer Groups `H²(X_ét, 𝔾ₘ)`, Geometric `ℓ`-adic Fibers, and Regular Proper Flat `ℤ`-Schemes

Honest mathematical definitions matching version 2 of the paper (Sections 1 & 6.2, Theorem 1.2):
- `etaleStructurePresheaf X`: `U ↦ Γ(U, 𝒪_U)` on the small étale site `X.Etale`.
- `gmSheaf X`: the étale sheaf `𝔾ₘ : U ↦ Γ(U, 𝒪_U)ˣ` (written additively) on `X.smallEtaleTopology`,
  proved to be a sheaf directly from subcanonicity of `fpqcTopology` and `Γ ⊣ Spec`.
- `CohomologicalBrauerGroup X`: `H²(X_ét, 𝔾ₘ) := Sheaf.H X.gmSheaf 2` (with `AddCommGroup`).
- `geometricFiber K hom`: `X ×_{Spec K} Spec K̄` and canonical `Gal(K̄/K)`-automorphism `galoisAutFiber σ`.
- `IsRegularLocalRing R` & `IsRegularScheme X`: Noetherian local rings with
  `dim_{κ(x)} (𝔪_x / 𝔪_x²) = dim 𝒪_{X,x}` at every point `x : X`.
- `RegularIntegralProperFlatOverZ`: regular integral scheme proper and flat over `Spec ℤ`.
- Concrete compiled witnesses: `CohomologicalBrauerGroup X` is `Subsingleton` for empty `X`,
  and `Spec ℤ` inhabits `RegularIntegralProperFlatOverZ`.
-/

universe u

open CategoryTheory Limits AlgebraicGeometry Opposite

set_option backward.isDefEq.respectTransparency false

namespace P202Foundations

/-! ## 1. The étale sheaf `𝔾ₘ` and the cohomological Brauer group `H²(X_ét, 𝔾ₘ)` -/

/-- The functor `CommRingCat.{u} ⥤ AddCommGrpCat.{u}` sending a commutative ring `R` to its
group of units `Rˣ` written additively. -/
def unitsAddCommGrp : CommRingCat.{u} ⥤ AddCommGrpCat.{u} where
  obj R := AddCommGrpCat.of (Additive Rˣ)
  map {R S} f := AddCommGrpCat.ofHom (Units.map f.hom).toAdditive
  map_id R := by
    apply AddCommGrpCat.hom_ext
    apply AddMonoidHom.ext
    intro x
    rfl
  map_comp f g := by
    apply AddCommGrpCat.hom_ext
    apply AddMonoidHom.ext
    intro x
    rfl

/-- A presheaf of abelian groups is a sheaf if its underlying presheaf of sets is. -/
lemma isSheaf_of_isSheaf_forget_addCommGrpCat {C : Type*} [Category C]
    {J : GrothendieckTopology C} (P : Cᵒᵖ ⥤ AddCommGrpCat.{u})
    (h : Presieve.IsSheaf J (P ⋙ CategoryTheory.forget AddCommGrpCat.{u})) :
    Presheaf.IsSheaf J P := by
  intro E V S hS x hx
  have hQ := h S hS
  let y (e : E) : Presieve.FamilyOfElements (P ⋙ CategoryTheory.forget AddCommGrpCat.{u}) S :=
    fun W f hf => (x f hf).hom e
  have hy (e : E) : (y e).Compatible := by
    intro W₁ W₂ Z g₁ g₂ f₁ f₂ h₁ h₂ fac
    exact congrArg (fun φ : E ⟶ P.obj (op Z) => φ.hom e) (hx g₁ g₂ h₁ h₂ fac)
  let g (e : E) : P.obj (op V) := hQ.amalgamate (y e) (hy e)
  have hg (e : E) {W : C} (f : W ⟶ V) (hf : S f) : P.map f.op (g e) = (x f hf).hom e :=
    hQ.valid_glue (hy e) f hf
  have hext {a b : P.obj (op V)}
      (hab : ∀ {W : C} (f : W ⟶ V), S f → P.map f.op a = P.map f.op b) : a = b :=
    hQ.isSeparatedFor.ext fun _ f hf => hab f hf
  let φ : E ⟶ P.obj (op V) := AddCommGrpCat.ofHom
    { toFun := g
      map_zero' := hext fun f hf => by rw [hg _ f hf, map_zero, map_zero]
      map_add' := fun a b => hext fun f hf => by
        rw [map_add, hg _ f hf, hg _ f hf, hg _ f hf, map_add] }
  refine ⟨φ, fun W f hf => ?_, fun ψ hψ => ?_⟩
  · apply AddCommGrpCat.hom_ext
    apply AddMonoidHom.ext
    intro e
    exact hg e f hf
  · apply AddCommGrpCat.hom_ext
    apply AddMonoidHom.ext
    intro e
    refine hext fun f hf => ?_
    exact (congrArg (fun χ : E ⟶ P.obj (op _) => χ.hom e) (hψ f hf)).trans (hg e f hf).symm

/-- Natural isomorphism between `Scheme.Γ ⋙ forget CommRingCat` and `yoneda.obj (Spec ℤ[X])`
via `Γ ⊣ Spec` (`Γ(U, 𝒪_U) ≃ (ℤ[X] →+* Γ(U, 𝒪_U)) ≃ (U ⟶ Spec ℤ[X])`). -/
def gammaForgetIsoYoneda :
    Scheme.Γ.{u} ⋙ CategoryTheory.forget CommRingCat.{u} ≅
      yoneda.obj (Spec (CommRingCat.of (Polynomial (ULift.{u} ℤ)))) :=
  let R : CommRingCat.{u} := CommRingCat.of (Polynomial (ULift.{u} ℤ))
  let toRing (U : Scheme.{u}) (s : Γ(U, ⊤)) : R ⟶ Γ(U, ⊤) :=
    CommRingCat.ofHom (Polynomial.eval₂RingHom ((Int.castRingHom Γ(U, ⊤)).comp ULift.ringEquiv.toRingHom) s)
  NatIso.ofComponents
    (fun U =>
      { hom := TypeCat.ofHom fun s =>
          (ΓSpec.adjunction.homEquiv U.unop (op R)) (toRing U.unop s).op
        inv := TypeCat.ofHom fun f =>
          ((ΓSpec.adjunction.homEquiv U.unop (op R)).symm f).unop.hom Polynomial.X
        hom_inv_id := by
          ext s
          change ((ΓSpec.adjunction.homEquiv U.unop (op R)).symm
            ((ΓSpec.adjunction.homEquiv U.unop (op R)) (toRing U.unop s).op)).unop.hom Polynomial.X = s
          rw [Equiv.symm_apply_apply]
          change Polynomial.eval₂ ((Int.castRingHom Γ(U.unop, ⊤)).comp ULift.ringEquiv.toRingHom) s Polynomial.X = s
          exact Polynomial.eval₂_X _ s
        inv_hom_id := by
          ext f
          apply (ΓSpec.adjunction.homEquiv U.unop (op R)).symm.injective
          change (ΓSpec.adjunction.homEquiv U.unop (op R)).symm
            ((ΓSpec.adjunction.homEquiv U.unop (op R)) (toRing U.unop _).op) =
            (ΓSpec.adjunction.homEquiv U.unop (op R)).symm f
          rw [Equiv.symm_apply_apply]
          apply Quiver.Hom.unop_inj
          apply CommRingCat.hom_ext
          apply Polynomial.ringHom_ext
          · intro ⟨z⟩
            change Polynomial.eval₂ ((Int.castRingHom Γ(U.unop, ⊤)).comp ULift.ringEquiv.toRingHom) _ (Polynomial.C (ULift.up z)) = _
            rw [Polynomial.eval₂_C]
            have hz : (Polynomial.C (ULift.up z) : Polynomial (ULift.{u} ℤ)) = (z : Polynomial (ULift.{u} ℤ)) := by
              change Polynomial.C (z : ULift.{u} ℤ) = _; exact map_intCast Polynomial.C z
            rw [hz, map_intCast]
            rfl
          · change Polynomial.eval₂ _ _ Polynomial.X = _
            exact Polynomial.eval₂_X _ _ })
    (fun {U V} g => by
      apply ConcreteCategory.hom_ext
      intro s
      apply (ΓSpec.adjunction.homEquiv V.unop (op R)).symm.injective
      change (ΓSpec.adjunction.homEquiv V.unop (op R)).symm
          ((ΓSpec.adjunction.homEquiv V.unop (op R)) (toRing V.unop ((Scheme.Γ.map g).hom s)).op) =
        (ΓSpec.adjunction.homEquiv V.unop (op R)).symm
          (g.unop ≫ (ΓSpec.adjunction.homEquiv U.unop (op R)) (toRing U.unop s).op)
      rw [Equiv.symm_apply_apply, Adjunction.homEquiv_naturality_left_symm, Equiv.symm_apply_apply]
      apply Quiver.Hom.unop_inj
      apply CommRingCat.hom_ext
      apply Polynomial.ringHom_ext
      · intro ⟨z⟩
        change Polynomial.eval₂ ((Int.castRingHom Γ(V.unop, ⊤)).comp ULift.ringEquiv.toRingHom) _ (Polynomial.C (ULift.up z)) =
          (Scheme.Γ.map g).hom (Polynomial.eval₂ ((Int.castRingHom Γ(U.unop, ⊤)).comp ULift.ringEquiv.toRingHom) s (Polynomial.C (ULift.up z)))
        rw [Polynomial.eval₂_C, Polynomial.eval₂_C]
        exact (map_intCast (Scheme.Γ.map g).hom z).symm
      · change Polynomial.eval₂ _ ((Scheme.Γ.map g).hom s) Polynomial.X =
          (Scheme.Γ.map g).hom (Polynomial.eval₂ _ s Polynomial.X)
        rw [Polynomial.eval₂_X, Polynomial.eval₂_X])

/-- `Scheme.Γ ⋙ forget CommRingCat` is a Type-valued sheaf for the big étale topology. -/
theorem isSheaf_gamma_forget_etale :
    Presieve.IsSheaf Scheme.etaleTopology.{u} (Scheme.Γ.{u} ⋙ CategoryTheory.forget CommRingCat.{u}) := by
  refine Presieve.isSheaf_iso Scheme.etaleTopology gammaForgetIsoYoneda.symm ?_
  refine Presieve.isSheaf_of_le _ (J₁ := Scheme.etaleTopology) (J₂ := Scheme.fpqcTopology)
    (Scheme.etaleTopology_le_proetaleTopology.trans Scheme.proetaleTopology_le_fpqcTopology) ?_
  exact GrothendieckTopology.Subcanonical.isSheaf_of_isRepresentable _

/-- The structure presheaf `U ↦ Γ(U, 𝒪_U)` on the small étale site `X.Etale` of a scheme `X`. -/
def etaleStructurePresheaf (X : Scheme.{u}) : X.Etaleᵒᵖ ⥤ CommRingCat.{u} :=
  (Scheme.Etale.forget X ⋙ Over.forget X).op ⋙ Scheme.Γ

set_option backward.isDefEq.respectTransparency.types false in
/-- Type-valued étale descent for `etaleStructurePresheaf X` on `X.smallEtaleTopology`,
directly from `isSheaf_gamma_forget_etale` and `Scheme.mem_smallGrothendieckTopology`. -/
theorem isSheaf_etaleStructurePresheaf_forget (X : Scheme.{u}) :
    Presieve.IsSheaf X.smallEtaleTopology
      (etaleStructurePresheaf X ⋙ CategoryTheory.forget CommRingCat.{u}) := by
  intro W S hS
  obtain ⟨𝒰, h𝒰Over, hP, hle⟩ := (Scheme.mem_smallGrothendieckTopology (S := X) (P := @Etale) W S).1 hS
  have hS_big : Sieve.ofArrows 𝒰.X 𝒰.f ∈ Scheme.etaleTopology W.left := by
    rw [Scheme.mem_grothendieckTopology_iff]
    exact ⟨𝒰, Sieve.le_generate _⟩
  have hbig := isSheaf_gamma_forget_etale (Sieve.ofArrows 𝒰.X 𝒰.f) hS_big
  have hU_over : ∀ i : 𝒰.I₀, 𝒰.f i ≫ W.hom = 𝒰.X i ↘ X := fun i =>
    (h𝒰Over.isOver_map i).comp_over
  let objU (i : 𝒰.I₀) : X.Etale :=
    MorphismProperty.Over.mk ⊤ (𝒰.X i ↘ X) (hP i)
  let morU (i : 𝒰.I₀) : objU i ⟶ W :=
    MorphismProperty.Over.homMk (𝒰.f i) (hU_over i)
  have hmorU : ∀ i : 𝒰.I₀, S (morU i) := fun i => hle _ _ ⟨i⟩
  have hsep : Presieve.IsSeparatedFor (etaleStructurePresheaf X ⋙ CategoryTheory.forget CommRingCat.{u}) S.arrows := by
    intro x s₁ s₂ hs₁ hs₂
    apply hbig.isSeparatedFor.ext
    intro Z g hg
    rcases hg with ⟨_, a, _, ⟨i⟩, rfl⟩
    have hi := (hs₁ (morU i) (hmorU i)).trans (hs₂ (morU i) (hmorU i)).symm
    change Scheme.Γ.map (a ≫ 𝒰.f i).op s₁ = Scheme.Γ.map (a ≫ 𝒰.f i).op s₂
    rw [op_comp, Functor.map_comp_apply]
    exact congrArg (Scheme.Γ.map a.op) hi
  refine fun x hx => ?_
  have hchoose : ∀ {Z : Scheme.{u}} {g : Z ⟶ W.left},
      (Sieve.ofArrows 𝒰.X 𝒰.f).arrows g → ∃ (i : 𝒰.I₀) (a : Z ⟶ 𝒰.X i), a ≫ 𝒰.f i = g := by
    rintro Z g ⟨_, a, _, ⟨i⟩, rfl⟩
    exact ⟨i, a, rfl⟩
  let y : Presieve.FamilyOfElements (Scheme.Γ.{u} ⋙ CategoryTheory.forget CommRingCat.{u})
      (Sieve.ofArrows 𝒰.X 𝒰.f).arrows := fun Z g hg =>
    Scheme.Γ.map (hchoose hg).choose_spec.choose.op (x (morU (hchoose hg).choose) (hmorU _))
  have hy_eq : ∀ {Z : Scheme.{u}} {g : Z ⟶ W.left} (hg : (Sieve.ofArrows 𝒰.X 𝒰.f).arrows g)
      (i : 𝒰.I₀) (a : Z ⟶ 𝒰.X i), a ≫ 𝒰.f i = g →
      y g hg = Scheme.Γ.map a.op (x (morU i) (hmorU i)) := by
    intro Z g hg i a ha
    let j := (hchoose hg).choose
    let b := (hchoose hg).choose_spec.choose
    have hb : b ≫ 𝒰.f j = g := (hchoose hg).choose_spec.choose_spec
    change Scheme.Γ.map b.op (x (morU j) (hmorU j)) = Scheme.Γ.map a.op (x (morU i) (hmorU i))
    let P : Scheme.{u} := Limits.pullback (𝒰.f j) (𝒰.f i)
    have hP_et : Etale (Limits.pullback.fst (𝒰.f j) (𝒰.f i) ≫ 𝒰.f j ≫ W.hom) := by
      have : Etale (𝒰.f j) := 𝒰.map_prop j
      have : Etale (𝒰.f i) := 𝒰.map_prop i
      have : Etale W.hom := W.prop
      infer_instance
    let objP : X.Etale := MorphismProperty.Over.mk ⊤ (Limits.pullback.fst (𝒰.f j) (𝒰.f i) ≫ 𝒰.f j ≫ W.hom) hP_et
    let p₁ : objP ⟶ objU j := MorphismProperty.Over.homMk (Limits.pullback.fst _ _) (by
      change Limits.pullback.fst (𝒰.f j) (𝒰.f i) ≫ (𝒰.X j ↘ X) =
        Limits.pullback.fst (𝒰.f j) (𝒰.f i) ≫ 𝒰.f j ≫ W.hom
      exact congrArg (Limits.pullback.fst (𝒰.f j) (𝒰.f i) ≫ ·) (hU_over j).symm)
    let p₂ : objP ⟶ objU i := MorphismProperty.Over.homMk (Limits.pullback.snd _ _) (by
      change Limits.pullback.snd (𝒰.f j) (𝒰.f i) ≫ (𝒰.X i ↘ X) =
        Limits.pullback.fst (𝒰.f j) (𝒰.f i) ≫ 𝒰.f j ≫ W.hom
      calc
        Limits.pullback.snd (𝒰.f j) (𝒰.f i) ≫ (𝒰.X i ↘ X)
            = Limits.pullback.snd (𝒰.f j) (𝒰.f i) ≫ (𝒰.f i ≫ W.hom) :=
              congrArg (Limits.pullback.snd (𝒰.f j) (𝒰.f i) ≫ ·) (hU_over i).symm
        _ = (Limits.pullback.snd (𝒰.f j) (𝒰.f i) ≫ 𝒰.f i) ≫ W.hom := by rw [Category.assoc]
        _ = (Limits.pullback.fst (𝒰.f j) (𝒰.f i) ≫ 𝒰.f j) ≫ W.hom := by rw [Limits.pullback.condition]
        _ = Limits.pullback.fst (𝒰.f j) (𝒰.f i) ≫ 𝒰.f j ≫ W.hom := by rw [Category.assoc])
    have hfac : p₁ ≫ morU j = p₂ ≫ morU i := by
      exact (Scheme.Etale.forget X ⋙ Over.forget X).map_injective Limits.pullback.condition
    have hcompat := hx p₁ p₂ (hmorU j) (hmorU i) hfac
    let liftZ : Z ⟶ P := Limits.pullback.lift b a (hb.trans ha.symm)
    have h1 : b = liftZ ≫ Limits.pullback.fst _ _ := (Limits.pullback.lift_fst _ _ _).symm
    have h2 : a = liftZ ≫ Limits.pullback.snd _ _ := (Limits.pullback.lift_snd _ _ _).symm
    rw [h1, h2, op_comp, op_comp, Functor.map_comp_apply, Functor.map_comp_apply]
    exact congrArg (Scheme.Γ.map liftZ.op) hcompat
  have hy : y.Compatible := by
    intro Z₁ Z₂ T g₁ g₂ f₁ f₂ h₁ h₂ fac
    rcases hchoose h₁ with ⟨i₁, a₁, rfl⟩
    rcases hchoose h₂ with ⟨i₂, a₂, rfl⟩
    rw [hy_eq h₁ i₁ a₁ rfl, hy_eq h₂ i₂ a₂ rfl]
    have hg : (Sieve.ofArrows 𝒰.X 𝒰.f).arrows (g₁ ≫ a₁ ≫ 𝒰.f i₁) :=
      Sieve.downward_closed _ h₁ g₁
    have e1 := hy_eq hg i₁ (g₁ ≫ a₁) (by simp)
    have e2 := hy_eq hg i₂ (g₂ ≫ a₂) (by rw [Category.assoc, ← fac])
    change Scheme.Γ.map g₁.op (Scheme.Γ.map a₁.op _) = Scheme.Γ.map g₂.op (Scheme.Γ.map a₂.op _)
    rw [← Functor.map_comp_apply, ← op_comp, ← e1, e2, op_comp, Functor.map_comp_apply]
  have hvalid : ∀ (Z : X.Etale) (f : Z ⟶ W) (hf : S f),
      (etaleStructurePresheaf X ⋙ CategoryTheory.forget CommRingCat.{u}).map f.op (hbig.amalgamate y hy) = x f hf := by
    intro Z f hf
    have hSZ : Sieve.pullback f.left (Sieve.ofArrows 𝒰.X 𝒰.f) ∈ Scheme.etaleTopology Z.left :=
      Scheme.etaleTopology.pullback_stable f.left hS_big
    apply (isSheaf_gamma_forget_etale (Sieve.pullback f.left (Sieve.ofArrows 𝒰.X 𝒰.f)) hSZ).isSeparatedFor.ext
    intro T g hg
    -- `hg` says `g ≫ f.left` lies in `Sieve.ofArrows 𝒰.X 𝒰.f`, so `g ≫ f.left = a ≫ 𝒰.f i`!
    rcases hchoose hg with ⟨i, a, ha⟩
    change Scheme.Γ.map g.op (Scheme.Γ.map f.left.op (hbig.amalgamate y hy)) = Scheme.Γ.map g.op (x f hf)
    have hglue := hbig.valid_glue hy (g ≫ f.left) hg
    rw [← Functor.map_comp_apply, ← op_comp]
    change (Scheme.Γ ⋙ CategoryTheory.forget CommRingCat.{u}).map (g ≫ f.left).op (hbig.amalgamate y hy) = _
    rw [hglue, hy_eq hg i a ha]
    have hPZ_et : Etale (Limits.pullback.snd (𝒰.f i) f.left ≫ Z.hom) := by
      have : Etale (𝒰.f i) := 𝒰.map_prop i
      have : Etale Z.hom := Z.prop
      infer_instance
    let objPZ : X.Etale := MorphismProperty.Over.mk ⊤ (Limits.pullback.snd (𝒰.f i) f.left ≫ Z.hom) hPZ_et
    let q₁ : objPZ ⟶ objU i := MorphismProperty.Over.homMk (Limits.pullback.fst _ _) (by
      change Limits.pullback.fst (𝒰.f i) f.left ≫ (𝒰.X i ↘ X) =
        Limits.pullback.snd (𝒰.f i) f.left ≫ Z.hom
      calc
        Limits.pullback.fst (𝒰.f i) f.left ≫ (𝒰.X i ↘ X)
            = Limits.pullback.fst (𝒰.f i) f.left ≫ (𝒰.f i ≫ W.hom) :=
              congrArg (Limits.pullback.fst (𝒰.f i) f.left ≫ ·) (hU_over i).symm
        _ = (Limits.pullback.fst (𝒰.f i) f.left ≫ 𝒰.f i) ≫ W.hom := by rw [Category.assoc]
        _ = (Limits.pullback.snd (𝒰.f i) f.left ≫ f.left) ≫ W.hom := by rw [Limits.pullback.condition]
        _ = Limits.pullback.snd (𝒰.f i) f.left ≫ Z.hom := by
          have hfw : f.left ≫ W.hom = Z.hom := f.w
          rw [Category.assoc, hfw])
    let q₂ : objPZ ⟶ Z := MorphismProperty.Over.homMk (Limits.pullback.snd _ _) rfl
    have hq : q₁ ≫ morU i = q₂ ≫ f :=
      (Scheme.Etale.forget X ⋙ Over.forget X).map_injective Limits.pullback.condition
    have hcompat := hx q₁ q₂ (hmorU i) hf hq
    let liftT : T ⟶ Limits.pullback (𝒰.f i) f.left := Limits.pullback.lift a g ha
    have ha' : a = liftT ≫ Limits.pullback.fst _ _ := (Limits.pullback.lift_fst _ _ _).symm
    have hg' : g = liftT ≫ Limits.pullback.snd _ _ := (Limits.pullback.lift_snd _ _ _).symm
    rw [ha', hg', op_comp, op_comp, Functor.map_comp_apply, Functor.map_comp_apply]
    exact congrArg (Scheme.Γ.map liftT.op) hcompat
  refine ⟨hbig.amalgamate y hy, fun Z f hf => hvalid Z f hf,
    fun s hs => hsep x s (hbig.amalgamate y hy) hs (fun Z f hf => hvalid Z f hf)⟩

/-- The presheaf `𝔾ₘ : U ↦ Γ(U, 𝒪_U)ˣ` (written additively) on the small étale site of `X`. -/
def gmPresheaf (X : Scheme.{u}) : X.Etaleᵒᵖ ⥤ AddCommGrpCat.{u} :=
  etaleStructurePresheaf X ⋙ unitsAddCommGrp.{u}

set_option backward.isDefEq.respectTransparency.types false in
/-- `𝔾ₘ` is a sheaf for the small étale topology (gluing compatible families of units and their
inverses using `isSheaf_etaleStructurePresheaf_forget`). -/
theorem isSheaf_gmPresheaf (X : Scheme.{u}) :
    Presheaf.IsSheaf X.smallEtaleTopology (gmPresheaf X) := by
  apply isSheaf_of_isSheaf_forget_addCommGrpCat
  intro W S hS x hx
  have hstr := isSheaf_etaleStructurePresheaf_forget X S hS
  let xVal : Presieve.FamilyOfElements (etaleStructurePresheaf X ⋙ CategoryTheory.forget CommRingCat.{u}) S.arrows :=
    fun Z f hf => ((Additive.toMul (x f hf) : Γ(Z.left, ⊤)ˣ) : Γ(Z.left, ⊤))
  let xInv : Presieve.FamilyOfElements (etaleStructurePresheaf X ⋙ CategoryTheory.forget CommRingCat.{u}) S.arrows :=
    fun Z f hf => (((Additive.toMul (x f hf) : Γ(Z.left, ⊤)ˣ)⁻¹ : Γ(Z.left, ⊤)ˣ) : Γ(Z.left, ⊤))
  have hxVal : xVal.Compatible := fun Z₁ Z₂ T g₁ g₂ f₁ f₂ h₁ h₂ fac => by
    have hc := hx g₁ g₂ h₁ h₂ fac
    exact congrArg (fun z : Additive Γ(T.left, ⊤)ˣ => ((Additive.toMul z : Γ(T.left, ⊤)ˣ) : Γ(T.left, ⊤))) hc
  have hxInv : xInv.Compatible := fun Z₁ Z₂ T g₁ g₂ f₁ f₂ h₁ h₂ fac => by
    have hc := hx g₁ g₂ h₁ h₂ fac
    have hmul := congrArg (fun z : Additive Γ(T.left, ⊤)ˣ => ((Additive.toMul z : Γ(T.left, ⊤)ˣ)⁻¹ : Γ(T.left, ⊤)ˣ).val) hc
    change ((etaleStructurePresheaf X).map g₁.op).hom (xInv f₁ h₁) =
      ((etaleStructurePresheaf X).map g₂.op).hom (xInv f₂ h₂)
    exact hmul
  let uVal : Γ(W.left, ⊤) := hstr.amalgamate xVal hxVal
  let vVal : Γ(W.left, ⊤) := hstr.amalgamate xInv hxInv
  have hu : ∀ {Z : X.Etale} (f : Z ⟶ W) (hf : S f), (Scheme.Γ.map f.left.op).hom uVal = xVal f hf :=
    fun f hf => hstr.valid_glue hxVal f hf
  have hv : ∀ {Z : X.Etale} (f : Z ⟶ W) (hf : S f), (Scheme.Γ.map f.left.op).hom vVal = xInv f hf :=
    fun f hf => hstr.valid_glue hxInv f hf
  let u : Additive Γ(W.left, ⊤)ˣ := Additive.ofMul
    { val := uVal
      inv := vVal
      val_inv := hstr.isSeparatedFor.ext fun Z f hf => by
        change (Scheme.Γ.map f.left.op).hom (uVal * vVal) = (Scheme.Γ.map f.left.op).hom 1
        have hmul := (Scheme.Γ.map f.left.op).hom.map_mul uVal vVal
        have hone := (Scheme.Γ.map f.left.op).hom.map_one
        rw [hmul, hone, hu f hf, hv f hf]
        exact Units.mul_inv _
      inv_val := hstr.isSeparatedFor.ext fun Z f hf => by
        change (Scheme.Γ.map f.left.op).hom (vVal * uVal) = (Scheme.Γ.map f.left.op).hom 1
        have hmul := (Scheme.Γ.map f.left.op).hom.map_mul vVal uVal
        have hone := (Scheme.Γ.map f.left.op).hom.map_one
        rw [hmul, hone, hv f hf, hu f hf]
        exact Units.inv_mul _ }
  refine ⟨u, fun Z f hf => ?_, fun s hs => ?_⟩
  · apply Additive.toMul.injective
    apply Units.ext
    exact hu f hf
  · apply Additive.toMul.injective
    apply Units.ext
    exact hstr.isSeparatedFor.ext fun Z f hf => by
      have hsf := hs f hf
      have hv1 := congrArg (fun z : Additive Γ(Z.left, ⊤)ˣ => ((Additive.toMul z : Γ(Z.left, ⊤)ˣ) : Γ(Z.left, ⊤))) hsf
      exact hv1.trans (hu f hf).symm

/-- The étale sheaf `𝔾ₘ` on `X.smallEtaleTopology`. -/
def gmSheaf (X : Scheme.{u}) : Sheaf X.smallEtaleTopology AddCommGrpCat.{u} :=
  ⟨gmPresheaf X, isSheaf_gmPresheaf X⟩

/-- The **cohomological Brauer group** `Br(X) := H²(X_ét, 𝔾ₘ)` of a scheme `X`
(Theorem 1.2; Grothendieck *Le groupe de Brauer*). -/
abbrev CohomologicalBrauerGroup (X : Scheme.{u}) : Type u :=
  Sheaf.H (gmSheaf X) 2

/-- The **cohomological Picard group** `H¹(X_ét, 𝔾ₘ)` of a scheme `X`. -/
abbrev CohomologicalPicardGroup (X : Scheme.{u}) : Type u :=
  Sheaf.H (gmSheaf X) 1

/-- Concrete witness: the cohomological Brauer group of an empty scheme is `Subsingleton`
(hence `Finite`). -/
theorem witness_emptyScheme_brauer_subsingleton (X : Scheme.{0}) [IsEmpty X] :
    Subsingleton (CohomologicalBrauerGroup X) := by
  apply Sheaf.subsingleton_H_of_isZero
  rw [IsZero.iff_id_eq_zero]
  ext U x
  have hE : IsEmpty U.unop.left := ⟨fun u => (‹IsEmpty X›).false (U.unop.hom.base u)⟩
  have hS1 : Subsingleton Γ(U.unop.left, ⊤) := inferInstance
  have hS2 : Subsingleton (Additive Γ(U.unop.left, ⊤)ˣ) := inferInstance
  exact @Subsingleton.elim _ hS2 _ _

/-! ## 2. Geometric fiber `X_{K̄}` and canonical `Gal(K̄/K)`-action -/

/-- The geometric fiber `X_{K̄} := X ×_{Spec K} Spec K̄` of a `K`-scheme `X ⟶ Spec K`. -/
abbrev geometricFiber (K : Type) [Field K] {X : Scheme.{0}} (hom : X ⟶ Spec (CommRingCat.of K)) :
    Scheme.{0} :=
  Limits.pullback hom (Spec.map (CommRingCat.ofHom (algebraMap K (AlgebraicClosure K))))

/-- Canonical scheme automorphism of `X_{K̄}` induced by `σ ∈ Gal(K̄/K)`. -/
def galoisAutFiber (K : Type) [Field K] {X : Scheme.{0}} (hom : X ⟶ Spec (CommRingCat.of K))
    (σ : AlgebraicClosure K ≃ₐ[K] AlgebraicClosure K) :
    geometricFiber K hom ≅ geometricFiber K hom where
  hom := Limits.pullback.map _ _ _ _ (𝟙 X)
    (Spec.map (CommRingCat.ofHom σ.toRingHom)) (𝟙 (Spec (CommRingCat.of K)))
    (by simp)
    (by
      rw [Category.comp_id, ← Spec.map_comp]
      congr 1; ext x; exact (σ.commutes x).symm)
  inv := Limits.pullback.map _ _ _ _ (𝟙 X)
    (Spec.map (CommRingCat.ofHom σ.symm.toRingHom)) (𝟙 (Spec (CommRingCat.of K)))
    (by simp)
    (by
      rw [Category.comp_id, ← Spec.map_comp]
      congr 1; ext x; exact (σ.symm.commutes x).symm)
  hom_inv_id := by
    apply Limits.pullback.hom_ext
    · simp
    · simp only [Limits.pullback.map, Limits.pullback.lift_snd, Category.assoc, Category.id_comp]
      rw [Limits.pullback.lift_snd_assoc, Category.assoc, ← Spec.map_comp]
      have h : CommRingCat.ofHom σ.symm.toRingHom ≫ CommRingCat.ofHom σ.toRingHom = 𝟙 _ := by
        ext x; exact σ.apply_symm_apply x
      rw [h, Spec.map_id, Category.comp_id]
  inv_hom_id := by
    apply Limits.pullback.hom_ext
    · simp
    · simp only [Limits.pullback.map, Limits.pullback.lift_snd, Category.assoc, Category.id_comp]
      rw [Limits.pullback.lift_snd_assoc, Category.assoc, ← Spec.map_comp]
      have h : CommRingCat.ofHom σ.toRingHom ≫ CommRingCat.ofHom σ.symm.toRingHom = 𝟙 _ := by
        ext x; exact σ.symm_apply_apply x
      rw [h, Spec.map_id, Category.comp_id]

/-! ## 2b. Induced action of a scheme automorphism on `CohomologicalBrauerGroup` -/

/-- Post-composition with a scheme isomorphism `e : Y ≅ Y` defines an auto-functor on the small
étale site `Y.Etale`, leaving underlying schemes and morphisms unchanged. -/
def etalePushFunctor {Y : Scheme.{0}} (e : Y ≅ Y) : Y.Etale ⥤ Y.Etale where
  obj U :=
    have : Etale U.hom := U.prop
    MorphismProperty.Over.mk ⊤ (U.hom ≫ e.hom) inferInstance
  map f := MorphismProperty.Over.homMk f.left (by
    change f.left ≫ _ ≫ e.hom = _ ≫ e.hom
    rw [← Category.assoc]
    exact congrArg (· ≫ e.hom) f.w)

/-- Auto-equivalence of the small étale site `Y.Etale` induced by `e : Y ≅ Y`. -/
def etaleSiteEquiv {Y : Scheme.{0}} (e : Y ≅ Y) : Y.Etale ≌ Y.Etale where
  functor := etalePushFunctor e
  inverse := etalePushFunctor e.symm
  unitIso := NatIso.ofComponents
    (fun U =>
      { hom := MorphismProperty.Over.homMk (𝟙 U.left : ((𝟭 Y.Etale).obj U).left ⟶
            ((etalePushFunctor e ⋙ etalePushFunctor e.symm).obj U).left) (by
          change 𝟙 U.left ≫ (U.hom ≫ e.hom) ≫ e.inv = U.hom
          simp)
        inv := MorphismProperty.Over.homMk (𝟙 U.left :
            ((etalePushFunctor e ⋙ etalePushFunctor e.symm).obj U).left ⟶
            ((𝟭 Y.Etale).obj U).left) (by
          change 𝟙 U.left ≫ U.hom = (U.hom ≫ e.hom) ≫ e.inv
          simp)
        hom_inv_id := (Scheme.Etale.forget Y ⋙ Over.forget Y).map_injective (Category.id_comp _)
        inv_hom_id := (Scheme.Etale.forget Y ⋙ Over.forget Y).map_injective (Category.id_comp _) })
    (fun f => (Scheme.Etale.forget Y ⋙ Over.forget Y).map_injective (by
      change f.left ≫ 𝟙 _ = 𝟙 _ ≫ f.left; rw [Category.comp_id, Category.id_comp]))
  counitIso := NatIso.ofComponents
    (fun U =>
      { hom := MorphismProperty.Over.homMk (𝟙 U.left :
            ((etalePushFunctor e.symm ⋙ etalePushFunctor e).obj U).left ⟶
            ((𝟭 Y.Etale).obj U).left) (by
          change 𝟙 U.left ≫ U.hom = (U.hom ≫ e.inv) ≫ e.hom
          simp)
        inv := MorphismProperty.Over.homMk (𝟙 U.left :
            ((𝟭 Y.Etale).obj U).left ⟶
            ((etalePushFunctor e.symm ⋙ etalePushFunctor e).obj U).left) (by
          change 𝟙 U.left ≫ (U.hom ≫ e.inv) ≫ e.hom = U.hom
          simp)
        hom_inv_id := (Scheme.Etale.forget Y ⋙ Over.forget Y).map_injective (Category.id_comp _)
        inv_hom_id := (Scheme.Etale.forget Y ⋙ Over.forget Y).map_injective (Category.id_comp _) })
    (fun f => (Scheme.Etale.forget Y ⋙ Over.forget Y).map_injective (by
      change f.left ≫ 𝟙 _ = 𝟙 _ ≫ f.left; rw [Category.comp_id, Category.id_comp]))
  functor_unitIso_comp U :=
    (Scheme.Etale.forget Y ⋙ Over.forget Y).map_injective (Category.id_comp _)

set_option backward.isDefEq.respectTransparency.types false in
/-- Precomposing an étale sheaf on `Y` with `(etalePushFunctor e).op` preserves the sheaf
condition because `e` is an isomorphism of `Y`. -/
lemma isSheaf_comp_etalePushFunctor {Y : Scheme.{0}} (e : Y ≅ Y)
    (F : Sheaf Y.smallEtaleTopology AddCommGrpCat.{0}) :
    Presheaf.IsSheaf Y.smallEtaleTopology ((etalePushFunctor e).op ⋙ F.obj) := by
  intro E W S hS
  have hS_img : S.functorPushforward (etalePushFunctor e) ∈
      Y.smallEtaleTopology ((etalePushFunctor e).obj W) := by
    obtain ⟨𝒰, h𝒰Over, hP, hle⟩ := (Scheme.mem_smallGrothendieckTopology (S := Y) (P := @Etale) W S).1 hS
    let g_over : ∀ i : 𝒰.I₀, 𝒰.X i ⟶ Y := fun i => 𝒰.X i ↘ Y
    have hcomp_over : ∀ i : 𝒰.I₀, 𝒰.f i ≫ W.hom = g_over i := fun i => (h𝒰Over.isOver_map i).comp_over
    let objU : ∀ i : 𝒰.I₀, Y.Etale := fun i => MorphismProperty.Over.mk ⊤ (g_over i) (hP i)
    let morU : ∀ i : 𝒰.I₀, objU i ⟶ W := fun i => MorphismProperty.Over.homMk (𝒰.f i) (hcomp_over i)
    have hUi_all : ∀ i : 𝒰.I₀, S (morU i) := fun i => hle _ _ ⟨i⟩
    have hEt_all : ∀ i : 𝒰.I₀, Etale (g_over i ≫ e.hom) := fun i => by
      have : Etale (g_over i) := hP i
      infer_instance
    refine (Scheme.mem_smallGrothendieckTopology (S := Y) (P := @Etale)
      ((etalePushFunctor e).obj W) (S.functorPushforward (etalePushFunctor e))).2 ?_
    let instOver : ∀ i : 𝒰.I₀, (𝒰.X i).Over Y := fun i => ⟨g_over i ≫ e.hom⟩
    refine ⟨𝒰, Scheme.Cover.Over.mk (over := instOver) (isOver_map := fun i => ⟨by
        change 𝒰.f i ≫ (W.hom ≫ e.hom) = g_over i ≫ e.hom
        rw [← Category.assoc, hcomp_over i]⟩), hEt_all, ?_⟩
    intro Z g hg
    rcases hg with ⟨i⟩
    refine ⟨objU i, morU i, 𝟙 _, hUi_all i, ?_⟩
    exact (Category.id_comp ((etalePushFunctor e).map (morU i))).symm
  have hF := F.property E (S.functorPushforward (etalePushFunctor e)) hS_img
  intro x hx
  have hchoose : ∀ {Z : Y.Etale} {g : Z ⟶ (etalePushFunctor e).obj W},
      (S.functorPushforward (etalePushFunctor e)).arrows g →
      ∃ (V : Y.Etale) (a : Z ⟶ (etalePushFunctor e).obj V) (f : V ⟶ W),
        S f ∧ a ≫ (etalePushFunctor e).map f = g := by
    rintro Z g ⟨V, f, a, hf, ha⟩
    exact ⟨V, a, f, hf, ha.symm⟩
  let y : Presieve.FamilyOfElements (F.obj ⋙ coyoneda.obj (op E))
      (S.functorPushforward (etalePushFunctor e)).arrows := fun Z g hg =>
    x (hchoose hg).choose_spec.choose_spec.choose (hchoose hg).choose_spec.choose_spec.choose_spec.1 ≫
      F.obj.map (hchoose hg).choose_spec.choose.op
  have hy_eq : ∀ {Z : Y.Etale} {g : Z ⟶ (etalePushFunctor e).obj W}
      (hg : (S.functorPushforward (etalePushFunctor e)).arrows g)
      (V : Y.Etale) (a : Z ⟶ (etalePushFunctor e).obj V) (f : V ⟶ W) (hf : S f),
      a ≫ (etalePushFunctor e).map f = g →
      y g hg = x f hf ≫ F.obj.map a.op := by
    intro Z g hg V a f hf haf
    let V₀ := (hchoose hg).choose
    let a₀ := (hchoose hg).choose_spec.choose
    let f₀ := (hchoose hg).choose_spec.choose_spec.choose
    have hf₀ : S f₀ := (hchoose hg).choose_spec.choose_spec.choose_spec.1
    have ha₀f₀ : a₀ ≫ (etalePushFunctor e).map f₀ = g := (hchoose hg).choose_spec.choose_spec.choose_spec.2
    let Z' : Y.Etale := (etaleSiteEquiv e).inverse.obj Z
    let a₀' : Z' ⟶ V₀ := (etaleSiteEquiv e).inverse.map a₀ ≫ (etaleSiteEquiv e).unitIso.inv.app V₀
    let a' : Z' ⟶ V := (etaleSiteEquiv e).inverse.map a ≫ (etaleSiteEquiv e).unitIso.inv.app V
    have hfac : a₀' ≫ f₀ = a' ≫ f := by
      apply (Scheme.Etale.forget Y ⋙ Over.forget Y).map_injective
      have hleft : a₀.left ≫ f₀.left = a.left ≫ f.left :=
        congrArg (fun m => (Scheme.Etale.forget Y ⋙ Over.forget Y).map m) (ha₀f₀.trans haf.symm)
      change (a₀.left ≫ 𝟙 _) ≫ f₀.left = (a.left ≫ 𝟙 _) ≫ f.left
      rw [Category.comp_id, Category.comp_id]
      exact hleft
    have hc : x f₀ hf₀ ≫ F.obj.map ((etalePushFunctor e).map a₀').op =
        x f hf ≫ F.obj.map ((etalePushFunctor e).map a').op := hx a₀' a' hf₀ hf hfac
    let hZiso : (etaleSiteEquiv e).functor.obj Z' ≅ Z := (etaleSiteEquiv e).counitIso.app Z
    have ha₀_eq : hZiso.inv ≫ (etalePushFunctor e).map a₀' = a₀ := by
      apply (Scheme.Etale.forget Y ⋙ Over.forget Y).map_injective
      change 𝟙 Z.left ≫ (a₀.left ≫ 𝟙 _) = a₀.left
      rw [Category.id_comp, Category.comp_id]
    have ha_eq : hZiso.inv ≫ (etalePushFunctor e).map a' = a := by
      apply (Scheme.Etale.forget Y ⋙ Over.forget Y).map_injective
      change 𝟙 Z.left ≫ (a.left ≫ 𝟙 _) = a.left
      rw [Category.id_comp, Category.comp_id]
    change x f₀ hf₀ ≫ F.obj.map a₀.op = x f hf ≫ F.obj.map a.op
    calc
      x f₀ hf₀ ≫ F.obj.map a₀.op
          = x f₀ hf₀ ≫ F.obj.map (hZiso.inv ≫ (etalePushFunctor e).map a₀').op := by rw [ha₀_eq]
      _ = (x f₀ hf₀ ≫ F.obj.map ((etalePushFunctor e).map a₀').op) ≫ F.obj.map hZiso.inv.op := by
            rw [op_comp, Functor.map_comp, Category.assoc]
      _ = (x f hf ≫ F.obj.map ((etalePushFunctor e).map a').op) ≫ F.obj.map hZiso.inv.op := by
            rw [hc]
      _ = x f hf ≫ F.obj.map (hZiso.inv ≫ (etalePushFunctor e).map a').op := by
            rw [Category.assoc, ← Functor.map_comp, ← op_comp]
      _ = x f hf ≫ F.obj.map a.op := by rw [ha_eq]
  have hy : y.Compatible := by
    intro Z₁ Z₂ T g₁ g₂ f₁ f₂ h₁ h₂ fac
    rcases hchoose h₁ with ⟨V₁, a₁, u₁, hu₁, rfl⟩
    rcases hchoose h₂ with ⟨V₂, a₂, u₂, hu₂, rfl⟩
    change (y _ h₁) ≫ F.obj.map g₁.op = (y _ h₂) ≫ F.obj.map g₂.op
    rw [hy_eq h₁ V₁ a₁ u₁ hu₁ rfl, hy_eq h₂ V₂ a₂ u₂ hu₂ rfl,
      Category.assoc, Category.assoc, ← Functor.map_comp, ← Functor.map_comp, ← op_comp, ← op_comp]
    have hcomp : (S.functorPushforward (etalePushFunctor e)).arrows (g₁ ≫ a₁ ≫ (etalePushFunctor e).map u₁) :=
      Sieve.downward_closed _ h₁ g₁
    have e1 := hy_eq hcomp V₁ (g₁ ≫ a₁) u₁ hu₁ (by simp)
    have e2 := hy_eq hcomp V₂ (g₂ ≫ a₂) u₂ hu₂ (by rw [Category.assoc, ← fac])
    exact e1.symm.trans e2
  refine ⟨hF.amalgamate y hy, fun V f hf => ?_, fun s hs => ?_⟩
  · have hf_img : (S.functorPushforward (etalePushFunctor e)).arrows ((etalePushFunctor e).map f) :=
      ⟨V, f, 𝟙 _, hf, (Category.id_comp _).symm⟩
    have hgl : hF.amalgamate y hy ≫ F.obj.map ((etalePushFunctor e).map f).op = y _ hf_img :=
      hF.valid_glue hy ((etalePushFunctor e).map f) hf_img
    have hyeq := hy_eq hf_img V (𝟙 _) f hf (Category.id_comp _)
    change hF.amalgamate y hy ≫ F.obj.map ((etalePushFunctor e).map f).op = x f hf
    rw [hgl, hyeq]
    simp
  · apply hF.isSeparatedFor.ext
    intro Z g hg
    rcases hchoose hg with ⟨V, a, f, hf, rfl⟩
    have hgl : hF.amalgamate y hy ≫ F.obj.map (a ≫ (etalePushFunctor e).map f).op = y _ hg :=
      hF.valid_glue hy (a ≫ (etalePushFunctor e).map f) hg
    change s ≫ F.obj.map (a ≫ (etalePushFunctor e).map f).op =
      hF.amalgamate y hy ≫ F.obj.map (a ≫ (etalePushFunctor e).map f).op
    rw [hgl, hy_eq hg V a f hf rfl, op_comp, Functor.map_comp, ← Category.assoc]
    exact congrArg (· ≫ F.obj.map a.op) (hs f hf)

/-- Pullback functor on abelian étale sheaves induced by a scheme automorphism `e : Y ≅ Y`. -/
def sheafEtaleFunctor {Y : Scheme.{0}} (e : Y ≅ Y) :
    Sheaf Y.smallEtaleTopology AddCommGrpCat.{0} ⥤ Sheaf Y.smallEtaleTopology AddCommGrpCat.{0} where
  obj F := ⟨(etalePushFunctor e).op ⋙ F.obj, isSheaf_comp_etalePushFunctor e F⟩
  map φ := ⟨Functor.whiskerLeft (etalePushFunctor e).op φ.hom⟩

instance {Y : Scheme.{0}} (e : Y ≅ Y) : (sheafEtaleFunctor e).Additive where
  map_add := by intros; ext U x; rfl

/-- Helper to construct a sheaf isomorphism from a natural isomorphism of underlying presheaves. -/
def sheafIsoOfPresheafIso {Y : Scheme.{0}}
    {F G : Sheaf Y.smallEtaleTopology AddCommGrpCat.{0}} (i : F.obj ≅ G.obj) : F ≅ G where
  hom := ⟨i.hom⟩
  inv := ⟨i.inv⟩
  hom_inv_id := by ext U x; exact congrArg (fun f => f.hom x) (congrArg (fun α => α.app U) i.hom_inv_id)
  inv_hom_id := by ext U x; exact congrArg (fun f => f.hom x) (congrArg (fun α => α.app U) i.inv_hom_id)

/-- Auto-equivalence of the abelian category `Sheaf Y.smallEtaleTopology AddCommGrpCat`
induced by `e : Y ≅ Y`. -/
def sheafEtaleEquiv {Y : Scheme.{0}} (e : Y ≅ Y) :
    Sheaf Y.smallEtaleTopology AddCommGrpCat.{0} ≌ Sheaf Y.smallEtaleTopology AddCommGrpCat.{0} where
  functor := sheafEtaleFunctor e
  inverse := sheafEtaleFunctor e.symm
  unitIso := NatIso.ofComponents
    (fun F => sheafIsoOfPresheafIso (NatIso.ofComponents
      (fun U => F.obj.mapIso ((etaleSiteEquiv e).counitIso.app U.unop).op)
      (fun {U V} f => by
        dsimp [sheafEtaleFunctor]
        rw [← F.obj.map_comp, ← F.obj.map_comp]
        congr 1)))
    (fun φ => by
      ext U x
      exact (congrArg (fun f => f.hom x)
        (φ.hom.naturality ((etaleSiteEquiv e).counitIso.app U.unop).op.hom)).symm)
  counitIso := NatIso.ofComponents
    (fun F => sheafIsoOfPresheafIso (NatIso.ofComponents
      (fun U => F.obj.mapIso ((etaleSiteEquiv e).unitIso.app U.unop).op)
      (fun {U V} f => by
        dsimp [sheafEtaleFunctor]
        rw [← F.obj.map_comp, ← F.obj.map_comp]
        congr 1)))
    (fun φ => by
      ext U x
      exact (congrArg (fun f => f.hom x)
        (φ.hom.naturality ((etaleSiteEquiv e).unitIso.app U.unop).op.hom)).symm)
  functor_unitIso_comp F := by
    ext U x
    change (F.obj.map ((etaleSiteEquiv e).counitIso.app (unop ((etalePushFunctor e).op.obj U))).op.hom ≫
      F.obj.map ((etalePushFunctor e).op.map ((etaleSiteEquiv e).unitIso.app (unop U)).op.hom)).hom x = x
    rw [← F.obj.map_comp]
    have h1 : ((etaleSiteEquiv e).counitIso.app (unop ((etalePushFunctor e).op.obj U))).op.hom ≫
        (etalePushFunctor e).op.map ((etaleSiteEquiv e).unitIso.app (unop U)).op.hom = 𝟙 _ := by
      apply Quiver.Hom.unop_inj
      exact (Scheme.Etale.forget Y ⋙ Over.forget Y).map_injective (Category.id_comp _)
    rw [h1, F.obj.map_id]
    rfl

instance {Y : Scheme.{0}} (e : Y ≅ Y) : (sheafEtaleFunctor e).IsEquivalence := by
  change (sheafEtaleEquiv e).functor.IsEquivalence
  exact (sheafEtaleEquiv e).isEquivalence_functor

/-- Canonical isomorphism `(sheafEtaleFunctor e).obj (gmSheaf Y) ≅ gmSheaf Y` (since `etalePushFunctor e`
does not change the underlying étale scheme `U.left`). -/
def sheafEtaleFunctorGmIso {Y : Scheme.{0}} (e : Y ≅ Y) :
    (sheafEtaleFunctor e).obj (gmSheaf Y) ≅ gmSheaf Y :=
  sheafIsoOfPresheafIso (NatIso.ofComponents (fun _ => Iso.refl _) (fun _ => by ext x; rfl))

/-- Terminal object `(Y, 𝟙 Y)` of the small étale site `Y.Etale`. -/
def etaleTerminalObj (Y : Scheme.{0}) : Y.Etale :=
  MorphismProperty.Over.mk ⊤ (𝟙 Y) inferInstance

/-- `(Y, 𝟙 Y)` is terminal in `Y.Etale`. -/
def etaleTerminalIsTerminal (Y : Scheme.{0}) : Limits.IsTerminal (etaleTerminalObj Y) :=
  Limits.IsTerminal.ofUniqueHom
    (fun U => MorphismProperty.Over.homMk U.hom (Category.comp_id U.hom))
    (fun U f => (Scheme.Etale.forget Y ⋙ Over.forget Y).map_injective (by
      have hw : f.left ≫ 𝟙 Y = U.hom := f.w
      exact (Category.comp_id f.left).symm.trans hw))

/-- Canonical isomorphism `(sheafEtaleFunctor e).obj (constantSheaf ℤ) ≅ constantSheaf ℤ`
via uniqueness of left adjoints to evaluation at the terminal object `(Y, 𝟙 Y)`. -/
def sheafEtaleFunctorConstIso {Y : Scheme.{0}} (e : Y ≅ Y) :
    (sheafEtaleFunctor e).obj ((constantSheaf Y.smallEtaleTopology AddCommGrpCat.{0}).obj
        (AddCommGrpCat.of (ULift ℤ))) ≅
      (constantSheaf Y.smallEtaleTopology AddCommGrpCat.{0}).obj
        (AddCommGrpCat.of (ULift ℤ)) :=
  let adj1 := constantSheafAdj Y.smallEtaleTopology AddCommGrpCat.{0} (etaleTerminalIsTerminal Y)
  let adj2 := adj1.comp (sheafEtaleEquiv e).toAdjunction
  let isoT : (etalePushFunctor e.symm).obj (etaleTerminalObj Y) ≅ etaleTerminalObj Y :=
    { hom := MorphismProperty.Over.homMk (e.inv : ((etalePushFunctor e.symm).obj (etaleTerminalObj Y)).left ⟶
          (etaleTerminalObj Y).left) (by
        change e.inv ≫ 𝟙 Y = 𝟙 Y ≫ e.inv; simp)
      inv := MorphismProperty.Over.homMk (e.hom : (etaleTerminalObj Y).left ⟶
          ((etalePushFunctor e.symm).obj (etaleTerminalObj Y)).left) (by
        change e.hom ≫ (𝟙 Y ≫ e.inv) = 𝟙 Y; simp)
      hom_inv_id := (Scheme.Etale.forget Y ⋙ Over.forget Y).map_injective (by
        change e.inv ≫ e.hom = 𝟙 Y; exact e.inv_hom_id)
      inv_hom_id := (Scheme.Etale.forget Y ⋙ Over.forget Y).map_injective (by
        change e.hom ≫ e.inv = 𝟙 Y; exact e.hom_inv_id) }
  let isoR : (sheafEtaleEquiv e).inverse ⋙
        (sheafSections Y.smallEtaleTopology AddCommGrpCat.{0}).obj (op (etaleTerminalObj Y)) ≅
      (sheafSections Y.smallEtaleTopology AddCommGrpCat.{0}).obj (op (etaleTerminalObj Y)) :=
    NatIso.ofComponents
      (fun F => (F.obj.mapIso isoT.symm.op :
        ((sheafEtaleEquiv e).inverse ⋙
          (sheafSections Y.smallEtaleTopology AddCommGrpCat.{0}).obj (op (etaleTerminalObj Y))).obj F ≅
        ((sheafSections Y.smallEtaleTopology AddCommGrpCat.{0}).obj (op (etaleTerminalObj Y))).obj F))
      (fun φ => (φ.hom.naturality isoT.symm.op.hom).symm)
  let adj2' : (constantSheaf Y.smallEtaleTopology AddCommGrpCat.{0} ⋙ (sheafEtaleEquiv e).functor) ⊣
      (sheafSections Y.smallEtaleTopology AddCommGrpCat.{0}).obj (op (etaleTerminalObj Y)) :=
    adj2.ofNatIsoRight isoR
  ((adj2'.leftAdjointUniq adj1).app (AddCommGrpCat.of (ULift ℤ)) :
    (sheafEtaleFunctor e).obj ((constantSheaf Y.smallEtaleTopology AddCommGrpCat.{0}).obj
      (AddCommGrpCat.of (ULift ℤ))) ≅
    (constantSheaf Y.smallEtaleTopology AddCommGrpCat.{0}).obj (AddCommGrpCat.of (ULift ℤ)))

/-- Induced additive automorphism of `CohomologicalBrauerGroup Y = H²(Y_ét, 𝔾ₘ)` from a scheme
automorphism `e : Y ≅ Y` via exact functoriality of `Ext²`. -/
def brauerMapOfSchemeIso {Y : Scheme.{0}} (e : Y ≅ Y) :
    CohomologicalBrauerGroup Y →+ CohomologicalBrauerGroup Y :=
  let f1 : CohomologicalBrauerGroup Y →+
      Abelian.Ext ((sheafEtaleFunctor e).obj ((constantSheaf Y.smallEtaleTopology AddCommGrpCat.{0}).obj
        (AddCommGrpCat.of (ULift ℤ)))) ((sheafEtaleFunctor e).obj (gmSheaf Y)) 2 :=
    (sheafEtaleFunctor e).mapExtAddHom _ _ 2
  let f2 : Abelian.Ext ((sheafEtaleFunctor e).obj ((constantSheaf Y.smallEtaleTopology AddCommGrpCat.{0}).obj
        (AddCommGrpCat.of (ULift ℤ)))) ((sheafEtaleFunctor e).obj (gmSheaf Y)) 2 →+
      CohomologicalBrauerGroup Y :=
    { toFun := fun x =>
        (Abelian.Ext.mk₀ (sheafEtaleFunctorConstIso e).inv).comp
          (x.comp (Abelian.Ext.mk₀ (sheafEtaleFunctorGmIso e).hom) (add_zero 2)) (zero_add 2)
      map_zero' := by simp
      map_add' := fun a b => by simp [Abelian.Ext.add_comp, Abelian.Ext.comp_add] }
  f2.comp f1

/-- Canonical `Gal(K̄/K)`-action on the geometric cohomological Brauer group
`Br(X_{K̄}) = H²((X_{K̄})_ét, 𝔾ₘ)` induced by `galoisAutFiber` (contravariant `Spec.map` composed
with contravariant cohomology pullback gives a covariant action). -/
def galoisBrauerAct (K : Type) [Field K] {X : Scheme.{0}} (hom : X ⟶ Spec (CommRingCat.of K))
    (σ : AlgebraicClosure K ≃ₐ[K] AlgebraicClosure K) :
    CohomologicalBrauerGroup (geometricFiber K hom) →+
      CohomologicalBrauerGroup (geometricFiber K hom) :=
  brauerMapOfSchemeIso (galoisAutFiber K hom σ)

/-- The `Gal(K̄/K)`-invariant subgroup `Br(X_{K̄})^{Gal(K̄/K)}` of the geometric cohomological
Brauer group (Theorem 1.2, geometric part). -/
def galoisBrauerInvariants (K : Type) [Field K] {X : Scheme.{0}} (hom : X ⟶ Spec (CommRingCat.of K)) :
    AddSubgroup (CohomologicalBrauerGroup (geometricFiber K hom)) where
  carrier := { x | ∀ σ : AlgebraicClosure K ≃ₐ[K] AlgebraicClosure K, galoisBrauerAct K hom σ x = x }
  zero_mem' := fun σ => map_zero (galoisBrauerAct K hom σ)
  add_mem' := fun {a b} ha hb σ => by rw [map_add, ha σ, hb σ]
  neg_mem' := fun {a} ha σ => by rw [map_neg, ha σ]

/-! ## 2c. Functoriality of `brauerMapOfSchemeIso` and `DistribMulAction` of `Gal(K̄/K)` on `Br(X_{K̄})` -/

def etaleReflIsoObj {Y : Scheme.{0}} (U : Y.Etale) :
    U ≅ (etalePushFunctor (Iso.refl Y)).obj U where
  hom := MorphismProperty.Over.homMk (𝟙 U.left : U.left ⟶ ((etalePushFunctor (Iso.refl Y)).obj U).left) (by
    change 𝟙 U.left ≫ U.hom ≫ 𝟙 Y = U.hom; simp)
  inv := MorphismProperty.Over.homMk (𝟙 U.left : ((etalePushFunctor (Iso.refl Y)).obj U).left ⟶ U.left) (by
    change 𝟙 U.left ≫ U.hom = U.hom ≫ 𝟙 Y; simp)
  hom_inv_id := (Scheme.Etale.forget Y ⋙ Over.forget Y).map_injective (Category.id_comp _)
  inv_hom_id := (Scheme.Etale.forget Y ⋙ Over.forget Y).map_injective (Category.id_comp _)

def etaleTransIsoObj {Y : Scheme.{0}} (e₁ e₂ : Y ≅ Y) (U : Y.Etale) :
    (etalePushFunctor e₂).obj ((etalePushFunctor e₁).obj U) ≅
      (etalePushFunctor (e₁ ≪≫ e₂)).obj U where
  hom := MorphismProperty.Over.homMk (𝟙 U.left :
      ((etalePushFunctor e₂).obj ((etalePushFunctor e₁).obj U)).left ⟶
      ((etalePushFunctor (e₁ ≪≫ e₂)).obj U).left) (by
    change 𝟙 U.left ≫ U.hom ≫ (e₁.hom ≫ e₂.hom) = (U.hom ≫ e₁.hom) ≫ e₂.hom
    simp [Category.assoc])
  inv := MorphismProperty.Over.homMk (𝟙 U.left :
      ((etalePushFunctor (e₁ ≪≫ e₂)).obj U).left ⟶
      ((etalePushFunctor e₂).obj ((etalePushFunctor e₁).obj U)).left) (by
    change 𝟙 U.left ≫ (U.hom ≫ e₁.hom) ≫ e₂.hom = U.hom ≫ (e₁.hom ≫ e₂.hom)
    simp [Category.assoc])
  hom_inv_id := (Scheme.Etale.forget Y ⋙ Over.forget Y).map_injective (Category.id_comp _)
  inv_hom_id := (Scheme.Etale.forget Y ⋙ Over.forget Y).map_injective (Category.id_comp _)

/-- Natural isomorphism `sheafEtaleFunctor (Iso.refl Y) ≅ 𝟭 _`. -/
def sheafEtaleFunctorReflIso (Y : Scheme.{0}) :
    sheafEtaleFunctor (Iso.refl Y) ≅ 𝟭 (Sheaf Y.smallEtaleTopology AddCommGrpCat.{0}) :=
  NatIso.ofComponents
    (fun F => sheafIsoOfPresheafIso (NatIso.ofComponents
      (fun U => F.obj.mapIso (etaleReflIsoObj U.unop).op)
      (fun {U V} f => by
        dsimp [sheafEtaleFunctor]
        rw [← F.obj.map_comp, ← F.obj.map_comp]
        congr 1)))
    (fun φ => by
      ext U x
      exact (congrArg (fun f => f.hom x) (φ.hom.naturality (etaleReflIsoObj U.unop).op.hom)).symm)

/-- Natural isomorphism `sheafEtaleFunctor (e₁ ≪≫ e₂) ≅ sheafEtaleFunctor e₂ ⋙ sheafEtaleFunctor e₁`. -/
def sheafEtaleFunctorTransIso {Y : Scheme.{0}} (e₁ e₂ : Y ≅ Y) :
    sheafEtaleFunctor (e₁ ≪≫ e₂) ≅ sheafEtaleFunctor e₂ ⋙ sheafEtaleFunctor e₁ :=
  NatIso.ofComponents
    (fun F => sheafIsoOfPresheafIso (NatIso.ofComponents
      (fun U => F.obj.mapIso (etaleTransIsoObj e₁ e₂ U.unop).op)
      (fun {U V} f => by
        dsimp [sheafEtaleFunctor]
        rw [← F.obj.map_comp, ← F.obj.map_comp]
        congr 1)))
    (fun φ => by
      ext U x
      exact (congrArg (fun f => f.hom x) (φ.hom.naturality (etaleTransIsoObj e₁ e₂ U.unop).op.hom)).symm)

private def etaleConstAdj {Y : Scheme.{0}} (e : Y ≅ Y) :
    (constantSheaf Y.smallEtaleTopology AddCommGrpCat.{0} ⋙ (sheafEtaleEquiv e).functor) ⊣
      (sheafSections Y.smallEtaleTopology AddCommGrpCat.{0}).obj (op (etaleTerminalObj Y)) :=
  let adj1 := constantSheafAdj Y.smallEtaleTopology AddCommGrpCat.{0} (etaleTerminalIsTerminal Y)
  let adj2 := adj1.comp (sheafEtaleEquiv e).toAdjunction
  let isoT : (etalePushFunctor e.symm).obj (etaleTerminalObj Y) ≅ etaleTerminalObj Y :=
    { hom := MorphismProperty.Over.homMk (e.inv : ((etalePushFunctor e.symm).obj (etaleTerminalObj Y)).left ⟶
          (etaleTerminalObj Y).left) (by change e.inv ≫ 𝟙 Y = 𝟙 Y ≫ e.inv; simp)
      inv := MorphismProperty.Over.homMk (e.hom : (etaleTerminalObj Y).left ⟶
          ((etalePushFunctor e.symm).obj (etaleTerminalObj Y)).left) (by change e.hom ≫ (𝟙 Y ≫ e.inv) = 𝟙 Y; simp)
      hom_inv_id := (Scheme.Etale.forget Y ⋙ Over.forget Y).map_injective (by change e.inv ≫ e.hom = 𝟙 Y; exact e.inv_hom_id)
      inv_hom_id := (Scheme.Etale.forget Y ⋙ Over.forget Y).map_injective (by change e.hom ≫ e.inv = 𝟙 Y; exact e.hom_inv_id) }
  let isoR : (sheafEtaleEquiv e).inverse ⋙
        (sheafSections Y.smallEtaleTopology AddCommGrpCat.{0}).obj (op (etaleTerminalObj Y)) ≅
      (sheafSections Y.smallEtaleTopology AddCommGrpCat.{0}).obj (op (etaleTerminalObj Y)) :=
    NatIso.ofComponents
      (fun F => (F.obj.mapIso isoT.symm.op :
        ((sheafEtaleEquiv e).inverse ⋙
          (sheafSections Y.smallEtaleTopology AddCommGrpCat.{0}).obj (op (etaleTerminalObj Y))).obj F ≅
        ((sheafSections Y.smallEtaleTopology AddCommGrpCat.{0}).obj (op (etaleTerminalObj Y))).obj F))
      (fun φ => (φ.hom.naturality isoT.symm.op.hom).symm)
  adj2.ofNatIsoRight isoR

private lemma etaleConstAdj_homEquiv_apply {Y : Scheme.{0}} (e : Y ≅ Y)
    (Z : AddCommGrpCat.{0}) (G : Sheaf Y.smallEtaleTopology AddCommGrpCat.{0})
    (φ : (sheafEtaleFunctor e).obj ((constantSheaf Y.smallEtaleTopology AddCommGrpCat.{0}).obj Z) ⟶ G) :
    (etaleConstAdj e).homEquiv Z G φ =
      (constantSheafAdj Y.smallEtaleTopology AddCommGrpCat.{0} (etaleTerminalIsTerminal Y)).unit.app Z ≫
      ((constantSheaf Y.smallEtaleTopology AddCommGrpCat.{0}).obj Z).obj.map
        ((etaleSiteEquiv e).counitIso.app (etaleTerminalObj Y)).op.hom ≫
      φ.hom.app (op ((etalePushFunctor e.symm).obj (etaleTerminalObj Y))) ≫
      G.obj.map (MorphismProperty.Over.homMk e.hom (by change e.hom ≫ (𝟙 Y ≫ e.inv) = 𝟙 Y; simp) :
        etaleTerminalObj Y ⟶ (etalePushFunctor e.symm).obj (etaleTerminalObj Y)).op := by
  let isoT : (etalePushFunctor e.symm).obj (etaleTerminalObj Y) ≅ etaleTerminalObj Y :=
    { hom := MorphismProperty.Over.homMk (e.inv : ((etalePushFunctor e.symm).obj (etaleTerminalObj Y)).left ⟶
          (etaleTerminalObj Y).left) (by change e.inv ≫ 𝟙 Y = 𝟙 Y ≫ e.inv; simp)
      inv := MorphismProperty.Over.homMk (e.hom : (etaleTerminalObj Y).left ⟶
          ((etalePushFunctor e.symm).obj (etaleTerminalObj Y)).left) (by change e.hom ≫ (𝟙 Y ≫ e.inv) = 𝟙 Y; simp)
      hom_inv_id := (Scheme.Etale.forget Y ⋙ Over.forget Y).map_injective (by change e.inv ≫ e.hom = 𝟙 Y; exact e.inv_hom_id)
      inv_hom_id := (Scheme.Etale.forget Y ⋙ Over.forget Y).map_injective (by change e.hom ≫ e.inv = 𝟙 Y; exact e.hom_inv_id) }
  have hnat := (φ.hom.naturality isoT.symm.op.hom).symm
  change (constantSheafAdj Y.smallEtaleTopology AddCommGrpCat.{0} (etaleTerminalIsTerminal Y)).unit.app Z ≫
      ((constantSheaf Y.smallEtaleTopology AddCommGrpCat.{0}).obj Z).obj.map
        ((etaleSiteEquiv e).counitIso.app (etaleTerminalObj Y)).op.hom ≫
      (((sheafEtaleFunctor e).obj ((constantSheaf Y.smallEtaleTopology AddCommGrpCat.{0}).obj Z)).obj.map isoT.symm.op.hom ≫
        φ.hom.app (op (etaleTerminalObj Y))) = _
  rw [← hnat]
  rfl

private lemma etaleConstAdj_homEquiv_constIso {Y : Scheme.{0}} (e : Y ≅ Y) :
    let Z := AddCommGrpCat.of (ULift.{0} ℤ)
    let C := (constantSheaf Y.smallEtaleTopology AddCommGrpCat.{0}).obj Z
    ((etaleConstAdj e).homEquiv Z C) (sheafEtaleFunctorConstIso e).hom =
      (constantSheafAdj Y.smallEtaleTopology AddCommGrpCat.{0} (etaleTerminalIsTerminal Y)).unit.app Z := by
  intro Z C
  exact Adjunction.homEquiv_leftAdjointUniq_hom_app (etaleConstAdj e)
    (constantSheafAdj Y.smallEtaleTopology AddCommGrpCat.{0} (etaleTerminalIsTerminal Y)) Z

private lemma sheafEtaleFunctorConstIso_refl (Y : Scheme.{0}) :
    (sheafEtaleFunctorConstIso (Iso.refl Y)).hom =
      (sheafEtaleFunctorReflIso Y).hom.app
        ((constantSheaf Y.smallEtaleTopology AddCommGrpCat.{0}).obj (AddCommGrpCat.of (ULift ℤ))) := by
  let Z := AddCommGrpCat.of (ULift.{0} ℤ)
  let C := (constantSheaf Y.smallEtaleTopology AddCommGrpCat.{0}).obj Z
  apply ((etaleConstAdj (Iso.refl Y)).homEquiv Z C).injective
  rw [etaleConstAdj_homEquiv_constIso (Iso.refl Y), etaleConstAdj_homEquiv_apply]
  change _ = _ ≫ C.obj.map _ ≫ C.obj.map _ ≫ C.obj.map _
  rw [← C.obj.map_comp, ← C.obj.map_comp]
  have hm :
      ((etaleSiteEquiv (Iso.refl Y)).counitIso.app (etaleTerminalObj Y)).op.hom ≫
      (etaleReflIsoObj ((etalePushFunctor (Iso.refl Y).symm).obj (etaleTerminalObj Y))).op.hom ≫
      (MorphismProperty.Over.homMk (Iso.refl Y).hom (by
        change (Iso.refl Y).hom ≫ (𝟙 Y ≫ (Iso.refl Y).inv) = 𝟙 Y; simp) :
          etaleTerminalObj Y ⟶ (etalePushFunctor (Iso.refl Y).symm).obj (etaleTerminalObj Y)).op =
      𝟙 (op (etaleTerminalObj Y)) := by
    apply Quiver.Hom.unop_inj
    exact (Scheme.Etale.forget Y ⋙ Over.forget Y).map_injective (by
      change (𝟙 Y ≫ 𝟙 Y) ≫ 𝟙 Y = 𝟙 Y; simp)
  rw [hm, C.obj.map_id, Category.comp_id]

set_option backward.isDefEq.respectTransparency.types false in
private lemma sheafEtaleFunctorConstIso_trans {Y : Scheme.{0}} (e₁ e₂ : Y ≅ Y) :
    (sheafEtaleFunctorConstIso (e₁ ≪≫ e₂)).hom =
      (sheafEtaleFunctorTransIso e₁ e₂).hom.app
        ((constantSheaf Y.smallEtaleTopology AddCommGrpCat.{0}).obj (AddCommGrpCat.of (ULift ℤ))) ≫
      (sheafEtaleFunctor e₁).map (sheafEtaleFunctorConstIso e₂).hom ≫
      (sheafEtaleFunctorConstIso e₁).hom := by
  let Z := AddCommGrpCat.of (ULift.{0} ℤ)
  let C := (constantSheaf Y.smallEtaleTopology AddCommGrpCat.{0}).obj Z
  let adj1 := constantSheafAdj Y.smallEtaleTopology AddCommGrpCat.{0} (etaleTerminalIsTerminal Y)
  apply ((etaleConstAdj (e₁ ≪≫ e₂)).homEquiv Z C).injective
  rw [etaleConstAdj_homEquiv_constIso (e₁ ≪≫ e₂), etaleConstAdj_homEquiv_apply]
  have h1' := (etaleConstAdj_homEquiv_apply e₁ Z C (sheafEtaleFunctorConstIso e₁).hom).symm.trans
    (etaleConstAdj_homEquiv_constIso e₁)
  have h2' := (etaleConstAdj_homEquiv_apply e₂ Z C (sheafEtaleFunctorConstIso e₂).hom).symm.trans
    (etaleConstAdj_homEquiv_constIso e₂)
  let T12 : (etalePushFunctor e₁).obj ((etalePushFunctor (e₁ ≪≫ e₂).symm).obj (etaleTerminalObj Y)) ⟶
      (etalePushFunctor e₂.symm).obj (etaleTerminalObj Y) :=
    MorphismProperty.Over.homMk (𝟙 Y : _ ⟶ _) (by
      change 𝟙 Y ≫ (𝟙 Y ≫ e₂.inv) = (𝟙 Y ≫ e₂.inv ≫ e₁.inv) ≫ e₁.hom
      simp [Category.assoc])
  let S12 : (etalePushFunctor (e₁ ≪≫ e₂).symm).obj (etaleTerminalObj Y) ⟶
      (etalePushFunctor e₁.symm).obj (etaleTerminalObj Y) :=
    MorphismProperty.Over.homMk (e₂.inv : _ ⟶ _) (by
      change e₂.inv ≫ (𝟙 Y ≫ e₁.inv) = 𝟙 Y ≫ (e₂.inv ≫ e₁.inv)
      simp)
  have hnat2 :
      C.obj.map ((etalePushFunctor e₂).map T12).op ≫
        (sheafEtaleFunctorConstIso e₂).hom.hom.app (op ((etalePushFunctor e₁).obj ((etalePushFunctor (e₁ ≪≫ e₂).symm).obj (etaleTerminalObj Y)))) =
      (sheafEtaleFunctorConstIso e₂).hom.hom.app (op ((etalePushFunctor e₂.symm).obj (etaleTerminalObj Y))) ≫
        C.obj.map T12.op :=
    (sheafEtaleFunctorConstIso e₂).hom.hom.naturality T12.op
  have hnat1 :
      C.obj.map ((etalePushFunctor e₁).map S12).op ≫
        (sheafEtaleFunctorConstIso e₁).hom.hom.app (op ((etalePushFunctor (e₁ ≪≫ e₂).symm).obj (etaleTerminalObj Y))) =
      (sheafEtaleFunctorConstIso e₁).hom.hom.app (op ((etalePushFunctor e₁.symm).obj (etaleTerminalObj Y))) ≫
        C.obj.map S12.op :=
    (sheafEtaleFunctorConstIso e₁).hom.hom.naturality S12.op
  have hstep_left :
      C.obj.map ((etaleSiteEquiv (e₁ ≪≫ e₂)).counitIso.app (etaleTerminalObj Y)).op.hom ≫
      C.obj.map (etaleTransIsoObj e₁ e₂ ((etalePushFunctor (e₁ ≪≫ e₂).symm).obj (etaleTerminalObj Y))).op.hom =
      C.obj.map ((etaleSiteEquiv e₂).counitIso.app (etaleTerminalObj Y)).op.hom ≫
      C.obj.map ((etalePushFunctor e₂).map T12).op := by
    rw [← C.obj.map_comp, ← C.obj.map_comp]
    congr 1
  have hstep_mid :
      C.obj.map T12.op =
      C.obj.map (MorphismProperty.Over.homMk e₂.hom (by change e₂.hom ≫ (𝟙 Y ≫ e₂.inv) = 𝟙 Y; simp) :
        etaleTerminalObj Y ⟶ (etalePushFunctor e₂.symm).obj (etaleTerminalObj Y)).op ≫
      C.obj.map ((etaleSiteEquiv e₁).counitIso.app (etaleTerminalObj Y)).op.hom ≫
      C.obj.map ((etalePushFunctor e₁).map S12).op := by
    rw [← C.obj.map_comp, ← C.obj.map_comp]
    congr 1; apply Quiver.Hom.unop_inj
    exact (Scheme.Etale.forget Y ⋙ Over.forget Y).map_injective (by
      change 𝟙 Y = (e₂.inv ≫ 𝟙 Y) ≫ e₂.hom; simp)
  have hstep_right :
      C.obj.map S12.op ≫
      C.obj.map (MorphismProperty.Over.homMk (e₁ ≪≫ e₂).hom (by
        change (e₁ ≪≫ e₂).hom ≫ (𝟙 Y ≫ (e₁ ≪≫ e₂).inv) = 𝟙 Y; simp [Category.assoc]) :
        etaleTerminalObj Y ⟶ (etalePushFunctor (e₁ ≪≫ e₂).symm).obj (etaleTerminalObj Y)).op =
      C.obj.map (MorphismProperty.Over.homMk e₁.hom (by change e₁.hom ≫ (𝟙 Y ≫ e₁.inv) = 𝟙 Y; simp) :
        etaleTerminalObj Y ⟶ (etalePushFunctor e₁.symm).obj (etaleTerminalObj Y)).op := by
    rw [← C.obj.map_comp]
    congr 1; apply Quiver.Hom.unop_inj
    exact (Scheme.Etale.forget Y ⋙ Over.forget Y).map_injective (by
      change (e₁.hom ≫ e₂.hom) ≫ e₂.inv = e₁.hom; simp)
  have hφ_app :
      ((sheafEtaleFunctorTransIso e₁ e₂).hom.app C ≫
        (sheafEtaleFunctor e₁).map (sheafEtaleFunctorConstIso e₂).hom ≫
        (sheafEtaleFunctorConstIso e₁).hom).hom.app (op ((etalePushFunctor (e₁ ≪≫ e₂).symm).obj (etaleTerminalObj Y))) =
      C.obj.map (etaleTransIsoObj e₁ e₂ ((etalePushFunctor (e₁ ≪≫ e₂).symm).obj (etaleTerminalObj Y))).op.hom ≫
        (sheafEtaleFunctorConstIso e₂).hom.hom.app
          (op ((etalePushFunctor e₁).obj ((etalePushFunctor (e₁ ≪≫ e₂).symm).obj (etaleTerminalObj Y)))) ≫
        (sheafEtaleFunctorConstIso e₁).hom.hom.app
          (op ((etalePushFunctor (e₁ ≪≫ e₂).symm).obj (etaleTerminalObj Y))) := rfl
  have hstep1 :
      adj1.unit.app Z ≫
        C.obj.map ((etaleSiteEquiv (e₁ ≪≫ e₂)).counitIso.app (etaleTerminalObj Y)).op.hom ≫
        C.obj.map (etaleTransIsoObj e₁ e₂ ((etalePushFunctor (e₁ ≪≫ e₂).symm).obj (etaleTerminalObj Y))).op.hom ≫
        (sheafEtaleFunctorConstIso e₂).hom.hom.app
          (op ((etalePushFunctor e₁).obj ((etalePushFunctor (e₁ ≪≫ e₂).symm).obj (etaleTerminalObj Y)))) ≫
        (sheafEtaleFunctorConstIso e₁).hom.hom.app
          (op ((etalePushFunctor (e₁ ≪≫ e₂).symm).obj (etaleTerminalObj Y))) ≫
        C.obj.map (MorphismProperty.Over.homMk (e₁ ≪≫ e₂).hom (by
          change (e₁ ≪≫ e₂).hom ≫ (𝟙 Y ≫ (e₁ ≪≫ e₂).inv) = 𝟙 Y; simp [Category.assoc]) :
          etaleTerminalObj Y ⟶ (etalePushFunctor (e₁ ≪≫ e₂).symm).obj (etaleTerminalObj Y)).op =
      adj1.unit.app Z := by
    let u := adj1.unit.app Z
    let k12 := C.obj.map ((etaleSiteEquiv (e₁ ≪≫ e₂)).counitIso.app (etaleTerminalObj Y)).op.hom
    let tr := C.obj.map (etaleTransIsoObj e₁ e₂ ((etalePushFunctor (e₁ ≪≫ e₂).symm).obj (etaleTerminalObj Y))).op.hom
    let k2 := C.obj.map ((etaleSiteEquiv e₂).counitIso.app (etaleTerminalObj Y)).op.hom
    let fT2 := C.obj.map ((etalePushFunctor e₂).map T12).op
    let c2a := (sheafEtaleFunctorConstIso e₂).hom.hom.app
      (op ((etalePushFunctor e₁).obj ((etalePushFunctor (e₁ ≪≫ e₂).symm).obj (etaleTerminalObj Y))))
    let c2b := (sheafEtaleFunctorConstIso e₂).hom.hom.app
      (op ((etalePushFunctor e₂.symm).obj (etaleTerminalObj Y)))
    let t12 := C.obj.map T12.op
    let m2 := C.obj.map (MorphismProperty.Over.homMk e₂.hom (by change e₂.hom ≫ (𝟙 Y ≫ e₂.inv) = 𝟙 Y; simp) :
      etaleTerminalObj Y ⟶ (etalePushFunctor e₂.symm).obj (etaleTerminalObj Y)).op
    let k1 := C.obj.map ((etaleSiteEquiv e₁).counitIso.app (etaleTerminalObj Y)).op.hom
    let fS1 := C.obj.map ((etalePushFunctor e₁).map S12).op
    let c1a := (sheafEtaleFunctorConstIso e₁).hom.hom.app
      (op ((etalePushFunctor (e₁ ≪≫ e₂).symm).obj (etaleTerminalObj Y)))
    let c1b := (sheafEtaleFunctorConstIso e₁).hom.hom.app
      (op ((etalePushFunctor e₁.symm).obj (etaleTerminalObj Y)))
    let s12 := C.obj.map S12.op
    let m12 := C.obj.map (MorphismProperty.Over.homMk (e₁ ≪≫ e₂).hom (by
      change (e₁ ≪≫ e₂).hom ≫ (𝟙 Y ≫ (e₁ ≪≫ e₂).inv) = 𝟙 Y; simp [Category.assoc]) :
      etaleTerminalObj Y ⟶ (etalePushFunctor (e₁ ≪≫ e₂).symm).obj (etaleTerminalObj Y)).op
    let m1 := C.obj.map (MorphismProperty.Over.homMk e₁.hom (by change e₁.hom ≫ (𝟙 Y ≫ e₁.inv) = 𝟙 Y; simp) :
      etaleTerminalObj Y ⟶ (etalePushFunctor e₁.symm).obj (etaleTerminalObj Y)).op
    have hmid : t12 = m2 ≫ k1 ≫ fS1 := hstep_mid
    calc
      u ≫ k12 ≫ tr ≫ c2a ≫ c1a ≫ m12
          = u ≫ (k12 ≫ tr) ≫ c2a ≫ c1a ≫ m12 := by simp only [Category.assoc]
      _ = u ≫ (k2 ≫ fT2) ≫ c2a ≫ c1a ≫ m12 := by rw [hstep_left]
      _ = u ≫ k2 ≫ (fT2 ≫ c2a) ≫ c1a ≫ m12 := by simp only [Category.assoc]
      _ = u ≫ k2 ≫ (c2b ≫ t12) ≫ c1a ≫ m12 := by rw [hnat2]
      _ = u ≫ k2 ≫ c2b ≫ (m2 ≫ k1 ≫ fS1) ≫ c1a ≫ m12 := by rw [hmid]; simp only [Category.assoc]
      _ = (u ≫ k2 ≫ c2b ≫ m2) ≫ k1 ≫ (fS1 ≫ c1a) ≫ m12 := by simp only [Category.assoc]
      _ = u ≫ k1 ≫ (fS1 ≫ c1a) ≫ m12 := by rw [h2']
      _ = u ≫ k1 ≫ (c1b ≫ s12) ≫ m12 := by rw [hnat1]
      _ = u ≫ k1 ≫ c1b ≫ (s12 ≫ m12) := by simp only [Category.assoc]
      _ = u ≫ k1 ≫ c1b ≫ m1 := by rw [hstep_right]
      _ = u := h1'
  symm
  rw [hφ_app]
  simpa only [Category.assoc] using hstep1

private lemma ext_comp6 {𝒜 : Type*} [Category 𝒜] [Abelian 𝒜] [HasExt.{0} 𝒜]
    {A B C D E F G H : 𝒜}
    (a : Abelian.Ext A B 0) (b : Abelian.Ext B C 0) (c : Abelian.Ext C D 0)
    (x : Abelian.Ext D E 2)
    (d : Abelian.Ext E F 0) (e : Abelian.Ext F G 0) (f : Abelian.Ext G H 0) :
    (a.comp (b.comp c (zero_add 0)) (zero_add 0)).comp
      (x.comp (d.comp (e.comp f (zero_add 0)) (zero_add 0)) (add_zero 2)) (zero_add 2) =
    a.comp
      ((b.comp ((c.comp (x.comp d (add_zero 2)) (zero_add 2)).comp e (add_zero 2)) (zero_add 2)).comp
        f (add_zero 2)) (zero_add 2) := by
  rw [Abelian.Ext.comp_assoc a (b.comp c (zero_add 0)) _ (zero_add 0) (zero_add 2) (zero_add 2)]
  congr 1
  rw [Abelian.Ext.comp_assoc b c _ (zero_add 0) (zero_add 2) (zero_add 2)]
  rw [← Abelian.Ext.comp_assoc x d (e.comp f (zero_add 0)) (add_zero 2) (zero_add 0) (add_zero 2)]
  rw [← Abelian.Ext.comp_assoc (x.comp d (add_zero 2)) e f (add_zero 2) (zero_add 0) (add_zero 2)]
  rw [← Abelian.Ext.comp_assoc c ((x.comp d (add_zero 2)).comp e (add_zero 2)) f
    (zero_add 2) (add_zero 2) (add_zero 2)]
  rw [← Abelian.Ext.comp_assoc c (x.comp d (add_zero 2)) e (zero_add 2) (add_zero 2) (add_zero 2)]
  rw [← Abelian.Ext.comp_assoc b ((c.comp (x.comp d (add_zero 2)) (zero_add 2)).comp e (add_zero 2)) f
    (zero_add 2) (add_zero 2) (add_zero 2)]

/-- `brauerMapOfSchemeIso (Iso.refl Y)` is the identity on `CohomologicalBrauerGroup Y`. -/
theorem brauerMapOfSchemeIso_refl (Y : Scheme.{0}) :
    brauerMapOfSchemeIso (Iso.refl Y) = AddMonoidHom.id _ := by
  ext x
  let C := (constantSheaf Y.smallEtaleTopology AddCommGrpCat.{0}).obj (AddCommGrpCat.of (ULift.{0} ℤ))
  change (Abelian.Ext.mk₀ (sheafEtaleFunctorConstIso (Iso.refl Y)).inv).comp
    ((x.mapExactFunctor (sheafEtaleFunctor (Iso.refl Y))).comp
      (Abelian.Ext.mk₀ (sheafEtaleFunctorGmIso (Iso.refl Y)).hom) (add_zero 2)) (zero_add 2) = x
  have hgm : (sheafEtaleFunctorGmIso (Iso.refl Y)).hom =
      (sheafEtaleFunctorReflIso Y).hom.app (gmSheaf Y) := by
    ext U u
    dsimp [sheafEtaleFunctorGmIso, sheafEtaleFunctorReflIso, sheafIsoOfPresheafIso, gmSheaf,
      gmPresheaf, etaleStructurePresheaf, unitsAddCommGrp, etaleReflIsoObj]
    change u = (Units.map (Scheme.Γ.map (𝟙 U.unop.left).op).hom.toMonoidHom).toAdditive u
    rw [op_id, Scheme.Γ.map_id]; rfl
  have hconst_iso : sheafEtaleFunctorConstIso (Iso.refl Y) =
      (sheafEtaleFunctorReflIso Y).app C :=
    Iso.ext (sheafEtaleFunctorConstIso_refl Y)
  have hconst_inv : (sheafEtaleFunctorConstIso (Iso.refl Y)).inv =
      (sheafEtaleFunctorReflIso Y).inv.app C :=
    congrArg Iso.inv hconst_iso
  rw [hgm, hconst_inv,
    Abelian.Ext.mapExactFunctor_comp_mk₀_natTransApp x (sheafEtaleFunctorReflIso Y).hom,
    ← Abelian.Ext.comp_assoc _ _ _ (zero_add 0) (zero_add 2) (zero_add 2),
    Abelian.Ext.mk₀_comp_mk₀, Iso.inv_hom_id_app, Abelian.Ext.id_mapExactFunctor]
  exact Abelian.Ext.mk₀_id_comp x

/-- `brauerMapOfSchemeIso` is contravariant in `e : Y ≅ Y` (`(e₁ ≪≫ e₂)^* = e₁^* ∘ e₂^*`). -/
theorem brauerMapOfSchemeIso_trans {Y : Scheme.{0}} (e₁ e₂ : Y ≅ Y) :
    brauerMapOfSchemeIso (e₁ ≪≫ e₂) =
      (brauerMapOfSchemeIso e₁).comp (brauerMapOfSchemeIso e₂) := by
  ext x
  let C := (constantSheaf Y.smallEtaleTopology AddCommGrpCat.{0}).obj (AddCommGrpCat.of (ULift.{0} ℤ))
  let F₁ := sheafEtaleFunctor e₁
  let F₂ := sheafEtaleFunctor e₂
  let F₁₂ := sheafEtaleFunctor (e₁ ≪≫ e₂)
  let c₁ := sheafEtaleFunctorConstIso e₁
  let c₂ := sheafEtaleFunctorConstIso e₂
  let c₁₂ := sheafEtaleFunctorConstIso (e₁ ≪≫ e₂)
  let g₁ := sheafEtaleFunctorGmIso e₁
  let g₂ := sheafEtaleFunctorGmIso e₂
  let g₁₂ := sheafEtaleFunctorGmIso (e₁ ≪≫ e₂)
  let τ := sheafEtaleFunctorTransIso e₁ e₂
  change (Abelian.Ext.mk₀ c₁₂.inv).comp
    ((x.mapExactFunctor F₁₂).comp (Abelian.Ext.mk₀ g₁₂.hom) (add_zero 2)) (zero_add 2) =
    (Abelian.Ext.mk₀ c₁.inv).comp
      ((((Abelian.Ext.mk₀ c₂.inv).comp
        ((x.mapExactFunctor F₂).comp (Abelian.Ext.mk₀ g₂.hom) (add_zero 2)) (zero_add 2)).mapExactFunctor F₁).comp
        (Abelian.Ext.mk₀ g₁.hom) (add_zero 2)) (zero_add 2)
  have hgm : g₁₂.hom = τ.hom.app (gmSheaf Y) ≫ F₁.map g₂.hom ≫ g₁.hom := by
    ext U u
    dsimp [g₁₂, g₂, g₁, τ, F₁, sheafEtaleFunctorGmIso, sheafEtaleFunctorTransIso,
      sheafIsoOfPresheafIso, sheafEtaleFunctor, gmSheaf, gmPresheaf, etaleStructurePresheaf,
      unitsAddCommGrp, etaleTransIsoObj]
    change u = (Units.map (Scheme.Γ.map (𝟙 U.unop.left).op).hom.toMonoidHom).toAdditive u
    rw [op_id, Scheme.Γ.map_id]; rfl
  have hconst_iso : c₁₂ = τ.app C ≪≫ F₁.mapIso c₂ ≪≫ c₁ :=
    Iso.ext (sheafEtaleFunctorConstIso_trans e₁ e₂)
  have hconst_inv : c₁₂.inv = c₁.inv ≫ F₁.map c₂.inv ≫ τ.inv.app C :=
    congrArg Iso.inv hconst_iso
  rw [hgm, hconst_inv]
  have hnat := Abelian.Ext.mapExactFunctor_comp_mk₀_natTransApp x τ.hom
  have h1 : (Abelian.Ext.mk₀ (τ.inv.app C)).comp
      ((x.mapExactFunctor F₁₂).comp (Abelian.Ext.mk₀ (τ.hom.app (gmSheaf Y))) (add_zero 2)) (zero_add 2) =
      x.mapExactFunctor (F₂ ⋙ F₁) := by
    rw [hnat, ← Abelian.Ext.comp_assoc _ _ _ (zero_add 0) (zero_add 2) (zero_add 2),
      Abelian.Ext.mk₀_comp_mk₀, Iso.inv_hom_id_app]
    exact Abelian.Ext.mk₀_id_comp _
  have hR : ((Abelian.Ext.mk₀ c₂.inv).comp
      ((x.mapExactFunctor F₂).comp (Abelian.Ext.mk₀ g₂.hom) (add_zero 2)) (zero_add 2)).mapExactFunctor F₁ =
      (Abelian.Ext.mk₀ (F₁.map c₂.inv)).comp
        (((x.mapExactFunctor (F₂ ⋙ F₁)).comp (Abelian.Ext.mk₀ (F₁.map g₂.hom)) (add_zero 2))) (zero_add 2) := by
    rw [Abelian.Ext.mapExactFunctor_comp, Abelian.Ext.mapExactFunctor_comp,
      Abelian.Ext.mapExactFunctor_mk₀, Abelian.Ext.mapExactFunctor_mk₀,
      ← Abelian.Ext.comp_mapExactFunctor]
  rw [hR, ← h1]
  rw [← Abelian.Ext.mk₀_comp_mk₀, ← Abelian.Ext.mk₀_comp_mk₀,
    ← Abelian.Ext.mk₀_comp_mk₀, ← Abelian.Ext.mk₀_comp_mk₀]
  exact ext_comp6 (Abelian.Ext.mk₀ c₁.inv) (Abelian.Ext.mk₀ (F₁.map c₂.inv))
    (Abelian.Ext.mk₀ (τ.inv.app C)) (x.mapExactFunctor F₁₂)
    (Abelian.Ext.mk₀ (τ.hom.app (gmSheaf Y))) (Abelian.Ext.mk₀ (F₁.map g₂.hom))
    (Abelian.Ext.mk₀ g₁.hom)

lemma galoisAutFiber_one (K : Type) [Field K] {X : Scheme.{0}}
    (hom : X ⟶ Spec (CommRingCat.of K)) :
    galoisAutFiber K hom 1 = Iso.refl (geometricFiber K hom) := by
  ext1
  apply Limits.pullback.hom_ext
  · simp [galoisAutFiber]
  · simp only [galoisAutFiber, Limits.pullback.map, Limits.pullback.lift_snd, Iso.refl_hom,
      Category.id_comp]
    have h1 : CommRingCat.ofHom (1 : AlgebraicClosure K ≃ₐ[K] AlgebraicClosure K).toRingHom = 𝟙 _ := rfl
    rw [h1, Spec.map_id, Category.comp_id]

lemma galoisAutFiber_mul (K : Type) [Field K] {X : Scheme.{0}}
    (hom : X ⟶ Spec (CommRingCat.of K))
    (σ τ : AlgebraicClosure K ≃ₐ[K] AlgebraicClosure K) :
    galoisAutFiber K hom (σ * τ) = galoisAutFiber K hom σ ≪≫ galoisAutFiber K hom τ := by
  ext1
  apply Limits.pullback.hom_ext
  · simp [galoisAutFiber]
  · simp only [galoisAutFiber, Iso.trans_hom, Limits.pullback.map, Limits.pullback.lift_snd,
      Category.assoc, Limits.pullback.lift_snd_assoc, ← Spec.map_comp]
    rfl

/-- `galoisBrauerAct` is a genuine covariant group action of `Gal(K̄/K)` on `Br(X_{K̄})`:
`1` acts as the identity. -/
theorem galoisBrauerAct_one (K : Type) [Field K] {X : Scheme.{0}}
    (hom : X ⟶ Spec (CommRingCat.of K)) :
    galoisBrauerAct K hom 1 = AddMonoidHom.id _ := by
  rw [galoisBrauerAct, galoisAutFiber_one, brauerMapOfSchemeIso_refl]

/-- `galoisBrauerAct` is a genuine covariant group action of `Gal(K̄/K)` on `Br(X_{K̄})`:
`(σ * τ) • x = σ • (τ • x)`. -/
theorem galoisBrauerAct_mul (K : Type) [Field K] {X : Scheme.{0}}
    (hom : X ⟶ Spec (CommRingCat.of K))
    (σ τ : AlgebraicClosure K ≃ₐ[K] AlgebraicClosure K) :
    galoisBrauerAct K hom (σ * τ) =
      (galoisBrauerAct K hom σ).comp (galoisBrauerAct K hom τ) := by
  rw [galoisBrauerAct, galoisAutFiber_mul, brauerMapOfSchemeIso_trans]
  rfl

/-- Canonical `DistribMulAction` of `Gal(K̄/K)` on the geometric cohomological Brauer group
`Br(X_{K̄}) = H²((X_{K̄})_ét, 𝔾ₘ)`. -/
@[instance_reducible]
def instDistribMulActionGaloisBrauer (K : Type) [Field K] {X : Scheme.{0}}
    (hom : X ⟶ Spec (CommRingCat.of K)) :
    DistribMulAction (AlgebraicClosure K ≃ₐ[K] AlgebraicClosure K)
      (CohomologicalBrauerGroup (geometricFiber K hom)) where
  smul σ x := galoisBrauerAct K hom σ x
  one_smul x := congrArg (fun f : _ →+ _ => f x) (galoisBrauerAct_one K hom)
  mul_smul σ τ x := congrArg (fun f : _ →+ _ => f x) (galoisBrauerAct_mul K hom σ τ)
  smul_zero σ := map_zero (galoisBrauerAct K hom σ)
  smul_add σ x y := map_add (galoisBrauerAct K hom σ) x y

/-! ## 3. Regular integral schemes proper and flat over `Spec ℤ` -/

/-- A local ring `R` is **regular** if it is Noetherian and its Zariski cotangent space
`𝔪 / 𝔪²` has dimension over the residue field equal to the Krull dimension of `R`
(Matsumura; Stacks Tag 00NU). -/
def IsRegularLocalRing (R : Type*) [CommRing R] [IsLocalRing R] : Prop :=
  IsNoetherianRing R ∧
    (Module.finrank (IsLocalRing.ResidueField R) (IsLocalRing.CotangentSpace R) : WithBot ℕ∞) =
      ringKrullDim R

/-- A scheme `X` is **regular** if every local ring `𝒪_{X, x}` is a regular local ring. -/
def IsRegularScheme (X : Scheme.{0}) : Prop :=
  ∀ x : X, IsRegularLocalRing (X.presheaf.stalk x)

/-- A regular integral scheme `𝒳` proper and flat over `Spec ℤ` (Theorem 1.2). -/
structure RegularIntegralProperFlatOverZ where
  carrier : Scheme.{0}
  isIntegral : IsIntegral carrier
  isRegular : IsRegularScheme carrier
  hom : carrier ⟶ Spec (CommRingCat.of ℤ)
  isProper : IsProper hom
  isFlat : Flat hom

/-- Every local PID is a regular local ring (field: dim 0, cotangent 0; DVR: dim 1, cotangent 1). -/
theorem isRegularLocalRing_of_isPrincipalIdealRing (R : Type*) [CommRing R] [IsDomain R]
    [IsLocalRing R] [IsPrincipalIdealRing R] : IsRegularLocalRing R := by
  refine ⟨inferInstance, ?_⟩
  by_cases hbot : IsLocalRing.maximalIdeal R = ⊥
  · have hfield : IsField R := by
      refine ⟨⟨0, 1, zero_ne_one⟩, mul_comm, fun {a} ha => ?_⟩
      have hna : a ∉ IsLocalRing.maximalIdeal R := by rw [hbot]; exact ha
      exact (IsLocalRing.notMem_maximalIdeal.mp hna).exists_right_inv
    have hdim : ringKrullDim R = 0 := ringKrullDim_eq_zero_of_isField hfield
    have hsub : Subsingleton (IsLocalRing.CotangentSpace R) := by
      have : Subsingleton (IsLocalRing.maximalIdeal R) := by rw [hbot]; infer_instance
      exact Function.Surjective.subsingleton (Ideal.toCotangent_surjective _)
    rw [hdim, Module.finrank_zero_of_subsingleton]
    rfl
  · have hnf : ¬ IsField R := by
      intro hfield
      apply hbot
      rw [eq_bot_iff]
      intro x hx
      by_contra hx0
      rcases hfield.mul_inv_cancel hx0 with ⟨y, hy⟩
      exact IsLocalRing.notMem_maximalIdeal.mpr (isUnit_iff_exists_inv.mpr ⟨y, hy⟩) hx
    have hdim : ringKrullDim R = 1 := IsPrincipalIdealRing.ringKrullDim_eq_one R hnf
    rw [hdim]
    obtain ⟨π, hπ⟩ := IsPrincipalIdealRing.principal (IsLocalRing.maximalIdeal R)
    have hπ_mem : π ∈ IsLocalRing.maximalIdeal R := by rw [hπ]; exact Ideal.subset_span rfl
    have hπ_ne : π ≠ 0 := by
      intro h0; subst h0; apply hbot; rw [hπ]; simp
    have hv_ne : Ideal.toCotangent (IsLocalRing.maximalIdeal R) ⟨π, hπ_mem⟩ ≠ 0 := by
      intro h0
      rw [Ideal.toCotangent_eq_zero] at h0
      have hsq : IsLocalRing.maximalIdeal R ^ 2 = Ideal.span {π ^ 2} := by
        rw [hπ, Ideal.span_singleton_pow]
      rw [hsq, Ideal.mem_span_singleton] at h0
      rcases h0 with ⟨a, ha⟩
      have h1 : 1 = π * a := mul_left_cancel₀ hπ_ne (by linear_combination ha)
      exact IsLocalRing.notMem_maximalIdeal.mpr (isUnit_iff_exists_inv.mpr ⟨a, h1.symm⟩) hπ_mem
    have hspan : Submodule.span (IsLocalRing.ResidueField R)
        {Ideal.toCotangent (IsLocalRing.maximalIdeal R) ⟨π, hπ_mem⟩} = ⊤ := by
      rw [eq_top_iff]
      intro y _
      obtain ⟨⟨x, hx⟩, rfl⟩ := Ideal.toCotangent_surjective _ y
      rw [hπ, Ideal.mem_span_singleton] at hx
      rcases hx with ⟨r, rfl⟩
      have heq : Ideal.toCotangent (IsLocalRing.maximalIdeal R)
            ⟨π * r, by rw [hπ]; exact Ideal.mem_span_singleton.mpr ⟨r, rfl⟩⟩ =
          IsLocalRing.residue R r • Ideal.toCotangent (IsLocalRing.maximalIdeal R) ⟨π, hπ_mem⟩ := by
        rw [show (⟨π * r, _⟩ : IsLocalRing.maximalIdeal R) = r • ⟨π, hπ_mem⟩ by ext; simp [mul_comm]]
        exact (Ideal.toCotangent (IsLocalRing.maximalIdeal R)).map_smul r ⟨π, hπ_mem⟩
      rw [heq]
      exact Submodule.smul_mem _ _ (Submodule.subset_span rfl)
    have hfin : Module.finrank (IsLocalRing.ResidueField R) (IsLocalRing.CotangentSpace R) = 1 := by
      rw [← finrank_top, ← hspan, finrank_span_singleton hv_ne]
    rw [hfin]
    rfl

/-- Concrete witness: `Spec ℤ` is a regular integral scheme proper and flat over `Spec ℤ`. -/
def witnessSpecZRegularIntegralProperFlat : RegularIntegralProperFlatOverZ where
  carrier := Spec (CommRingCat.of ℤ)
  isIntegral := inferInstance
  isRegular := fun x => by
    have : x.asIdeal.IsPrime := x.isPrime
    let eRing := (StructureSheaf.stalkIso ℤ x).toRingEquiv
    have : IsPrincipalIdealRing (Localization.AtPrime x.asIdeal) := by
      constructor
      intro I
      obtain ⟨a, ha⟩ := IsPrincipalIdealRing.principal
        (I.comap (algebraMap ℤ (Localization.AtPrime x.asIdeal)))
      refine ⟨algebraMap ℤ _ a, ?_⟩
      have hmap := IsLocalization.map_under x.asIdeal.primeCompl (Localization.AtPrime x.asIdeal) I
      change Ideal.map (algebraMap ℤ (Localization.AtPrime x.asIdeal))
          (Ideal.comap (algebraMap ℤ (Localization.AtPrime x.asIdeal)) I) = I at hmap
      rw [ha, Ideal.map_span, Set.image_singleton] at hmap
      exact hmap.symm
    have : IsDomain ((Spec (CommRingCat.of ℤ)).presheaf.stalk x) :=
      eRing.symm.toMulEquiv.isDomain (Localization.AtPrime x.asIdeal)
    have : IsPrincipalIdealRing ((Spec (CommRingCat.of ℤ)).presheaf.stalk x) :=
      IsPrincipalIdealRing.of_surjective eRing.toRingHom eRing.surjective
    exact isRegularLocalRing_of_isPrincipalIdealRing _
  hom := 𝟙 _
  isProper := inferInstance
  isFlat := inferInstance

end P202Foundations
