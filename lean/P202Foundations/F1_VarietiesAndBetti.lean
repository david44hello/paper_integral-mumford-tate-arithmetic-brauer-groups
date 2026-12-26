-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import Mathlib.Algebra.Category.ModuleCat.Abelian
public import Mathlib.Algebra.Category.ModuleCat.Basic
public import Mathlib.Algebra.Homology.HomologicalComplex
public import Mathlib.Algebra.Homology.ShortComplex.HomologicalComplex
public import Mathlib.AlgebraicGeometry.Morphisms.ClosedImmersion
public import Mathlib.AlgebraicGeometry.Morphisms.Smooth
public import Mathlib.AlgebraicGeometry.ProjectiveSpectrum.Basic
public import Mathlib.AlgebraicGeometry.ProjectiveSpectrum.Proper
public import Mathlib.AlgebraicGeometry.ProjectiveSpectrum.Scheme
public import Mathlib.AlgebraicGeometry.Scheme
public import Mathlib.AlgebraicTopology.SingularHomology.Basic
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.FieldTheory.IntermediateField.Adjoin.Defs
public import Mathlib.GroupTheory.Torsion
public import Mathlib.RingTheory.MvPolynomial.Homogeneous

@[expose] public noncomputable section

/-!
# F1: Smooth Projective Varieties over Finitely Generated Subfields of `ℂ`, Complex Points, and Betti Cohomology

Honest mathematical definitions matching the setup of version 2 of the paper (Section 1):
- `FinitelyGeneratedSubfieldC`: a finitely generated subfield `K ⊂ ℂ`.
- `ProjectiveSpaceScheme K N`: projective `N`-space `ℙ^N_K = Proj K[x₀, …, x_N]` as a Mathlib `Scheme`,
  with its canonical structure morphism `projStructureMap K N : ℙ^N_K ⟶ Spec K` via `Proj.toSpecZero`.
- `SmoothProjectiveVariety K`: a smooth `K`-scheme `X ⟶ Spec K` admitting a closed immersion into
  `ProjectiveSpaceScheme K N` over `Spec K`.
- `ComplexPoints K X hom`: the set of `ℂ`-points `X(ℂ)` equipped with the genuine complex-analytic
  topology (coarsest topology making every Zariski open `U(ℂ)` open and every regular function
  `s ∈ Γ(X, U)` continuous into `ℂ`).
- `SingularCohomology R Y j`: genuine singular cohomology `H^j(Y; R)` obtained by dualizing
  Mathlib's `AlgebraicTopology.singularChainComplexFunctor`.
- `BettiLattice X j` and `JointBettiLattice`: integral singular cohomology modulo torsion.
- Concrete compiled witness: `K = ℚ`, `X = Spec ℚ`, `X(ℂ)` is a 1-point space (`Unique`).
-/

open CategoryTheory Limits AlgebraicGeometry Opposite

attribute [local instance] MvPolynomial.gradedAlgebra

namespace P202Foundations

/-! ## 1. Finitely generated subfields of `ℂ` -/

/-- A finitely generated subfield `K ⊂ ℂ` (Section 1). -/
structure FinitelyGeneratedSubfieldC where
  K : IntermediateField ℚ ℂ
  fg : IntermediateField.FG K

/-- Concrete witness: `ℚ ⊂ ℂ` is finitely generated (by the empty set). -/
def ratSubfieldC : FinitelyGeneratedSubfieldC where
  K := ⊥
  fg := ⟨∅, by simp⟩

/-! ## 2. Projective space and smooth projective varieties over `K` -/

/-- Projective `N`-space `ℙ^N_K = Proj(K[x₀, …, x_N])` as a Mathlib `Scheme`. -/
abbrev ProjectiveSpaceScheme (K : Type) [Field K] (N : ℕ) : Scheme.{0} :=
  AlgebraicGeometry.Proj (MvPolynomial.homogeneousSubmodule (Fin (N + 1)) K)

/-- The canonical ring homomorphism from `K` to the degree-0 subring of `K[x₀, …, x_N]`. -/
def fieldToDegZero (K : Type) [Field K] (N : ℕ) :
    K →+* (MvPolynomial.homogeneousSubmodule (Fin (N + 1)) K 0) where
  toFun c := ⟨MvPolynomial.C c, MvPolynomial.isHomogeneous_C _ c⟩
  map_one' := Subtype.ext (map_one _)
  map_mul' a b := Subtype.ext (map_mul _ a b)
  map_zero' := Subtype.ext (map_zero _)
  map_add' a b := Subtype.ext (map_add _ a b)

/-- The canonical structure morphism `ℙ^N_K ⟶ Spec K` factoring through `Proj.toSpecZero`. -/
def projStructureMap (K : Type) [Field K] (N : ℕ) :
    ProjectiveSpaceScheme K N ⟶ Spec (CommRingCat.of K) :=
  Proj.toSpecZero (MvPolynomial.homogeneousSubmodule (Fin (N + 1)) K) ≫
    Spec.map (CommRingCat.ofHom (fieldToDegZero K N))

/-- A `K`-scheme morphism `hom : X ⟶ Spec K` is projective if it admits a closed immersion into
some projective space `ℙ^N_K` over `Spec K`. -/
def IsProjectiveOverField (K : Type) [Field K] {X : Scheme.{0}}
    (hom : X ⟶ Spec (CommRingCat.of K)) : Prop :=
  ∃ (N : ℕ) (ι : X ⟶ ProjectiveSpaceScheme K N),
    IsClosedImmersion ι ∧ ι ≫ projStructureMap K N = hom

/-- A smooth projective variety over a subfield `K ⊂ ℂ` (Section 1). -/
structure SmoothProjectiveVariety (K : IntermediateField ℚ ℂ) where
  carrier : Scheme.{0}
  hom : carrier ⟶ Spec (CommRingCat.of K)
  smooth : Smooth hom
  projective : IsProjectiveOverField K hom

/-! ## 3. Complex points `X(ℂ)` with the genuine complex-analytic topology -/

/-- The unique point of `Spec ℂ`. -/
def specComplexPt : Spec (CommRingCat.of ℂ) :=
  ⟨⊥, Ideal.isPrime_bot⟩

/-- The set of `ℂ`-points `X(ℂ)` of a scheme `X` over a subfield `K ⊂ ℂ`. -/
def ComplexPoints (K : IntermediateField ℚ ℂ) (X : Scheme.{0})
    (hom : X ⟶ Spec (CommRingCat.of K)) : Type :=
  { p : Spec (CommRingCat.of ℂ) ⟶ X // p ≫ hom = Spec.map (CommRingCat.ofHom K.val) }

/-- If a `ℂ`-point `p` lands in a Zariski open `U ⊆ X`, then its preimage `p⁻¹(U)` is all of `Spec ℂ`. -/
lemma preimage_eq_top_of_mem_open {K : IntermediateField ℚ ℂ} {X : Scheme.{0}}
    {hom : X ⟶ Spec (CommRingCat.of K)} {U : X.Opens} {p : ComplexPoints K X hom}
    (hp : p.1.base specComplexPt ∈ U) : p.1 ⁻¹ᵁ U = ⊤ := by
  ext x
  have hx : x = specComplexPt := Subsingleton.elim x specComplexPt
  subst hx
  exact ⟨fun _ => trivial, fun _ => hp⟩

/-- Evaluate a regular function `s ∈ Γ(X, U)` at a complex point `p ∈ U(ℂ)` to obtain a complex number. -/
def evalSectionAtComplexPoint {K : IntermediateField ℚ ℂ} {X : Scheme.{0}}
    {hom : X ⟶ Spec (CommRingCat.of K)} (U : X.Opens) (s : Γ(X, U))
    (p : ComplexPoints K X hom) (hp : p.1.base specComplexPt ∈ U) : ℂ :=
  (Scheme.ΓSpecIso (CommRingCat.of ℂ)).hom
    ((Spec (CommRingCat.of ℂ)).presheaf.map (eqToHom (preimage_eq_top_of_mem_open hp).symm).op
      (p.1.app U s))

/-- The **complex-analytic topology** on `X(ℂ)`: generated by `{ p ∈ U(ℂ) | s(p) ∈ V }` for all
Zariski opens `U ⊆ X`, regular functions `s ∈ Γ(X, U)`, and open subsets `V ⊆ ℂ`. -/
instance analyticTopology (K : IntermediateField ℚ ℂ) (X : Scheme.{0})
    (hom : X ⟶ Spec (CommRingCat.of K)) :
    TopologicalSpace (ComplexPoints K X hom) :=
  TopologicalSpace.generateFrom
    { S | ∃ (U : X.Opens) (s : Γ(X, U)) (V : Set ℂ), IsOpen V ∧
        S = { p : ComplexPoints K X hom |
          ∃ hp : p.1.base specComplexPt ∈ U, evalSectionAtComplexPoint U s p hp ∈ V } }

/-! ## 4. Singular cohomology and Betti lattices -/

/-- The singular chain complex `C_•(Y; R)` of a topological space `Y` with coefficients in `R`. -/
abbrev SingularChainComplex (R : Type) [CommRing R] (Y : TopCat.{0}) :
    ChainComplex (ModuleCat.{0} R) ℕ :=
  ((AlgebraicTopology.singularChainComplexFunctor (ModuleCat.{0} R)).obj (ModuleCat.of R R)).obj Y

/-- The singular cochain complex `C^•(Y; R) = Hom_R(C_•(Y; R), R)` with coboundary
`δ(φ) = φ ∘ ∂`. -/
def SingularCochainComplex (R : Type) [CommRing R] (Y : TopCat.{0}) :
    CochainComplex (ModuleCat.{0} R) ℕ where
  X n := ModuleCat.of R ((SingularChainComplex R Y).X n →ₗ[R] R)
  d i j := ModuleCat.ofHom (LinearMap.dualMap ((SingularChainComplex R Y).d j i).hom)
  shape i j h := by
    ext φ x
    simp only [ModuleCat.hom_ofHom, LinearMap.dualMap_apply, ModuleCat.hom_zero,
      LinearMap.zero_apply]
    have h0 : (SingularChainComplex R Y).d j i = 0 :=
      (SingularChainComplex R Y).shape j i (by simpa [ComplexShape.up_Rel, ComplexShape.down_Rel] using h)
    simp [h0]
  d_comp_d' i j k hij hjk := by
    ext φ x
    simp only [ModuleCat.hom_comp, ModuleCat.hom_ofHom, LinearMap.comp_apply,
      LinearMap.dualMap_apply, ModuleCat.hom_zero, LinearMap.zero_apply]
    have hcomp := (SingularChainComplex R Y).d_comp_d k j i
    have h0 : ((SingularChainComplex R Y).d j i).hom (((SingularChainComplex R Y).d k j).hom x) = 0 := by
      change (((SingularChainComplex R Y).d k j ≫ (SingularChainComplex R Y).d j i).hom x) = 0
      rw [hcomp]
      rfl
    simp [h0]

/-- Singular cohomology `H^j(Y; R) := H^j(C^•(Y; R))` of a topological space `Y` in degree `j`. -/
abbrev SingularCohomology (R : Type) [CommRing R] (Y : TopCat.{0}) (j : ℕ) : ModuleCat.{0} R :=
  (SingularCochainComplex R Y).homology j

/-- Rational singular cohomology `H^j(X(ℂ), ℚ)` of a smooth projective variety `X / K`. -/
abbrev RationalBettiCohomology {K : IntermediateField ℚ ℂ} (X : SmoothProjectiveVariety K) (j : ℕ) :
    ModuleCat.{0} ℚ :=
  SingularCohomology ℚ (TopCat.of (ComplexPoints K X.carrier X.hom)) j

/-- Integral singular cohomology `H^j(X(ℂ), ℤ)` of a smooth projective variety `X / K`. -/
abbrev IntegralBettiCohomology {K : IntermediateField ℚ ℂ} (X : SmoothProjectiveVariety K) (j : ℕ) :
    ModuleCat.{0} ℤ :=
  SingularCohomology ℤ (TopCat.of (ComplexPoints K X.carrier X.hom)) j

/-- Integral Betti lattice `H^j(X(ℂ), ℤ) / tors` (Section 1). -/
abbrev BettiLattice {K : IntermediateField ℚ ℂ} (X : SmoothProjectiveVariety K) (j : ℕ) : Type :=
  (IntegralBettiCohomology X j) ⧸ (AddCommGroup.torsion (IntegralBettiCohomology X j))

/-- Joint rational singular cohomology `V = ⨁_i H^{j_i}(X_i(ℂ), ℚ)` for a finite list of
smooth projective varieties and degrees (Section 1). -/
abbrev JointRationalCohomology {K : IntermediateField ℚ ℂ} {m : ℕ}
    (list : Fin m → SmoothProjectiveVariety K × ℕ) : Type :=
  ∀ i : Fin m, RationalBettiCohomology (list i).1 (list i).2

/-- Joint integral Betti lattice `Λ = ⨁_i (H^{j_i}(X_i(ℂ), ℤ) / tors)` (Section 1). -/
abbrev JointBettiLattice {K : IntermediateField ℚ ℂ} {m : ℕ}
    (list : Fin m → SmoothProjectiveVariety K × ℕ) : Type :=
  ∀ i : Fin m, BettiLattice (list i).1 (list i).2

/-! ## 5. Concrete compiled witness: `Spec ℚ` over `ℚ ⊂ ℂ` -/

/-- For any field `K`, `Spec K` is projective over `Spec K` via the isomorphism
`Spec K ≅ Proj K[x₀] = ℙ^0_K`. -/
theorem isProjectiveOverField_spec_id (K : Type) [Field K] :
    IsProjectiveOverField K (𝟙 (Spec (CommRingCat.of K))) := by
  let 𝒜 := MvPolynomial.homogeneousSubmodule (Fin 1) K
  let f : MvPolynomial (Fin 1) K := MvPolynomial.X 0
  have hf : f ∈ 𝒜 1 := MvPolynomial.isHomogeneous_X K 0
  have h1 : 0 < 1 := Nat.zero_lt_one
  have hbasic : Proj.basicOpen 𝒜 f = ⊤ := by
    ext x
    change f ∉ x.asHomogeneousIdeal ↔ True
    rw [iff_true]
    intro hf_mem
    apply x.not_irrelevant_le
    intro g hg
    have hg0 : g.coeff 0 = 0 := by
      have hdecomp : GradedRing.proj 𝒜 0 g = 0 := (HomogeneousIdeal.mem_irrelevant_iff 𝒜 g).mp hg
      have hsub : GradedRing.proj 𝒜 0 (g - MvPolynomial.C (g.coeff 0)) = 0 := by
        have hdecomp_mon : ∀ (m : Fin 1 →₀ ℕ) (c : K), m ≠ 0 →
            GradedRing.proj 𝒜 0 (MvPolynomial.monomial m c) = 0 := by
          intro m c hm
          have hhom : MvPolynomial.monomial m c ∈ 𝒜 (m 0) := by
            intro m' hm'
            rw [MvPolynomial.coeff_monomial] at hm'
            by_cases hmm' : m = m'
            · subst hmm'
              simp [Finsupp.weight_apply, Finsupp.sum_fintype]
            · simp [hmm'] at hm'
          have hpos : (0 : ℕ) ≠ m 0 := fun h0 => hm (Finsupp.ext fun i => by fin_cases i; exact h0.symm)
          change ((DirectSum.decompose 𝒜 (MvPolynomial.monomial m c) 0 : 𝒜 0) : MvPolynomial (Fin 1) K) = 0
          rw [DirectSum.decompose_of_mem 𝒜 hhom, DirectSum.of_eq_of_ne _ _ _ hpos]
          rfl
        have hsum : g - MvPolynomial.C (g.coeff 0) =
            ∑ m ∈ g.support.erase 0, MvPolynomial.monomial m (g.coeff m) := by
          by_cases h0 : (0 : Fin 1 →₀ ℕ) ∈ g.support
          · have hg_as := MvPolynomial.as_sum g
            rw [← Finset.add_sum_erase _ _ h0, MvPolynomial.monomial_zero'] at hg_as
            calc
              g - MvPolynomial.C (g.coeff 0)
                  = (MvPolynomial.C (g.coeff 0) + ∑ m ∈ g.support.erase 0, MvPolynomial.monomial m (g.coeff m)) -
                      MvPolynomial.C (g.coeff 0) := by nth_rw 1 [hg_as]
              _ = ∑ m ∈ g.support.erase 0, MvPolynomial.monomial m (g.coeff m) := by abel
          · have hc0 : g.coeff 0 = 0 := MvPolynomial.notMem_support_iff.mp h0
            rw [hc0, map_zero, sub_zero, Finset.erase_eq_of_notMem h0]
            exact MvPolynomial.as_sum g
        rw [hsum, map_sum]
        exact Finset.sum_eq_zero fun m hm => hdecomp_mon m (g.coeff m) (Finset.ne_of_mem_erase hm)
      have hC_zero : GradedRing.proj 𝒜 0 (MvPolynomial.C (g.coeff 0)) = 0 := by
        have heq : MvPolynomial.C (g.coeff 0) = g - (g - MvPolynomial.C (g.coeff 0)) := by abel
        rw [heq, map_sub, hdecomp, hsub, sub_self]
      have hC_mem : MvPolynomial.C (g.coeff 0) ∈ 𝒜 0 := MvPolynomial.isHomogeneous_C _ _
      have hproj_C : GradedRing.proj 𝒜 0 (MvPolynomial.C (g.coeff 0)) = MvPolynomial.C (g.coeff 0) :=
        DirectSum.decompose_of_mem_same 𝒜 hC_mem
      rw [hproj_C] at hC_zero
      exact MvPolynomial.C_injective _ _ (hC_zero.trans (map_zero _).symm)
    rw [MvPolynomial.as_sum g]
    refine Ideal.sum_mem _ fun m hm => ?_
    have hm_ne : m ≠ 0 := by
      intro h0; subst h0
      exact MvPolynomial.mem_support_iff.mp hm hg0
    have hm0 : 0 < m 0 := Nat.pos_of_ne_zero fun h => hm_ne (Finsupp.ext fun i => by fin_cases i; exact h)
    have hm_eq : m = Finsupp.single 0 1 + Finsupp.single 0 (m 0 - 1) :=
      Finsupp.ext fun i => by fin_cases i; simp; omega
    have hfac : MvPolynomial.monomial m (g.coeff m) =
        f * MvPolynomial.monomial (Finsupp.single 0 (m 0 - 1)) (g.coeff m) := by
      nth_rw 1 [hm_eq]
      rw [show f = MvPolynomial.monomial (Finsupp.single 0 1) (1 : K) from by
        simp [f, MvPolynomial.X], MvPolynomial.monomial_mul_monomial, one_mul]
    rw [hfac]
    exact x.asHomogeneousIdeal.toIdeal.mul_mem_right _ hf_mem
  let ψ : K →+* HomogeneousLocalization.Away 𝒜 f :=
    (HomogeneousLocalization.fromZeroRingHom 𝒜 _).comp (fieldToDegZero K 0)
  have hψ_bij : Function.Bijective ψ := by
    refine ⟨?_, ?_⟩
    · have : Nontrivial (HomogeneousLocalization.Away 𝒜 f) := by
        refine ⟨⟨1, 0, fun h10 => ?_⟩⟩
        have hval : (1 : HomogeneousLocalization.Away 𝒜 f).val = (0 : HomogeneousLocalization.Away 𝒜 f).val :=
          congrArg HomogeneousLocalization.val h10
        rw [HomogeneousLocalization.val_one, HomogeneousLocalization.val_zero] at hval
        have hmk : Localization.mk (1 : MvPolynomial (Fin 1) K) (1 : Submonoid.powers f) =
            Localization.mk 0 (1 : Submonoid.powers f) := by
          simpa [Localization.mk_one, Localization.mk_zero] using hval
        rw [Localization.mk_eq_mk_iff, Localization.r_iff_exists] at hmk
        rcases hmk with ⟨⟨c, hc⟩, hmul⟩
        rcases hc with ⟨k, rfl⟩
        have hfk : f ^ k = 0 := by simpa using hmul
        have hev := congrArg (MvPolynomial.eval (fun _ : Fin 1 => (1 : K))) hfk
        simp [f] at hev
      exact ψ.injective
    · intro z
      obtain ⟨⟨d, ⟨num, hnum⟩, ⟨den, hden⟩, hmem⟩, rfl⟩ :=
        HomogeneousLocalization.mk_surjective (𝒜 := 𝒜) (x := Submonoid.powers f) z
      rcases hmem with ⟨k, hk⟩
      have hk' : f ^ k = den := hk
      have hnum_eq : num = MvPolynomial.C (num.coeff (Finsupp.single 0 d)) * f ^ d := by
        ext m
        rw [show f ^ d = MvPolynomial.monomial (Finsupp.single 0 d) (1 : K) by
          simp [f, MvPolynomial.X_pow_eq_monomial]]
        rw [MvPolynomial.C_mul_monomial, mul_one, MvPolynomial.coeff_monomial]
        by_cases hm : Finsupp.single 0 d = m
        · subst hm; simp
        · rw [ite_eq_right_iff.mpr (fun h => absurd h hm)]
          by_contra hne
          have hd := hnum hne
          have hm0 : m 0 = d := by
            simpa [Finsupp.weight_apply, Finsupp.sum_fintype] using hd
          exact hm (Finsupp.ext fun i => by fin_cases i; simp [hm0])
      have hdk : k = d := by
        have hfk_hom : (f ^ k : MvPolynomial (Fin 1) K).IsHomogeneous k := by
          have := (MvPolynomial.isHomogeneous_X K (0 : Fin 1)).pow k
          simpa [f] using this
        have hfk_ne : (f ^ k : MvPolynomial (Fin 1) K) ≠ 0 := by
          intro h0
          have hev := congrArg (MvPolynomial.eval (fun _ : Fin 1 => (1 : K))) h0
          simp [f] at hev
        obtain ⟨m, hm⟩ := MvPolynomial.exists_coeff_ne_zero hfk_ne
        have h1' := hfk_hom hm
        have hden_fk : (f ^ k : MvPolynomial (Fin 1) K) ∈ 𝒜 d := by rw [hk']; exact hden
        have h2' := hden_fk hm
        exact h1'.symm.trans h2'
      subst hdk
      refine ⟨num.coeff (Finsupp.single 0 k), ?_⟩
      apply HomogeneousLocalization.val_injective
      change Localization.mk (MvPolynomial.C (num.coeff (Finsupp.single 0 k))) (1 : Submonoid.powers f) =
        Localization.mk num ⟨den, by rw [← hk']; exact Submonoid.pow_mem _ (Submonoid.mem_powers f) k⟩
      rw [Localization.mk_eq_mk_iff, Localization.r_iff_exists]
      refine ⟨1, ?_⟩
      change (1 : MvPolynomial (Fin 1) K) * (den * MvPolynomial.C (num.coeff (Finsupp.single 0 k))) =
        (1 : MvPolynomial (Fin 1) K) * (1 * num)
      rw [one_mul, one_mul, one_mul, ← hk', mul_comm]
      exact hnum_eq.symm
  let eRing : K ≃+* HomogeneousLocalization.Away 𝒜 f := RingEquiv.ofBijective ψ hψ_bij
  let ι : Spec (CommRingCat.of K) ⟶ ProjectiveSpaceScheme K 0 :=
    Spec.map (CommRingCat.ofHom eRing.symm.toRingHom) ≫ Proj.awayι 𝒜 f hf h1
  have hIso1 : IsIso (Spec.map (CommRingCat.ofHom eRing.symm.toRingHom)) := by
    refine ⟨Spec.map (CommRingCat.ofHom eRing.toRingHom), ?_, ?_⟩
    · rw [← Spec.map_comp]
      have h : CommRingCat.ofHom eRing.toRingHom ≫ CommRingCat.ofHom eRing.symm.toRingHom = 𝟙 _ :=
        CommRingCat.hom_ext (RingHom.ext fun x => eRing.symm_apply_apply x)
      rw [h, Spec.map_id]
    · rw [← Spec.map_comp]
      have h : CommRingCat.ofHom eRing.symm.toRingHom ≫ CommRingCat.ofHom eRing.toRingHom = 𝟙 _ :=
        CommRingCat.hom_ext (RingHom.ext fun x => eRing.apply_symm_apply x)
      rw [h, Spec.map_id]
  have hIso2 : IsIso (Proj.awayι 𝒜 f hf h1) := by
    rw [Proj.awayι]
    have hι : (Proj.basicOpen 𝒜 f).ι =
        (Scheme.isoOfEq (Proj 𝒜) hbasic).hom ≫ (Scheme.topIso (Proj 𝒜)).hom := by
      simp
    rw [hι]
    infer_instance
  have hIso_ι : IsIso ι := IsIso.comp_isIso
  refine ⟨0, ι, inferInstance, ?_⟩
  change Spec.map (CommRingCat.ofHom eRing.symm.toRingHom) ≫
      Proj.awayι 𝒜 f hf h1 ≫ projStructureMap K 0 = 𝟙 _
  rw [projStructureMap, ← Category.assoc (Proj.awayι 𝒜 f hf h1), Proj.awayι_toSpecZero,
    ← Spec.map_comp, ← Spec.map_comp]
  have hcomp : (CommRingCat.ofHom (fieldToDegZero K 0) ≫
      CommRingCat.ofHom (HomogeneousLocalization.fromZeroRingHom 𝒜 (Submonoid.powers f))) ≫
      CommRingCat.ofHom eRing.symm.toRingHom = 𝟙 (CommRingCat.of K) :=
    CommRingCat.hom_ext (RingHom.ext fun x => by
      change eRing.symm (ψ x) = x
      exact eRing.symm_apply_apply x)
  rw [hcomp, Spec.map_id]

/-- Concrete witness: `Spec ℚ` as a `SmoothProjectiveVariety` over `ℚ ⊂ ℂ`. -/
def witness_specQ_smoothProjectiveVariety : SmoothProjectiveVariety ratSubfieldC.K where
  carrier := Spec (CommRingCat.of ratSubfieldC.K)
  hom := 𝟙 _
  smooth := inferInstance
  projective := isProjectiveOverField_spec_id ratSubfieldC.K

/-- Witness: `Spec ℚ` has a unique complex point (`(Spec ℚ)(ℂ)` is a singleton). -/
theorem witness_specQ_complexPoints_nonempty_subsingleton :
    Nonempty (ComplexPoints ratSubfieldC.K witness_specQ_smoothProjectiveVariety.carrier
      witness_specQ_smoothProjectiveVariety.hom) ∧
    Subsingleton (ComplexPoints ratSubfieldC.K witness_specQ_smoothProjectiveVariety.carrier
      witness_specQ_smoothProjectiveVariety.hom) :=
  ⟨⟨⟨Spec.map (CommRingCat.ofHom ratSubfieldC.K.val), by simp [witness_specQ_smoothProjectiveVariety]⟩⟩,
   ⟨fun p q => Subtype.ext (by
     have hp : p.1 = Spec.map (CommRingCat.ofHom ratSubfieldC.K.val) := by
       simpa [witness_specQ_smoothProjectiveVariety] using p.2
     have hq : q.1 = Spec.map (CommRingCat.ofHom ratSubfieldC.K.val) := by
       simpa [witness_specQ_smoothProjectiveVariety] using q.2
     exact hp.trans hq.symm)⟩⟩

end P202Foundations
