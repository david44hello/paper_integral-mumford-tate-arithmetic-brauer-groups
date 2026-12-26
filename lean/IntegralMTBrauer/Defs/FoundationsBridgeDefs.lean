-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import P202Foundations
public import IntegralMTBrauer.Defs.CommonFieldAndModel
public import IntegralMTBrauer.Defs.ArithmeticSteinBase

@[expose] public noncomputable section

/-!
# Foundations Bridge Definitions: Foundational Objects → `IntegralMTBrauer` Proof Engine

Shared definition and interface layer (imports `P202Foundations`, `Defs/CommonFieldAndModel`,
and `Defs/ArithmeticSteinBase`, with zero imports from `Proofs/*`, `C97/*`, `Paper/Statements.lean`,
or `FoundationsBridge.lean`), suitable for direct import into `comparator/Challenge.lean`:
- `sharedRationalModelOfMT h`: constructs a `SharedRationalModel n` directly from the genuine
  Hopf-ideal Mumford–Tate group `P202Foundations.mumfordTateHopfIdeal h`, `mumfordTatePoints h ℂ`,
  and `mumfordTateIntPoints h ℓ`, **proving** both `hM_complex_iff_defEqs` and `hM_padic_iff_defEqs`
  with zero external assumptions.
- `CartierNullstellensatzMT h`: cited characteristic-0 reducedness (Cartier's theorem) +
  Hilbert's Nullstellensatz over `ℂ` for `mumfordTateHopfIdeal h`.
- `RealTheorem11Input K list real`: pins `Theorem11GaloisFieldExtensionInput real.rank` to the
  actual `FinitelyGeneratedSubfieldC` `K`, `SmoothProjectiveVariety` list `list`,
  `GeometricCohomologyRealization` `real`, `sharedRationalModelOfMT`, and `real.galoisRep`.
- `RealGeometricBrauerInput K X`: pins `GeometricBrauerInputC97` directly to
  `P202Foundations.CohomologicalBrauerGroup (geometricFiber K.K X.hom)` and its proved
  `DistribMulAction` `P202Foundations.instDistribMulActionGaloisBrauer`.
- `RealArithmeticBrauerInput X`: connects `ArithmeticBrauerSchemeInput` to
  `X : P202Foundations.RegularIntegralProperFlatOverZ` via carrier-type equalities for
  `CohomologicalBrauerGroup X.carrier` and `galoisBrauerInvariants K_Y.K Y_gen.hom`.
- `RealGaussFieldInput n p D`: pins `GaussFieldRationalSpecInput n p D` directly to
  `P202Foundations.unitGaussNorm` (`unitGaussNorm denomPoly = 1`).
-/

namespace IntegralMTBrauer

open P202Foundations

lemma evalGL_map_eq_evalMatInv {n : ℕ} {R S : Type*} [CommRing R] [CommRing S] [Algebra R S]
    (P : MvPolynomial (P202Foundations.MatInvVar n) R)
    (g : Matrix.GeneralLinearGroup (Fin n) S) :
    evalGL (MvPolynomial.map (algebraMap R S) P) g = P202Foundations.evalMatInv g P := by
  induction P using MvPolynomial.induction_on with
  | C r => simp [evalGL, evalMatInv, P202Foundations.evalMatInv]
  | add p q hp hq =>
    have h1 : evalGL (MvPolynomial.map (algebraMap R S) (p + q)) g =
        evalGL (MvPolynomial.map (algebraMap R S) p) g + evalGL (MvPolynomial.map (algebraMap R S) q) g := by
      simp [evalGL, evalMatInv, map_add]
    rw [h1, map_add, hp, hq]
  | mul_X p v hp =>
    rw [map_mul, evalGL, evalMatInv, map_mul, map_mul]
    change evalGL (MvPolynomial.map (algebraMap R S) p) g *
        evalGL (MvPolynomial.map (algebraMap R S) (MvPolynomial.X v)) g =
      P202Foundations.evalMatInv g p * P202Foundations.evalMatInv g (MvPolynomial.X v)
    rw [hp]
    congr 1
    cases v with
    | inl ij => rcases ij with ⟨i, j⟩; simp [evalGL, evalMatInv, P202Foundations.evalMatInv]
    | inr ij => rcases ij with ⟨i, j⟩; simp [evalGL, evalMatInv, P202Foundations.evalMatInv]

lemma padicGLToQℓ_eq_map {n ℓ : ℕ} [Fact ℓ.Prime]
    (g : Matrix.GeneralLinearGroup (Fin n) ℤ_[ℓ]) :
    padicGLToQℓ n ℓ g = Matrix.GeneralLinearGroup.map (algebraMap ℤ_[ℓ] ℚ_[ℓ]) g := by
  apply Units.ext
  apply Matrix.ext
  intro i j
  rfl

/-- Unconditional bridge from `P202Foundations.mumfordTateHopfIdeal h` to `SharedRationalModel n`,
proving both `hM_complex_iff_defEqs` and `hM_padic_iff_defEqs` directly from the Hopf-ideal
definition of `mumfordTatePoints` and `mumfordTateIntPoints`. -/
def sharedRationalModelOfMT {n : ℕ}
    (h : (ℂˣ × ℂˣ) →* Matrix.GeneralLinearGroup (Fin n) ℂ) :
    SharedRationalModel n where
  defEqs := (P202Foundations.mumfordTateHopfIdeal h : Set (P202Foundations.MatInvPoly n ℚ))
  M_complex := (P202Foundations.mumfordTatePoints h ℂ : Set (Matrix.GeneralLinearGroup (Fin n) ℂ))
  M_padic ℓ _ := P202Foundations.mumfordTateIntPoints h ℓ
  hM_complex_iff_defEqs g := by
    change (∀ P ∈ P202Foundations.mumfordTateHopfIdeal h, P202Foundations.evalMatInv g P = 0) ↔
      ∀ P ∈ P202Foundations.mumfordTateHopfIdeal h,
        evalGL (MvPolynomial.map (Rat.castHom ℂ) P) g = 0
    refine forall₂_congr fun P _ => ?_
    have hEq : Rat.castHom ℂ = algebraMap ℚ ℂ := RingHom.ext fun q => by simp
    rw [hEq, evalGL_map_eq_evalMatInv]
  hM_padic_iff_defEqs ℓ _ g := by
    change (∀ P ∈ P202Foundations.mumfordTateHopfIdeal h,
        P202Foundations.evalMatInv (Matrix.GeneralLinearGroup.map (algebraMap ℤ_[ℓ] ℚ_[ℓ]) g) P = 0) ↔
      ∀ P ∈ P202Foundations.mumfordTateHopfIdeal h,
        evalGL (MvPolynomial.map (Rat.castHom ℚ_[ℓ]) P) (padicGLToQℓ n ℓ g) = 0
    refine forall₂_congr fun P _ => ?_
    have hEq : Rat.castHom ℚ_[ℓ] = algebraMap ℚ ℚ_[ℓ] := RingHom.ext fun q => by simp
    rw [hEq, padicGLToQℓ_eq_map, evalGL_map_eq_evalMatInv]

/-- Cited characteristic-0 Cartier reducedness + Hilbert's Nullstellensatz over `ℂ` for the
Mumford–Tate Hopf ideal: any rational polynomial in `ℚ[X, Y]` vanishing on `MT(ℂ)` lies in
`mumfordTateHopfIdeal h`. -/
def CartierNullstellensatzMT {n : ℕ}
    (h : (ℂˣ × ℂˣ) →* Matrix.GeneralLinearGroup (Fin n) ℂ) : Prop :=
  ∀ P : P202Foundations.MatInvPoly n ℚ,
    (∀ g ∈ P202Foundations.mumfordTatePoints h ℂ, P202Foundations.evalMatInv g P = 0) →
    P ∈ P202Foundations.mumfordTateHopfIdeal h

/-- Bridge input for **Theorem 1.1 (`thm:main`, version 2)** pinned directly to the real
foundational objects `FinitelyGeneratedSubfieldC`, `SmoothProjectiveVariety`,
`GeometricCohomologyRealization`, `JointHodgeStructure`, `torusActionMatrix`, and
`mumfordTateHopfIdeal` / `mumfordTateIntPoints`. -/
structure RealTheorem11Input
    (K : P202Foundations.FinitelyGeneratedSubfieldC) {m : ℕ}
    (list : Fin m → P202Foundations.SmoothProjectiveVariety K.K × ℕ)
    (real : P202Foundations.GeometricCohomologyRealization K list) where
  core : Theorem11GaloisFieldExtensionInput real.rank
  hK_eq : core.K = K.K
  hKbar_eq : core.Kbar = AlgebraicClosure K.K
  hFieldK_eq : HEq core.instFieldK (inferInstance : Field K.K)
  hFieldKbar_eq : HEq core.instFieldKbar (inferInstance : Field (AlgebraicClosure K.K))
  hAlg_eq : HEq core.instAlgebraKKbar (inferInstance : Algebra K.K (AlgebraicClosure K.K))
  hModel_eq :
    core.specialRes.model =
      sharedRationalModelOfMT (P202Foundations.torusActionMatrix real.rationalBasis real.hodge.torusAction)
  hGaloisRep_eq :
    ∀ (ℓ : ℕ) [Fact ℓ.Prime],
      HEq (fun σ => projOffTate ℤ_[ℓ] (core.ρ_aug ℓ σ)) (fun σ => real.galoisRep ℓ σ)
  hCartierNullstellensatz :
    CartierNullstellensatzMT (P202Foundations.torusActionMatrix real.rationalBasis real.hodge.torusAction)

/-- Bridge input for **Theorem 1.2 (`thm:brauer`, geometric part, version 2)** pinned directly
to the real smooth projective variety `X` over `K : FinitelyGeneratedSubfieldC`, the real
cohomological Brauer group `CohomologicalBrauerGroup (geometricFiber K.K X.hom)`, and its proved
`Gal(K̄/K)`-action `instDistribMulActionGaloisBrauer`. -/
structure RealGeometricBrauerInput
    (K : P202Foundations.FinitelyGeneratedSubfieldC)
    (X : P202Foundations.SmoothProjectiveVariety K.K) where
  n : ℕ
  fg : FinitelyGeneratedSpecializationInputFromSharedModel n
  br : GeometricBrauerInputC97 n fg.specialRes.model.M_complex fg.GammaGeneric
  hBrGeom_eq :
    br.BrGeom = P202Foundations.CohomologicalBrauerGroup (P202Foundations.geometricFiber K.K X.hom)
  hAddGroup_eq :
    HEq br.instAddCommGroup
      (inferInstance : AddCommGroup
        (P202Foundations.CohomologicalBrauerGroup (P202Foundations.geometricFiber K.K X.hom)))
  hGalK_eq :
    br.GalK = (AlgebraicClosure K.K ≃ₐ[K.K] AlgebraicClosure K.K)
  hGroupGalK_eq :
    HEq br.instGroupGalK (inferInstance : Group (AlgebraicClosure K.K ≃ₐ[K.K] AlgebraicClosure K.K))
  hAction_eq :
    HEq br.instDistribMulActionK
      (P202Foundations.instDistribMulActionGaloisBrauer K.K X.hom)

/-- Bridge input for **Theorem 1.2 (`thm:brauer`, arithmetic part, version 2)** pinned directly
to a real regular integral scheme `X : RegularIntegralProperFlatOverZ` and its cohomological
Brauer group `CohomologicalBrauerGroup X.carrier`. -/
structure RealArithmeticBrauerInput (X : P202Foundations.RegularIntegralProperFlatOverZ) where
  K_Y : P202Foundations.FinitelyGeneratedSubfieldC
  Y_gen : P202Foundations.SmoothProjectiveVariety K_Y.K
  geomInp : RealGeometricBrauerInput K_Y Y_gen
  ar : ArithmeticBrauerSchemeInput
  hBrX_eq : ar.BrX = P202Foundations.CohomologicalBrauerGroup X.carrier
  hBrGeomInvY_eq :
    ar.BrGeomInvY = (P202Foundations.galoisBrauerInvariants K_Y.K Y_gen.hom : Type)

/-- Bridge input for **Lemma 3.1 (`lem:gauss`, version 2)** connecting
`GaussFieldRationalSpecInput` directly to `P202Foundations.unitGaussNorm` on a genuine
non-archimedean normed field `K₀` (`[NormedField K₀] [IsUltrametricDist K₀]`) via an isometric
ring isomorphism `eK₀ : K₀ ≃+* core.K₀`. -/
structure RealGaussFieldInput (n p : ℕ) [Fact p.Prime] (D : ℝ) where
  core : GaussFieldRationalSpecInput n p D
  K₀ : Type
  instNormedK₀ : NormedField K₀
  instUltraK₀ :
    letI := instNormedK₀
    IsUltrametricDist K₀
  eK₀ :
    letI := core.instFieldK₀
    letI := instNormedK₀
    K₀ ≃+* core.K₀
  hNorm_compat :
    letI := core.instFieldK₀
    letI := instNormedK₀
    ∀ x : K₀, ‖x‖ = (core.val₀.toAbsVal p) (eK₀ x)

end IntegralMTBrauer
