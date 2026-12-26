-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import IntegralMTBrauer.Defs.FoundationsBridgeDefs
import IntegralMTBrauer.Paper.Statements

@[expose] public noncomputable section

/-!
# Foundations Bridge Proofs: version 2 Main Theorems on Real Mathematical Objects

Proves **Theorem 1.1 (`thm:main`)**, **Theorem 1.2 (`thm:brauer`, both geometric and arithmetic
parts)**, and **Lemma 3.1 (`lem:gauss`)** of version 2 of the paper directly on the genuine
mathematical objects built in `P202Foundations`:
- `thm_1_1_on_foundations`: proves `P202Foundations.ThmMainGeometricConclusion K list real`
  (all 3 parts over one finite extension `K'/K` of `K : FinitelyGeneratedSubfieldC`,
  constructed internally as a finite Galois extension) by chaining
  `IntegralMTBrauer.thm_1_1_integral_mumford_tate_combined` onto
  `sharedRationalModelOfMT` and `CartierNullstellensatzMT`.
- `thm_1_2_1_on_foundations`: proves `P202Foundations.ThmBrauerGeometricConclusion K X`
  (`Finite (galoisBrauerInvariants K.K X.hom)`) directly on
  `CohomologicalBrauerGroup (geometricFiber K.K X.hom)` via
  `IntegralMTBrauer.thm_1_2_1_geometric_brauer_finiteness` and `instDistribMulActionGaloisBrauer`.
- `thm_1_2_2_on_foundations`: proves `P202Foundations.ThmBrauerArithmeticConclusion X`
  (`Finite (CohomologicalBrauerGroup X.carrier)`) directly on
  `X : RegularIntegralProperFlatOverZ` via
  `IntegralMTBrauer.thm_1_2_2_arithmetic_brauer_finiteness`.
- `lem_3_1_on_foundations`: transfers `unitGaussNorm = 1` for the denominator polynomial
  and exports the exponent, nilpotency class, and different bound `D ≤ 1 + (n - 1) / (p - 1)`
  from `RealGaussFieldInput` (shifted-Eisenstein Galois recovery is exported by
  `lem_3_1_gauss_different_bound`).
-/

namespace IntegralMTBrauer

open P202Foundations

/-- Bridge lemma: `IntegralMTBrauer.HasResidualEquationsAt (mumfordTatePoints h ℂ) H_ℓ D`
implies `P202Foundations.HasExactResidualEquations h H_ℓ D` under Cartier reducedness +
Hilbert's Nullstellensatz (`CartierNullstellensatzMT h`). -/
theorem hasExactResidualEquations_of_hasResidualEquationsAt {n ℓ : ℕ}
    (h : (ℂˣ × ℂˣ) →* Matrix.GeneralLinearGroup (Fin n) ℂ)
    (hCN : CartierNullstellensatzMT h)
    (H_ℓ : Subgroup (Matrix.GeneralLinearGroup (Fin n) (ZMod ℓ))) (D : ℕ)
    (hRes : HasResidualEquationsAt
      (P202Foundations.mumfordTatePoints h ℂ : Set (Matrix.GeneralLinearGroup (Fin n) ℂ)) H_ℓ D) :
    P202Foundations.HasExactResidualEquations h H_ℓ D := by
  intro f hf_deg
  have hEval_zmod : ∀ (g : Matrix.GeneralLinearGroup (Fin n) (ZMod ℓ)),
      P202Foundations.evalMatInv g f = evalGL f g := by
    intro g
    have hmap : MvPolynomial.map (algebraMap (ZMod ℓ) (ZMod ℓ)) f = f := by
      simpa using MvPolynomial.map_id f
    rw [← evalGL_map_eq_evalMatInv f g, hmap]
  have hIff := hRes f
  constructor
  · intro hf_van
    have hmem : f ∈ ResidualMatrixRelations H_ℓ D :=
      ⟨hf_deg, fun g hg => by rw [← hEval_zmod g]; exact hf_van g hg⟩
    rcases hIff.mp hmem with ⟨F, hF_rel, hF_red⟩
    refine ⟨F, ⟨hF_rel.1, ?_⟩, hF_red⟩
    apply hCN
    intro g hg
    have hcomp : MvPolynomial.map (Int.castRingHom ℂ) F =
        MvPolynomial.map (algebraMap ℚ ℂ) (MvPolynomial.map (Int.castRingHom ℚ) F) := by
      rw [MvPolynomial.map_map]
      congr 1
    have h0 := hF_rel.2 g hg
    rw [hcomp, evalGL_map_eq_evalMatInv] at h0
    exact h0
  · rintro ⟨F, hF_mt, rfl⟩ g hg
    rw [hEval_zmod g]
    have hF_rel : F ∈ IntegralMatrixRelations
        (P202Foundations.mumfordTatePoints h ℂ : Set (Matrix.GeneralLinearGroup (Fin n) ℂ)) D := by
      refine ⟨hF_mt.1, fun gC hgC => ?_⟩
      have hcomp : MvPolynomial.map (Int.castRingHom ℂ) F =
          MvPolynomial.map (algebraMap ℚ ℂ) (MvPolynomial.map (Int.castRingHom ℚ) F) := by
        rw [MvPolynomial.map_map]
        congr 1
      rw [hcomp, evalGL_map_eq_evalMatInv]
      exact hgC _ hF_mt.2
    exact (hIff.mpr ⟨F, hF_rel, rfl⟩).2 g hg

/-- **Theorem 1.1 (`thm:main`, version 2) on Real Mathematical Objects:**
For any finitely generated subfield `K ⊂ ℂ`, finite list of smooth projective varieties
`(X_i, j_i)` over `K`, and supplied geometric cohomology realization `real`, given
`RealTheorem11Input`, the full conclusion `P202Foundations.ThmMainGeometricConclusion K list real`
(uniform local index bounds `[M(ℤ_ℓ) : Γ_ℓ] ≤ B`, exact degree-`≤ D` residual equations, and
mod-`ℓ` semisimplicity over one finite extension `K'/K`, constructed internally as a finite
Galois extension) holds. -/
theorem thm_1_1_on_foundations
    (K : P202Foundations.FinitelyGeneratedSubfieldC) {m : ℕ}
    (list : Fin m → P202Foundations.SmoothProjectiveVariety K.K × ℕ)
    (real : P202Foundations.GeometricCohomologyRealization K list)
    (inp : RealTheorem11Input K list real) :
    P202Foundations.ThmMainGeometricConclusion K list real := by
  set h := P202Foundations.torusActionMatrix real.rationalBasis real.hodge.torusAction
  have hcomb := thm_1_1_integral_mumford_tate_combined inp.core
  rcases inp with ⟨core, hK_eq, hKbar_eq, hFieldK_eq, hFieldKbar_eq, hAlg_eq,
    hModel_eq, hGaloisRep_eq, hCN⟩
  -- Transport `core.K`, `core.Kbar`, and their instances to `K.K` and `AlgebraicClosure K.K`:
  cases core with
  | mk K_c instFK_c Kbar_c instFKbar_c instAlg_c instGal_c
       CompQ instGCQ instFCQ instTCQ instDCQ compQuot hcompQuot_cont
       ρ_aug M_aug_full M_aug_id hρ_aug_in_full compMap hcompMap_ker hcompMap_comm
       specialRes hM_aug_proj_le k instFk kbar instFkbar instAlgk k'
       Pi1 instGPi1 η_gen hη_gen_surj ι_s ρ_pi1 hρ_aug_factor
       ρ_special_raw pathMat hpath_transport hspecialRes_eq tor ss alg =>
    dsimp only at hK_eq hKbar_eq hFieldK_eq hFieldKbar_eq hAlg_eq hModel_eq hGaloisRep_eq hcomb
    subst hK_eq; subst hKbar_eq
    cases hFieldK_eq; cases hFieldKbar_eq; cases hAlg_eq
    rcases hcomb with ⟨K', _, hFinDim, _, ⟨B, hPart1, _⟩, ⟨hPart2, _⟩, ⟨L_ss, hPart3⟩, _, _⟩
    have hΓ_eq : ∀ (ℓ : ℕ) [Fact ℓ.Prime],
        ((real.galoisRep ℓ).comp K'.fixingSubgroup.subtype).range =
          restrictedProjImage ρ_aug K' ℓ := by
      intro ℓ _
      have hrep : (fun σ => projOffTate ℤ_[ℓ] (ρ_aug ℓ σ)) = (fun σ => real.galoisRep ℓ σ) :=
        eq_of_heq (hGaloisRep_eq ℓ)
      ext g
      simp only [MonoidHom.mem_range, MonoidHom.comp_apply, Subgroup.coe_subtype,
        restrictedProjImage, restrictedAugImage, Subgroup.mem_map]
      constructor
      · rintro ⟨⟨σ, hσ⟩, rfl⟩
        refine ⟨ρ_aug ℓ σ, ⟨σ, hσ, rfl⟩, ?_⟩
        exact congrFun hrep σ
      · rintro ⟨_, ⟨σ, hσ, rfl⟩, rfl⟩
        exact ⟨⟨σ, hσ⟩, (congrFun hrep σ).symm⟩
    refine ⟨K', hFinDim, ?_, ?_, ?_⟩
    · refine ⟨B, fun ℓ _ => ?_⟩
      dsimp only
      have h1 := hPart1 ℓ
      rw [hModel_eq] at h1
      rw [hΓ_eq ℓ]
      exact h1
    · intro D
      rcases hPart2 D with ⟨L_D, hLD⟩
      refine ⟨L_D, fun ℓ _ hℓ => ?_⟩
      dsimp only
      have h2 := hLD ℓ hℓ
      rw [hModel_eq] at h2
      rw [hΓ_eq ℓ]
      exact hasExactResidualEquations_of_hasResidualEquationsAt h hCN _ D h2
    · refine ⟨L_ss, fun ℓ _ hℓ => ?_⟩
      dsimp only
      have h3 := (hPart3 ℓ hℓ).2
      have hAlg : P202Foundations.residualMatrixSubalgebra
          (P202Foundations.reducedGaloisImage ((real.galoisRep ℓ).comp K'.fixingSubgroup.subtype).range) =
          matrixSpanSubalgebra (reducedImage (restrictedProjImage ρ_aug K' ℓ)) := by
        rw [hΓ_eq ℓ]; rfl
      rw [hAlg]
      exact h3

/-- **Theorem 1.2 (`thm:brauer`, geometric part, version 2) on Real Mathematical Objects:**
For any smooth projective variety `X` over a finitely generated subfield `K ⊂ ℂ`, given
`RealGeometricBrauerInput K X`, the Galois-invariant subgroup `Br(X_{K̄})^{Gal(K̄/K)}` of the
real cohomological Brauer group `H²((X_{K̄})_ét, 𝔾ₘ)` is finite. -/
theorem thm_1_2_1_on_foundations
    (K : P202Foundations.FinitelyGeneratedSubfieldC)
    (X : P202Foundations.SmoothProjectiveVariety K.K)
    (inp : RealGeometricBrauerInput K X) :
    P202Foundations.ThmBrauerGeometricConclusion K X := by
  have hfin := (thm_1_2_1_geometric_brauer_finiteness inp.fg inp.br).1
  rcases inp with ⟨n, fg, br, hBrGeom_eq, hAddGroup_eq, hGalK_eq, hGroupGalK_eq, hAction_eq⟩
  cases br with
  | mk BrGeom instAdd GalK instGalK instActK GalK' instGalK' instActK' resGal hres
       hTors transcRank L_Br P_quot S_sec hPS t_tate τ_tate hTate_dot hTate_eig
       W_transc hCompl hW_stable hLefschetz hKummer =>
    dsimp only at hBrGeom_eq hAddGroup_eq hGalK_eq hGroupGalK_eq hAction_eq hfin
    subst hBrGeom_eq; subst hGalK_eq
    cases hAddGroup_eq; cases hGroupGalK_eq; cases hAction_eq
    exact hfin

/-- **Theorem 1.2 (`thm:brauer`, arithmetic part, version 2) on Real Mathematical Objects:**
For every regular integral scheme `X` proper and flat over `Spec ℤ`, given
`RealArithmeticBrauerInput X`, its real cohomological Brauer group `H²(X_ét, 𝔾ₘ)` is finite. -/
theorem thm_1_2_2_on_foundations
    (X : P202Foundations.RegularIntegralProperFlatOverZ)
    (inp : RealArithmeticBrauerInput X) :
    P202Foundations.ThmBrauerArithmeticConclusion X := by
  have hGeomFin : P202Foundations.ThmBrauerGeometricConclusion inp.K_Y inp.Y_gen :=
    thm_1_2_1_on_foundations inp.K_Y inp.Y_gen inp.geomInp
  rcases inp with ⟨K_Y, Y_gen, geomInp, ar, hBrX_eq, hBrGeomInvY_eq⟩
  rcases geomInp with ⟨n, fg, br, hBrGeom_eq, hAddGroup_eq, hGalK_eq, hGroupGalK_eq, hAction_eq⟩
  cases br with
  | mk BrGeom instAdd GalK instGalK instActK GalK' instGalK' instActK' resGal hres
       hTors transcRank L_Br P_quot S_sec hPS t_tate τ_tate hTate_dot hTate_eig
       W_transc hCompl hW_stable hLefschetz hKummer =>
    dsimp only at hBrGeom_eq hAddGroup_eq hGalK_eq hGroupGalK_eq hAction_eq
    subst hBrGeom_eq; subst hGalK_eq
    cases hAddGroup_eq; cases hGroupGalK_eq; cases hAction_eq
    let br' : GeometricBrauerInputC97 n fg.specialRes.model.M_complex fg.GammaGeneric :=
      { BrGeom := P202Foundations.CohomologicalBrauerGroup (P202Foundations.geometricFiber K_Y.K Y_gen.hom)
        instAddCommGroup := inferInstance
        GalK := (AlgebraicClosure K_Y.K ≃ₐ[K_Y.K] AlgebraicClosure K_Y.K)
        instGroupGalK := inferInstance
        instDistribMulActionK := P202Foundations.instDistribMulActionGaloisBrauer K_Y.K Y_gen.hom
        GalK' := GalK'
        instGroupGalK' := instGalK'
        instDistribMulActionK' := instActK'
        resGal := resGal
        hresGal_compat := hres
        hTorsion := hTors
        transcRank := transcRank
        L_Br := L_Br
        P_quot := P_quot
        S_sec := S_sec
        hPS := hPS
        t_tate := t_tate
        τ_tate := τ_tate
        hTate_dot := hTate_dot
        hTate_eig := hTate_eig
        W_transc := W_transc
        hCompl := hCompl
        hW_stable := hW_stable
        hLefschetz := hLefschetz
        hKummer_system := hKummer }
    have hInj : ∃ ι : ar.BrGeomInvY →
        { b : br'.BrGeom // ∀ g : br'.GalK,
            letI := br'.instDistribMulActionK
            g • b = b },
        Function.Injective ι :=
      ⟨Equiv.cast hBrGeomInvY_eq, (Equiv.cast hBrGeomInvY_eq).injective⟩
    have hFinAr : Finite ar.BrX :=
      thm_1_2_2_arithmetic_brauer_finiteness fg br' ar hInj
    rw [hBrX_eq] at hFinAr
    exact hFinAr

/-- **Lemma 3.1 (`lem:gauss`, version 2) on Real Gauss-Norm Field:**
Verifies `P202Foundations.unitGaussNorm` of the transferred denominator polynomial equals `1`
and establishes the exponent, nilpotency class, and different bound `D ≤ 1 + (n - 1) / (p - 1)`
over the localized étale sheet. -/
theorem lem_3_1_on_foundations
    {n p : ℕ} [Fact p.Prime] (hn : 1 ≤ n) (hp : max 2 n < p)
    (D : ℝ) (inp : RealGaussFieldInput n p D) :
    (∀ g : inp.core.wildGroup, g ^ p = 1) ∧
    inp.core.wildGroup.lowerCentralSeries (n - 1) = ⊥ ∧
    D ≤ 1 + ((n : ℝ) - 1) / ((p : ℝ) - 1) ∧
    (letI := inp.core.instFieldK₀
     letI := inp.instNormedK₀
     P202Foundations.unitGaussNorm (inp.core.denomPoly.map inp.eK₀.symm.toRingHom) = 1) := by
  have hmain := lem_3_1_gauss_different_bound hn hp D inp.core
  refine ⟨hmain.1, hmain.2.1, hmain.2.2.1, ?_⟩
  let _ := inp.core.instFieldK₀
  let _ := inp.instNormedK₀
  have hEq : P202Foundations.unitGaussNorm (inp.core.denomPoly.map inp.eK₀.symm.toRingHom) =
      inp.core.denomPoly.gaussNorm (inp.core.val₀.toAbsVal p) 1 := by
    unfold P202Foundations.unitGaussNorm Polynomial.gaussNorm
    have hsupp : (inp.core.denomPoly.map inp.eK₀.symm.toRingHom).support = inp.core.denomPoly.support := by
      ext k
      simp [Polynomial.mem_support_iff, Polynomial.coeff_map, inp.eK₀.symm.map_eq_zero_iff]
    by_cases hne : inp.core.denomPoly.support.Nonempty
    · have hne' : (inp.core.denomPoly.map inp.eK₀.symm.toRingHom).support.Nonempty := hsupp.symm ▸ hne
      rw [dite_eq_left_of_eq_true (eq_true hne'), dite_eq_left_of_eq_true (eq_true hne)]
      refine le_antisymm ?_ ?_
      · refine Finset.sup'_le _ _ fun i hi => ?_
        have hi' : i ∈ inp.core.denomPoly.support := hsupp ▸ hi
        refine le_trans ?_ (Finset.le_sup' (f := fun j => (inp.core.val₀.toAbsVal p) (inp.core.denomPoly.coeff j) * 1 ^ j) hi')
        rw [Polynomial.coeff_map]
        change ‖inp.eK₀.symm (inp.core.denomPoly.coeff i)‖ * 1 ^ i ≤ _
        rw [inp.hNorm_compat, inp.eK₀.apply_symm_apply]
      · refine Finset.sup'_le _ _ fun i hi => ?_
        have hi' : i ∈ (inp.core.denomPoly.map inp.eK₀.symm.toRingHom).support := hsupp.symm ▸ hi
        refine le_trans ?_ (Finset.le_sup' (f := fun j => (P202Foundations.normedFieldAbsVal inp.K₀)
          ((inp.core.denomPoly.map inp.eK₀.symm.toRingHom).coeff j) * 1 ^ j) hi')
        rw [Polynomial.coeff_map]
        change _ ≤ ‖inp.eK₀.symm (inp.core.denomPoly.coeff i)‖ * 1 ^ i
        rw [inp.hNorm_compat, inp.eK₀.apply_symm_apply]
    · have hne' : ¬ (inp.core.denomPoly.map inp.eK₀.symm.toRingHom).support.Nonempty := by
        rwa [hsupp]
      rw [dite_eq_right_of_eq_false (eq_false hne'), dite_eq_right_of_eq_false (eq_false hne)]
  rw [hEq]
  exact inp.core.hdenom_gaussNorm

end IntegralMTBrauer
