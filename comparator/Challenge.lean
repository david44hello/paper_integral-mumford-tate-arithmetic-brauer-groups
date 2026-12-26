-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import IntegralMTBrauer.Defs.GroupTheory
public import IntegralMTBrauer.Defs.RadiusAndDifferent
public import IntegralMTBrauer.Defs.InitialDisks
public import IntegralMTBrauer.Defs.PolySpec
public import IntegralMTBrauer.Defs.MixedTransport
public import IntegralMTBrauer.Defs.ResidualEquations
public import IntegralMTBrauer.Defs.IntegralMTAndBrauer
public import IntegralMTBrauer.Defs.C97Interfaces
public import IntegralMTBrauer.Defs.CommonFieldAndModel
public import IntegralMTBrauer.Defs.ArithmeticSteinBase
public import IntegralMTBrauer.Defs.FoundationsBridgeDefs

@[expose] public section

namespace IntegralMTBrauer

open AlgebraicGeometry

/-! ## Challenge Statements (Pure Definitions Only — Zero Proof Imports) -/

/-! ### Real-Object Main Theorems (`P202Foundations` Bridge, Version 2 Numbering) -/

/-- Theorem 1.1 (version 2) on real `P202Foundations` objects (`FinitelyGeneratedSubfieldC`,
`SmoothProjectiveVariety`, `GeometricCohomologyRealization`, `JointHodgeStructure`,
`mumfordTateHopfIdeal`, `mumfordTateIntPoints`, `HasExactResidualEquations`,
`residualMatrixSubalgebra`), conditional on `RealTheorem11Input K list real`. -/
theorem thm_1_1_on_foundations
    (K : P202Foundations.FinitelyGeneratedSubfieldC) {m : ℕ}
    (list : Fin m → P202Foundations.SmoothProjectiveVariety K.K × ℕ)
    (real : P202Foundations.GeometricCohomologyRealization K list)
    (inp : RealTheorem11Input K list real) :
    P202Foundations.ThmMainGeometricConclusion K list real := by
  sorry

/-- Theorem 1.2 (geometric part, version 2) on real `CohomologicalBrauerGroup` and its proved
`Gal(K̄/K)`-action `instDistribMulActionGaloisBrauer`, conditional on
`RealGeometricBrauerInput K X`. -/
theorem thm_1_2_1_on_foundations
    (K : P202Foundations.FinitelyGeneratedSubfieldC)
    (X : P202Foundations.SmoothProjectiveVariety K.K)
    (inp : RealGeometricBrauerInput K X) :
    P202Foundations.ThmBrauerGeometricConclusion K X := by
  sorry

/-- Theorem 1.2 (arithmetic part, version 2) on a real `RegularIntegralProperFlatOverZ` scheme `X`
and its `CohomologicalBrauerGroup X.carrier`, conditional on `RealArithmeticBrauerInput X`. -/
theorem thm_1_2_2_on_foundations
    (X : P202Foundations.RegularIntegralProperFlatOverZ)
    (inp : RealArithmeticBrauerInput X) :
    P202Foundations.ThmBrauerArithmeticConclusion X := by
  sorry

/-- Lemma 3.1 (version 2) on a real non-archimedean normed field with `unitGaussNorm`,
conditional on `RealGaussFieldInput n p D` (`n ≥ 1`, `p > max(2, n)`). -/
theorem lem_3_1_on_foundations
    {n p : ℕ} [Fact p.Prime] (hn : 1 ≤ n) (hp : max 2 n < p)
    (D : ℝ) (inp : RealGaussFieldInput n p D) :
    (∀ g : inp.core.wildGroup, g ^ p = 1) ∧
    inp.core.wildGroup.lowerCentralSeries (n - 1) = ⊥ ∧
    D ≤ 1 + ((n : ℝ) - 1) / ((p : ℝ) - 1) ∧
    (letI := inp.core.instFieldK₀
     letI := inp.instNormedK₀
     P202Foundations.unitGaussNorm (inp.core.denomPoly.map inp.eK₀.symm.toRingHom) = 1) := by
  sorry

/-! ### Underlying Proof-Engine Statements (Version 2 Numbering) -/

theorem lem_3_1_gauss_different_bound
    {n p : ℕ} [Fact p.Prime] (hn : 1 ≤ n) (hp : max 2 n < p)
    (D : ℝ) (inp : GaussFieldRationalSpecInput n p D) :
    letI := inp.instFieldK₀
    (∀ g : inp.wildGroup, g ^ p = 1) ∧
    inp.wildGroup.lowerCentralSeries (n - 1) = ⊥ ∧
    D ≤ 1 + ((n : ℝ) - 1) / ((p : ℝ) - 1) ∧
    (∀ e₀ : ℕ, 0 < e₀ →
      letI := inp.instFieldK e₀
      letI := inp.instAlgK₀ e₀
      ∃ (z : Fin 2) (u_z : inp.K e₀),
        let t_z : inp.K e₀ := algebraMap inp.K₀ (inp.K e₀) inp.t_ref + (z.1 : inp.K e₀) * inp.pi e₀
        (inp.val_K e₀).IsIntegral u_z ∧
        (u_z ≠ algebraMap inp.K₀ (inp.K e₀) inp.u_ref →
          1 / (inp.specIndex e₀ : ℝ) ≤ (inp.val_K e₀).v (u_z - algebraMap inp.K₀ (inp.K e₀) inp.u_ref)) ∧
        evalBivar inp.H t_z u_z = 0 ∧
        ∃ (hden : Polynomial.eval₂ (algebraMap inp.K₀ (inp.K e₀)) t_z inp.denomPoly ≠ 0),
          (inp.val_K e₀).v (Polynomial.eval₂ (algebraMap inp.K₀ (inp.K e₀)) t_z inp.denomPoly) = 0 ∧
          let P : Polynomial (inp.K e₀) := inp.P_sheet.map (evalSheetHom inp.denomPoly t_z u_z hden)
          ∃ (hP_irred : Irreducible P),
            letI : Fact (Irreducible P) := ⟨hP_irred⟩
            IsEisensteinShifted (inp.val_K e₀) P (algebraMap inp.K₀ (inp.K e₀) inp.c₀)
              (Nat.card inp.wildGroup) (inp.specIndex e₀ : ℝ) ∧
            Nonempty (inp.wildGroup ≃* (AdjoinRoot P ≃ₐ[inp.K e₀] AdjoinRoot P))) := by
  sorry

theorem lem_8_1_tame_action
    {n p ℓ : ℕ} [Fact p.Prime] [Fact ℓ.Prime] (hpℓ : p ≠ ℓ)
    (P : Subgroup (Matrix.GeneralLinearGroup (Fin n) (ZMod ℓ)))
    (hP : IsPGroup p P) :
    primeToPPart p (Nat.card (normalizerAutImage P)) ≤ tameBound n := by
  sorry

theorem prop_3_2_marked_radius
    {n ℓ : ℕ} [Fact ℓ.Prime] (hn : 1 ≤ n) (hℓ : max 2 n < ℓ)
    (G : Subgroup (Matrix.GeneralLinearGroup (Fin n) (ZMod ℓ))) :
    ((∀ (p : ℕ) [Fact p.Prime] (a : ℝ) (e : ℕ)
        (inp : MarkedTorsorRadiusInputC97 n ℓ p a e G),
      inp.MarkingExtends (a * (p : ℝ) ^ (-(radiusLossExponent n ℓ p (Nat.card G))))) ∧
     (∀ (S : Finset ℕ) (m₀ : ℝ),
      0 ≤ m₀ → (∀ p ∈ S, Nat.Prime p) → ℓ ∈ S →
      m₀ * (S.sum (fun p => radiusLossExponent n ℓ p (Nat.card G) * Real.log (p : ℝ))) ≤
        m₀ * (((2 * n + 2 + 2 * tameBound n * n ^ 2 : ℕ) : ℝ) * Real.log (ℓ : ℝ)))) ∧
    ((∀ (F : Type) [Field F] [NumberField F]
        (D : Finset F), (∀ d ∈ D, d ≠ 0) →
      (∀ v : NumberField.FinitePlace F,
        (placePrime v).Prime ∧
        paperAbsVal v (placePrime v : F) = ((placePrime v : ℝ))⁻¹ ∧
        0 < initialDiskRadius D v ∧
        initialDiskRadius D v ≤ 1 ∧
        ∀ d ∈ D, initialDiskRadius D v ≤ paperAbsVal v d) ∧
      (∀ p : ℕ, p.Prime →
        (∑ᶠ v : NumberField.FinitePlace F,
          if placePrime v = p then placeWeight v else 0) = 1) ∧
      { v : NumberField.FinitePlace F | initialDiskRadius D v ≠ 1 }.Finite ∧
      (∑ᶠ v : NumberField.FinitePlace F,
        placeWeight v * Real.log (initialDiskRadius D v)⁻¹) ≤
        ∑ d ∈ D, NumberField.absLogHeight₁ d⁻¹ ∧
      ((∑ v : NumberField.InfinitePlace F, archPlaceWeight v) = 1 ∧
       (∀ v : NumberField.InfinitePlace F,
         0 < archInitialDiskRadius D v ∧
         archInitialDiskRadius D v ≤ 1 ∧
         ∀ d ∈ D, archInitialDiskRadius D v ≤ v d) ∧
       (∑ v : NumberField.InfinitePlace F,
         archPlaceWeight v * Real.log (archInitialDiskRadius D v)⁻¹) +
         (∑ᶠ v : NumberField.FinitePlace F,
           placeWeight v * Real.log (initialDiskRadius D v)⁻¹) ≤
         ∑ d ∈ D, NumberField.absLogHeight₁ d⁻¹) ∧
      (∀ (m₀ : ℕ), 0 < m₀ →
        ∀ (v : NumberField.FinitePlace F) (p : ℕ) [Fact p.Prime],
          p = placePrime v →
          ∀ (e : ℕ)
            (inp : MarkedTorsorRadiusInputC97 n ℓ p
              ((initialDiskRadius D v) ^ ((1 : ℝ) / (m₀ : ℝ))) e G),
          let r_t := (initialDiskRadius D v) ^ ((1 : ℝ) / (m₀ : ℝ)) *
            ((p : ℝ) ^ (-(radiusLossExponent n ℓ p (Nat.card G))))
          inp.MarkingExtends r_t ∧
            r_t ^ m₀ = puiseuxRadius n ℓ (Nat.card G) m₀ D v) ∧
      (∀ (m₀ : ℕ) (S : Finset ℕ),
        (∀ p ∈ S, p.Prime) → ℓ ∈ S → (∀ p : ℕ, p.Prime → p ∣ Nat.card G → p ∈ S) →
        (∑ᶠ v : NumberField.FinitePlace F,
          placeWeight v * Real.log (initialDiskRadius D v /
            puiseuxRadius n ℓ (Nat.card G) m₀ D v)) =
          (m₀ : ℝ) * (S.sum fun p => radiusLossExponent n ℓ p (Nat.card G) * Real.log (p : ℝ)) ∧
        (∑ᶠ v : NumberField.FinitePlace F,
          placeWeight v * Real.log (initialDiskRadius D v /
            puiseuxRadius n ℓ (Nat.card G) m₀ D v)) ≤
          (m₀ : ℝ) * (((2 * n + 2 + 2 * tameBound n * n ^ 2 : ℕ) : ℝ) * Real.log (ℓ : ℝ))) ∧
      (∀ (L : Type) [Field L] [NumberField L] [Algebra F L] [DecidableEq L] (m₀ : ℕ),
        (∑ᶠ w : NumberField.FinitePlace L,
          placeWeight w * Real.log (initialDiskRadius (D.image (algebraMap F L)) w)⁻¹) =
          (∑ᶠ v : NumberField.FinitePlace F,
            placeWeight v * Real.log (initialDiskRadius D v)⁻¹) ∧
        (∑ᶠ w : NumberField.FinitePlace L,
          placeWeight w * Real.log (initialDiskRadius (D.image (algebraMap F L)) w /
            puiseuxRadius n ℓ (Nat.card G) m₀ (D.image (algebraMap F L)) w)) =
          (∑ᶠ v : NumberField.FinitePlace F,
            placeWeight v * Real.log (initialDiskRadius D v /
              puiseuxRadius n ℓ (Nat.card G) m₀ D v)) ∧
        (∑ w : NumberField.InfinitePlace L,
          archPlaceWeight w * Real.log (archInitialDiskRadius (D.image (algebraMap F L)) w)⁻¹) =
          (∑ v : NumberField.InfinitePlace F,
            archPlaceWeight v * Real.log (archInitialDiskRadius D v)⁻¹))) ∧
     (∀ (F : Type) [Field F] [NumberField F] (ι : Type) [Fintype ι] [Nonempty ι]
        (D : ι → Finset F), (∀ c, ∀ d ∈ D c, d ≠ 0) →
        ∀ (m₀ : ι → ℕ)
          (G_c : ι → Subgroup (Matrix.GeneralLinearGroup (Fin n) (ZMod ℓ))),
      let a_common : NumberField.FinitePlace F → ℝ := fun v =>
        Finset.univ.inf' Finset.univ_nonempty (fun c => initialDiskRadius (D c) v)
      let R_common : NumberField.FinitePlace F → ℝ := fun v =>
        Finset.univ.inf' Finset.univ_nonempty
          (fun c => puiseuxRadius n ℓ (Nat.card (G_c c)) (m₀ c) (D c) v)
      (∑ᶠ v : NumberField.FinitePlace F, placeWeight v * Real.log (a_common v / R_common v)) ≤
        ∑ c : ι, ∑ᶠ v : NumberField.FinitePlace F,
          placeWeight v * Real.log
            (initialDiskRadius (D c) v / puiseuxRadius n ℓ (Nat.card (G_c c)) (m₀ c) (D c) v))) := by
  sorry

theorem lem_9_1_mixed_refine :
    (∀ inp : WholeWordFactorizedBusemannInput,
      inp.dist ^ 2 ≤ inp.t ^ 2 * (inp.L_P - inp.L_Q) ∧
      (∀ k : ℕ,
        let _ := inp.instDecW k; let _ := inp.instDecU k; let _ := inp.instAddU k
        let _ := inp.instFinW k; let _ := inp.instFinU k
        ((controlledTransMatrix ℚ (inp.QSeq k) -
          controlledTransMatrix ℚ (fun w => inp.predFromP k (inp.PSeq k w))).rank : ℝ) /
          (Fintype.card (inp.WSeq k × inp.USeq k) : ℝ) ≤
          ((inp.ESeq k).card : ℝ) / (Fintype.card (inp.WSeq k) : ℝ)) ∧
      Filter.Tendsto
        (fun k =>
          let _ := inp.instDecW k; let _ := inp.instDecU k; let _ := inp.instAddU k
          let _ := inp.instFinW k; let _ := inp.instFinU k
          ((controlledTransMatrix ℚ (inp.QSeq k) -
            controlledTransMatrix ℚ (fun w => inp.predFromP k (inp.PSeq k w))).rank : ℝ) /
            (Fintype.card (inp.WSeq k × inp.USeq k) : ℝ))
        Filter.atTop (nhds 0) ∧
      (∀ k : ℕ,
        let _ := inp.instDecW k; let _ := inp.instDecU k; let _ := inp.instAddU k
        let _ := inp.instFinW k; let _ := inp.instFinU k
        ((controlledTransMatrix ℚ (inp.QSeq k) *
          controlledTransMatrix ℚ (fun w => -inp.predFromP k (inp.PSeq k w)) - 1).rank : ℝ) /
          (Fintype.card (inp.WSeq k × inp.USeq k) : ℝ) ≤
          ((inp.ESeq k).card : ℝ) / (Fintype.card (inp.WSeq k) : ℝ)) ∧
      Filter.Tendsto
        (fun k =>
          let _ := inp.instDecW k; let _ := inp.instDecU k; let _ := inp.instAddU k
          let _ := inp.instFinW k; let _ := inp.instFinU k
          ((controlledTransMatrix ℚ (inp.QSeq k) *
            controlledTransMatrix ℚ (fun w => -inp.predFromP k (inp.PSeq k w)) - 1).rank : ℝ) /
            (Fintype.card (inp.WSeq k × inp.USeq k) : ℝ))
        Filter.atTop (nhds 0)) ∧
    (∀ (inp₁ inp₂ : WholeWordFactorizedBusemannInput) (d_ST : ℝ),
      inp₁.t = inp₂.t → inp₁.L_P = inp₂.L_P →
      0 ≤ inp₁.L_P - inp₁.L_Q → 0 ≤ inp₂.L_P - inp₂.L_Q →
      d_ST ≤ inp₁.dist + inp₂.dist →
      d_ST ≤ inp₁.t * (Real.sqrt (inp₁.L_P - inp₁.L_Q) + Real.sqrt (inp₂.L_P - inp₂.L_Q))) ∧
    (∀ (A : Type) [Fintype A] [DecidableEq A] (S : Finset A),
      0 < S.card → S.card < Fintype.card A →
      let badWords : ∀ L : ℕ, Finset (Fin L → A) := fun L =>
        Finset.univ.filter (fun w : Fin L → A => ∃ i : Fin L, w i ∈ S)
      let p : ℝ := (S.card : ℝ) / (Fintype.card A : ℝ)
      (∀ L : ℕ,
        ((badWords L).card : ℝ) / (Fintype.card (Fin L → A) : ℝ) = 1 - (1 - p) ^ L) ∧
      Filter.Tendsto
        (fun L : ℕ => ((badWords L).card : ℝ) / (Fintype.card (Fin L → A) : ℝ))
        Filter.atTop (nhds 1)) := by
  sorry

theorem lem_9_2_extra_prime_restriction
    (inp : MixedPadMacroFamilyInput) :
    ((∀ s : ℕ,
      (∀ u v : (inp.scale s).PadPt,
        (inp.scale s).cappedDist ((inp.scale s).rho u) ((inp.scale s).rho v) ≤
          (inp.scale s).padDist u v) ∧
      (∀ u v : (inp.scale s).PadPt,
        (inp.scale s).rho ((inp.scale s).padTensor u v) =
          (inp.scale s).cappedTensor ((inp.scale s).rho u) ((inp.scale s).rho v)) ∧
      (∀ (g : (inp.scale s).Unimod) (v : (inp.scale s).PadPt),
        (inp.scale s).rho ((inp.scale s).padAct g v) =
          (inp.scale s).cappedAct g ((inp.scale s).rho v)) ∧
      (inp.scale s).Lip_res ≤ (inp.scale s).Lip_f ∧
      (inp.scale s).J_res ≤ (inp.scale s).J_f) ∧
     (∀ (x : ∀ s : ℕ, (inp.scale s).PadPt), inp.Admissible x →
      Filter.Tendsto
        (fun s : ℕ => (inp.scale s).binDef
          ((inp.scale s).binProj ((inp.scale s).rho (x s))) ((inp.scale s).binRes (x s)))
        Filter.atTop (nhds 0) ∧
      Filter.Tendsto
        (fun s : ℕ => (inp.scale s).binDef
          ((inp.scale s).binRes (x s)) ((inp.scale s).binProj ((inp.scale s).rho (x s))))
        Filter.atTop (nhds 0) ∧
      Filter.Tendsto
        (fun s : ℕ => |(inp.scale s).binLen ((inp.scale s).binProj ((inp.scale s).rho (x s))) -
          (inp.scale s).binLen ((inp.scale s).binRes (x s))|)
        Filter.atTop (nhds 0))) ∧
    (∀ v1inp : V1MixedPadMacroFamilyInput,
      (∀ s : ℕ,
        (∀ u v : (v1inp.scale s).PadPt,
          (v1inp.scale s).cappedDist ((v1inp.scale s).rho u) ((v1inp.scale s).rho v) ≤
            (v1inp.scale s).padDist u v) ∧
        (∀ u v : (v1inp.scale s).PadPt,
          (v1inp.scale s).rho ((v1inp.scale s).padTensor u v) =
            (v1inp.scale s).cappedTensor ((v1inp.scale s).rho u) ((v1inp.scale s).rho v)) ∧
        (∀ (g : (v1inp.scale s).Unimod) (v : (v1inp.scale s).PadPt),
          (v1inp.scale s).rho ((v1inp.scale s).padAct g v) =
            (v1inp.scale s).cappedAct g ((v1inp.scale s).rho v)) ∧
        Filter.Tendsto (v1inp.scale s).sigma Filter.atTop (nhds 0) ∧
        (v1inp.scale s).Lip_res ≤ (v1inp.scale s).Lip_f ∧
        (∀ Y : ℝ, 0 < Y → ∀ ε : ℝ, 0 < ε →
          ∃ J₀ : ℕ, ∀ j : ℕ, J₀ ≤ j →
            |(v1inp.scale s).J_F j - (v1inp.scale s).J_sep j| ≤
              (v1inp.scale s).C_tail * (v1inp.scale s).Lip_f ^ 2 / Y + ε) ∧
        Filter.Tendsto (fun j : ℕ => |(v1inp.scale s).J_F j - (v1inp.scale s).J_sep j|)
          Filter.atTop (nhds 0) ∧
        ((∀ A Y : ℝ, 0 < A → A ≤ Y → ∀ j : ℕ,
            (v1inp.scale s).E_F A j ≤ (v1inp.scale s).E_F Y j ∧
            (v1inp.scale s).E_sep A j ≤ (v1inp.scale s).E_sep Y j) →
          ∀ YSeq : ℕ → ℝ, Filter.Tendsto YSeq Filter.atTop Filter.atTop →
            Filter.Tendsto (fun j : ℕ => |(v1inp.scale s).E_F (YSeq j) j - (v1inp.scale s).E_sep (YSeq j) j|)
              Filter.atTop (nhds 0)) ∧
        (∃ δ_derived : ℕ → ℝ,
          (∀ j : ℕ, 0 ≤ δ_derived j) ∧
          Filter.Tendsto δ_derived Filter.atTop (nhds 0) ∧
          (∀ j : ℕ, 1 ≤ j →
            |(v1inp.scale s).J_F j - (v1inp.scale s).J_sep j| ≤
              (v1inp.scale s).collarConst / (j : ℝ) + δ_derived j)) ∧
        (v1inp.scale s).J_res ≤ (v1inp.scale s).J_f) ∧
      (∀ (x : ∀ s : ℕ, (v1inp.scale s).PadPt), v1inp.Admissible x →
        Filter.Tendsto
          (fun s : ℕ => (v1inp.scale s).binDef
            ((v1inp.scale s).binProj ((v1inp.scale s).rho (x s))) ((v1inp.scale s).binRes (x s)))
          Filter.atTop (nhds 0) ∧
        Filter.Tendsto
          (fun s : ℕ => (v1inp.scale s).binDef
            ((v1inp.scale s).binRes (x s)) ((v1inp.scale s).binProj ((v1inp.scale s).rho (x s))))
          Filter.atTop (nhds 0) ∧
        Filter.Tendsto
          (fun s : ℕ => |(v1inp.scale s).binLen ((v1inp.scale s).binProj ((v1inp.scale s).rho (x s))) -
            (v1inp.scale s).binLen ((v1inp.scale s).binRes (x s))|)
          Filter.atTop (nhds 0))) ∧
    ((∀ (m j : ℕ), 1 ≤ j → ∀ (g : Matrix (Fin m) (Fin m) ℤ),
      let h := j + j / 2
      let q := j - j / 2
      let M : ℕ := 2 ^ (2 * j)
      let H : ℕ := 2 ^ h
      let bad := Finset.univ.filter (fun x : Fin m → Fin M =>
        ∃ r : Fin m,
          (∑ c : Fin m, g r c * ((x c).1 : ℤ)) / (M : ℤ) ≠
          (∑ c : Fin m, g r c * ((((x c).1 / H) * H : ℕ) : ℤ)) / (M : ℤ))
      (bad.card : ℝ) / ((M ^ m : ℕ) : ℝ) ≤
        (∑ r : Fin m, ∑ c : Fin m, ((g r c).natAbs : ℝ)) * (2 : ℝ) ^ (-(q : ℤ))) ∧
     (∀ (Ω : Type) [Fintype Ω] [Nonempty Ω] (K : ℕ) (hK : 1 ≤ K) (E : Ω → Fin K),
      let zeroIdx : Fin K := ⟨0, hK⟩
      let p : ℝ :=
        ((Finset.univ.filter (fun ω : Ω => E ω ≠ zeroIdx)).card : ℝ) / (Fintype.card Ω : ℝ)
      (p = 0 → shannonH E = 0) ∧
      (0 < p → p ≤ 1 / 2 →
        shannonH E ≤ p * (1 + Real.log (1 / p)) + p * Real.log (K : ℝ))) ∧
     (∀ (a b ℓ j : ℕ) (ha : a ≤ j) (hb : b ≤ j) (hℓ : 0 < ℓ)
        (d_lo : Fin 2) (i : Fin (2 ^ (2 * j) * ℓ)) (d_hi : Fin 2),
      let dec := mixedPadDecomp a b ℓ j ha hb hℓ i
      let dec' := mixedPadDecomp a b ℓ (j + 1) (Nat.le_succ_of_le ha) (Nat.le_succ_of_le hb) hℓ
        (mixedPadExtend ℓ j (d_lo, i, d_hi))
      dec'.1.1 = d_lo.1 + 2 * dec.1.1 ∧
      dec'.2.1 = dec.2.1 ∧
      dec'.2.2.1 = dec.2.2.1 + 2 ^ (j - b) * d_hi.1) ∧
     (∀ (PadPt CappedPt : Type) [MetricSpace CappedPt] [CompleteSpace CappedPt]
        (padDist : PadPt → PadPt → ℝ),
        (∀ u v, padDist u v = padDist v u) →
        ∀ (IsLocalized : PadPt → Prop),
        (∀ v : PadPt, ∀ ε : ℝ, 0 < ε → ∃ u : PadPt, IsLocalized u ∧ padDist u v ≤ ε) →
        ∀ (approx : ℕ → PadPt → CappedPt),
        (∀ (j : ℕ) (u v : PadPt), dist (approx j u) (approx j v) ≤ padDist u v) →
        (∀ u : PadPt, IsLocalized u →
          ∃ (J_loc : ℕ) (C₂ c₂ : ℝ), 0 ≤ C₂ ∧ 0 < c₂ ∧
            ∀ k : ℕ, J_loc ≤ k → dist (approx (k + 1) u) (approx k u) ≤ C₂ * Real.exp (-c₂ * (k : ℝ))) →
        (∀ u : PadPt, IsLocalized u →
          ∃ (J_loc : ℕ) (C₂ c₂ : ℝ) (x : CappedPt), 0 ≤ C₂ ∧ 0 < c₂ ∧
            Filter.Tendsto (fun j => approx j u) Filter.atTop (nhds x) ∧
            ∀ j : ℕ, J_loc ≤ j →
              dist (approx j u) x ≤ (C₂ / (1 - Real.exp (-c₂))) * Real.exp (-c₂ * (j : ℝ))) ∧
        (∀ v : PadPt, CauchySeq (fun j => approx j v) ∧
          ∃ x : CappedPt, Filter.Tendsto (fun j => approx j v) Filter.atTop (nhds x)))) := by
  sorry

theorem thm_3_3_simultaneous_residues
    (inp : MixedTransportInputC97) :
    (∀ τ : ℝ, 0 < τ → τ ≤ 1 → ∃ m₀ : ℕ, ∀ m : ℕ, m₀ ≤ m → inp.pFail m τ ≤ 1 / 2) ∧
    ∃ (σ₁ : ∀ m, inp.Packet₁ m) (σ₂ : ∀ m, inp.Packet₂ m),
      inp.W.size (inp.W.restrict inp.incl₁ (inp.limState₁ σ₁)) =
        inp.W.size (inp.W.restrict inp.incl₁' (inp.limState₂ σ₂)) ∧
      inp.W.size (inp.W.restrict inp.incl₂ (inp.limState₁ σ₁)) =
        inp.W.size (inp.W.restrict inp.incl₂' (inp.limState₂ σ₂)) ∧
      (∀ c : inp.ColIdx,
        inp.W.Arrow (inp.colHom c) (inp.markerState c) (inp.limState₁ σ₁) ∧
        inp.W.Arrow (inp.colHom c) (inp.markerState c) (inp.limState₂ σ₂) ∧
        inp.markerStepDist c = 0) ∧
      (∀ r : inp.RowIdx,
        inp.W.Arrow (inp.rowHom r) (inp.limState₁ σ₁) (inp.rowState r) ∧
        inp.W.Arrow (inp.rowHom r) (inp.limState₂ σ₂) (inp.rowState r) ∧
        inp.W.restrict (inp.lowIncl r) (inp.rowState r) = inp.W.cold (inp.LowSub r)) := by
  sorry

theorem thm_3_3_1_column_arrows
    (inp : MixedTransportInputC97)
    (σ₁ : ∀ m, inp.Packet₁ m) (σ₂ : ∀ m, inp.Packet₂ m) :
    ∀ c : inp.ColIdx,
      inp.W.Arrow (inp.colHom c) (inp.markerState c) (inp.limState₁ σ₁) ∧
      inp.W.Arrow (inp.colHom c) (inp.markerState c) (inp.limState₂ σ₂) ∧
      inp.markerStepDist c = 0 := by
  sorry

theorem thm_3_3_2_row_arrows_cold
    (inp : MixedTransportInputC97)
    (σ₁ : ∀ m, inp.Packet₁ m) (σ₂ : ∀ m, inp.Packet₂ m) :
    ∀ r : inp.RowIdx,
      inp.W.Arrow (inp.rowHom r) (inp.limState₁ σ₁) (inp.rowState r) ∧
      inp.W.Arrow (inp.rowHom r) (inp.limState₂ σ₂) (inp.rowState r) ∧
      inp.W.restrict (inp.lowIncl r) (inp.rowState r) = inp.W.cold (inp.LowSub r) := by
  sorry

theorem lem_4_1_stable_kernel
    {n : ℕ} (inp : StableKernelInputFromTorusSeparation n) :
    ∃ L₀ : ℕ, ∀ (ℓ : ℕ) [Fact ℓ.Prime], L₀ ≤ ℓ →
      ∀ (Δ : Submodule (ZMod ℓ) (Fin n → ZMod ℓ)),
        inp.IsGaloisStable ℓ Δ →
        (∀ w ∈ Δ, evalLinearMod ℓ inp.lam w = 0) →
        ∀ w ∈ Δ, w ∈ saturatedReduction (rowSpaceAnnihilator inp.rowSpace) ℓ := by
  sorry

theorem prop_4_2_residual_equations
    {n : ℕ} (inp : ResidualEquationsInputFromSharedModel n) (D : ℕ) :
    ∃ L_D : ℕ, ∀ (ℓ : ℕ) [Fact ℓ.Prime], L_D ≤ ℓ →
      HasResidualEquationsAt inp.model.M_complex (reducedImage (inp.Gamma ℓ)) D := by
  sorry

theorem sec_5_integral_index_from_residual_equations
    {n : ℕ}
    (res : ResidualEquationsInputFromSharedModel n)
    (tor : TorusQuotientInputC97 n res.model.M_padic res.Gamma)
    (ss : SemisimpleReductionInputFromTangentAndBezout n res.model.M_complex res.model.M_padic
      tor.S_padic res.Gamma) :
    ∃ B : ℕ, ∀ (ℓ : ℕ) [Fact ℓ.Prime],
      res.Gamma ℓ ≤ res.model.M_padic ℓ ∧
      ((res.Gamma ℓ).subgroupOf (res.model.M_padic ℓ)).FiniteIndex ∧
      0 < ((res.Gamma ℓ).subgroupOf (res.model.M_padic ℓ)).index ∧
      ((res.Gamma ℓ).subgroupOf (res.model.M_padic ℓ)).index ≤ B := by
  sorry

theorem thm_1_1_1_integral_mumford_tate_local_index
    {n : ℕ}
    (fg : FinitelyGeneratedSpecializationInputFromSharedModel n)
    (tor : TorusQuotientInputC97 n fg.specialRes.model.M_padic fg.specialRes.Gamma)
    (ss : SemisimpleReductionInputFromTangentAndBezout n fg.specialRes.model.M_complex
      fg.specialRes.model.M_padic tor.S_padic fg.specialRes.Gamma) :
    ∃ B : ℕ, ∀ (ℓ : ℕ) [Fact ℓ.Prime],
      fg.GammaGeneric ℓ ≤ fg.specialRes.model.M_padic ℓ ∧
      ((fg.GammaGeneric ℓ).subgroupOf (fg.specialRes.model.M_padic ℓ)).FiniteIndex ∧
      0 < ((fg.GammaGeneric ℓ).subgroupOf (fg.specialRes.model.M_padic ℓ)).index ∧
      ((fg.GammaGeneric ℓ).subgroupOf (fg.specialRes.model.M_padic ℓ)).index ≤ B := by
  sorry

theorem thm_1_1_2_residual_equations
    {n : ℕ} (fg : FinitelyGeneratedSpecializationInputFromSharedModel n) (D : ℕ) :
    ∃ L_D : ℕ, ∀ (ℓ : ℕ) [Fact ℓ.Prime], L_D ≤ ℓ →
      HasResidualEquationsAt fg.specialRes.model.M_complex (reducedImage (fg.GammaGeneric ℓ)) D := by
  sorry

theorem thm_1_1_3_residual_semisimplicity
    {n : ℕ}
    (fg : FinitelyGeneratedSpecializationInputFromSharedModel n)
    (alg : SemisimpleAlgebraInputFromSmithProj n fg.specialRes.model.M_complex fg.GammaGeneric) :
    ∃ L_ss : ℕ, ∀ (ℓ : ℕ) [Fact ℓ.Prime], L_ss ≤ ℓ →
      IsSemisimpleRing (matrixSpanSubalgebra (reducedImage (fg.GammaGeneric ℓ))) ∧
      IsSemisimpleModule
        (matrixSpanSubalgebra (reducedImage (fg.GammaGeneric ℓ)))
        (Fin n → ZMod ℓ) := by
  sorry

theorem thm_1_1_integral_mumford_tate_combined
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
  sorry

theorem thm_1_2_1_geometric_brauer_finiteness
    {n : ℕ}
    (fg : FinitelyGeneratedSpecializationInputFromSharedModel n)
    (br : GeometricBrauerInputC97 n fg.specialRes.model.M_complex fg.GammaGeneric) :
    let _ := br.instAddCommGroup
    let _ := br.instGroupGalK
    let _ := br.instDistribMulActionK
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
  sorry

theorem thm_1_2_2_arithmetic_brauer_finiteness
    {n : ℕ}
    (fg : FinitelyGeneratedSpecializationInputFromSharedModel n)
    (br : GeometricBrauerInputC97 n fg.specialRes.model.M_complex fg.GammaGeneric)
    (ar : ArithmeticBrauerSchemeInput)
    (hGeom_inj :
      let _ := br.instAddCommGroup
      let _ := br.instGroupGalK
      let _ := br.instDistribMulActionK
      ∃ ι : ar.BrGeomInvY → { b : br.BrGeom // ∀ g : br.GalK, g • b = b },
        Function.Injective ι) :
    Finite ar.BrX := by
  sorry

theorem nonvacuity_witnesses :
    (∃ (inp : GaussFieldRationalSpecInput 2 3 1), inp.wildGroup ≠ ⊥) ∧
    ((∃ (G : Subgroup (Matrix.GeneralLinearGroup (Fin 2) (ZMod 3)))
        (inp : MarkedTorsorRadiusInputC97 2 3 3 3 1 G),
        G ≠ ⊥ ∧ inp.u_join < Real.log (3 : ℝ) / Real.log ((3 : ℕ) : ℝ)) ∧
     (∃ (G : Subgroup (Matrix.GeneralLinearGroup (Fin 2) (ZMod 3)))
        (inp : MarkedTorsorRadiusInputC97 2 3 2 2 1 G),
        G ≠ ⊥ ∧ inp.u_join < Real.log (2 : ℝ) / Real.log ((2 : ℕ) : ℝ))) ∧
    Nonempty WholeWordFactorizedBusemannInput ∧
    (Nonempty MixedPadMacroFamilyInput ∧ Nonempty V1MixedPadMacroFamilyInput) ∧
    Nonempty WireOrderSystem ∧
    Nonempty MixedTransportInputC97 ∧
    (∃ (W : WireOrderSystem) (AU : W.Obj) (J : W.State AU),
      Nonempty (PrescribedTorusSeparationData W AU J 1
        (fun _ => 1) (fun _ => 2) (fun _ => Nat.zero_lt_one) (fun _ => Nat.succ_pos 1)
        (fun _ => ⊥) (fun m => (m : ℝ) + 1))) ∧
    (∃ (W : WireOrderSystem) (AU : W.Obj),
      Nonempty (PreQuotientSourceMarkerGrading W AU 1
        (fun _ => 1) (fun _ => 2) (fun _ => Nat.zero_lt_one) (fun _ => Nat.succ_pos 1)
        (fun m => (m : ℝ) + 1))) ∧
    Nonempty (StableKernelInputFromTorusSeparation 1) ∧
    Nonempty (ResidualEquationsInputFromSharedModel 0) ∧
    Nonempty (SemisimpleReductionInputFromTangentAndBezout 1 {1}
      (fun _ _ => ⊥) (fun _ _ => ⊥) (fun _ _ => ⊥)) ∧
    Nonempty (SemisimpleAlgebraInputFromSmithProj 1 {1} (fun _ _ => ⊥)) ∧
    ((∃ (_ : Theorem11GaloisFieldExtensionInput 2), True) ∧
     (∃ (fg : FinitelyGeneratedSpecializationInputFromSharedModel 2)
        (br : GeometricBrauerInputC97 2 fg.specialRes.model.M_complex fg.GammaGeneric),
        br.transcRank = 1 ∧
        let _ := br.instAddCommGroup
        let _ := br.instGroupGalK
        let _ := br.instDistribMulActionK
        ∃ b : br.BrGeom, b ≠ 0 ∧ ∀ g : br.GalK, g • b = b)) ∧
    (∃ (ar : ArithmeticBrauerSchemeInput),
      ar.Y = Spec (CommRingCat.of GaussianInt) ∧
      ar.BrX = ZMod 2 ∧
      ar.BrY = ZMod 4 ∧
      ar.Sha = ZMod 4 ∧
      ar.BrGeomInvY = PUnit ∧
      ar.alterationDeg = 2 ∧
      (letI := ar.instIntegralY
       letI := ar.instCharZeroY
       Module.finrank ℚ (algebraicConstantsField ar.Y) = 2)) := by
  sorry

end IntegralMTBrauer
