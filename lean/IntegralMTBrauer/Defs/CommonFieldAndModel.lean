-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import IntegralMTBrauer.Defs.C97Interfaces
public import Mathlib.FieldTheory.Galois.Infinite
public import Mathlib.FieldTheory.KrullTopology
public import Mathlib.NumberTheory.Padics.RingHoms
public import Mathlib.Topology.Algebra.Group.ClosedSubgroup
public import Mathlib.Topology.Instances.Matrix

import Mathlib.Data.Matrix.Block
import Mathlib.Tactic

namespace IntegralMTBrauer

@[expose] public section

/-! ### Section 2 Pure Definitions: Common Finite Galois Field & Shared Rational Model (`v1` lines 133--175)

Pure definition layer importing ONLY `IntegralMTBrauer.Defs.C97Interfaces` and Mathlib (ZERO
imports from `Proofs/*`, `C97/*`, or `Paper.Statements`), suitable for direct import into statement
and challenge interfaces:

- `commonExtField`: actual finite Galois intermediate field `K' = (Kbar)^{ker compQuot}` from a
  single continuous finite component quotient `compQuot : Gal(Kbar/K) →* CompQ`.
- `blockEmbedTate`, `projOffTate`, `projSublist`, `restrictedAugImage`, `restrictedProjImage`:
  augmented joint family restriction BEFORE projection off the extra `ℤ_[ℓ]ˣ` coordinate.
- `dyadicRedPowHom`, `dyadicCongruenceSubgroup`, `sqSubgroup`, `dyadicFrattiniSubgroup`:
  pure definitions of the mod-`2^r` congruence subgroups and the congruence-profinite Frattini
  subgroup `Φ(C ⊓ K_2)` on the augmented `2`-adic linear group `GL_n(ℤ_[2]) × ℤ_[2]ˣ`.
- `SharedRationalModel n`: single set of rational defining equations `defEqs` identifying BOTH
  `M_complex ⊆ GL_n(ℂ)` and every `M_padic ℓ ≤ GL_n(ℤ_[ℓ])` via exact `↔`.
- `ResidualEquationsInputFromSharedModel n`, `FinitelyGeneratedSpecializationInputFromSharedModel n`,
  and `Theorem11GaloisFieldExtensionInput n`. -/

/-- The actual common finite Galois intermediate field `K' = (Kbar)^{ker compQuot}` (`v1` lines
135--149), constructed ONCE from the single continuous component quotient `compQuot`. -/
def commonExtField
    {K Kbar CompQ : Type*} [Field K] [Field Kbar] [Algebra K Kbar]
    [Group CompQ] [TopologicalSpace CompQ] [DiscreteTopology CompQ]
    (compQuot : (Kbar ≃ₐ[K] Kbar) →* CompQ) (_hcont : Continuous compQuot) :
    IntermediateField K Kbar :=
  IntermediateField.fixedField compQuot.ker

/-- Concrete block-diagonal embedding `GL_n(R) × Rˣ →* GL(Fin n ⊕ Unit, R)` realizing the
Tate-line augmentation `V ⊕ ℚ(1)` (`v1` lines 141--149). -/
def blockEmbedTate {n : ℕ} (R : Type*) [CommRing R] :
    (Matrix.GeneralLinearGroup (Fin n) R × Rˣ) →*
      Matrix.GeneralLinearGroup (Fin n ⊕ Unit) R where
  toFun p :=
    { val := Matrix.fromBlocks p.1.val 0 0 (Matrix.diagonal fun _ => p.2.val)
      inv := Matrix.fromBlocks p.1.inv 0 0 (Matrix.diagonal fun _ => p.2.inv)
      val_inv := by
        simp [Matrix.fromBlocks_multiply, Matrix.diagonal_mul_diagonal, Matrix.fromBlocks_one]
      inv_val := by
        simp [Matrix.fromBlocks_multiply, Matrix.diagonal_mul_diagonal, Matrix.fromBlocks_one] }
  map_one' := by
    apply Units.ext
    change Matrix.fromBlocks (1 : Matrix (Fin n) (Fin n) R) 0 0
      (Matrix.diagonal fun _ : Unit => (1 : R)) = 1
    have h2 : Matrix.diagonal (fun _ : Unit => (1 : R)) = 1 := by ext i j; simp
    rw [h2, Matrix.fromBlocks_one]
  map_mul' p q := by
    apply Units.ext
    change Matrix.fromBlocks (p.1.val * q.1.val) 0 0
        (Matrix.diagonal fun _ : Unit => p.2.val * q.2.val) =
      Matrix.fromBlocks p.1.val 0 0 (Matrix.diagonal fun _ : Unit => p.2.val) *
      Matrix.fromBlocks q.1.val 0 0 (Matrix.diagonal fun _ : Unit => q.2.val)
    simp [Matrix.fromBlocks_multiply, Matrix.diagonal_mul_diagonal]

/-- Projection off the Tate line `GL_n(R) × Rˣ →* GL_n(R)`. -/
def projOffTate {n : ℕ} (R : Type*) [CommRing R] :
    (Matrix.GeneralLinearGroup (Fin n) R × Rˣ) →* Matrix.GeneralLinearGroup (Fin n) R :=
  MonoidHom.fst _ _

/-- Projection of an enlarged system `V ⊕ Y ⊕ ℚ(1)` (`GL_n(R) × GL_m(R) × Rˣ`) onto the sublist
`V` (`v1` lines 151--165). -/
def projSublist {n m : ℕ} (R : Type*) [CommRing R] :
    (Matrix.GeneralLinearGroup (Fin n) R × Matrix.GeneralLinearGroup (Fin m) R × Rˣ) →*
      Matrix.GeneralLinearGroup (Fin n) R :=
  MonoidHom.fst _ _

/-- Image of the augmented joint `ℓ`-adic Galois representation `ρ_aug ℓ` restricted to the fixing
subgroup of an intermediate field `L` (BEFORE projecting off the Tate line). -/
noncomputable def restrictedAugImage
    {K Kbar : Type*} [Field K] [Field Kbar] [Algebra K Kbar] {n : ℕ}
    (ρ_aug : ∀ (ℓ : ℕ) [Fact ℓ.Prime],
      (Kbar ≃ₐ[K] Kbar) →* (Matrix.GeneralLinearGroup (Fin n) ℤ_[ℓ] × ℤ_[ℓ]ˣ))
    (L : IntermediateField K Kbar) (ℓ : ℕ) [Fact ℓ.Prime] :
    Subgroup (Matrix.GeneralLinearGroup (Fin n) ℤ_[ℓ] × ℤ_[ℓ]ˣ) :=
  L.fixingSubgroup.map (ρ_aug ℓ)

/-- Image of the augmented joint `ℓ`-adic Galois representation restricted to `L.fixingSubgroup`
and THEN projected off the Tate line (`v1` lines 141--149). -/
noncomputable def restrictedProjImage
    {K Kbar : Type*} [Field K] [Field Kbar] [Algebra K Kbar] {n : ℕ}
    (ρ_aug : ∀ (ℓ : ℕ) [Fact ℓ.Prime],
      (Kbar ≃ₐ[K] Kbar) →* (Matrix.GeneralLinearGroup (Fin n) ℤ_[ℓ] × ℤ_[ℓ]ˣ))
    (L : IntermediateField K Kbar) (ℓ : ℕ) [Fact ℓ.Prime] :
    Subgroup (Matrix.GeneralLinearGroup (Fin n) ℤ_[ℓ]) :=
  (restrictedAugImage ρ_aug L ℓ).map (projOffTate ℤ_[ℓ])

/-- Reduction homomorphism modulo `2 ^ r` on the augmented `2`-adic linear group
`GL_n(ℤ_[2]) × ℤ_[2]ˣ →* GL_n(ZMod (2 ^ r)) × (ZMod (2 ^ r))ˣ`. -/
noncomputable def dyadicRedPowHom (n r : ℕ) :
    (Matrix.GeneralLinearGroup (Fin n) ℤ_[2] × ℤ_[2]ˣ) →*
      (Matrix.GeneralLinearGroup (Fin n) (ZMod (2 ^ r)) × (ZMod (2 ^ r))ˣ) :=
  letI : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  MonoidHom.prodMap
    (Matrix.GeneralLinearGroup.map (PadicInt.toZModPow r))
    (Units.map (PadicInt.toZModPow r).toMonoidHom)

/-- The `r`-th `2`-adic congruence subgroup `K_r = ker(dyadicRedPowHom n r)` of
`GL_n(ℤ_[2]) × ℤ_[2]ˣ`. At `r = 2`, this is the mod-`4` congruence subgroup of `v1` line 181. -/
noncomputable def dyadicCongruenceSubgroup (n r : ℕ) :
    Subgroup (Matrix.GeneralLinearGroup (Fin n) ℤ_[2] × ℤ_[2]ˣ) :=
  (dyadicRedPowHom n r).ker

/-- The algebraically generated squares subgroup `⟨u^2 | u ∈ U⟩ ≤ U`. -/
def sqSubgroup {G : Type*} [Group G] (U : Subgroup G) : Subgroup G :=
  Subgroup.closure { x : G | ∃ u ∈ U, u ^ 2 = x }

/-- The congruence-profinite Frattini subgroup `Φ(U)` of the mod-`4` pro-`2` subgroup
`U := C ⊓ dyadicCongruenceSubgroup n 2` (`v1` lines 180--184): elements of `U` whose reduction
modulo `2 ^ r` lies in `sqSubgroup (U.map (dyadicRedPowHom n r))` for every `r : ℕ`. -/
noncomputable def dyadicFrattiniSubgroup {n : ℕ}
    (C : Subgroup (Matrix.GeneralLinearGroup (Fin n) ℤ_[2] × ℤ_[2]ˣ)) :
    Subgroup (Matrix.GeneralLinearGroup (Fin n) ℤ_[2] × ℤ_[2]ˣ) where
  carrier :=
    { x | x ∈ C ⊓ dyadicCongruenceSubgroup n 2 ∧
      ∀ r : ℕ,
        dyadicRedPowHom n r x ∈
          sqSubgroup ((C ⊓ dyadicCongruenceSubgroup n 2).map (dyadicRedPowHom n r)) }
  one_mem' := ⟨(C ⊓ dyadicCongruenceSubgroup n 2).one_mem, fun r => by
    rw [map_one]
    exact Subgroup.one_mem _⟩
  mul_mem' := fun {a b} ha hb =>
    ⟨(C ⊓ dyadicCongruenceSubgroup n 2).mul_mem ha.1 hb.1, fun r => by
      rw [map_mul]
      exact Subgroup.mul_mem _ (ha.2 r) (hb.2 r)⟩
  inv_mem' := fun {a} ha =>
    ⟨(C ⊓ dyadicCongruenceSubgroup n 2).inv_mem ha.1, fun r => by
      rw [map_inv]
      exact Subgroup.inv_mem _ (ha.2 r)⟩

/-- A single rational algebraic model `M` over `ℚ` specified by a common set of rational polynomial
equations `defEqs : Set (MvPolynomial (MatInvVar n) ℚ)` cutting out BOTH `M_complex ⊆ GL_n(ℂ)`
AND every `M_padic ℓ ≤ GL_n(ℤ_[ℓ])` via exact `↔` (identifying the full integral stabilizer at
every prime `ℓ` and ruling out artificially shrunk local subgroups). -/
structure SharedRationalModel (n : ℕ) where
  defEqs : Set (MvPolynomial (MatInvVar n) ℚ)
  M_complex : Set (Matrix.GeneralLinearGroup (Fin n) ℂ)
  M_padic : ∀ (ℓ : ℕ) [Fact ℓ.Prime], Subgroup (Matrix.GeneralLinearGroup (Fin n) ℤ_[ℓ])
  hM_complex_iff_defEqs :
    ∀ g : Matrix.GeneralLinearGroup (Fin n) ℂ,
      g ∈ M_complex ↔ ∀ P ∈ defEqs, evalGL (MvPolynomial.map (Rat.castHom ℂ) P) g = 0
  hM_padic_iff_defEqs :
    ∀ (ℓ : ℕ) [Fact ℓ.Prime] (g : Matrix.GeneralLinearGroup (Fin n) ℤ_[ℓ]),
      g ∈ M_padic ℓ ↔
        ∀ P ∈ defEqs, evalGL (MvPolynomial.map (Rat.castHom ℚ_[ℓ]) P) (padicGLToQℓ n ℓ g) = 0

/-- Strengthened `ResidualEquationsInputFromBlockProj` carrying a `SharedRationalModel n` and
**omitting `hIntegral_vanishes_on_red`** (derived functorially via
`SharedRationalModel.generic_and_special_residual`). -/
structure ResidualEquationsInputFromSharedModel (n : ℕ) where
  model : SharedRationalModel n
  Gamma : ∀ (ℓ : ℕ) [Fact ℓ.Prime], Subgroup (Matrix.GeneralLinearGroup (Fin n) ℤ_[ℓ])
  hGamma_le_M : ∀ (ℓ : ℕ) [Fact ℓ.Prime], Gamma ℓ ≤ model.M_padic ℓ
  weights : ℕ → Finset ℤ
  badFrobFactor : ℕ → ℕ
  hbadFrobFactor_pos : ∀ D : ℕ, 0 < badFrobFactor D
  frobCharPoly : ℕ → ℤ → Polynomial ℤ
  hfrob_coprime :
    ∀ (D : ℕ) (i j : ℤ), i ∈ weights D → j ∈ weights D → i ≠ j →
      IsCoprime ((frobCharPoly D i).map (Int.castRingHom ℚ))
        ((frobCharPoly D j).map (Int.castRingHom ℚ))
  frobOp :
    ∀ (D ℓ : ℕ) [Fact ℓ.Prime], ¬ (ℓ ∣ badFrobFactor D) →
      MvPolynomial (MatInvVar n) (ZMod ℓ) →ₗ[ZMod ℓ] MvPolynomial (MatInvVar n) (ZMod ℓ)
  hfrobOp_preserves :
    ∀ (D ℓ : ℕ) [Fact ℓ.Prime] (hndvd : ¬ (ℓ ∣ badFrobFactor D))
      (f : MvPolynomial (MatInvVar n) (ZMod ℓ)),
      f ∈ ResidualMatrixRelations (reducedImage (Gamma ℓ)) D →
      frobOp D ℓ hndvd f ∈ ResidualMatrixRelations (reducedImage (Gamma ℓ)) D
  hfrobOp_annihil :
    ∀ (D ℓ : ℕ) [Fact ℓ.Prime] (hndvd : ¬ (ℓ ∣ badFrobFactor D))
      (f : MvPolynomial (MatInvVar n) (ZMod ℓ)),
      f ∈ ResidualMatrixRelations (reducedImage (Gamma ℓ)) D →
      Polynomial.aeval (frobOp D ℓ hndvd)
        ((weights D).prod (fun j => (frobCharPoly D j).map (Int.castRingHom (ZMod ℓ)))) f = 0
  auxRank : ℕ → ℤ → ℕ
  auxInput : ∀ (D : ℕ) (j : ℤ), StableKernelInputFromTorusSeparation (auxRank D j)
  auxMinor : ℕ → ℤ → ℤ
  hauxMinor_ne : ∀ (D : ℕ) (j : ℤ), j ∈ weights D → auxMinor D j ≠ 0
  psi : ∀ (D : ℕ) (j : ℤ),
    (Fin (auxRank D j) → ℤ) →ₗ[ℤ] MvPolynomial (MatInvVar n) ℤ
  hpsi_lam : ∀ (D : ℕ) (j : ℤ) (v : Fin (auxRank D j) → ℤ),
    (auxInput D j).lam v = evalMatInv (psi D j v) 1 1
  hpsi_annihilator : ∀ (D : ℕ) (j : ℤ), j ∈ weights D →
    ∀ v ∈ saturatedLattice (rowSpaceAnnihilator (auxInput D j).rowSpace),
      psi D j v ∈ IntegralMatrixRelations model.M_complex D
  blockId : Fin n → ℕ
  hOffBlock_vanish :
    ∀ (a b : Fin n), blockId a ≠ blockId b →
      ∀ g ∈ model.M_complex, g.val a b = 0 ∧ g.inv a b = 0
  hpsi_deg : ∀ (D : ℕ) (j : ℤ), j ∈ weights D →
    ∀ i : Fin (auxRank D j), (psi D j (Pi.single i 1)).totalDegree ≤ D
  hpsi_block_proj_surj :
    ∀ (D : ℕ) (j : ℤ), j ∈ weights D →
      ∀ (ℓ : ℕ) [Fact ℓ.Prime] (hndvd : ¬ (ℓ ∣ badFrobFactor D)),
        (∀ a ∈ weights D, ∀ b ∈ weights D, a ≠ b →
          IsCoprime ((frobCharPoly D a).map (Int.castRingHom (ZMod ℓ)))
            ((frobCharPoly D b).map (Int.castRingHom (ZMod ℓ)))) →
        ¬ ((ℓ : ℤ) ∣ auxMinor D j) →
        ∀ f : MvPolynomial (MatInvVar n) (ZMod ℓ),
          f ∈ ResidualMatrixRelations (reducedImage (Gamma ℓ)) D →
          Polynomial.aeval (frobOp D ℓ hndvd)
            ((frobCharPoly D j).map (Int.castRingHom (ZMod ℓ))) f = 0 →
          ∃ w : Fin (auxRank D j) → ZMod ℓ,
            diagBlockProj blockId f =
              Finset.univ.sum (fun i =>
                MvPolynomial.C (w i) * redMatInvPoly ℓ (psi D j (Pi.single i 1)))
  hpsi_equivariant :
    ∀ (D : ℕ) (j : ℤ), j ∈ weights D →
      ∀ (ℓ : ℕ) [Fact ℓ.Prime] (γ : (auxInput D j).GalIdx ℓ),
        ∃ (g_γ : Matrix.GeneralLinearGroup (Fin n) (ZMod ℓ)) (c_γ : ZMod ℓ),
          g_γ ∈ reducedImage (Gamma ℓ) ∧
          ∀ (w : Fin (auxRank D j) → ZMod ℓ)
            (x : Matrix.GeneralLinearGroup (Fin n) (ZMod ℓ)),
            evalGL (Finset.univ.sum (fun i =>
              MvPolynomial.C ((auxInput D j).galOp ℓ γ w i) *
                redMatInvPoly ℓ (psi D j (Pi.single i 1)))) x =
            c_γ * evalGL (Finset.univ.sum (fun i =>
              MvPolynomial.C (w i) *
                redMatInvPoly ℓ (psi D j (Pi.single i 1)))) (x * g_γ)


/-- Strengthened `FinitelyGeneratedSpecializationInputC97` **omitting BOTH**
`hGeneric_integral_vanish` and `hIntegral_vanishes_on_red` (both derived from `specialRes.model`). -/
structure FinitelyGeneratedSpecializationInputFromSharedModel (n : ℕ) where
  specialRes : ResidualEquationsInputFromSharedModel n
  GammaGeneric : ∀ (ℓ : ℕ) [Fact ℓ.Prime], Subgroup (Matrix.GeneralLinearGroup (Fin n) ℤ_[ℓ])
  hSpecial_le_Generic : ∀ (ℓ : ℕ) [Fact ℓ.Prime], specialRes.Gamma ℓ ≤ GammaGeneric ℓ
  hGeneric_le_M : ∀ (ℓ : ℕ) [Fact ℓ.Prime], GammaGeneric ℓ ≤ specialRes.model.M_padic ℓ

/-- **Actual Common Finite Galois Field Input for Combined Theorem 1.1 (`v1` lines 133--175, 2529--2549):**
Replaces abstract `ExtIdx`, `hGeneric_integral_vanish`, `hIntegral_vanishes_on_red`,
post-restriction `hAug_in_M_aug`, AND raw per-prime `hSpecial_le_restricted` with:
1. Actual fields `K ⊆ Kbar` with `[IsGalois K Kbar]`;
2. ONE continuous finite component quotient `compQuot : Gal(Kbar/K) →* CompQ` into finite discrete
   `CompQ`, constructing the actual finite Galois intermediate field
   `K' := commonExtField compQuot hcompQuot_cont` BEFORE every prime `ℓ` and degree `D`;
3. Pre-extension augmented joint `ℓ`-adic representations `ρ_aug ℓ : Gal(Kbar/K) →* M_aug_full ℓ`
   with commuting component homomorphisms `compMap ℓ : M_aug_full ℓ →* CompQ` (`ker = M_aug_id ℓ`,
   `compMap ℓ (ρ_aug ℓ σ) = compQuot σ` BEFORE restricting!), from which Lean derives
   `restrictedAugImage ρ_aug K' ℓ ≤ M_aug_id ℓ` and projects off the extra `ℤ_[ℓ]ˣ` coordinate;
4. Simultaneous `π₁(S)` specialization (`v1` Section 7.1, lines 2529--2549): a single arithmetic
   fundamental group `Pi1`, normal-model surjection `η_gen : K'.fixingSubgroup →* Pi1`, single
   closed point `ι_s : Gal(kbar/k) →* Pi1` with residue extension `k' : IntermediateField k kbar`,
   pointwise factorization `projOffTate ℤ_[ℓ] (ρ_aug ℓ σ.1) = ρ_pi1 ℓ (η_gen σ)` on `K'`, and
   étale path transport `pathMat ℓ` identifying `specialRes.Gamma ℓ`, from which Lean derives
   `specialRes.Gamma ℓ ≤ restrictedProjImage ρ_aug K' ℓ` simultaneously at every prime `ℓ`;
5. A single `SharedRationalModel n` (with exact `↔` stabilizer equations) deriving both
   `hGeneric_integral_vanish` and `hIntegral_vanishes_on_red` functorially across all `ℓ` and `D`. -/
structure Theorem11GaloisFieldExtensionInput (n : ℕ) where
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
  ρ_aug :
    letI := instFieldK
    letI := instFieldKbar
    letI := instAlgebraKKbar
    ∀ (ℓ : ℕ) [Fact ℓ.Prime],
      (Kbar ≃ₐ[K] Kbar) →* (Matrix.GeneralLinearGroup (Fin n) ℤ_[ℓ] × ℤ_[ℓ]ˣ)
  M_aug_full :
    ∀ (ℓ : ℕ) [Fact ℓ.Prime], Subgroup (Matrix.GeneralLinearGroup (Fin n) ℤ_[ℓ] × ℤ_[ℓ]ˣ)
  M_aug_id :
    ∀ (ℓ : ℕ) [Fact ℓ.Prime], Subgroup (Matrix.GeneralLinearGroup (Fin n) ℤ_[ℓ] × ℤ_[ℓ]ˣ)
  hρ_aug_in_full :
    letI := instFieldK
    letI := instFieldKbar
    letI := instAlgebraKKbar
    ∀ (ℓ : ℕ) [Fact ℓ.Prime] (σ : Kbar ≃ₐ[K] Kbar), ρ_aug ℓ σ ∈ M_aug_full ℓ
  compMap :
    letI := instGroupCompQ
    ∀ (ℓ : ℕ) [Fact ℓ.Prime], M_aug_full ℓ →* CompQ
  hcompMap_ker :
    letI := instGroupCompQ
    ∀ (ℓ : ℕ) [Fact ℓ.Prime], (compMap ℓ).ker = (M_aug_id ℓ).subgroupOf (M_aug_full ℓ)
  hcompMap_comm :
    letI := instFieldK
    letI := instFieldKbar
    letI := instAlgebraKKbar
    letI := instGroupCompQ
    ∀ (ℓ : ℕ) [Fact ℓ.Prime] (σ : Kbar ≃ₐ[K] Kbar),
      compMap ℓ ⟨ρ_aug ℓ σ, hρ_aug_in_full ℓ σ⟩ = compQuot σ
  specialRes : ResidualEquationsInputFromSharedModel n
  hM_aug_proj_le :
    ∀ (ℓ : ℕ) [Fact ℓ.Prime],
      (M_aug_id ℓ).map (projOffTate ℤ_[ℓ]) ≤ specialRes.model.M_padic ℓ
  /-- Closed-point residue field `k ⊆ kbar` and single further residue extension `k'/k` supporting
  `specialRes` (`v1` lines 2535--2546). -/
  k : Type
  instFieldk : Field k
  kbar : Type
  instFieldkbar : Field kbar
  instAlgebrakkbar : Algebra k kbar
  k' :
    letI := instFieldk
    letI := instFieldkbar
    letI := instAlgebrakkbar
    IntermediateField k kbar
  /-- Arithmetic fundamental group `π₁(S)` of the normal smooth model over the constants of `K'`
  (`v1` lines 2531--2534). -/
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
  ι_s :
    letI := instFieldk
    letI := instFieldkbar
    letI := instAlgebrakkbar
    letI := instGroupPi1
    (kbar ≃ₐ[k] kbar) →* Pi1
  ρ_pi1 :
    letI := instGroupPi1
    ∀ (ℓ : ℕ) [Fact ℓ.Prime], Pi1 →* Matrix.GeneralLinearGroup (Fin n) ℤ_[ℓ]
  hρ_aug_factor :
    letI := instFieldK
    letI := instFieldKbar
    letI := instAlgebraKKbar
    letI := instGroupCompQ
    letI := instTopCompQ
    letI := instDiscreteCompQ
    letI := instGroupPi1
    ∀ (ℓ : ℕ) [Fact ℓ.Prime] (σ : (commonExtField compQuot hcompQuot_cont).fixingSubgroup),
      projOffTate ℤ_[ℓ] (ρ_aug ℓ σ.1) = ρ_pi1 ℓ (η_gen σ)
  ρ_special_raw :
    letI := instFieldk
    letI := instFieldkbar
    letI := instAlgebrakkbar
    ∀ (ℓ : ℕ) [Fact ℓ.Prime], (kbar ≃ₐ[k] kbar) →* Matrix.GeneralLinearGroup (Fin n) ℤ_[ℓ]
  pathMat :
    ∀ (ℓ : ℕ) [Fact ℓ.Prime], Matrix.GeneralLinearGroup (Fin n) ℤ_[ℓ]
  hpath_transport :
    letI := instFieldk
    letI := instFieldkbar
    letI := instAlgebrakkbar
    letI := instGroupPi1
    ∀ (ℓ : ℕ) [Fact ℓ.Prime] (τ : kbar ≃ₐ[k] kbar),
      pathMat ℓ * ρ_special_raw ℓ τ * (pathMat ℓ)⁻¹ = ρ_pi1 ℓ (ι_s τ)
  hspecialRes_eq :
    letI := instFieldk
    letI := instFieldkbar
    letI := instAlgebrakkbar
    ∀ (ℓ : ℕ) [Fact ℓ.Prime],
      specialRes.Gamma ℓ =
        (k'.fixingSubgroup.map (ρ_special_raw ℓ)).map (MulAut.conj (pathMat ℓ)).toMonoidHom
  tor : TorusQuotientInputC97 n specialRes.model.M_padic specialRes.Gamma
  ss : SemisimpleReductionInputFromTangentAndBezout n specialRes.model.M_complex
    specialRes.model.M_padic tor.S_padic specialRes.Gamma
  alg :
    letI := instFieldK
    letI := instFieldKbar
    letI := instAlgebraKKbar
    letI := instGroupCompQ
    letI := instTopCompQ
    letI := instDiscreteCompQ
    SemisimpleAlgebraInputFromSmithProj n specialRes.model.M_complex
      (restrictedProjImage ρ_aug (commonExtField compQuot hcompQuot_cont))


end

end IntegralMTBrauer
