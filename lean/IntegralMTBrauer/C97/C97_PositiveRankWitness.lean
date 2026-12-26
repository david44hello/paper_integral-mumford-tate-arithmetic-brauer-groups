-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import IntegralMTBrauer.Paper.Statements
public import IntegralMTBrauer.C97.C97_ApplicationWiring
public import IntegralMTBrauer.C97.C97_ExceptionalPrimeOpenness
public import Mathlib.Analysis.Normed.Ring.Basic
public import Mathlib.NumberTheory.Padics.PadicIntegers
public import Mathlib.NumberTheory.Padics.ProperSpace
public import Mathlib.Topology.Algebra.Constructions
public import Mathlib.Topology.Algebra.Group.Basic

import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Data.Nat.Choose.Dvd
import Mathlib.NumberTheory.Padics.RingHoms
import Mathlib.Tactic

namespace IntegralMTBrauer

@[expose] public section

/-! ### Positive-Rank (`n = 2`, `dimT = 1`, `transcRank = 1`, `algRank = 2`) End-to-End Consistency Witness for Theorems 1.1 & 1.2

Instantiates ALL EIGHT named arithmetic-geometry input records (in seven groups, counting both
Brauer records together) simultaneously at genuine positive rank `n = 2` on the split
1-dimensional torus `M = 𝔾_m × {1} ≤ GL_2` (`M_complex = { diag(z, 1) | z ∈ ℂˣ }`,
`M_padic ℓ = Gamma ℓ = { diag(u, 1) | u ∈ ℤ_[ℓ]ˣ }`, `S_padic ℓ = ⊥`):
1. `ResidualEquationsInputFromBlockProj 2` (`blockId = Fin.val`, explicit degree-`≤ D` integral
   spanning family of diagonal block relations `{ m - canon m }` [with the constant monomial
   giving `0`] + Lagrange interpolation for `ℓ > 2 D + 1`);
2. `FinitelyGeneratedSpecializationInputC97 2`;
3. `TorusQuotientInputC97 2` (`dimT = 1`, compact topological group `T_padic ℓ = ℤ_[ℓ]ˣ`,
   `TF = (ZMod ℓ)ˣ`, pro-`ℓ` reduction kernel `1 + ℓ ℤ_[ℓ]`);
4. `SemisimpleReductionInputFromTangentAndBezout 2` (`dimS = 0`, `LieM = { diag(t, 0) }`,
   `Y^2 = 0 ⇒ Y = 0 ∈ LieS = ⊥`, exceptional-prime input: constancy of `B(g, g⁻¹)` for bilinear
   `B` on an open subgroup of `ℤ_[ℓ]ˣ` implies constancy throughout the torus
   [`C97Interfaces.lean:2532–2549`], verified via a 3-point test after clearing a denominator);
5. `SemisimpleAlgebraInputFromSmithProj 2` (`algQ =` diagonal `2 × 2` matrices over `ℚ`,
   `IsSemisimpleModule algQ (Fin 2 → ℚ)`, exact annihilator agreement `hAnn_iff`);
6. `Theorem11CommonExtensionInput 2` firing `thm_1_1_combined_c97` (underlying C97 indexed family);
7. `GeometricBrauerInputC97 2` (`transcRank = 1`, `P_quot = [[1, 0]]`, `S_sec = [[1], [0]]`,
   `t_tate = τ_tate = (0, 1)`, `W_transc = ℂ · e_0`, `hTate_dot`, `hTate_eig`, `hLefschetz`,
   `BrGeom = ZMod 2`, odd-prime level-0 map `U : ZMod ℓ →+ (Fin 2 → ZMod ℓ)` into the second
   coordinate) + `ArithmeticBrauerFromAlterationInput` (`BrX = ZMod 2`, `BrGeomInvY = ZMod 2`) +
   explicit `hGeom_inj`, firing BOTH `thm_1_2_1_c97` AND `thm_1_2_2_c97` end-to-end on the
   underlying C97 torus model!

Scope Note: This is a concrete rank-2 torus consistency model verifying non-vacuity and joint
compatibility of all positive-rank interface constraints (not a geometric cohomology family).
Specifically: `Gamma ℓ = M_padic ℓ` (index `1`), `dimS = 0`, its auxiliary
`StableKernelInputFromTorusSeparation` record has `lam = 0` and `numGamma = 0` (so no mixed
transport instance is exercised), for odd primes `ℓ` the map `U` lands in the second coordinate
(killed by `P_quot`), `BrGeom = ZMod 2` has no odd torsion, and the exceptional `ℓ = 2` branch
skips `U`; thus the model witnesses positive ambient ranks without witnessing a nonzero projected
odd-prime transcendental Brauer comparison. -/

section PositiveRankTorusModel

/-- Explicit diagonal torus element `diag(u, 1) ∈ GL_2(R)` for any unit `u : Rˣ`. -/
def diagTorusGL {R : Type*} [CommRing R] (u : Rˣ) : Matrix.GeneralLinearGroup (Fin 2) R where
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

/-- `diagTorusGL` as a group homomorphism `Rˣ →* GL_2(R)`. -/
def diagTorusHom (R : Type*) [CommRing R] : Rˣ →* Matrix.GeneralLinearGroup (Fin 2) R where
  toFun := diagTorusGL
  map_one' := by
    apply Units.ext
    ext i j
    fin_cases i <;> fin_cases j <;> simp [diagTorusGL]
  map_mul' u v := by
    apply Units.ext
    ext i j
    fin_cases i <;> fin_cases j <;> simp [diagTorusGL, Matrix.mul_apply]

theorem diagTorusHom_injective (R : Type*) [CommRing R] :
    Function.Injective (diagTorusHom R) := by
  intro u v h
  have hval : (diagTorusHom R u).val = (diagTorusHom R v).val := congrArg Units.val h
  have h00 : (diagTorusHom R u).val 0 0 = (diagTorusHom R v).val 0 0 :=
    congrFun (congrFun hval 0) 0
  exact Units.ext (by simpa [diagTorusHom, diagTorusGL] using h00)

/-- Complex 1-dimensional split torus `M_complex = { diag(z, 1) | z ∈ ℂˣ } ⊆ GL_2(ℂ)`. -/
def posRankMComplex : Set (Matrix.GeneralLinearGroup (Fin 2) ℂ) :=
  Set.range (diagTorusHom ℂ)

/-- `ℓ`-adic 1-dimensional split torus `M_padic ℓ = { diag(u, 1) | u ∈ ℤ_[ℓ]ˣ } ≤ GL_2(ℤ_[ℓ])`. -/
noncomputable def posRankMPadic (ℓ : ℕ) [Fact ℓ.Prime] :
    Subgroup (Matrix.GeneralLinearGroup (Fin 2) ℤ_[ℓ]) :=
  (diagTorusHom ℤ_[ℓ]).range

private theorem padic_toZMod_units_surj (ℓ : ℕ) [Fact ℓ.Prime] :
    Function.Surjective (Units.map (PadicInt.toZMod (p := ℓ)).toMonoidHom) := by
  intro u
  have hne : (u.val : ZMod ℓ) ≠ 0 := Units.ne_zero u
  have hval_ne : u.val.val ≠ 0 := by
    intro h0
    apply hne
    rw [← ZMod.natCast_zmod_val u.val, h0, Nat.cast_zero]
  have hlt : u.val.val < ℓ := ZMod.val_lt u.val
  have hndvd : ¬ (ℓ ∣ u.val.val) := Nat.not_dvd_of_pos_of_lt (Nat.pos_of_ne_zero hval_ne) hlt
  have hnorm : ‖(u.val.val : ℤ_[ℓ])‖ = 1 := by
    have hnotlt : ¬ ‖(u.val.val : ℤ_[ℓ])‖ < 1 := by
      rw [PadicInt.norm_lt_one_iff_dvd]
      intro hdvd
      rcases hdvd with ⟨c, hc⟩
      have hmod : PadicInt.toZMod (u.val.val : ℤ_[ℓ]) = 0 := by
        rw [hc, map_mul, map_natCast, ZMod.natCast_self, zero_mul]
      rw [map_natCast, ZMod.natCast_eq_zero_iff] at hmod
      exact hndvd hmod
    exact le_antisymm (PadicInt.norm_le_one _) (not_lt.mp hnotlt)
  let x : ℤ_[ℓ]ˣ := (PadicInt.isUnit_iff.mpr hnorm).unit
  refine ⟨x, Units.ext ?_⟩
  change PadicInt.toZMod (p := ℓ) x.val = u.val
  have hx_val : x.val = (u.val.val : ℤ_[ℓ]) := IsUnit.unit_spec _
  rw [hx_val, map_natCast, ZMod.natCast_zmod_val]

private theorem reducedImage_posRankMPadic (ℓ : ℕ) [Fact ℓ.Prime] :
    reducedImage (posRankMPadic ℓ) = (diagTorusHom (ZMod ℓ)).range := by
  ext g
  simp only [reducedImage, posRankMPadic, Subgroup.mem_map, MonoidHom.mem_range]
  constructor
  · rintro ⟨_, ⟨u, rfl⟩, rfl⟩
    refine ⟨Units.map (PadicInt.toZMod (p := ℓ)).toMonoidHom u, ?_⟩
    apply Units.ext
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [diagTorusHom, diagTorusGL, padicReductionHom]
  · rintro ⟨u, rfl⟩
    rcases padic_toZMod_units_surj ℓ u with ⟨v, rfl⟩
    refine ⟨diagTorusHom ℤ_[ℓ] v, ⟨v, rfl⟩, ?_⟩
    apply Units.ext
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [diagTorusHom, diagTorusGL, padicReductionHom]

/-! #### Part 1: Monomial Reduction & `ResidualEquationsInputFromBlockProj 2` -/

noncomputable def diagMonoSet (D : ℕ) : Finset (MatInvVar 2 →₀ ℕ) :=
  (Finset.range (D + 1)).biUnion fun a0 =>
    (Finset.range (D + 1)).biUnion fun a1 =>
      (Finset.range (D + 1)).biUnion fun b0 =>
        (Finset.range (D + 1)).image fun b1 =>
          Finsupp.single (Sum.inl ((0 : Fin 2), (0 : Fin 2))) a0 +
          Finsupp.single (Sum.inl ((1 : Fin 2), (1 : Fin 2))) a1 +
          Finsupp.single (Sum.inr ((0 : Fin 2), (0 : Fin 2))) b0 +
          Finsupp.single (Sum.inr ((1 : Fin 2), (1 : Fin 2))) b1

noncomputable def diagMonoValid (D : ℕ) : Finset (MatInvVar 2 →₀ ℕ) :=
  (diagMonoSet D).filter fun m => m.sum (fun _ e => e) ≤ D

noncomputable def canonOfMono (m : MatInvVar 2 →₀ ℕ) : MvPolynomial (MatInvVar 2) ℤ :=
  if m (Sum.inr (0, 0)) ≤ m (Sum.inl (0, 0)) then
    (MvPolynomial.X (Sum.inl (0, 0))) ^ (m (Sum.inl (0, 0)) - m (Sum.inr (0, 0)))
  else
    (MvPolynomial.X (Sum.inr (0, 0))) ^ (m (Sum.inr (0, 0)) - m (Sum.inl (0, 0)))

noncomputable def basisPolyOfMono (m : MatInvVar 2 →₀ ℕ) : MvPolynomial (MatInvVar 2) ℤ :=
  MvPolynomial.monomial m 1 - canonOfMono m

private theorem eval_diagMono_torus {R : Type*} [CommRing R] (u : Rˣ)
    (m : MatInvVar 2 →₀ ℕ)
    (hdiag : ∀ v ∈ m.support,
      v = Sum.inl (0, 0) ∨ v = Sum.inl (1, 1) ∨ v = Sum.inr (0, 0) ∨ v = Sum.inr (1, 1)) :
    evalGL (MvPolynomial.map (Int.castRingHom R) (MvPolynomial.monomial m 1)) (diagTorusGL u) =
      evalGL (MvPolynomial.map (Int.castRingHom R) (canonOfMono m)) (diagTorusGL u) := by
  have hev_m :
      evalGL (MvPolynomial.map (Int.castRingHom R) (MvPolynomial.monomial m 1)) (diagTorusGL u) =
        (u.val ^ m (Sum.inl (0, 0))) * (u.inv ^ m (Sum.inr (0, 0))) := by
    unfold evalGL evalMatInv
    rw [MvPolynomial.map_monomial, map_one, MvPolynomial.eval_monomial, one_mul, Finsupp.prod]
    let S : Finset (MatInvVar 2) :=
      {Sum.inl (0, 0), Sum.inl (1, 1), Sum.inr (0, 0), Sum.inr (1, 1)}
    have hsub : m.support ⊆ S := by
      intro v hv
      rcases hdiag v hv with rfl | rfl | rfl | rfl <;> simp [S]
    rw [Finset.prod_subset hsub (fun v _ hv => by
      rw [Finsupp.notMem_support_iff.mp hv]; simp)]
    simp [S, diagTorusGL]
  rw [hev_m]
  unfold canonOfMono
  split_ifs with hle
  · unfold evalGL evalMatInv
    simp only [map_pow, MvPolynomial.map_X, MvPolynomial.eval_X, diagTorusGL,
      Matrix.diagonal_apply_eq, Matrix.cons_val_zero]
    have hsplit : m (Sum.inl (0, 0)) =
        (m (Sum.inl (0, 0)) - m (Sum.inr (0, 0))) + m (Sum.inr (0, 0)) :=
      (Nat.sub_add_cancel hle).symm
    conv_lhs => rw [hsplit, pow_add, mul_assoc, ← mul_pow, u.val_inv, one_pow, mul_one]
  · unfold evalGL evalMatInv
    simp only [map_pow, MvPolynomial.map_X, MvPolynomial.eval_X, diagTorusGL,
      Matrix.diagonal_apply_eq, Matrix.cons_val_zero]
    have hlt : m (Sum.inl (0, 0)) ≤ m (Sum.inr (0, 0)) := by omega
    have hsplit : m (Sum.inr (0, 0)) =
        m (Sum.inl (0, 0)) + (m (Sum.inr (0, 0)) - m (Sum.inl (0, 0))) :=
      (Nat.add_sub_cancel' hlt).symm
    conv_lhs => rw [hsplit, pow_add, ← mul_assoc, ← mul_pow, u.val_inv, one_pow, one_mul]

private theorem mem_diagMonoValid_of_support {D : ℕ} {m : MatInvVar 2 →₀ ℕ}
    (hdeg : m.sum (fun _ e => e) ≤ D)
    (hdiag : ∀ v ∈ m.support,
      v = Sum.inl (0, 0) ∨ v = Sum.inl (1, 1) ∨ v = Sum.inr (0, 0) ∨ v = Sum.inr (1, 1)) :
    m ∈ diagMonoValid D := by
  rw [diagMonoValid, Finset.mem_filter]
  refine ⟨?_, hdeg⟩
  have hle : ∀ v : MatInvVar 2, m v < D + 1 := fun v => by
    by_cases hv : v ∈ m.support
    · have := Finset.single_le_sum (f := fun x => m x) (fun _ _ => Nat.zero_le _) hv
      change m v ≤ m.sum (fun _ e => e) at this
      omega
    · rw [Finsupp.notMem_support_iff.mp hv]; omega
  rw [diagMonoSet, Finset.mem_biUnion]
  refine ⟨m (Sum.inl (0, 0)), Finset.mem_range.mpr (hle _), Finset.mem_biUnion.mpr ?_⟩
  refine ⟨m (Sum.inl (1, 1)), Finset.mem_range.mpr (hle _), Finset.mem_biUnion.mpr ?_⟩
  refine ⟨m (Sum.inr (0, 0)), Finset.mem_range.mpr (hle _), Finset.mem_image.mpr ?_⟩
  refine ⟨m (Sum.inr (1, 1)), Finset.mem_range.mpr (hle _), ?_⟩
  ext v
  by_cases hv : v ∈ m.support
  · rcases hdiag v hv with rfl | rfl | rfl | rfl <;> simp
  · have h0 : m v = 0 := Finsupp.notMem_support_iff.mp hv
    rw [h0]
    simp only [Finsupp.add_apply, Finsupp.single_apply]
    have hne : ∀ w : MatInvVar 2, w = v → m w = 0 := fun w hw => hw ▸ h0
    split_ifs <;> simp_all

private theorem diagMonoValid_support_diag {D : ℕ} {m : MatInvVar 2 →₀ ℕ}
    (hm : m ∈ diagMonoValid D) :
    ∀ v ∈ m.support,
      v = Sum.inl (0, 0) ∨ v = Sum.inl (1, 1) ∨ v = Sum.inr (0, 0) ∨ v = Sum.inr (1, 1) := by
  rw [diagMonoValid, Finset.mem_filter] at hm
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

private theorem basisPolyOfMono_totalDegree_le {D : ℕ} {m : MatInvVar 2 →₀ ℕ}
    (hm : m ∈ diagMonoValid D) :
    (basisPolyOfMono m).totalDegree ≤ D := by
  have hdeg : m.sum (fun _ e => e) ≤ D := (Finset.mem_filter.mp hm).2
  have h1 : (MvPolynomial.monomial m (1 : ℤ)).totalDegree ≤ D := by
    rw [MvPolynomial.totalDegree_monomial _ one_ne_zero]
    exact hdeg
  have hle_a : m (Sum.inl (0, 0)) ≤ D := by
    by_cases hv : (Sum.inl (0, 0) : MatInvVar 2) ∈ m.support
    · exact (Finset.single_le_sum (f := fun x => m x) (fun _ _ => Nat.zero_le _) hv).trans hdeg
    · rw [Finsupp.notMem_support_iff.mp hv]; exact Nat.zero_le D
  have hle_b : m (Sum.inr (0, 0)) ≤ D := by
    by_cases hv : (Sum.inr (0, 0) : MatInvVar 2) ∈ m.support
    · exact (Finset.single_le_sum (f := fun x => m x) (fun _ _ => Nat.zero_le _) hv).trans hdeg
    · rw [Finsupp.notMem_support_iff.mp hv]; exact Nat.zero_le D
  have h2 : (canonOfMono m).totalDegree ≤ D := by
    unfold canonOfMono
    split_ifs with hle
    · refine (MvPolynomial.totalDegree_pow _ _).trans ?_
      rw [(MvPolynomial.totalDegree_X _ : (MvPolynomial.X _ : MvPolynomial (MatInvVar 2) ℤ).totalDegree = 1),
        mul_one]
      omega
    · refine (MvPolynomial.totalDegree_pow _ _).trans ?_
      rw [(MvPolynomial.totalDegree_X _ : (MvPolynomial.X _ : MvPolynomial (MatInvVar 2) ℤ).totalDegree = 1),
        mul_one]
      omega
  exact (MvPolynomial.totalDegree_sub _ _).trans (max_le h1 h2)

private theorem basisPolyOfMono_mem_integralRelations {D : ℕ} {m : MatInvVar 2 →₀ ℕ}
    (hm : m ∈ diagMonoValid D) :
    basisPolyOfMono m ∈ IntegralMatrixRelations posRankMComplex D := by
  refine ⟨basisPolyOfMono_totalDegree_le hm, ?_⟩
  rintro _ ⟨u, rfl⟩
  unfold basisPolyOfMono
  rw [map_sub, evalGL, evalMatInv, map_sub]
  exact sub_eq_zero.mpr (eval_diagMono_torus u m (diagMonoValid_support_diag hm))

private theorem finset_prod_monomial_one {σ R : Type*} [CommRing R] [DecidableEq σ]
    (s : Finset σ) (f : σ → (σ →₀ ℕ)) :
    (∏ v ∈ s, MvPolynomial.monomial (f v) (1 : R)) = MvPolynomial.monomial (∑ v ∈ s, f v) 1 := by
  induction s using Finset.induction_on with
  | empty => simp [MvPolynomial.monomial_zero']
  | @insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.sum_insert ha, ih, MvPolynomial.monomial_mul_monomial, one_mul]

private theorem diagBlockProj_monomial_eq {R : Type*} [CommRing R]
    (m : MatInvVar 2 →₀ ℕ) (c : R) :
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
      rw [Finset.prod_congr rfl hterm, finset_prod_monomial_one]
      have hsum : (∑ v ∈ m.support, Finsupp.single v (m v)) = m := Finsupp.sum_single m
      rw [hsum]
    rw [hprod, MvPolynomial.C_mul_monomial, mul_one]
  · push Not at hdiag
    rcases hdiag with ⟨v, hv_mem, hnot⟩
    have hm_ne : m v ≠ 0 := Finsupp.mem_support_iff.mp hv_mem
    have hbv : blockVarMap (R := R) (fun i : Fin 2 => i.val) v = 0 := by
      rcases v with ⟨i, j⟩ | ⟨i, j⟩ <;> fin_cases i <;> fin_cases j <;>
        simp_all [blockVarMap]
    rw [Finsupp.prod, Finset.prod_eq_zero hv_mem (by rw [hbv, zero_pow hm_ne]), mul_zero]

private theorem diagBlockProj_support_and_deg {R : Type*} [CommRing R]
    (f : MvPolynomial (MatInvVar 2) R) :
    (∀ m ∈ (diagBlockProj (fun i : Fin 2 => i.val) f).support,
      ∀ v ∈ m.support,
        v = Sum.inl (0, 0) ∨ v = Sum.inl (1, 1) ∨ v = Sum.inr (0, 0) ∨ v = Sum.inr (1, 1)) ∧
    (diagBlockProj (fun i : Fin 2 => i.val) f).totalDegree ≤ f.totalDegree := by
  have hexpand : diagBlockProj (fun i : Fin 2 => i.val) f =
      f.support.sum fun m =>
        if ∀ v ∈ m.support,
            v = Sum.inl (0, 0) ∨ v = Sum.inl (1, 1) ∨ v = Sum.inr (0, 0) ∨ v = Sum.inr (1, 1) then
          MvPolynomial.monomial m (f.coeff m)
        else 0 := by
    conv_lhs => rw [MvPolynomial.as_sum f]
    rw [map_sum]
    exact Finset.sum_congr rfl fun m _ => diagBlockProj_monomial_eq m (f.coeff m)
  rw [hexpand]
  constructor
  · intro m hm
    have hmem : m ∈ f.support ∧
        ∀ v ∈ m.support,
          v = Sum.inl (0, 0) ∨ v = Sum.inl (1, 1) ∨ v = Sum.inr (0, 0) ∨ v = Sum.inr (1, 1) := by
      rw [MvPolynomial.mem_support_iff, MvPolynomial.coeff_sum] at hm
      by_contra hnot
      apply hm
      refine Finset.sum_eq_zero fun m' hm' => ?_
      split_ifs with hd
      · rw [MvPolynomial.coeff_monomial]
        split_ifs with hmeq
        · subst hmeq; exact (hnot ⟨hm', hd⟩).elim
        · rfl
      · simp
    exact hmem.2
  · refine (MvPolynomial.totalDegree_finsetSum _ _).trans ?_
    rw [Finset.sup_le_iff]
    intro m hm
    split_ifs
    · exact (MvPolynomial.totalDegree_monomial_le m (f.coeff m)).trans
        (Finset.le_sup (f := fun s : MatInvVar 2 →₀ ℕ => s.sum fun _ e => e) hm)
    · simp

private theorem diagBlockProj_vanish_on_torus {ℓ : ℕ} [Fact ℓ.Prime]
    (f : MvPolynomial (MatInvVar 2) (ZMod ℓ))
    (hf : ∀ u : (ZMod ℓ)ˣ, evalGL f (diagTorusGL u) = 0)
    (u : (ZMod ℓ)ˣ) :
    evalGL (diagBlockProj (fun i : Fin 2 => i.val) f) (diagTorusGL u) = 0 := by
  have heq : evalGL (diagBlockProj (fun i : Fin 2 => i.val) f) (diagTorusGL u) =
      evalGL f (diagTorusGL u) := by
    conv_lhs => rw [MvPolynomial.as_sum f]
    conv_rhs => rw [MvPolynomial.as_sum f]
    unfold evalGL evalMatInv
    rw [map_sum, map_sum, map_sum]
    refine Finset.sum_congr rfl fun m _ => ?_
    rw [diagBlockProj_monomial_eq m (f.coeff m)]
    split_ifs with hdiag
    · rfl
    · simp only [map_zero, MvPolynomial.eval_monomial, Finsupp.prod]
      push Not at hdiag
      rcases hdiag with ⟨v, hv_mem, hnot⟩
      have hm_ne : m v ≠ 0 := Finsupp.mem_support_iff.mp hv_mem
      symm
      rw [mul_eq_zero]
      right
      refine Finset.prod_eq_zero hv_mem ?_
      rcases v with ⟨i, j⟩ | ⟨i, j⟩ <;> fin_cases i <;> fin_cases j
      · exact (hnot.1 rfl).elim
      · change (0 : ZMod ℓ) ^ m _ = 0; exact zero_pow hm_ne
      · change (0 : ZMod ℓ) ^ m _ = 0; exact zero_pow hm_ne
      · exact (hnot.2.1 rfl).elim
      · exact (hnot.2.2.1 rfl).elim
      · change (0 : ZMod ℓ) ^ m _ = 0; exact zero_pow hm_ne
      · change (0 : ZMod ℓ) ^ m _ = 0; exact zero_pow hm_ne
      · exact (hnot.2.2.2 rfl).elim
  rw [heq, hf u]

/-- Key algebraic surjectivity: for any prime `ℓ > 2 D + 1`, every degree-`≤ D` diagonal
polynomial over `ZMod ℓ` vanishing on `{ diag(u, 1) | u ∈ (ZMod ℓ)ˣ }` is a `ZMod ℓ`-linear
combination of `{ redMatInvPoly ℓ (basisPolyOfMono m) | m ∈ diagMonoValid D }`. -/
private theorem diagBlockProj_in_basis_span {D ℓ : ℕ} [Fact ℓ.Prime]
    (hℓ_gt : 2 * D + 1 < ℓ)
    (f : MvPolynomial (MatInvVar 2) (ZMod ℓ))
    (hdeg : f.totalDegree ≤ D)
    (hvanish : ∀ u : (ZMod ℓ)ˣ, evalGL f (diagTorusGL u) = 0) :
    ∃ w : diagMonoValid D → ZMod ℓ,
      diagBlockProj (fun i : Fin 2 => i.val) f =
        Finset.univ.sum fun m : diagMonoValid D =>
          MvPolynomial.C (w m) * redMatInvPoly ℓ (basisPolyOfMono m.1) := by
  classical
  set g := diagBlockProj (fun i : Fin 2 => i.val) f
  have hg_props := diagBlockProj_support_and_deg f
  have hg_deg : g.totalDegree ≤ D := hg_props.2.trans hdeg
  have hg_sub : g.support ⊆ diagMonoValid D := by
    intro m hm
    have hm_deg : m.sum (fun _ e => e) ≤ D :=
      (Finset.le_sup (f := fun s : MatInvVar 2 →₀ ℕ => s.sum fun _ e => e) hm).trans hg_deg
    exact mem_diagMonoValid_of_support hm_deg (hg_props.1 m hm)
  refine ⟨fun m => g.coeff m.1, ?_⟩
  have hg_expand : g = Finset.univ.sum fun m : diagMonoValid D =>
      MvPolynomial.C (g.coeff m.1) * MvPolynomial.monomial m.1 1 := by
    have hattach : (Finset.univ.sum fun m : diagMonoValid D =>
        MvPolynomial.C (g.coeff m.1) * MvPolynomial.monomial m.1 1) =
        (diagMonoValid D).sum fun m => MvPolynomial.C (g.coeff m) * MvPolynomial.monomial m 1 := by
      rw [Finset.univ_eq_attach]
      exact Finset.sum_attach (diagMonoValid D)
        (fun m => MvPolynomial.C (g.coeff m) * MvPolynomial.monomial m 1)
    rw [hattach]
    conv_lhs => rw [MvPolynomial.as_sum g]
    rw [Finset.sum_subset hg_sub]
    · refine Finset.sum_congr rfl fun m _ => by
        rw [MvPolynomial.C_mul_monomial, mul_one]
    · intro m _ hm_not
      simp [MvPolynomial.notMem_support_iff.mp hm_not]
  have hred_basis : ∀ m : diagMonoValid D,
      redMatInvPoly ℓ (basisPolyOfMono m.1) =
        MvPolynomial.monomial m.1 (1 : ZMod ℓ) - redMatInvPoly ℓ (canonOfMono m.1) := fun m => by
    unfold redMatInvPoly basisPolyOfMono
    rw [map_sub, MvPolynomial.map_monomial, map_one]
  set R : MvPolynomial (MatInvVar 2) (ZMod ℓ) :=
    Finset.univ.sum fun m : diagMonoValid D =>
      MvPolynomial.C (g.coeff m.1) * redMatInvPoly ℓ (canonOfMono m.1)
  have hsub_eq : g - (Finset.univ.sum fun m : diagMonoValid D =>
      MvPolynomial.C (g.coeff m.1) * redMatInvPoly ℓ (basisPolyOfMono m.1)) = R := by
    have hdiff : (Finset.univ.sum fun m : diagMonoValid D =>
        MvPolynomial.C (g.coeff m.1) * MvPolynomial.monomial m.1 1) -
        (Finset.univ.sum fun m : diagMonoValid D =>
        MvPolynomial.C (g.coeff m.1) * redMatInvPoly ℓ (basisPolyOfMono m.1)) = R := by
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun m _ => ?_
      rw [hred_basis m, mul_sub]
      ring
    rwa [← hg_expand] at hdiff
  let coeffP : Fin (2 * D + 1) → ZMod ℓ := fun k =>
    Finset.univ.sum fun m : diagMonoValid D =>
      if (m.1 (Sum.inl (0, 0)) : ℤ) - (m.1 (Sum.inr (0, 0)) : ℤ) = (k.1 : ℤ) - (D : ℤ) then
        g.coeff m.1
      else 0
  let P : Polynomial (ZMod ℓ) :=
    Finset.univ.sum fun k : Fin (2 * D + 1) => Polynomial.monomial k.1 (coeffP k)
  have hP_eval : ∀ u : (ZMod ℓ)ˣ, P.eval u.val = u.val ^ D * evalGL R (diagTorusGL u) := by
    intro u
    have hR_eval : evalGL R (diagTorusGL u) =
        Finset.univ.sum fun m : diagMonoValid D =>
          g.coeff m.1 * evalGL (redMatInvPoly ℓ (canonOfMono m.1)) (diagTorusGL u) := by
      dsimp only [R]
      unfold evalGL evalMatInv
      simp only [map_sum, map_mul, MvPolynomial.eval_C]
    rw [hR_eval, Finset.mul_sum]
    dsimp only [P]
    rw [Polynomial.eval_finsetSum]
    simp_rw [Polynomial.eval_monomial]
    have hexpand : (Finset.univ.sum fun k : Fin (2 * D + 1) => coeffP k * u.val ^ k.1) =
        Finset.univ.sum fun m : diagMonoValid D =>
          Finset.univ.sum fun k : Fin (2 * D + 1) =>
            (if (m.1 (Sum.inl (0, 0)) : ℤ) - (m.1 (Sum.inr (0, 0)) : ℤ) = (k.1 : ℤ) - (D : ℤ) then
              g.coeff m.1
            else 0) * u.val ^ k.1 := by
      simp_rw [coeffP, Finset.sum_mul]
      rw [Finset.sum_comm]
    rw [hexpand]
    refine Finset.sum_congr rfl fun m _ => ?_
    have hdeg_m : m.1.sum (fun _ e => e) ≤ D := (Finset.mem_filter.mp m.2).2
    have ha_le : m.1 (Sum.inl (0, 0)) ≤ D := by
      by_cases hv : (Sum.inl (0, 0) : MatInvVar 2) ∈ m.1.support
      · exact (Finset.single_le_sum (f := fun x => m.1 x) (fun _ _ => Nat.zero_le _) hv).trans hdeg_m
      · rw [Finsupp.notMem_support_iff.mp hv]; exact Nat.zero_le D
    have hb_le : m.1 (Sum.inr (0, 0)) ≤ D := by
      by_cases hv : (Sum.inr (0, 0) : MatInvVar 2) ∈ m.1.support
      · exact (Finset.single_le_sum (f := fun x => m.1 x) (fun _ _ => Nat.zero_le _) hv).trans hdeg_m
      · rw [Finsupp.notMem_support_iff.mp hv]; exact Nat.zero_le D
    let k0 : Fin (2 * D + 1) := ⟨D + m.1 (Sum.inl (0, 0)) - m.1 (Sum.inr (0, 0)), by omega⟩
    rw [Finset.sum_eq_single k0]
    · have hk0_eq : (m.1 (Sum.inl (0, 0)) : ℤ) - (m.1 (Sum.inr (0, 0)) : ℤ) = (k0.1 : ℤ) - (D : ℤ) := by
        dsimp only [k0]; omega
      rw [ite_eq_left_iff.mpr (fun h => (h hk0_eq).elim)]
      have hpow : u.val ^ k0.1 = u.val ^ D * evalGL (redMatInvPoly ℓ (canonOfMono m.1)) (diagTorusGL u) := by
        unfold redMatInvPoly canonOfMono evalGL evalMatInv
        split_ifs with hle
        · simp only [map_pow, MvPolynomial.map_X, MvPolynomial.eval_X, diagTorusGL,
            Matrix.diagonal_apply_eq, Matrix.cons_val_zero]
          rw [← pow_add]
          congr 1; dsimp only [k0]; omega
        · simp only [map_pow, MvPolynomial.map_X, MvPolynomial.eval_X, diagTorusGL,
            Matrix.diagonal_apply_eq, Matrix.cons_val_zero]
          have hsplit : k0.1 + (m.1 (Sum.inr (0, 0)) - m.1 (Sum.inl (0, 0))) = D := by
            dsimp only [k0]; omega
          have hpowD : u.val ^ D = u.val ^ k0.1 * u.val ^ (m.1 (Sum.inr (0, 0)) - m.1 (Sum.inl (0, 0))) := by
            rw [← pow_add, hsplit]
          have hcancel : u.val ^ D * u.inv ^ (m.1 (Sum.inr (0, 0)) - m.1 (Sum.inl (0, 0))) = u.val ^ k0.1 := by
            rw [hpowD, mul_assoc, ← mul_pow, u.val_inv, one_pow, mul_one]
          exact hcancel.symm
      rw [hpow]; ring
    · intro k _ hkne
      have hneq : ¬ ((m.1 (Sum.inl (0, 0)) : ℤ) - (m.1 (Sum.inr (0, 0)) : ℤ) = (k.1 : ℤ) - (D : ℤ)) := by
        intro heq; apply hkne; ext; dsimp only [k0]; omega
      rw [ite_eq_right_iff.mpr (fun h => (hneq h).elim), zero_mul]
    · intro hk0; exact (hk0 (Finset.mem_univ k0)).elim
  have hR_vanish : ∀ u : (ZMod ℓ)ˣ, evalGL R (diagTorusGL u) = 0 := by
    intro u
    rw [← hsub_eq]
    have hlin : evalGL (g - (Finset.univ.sum fun m : diagMonoValid D =>
        MvPolynomial.C (g.coeff m.1) * redMatInvPoly ℓ (basisPolyOfMono m.1))) (diagTorusGL u) =
        evalGL g (diagTorusGL u) - Finset.univ.sum fun m : diagMonoValid D =>
          g.coeff m.1 * evalGL (redMatInvPoly ℓ (basisPolyOfMono m.1)) (diagTorusGL u) := by
      unfold evalGL evalMatInv
      simp only [map_sub, map_sum, map_mul, MvPolynomial.eval_C]
    rw [hlin, diagBlockProj_vanish_on_torus f hvanish u]
    have hsum0 : (Finset.univ.sum fun m : diagMonoValid D =>
        g.coeff m.1 * evalGL (redMatInvPoly ℓ (basisPolyOfMono m.1)) (diagTorusGL u)) = 0 := by
      refine Finset.sum_eq_zero fun m _ => ?_
      have hb0 : evalGL (redMatInvPoly ℓ (basisPolyOfMono m.1)) (diagTorusGL u) = 0 := by
        unfold redMatInvPoly basisPolyOfMono
        rw [map_sub, evalGL, evalMatInv, map_sub]
        exact sub_eq_zero.mpr (eval_diagMono_torus u m.1 (diagMonoValid_support_diag m.2))
      rw [hb0, mul_zero]
    rw [hsum0, sub_zero]
  have hP_zero : P = 0 := by
    by_contra hPne
    have hdeg_le : P.natDegree ≤ 2 * D :=
      Polynomial.natDegree_sum_le_of_forall_le _ _ fun k _ =>
        (Polynomial.natDegree_monomial_le _).trans (by omega)
    have hroots_le : P.roots.card ≤ 2 * D := (Polynomial.card_roots' P).trans hdeg_le
    let nz : Finset (ZMod ℓ) := Finset.univ.filter fun x : ZMod ℓ => x ≠ 0
    have hsub : nz.val ⊆ P.roots := by
      intro x hx
      have hx_ne : x ≠ 0 := (Finset.mem_filter.mp (Finset.mem_def.mpr hx)).2
      rw [Polynomial.mem_roots hPne]
      exact (hP_eval (Units.mk0 x hx_ne)).trans (by rw [hR_vanish, mul_zero])
    have hcard_le : nz.card ≤ P.roots.card :=
      Multiset.card_le_card ((Multiset.le_iff_subset nz.nodup).mpr hsub)
    have hnz_card : nz.card = ℓ - 1 := by
      have hcomp : nz = Finset.univ.erase (0 : ZMod ℓ) := by ext x; simp [nz]
      rw [hcomp, Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, ZMod.card]
    omega
  have hcoeffP_zero : ∀ k : Fin (2 * D + 1), coeffP k = 0 := by
    intro k
    have hck : P.coeff k.1 = 0 := by rw [hP_zero, Polynomial.coeff_zero]
    rw [← hck]
    dsimp only [P]
    rw [Polynomial.finsetSum_coeff]
    rw [Finset.sum_eq_single k]
    · simp
    · intro j _ hjk
      have hne : j.1 ≠ k.1 := fun h => hjk (Fin.ext h)
      simp [Polynomial.coeff_monomial, hne]
    · intro hk; exact (hk (Finset.mem_univ k)).elim
  have hR_zero : R = 0 := by
    have hsplit : R = Finset.univ.sum fun k : Fin (2 * D + 1) =>
        MvPolynomial.C (coeffP k) *
          (if D ≤ k.1 then
            (MvPolynomial.X (Sum.inl (0, 0)) : MvPolynomial (MatInvVar 2) (ZMod ℓ)) ^ (k.1 - D)
           else
            (MvPolynomial.X (Sum.inr (0, 0)) : MvPolynomial (MatInvVar 2) (ZMod ℓ)) ^ (D - k.1)) := by
      dsimp only [R]
      simp_rw [coeffP, map_sum, Finset.sum_mul]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun m _ => ?_
      have hdeg_m : m.1.sum (fun _ e => e) ≤ D := (Finset.mem_filter.mp m.2).2
      have ha_le : m.1 (Sum.inl (0, 0)) ≤ D := by
        by_cases hv : (Sum.inl (0, 0) : MatInvVar 2) ∈ m.1.support
        · exact (Finset.single_le_sum (f := fun x => m.1 x) (fun _ _ => Nat.zero_le _) hv).trans hdeg_m
        · rw [Finsupp.notMem_support_iff.mp hv]; exact Nat.zero_le D
      have hb_le : m.1 (Sum.inr (0, 0)) ≤ D := by
        by_cases hv : (Sum.inr (0, 0) : MatInvVar 2) ∈ m.1.support
        · exact (Finset.single_le_sum (f := fun x => m.1 x) (fun _ _ => Nat.zero_le _) hv).trans hdeg_m
        · rw [Finsupp.notMem_support_iff.mp hv]; exact Nat.zero_le D
      let k0 : Fin (2 * D + 1) := ⟨D + m.1 (Sum.inl (0, 0)) - m.1 (Sum.inr (0, 0)), by omega⟩
      rw [Finset.sum_eq_single k0]
      · have hk0_eq : (m.1 (Sum.inl (0, 0)) : ℤ) - (m.1 (Sum.inr (0, 0)) : ℤ) = (k0.1 : ℤ) - (D : ℤ) := by
          dsimp only [k0]; omega
        rw [ite_eq_left_iff.mpr (fun h => (h hk0_eq).elim)]
        congr 1
        unfold redMatInvPoly canonOfMono
        by_cases hle : m.1 (Sum.inr (0, 0)) ≤ m.1 (Sum.inl (0, 0))
        · have hDk : D ≤ k0.1 := by dsimp only [k0]; omega
          rw [ite_eq_left_iff.mpr (fun h => (h hle).elim), ite_eq_left_iff.mpr (fun h => (h hDk).elim),
            map_pow, MvPolynomial.map_X]
          congr 1; dsimp only [k0]; omega
        · have hDk : ¬ (D ≤ k0.1) := by dsimp only [k0]; omega
          rw [ite_eq_right_iff.mpr (fun h => (hle h).elim), ite_eq_right_iff.mpr (fun h => (hDk h).elim),
            map_pow, MvPolynomial.map_X]
          congr 1; dsimp only [k0]; omega
      · intro k _ hkne
        have hneq : ¬ ((m.1 (Sum.inl (0, 0)) : ℤ) - (m.1 (Sum.inr (0, 0)) : ℤ) = (k.1 : ℤ) - (D : ℤ)) := by
          intro heq; apply hkne; ext; dsimp only [k0]; omega
        rw [ite_eq_right_iff.mpr (fun h => (hneq h).elim), map_zero, zero_mul]
      · intro hk0; exact (hk0 (Finset.mem_univ k0)).elim
    rw [hsplit]
    exact Finset.sum_eq_zero fun k _ => by rw [hcoeffP_zero k, map_zero, zero_mul]
  exact sub_eq_zero.mp (hsub_eq.trans hR_zero)

def posRankStableKernelWitness (k : ℕ) : StableKernelInputFromTorusSeparation k where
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

/-- Concrete positive-rank (`n = 2`) `ResidualEquationsInputFromBlockProj 2` on `M = 𝔾_m × {1}`. -/
noncomputable def posRankResidualInput : ResidualEquationsInputFromBlockProj 2 where
  M_complex := posRankMComplex
  M_padic := posRankMPadic
  Gamma := posRankMPadic
  hGamma_le_M := fun _ _ => le_rfl
  hIntegral_vanishes_on_red := fun ℓ _ D F hF => by
    refine ⟨?_, ?_⟩
    · refine (Finset.sup_mono fun m hm => ?_).trans hF.1
      rw [MvPolynomial.mem_support_iff] at hm ⊢
      unfold redMatInvPoly at hm
      rw [MvPolynomial.coeff_map] at hm
      exact fun h0 => hm (by simp [h0])
    · intro g hg
      rw [reducedImage_posRankMPadic] at hg
      rcases hg with ⟨u, rfl⟩
      let P_Z : Polynomial ℤ :=
        F.support.sum fun m =>
          let a0 := m (Sum.inl (0, 0))
          let b0 := m (Sum.inr (0, 0))
          if m (Sum.inl (0, 1)) = 0 ∧ m (Sum.inl (1, 0)) = 0 ∧
             m (Sum.inr (0, 1)) = 0 ∧ m (Sum.inr (1, 0)) = 0 then
            Polynomial.monomial (D + a0 - b0) (F.coeff m)
          else 0
      have hPZ_eval : ∀ (R : Type) [CommRing R] (x : Rˣ),
          (P_Z.map (Int.castRingHom R)).eval x.val =
            x.val ^ D * evalGL (MvPolynomial.map (Int.castRingHom R) F) (diagTorusGL x) := by
        intro R _ x
        dsimp only [P_Z]
        rw [Polynomial.map_sum, Polynomial.eval_finsetSum]
        unfold evalGL evalMatInv
        conv_rhs => rw [MvPolynomial.as_sum F]
        rw [map_sum, map_sum, Finset.mul_sum]
        refine Finset.sum_congr rfl fun m hm => ?_
        have hm_deg : m.sum (fun _ e => e) ≤ D :=
          (Finset.le_sup (f := fun s : MatInvVar 2 →₀ ℕ => s.sum fun _ e => e) hm).trans hF.1
        have ha_le : m (Sum.inl (0, 0)) ≤ D := by
          by_cases hv : (Sum.inl (0, 0) : MatInvVar 2) ∈ m.support
          · exact (Finset.single_le_sum (f := fun y => m y) (fun _ _ => Nat.zero_le _) hv).trans hm_deg
          · rw [Finsupp.notMem_support_iff.mp hv]; exact Nat.zero_le D
        have hb_le : m (Sum.inr (0, 0)) ≤ D := by
          by_cases hv : (Sum.inr (0, 0) : MatInvVar 2) ∈ m.support
          · exact (Finset.single_le_sum (f := fun y => m y) (fun _ _ => Nat.zero_le _) hv).trans hm_deg
          · rw [Finsupp.notMem_support_iff.mp hv]; exact Nat.zero_le D
        split_ifs with hoff
        · rw [Polynomial.map_monomial, Polynomial.eval_monomial]
          rw [MvPolynomial.map_monomial, MvPolynomial.eval_monomial, Finsupp.prod]
          let S : Finset (MatInvVar 2) :=
            {Sum.inl (0, 0), Sum.inl (1, 1), Sum.inr (0, 0), Sum.inr (1, 1)}
          have hsub : m.support ⊆ S := by
            intro v hv
            have hne : m v ≠ 0 := Finsupp.mem_support_iff.mp hv
            rcases v with ⟨i, j⟩ | ⟨i, j⟩ <;> fin_cases i <;> fin_cases j <;>
              simp_all [S]
          rw [Finset.prod_subset hsub (fun v _ hv => by
            rw [Finsupp.notMem_support_iff.mp hv]; simp)]
          simp only [S, Finset.mem_insert, Finset.mem_singleton, Finset.prod_insert,
            Finset.prod_singleton, diagTorusGL, Matrix.diagonal_apply_eq,
            Matrix.cons_val_zero, Matrix.cons_val_one, one_pow, mul_one, one_mul,
            reduceCtorEq, Sum.inl.injEq, Sum.inr.injEq, Prod.mk.injEq,
            Fin.isValue, zero_ne_one, and_self, or_self, not_false_eq_true,
            Int.coe_castRingHom]
          have hpow : x.val ^ (D + m (Sum.inl (0, 0)) - m (Sum.inr (0, 0))) =
              x.val ^ D * (x.val ^ m (Sum.inl (0, 0)) * x.inv ^ m (Sum.inr (0, 0))) := by
            by_cases hle : m (Sum.inr (0, 0)) ≤ m (Sum.inl (0, 0))
            · have h1 : D + m (Sum.inl (0, 0)) - m (Sum.inr (0, 0)) =
                  D + (m (Sum.inl (0, 0)) - m (Sum.inr (0, 0))) := by omega
              have h2 : m (Sum.inl (0, 0)) =
                  (m (Sum.inl (0, 0)) - m (Sum.inr (0, 0))) + m (Sum.inr (0, 0)) :=
                (Nat.sub_add_cancel hle).symm
              rw [h1, pow_add]
              conv_rhs => rw [h2, pow_add, mul_assoc, ← mul_pow, x.val_inv, one_pow, mul_one]
            · have h1 : (D + m (Sum.inl (0, 0)) - m (Sum.inr (0, 0))) +
                  (m (Sum.inr (0, 0)) - m (Sum.inl (0, 0))) = D := by omega
              have h2 : m (Sum.inl (0, 0)) + (m (Sum.inr (0, 0)) - m (Sum.inl (0, 0))) =
                  m (Sum.inr (0, 0)) := by omega
              have hpow_b : x.inv ^ m (Sum.inr (0, 0)) =
                  x.inv ^ m (Sum.inl (0, 0)) * x.inv ^ (m (Sum.inr (0, 0)) - m (Sum.inl (0, 0))) := by
                rw [← pow_add, h2]
              have hcancel : x.val ^ m (Sum.inl (0, 0)) * x.inv ^ m (Sum.inr (0, 0)) =
                  x.inv ^ (m (Sum.inr (0, 0)) - m (Sum.inl (0, 0))) := by
                rw [hpow_b, ← mul_assoc, ← mul_pow, x.val_inv, one_pow, one_mul]
              rw [hcancel]
              have hpow_D : x.val ^ D =
                  x.val ^ (D + m (Sum.inl (0, 0)) - m (Sum.inr (0, 0))) *
                    x.val ^ (m (Sum.inr (0, 0)) - m (Sum.inl (0, 0))) := by
                rw [← pow_add, h1]
              have hcancel2 : x.val ^ D * x.inv ^ (m (Sum.inr (0, 0)) - m (Sum.inl (0, 0))) =
                  x.val ^ (D + m (Sum.inl (0, 0)) - m (Sum.inr (0, 0))) := by
                rw [hpow_D, mul_assoc, ← mul_pow, x.val_inv, one_pow, mul_one]
              exact hcancel2.symm
          have hpow' : (F.coeff m : R) * x.val ^ (D + m (Sum.inl (0, 0)) - m (Sum.inr (0, 0))) =
              x.val ^ D * ((F.coeff m : R) * (x.val ^ m (Sum.inl (0, 0)) * x.inv ^ m (Sum.inr (0, 0)))) := by
            rw [hpow]; ring
          exact hpow'
        · simp only [Polynomial.map_zero, Polynomial.eval_zero, MvPolynomial.map_monomial,
            MvPolynomial.eval_monomial, Finsupp.prod]
          have hex : ∃ v ∈ m.support,
              v = Sum.inl (0, 1) ∨ v = Sum.inl (1, 0) ∨ v = Sum.inr (0, 1) ∨ v = Sum.inr (1, 0) := by
            by_cases h1 : m (Sum.inl (0, 1)) ≠ 0
            · exact ⟨Sum.inl (0, 1), Finsupp.mem_support_iff.mpr h1, Or.inl rfl⟩
            by_cases h2 : m (Sum.inl (1, 0)) ≠ 0
            · exact ⟨Sum.inl (1, 0), Finsupp.mem_support_iff.mpr h2, Or.inr (Or.inl rfl)⟩
            by_cases h3 : m (Sum.inr (0, 1)) ≠ 0
            · exact ⟨Sum.inr (0, 1), Finsupp.mem_support_iff.mpr h3, Or.inr (Or.inr (Or.inl rfl))⟩
            by_cases h4 : m (Sum.inr (1, 0)) ≠ 0
            · exact ⟨Sum.inr (1, 0), Finsupp.mem_support_iff.mpr h4, Or.inr (Or.inr (Or.inr rfl))⟩
            exact (hoff ⟨not_not.mp h1, not_not.mp h2, not_not.mp h3, not_not.mp h4⟩).elim
          rcases hex with ⟨v, hv_mem, hv_off⟩
          have hm_pos : m v ≠ 0 := Finsupp.mem_support_iff.mp hv_mem
          rw [Finset.prod_eq_zero hv_mem]
          · rw [mul_zero, mul_zero]
          · rcases hv_off with rfl | rfl | rfl | rfl <;>
              (change (0 : R) ^ m _ = 0; exact zero_pow hm_pos)
      have hPZ_zero : P_Z = 0 := by
        by_contra hne
        have hPC_ne : P_Z.map (Int.castRingHom ℂ) ≠ 0 := fun h0 =>
          hne (Polynomial.map_injective (Int.castRingHom ℂ) Int.cast_injective
            (by rw [h0, Polynomial.map_zero]))
        have hinf : ∀ k : ℕ, ((k + 1 : ℕ) : ℂ) ∈ (P_Z.map (Int.castRingHom ℂ)).roots := by
          intro k
          rw [Polynomial.mem_roots hPC_ne]
          have hk_ne : ((k + 1 : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero k)
          have h1 := hPZ_eval ℂ (Units.mk0 ((k + 1 : ℕ) : ℂ) hk_ne)
          have h2 := hF.2 (diagTorusGL (Units.mk0 ((k + 1 : ℕ) : ℂ) hk_ne)) ⟨_, rfl⟩
          exact h1.trans (by rw [h2, mul_zero])
        let S : Finset ℂ := (Finset.range ((P_Z.map (Int.castRingHom ℂ)).roots.card + 1)).image
          fun k : ℕ => ((k + 1 : ℕ) : ℂ)
        have hS_card : S.card = (P_Z.map (Int.castRingHom ℂ)).roots.card + 1 := by
          rw [Finset.card_image_of_injective _ (fun a b h => by
            have : a + 1 = b + 1 := Nat.cast_injective h
            omega), Finset.card_range]
        have hS_sub : S.val ⊆ (P_Z.map (Int.castRingHom ℂ)).roots := by
          intro x hx
          rcases Finset.mem_image.mp (Finset.mem_def.mpr hx) with ⟨k, _, rfl⟩
          exact hinf k
        have hle : S.card ≤ (P_Z.map (Int.castRingHom ℂ)).roots.card :=
          Multiset.card_le_card ((Multiset.le_iff_subset S.nodup).mpr hS_sub)
        omega
      have hZMod := hPZ_eval (ZMod ℓ) u
      rw [hPZ_zero, Polynomial.map_zero, Polynomial.eval_zero] at hZMod
      have huD_ne : u.val ^ D ≠ 0 := pow_ne_zero D (Units.ne_zero u)
      exact (mul_eq_zero.mp hZMod.symm).resolve_left huD_ne
  weights := fun _ => {0}
  badFrobFactor := fun _ => 1
  hbadFrobFactor_pos := fun _ => Nat.zero_lt_one
  frobCharPoly := fun _ _ => Polynomial.X - 1
  hfrob_coprime := fun _ i j hi hj hne => by
    simp only [Finset.mem_singleton] at hi hj
    exact (hne (hi.trans hj.symm)).elim
  frobOp := fun _ _ _ _ => LinearMap.id
  hfrobOp_preserves := fun _ _ _ _ _ hf => hf
  hfrobOp_annihil := fun _ _ _ _ _ _ => by simp
  auxRank := fun D _ => (diagMonoValid D).card
  auxInput := fun D _ => posRankStableKernelWitness (diagMonoValid D).card
  auxMinor := fun D _ => ((2 * D + 1).factorial : ℤ)
  hauxMinor_ne := fun D _ _ => Int.natCast_ne_zero.mpr (Nat.factorial_ne_zero _)
  psi := fun D _ =>
    let e := (diagMonoValid D).equivFin
    { toFun := fun v => Finset.univ.sum fun i : Fin (diagMonoValid D).card =>
        MvPolynomial.C (v i) * basisPolyOfMono (e.symm i).1
      map_add' := fun v w => by
        simp only [Pi.add_apply, map_add, add_mul, Finset.sum_add_distrib]
      map_smul' := fun c v => by
        simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, map_mul, mul_assoc,
          ← Finset.mul_sum, MvPolynomial.smul_eq_C_mul] }
  hpsi_lam := fun D _ v => by
    dsimp only [posRankStableKernelWitness, LinearMap.zero_apply, LinearMap.coe_mk, AddHom.coe_mk]
    symm
    unfold evalMatInv
    rw [map_sum]
    refine Finset.sum_eq_zero fun i _ => ?_
    rw [map_mul]
    have h1Z : evalMatInv (basisPolyOfMono (((diagMonoValid D).equivFin.symm i).1)) 1 1 = 0 := by
      have hdiag := diagMonoValid_support_diag (((diagMonoValid D).equivFin.symm i).2)
      unfold basisPolyOfMono canonOfMono evalMatInv
      rw [map_sub, MvPolynomial.eval_monomial, one_mul, Finsupp.prod]
      rw [Finset.prod_eq_one]
      · split_ifs <;> simp
      · intro v hv
        rcases hdiag v hv with rfl | rfl | rfl | rfl <;> simp
    change MvPolynomial.eval _ (MvPolynomial.C (v i)) *
      evalMatInv (basisPolyOfMono (((diagMonoValid D).equivFin.symm i).1)) 1 1 = 0
    rw [h1Z, mul_zero]
  hpsi_annihilator := fun D _ _ v _ => by
    refine ⟨?_, ?_⟩
    · refine (MvPolynomial.totalDegree_finsetSum _ _).trans ?_
      rw [Finset.sup_le_iff]
      intro i _
      refine (MvPolynomial.totalDegree_mul _ _).trans ?_
      rw [MvPolynomial.totalDegree_C, zero_add]
      exact basisPolyOfMono_totalDegree_le (((diagMonoValid D).equivFin.symm i).2)
    · intro g hg
      simp only [LinearMap.coe_mk, AddHom.coe_mk, evalGL, evalMatInv, map_sum, map_mul]
      refine Finset.sum_eq_zero fun i _ => ?_
      have h0 := (basisPolyOfMono_mem_integralRelations (((diagMonoValid D).equivFin.symm i).2)).2 g hg
      change _ * evalGL (MvPolynomial.map (Int.castRingHom ℂ) _) g = 0
      rw [h0, mul_zero]
  blockId := fun i => i.val
  hOffBlock_vanish := by
    intro a b hab g hg
    rcases hg with ⟨u, rfl⟩
    fin_cases a <;> fin_cases b <;> simp_all [diagTorusHom, diagTorusGL]
  hpsi_deg := fun D _ _ i => by
    simp only [LinearMap.coe_mk, AddHom.coe_mk]
    rw [Finset.sum_eq_single i]
    · simp only [Pi.single_eq_same, map_one, one_mul]
      exact basisPolyOfMono_totalDegree_le (((diagMonoValid D).equivFin.symm i).2)
    · intro j _ hji; simp [Pi.single_eq_of_ne hji]
    · intro hi; exact (hi (Finset.mem_univ i)).elim
  hpsi_block_proj_surj := fun D _ _ ℓ _ _ _ hndvd f hf _ => by
    have hprime : Nat.Prime ℓ := Fact.out
    have hℓ_gt : 2 * D + 1 < ℓ := by
      by_contra hle
      push Not at hle
      have hdvd : ℓ ∣ (2 * D + 1).factorial := hprime.dvd_factorial.mpr hle
      exact hndvd (Int.natCast_dvd_natCast.mpr hdvd)
    have hvanish : ∀ u : (ZMod ℓ)ˣ, evalGL f (diagTorusGL u) = 0 := fun u =>
      hf.2 (diagTorusGL u) (by rw [reducedImage_posRankMPadic]; exact ⟨u, rfl⟩)
    rcases diagBlockProj_in_basis_span hℓ_gt f hf.1 hvanish with ⟨w, hw⟩
    let e := (diagMonoValid D).equivFin
    refine ⟨fun i => w (e.symm i), ?_⟩
    rw [hw]
    refine Fintype.sum_equiv e _ _ (fun m => ?_)
    dsimp only
    simp only [Equiv.symm_apply_apply, LinearMap.coe_mk, AddHom.coe_mk]
    congr 2
    rw [Finset.sum_eq_single (e m)]
    · simp only [Pi.single_eq_same, map_one, one_mul]
      dsimp only [e]; rw [Equiv.symm_apply_apply]
    · intro j _ hje; simp [Pi.single_eq_of_ne hje]
    · intro hm; exact (hm (Finset.mem_univ _)).elim
  hpsi_equivariant := by
    intro D j _ ℓ _ _
    refine ⟨1, 1, (reducedImage (posRankMPadic ℓ)).one_mem, fun w x => ?_⟩
    simp only [one_mul, mul_one, LinearMap.id_apply, posRankStableKernelWitness]

/-- Concrete positive-rank (`n = 2`) `FinitelyGeneratedSpecializationInputC97 2`. -/
noncomputable def posRankFGInput : FinitelyGeneratedSpecializationInputC97 2 where
  specialRes := posRankResidualInput
  GammaGeneric := posRankMPadic
  hSpecial_le_Generic := fun _ _ => le_rfl
  hGeneric_le_M := fun _ _ => le_rfl
  hGeneric_integral_vanish := posRankResidualInput.hIntegral_vanishes_on_red

/-! #### Part 2: Compact `ℤ_[ℓ]ˣ` Torus & `TorusQuotientInputC97 2` (`dimT = 1`) -/

private theorem padic_one_add_pow_prime_dvd {ℓ : ℕ} [Fact ℓ.Prime] {k : ℕ} (hk : 1 ≤ k)
    {y : ℤ_[ℓ]} :
    ((ℓ : ℤ_[ℓ]) ^ (k + 1)) ∣ ((1 + (ℓ : ℤ_[ℓ]) ^ k * y) ^ ℓ - 1) := by
  rw [add_pow]
  have hsplit : (∑ m ∈ Finset.range (ℓ + 1),
      (1 : ℤ_[ℓ]) ^ m * ((ℓ : ℤ_[ℓ]) ^ k * y) ^ (ℓ - m) * (ℓ.choose m : ℤ_[ℓ])) - 1 =
      ∑ m ∈ Finset.range ℓ, ((ℓ : ℤ_[ℓ]) ^ k * y) ^ (ℓ - m) * (ℓ.choose m : ℤ_[ℓ]) := by
    rw [Finset.sum_range_succ]
    simp
  rw [hsplit]
  refine Finset.dvd_sum fun m hm => ?_
  have hm_lt : m < ℓ := Finset.mem_range.mp hm
  by_cases hm0 : m = 0
  · subst hm0
    have hge : k + 1 ≤ k * ℓ := by
      have hℓ2 : 2 ≤ ℓ := (Fact.out : Nat.Prime ℓ).two_le
      nlinarith
    rw [Nat.sub_zero, Nat.choose_zero_right, Nat.cast_one, mul_one, mul_pow, ← pow_mul]
    exact dvd_mul_of_dvd_left (pow_dvd_pow (ℓ : ℤ_[ℓ]) hge) _
  · have hp : Nat.Prime ℓ := Fact.out
    have hch : ℓ ∣ ℓ.choose m := hp.dvd_choose_self hm0 hm_lt
    rcases hch with ⟨c, hc⟩
    have hpow_dvd : (ℓ : ℤ_[ℓ]) ^ k ∣ ((ℓ : ℤ_[ℓ]) ^ k * y) ^ (ℓ - m) :=
      (dvd_mul_right _ _).trans (dvd_pow_self _ (by omega))
    rcases hpow_dvd with ⟨q, hq⟩
    refine ⟨q * (c : ℤ_[ℓ]), ?_⟩
    rw [hq, hc, Nat.cast_mul, pow_succ]
    ring

private theorem padic_pow_prime_tendsto_one {ℓ : ℕ} [Fact ℓ.Prime]
    (a : ℤ_[ℓ]) (ha : PadicInt.toZMod (p := ℓ) a = 1) :
    Filter.Tendsto (fun m : ℕ => a ^ (ℓ ^ m)) Filter.atTop (nhds (1 : ℤ_[ℓ])) := by
  have hstep : ∀ m : ℕ, ((ℓ : ℤ_[ℓ]) ^ (m + 1)) ∣ (a ^ (ℓ ^ m) - 1) := by
    intro m
    induction m with
    | zero =>
      rw [pow_zero, pow_one, pow_one]
      have hker : a - 1 ∈ RingHom.ker (PadicInt.toZMod : ℤ_[ℓ] →+* ZMod ℓ) := by
        show PadicInt.toZMod (a - 1) = 0
        rw [map_sub, map_one, ha, sub_self]
      rw [PadicInt.ker_toZMod, PadicInt.maximalIdeal_eq_span_p, Ideal.mem_span_singleton] at hker
      exact hker
    | succ m ih =>
      rcases ih with ⟨y, hy⟩
      have hxm : a ^ (ℓ ^ m) = 1 + (ℓ : ℤ_[ℓ]) ^ (m + 1) * y := by linear_combination hy
      have hpow_rw : a ^ (ℓ ^ (m + 1)) = (a ^ (ℓ ^ m)) ^ ℓ := by rw [pow_succ, pow_mul]
      rw [hpow_rw, hxm]
      exact padic_one_add_pow_prime_dvd (Nat.succ_pos m)
  rw [Metric.tendsto_atTop]
  intro ε hε
  have hℓ1 : (1 : ℝ) < (ℓ : ℝ) := by exact_mod_cast (Fact.out : Nat.Prime ℓ).one_lt
  have ht : Filter.Tendsto (fun m : ℕ => ((ℓ : ℝ)⁻¹) ^ (m + 1)) Filter.atTop (nhds 0) :=
    (tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity) (inv_lt_one_of_one_lt₀ hℓ1)).comp
      (Filter.tendsto_add_atTop_nat 1)
  rcases Metric.tendsto_atTop.mp ht ε hε with ⟨M, hM⟩
  refine ⟨M, fun m hm => ?_⟩
  rw [dist_eq_norm]
  have hnorm_le : ‖a ^ (ℓ ^ m) - 1‖ ≤ ((ℓ : ℝ)⁻¹) ^ (m + 1) := by
    rcases hstep m with ⟨q, hq⟩
    rw [hq, norm_mul, norm_pow, PadicInt.norm_p]
    calc ((ℓ : ℝ)⁻¹) ^ (m + 1) * ‖q‖ ≤ ((ℓ : ℝ)⁻¹) ^ (m + 1) * 1 :=
          mul_le_mul_of_nonneg_left (PadicInt.norm_le_one q) (by positivity)
      _ = ((ℓ : ℝ)⁻¹) ^ (m + 1) := mul_one _
  have hM' := hM m hm
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)] at hM'
  exact lt_of_le_of_lt hnorm_le hM'

private theorem padic_ker_pro_l (ℓ : ℕ) [Fact ℓ.Prime]
    (x : ℤ_[ℓ]ˣ) (hx : Units.map (PadicInt.toZMod (p := ℓ)).toMonoidHom x = 1) :
    Filter.Tendsto (fun m : ℕ => x ^ (ℓ ^ m)) Filter.atTop (nhds 1) := by
  have h1 : PadicInt.toZMod (p := ℓ) x.val = 1 := congrArg Units.val hx
  have h2 : PadicInt.toZMod (p := ℓ) x.inv = 1 := by
    have hmul := congrArg (PadicInt.toZMod (p := ℓ)) x.val_inv
    rw [map_mul, map_one, h1, one_mul] at hmul
    exact hmul
  rw [(Units.isInducing_embedProduct (M := ℤ_[ℓ])).tendsto_nhds_iff]
  have hv := padic_pow_prime_tendsto_one x.val h1
  have hi := MulOpposite.continuous_op.continuousAt.tendsto.comp (padic_pow_prime_tendsto_one x.inv h2)
  have hpair : Filter.Tendsto (fun m : ℕ => (x.val ^ (ℓ ^ m), MulOpposite.op (x.inv ^ (ℓ ^ m))))
      Filter.atTop (nhds ((1 : ℤ_[ℓ]), MulOpposite.op (1 : ℤ_[ℓ]))) := by
    rw [nhds_prod_eq]
    exact hv.prodMk hi
  refine hpair.congr fun m => ?_
  change (x.val ^ (ℓ ^ m), MulOpposite.op (x.inv ^ (ℓ ^ m))) =
    ((x ^ (ℓ ^ m) : ℤ_[ℓ]ˣ).val, MulOpposite.op (x ^ (ℓ ^ m) : ℤ_[ℓ]ˣ).inv)
  refine Prod.ext (Units.val_pow_eq_pow_val x (ℓ ^ m)).symm ?_
  congr 1

/-- Concrete positive-rank (`n = 2`, `dimT = 1`) `TorusQuotientInputC97 2`. -/
noncomputable def posRankTorusInput : TorusQuotientInputC97 2 posRankMPadic posRankMPadic where
  dimT := 1
  S_padic := fun _ _ => ⊥
  hS_le_M := fun _ _ => bot_le
  T_padic := fun ℓ _ => ℤ_[ℓ]ˣ
  instGroupT := fun _ _ => inferInstance
  instTopT := fun _ _ => inferInstance
  instTopGroupT := fun ℓ _ =>
    { continuous_mul := by
        rw [(Units.isInducing_embedProduct (M := ℤ_[ℓ])).continuous_iff]
        refine Continuous.prodMk ?_ (MulOpposite.continuous_op.comp ?_)
        · exact (Units.continuous_val.comp continuous_fst).mul (Units.continuous_val.comp continuous_snd)
        · exact (Units.continuous_coe_inv.comp continuous_snd).mul
            (Units.continuous_coe_inv.comp continuous_fst)
      continuous_inv := by
        rw [(Units.isInducing_embedProduct (M := ℤ_[ℓ])).continuous_iff]
        exact Units.continuous_coe_inv.prodMk (MulOpposite.continuous_op.comp Units.continuous_val) }
  instCompactT := fun ℓ _ => compactSpace_units_of_compact_t2 (M := ℤ_[ℓ])
  quotHom := fun ℓ _ =>
    { toFun := fun g =>
        ⟨g.1.val 0 0, g.1.inv 0 0,
         by rcases g.2 with ⟨u, hu⟩; rw [← hu]; exact u.val_inv,
         by rcases g.2 with ⟨u, hu⟩; rw [← hu]; exact u.inv_val⟩
      map_one' := Units.ext rfl
      map_mul' := fun g h => by
        rcases g.2 with ⟨u, hu⟩
        rcases h.2 with ⟨v, hv⟩
        apply Units.ext
        change (g.1 * h.1).val 0 0 = g.1.val 0 0 * h.1.val 0 0
        rw [← hu, ← hv]
        simp [diagTorusHom, diagTorusGL, Matrix.mul_apply] }
  hquotHom_ker := fun ℓ _ => by
    ext g
    simp only [MonoidHom.mem_ker, Subgroup.mem_subgroupOf, Subgroup.mem_bot]
    constructor
    · intro h
      rcases g.2 with ⟨u, hu⟩
      have hu1 : u = 1 := Units.ext (by
        have h00 : g.1.val 0 0 = 1 := congrArg Units.val h
        rw [← hu] at h00
        simpa [diagTorusHom, diagTorusGL] using h00)
      change g.1 = 1
      rw [← hu, hu1, map_one]
    · intro hg
      have hg1 : g.1 = 1 := hg
      apply Units.ext
      change g.1.val 0 0 = 1
      rw [hg1]; rfl
  b_split := 1
  hb_split := Nat.zero_lt_one
  L_T := 2
  C_CM := 1
  hC_CM := Nat.zero_lt_one
  hTorus_good := fun ℓ _ _ _ => by
    refine ⟨ℤ_[ℓ]ˣ, inferInstance, ⊤, MonoidHom.id _, MonoidHom.id _,
      (ZMod ℓ)ˣ, inferInstance, inferInstance,
      Units.map (PadicInt.toZMod (p := ℓ)).toMonoidHom,
      ZMod ℓ, inferInstance,
      { toFun := fun u _ => u
        map_one' := rfl
        map_mul' := fun _ _ => rfl },
      inferInstance, by simp, ?_, padic_toZMod_units_surj ℓ,
      fun t => by simp, ?_, fun x hx => padic_ker_pro_l ℓ x hx,
      fun u v h => congrFun h 0⟩
    · intro u _
      refine ⟨⟨diagTorusHom ℤ_[ℓ] u, ⟨u, rfl⟩⟩, ?_, ?_⟩
      · exact ⟨u, rfl⟩
      · apply Units.ext; rfl
    · have htop : ((MonoidHom.id ℤ_[ℓ]ˣ).range : Set ℤ_[ℓ]ˣ) = Set.univ := by ext x; simp
      rw [htop]
      exact isClosed_univ
  hTorus_bad := fun ℓ _ _ => by
    refine ⟨ℤ_[ℓ]ˣ, inferInstance, ⊤, MonoidHom.id _, inferInstance, ?_, ?_⟩
    · have htop : ((MonoidHom.id ℤ_[ℓ]ˣ).range : Set ℤ_[ℓ]ˣ) = Set.univ := by ext x; simp
      rw [htop]
      exact isOpen_univ
    · intro u _
      refine ⟨⟨diagTorusHom ℤ_[ℓ] u, ⟨u, rfl⟩⟩, ⟨u, rfl⟩, Units.ext rfl⟩

/-! #### Part 3: `SemisimpleReductionInputFromTangentAndBezout 2` (`dimS = 0`) -/

private theorem posRankMPadic_isClosed (ℓ : ℕ) [Fact ℓ.Prime] :
    IsClosed (posRankMPadic ℓ : Set (Matrix.GeneralLinearGroup (Fin 2) ℤ_[ℓ])) := by
  have heq : (posRankMPadic ℓ : Set (Matrix.GeneralLinearGroup (Fin 2) ℤ_[ℓ])) =
      { g | g.val 0 1 = 0 ∧ g.val 1 0 = 0 ∧ g.val 1 1 = 1 } := by
    ext g
    constructor
    · rintro ⟨u, rfl⟩
      simp [diagTorusHom, diagTorusGL]
    · rintro ⟨h01, h10, h11⟩
      have hmul : g.val 0 0 * g.inv 0 0 = 1 := by
        have h : (g.val * g.inv) 0 0 = (1 : Matrix (Fin 2) (Fin 2) ℤ_[ℓ]) 0 0 :=
          congrFun (congrFun g.val_inv 0) 0
        simp only [Matrix.mul_apply, Fin.sum_univ_two, h01, zero_mul, add_zero,
          Matrix.one_apply_eq] at h
        exact h
      have hmul' : g.inv 0 0 * g.val 0 0 = 1 := by
        have h : (g.inv * g.val) 0 0 = (1 : Matrix (Fin 2) (Fin 2) ℤ_[ℓ]) 0 0 :=
          congrFun (congrFun g.inv_val 0) 0
        simp only [Matrix.mul_apply, Fin.sum_univ_two, h10, mul_zero, add_zero,
          Matrix.one_apply_eq] at h
        exact h
      refine ⟨⟨g.val 0 0, g.inv 0 0, hmul, hmul'⟩, ?_⟩
      apply Units.ext
      ext i j
      fin_cases i <;> fin_cases j <;>
        simp [diagTorusHom, diagTorusGL, h01, h10, h11]
  rw [heq]
  have hcont : ∀ i j : Fin 2,
      Continuous (fun g : Matrix.GeneralLinearGroup (Fin 2) ℤ_[ℓ] => g.val i j) :=
    fun i j => (continuous_apply j).comp
      ((continuous_apply i).comp (Units.continuous_val (M := Matrix (Fin 2) (Fin 2) ℤ_[ℓ])))
  exact (isClosed_eq (hcont 0 1) continuous_const).inter
    ((isClosed_eq (hcont 1 0) continuous_const).inter (isClosed_eq (hcont 1 1) continuous_const))

/-- Concrete positive-rank (`n = 2`) `SemisimpleReductionInputFromTangentAndBezout 2`. -/
noncomputable def posRankSemisimpleInput :
    SemisimpleReductionInputFromTangentAndBezout 2 posRankMComplex posRankMPadic
      (fun _ _ => ⊥) posRankMPadic where
  dimS := 0
  C_S := 1
  hC_S := Nat.zero_lt_one
  E_def := 1
  J_jordan := 1
  hJ_jordan_pos := le_rfl
  L_S := 5
  hE_lt_LS := by omega
  hJ_lt_LS := by omega
  D_ss := 2
  hD_ss := by norm_num
  hComm_in_S := fun ℓ _ _ g h hg hh => by
    rcases hg with ⟨u, rfl⟩
    rcases hh with ⟨v, rfl⟩
    rw [Subgroup.mem_bot]
    rw [← map_inv, ← map_inv, ← map_mul, ← map_mul, ← map_mul]
    have hcomm : u * v * u⁻¹ * v⁻¹ = 1 := by
      calc u * v * u⁻¹ * v⁻¹ = (u * u⁻¹) * (v * v⁻¹) := by ac_rfl
        _ = 1 := by simp
    rw [hcomm, map_one]
  hNoether_card := fun ℓ _ _ => by
    have h1 : reducedImage (⊥ : Subgroup (Matrix.GeneralLinearGroup (Fin 2) ℤ_[ℓ])) = ⊥ := by
      ext x; simp [reducedImage]
    rw [h1, Subgroup.card_bot, pow_zero, mul_one]
  hJordan_complex := fun m hm G _ => by
    have hm0 : m = 0 := by omega
    subst hm0
    refine ⟨⊤, inferInstance, fun x y => ?_, by simp⟩
    apply Subtype.ext; apply Subtype.ext; apply Units.ext; ext i; exact Fin.elim0 i
  hGamma_closed := fun ℓ _ _ _ => by
    have heq : { A : Matrix (Fin 2) (Fin 2) ℤ_[ℓ] | ∃ g ∈ posRankMPadic ℓ, g.val = A } =
        { A | A 0 1 = 0 ∧ A 1 0 = 0 ∧ A 1 1 = 1 ∧ ‖A 0 0‖ = 1 } := by
      ext A
      constructor
      · rintro ⟨_, ⟨u, rfl⟩, rfl⟩
        exact ⟨rfl, rfl, rfl, PadicInt.isUnit_iff.mp u.isUnit⟩
      · rintro ⟨h01, h10, h11, hnorm⟩
        let u : ℤ_[ℓ]ˣ := (PadicInt.isUnit_iff.mpr hnorm).unit
        refine ⟨diagTorusHom ℤ_[ℓ] u, ⟨u, rfl⟩, ?_⟩
        have hu_val : u.val = A 0 0 := IsUnit.unit_spec _
        ext i j
        fin_cases i <;> fin_cases j <;> simp [diagTorusHom, diagTorusGL, h01, h10, h11, hu_val]
    rw [heq]
    have hcont : ∀ i j : Fin 2, Continuous (fun A : Matrix (Fin 2) (Fin 2) ℤ_[ℓ] => A i j) :=
      fun i j => (continuous_apply j).comp (continuous_apply i)
    exact (isClosed_eq (hcont 0 1) continuous_const).inter
      ((isClosed_eq (hcont 1 0) continuous_const).inter
        ((isClosed_eq (hcont 1 1) continuous_const).inter
          (isClosed_eq (continuous_norm.comp (hcont 0 0)) continuous_const)))
  hLie_tangent := fun ℓ _ _ _ _ => by
    let EqM : Set (MvPolynomial (MatInvVar 2) (ZMod ℓ)) :=
      { MvPolynomial.X (Sum.inl (0, 1)), MvPolynomial.X (Sum.inl (1, 0)),
        MvPolynomial.X (Sum.inl (1, 1)) - 1 }
    let EqS : Set (MvPolynomial (MatInvVar 2) ℤ) :=
      { MvPolynomial.X (Sum.inl (0, 0)) - 1, MvPolynomial.X (Sum.inl (0, 1)),
        MvPolynomial.X (Sum.inl (1, 0)), MvPolynomial.X (Sum.inl (1, 1)) - 1 }
    let LieM : Submodule (ZMod ℓ) (Matrix (Fin 2) (Fin 2) (ZMod ℓ)) :=
      { carrier := { Y | Y 0 1 = 0 ∧ Y 1 0 = 0 ∧ Y 1 1 = 0 }
        zero_mem' := by simp
        add_mem' := fun {a b} ha hb => by simp [ha.1, ha.2.1, ha.2.2, hb.1, hb.2.1, hb.2.2]
        smul_mem' := fun c {a} ha => by simp [ha.1, ha.2.1, ha.2.2] }
    refine ⟨EqM, EqS, LieM, ⊥, Module.finrank_zero_of_subsingleton, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro f hf
      rcases hf with rfl | rfl | rfl
      · exact (MvPolynomial.totalDegree_X _).le
      · exact (MvPolynomial.totalDegree_X _).le
      · exact (MvPolynomial.totalDegree_sub _ _).trans
          (max_le (MvPolynomial.totalDegree_X _).le (by simp))
    · intro f hf h hh
      rw [reducedImage_posRankMPadic] at hh
      rcases hh with ⟨u, rfl⟩
      rcases hf with rfl | rfl | rfl <;>
        simp only [evalGL, evalMatInv, diagTorusHom, diagTorusGL, MonoidHom.coe_mk, OneHom.coe_mk,
          map_sub, map_one, MvPolynomial.eval_X, Matrix.diagonal_apply_eq, Matrix.diagonal_apply_ne,
          Matrix.cons_val_zero, Matrix.cons_val_one, Fin.isValue, ne_eq, zero_ne_one, one_ne_zero,
          not_false_eq_true, sub_self]
    · intro Y hY
      have h01 := hY _ (Or.inl rfl)
      have h10 := hY _ (Or.inr (Or.inl rfl))
      have h11 := hY _ (Or.inr (Or.inr rfl))
      simp only [evalDualTangent, evalGL, evalMatInv, dualTangentGL, dualTangentMat,
        map_sub, map_one, MvPolynomial.map_X, MvPolynomial.eval_X, TrivSqZeroExt.snd_sub,
        TrivSqZeroExt.snd_add, TrivSqZeroExt.snd_inl, TrivSqZeroExt.snd_inr,
        TrivSqZeroExt.snd_one, zero_add, sub_zero] at h01 h10 h11
      exact ⟨h01, h10, h11⟩
    · intro Y hYM hY2
      rw [Submodule.mem_bot]
      have hsq : (Y ^ 2) 0 0 = Y 0 0 * Y 0 0 := by
        rw [sq, Matrix.mul_apply, Fin.sum_univ_two, hYM.1, zero_mul, add_zero]
      have h00 : Y 0 0 = 0 := mul_self_eq_zero.mp (hsq.symm.trans (congrFun (congrFun hY2 0) 0))
      ext i j
      fin_cases i <;> fin_cases j <;> simp [h00, hYM.1, hYM.2.1, hYM.2.2]
    · intro _ _ X hX; rw [Submodule.mem_bot] at hX ⊢; simp [hX]
    · intro F _ Y hY
      rw [Submodule.mem_bot] at hY; subst hY
      have h1 : dualTangentGL (0 : Matrix (Fin 2) (Fin 2) (ZMod ℓ)) = 1 := by
        apply Units.ext; ext i j <;> fin_cases i <;> fin_cases j <;>
          simp [dualTangentGL, dualTangentMat]
      unfold evalDualTangent
      rw [h1]
      have hmap : ∀ P : MvPolynomial (MatInvVar 2) (ZMod ℓ),
          evalGL (MvPolynomial.map (TrivSqZeroExt.inlHom (ZMod ℓ) (ZMod ℓ)) P) 1 =
          TrivSqZeroExt.inl (evalGL P 1) := by
        intro P
        induction P using MvPolynomial.induction_on with
        | C a => simp [evalGL, evalMatInv]
        | add p q hp hq =>
          have h1 : evalGL (MvPolynomial.map (TrivSqZeroExt.inlHom (ZMod ℓ) (ZMod ℓ)) (p + q)) 1 =
              evalGL (MvPolynomial.map (TrivSqZeroExt.inlHom (ZMod ℓ) (ZMod ℓ)) p) 1 +
              evalGL (MvPolynomial.map (TrivSqZeroExt.inlHom (ZMod ℓ) (ZMod ℓ)) q) 1 := by
            unfold evalGL evalMatInv; rw [map_add, map_add]
          have h2 : evalGL (p + q) 1 = evalGL p 1 + evalGL q 1 := by
            unfold evalGL evalMatInv; rw [map_add]
          rw [h1, h2, hp, hq]
          ext <;> simp
        | mul_X p v hp =>
          have hv : evalGL (MvPolynomial.map (TrivSqZeroExt.inlHom (ZMod ℓ) (ZMod ℓ)) (MvPolynomial.X v)) 1 =
              TrivSqZeroExt.inl (evalGL (MvPolynomial.X v) 1) := by
            unfold evalGL evalMatInv
            rw [MvPolynomial.map_X, MvPolynomial.eval_X, MvPolynomial.eval_X]
            rcases v with ⟨i, j⟩ | ⟨i, j⟩ <;> fin_cases i <;> fin_cases j <;> simp
          have h1 : evalGL (MvPolynomial.map (TrivSqZeroExt.inlHom (ZMod ℓ) (ZMod ℓ)) (p * MvPolynomial.X v)) 1 =
              evalGL (MvPolynomial.map (TrivSqZeroExt.inlHom (ZMod ℓ) (ZMod ℓ)) p) 1 *
              evalGL (MvPolynomial.map (TrivSqZeroExt.inlHom (ZMod ℓ) (ZMod ℓ)) (MvPolynomial.X v)) 1 := by
            unfold evalGL evalMatInv; rw [map_mul, map_mul]
          have h2 : evalGL (p * MvPolynomial.X v) 1 = evalGL p 1 * evalGL (MvPolynomial.X v) 1 := by
            unfold evalGL evalMatInv; rw [map_mul]
          rw [h1, h2, hp, hv]
          ext <;> simp
      rw [hmap (redMatInvPoly ℓ F), TrivSqZeroExt.snd_inl]
    · ext Z; simp [Submodule.mem_bot]
    · intro F hF y hy
      rw [Subgroup.mem_bot] at hy; subst hy
      rcases hF with rfl | rfl | rfl | rfl
      · unfold evalGL evalMatInv; rw [map_sub, map_one, map_sub, map_one, MvPolynomial.map_X, MvPolynomial.eval_X]
        change (1 : Matrix (Fin 2) (Fin 2) ℤ_[ℓ]) 0 0 - 1 = 0; simp
      · unfold evalGL evalMatInv; rw [MvPolynomial.map_X, MvPolynomial.eval_X]
        change (1 : Matrix (Fin 2) (Fin 2) ℤ_[ℓ]) 0 1 = 0; simp
      · unfold evalGL evalMatInv; rw [MvPolynomial.map_X, MvPolynomial.eval_X]
        change (1 : Matrix (Fin 2) (Fin 2) ℤ_[ℓ]) 1 0 = 0; simp
      · unfold evalGL evalMatInv; rw [map_sub, map_one, map_sub, map_one, MvPolynomial.map_X, MvPolynomial.eval_X]
        change (1 : Matrix (Fin 2) (Fin 2) ℤ_[ℓ]) 1 1 - 1 = 0; simp
    · intro Y hY
      rw [Submodule.mem_bot]
      have h00 := hY _ (Or.inl rfl)
      have h01 := hY _ (Or.inr (Or.inl rfl))
      have h10 := hY _ (Or.inr (Or.inr (Or.inl rfl)))
      have h11 := hY _ (Or.inr (Or.inr (Or.inr rfl)))
      simp only [evalDualTangent, evalGL, evalMatInv, redMatInvPoly, dualTangentGL, dualTangentMat,
        map_sub, map_one, MvPolynomial.map_X, MvPolynomial.eval_X, TrivSqZeroExt.snd_sub,
        TrivSqZeroExt.snd_add, TrivSqZeroExt.snd_inl, TrivSqZeroExt.snd_inr,
        TrivSqZeroExt.snd_one, zero_add, sub_zero] at h00 h01 h10 h11
      ext i j; fin_cases i <;> fin_cases j <;> simp [h00, h01, h10, h11]
  hExceptional_semisimple := fun ℓ _ _ => by
    refine ⟨?_, posRankMPadic_isClosed ℓ, ?_, ?_⟩
    · have hbot : ((⊥ : Subgroup (Matrix.GeneralLinearGroup (Fin 2) ℤ_[ℓ])) :
          Set (Matrix.GeneralLinearGroup (Fin 2) ℤ_[ℓ])) = {1} := by
        ext x; simp
      rw [hbot]
      exact isClosed_singleton
    · have htan : padicTangentLieSubmodule
          (Subgroup.map (padicGLToQℓ 2 ℓ) (⊥ : Subgroup (Matrix.GeneralLinearGroup (Fin 2) ℤ_[ℓ]))) = ⊥ := by
        rw [Submodule.eq_bot_iff]
        intro X hX
        change X = 0
        refine Submodule.span_induction (p := fun Y _ => Y = 0)
          (fun Y hY => ?_) rfl
          (fun _ _ _ _ ha hb => by rw [ha, hb, add_zero])
          (fun _ _ _ ha => by rw [ha, smul_zero]) hX
        rcases hY with ⟨tSeq, gSeq, _, _, hg, htend⟩
        have hconst : (fun k => (tSeq k)⁻¹ • ((gSeq k).val - 1)) = fun _ => 0 := by
          funext k
          rcases hg k with ⟨u, hu, hu_eq⟩
          have hu1 : u = 1 := hu
          rw [← hu_eq, hu1, map_one, Units.val_one, sub_self, smul_zero]
        rw [hconst] at htend
        exact tendsto_nhds_unique htend tendsto_const_nhds
      rw [htan]
      ext Z; simp
    · intro Γ₀ hΓ₀_open B a hB g hg
      rcases hg with ⟨_, ⟨u, rfl⟩, rfl⟩
      let E00 : Matrix (Fin 2) (Fin 2) ℚ_[ℓ] := Matrix.diagonal ![1, 0]
      let E11 : Matrix (Fin 2) (Fin 2) ℚ_[ℓ] := Matrix.diagonal ![0, 1]
      let c1 : ℚ_[ℓ] := B E00 E11
      let c2 : ℚ_[ℓ] := B E11 E00
      let c0 : ℚ_[ℓ] := B E00 E00 + B E11 E11
      have hB_diag : ∀ x : ℚ_[ℓ]ˣ,
          B (diagTorusGL x).val (diagTorusGL x).inv = c1 * x.val + c0 + c2 * x.inv := by
        intro x
        have hv : (diagTorusGL x).val = x.val • E00 + E11 := by
          ext i j; fin_cases i <;> fin_cases j <;> simp [diagTorusGL, E00, E11]
        have hi : (diagTorusGL x).inv = x.inv • E00 + E11 := by
          ext i j; fin_cases i <;> fin_cases j <;> simp [diagTorusGL, E00, E11]
        rw [hv, hi, map_add, map_smul]
        simp only [LinearMap.add_apply, LinearMap.smul_apply, map_add, map_smul, smul_eq_mul]
        have hinv1 : x.val * x.inv = 1 := x.val_inv
        dsimp only [c1, c2, c0]
        linear_combination (B E00 E00) * hinv1
      have hℓ_pos : (0 : ℝ) < (ℓ : ℝ) := Nat.cast_pos.mpr (Fact.out : Nat.Prime ℓ).pos
      have hℓ1 : (1 : ℝ) < (ℓ : ℝ) := by exact_mod_cast (Fact.out : Nat.Prime ℓ).one_lt
      have hz_isUnit : ∀ m : ℕ, IsUnit ((1 : ℤ_[ℓ]) + (ℓ : ℤ_[ℓ]) ^ (m + 1)) := fun m => by
        rw [PadicInt.isUnit_iff]
        have hlt : ‖(ℓ : ℤ_[ℓ]) ^ (m + 1)‖ < ‖(1 : ℤ_[ℓ])‖ := by
          rw [norm_one, norm_pow, PadicInt.norm_p]
          exact pow_lt_one₀ (by positivity) (inv_lt_one_of_one_lt₀ hℓ1) (Nat.succ_ne_zero m)
        rw [PadicInt.norm_add_eq_max_of_ne (ne_of_gt hlt), max_eq_left hlt.le, norm_one]
      let uSeq : ℕ → ℤ_[ℓ]ˣ := fun m => (hz_isUnit m).unit
      have h1_mem : (1 : posRankMPadic ℓ) ∈ (Γ₀ : Set (posRankMPadic ℓ)) := Γ₀.one_mem
      have hnhds : (Γ₀ : Set (posRankMPadic ℓ)) ∈ nhds (1 : posRankMPadic ℓ) :=
        hΓ₀_open.mem_nhds h1_mem
      have hcont_diag : Continuous (diagTorusHom ℤ_[ℓ]) := by
        rw [Units.isInducing_embedProduct.continuous_iff]
        refine Continuous.prodMk ?_ (MulOpposite.continuous_op.comp ?_)
        · apply continuous_pi; intro i; apply continuous_pi; intro j
          fin_cases i <;> fin_cases j
          · exact Units.continuous_val
          · exact continuous_const
          · exact continuous_const
          · exact continuous_const
        · apply continuous_pi; intro i; apply continuous_pi; intro j
          fin_cases i <;> fin_cases j
          · exact Units.continuous_coe_inv
          · exact continuous_const
          · exact continuous_const
          · exact continuous_const
      have hu_tendsto : Filter.Tendsto uSeq Filter.atTop (nhds 1) := by
        have hp0 : Filter.Tendsto (fun m : ℕ => (ℓ : ℤ_[ℓ]) ^ (m + 1)) Filter.atTop (nhds 0) := by
          rw [Metric.tendsto_atTop]
          intro ε hε
          have ht := (tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity)
            (inv_lt_one_of_one_lt₀ hℓ1)).comp (Filter.tendsto_add_atTop_nat 1)
          rcases Metric.tendsto_atTop.mp ht ε hε with ⟨M, hM⟩
          refine ⟨M, fun m hm => ?_⟩
          rw [dist_zero_right, norm_pow, PadicInt.norm_p]
          have hM' := hM m hm
          dsimp only [Function.comp_def] at hM'
          rw [Real.dist_eq, sub_zero, abs_of_nonneg (pow_nonneg (inv_nonneg.mpr hℓ_pos.le) _)] at hM'
          exact hM'
        have hz_tend : Filter.Tendsto (fun m : ℕ => (uSeq m).val) Filter.atTop (nhds (1 : ℤ_[ℓ])) := by
          have h1 : Filter.Tendsto (fun m : ℕ => (1 : ℤ_[ℓ]) + (ℓ : ℤ_[ℓ]) ^ (m + 1))
              Filter.atTop (nhds (1 : ℤ_[ℓ])) := by simpa using tendsto_const_nhds.add hp0
          exact h1.congr fun m => (IsUnit.unit_spec (hz_isUnit m)).symm
        have hinv_tend : Filter.Tendsto (fun m : ℕ => (uSeq m).inv) Filter.atTop (nhds (1 : ℤ_[ℓ])) := by
          rw [Metric.tendsto_atTop]
          intro ε hε
          have ht := (tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity)
            (inv_lt_one_of_one_lt₀ hℓ1)).comp (Filter.tendsto_add_atTop_nat 1)
          rcases Metric.tendsto_atTop.mp ht ε hε with ⟨M, hM⟩
          refine ⟨M, fun m hm => ?_⟩
          rw [dist_eq_norm]
          have hsub : (uSeq m).inv - 1 = -((uSeq m).inv * ((ℓ : ℤ_[ℓ]) ^ (m + 1))) := by
            have hspec : (uSeq m).val = 1 + (ℓ : ℤ_[ℓ]) ^ (m + 1) := IsUnit.unit_spec (hz_isUnit m)
            have hmul : (uSeq m).inv * (uSeq m).val = 1 := (uSeq m).inv_val
            rw [hspec, mul_add, mul_one] at hmul
            exact eq_neg_of_add_eq_zero_left (by rw [sub_add_eq_add_sub, hmul, sub_self])
          rw [hsub, norm_neg, norm_mul, norm_pow, PadicInt.norm_p]
          have hinv_le1 : ‖(uSeq m).inv‖ ≤ 1 := PadicInt.norm_le_one _
          have hbound : ‖(uSeq m).inv‖ * ((ℓ : ℝ)⁻¹) ^ (m + 1) ≤ ((ℓ : ℝ)⁻¹) ^ (m + 1) := by
            calc ‖(uSeq m).inv‖ * ((ℓ : ℝ)⁻¹) ^ (m + 1) ≤ 1 * ((ℓ : ℝ)⁻¹) ^ (m + 1) :=
                  mul_le_mul_of_nonneg_right hinv_le1 (pow_nonneg (inv_nonneg.mpr hℓ_pos.le) _)
              _ = ((ℓ : ℝ)⁻¹) ^ (m + 1) := one_mul _
          have hM' := hM m hm
          dsimp only [Function.comp_def] at hM'
          rw [Real.dist_eq, sub_zero, abs_of_nonneg (pow_nonneg (inv_nonneg.mpr hℓ_pos.le) _)] at hM'
          exact lt_of_le_of_lt hbound hM'
        rw [(Units.isInducing_embedProduct (M := ℤ_[ℓ])).tendsto_nhds_iff]
        change Filter.Tendsto (fun m => ((uSeq m).val, MulOpposite.op (uSeq m).inv))
          Filter.atTop (nhds ((1 : ℤ_[ℓ]), MulOpposite.op (1 : ℤ_[ℓ])))
        rw [nhds_prod_eq]
        exact hz_tend.prodMk (MulOpposite.continuous_op.continuousAt.tendsto.comp hinv_tend)
      have hseq_tendsto :
          Filter.Tendsto (fun m : ℕ =>
            (⟨diagTorusHom ℤ_[ℓ] (uSeq m), ⟨uSeq m, rfl⟩⟩ : posRankMPadic ℓ))
            Filter.atTop (nhds 1) := by
        rw [tendsto_subtype_rng]
        have h := hcont_diag.continuousAt.tendsto.comp hu_tendsto
        rw [map_one] at h
        exact h
      rcases Filter.eventually_atTop.mp (hseq_tendsto.eventually hnhds) with ⟨M, hM⟩
      have hquad : ∀ x : ℚ_[ℓ]ˣ, (∃ m, M ≤ m ∧ x.val = 1 + (ℓ : ℚ_[ℓ]) ^ (m + 1)) ∨ x = 1 →
          c1 * x.val ^ 2 + (c0 - a) * x.val + c2 = 0 := by
        intro x hx
        have hBa : B (diagTorusGL x).val (diagTorusGL x).inv = a := by
          rcases hx with ⟨m, hm, hxval⟩ | rfl
          · have hb := hB _ (hM m hm)
            have huQ : ((uSeq m).val : ℚ_[ℓ]) = x.val := by
              rw [IsUnit.unit_spec (hz_isUnit m), hxval]; simp
            have heq_g : padicGLToQℓ 2 ℓ (diagTorusHom ℤ_[ℓ] (uSeq m)) = diagTorusGL x := by
              apply Units.ext; ext i j
              change ((diagTorusHom ℤ_[ℓ] (uSeq m)).val i j : ℚ_[ℓ]) = (diagTorusGL x).val i j
              fin_cases i <;> fin_cases j <;> simp [diagTorusHom, diagTorusGL, huQ]
            simpa [heq_g] using hb
          · have hb := hB 1 Γ₀.one_mem
            have heq_g : padicGLToQℓ 2 ℓ (1 : Matrix.GeneralLinearGroup (Fin 2) ℤ_[ℓ]) =
                diagTorusGL (1 : ℚ_[ℓ]ˣ) := by
              apply Units.ext; ext i j; fin_cases i <;> fin_cases j <;>
                simp [padicGLToQℓ, diagTorusGL]
            simpa [heq_g] using hb
        have h1 : c1 * x.val + c0 + c2 * x.inv = a := (hB_diag x).symm.trans hBa
        have h2 := congrArg (· * x.val) h1
        have hinv : x.inv * x.val = 1 := x.inv_val
        linear_combination h2 - c2 * hinv
      have hℓ_ne0 : (ℓ : ℚ_[ℓ]) ≠ 0 := Nat.cast_ne_zero.mpr (Fact.out : Nat.Prime ℓ).ne_zero
      have hℓ_ne1 : (ℓ : ℚ_[ℓ]) ≠ 1 := by
        intro h1
        have : (ℓ : ℕ) = 1 := by exact_mod_cast h1
        exact (Fact.out : Nat.Prime ℓ).ne_one this
      let p1 : ℚ_[ℓ] := (ℓ : ℚ_[ℓ]) ^ (M + 1)
      let p2 : ℚ_[ℓ] := (ℓ : ℚ_[ℓ]) ^ (M + 2)
      have hp1_ne0 : p1 ≠ 0 := pow_ne_zero _ hℓ_ne0
      have hp1_ne_p2 : p1 ≠ p2 := by
        intro h
        have h2 : p2 = p1 * (ℓ : ℚ_[ℓ]) := by
          dsimp only [p1, p2]
          rw [show M + 2 = (M + 1) + 1 by omega, pow_succ]
        have h1 : p1 * 1 = p1 * (ℓ : ℚ_[ℓ]) := by rw [mul_one, ← h2]; exact h
        exact hℓ_ne1 (mul_left_cancel₀ hp1_ne0 h1).symm
      have hx1_ne0 : (1 : ℚ_[ℓ]) + p1 ≠ 0 := by
        have h0 : ((uSeq M).val : ℚ_[ℓ]) ≠ 0 := by
          intro hz
          have hu0 : (uSeq M).val = 0 := PadicInt.coe_inj.mp hz
          exact (uSeq M).ne_zero hu0
        have heq : ((uSeq M).val : ℚ_[ℓ]) = 1 + p1 := by
          rw [IsUnit.unit_spec (hz_isUnit M)]; simp [p1]
        rwa [heq] at h0
      have hx2_ne0 : (1 : ℚ_[ℓ]) + p2 ≠ 0 := by
        have h0 : ((uSeq (M + 1)).val : ℚ_[ℓ]) ≠ 0 := by
          intro hz
          have hu0 : (uSeq (M + 1)).val = 0 := PadicInt.coe_inj.mp hz
          exact (uSeq (M + 1)).ne_zero hu0
        have heq : ((uSeq (M + 1)).val : ℚ_[ℓ]) = 1 + p2 := by
          rw [IsUnit.unit_spec (hz_isUnit (M + 1))]; simp [p2]
        rwa [heq] at h0
      have eq0 := hquad 1 (Or.inr rfl)
      have eq1 := hquad (Units.mk0 (1 + p1) hx1_ne0) (Or.inl ⟨M, le_rfl, rfl⟩)
      have eq2 := hquad (Units.mk0 (1 + p2) hx2_ne0) (Or.inl ⟨M + 1, Nat.le_succ M, rfl⟩)
      simp only [Units.val_one, one_pow, mul_one, Units.val_mk0] at eq0 eq1 eq2
      have d1 : p1 * (c1 * (2 + p1) + (c0 - a)) = 0 := by linear_combination eq1 - eq0
      have d2 : p2 * (c1 * (2 + p2) + (c0 - a)) = 0 := by linear_combination eq2 - eq0
      have s1 : c1 * (2 + p1) + (c0 - a) = 0 := (mul_eq_zero.mp d1).resolve_left hp1_ne0
      have s2 : c1 * (2 + p2) + (c0 - a) = 0 := (mul_eq_zero.mp d2).resolve_left (pow_ne_zero _ hℓ_ne0)
      have hc1 : c1 = 0 := by
        have hdiff : c1 * (p1 - p2) = 0 := by linear_combination s1 - s2
        exact (mul_eq_zero.mp hdiff).resolve_right (sub_ne_zero.mpr hp1_ne_p2)
      have hc0 : c0 = a := by linear_combination s1 - (2 + p1) * hc1
      have hc2 : c2 = 0 := by linear_combination eq0 - hc1 - hc0
      let uQ : ℚ_[ℓ]ˣ := Units.map
        ({ toFun := ((↑) : ℤ_[ℓ] → ℚ_[ℓ])
           map_one' := rfl
           map_mul' := fun _ _ => rfl } : ℤ_[ℓ] →* ℚ_[ℓ]) u
      have hg_eq : padicGLToQℓ 2 ℓ (diagTorusHom ℤ_[ℓ] u) = diagTorusGL uQ := by
        apply Units.ext; ext i j
        change ((diagTorusHom ℤ_[ℓ] u).val i j : ℚ_[ℓ]) = (diagTorusGL uQ).val i j
        fin_cases i <;> fin_cases j
        · rfl
        · simp [diagTorusHom, diagTorusGL]
        · simp [diagTorusHom, diagTorusGL]
        · simp [diagTorusHom, diagTorusGL]
      rw [hg_eq, hB_diag uQ, hc1, hc2, hc0]
      ring

/-! #### Part 4: `SemisimpleAlgebraInputFromSmithProj 2` (`algRank = 2`) & `Theorem11CommonExtensionInput 2` -/

/-- Diagonal `2 × 2` rational matrix subalgebra `algQ ≃ ℚ × ℚ` (`algRank = 2`). -/
def posRankAlgQ : Subalgebra ℚ (Matrix (Fin 2) (Fin 2) ℚ) where
  carrier := { M | M 0 1 = 0 ∧ M 1 0 = 0 }
  mul_mem' := fun {A B} hA hB => by
    constructor <;> simp [Matrix.mul_apply, Fin.sum_univ_two, hA.1, hA.2, hB.1, hB.2]
  one_mem' := by simp
  add_mem' := fun {A B} hA hB => by simp [hA.1, hA.2, hB.1, hB.2]
  zero_mem' := by simp
  algebraMap_mem' := fun q => by simp [Algebra.algebraMap_eq_smul_one]

theorem posRankAlgQ_isSemisimpleModule :
    IsSemisimpleModule posRankAlgQ (Fin 2 → ℚ) := by
  have hcomp : ComplementedLattice (Submodule posRankAlgQ (Fin 2 → ℚ)) := by
    refine ⟨fun S => ?_⟩
    let S0 : Submodule posRankAlgQ (Fin 2 → ℚ) :=
      { carrier := { v | v 1 = 0 }
        zero_mem' := rfl
        add_mem' := fun {a b} ha hb => by
          show (a + b) 1 = 0; rw [Pi.add_apply, ha, hb, add_zero]
        smul_mem' := fun M {v} hv => by
          have hv1 : v 1 = 0 := hv
          change (M.1.mulVec v) 1 = 0
          simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two, M.2.2, hv1] }
    let S1 : Submodule posRankAlgQ (Fin 2 → ℚ) :=
      { carrier := { v | v 0 = 0 }
        zero_mem' := rfl
        add_mem' := fun {a b} ha hb => by
          show (a + b) 0 = 0; rw [Pi.add_apply, ha, hb, add_zero]
        smul_mem' := fun M {v} hv => by
          have hv0 : v 0 = 0 := hv
          change (M.1.mulVec v) 0 = 0
          simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two, M.2.1, hv0] }
    by_cases h0 : ∃ v ∈ S, v 0 ≠ 0
    · rcases h0 with ⟨v0, hv0S, hv0ne⟩
      have hS0_le : S0 ≤ S := by
        intro w hw
        have hw1 : w 1 = 0 := hw
        let M : posRankAlgQ := ⟨Matrix.diagonal ![w 0 / v0 0, 0], by simp, by simp⟩
        have h := S.smul_mem M hv0S
        have hEq : M • v0 = w := by
          ext i; fin_cases i
          · change (M.1.mulVec v0) 0 = w 0
            simp [M, Matrix.mulVec, dotProduct, Fin.sum_univ_two, div_mul_cancel₀ _ hv0ne]
          · change (M.1.mulVec v0) 1 = w 1
            simp [M, Matrix.mulVec, dotProduct, Fin.sum_univ_two, hw1]
        rwa [hEq] at h
      by_cases h1 : ∃ v ∈ S, v 1 ≠ 0
      · rcases h1 with ⟨v1, hv1S, hv1ne⟩
        have hS1_le : S1 ≤ S := by
          intro w hw
          have hw0 : w 0 = 0 := hw
          let M : posRankAlgQ := ⟨Matrix.diagonal ![0, w 1 / v1 1], by simp, by simp⟩
          have h := S.smul_mem M hv1S
          have hEq : M • v1 = w := by
            ext i; fin_cases i
            · change (M.1.mulVec v1) 0 = w 0
              simp [M, Matrix.mulVec, dotProduct, Fin.sum_univ_two, hw0]
            · change (M.1.mulVec v1) 1 = w 1
              simp [M, Matrix.mulVec, dotProduct, Fin.sum_univ_two, div_mul_cancel₀ _ hv1ne]
          rwa [hEq] at h
        have htop : S = ⊤ := by
          rw [eq_top_iff]
          intro w _
          have hdecomp : w = (fun i => if i = 0 then w 0 else 0) +
              (fun i => if i = 1 then w 1 else 0) := by ext i; fin_cases i <;> simp
          rw [hdecomp]
          exact S.add_mem (hS0_le (by simp [S0])) (hS1_le (by simp [S1]))
        rw [htop]
        exact ⟨⊥, isCompl_top_bot⟩
      · push Not at h1
        have hS_eq : S = S0 := le_antisymm (fun v hv => h1 v hv) hS0_le
        rw [hS_eq]
        refine ⟨S1, ?_, ?_⟩
        · rw [disjoint_iff, Submodule.eq_bot_iff]
          intro v ⟨hv0, hv1⟩
          ext i; fin_cases i <;> [exact hv1; exact hv0]
        · rw [codisjoint_iff, eq_top_iff]
          intro v _
          have hdecomp : v = (fun i => if i = 0 then v 0 else 0) +
              (fun i => if i = 1 then v 1 else 0) := by ext i; fin_cases i <;> simp
          rw [hdecomp]
          exact Submodule.add_mem_sup (by simp [S0]) (by simp [S1])
    · push Not at h0
      by_cases h1 : ∃ v ∈ S, v 1 ≠ 0
      · rcases h1 with ⟨v1, hv1S, hv1ne⟩
        have hS1_le : S1 ≤ S := by
          intro w hw
          have hw0 : w 0 = 0 := hw
          let M : posRankAlgQ := ⟨Matrix.diagonal ![0, w 1 / v1 1], by simp, by simp⟩
          have h := S.smul_mem M hv1S
          have hEq : M • v1 = w := by
            ext i; fin_cases i
            · change (M.1.mulVec v1) 0 = w 0
              simp [M, Matrix.mulVec, dotProduct, Fin.sum_univ_two, hw0]
            · change (M.1.mulVec v1) 1 = w 1
              simp [M, Matrix.mulVec, dotProduct, Fin.sum_univ_two, div_mul_cancel₀ _ hv1ne]
          rwa [hEq] at h
        have hS_eq : S = S1 := le_antisymm (fun v hv => h0 v hv) hS1_le
        rw [hS_eq]
        refine ⟨S0, ?_, ?_⟩
        · rw [disjoint_iff, Submodule.eq_bot_iff]
          intro v ⟨hv1, hv0⟩
          have h0' : v 0 = 0 := hv1
          have h1' : v 1 = 0 := hv0
          ext i; fin_cases i <;> [exact h0'; exact h1']
        · rw [codisjoint_iff, eq_top_iff]
          intro v _
          have hdecomp : v = (fun i => if i = 1 then v 1 else 0) +
              (fun i => if i = 0 then v 0 else 0) := by ext i; fin_cases i <;> simp
          rw [hdecomp]
          exact Submodule.add_mem_sup (by simp [S1]) (by simp [S0])
      · push Not at h1
        have hbot : S = ⊥ := by
          rw [Submodule.eq_bot_iff]
          intro v hv
          ext i; fin_cases i <;> [exact h0 v hv; exact h1 v hv]
        rw [hbot]
        exact ⟨⊤, isCompl_bot_top⟩
  exact { toComplementedLattice := hcomp }

/-- Concrete positive-rank (`n = 2`, `algRank = 2`) `SemisimpleAlgebraInputFromSmithProj 2`. -/
def posRankAlgInput : SemisimpleAlgebraInputFromSmithProj 2 posRankMComplex posRankMPadic where
  algQ := posRankAlgQ
  hNatural_semisimple_Q := posRankAlgQ_isSemisimpleModule
  hAnn_iff := fun y => by
    constructor
    · intro hQ g hg
      rcases hg with ⟨u, rfl⟩
      have h00 := hQ (Matrix.diagonal ![1, 0]) ⟨by simp, by simp⟩
      have h11 := hQ (Matrix.diagonal ![0, 1]) ⟨by simp, by simp⟩
      simp only [Fintype.sum_prod_type, Fin.sum_univ_two, Matrix.diagonal_apply_eq,
        Matrix.diagonal_apply_ne, Matrix.cons_val_zero, Matrix.cons_val_one,
        ne_eq, zero_ne_one, one_ne_zero, not_false_eq_true, mul_zero, mul_one,
        add_zero, zero_add] at h00 h11
      have hy00 : y (0, 0) = 0 := Int.cast_eq_zero.mp h00
      have hy11 : y (1, 1) = 0 := Int.cast_eq_zero.mp h11
      simp [Fintype.sum_prod_type, Fin.sum_univ_two, diagTorusHom, diagTorusGL, hy00, hy11]
    · intro hC M hM
      have h1 := hC (diagTorusGL 1) ⟨1, rfl⟩
      have hm1 := hC (diagTorusGL (-1)) ⟨-1, rfl⟩
      simp only [Fintype.sum_prod_type, Fin.sum_univ_two, diagTorusGL,
        Units.val_one, Units.val_neg, Matrix.diagonal_apply_eq, Matrix.diagonal_apply_ne,
        Matrix.cons_val_zero, Matrix.cons_val_one, ne_eq, zero_ne_one, one_ne_zero,
        not_false_eq_true, mul_zero, mul_one, mul_neg, add_zero, zero_add] at h1 hm1
      have hy00_C : (y (0, 0) : ℂ) = 0 := by linear_combination (h1 - hm1) / 2
      have hy11_C : (y (1, 1) : ℂ) = 0 := by linear_combination (h1 + hm1) / 2
      have hy00 : y (0, 0) = 0 := Int.cast_eq_zero.mp hy00_C
      have hy11 : y (1, 1) = 0 := Int.cast_eq_zero.mp hy11_C
      simp [Fintype.sum_prod_type, Fin.sum_univ_two, hy00, hy11, hM.1, hM.2]

/-- Concrete positive-rank (`n = 2`) `Theorem11CommonExtensionInput 2`. -/
noncomputable def posRankThm11Input : Theorem11CommonExtensionInput 2 where
  ExtIdx := PUnit
  GammaOfExt := fun _ => posRankMPadic
  M_complex := posRankMComplex
  M_padic := posRankMPadic
  exists_common_ext :=
    ⟨PUnit.unit, posRankFGInput, posRankTorusInput, posRankSemisimpleInput, posRankAlgInput,
     rfl, fun _ _ => rfl, fun _ _ => rfl⟩

/-! #### Part 5: Positive-Rank (`n = 2`, `transcRank = 1`, `BrGeom = ZMod 2`) `GeometricBrauerInputC97 2` & `ArithmeticBrauerFromAlterationInput` -/

/-- Concrete positive-rank (`n = 2`, `transcRank = 1`, `BrGeom = ZMod 2`) `GeometricBrauerInputC97 2`. -/
noncomputable def posRankGeoBrauerInput :
    GeometricBrauerInputC97 2 posRankMComplex posRankMPadic where
  BrGeom := ZMod 2
  instAddCommGroup := inferInstance
  GalK := ℂˣ
  instGroupGalK := inferInstance
  instDistribMulActionK :=
    { smul := fun _ x => x
      one_smul := fun _ => rfl
      mul_smul := fun _ _ _ => rfl
      smul_zero := fun _ => rfl
      smul_add := fun _ _ _ => rfl }
  GalK' := ℂˣ
  instGroupGalK' := inferInstance
  instDistribMulActionK' :=
    { smul := fun _ x => x
      one_smul := fun _ => rfl
      mul_smul := fun _ _ _ => rfl
      smul_zero := fun _ => rfl
      smul_add := fun _ _ _ => rfl }
  resGal := MonoidHom.id _
  hresGal_compat := fun _ _ => rfl
  hTorsion := fun b => ⟨2, by norm_num, by
    rw [nsmul_eq_mul, Nat.cast_ofNat]
    have h2 : (2 : ZMod 2) = 0 := rfl
    rw [h2, zero_mul]⟩
  transcRank := 1
  L_Br := 3
  P_quot := Matrix.of ![![1, 0]]
  S_sec := Matrix.of ![![1], ![0]]
  hPS := by ext i j; fin_cases i; fin_cases j; simp [Matrix.mul_apply, Fin.sum_univ_two]
  t_tate := ![0, 1]
  τ_tate := ![0, 1]
  hTate_dot := fun _ => by simp [Fin.sum_univ_two]
  hTate_eig := fun g hg => by
    rcases hg with ⟨u, rfl⟩
    exact ⟨1, by
      ext i; fin_cases i <;>
        simp [diagTorusHom, diagTorusGL, Matrix.mulVec, dotProduct, Fin.sum_univ_two]⟩
  W_transc :=
    { carrier := { v | v 1 = 0 }
      zero_mem' := rfl
      add_mem' := fun {a b} ha hb => by
        show (a + b) 1 = 0; rw [Pi.add_apply, ha, hb, add_zero]
      smul_mem' := fun c {a} ha => by
        show (c • a) 1 = 0; rw [Pi.smul_apply, ha, smul_zero] }
  hCompl := by
    have hker : LinearMap.ker (Matrix.toLin' ((Matrix.of ![![(1 : ℤ), 0]]).map (Int.castRingHom ℂ))) =
        { carrier := { v : Fin 2 → ℂ | v 0 = 0 }
          zero_mem' := rfl
          add_mem' := fun {a b} ha hb => by
            show (a + b) 0 = 0; rw [Pi.add_apply, ha, hb, add_zero]
          smul_mem' := fun c {a} ha => by
            show (c • a) 0 = 0; rw [Pi.smul_apply, ha, smul_zero] } := by
      ext v
      simp [LinearMap.mem_ker, Matrix.toLin'_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_two,
        funext_iff]
    rw [hker]
    refine ⟨?_, ?_⟩
    · rw [disjoint_iff, Submodule.eq_bot_iff]
      intro v ⟨hv0, hv1⟩
      ext i; fin_cases i <;> [exact hv0; exact hv1]
    · rw [codisjoint_iff, eq_top_iff]
      intro v _
      have hdecomp : v = (fun i => if i = 1 then v 1 else 0) +
          (fun i => if i = 0 then v 0 else 0) := by ext i; fin_cases i <;> simp
      rw [hdecomp]
      exact Submodule.add_mem_sup (by simp) (by simp)
  hW_stable := fun g hg v hv => by
    rcases hg with ⟨u, rfl⟩
    have hv1 : v 1 = 0 := hv
    change (twistedAmbientAction ![0, 1] ![0, 1] (diagTorusHom ℂ u) v) 1 = 0
    simp [twistedAmbientAction, tateInvCharVal, diagTorusHom, diagTorusGL,
      Matrix.mulVec, dotProduct, Fin.sum_univ_two, hv1]
  hLefschetz := fun v => by
    have hact : ∀ u : ℂˣ,
        twistedAmbientAction ![0, 1] ![0, 1] (diagTorusHom ℂ u) v = ![u.val * v 0, v 1] := by
      intro u
      ext i; fin_cases i <;>
        simp [twistedAmbientAction, tateInvCharVal, diagTorusHom, diagTorusGL,
          Matrix.mulVec, dotProduct, Fin.sum_univ_two]
    constructor
    · intro hv g hg
      rcases hg with ⟨u, rfl⟩
      have hv0 : v 0 = 0 := by
        have h := congrFun (LinearMap.mem_ker.mp hv) 0
        simpa [Matrix.toLin'_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_two] using h
      rw [hact u]
      ext i; fin_cases i <;> simp [hv0]
    · intro hall
      have hm1 := congrFun (hall (diagTorusHom ℂ (-1)) ⟨-1, rfl⟩) 0
      rw [hact (-1)] at hm1
      simp only [Units.val_neg, Units.val_one, neg_mul, one_mul, Matrix.cons_val_zero] at hm1
      have hv0 : v 0 = 0 := by linear_combination -hm1 / 2
      rw [LinearMap.mem_ker]
      ext i; fin_cases i
      simp [Matrix.toLin'_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_two, hv0]
  hKummer_system := fun ℓ hℓp => by
    rcases hℓp.eq_two_or_odd with rfl | hodd
    · refine ⟨fun _ => PUnit, fun _ => ZMod 2, fun _ => inferInstance, fun _ => inferInstance,
        fun _ => inferInstance,
        fun _ => {
          smul := fun _ x => x
          one_smul := fun _ => rfl
          mul_smul := fun _ _ _ => rfl
          smul_zero := fun _ => rfl
          smul_add := fun _ _ _ => rfl },
        fun _ => 0,
        fun k => {
          toFun := fun x => ⟨x, by
            change (2 ^ (k + 1)) • x = 0
            rw [pow_succ, mul_nsmul, nsmul_eq_mul, Nat.cast_ofNat]
            have h2 : (2 : ZMod 2) = 0 := rfl
            simp [h2]⟩
          map_zero' := Subtype.ext rfl
          map_add' := fun _ _ => Subtype.ext rfl },
        fun _ => 0,
        fun _ => 0,
        fun z => diagTorusHom ℂ z,
        fun _ => 0,
        fun _ _ _ _ => rfl,
        fun k ⟨b, _⟩ => ⟨b, Subtype.ext rfl⟩,
        fun _ x => ⟨fun hx => ⟨PUnit.unit, (congrArg Subtype.val hx).symm⟩,
          fun ⟨_, hy⟩ => Subtype.ext hy.symm⟩,
        fun _ _ => ⟨PUnit.unit, rfl⟩,
        fun _ _ => rfl,
        fun _ x => by
          change (0 : ZMod 2) = (2 : ℕ) • x
          rw [nsmul_eq_mul, Nat.cast_ofNat]
          have h2 : (2 : ZMod 2) = 0 := rfl
          simp [h2],
        fun _ _ _ => rfl,
        fun _ _ _ => rfl,
        fun _ _ => by simp [Matrix.mulVec_zero],
        fun h hh _ => ⟨1, fun _ => PUnit.unit, Nat.zero_lt_one, fun _ => rfl, fun k => by
          have h0 : h k = 0 := (hh k).symm
          simp [h0]⟩,
        fun z => ⟨z, rfl⟩,
        fun _ _ _ => by simp,
        fun w i hall g hg => by rcases hg with ⟨u, rfl⟩; exact hall u,
        fun h3 => by omega⟩
    · have hkill_odd : ∀ k (b : ZMod 2), (ℓ ^ (k + 1)) • b = 0 → b = 0 := by
        intro k b hb
        rw [nsmul_eq_mul, Nat.cast_pow] at hb
        have hℓ1 : (ℓ : ZMod 2) = 1 := by
          rw [← Nat.mod_add_div ℓ 2, hodd]
          push_cast
          have h2 : (2 : ZMod 2) = 0 := rfl
          simp [h2]
        rw [hℓ1, one_pow, one_mul] at hb
        exact hb
      have : Fact ℓ.Prime := ⟨hℓp⟩
      have hpow_dvd : ∀ k : ℕ, ℓ ^ (k + 1) ∣ ℓ ^ (k + 2) := fun k => pow_dvd_pow ℓ (Nat.le_succ _)
      refine ⟨fun k => ZMod (ℓ ^ (k + 1)), fun k => ZMod (ℓ ^ (k + 1)),
        fun _ => inferInstance, fun _ => inferInstance, fun k => by
          have : NeZero (ℓ ^ (k + 1)) := ⟨pow_ne_zero _ hℓp.ne_zero⟩
          infer_instance,
        fun _ => {
          smul := fun _ x => x
          one_smul := fun _ => rfl
          mul_smul := fun _ _ _ => rfl
          smul_zero := fun _ => rfl
          smul_add := fun _ _ _ => rfl },
        fun _ => AddMonoidHom.id _,
        fun _ => 0,
        fun k => ZMod.castHom (hpow_dvd k) (ZMod (ℓ ^ (k + 1))),
        fun k => ZMod.castHom (hpow_dvd k) (ZMod (ℓ ^ (k + 1))),
        fun z => diagTorusHom ℂ z,
        fun _ => 0,
        fun _ => Function.injective_id,
        fun k ⟨b, hb⟩ => ⟨0, Subtype.ext (hkill_odd k b hb).symm⟩,
        fun _ x => ⟨fun _ => ⟨x, rfl⟩, fun _ => rfl⟩,
        fun k => ZMod.castHom_surjective (hpow_dvd k),
        fun _ _ => rfl,
        fun _ _ => by simp,
        fun _ _ _ => rfl,
        fun _ _ _ => rfl,
        fun _ _ => by simp [Matrix.mulVec_zero],
        fun h hh _ => ⟨1, h, Nat.zero_lt_one, hh, fun _ => by simp⟩,
        fun z => ⟨z, rfl⟩,
        fun _ _ _ => by simp,
        fun w i hall g hg => by rcases hg with ⟨u, rfl⟩; exact hall u,
        fun _ => by
          let U : ZMod (ℓ ^ 1) →+ (Fin 2 → ZMod ℓ) :=
            { toFun := fun x => ![0, ZMod.castHom (by simp : ℓ ∣ ℓ ^ 1) (ZMod ℓ) x]
              map_zero' := by ext i; fin_cases i <;> simp
              map_add' := fun a b => by ext i; fin_cases i <;> simp }
          refine ⟨U, fun x => ?_, fun g hg => ?_⟩
          · constructor
            · intro _; exact ⟨x, rfl⟩
            · rintro ⟨_, _⟩
              ext i; fin_cases i
              simp [U, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
          · rw [reducedImage_posRankMPadic] at hg
            rcases hg with ⟨u, rfl⟩
            refine ⟨1, fun x => ?_⟩
            have hchar : tateInvCharValMod ![0, 1] ![0, 1] (diagTorusHom (ZMod ℓ) u) = 1 := by
              unfold tateInvCharValMod
              simp only [Fin.sum_univ_two, diagTorusHom, diagTorusGL, MonoidHom.coe_mk,
                OneHom.coe_mk, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.diagonal_apply_eq,
                Matrix.diagonal_apply_ne, ne_eq, zero_ne_one, not_false_eq_true,
                zero_mul, mul_zero, one_mul, Int.cast_zero, Int.cast_one, zero_add]
            have hact_eq : twistedAmbientActionMod ![0, 1] ![0, 1] (diagTorusHom (ZMod ℓ) u) (U x) = U x := by
              unfold twistedAmbientActionMod
              rw [hchar, one_smul]
              ext i; fin_cases i
              · rw [Matrix.mulVec, dotProduct, Fin.sum_univ_two]
                have h0 : U x 0 = 0 := rfl
                have h01 : (diagTorusHom (ZMod ℓ) u).val 0 1 = 0 :=
                  Matrix.diagonal_apply_ne _ (by decide)
                change (diagTorusHom (ZMod ℓ) u).val 0 0 * U x 0 +
                  (diagTorusHom (ZMod ℓ) u).val 0 1 * U x 1 = U x 0
                rw [h0, h01, mul_zero, zero_mul, add_zero]
              · rw [Matrix.mulVec, dotProduct, Fin.sum_univ_two]
                have h0 : U x 0 = 0 := rfl
                have h11 : (diagTorusHom (ZMod ℓ) u).val 1 1 = 1 := rfl
                change (diagTorusHom (ZMod ℓ) u).val 1 0 * U x 0 +
                  (diagTorusHom (ZMod ℓ) u).val 1 1 * U x 1 = U x 1
                rw [h0, h11, mul_zero, zero_add, one_mul]
            change U (x - x) = twistedAmbientActionMod ![0, 1] ![0, 1] (diagTorusHom (ZMod ℓ) u) (U x) - U x
            rw [sub_self, map_zero, hact_eq, sub_self]⟩

/-- Concrete `ArithmeticBrauerFromAlterationInput` with `BrX = ZMod 2`, `BrGeomInvY = ZMod 2`
matching `posRankGeoBrauerInput` via an explicit injection `hGeom_inj`! -/
def posRankArithBrauerInput : ArithmeticBrauerFromAlterationInput where
  BrX := ZMod 2
  instAddCommGroupX := inferInstance
  BrY := ZMod 2
  instAddCommGroupY := inferInstance
  BrKX := ZMod 2
  instAddCommGroupKX := inferInstance
  BrKY := ZMod 2
  instAddCommGroupKY := inferInstance
  Sha := PUnit
  instAddCommGroupSha := inferInstance
  BrGeomInvY := ZMod 2
  instAddCommGroupGeomY := inferInstance
  pullback := AddMonoidHom.id _
  ιX := AddMonoidHom.id _
  hιX_inj := Function.injective_id
  ιY := AddMonoidHom.id _
  gres := AddMonoidHom.id _
  cor := AddMonoidHom.id _
  hcomm_generic := fun _ => rfl
  alterationDeg := 1
  halterationDeg_pos := Nat.zero_lt_one
  hcor_gres := fun _ => by simp
  StalkIdx := PUnit
  SteinBase := fun _ => ℤ
  instCommRingStein := fun _ => inferInstance
  instDedekindStein := fun _ => inferInstance
  StalkDom := fun _ => ℤ
  instCommRingStalk := fun _ => inferInstance
  instDomainStalk := fun _ => inferInstance
  instAlgebraStein := fun _ => Algebra.id ℤ
  hStein_inj := fun _ => Function.injective_id
  YTop := PUnit
  PTop := PUnit
  instTopY := inferInstance
  instTopP := inferInstance
  openImm := id
  hopenImm_open := IsOpenMap.id
  hopenImm_closed := IsClosedMap.id
  hQin_prop_2_2 := fun _ _ => inferInstance
  qinBeta := AddMonoidHom.id _
  hQin_exact_subquotient := fun _ _ =>
    ⟨⊥, ⊥, PUnit, inferInstance, 0, 0, le_rfl, bot_le, inferInstance,
     ⟨{0}, fun y hy => ⟨0, Finset.mem_singleton_self 0, by
       have hy0 : y = 0 := hy
       simp [hy0]⟩⟩,
     fun _ => ⟨PUnit.unit, rfl⟩,
     fun x y _ => by
       have hx : (x : ZMod 2) = 0 := x.2
       have hy : (y : ZMod 2) = 0 := y.2
       change (x : ZMod 2) - (y : ZMod 2) = 0
       rw [hx, hy, sub_self]⟩
  hSha_finite := inferInstance

/-- **End-to-End Positive-Rank (`n = 2`, `dimT = 1`, `transcRank = 1`, `algRank = 2`,
`BrGeom = ZMod 2`, `BrX = ZMod 2`) Underlying C97 Theorem 1.1 + Theorem 1.2(1)–(2) Witness:**
Fires `thm_1_1_combined_c97`, `thm_1_2_1_c97`, AND `thm_1_2_2_c97` (with explicit `hGeom_inj`!)
simultaneously on the concrete 1-dimensional split torus `M = 𝔾_m × {1} ≤ GL_2`. -/
theorem positive_rank_thm_1_1_and_1_2_witness :
    let _ := posRankGeoBrauerInput.instAddCommGroup
    let _ := posRankGeoBrauerInput.instGroupGalK
    let _ := posRankGeoBrauerInput.instDistribMulActionK
    (∃ e : posRankThm11Input.ExtIdx,
      (∃ B : ℕ, ∀ (ℓ : ℕ) [Fact ℓ.Prime],
        posRankThm11Input.GammaOfExt e ℓ ≤ posRankThm11Input.M_padic ℓ ∧
        ((posRankThm11Input.GammaOfExt e ℓ).subgroupOf (posRankThm11Input.M_padic ℓ)).FiniteIndex ∧
        0 < ((posRankThm11Input.GammaOfExt e ℓ).subgroupOf (posRankThm11Input.M_padic ℓ)).index ∧
        ((posRankThm11Input.GammaOfExt e ℓ).subgroupOf (posRankThm11Input.M_padic ℓ)).index ≤ B) ∧
      (∀ D : ℕ, ∃ L_D : ℕ, ∀ (ℓ : ℕ) [Fact ℓ.Prime], L_D ≤ ℓ →
        HasResidualEquationsAt posRankThm11Input.M_complex
          (reducedImage (posRankThm11Input.GammaOfExt e ℓ)) D) ∧
      (∃ L_ss : ℕ, ∀ (ℓ : ℕ) [Fact ℓ.Prime], L_ss ≤ ℓ →
        IsSemisimpleRing (matrixSpanSubalgebra (reducedImage (posRankThm11Input.GammaOfExt e ℓ))) ∧
        IsSemisimpleModule
          (matrixSpanSubalgebra (reducedImage (posRankThm11Input.GammaOfExt e ℓ)))
          (Fin 2 → ZMod ℓ))) ∧
    Finite { b : posRankGeoBrauerInput.BrGeom // ∀ g : posRankGeoBrauerInput.GalK, g • b = b } ∧
    (∃ b : posRankGeoBrauerInput.BrGeom, b ≠ 0 ∧ ∀ g : posRankGeoBrauerInput.GalK, g • b = b) ∧
    Finite posRankArithBrauerInput.BrX := by
  have hGeom_inj :
      let _ := posRankGeoBrauerInput.instAddCommGroup
      let _ := posRankGeoBrauerInput.instGroupGalK
      let _ := posRankGeoBrauerInput.instDistribMulActionK
      ∃ ι : posRankArithBrauerInput.BrGeomInvY →
          { b : posRankGeoBrauerInput.BrGeom // ∀ g : posRankGeoBrauerInput.GalK, g • b = b },
        Function.Injective ι :=
    ⟨fun b => ⟨b, fun _ => rfl⟩, fun _ _ h => congrArg Subtype.val h⟩
  have hnonz :
      let _ := posRankGeoBrauerInput.instAddCommGroup
      let _ := posRankGeoBrauerInput.instGroupGalK
      let _ := posRankGeoBrauerInput.instDistribMulActionK
      ∃ b : posRankGeoBrauerInput.BrGeom, b ≠ 0 ∧ ∀ g : posRankGeoBrauerInput.GalK, g • b = b := by
    change ∃ b : ZMod 2, b ≠ 0 ∧ ∀ _ : ℂˣ, b = b
    exact ⟨1, one_ne_zero, fun _ => rfl⟩
  exact ⟨thm_1_1_combined_c97 posRankThm11Input,
    thm_1_2_1_c97 posRankFGInput posRankGeoBrauerInput,
    hnonz,
    thm_1_2_2_c97 posRankFGInput posRankGeoBrauerInput
      posRankArithBrauerInput hGeom_inj⟩

end PositiveRankTorusModel

end

end IntegralMTBrauer
