-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import Mathlib.Algebra.DirectSum.Internal
public import Mathlib.Algebra.MvPolynomial.Basic
public import Mathlib.Algebra.MvPolynomial.CommRing
public import Mathlib.Algebra.MvPolynomial.Degrees
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Basic
public import Mathlib.LinearAlgebra.Matrix.ToLin
public import Mathlib.LinearAlgebra.TensorProduct.Basic
public import Mathlib.LinearAlgebra.TensorProduct.Basis
public import Mathlib.LinearAlgebra.TensorProduct.Pi
public import Mathlib.NumberTheory.Padics.PadicIntegers
public import Mathlib.NumberTheory.Padics.PadicNumbers
public import Mathlib.RingTheory.Ideal.Basic
public import Mathlib.RingTheory.TensorProduct.Basic
public import Mathlib.RingTheory.TensorProduct.Maps

@[expose] public noncomputable section

/-!
# F2: Pure Rational Hodge Structures, Mumford–Tate Groups, Integral Points, and Residual Equations

Honest mathematical definitions matching version 2 (Section 1 & Theorem 1.1):
- `complexConjℚ V`: genuine complex conjugation `z ⊗ v ↦ z̄ ⊗ v` on `ℂ ⊗[ℚ] V`.
- `PureHodgeStructure V w`: pure rational Hodge structure of weight `w` (`V_ℂ = ⨁_{p+q=w} V^{p,q}`,
  `conj(V^{p,q}) = V^{q,p}`).
- `PureHodgeStructure.torusAction`: Deligne torus representation `ℂˣ × ℂˣ →* GL(V_ℂ)`.
- `IsAlgebraicSubgroupIdeal J`: a Hopf ideal `J ⊆ ℚ[X, Y]` defining a closed `ℚ`-algebraic
  subgroup scheme `Spec(ℚ[X, Y]/J) ⊆ GL_{n, ℚ}`.
- `mumfordTateHopfIdeal h`: the largest Hopf ideal in `ℚ[X, Y]` vanishing on `Set.range h`,
  defining the **unique smallest closed `ℚ`-algebraic subgroup** `MT(V) ⊆ GL_{n, ℚ}` containing
  the image of the Hodge torus (Deligne's definition).
- `mumfordTatePoints h R`: `M(R) = { g ∈ GL_n(R) | ∀ f ∈ mumfordTateHopfIdeal h, f(g, g⁻¹) = 0 }`,
  **proved** to be a `Subgroup (GL_n(R))` for EVERY `ℚ`-algebra `R` (unconditionally from Mathlib).
- `mumfordTateIntPoints h ℓ`: `M(ℤ_ℓ)`, the stabilizer of the lattice `ℤ_ℓ^n` in `M(ℚ_ℓ)`.
- `HasExactResidualEquations h H_ℓ D`: exact statement of Theorem 1(2) in `v2` TeX.
- Concrete compiled witnesses: `ℚ(0)` (`M = {1}`) and `ℚ(1)` (`M = GL₁ = 𝔾_m`, `M(ℤ_ℓ) = ℤ_ℓˣ`).
-/

open scoped TensorProduct Matrix DirectSum
open MvPolynomial

namespace P202Foundations

/-! ## 1. Pure rational Hodge structures and the Deligne torus action -/

/-- Genuine complex conjugation `z ⊗ v ↦ conj(z) ⊗ v` on `ℂ ⊗[ℚ] V`. -/
def complexConjℚ (V : Type*) [AddCommGroup V] [Module ℚ V] :
    (ℂ ⊗[ℚ] V) →ₗ[ℚ] (ℂ ⊗[ℚ] V) :=
  LinearMap.rTensor V (Complex.conjAe.toLinearMap.restrictScalars ℚ)

@[simp]
lemma complexConjℚ_tmul {V : Type*} [AddCommGroup V] [Module ℚ V] (z : ℂ) (v : V) :
    complexConjℚ V (z ⊗ₜ[ℚ] v) = (starRingEnd ℂ z) ⊗ₜ[ℚ] v := rfl

lemma complexConjℚ_involutive {V : Type*} [AddCommGroup V] [Module ℚ V] (x : ℂ ⊗[ℚ] V) :
    complexConjℚ V (complexConjℚ V x) = x := by
  induction x using TensorProduct.inductionOn with
  | tmul z v => simp
  | add x y hx hy => simp [map_add, hx, hy]

/-- A pure rational Hodge structure of weight `w` on a `ℚ`-vector space `V`
(Deligne; Section 1). -/
structure PureHodgeStructure (V : Type*) [AddCommGroup V] [Module ℚ V] (w : ℤ) where
  /-- The `(p, q)`-Hodge components `V^{p,q} ⊆ ℂ ⊗[ℚ] V`. -/
  piece : ℤ × ℤ → Submodule ℂ (ℂ ⊗[ℚ] V)
  /-- Purity of weight `w`: `V^{p,q} = 0` unless `p + q = w`. -/
  weight_eq : ∀ p q : ℤ, p + q ≠ w → piece (p, q) = ⊥
  /-- Internal direct sum decomposition `ℂ ⊗[ℚ] V = ⨁_{p,q} V^{p,q}`. -/
  isInternal : DirectSum.IsInternal piece
  /-- Hodge symmetry: complex conjugation maps `V^{p,q}` into `V^{q,p}`. -/
  conj_mem : ∀ (p q : ℤ) (x : ℂ ⊗[ℚ] V), x ∈ piece (p, q) → complexConjℚ V x ∈ piece (q, p)

/-- The character `(z₁, z₂) ↦ z₁^p z₂^q` of the complexified Deligne torus `ℂˣ × ℂˣ`. -/
def deligneChar (pq : ℤ × ℤ) : (ℂˣ × ℂˣ) →* ℂˣ where
  toFun t := t.1 ^ pq.1 * t.2 ^ pq.2
  map_one' := by simp
  map_mul' a b := by
    simp only [Prod.fst_mul, Prod.snd_mul, mul_zpow]
    exact mul_mul_mul_comm _ _ _ _

/-- The Deligne torus representation `h : ℂˣ × ℂˣ →* GL(ℂ ⊗[ℚ] V)` of a pure Hodge structure,
acting on `V^{p,q}` by multiplication by `z₁^p z₂^q`. -/
def PureHodgeStructure.torusAction {V : Type*} [AddCommGroup V] [Module ℚ V] {w : ℤ}
    (H : PureHodgeStructure V w) :
    (ℂˣ × ℂˣ) →* ((ℂ ⊗[ℚ] V) ≃ₗ[ℂ] (ℂ ⊗[ℚ] V)) :=
  let e : (⨁ pq : ℤ × ℤ, H.piece pq) ≃ₗ[ℂ] (ℂ ⊗[ℚ] V) :=
    LinearEquiv.ofBijective (DirectSum.coeLinearMap H.piece) H.isInternal
  let actDS (t : ℂˣ × ℂˣ) : (⨁ pq : ℤ × ℤ, H.piece pq) →ₗ[ℂ] (⨁ pq : ℤ × ℤ, H.piece pq) :=
    DirectSum.lmap fun pq => ((deligneChar pq t : ℂ) • LinearMap.id)
  { toFun := fun t =>
      { toLinearMap := e.toLinearMap.comp ((actDS t).comp e.symm.toLinearMap)
        invFun := fun x => e (actDS t⁻¹ (e.symm x))
        left_inv := fun x => by
          change e (actDS t⁻¹ (e.symm (e (actDS t (e.symm x))))) = x
          rw [e.symm_apply_apply]
          have hcomp : actDS t⁻¹ (actDS t (e.symm x)) = e.symm x := by
            induction (e.symm x) using DirectSum.induction_on with
            | zero => simp [actDS]
            | of pq v =>
              change actDS t⁻¹ (actDS t (DirectSum.lof ℂ (ℤ × ℤ) (fun i => H.piece i) pq v)) =
                DirectSum.lof ℂ (ℤ × ℤ) (fun i => H.piece i) pq v
              simp only [actDS, DirectSum.lmap_lof, LinearMap.smul_apply, LinearMap.id_apply,
                smul_smul, ← Units.val_mul, ← map_mul, inv_mul_cancel, map_one, Units.val_one,
                one_smul]
            | add a b ha hb => simp [map_add, ha, hb]
          rw [hcomp, e.apply_symm_apply]
        right_inv := fun x => by
          change e (actDS t (e.symm (e (actDS t⁻¹ (e.symm x))))) = x
          rw [e.symm_apply_apply]
          have hcomp : actDS t (actDS t⁻¹ (e.symm x)) = e.symm x := by
            induction (e.symm x) using DirectSum.induction_on with
            | zero => simp [actDS]
            | of pq v =>
              change actDS t (actDS t⁻¹ (DirectSum.lof ℂ (ℤ × ℤ) (fun i => H.piece i) pq v)) =
                DirectSum.lof ℂ (ℤ × ℤ) (fun i => H.piece i) pq v
              simp only [actDS, DirectSum.lmap_lof, LinearMap.smul_apply, LinearMap.id_apply,
                smul_smul, ← Units.val_mul, ← map_mul, mul_inv_cancel, map_one, Units.val_one,
                one_smul]
            | add a b ha hb => simp [map_add, ha, hb]
          rw [hcomp, e.apply_symm_apply] }
    map_one' := by
      ext x
      change e (actDS 1 (e.symm x)) = x
      have h1 : actDS 1 (e.symm x) = e.symm x := by
        induction (e.symm x) using DirectSum.induction_on with
        | zero => simp [actDS]
        | of pq v => simp [actDS]
        | add a b ha hb => simp [map_add, ha, hb]
      rw [h1, e.apply_symm_apply]
    map_mul' := fun s t => by
      ext x
      change e (actDS (s * t) (e.symm x)) = e (actDS s (e.symm (e (actDS t (e.symm x)))))
      rw [e.symm_apply_apply]
      congr 1
      induction (e.symm x) using DirectSum.induction_on with
      | zero => simp [actDS]
      | of pq v =>
        change actDS (s * t) (DirectSum.lof ℂ (ℤ × ℤ) (fun i => H.piece i) pq v) =
          actDS s (actDS t (DirectSum.lof ℂ (ℤ × ℤ) (fun i => H.piece i) pq v))
        simp only [actDS, DirectSum.lmap_lof, LinearMap.smul_apply, LinearMap.id_apply,
          smul_smul, ← Units.val_mul, ← map_mul]
      | add a b ha hb => simp [map_add, ha, hb] }

lemma PureHodgeStructure.torusAction_apply_of_mem {V : Type*} [AddCommGroup V] [Module ℚ V]
    {w : ℤ} (H : PureHodgeStructure V w) (t : ℂˣ × ℂˣ) {pq : ℤ × ℤ} {x : ℂ ⊗[ℚ] V}
    (hx : x ∈ H.piece pq) :
    H.torusAction t x = (deligneChar pq t : ℂ) • x := by
  let e : (⨁ pq : ℤ × ℤ, H.piece pq) ≃ₗ[ℂ] (ℂ ⊗[ℚ] V) :=
    LinearEquiv.ofBijective (DirectSum.coeLinearMap H.piece) H.isInternal
  have he : e (DirectSum.lof ℂ (ℤ × ℤ) (fun i => H.piece i) pq ⟨x, hx⟩) = x :=
    DirectSum.coeLinearMap_of H.piece pq ⟨x, hx⟩
  have he' : e.symm x = DirectSum.lof ℂ (ℤ × ℤ) (fun i => H.piece i) pq ⟨x, hx⟩ :=
    e.symm_apply_eq.mpr he.symm
  change e (DirectSum.lmap (fun i => (deligneChar i t : ℂ) • LinearMap.id) (e.symm x)) = _
  rw [he', DirectSum.lmap_lof]
  exact DirectSum.coeLinearMap_of H.piece pq ⟨(deligneChar pq t : ℂ) • x, (H.piece pq).smul_mem _ hx⟩

/-- A multi-weight **joint rational Hodge structure** on a finite direct sum `V = ⨁_i V_i`
of pure rational Hodge structures of possibly different weights `w_i` (Section 1:
`V = ⨁_i H^{j_i}(X_i(ℂ), ℚ)` in arbitrary degrees `j_i`). -/
structure JointHodgeStructure {m : ℕ} (V : Fin m → Type*)
    [∀ i, AddCommGroup (V i)] [∀ i, Module ℚ (V i)] (w : Fin m → ℤ) where
  component : ∀ i : Fin m, PureHodgeStructure (V i) (w i)

/-- The combined Deligne torus action `ℂˣ × ℂˣ →* GL(ℂ ⊗[ℚ] (∀ i, V i))` of a multi-weight
joint Hodge structure, acting on each summand `ℂ ⊗[ℚ] V_i` via `(H.component i).torusAction`. -/
def JointHodgeStructure.torusAction {m : ℕ} {V : Fin m → Type*}
    [∀ i, AddCommGroup (V i)] [∀ i, Module ℚ (V i)] {w : Fin m → ℤ}
    (H : JointHodgeStructure V w) :
    (ℂˣ × ℂˣ) →* ((ℂ ⊗[ℚ] (∀ i, V i)) ≃ₗ[ℂ] (ℂ ⊗[ℚ] (∀ i, V i))) :=
  let e : (ℂ ⊗[ℚ] (∀ i, V i)) ≃ₗ[ℂ] (∀ i, ℂ ⊗[ℚ] V i) :=
    TensorProduct.piRight ℚ ℂ ℂ V
  { toFun := fun t =>
      e.trans ((LinearEquiv.piCongrRight fun i => (H.component i).torusAction t).trans e.symm)
    map_one' := by
      apply LinearEquiv.ext; intro x
      change e.symm (fun i => (H.component i).torusAction 1 (e x i)) = x
      simp
    map_mul' := fun s t => by
      apply LinearEquiv.ext; intro x
      change e.symm (fun i => (H.component i).torusAction (s * t) (e x i)) =
        e.symm (fun i => (H.component i).torusAction s ((e (e.symm (fun j => (H.component j).torusAction t (e x j)))) i))
      rw [e.apply_symm_apply]
      congr 1; funext i
      rw [map_mul]; rfl }

/-- Matrix representation `(ℂˣ × ℂˣ) →* GL_n(ℂ)` of a Hodge torus action on `ℂ ⊗[ℚ] V`
with respect to a `ℚ`-basis `b : Module.Basis (Fin n) ℚ V` (wiring `PureHodgeStructure` and
`JointHodgeStructure` directly into `mumfordTateHopfIdeal`). -/
def torusActionMatrix {V : Type*} [AddCommGroup V] [Module ℚ V] {n : ℕ}
    (b : Module.Basis (Fin n) ℚ V)
    (act : (ℂˣ × ℂˣ) →* ((ℂ ⊗[ℚ] V) ≃ₗ[ℂ] (ℂ ⊗[ℚ] V))) :
    (ℂˣ × ℂˣ) →* Matrix.GeneralLinearGroup (Fin n) ℂ :=
  let bℂ : Module.Basis (Fin n) ℂ (ℂ ⊗[ℚ] V) := b.baseChange ℂ
  { toFun := fun t =>
      { val := LinearMap.toMatrix bℂ bℂ (act t).toLinearMap
        inv := LinearMap.toMatrix bℂ bℂ (act t⁻¹).toLinearMap
        val_inv := by
          rw [← LinearMap.toMatrix_comp bℂ bℂ bℂ]
          have hcomp : (act t).toLinearMap.comp (act t⁻¹).toLinearMap = LinearMap.id := by
            apply LinearMap.ext; intro x
            change (act t * act t⁻¹) x = x; rw [← map_mul, mul_inv_cancel, map_one]; rfl
          rw [hcomp, LinearMap.toMatrix_id]
        inv_val := by
          rw [← LinearMap.toMatrix_comp bℂ bℂ bℂ]
          have hcomp : (act t⁻¹).toLinearMap.comp (act t).toLinearMap = LinearMap.id := by
            apply LinearMap.ext; intro x
            change (act t⁻¹ * act t) x = x; rw [← map_mul, inv_mul_cancel, map_one]; rfl
          rw [hcomp, LinearMap.toMatrix_id] }
    map_one' := by
      apply Units.ext
      change LinearMap.toMatrix bℂ bℂ (act 1).toLinearMap = 1
      rw [map_one]
      exact LinearMap.toMatrix_id bℂ
    map_mul' := fun s t => by
      apply Units.ext
      change LinearMap.toMatrix bℂ bℂ (act (s * t)).toLinearMap =
        LinearMap.toMatrix bℂ bℂ (act s).toLinearMap * LinearMap.toMatrix bℂ bℂ (act t).toLinearMap
      rw [← LinearMap.toMatrix_comp bℂ bℂ bℂ, map_mul]
      rfl }

/-! ## 2. Hopf algebra of `GL_n` in matrix & inverse-matrix entries, and Mumford–Tate group -/

/-- Variables for matrix entries (`Sum.inl (i, j)`) and inverse-matrix entries (`Sum.inr (i, j)`). -/
abbrev MatInvVar (n : ℕ) : Type := (Fin n × Fin n) ⊕ (Fin n × Fin n)

/-- Polynomial ring `R[X_{ij}, Y_{ij}]` in matrix and inverse-matrix entries. -/
abbrev MatInvPoly (n : ℕ) (R : Type*) [CommSemiring R] : Type _ :=
  MvPolynomial (MatInvVar n) R

/-- Evaluation of `f ∈ R[X, Y]` at `(g, g⁻¹)` for `g ∈ GL_n(S)` over an `R`-algebra `S`. -/
def evalMatInv {n : ℕ} {R S : Type*} [CommSemiring R] [CommRing S] [Algebra R S]
    (g : Matrix.GeneralLinearGroup (Fin n) S) : MatInvPoly n R →ₐ[R] S :=
  MvPolynomial.aeval fun v =>
    match v with
    | Sum.inl (i, j) => g.val i j
    | Sum.inr (i, j) => (g⁻¹).val i j

/-- Evaluation of a pair of matrices `(g₁, g₂)` on `MatInvPoly n R ⊗[R] MatInvPoly n R`. -/
def evalMatInvPair {n : ℕ} {R S : Type*} [CommRing R] [CommRing S] [Algebra R S]
    (g₁ g₂ : Matrix.GeneralLinearGroup (Fin n) S) :
    (MatInvPoly n R ⊗[R] MatInvPoly n R) →ₐ[R] S :=
  Algebra.TensorProduct.lift (evalMatInv g₁) (evalMatInv g₂) (fun _ _ => Commute.all _ _)

/-- The Hopf antipode (inversion) `X_{ij} ↦ Y_{ij}, Y_{ij} ↦ X_{ij}` on `R[X, Y]`. -/
def matInvAntipode (n : ℕ) (R : Type*) [CommSemiring R] :
    MatInvPoly n R →ₐ[R] MatInvPoly n R :=
  MvPolynomial.aeval fun v => MvPolynomial.X v.swap

lemma evalMatInv_antipode {n : ℕ} {R S : Type*} [CommSemiring R] [CommRing S] [Algebra R S]
    (g : Matrix.GeneralLinearGroup (Fin n) S) (f : MatInvPoly n R) :
    evalMatInv g (matInvAntipode n R f) = evalMatInv g⁻¹ f := by
  induction f using MvPolynomial.induction_on with
  | C r => simp [matInvAntipode, evalMatInv]
  | add p q hp hq => simp [map_add, hp, hq]
  | mul_X p v hp =>
    rw [map_mul, map_mul, map_mul, hp]
    congr 1
    cases v <;> simp [matInvAntipode, evalMatInv]

/-- The Hopf comultiplication `Δ : R[X, Y] → R[X, Y] ⊗_R R[X, Y]` for matrix multiplication:
`X_{ij} ↦ ∑_k X_{ik} ⊗ X_{kj}` and `Y_{ij} ↦ ∑_k Y_{kj} ⊗ Y_{ik}` (since `(g₁ g₂)⁻¹ = g₂⁻¹ g₁⁻¹`). -/
def matInvComul (n : ℕ) (R : Type*) [CommRing R] :
    MatInvPoly n R →ₐ[R] (MatInvPoly n R ⊗[R] MatInvPoly n R) :=
  MvPolynomial.aeval fun v =>
    match v with
    | Sum.inl (i, j) =>
      ∑ k : Fin n, MvPolynomial.X (Sum.inl (i, k)) ⊗ₜ[R] MvPolynomial.X (Sum.inl (k, j))
    | Sum.inr (i, j) =>
      ∑ k : Fin n, MvPolynomial.X (Sum.inr (k, j)) ⊗ₜ[R] MvPolynomial.X (Sum.inr (i, k))

lemma evalMatInvPair_comul {n : ℕ} {R S : Type*} [CommRing R] [CommRing S] [Algebra R S]
    (g₁ g₂ : Matrix.GeneralLinearGroup (Fin n) S) (f : MatInvPoly n R) :
    evalMatInvPair g₁ g₂ (matInvComul n R f) = evalMatInv (g₁ * g₂) f := by
  induction f using MvPolynomial.induction_on with
  | C r => simp [matInvComul, evalMatInvPair, evalMatInv]
  | add p q hp hq => simp [map_add, hp, hq]
  | mul_X p v hp =>
    rw [map_mul, map_mul, map_mul, hp]
    congr 1
    cases v with
    | inl ij =>
      rcases ij with ⟨i, j⟩
      simp [matInvComul, evalMatInvPair, evalMatInv, Matrix.mul_apply]
    | inr ij =>
      rcases ij with ⟨i, j⟩
      simp only [matInvComul, aeval_X, map_sum, evalMatInvPair, Algebra.TensorProduct.lift_tmul,
        evalMatInv, mul_inv_rev, Matrix.GeneralLinearGroup.coe_mul, Matrix.mul_apply]
      refine Finset.sum_congr rfl fun k _ => mul_comm _ _

/-- The `ℚ`-submodule `J ⊗ A + A ⊗ J ⊆ A ⊗_ℚ A` for an ideal `J ⊆ ℚ[X, Y]`. -/
def idealTensorSum {n : ℕ} (J : Ideal (MatInvPoly n ℚ)) :
    Submodule ℚ (MatInvPoly n ℚ ⊗[ℚ] MatInvPoly n ℚ) :=
  LinearMap.range (LinearMap.rTensor (MatInvPoly n ℚ) (J.subtype.restrictScalars ℚ)) ⊔
    LinearMap.range (LinearMap.lTensor (MatInvPoly n ℚ) (J.subtype.restrictScalars ℚ))

lemma idealTensorSum_mono {n : ℕ} {J₁ J₂ : Ideal (MatInvPoly n ℚ)} (h : J₁ ≤ J₂) :
    idealTensorSum J₁ ≤ idealTensorSum J₂ := by
  refine sup_le ?_ ?_
  · rintro _ ⟨x, rfl⟩
    refine Submodule.mem_sup_left ?_
    induction x using TensorProduct.inductionOn with
    | tmul a b => exact ⟨⟨a.1, h a.2⟩ ⊗ₜ[ℚ] b, rfl⟩
    | add x y hx hy =>
      rcases hx with ⟨u, hu⟩; rcases hy with ⟨v, hv⟩
      exact ⟨u + v, by simp [map_add, hu, hv]⟩
  · rintro _ ⟨x, rfl⟩
    refine Submodule.mem_sup_right ?_
    induction x using TensorProduct.inductionOn with
    | tmul a b => exact ⟨a ⊗ₜ[ℚ] ⟨b.1, h b.2⟩, rfl⟩
    | add x y hx hy =>
      rcases hx with ⟨u, hu⟩; rcases hy with ⟨v, hv⟩
      exact ⟨u + v, by simp [map_add, hu, hv]⟩

/-- An ideal `J ⊆ ℚ[X, Y]` is a **Hopf ideal** (defining a closed `ℚ`-algebraic subgroup scheme
of `GL_{n, ℚ}`) if it vanishes at `1`, is stable under inversion, and satisfies `Δ(J) ⊆ J ⊗ A + A ⊗ J`. -/
structure IsAlgebraicSubgroupIdeal {n : ℕ} (J : Ideal (MatInvPoly n ℚ)) : Prop where
  counit : ∀ f ∈ J, evalMatInv (1 : Matrix.GeneralLinearGroup (Fin n) ℚ) f = 0
  antipode : ∀ f ∈ J, matInvAntipode n ℚ f ∈ J
  comul : ∀ f ∈ J, matInvComul n ℚ f ∈ idealTensorSum J

/-- Any supremum of Hopf ideals is a Hopf ideal. -/
theorem isAlgebraicSubgroupIdeal_sSup {n : ℕ} (S : Set (Ideal (MatInvPoly n ℚ)))
    (hS : ∀ J ∈ S, IsAlgebraicSubgroupIdeal J) :
    IsAlgebraicSubgroupIdeal (sSup S) where
  counit := by
    have hle : sSup S ≤ RingHom.ker (evalMatInv (1 : Matrix.GeneralLinearGroup (Fin n) ℚ)).toRingHom :=
      sSup_le fun J hJ f hf => (hS J hJ).counit f hf
    exact fun f hf => hle hf
  antipode := by
    have hle : sSup S ≤ (sSup S).comap (matInvAntipode n ℚ).toRingHom :=
      sSup_le fun J hJ f hf => le_sSup hJ ((hS J hJ).antipode f hf)
    exact fun f hf => hle hf
  comul := by
    have hmul : ∀ (c : MatInvPoly n ℚ) (u : MatInvPoly n ℚ ⊗[ℚ] MatInvPoly n ℚ),
        u ∈ idealTensorSum (sSup S) → matInvComul n ℚ c * u ∈ idealTensorSum (sSup S) := by
      intro c u hu
      have hmul_any : ∀ (w u : MatInvPoly n ℚ ⊗[ℚ] MatInvPoly n ℚ),
          u ∈ idealTensorSum (sSup S) → w * u ∈ idealTensorSum (sSup S) := by
        intro w u hu
        rcases Submodule.mem_sup.mp hu with ⟨u₁, hu₁, u₂, hu₂, rfl⟩
        rw [mul_add]
        refine Submodule.add_mem _ (Submodule.mem_sup_left ?_) (Submodule.mem_sup_right ?_)
        · rcases hu₁ with ⟨x, rfl⟩
          clear hu hu₂
          induction w using TensorProduct.inductionOn with
          | tmul p q =>
            induction x using TensorProduct.inductionOn with
            | tmul a b =>
              exact ⟨⟨p * a.1, (sSup S).mul_mem_left p a.2⟩ ⊗ₜ[ℚ] (q * b), by
                simp [Algebra.TensorProduct.tmul_mul_tmul]⟩
            | add x₁ x₂ hx₁ hx₂ =>
              rw [map_add, mul_add]
              exact Submodule.add_mem _ hx₁ hx₂
          | add w₁ w₂ hw₁ hw₂ =>
            rw [add_mul]
            exact Submodule.add_mem _ hw₁ hw₂
        · rcases hu₂ with ⟨x, rfl⟩
          clear hu hu₁
          induction w using TensorProduct.inductionOn with
          | tmul p q =>
            induction x using TensorProduct.inductionOn with
            | tmul a b =>
              exact ⟨(p * a) ⊗ₜ[ℚ] ⟨q * b.1, (sSup S).mul_mem_left q b.2⟩, by
                simp [Algebra.TensorProduct.tmul_mul_tmul]⟩
            | add x₁ x₂ hx₁ hx₂ =>
              rw [map_add, mul_add]
              exact Submodule.add_mem _ hx₁ hx₂
          | add w₁ w₂ hw₁ hw₂ =>
            rw [add_mul]
            exact Submodule.add_mem _ hw₁ hw₂
      exact hmul_any (matInvComul n ℚ c) u hu
    let KIdeal : Ideal (MatInvPoly n ℚ) :=
      { carrier := { f | matInvComul n ℚ f ∈ idealTensorSum (sSup S) }
        zero_mem' := by simp
        add_mem' := fun {a b} ha hb => by
          change matInvComul n ℚ (a + b) ∈ idealTensorSum (sSup S)
          rw [map_add]
          exact (idealTensorSum (sSup S)).add_mem ha hb
        smul_mem' := fun c _ hx => by
          change matInvComul n ℚ (c * _) ∈ idealTensorSum (sSup S)
          rw [map_mul]
          exact hmul c _ hx }
    have hle : sSup S ≤ KIdeal :=
      sSup_le fun J hJ f hf => idealTensorSum_mono (le_sSup hJ) ((hS J hJ).comul f hf)
    exact fun f hf => hle hf

/-- The **Mumford–Tate Hopf ideal** of a Hodge torus action `h : ℂˣ × ℂˣ →* GL_n(ℂ)`:
the largest Hopf ideal in `ℚ[X, Y]` vanishing on `Set.range h`. It defines the unique smallest
closed `ℚ`-algebraic subgroup `M = MT(V) ⊆ GL_{n, ℚ}` containing the image of `h`. -/
def mumfordTateHopfIdeal {n : ℕ} (h : (ℂˣ × ℂˣ) →* Matrix.GeneralLinearGroup (Fin n) ℂ) :
    Ideal (MatInvPoly n ℚ) :=
  sSup { J : Ideal (MatInvPoly n ℚ) |
    IsAlgebraicSubgroupIdeal J ∧ ∀ f ∈ J, ∀ t : ℂˣ × ℂˣ, evalMatInv (h t) f = 0 }

theorem isAlgebraicSubgroupIdeal_mumfordTate {n : ℕ}
    (h : (ℂˣ × ℂˣ) →* Matrix.GeneralLinearGroup (Fin n) ℂ) :
    IsAlgebraicSubgroupIdeal (mumfordTateHopfIdeal h) :=
  isAlgebraicSubgroupIdeal_sSup _ (fun _ hJ => hJ.1)

theorem evalMatInv_eq_zero_of_mem_mumfordTateHopfIdeal {n : ℕ}
    (h : (ℂˣ × ℂˣ) →* Matrix.GeneralLinearGroup (Fin n) ℂ)
    {f : MatInvPoly n ℚ} (hf : f ∈ mumfordTateHopfIdeal h) (t : ℂˣ × ℂˣ) :
    evalMatInv (h t) f = 0 := by
  have hle : mumfordTateHopfIdeal h ≤ RingHom.ker (evalMatInv (h t)).toRingHom :=
    sSup_le fun J hJ f hf => hJ.2 f hf t
  exact hle hf

lemma evalMatInv_one_map {n : ℕ} (R : Type*) [CommRing R] [Algebra ℚ R] (f : MatInvPoly n ℚ) :
    evalMatInv (1 : Matrix.GeneralLinearGroup (Fin n) R) f =
      algebraMap ℚ R (evalMatInv (1 : Matrix.GeneralLinearGroup (Fin n) ℚ) f) := by
  induction f using MvPolynomial.induction_on with
  | C r => simp [evalMatInv]
  | add p q hp hq => simp [map_add, hp, hq]
  | mul_X p v hp =>
    rw [map_mul, map_mul, map_mul, hp]
    congr 1
    cases v with
    | inl ij => rcases ij with ⟨i, j⟩; by_cases hij : i = j <;> simp [evalMatInv, Matrix.one_apply, hij]
    | inr ij => rcases ij with ⟨i, j⟩; by_cases hij : i = j <;> simp [evalMatInv, Matrix.one_apply, hij]

/-- The `R`-points `G(R) ≤ GL_n(R)` of a closed `ℚ`-algebraic subgroup defined by a Hopf ideal `J`. -/
def algebraicSubgroupPoints {n : ℕ} {J : Ideal (MatInvPoly n ℚ)}
    (hJ : IsAlgebraicSubgroupIdeal J) (R : Type*) [CommRing R] [Algebra ℚ R] :
    Subgroup (Matrix.GeneralLinearGroup (Fin n) R) where
  carrier := { g | ∀ f ∈ J, evalMatInv g f = 0 }
  one_mem' := fun f hf => by
    rw [evalMatInv_one_map R f, hJ.counit f hf, map_zero]
  mul_mem' := fun {g₁ g₂} h₁ h₂ f hf => by
    rw [← evalMatInvPair_comul g₁ g₂ f]
    have hcom : matInvComul n ℚ f ∈ idealTensorSum J := hJ.comul f hf
    rcases Submodule.mem_sup.mp hcom with ⟨u, hu, v, hv, huv⟩
    rw [← huv, map_add]
    have hu0 : evalMatInvPair g₁ g₂ u = 0 := by
      rcases hu with ⟨x, rfl⟩
      clear hv huv
      induction x using TensorProduct.inductionOn with
      | tmul a b =>
        change evalMatInvPair g₁ g₂ (a.1 ⊗ₜ[ℚ] b) = 0
        rw [evalMatInvPair, Algebra.TensorProduct.lift_tmul, h₁ a.1 a.2, zero_mul]
      | add x y hx hy => simp [map_add, hx, hy]
    have hv0 : evalMatInvPair g₁ g₂ v = 0 := by
      rcases hv with ⟨x, rfl⟩
      clear hu hu0 huv
      induction x using TensorProduct.inductionOn with
      | tmul a b =>
        change evalMatInvPair g₁ g₂ (a ⊗ₜ[ℚ] b.1) = 0
        rw [evalMatInvPair, Algebra.TensorProduct.lift_tmul, h₂ b.1 b.2, mul_zero]
      | add x y hx hy => simp [map_add, hx, hy]
    simp [hu0, hv0]
  inv_mem' := fun {g} hg f hf => by
    rw [← evalMatInv_antipode g f]
    exact hg _ (hJ.antipode f hf)

/-- The `R`-points `M(R) ≤ GL_n(R)` of the Mumford–Tate group for any `ℚ`-algebra `R`
(in particular `M(ℂ)` and `M(ℚ_ℓ)`). -/
def mumfordTatePoints {n : ℕ} (h : (ℂˣ × ℂˣ) →* Matrix.GeneralLinearGroup (Fin n) ℂ)
    (R : Type*) [CommRing R] [Algebra ℚ R] :
    Subgroup (Matrix.GeneralLinearGroup (Fin n) R) :=
  algebraicSubgroupPoints (isAlgebraicSubgroupIdeal_mumfordTate h) R

lemma hodgeTorus_mem_mumfordTatePoints {n : ℕ}
    (h : (ℂˣ × ℂˣ) →* Matrix.GeneralLinearGroup (Fin n) ℂ) (t : ℂˣ × ℂˣ) :
    h t ∈ mumfordTatePoints h ℂ :=
  fun _ hf => evalMatInv_eq_zero_of_mem_mumfordTateHopfIdeal h hf t

/-- The integral points `M(ℤ_ℓ) ≤ GL_n(ℤ_ℓ)` of the Mumford–Tate group: the stabilizer of the
integral lattice `ℤ_ℓ^n` inside `M(ℚ_ℓ)` (Section 1). -/
def mumfordTateIntPoints {n : ℕ} (h : (ℂˣ × ℂˣ) →* Matrix.GeneralLinearGroup (Fin n) ℂ)
    (ℓ : ℕ) [Fact ℓ.Prime] :
    Subgroup (Matrix.GeneralLinearGroup (Fin n) ℤ_[ℓ]) :=
  (mumfordTatePoints h ℚ_[ℓ]).comap
    (Matrix.GeneralLinearGroup.map (algebraMap ℤ_[ℓ] ℚ_[ℓ]))

/-- Integral polynomial equations of `M` in matrix and inverse-matrix entries of total degree
at most `D` (Theorem 1.1(2)): elements of `ℤ[X, Y]` of total degree `≤ D` whose rational
image lies in `mumfordTateHopfIdeal h`. -/
def integralEquationsOfMT {n : ℕ} (h : (ℂˣ × ℂˣ) →* Matrix.GeneralLinearGroup (Fin n) ℂ)
    (D : ℕ) : Set (MatInvPoly n ℤ) :=
  { f | f.totalDegree ≤ D ∧ MvPolynomial.map (Int.castRingHom ℚ) f ∈ mumfordTateHopfIdeal h }

lemma evalMatInv_eq_zero_of_mem_integralEquationsOfMT {n : ℕ}
    {h : (ℂˣ × ℂˣ) →* Matrix.GeneralLinearGroup (Fin n) ℂ} {D : ℕ}
    {f : MatInvPoly n ℤ} (hf : f ∈ integralEquationsOfMT h D)
    {R : Type*} [CommRing R] [Algebra ℚ R]
    {g : Matrix.GeneralLinearGroup (Fin n) R} (hg : g ∈ mumfordTatePoints h R) :
    evalMatInv g f = 0 := by
  have hmap : ∀ q : MatInvPoly n ℤ,
      evalMatInv g (MvPolynomial.map (Int.castRingHom ℚ) q) = evalMatInv g q := by
    intro q
    induction q using MvPolynomial.induction_on with
    | C r => simp [evalMatInv]
    | add p q hp hq => simp [map_add, hp, hq]
    | mul_X p v hp =>
      rw [map_mul, map_mul, map_mul, hp]
      congr 1
      cases v <;> simp [evalMatInv]
  rw [← hmap f]
  exact hg _ hf.2

/-- Exact degree-`≤ D` mod-`ℓ` residual equations of a subgroup `H_ℓ ≤ GL_n(𝔽_ℓ)` matching the
reductions of integral polynomial equations of `M` (Theorem 1.1(2)). -/
def HasExactResidualEquations {n : ℕ} (h : (ℂˣ × ℂˣ) →* Matrix.GeneralLinearGroup (Fin n) ℂ)
    {ℓ : ℕ} (H_ℓ : Subgroup (Matrix.GeneralLinearGroup (Fin n) (ZMod ℓ))) (D : ℕ) : Prop :=
  ∀ f : MatInvPoly n (ZMod ℓ), f.totalDegree ≤ D →
    ((∀ g ∈ H_ℓ, evalMatInv g f = 0) ↔
      ∃ F ∈ integralEquationsOfMT h D, MvPolynomial.map (Int.castRingHom (ZMod ℓ)) F = f)

/-! ## 3. Concrete compiled witnesses: `ℚ(0)` and `ℚ(1)` -/

/-- Witness 1: Trivial weight-0 pure rational Hodge structure `ℚ(0)` on `Fin 1 → ℚ`. -/
def trivialHodgeStructure : PureHodgeStructure (Fin 1 → ℚ) 0 where
  piece pq := if pq = (0, 0) then ⊤ else ⊥
  weight_eq p q hpq := by
    have hne : (p, q) ≠ (0, 0) := by intro h; cases h; exact hpq rfl
    simp [hne]
  isInternal := by
    rw [DirectSum.isInternal_submodule_iff_iSupIndep_and_iSup_eq_top]
    refine ⟨?_, ?_⟩
    · intro pq
      rw [Submodule.disjoint_def]
      intro x hx1 hx2
      by_cases hpq : pq = (0, 0)
      · subst hpq
        have hbot : (⨆ j ≠ ((0 : ℤ), (0 : ℤ)),
            if j = (0, 0) then (⊤ : Submodule ℂ (ℂ ⊗[ℚ] (Fin 1 → ℚ))) else ⊥) = ⊥ := by
          refine iSup_eq_bot.mpr fun j => iSup_eq_bot.mpr fun hj => by simp [hj]
        rw [hbot] at hx2
        exact hx2
      · simp [hpq] at hx1; exact hx1
    · rw [eq_top_iff]
      intro x _
      exact Submodule.mem_iSup_of_mem (0, 0) (by simp)
  conj_mem p q x hx := by
    by_cases hpq : (p, q) = (0, 0)
    · rcases Prod.mk.inj hpq with ⟨rfl, rfl⟩; simp
    · simp [hpq] at hx; subst hx; simp

/-- Witness 2: Tate weight-`(-2)` pure rational Hodge structure `ℚ(1)` on `Fin 1 → ℚ`. -/
def tateHodgeStructure : PureHodgeStructure (Fin 1 → ℚ) (-2) where
  piece pq := if pq = (-1, -1) then ⊤ else ⊥
  weight_eq p q hpq := by
    have hne : (p, q) ≠ (-1, -1) := by intro h; cases h; exact hpq (by norm_num)
    simp [hne]
  isInternal := by
    rw [DirectSum.isInternal_submodule_iff_iSupIndep_and_iSup_eq_top]
    refine ⟨?_, ?_⟩
    · intro pq
      rw [Submodule.disjoint_def]
      intro x hx1 hx2
      by_cases hpq : pq = (-1, -1)
      · subst hpq
        have hbot : (⨆ j ≠ ((-1 : ℤ), (-1 : ℤ)),
            if j = (-1, -1) then (⊤ : Submodule ℂ (ℂ ⊗[ℚ] (Fin 1 → ℚ))) else ⊥) = ⊥ := by
          refine iSup_eq_bot.mpr fun j => iSup_eq_bot.mpr fun hj => by simp [hj]
        rw [hbot] at hx2
        exact hx2
      · simp [hpq] at hx1; exact hx1
    · rw [eq_top_iff]
      intro x _
      exact Submodule.mem_iSup_of_mem (-1, -1) (by simp)
  conj_mem p q x hx := by
    by_cases hpq : (p, q) = (-1, -1)
    · rcases Prod.mk.inj hpq with ⟨rfl, rfl⟩; simp
    · simp [hpq] at hx; subst hx; simp

/-- The augmentation ideal `ker(evalMatInv 1) ⊆ ℚ[X, Y]` is a Hopf ideal. -/
theorem isAlgebraicSubgroupIdeal_ker_one (n : ℕ) :
    IsAlgebraicSubgroupIdeal (RingHom.ker (evalMatInv (1 : Matrix.GeneralLinearGroup (Fin n) ℚ)).toRingHom) where
  counit f hf := hf
  antipode f hf := by
    change evalMatInv (1 : Matrix.GeneralLinearGroup (Fin n) ℚ) (matInvAntipode n ℚ f) = 0
    rw [evalMatInv_antipode, inv_one]
    exact hf
  comul f hf := by
    set J := RingHom.ker (@evalMatInv n ℚ ℚ _ _ _ (1 : Matrix.GeneralLinearGroup (Fin n) ℚ)).toRingHom
    have hdiff : ∀ p : MatInvPoly n ℚ,
        matInvComul n ℚ p - (1 : MatInvPoly n ℚ) ⊗ₜ[ℚ] p ∈
          LinearMap.range (LinearMap.rTensor (MatInvPoly n ℚ) (J.subtype.restrictScalars ℚ)) := by
      intro p
      induction p using MvPolynomial.induction_on with
      | C r =>
        have h0 : matInvComul n ℚ (C r) - (1 : MatInvPoly n ℚ) ⊗ₜ[ℚ] (C r) = 0 := by
          have hc1 : matInvComul n ℚ (C r) = (C r) ⊗ₜ[ℚ] (1 : MatInvPoly n ℚ) := by
            rw [MvPolynomial.C_eq_algebraMap, AlgHom.commutes]
            rfl
          have hc2 : (C r) ⊗ₜ[ℚ] (1 : MatInvPoly n ℚ) = (1 : MatInvPoly n ℚ) ⊗ₜ[ℚ] (C r) := by
            rw [MvPolynomial.C_eq_algebraMap, Algebra.algebraMap_eq_smul_one,
              TensorProduct.smul_tmul, ← Algebra.algebraMap_eq_smul_one]
          rw [hc1, hc2, sub_self]
        rw [h0]
        exact Submodule.zero_mem _
      | add p q hp hq =>
        have hrew : matInvComul n ℚ (p + q) - 1 ⊗ₜ[ℚ] (p + q) =
            (matInvComul n ℚ p - 1 ⊗ₜ[ℚ] p) + (matInvComul n ℚ q - 1 ⊗ₜ[ℚ] q) := by
          rw [map_add, TensorProduct.tmul_add]; abel
        rw [hrew]
        exact Submodule.add_mem _ hp hq
      | mul_X p v hp =>
        have hmul_mem : ∀ (u w : MatInvPoly n ℚ ⊗[ℚ] MatInvPoly n ℚ),
            u ∈ LinearMap.range (LinearMap.rTensor (MatInvPoly n ℚ) (J.subtype.restrictScalars ℚ)) →
            u * w ∈ LinearMap.range (LinearMap.rTensor (MatInvPoly n ℚ) (J.subtype.restrictScalars ℚ)) := by
          intro u w hu
          rcases hu with ⟨x, rfl⟩
          induction w using TensorProduct.inductionOn with
          | tmul c d =>
            induction x using TensorProduct.inductionOn with
            | tmul a b =>
              refine ⟨⟨a.1 * c, J.mul_mem_right c a.2⟩ ⊗ₜ[ℚ] (b * d), ?_⟩
              simp [Algebra.TensorProduct.tmul_mul_tmul]
            | add x₁ x₂ hx₁ hx₂ =>
              rw [map_add, add_mul]
              exact Submodule.add_mem _ hx₁ hx₂
          | add w₁ w₂ hw₁ hw₂ =>
            rw [mul_add]
            exact Submodule.add_mem _ hw₁ hw₂
        have hmul_left : ∀ (u w : MatInvPoly n ℚ ⊗[ℚ] MatInvPoly n ℚ),
            w ∈ LinearMap.range (LinearMap.rTensor (MatInvPoly n ℚ) (J.subtype.restrictScalars ℚ)) →
            u * w ∈ LinearMap.range (LinearMap.rTensor (MatInvPoly n ℚ) (J.subtype.restrictScalars ℚ)) := by
          intro u w hw; rw [mul_comm]; exact hmul_mem w u hw
        have hgen : matInvComul n ℚ (X v) - (1 : MatInvPoly n ℚ) ⊗ₜ[ℚ] (X v) ∈
            LinearMap.range (LinearMap.rTensor (MatInvPoly n ℚ) (J.subtype.restrictScalars ℚ)) := by
          cases v with
          | inl ij =>
            rcases ij with ⟨i, j⟩
            have hsum : (∑ k : Fin n, (X (Sum.inl (i, k)) - C (if i = k then (1 : ℚ) else 0)) ⊗ₜ[ℚ]
                (X (Sum.inl (k, j)) : MatInvPoly n ℚ)) =
                matInvComul n ℚ (X (Sum.inl (i, j))) - 1 ⊗ₜ[ℚ] X (Sum.inl (i, j)) := by
              simp only [TensorProduct.sub_tmul, Finset.sum_sub_distrib, matInvComul, aeval_X]
              congr 1
              rw [Finset.sum_eq_single i]
              · simp
              · intro k _ hki
                have hne : i ≠ k := hki.symm
                simp [hne]
              · intro hi; exact absurd (Finset.mem_univ i) hi
            rw [← hsum]
            refine Submodule.sum_mem _ fun k _ => ?_
            have hmem : (X (Sum.inl (i, k)) - C (if i = k then (1 : ℚ) else 0)) ∈ J := by
              change evalMatInv (1 : Matrix.GeneralLinearGroup (Fin n) ℚ) _ = 0
              by_cases hik : i = k <;> simp [evalMatInv, Matrix.one_apply, hik]
            exact ⟨⟨_, hmem⟩ ⊗ₜ[ℚ] X (Sum.inl (k, j)), rfl⟩
          | inr ij =>
            rcases ij with ⟨i, j⟩
            have hsum : (∑ k : Fin n, (X (Sum.inr (k, j)) - C (if k = j then (1 : ℚ) else 0)) ⊗ₜ[ℚ]
                (X (Sum.inr (i, k)) : MatInvPoly n ℚ)) =
                matInvComul n ℚ (X (Sum.inr (i, j))) - 1 ⊗ₜ[ℚ] X (Sum.inr (i, j)) := by
              simp only [TensorProduct.sub_tmul, Finset.sum_sub_distrib, matInvComul, aeval_X]
              congr 1
              rw [Finset.sum_eq_single j]
              · simp
              · intro k _ hkj
                simp [hkj]
              · intro hj; exact absurd (Finset.mem_univ j) hj
            rw [← hsum]
            refine Submodule.sum_mem _ fun k _ => ?_
            have hmem : (X (Sum.inr (k, j)) - C (if k = j then (1 : ℚ) else 0)) ∈ J := by
              change evalMatInv (1 : Matrix.GeneralLinearGroup (Fin n) ℚ) _ = 0
              by_cases hkj : k = j <;> simp [evalMatInv, Matrix.one_apply, hkj]
            exact ⟨⟨_, hmem⟩ ⊗ₜ[ℚ] X (Sum.inr (i, k)), rfl⟩
        have hdecomp : matInvComul n ℚ (p * X v) - 1 ⊗ₜ[ℚ] (p * X v) =
            (matInvComul n ℚ p - 1 ⊗ₜ[ℚ] p) * matInvComul n ℚ (X v) +
            (1 ⊗ₜ[ℚ] p) * (matInvComul n ℚ (X v) - 1 ⊗ₜ[ℚ] X v) := by
          rw [map_mul, sub_mul, mul_sub, Algebra.TensorProduct.tmul_mul_tmul, one_mul]
          abel
        rw [hdecomp]
        exact Submodule.add_mem _ (hmul_mem _ _ hp) (hmul_left _ _ hgen)
    have h1 : matInvComul n ℚ f - (1 : MatInvPoly n ℚ) ⊗ₜ[ℚ] f ∈ idealTensorSum J :=
      Submodule.mem_sup_left (hdiff f)
    have h2 : (1 : MatInvPoly n ℚ) ⊗ₜ[ℚ] f ∈ idealTensorSum J :=
      Submodule.mem_sup_right ⟨(1 : MatInvPoly n ℚ) ⊗ₜ[ℚ] ⟨f, hf⟩, rfl⟩
    have hsum := (idealTensorSum J).add_mem h1 h2
    simpa using hsum

/-- Witness 1 check: for the trivial torus action `h t = 1`, `M(ℂ) = {1}` and `M(ℤ_ℓ) = {1}`. -/
theorem witness_trivialMT_eq_bot (n : ℕ) (ℓ : ℕ) [Fact ℓ.Prime] :
    mumfordTatePoints (1 : (ℂˣ × ℂˣ) →* Matrix.GeneralLinearGroup (Fin n) ℂ) ℂ = ⊥ ∧
    mumfordTateIntPoints (1 : (ℂˣ × ℂˣ) →* Matrix.GeneralLinearGroup (Fin n) ℂ) ℓ = ⊥ := by
  set h : (ℂˣ × ℂˣ) →* Matrix.GeneralLinearGroup (Fin n) ℂ := 1
  set J := RingHom.ker (@evalMatInv n ℚ ℚ _ _ _ (1 : Matrix.GeneralLinearGroup (Fin n) ℚ)).toRingHom
  have hJ_le : J ≤ mumfordTateHopfIdeal h := by
    refine le_sSup ⟨isAlgebraicSubgroupIdeal_ker_one n, ?_⟩
    intro f hf t
    change evalMatInv (1 : Matrix.GeneralLinearGroup (Fin n) ℂ) f = 0
    have hf' : evalMatInv (1 : Matrix.GeneralLinearGroup (Fin n) ℚ) f = 0 := hf
    rw [evalMatInv_one_map ℂ f, hf', map_zero]
  have hM : ∀ (R : Type) [CommRing R] [Algebra ℚ R], mumfordTatePoints h R = ⊥ := by
    intro R _ _
    rw [eq_bot_iff]
    intro g hg
    ext i j
    have hmem : (X (Sum.inl (i, j)) - (C (if i = j then (1 : ℚ) else 0) : MatInvPoly n ℚ)) ∈ J := by
      change evalMatInv (1 : Matrix.GeneralLinearGroup (Fin n) ℚ) _ = 0
      by_cases hij : i = j <;> simp [evalMatInv, Matrix.one_apply, hij]
    have h0 := hg _ (hJ_le hmem)
    by_cases hij : i = j
    · simp only [hij, ↓reduceIte, map_sub, evalMatInv, aeval_X, map_one, sub_eq_zero] at h0
      simp [hij, h0]
    · simp only [hij, ↓reduceIte, evalMatInv, aeval_X, map_zero, sub_zero] at h0
      simp [hij, h0]
  refine ⟨hM ℂ, ?_⟩
  rw [eq_bot_iff]
  intro g hg
  have hq : Matrix.GeneralLinearGroup.map (algebraMap ℤ_[ℓ] ℚ_[ℓ]) g = 1 := by
    have hmem : Matrix.GeneralLinearGroup.map (algebraMap ℤ_[ℓ] ℚ_[ℓ]) g ∈ mumfordTatePoints h ℚ_[ℓ] := hg
    rw [hM ℚ_[ℓ]] at hmem
    exact hmem
  apply Units.ext
  apply Matrix.ext
  intro i j
  have hij : (Matrix.GeneralLinearGroup.map (algebraMap ℤ_[ℓ] ℚ_[ℓ]) g).val i j =
      (1 : Matrix.GeneralLinearGroup (Fin n) ℚ_[ℓ]).val i j :=
    congrArg (fun M : Matrix.GeneralLinearGroup (Fin n) ℚ_[ℓ] => M.val i j) hq
  exact IsFractionRing.injective ℤ_[ℓ] ℚ_[ℓ] (by
    change algebraMap ℤ_[ℓ] ℚ_[ℓ] (g.val i j) = algebraMap ℤ_[ℓ] ℚ_[ℓ] ((1 : Matrix (Fin n) (Fin n) ℤ_[ℓ]) i j)
    by_cases h : i = j <;> simpa [Matrix.one_apply, h] using hij)

/-- Helper: `1 × 1` invertible matrix from a unit `u ∈ Rˣ`. -/
def gl1OfUnit {R : Type*} [CommRing R] (u : Rˣ) : Matrix.GeneralLinearGroup (Fin 1) R where
  val := Matrix.of fun _ _ => (u : R)
  inv := Matrix.of fun _ _ => ((u⁻¹ : Rˣ) : R)
  val_inv := by ext i j; fin_cases i; fin_cases j; simp [Matrix.mul_apply]
  inv_val := by ext i j; fin_cases i; fin_cases j; simp [Matrix.mul_apply]

/-- Helper: extract the `(0, 0)` unit of `g ∈ GL_1(R)`. -/
def unitOfGL1 {R : Type*} [CommRing R] (g : Matrix.GeneralLinearGroup (Fin 1) R) : Rˣ where
  val := g.val 0 0
  inv := (g⁻¹).val 0 0
  val_inv := by
    have h := congrArg (fun M : Matrix (Fin 1) (Fin 1) R => M 0 0) g.val_inv
    simpa [Matrix.mul_apply] using h
  inv_val := by
    have h := congrArg (fun M : Matrix (Fin 1) (Fin 1) R => M 0 0) g.inv_val
    simpa [Matrix.mul_apply] using h

lemma gl1OfUnit_unitOfGL1 {R : Type*} [CommRing R] (g : Matrix.GeneralLinearGroup (Fin 1) R) :
    gl1OfUnit (unitOfGL1 g) = g := by
  ext i j; fin_cases i; fin_cases j; rfl

/-- Witness 2 check: for the Tate Hodge torus `h(z₁, z₂) = (z₁ z₂)⁻¹` on `GL₁(ℂ)`,
`M(ℂ) = ⊤` (`GL₁(ℂ) = 𝔾_m(ℂ)`) and `M(ℤ_ℓ) = ⊤` (`ℤ_ℓˣ`). -/
def tateTorusGL1 : (ℂˣ × ℂˣ) →* Matrix.GeneralLinearGroup (Fin 1) ℂ where
  toFun t := gl1OfUnit (t.1 * t.2)⁻¹
  map_one' := by ext i j; fin_cases i; fin_cases j; simp [gl1OfUnit]
  map_mul' a b := by
    ext i j; fin_cases i; fin_cases j
    simp only [gl1OfUnit, Units.val_mul, Matrix.mul_apply, Finset.univ_unique, Fin.default_eq_zero,
      Finset.sum_singleton, Matrix.of_apply, Prod.fst_mul, Prod.snd_mul, mul_inv]
    ring

/-- `tateTorusGL1` is literally `torusActionMatrix` of `tateHodgeStructure` in the standard basis. -/
theorem torusActionMatrix_tateHodgeStructure :
    torusActionMatrix (Pi.basisFun ℚ (Fin 1)) tateHodgeStructure.torusAction = tateTorusGL1 := by
  apply MonoidHom.ext; intro t
  apply Units.ext; apply Matrix.ext; intro i j
  fin_cases i; fin_cases j
  let bℂ := (Pi.basisFun ℚ (Fin 1)).baseChange ℂ
  change (LinearMap.toMatrix bℂ bℂ (tateHodgeStructure.torusAction t).toLinearMap) 0 0 =
    ((t.1 * t.2)⁻¹ : ℂˣ)
  rw [LinearMap.toMatrix_apply]
  have hmem : bℂ 0 ∈ tateHodgeStructure.piece (-1, -1) := by simp [tateHodgeStructure]
  have hact := tateHodgeStructure.torusAction_apply_of_mem t hmem
  change (bℂ.repr (tateHodgeStructure.torusAction t (bℂ 0))) 0 = _
  rw [hact, map_smul, Finsupp.smul_apply, bℂ.repr_self, Finsupp.single_eq_same, smul_eq_mul, mul_one]
  simp [deligneChar, mul_comm]

theorem witness_tateMT_eq_top (ℓ : ℕ) [Fact ℓ.Prime] :
    mumfordTatePoints tateTorusGL1 ℂ = ⊤ ∧
    mumfordTateIntPoints tateTorusGL1 ℓ = ⊤ := by
  have hC : mumfordTatePoints tateTorusGL1 ℂ = ⊤ := by
    rw [eq_top_iff]
    intro g _
    let u := unitOfGL1 g
    have hEq : g = tateTorusGL1 (u⁻¹, 1) := by
      ext i j; fin_cases i; fin_cases j
      simp [tateTorusGL1, gl1OfUnit, u, unitOfGL1]
    rw [hEq]
    exact hodgeTorus_mem_mumfordTatePoints tateTorusGL1 (u⁻¹, 1)
  refine ⟨hC, ?_⟩
  rw [eq_top_iff]
  intro g _ f hf
  let d : ℕ := f.totalDegree
  let P : Polynomial ℚ :=
    ∑ m ∈ f.support, Polynomial.C (f.coeff m) *
      Polynomial.X ^ (d + m (Sum.inl (0, 0)) - m (Sum.inr (0, 0)))
  have hP_eval : ∀ (R : Type) [CommRing R] [Algebra ℚ R] (u : Rˣ),
      Polynomial.aeval (u : R) P = (u : R) ^ d * evalMatInv (gl1OfUnit u) f := by
    intro R _ _ u
    have hsum : evalMatInv (gl1OfUnit u) f =
        ∑ m ∈ f.support, algebraMap ℚ R (f.coeff m) *
          ((u : R) ^ (m (Sum.inl (0, 0))) * ((u⁻¹ : Rˣ) : R) ^ (m (Sum.inr (0, 0)))) := by
      conv_lhs => rw [MvPolynomial.as_sum f]
      rw [map_sum]
      refine Finset.sum_congr rfl fun m _ => ?_
      rw [evalMatInv, MvPolynomial.aeval_monomial]
      congr 1
      rw [Finsupp.prod_of_support_subset m (Finset.subset_univ _)]
      · simp [Fintype.prod_sum_type, Fintype.prod_prod_type, gl1OfUnit]
      · intro _ _; simp
    rw [hsum, Finset.mul_sum]
    simp only [P, map_sum, map_mul, Polynomial.aeval_C, map_pow, Polynomial.aeval_X]
    refine Finset.sum_congr rfl fun m hm => ?_
    have hdeg : m (Sum.inr (0, 0)) ≤ d := by
      have hle : m (Sum.inr (0, 0)) ≤ m.sum (fun _ k => k) := by
        by_cases hmem : Sum.inr (0, 0) ∈ m.support
        · exact Finset.single_le_sum (f := fun v => m v) (fun _ _ => Nat.zero_le _) hmem
        · simp [Finsupp.notMem_support_iff.mp hmem]
      exact le_trans hle (MvPolynomial.le_totalDegree hm)
    have hpow : (u : R) ^ (d + m (Sum.inl (0, 0)) - m (Sum.inr (0, 0))) =
        (u : R) ^ d * ((u : R) ^ (m (Sum.inl (0, 0))) * ((u⁻¹ : Rˣ) : R) ^ (m (Sum.inr (0, 0)))) := by
      have h1 : (u : R) ^ (d + m (Sum.inl (0, 0)) - m (Sum.inr (0, 0))) *
          (u : R) ^ (m (Sum.inr (0, 0))) = (u : R) ^ (d + m (Sum.inl (0, 0))) := by
        rw [← pow_add, Nat.sub_add_cancel (le_trans hdeg (Nat.le_add_right d _))]
      calc
        (u : R) ^ (d + m (Sum.inl (0, 0)) - m (Sum.inr (0, 0)))
            = (u : R) ^ (d + m (Sum.inl (0, 0)) - m (Sum.inr (0, 0))) *
              ((u : R) ^ (m (Sum.inr (0, 0))) * ((u⁻¹ : Rˣ) : R) ^ (m (Sum.inr (0, 0)))) := by
              rw [← mul_pow, Units.mul_inv, one_pow, mul_one]
        _ = ((u : R) ^ (d + m (Sum.inl (0, 0)) - m (Sum.inr (0, 0))) *
              (u : R) ^ (m (Sum.inr (0, 0)))) * ((u⁻¹ : Rˣ) : R) ^ (m (Sum.inr (0, 0))) := by
              rw [mul_assoc]
        _ = (u : R) ^ (d + m (Sum.inl (0, 0))) * ((u⁻¹ : Rˣ) : R) ^ (m (Sum.inr (0, 0))) := by
              rw [h1]
        _ = (u : R) ^ d * ((u : R) ^ (m (Sum.inl (0, 0))) * ((u⁻¹ : Rˣ) : R) ^ (m (Sum.inr (0, 0)))) := by
              rw [pow_add, mul_assoc]
    rw [hpow]
    ring
  have hP0 : P = 0 := by
    by_contra hne
    have hinf : ({ q : ℚ | q ≠ 0 } : Set ℚ).Infinite := by
      have heq : ({ q : ℚ | q ≠ 0 } : Set ℚ) = Set.univ \ {0} := by ext; simp
      rw [heq]
      exact Set.infinite_univ.sdiff (Set.finite_singleton 0)
    have hsub : { q : ℚ | q ≠ 0 } ⊆ (P.roots.toFinset : Set ℚ) := by
      intro q hq
      rw [Finset.mem_coe, Multiset.mem_toFinset, Polynomial.mem_roots hne, Polynomial.IsRoot]
      have hC0 : Polynomial.aeval (q : ℂ) P = 0 := by
        let u : ℂˣ := Units.mk0 (q : ℂ) (Rat.cast_ne_zero.mpr hq)
        have hqu : (q : ℂ) = (u : ℂ) := rfl
        rw [hqu, hP_eval ℂ u]
        have hmem : gl1OfUnit u ∈ mumfordTatePoints tateTorusGL1 ℂ := by
          rw [hC]; trivial
        rw [hmem f hf, mul_zero]
      have hcast : Polynomial.aeval (q : ℂ) P = ((P.eval q : ℚ) : ℂ) := by
        induction P using Polynomial.induction_on' with
        | add p₁ p₂ hp₁ hp₂ => simp [map_add, hp₁, hp₂]
        | monomial k a => simp
      rw [hcast] at hC0
      exact Rat.cast_eq_zero.mp hC0
    exact hinf ((P.roots.toFinset.finite_toSet).subset hsub)
  let gQ := Matrix.GeneralLinearGroup.map (algebraMap ℤ_[ℓ] ℚ_[ℓ]) g
  let uQ := unitOfGL1 gQ
  have hev := hP_eval ℚ_[ℓ] uQ
  rw [hP0, map_zero, gl1OfUnit_unitOfGL1] at hev
  exact (mul_eq_zero.mp hev.symm).resolve_left (pow_ne_zero d uQ.ne_zero)

end P202Foundations
