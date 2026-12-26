-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import Mathlib.Algebra.Algebra.Subalgebra.Basic
public import Mathlib.Algebra.MvPolynomial.Basic
public import Mathlib.Algebra.MvPolynomial.Degrees
public import Mathlib.Basic.Complex.Basic
public import Mathlib.Data.Nat.Factorization.Basic
public import Mathlib.Data.ZMod.Basic
public import Mathlib.GroupTheory.Index
public import Mathlib.GroupTheory.Nilpotent
public import Mathlib.GroupTheory.PGroup
public import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs
public import Mathlib.NumberTheory.Padics.RingHoms

@[expose] public section

namespace IntegralMTBrauer

/-! ## Core Group-Theoretic, Matrix-Polynomial, and p-Adic Definitions -/

/-- Explicit factorial bound `C_n = n! * ((n!)^2)!` from Lemma 3.3 controlling the prime-to-`p`
part of the normalizer-induced automorphism group of any finite `p`-subgroup of `GL_n(F_l)`. -/
def tameBound (n : ℕ) : ℕ :=
  n.factorial * (n.factorial ^ 2).factorial

/-- The prime-to-`p` part of a natural number `m`: `m / p ^ v_p(m)`. -/
def primeToPPart (p m : ℕ) : ℕ :=
  m / p ^ m.factorization p

/-- Upper unitriangular matrices over a commutative ring: `1` on the diagonal, `0` below it. -/
def IsUpperUnitriangular {n : ℕ} {R : Type*} [CommRing R]
    (M : Matrix (Fin n) (Fin n) R) : Prop :=
  (∀ i : Fin n, M i i = 1) ∧ (∀ i j : Fin n, j < i → M i j = 0)

/-- The conjugation homomorphism from the normalizer `N_G(P)` to `MulAut P`. -/
def normalizerAutHom {G : Type*} [Group G] (P : Subgroup G) :
    Subgroup.normalizer (P : Set G) →* MulAut P where
  toFun g :=
    { toFun := fun x =>
        ⟨g.1 * x.1 * g.1⁻¹, (Subgroup.mem_normalizer_iff.mp g.2 x.1).mp x.2⟩
      invFun := fun x =>
        ⟨g.1⁻¹ * x.1 * g.1,
          (Subgroup.mem_normalizer_iff.mp g.2 (g.1⁻¹ * x.1 * g.1)).mpr (by
            simp [mul_assoc])⟩
      left_inv := fun x => by
        ext
        simp [mul_assoc]
      right_inv := fun x => by
        ext
        simp [mul_assoc]
      map_mul' := fun x y => by
        ext
        simp [mul_assoc] }
  map_one' := by
    ext x
    simp
  map_mul' g h := by
    ext x
    simp [mul_assoc]

/-- The subgroup of `MulAut P` induced by conjugation from the normalizer `N_G(P)`. -/
def normalizerAutImage {G : Type*} [Group G] (P : Subgroup G) : Subgroup (MulAut P) :=
  (normalizerAutHom P).range

/-- Truncated matrix exponential `∑_{k=0}^{n-1} (k!)⁻¹ • X^k` over `ZMod ℓ` (for `ℓ > 2n`
and nilpotent `X` with `X^n = 0`). -/
noncomputable def truncExp {n ℓ : ℕ} [Fact ℓ.Prime]
    (X : Matrix (Fin n) (Fin n) (ZMod ℓ)) : Matrix (Fin n) (Fin n) (ZMod ℓ) :=
  (Finset.range n).sum (fun k => (((k.factorial : ZMod ℓ))⁻¹) • (X ^ k))

/-- Truncated matrix logarithm `∑_{k=1}^{n-1} (-1)^{k-1} k⁻¹ • (U - 1)^k` over `ZMod ℓ`
(for `ℓ > 2n` and unipotent `U` with `(U - 1)^n = 0`). -/
noncomputable def truncLog {n ℓ : ℕ} [Fact ℓ.Prime]
    (U : Matrix (Fin n) (Fin n) (ZMod ℓ)) : Matrix (Fin n) (Fin n) (ZMod ℓ) :=
  (Finset.Ico 1 n).sum (fun k =>
    (((-1 : ZMod ℓ) ^ (k - 1)) * ((k : ZMod ℓ))⁻¹) • ((U - 1) ^ k))

/-- Index type for formal polynomial variables in matrix entries (`Sum.inl`) and
inverse-matrix entries (`Sum.inr`) of an `n × n` matrix. -/
abbrev MatInvVar (n : ℕ) : Type :=
  (Fin n × Fin n) ⊕ (Fin n × Fin n)

/-- Evaluate a polynomial in matrix and inverse-matrix entries at a pair `(g, gInv)`. -/
noncomputable def evalMatInv {n : ℕ} {R : Type*} [CommRing R]
    (f : MvPolynomial (MatInvVar n) R)
    (g gInv : Matrix (Fin n) (Fin n) R) : R :=
  MvPolynomial.eval (fun v => match v with
    | Sum.inl (i, j) => g i j
    | Sum.inr (i, j) => gInv i j) f

/-- Evaluate a polynomial in matrix and inverse-matrix entries at `g ∈ GL_n(R)`. -/
noncomputable def evalGL {n : ℕ} {R : Type*} [CommRing R]
    (f : MvPolynomial (MatInvVar n) R)
    (g : Matrix.GeneralLinearGroup (Fin n) R) : R :=
  evalMatInv f g.val g.inv

/-- Reduction modulo `ℓ` of an integral polynomial in matrix and inverse-matrix entries. -/
noncomputable def redMatInvPoly (ℓ : ℕ) {n : ℕ} :
    MvPolynomial (MatInvVar n) ℤ →+* MvPolynomial (MatInvVar n) (ZMod ℓ) :=
  MvPolynomial.map (Int.castRingHom (ZMod ℓ))

/-- Homogeneous degree-1 polynomial in matrix entries only (`Sum.inl`) corresponding to a
coefficient matrix `C : Matrix (Fin n) (Fin n) R`: `∑_{i,j} C_{ij} X_{ij}`. -/
noncomputable def linearMatrixPoly {n : ℕ} {R : Type*} [CommRing R]
    (C : Matrix (Fin n) (Fin n) R) : MvPolynomial (MatInvVar n) R :=
  Finset.univ.sum (fun p : Fin n × Fin n =>
    MvPolynomial.C (C p.1 p.2) * MvPolynomial.X (Sum.inl p))

/-- Integral polynomial equations of total degree at most `D` in matrix and inverse-matrix entries
that vanish on a subset `M ⊆ GL_n(ℂ)` (such as `M(ℂ)` for a Mumford--Tate group). -/
def IntegralMatrixRelations {n : ℕ}
    (M : Set (Matrix.GeneralLinearGroup (Fin n) ℂ)) (D : ℕ) :
    Set (MvPolynomial (MatInvVar n) ℤ) :=
  { f | f.totalDegree ≤ D ∧
      ∀ g ∈ M, evalGL (MvPolynomial.map (Int.castRingHom ℂ) f) g = 0 }

/-- Residual polynomial equations over `ZMod ℓ` of total degree at most `D` in matrix and
inverse-matrix entries that vanish on a subgroup `H ≤ GL_n(ZMod ℓ)`. -/
def ResidualMatrixRelations {n ℓ : ℕ}
    (H : Subgroup (Matrix.GeneralLinearGroup (Fin n) (ZMod ℓ))) (D : ℕ) :
    Set (MvPolynomial (MatInvVar n) (ZMod ℓ)) :=
  { f | f.totalDegree ≤ D ∧ ∀ g ∈ H, evalGL f g = 0 }

/-- Reduction modulo `ℓ` on `ℓ`-adic general linear groups `GL_n(ℤ_ℓ) →* GL_n(ZMod ℓ)`. -/
noncomputable def padicReductionHom {n ℓ : ℕ} [Fact ℓ.Prime] :
    Matrix.GeneralLinearGroup (Fin n) ℤ_[ℓ] →*
      Matrix.GeneralLinearGroup (Fin n) (ZMod ℓ) :=
  Matrix.GeneralLinearGroup.map PadicInt.toZMod

/-- Reduction modulo `ℓ^r` on `ℓ`-adic general linear groups `GL_n(ℤ_ℓ) →* GL_n(ZMod (ℓ^r))`. -/
noncomputable def padicReductionPowHom {n ℓ : ℕ} [Fact ℓ.Prime] (r : ℕ) :
    Matrix.GeneralLinearGroup (Fin n) ℤ_[ℓ] →*
      Matrix.GeneralLinearGroup (Fin n) (ZMod (ℓ ^ r)) :=
  Matrix.GeneralLinearGroup.map (PadicInt.toZModPow r)

/-- The reduced residual image `H_ℓ ≤ GL_n(ZMod ℓ)` of an `ℓ`-adic Galois image
`Γ_ℓ ≤ GL_n(ℤ_ℓ)`. -/
noncomputable def reducedImage {n ℓ : ℕ} [Fact ℓ.Prime]
    (Γ : Subgroup (Matrix.GeneralLinearGroup (Fin n) ℤ_[ℓ])) :
    Subgroup (Matrix.GeneralLinearGroup (Fin n) (ZMod ℓ)) :=
  Γ.map padicReductionHom

/-- The `F_ℓ`-subalgebra of `Mat_n(F_ℓ)` generated by a subgroup `H ≤ GL_n(F_ℓ)`. -/
def matrixSpanSubalgebra {n ℓ : ℕ}
    (H : Subgroup (Matrix.GeneralLinearGroup (Fin n) (ZMod ℓ))) :
    Subalgebra (ZMod ℓ) (Matrix (Fin n) (Fin n) (ZMod ℓ)) :=
  Algebra.adjoin (ZMod ℓ) { A | ∃ g ∈ H, g.val = A }

end IntegralMTBrauer
