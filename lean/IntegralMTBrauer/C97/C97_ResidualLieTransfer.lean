-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import IntegralMTBrauer.Defs.GroupTheory
public import IntegralMTBrauer.Defs.IntegralMTAndBrauer
public import IntegralMTBrauer.Defs.C97Interfaces
public import Mathlib.Algebra.DualNumber
public import Mathlib.LinearAlgebra.Dual.Defs

import Mathlib.Algebra.MvPolynomial.Degrees
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic

namespace IntegralMTBrauer

@[expose] public section

/-! ### Section 6.2 Degree-2 Residual-Comparison Lie Transfer (`v1` lines 2368–2406)

Constructs explicit total-degree `≤ 2` matrix-inverse polynomials `adFormPoly φ X` and
`adDiffFormPoly φ X` evaluating to `φ (g X g⁻¹)` and `φ (g X g⁻¹ - X)` on `GL_n`, and uses
`HasResidualEquationsAt M_complex H D` (`2 ≤ D`) to transfer both `Ad(H)`-stability of any
subspace `U ≤ Mat_n(ZMod ℓ)` (including the actual span of truncated logarithms of elements of
`Γ` killed by the `ℓ`-th power map) and `Ad(H)`-invariance of linear functionals `φ : LieS →ₗ ZMod ℓ`
to any `M_k ⊆ GL_n(ZMod ℓ)` on which the reduced integral equations of `M_complex` vanish. -/

/-- Elementary matrix unit `E_{i, j}` with `1` at `(i, j)` and `0` elsewhere. -/
def elemMat {n : ℕ} {R : Type*} [Zero R] [One R] (i j : Fin n) : Matrix (Fin n) (Fin n) R :=
  fun r s => if r = i ∧ s = j then 1 else 0

private lemma matrix_eq_sum_elemMat {n : ℕ} {R : Type*} [CommRing R]
    (A : Matrix (Fin n) (Fin n) R) :
    A = Finset.univ.sum (fun i : Fin n =>
      Finset.univ.sum (fun j : Fin n => A i j • elemMat i j)) := by
  ext r s
  simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, elemMat]
  rw [Finset.sum_eq_single r]
  · rw [Finset.sum_eq_single s]
    · simp
    · intro j _ hjs
      simp [Ne.symm hjs]
    · intro hs; exact absurd (Finset.mem_univ s) hs
  · intro i _ hir
    refine Finset.sum_eq_zero fun j _ => ?_
    simp [Ne.symm hir]
  · intro hr; exact absurd (Finset.mem_univ r) hr

private lemma linearMap_apply_matrix {n : ℕ} {R : Type*} [CommRing R]
    (φ : Matrix (Fin n) (Fin n) R →ₗ[R] R) (A : Matrix (Fin n) (Fin n) R) :
    φ A = Finset.univ.sum (fun i : Fin n =>
      Finset.univ.sum (fun j : Fin n => A i j * φ (elemMat i j))) := by
  conv_lhs => rw [matrix_eq_sum_elemMat A]
  simp only [map_sum, map_smul, smul_eq_mul]

/-- Explicit degree-2 polynomial in matrix and inverse-matrix entries representing the map
`g ↦ φ (g X g⁻¹)` for any linear functional `φ : Mat_n(R) →ₗ[R] R` and `X : Mat_n(R)`. -/
noncomputable def adFormPoly {n : ℕ} {R : Type*} [CommRing R]
    (φ : Matrix (Fin n) (Fin n) R →ₗ[R] R)
    (X : Matrix (Fin n) (Fin n) R) : MvPolynomial (MatInvVar n) R :=
  Finset.univ.sum (fun i : Fin n =>
    Finset.univ.sum (fun j : Fin n =>
      Finset.univ.sum (fun a : Fin n =>
        Finset.univ.sum (fun b : Fin n =>
          MvPolynomial.C (φ (elemMat i j) * X a b) *
            MvPolynomial.X (Sum.inl (i, a)) *
            MvPolynomial.X (Sum.inr (b, j))))))

/-- Explicit degree-2 polynomial in matrix and inverse-matrix entries representing the map
`g ↦ φ (g X g⁻¹ - X)`. -/
noncomputable def adDiffFormPoly {n : ℕ} {R : Type*} [CommRing R]
    (φ : Matrix (Fin n) (Fin n) R →ₗ[R] R)
    (X : Matrix (Fin n) (Fin n) R) : MvPolynomial (MatInvVar n) R :=
  adFormPoly φ X - MvPolynomial.C (φ X)

private lemma totalDegree_X_le_one {σ R : Type*} [CommRing R] (v : σ) :
    (MvPolynomial.X v : MvPolynomial σ R).totalDegree ≤ 1 := by
  rw [MvPolynomial.X]
  exact (MvPolynomial.totalDegree_monomial_le (Finsupp.single v 1) (1 : R)).trans (by simp)

/-- `adFormPoly φ X` has total degree at most `2`. -/
theorem adFormPoly_totalDegree_le {n : ℕ} {R : Type*} [CommRing R]
    (φ : Matrix (Fin n) (Fin n) R →ₗ[R] R)
    (X : Matrix (Fin n) (Fin n) R) :
    (adFormPoly φ X).totalDegree ≤ 2 := by
  unfold adFormPoly
  refine (MvPolynomial.totalDegree_finsetSum _ _).trans (Finset.sup_le fun i _ => ?_)
  refine (MvPolynomial.totalDegree_finsetSum _ _).trans (Finset.sup_le fun j _ => ?_)
  refine (MvPolynomial.totalDegree_finsetSum _ _).trans (Finset.sup_le fun a _ => ?_)
  refine (MvPolynomial.totalDegree_finsetSum _ _).trans (Finset.sup_le fun b _ => ?_)
  have h1 : (MvPolynomial.C (φ (elemMat i j) * X a b) *
      MvPolynomial.X (Sum.inl (i, a)) : MvPolynomial (MatInvVar n) R).totalDegree ≤ 1 := by
    calc (MvPolynomial.C (φ (elemMat i j) * X a b) *
            MvPolynomial.X (Sum.inl (i, a)) : MvPolynomial (MatInvVar n) R).totalDegree
        ≤ (MvPolynomial.C (φ (elemMat i j) * X a b) : MvPolynomial (MatInvVar n) R).totalDegree +
            (MvPolynomial.X (Sum.inl (i, a)) : MvPolynomial (MatInvVar n) R).totalDegree :=
          MvPolynomial.totalDegree_mul _ _
      _ ≤ 0 + 1 := Nat.add_le_add (by rw [MvPolynomial.totalDegree_C]) (totalDegree_X_le_one _)
      _ = 1 := zero_add 1
  calc (MvPolynomial.C (φ (elemMat i j) * X a b) *
          MvPolynomial.X (Sum.inl (i, a)) *
          MvPolynomial.X (Sum.inr (b, j)) : MvPolynomial (MatInvVar n) R).totalDegree
      ≤ (MvPolynomial.C (φ (elemMat i j) * X a b) *
            MvPolynomial.X (Sum.inl (i, a)) : MvPolynomial (MatInvVar n) R).totalDegree +
          (MvPolynomial.X (Sum.inr (b, j)) : MvPolynomial (MatInvVar n) R).totalDegree :=
        MvPolynomial.totalDegree_mul _ _
    _ ≤ 1 + 1 := Nat.add_le_add h1 (totalDegree_X_le_one _)
    _ = 2 := rfl

/-- `adDiffFormPoly φ X` has total degree at most `2`. -/
theorem adDiffFormPoly_totalDegree_le {n : ℕ} {R : Type*} [CommRing R]
    (φ : Matrix (Fin n) (Fin n) R →ₗ[R] R)
    (X : Matrix (Fin n) (Fin n) R) :
    (adDiffFormPoly φ X).totalDegree ≤ 2 := by
  unfold adDiffFormPoly
  calc (adFormPoly φ X - MvPolynomial.C (φ X)).totalDegree
      ≤ max (adFormPoly φ X).totalDegree (MvPolynomial.C (φ X)).totalDegree :=
        MvPolynomial.totalDegree_sub _ _
    _ ≤ max 2 0 := max_le_max (adFormPoly_totalDegree_le φ X) (by simp)
    _ = 2 := rfl

/-- Evaluating `adFormPoly φ X` at `g ∈ GL_n(R)` recovers `φ (g.val * X * g.inv)`. -/
theorem evalGL_adFormPoly {n : ℕ} {R : Type*} [CommRing R]
    (φ : Matrix (Fin n) (Fin n) R →ₗ[R] R)
    (X : Matrix (Fin n) (Fin n) R)
    (g : Matrix.GeneralLinearGroup (Fin n) R) :
    evalGL (adFormPoly φ X) g = φ (g.val * X * g.inv) := by
  rw [linearMap_apply_matrix φ (g.val * X * g.inv)]
  unfold evalGL evalMatInv adFormPoly
  simp only [map_sum, map_mul, MvPolynomial.eval_C, MvPolynomial.eval_X]
  refine Finset.sum_congr rfl fun i _ => ?_
  refine Finset.sum_congr rfl fun j _ => ?_
  have hentry : (g.val * X * g.inv) i j =
      Finset.univ.sum (fun a : Fin n =>
        Finset.univ.sum (fun b : Fin n => g.val i a * X a b * g.inv b j)) := by
    simp only [Matrix.mul_apply, Finset.sum_mul]
    rw [Finset.sum_comm]
  rw [hentry, Finset.sum_mul]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun b _ => ?_
  ring

/-- Evaluating `adDiffFormPoly φ X` at `g ∈ GL_n(R)` recovers `φ (g.val * X * g.inv - X)`. -/
theorem evalGL_adDiffFormPoly {n : ℕ} {R : Type*} [CommRing R]
    (φ : Matrix (Fin n) (Fin n) R →ₗ[R] R)
    (X : Matrix (Fin n) (Fin n) R)
    (g : Matrix.GeneralLinearGroup (Fin n) R) :
    evalGL (adDiffFormPoly φ X) g = φ (g.val * X * g.inv - X) := by
  unfold adDiffFormPoly
  have hsub : evalGL (adFormPoly φ X - MvPolynomial.C (φ X)) g =
      evalGL (adFormPoly φ X) g - φ X := by
    unfold evalGL evalMatInv
    simp
  rw [hsub, evalGL_adFormPoly, map_sub]

section VectorSpaceHelpers

private lemma exists_linear_extension {K V : Type*} [Field K] [AddCommGroup V] [Module K V]
    (U : Submodule K V) (φ : U →ₗ[K] K) :
    ∃ φExt : V →ₗ[K] K, ∀ x (hx : x ∈ U), φExt x = φ ⟨x, hx⟩ := by
  obtain ⟨r, hr⟩ := LinearMap.exists_leftInverse_of_injective U.subtype U.ker_subtype
  refine ⟨φ.comp r, fun x hx => ?_⟩
  have hrx : r x = ⟨x, hx⟩ := by
    have := LinearMap.congr_fun hr ⟨x, hx⟩
    simpa using this
  simp [hrx]

private lemma exists_functional_separating {K V : Type*} [Field K] [AddCommGroup V] [Module K V]
    (U : Submodule K V) {v : V} (hv : v ∉ U) :
    ∃ ψ : V →ₗ[K] K, (∀ y ∈ U, ψ y = 0) ∧ ψ v ≠ 0 := by
  let qv : V ⧸ U := U.mkQ v
  have hqv_ne : qv ≠ 0 := by
    intro h0
    exact hv ((Submodule.Quotient.mk_eq_zero U).mp h0)
  let line : K →ₗ[K] (V ⧸ U) := LinearMap.toSpanSingleton K (V ⧸ U) qv
  have hker : LinearMap.ker line = ⊥ := by
    rw [Submodule.eq_bot_iff]
    intro c hc
    rw [LinearMap.mem_ker] at hc
    have hsmul : c • qv = 0 := by simpa [line] using hc
    rcases smul_eq_zero.mp hsmul with rfl | hq0
    · rfl
    · exact absurd hq0 hqv_ne
  obtain ⟨r, hr⟩ := LinearMap.exists_leftInverse_of_injective line hker
  refine ⟨r.comp U.mkQ, ?_, ?_⟩
  · intro y hy
    rw [LinearMap.comp_apply, Submodule.mkQ_apply, (Submodule.Quotient.mk_eq_zero U).mpr hy,
      map_zero]
  · have hr1 : r qv = 1 := by
      have := LinearMap.congr_fun hr 1
      simpa [line] using this
    simp only [LinearMap.comp_apply]
    change r qv ≠ 0
    rw [hr1]
    exact one_ne_zero

end VectorSpaceHelpers

/-- **Part 3a (Subspace-stability residual lift):** For any `Ad(H)`-stable subspace
`U ≤ Mat_n(ZMod ℓ)`, every `X ∈ U` and every linear functional `ψ` vanishing on `U` gives
`adFormPoly ψ X ∈ ResidualMatrixRelations H D` (for any `2 ≤ D`), which under
`HasResidualEquationsAt M_complex H D` lifts to an integral relation
`F ∈ IntegralMatrixRelations M_complex D`. -/
theorem adFormPoly_mem_residual_and_lift
    {n ℓ D : ℕ} (hD : 2 ≤ D)
    (M_complex : Set (Matrix.GeneralLinearGroup (Fin n) ℂ))
    (H : Subgroup (Matrix.GeneralLinearGroup (Fin n) (ZMod ℓ)))
    (hres : HasResidualEquationsAt M_complex H D)
    (U : Submodule (ZMod ℓ) (Matrix (Fin n) (Fin n) (ZMod ℓ)))
    (hAd_H : ∀ h ∈ H, ∀ X ∈ U, h.val * X * h.inv ∈ U)
    {X : Matrix (Fin n) (Fin n) (ZMod ℓ)} (hX : X ∈ U)
    (ψ : Matrix (Fin n) (Fin n) (ZMod ℓ) →ₗ[ZMod ℓ] ZMod ℓ)
    (hψ : ∀ Y ∈ U, ψ Y = 0) :
    adFormPoly ψ X ∈ ResidualMatrixRelations H D ∧
    ∃ F ∈ IntegralMatrixRelations M_complex D, redMatInvPoly ℓ F = adFormPoly ψ X := by
  have hmem : adFormPoly ψ X ∈ ResidualMatrixRelations H D := by
    refine ⟨(adFormPoly_totalDegree_le ψ X).trans hD, fun h hh => ?_⟩
    rw [evalGL_adFormPoly]
    exact hψ _ (hAd_H h hh X hX)
  exact ⟨hmem, (hres (adFormPoly ψ X)).mp hmem⟩

/-- **Part 3b (`Ad(M_k)`-stability of any `Ad(H)`-stable subspace, `v1` lines 2368–2373):**
Under `HasResidualEquationsAt M_complex H D` (`2 ≤ D`), if every reduced integral relation
`F ∈ IntegralMatrixRelations M_complex D` vanishes on `M_k ⊆ GL_n(ZMod ℓ)`, then every
`Ad(H)`-stable subspace `U ≤ Mat_n(ZMod ℓ)` is also `Ad(M_k)`-stable. -/
theorem ad_stable_subspace_of_residual_eq_deg2
    {n ℓ D : ℕ} [Fact ℓ.Prime] (hD : 2 ≤ D)
    (M_complex : Set (Matrix.GeneralLinearGroup (Fin n) ℂ))
    (H : Subgroup (Matrix.GeneralLinearGroup (Fin n) (ZMod ℓ)))
    (hres : HasResidualEquationsAt M_complex H D)
    (M_k : Set (Matrix.GeneralLinearGroup (Fin n) (ZMod ℓ)))
    (hMk_vanish : ∀ F ∈ IntegralMatrixRelations M_complex D,
      ∀ g ∈ M_k, evalGL (redMatInvPoly ℓ F) g = 0)
    (U : Submodule (ZMod ℓ) (Matrix (Fin n) (Fin n) (ZMod ℓ)))
    (hAd_H : ∀ h ∈ H, ∀ X ∈ U, h.val * X * h.inv ∈ U) :
    ∀ g ∈ M_k, ∀ X ∈ U, g.val * X * g.inv ∈ U := by
  intro g hg X hX
  by_contra hnot
  obtain ⟨ψ, hψ_U, hψ_ne⟩ := exists_functional_separating U hnot
  obtain ⟨_, F, hF_mem, hF_red⟩ :=
    adFormPoly_mem_residual_and_lift hD M_complex H hres U hAd_H hX ψ hψ_U
  have hzero : ψ (g.val * X * g.inv) = 0 := by
    rw [← evalGL_adFormPoly, ← hF_red]
    exact hMk_vanish F hF_mem g hg
  exact hψ_ne hzero

/-- **Part 2a (Invariant-functional residual lift):** For any `Ad(H)`-stable subspace `LieS` and
any `H`-invariant linear functional `φ : LieS →ₗ[ZMod ℓ] ZMod ℓ`, there exists a linear extension
`φExt : Mat_n(ZMod ℓ) →ₗ[ZMod ℓ] ZMod ℓ` of `φ` such that for every `X ∈ LieS`,
`adDiffFormPoly φExt X ∈ ResidualMatrixRelations H D` and lifts to an integral relation
`F ∈ IntegralMatrixRelations M_complex D`. -/
theorem adDiffFormPoly_mem_residual_and_lift
    {n ℓ D : ℕ} [Fact ℓ.Prime] (hD : 2 ≤ D)
    (M_complex : Set (Matrix.GeneralLinearGroup (Fin n) ℂ))
    (H : Subgroup (Matrix.GeneralLinearGroup (Fin n) (ZMod ℓ)))
    (hres : HasResidualEquationsAt M_complex H D)
    (LieS : Submodule (ZMod ℓ) (Matrix (Fin n) (Fin n) (ZMod ℓ)))
    (hAd_H : ∀ h ∈ H, ∀ X ∈ LieS, h.val * X * h.inv ∈ LieS)
    (φ : LieS →ₗ[ZMod ℓ] ZMod ℓ)
    (hφ_inv : ∀ h (hh : h ∈ H) (x : LieS),
      φ ⟨h.val * x.1 * h.inv, hAd_H h hh x.1 x.2⟩ = φ x) :
    ∃ φExt : Matrix (Fin n) (Fin n) (ZMod ℓ) →ₗ[ZMod ℓ] ZMod ℓ,
      (∀ X (hX : X ∈ LieS), φExt X = φ ⟨X, hX⟩) ∧
      ∀ X ∈ LieS,
        adDiffFormPoly φExt X ∈ ResidualMatrixRelations H D ∧
        ∃ F ∈ IntegralMatrixRelations M_complex D,
          redMatInvPoly ℓ F = adDiffFormPoly φExt X := by
  obtain ⟨φExt, hφExt⟩ := exists_linear_extension LieS φ
  refine ⟨φExt, hφExt, fun X hX => ?_⟩
  have hmem : adDiffFormPoly φExt X ∈ ResidualMatrixRelations H D := by
    refine ⟨(adDiffFormPoly_totalDegree_le φExt X).trans hD, fun h hh => ?_⟩
    rw [evalGL_adDiffFormPoly, map_sub, hφExt _ (hAd_H h hh X hX), hφExt X hX,
      hφ_inv h hh ⟨X, hX⟩, sub_self]
  exact ⟨hmem, (hres (adDiffFormPoly φExt X)).mp hmem⟩

/-- **Part 2b (Transfer of `H`-invariance to `M_k`-invariance, `v1` lines 2399–2406):**
Under `HasResidualEquationsAt M_complex H D` (`2 ≤ D`) and `hMk_vanish`, any `Ad(H)`-stable
subspace `LieS` is automatically `Ad(M_k)`-stable, and every `H`-invariant linear functional
`φ : LieS →ₗ[ZMod ℓ] ZMod ℓ` is automatically `M_k`-invariant. -/
theorem inv_form_transfer_of_residual_eq_deg2
    {n ℓ D : ℕ} [Fact ℓ.Prime] (hD : 2 ≤ D)
    (M_complex : Set (Matrix.GeneralLinearGroup (Fin n) ℂ))
    (H : Subgroup (Matrix.GeneralLinearGroup (Fin n) (ZMod ℓ)))
    (hres : HasResidualEquationsAt M_complex H D)
    (M_k : Set (Matrix.GeneralLinearGroup (Fin n) (ZMod ℓ)))
    (hMk_vanish : ∀ F ∈ IntegralMatrixRelations M_complex D,
      ∀ g ∈ M_k, evalGL (redMatInvPoly ℓ F) g = 0)
    (LieS : Submodule (ZMod ℓ) (Matrix (Fin n) (Fin n) (ZMod ℓ)))
    (hAd_H : ∀ h ∈ H, ∀ X ∈ LieS, h.val * X * h.inv ∈ LieS)
    (φ : LieS →ₗ[ZMod ℓ] ZMod ℓ)
    (hφ_inv : ∀ h (hh : h ∈ H) (x : LieS),
      φ ⟨h.val * x.1 * h.inv, hAd_H h hh x.1 x.2⟩ = φ x) :
    ∃ hAd_Mk : ∀ g ∈ M_k, ∀ X ∈ LieS, g.val * X * g.inv ∈ LieS,
      ∀ g (hg : g ∈ M_k) (x : LieS),
        φ ⟨g.val * x.1 * g.inv, hAd_Mk g hg x.1 x.2⟩ = φ x := by
  have hAd_Mk : ∀ g ∈ M_k, ∀ X ∈ LieS, g.val * X * g.inv ∈ LieS :=
    ad_stable_subspace_of_residual_eq_deg2 hD M_complex H hres M_k hMk_vanish LieS hAd_H
  refine ⟨hAd_Mk, fun g hg x => ?_⟩
  obtain ⟨φExt, hφExt, hlift⟩ :=
    adDiffFormPoly_mem_residual_and_lift hD M_complex H hres LieS hAd_H φ hφ_inv
  obtain ⟨_, F, hF_mem, hF_red⟩ := hlift x.1 x.2
  have hzero : φExt (g.val * x.1 * g.inv - x.1) = 0 := by
    rw [← evalGL_adDiffFormPoly, ← hF_red]
    exact hMk_vanish F hF_mem g hg
  rw [map_sub, hφExt _ (hAd_Mk g hg x.1 x.2), hφExt x.1 x.2] at hzero
  exact sub_eq_zero.mp hzero

/-- **Part 2c (Vanishing of `H`-invariant functionals from degree-2 residual comparison):**
Combining `inv_form_transfer_of_residual_eq_deg2` with the absence of nonzero `Ad(M_k)`-invariant
linear functionals on `LieS` (which holds whenever `[LieS, LieS] = LieS` and `Ad(M_k)`
differentiates to `ad(LieS)`) yields `φ = 0` directly, matching `hinv_zero` in Section 6.2. -/
theorem inv_form_vanishes_of_residual_eq_deg2
    {n ℓ D : ℕ} [Fact ℓ.Prime] (hD : 2 ≤ D)
    (M_complex : Set (Matrix.GeneralLinearGroup (Fin n) ℂ))
    (H : Subgroup (Matrix.GeneralLinearGroup (Fin n) (ZMod ℓ)))
    (hres : HasResidualEquationsAt M_complex H D)
    (M_k : Set (Matrix.GeneralLinearGroup (Fin n) (ZMod ℓ)))
    (hMk_vanish : ∀ F ∈ IntegralMatrixRelations M_complex D,
      ∀ g ∈ M_k, evalGL (redMatInvPoly ℓ F) g = 0)
    (LieS : Submodule (ZMod ℓ) (Matrix (Fin n) (Fin n) (ZMod ℓ)))
    (hAd_H : ∀ h ∈ H, ∀ X ∈ LieS, h.val * X * h.inv ∈ LieS)
    (hMk_no_inv : ∀ (hAd_Mk : ∀ g ∈ M_k, ∀ X ∈ LieS, g.val * X * g.inv ∈ LieS)
      (ψ : LieS →ₗ[ZMod ℓ] ZMod ℓ),
      (∀ g (hg : g ∈ M_k) (x : LieS),
        ψ ⟨g.val * x.1 * g.inv, hAd_Mk g hg x.1 x.2⟩ = ψ x) →
      ψ = 0)
    (φ : LieS →ₗ[ZMod ℓ] ZMod ℓ)
    (hφ_inv : ∀ h (hh : h ∈ H) (x : LieS),
      φ ⟨h.val * x.1 * h.inv, hAd_H h hh x.1 x.2⟩ = φ x) :
    φ = 0 := by
  obtain ⟨hAd_Mk, hφ_Mk⟩ :=
    inv_form_transfer_of_residual_eq_deg2 hD M_complex H hres M_k hMk_vanish LieS hAd_H φ hφ_inv
  exact hMk_no_inv hAd_Mk φ hφ_Mk

/-- Truncated matrix logarithm is equivariant under conjugation by `h ∈ GL_n(ZMod ℓ)`. -/
theorem truncLog_conj {n ℓ : ℕ} [Fact ℓ.Prime]
    (h : Matrix.GeneralLinearGroup (Fin n) (ZMod ℓ))
    (U : Matrix (Fin n) (Fin n) (ZMod ℓ)) :
    truncLog (h.val * U * h.inv) = h.val * truncLog U * h.inv := by
  have hpow : ∀ (k : ℕ) (A : Matrix (Fin n) (Fin n) (ZMod ℓ)),
      (h.val * A * h.inv) ^ k = h.val * A ^ k * h.inv := by
    intro k A
    induction k with
    | zero =>
      simp only [pow_zero, mul_one]
      exact h.val_inv.symm
    | succ k ih =>
      rw [pow_succ, ih, pow_succ]
      calc h.val * A ^ k * h.inv * (h.val * A * h.inv)
          = h.val * A ^ k * (h.inv * h.val) * A * h.inv := by simp only [mul_assoc]
        _ = h.val * A ^ k * 1 * A * h.inv := by rw [h.inv_val]
        _ = h.val * (A ^ k * A) * h.inv := by simp only [mul_one, mul_assoc]
  have hsub : h.val * U * h.inv - 1 = h.val * (U - 1) * h.inv := by
    rw [mul_sub, sub_mul, mul_one, h.val_inv]
  unfold truncLog
  rw [Finset.mul_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [hsub, hpow k (U - 1), Matrix.mul_smul, Matrix.smul_mul]

/-- The subspace `U ≤ Mat_n(ZMod ℓ)` spanned by the truncated logarithms of actual elements
`g ∈ Γ` whose mod-`ℓ` reduction is killed by the `ℓ`-th power map is `Ad(reducedImage Γ)`-stable. -/
theorem ad_stable_unipotent_log_span {n ℓ : ℕ} [Fact ℓ.Prime]
    (Γ : Subgroup (Matrix.GeneralLinearGroup (Fin n) ℤ_[ℓ])) :
    let U : Submodule (ZMod ℓ) (Matrix (Fin n) (Fin n) (ZMod ℓ)) :=
      Submodule.span (ZMod ℓ)
        (Set.range (fun u : { g : Matrix.GeneralLinearGroup (Fin n) ℤ_[ℓ] //
            g ∈ Γ ∧ (padicReductionHom g) ^ ℓ = 1 } =>
          truncLog (padicReductionHom u.1).val))
    ∀ h ∈ reducedImage Γ, ∀ X ∈ U, h.val * X * h.inv ∈ U := by
  intro U h hh X hX
  rcases hh with ⟨hhat, hhhat, rfl⟩
  refine Submodule.span_induction ?_ ?_ ?_ ?_ hX
  · rintro _ ⟨⟨g, hg, hpow⟩, rfl⟩
    have hconj_mem : hhat * g * hhat⁻¹ ∈ Γ :=
      Γ.mul_mem (Γ.mul_mem hhhat hg) (Γ.inv_mem hhhat)
    have hconj_red : padicReductionHom (hhat * g * hhat⁻¹) =
        padicReductionHom hhat * padicReductionHom g * (padicReductionHom hhat)⁻¹ := by
      simp [map_mul, map_inv]
    have hconj_pow : (padicReductionHom (hhat * g * hhat⁻¹)) ^ ℓ = 1 := by
      rw [hconj_red, conj_pow, hpow, mul_one, mul_inv_cancel]
    have hval_eq : (padicReductionHom (hhat * g * hhat⁻¹)).val =
        (padicReductionHom hhat).val * (padicReductionHom g).val * (padicReductionHom hhat).inv := by
      rw [hconj_red]
      rfl
    have heq : (padicReductionHom hhat).val * truncLog (padicReductionHom g).val *
        (padicReductionHom hhat).inv =
        truncLog (padicReductionHom (hhat * g * hhat⁻¹)).val := by
      rw [hval_eq, truncLog_conj]
    rw [heq]
    exact Submodule.subset_span ⟨⟨hhat * g * hhat⁻¹, hconj_mem, hconj_pow⟩, rfl⟩
  · simp [U.zero_mem]
  · intro A B _ _ hA hB
    have hadd : (padicReductionHom hhat).val * (A + B) * (padicReductionHom hhat).inv =
        (padicReductionHom hhat).val * A * (padicReductionHom hhat).inv +
        (padicReductionHom hhat).val * B * (padicReductionHom hhat).inv := by
      rw [mul_add, add_mul]
    rw [hadd]
    exact U.add_mem hA hB
  · intro c A _ hA
    have hsmul : (padicReductionHom hhat).val * (c • A) * (padicReductionHom hhat).inv =
        c • ((padicReductionHom hhat).val * A * (padicReductionHom hhat).inv) := by
      rw [Matrix.mul_smul, Matrix.smul_mul]
    rw [hsmul]
    exact U.smul_mem c hA

/-- **Combined Section 6.2 `U`-stability under `Ad(M_k)` (`v1` lines 2368–2373):**
Under `HasResidualEquationsAt M_complex (reducedImage Γ) D` (`2 ≤ D`) and `hMk_vanish`, the
span `U` of truncated logarithms of elements of `Γ` killed by the `ℓ`-th power map is
`Ad(M_k)`-stable. -/
theorem unipotent_log_span_ad_stable_Mk
    {n ℓ D : ℕ} [Fact ℓ.Prime] (hD : 2 ≤ D)
    (M_complex : Set (Matrix.GeneralLinearGroup (Fin n) ℂ))
    (Γ : Subgroup (Matrix.GeneralLinearGroup (Fin n) ℤ_[ℓ]))
    (hres : HasResidualEquationsAt M_complex (reducedImage Γ) D)
    (M_k : Set (Matrix.GeneralLinearGroup (Fin n) (ZMod ℓ)))
    (hMk_vanish : ∀ F ∈ IntegralMatrixRelations M_complex D,
      ∀ g ∈ M_k, evalGL (redMatInvPoly ℓ F) g = 0) :
    let U : Submodule (ZMod ℓ) (Matrix (Fin n) (Fin n) (ZMod ℓ)) :=
      Submodule.span (ZMod ℓ)
        (Set.range (fun u : { g : Matrix.GeneralLinearGroup (Fin n) ℤ_[ℓ] //
            g ∈ Γ ∧ (padicReductionHom g) ^ ℓ = 1 } =>
          truncLog (padicReductionHom u.1).val))
    ∀ g ∈ M_k, ∀ X ∈ U, g.val * X * g.inv ∈ U :=
  ad_stable_subspace_of_residual_eq_deg2 hD M_complex (reducedImage Γ) hres M_k hMk_vanish _
    (ad_stable_unipotent_log_span Γ)

/-! ### Dual-Number Tangent Differentiation (`1 + ε Y`, `ε² = 0`) -> Lie Ideals & Perfectness -/

/-- The `ε`-coefficient of `adFormPoly φ X` at `(1 + ε Y, 1 - ε Y)` is `φ (Y * X - X * Y)`. -/
theorem evalDualTangent_adFormPoly_snd {n : ℕ} {R : Type*} [CommRing R]
    (φ : Matrix (Fin n) (Fin n) R →ₗ[R] R)
    (X Y : Matrix (Fin n) (Fin n) R) :
    (evalDualTangent (adFormPoly φ X) Y).snd = φ (Y * X - X * Y) := by
  rw [linearMap_apply_matrix φ (Y * X - X * Y)]
  unfold evalDualTangent evalGL evalMatInv adFormPoly dualTangentGL
  simp only [map_sum, map_mul, MvPolynomial.map_C, MvPolynomial.map_X,
    MvPolynomial.eval_C, MvPolynomial.eval_X, TrivSqZeroExt.inlHom_apply,
    TrivSqZeroExt.snd_sum, dualTangentMat, dualTangentInvMat]
  refine Finset.sum_congr rfl fun i _ => ?_
  refine Finset.sum_congr rfl fun j _ => ?_
  have hterm : ∀ a b : Fin n,
      (TrivSqZeroExt.inl (φ (elemMat i j)) * TrivSqZeroExt.inl (X a b) *
        (TrivSqZeroExt.inl ((1 : Matrix (Fin n) (Fin n) R) i a) + TrivSqZeroExt.inr (Y i a)) *
        (TrivSqZeroExt.inl ((1 : Matrix (Fin n) (Fin n) R) b j) + TrivSqZeroExt.inr (-Y b j))).snd =
      φ (elemMat i j) * X a b *
        ((1 : Matrix (Fin n) (Fin n) R) b j * Y i a +
         (1 : Matrix (Fin n) (Fin n) R) i a * (-Y b j)) := by
    intro a b
    simp only [TrivSqZeroExt.snd_mul, TrivSqZeroExt.fst_mul,
      TrivSqZeroExt.fst_add, TrivSqZeroExt.snd_add,
      TrivSqZeroExt.fst_inl, TrivSqZeroExt.snd_inl,
      TrivSqZeroExt.fst_inr, TrivSqZeroExt.snd_inr,
      add_zero, zero_add, smul_eq_mul, MulOpposite.smul_eq_mul_unop, MulOpposite.unop_op]
    ring
  have hrew :
      (Finset.univ.sum fun a : Fin n =>
        Finset.univ.sum fun b : Fin n =>
          (TrivSqZeroExt.inl (φ (elemMat i j)) * TrivSqZeroExt.inl (X a b) *
            (TrivSqZeroExt.inl ((1 : Matrix (Fin n) (Fin n) R) i a) + TrivSqZeroExt.inr (Y i a)) *
            (TrivSqZeroExt.inl ((1 : Matrix (Fin n) (Fin n) R) b j) + TrivSqZeroExt.inr (-Y b j))).snd) =
      (Finset.univ.sum fun a : Fin n =>
        Finset.univ.sum fun b : Fin n =>
          φ (elemMat i j) * X a b *
            ((1 : Matrix (Fin n) (Fin n) R) b j * Y i a +
             (1 : Matrix (Fin n) (Fin n) R) i a * (-Y b j))) :=
    Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => hterm a b
  rw [hrew]
  have hsum_ab :
      (Finset.univ.sum fun a : Fin n =>
        Finset.univ.sum fun b : Fin n =>
          φ (elemMat i j) * X a b *
            ((1 : Matrix (Fin n) (Fin n) R) b j * Y i a +
             (1 : Matrix (Fin n) (Fin n) R) i a * (-Y b j))) =
      (Y * X - X * Y) i j * φ (elemMat i j) := by
    simp_rw [mul_add, Finset.sum_add_distrib]
    have hL :
        (Finset.univ.sum fun a : Fin n =>
          Finset.univ.sum fun b : Fin n =>
            φ (elemMat i j) * X a b * ((1 : Matrix (Fin n) (Fin n) R) b j * Y i a)) =
        (Y * X) i j * φ (elemMat i j) := by
      have hinner : ∀ a : Fin n,
          (Finset.univ.sum fun b : Fin n =>
            φ (elemMat i j) * X a b * ((1 : Matrix (Fin n) (Fin n) R) b j * Y i a)) =
          Y i a * X a j * φ (elemMat i j) := by
        intro a
        rw [Finset.sum_eq_single j]
        · simp; ring
        · intro b _ hbj; simp [hbj]
        · intro hj; exact absurd (Finset.mem_univ j) hj
      simp_rw [hinner, ← Finset.sum_mul, Matrix.mul_apply]
    have hR :
        (Finset.univ.sum fun a : Fin n =>
          Finset.univ.sum fun b : Fin n =>
            φ (elemMat i j) * X a b * ((1 : Matrix (Fin n) (Fin n) R) i a * (-Y b j))) =
        -((X * Y) i j * φ (elemMat i j)) := by
      rw [Finset.sum_eq_single i]
      · have hinner : ∀ b : Fin n,
            φ (elemMat i j) * X i b * ((1 : Matrix (Fin n) (Fin n) R) i i * (-Y b j)) =
            -(X i b * Y b j * φ (elemMat i j)) := by
          intro b; simp; ring
        simp_rw [hinner, Finset.sum_neg_distrib, ← Finset.sum_mul, Matrix.mul_apply]
      · intro a _ hai
        refine Finset.sum_eq_zero fun b _ => ?_
        simp [Ne.symm hai]
      · intro hi; exact absurd (Finset.mem_univ i) hi
    rw [hL, hR, Matrix.sub_apply]
    ring
  exact hsum_ab

/-- The `ε`-coefficient of `adDiffFormPoly φ X` at `(1 + ε Y, 1 - ε Y)` is `φ (Y * X - X * Y)`. -/
theorem evalDualTangent_adDiffFormPoly_snd {n : ℕ} {R : Type*} [CommRing R]
    (φ : Matrix (Fin n) (Fin n) R →ₗ[R] R)
    (X Y : Matrix (Fin n) (Fin n) R) :
    (evalDualTangent (adDiffFormPoly φ X) Y).snd = φ (Y * X - X * Y) := by
  have hsub : evalDualTangent (adDiffFormPoly φ X) Y =
      evalDualTangent (adFormPoly φ X) Y - TrivSqZeroExt.inl (φ X) := by
    unfold adDiffFormPoly evalDualTangent evalGL evalMatInv
    simp only [map_sub, MvPolynomial.map_C, MvPolynomial.eval_C, TrivSqZeroExt.inlHom_apply]
  rw [hsub, TrivSqZeroExt.snd_sub, TrivSqZeroExt.snd_inl, sub_zero]
  exact evalDualTangent_adFormPoly_snd φ X Y

/-- **Lie-ideal stability via dual-number tangent differentiation:**
Under `HasResidualEquationsAt M_complex H D` (`2 ≤ D`) and the model tangent condition
`htangent` (every reduced integral relation vanishes to first order on `1 + ε Y` for `Y ∈ LieS`),
every `Ad(H)`-stable subspace `U ≤ Mat_n(ZMod ℓ)` is stable under `ad(LieS)`:
`∀ Y ∈ LieS, ∀ X ∈ U, Y * X - X * Y ∈ U`. -/
theorem lie_ideal_of_ad_stable_subspace_of_residual_eq_deg2
    {n ℓ D : ℕ} [Fact ℓ.Prime] (hD : 2 ≤ D)
    (M_complex : Set (Matrix.GeneralLinearGroup (Fin n) ℂ))
    (H : Subgroup (Matrix.GeneralLinearGroup (Fin n) (ZMod ℓ)))
    (hres : HasResidualEquationsAt M_complex H D)
    (LieS : Submodule (ZMod ℓ) (Matrix (Fin n) (Fin n) (ZMod ℓ)))
    (htangent : ∀ F ∈ IntegralMatrixRelations M_complex D,
      ∀ Y ∈ LieS, (evalDualTangent (redMatInvPoly ℓ F) Y).snd = 0)
    (U : Submodule (ZMod ℓ) (Matrix (Fin n) (Fin n) (ZMod ℓ)))
    (hAd_H : ∀ h ∈ H, ∀ X ∈ U, h.val * X * h.inv ∈ U) :
    ∀ Y ∈ LieS, ∀ X ∈ U, Y * X - X * Y ∈ U := by
  intro Y hY X hX
  by_contra hnot
  obtain ⟨ψ, hψ_U, hψ_ne⟩ := exists_functional_separating U hnot
  obtain ⟨_, F, hF_mem, hF_red⟩ :=
    adFormPoly_mem_residual_and_lift hD M_complex H hres U hAd_H hX ψ hψ_U
  have hzero : ψ (Y * X - X * Y) = 0 := by
    rw [← evalDualTangent_adFormPoly_snd, ← hF_red]
    exact htangent F hF_mem Y hY
  exact hψ_ne hzero

/-- **Actual unipotent-logarithm span is a Lie ideal of `LieS`:**
Combining `ad_stable_unipotent_log_span` with `lie_ideal_of_ad_stable_subspace_of_residual_eq_deg2`,
the span `U` of truncated logarithms of elements of `Γ` killed by the `ℓ`-th power map satisfies
`∀ Y ∈ LieS, ∀ X ∈ U, Y * X - X * Y ∈ U`. -/
theorem unipotent_log_span_lie_ideal_of_residual_eq_deg2
    {n ℓ D : ℕ} [Fact ℓ.Prime] (hD : 2 ≤ D)
    (M_complex : Set (Matrix.GeneralLinearGroup (Fin n) ℂ))
    (Γ : Subgroup (Matrix.GeneralLinearGroup (Fin n) ℤ_[ℓ]))
    (hres : HasResidualEquationsAt M_complex (reducedImage Γ) D)
    (LieS : Submodule (ZMod ℓ) (Matrix (Fin n) (Fin n) (ZMod ℓ)))
    (htangent : ∀ F ∈ IntegralMatrixRelations M_complex D,
      ∀ Y ∈ LieS, (evalDualTangent (redMatInvPoly ℓ F) Y).snd = 0) :
    let U : Submodule (ZMod ℓ) (Matrix (Fin n) (Fin n) (ZMod ℓ)) :=
      Submodule.span (ZMod ℓ)
        (Set.range (fun u : { g : Matrix.GeneralLinearGroup (Fin n) ℤ_[ℓ] //
            g ∈ Γ ∧ (padicReductionHom g) ^ ℓ = 1 } =>
          truncLog (padicReductionHom u.1).val))
    ∀ Y ∈ LieS, ∀ X ∈ U, Y * X - X * Y ∈ U :=
  lie_ideal_of_ad_stable_subspace_of_residual_eq_deg2 hD M_complex (reducedImage Γ) hres
    LieS htangent _ (ad_stable_unipotent_log_span Γ)

/-- **Vanishing of `H`-invariant linear functionals from degree-2 residual equations, dual-number
tangent condition, and perfectness `[LieS, LieS] = LieS` (no finite-point differentiation needed):**
If `HasResidualEquationsAt M_complex H D` (`2 ≤ D`), every reduced integral relation vanishes to
first order on `(1 + ε Y, 1 - ε Y)` for `Y ∈ LieS`, `LieS` is `Ad(H)`-stable, and
`span { Y * X - X * Y | Y, X ∈ LieS } = LieS`, then every `H`-invariant linear functional
`φ : LieS →ₗ[ZMod ℓ] ZMod ℓ` is identically zero (`φ = 0`). -/
theorem inv_form_vanishes_of_residual_eq_and_perfect
    {n ℓ D : ℕ} [Fact ℓ.Prime] (hD : 2 ≤ D)
    (M_complex : Set (Matrix.GeneralLinearGroup (Fin n) ℂ))
    (H : Subgroup (Matrix.GeneralLinearGroup (Fin n) (ZMod ℓ)))
    (hres : HasResidualEquationsAt M_complex H D)
    (LieS : Submodule (ZMod ℓ) (Matrix (Fin n) (Fin n) (ZMod ℓ)))
    (htangent : ∀ F ∈ IntegralMatrixRelations M_complex D,
      ∀ Y ∈ LieS, (evalDualTangent (redMatInvPoly ℓ F) Y).snd = 0)
    (hAd_H : ∀ h ∈ H, ∀ X ∈ LieS, h.val * X * h.inv ∈ LieS)
    (hperfect : Submodule.span (ZMod ℓ)
      { Z : Matrix (Fin n) (Fin n) (ZMod ℓ) |
        ∃ Y ∈ LieS, ∃ X ∈ LieS, Z = Y * X - X * Y } = LieS)
    (φ : LieS →ₗ[ZMod ℓ] ZMod ℓ)
    (hφ_inv : ∀ h (hh : h ∈ H) (x : LieS),
      φ ⟨h.val * x.1 * h.inv, hAd_H h hh x.1 x.2⟩ = φ x) :
    φ = 0 := by
  obtain ⟨φExt, hφExt, hlift⟩ :=
    adDiffFormPoly_mem_residual_and_lift hD M_complex H hres LieS hAd_H φ hφ_inv
  have hkill_bracket : ∀ Z ∈ ({ Z : Matrix (Fin n) (Fin n) (ZMod ℓ) |
      ∃ Y ∈ LieS, ∃ X ∈ LieS, Z = Y * X - X * Y }), φExt Z = 0 := by
    rintro _ ⟨Y, hY, X, hX, rfl⟩
    obtain ⟨_, F, hF_mem, hF_red⟩ := hlift X hX
    rw [← evalDualTangent_adDiffFormPoly_snd, ← hF_red]
    exact htangent F hF_mem Y hY
  have hkill_span : ∀ Z ∈ Submodule.span (ZMod ℓ)
      { Z : Matrix (Fin n) (Fin n) (ZMod ℓ) |
        ∃ Y ∈ LieS, ∃ X ∈ LieS, Z = Y * X - X * Y }, φExt Z = 0 := by
    intro Z hZ
    refine Submodule.span_induction ?_ ?_ ?_ ?_ hZ
    · exact hkill_bracket
    · exact map_zero φExt
    · intro A B _ _ hA hB; rw [map_add, hA, hB, add_zero]
    · intro c A _ hA; rw [map_smul, hA, smul_zero]
  ext x
  rw [LinearMap.zero_apply, ← hφExt x.1 x.2]
  exact hkill_span x.1 (hperfect.symm ▸ x.2)

end

end IntegralMTBrauer
