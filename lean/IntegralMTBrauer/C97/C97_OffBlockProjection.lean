-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import IntegralMTBrauer.Defs.ResidualEquations
public import IntegralMTBrauer.Defs.C97Interfaces
public import Mathlib.Algebra.MvPolynomial.Eval
public import Mathlib.Algebra.MvPolynomial.Degrees

@[expose] public section

namespace IntegralMTBrauer

/-! ## C97 Bridge (Proposition 5.2, v1 lines 2160--2173):
Explicit Block-Diagonal Polynomial Projection and Integral Off-Block Lift:
For any block partition `blockId : Fin n → ℕ` and any mod-`ℓ` polynomial
`f : MvPolynomial (MatInvVar n) (ZMod ℓ)` of total degree `≤ D`, setting off-block variables
to zero defines a polynomial projection `diagBlockProjMod ℓ blockId f` whose discarded part
`f - diagBlockProjMod ℓ blockId f` lifts integrally to `F_off : MvPolynomial (MatInvVar n) ℤ`
with `F_off.totalDegree ≤ D` and `IsOffBlockPoly blockId F_off`.
Consequently, surjectivity of `ψ̄` ONLY on block-diagonal polynomials `diagBlockProjMod ℓ blockId f`
proves `ResidualEquationsInput.hpsi_mod_surj` automatically! -/

lemma isOffBlockPoly_iff_diagBlockProj_eq_zero {n : ℕ} (blockId : Fin n → ℕ)
    (F : MvPolynomial (MatInvVar n) ℤ) :
    IsOffBlockPoly blockId F ↔ diagBlockProj blockId F = 0 :=
  Iff.rfl

/-- Idempotence of `diagBlockProj`: setting off-block variables to `0` twice equals doing it once. -/
theorem diagBlockProj_idem {n : ℕ} {R : Type*} [CommSemiring R]
    (blockId : Fin n → ℕ) (F : MvPolynomial (MatInvVar n) R) :
    diagBlockProj blockId (diagBlockProj blockId F) = diagBlockProj blockId F := by
  induction F using MvPolynomial.induction_on with
  | C a => simp [diagBlockProj]
  | add p q hp hq => simp [map_add, hp, hq]
  | mul_X p v hp =>
    simp only [map_mul, hp]
    congr 1
    cases v with
    | inl ab =>
      rcases ab with ⟨a, b⟩
      by_cases h : blockId a = blockId b <;>
        simp [diagBlockProj, blockVarMap, h]
    | inr ab =>
      rcases ab with ⟨a, b⟩
      by_cases h : blockId a = blockId b <;>
        simp [diagBlockProj, blockVarMap, h]

/-- `F - diagBlockProj blockId F` is ALWAYS strictly off-block (`IsOffBlockPoly blockId`). -/
theorem isOffBlockPoly_sub_diagBlockProj {n : ℕ} (blockId : Fin n → ℕ)
    (F : MvPolynomial (MatInvVar n) ℤ) :
    IsOffBlockPoly blockId (F - diagBlockProj blockId F) := by
  rw [isOffBlockPoly_iff_diagBlockProj_eq_zero, map_sub, diagBlockProj_idem, sub_self]

/-- `diagBlockProj` commutes with reduction modulo `ℓ` (`redMatInvPoly ℓ`). -/
theorem redMatInvPoly_diagBlockProj {n : ℕ} (ℓ : ℕ) (blockId : Fin n → ℕ)
    (F : MvPolynomial (MatInvVar n) ℤ) :
    redMatInvPoly ℓ (diagBlockProj blockId F) =
      diagBlockProj blockId (redMatInvPoly ℓ F) := by
  induction F using MvPolynomial.induction_on with
  | C a => simp [diagBlockProj, redMatInvPoly]
  | add p q hp hq => simp [map_add, hp, hq]
  | mul_X p v hp =>
    simp only [map_mul, hp]
    congr 1
    cases v with
    | inl ab =>
      rcases ab with ⟨a, b⟩
      by_cases h : blockId a = blockId b <;>
        simp [diagBlockProj, blockVarMap, redMatInvPoly, h]
    | inr ab =>
      rcases ab with ⟨a, b⟩
      by_cases h : blockId a = blockId b <;>
        simp [diagBlockProj, blockVarMap, redMatInvPoly, h]

/-- `diagBlockProj` never increases `totalDegree`. -/
theorem totalDegree_diagBlockProj_le {n : ℕ} {R : Type*} [CommSemiring R]
    (blockId : Fin n → ℕ) (F : MvPolynomial (MatInvVar n) R) :
    (diagBlockProj blockId F).totalDegree ≤ F.totalDegree := by
  -- Express `diagBlockProj` as `MvPolynomial.aeval` and use `totalDegree_aeval_le` via
  -- direct induction on monomials in `F.support`.
  have hX_deg : ∀ v : MatInvVar n, (MvPolynomial.X v : MvPolynomial (MatInvVar n) R).totalDegree ≤ 1 := by
    intro v
    by_cases hnt : Nontrivial R
    · simp [MvPolynomial.totalDegree_X]
    · have : Subsingleton R := not_nontrivial_iff_subsingleton.mp hnt
      rw [Subsingleton.elim (MvPolynomial.X v : MvPolynomial (MatInvVar n) R) 0]
      simp
  have hvar_deg : ∀ v : MatInvVar n, (blockVarMap (R := R) blockId v).totalDegree ≤ 1 := by
    intro v
    cases v with
    | inl ab =>
      rcases ab with ⟨a, b⟩
      by_cases h : blockId a = blockId b
      · simp only [blockVarMap, h, ↓reduceIte]; exact hX_deg _
      · simp [blockVarMap, h]
    | inr ab =>
      rcases ab with ⟨a, b⟩
      by_cases h : blockId a = blockId b
      · simp only [blockVarMap, h, ↓reduceIte]; exact hX_deg _
      · simp [blockVarMap, h]
  -- Evaluate `diagBlockProj` on `F = ∑ m ∈ F.support, monomial m (F.coeff m)`.
  conv_lhs => rw [F.as_sum, map_sum]
  refine (MvPolynomial.totalDegree_finsetSum _ _).trans ?_
  rw [Finset.sup_le_iff]
  intro m hm
  have hmon : diagBlockProj blockId (MvPolynomial.monomial m (F.coeff m)) =
      MvPolynomial.C (F.coeff m) *
        m.prod (fun v e => (blockVarMap (R := R) blockId v) ^ e) := by
    rw [MvPolynomial.monomial_eq, map_mul]
    simp only [diagBlockProj, MvPolynomial.eval₂Hom_C, map_finsuppProd, map_pow,
      MvPolynomial.eval₂Hom_X']
  rw [hmon]
  have hprod_deg :
      (m.prod (fun v e => (blockVarMap (R := R) blockId v) ^ e)).totalDegree ≤
        m.sum (fun _ e => e) := by
    unfold Finsupp.prod Finsupp.sum
    refine (MvPolynomial.totalDegree_finsetProd _ _).trans ?_
    refine Finset.sum_le_sum (fun v _ => ?_)
    exact (MvPolynomial.totalDegree_pow _ _).trans (by
      calc m v * (blockVarMap (R := R) blockId v).totalDegree
          ≤ m v * 1 := Nat.mul_le_mul_left _ (hvar_deg v)
        _ = m v := mul_one _)
  have hmul_deg :
      (MvPolynomial.C (F.coeff m) *
        m.prod (fun v e => (blockVarMap (R := R) blockId v) ^ e)).totalDegree ≤
      m.sum (fun _ e => e) := by
    calc _ ≤ (MvPolynomial.C (F.coeff m)).totalDegree +
            (m.prod (fun v e => (blockVarMap (R := R) blockId v) ^ e)).totalDegree :=
          MvPolynomial.totalDegree_mul _ _
      _ = (m.prod (fun v e => (blockVarMap (R := R) blockId v) ^ e)).totalDegree := by
          simp [MvPolynomial.totalDegree_C]
      _ ≤ m.sum (fun _ e => e) := hprod_deg
  exact hmul_deg.trans (MvPolynomial.le_totalDegree hm)

/-- Term-by-term integral coefficient lift of any `f ∈ (ZMod ℓ)[X, Y]` preserving `totalDegree`. -/
noncomputable def liftMatInvPoly {n ℓ : ℕ} (f : MvPolynomial (MatInvVar n) (ZMod ℓ)) :
    MvPolynomial (MatInvVar n) ℤ :=
  f.support.sum (fun m => MvPolynomial.monomial m ((f.coeff m).val : ℤ))

lemma redMatInvPoly_liftMatInvPoly {n ℓ : ℕ} [Fact ℓ.Prime]
    (f : MvPolynomial (MatInvVar n) (ZMod ℓ)) :
    redMatInvPoly ℓ (liftMatInvPoly f) = f := by
  have : NeZero ℓ := ⟨(Fact.out : Nat.Prime ℓ).ne_zero⟩
  unfold liftMatInvPoly redMatInvPoly
  rw [map_sum]
  conv_rhs => rw [f.as_sum]
  refine Finset.sum_congr rfl (fun m _ => ?_)
  rw [MvPolynomial.map_monomial]
  congr 1
  simp

lemma totalDegree_liftMatInvPoly_le {n ℓ : ℕ}
    (f : MvPolynomial (MatInvVar n) (ZMod ℓ)) :
    (liftMatInvPoly f).totalDegree ≤ f.totalDegree := by
  unfold liftMatInvPoly
  refine (MvPolynomial.totalDegree_finsetSum _ _).trans ?_
  rw [Finset.sup_le_iff]
  intro m hm
  exact (MvPolynomial.totalDegree_monomial_le m _).trans (MvPolynomial.le_totalDegree hm)

/-- **C97 Bridge Theorem (Proposition 5.2, v1 lines 2160--2173):**
Explicit integral off-block lift from block-diagonal projection:
for ANY `f ∈ (ZMod ℓ)[X, Y]` with `f.totalDegree ≤ D`, setting `F := liftMatInvPoly f` and
`F_off := F - diagBlockProj blockId F` produces a strictly off-block integral polynomial
`F_off ∈ ℤ[X, Y]` with `F_off.totalDegree ≤ D`, `IsOffBlockPoly blockId F_off`, and
`redMatInvPoly ℓ F_off = f - diagBlockProj blockId f`.
In particular, surjectivity of `ψ̄` ONLY onto the block-projected polynomial
`diagBlockProj blockId f` yields the full `hpsi_mod_surj` decomposition
`f = redMatInvPoly ℓ F_off + ∑_i w_i * redMatInvPoly ℓ (ψ (e_i))`! -/
theorem exists_integral_offblock_lift_of_block_proj
    {n r ℓ D : ℕ} [Fact ℓ.Prime]
    (blockId : Fin n → ℕ)
    (psi : (Fin r → ℤ) →ₗ[ℤ] MvPolynomial (MatInvVar n) ℤ)
    (f : MvPolynomial (MatInvVar n) (ZMod ℓ))
    (hdeg : f.totalDegree ≤ D)
    (hproj_surj : ∃ w : Fin r → ZMod ℓ,
      diagBlockProj blockId f =
        Finset.univ.sum (fun i =>
          MvPolynomial.C (w i) * redMatInvPoly ℓ (psi (Pi.single i 1)))) :
    ∃ (F_off : MvPolynomial (MatInvVar n) ℤ) (w : Fin r → ZMod ℓ),
      F_off.totalDegree ≤ D ∧ IsOffBlockPoly blockId F_off ∧
      f = redMatInvPoly ℓ F_off +
        Finset.univ.sum (fun i =>
          MvPolynomial.C (w i) * redMatInvPoly ℓ (psi (Pi.single i 1))) := by
  rcases hproj_surj with ⟨w, hw⟩
  set F : MvPolynomial (MatInvVar n) ℤ := liftMatInvPoly f
  set F_off : MvPolynomial (MatInvVar n) ℤ := F - diagBlockProj blockId F
  refine ⟨F_off, w, ?_, isOffBlockPoly_sub_diagBlockProj blockId F, ?_⟩
  · have hF_deg : F.totalDegree ≤ D := (totalDegree_liftMatInvPoly_le f).trans hdeg
    have hP_deg : (diagBlockProj blockId F).totalDegree ≤ D :=
      (totalDegree_diagBlockProj_le blockId F).trans hF_deg
    have hneg_deg : (-(diagBlockProj blockId F)).totalDegree ≤ D := by
      have : (-(diagBlockProj blockId F)) = MvPolynomial.C (-1 : ℤ) * diagBlockProj blockId F := by
        simp
      rw [this]
      exact (MvPolynomial.totalDegree_mul _ _).trans
        (by rw [MvPolynomial.totalDegree_C, zero_add]; exact hP_deg)
    rw [show F_off = F + -(diagBlockProj blockId F) by dsimp [F_off]; ring]
    exact (MvPolynomial.totalDegree_add _ _).trans (max_le hF_deg hneg_deg)
  · have hred : redMatInvPoly ℓ F_off = f - diagBlockProj blockId f := by
      dsimp only [F_off]
      rw [map_sub, redMatInvPoly_diagBlockProj, redMatInvPoly_liftMatInvPoly]
    rw [hred, ← hw, sub_add_cancel]

end IntegralMTBrauer
