-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import IntegralMTBrauer.Defs.C97Interfaces
public import IntegralMTBrauer.Proofs.P2_CommutatorJacobian
public import IntegralMTBrauer.C97.C97_CongruenceClosure
public import IntegralMTBrauer.C97.C97_Lemma51SequenceBinding
public import Mathlib.NumberTheory.Padics.PadicIntegers
public import Mathlib.Topology.Instances.Matrix

import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.NumberTheory.Padics.RingHoms
import Mathlib.Tactic

namespace IntegralMTBrauer

@[expose] public section

/-! ### Concrete Non-Abelian `SL_2` (`n = 2`, `dimS = 3`) Section 6 Model & `numGamma = 2` Adapted-Basis Witness

Exercises the non-abelian semisimple core of Section 6 (`dimS = 3`) and the positive-rank
`numGamma = 2` Section 5.1 dyadic row-space bridge directly in Lean:

1. **Part 1 — Concrete `sl_2(ZMod ℓ)` (`dimS = 3`, prime `ℓ ≥ 3`):**
   - `sl2Submodule`, `e_sl2`, `f_sl2`, `h_sl2`, `sl2Equiv`, and `sl2_finrank`: constructs the
     traceless `2 × 2` submodule `{ A | A 0 0 + A 1 1 = 0 }` with explicit Chevalley basis
     `e = !![0, 1; 0, 0]`, `f = !![0, 0; 1, 0]`, `h = !![1, 0; 0, -1]` and proves
     `Module.finrank (ZMod ℓ) (sl2Submodule ℓ) = 3`.
   - `sl2_perfect`: proves `[sl_2, sl_2] = sl_2` over `ZMod ℓ` for every prime `ℓ ≥ 3` via
     `[e, f] = h`, `[h, e] = 2 e`, `[f, h] = 2 f`.
   - `detSubOnePoly` and `sl2_tangent_of_det_eq_one`: proves
     `(evalDualTangent (redMatInvPoly ℓ detSubOnePoly) Y).snd = Y 0 0 + Y 1 1`, characterizing
     `Y ∈ sl2Submodule ℓ` by exact dual-number tangent vanishing of `det X - 1`.
2. **Part 2 — Concrete `dimS = 3` Commutator-Map Jacobian & Congruence Closure (`SL_2(ℤ_[ℓ])`):**
   - `sl2_commutator_jacobian_nonzero_witness`: for every prime `ℓ ≥ 5`, constructs explicit
     unipotent order-`ℓ` elements `u_e = 1 + e`, `u_f = 1 + f` and conjugating elements
     `h_0 = u_f`, `h_1 = u_e`, `h_2 = diag(2, 2⁻¹)` in `SL_2(ZMod ℓ)` whose commutator
     derivatives `h_j * truncLog(u_j) * h_j⁻¹ - truncLog(u_j)` are linearly independent and span
     `sl2Submodule ℓ`, invoking `commutator_map_jacobian_nonzero` directly at `n = 2, d = 3`
     (note: the Jacobian is nonzero at `0` for all `ℓ ≥ 5`, while the separate `ℕ`-subtraction
     counting bound `ℓ ^ 3 - 15 * ℓ ^ 2` is positive for `ℓ > 15` and truncates to `0` for `ℓ ≤ 15`).
   - `sl2Padic` and `sl2_congruence_closure_witness`: instantiates
     `congruence_kernel_le_closed_subgroup` directly on `S = Gamma = SL_2(ℤ_[ℓ])` via
     `padic_congruence_tangent_vanish` on `detSubOnePoly` and explicit level-`r` elementary
     `D * U * L` lifts `1 + ℓ^r • Zhat ∈ SL_2(ℤ_[ℓ])` for every `Z ∈ sl2Submodule ℓ` and `r ≥ 1`
     (note: the level-`r` lifts are substantive, while setting `S = Gamma` makes the final
     inclusion `K_1 ∩ S ≤ Gamma ∩ S` automatic; this does not furnish the combined arithmetic
     or transport hypotheses).
3. **Part 3 — Non-Vacuous `numGamma = 2` `rowSpace_integral_basis_and_dyadic_span` Witness (`n = 2`):**
   - `posRank_numGamma2_dyadic_span_witness`: exercises `rowSpace_integral_basis_and_dyadic_span`
     alone at `n = 2`, `lam(x, y) = x`, `rowSpace = ⊤`,
     `numGamma = 2`, `γ_0 = 1`, `γ_1 = !![1, 1; 0, 1]` (`γInv_1 = !![1, -1; 0, 1]`), proves
     `hRowSpace_in_gamma_span_Q2`, fires `rowSpace_integral_basis_and_dyadic_span`, proves
     `rowSpaceAnnihilator ⊤ = ⊥`, and proves `2 ≤ numBasis`. -/

/-! #### Part 1: Concrete `sl_2(ZMod ℓ)` (`dimS = 3`, prime `ℓ ≥ 3`) -/

section ConcreteSL2LieAlgebraPart1

/-- Traceless `2 × 2` matrices `sl_2(ZMod ℓ) = { A | A 0 0 + A 1 1 = 0 }`. -/
def sl2Submodule (ℓ : ℕ) : Submodule (ZMod ℓ) (Matrix (Fin 2) (Fin 2) (ZMod ℓ)) where
  carrier := { A | A 0 0 + A 1 1 = 0 }
  zero_mem' := by simp
  add_mem' := fun {A B} hA hB => by
    change (A + B) 0 0 + (A + B) 1 1 = 0
    have hA' : A 0 0 + A 1 1 = 0 := hA
    have hB' : B 0 0 + B 1 1 = 0 := hB
    simp only [Matrix.add_apply]
    linear_combination hA' + hB'
  smul_mem' := fun c {A} hA => by
    change (c • A) 0 0 + (c • A) 1 1 = 0
    have hA' : A 0 0 + A 1 1 = 0 := hA
    simp only [Matrix.smul_apply, smul_eq_mul]
    linear_combination c * hA'

/-- Upper-triangular Chevalley basis element `e = !![0, 1; 0, 0]` of `sl_2(ZMod ℓ)`. -/
def e_sl2 (ℓ : ℕ) : Matrix (Fin 2) (Fin 2) (ZMod ℓ) := !![0, 1; 0, 0]

/-- Lower-triangular Chevalley basis element `f = !![0, 0; 1, 0]` of `sl_2(ZMod ℓ)`. -/
def f_sl2 (ℓ : ℕ) : Matrix (Fin 2) (Fin 2) (ZMod ℓ) := !![0, 0; 1, 0]

/-- Diagonal Chevalley basis element `h = !![1, 0; 0, -1]` of `sl_2(ZMod ℓ)`. -/
def h_sl2 (ℓ : ℕ) : Matrix (Fin 2) (Fin 2) (ZMod ℓ) := !![1, 0; 0, -1]

theorem e_sl2_mem (ℓ : ℕ) : e_sl2 ℓ ∈ sl2Submodule ℓ := by
  change e_sl2 ℓ 0 0 + e_sl2 ℓ 1 1 = 0
  simp [e_sl2]

theorem f_sl2_mem (ℓ : ℕ) : f_sl2 ℓ ∈ sl2Submodule ℓ := by
  change f_sl2 ℓ 0 0 + f_sl2 ℓ 1 1 = 0
  simp [f_sl2]

theorem h_sl2_mem (ℓ : ℕ) : h_sl2 ℓ ∈ sl2Submodule ℓ := by
  change h_sl2 ℓ 0 0 + h_sl2 ℓ 1 1 = 0
  simp [h_sl2]

/-- Explicit coordinate isomorphism `sl2Submodule ℓ ≃ₗ[ZMod ℓ] (Fin 3 → ZMod ℓ)` sending
`A ↦ ![A 0 0, A 0 1, A 1 0]`, corresponding to the Chevalley basis `(h_sl2, e_sl2, f_sl2)`. -/
def sl2Equiv (ℓ : ℕ) : sl2Submodule ℓ ≃ₗ[ZMod ℓ] (Fin 3 → ZMod ℓ) where
  toFun A := ![A.1 0 0, A.1 0 1, A.1 1 0]
  invFun v := ⟨!![v 0, v 1; v 2, -(v 0)], by
    change (!![v 0, v 1; v 2, -(v 0)] : Matrix (Fin 2) (Fin 2) (ZMod ℓ)) 0 0 +
      (!![v 0, v 1; v 2, -(v 0)] : Matrix (Fin 2) (Fin 2) (ZMod ℓ)) 1 1 = 0
    simp⟩
  left_inv A := by
    apply Subtype.ext
    ext i j
    have htr : A.1 0 0 + A.1 1 1 = 0 := A.2
    have h11 : A.1 1 1 = -(A.1 0 0) := eq_neg_of_add_eq_zero_right htr
    fin_cases i <;> fin_cases j <;> simp [h11]
  right_inv v := by
    ext i
    fin_cases i <;> simp
  map_add' A B := by
    ext i
    fin_cases i <;> simp
  map_smul' c A := by
    ext i
    fin_cases i <;> simp

/-- `Module.finrank (ZMod ℓ) (sl2Submodule ℓ) = 3` for every prime `ℓ` (in particular `ℓ ≥ 3`). -/
theorem sl2_finrank (ℓ : ℕ) [Fact ℓ.Prime] :
    Module.finrank (ZMod ℓ) (sl2Submodule ℓ) = 3 := by
  rw [(sl2Equiv ℓ).finrank_eq, Module.finrank_fin_fun]

/-- Explicit Chevalley decomposition `A = A 0 0 • h_sl2 + A 0 1 • e_sl2 + A 1 0 • f_sl2` for
every `A ∈ sl2Submodule ℓ`. -/
theorem sl2_chevalley_decomp {ℓ : ℕ} {A : Matrix (Fin 2) (Fin 2) (ZMod ℓ)}
    (hA : A ∈ sl2Submodule ℓ) :
    A = A 0 0 • h_sl2 ℓ + A 0 1 • e_sl2 ℓ + A 1 0 • f_sl2 ℓ := by
  have h11 : A 1 1 = -(A 0 0) := eq_neg_of_add_eq_zero_right hA
  ext i j
  fin_cases i <;> fin_cases j <;> simp [h_sl2, e_sl2, f_sl2, h11]

/-- **Perfectness of `sl_2(ZMod ℓ)` (`ℓ` prime, `ℓ ≥ 3`):**
`[sl_2(ZMod ℓ), sl_2(ZMod ℓ)] = sl_2(ZMod ℓ)` via `[e, f] = h`, `[h, e] = 2 e`, `[f, h] = 2 f`. -/
theorem sl2_perfect (ℓ : ℕ) [Fact ℓ.Prime] (hℓ : 3 ≤ ℓ) :
    Submodule.span (ZMod ℓ)
      { Z : Matrix (Fin 2) (Fin 2) (ZMod ℓ) |
        ∃ X ∈ sl2Submodule ℓ, ∃ Y ∈ sl2Submodule ℓ, Z = X * Y - Y * X } =
      sl2Submodule ℓ := by
  have hℓPrime : Nat.Prime ℓ := Fact.out
  have h2_ne : (2 : ZMod ℓ) ≠ 0 := by
    intro h0
    have hdvd : ℓ ∣ 2 := (ZMod.natCast_eq_zero_iff 2 ℓ).mp (by simpa using h0)
    have hle : ℓ ≤ 2 := Nat.le_of_dvd (by norm_num) hdvd
    omega
  apply le_antisymm
  · rw [Submodule.span_le]
    rintro Z ⟨X, _, Y, _, rfl⟩
    change (X * Y - Y * X) 0 0 + (X * Y - Y * X) 1 1 = 0
    simp only [Matrix.sub_apply, Matrix.mul_apply, Fin.sum_univ_two]
    ring
  · intro A hA
    have hef : e_sl2 ℓ * f_sl2 ℓ - f_sl2 ℓ * e_sl2 ℓ = h_sl2 ℓ := by
      ext i j; fin_cases i <;> fin_cases j <;> simp [e_sl2, f_sl2, h_sl2]
    have hhe : h_sl2 ℓ * e_sl2 ℓ - e_sl2 ℓ * h_sl2 ℓ = (2 : ZMod ℓ) • e_sl2 ℓ := by
      ext i j; fin_cases i <;> fin_cases j <;>
        simp [e_sl2, h_sl2]; ring
    have hfh : f_sl2 ℓ * h_sl2 ℓ - h_sl2 ℓ * f_sl2 ℓ = (2 : ZMod ℓ) • f_sl2 ℓ := by
      ext i j; fin_cases i <;> fin_cases j <;>
        simp [f_sl2, h_sl2]; ring
    have hh_mem : h_sl2 ℓ ∈ Submodule.span (ZMod ℓ)
        { Z | ∃ X ∈ sl2Submodule ℓ, ∃ Y ∈ sl2Submodule ℓ, Z = X * Y - Y * X } :=
      Submodule.subset_span ⟨e_sl2 ℓ, e_sl2_mem ℓ, f_sl2 ℓ, f_sl2_mem ℓ, hef.symm⟩
    have h2e_mem : (2 : ZMod ℓ) • e_sl2 ℓ ∈ Submodule.span (ZMod ℓ)
        { Z | ∃ X ∈ sl2Submodule ℓ, ∃ Y ∈ sl2Submodule ℓ, Z = X * Y - Y * X } :=
      Submodule.subset_span ⟨h_sl2 ℓ, h_sl2_mem ℓ, e_sl2 ℓ, e_sl2_mem ℓ, hhe.symm⟩
    have h2f_mem : (2 : ZMod ℓ) • f_sl2 ℓ ∈ Submodule.span (ZMod ℓ)
        { Z | ∃ X ∈ sl2Submodule ℓ, ∃ Y ∈ sl2Submodule ℓ, Z = X * Y - Y * X } :=
      Submodule.subset_span ⟨f_sl2 ℓ, f_sl2_mem ℓ, h_sl2 ℓ, h_sl2_mem ℓ, hfh.symm⟩
    have he_mem : e_sl2 ℓ ∈ Submodule.span (ZMod ℓ)
        { Z | ∃ X ∈ sl2Submodule ℓ, ∃ Y ∈ sl2Submodule ℓ, Z = X * Y - Y * X } := by
      have hsc := Submodule.smul_mem _ ((2 : ZMod ℓ)⁻¹) h2e_mem
      rwa [smul_smul, inv_mul_cancel₀ h2_ne, one_smul] at hsc
    have hf_mem : f_sl2 ℓ ∈ Submodule.span (ZMod ℓ)
        { Z | ∃ X ∈ sl2Submodule ℓ, ∃ Y ∈ sl2Submodule ℓ, Z = X * Y - Y * X } := by
      have hsc := Submodule.smul_mem _ ((2 : ZMod ℓ)⁻¹) h2f_mem
      rwa [smul_smul, inv_mul_cancel₀ h2_ne, one_smul] at hsc
    rw [sl2_chevalley_decomp hA]
    exact Submodule.add_mem _
      (Submodule.add_mem _ (Submodule.smul_mem _ _ hh_mem) (Submodule.smul_mem _ _ he_mem))
      (Submodule.smul_mem _ _ hf_mem)

/-- Integral defining equation `det(X) - 1 = X_{0,0} X_{1,1} - X_{0,1} X_{1,0} - 1` of `SL_2`. -/
noncomputable def detSubOnePoly : MvPolynomial (MatInvVar 2) ℤ :=
  MvPolynomial.X (Sum.inl ((0 : Fin 2), (0 : Fin 2))) *
    MvPolynomial.X (Sum.inl ((1 : Fin 2), (1 : Fin 2))) -
  MvPolynomial.X (Sum.inl ((0 : Fin 2), (1 : Fin 2))) *
    MvPolynomial.X (Sum.inl ((1 : Fin 2), (0 : Fin 2))) - 1

/-- **Dual-Number Tangent Characterization of `sl_2` from `det(X) - 1` (`sl2_tangent_of_det_eq_one`):**
For every `ℓ : ℕ` and `Y : Matrix (Fin 2) (Fin 2) (ZMod ℓ)`:
1. `(evalDualTangent (redMatInvPoly ℓ detSubOnePoly) Y).snd = Y 0 0 + Y 1 1`;
2. `Y ∈ sl2Submodule ℓ ↔ (evalDualTangent (redMatInvPoly ℓ detSubOnePoly) Y).snd = 0`. -/
theorem sl2_tangent_of_det_eq_one (ℓ : ℕ) (Y : Matrix (Fin 2) (Fin 2) (ZMod ℓ)) :
    (evalDualTangent (redMatInvPoly ℓ detSubOnePoly) Y).snd = Y 0 0 + Y 1 1 ∧
    (Y ∈ sl2Submodule ℓ ↔ (evalDualTangent (redMatInvPoly ℓ detSubOnePoly) Y).snd = 0) := by
  have hsnd : (evalDualTangent (redMatInvPoly ℓ detSubOnePoly) Y).snd = Y 0 0 + Y 1 1 := by
    simp only [detSubOnePoly, redMatInvPoly, evalDualTangent, evalGL, evalMatInv,
      map_sub, map_mul, map_one, MvPolynomial.map_X, MvPolynomial.eval_X,
      dualTangentGL, dualTangentMat, TrivSqZeroExt.snd_sub, TrivSqZeroExt.snd_mul,
      TrivSqZeroExt.snd_one, TrivSqZeroExt.fst_add, TrivSqZeroExt.fst_inl,
      TrivSqZeroExt.fst_inr, TrivSqZeroExt.snd_add, TrivSqZeroExt.snd_inl,
      TrivSqZeroExt.snd_inr, Matrix.one_apply, smul_eq_mul,
      MulOpposite.smul_eq_mul_unop, MulOpposite.unop_op]
    norm_num
    ring
  exact ⟨hsnd, by rw [hsnd]; rfl⟩

end ConcreteSL2LieAlgebraPart1

/-! #### Part 2: Concrete `dimS = 3` Commutator-Map Jacobian & Congruence Closure (`SL_2(ℤ_[ℓ])`) -/

section ConcreteSL2JacobianAndCongruencePart2

/-- Explicit upper unipotent matrix `u_e = 1 + e = !![1, 1; 0, 1] ∈ GL_2(ZMod ℓ)`. -/
def uE_sl2 (ℓ : ℕ) : Matrix.GeneralLinearGroup (Fin 2) (ZMod ℓ) where
  val := !![1, 1; 0, 1]
  inv := !![1, -1; 0, 1]
  val_inv := by ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply]
  inv_val := by ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply]

/-- Explicit lower unipotent matrix `u_f = 1 + f = !![1, 0; 1, 1] ∈ GL_2(ZMod ℓ)`. -/
def uF_sl2 (ℓ : ℕ) : Matrix.GeneralLinearGroup (Fin 2) (ZMod ℓ) where
  val := !![1, 0; 1, 1]
  inv := !![1, 0; -1, 1]
  val_inv := by ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply]
  inv_val := by ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply]

/-- Explicit diagonal torus element `diag(2, 2⁻¹) ∈ SL_2(ZMod ℓ)` (for odd prime `ℓ ≥ 3`). -/
noncomputable def hDiag2_sl2 (ℓ : ℕ) [Fact ℓ.Prime] (hℓ : 3 ≤ ℓ) :
    Matrix.GeneralLinearGroup (Fin 2) (ZMod ℓ) :=
  have h2_ne : (2 : ZMod ℓ) ≠ 0 := by
    intro h0
    have hdvd : ℓ ∣ 2 := (ZMod.natCast_eq_zero_iff 2 ℓ).mp (by simpa using h0)
    have hle : ℓ ≤ 2 := Nat.le_of_dvd (by norm_num) hdvd
    omega
  { val := !![(2 : ZMod ℓ), 0; 0, (2 : ZMod ℓ)⁻¹]
    inv := !![(2 : ZMod ℓ)⁻¹, 0; 0, (2 : ZMod ℓ)]
    val_inv := by
      ext i j; fin_cases i <;> fin_cases j <;>
        simp [Matrix.mul_apply, mul_inv_cancel₀ h2_ne, inv_mul_cancel₀ h2_ne]
    inv_val := by
      ext i j; fin_cases i <;> fin_cases j <;>
        simp [Matrix.mul_apply, mul_inv_cancel₀ h2_ne, inv_mul_cancel₀ h2_ne] }

private lemma uE_sl2_pow_val (ℓ k : ℕ) :
    ((uE_sl2 ℓ) ^ k).val = !![1, (k : ZMod ℓ); 0, 1] := by
  induction k with
  | zero =>
    ext i j; fin_cases i <;> fin_cases j <;> simp
  | succ k ih =>
    rw [pow_succ, Units.val_mul, ih]
    ext i j
    fin_cases i <;> fin_cases j <;> simp [uE_sl2, Matrix.mul_apply, add_comm]

private lemma uF_sl2_pow_val (ℓ k : ℕ) :
    ((uF_sl2 ℓ) ^ k).val = !![1, 0; (k : ZMod ℓ), 1] := by
  induction k with
  | zero =>
    ext i j; fin_cases i <;> fin_cases j <;> simp
  | succ k ih =>
    rw [pow_succ, Units.val_mul, ih]
    ext i j
    fin_cases i <;> fin_cases j <;> simp [uF_sl2, Matrix.mul_apply]

private lemma truncLog_fin2 {ℓ : ℕ} [Fact ℓ.Prime] (U : Matrix (Fin 2) (Fin 2) (ZMod ℓ)) :
    truncLog U = U - 1 := by
  unfold truncLog
  have hIco : Finset.Ico 1 2 = {1} := by decide
  rw [hIco, Finset.sum_singleton]
  simp

/-- **Concrete `dimS = 3` Commutator-Map Jacobian Witness on `SL_2(ZMod ℓ)` (`ℓ` prime, `ℓ ≥ 5`):**
Uses `u = ![uE_sl2 ℓ, uF_sl2 ℓ, uE_sl2 ℓ]` (order `ℓ`, `truncLog uE = e`, `truncLog uF = f`) and
`h = ![uF_sl2 ℓ, uE_sl2 ℓ, hDiag2_sl2 ℓ]`:
1. All six elements have determinant `1` (`SL_2(ZMod ℓ)`) and `(u j)^ℓ = 1`;
2. The three commutator derivatives `v_j = h_j * truncLog(u_j) * h_j⁻¹ - truncLog(u_j)` are
   linearly independent AND span `sl2Submodule ℓ`;
3. Invokes `commutator_map_jacobian_nonzero` directly at `n = 2, d = 3`, producing the polynomial
   commutator map `Φ`, 3 coordinates `coord`, and Jacobian determinant `J_poly` with
   `eval 0 J_poly ≠ 0`, `J_poly.totalDegree ≤ 15`, and Schwartz–Zippel count
   `ℓ^3 - 15 * ℓ^2 ≤ |{ t | eval t J_poly ≠ 0 }|`. -/
theorem sl2_commutator_jacobian_nonzero_witness (ℓ : ℕ) [Fact ℓ.Prime] (hℓ : 5 ≤ ℓ) :
    let h : Fin 3 → Matrix.GeneralLinearGroup (Fin 2) (ZMod ℓ) :=
      ![uF_sl2 ℓ, uE_sl2 ℓ, hDiag2_sl2 ℓ (by omega)]
    let u : Fin 3 → Matrix.GeneralLinearGroup (Fin 2) (ZMod ℓ) :=
      ![uE_sl2 ℓ, uF_sl2 ℓ, uE_sl2 ℓ]
    (∀ j : Fin 3, Matrix.det (h j).val = 1 ∧ Matrix.det (u j).val = 1) ∧
    (∀ j : Fin 3, (u j) ^ ℓ = 1) ∧
    truncLog (uE_sl2 ℓ).val = e_sl2 ℓ ∧
    truncLog (uF_sl2 ℓ).val = f_sl2 ℓ ∧
    LinearIndependent (ZMod ℓ)
      (fun j : Fin 3 => (h j).val * truncLog (u j).val * (h j).inv - truncLog (u j).val) ∧
    Submodule.span (ZMod ℓ)
      (Set.range (fun j : Fin 3 =>
        (h j).val * truncLog (u j).val * (h j).inv - truncLog (u j).val)) = sl2Submodule ℓ ∧
    ∃ (Φ : Matrix (Fin 2) (Fin 2) (MvPolynomial (Fin 3) (ZMod ℓ)))
      (coord : Fin 3 → Fin 2 × Fin 2)
      (J_poly : MvPolynomial (Fin 3) (ZMod ℓ)),
      (∀ t : Fin 3 → ZMod ℓ,
        Φ.map (MvPolynomial.eval t) =
          (List.ofFn (fun j : Fin 3 =>
            (h j) * (u j) ^ (t j).val * (h j)⁻¹ * ((u j) ^ (t j).val)⁻¹)).prod.val) ∧
      (∀ a b : Fin 2, (Φ a b).totalDegree ≤ 2 * 3 * (2 - 1)) ∧
      J_poly = Matrix.det (fun i j : Fin 3 => MvPolynomial.pderiv j (Φ (coord i).1 (coord i).2)) ∧
      MvPolynomial.eval 0 J_poly ≠ 0 ∧
      J_poly.totalDegree ≤ 3 * (2 * 3 * (2 - 1) - 1) ∧
      ℓ ^ 3 - (3 * (2 * 3 * (2 - 1) - 1)) * ℓ ^ (3 - 1) ≤
        Nat.card { t : Fin 3 → ZMod ℓ // MvPolynomial.eval t J_poly ≠ 0 } := by
  intro h u
  have h2_ne : (2 : ZMod ℓ) ≠ 0 := by
    intro h0
    have hdvd : ℓ ∣ 2 := (ZMod.natCast_eq_zero_iff 2 ℓ).mp (by simpa using h0)
    have hle : ℓ ≤ 2 := Nat.le_of_dvd (by norm_num) hdvd
    omega
  have h3_ne : (3 : ZMod ℓ) ≠ 0 := by
    intro h0
    have hdvd : ℓ ∣ 3 := (ZMod.natCast_eq_zero_iff 3 ℓ).mp (by simpa using h0)
    have hle : ℓ ≤ 3 := Nat.le_of_dvd (by norm_num) hdvd
    omega
  have hdet : ∀ j : Fin 3, Matrix.det (h j).val = 1 ∧ Matrix.det (u j).val = 1 := by
    intro j
    fin_cases j
    · constructor <;> simp [h, u, uF_sl2, uE_sl2, Matrix.det_fin_two]
    · constructor <;> simp [h, u, uF_sl2, uE_sl2, Matrix.det_fin_two]
    · constructor
      · simp [h, hDiag2_sl2, Matrix.det_fin_two, mul_inv_cancel₀ h2_ne]
      · simp [u, uE_sl2, Matrix.det_fin_two]
  have huE_pow : (uE_sl2 ℓ) ^ ℓ = 1 := by
    apply Units.ext
    rw [uE_sl2_pow_val]
    ext i j
    fin_cases i <;> fin_cases j <;> simp
  have huF_pow : (uF_sl2 ℓ) ^ ℓ = 1 := by
    apply Units.ext
    rw [uF_sl2_pow_val]
    ext i j
    fin_cases i <;> fin_cases j <;> simp
  have hu_pow : ∀ j : Fin 3, (u j) ^ ℓ = 1 := by
    intro j
    fin_cases j
    · exact huE_pow
    · exact huF_pow
    · exact huE_pow
  have hlogE : truncLog (uE_sl2 ℓ).val = e_sl2 ℓ := by
    rw [truncLog_fin2]
    ext i j; fin_cases i <;> fin_cases j <;> simp [uE_sl2, e_sl2]
  have hlogF : truncLog (uF_sl2 ℓ).val = f_sl2 ℓ := by
    rw [truncLog_fin2]
    ext i j; fin_cases i <;> fin_cases j <;> simp [uF_sl2, f_sl2]
  let v : Fin 3 → Matrix (Fin 2) (Fin 2) (ZMod ℓ) :=
    fun j => (h j).val * truncLog (u j).val * (h j).inv - truncLog (u j).val
  have hv0 : v 0 = !![-1, 0; -1, 1] := by
    change (uF_sl2 ℓ).val * truncLog (uE_sl2 ℓ).val * (uF_sl2 ℓ).inv - truncLog (uE_sl2 ℓ).val = _
    rw [hlogE]
    ext i j; fin_cases i <;> fin_cases j <;> simp [uF_sl2, e_sl2]
  have hv1 : v 1 = !![1, -1; 0, -1] := by
    change (uE_sl2 ℓ).val * truncLog (uF_sl2 ℓ).val * (uE_sl2 ℓ).inv - truncLog (uF_sl2 ℓ).val = _
    rw [hlogF]
    ext i j; fin_cases i <;> fin_cases j <;> simp [uE_sl2, f_sl2]
  have hv2 : v 2 = !![0, 3; 0, 0] := by
    change (hDiag2_sl2 ℓ (by omega)).val * truncLog (uE_sl2 ℓ).val *
      (hDiag2_sl2 ℓ (by omega)).inv - truncLog (uE_sl2 ℓ).val = _
    rw [hlogE]
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [hDiag2_sl2, e_sl2]; norm_num
  have hli : LinearIndependent (ZMod ℓ) v := by
    rw [Fintype.linearIndependent_iff]
    intro c hc
    have hsum : c 0 • v 0 + c 1 • v 1 + c 2 • v 2 = 0 := by
      simpa [Fin.sum_univ_three, add_assoc] using hc
    have h10 : (c 0 • v 0 + c 1 • v 1 + c 2 • v 2) 1 0 = 0 := by rw [hsum]; rfl
    have h00 : (c 0 • v 0 + c 1 • v 1 + c 2 • v 2) 0 0 = 0 := by rw [hsum]; rfl
    have h01 : (c 0 • v 0 + c 1 • v 1 + c 2 • v 2) 0 1 = 0 := by rw [hsum]; rfl
    simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, hv0, hv1, hv2,
      Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_fin_one, mul_zero, mul_neg, mul_one, add_zero, zero_add] at h10 h00 h01
    have hc0 : c 0 = 0 := neg_eq_zero.mp h10
    have hc1 : c 1 = 0 := by rw [hc0, neg_zero, zero_add] at h00; exact h00
    have hc2 : c 2 = 0 := by
      rw [hc1, neg_zero, zero_add] at h01
      exact (mul_eq_zero.mp h01).resolve_right h3_ne
    intro j
    fin_cases j
    · exact hc0
    · exact hc1
    · exact hc2
  have hspan : Submodule.span (ZMod ℓ) (Set.range v) = sl2Submodule ℓ := by
    apply le_antisymm
    · rw [Submodule.span_le]
      rintro _ ⟨j, rfl⟩
      fin_cases j
      · change (v 0) 0 0 + (v 0) 1 1 = 0; rw [hv0]; simp
      · change (v 1) 0 0 + (v 1) 1 1 = 0; rw [hv1]; simp
      · change (v 2) 0 0 + (v 2) 1 1 = 0; rw [hv2]; simp
    · intro A hA
      have hv0_mem : v 0 ∈ Submodule.span (ZMod ℓ) (Set.range v) := Submodule.subset_span ⟨0, rfl⟩
      have hv1_mem : v 1 ∈ Submodule.span (ZMod ℓ) (Set.range v) := Submodule.subset_span ⟨1, rfl⟩
      have hv2_mem : v 2 ∈ Submodule.span (ZMod ℓ) (Set.range v) := Submodule.subset_span ⟨2, rfl⟩
      have he_eq : e_sl2 ℓ = (3 : ZMod ℓ)⁻¹ • v 2 := by
        ext i j; fin_cases i <;> fin_cases j <;>
          simp [e_sl2, hv2, inv_mul_cancel₀ h3_ne]
      have hh_eq : h_sl2 ℓ = v 1 + e_sl2 ℓ := by
        ext i j; fin_cases i <;> fin_cases j <;> simp [h_sl2, e_sl2, hv1]
      have hf_eq : f_sl2 ℓ = -(v 0) - h_sl2 ℓ := by
        ext i j; fin_cases i <;> fin_cases j <;> simp [f_sl2, h_sl2, hv0]
      have he_mem : e_sl2 ℓ ∈ Submodule.span (ZMod ℓ) (Set.range v) := by
        rw [he_eq]; exact Submodule.smul_mem _ _ hv2_mem
      have hh_mem : h_sl2 ℓ ∈ Submodule.span (ZMod ℓ) (Set.range v) := by
        rw [hh_eq]; exact Submodule.add_mem _ hv1_mem he_mem
      have hf_mem : f_sl2 ℓ ∈ Submodule.span (ZMod ℓ) (Set.range v) := by
        rw [hf_eq]; exact Submodule.sub_mem _ (Submodule.neg_mem _ hv0_mem) hh_mem
      rw [sl2_chevalley_decomp hA]
      exact Submodule.add_mem _
        (Submodule.add_mem _ (Submodule.smul_mem _ _ hh_mem) (Submodule.smul_mem _ _ he_mem))
        (Submodule.smul_mem _ _ hf_mem)
  have hjac := commutator_map_jacobian_nonzero (n := 2) (d := 3) (ℓ := ℓ)
    (by omega) (by omega) (by omega) h u hu_pow hli
  exact ⟨hdet, hu_pow, hlogE, hlogF, hli, hspan, hjac⟩

/-- Concrete `ℓ`-adic special linear group `SL_2(ℤ_[ℓ]) = { g ∈ GL_2(ℤ_[ℓ]) | det g = 1 }`. -/
noncomputable def sl2Padic (ℓ : ℕ) [Fact ℓ.Prime] :
    Subgroup (Matrix.GeneralLinearGroup (Fin 2) ℤ_[ℓ]) where
  carrier := { g | Matrix.det g.val = 1 }
  one_mem' := by simp
  mul_mem' := fun {a b} ha hb => by
    change Matrix.det (a.val * b.val) = 1
    rw [Matrix.det_mul, ha, hb, mul_one]
  inv_mem' := fun {a} ha => by
    change Matrix.det a.inv = 1
    have hmul : Matrix.det (a.val * a.inv) = 1 := by rw [a.val_inv, Matrix.det_one]
    rw [Matrix.det_mul, ha, one_mul] at hmul
    exact hmul

/-- **Concrete `SL_2(ℤ_[ℓ])` Congruence-Closure Witness (`sl2_congruence_closure_witness`):**
Instantiates EVERY hypothesis of `congruence_kernel_le_closed_subgroup` directly on
`S = Gamma = sl2Padic ℓ` and `LieS = sl2Submodule ℓ` for every prime `ℓ`:
1. `IsClosed { A | ∃ g ∈ sl2Padic ℓ, g.val = A }` (equal to the closed preimage `det⁻¹({1})`);
2. Tangent reduction `K_r ∩ SL_2(ℤ_[ℓ]) → sl2Submodule ℓ` via `padic_congruence_tangent_vanish`
   applied to `detSubOnePoly` + `sl2_tangent_of_det_eq_one`;
3. Explicit level-`r` `D * U * L` lifts `1 + ℓ^r • Zhat ∈ sl2Padic ℓ` with `Zhat mod ℓ = Z` for
   every `Z ∈ sl2Submodule ℓ` and `r ≥ 1`;
4. Fires `congruence_kernel_le_closed_subgroup` directly. -/
theorem sl2_congruence_closure_witness (ℓ : ℕ) [Fact ℓ.Prime] :
    IsClosed { A : Matrix (Fin 2) (Fin 2) ℤ_[ℓ] | ∃ g ∈ sl2Padic ℓ, g.val = A } ∧
    (∀ (r : ℕ), 1 ≤ r →
      ∀ (y : Matrix.GeneralLinearGroup (Fin 2) ℤ_[ℓ]) (Zhat : Matrix (Fin 2) (Fin 2) ℤ_[ℓ]),
        y ∈ sl2Padic ℓ → y.val = 1 + ((ℓ : ℤ_[ℓ]) ^ r) • Zhat →
        Zhat.map PadicInt.toZMod ∈ sl2Submodule ℓ) ∧
    (∀ (r : ℕ), 1 ≤ r → ∀ Z ∈ sl2Submodule ℓ,
      ∃ (g : Matrix.GeneralLinearGroup (Fin 2) ℤ_[ℓ]) (Zhat : Matrix (Fin 2) (Fin 2) ℤ_[ℓ]),
        g ∈ sl2Padic ℓ ⊓ sl2Padic ℓ ∧
        g.val = 1 + ((ℓ : ℤ_[ℓ]) ^ r) • Zhat ∧
        Zhat.map PadicInt.toZMod = Z) ∧
    (padicReductionHom (n := 2) (ℓ := ℓ)).ker ⊓ sl2Padic ℓ ≤ sl2Padic ℓ ⊓ sl2Padic ℓ := by
  have hclosed :
      IsClosed { A : Matrix (Fin 2) (Fin 2) ℤ_[ℓ] | ∃ g ∈ sl2Padic ℓ, g.val = A } := by
    have hset : { A : Matrix (Fin 2) (Fin 2) ℤ_[ℓ] | ∃ g ∈ sl2Padic ℓ, g.val = A } =
        (fun A : Matrix (Fin 2) (Fin 2) ℤ_[ℓ] => Matrix.det A) ⁻¹' {(1 : ℤ_[ℓ])} := by
      ext A
      simp only [Set.mem_ofPred_eq, Set.mem_preimage, Set.mem_singleton_iff]
      constructor
      · rintro ⟨g, hg, rfl⟩
        exact hg
      · intro hdet
        have hdet' : A 0 0 * A 1 1 - A 0 1 * A 1 0 = 1 := by
          simpa [Matrix.det_fin_two] using hdet
        let g : Matrix.GeneralLinearGroup (Fin 2) ℤ_[ℓ] :=
          { val := A
            inv := !![A 1 1, -(A 0 1); -(A 1 0), A 0 0]
            val_inv := by
              refine Matrix.ext fun i j => ?_
              fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply]
              · linear_combination hdet'
              · ring
              · ring
              · linear_combination hdet'
            inv_val := by
              refine Matrix.ext fun i j => ?_
              fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply]
              · linear_combination hdet'
              · ring
              · ring
              · linear_combination hdet' }
        exact ⟨g, hdet, rfl⟩
    rw [hset]
    have hcont : Continuous (fun A : Matrix (Fin 2) (Fin 2) ℤ_[ℓ] => Matrix.det A) := by
      have hrew : (fun A : Matrix (Fin 2) (Fin 2) ℤ_[ℓ] => Matrix.det A) =
          fun A => A 0 0 * A 1 1 - A 0 1 * A 1 0 := by
        funext A; exact Matrix.det_fin_two A
      rw [hrew]
      have h00 : Continuous (fun A : Matrix (Fin 2) (Fin 2) ℤ_[ℓ] => A 0 0) :=
        (continuous_apply 0).comp (continuous_apply 0)
      have h11 : Continuous (fun A : Matrix (Fin 2) (Fin 2) ℤ_[ℓ] => A 1 1) :=
        (continuous_apply 1).comp (continuous_apply 1)
      have h01 : Continuous (fun A : Matrix (Fin 2) (Fin 2) ℤ_[ℓ] => A 0 1) :=
        (continuous_apply 1).comp (continuous_apply 0)
      have h10 : Continuous (fun A : Matrix (Fin 2) (Fin 2) ℤ_[ℓ] => A 1 0) :=
        (continuous_apply 0).comp (continuous_apply 1)
      exact (h00.mul h11).sub (h01.mul h10)
    exact isClosed_singleton.preimage hcont
  have hK_tangent :
      ∀ (r : ℕ), 1 ≤ r →
        ∀ (y : Matrix.GeneralLinearGroup (Fin 2) ℤ_[ℓ]) (Zhat : Matrix (Fin 2) (Fin 2) ℤ_[ℓ]),
          y ∈ sl2Padic ℓ → y.val = 1 + ((ℓ : ℤ_[ℓ]) ^ r) • Zhat →
          Zhat.map PadicInt.toZMod ∈ sl2Submodule ℓ := by
    intro r hr y Zhat hyS hyval
    have heval_det : ∀ g : Matrix.GeneralLinearGroup (Fin 2) ℤ_[ℓ],
        evalGL (MvPolynomial.map (Int.castRingHom ℤ_[ℓ]) detSubOnePoly) g = Matrix.det g.val - 1 := by
      intro g
      simp [detSubOnePoly, evalGL, evalMatInv, Matrix.det_fin_two]
    have hFy : evalGL (MvPolynomial.map (Int.castRingHom ℤ_[ℓ]) detSubOnePoly) y = 0 := by
      rw [heval_det y, show Matrix.det y.val = 1 from hyS, sub_self]
    have hF1 : evalGL (MvPolynomial.map (Int.castRingHom ℤ_[ℓ]) detSubOnePoly) 1 = 0 := by
      rw [heval_det 1]; simp
    have hvan := padic_congruence_tangent_vanish hr y Zhat hyval detSubOnePoly hFy hF1
    exact (sl2_tangent_of_det_eq_one ℓ (Zhat.map PadicInt.toZMod)).2.mpr hvan
  have hsurj :
      ∀ (r : ℕ), 1 ≤ r → ∀ Z ∈ sl2Submodule ℓ,
        ∃ (g : Matrix.GeneralLinearGroup (Fin 2) ℤ_[ℓ]) (Zhat : Matrix (Fin 2) (Fin 2) ℤ_[ℓ]),
          g ∈ sl2Padic ℓ ⊓ sl2Padic ℓ ∧
          g.val = 1 + ((ℓ : ℤ_[ℓ]) ^ r) • Zhat ∧
          Zhat.map PadicInt.toZMod = Z := by
    intro r hr Z hZ
    let a : ℤ_[ℓ] := ((Z 0 0).val : ℤ_[ℓ])
    let b : ℤ_[ℓ] := ((Z 0 1).val : ℤ_[ℓ])
    let c : ℤ_[ℓ] := ((Z 1 0).val : ℤ_[ℓ])
    have ha_mod : PadicInt.toZMod a = Z 0 0 := by
      dsimp only [a]; rw [map_natCast, ZMod.natCast_zmod_val]
    have hb_mod : PadicInt.toZMod b = Z 0 1 := by
      dsimp only [b]; rw [map_natCast, ZMod.natCast_zmod_val]
    have hc_mod : PadicInt.toZMod c = Z 1 0 := by
      dsimp only [c]; rw [map_natCast, ZMod.natCast_zmod_val]
    have hℓr_mod : PadicInt.toZMod ((ℓ : ℤ_[ℓ]) ^ r) = 0 := by
      rw [map_pow, map_natCast, ZMod.natCast_self, zero_pow (by omega)]
    have hu_mod : PadicInt.toZMod (1 + (ℓ : ℤ_[ℓ]) ^ r * a) = 1 := by
      rw [map_add, map_one, map_mul, hℓr_mod, zero_mul, add_zero]
    have hu_norm : ‖(1 + (ℓ : ℤ_[ℓ]) ^ r * a : ℤ_[ℓ])‖ = 1 := by
      have hnotlt : ¬ ‖(1 + (ℓ : ℤ_[ℓ]) ^ r * a : ℤ_[ℓ])‖ < 1 := by
        rw [PadicInt.norm_lt_one_iff_dvd]
        rintro ⟨k, hk⟩
        have h0 : PadicInt.toZMod (1 + (ℓ : ℤ_[ℓ]) ^ r * a) = 0 := by
          rw [hk, map_mul, map_natCast, ZMod.natCast_self, zero_mul]
        rw [hu_mod] at h0
        exact one_ne_zero h0
      exact le_antisymm (PadicInt.norm_le_one _) (not_lt.mp hnotlt)
    let u : ℤ_[ℓ]ˣ := (PadicInt.isUnit_iff.mpr hu_norm).unit
    have hu_val : u.val = 1 + (ℓ : ℤ_[ℓ]) ^ r * a := IsUnit.unit_spec _
    have hu_inv_eq : u.inv = 1 - (ℓ : ℤ_[ℓ]) ^ r * (a * u.inv) := by
      have h1 : (1 + (ℓ : ℤ_[ℓ]) ^ r * a) * u.inv = 1 := by rw [← hu_val, u.val_inv]
      linear_combination h1
    let D : Matrix.GeneralLinearGroup (Fin 2) ℤ_[ℓ] :=
      { val := !![u.val, 0; 0, u.inv]
        inv := !![u.inv, 0; 0, u.val]
        val_inv := by refine Matrix.ext fun i j => ?_; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply]
        inv_val := by refine Matrix.ext fun i j => ?_; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply] }
    let U : Matrix.GeneralLinearGroup (Fin 2) ℤ_[ℓ] :=
      { val := !![1, (ℓ : ℤ_[ℓ]) ^ r * b; 0, 1]
        inv := !![1, -((ℓ : ℤ_[ℓ]) ^ r * b); 0, 1]
        val_inv := by refine Matrix.ext fun i j => ?_; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply]
        inv_val := by refine Matrix.ext fun i j => ?_; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply] }
    let L : Matrix.GeneralLinearGroup (Fin 2) ℤ_[ℓ] :=
      { val := !![1, 0; (ℓ : ℤ_[ℓ]) ^ r * c, 1]
        inv := !![1, 0; -((ℓ : ℤ_[ℓ]) ^ r * c), 1]
        val_inv := by refine Matrix.ext fun i j => ?_; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply]
        inv_val := by refine Matrix.ext fun i j => ?_; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply] }
    let g : Matrix.GeneralLinearGroup (Fin 2) ℤ_[ℓ] := D * U * L
    have hg_sl2 : g ∈ sl2Padic ℓ := by
      have hD : D ∈ sl2Padic ℓ := by
        change Matrix.det D.val = 1; simp [D, Matrix.det_fin_two]
      have hU : U ∈ sl2Padic ℓ := by
        change Matrix.det U.val = 1; simp [U, Matrix.det_fin_two]
      have hL : L ∈ sl2Padic ℓ := by
        change Matrix.det L.val = 1; simp [L, Matrix.det_fin_two]
      exact (sl2Padic ℓ).mul_mem ((sl2Padic ℓ).mul_mem hD hU) hL
    let Zhat : Matrix (Fin 2) (Fin 2) ℤ_[ℓ] :=
      !![a + (ℓ : ℤ_[ℓ]) ^ r * (u.val * b * c), u.val * b;
         u.inv * c, -(a * u.inv)]
    have hg_val : g.val = 1 + ((ℓ : ℤ_[ℓ]) ^ r) • Zhat := by
      refine Matrix.ext fun i j => ?_
      fin_cases i <;> fin_cases j
      · change (D.val * U.val * L.val) 0 0 = 1 + (ℓ : ℤ_[ℓ]) ^ r * (a + (ℓ : ℤ_[ℓ]) ^ r * (u.val * b * c))
        simp only [D, U, L, Matrix.mul_apply, Fin.sum_univ_two, Matrix.of_apply,
          Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
        linear_combination hu_val
      · change (D.val * U.val * L.val) 0 1 = 0 + (ℓ : ℤ_[ℓ]) ^ r * (u.val * b)
        simp only [D, U, L, Matrix.mul_apply, Fin.sum_univ_two, Matrix.of_apply,
          Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
        ring
      · change (D.val * U.val * L.val) 1 0 = 0 + (ℓ : ℤ_[ℓ]) ^ r * (u.inv * c)
        simp only [D, U, L, Matrix.mul_apply, Fin.sum_univ_two, Matrix.of_apply,
          Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
        ring
      · change (D.val * U.val * L.val) 1 1 = 1 + (ℓ : ℤ_[ℓ]) ^ r * (-(a * u.inv))
        simp only [D, U, L, Matrix.mul_apply, Fin.sum_univ_two, Matrix.of_apply,
          Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
        linear_combination hu_inv_eq
    have hZhat_mod : Zhat.map PadicInt.toZMod = Z := by
      have h11 : -(Z 0 0) = Z 1 1 := (eq_neg_of_add_eq_zero_right hZ).symm
      refine Matrix.ext fun i j => ?_
      fin_cases i <;> fin_cases j
      · simp [Zhat, map_add, map_mul, hℓr_mod, ha_mod]
      · simp [Zhat, map_mul, hu_val, hu_mod, hb_mod]
      · simp [Zhat, map_mul, hu_val, hu_mod, hc_mod]
      · simp [Zhat, map_neg, map_mul, hu_val, hu_mod, ha_mod, h11]
    exact ⟨g, Zhat, ⟨hg_sl2, hg_sl2⟩, hg_val, hZhat_mod⟩
  exact ⟨hclosed, hK_tangent, hsurj,
    congruence_kernel_le_closed_subgroup (sl2Padic ℓ) (sl2Padic ℓ) (sl2Submodule ℓ)
      hclosed hK_tangent hsurj⟩

end ConcreteSL2JacobianAndCongruencePart2

/-! #### Part 3: Non-Vacuous `numGamma = 2` `rowSpace_integral_basis_and_dyadic_span` Witness (`n = 2`) -/

section PosRankNumGamma2WitnessPart3

/-- **Positive-Rank `numGamma = 2` Section 5.1 Dyadic Span Witness (`posRank_numGamma2_dyadic_span_witness`):**
For `n = 2`, `lam(x, y) = x`, `rowSpace = ⊤`, `numGamma = 2`, `γ_0 = 1`, `γ_1 = !![1, 1; 0, 1]`
(`γInv_1 = !![1, -1; 0, 1]`):
1. Proves `γMat j * γInv j = 1` and `γInv j * γMat j = 1` for both `j : Fin 2`;
2. Proves `rowSpaceAnnihilator ⊤ = ⊥` and `hRowSpace_in_gamma_span_Q2` non-vacuously;
3. Fires `rowSpace_integral_basis_and_dyadic_span` explicitly, obtaining
   `(numBasis, pBasis, dyadicDenomExp)` with `hpBasis_mem`, `hpBasis_sep`, `hSpan_dyadic`, AND
   positive-rank `2 ≤ numBasis`! -/
theorem posRank_numGamma2_dyadic_span_witness :
    let lam : (Fin 2 → ℤ) →ₗ[ℤ] ℤ := LinearMap.proj 0
    let rowSpace : Submodule ℚ ((Fin 2 → ℚ) →ₗ[ℚ] ℚ) := ⊤
    let γMat : Fin 2 → Matrix (Fin 2) (Fin 2) ℤ_[2] := ![1, !![1, 1; 0, 1]]
    let γInv : Fin 2 → Matrix (Fin 2) (Fin 2) ℤ_[2] := ![1, !![1, -1; 0, 1]]
    (∀ j : Fin 2, γMat j * γInv j = 1 ∧ γInv j * γMat j = 1) ∧
    rowSpaceAnnihilator rowSpace = ⊥ ∧
    ∃ (numBasis : ℕ)
      (pBasis : Fin numBasis → (Fin 2 → ℤ) →ₗ[ℤ] ℤ)
      (dyadicDenomExp : ℕ),
      2 ≤ numBasis ∧
      (∀ i, ∀ v ∈ saturatedLattice (rowSpaceAnnihilator rowSpace), pBasis i v = 0) ∧
      (∀ v : Fin 2 → ℤ,
        v ∉ saturatedLattice (rowSpaceAnnihilator rowSpace) → ∃ i, pBasis i v ≠ 0) ∧
      (∀ (i : Fin numBasis) (v : Fin 2 → ℤ),
        ∃ b : Fin 2 → ℤ_[2],
          (((2 : ℤ) ^ dyadicDenomExp * pBasis i v : ℤ) : ℤ_[2]) =
            Finset.univ.sum (fun j => b j * gammaRowOfMat lam (γMat j) v)) := by
  intro lam rowSpace γMat γInv
  have hinv : ∀ j : Fin 2, γMat j * γInv j = 1 ∧ γInv j * γMat j = 1 := by
    intro j
    fin_cases j
    · simp [γMat, γInv]
    · constructor <;> (ext a b; fin_cases a <;> fin_cases b <;> simp [γMat, γInv, Matrix.mul_apply])
  have hann : rowSpaceAnnihilator rowSpace = ⊥ := by
    ext v
    simp only [Submodule.mem_bot]
    constructor
    · intro hv
      ext i
      fin_cases i
      · exact hv (LinearMap.proj 0) trivial
      · exact hv (LinearMap.proj 1) trivial
    · rintro rfl p _
      exact map_zero p
  have hgammaRow : ∀ (j r : Fin 2),
      gammaRowOfMat lam (γMat j) (Pi.single r 1) =
        if j = 0 then (if r = 0 then 1 else 0) else 1 := by
    intro j r
    unfold gammaRowOfMat
    fin_cases j <;> fin_cases r <;>
      simp [lam, γMat, Matrix.mulVec, dotProduct, Pi.single_apply]
  have hspan_Q2 :
      ∀ f ∈ rowSpace, ∃ c : Fin 2 → ℚ_[2],
        ∀ r : Fin 2,
          ((f (Pi.single r 1) : ℚ) : ℚ_[2]) =
            Finset.univ.sum (fun j =>
              c j * ((gammaRowOfMat lam (γMat j) (Pi.single r 1) : ℤ_[2]) : ℚ_[2])) := by
    intro f _
    let f0 : ℚ_[2] := ((f (Pi.single 0 1) : ℚ) : ℚ_[2])
    let f1 : ℚ_[2] := ((f (Pi.single 1 1) : ℚ) : ℚ_[2])
    refine ⟨![f0 - f1, f1], fun r => ?_⟩
    rcases r with ⟨val, hval⟩
    match val with
    | 0 =>
      change f0 = Finset.univ.sum (fun j : Fin 2 =>
        (![f0 - f1, f1] j) * ((gammaRowOfMat lam (γMat j) (Pi.single 0 1) : ℤ_[2]) : ℚ_[2]))
      simp only [Fin.sum_univ_two, hgammaRow, ↓reduceIte, Fin.isValue, Fin.one_eq_zero_iff,
        OfNat.ofNat_ne_one, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
        PadicInt.coe_one, mul_one]
      ring
    | 1 =>
      change f1 = Finset.univ.sum (fun j : Fin 2 =>
        (![f0 - f1, f1] j) * ((gammaRowOfMat lam (γMat j) (Pi.single 1 1) : ℤ_[2]) : ℚ_[2]))
      simp only [Fin.sum_univ_two, hgammaRow, ↓reduceIte, Fin.isValue, Fin.one_eq_zero_iff,
        OfNat.ofNat_ne_one, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
        PadicInt.coe_zero, PadicInt.coe_one, mul_zero, mul_one, zero_add]
    | _ + 2 => omega
  rcases rowSpace_integral_basis_and_dyadic_span lam rowSpace γMat hspan_Q2 with
    ⟨numBasis, pBasis, dyadicDenomExp, hmem, hsep, hdyad⟩
  have h2_le : 2 ≤ numBasis := by
    by_contra hlt
    have hcases : numBasis = 0 ∨ numBasis = 1 := by omega
    have hnot_sat : ∀ v : Fin 2 → ℤ, v ≠ 0 → v ∉ saturatedLattice (rowSpaceAnnihilator rowSpace) := by
      intro v hv hsat
      rw [hann] at hsat
      have hv0 : intVecToRat v = 0 := hsat
      apply hv
      ext i
      have hi : (v i : ℚ) = 0 := congrFun hv0 i
      exact Int.cast_eq_zero.mp hi
    rcases hcases with rfl | rfl
    · rcases hsep ![1, 0] (hnot_sat ![1, 0] (by decide)) with ⟨i, _⟩
      exact Fin.elim0 i
    · let p := pBasis 0
      by_cases hp10 : p ![1, 0] = 0
      · rcases hsep ![1, 0] (hnot_sat ![1, 0] (by decide)) with ⟨i, hi⟩
        fin_cases i
        exact hi hp10
      · let v : Fin 2 → ℤ := ![-(p ![0, 1]), p ![1, 0]]
        have hv_ne : v ≠ 0 := by
          intro hv0
          have hv1 : v 1 = 0 := congrFun hv0 1
          exact hp10 hv1
        have hv_decomp : v = (-(p ![0, 1])) • ![1, 0] + (p ![1, 0]) • ![0, 1] := by
          ext i; fin_cases i <;> simp [v]
        have hpv : p v = 0 := by
          rw [hv_decomp, map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]
          ring
        rcases hsep v (hnot_sat v hv_ne) with ⟨i, hi⟩
        fin_cases i
        exact hi hpv
  exact ⟨hinv, hann, numBasis, pBasis, dyadicDenomExp, h2_le, hmem, hsep, hdyad⟩

end PosRankNumGamma2WitnessPart3

end

end IntegralMTBrauer
