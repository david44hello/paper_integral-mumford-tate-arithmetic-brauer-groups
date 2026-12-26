-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import IntegralMTBrauer.Defs.C97Interfaces
public import IntegralMTBrauer.C97.C97_QuotientSeparation
public import IntegralMTBrauer.C97.C97_FiniteWireRealization
public import IntegralMTBrauer.C97.C97_ColumnShearCarry
public import IntegralMTBrauer.C97.C97_RowShearAndColdTail
public import IntegralMTBrauer.C97.C97_MixedMarkerAndArrows
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Data.Matrix.Basic
public import Mathlib.Data.ZMod.Basic
public import Mathlib.GroupTheory.Index

import IntegralMTBrauer.Proofs.P1_RadiusAndMixed
import Mathlib.Tactic

namespace IntegralMTBrauer

@[expose] public section

/-! ### Row-Flag Weight-Shift Conjugation, Product-State Arrows, Sharp Convergent-Cut Binary
Coldness (`limsup` & `h ≤ R₀`), and True Inverse-Transpose Label Shear Carry Bound
(`v1` lines 1317–1321, 1468–1477; M §5.1, Thm 5.2(1)/(5.3), §9.2a/d)

1. **Part 1 (Weight-Shift Conjugation, Temperedness & Automorphism Pushforward Invariance):**
   - Exact block-matrix conjugation on `Fin n ⊕ Unit` for the diagonal weight shift
     `D_lat = diag(2^{s_w} I_n, 1)` (`s_w : ℕ`, `2^{-s_w} ≤ 1`) and row shear `S(f)` (inverse `S(-f)`):
     both wire-coordinate conjugation `D_lat * S(f) * D_lat⁻¹ = S(2^{-s_w} f)` and dual
     inverse-transpose label conjugation `D_lat⁻¹ * (S(f)⁻¹)ᵀ * D_lat = (S(2^{-s_w} f)⁻¹)ᵀ`
     scale the row by `2^{-s_w} ≤ 1`.
   - Exact row-sum (`ℓ∞` operator) and column-sum (`ℓ¹` operator) norm bounds
     `≤ 1 + 2^{-s_w} ∑ |f_i| ≤ 1 + ∑ |f_i|` for the conjugated shear, its inverse, and its dual
     inverse-transpose, proving subpower temperedness (`∀ δ > 0, eventually ≤ k_m^δ`) for any
     subpower integral row sequence `fSeq m`.
   - Two-sided invertibility, surjectivity, and injectivity of `rowShearSeqHom v` (with inverse
     `rowShearSeqHom (-v)`), proving `W.Arrow (real.realHom (rowShearSeqHom v)) X X ↔
     W.pushforward (real.realHom (rowShearSeqHom v)) X = X` and deriving self-arrows from
     full-band invariance + mixed equivariance.
   - Derives `hrowInl_arrow` and `hrowProj_arrow` directly from clean product-state compatibility
     on `fullSeq (2n) ⊕ fullSeq 2 ≃ fullSeq (2n + 2)` (both via biproduct marginals + size
     additivity and via factor monotonicity + `W.cold_le Z`).
2. **Part 2 (Sharp Convergent-Cut M Thm 5.2(1) → Boundary & Oscillating `limsup` Coldness +
   `h ≤ R₀`):**
   - `lowBinSub_mono_of_le` (`v ≤ w → mixedLowBinSub a b v ℓ ≤ mixedLowBinSub a b w ℓ`) and exact
     relative quotient cardinality `Nat.card (mixedLowBinSub a b w ℓ ⧸ _) = 2 ^ (2 * (min w a - min v a))`.
   - `lowBinSub_size_mono` (monotonicity without convergence) and `lowBinSub_size_diff_bounds`:
     for `vSeq ≤ wSeq ≤ aSeq` with convergent normalized rates `α, β`, proves
     `0 ≤ F(w) - F(v) ≤ 2 * (β - α)` via `real_quotient_flag_size_sub` + `realObj_logCard`.
   - `cold_low_binary_tail_of_convergent_band_law` (and cast wrapper): assuming M Thm 5.2(1)/(5.3)
     ONLY for convergent cuts with rate `0 ≤ t < B - R₀` (plus `a_m log 2 / log k_m → B`,
     `b_m log 2 / log k_m → C`, `0 ≤ R₀ < B`), proves:
     (a) boundary coldness `F(v(B - R₀)) = 0`,
     (b) oscillating `limsup` coldness `W.restrict (lowIncl u) Z = W.cold (LowSub u)` for any
         `uSeq ≤ aSeq` with `limsup (u_m log 2 / log k_m) ≤ B - R₀` (in particular any eventual
         upper bound `≤ vRate ≤ B - R₀`),
     (c) consistency bound `h ≤ R₀`.
3. **Part 3 (True Inverse-Transpose Label Shear Carry Bound):**
   - Defines `labelRowShearOne r (ξ, υ) := (fun i => ξ i - (r i : ZMod N) * υ, υ)` (inverse `-r`)
     and two-copy `labelRowShearTwo r`.
   - Proves per-coordinate carry bound `1 + |r_i|`, single-copy product carry count
     `≤ ∏ i, (1 + |r_i|)`, two-copy carry count `≤ (∏ i, (1 + |r_i|)) ^ 2`, two-way
     `condH_labelRowShearTwo_le : condH ≤ 2 * ∑ i, Real.log (1 + ((r i).natAbs : ℝ))`,
     Lemma 4.1 normalized displacement bound, and vanishing subpower decay
     `2 * C_read * √((2 * ∑ i, Real.log (1 + |r_m i|)) / Real.log k_m) → 0`. -/

/-! #### Part 1: Weight-Shift Conjugation, Temperedness & Automorphism Pushforward Invariance -/

section WeightShiftAndRowActionPart1

/-- Diagonal weight-shift lattice matrix `D_lat = diag(2^{s_w} I_n, 1)` on `Fin n ⊕ Unit`. -/
noncomputable def weightShiftDiag (n s_w : ℕ) : Matrix (Fin n ⊕ Unit) (Fin n ⊕ Unit) ℝ :=
  Matrix.diagonal (Sum.elim (fun _ => (2 : ℝ) ^ s_w) (fun _ => (1 : ℝ)))

/-- Inverse diagonal weight-shift matrix `D_lat⁻¹ = diag(2^{-s_w} I_n, 1)` on `Fin n ⊕ Unit`. -/
noncomputable def weightShiftDiagInv (n s_w : ℕ) : Matrix (Fin n ⊕ Unit) (Fin n ⊕ Unit) ℝ :=
  Matrix.diagonal (Sum.elim (fun _ => ((2 : ℝ) ^ s_w)⁻¹) (fun _ => (1 : ℝ)))

/-- Block lower-triangular row-shear matrix `S(f) = [[I_n, 0], [f, 1]]` on `Fin n ⊕ Unit`,
acting on column vectors `(x, y)` by `(x, y + ∑ j, f j * x j)`. -/
def rowShearMat {n : ℕ} (f : Fin n → ℝ) : Matrix (Fin n ⊕ Unit) (Fin n ⊕ Unit) ℝ :=
  Matrix.of fun p q =>
    match p, q with
    | Sum.inl i, Sum.inl j => if i = j then 1 else 0
    | Sum.inl _, Sum.inr _ => 0
    | Sum.inr _, Sum.inl j => f j
    | Sum.inr _, Sum.inr _ => 1

/-- `weightShiftDiag` and `weightShiftDiagInv` are two-sided matrix inverses. -/
theorem weightShiftDiag_mul_inv (n s_w : ℕ) :
    weightShiftDiag n s_w * weightShiftDiagInv n s_w = 1 ∧
    weightShiftDiagInv n s_w * weightShiftDiag n s_w = 1 := by
  have h2ne : ((2 : ℝ) ^ s_w) ≠ 0 := pow_ne_zero s_w two_ne_zero
  constructor <;>
  · ext p q
    simp only [weightShiftDiag, weightShiftDiagInv, Matrix.diagonal_mul_diagonal,
      Matrix.diagonal_apply, Matrix.one_apply]
    cases p with
    | inl i =>
      cases q with
      | inl j => by_cases hij : i = j <;> simp [hij, h2ne]
      | inr u => simp
    | inr u =>
      cases q with
      | inl j => simp
      | inr v => simp

/-- Exact multiplication law `S(f) * S(g) = S(f + g)` for block row-shear matrices. -/
theorem rowShearMat_mul {n : ℕ} (f g : Fin n → ℝ) :
    rowShearMat f * rowShearMat g = rowShearMat (f + g) := by
  ext p q
  simp only [Matrix.mul_apply, Fintype.sum_sum_type, Fintype.sum_unique, rowShearMat,
    Matrix.of_apply, Pi.add_apply]
  cases p with
  | inl i =>
    cases q with
    | inl j =>
      rw [Finset.sum_eq_single i]
      · simp
      · intro k _ hki
        have : ¬ i = k := fun h => hki h.symm
        simp [this]
      · intro hi; exact (hi (Finset.mem_univ i)).elim
    | inr u => simp
  | inr u =>
    cases q with
    | inl j =>
      rw [Finset.sum_eq_single j]
      · simp
      · intro k _ hkj
        have : ¬ k = j := hkj
        simp [this]
      · intro hj; exact (hj (Finset.mem_univ j)).elim
    | inr v => simp

/-- `S(f)` and `S(-f)` are two-sided matrix inverses. -/
theorem rowShearMat_mul_neg {n : ℕ} (f : Fin n → ℝ) :
    rowShearMat f * rowShearMat (-f) = 1 ∧ rowShearMat (-f) * rowShearMat f = 1 := by
  have h0 : rowShearMat (0 : Fin n → ℝ) = 1 := by
    ext p q
    cases p with
    | inl i => cases q with
      | inl j => simp [rowShearMat, Matrix.one_apply]
      | inr u => simp [rowShearMat]
    | inr u => cases q with
      | inl j => simp [rowShearMat]
      | inr v => simp [rowShearMat]
  constructor
  · rw [rowShearMat_mul, add_neg_cancel, h0]
  · rw [rowShearMat_mul, neg_add_cancel, h0]

/-- **Exact Wire-Coordinate Weight-Shift Conjugation (M §9.2a/d):**
`D_lat * S(f) * D_lat⁻¹ = S(2^{-s_w} f)` scales the row shear by `2^{-s_w} ≤ 1`. -/
theorem weightShiftDiag_conj_rowShearMat {n : ℕ} (s_w : ℕ) (f : Fin n → ℝ) :
    weightShiftDiag n s_w * rowShearMat f * weightShiftDiagInv n s_w =
      rowShearMat (fun j => ((2 : ℝ) ^ s_w)⁻¹ * f j) := by
  have h2ne : ((2 : ℝ) ^ s_w) ≠ 0 := pow_ne_zero s_w two_ne_zero
  ext p q
  simp only [weightShiftDiag, weightShiftDiagInv, Matrix.diagonal_mul, Matrix.mul_diagonal,
    rowShearMat, Matrix.of_apply]
  cases p with
  | inl i =>
    cases q with
    | inl j =>
      by_cases hij : i = j
      · subst hij; simp [h2ne]
      · simp [hij]
    | inr u => simp
  | inr u =>
    cases q with
    | inl j => simp [mul_comm]
    | inr v => simp

/-- **Exact Dual Inverse-Transpose Label Conjugation (M §9.2a/d):**
`D_lat⁻¹ * (S(f)⁻¹)ᵀ * D_lat = (S(2^{-s_w} f)⁻¹)ᵀ` ALSO scales the dual row by `2^{-s_w} ≤ 1`. -/
theorem weightShiftDiag_dual_conj_rowShearMat {n : ℕ} (s_w : ℕ) (f : Fin n → ℝ) :
    weightShiftDiagInv n s_w * (rowShearMat (-f)).transpose * weightShiftDiag n s_w =
      (rowShearMat (-(fun j => ((2 : ℝ) ^ s_w)⁻¹ * f j))).transpose := by
  have h2ne : ((2 : ℝ) ^ s_w) ≠ 0 := pow_ne_zero s_w two_ne_zero
  ext p q
  simp only [weightShiftDiag, weightShiftDiagInv, Matrix.diagonal_mul, Matrix.mul_diagonal,
    Matrix.transpose_apply, rowShearMat, Matrix.of_apply, Pi.neg_apply]
  cases p with
  | inl i =>
    cases q with
    | inl j =>
      by_cases hij : j = i
      · subst hij; simp [h2ne]
      · simp [hij]
    | inr u => simp [mul_neg]
  | inr u =>
    cases q with
    | inl j => simp
    | inr v => simp

/-- Exact row-sum (`ℓ∞` operator) and column-sum (`ℓ¹` operator) norm bounds for `rowShearMat g`
and its transpose: both are at most `1 + ∑ j, |g j|`. -/
theorem rowShearMat_row_col_sum_le {n : ℕ} (g : Fin n → ℝ) :
    (∀ p, ∑ q, |(rowShearMat g) p q| ≤ 1 + ∑ j : Fin n, |g j|) ∧
    (∀ q, ∑ p, |(rowShearMat g) p q| ≤ 1 + ∑ j : Fin n, |g j|) := by
  have hsum_nn : 0 ≤ ∑ j : Fin n, |g j| := Finset.sum_nonneg fun j _ => abs_nonneg _
  constructor
  · intro p
    simp only [Fintype.sum_sum_type, Fintype.sum_unique, rowShearMat, Matrix.of_apply]
    cases p with
    | inl i =>
      rw [Finset.sum_eq_single i]
      · simp [hsum_nn]
      · intro k _ hki
        have : ¬ i = k := fun h => hki h.symm
        simp [this]
      · intro hi; exact (hi (Finset.mem_univ i)).elim
    | inr u => simp [add_comm]
  · intro q
    simp only [Fintype.sum_sum_type, Fintype.sum_unique, rowShearMat, Matrix.of_apply]
    cases q with
    | inl j =>
      rw [Finset.sum_eq_single j]
      · have hle : |g j| ≤ ∑ k : Fin n, |g k| :=
          Finset.single_le_sum (fun k _ => abs_nonneg (g k)) (Finset.mem_univ j)
        simp only [↓reduceIte, abs_one]
        linarith
      · intro k _ hkj
        simp [hkj]
      · intro hj; exact (hj (Finset.mem_univ j)).elim
    | inr v => simp [hsum_nn]

/-- Exact `ℓ¹` and `ℓ∞` vector-action operator norm bounds for `rowShearMat g` and its dual
transpose `(rowShearMat (-g))ᵀ`. -/
theorem rowShearMat_and_dual_opNorm_le {n : ℕ} (g : Fin n → ℝ) :
    (∀ v : Fin n ⊕ Unit → ℝ,
      ∑ p, |(rowShearMat g).mulVec v p| ≤ (1 + ∑ j : Fin n, |g j|) * ∑ q, |v q|) ∧
    (∀ v : Fin n ⊕ Unit → ℝ, ∀ M : ℝ, (∀ q, |v q| ≤ M) →
      ∀ p, |(rowShearMat g).mulVec v p| ≤ (1 + ∑ j : Fin n, |g j|) * M) ∧
    (∀ ξ : Fin n ⊕ Unit → ℝ,
      ∑ p, |((rowShearMat (-g)).transpose).mulVec ξ p| ≤ (1 + ∑ j : Fin n, |g j|) * ∑ q, |ξ q|) ∧
    (∀ ξ : Fin n ⊕ Unit → ℝ, ∀ M : ℝ, (∀ q, |ξ q| ≤ M) →
      ∀ p, |((rowShearMat (-g)).transpose).mulVec ξ p| ≤ (1 + ∑ j : Fin n, |g j|) * M) := by
  have hrc := rowShearMat_row_col_sum_le g
  have hrc_neg : (∀ p, ∑ q, |((rowShearMat (-g)).transpose) p q| ≤ 1 + ∑ j : Fin n, |g j|) ∧
      (∀ q, ∑ p, |((rowShearMat (-g)).transpose) p q| ≤ 1 + ∑ j : Fin n, |g j|) := by
    have habs : (∑ j : Fin n, |(-g) j|) = ∑ j : Fin n, |g j| := by
      refine Finset.sum_congr rfl fun j _ => abs_neg (g j)
    have h := rowShearMat_row_col_sum_le (-g)
    rw [habs] at h
    exact ⟨fun p => h.2 p, fun q => h.1 q⟩
  have hL1 : ∀ (A : Matrix (Fin n ⊕ Unit) (Fin n ⊕ Unit) ℝ) (C : ℝ),
      (∀ q, ∑ p, |A p q| ≤ C) →
      ∀ v : Fin n ⊕ Unit → ℝ, ∑ p, |A.mulVec v p| ≤ C * ∑ q, |v q| := by
    intro A C hC v
    calc ∑ p, |A.mulVec v p|
        ≤ ∑ p, ∑ q, |A p q| * |v q| := by
          refine Finset.sum_le_sum fun p _ => ?_
          simpa [Matrix.mulVec, dotProduct, abs_mul] using
            Finset.abs_sum_le_sum_abs (fun q => A p q * v q) Finset.univ
      _ = ∑ q, (∑ p, |A p q|) * |v q| := by
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun q _ => (Finset.sum_mul _ _ _).symm
      _ ≤ ∑ q, C * |v q| := Finset.sum_le_sum fun q _ =>
          mul_le_mul_of_nonneg_right (hC q) (abs_nonneg _)
      _ = C * ∑ q, |v q| := (Finset.mul_sum _ _ _).symm
  have hLInf : ∀ (A : Matrix (Fin n ⊕ Unit) (Fin n ⊕ Unit) ℝ) (C : ℝ),
      (∀ p, ∑ q, |A p q| ≤ C) →
      ∀ (v : Fin n ⊕ Unit → ℝ) (M : ℝ), (∀ q, |v q| ≤ M) →
      ∀ p, |A.mulVec v p| ≤ C * M := by
    intro A C hC v M hM p
    have hM_nn : 0 ≤ M := le_trans (abs_nonneg (v (Sum.inr ()))) (hM (Sum.inr ()))
    calc |A.mulVec v p|
        ≤ ∑ q, |A p q| * |v q| := by
          simpa [Matrix.mulVec, dotProduct, abs_mul] using
            Finset.abs_sum_le_sum_abs (fun q => A p q * v q) Finset.univ
      _ ≤ ∑ q, |A p q| * M := Finset.sum_le_sum fun q _ =>
          mul_le_mul_of_nonneg_left (hM q) (abs_nonneg _)
      _ = (∑ q, |A p q|) * M := (Finset.sum_mul _ _ _).symm
      _ ≤ C * M := mul_le_mul_of_nonneg_right (hC p) hM_nn
  exact ⟨hL1 _ _ hrc.2, hLInf _ _ hrc.1, hL1 _ _ hrc_neg.2, hLInf _ _ hrc_neg.1⟩

/-- Weight-shifted conjugated row norm bound: for any `s_w : ℕ` and `f : Fin n → ℝ`,
`1 + ∑ j, |2^{-s_w} f_j| = 1 + 2^{-s_w} ∑ j, |f_j| ≤ 1 + ∑ j, |f_j|`, controlling the conjugated
shear, its inverse, and its dual inverse-transpose simultaneously. -/
theorem weightShift_rowShear_norm_le {n : ℕ} (s_w : ℕ) (f : Fin n → ℝ) :
    let g : Fin n → ℝ := fun j => ((2 : ℝ) ^ s_w)⁻¹ * f j
    1 + ∑ j : Fin n, |g j| = 1 + ((2 : ℝ) ^ s_w)⁻¹ * ∑ j : Fin n, |f j| ∧
    1 + ((2 : ℝ) ^ s_w)⁻¹ * ∑ j : Fin n, |f j| ≤ 1 + ∑ j : Fin n, |f j| ∧
    (∀ p, ∑ q, |(weightShiftDiag n s_w * rowShearMat f * weightShiftDiagInv n s_w) p q| ≤
      1 + ((2 : ℝ) ^ s_w)⁻¹ * ∑ j : Fin n, |f j|) ∧
    (∀ p, ∑ q, |(weightShiftDiag n s_w * rowShearMat (-f) * weightShiftDiagInv n s_w) p q| ≤
      1 + ((2 : ℝ) ^ s_w)⁻¹ * ∑ j : Fin n, |f j|) ∧
    (∀ p, ∑ q, |(weightShiftDiagInv n s_w * (rowShearMat (-f)).transpose * weightShiftDiag n s_w) p q| ≤
      1 + ((2 : ℝ) ^ s_w)⁻¹ * ∑ j : Fin n, |f j|) := by
  intro g
  have hinv_pos : 0 < ((2 : ℝ) ^ s_w)⁻¹ := inv_pos.mpr (pow_pos two_pos s_w)
  have hinv_le1 : ((2 : ℝ) ^ s_w)⁻¹ ≤ 1 := by
    have hge1 : (1 : ℝ) ≤ (2 : ℝ) ^ s_w := one_le_pow₀ (by norm_num)
    exact inv_le_one_of_one_le₀ hge1
  have hsum_nn : 0 ≤ ∑ j : Fin n, |f j| := Finset.sum_nonneg fun j _ => abs_nonneg _
  have heq : 1 + ∑ j : Fin n, |g j| = 1 + ((2 : ℝ) ^ s_w)⁻¹ * ∑ j : Fin n, |f j| := by
    dsimp only [g]
    have : ∑ j : Fin n, |((2 : ℝ) ^ s_w)⁻¹ * f j| = ((2 : ℝ) ^ s_w)⁻¹ * ∑ j : Fin n, |f j| := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => by rw [abs_mul, abs_of_pos hinv_pos]
    rw [this]
  have hle : 1 + ((2 : ℝ) ^ s_w)⁻¹ * ∑ j : Fin n, |f j| ≤ 1 + ∑ j : Fin n, |f j| := by
    have hm : ((2 : ℝ) ^ s_w)⁻¹ * ∑ j : Fin n, |f j| ≤ 1 * ∑ j : Fin n, |f j| :=
      mul_le_mul_of_nonneg_right hinv_le1 hsum_nn
    linarith
  have hrc := rowShearMat_row_col_sum_le g
  have hrc_neg := rowShearMat_row_col_sum_le (-g)
  have habs_neg : (∑ j : Fin n, |(-g) j|) = ∑ j : Fin n, |g j| :=
    Finset.sum_congr rfl fun j _ => abs_neg (g j)
  refine ⟨heq, hle, ?_, ?_, ?_⟩
  · intro p
    rw [weightShiftDiag_conj_rowShearMat, ← heq]
    exact hrc.1 p
  · intro p
    have hfun_neg : (fun j => ((2 : ℝ) ^ s_w)⁻¹ * (-f) j) = -g := by
      funext j; simp [g]
    rw [weightShiftDiag_conj_rowShearMat, hfun_neg, ← heq, ← habs_neg]
    exact hrc_neg.1 p
  · intro p
    rw [weightShiftDiag_dual_conj_rowShearMat, ← heq, ← habs_neg]
    exact hrc_neg.2 p

/-- **Subpower Temperedness of Weight-Shifted Row Shears (M §9.2a/d):**
For any `kSeq m → ∞`, any sequence of weight-shift exponents `sSeq m : ℕ`, and any subpower
integral row sequence `fSeq m : Fin n → ℤ`, the conjugated shear `D_m S(f_m) D_m⁻¹`, its inverse
`D_m S(-f_m) D_m⁻¹`, and its dual inverse-transpose `D_m⁻¹ (S(f_m)⁻¹)ᵀ D_m` are ALL tempered:
for every `δ > 0`, eventually their row-sum and column-sum operator norms are `≤ (kSeq m) ^ δ`. -/
theorem weightShift_rowShear_tempered {n : ℕ}
    {kSeq : ℕ → ℝ} (hkSeq_tendsto : ∀ M : ℝ, ∃ m₀ : ℕ, ∀ m : ℕ, m₀ ≤ m → M ≤ kSeq m)
    (sSeq : ℕ → ℕ)
    {fSeq : ℕ → Fin n → ℤ}
    (hf_subpower : ∀ δ : ℝ, 0 < δ →
      ∃ m₀ : ℕ, ∀ m : ℕ, m₀ ≤ m → (∑ i : Fin n, (fSeq m i).natAbs : ℝ) ≤ (kSeq m) ^ δ) :
    ∀ δ : ℝ, 0 < δ → ∃ m₀ : ℕ, ∀ m : ℕ, m₀ ≤ m →
      let fR : Fin n → ℝ := fun j => (fSeq m j : ℝ)
      let M_fwd := weightShiftDiag n (sSeq m) * rowShearMat fR * weightShiftDiagInv n (sSeq m)
      let M_inv := weightShiftDiag n (sSeq m) * rowShearMat (-fR) * weightShiftDiagInv n (sSeq m)
      let M_dual := weightShiftDiagInv n (sSeq m) * (rowShearMat (-fR)).transpose * weightShiftDiag n (sSeq m)
      1 + ((2 : ℝ) ^ sSeq m)⁻¹ * ∑ j : Fin n, |fR j| ≤ (kSeq m) ^ δ ∧
      (∀ p, ∑ q, |M_fwd p q| ≤ (kSeq m) ^ δ) ∧
      (∀ p, ∑ q, |M_inv p q| ≤ (kSeq m) ^ δ) ∧
      (∀ p, ∑ q, |M_dual p q| ≤ (kSeq m) ^ δ) := by
  intro δ hδ
  have hδ2 : 0 < δ / 2 := half_pos hδ
  rcases hf_subpower (δ / 2) hδ2 with ⟨m₁, hm₁⟩
  rcases hkSeq_tendsto (max 2 ((2 : ℝ) ^ (2 / δ))) with ⟨m₂, hm₂⟩
  refine ⟨max m₁ m₂, fun m hm => ?_⟩
  have hm_1 : m₁ ≤ m := le_trans (le_max_left _ _) hm
  have hm_2 : m₂ ≤ m := le_trans (le_max_right _ _) hm
  have hk_ge2 : (2 : ℝ) ≤ kSeq m := le_trans (le_max_left _ _) (hm₂ m hm_2)
  have hk_ge1 : (1 : ℝ) ≤ kSeq m := by linarith
  have hk_pos : 0 < kSeq m := by linarith
  have hk_pow_ge2 : (2 : ℝ) ≤ (kSeq m) ^ (δ / 2) := by
    have hbase : (2 : ℝ) ^ (2 / δ) ≤ kSeq m := le_trans (le_max_right _ _) (hm₂ m hm_2)
    have hrpow := Real.rpow_le_rpow (Real.rpow_nonneg (by norm_num) _) hbase hδ2.le
    rw [← Real.rpow_mul (by norm_num)] at hrpow
    have hexp : (2 / δ) * (δ / 2) = 1 := by field_simp [hδ.ne']
    rwa [hexp, Real.rpow_one] at hrpow
  have hk_pow_ge1 : (1 : ℝ) ≤ (kSeq m) ^ (δ / 2) := Real.one_le_rpow hk_ge1 hδ2.le
  let fR : Fin n → ℝ := fun j => (fSeq m j : ℝ)
  have hsum_eq : ∑ j : Fin n, |fR j| = (∑ j : Fin n, (fSeq m j).natAbs : ℝ) := by
    refine Finset.sum_congr rfl fun j _ => ?_
    dsimp only [fR]
    rw [← Int.cast_abs, Int.abs_eq_natAbs, Int.cast_natCast]
  have hbd := weightShift_rowShear_norm_le (sSeq m) fR
  have h1_plus : 1 + ∑ j : Fin n, |fR j| ≤ (kSeq m) ^ δ := by
    have hsub := hm₁ m hm_1
    rw [← hsum_eq] at hsub
    have hmul : (kSeq m) ^ (δ / 2) * (kSeq m) ^ (δ / 2) = (kSeq m) ^ δ := by
      rw [← Real.rpow_add hk_pos]; ring_nf
    nlinarith
  have htop : 1 + ((2 : ℝ) ^ sSeq m)⁻¹ * ∑ j : Fin n, |fR j| ≤ (kSeq m) ^ δ :=
    hbd.2.1.trans h1_plus
  refine ⟨htop, fun p => (hbd.2.2.1 p).trans htop, fun p => (hbd.2.2.2.1 p).trans htop,
    fun p => (hbd.2.2.2.2 p).trans htop⟩

/-! ##### Finite Row-Shear Automorphism Invertibility & Pushforward-Invariance Arrows -/

/-- Exact two-sided inverse identity for `rowShearSeqHom`:
`rowShearSeqHom (-v) ∘ rowShearSeqHom v = id` and `rowShearSeqHom v ∘ rowShearSeqHom (-v) = id`. -/
theorem rowShearSeqHom_comp_neg {n : ℕ} {NSeq : ℕ → ℕ} (v : ℕ → Fin n → ℤ) (m : ℕ) :
    (rowShearSeqHom (NSeq := NSeq) (-v) m).comp (rowShearSeqHom (NSeq := NSeq) v m) =
      AddMonoidHom.id ((MixedSubquotSeq.fullSeq (2 * n + 2) NSeq).carrier m) ∧
    (rowShearSeqHom (NSeq := NSeq) v m).comp (rowShearSeqHom (NSeq := NSeq) (-v) m) =
      AddMonoidHom.id ((MixedSubquotSeq.fullSeq (2 * n + 2) NSeq).carrier m) := by
  have hone : ∀ u : ℕ → Fin n → ℤ,
      (rowShearSeqHom (NSeq := NSeq) (-u) m).comp (rowShearSeqHom (NSeq := NSeq) u m) =
        AddMonoidHom.id ((MixedSubquotSeq.fullSeq (2 * n + 2) NSeq).carrier m) := by
    intro u
    apply AddMonoidHom.ext
    intro z
    change rowShearSeqHom (NSeq := NSeq) (-u) m (rowShearSeqHom (NSeq := NSeq) u m z) = z
    dsimp only [rowShearSeqHom, AddMonoidHom.comp_apply, AddMonoidHom.coe_mk, ZeroHom.coe_mk]
    simp only [AddEquiv.coe_toAddMonoidHom, AddEquiv.symm_apply_apply]
    conv_rhs => rw [← (MixedSubquotSeq.fullSeqEquiv (2 * n + 2) NSeq m).apply_symm_apply z]
    congr 1
    generalize (MixedSubquotSeq.fullSeqEquiv (2 * n + 2) NSeq m).symm z = x
    funext k
    by_cases h1 : k.1 = 2 * n
    · simp only [h1, ↓reduceIte, Pi.neg_apply, Int.cast_neg, neg_mul]
      have harg : ∀ i : Fin n,
          (if (⟨i.1, by omega⟩ : Fin (2 * n + 2)).1 = 2 * n then
            x ⟨i.1, by omega⟩ + ∑ j : Fin n, (u m j : ZMod (NSeq m)) * x ⟨j.1, by omega⟩
           else if (⟨i.1, by omega⟩ : Fin (2 * n + 2)).1 = 2 * n + 1 then
            x ⟨i.1, by omega⟩ + ∑ j : Fin n, (u m j : ZMod (NSeq m)) * x ⟨n + j.1, by omega⟩
           else x ⟨i.1, by omega⟩) = x ⟨i.1, by omega⟩ := by
        intro i
        have hi1 : i.1 ≠ 2 * n := by have := i.2; omega
        have hi2 : i.1 ≠ 2 * n + 1 := by have := i.2; omega
        simp [hi1, hi2]
      have hsum : (∑ i : Fin n, -((u m i : ZMod (NSeq m)) *
          (if (⟨i.1, by omega⟩ : Fin (2 * n + 2)).1 = 2 * n then
            x ⟨i.1, by omega⟩ + ∑ j : Fin n, (u m j : ZMod (NSeq m)) * x ⟨j.1, by omega⟩
           else if (⟨i.1, by omega⟩ : Fin (2 * n + 2)).1 = 2 * n + 1 then
            x ⟨i.1, by omega⟩ + ∑ j : Fin n, (u m j : ZMod (NSeq m)) * x ⟨n + j.1, by omega⟩
           else x ⟨i.1, by omega⟩))) =
          -(∑ i : Fin n, (u m i : ZMod (NSeq m)) * x ⟨i.1, by omega⟩) := by
        rw [Finset.sum_neg_distrib]
        congr 1
        refine Finset.sum_congr rfl fun i _ => by rw [harg i]
      rw [hsum, add_neg_cancel_right]
    · by_cases h2 : k.1 = 2 * n + 1
      · have hne : 2 * n + 1 ≠ 2 * n := by omega
        simp only [h2, hne, ↓reduceIte, Pi.neg_apply, Int.cast_neg, neg_mul]
        have harg : ∀ i : Fin n,
            (if (⟨n + i.1, by omega⟩ : Fin (2 * n + 2)).1 = 2 * n then
              x ⟨n + i.1, by omega⟩ + ∑ j : Fin n, (u m j : ZMod (NSeq m)) * x ⟨j.1, by omega⟩
             else if (⟨n + i.1, by omega⟩ : Fin (2 * n + 2)).1 = 2 * n + 1 then
              x ⟨n + i.1, by omega⟩ + ∑ j : Fin n, (u m j : ZMod (NSeq m)) * x ⟨n + j.1, by omega⟩
             else x ⟨n + i.1, by omega⟩) = x ⟨n + i.1, by omega⟩ := by
          intro i
          have hi1 : n + i.1 ≠ 2 * n := by have := i.2; omega
          have hi2 : n + i.1 ≠ 2 * n + 1 := by have := i.2; omega
          simp [hi1, hi2]
        have hsum : (∑ i : Fin n, -((u m i : ZMod (NSeq m)) *
            (if (⟨n + i.1, by omega⟩ : Fin (2 * n + 2)).1 = 2 * n then
              x ⟨n + i.1, by omega⟩ + ∑ j : Fin n, (u m j : ZMod (NSeq m)) * x ⟨j.1, by omega⟩
             else if (⟨n + i.1, by omega⟩ : Fin (2 * n + 2)).1 = 2 * n + 1 then
              x ⟨n + i.1, by omega⟩ + ∑ j : Fin n, (u m j : ZMod (NSeq m)) * x ⟨n + j.1, by omega⟩
             else x ⟨n + i.1, by omega⟩))) =
            -(∑ i : Fin n, (u m i : ZMod (NSeq m)) * x ⟨n + i.1, by omega⟩) := by
          rw [Finset.sum_neg_distrib]
          congr 1
          refine Finset.sum_congr rfl fun i _ => by rw [harg i]
        rw [hsum, add_neg_cancel_right]
      · simp [h1, h2]
  exact ⟨hone v, by simpa using hone (-v)⟩

/-- `rowShearSeqHom v m` is bijective (both surjective and injective) at every scale `m`. -/
theorem rowShearSeqHom_bijective {n : ℕ} {NSeq : ℕ → ℕ} (v : ℕ → Fin n → ℤ) (m : ℕ) :
    Function.Bijective (rowShearSeqHom (NSeq := NSeq) v m) := by
  have h := rowShearSeqHom_comp_neg (NSeq := NSeq) v m
  refine ⟨Function.LeftInverse.injective (g := rowShearSeqHom (NSeq := NSeq) (-v) m)
      (fun x => DFunLike.congr_fun h.1 x),
    Function.RightInverse.surjective (g := rowShearSeqHom (NSeq := NSeq) (-v) m)
      (fun x => DFunLike.congr_fun h.2 x)⟩

/-- Realized `rowShearSeqHom v` is both surjective and injective in `W`, with two-sided inverse
`real.realHom (rowShearSeqHom (-v))`. -/
theorem realHom_rowShearSeqHom_iso {W : WireOrderSystem} {kSeq : ℕ → ℝ} {NSeq : ℕ → ℕ} {n : ℕ}
    (real : FiniteWireSeqRealization W kSeq NSeq) (v : ℕ → Fin n → ℤ) :
    W.IsSurj (real.realHom (rowShearSeqHom (NSeq := NSeq) v)) ∧
    W.IsInj (real.realHom (rowShearSeqHom (NSeq := NSeq) v)) ∧
    W.compHom (real.realHom (rowShearSeqHom (NSeq := NSeq) (-v)))
      (real.realHom (rowShearSeqHom (NSeq := NSeq) v)) =
      W.idHom (real.realObj (MixedSubquotSeq.fullSeq (2 * n + 2) NSeq)) ∧
    W.compHom (real.realHom (rowShearSeqHom (NSeq := NSeq) v))
      (real.realHom (rowShearSeqHom (NSeq := NSeq) (-v))) =
      W.idHom (real.realObj (MixedSubquotSeq.fullSeq (2 * n + 2) NSeq)) := by
  refine ⟨real.realHom_surj _ ⟨0, fun m _ => (rowShearSeqHom_bijective v m).2⟩,
    real.realHom_inj _ ⟨0, fun m _ => (rowShearSeqHom_bijective v m).1⟩, ?_, ?_⟩
  · rw [← real.realHom_comp, ← real.realHom_id]
    exact real.realHom_eventual_eq _ _ ⟨0, fun m _ => (rowShearSeqHom_comp_neg v m).1⟩
  · rw [← real.realHom_comp, ← real.realHom_id]
    exact real.realHom_eventual_eq _ _ ⟨0, fun m _ => (rowShearSeqHom_comp_neg v m).2⟩

/-- **Automorphism Pushforward-Invariance Characterization (`Arrow ↔ pushforward = id`):**
For ANY row sequence `v`, the limiting self-arrow `W.Arrow (real.realHom (rowShearSeqHom v)) X X`
holds IF AND ONLY IF `W.pushforward (real.realHom (rowShearSeqHom v)) X = X`! -/
theorem arrow_rowShearSeqHom_iff_pushforward_eq
    {W : WireOrderSystem} {kSeq : ℕ → ℝ} {NSeq : ℕ → ℕ} {n : ℕ}
    (real : FiniteWireSeqRealization W kSeq NSeq) (v : ℕ → Fin n → ℤ)
    (X : W.State (real.realObj (MixedSubquotSeq.fullSeq (2 * n + 2) NSeq))) :
    W.Arrow (real.realHom (rowShearSeqHom (NSeq := NSeq) v)) X X ↔
      W.pushforward (real.realHom (rowShearSeqHom (NSeq := NSeq) v)) X = X := by
  have hiso := realHom_rowShearSeqHom_iso real v
  have hiso_neg := realHom_rowShearSeqHom_iso real (-v)
  have hid : W.IsSurj (W.idHom (real.realObj (MixedSubquotSeq.fullSeq (2 * n + 2) NSeq))) := by
    rw [← real.realHom_id]
    exact real.realHom_surj _ ⟨0, fun _ _ => Function.surjective_id⟩
  constructor
  · intro harr
    have hle : W.le (W.pushforward (real.realHom (rowShearSeqHom v)) X) X :=
      (W.arrow_iff_pushforward_le _ hiso.1 X X).mp harr
    have hsize : W.size (W.pushforward (real.realHom (rowShearSeqHom v)) X) = W.size X :=
      wire_pushforward_iso_size W _ _ hiso.1 hiso_neg.1 hid hiso.2.2.1 X
    exact W.eq_of_le_of_size_eq hle hsize
  · intro hinv
    refine (W.arrow_iff_pushforward_le _ hiso.1 X X).mpr ?_
    rw [hinv]
    exact W.le_refl X

/-- **Self-Arrow from Full-Band Constant-Assignment Invariance + Mixed Equivariance (M §9.2a/d):**
If a full-band direct-sum state `X_full` is invariant under the shear automorphism `fullAct` and
mixed restriction `ρ_sum` is equivariant (`ρ_sum (fullAct X_full) = pushforward (rowShear v) (ρ_sum X_full)`),
then `W.Arrow (real.realHom (rowShearSeqHom v)) (ρ_sum X_full) (ρ_sum X_full)`. -/
theorem arrow_rowShearSeqHom_of_mixed_equivariance
    {W : WireOrderSystem} {kSeq : ℕ → ℝ} {NSeq : ℕ → ℕ} {n : ℕ}
    (real : FiniteWireSeqRealization W kSeq NSeq) (v : ℕ → Fin n → ℤ)
    {FullSum : Type*}
    (ρ_sum : FullSum → W.State (real.realObj (MixedSubquotSeq.fullSeq (2 * n + 2) NSeq)))
    (fullAct : FullSum → FullSum) (X_full : FullSum)
    (hfull_inv : fullAct X_full = X_full)
    (hequiv : W.pushforward (real.realHom (rowShearSeqHom (NSeq := NSeq) v)) (ρ_sum X_full) =
      ρ_sum (fullAct X_full)) :
    W.Arrow (real.realHom (rowShearSeqHom (NSeq := NSeq) v)) (ρ_sum X_full) (ρ_sum X_full) := by
  refine (arrow_rowShearSeqHom_iff_pushforward_eq real v (ρ_sum X_full)).mpr ?_
  rw [hequiv, hfull_inv]

/-! ##### Direct-Sum Biproduct Maps & Product-State Compatibility (`hrowInl_arrow`, `hrowProj_arrow`) -/

/-- Concrete direct-sum first projection `fullSeq (2 * n + 2) NSeq →+ fullSeq (2 * n) NSeq`
sending `(x, y) ↦ x`. -/
noncomputable def rowFstSeqHom {n : ℕ} {NSeq : ℕ → ℕ} (m : ℕ) :
    (MixedSubquotSeq.fullSeq (2 * n + 2) NSeq).carrier m →+
      (MixedSubquotSeq.fullSeq (2 * n) NSeq).carrier m :=
  ((MixedSubquotSeq.fullSeqEquiv (2 * n) NSeq m).toAddMonoidHom.comp
    { toFun := fun z i => z ⟨i.1, by omega⟩
      map_zero' := by funext i; rfl
      map_add' := fun u v => by funext i; rfl }).comp
    (MixedSubquotSeq.fullSeqEquiv (2 * n + 2) NSeq m).symm.toAddMonoidHom

/-- Concrete direct-sum second injection `fullSeq 2 NSeq →+ fullSeq (2 * n + 2) NSeq`
sending `y ↦ (0, y)`. -/
noncomputable def rowInrSeqHom {n : ℕ} {NSeq : ℕ → ℕ} (m : ℕ) :
    (MixedSubquotSeq.fullSeq 2 NSeq).carrier m →+
      (MixedSubquotSeq.fullSeq (2 * n + 2) NSeq).carrier m :=
  ((MixedSubquotSeq.fullSeqEquiv (2 * n + 2) NSeq m).toAddMonoidHom.comp
    { toFun := fun y k => if h : k.1 < 2 * n then 0 else y ⟨k.1 - 2 * n, by omega⟩
      map_zero' := by funext k; by_cases hk : k.1 < 2 * n <;> simp [hk]
      map_add' := fun u v => by funext k; by_cases hk : k.1 < 2 * n <;> simp [hk] }).comp
    (MixedSubquotSeq.fullSeqEquiv 2 NSeq m).symm.toAddMonoidHom

/-- Concrete biproduct identities on `fullSeq (2 * n) ⊕ fullSeq 2 ≃ fullSeq (2 * n + 2)`. -/
theorem row_biproduct_identities {n : ℕ} {NSeq : ℕ → ℕ} (m : ℕ) :
    (rowFstSeqHom (n := n) (NSeq := NSeq) m).comp (rowInlSeqHom (n := n) (NSeq := NSeq) m) =
      AddMonoidHom.id _ ∧
    (rowProjSeqHom (n := n) (NSeq := NSeq) m).comp (rowInrSeqHom (n := n) (NSeq := NSeq) m) =
      AddMonoidHom.id _ ∧
    (rowProjSeqHom (n := n) (NSeq := NSeq) m).comp (rowInlSeqHom (n := n) (NSeq := NSeq) m) = 0 ∧
    (rowFstSeqHom (n := n) (NSeq := NSeq) m).comp (rowInrSeqHom (n := n) (NSeq := NSeq) m) = 0 ∧
    Function.Injective (rowInlSeqHom (n := n) (NSeq := NSeq) m) ∧
    Function.Surjective (rowFstSeqHom (n := n) (NSeq := NSeq) m) ∧
    Function.Injective (rowInrSeqHom (n := n) (NSeq := NSeq) m) ∧
    Function.Surjective (rowProjSeqHom (n := n) (NSeq := NSeq) m) := by
  have h1 : (rowFstSeqHom (n := n) (NSeq := NSeq) m).comp (rowInlSeqHom (n := n) (NSeq := NSeq) m) =
      AddMonoidHom.id _ := by
    apply AddMonoidHom.ext; intro z
    dsimp only [rowFstSeqHom, rowInlSeqHom, AddMonoidHom.comp_apply, AddMonoidHom.coe_mk,
      ZeroHom.coe_mk, AddMonoidHom.id_apply]
    simp only [AddEquiv.coe_toAddMonoidHom, AddEquiv.symm_apply_apply]
    conv_rhs => rw [← (MixedSubquotSeq.fullSeqEquiv (2 * n) NSeq m).apply_symm_apply z]
    congr 1; funext i; simp [i.2]
  have h2 : (rowProjSeqHom (n := n) (NSeq := NSeq) m).comp (rowInrSeqHom (n := n) (NSeq := NSeq) m) =
      AddMonoidHom.id _ := by
    apply AddMonoidHom.ext; intro z
    dsimp only [rowProjSeqHom, rowInrSeqHom, AddMonoidHom.comp_apply, AddMonoidHom.coe_mk,
      ZeroHom.coe_mk, AddMonoidHom.id_apply]
    simp only [AddEquiv.coe_toAddMonoidHom, AddEquiv.symm_apply_apply]
    conv_rhs => rw [← (MixedSubquotSeq.fullSeqEquiv 2 NSeq m).apply_symm_apply z]
    congr 1; funext j
    have hnot : ¬ (2 * n + j.1 < 2 * n) := by omega
    simp [hnot]
  have h3 : (rowProjSeqHom (n := n) (NSeq := NSeq) m).comp (rowInlSeqHom (n := n) (NSeq := NSeq) m) = 0 := by
    apply AddMonoidHom.ext; intro z
    dsimp only [rowProjSeqHom, rowInlSeqHom, AddMonoidHom.comp_apply, AddMonoidHom.coe_mk,
      ZeroHom.coe_mk, AddMonoidHom.zero_apply]
    simp only [AddEquiv.coe_toAddMonoidHom, AddEquiv.symm_apply_apply]
    rw [← map_zero (MixedSubquotSeq.fullSeqEquiv 2 NSeq m)]
    congr 1; funext j
    have hnot : ¬ (2 * n + j.1 < 2 * n) := by omega
    simp [hnot]
  have h4 : (rowFstSeqHom (n := n) (NSeq := NSeq) m).comp (rowInrSeqHom (n := n) (NSeq := NSeq) m) = 0 := by
    apply AddMonoidHom.ext; intro z
    dsimp only [rowFstSeqHom, rowInrSeqHom, AddMonoidHom.comp_apply, AddMonoidHom.coe_mk,
      ZeroHom.coe_mk, AddMonoidHom.zero_apply]
    simp only [AddEquiv.coe_toAddMonoidHom, AddEquiv.symm_apply_apply]
    rw [← map_zero (MixedSubquotSeq.fullSeqEquiv (2 * n) NSeq m)]
    congr 1; funext i; simp [i.2]
  exact ⟨h1, h2, h3, h4,
    Function.LeftInverse.injective (g := rowFstSeqHom (n := n) (NSeq := NSeq) m)
      (fun x => DFunLike.congr_fun h1 x),
    Function.RightInverse.surjective (g := rowInlSeqHom (n := n) (NSeq := NSeq) m)
      (fun x => DFunLike.congr_fun h1 x),
    Function.LeftInverse.injective (g := rowProjSeqHom (n := n) (NSeq := NSeq) m)
      (fun x => DFunLike.congr_fun h2 x),
    Function.RightInverse.surjective (g := rowInrSeqHom (n := n) (NSeq := NSeq) m)
      (fun x => DFunLike.congr_fun h2 x)⟩

/-- Restriction along `rowInlSeqHom` has the exact same limiting size as `kerState (rowProjSeqHom)`. -/
theorem real_restrict_rowInl_size_eq_kerState_rowProj
    {W : WireOrderSystem} {kSeq : ℕ → ℝ} {NSeq : ℕ → ℕ} {n : ℕ}
    (real : FiniteWireSeqRealization W kSeq NSeq)
    (X : W.State (real.realObj (MixedSubquotSeq.fullSeq (2 * n + 2) NSeq))) :
    W.size (W.restrict (real.realHom (rowInlSeqHom (n := n) (NSeq := NSeq))) X) =
      W.size (W.kerState (real.realHom (rowProjSeqHom (n := n) (NSeq := NSeq))) X) := by
  let G := MixedSubquotSeq.fullSeq (2 * n + 2) NSeq
  let p := rowProjSeqHom (n := n) (NSeq := NSeq)
  let inl := rowInlSeqHom (n := n) (NSeq := NSeq)
  let fst := rowFstSeqHom (n := n) (NSeq := NSeq)
  let K := G.kerSub p
  have hp_surj : ∃ m₀ : ℕ, ∀ m, m₀ ≤ m → Function.Surjective (p m) :=
    ⟨0, fun m _ => (row_biproduct_identities (n := n) (NSeq := NSeq) m).2.2.2.2.2.2.2⟩
  have hker_mem : ∀ m (x : Fin (2 * n + 2) → ZMod (NSeq m)),
      x ∈ K m ↔ ∀ j : Fin 2, x ⟨2 * n + j.1, by omega⟩ = 0 := by
    intro m x
    constructor
    · rintro ⟨⟨y, _⟩, hy, rfl⟩ j
      let y' : Fin (2 * n + 2) → ZMod (NSeq m) := y
      have hy' : p m (MixedSubquotSeq.fullSeqEquiv (2 * n + 2) NSeq m y') = 0 := hy
      dsimp only [p, rowProjSeqHom, AddMonoidHom.comp_apply, AddMonoidHom.coe_mk,
        ZeroHom.coe_mk] at hy'
      simp only [AddEquiv.coe_toAddMonoidHom] at hy'
      have hsymm : (MixedSubquotSeq.fullSeqEquiv (2 * n + 2) NSeq m).symm
          (MixedSubquotSeq.fullSeqEquiv (2 * n + 2) NSeq m y') = y' :=
        (MixedSubquotSeq.fullSeqEquiv (2 * n + 2) NSeq m).symm_apply_apply y'
      rw [hsymm] at hy'
      have h0 : (fun r : Fin 2 => y' ⟨2 * n + r.1, by omega⟩) = 0 :=
        (MixedSubquotSeq.fullSeqEquiv 2 NSeq m).injective (hy'.trans (map_zero _).symm)
      exact congrFun h0 j
    · intro hx
      refine ⟨⟨x, trivial⟩, ?_, rfl⟩
      change p m (MixedSubquotSeq.fullSeqEquiv (2 * n + 2) NSeq m x) = 0
      dsimp only [p, rowProjSeqHom, AddMonoidHom.comp_apply, AddMonoidHom.coe_mk, ZeroHom.coe_mk]
      simp only [AddEquiv.coe_toAddMonoidHom, AddEquiv.symm_apply_apply]
      have h0 : (fun r : Fin 2 => x ⟨2 * n + r.1, by have := r.2; omega⟩) = 0 := funext hx
      rw [h0, map_zero]
  let e_to : ∀ m, (MixedSubquotSeq.fullSeq (2 * n) NSeq).carrier m →+ (G.kerSeq p).carrier m :=
    fun m =>
      (QuotientAddGroup.mk' ((G.botSub m).addSubgroupOf (K m))).comp
        ({ toFun := fun z =>
              let v := (MixedSubquotSeq.fullSeqEquiv (2 * n) NSeq m).symm z
              ⟨fun k => if h : k.1 < 2 * n then v ⟨k.1, h⟩ else 0,
               (hker_mem m _).mpr (fun j => by
                 have hnot : ¬ (2 * n + j.1 < 2 * n) := by omega
                 simp [hnot])⟩
           map_zero' := by apply Subtype.ext; funext k; by_cases hk : k.1 < 2 * n <;> simp [hk]
           map_add' := fun a b => by
             apply Subtype.ext; funext k; by_cases hk : k.1 < 2 * n <;> simp [hk] })
  let e_inv : ∀ m, (G.kerSeq p).carrier m →+ (MixedSubquotSeq.fullSeq (2 * n) NSeq).carrier m :=
    fun m => (fst m).comp (G.kerIncl p m)
  have he_inv_to : ∀ m, (e_inv m).comp (e_to m) = AddMonoidHom.id _ := by
    intro m; apply AddMonoidHom.ext; intro z
    dsimp only [e_inv, e_to, fst, rowFstSeqHom, MixedSubquotSeq.kerIncl, MixedSubquotSeq.subIncl,
      AddMonoidHom.comp_apply, AddMonoidHom.coe_mk, ZeroHom.coe_mk, AddMonoidHom.id_apply]
    change (MixedSubquotSeq.fullSeqEquiv (2 * n) NSeq m)
        (fun i => (MixedSubquotSeq.fullSeqEquiv (2 * n + 2) NSeq m).symm
          (QuotientAddGroup.mk' ((⊥ : AddSubgroup _).addSubgroupOf ⊤)
            ⟨fun k => if h : k.1 < 2 * n then (MixedSubquotSeq.fullSeqEquiv (2 * n) NSeq m).symm z ⟨k.1, h⟩ else 0,
             trivial⟩) ⟨i.1, by omega⟩) = z
    have hsymm : (MixedSubquotSeq.fullSeqEquiv (2 * n + 2) NSeq m).symm
        (QuotientAddGroup.mk' ((⊥ : AddSubgroup _).addSubgroupOf ⊤)
          ⟨fun k => if h : k.1 < 2 * n then (MixedSubquotSeq.fullSeqEquiv (2 * n) NSeq m).symm z ⟨k.1, h⟩ else 0,
           trivial⟩) =
        (fun k => if h : k.1 < 2 * n then (MixedSubquotSeq.fullSeqEquiv (2 * n) NSeq m).symm z ⟨k.1, h⟩ else 0) :=
      (MixedSubquotSeq.fullSeqEquiv (2 * n + 2) NSeq m).symm_apply_apply _
    rw [hsymm]
    conv_rhs => rw [← (MixedSubquotSeq.fullSeqEquiv (2 * n) NSeq m).apply_symm_apply z]
    congr 1; funext i; simp [i.2]
  have he_to_inv : ∀ m, (e_to m).comp (e_inv m) = AddMonoidHom.id _ := by
    intro m; apply AddMonoidHom.ext; intro z
    induction z using QuotientAddGroup.induction_on with | H x =>
    let x' : Fin (2 * n + 2) → ZMod (NSeq m) := x.1
    have hx_zero : ∀ j : Fin 2, x' ⟨2 * n + j.1, by omega⟩ = 0 :=
      (hker_mem m x').mp x.2
    have hsymm2 : (MixedSubquotSeq.fullSeqEquiv (2 * n + 2) NSeq m).symm
        (QuotientAddGroup.mk' ((⊥ : AddSubgroup _).addSubgroupOf ⊤) ⟨x', trivial⟩) = x' :=
      (MixedSubquotSeq.fullSeqEquiv (2 * n + 2) NSeq m).symm_apply_apply x'
    change QuotientAddGroup.mk' ((G.botSub m).addSubgroupOf (K m)) _ =
      QuotientAddGroup.mk' ((G.botSub m).addSubgroupOf (K m)) x
    congr 1; apply Subtype.ext; funext (k : Fin (2 * n + 2))
    dsimp only [e_inv, fst, rowFstSeqHom, MixedSubquotSeq.kerIncl, MixedSubquotSeq.subIncl,
      AddMonoidHom.comp_apply, AddMonoidHom.coe_mk, ZeroHom.coe_mk]
    change (if h : k.1 < 2 * n then
        ((MixedSubquotSeq.fullSeqEquiv (2 * n) NSeq m).symm
          ((MixedSubquotSeq.fullSeqEquiv (2 * n) NSeq m)
            (fun i => (MixedSubquotSeq.fullSeqEquiv (2 * n + 2) NSeq m).symm
              (QuotientAddGroup.mk' ((⊥ : AddSubgroup _).addSubgroupOf ⊤) ⟨x', trivial⟩)
              ⟨i.1, by omega⟩))) ⟨k.1, h⟩
      else 0) = x' k
    rw [AddEquiv.symm_apply_apply, hsymm2]
    by_cases hk : k.1 < 2 * n
    · simp only [hk, ↓reduceDIte]
    · simp only [hk, ↓reduceDIte]
      have hk_lt : k.1 < 2 * n + 2 := k.2
      have hidx : (⟨2 * n + (k.1 - 2 * n), by omega⟩ : Fin (2 * n + 2)) = k :=
        Fin.ext (by dsimp; omega)
      have h0 := hx_zero ⟨k.1 - 2 * n, by omega⟩
      rw [hidx] at h0
      exact h0.symm
  have hinl_fac : ∀ m, (G.kerIncl p m).comp (e_to m) = inl m := by
    intro m; apply AddMonoidHom.ext; intro z; rfl
  have hker_fac : ∀ m, (inl m).comp (e_inv m) = G.kerIncl p m := by
    intro m; rw [← hinl_fac m, AddMonoidHom.comp_assoc, he_to_inv m, AddMonoidHom.comp_id]
  let φ := real.realHom e_to
  let ψ := real.realHom e_inv
  have hφ_surj : W.IsSurj φ :=
    real.realHom_surj e_to ⟨0, fun m _ =>
      Function.RightInverse.surjective (g := e_inv m) (fun x => DFunLike.congr_fun (he_to_inv m) x)⟩
  have hψ_surj : W.IsSurj ψ :=
    real.realHom_surj e_inv ⟨0, fun m _ =>
      Function.RightInverse.surjective (g := e_to m) (fun x => DFunLike.congr_fun (he_inv_to m) x)⟩
  have hid_src : W.IsSurj (W.idHom (real.realObj (MixedSubquotSeq.fullSeq (2 * n) NSeq))) := by
    rw [← real.realHom_id]; exact real.realHom_surj _ ⟨0, fun _ _ => Function.surjective_id⟩
  have hid_ker : W.IsSurj (W.idHom (real.realObj (G.kerSeq p))) := by
    rw [← real.realHom_id]; exact real.realHom_surj _ ⟨0, fun _ _ => Function.surjective_id⟩
  have hψφ : W.compHom ψ φ = W.idHom _ := by
    rw [← real.realHom_comp, ← real.realHom_id]
    exact real.realHom_eventual_eq _ _ ⟨0, fun m _ => he_inv_to m⟩
  have hφψ : W.compHom φ ψ = W.idHom _ := by
    rw [← real.realHom_comp, ← real.realHom_id]
    exact real.realHom_eventual_eq _ _ ⟨0, fun m _ => he_to_inv m⟩
  have hiker_φ : W.compHom (real.realHom (G.kerIncl p)) φ = real.realHom inl := by
    rw [← real.realHom_comp]
    exact real.realHom_eventual_eq _ _ ⟨0, fun m _ => hinl_fac m⟩
  have hinl_ψ : W.compHom (real.realHom inl) ψ = real.realHom (G.kerIncl p) := by
    rw [← real.realHom_comp]
    exact real.realHom_eventual_eq _ _ ⟨0, fun m _ => hker_fac m⟩
  have hinl_inj : W.IsInj (real.realHom inl) :=
    real.realHom_inj inl ⟨0, fun m _ => (row_biproduct_identities (n := n) (NSeq := NSeq) m).2.2.2.2.1⟩
  have hiker_inj : W.IsInj (real.realHom (G.kerIncl p)) :=
    real.realHom_inj (G.kerIncl p) ⟨0, fun m _ => G.subIncl_injective _ _ _ m⟩
  set Z_inl := W.restrict (real.realHom inl) X
  set Z_ker := W.restrict (real.realHom (G.kerIncl p)) X
  have hle1 : W.le (W.pushforward φ Z_inl) Z_ker := by
    apply (W.arrow_iff_pushforward_le φ hφ_surj Z_inl Z_ker).mp
    rw [W.arrow_restrict_iff (real.realHom (G.kerIncl p)) hiker_inj, hiker_φ]
    exact W.arrow_restrict_incl (real.realHom inl) hinl_inj X
  have hle2 : W.le (W.pushforward ψ Z_ker) Z_inl := by
    apply (W.arrow_iff_pushforward_le ψ hψ_surj Z_ker Z_inl).mp
    rw [W.arrow_restrict_iff (real.realHom inl) hinl_inj, hinl_ψ]
    exact W.arrow_restrict_incl (real.realHom (G.kerIncl p)) hiker_inj X
  have hsize1 : W.size Z_inl ≤ W.size Z_ker := by
    rw [← wire_pushforward_iso_size W φ ψ hφ_surj hψ_surj hid_src hψφ Z_inl]
    exact W.size_mono hle1
  have hsize2 : W.size Z_ker ≤ W.size Z_inl := by
    rw [← wire_pushforward_iso_size W ψ φ hψ_surj hφ_surj hid_ker hφψ Z_ker]
    exact W.size_mono hle2
  have heq : W.size Z_inl = W.size Z_ker := le_antisymm hsize1 hsize2
  rw [heq]
  have hker_eq := real_restrict_size_eq_of_eventual_eq_sub real p hp_surj K
    (G.bot_le_kerSub p) (G.kerSub_le_top p) ⟨0, fun _ _ => rfl⟩ X
  exact hker_eq

/-- **Derivation of `hrowInl_arrow` & `hrowProj_arrow` from Product-State Compatibility
(M §5.1 on `fullSeq (2n) ⊕ fullSeq 2 ≃ fullSeq (2n + 2)`):**
For ANY state `X` on `fullSeq (2 * n + 2) NSeq` compatible with product marginals `Y, Z`
(`pushforward rowFst X ≤ Y`, `pushforward rowProj X ≤ Z`) and product size additivity
`W.size Y + W.size Z ≤ W.size X`, proves:
1. `W.restrict (real.realHom rowInlSeqHom) X = Y` and `W.Arrow (real.realHom rowInlSeqHom) Y X`,
2. `W.Arrow (real.realHom rowProjSeqHom) X Z` and `W.pushforward (real.realHom rowProjSeqHom) X = Z`,
3. `W.size X = W.size Y + W.size Z`. -/
theorem rowInl_and_rowProj_arrows_of_product_state
    {W : WireOrderSystem} {kSeq : ℕ → ℝ} {NSeq : ℕ → ℕ} {n : ℕ}
    (real : FiniteWireSeqRealization W kSeq NSeq)
    (Y : W.State (real.realObj (MixedSubquotSeq.fullSeq (2 * n) NSeq)))
    (Z : W.State (real.realObj (MixedSubquotSeq.fullSeq 2 NSeq)))
    (X : W.State (real.realObj (MixedSubquotSeq.fullSeq (2 * n + 2) NSeq)))
    (hproj₁ : W.le (W.pushforward (real.realHom (rowFstSeqHom (n := n) (NSeq := NSeq))) X) Y)
    (hproj₂ : W.le (W.pushforward (real.realHom (rowProjSeqHom (n := n) (NSeq := NSeq))) X) Z)
    (hsize_prod : W.size Y + W.size Z ≤ W.size X) :
    W.restrict (real.realHom (rowInlSeqHom (n := n) (NSeq := NSeq))) X = Y ∧
    W.Arrow (real.realHom (rowInlSeqHom (n := n) (NSeq := NSeq))) Y X ∧
    W.Arrow (real.realHom (rowProjSeqHom (n := n) (NSeq := NSeq))) X Z ∧
    W.pushforward (real.realHom (rowProjSeqHom (n := n) (NSeq := NSeq))) X = Z ∧
    W.size X = W.size Y + W.size Z := by
  have hfst_surj : W.IsSurj (real.realHom (rowFstSeqHom (n := n) (NSeq := NSeq))) :=
    real.realHom_surj _ ⟨0, fun m _ => (row_biproduct_identities (n := n) (NSeq := NSeq) m).2.2.2.2.2.1⟩
  have hproj_surj : W.IsSurj (real.realHom (rowProjSeqHom (n := n) (NSeq := NSeq))) :=
    real.realHom_surj _ ⟨0, fun m _ => (row_biproduct_identities (n := n) (NSeq := NSeq) m).2.2.2.2.2.2.2⟩
  have hinl_inj : W.IsInj (real.realHom (rowInlSeqHom (n := n) (NSeq := NSeq))) :=
    real.realHom_inj _ ⟨0, fun m _ => (row_biproduct_identities (n := n) (NSeq := NSeq) m).2.2.2.2.1⟩
  have harrow_fst : W.Arrow (real.realHom (rowFstSeqHom (n := n) (NSeq := NSeq))) X Y :=
    (W.arrow_iff_pushforward_le _ hfst_surj X Y).mpr hproj₁
  have harrow_proj : W.Arrow (real.realHom (rowProjSeqHom (n := n) (NSeq := NSeq))) X Z :=
    (W.arrow_iff_pushforward_le _ hproj_surj X Z).mpr hproj₂
  set K := W.restrict (real.realHom (rowInlSeqHom (n := n) (NSeq := NSeq))) X
  have hK_le_Y : W.le K Y := by
    have hcomp := W.arrow_comp (W.arrow_restrict_incl _ hinl_inj X) harrow_fst
    have hid : W.compHom (real.realHom (rowFstSeqHom (n := n) (NSeq := NSeq)))
        (real.realHom (rowInlSeqHom (n := n) (NSeq := NSeq))) =
        W.idHom (real.realObj (MixedSubquotSeq.fullSeq (2 * n) NSeq)) := by
      rw [← real.realHom_comp, ← real.realHom_id]
      exact real.realHom_eventual_eq _ _ ⟨0, fun m _ => (row_biproduct_identities m).1⟩
    rw [hid] at hcomp
    exact W.le_of_arrow_id hcomp
  have hsize_K_le_Y : W.size K ≤ W.size Y := W.size_mono hK_le_Y
  have hsize_P_le_Z : W.size (W.pushforward (real.realHom (rowProjSeqHom (n := n) (NSeq := NSeq))) X) ≤
      W.size Z := W.size_mono hproj₂
  have hcons := W.size_conservation (real.realHom (rowProjSeqHom (n := n) (NSeq := NSeq))) hproj_surj X
  rw [← real_restrict_rowInl_size_eq_kerState_rowProj real X] at hcons
  have hsize_K_eq_Y : W.size K = W.size Y := by linarith
  have hsize_P_eq_Z : W.size (W.pushforward (real.realHom (rowProjSeqHom (n := n) (NSeq := NSeq))) X) =
      W.size Z := by linarith
  have hK_eq_Y : K = Y := W.eq_of_le_of_size_eq hK_le_Y hsize_K_eq_Y
  have hP_eq_Z : W.pushforward (real.realHom (rowProjSeqHom (n := n) (NSeq := NSeq))) X = Z :=
    W.eq_of_le_of_size_eq hproj₂ hsize_P_eq_Z
  have harrow_inl : W.Arrow (real.realHom (rowInlSeqHom (n := n) (NSeq := NSeq))) Y X := by
    rw [← hK_eq_Y]
    exact W.arrow_restrict_incl _ hinl_inj X
  exact ⟨hK_eq_Y, harrow_inl, harrow_proj, hP_eq_Z, by linarith⟩

/-- Cast-transported wrapper of `rowInl_and_rowProj_arrows_of_product_state` matching arbitrary wire
objects `A, RowTgt` identified with `real.realObj (fullSeq (2 * n))` and `real.realObj (fullSeq 2)`. -/
theorem rowInl_and_rowProj_arrows_of_product_state_cast
    {W : WireOrderSystem} {kSeq : ℕ → ℝ} {NSeq : ℕ → ℕ} {n : ℕ}
    (real : FiniteWireSeqRealization W kSeq NSeq)
    {A RowTgt : W.Obj}
    (hA : A = real.realObj (MixedSubquotSeq.fullSeq (2 * n) NSeq))
    (hRowTgt : RowTgt = real.realObj (MixedSubquotSeq.fullSeq 2 NSeq))
    (Y : W.State A) (Z : W.State RowTgt)
    (X : W.State (real.realObj (MixedSubquotSeq.fullSeq (2 * n + 2) NSeq)))
    (hproj₁ : W.le (W.pushforward (real.realHom (rowFstSeqHom (n := n) (NSeq := NSeq))) X) (hA ▸ Y))
    (hproj₂ : W.le (W.pushforward (real.realHom (rowProjSeqHom (n := n) (NSeq := NSeq))) X) (hRowTgt ▸ Z))
    (hsize_prod : W.size Y + W.size Z ≤ W.size X) :
    W.Arrow (W.castHom hA.symm rfl (real.realHom (rowInlSeqHom (n := n) (NSeq := NSeq)))) Y X ∧
    W.Arrow (W.castHom rfl hRowTgt.symm (real.realHom (rowProjSeqHom (n := n) (NSeq := NSeq)))) X Z := by
  subst hA; subst hRowTgt
  have h := rowInl_and_rowProj_arrows_of_product_state real Y Z X hproj₁ hproj₂ hsize_prod
  exact ⟨h.2.1, h.2.2.1⟩

/-- Alternative `cold_le Z` product-monotonicity route for `rowInl` into `Y × Z`:
if `prodOf Y (W.cold RowTgt)` receives `rowInl` from `Y` and `prodOf` is monotone in the second
factor, then `W.cold_le Z` yields `W.Arrow rowInl Y (prodOf Y Z)`. -/
theorem rowInl_arrow_of_cold_product_le
    {W : WireOrderSystem} {A RowTgt SumObj : W.Obj}
    (rowInl : W.Hom A SumObj)
    (prodOf : W.State A → W.State RowTgt → W.State SumObj)
    (Y : W.State A) (Z : W.State RowTgt)
    (hzero_inl : W.Arrow rowInl Y (prodOf Y (W.cold RowTgt)))
    (hprod_mono_snd : ∀ (U : W.State A) {V₁ V₂ : W.State RowTgt},
      W.le V₁ V₂ → W.le (prodOf U V₁) (prodOf U V₂))
    (hid_comp : W.compHom (W.idHom SumObj) rowInl = rowInl) :
    W.Arrow rowInl Y (prodOf Y Z) := by
  have hle : W.le (prodOf Y (W.cold RowTgt)) (prodOf Y Z) := hprod_mono_snd Y (W.cold_le Z)
  have h := W.arrow_comp hzero_inl (W.arrow_of_le hle)
  rwa [hid_comp] at h

end WeightShiftAndRowActionPart1

/-! #### Part 2: Sharp Convergent-Cut M Thm 5.2(1) → Boundary & Oscillating `limsup` Coldness + `h ≤ R₀` -/

section ConvergentCutBinaryColdnessPart2

/-- `lowBinSub` (from `C97_RowShearAndColdTail`) and `mixedLowBinSub` (from `C97Interfaces`)
are equal subgroups. -/
theorem lowBinSub_eq_mixedLowBinSub (a b u ℓ : ℕ) :
    lowBinSub a b u ℓ = mixedLowBinSub a b u ℓ := by
  ext x; rfl

/-- `fullBinSub` (from `C97_RowShearAndColdTail`) and `mixedFullBinSub` (from `C97Interfaces`)
are equal subgroups. -/
theorem fullBinSub_eq_mixedFullBinSub (a b ℓ : ℕ) :
    fullBinSub a b ℓ = mixedFullBinSub a b ℓ := by
  ext x; rfl

/-- **Monotonicity of `mixedLowBinSub` in the low-digit cut `v ≤ w`:** -/
theorem lowBinSub_mono_of_le {a b v w ℓ : ℕ} (hvw : v ≤ w) :
    mixedLowBinSub a b v ℓ ≤ mixedLowBinSub a b w ℓ := by
  intro x hx
  change (2 ^ (min v a) : ℕ) • x = 0 at hx
  change (2 ^ (min w a) : ℕ) • x = 0
  have hle : min v a ≤ min w a := min_le_min_right a hvw
  have hpow : 2 ^ (min w a) = 2 ^ (min w a - min v a) * 2 ^ (min v a) := by
    rw [← pow_add, Nat.sub_add_cancel hle]
  rw [congrArg (· • x) hpow, mul_smul, hx, smul_zero]

/-- **Exact Relative Quotient Cardinality (`|D(w) / D(v)| = 2 ^ (2 * (min w a - min v a))`):** -/
theorem card_lowBinSub_quot_lowBinSub {a b v w ℓ : ℕ} (hℓ : 0 < ℓ) (hvw : v ≤ w) :
    Nat.card (mixedLowBinSub a b w ℓ ⧸
        (mixedLowBinSub a b v ℓ).addSubgroupOf (mixedLowBinSub a b w ℓ)) =
      2 ^ (2 * (min w a - min v a)) := by
  have hle_sub : mixedLowBinSub a b v ℓ ≤ mixedLowBinSub a b w ℓ := lowBinSub_mono_of_le hvw
  have hle_nat : min v a ≤ min w a := min_le_min_right a hvw
  let H := (mixedLowBinSub a b v ℓ).addSubgroupOf (mixedLowBinSub a b w ℓ)
  have hcard_H : Nat.card H = Nat.card (mixedLowBinSub a b v ℓ) := by
    refine Nat.card_congr
      { toFun := fun x => ⟨x.1.1, x.2⟩
        invFun := fun y => ⟨⟨y.1, hle_sub y.2⟩, y.2⟩
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl }
  have hlag : Nat.card H * H.index = Nat.card (mixedLowBinSub a b w ℓ) :=
    AddSubgroup.card_mul_index H
  have hidx_eq : H.index = Nat.card (mixedLowBinSub a b w ℓ ⧸ H) := rfl
  have hv_card : Nat.card (mixedLowBinSub a b v ℓ) = 2 ^ (2 * min v a) := by
    rw [← lowBinSub_eq_mixedLowBinSub, card_lowBinSub hℓ, ← pow_mul, mul_comm]
  have hw_card : Nat.card (mixedLowBinSub a b w ℓ) = 2 ^ (2 * min w a) := by
    rw [← lowBinSub_eq_mixedLowBinSub, card_lowBinSub hℓ, ← pow_mul, mul_comm]
  rw [hidx_eq, hcard_H, hv_card, hw_card] at hlag
  have hsplit : 2 ^ (2 * min w a) = 2 ^ (2 * min v a) * 2 ^ (2 * (min w a - min v a)) := by
    rw [← pow_add]
    congr 1; omega
  rw [hsplit] at hlag
  exact Nat.eq_of_mul_eq_mul_left (Nat.pow_pos Nat.zero_lt_two) hlag

/-- **Unconditional Monotonicity of Low-Binary Restriction Size (`v ≤ w → F(v) ≤ F(w)`):**
Requires ZERO convergence or rate hypotheses. -/
theorem lowBinSub_size_mono
    {W : WireOrderSystem} {kSeq : ℕ → ℝ}
    (aSeq bSeq vSeq wSeq ℓSeq : ℕ → ℕ) (hvw : ∀ m, vSeq m ≤ wSeq m)
    (real : FiniteWireSeqRealization W kSeq (fun m => 2 ^ (aSeq m + bSeq m) * ℓSeq m))
    (Z : W.State (real.realObj (MixedSubquotSeq.fullSeq 2 (fun m => 2 ^ (aSeq m + bSeq m) * ℓSeq m)))) :
    let G := MixedSubquotSeq.fullSeq 2 (fun m => 2 ^ (aSeq m + bSeq m) * ℓSeq m)
    let Dv := fun m => mixedLowBinSub (aSeq m) (bSeq m) (vSeq m) (ℓSeq m)
    let Dw := fun m => mixedLowBinSub (aSeq m) (bSeq m) (wSeq m) (ℓSeq m)
    W.size (W.restrict (real.realHom (G.subIncl Dv (fun _ => bot_le) (fun _ => le_top))) Z) ≤
      W.size (W.restrict (real.realHom (G.subIncl Dw (fun _ => bot_le) (fun _ => le_top))) Z) := by
  intro G Dv Dw
  have hsub := real_quotient_flag_size_sub real G Dv Dw (fun _ => bot_le)
    (fun m => lowBinSub_mono_of_le (hvw m)) (fun _ => le_top) Z
  have hnn : 0 ≤ W.size (W.restrict (real.realHom
      ((G.quotSeq Dv (fun _ => bot_le) (fun _ => le_top)).subIncl Dw
        (fun m => lowBinSub_mono_of_le (hvw m)) (fun _ => le_top)))
      (W.pushforward (real.realHom (G.quotMk Dv (fun _ => bot_le) (fun _ => le_top))) Z)) := by
    rw [← W.size_cold]
    exact W.size_mono (W.cold_le _)
  linarith [hsub.2.2]

/-- **Sharp Low-Binary Size-Difference Bounds (`0 ≤ F(w) - F(v) ≤ 2 * (β - α)`):**
For `vSeq ≤ wSeq ≤ aSeq` with convergent normalized rates `α, β`, combines
`real_quotient_flag_size_sub`, `card_lowBinSub_quot_lowBinSub`, and `real.realObj_logCard`. -/
theorem lowBinSub_size_diff_bounds
    {W : WireOrderSystem} {kSeq : ℕ → ℝ}
    (aSeq bSeq vSeq wSeq ℓSeq : ℕ → ℕ)
    (hℓ : ∀ m, 0 < ℓSeq m)
    (hvw : ∀ m, vSeq m ≤ wSeq m) (hwa : ∀ m, wSeq m ≤ aSeq m)
    (real : FiniteWireSeqRealization W kSeq (fun m => 2 ^ (aSeq m + bSeq m) * ℓSeq m))
    (Z : W.State (real.realObj (MixedSubquotSeq.fullSeq 2 (fun m => 2 ^ (aSeq m + bSeq m) * ℓSeq m))))
    {α β : ℝ}
    (hv_tendsto : Filter.Tendsto
      (fun m => (vSeq m : ℝ) * Real.log 2 / Real.log (kSeq m)) Filter.atTop (nhds α))
    (hw_tendsto : Filter.Tendsto
      (fun m => (wSeq m : ℝ) * Real.log 2 / Real.log (kSeq m)) Filter.atTop (nhds β)) :
    let G := MixedSubquotSeq.fullSeq 2 (fun m => 2 ^ (aSeq m + bSeq m) * ℓSeq m)
    let Dv := fun m => mixedLowBinSub (aSeq m) (bSeq m) (vSeq m) (ℓSeq m)
    let Dw := fun m => mixedLowBinSub (aSeq m) (bSeq m) (wSeq m) (ℓSeq m)
    let Fv := W.size (W.restrict (real.realHom (G.subIncl Dv (fun _ => bot_le) (fun _ => le_top))) Z)
    let Fw := W.size (W.restrict (real.realHom (G.subIncl Dw (fun _ => bot_le) (fun _ => le_top))) Z)
    0 ≤ Fw - Fv ∧ Fw - Fv ≤ 2 * (β - α) := by
  intro G Dv Dw Fv Fw
  have hsub := real_quotient_flag_size_sub real G Dv Dw (fun _ => bot_le)
    (fun m => lowBinSub_mono_of_le (hvw m)) (fun _ => le_top) Z
  let GmodDv := G.quotSeq Dv (fun _ => bot_le) (fun _ => le_top)
  let Q_seq := GmodDv.subSeq Dw (fun m => lowBinSub_mono_of_le (hvw m)) (fun _ => le_top)
  have hlog_Q : W.logCard (real.realObj Q_seq) = 2 * (β - α) := by
    apply real.realObj_logCard
    have hlim : Filter.Tendsto
        (fun m => 2 * ((wSeq m : ℝ) * Real.log 2 / Real.log (kSeq m) -
          (vSeq m : ℝ) * Real.log 2 / Real.log (kSeq m)))
        Filter.atTop (nhds (2 * (β - α))) :=
      (hw_tendsto.sub hv_tendsto).const_mul 2
    refine hlim.congr fun m => ?_
    have hcard : Nat.card (Q_seq.carrier m) = 2 ^ (2 * (wSeq m - vSeq m)) := by
      have hc := card_lowBinSub_quot_lowBinSub (a := aSeq m) (b := bSeq m) (hℓ m) (hvw m)
      have hva : vSeq m ≤ aSeq m := le_trans (hvw m) (hwa m)
      rwa [min_eq_left (hwa m), min_eq_left hva] at hc
    rw [hcard, Nat.cast_pow, Nat.cast_ofNat, Real.log_pow, Nat.cast_mul, Nat.cast_ofNat,
      Nat.cast_sub (hvw m)]
    ring
  have hnn : 0 ≤ Fw - Fv := by
    rw [hsub.2.2, ← W.size_cold]
    exact W.size_mono (W.cold_le _)
  have hle : Fw - Fv ≤ 2 * (β - α) := by
    rw [hsub.2.2, ← hlog_Q, ← W.size_hot]
    exact W.size_mono (W.le_hot _)
  exact ⟨hnn, hle⟩

/-- Helper: canonical clipped cut `m ↦ min (aSeq m) ⌊t * log₂ (kSeq m)⌋` converges to `t`
whenever `0 ≤ t ≤ B`, `kSeq m → ∞`, and `aSeq m * log 2 / log (kSeq m) → B`. -/
theorem clipped_cut_rate_tendsto
    {kSeq : ℕ → ℝ} (hkSeq_tendsto : ∀ M : ℝ, ∃ m₀ : ℕ, ∀ m : ℕ, m₀ ≤ m → M ≤ kSeq m)
    (aSeq : ℕ → ℕ) {B t : ℝ} (ht_nn : 0 ≤ t) (ht_le : t ≤ B)
    (ha_tendsto : Filter.Tendsto
      (fun m => (aSeq m : ℝ) * Real.log 2 / Real.log (kSeq m)) Filter.atTop (nhds B)) :
    Filter.Tendsto
      (fun m => ((min (aSeq m) (Nat.floor (t * Real.logb 2 (kSeq m))) : ℕ) : ℝ) *
        Real.log 2 / Real.log (kSeq m))
      Filter.atTop (nhds t) := by
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hinv_tendsto : Filter.Tendsto (fun m => Real.log 2 / Real.log (kSeq m))
      Filter.atTop (nhds 0) := by
    rw [Metric.tendsto_atTop]
    intro ε hε
    rcases hkSeq_tendsto (max 2 (Real.exp (Real.log 2 / ε + 1))) with ⟨m₀, hm₀⟩
    refine ⟨m₀, fun m hm => ?_⟩
    have hk_ge2 : 2 ≤ kSeq m := le_trans (le_max_left _ _) (hm₀ m hm)
    have hk_exp : Real.exp (Real.log 2 / ε + 1) ≤ kSeq m := le_trans (le_max_right _ _) (hm₀ m hm)
    have hlog_pos : 0 < Real.log (kSeq m) := Real.log_pos (by linarith)
    have hlog_ge : Real.log 2 / ε + 1 ≤ Real.log (kSeq m) := by
      have := Real.log_le_log (Real.exp_pos _) hk_exp
      rwa [Real.log_exp] at this
    rw [Real.dist_eq, sub_zero, abs_of_pos (div_pos hlog2_pos hlog_pos)]
    rw [div_lt_iff₀ hlog_pos]
    have h1 : Real.log 2 < ε * (Real.log 2 / ε + 1) := by
      rw [mul_add, mul_div_cancel₀ _ hε.ne', mul_one]; linarith
    have h2 : ε * (Real.log 2 / ε + 1) ≤ ε * Real.log (kSeq m) :=
      mul_le_mul_of_nonneg_left hlog_ge hε.le
    linarith
  have hfloor_tendsto : Filter.Tendsto
      (fun m => (Nat.floor (t * Real.logb 2 (kSeq m)) : ℝ) * Real.log 2 / Real.log (kSeq m))
      Filter.atTop (nhds t) := by
    have hlo : Filter.Tendsto (fun m => t - Real.log 2 / Real.log (kSeq m))
        Filter.atTop (nhds t) := by
      simpa using (tendsto_const_nhds (x := t)).sub hinv_tendsto
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlo tendsto_const_nhds ?_ ?_
    · rw [Filter.eventually_atTop]
      rcases hkSeq_tendsto 2 with ⟨m₀, hm₀⟩
      refine ⟨m₀, fun m hm => ?_⟩
      have hk1 : 1 < kSeq m := lt_of_lt_of_le one_lt_two (hm₀ m hm)
      have hlog_pos : 0 < Real.log (kSeq m) := Real.log_pos hk1
      have hgt : t * Real.logb 2 (kSeq m) - 1 < (Nat.floor (t * Real.logb 2 (kSeq m)) : ℝ) := by
        linarith [Nat.lt_floor_add_one (t * Real.logb 2 (kSeq m))]
      have hmul := mul_le_mul_of_nonneg_right hgt.le (div_nonneg hlog2_pos.le hlog_pos.le)
      have hcancel : (t * Real.logb 2 (kSeq m) - 1) * (Real.log 2 / Real.log (kSeq m)) =
          t - Real.log 2 / Real.log (kSeq m) := by
        rw [Real.logb]
        field_simp [hlog2_pos.ne', hlog_pos.ne']
      rw [hcancel] at hmul
      simpa [mul_div_assoc] using hmul
    · rw [Filter.eventually_atTop]
      rcases hkSeq_tendsto 2 with ⟨m₀, hm₀⟩
      refine ⟨m₀, fun m hm => ?_⟩
      have hk1 : 1 < kSeq m := lt_of_lt_of_le one_lt_two (hm₀ m hm)
      have hlog_pos : 0 < Real.log (kSeq m) := Real.log_pos hk1
      have hlogb_nn : 0 ≤ Real.logb 2 (kSeq m) := Real.logb_nonneg one_lt_two hk1.le
      have hle := Nat.floor_le (mul_nonneg ht_nn hlogb_nn)
      have hmul := mul_le_mul_of_nonneg_right hle (div_nonneg hlog2_pos.le hlog_pos.le)
      have hcancel : (t * Real.logb 2 (kSeq m)) * (Real.log 2 / Real.log (kSeq m)) = t := by
        rw [Real.logb]
        field_simp [hlog2_pos.ne', hlog_pos.ne']
      rw [hcancel] at hmul
      simpa [mul_div_assoc] using hmul
  have hmin_tendsto : Filter.Tendsto
      (fun m => min ((aSeq m : ℝ) * Real.log 2 / Real.log (kSeq m))
        ((Nat.floor (t * Real.logb 2 (kSeq m)) : ℝ) * Real.log 2 / Real.log (kSeq m)))
      Filter.atTop (nhds t) := by
    have h := ha_tendsto.min hfloor_tendsto
    rwa [min_eq_right ht_le] at h
  refine hmin_tendsto.congr' ?_
  rw [Filter.EventuallyEq, Filter.eventually_atTop]
  rcases hkSeq_tendsto 2 with ⟨m₀, hm₀⟩
  refine ⟨m₀, fun m hm => ?_⟩
  have hk1 : 1 < kSeq m := lt_of_lt_of_le one_lt_two (hm₀ m hm)
  have hfac_nn : 0 ≤ Real.log 2 / Real.log (kSeq m) :=
    div_nonneg hlog2_pos.le (Real.log_pos hk1).le
  rw [Nat.cast_min, mul_div_assoc, mul_div_assoc, mul_div_assoc,
    ← min_mul_of_nonneg _ _ hfac_nn]

/-- **Sharp Convergent-Cut M Thm 5.2(1)/(5.3) → Boundary Coldness, Oscillating `limsup` Coldness,
and `h ≤ R₀` Consistency (`v1` lines 1317–1321, M Thm 5.2(1) p. 30):**
Assuming M Thm 5.2(1)/(5.3) ONLY for convergent cuts `vSeq ≤ aSeq` with rate `0 ≤ t < B - R₀`
(plus `a_m log 2 / log k_m → B`, `b_m log 2 / log k_m → C`, `0 ≤ R₀ < B`), proves ALL THREE:
1. **Boundary coldness:** at `vBdry m := min (aSeq m) ⌊(B - R₀) log₂ k_m⌋`,
   `F(vBdry) = 0` and `W.restrict (lowIncl vBdry) Z = W.cold _`,
2. **Oscillating `limsup` coldness:** for ANY `uSeq ≤ aSeq` with
   `limsup (u_m log 2 / log k_m) ≤ B - R₀` (in particular any eventual upper bound `≤ vRate` with
   `vRate ≤ B - R₀`), `F(uSeq) = 0` and `W.restrict (lowIncl uSeq) Z = W.cold _`,
3. **Consistency theorem `h_idx ≤ R₀`** (from `2 C + 2 h_idx ≤ W.logCard (K / D(vBdry)) = 2 (C + R₀)`). -/
theorem cold_low_binary_tail_of_convergent_band_law
    {W : WireOrderSystem} {kSeq : ℕ → ℝ}
    (hkSeq_tendsto : ∀ M : ℝ, ∃ m₀ : ℕ, ∀ m : ℕ, m₀ ≤ m → M ≤ kSeq m)
    (aSeq bSeq ℓSeq : ℕ → ℕ) (hℓ : ∀ m, 0 < ℓSeq m)
    (real : FiniteWireSeqRealization W kSeq (fun m => 2 ^ (aSeq m + bSeq m) * ℓSeq m))
    {B C R₀ h_idx : ℝ} (hR₀_nn : 0 ≤ R₀) (hR₀_lt_B : R₀ < B)
    (ha_tendsto : Filter.Tendsto
      (fun m => (aSeq m : ℝ) * Real.log 2 / Real.log (kSeq m)) Filter.atTop (nhds B))
    (hb_tendsto : Filter.Tendsto
      (fun m => (bSeq m : ℝ) * Real.log 2 / Real.log (kSeq m)) Filter.atTop (nhds C))
    (Z : W.State (real.realObj (MixedSubquotSeq.fullSeq 2 (fun m => 2 ^ (aSeq m + bSeq m) * ℓSeq m))))
    (hband_convergent : ∀ (vSeq : ℕ → ℕ) (t : ℝ),
      0 ≤ t → t < B - R₀ →
      (∀ m, vSeq m ≤ aSeq m) →
      Filter.Tendsto
        (fun m => (vSeq m : ℝ) * Real.log 2 / Real.log (kSeq m)) Filter.atTop (nhds t) →
      let G := MixedSubquotSeq.fullSeq 2 (fun m => 2 ^ (aSeq m + bSeq m) * ℓSeq m)
      let Δ := fun m => mixedLowBinSub (aSeq m) (bSeq m) (vSeq m) (ℓSeq m)
      let K := fun m => mixedFullBinSub (aSeq m) (bSeq m) (ℓSeq m)
      let GmodΔ := G.quotSeq Δ (fun _ => bot_le) (fun _ => le_top)
      W.size (W.restrict
        (real.realHom (GmodΔ.subIncl K (fun _ => mixedLowBinSub_le_fullBinSub _ _ _ _) (fun _ => le_top)))
        (W.pushforward (real.realHom (G.quotMk Δ (fun _ => bot_le) (fun _ => le_top))) Z)) =
      2 * C + 2 * h_idx) :
    let G := MixedSubquotSeq.fullSeq 2 (fun m => 2 ^ (aSeq m + bSeq m) * ℓSeq m)
    let vBdry : ℕ → ℕ := fun m => min (aSeq m) (Nat.floor ((B - R₀) * Real.logb 2 (kSeq m)))
    let lowSeqOf : (ℕ → ℕ) → MixedSubquotSeq (fun m => 2 ^ (aSeq m + bSeq m) * ℓSeq m) :=
      fun uSeq => G.subSeq (fun m => mixedLowBinSub (aSeq m) (bSeq m) (uSeq m) (ℓSeq m))
        (fun _ => bot_le) (fun _ => le_top)
    let lowInclOf : ∀ uSeq : ℕ → ℕ,
        W.Hom (real.realObj (lowSeqOf uSeq)) (real.realObj G) :=
      fun uSeq => real.realHom (G.subIncl (fun m => mixedLowBinSub (aSeq m) (bSeq m) (uSeq m) (ℓSeq m))
        (fun _ => bot_le) (fun _ => le_top))
    (W.size (W.restrict (lowInclOf vBdry) Z) = 0 ∧
     W.restrict (lowInclOf vBdry) Z = W.cold (real.realObj (lowSeqOf vBdry))) ∧
    (∀ uSeq : ℕ → ℕ, (∀ m, uSeq m ≤ aSeq m) →
      (∀ η : ℝ, 0 < η → ∃ m₀ : ℕ, ∀ m : ℕ, m₀ ≤ m →
        (uSeq m : ℝ) * Real.log 2 / Real.log (kSeq m) ≤ B - R₀ + η) →
      W.size (W.restrict (lowInclOf uSeq) Z) = 0 ∧
      W.restrict (lowInclOf uSeq) Z = W.cold (real.realObj (lowSeqOf uSeq))) ∧
    h_idx ≤ R₀ := by
  intro G vBdry lowSeqOf lowInclOf
  let K := fun m => mixedFullBinSub (aSeq m) (bSeq m) (ℓSeq m)
  let K_incl := real.realHom (G.subIncl K (fun _ => bot_le) (fun _ => le_top))
  -- Step 1: `F(0) = 0` and `F_full = 2 * C + 2 * h_idx`
  have hF_zero : W.size (W.restrict (lowInclOf (fun _ => 0)) Z) = 0 := by
    have hlog0 : W.logCard (real.realObj (lowSeqOf (fun _ => 0))) = 0 := by
      apply real.realObj_logCard
      have hcard1 : ∀ m, Nat.card ((lowSeqOf (fun _ => 0)).carrier m) = 1 := by
        intro m
        have hsub : Subsingleton ((lowSeqOf (fun _ => 0)).carrier m) := by
          refine ⟨fun x y => ?_⟩
          induction x using QuotientAddGroup.induction_on with | H x =>
          induction y using QuotientAddGroup.induction_on with | H y =>
          have hx0 : x.1 = 0 := by
            have h := x.2
            change (2 ^ min 0 (aSeq m) : ℕ) • x.1 = 0 at h
            simpa using h
          have hy0 : y.1 = 0 := by
            have h := y.2
            change (2 ^ min 0 (aSeq m) : ℕ) • y.1 = 0 at h
            simpa using h
          exact congrArg _ (Subtype.ext (hx0.trans hy0.symm))
        exact @Nat.card_unique _ ⟨0⟩ hsub
      convert (tendsto_const_nhds (x := (0 : ℝ)) (f := Filter.atTop)) using 1
      funext m; rw [hcard1 m]; simp
    have hle0 : W.size (W.restrict (lowInclOf (fun _ => 0)) Z) ≤ 0 := by
      calc W.size (W.restrict (lowInclOf (fun _ => 0)) Z)
          ≤ W.size (W.hot _) := W.size_mono (W.le_hot _)
        _ = W.logCard _ := W.size_hot _
        _ = 0 := hlog0
    have hge0 : 0 ≤ W.size (W.restrict (lowInclOf (fun _ => 0)) Z) := by
      rw [← W.size_cold]; exact W.size_mono (W.cold_le _)
    exact le_antisymm hle0 hge0
  have hF_full : W.size (W.restrict K_incl Z) = 2 * C + 2 * h_idx := by
    have hsub0 := real_quotient_flag_size_sub real G
      (fun m => mixedLowBinSub (aSeq m) (bSeq m) 0 (ℓSeq m)) K
      (fun _ => bot_le) (fun m => mixedLowBinSub_le_fullBinSub _ _ _ _) (fun _ => le_top) Z
    have hband0 := hband_convergent (fun _ => 0) 0 le_rfl (by linarith) (fun _ => Nat.zero_le _)
      (by convert tendsto_const_nhds (x := (0 : ℝ)) using 1; funext m; simp)
    linarith [hsub0.2.2, hF_zero, hband0]
  -- Step 2: Every convergent cut `vSeq ≤ aSeq` with rate `0 ≤ t < B - R₀` has `F(vSeq) = 0`
  have hF_conv_zero : ∀ (vSeq : ℕ → ℕ) (t : ℝ),
      0 ≤ t → t < B - R₀ → (∀ m, vSeq m ≤ aSeq m) →
      Filter.Tendsto (fun m => (vSeq m : ℝ) * Real.log 2 / Real.log (kSeq m)) Filter.atTop (nhds t) →
      W.size (W.restrict (lowInclOf vSeq) Z) = 0 := by
    intro vSeq t ht_nn ht_lt hv_le hv_tend
    have hsub := real_quotient_flag_size_sub real G
      (fun m => mixedLowBinSub (aSeq m) (bSeq m) (vSeq m) (ℓSeq m)) K
      (fun _ => bot_le) (fun m => mixedLowBinSub_le_fullBinSub _ _ _ _) (fun _ => le_top) Z
    have hband := hband_convergent vSeq t ht_nn ht_lt hv_le hv_tend
    linarith [hsub.2.2, hF_full, hband]
  -- Step 3: Helper squeezing any `wSeq` with `vBdry ≤ wSeq ≤ aSeq` and rate `→ B - R₀` to `F(wSeq) = 0`
  have hF_bdry_dom : ∀ (wSeq : ℕ → ℕ),
      (∀ m, vBdry m ≤ wSeq m) → (∀ m, wSeq m ≤ aSeq m) →
      Filter.Tendsto
        (fun m => (wSeq m : ℝ) * Real.log 2 / Real.log (kSeq m)) Filter.atTop (nhds (B - R₀)) →
      W.size (W.restrict (lowInclOf wSeq) Z) = 0 := by
    intro wSeq hv_le_w hw_le_a hw_tend
    have hnn : 0 ≤ W.size (W.restrict (lowInclOf wSeq) Z) := by
      rw [← W.size_cold]; exact W.size_mono (W.cold_le _)
    apply le_antisymm _ hnn
    apply le_of_forall_pos_le_add
    intro ε hε
    rw [zero_add]
    let t : ℝ := max 0 (B - R₀ - ε / 4)
    have ht_nn : 0 ≤ t := le_max_left _ _
    have ht_lt : t < B - R₀ := max_lt (by linarith) (by linarith)
    have ht_le_B : t ≤ B := by linarith
    let vt : ℕ → ℕ := fun m => min (vBdry m) (Nat.floor (t * Real.logb 2 (kSeq m)))
    have hvt_le_bdry : ∀ m, vt m ≤ vBdry m := fun m => min_le_left _ _
    have hvt_le_w : ∀ m, vt m ≤ wSeq m := fun m => le_trans (hvt_le_bdry m) (hv_le_w m)
    have hvt_tend : Filter.Tendsto
        (fun m => (vt m : ℝ) * Real.log 2 / Real.log (kSeq m)) Filter.atTop (nhds t) := by
      refine (clipped_cut_rate_tendsto hkSeq_tendsto aSeq ht_nn ht_le_B ha_tendsto).congr' ?_
      rw [Filter.EventuallyEq, Filter.eventually_atTop]
      rcases hkSeq_tendsto 1 with ⟨m₀, hm₀⟩
      refine ⟨m₀, fun m hm => ?_⟩
      have hlogb_nn : 0 ≤ Real.logb 2 (kSeq m) := Real.logb_nonneg one_lt_two (hm₀ m hm)
      have hfl_le : Nat.floor (t * Real.logb 2 (kSeq m)) ≤
          Nat.floor ((B - R₀) * Real.logb 2 (kSeq m)) :=
        Nat.floor_mono (mul_le_mul_of_nonneg_right ht_lt.le hlogb_nn)
      have heq_vt : min (aSeq m) (Nat.floor (t * Real.logb 2 (kSeq m))) = vt m := by
        dsimp only [vt, vBdry]
        rw [min_assoc, min_eq_right hfl_le]
      rw [heq_vt]
    have hF_vt : W.size (W.restrict (lowInclOf vt) Z) = 0 :=
      hF_conv_zero vt t ht_nn ht_lt (fun m => le_trans (min_le_left _ _) (min_le_left _ _)) hvt_tend
    have hdiff := lowBinSub_size_diff_bounds aSeq bSeq vt wSeq ℓSeq hℓ hvt_le_w hw_le_a
      real Z hvt_tend hw_tend
    have hgap : (B - R₀) - t ≤ ε / 4 := by
      have : B - R₀ - ε / 4 ≤ t := le_max_right _ _
      linarith
    linarith [hdiff.2, hF_vt]
  have hvBdry_tend : Filter.Tendsto
      (fun m => (vBdry m : ℝ) * Real.log 2 / Real.log (kSeq m)) Filter.atTop (nhds (B - R₀)) :=
    clipped_cut_rate_tendsto hkSeq_tendsto aSeq (by linarith) (by linarith) ha_tendsto
  -- Conclusion 1: Boundary coldness
  have hbdry_zero : W.size (W.restrict (lowInclOf vBdry) Z) = 0 :=
    hF_bdry_dom vBdry (fun _ => le_rfl) (fun m => min_le_left _ _) hvBdry_tend
  have hbdry_cold : W.restrict (lowInclOf vBdry) Z = W.cold (real.realObj (lowSeqOf vBdry)) :=
    (W.eq_of_le_of_size_eq (W.cold_le _) (by rw [W.size_cold, hbdry_zero])).symm
  -- Conclusion 2: Oscillating `limsup` coldness for any `uSeq ≤ aSeq`
  have hosc : ∀ uSeq : ℕ → ℕ, (∀ m, uSeq m ≤ aSeq m) →
      (∀ η : ℝ, 0 < η → ∃ m₀ : ℕ, ∀ m : ℕ, m₀ ≤ m →
        (uSeq m : ℝ) * Real.log 2 / Real.log (kSeq m) ≤ B - R₀ + η) →
      W.size (W.restrict (lowInclOf uSeq) Z) = 0 ∧
      W.restrict (lowInclOf uSeq) Z = W.cold (real.realObj (lowSeqOf uSeq)) := by
    intro uSeq hu_le_a hu_limsup
    let wSeq : ℕ → ℕ := fun m => max (uSeq m) (vBdry m)
    have hw_tend : Filter.Tendsto
        (fun m => (wSeq m : ℝ) * Real.log 2 / Real.log (kSeq m)) Filter.atTop (nhds (B - R₀)) := by
      rw [Metric.tendsto_atTop]
      intro ε hε
      rcases (Metric.tendsto_atTop.mp hvBdry_tend) (ε / 2) (half_pos hε) with ⟨m₁, hm₁⟩
      rcases hu_limsup (ε / 2) (half_pos hε) with ⟨m₂, hm₂⟩
      rcases hkSeq_tendsto 2 with ⟨m₃, hm₃⟩
      refine ⟨max m₁ (max m₂ m₃), fun m hm => ?_⟩
      have h1 : m₁ ≤ m := le_trans (le_max_left _ _) hm
      have h2 : m₂ ≤ m := le_trans (le_max_left _ _) (le_trans (le_max_right _ _) hm)
      have h3 : m₃ ≤ m := le_trans (le_max_right _ _) (le_trans (le_max_right _ _) hm)
      have hk1 : 1 < kSeq m := lt_of_lt_of_le one_lt_two (hm₃ m h3)
      have hfac_nn : 0 ≤ Real.log 2 / Real.log (kSeq m) :=
        div_nonneg (Real.log_pos one_lt_two).le (Real.log_pos hk1).le
      have hbdry_close := hm₁ m h1
      rw [Real.dist_eq] at hbdry_close
      have hbdry_lo : (B - R₀) - ε / 2 < (vBdry m : ℝ) * Real.log 2 / Real.log (kSeq m) := by
        linarith [(abs_lt.mp hbdry_close).1]
      have hbdry_hi : (vBdry m : ℝ) * Real.log 2 / Real.log (kSeq m) < (B - R₀) + ε / 2 := by
        linarith [(abs_lt.mp hbdry_close).2]
      have hu_hi : (uSeq m : ℝ) * Real.log 2 / Real.log (kSeq m) ≤ (B - R₀) + ε / 2 := hm₂ m h2
      have hw_eq : (wSeq m : ℝ) * Real.log 2 / Real.log (kSeq m) =
          max ((uSeq m : ℝ) * Real.log 2 / Real.log (kSeq m))
            ((vBdry m : ℝ) * Real.log 2 / Real.log (kSeq m)) := by
        dsimp only [wSeq]
        rw [Nat.cast_max, mul_div_assoc, mul_div_assoc, mul_div_assoc,
          ← max_mul_of_nonneg _ _ hfac_nn]
      rw [Real.dist_eq, hw_eq, abs_lt]
      constructor
      · have hle : (vBdry m : ℝ) * Real.log 2 / Real.log (kSeq m) ≤
            max ((uSeq m : ℝ) * Real.log 2 / Real.log (kSeq m))
              ((vBdry m : ℝ) * Real.log 2 / Real.log (kSeq m)) := le_max_right _ _
        linarith
      · have hle : max ((uSeq m : ℝ) * Real.log 2 / Real.log (kSeq m))
              ((vBdry m : ℝ) * Real.log 2 / Real.log (kSeq m)) ≤ (B - R₀) + ε / 2 :=
          max_le hu_hi hbdry_hi.le
        linarith
    have hFw0 : W.size (W.restrict (lowInclOf wSeq) Z) = 0 :=
      hF_bdry_dom wSeq (fun m => le_max_right _ _)
        (fun m => max_le (hu_le_a m) (min_le_left _ _)) hw_tend
    have hFu_le : W.size (W.restrict (lowInclOf uSeq) Z) ≤ W.size (W.restrict (lowInclOf wSeq) Z) :=
      lowBinSub_size_mono aSeq bSeq uSeq wSeq ℓSeq (fun m => le_max_left _ _) real Z
    have hFu_nn : 0 ≤ W.size (W.restrict (lowInclOf uSeq) Z) := by
      rw [← W.size_cold]; exact W.size_mono (W.cold_le _)
    have hFu0 : W.size (W.restrict (lowInclOf uSeq) Z) = 0 := le_antisymm (by linarith) hFu_nn
    have hFu_cold : W.restrict (lowInclOf uSeq) Z = W.cold (real.realObj (lowSeqOf uSeq)) :=
      (W.eq_of_le_of_size_eq (W.cold_le _) (by rw [W.size_cold, hFu0])).symm
    exact ⟨hFu0, hFu_cold⟩
  -- Conclusion 3: Consistency theorem `h_idx ≤ R₀`
  have hh_le_R₀ : h_idx ≤ R₀ := by
    let D_bdry := fun m => mixedLowBinSub (aSeq m) (bSeq m) (vBdry m) (ℓSeq m)
    let GmodBdry := G.quotSeq D_bdry (fun _ => bot_le) (fun _ => le_top)
    let Q_bdry := GmodBdry.subSeq K (fun m => mixedLowBinSub_le_fullBinSub _ _ _ _) (fun _ => le_top)
    have hsub_bdry := real_quotient_flag_size_sub real G D_bdry K
      (fun _ => bot_le) (fun m => mixedLowBinSub_le_fullBinSub _ _ _ _) (fun _ => le_top) Z
    have hsize_Q : W.size (W.restrict (real.realHom (GmodBdry.subIncl K
        (fun m => mixedLowBinSub_le_fullBinSub _ _ _ _) (fun _ => le_top)))
        (W.pushforward (real.realHom (G.quotMk D_bdry (fun _ => bot_le) (fun _ => le_top))) Z)) =
        2 * C + 2 * h_idx := by
      linarith [hsub_bdry.2.2, hF_full, hbdry_zero]
    have hlog_Q : W.logCard (real.realObj Q_bdry) = 2 * (C + R₀) := by
      apply real.realObj_logCard
      have hlim : Filter.Tendsto
          (fun m => 2 * ((aSeq m : ℝ) * Real.log 2 / Real.log (kSeq m) +
            (bSeq m : ℝ) * Real.log 2 / Real.log (kSeq m) -
            (vBdry m : ℝ) * Real.log 2 / Real.log (kSeq m)))
          Filter.atTop (nhds (2 * (C + R₀))) := by
        have h := ((ha_tendsto.add hb_tendsto).sub hvBdry_tend).const_mul 2
        convert h using 2; ring
      refine hlim.congr fun m => ?_
      have hv_le : vBdry m ≤ aSeq m := min_le_left _ _
      have hcard : Nat.card (Q_bdry.carrier m) = (2 ^ (aSeq m + bSeq m - vBdry m)) ^ 2 := by
        have hc := card_fullBinSub_quot_lowBinSub (a := aSeq m) (b := bSeq m) (u := vBdry m) (hℓ m)
        rw [min_eq_left hv_le] at hc
        exact hc
      rw [hcard, Nat.cast_pow, Nat.cast_pow, Nat.cast_ofNat, Real.log_pow, Real.log_pow,
        Nat.cast_sub (le_trans hv_le (Nat.le_add_right _ _)), Nat.cast_add]
      push_cast; ring
    have hle_hot : W.size (W.restrict (real.realHom (GmodBdry.subIncl K
        (fun m => mixedLowBinSub_le_fullBinSub _ _ _ _) (fun _ => le_top)))
        (W.pushforward (real.realHom (G.quotMk D_bdry (fun _ => bot_le) (fun _ => le_top))) Z)) ≤
        W.logCard (real.realObj Q_bdry) := by
      rw [← W.size_hot]
      exact W.size_mono (W.le_hot _)
    linarith
  exact ⟨⟨hbdry_zero, hbdry_cold⟩, hosc, hh_le_R₀⟩

/-- Cast-transported corollary of `cold_low_binary_tail_of_convergent_band_law` for arbitrary
objects `RowTgt, LowSub` and any `uSeq ≤ aSeq` obeying an eventual upper bound `≤ vRate ≤ B - R₀`. -/
theorem cold_low_binary_tail_of_convergent_band_law_cast
    {W : WireOrderSystem} {kSeq : ℕ → ℝ}
    (hkSeq_tendsto : ∀ M : ℝ, ∃ m₀ : ℕ, ∀ m : ℕ, m₀ ≤ m → M ≤ kSeq m)
    (aSeq bSeq uSeq ℓSeq : ℕ → ℕ) (hℓ : ∀ m, 0 < ℓSeq m)
    (real : FiniteWireSeqRealization W kSeq (fun m => 2 ^ (aSeq m + bSeq m) * ℓSeq m))
    {RowTgt LowSub : W.Obj} (lowIncl : W.Hom LowSub RowTgt)
    (hRowTgt : RowTgt = real.realObj (MixedSubquotSeq.fullSeq 2 (fun m => 2 ^ (aSeq m + bSeq m) * ℓSeq m)))
    (hLowSub : LowSub = real.realObj
      ((MixedSubquotSeq.fullSeq 2 (fun m => 2 ^ (aSeq m + bSeq m) * ℓSeq m)).subSeq
        (fun m => mixedLowBinSub (aSeq m) (bSeq m) (uSeq m) (ℓSeq m))
        (fun _ => bot_le) (fun _ => le_top)))
    (hlowIncl : W.castHom hLowSub hRowTgt lowIncl =
      real.realHom ((MixedSubquotSeq.fullSeq 2 (fun m => 2 ^ (aSeq m + bSeq m) * ℓSeq m)).subIncl
        (fun m => mixedLowBinSub (aSeq m) (bSeq m) (uSeq m) (ℓSeq m))
        (fun _ => bot_le) (fun _ => le_top)))
    {B C R₀ h_idx vRate : ℝ} (hR₀_nn : 0 ≤ R₀) (hR₀_lt_B : R₀ < B) (hvRate_le : vRate ≤ B - R₀)
    (ha_tendsto : Filter.Tendsto
      (fun m => (aSeq m : ℝ) * Real.log 2 / Real.log (kSeq m)) Filter.atTop (nhds B))
    (hb_tendsto : Filter.Tendsto
      (fun m => (bSeq m : ℝ) * Real.log 2 / Real.log (kSeq m)) Filter.atTop (nhds C))
    (hu_le_a : ∀ m, uSeq m ≤ aSeq m)
    (hu_bound : ∃ m₀ : ℕ, ∀ m : ℕ, m₀ ≤ m →
      (uSeq m : ℝ) * Real.log 2 / Real.log (kSeq m) ≤ vRate)
    (Z : W.State RowTgt)
    (hband_convergent : ∀ (vSeq : ℕ → ℕ) (t : ℝ),
      0 ≤ t → t < B - R₀ →
      (∀ m, vSeq m ≤ aSeq m) →
      Filter.Tendsto
        (fun m => (vSeq m : ℝ) * Real.log 2 / Real.log (kSeq m)) Filter.atTop (nhds t) →
      let G := MixedSubquotSeq.fullSeq 2 (fun m => 2 ^ (aSeq m + bSeq m) * ℓSeq m)
      let Δ := fun m => mixedLowBinSub (aSeq m) (bSeq m) (vSeq m) (ℓSeq m)
      let K := fun m => mixedFullBinSub (aSeq m) (bSeq m) (ℓSeq m)
      let GmodΔ := G.quotSeq Δ (fun _ => bot_le) (fun _ => le_top)
      let q : W.Hom RowTgt (real.realObj GmodΔ) :=
        W.castHom hRowTgt.symm rfl (real.realHom (G.quotMk Δ (fun _ => bot_le) (fun _ => le_top)))
      W.size (W.restrict
        (real.realHom (GmodΔ.subIncl K (fun _ => mixedLowBinSub_le_fullBinSub _ _ _ _) (fun _ => le_top)))
        (W.pushforward q Z)) =
      2 * C + 2 * h_idx) :
    W.size (W.restrict lowIncl Z) = 0 ∧
    W.restrict lowIncl Z = W.cold LowSub ∧
    h_idx ≤ R₀ := by
  subst hRowTgt; subst hLowSub
  change lowIncl = _ at hlowIncl
  subst hlowIncl
  have hmain := cold_low_binary_tail_of_convergent_band_law hkSeq_tendsto aSeq bSeq ℓSeq hℓ
    real hR₀_nn hR₀_lt_B ha_tendsto hb_tendsto Z hband_convergent
  have hosc := hmain.2.1 uSeq hu_le_a (fun η hη => by
    rcases hu_bound with ⟨m₀, hm₀⟩
    exact ⟨m₀, fun m hm => by linarith [hm₀ m hm]⟩)
  exact ⟨hosc.1, hosc.2, hmain.2.2⟩

end ConvergentCutBinaryColdnessPart2

/-! #### Part 3: True Inverse-Transpose Label Shear Carry Bound -/

section LabelRowShearCarryPart3

/-- Single-copy dual inverse-transpose label row shear on `(Fin n → ZMod N) × ZMod N`:
`(ξ, υ) ↦ (fun i => ξ i - (r i : ZMod N) * υ, υ)`. -/
def labelRowShearOne {n N : ℕ} (r : Fin n → ℤ) :
    (Fin n → ZMod N) × ZMod N → (Fin n → ZMod N) × ZMod N :=
  fun p => (fun i => p.1 i - (r i : ZMod N) * p.2, p.2)

/-- `labelRowShearOne (-r)` is the exact left/right inverse of `labelRowShearOne r`. -/
theorem labelRowShearOne_neg_comp {n N : ℕ} (r : Fin n → ℤ)
    (p : (Fin n → ZMod N) × ZMod N) :
    labelRowShearOne (-r) (labelRowShearOne r p) = p := by
  rcases p with ⟨ξ, υ⟩
  simp only [labelRowShearOne]
  exact Prod.ext (funext fun i => by simp) rfl

/-- `labelRowShearOne r` as an explicit bijection on `(Fin n → ZMod N) × ZMod N`. -/
def labelRowShearOneEquiv {n N : ℕ} (r : Fin n → ℤ) :
    ((Fin n → ZMod N) × ZMod N) ≃ ((Fin n → ZMod N) × ZMod N) where
  toFun := labelRowShearOne r
  invFun := labelRowShearOne (-r)
  left_inv := labelRowShearOne_neg_comp r
  right_inv p := by simpa using labelRowShearOne_neg_comp (-r) p

/-- Two-copy dual inverse-transpose label row shear. -/
def labelRowShearTwo {n N : ℕ} (r : Fin n → ℤ) :
    ((Fin n → ZMod N) × ZMod N) × ((Fin n → ZMod N) × ZMod N) →
      ((Fin n → ZMod N) × ZMod N) × ((Fin n → ZMod N) × ZMod N) :=
  Prod.map (labelRowShearOne r) (labelRowShearOne r)

/-- `labelRowShearTwo (-r)` is the exact inverse of `labelRowShearTwo r`. -/
theorem labelRowShearTwo_neg_comp {n N : ℕ} (r : Fin n → ℤ)
    (p : ((Fin n → ZMod N) × ZMod N) × ((Fin n → ZMod N) × ZMod N)) :
    labelRowShearTwo (-r) (labelRowShearTwo r p) = p := by
  rcases p with ⟨p₁, p₂⟩
  exact Prod.ext (labelRowShearOne_neg_comp r p₁) (labelRowShearOne_neg_comp r p₂)

/-- `labelRowShearTwo r` as an explicit bijection on two real copies. -/
def labelRowShearTwoEquiv {n N : ℕ} (r : Fin n → ℤ) :
    (((Fin n → ZMod N) × ZMod N) × ((Fin n → ZMod N) × ZMod N)) ≃
      (((Fin n → ZMod N) × ZMod N) × ((Fin n → ZMod N) × ZMod N)) :=
  (labelRowShearOneEquiv r).prodCongr (labelRowShearOneEquiv r)

/-- **Per-Coordinate Carry Bound (`≤ 1 + |r_i|`):**
In coordinate `i`, the box index of `ξ_i - r_i * υ` equals `box(ξ_i) - r_i * box(υ) + c_i` for
an integer carry `c_i` lying in an interval of exact length `1 + |r_i|`. -/
theorem labelRowShearOne_coord_carry_exists {L Q : ℕ} (hL : 0 < L) (hQ : 0 < Q) (ri : ℤ)
    (ξi υ : ZMod (Q * L)) :
    ∃ t : Fin (1 + ri.natAbs),
      (((ξi - (ri : ZMod (Q * L)) * υ).val / L : ℕ) : ZMod Q) =
        (((ξi.val / L : ℕ) : ZMod Q) - (ri : ZMod Q) * ((υ.val / L : ℕ) : ZMod Q) +
          (((t.1 : ℤ) - (colPosSum (fun _ : Fin 1 => ri) : ℤ)) : ZMod Q)) := by
  have h := shearOne_box_carry_exists (n := 1) hL hQ (fun _ : Fin 1 => ri) (ξi, fun _ => υ)
  rcases h with ⟨c, hc_lo, hc_hi, heq⟩
  have hsum : colPosSum (fun _ : Fin 1 => ri) + colNegSum (fun _ : Fin 1 => ri) = ri.natAbs := by
    unfold colPosSum colNegSum
    simp only [Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton]
    by_cases h0 : 0 ≤ ri
    · have hlt : ¬ ri < 0 := not_lt.mpr h0
      simp [h0, hlt]
    · have hlt : ri < 0 := lt_of_not_ge h0
      simp [h0, hlt]
  let tNat : ℕ := (c + (colPosSum (fun _ : Fin 1 => ri) : ℤ)).toNat
  have ht_eq : (tNat : ℤ) = c + (colPosSum (fun _ : Fin 1 => ri) : ℤ) :=
    Int.toNat_of_nonneg (by omega)
  have ht_lt : tNat < 1 + ri.natAbs := by omega
  refine ⟨⟨tNat, ht_lt⟩, ?_⟩
  have hfst := congrArg Prod.fst heq
  simp only [boxProd, shearOne, Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton] at hfst
  have hc_rew : (tNat : ℤ) - (colPosSum (fun _ : Fin 1 => ri) : ℤ) = c := by omega
  have hc_cast : (((tNat : ℤ) - (colPosSum (fun _ : Fin 1 => ri) : ℤ)) : ZMod Q) = (c : ZMod Q) := by
    simpa using congrArg (Int.cast : ℤ → ZMod Q) hc_rew
  rw [hc_cast]
  exact hfst

/-- **Single-Copy Product Carry Count (`≤ ∏ i, (1 + |r_i|)`):** -/
theorem labelRowShearOne_box_carry_card_le {n L Q : ℕ} (hL : 0 < L) (hQ : 0 < Q) (r : Fin n → ℤ)
    (b : (Fin n → ZMod Q) × ZMod Q) :
    haveI : NeZero Q := ⟨hQ.ne'⟩
    haveI : NeZero (Q * L) := ⟨(Nat.mul_pos hQ hL).ne'⟩
    ((readingFiber (rowBoxProd L Q) b).image (fun p => rowBoxProd L Q (labelRowShearOne r p))).card ≤
      ∏ i : Fin n, (1 + (r i).natAbs) := by
  have : NeZero Q := ⟨hQ.ne'⟩
  have : NeZero (Q * L) := ⟨(Nat.mul_pos hQ hL).ne'⟩
  let cand : (∀ i : Fin n, Fin (1 + (r i).natAbs)) → (Fin n → ZMod Q) × ZMod Q := fun t =>
    (fun i => b.1 i - (r i : ZMod Q) * b.2 +
      ((((t i).1 : ℤ) - (colPosSum (fun _ : Fin 1 => r i) : ℤ)) : ZMod Q), b.2)
  have hsub :
      (readingFiber (rowBoxProd L Q) b).image (fun p => rowBoxProd L Q (labelRowShearOne r p)) ⊆
        Finset.univ.image cand := by
    intro q hq
    rcases Finset.mem_image.mp hq with ⟨⟨ξ, υ⟩, hp, rfl⟩
    have hpb : rowBoxProd L Q (ξ, υ) = b := (Finset.mem_filter.mp hp).2
    have hb1 : ∀ i : Fin n, (((ξ i).val / L : ℕ) : ZMod Q) = b.1 i := fun i =>
      congrFun (congrArg Prod.fst hpb) i
    have hb2 : ((υ.val / L : ℕ) : ZMod Q) = b.2 := congrArg Prod.snd hpb
    choose t ht using fun i : Fin n => labelRowShearOne_coord_carry_exists hL hQ (r i) (ξ i) υ
    refine Finset.mem_image.mpr ⟨t, Finset.mem_univ _, ?_⟩
    apply Prod.ext _ hb2.symm
    funext i
    dsimp only [cand, rowBoxProd, labelRowShearOne]
    rw [ht i, hb1 i, hb2]
  calc ((readingFiber (rowBoxProd L Q) b).image (fun p => rowBoxProd L Q (labelRowShearOne r p))).card
      ≤ (Finset.univ.image cand).card := Finset.card_le_card hsub
    _ ≤ (Finset.univ : Finset (∀ i : Fin n, Fin (1 + (r i).natAbs))).card := Finset.card_image_le
    _ = ∏ i : Fin n, (1 + (r i).natAbs) := by
        rw [Finset.card_univ, Fintype.card_pi]
        refine Finset.prod_congr rfl fun i _ => Fintype.card_fin _

/-- **Two-Copy Product Carry Count (`≤ (∏ i, (1 + |r_i|)) ^ 2`):** -/
theorem labelRowShearTwo_box_carry_card_le {n L Q : ℕ} (hL : 0 < L) (hQ : 0 < Q) (r : Fin n → ℤ)
    (b : ((Fin n → ZMod Q) × ZMod Q) × ((Fin n → ZMod Q) × ZMod Q)) :
    haveI : NeZero Q := ⟨hQ.ne'⟩
    haveI : NeZero (Q * L) := ⟨(Nat.mul_pos hQ hL).ne'⟩
    ((readingFiber (rowBoxProdTwo L Q) b).image (fun p => rowBoxProdTwo L Q (labelRowShearTwo r p))).card ≤
      (∏ i : Fin n, (1 + (r i).natAbs)) ^ 2 := by
  have : NeZero Q := ⟨hQ.ne'⟩
  have : NeZero (Q * L) := ⟨(Nat.mul_pos hQ hL).ne'⟩
  let S₁ := (readingFiber (rowBoxProd L Q) b.1).image (fun p => rowBoxProd L Q (labelRowShearOne r p))
  let S₂ := (readingFiber (rowBoxProd L Q) b.2).image (fun p => rowBoxProd L Q (labelRowShearOne r p))
  have hsub :
      (readingFiber (rowBoxProdTwo L Q) b).image (fun p => rowBoxProdTwo L Q (labelRowShearTwo r p)) ⊆
        S₁ ×ˢ S₂ := by
    intro q hq
    rcases Finset.mem_image.mp hq with ⟨⟨p₁, p₂⟩, hp, rfl⟩
    have hpb : rowBoxProdTwo L Q (p₁, p₂) = b := (Finset.mem_filter.mp hp).2
    have h1 : rowBoxProd L Q p₁ = b.1 := congrArg Prod.fst hpb
    have h2 : rowBoxProd L Q p₂ = b.2 := congrArg Prod.snd hpb
    refine Finset.mem_product.mpr ⟨?_, ?_⟩
    · exact Finset.mem_image.mpr ⟨p₁, Finset.mem_filter.mpr ⟨Finset.mem_univ _, h1⟩, rfl⟩
    · exact Finset.mem_image.mpr ⟨p₂, Finset.mem_filter.mpr ⟨Finset.mem_univ _, h2⟩, rfl⟩
  calc ((readingFiber (rowBoxProdTwo L Q) b).image (fun p => rowBoxProdTwo L Q (labelRowShearTwo r p))).card
      ≤ (S₁ ×ˢ S₂).card := Finset.card_le_card hsub
    _ = S₁.card * S₂.card := Finset.card_product S₁ S₂
    _ ≤ (∏ i : Fin n, (1 + (r i).natAbs)) * (∏ i : Fin n, (1 + (r i).natAbs)) :=
        Nat.mul_le_mul (labelRowShearOne_box_carry_card_le hL hQ r b.1)
          (labelRowShearOne_box_carry_card_le hL hQ r b.2)
    _ = (∏ i : Fin n, (1 + (r i).natAbs)) ^ 2 := (sq _).symm

/-- **Two-Way Conditional Entropy Bound for Dual Inverse-Transpose Label Row Shear
(`≤ 2 * ∑ i, Real.log (1 + |r_i|)`):** -/
theorem condH_labelRowShearTwo_le {n L Q : ℕ} (hL : 0 < L) (hQ : 0 < Q) (r : Fin n → ℤ) :
    haveI : NeZero Q := ⟨hQ.ne'⟩
    haveI : NeZero (Q * L) := ⟨(Nat.mul_pos hQ hL).ne'⟩
    condH (fun p => rowBoxProdTwo L Q (labelRowShearTwo r p)) (rowBoxProdTwo L Q) ≤
      2 * ∑ i : Fin n, Real.log (1 + ((r i).natAbs : ℝ)) ∧
    condH (rowBoxProdTwo L Q) (fun p => rowBoxProdTwo L Q (labelRowShearTwo r p)) ≤
      2 * ∑ i : Fin n, Real.log (1 + ((r i).natAbs : ℝ)) := by
  have : NeZero Q := ⟨hQ.ne'⟩
  have : NeZero (Q * L) := ⟨(Nat.mul_pos hQ hL).ne'⟩
  let M : ℕ := ∏ i : Fin n, (1 + (r i).natAbs)
  have hM_pos : 0 < M ^ 2 := Nat.pow_pos (Finset.prod_pos fun i _ => by omega)
  have hlog_eq : Real.log ((M ^ 2 : ℕ) : ℝ) =
      2 * ∑ i : Fin n, Real.log (1 + ((r i).natAbs : ℝ)) := by
    dsimp only [M]
    rw [Nat.cast_pow, Real.log_pow, Nat.cast_prod, Real.log_prod]
    · push_cast; rfl
    · intro i _
      positivity
  have h1 : condH (fun p => rowBoxProdTwo L Q (labelRowShearTwo r p)) (rowBoxProdTwo L Q) ≤
      2 * ∑ i : Fin n, Real.log (1 + ((r i).natAbs : ℝ)) := by
    have h := condH_le_log_of_bounded_overlap
      (fun p => rowBoxProdTwo L Q (labelRowShearTwo r p)) (rowBoxProdTwo L Q) hM_pos
      (labelRowShearTwo_box_carry_card_le hL hQ r)
    rwa [hlog_eq] at h
  have h2 : condH (rowBoxProdTwo L Q) (fun p => rowBoxProdTwo L Q (labelRowShearTwo r p)) ≤
      2 * ∑ i : Fin n, Real.log (1 + ((r i).natAbs : ℝ)) := by
    have hrev : ∀ b : ((Fin n → ZMod Q) × ZMod Q) × ((Fin n → ZMod Q) × ZMod Q),
        ((readingFiber (fun p => rowBoxProdTwo L Q (labelRowShearTwo r p)) b).image
          (rowBoxProdTwo L Q)).card ≤ M ^ 2 := by
      intro b
      have hcard_eq :
          ((readingFiber (fun p => rowBoxProdTwo L Q (labelRowShearTwo r p)) b).image
            (rowBoxProdTwo L Q)).card =
          ((readingFiber (rowBoxProdTwo L Q) b).image
            (fun p => rowBoxProdTwo L Q (labelRowShearTwo (-r) p))).card := by
        refine Finset.card_bij (fun y _ => y) ?_ ?_ ?_
        · intro y hy
          rcases Finset.mem_image.mp hy with ⟨p, hp, rfl⟩
          have hpb : rowBoxProdTwo L Q (labelRowShearTwo r p) = b := (Finset.mem_filter.mp hp).2
          refine Finset.mem_image.mpr ⟨labelRowShearTwo r p, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hpb⟩, ?_⟩
          rw [labelRowShearTwo_neg_comp]
        · intro _ _ _ _ h; exact h
        · intro y hy
          rcases Finset.mem_image.mp hy with ⟨p, hp, rfl⟩
          have hpb : rowBoxProdTwo L Q p = b := (Finset.mem_filter.mp hp).2
          refine ⟨rowBoxProdTwo L Q (labelRowShearTwo (-r) p), ?_, rfl⟩
          refine Finset.mem_image.mpr ⟨labelRowShearTwo (-r) p, ?_, rfl⟩
          refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
          have hinv : labelRowShearTwo r (labelRowShearTwo (-r) p) = p := by
            simpa using labelRowShearTwo_neg_comp (-r) p
          dsimp only
          rw [hinv, hpb]
      rw [hcard_eq]
      have hprod_neg : ∏ i : Fin n, (1 + ((-r) i).natAbs) = M := by
        dsimp only [M]
        refine Finset.prod_congr rfl fun i _ => by simp
      have hle := labelRowShearTwo_box_carry_card_le hL hQ (-r) b
      rwa [hprod_neg] at hle
    have h := condH_le_log_of_bounded_overlap
      (rowBoxProdTwo L Q) (fun p => rowBoxProdTwo L Q (labelRowShearTwo r p)) hM_pos hrev
    rwa [hlog_eq] at h
  exact ⟨h1, h2⟩

/-- **Lemma 4.1 Normalized Displacement Bound for Dual Inverse-Transpose Label Row Shear:** -/
theorem label_row_shear_box_disp_le_of_lem_4_1 {n L Q : ℕ} (hL : 0 < L) (hQ : 0 < Q)
    (r : Fin n → ℤ) {C_read k d_shear : ℝ} (hC : 0 ≤ C_read) (hk : 1 < k)
    (inp₁ inp₂ : BusemannCloudInput)
    (ht₁ : inp₁.t = C_read / Real.sqrt (Real.log k))
    (ht₂ : inp₂.t = C_read / Real.sqrt (Real.log k))
    (hLP₁ :
      haveI : NeZero Q := ⟨hQ.ne'⟩
      haveI : NeZero (Q * L) := ⟨(Nat.mul_pos hQ hL).ne'⟩
      inp₁.L_P = shannonH (fun p => (rowBoxProdTwo L Q p, rowBoxProdTwo L Q (labelRowShearTwo r p))))
    (hLP₂ :
      haveI : NeZero Q := ⟨hQ.ne'⟩
      haveI : NeZero (Q * L) := ⟨(Nat.mul_pos hQ hL).ne'⟩
      inp₂.L_P = shannonH (fun p => (rowBoxProdTwo L Q p, rowBoxProdTwo L Q (labelRowShearTwo r p))))
    (hLQ₁ :
      haveI : NeZero Q := ⟨hQ.ne'⟩
      haveI : NeZero (Q * L) := ⟨(Nat.mul_pos hQ hL).ne'⟩
      inp₁.L_Q = shannonH (rowBoxProdTwo (n := n) L Q))
    (hLQ₂ :
      haveI : NeZero Q := ⟨hQ.ne'⟩
      haveI : NeZero (Q * L) := ⟨(Nat.mul_pos hQ hL).ne'⟩
      inp₂.L_Q = shannonH (fun p => rowBoxProdTwo L Q (labelRowShearTwo r p)))
    (htri : d_shear ≤ inp₁.dist + inp₂.dist) :
    d_shear ≤
      2 * C_read * Real.sqrt ((2 * ∑ i : Fin n, Real.log (1 + ((r i).natAbs : ℝ))) / Real.log k) := by
  have : NeZero Q := ⟨hQ.ne'⟩
  have : NeZero (Q * L) := ⟨(Nat.mul_pos hQ hL).ne'⟩
  have hcond := condH_labelRowShearTwo_le hL hQ r
  have hdiff₁ : inp₁.L_P - inp₁.L_Q =
      condH (fun p => rowBoxProdTwo L Q (labelRowShearTwo r p)) (rowBoxProdTwo L Q) := by
    rw [hLP₁, hLQ₁, shannonH_prod_comm]; rfl
  have hdiff₂ : inp₂.L_P - inp₂.L_Q =
      condH (rowBoxProdTwo L Q) (fun p => rowBoxProdTwo L Q (labelRowShearTwo r p)) := by
    rw [hLP₂, hLQ₂]; rfl
  have hmr := Proofs.lem_4_1_mixed_refine_proof.2 inp₁ inp₂ d_shear
    (by rw [ht₁, ht₂]) (by rw [hLP₁, hLP₂])
    (by rw [hdiff₁]; exact condH_nonneg _ _) (by rw [hdiff₂]; exact condH_nonneg _ _) htri
  rw [ht₁, hdiff₁, hdiff₂] at hmr
  have hlog_pos : 0 < Real.log k := Real.log_pos hk
  have hsqrt_pos : 0 < Real.sqrt (Real.log k) := Real.sqrt_pos.mpr hlog_pos
  have h1 : Real.sqrt (condH (fun p => rowBoxProdTwo L Q (labelRowShearTwo r p)) (rowBoxProdTwo L Q)) ≤
      Real.sqrt (2 * ∑ i : Fin n, Real.log (1 + ((r i).natAbs : ℝ))) :=
    Real.sqrt_le_sqrt hcond.1
  have h2 : Real.sqrt (condH (rowBoxProdTwo L Q) (fun p => rowBoxProdTwo L Q (labelRowShearTwo r p))) ≤
      Real.sqrt (2 * ∑ i : Fin n, Real.log (1 + ((r i).natAbs : ℝ))) :=
    Real.sqrt_le_sqrt hcond.2
  have harg_nn : 0 ≤ 2 * ∑ i : Fin n, Real.log (1 + ((r i).natAbs : ℝ)) := by
    refine mul_nonneg (by norm_num) (Finset.sum_nonneg fun i _ => Real.log_nonneg ?_)
    have : (0 : ℝ) ≤ ((r i).natAbs : ℝ) := Nat.cast_nonneg _
    linarith
  have hdiv_sq :
      Real.sqrt (2 * ∑ i : Fin n, Real.log (1 + ((r i).natAbs : ℝ))) / Real.sqrt (Real.log k) =
      Real.sqrt ((2 * ∑ i : Fin n, Real.log (1 + ((r i).natAbs : ℝ))) / Real.log k) :=
    (Real.sqrt_div harg_nn (Real.log k)).symm
  calc d_shear
      ≤ C_read / Real.sqrt (Real.log k) *
          (Real.sqrt (2 * ∑ i : Fin n, Real.log (1 + ((r i).natAbs : ℝ))) +
           Real.sqrt (2 * ∑ i : Fin n, Real.log (1 + ((r i).natAbs : ℝ)))) :=
        hmr.trans (mul_le_mul_of_nonneg_left (add_le_add h1 h2)
          (div_nonneg hC hsqrt_pos.le))
    _ = 2 * C_read * (Real.sqrt (2 * ∑ i : Fin n, Real.log (1 + ((r i).natAbs : ℝ))) /
          Real.sqrt (Real.log k)) := by ring
    _ = 2 * C_read * Real.sqrt ((2 * ∑ i : Fin n, Real.log (1 + ((r i).natAbs : ℝ))) /
          Real.log k) := by rw [hdiv_sq]

/-- **Vanishing Subpower Decay for Dual Inverse-Transpose Label Row Shear:**
For any subpower integral row sequence `rSeq m : Fin n → ℤ` and `kSeq m → ∞`,
`2 * C_read * √((2 * ∑ i, Real.log (1 + |r_m i|)) / Real.log k_m) → 0`. -/
theorem subpower_label_row_shear_disp_tendsto_zero {n : ℕ}
    {C_read : ℝ} (hC : 0 ≤ C_read)
    {kSeq : ℕ → ℝ} (hkSeq_tendsto : ∀ M : ℝ, ∃ m₀ : ℕ, ∀ m : ℕ, m₀ ≤ m → M ≤ kSeq m)
    {rSeq : ℕ → Fin n → ℤ}
    (hsubpower : ∀ δ : ℝ, 0 < δ →
      ∃ m₀ : ℕ, ∀ m : ℕ, m₀ ≤ m → (∑ i : Fin n, (rSeq m i).natAbs : ℝ) ≤ (kSeq m) ^ δ) :
    ∀ ε : ℝ, 0 < ε → ∃ m₀ : ℕ, ∀ m : ℕ, m₀ ≤ m → 1 < kSeq m →
      2 * C_read * Real.sqrt ((2 * ∑ i : Fin n, Real.log (1 + ((rSeq m i).natAbs : ℝ))) /
        Real.log (kSeq m)) ≤ ε := by
  intro ε hε
  have hC' : 0 ≤ C_read * Real.sqrt (n : ℝ) := mul_nonneg hC (Real.sqrt_nonneg _)
  rcases subpower_shear_disp_tendsto_zero hC' hkSeq_tendsto hsubpower ε hε with ⟨m₀, hm₀⟩
  refine ⟨m₀, fun m hm hk1 => ?_⟩
  have hlog_pos : 0 < Real.log (kSeq m) := Real.log_pos hk1
  have hsum_le : ∑ i : Fin n, Real.log (1 + ((rSeq m i).natAbs : ℝ)) ≤
      (n : ℝ) * Real.log (1 + (∑ j : Fin n, (rSeq m j).natAbs : ℝ)) := by
    calc ∑ i : Fin n, Real.log (1 + ((rSeq m i).natAbs : ℝ))
        ≤ ∑ _i : Fin n, Real.log (1 + (∑ j : Fin n, (rSeq m j).natAbs : ℝ)) := by
          refine Finset.sum_le_sum fun i _ => Real.log_le_log (by positivity) ?_
          have h1 : (rSeq m i).natAbs ≤ ∑ j : Fin n, (rSeq m j).natAbs :=
            Finset.single_le_sum (f := fun j => (rSeq m j).natAbs) (fun _ _ => Nat.zero_le _)
              (Finset.mem_univ i)
          have h2 : ((rSeq m i).natAbs : ℝ) ≤ (∑ j : Fin n, (rSeq m j).natAbs : ℝ) := by
            exact_mod_cast h1
          linarith
      _ = (n : ℝ) * Real.log (1 + (∑ j : Fin n, (rSeq m j).natAbs : ℝ)) := by simp
  have hfrac_le :
      (2 * ∑ i : Fin n, Real.log (1 + ((rSeq m i).natAbs : ℝ))) / Real.log (kSeq m) ≤
        (n : ℝ) * (2 * Real.log (1 + (∑ j : Fin n, (rSeq m j).natAbs : ℝ)) / Real.log (kSeq m)) := by
    have hmul : 2 * ∑ i : Fin n, Real.log (1 + ((rSeq m i).natAbs : ℝ)) ≤
        (n : ℝ) * (2 * Real.log (1 + (∑ j : Fin n, (rSeq m j).natAbs : ℝ))) := by linarith
    have hdiv := div_le_div_of_nonneg_right hmul hlog_pos.le
    simpa [mul_div_assoc] using hdiv
  have hsq_le :
      Real.sqrt ((2 * ∑ i : Fin n, Real.log (1 + ((rSeq m i).natAbs : ℝ))) / Real.log (kSeq m)) ≤
        Real.sqrt (n : ℝ) *
          Real.sqrt (2 * Real.log (1 + (∑ j : Fin n, (rSeq m j).natAbs : ℝ)) / Real.log (kSeq m)) := by
    rw [← Real.sqrt_mul (Nat.cast_nonneg n)]
    exact Real.sqrt_le_sqrt hfrac_le
  have hstep :
      2 * C_read * Real.sqrt ((2 * ∑ i : Fin n, Real.log (1 + ((rSeq m i).natAbs : ℝ))) /
        Real.log (kSeq m)) ≤
      2 * (C_read * Real.sqrt (n : ℝ)) *
        Real.sqrt (2 * Real.log (1 + (∑ j : Fin n, (rSeq m j).natAbs : ℝ)) / Real.log (kSeq m)) := by
    calc 2 * C_read * Real.sqrt ((2 * ∑ i : Fin n, Real.log (1 + ((rSeq m i).natAbs : ℝ))) /
            Real.log (kSeq m))
        ≤ 2 * C_read * (Real.sqrt (n : ℝ) *
            Real.sqrt (2 * Real.log (1 + (∑ j : Fin n, (rSeq m j).natAbs : ℝ)) / Real.log (kSeq m))) :=
          mul_le_mul_of_nonneg_left hsq_le (by positivity)
      _ = 2 * (C_read * Real.sqrt (n : ℝ)) *
            Real.sqrt (2 * Real.log (1 + (∑ j : Fin n, (rSeq m j).natAbs : ℝ)) / Real.log (kSeq m)) := by
          ring
  exact hstep.trans (hm₀ m hm hk1)

end LabelRowShearCarryPart3

end

end IntegralMTBrauer
