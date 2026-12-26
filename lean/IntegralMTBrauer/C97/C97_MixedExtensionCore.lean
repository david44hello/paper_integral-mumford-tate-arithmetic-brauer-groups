-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import IntegralMTBrauer.Defs.C97Interfaces
public import IntegralMTBrauer.C97.C97_QuotientSeparation
public import IntegralMTBrauer.C97.C97_ColumnGraphArrow
public import IntegralMTBrauer.C97.C97_FixedAxisProduct
public import IntegralMTBrauer.C97.C97_ColumnShearCarry
public import Mathlib.Analysis.SpecialFunctions.Complex.Circle
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Data.ZMod.Basic
public import Mathlib.FieldTheory.Finiteness
public import Mathlib.FieldTheory.Finite.Trace
public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Mathlib.LinearAlgebra.Matrix.ConjTranspose
public import Mathlib.LinearAlgebra.Matrix.Rank

import Mathlib.Tactic

namespace IntegralMTBrauer

@[expose] public section

/-! ### Mixed-Extension Core: Odd-Prime DFT & Cut-Rank, Mixed-Level Relabeling & Carry Truncation,
Rare-Error Entropy, and Common-Ultrafilter Fixed-Section Grading (`v1` §§4.1--4.2, lines 742--1135)

1. **Part 1 (`v1` §4.1 Odd-Prime Character Transform, Finite-Field Trace Dual-Basis DFT & Concrete
   `A §B8` Mask Cut-Rank, lines 742--764):**
   - `oddPrimeChar`, `oddPrimeDFT`: unitary discrete Fourier transform on `Fin m → ZMod ℓ` (`0 < ℓ`).
   - `oddPrimeDFT_unitary`: `U * Uᴴ = 1` and `Uᴴ * U = 1`.
   - `oddPrimeDFT_sq_neg`: `(U * U) x y = if x = -y then 1 else 0` (`U²` negates labels).
   - `oddPrimeDFT_shear_inv_transpose`, `oddPrimeDFT_linear_shear_inv_transpose`, and
     `oddPrimeDFT_linear_shear_inv_transpose_sub`: opposite transforms on `(u, u + f x)` sum over
     `u` to leave `oddPrimeChar ℓ (∑ j, z j * f x j)`, shifting frequencies on a linear shear
     `u ↦ u + A x` by the inverse-transpose convention `q = p - Aᵀ z`.
   - `trace_mul_eq_dual_basis_dot`, `finiteFieldTraceDFT`, `finiteFieldTraceDFT_eq_oddPrimeDFT_dualBasis`,
     `finiteFieldTraceDFT_unitary`, `finiteFieldTraceDFT_sq_neg`, `finiteFieldVecTraceDFT`,
     `finiteFieldVecTraceDFT_eq_oddPrimeDFT_dualBasis`, `finiteFieldVecTraceDFT_unitary`, and
     `finiteFieldVecTraceDFT_linear_shear_inv_transpose`: exact finite-field trace-form
     `Tr_{K/𝔽_ℓ}(x * y)` identification with `oddPrimeDFT` via dual bases `(b, b.traceDual)` on
     the two legs, unitarity, and the `q = p - Aᵀ z` inverse-transpose shear identity over `K`.
   - `blockOnesMatrix_rank`, `maskB8_flattening_block_structure_and_rank`, and
     `maskB8_addHom_cut_rank_and_block_orders`: concrete `A §B8` `(W, J, H)` pair partition
     (`|W| = b - j`, `|J| = j`, `|H| = 2n - b`), disjoint all-ones block flattening indexed by
     `z = (F_W(x), opp_J) ∈ range(F_W) × D^J`, nonempty block sides of exact orders
     `|D|^{n - a + (2n - b)}` and `|D|^{b - j}`, proved code/projection orders
     `|D|^{3n}`, `|D|^{b + a}`, `|D|^{3n + j - b}`, linearly independent block rows, and actual
     `Matrix.rank = |D|^{a + j}` (both restricted and full ambient).
   - `additive_code_cut_rank_card` & `zmod_linear_cut_rank_finrank`: exact `ZMod ℓ` rank-nullity
     and cut-rank cardinality `|D|^{b+a} * |D|^{3n+j-b} / |D|^{3n} = |D|^{j+a}`.
2. **Part 2 (`v1` §4.2 Lemma 4.2 Mixed Relabeling, Carry Truncation & Rare-Error Entropy,
   lines 1020--1135):**
   - `mixedPadDecomp` & `mixedPadExtend_preserves_retained`: exact mixed-level decomposition
     `Fin (2^(2*j) * ℓ) ≃ Fin (2^(j-a)) × Fin (2^(a+b) * ℓ) × Fin (2^(j-b))` whose level step
     `j ↦ j + 1` leaves the retained mixed coordinate `v₀ : Fin (2^(a+b) * ℓ)` identically fixed.
   - `cyclic_add_carry_trunc_width_card_le`, `cyclic_add_carry_trunc_Lj_card_le`, and
     `cyclic_add_carry_trunc_card_le`: for arbitrary bit width `w` and truncation cut `h ≤ w`
     (`M = 2^w`, `H = 2^h`, `Q = 2^(w - h)`), proves control-whole equivalence
     `((x / H) * H + y) / M = ((x / H) * H + (y / H) * H) / M`, exact bad interval
     `[M - y, M - H * (y / H))`, exact bad count `bad.card = y % 2^h < 2^h`, and fraction
     `≤ 2^{-(w - h)}`, specialized to the `L_j` grid `(w, h) = (2 * j, j + j / 2)`
     (`M = 2^(2*j)`, `H = 2^(j + j/2)`, `Q = 2^(j - j/2)`) as well as `(j, j / 2)`.
   - `matrix_carry_trunc_width_card_le`, `matrix_carry_trunc_Lj_card_le`, and
     `matrix_carry_trunc_card_le`: for EVERY integer matrix `g : Matrix (Fin m) (Fin m) ℤ`,
     width `w` and cut `h ≤ w`, proves componentwise floor-carry disagreement fraction
     `≤ (∑ r, ∑ c, (g r c).natAbs : ℝ) * (2 : ℝ) ^ (-(w - h : ℤ))`, specialized directly to the
     `L_j` grid `(2 * j, j + j / 2)` (exponent `-(j - j / 2)`) and `(j, j / 2)`.
   - `shannonH_rare_error_le`: pure-Mathlib rare-error Shannon entropy bound
     `shannonH E ≤ p * (1 + Real.log (1 / p)) + p * Real.log (K : ℝ)` for `0 < p ≤ 1 / 2`
     (and `shannonH E = 0` when `p = 0`).
   - `geom_cauchy_dist_le` & `inner_defect_error_tendsto_zero`: geometric Cauchy tail bound and
     vanishing of the inner defect-error product as `j → ∞`.
3. **Part 3 (Common-Ultrafilter Fixed-Section Grading Derivation):**
   - `quantitative_shear_stability_of_ultrafilter_grading`: derives
     `W.size (W.restrict colInl P) - W.size (W.restrict (colGraphIncl v) P) ≤ C_fstLen * B_disp`
     from a common ultrafilter `U_col`, nonexpansive fixed-axis grading `gradeFst`, Lipschitz
     `fstLen`, and represented inclusion `U_fst → Z` (no per-column `colBoxRate` needed).
   - `col_arrow_of_ultrafilter_fixed_section_grading` & `_cast`: derives
     `W.Arrow (singleColSeqHom v) X Y` directly for any column `v` with vanishing `-v`
     product displacement. -/

/-! #### Part 1: Odd-Prime Character Transform & Additive-Code Cut-Rank (`v1` §4.1) -/

section OddPrimeDFTAndCutRankPart1

open scoped Matrix

/-- Additive character `x ↦ exp(2 π i x / ℓ)` on `ZMod ℓ`. -/
noncomputable def oddPrimeChar (ℓ : ℕ) (x : ZMod ℓ) : ℂ :=
  Complex.exp (2 * Real.pi * Complex.I * (x.val : ℂ) / (ℓ : ℂ))

lemma oddPrimeChar_zero (ℓ : ℕ) : oddPrimeChar ℓ 0 = 1 := by
  simp [oddPrimeChar]

lemma oddPrimeChar_add {ℓ : ℕ} (hℓ : 0 < ℓ) (a b : ZMod ℓ) :
    oddPrimeChar ℓ (a + b) = oddPrimeChar ℓ a * oddPrimeChar ℓ b := by
  have : NeZero ℓ := ⟨hℓ.ne'⟩
  have hℓC : (ℓ : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hℓ.ne'
  unfold oddPrimeChar
  rw [← Complex.exp_add]
  have hdiv : ((a + b).val : ℕ) + ℓ * ((a.val + b.val) / ℓ) = a.val + b.val := by
    rw [ZMod.val_add, Nat.mod_add_div]
  have hdivC : (((a + b).val : ℂ) + (ℓ : ℂ) * (((a.val + b.val) / ℓ : ℕ) : ℂ)) =
      (a.val : ℂ) + (b.val : ℂ) := by
    exact_mod_cast hdiv
  have harg : 2 * ↑Real.pi * Complex.I * (a.val : ℂ) / (ℓ : ℂ) +
      2 * ↑Real.pi * Complex.I * (b.val : ℂ) / (ℓ : ℂ) =
      2 * ↑Real.pi * Complex.I * ((a + b).val : ℂ) / (ℓ : ℂ) +
        (((a.val + b.val) / ℓ : ℕ) : ℂ) * (2 * ↑Real.pi * Complex.I) := by
    have h1 : 2 * ↑Real.pi * Complex.I * (a.val : ℂ) / (ℓ : ℂ) +
        2 * ↑Real.pi * Complex.I * (b.val : ℂ) / (ℓ : ℂ) =
        2 * ↑Real.pi * Complex.I * ((a.val : ℂ) + (b.val : ℂ)) / (ℓ : ℂ) := by ring
    rw [h1, ← hdivC]
    field_simp [hℓC]
  rw [harg, Complex.exp_add, Complex.exp_nat_mul_two_pi_mul_I, mul_one]

lemma oddPrimeChar_sum_fin {ι : Type*} (s : Finset ι) {ℓ : ℕ} (hℓ : 0 < ℓ) (f : ι → ZMod ℓ) :
    oddPrimeChar ℓ (s.sum f) = s.prod (fun i => oddPrimeChar ℓ (f i)) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [oddPrimeChar_zero]
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.prod_insert ha, oddPrimeChar_add hℓ, ih]

lemma oddPrimeChar_neg {ℓ : ℕ} (hℓ : 0 < ℓ) (a : ZMod ℓ) :
    oddPrimeChar ℓ (-a) = star (oddPrimeChar ℓ a) := by
  have hprod1 : oddPrimeChar ℓ (-a) * oddPrimeChar ℓ a = 1 := by
    rw [← oddPrimeChar_add hℓ, neg_add_cancel, oddPrimeChar_zero]
  have hconj : star (oddPrimeChar ℓ a) =
      Complex.exp (-(2 * Real.pi * Complex.I * (a.val : ℂ) / (ℓ : ℂ))) := by
    unfold oddPrimeChar
    change starRingEnd ℂ (Complex.exp _) = _
    rw [← Complex.exp_conj]
    congr 1
    simp [map_div₀, map_mul, map_ofNat, Complex.conj_ofReal, Complex.conj_I]
    ring
  have hprod2 : star (oddPrimeChar ℓ a) * oddPrimeChar ℓ a = 1 := by
    rw [hconj]
    unfold oddPrimeChar
    rw [← Complex.exp_add, neg_add_cancel, Complex.exp_zero]
  have hne : oddPrimeChar ℓ a ≠ 0 := Complex.exp_ne_zero _
  exact mul_right_cancel₀ hne (hprod1.trans hprod2.symm)

lemma oddPrimeChar_eq_one_iff {ℓ : ℕ} (hℓ : 0 < ℓ) (a : ZMod ℓ) :
    oddPrimeChar ℓ a = 1 ↔ a = 0 := by
  have : NeZero ℓ := ⟨hℓ.ne'⟩
  constructor
  · intro h1
    unfold oddPrimeChar at h1
    rcases Complex.exp_eq_one_iff.mp h1 with ⟨n, hn⟩
    have h2piI : (2 * ↑Real.pi * Complex.I : ℂ) ≠ 0 := by
      refine mul_ne_zero (mul_ne_zero two_ne_zero ?_) Complex.I_ne_zero
      exact Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
    have hℓC : (ℓ : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hℓ.ne'
    have hratio : ((a.val : ℂ) / (ℓ : ℂ)) = (n : ℂ) := by
      have hmul : (2 * ↑Real.pi * Complex.I) * ((a.val : ℂ) / (ℓ : ℂ)) =
          (2 * ↑Real.pi * Complex.I) * (n : ℂ) := by
        calc (2 * ↑Real.pi * Complex.I) * ((a.val : ℂ) / (ℓ : ℂ))
            = 2 * ↑Real.pi * Complex.I * (a.val : ℂ) / (ℓ : ℂ) := by ring
          _ = (n : ℂ) * (2 * ↑Real.pi * Complex.I) := hn
          _ = (2 * ↑Real.pi * Complex.I) * (n : ℂ) := by ring
      exact mul_left_cancel₀ h2piI hmul
    have hnat : (a.val : ℂ) = (n : ℂ) * (ℓ : ℂ) := by
      have := congrArg (· * (ℓ : ℂ)) hratio
      rwa [div_mul_cancel₀ _ hℓC] at this
    have hZ : (a.val : ℤ) = n * (ℓ : ℤ) := by
      have hR : ((a.val : ℤ) : ℂ) = ((n * (ℓ : ℤ) : ℤ) : ℂ) := by push_cast; exact hnat
      exact Int.cast_injective hR
    have hlt : a.val < ℓ := ZMod.val_lt a
    have ha0 : a.val = 0 := by
      have hn0 : n = 0 := by nlinarith
      subst hn0; omega
    exact (ZMod.val_eq_zero a).mp ha0
  · rintro rfl; exact oddPrimeChar_zero ℓ

lemma oddPrimeChar_sum_eq_ite {ℓ : ℕ} (hℓ : 0 < ℓ) (a : ZMod ℓ) :
    haveI : NeZero ℓ := ⟨hℓ.ne'⟩
    (∑ x : ZMod ℓ, oddPrimeChar ℓ (a * x)) = if a = 0 then (ℓ : ℂ) else 0 := by
  have : NeZero ℓ := ⟨hℓ.ne'⟩
  by_cases ha : a = 0
  · subst ha
    simp [oddPrimeChar_zero, ZMod.card]
  · simp only [ha, ↓reduceIte]
    let S : ℂ := ∑ x : ZMod ℓ, oddPrimeChar ℓ (a * x)
    have hshift : oddPrimeChar ℓ a * S = S := by
      dsimp only [S]
      rw [Finset.mul_sum]
      have hrew : (∑ x : ZMod ℓ, oddPrimeChar ℓ a * oddPrimeChar ℓ (a * x)) =
          ∑ x : ZMod ℓ, oddPrimeChar ℓ (a * (x + 1)) := by
        refine Finset.sum_congr rfl fun x _ => ?_
        rw [← oddPrimeChar_add hℓ]; congr 1; ring
      rw [hrew]
      exact Fintype.sum_equiv (Equiv.addRight (1 : ZMod ℓ)) _ _ (fun _ => rfl)
    have hsub : (oddPrimeChar ℓ a - 1) * S = 0 := by linear_combination hshift
    have hne : oddPrimeChar ℓ a - 1 ≠ 0 :=
      sub_ne_zero.mpr (mt (oddPrimeChar_eq_one_iff hℓ a).mp ha)
    exact (mul_eq_zero.mp hsub).resolve_left hne

lemma oddPrimeChar_dot_sum_eq_ite {ℓ m : ℕ} (hℓ : 0 < ℓ) (a : Fin m → ZMod ℓ) :
    haveI : NeZero ℓ := ⟨hℓ.ne'⟩
    (∑ x : Fin m → ZMod ℓ, oddPrimeChar ℓ (∑ i : Fin m, a i * x i)) =
      if a = 0 then (ℓ : ℂ) ^ m else 0 := by
  have : NeZero ℓ := ⟨hℓ.ne'⟩
  have hprod : (∑ x : Fin m → ZMod ℓ, oddPrimeChar ℓ (∑ i : Fin m, a i * x i)) =
      ∏ i : Fin m, ∑ t : ZMod ℓ, oddPrimeChar ℓ (a i * t) := by
    have h1 : (∑ x : Fin m → ZMod ℓ, oddPrimeChar ℓ (∑ i : Fin m, a i * x i)) =
        ∑ x : Fin m → ZMod ℓ, ∏ i : Fin m, oddPrimeChar ℓ (a i * x i) :=
      Finset.sum_congr rfl fun x _ => oddPrimeChar_sum_fin Finset.univ hℓ _
    rw [h1, Fintype.prod_sum (fun (i : Fin m) (t : ZMod ℓ) => oddPrimeChar ℓ (a i * t))]
  rw [hprod]
  have hfac : ∀ i : Fin m, (∑ t : ZMod ℓ, oddPrimeChar ℓ (a i * t)) =
      if a i = 0 then (ℓ : ℂ) else 0 := fun i => oddPrimeChar_sum_eq_ite hℓ (a i)
  simp_rw [hfac]
  by_cases ha : a = 0
  · subst ha; simp
  · simp only [ha, ↓reduceIte]
    have hex : ∃ i : Fin m, a i ≠ 0 := by
      by_contra hall
      push Not at hall
      exact ha (funext hall)
    rcases hex with ⟨i₀, hi₀⟩
    exact Finset.prod_eq_zero (Finset.mem_univ i₀) (by simp [hi₀])

/-- Unitary discrete Fourier transform matrix on `Fin m → ZMod ℓ` (`v1` §4.1). -/
noncomputable def oddPrimeDFT (ℓ m : ℕ) :
    Matrix (Fin m → ZMod ℓ) (Fin m → ZMod ℓ) ℂ :=
  fun x y => ((Real.sqrt ((ℓ : ℝ) ^ m) : ℝ) : ℂ)⁻¹ *
    oddPrimeChar ℓ (∑ i : Fin m, x i * y i)

private lemma oddPrimeDFT_norm_sq {ℓ m : ℕ} (hℓ : 0 < ℓ) :
    (((Real.sqrt ((ℓ : ℝ) ^ m) : ℝ) : ℂ)⁻¹) * (((Real.sqrt ((ℓ : ℝ) ^ m) : ℝ) : ℂ)⁻¹) =
      ((ℓ : ℂ) ^ m)⁻¹ := by
  have hnn : (0 : ℝ) ≤ (ℓ : ℝ) ^ m := by positivity
  rw [← mul_inv, ← Complex.ofReal_mul, Real.mul_self_sqrt hnn]
  push_cast; rfl

/-- **Unitarity of `oddPrimeDFT ℓ m` (`U * Uᴴ = 1` and `Uᴴ * U = 1`):** -/
theorem oddPrimeDFT_unitary {ℓ m : ℕ} (hℓ : 0 < ℓ) :
    haveI : NeZero ℓ := ⟨hℓ.ne'⟩
    oddPrimeDFT ℓ m * (oddPrimeDFT ℓ m)ᴴ = 1 ∧
    (oddPrimeDFT ℓ m)ᴴ * oddPrimeDFT ℓ m = 1 := by
  have : NeZero ℓ := ⟨hℓ.ne'⟩
  have hℓm : (ℓ : ℂ) ^ m ≠ 0 := pow_ne_zero m (Nat.cast_ne_zero.mpr hℓ.ne')
  have hsymm : (oddPrimeDFT ℓ m).transpose = oddPrimeDFT ℓ m := by
    ext x y
    dsimp [oddPrimeDFT, Matrix.transpose_apply]
    congr 2; refine Finset.sum_congr rfl fun i _ => mul_comm _ _
  have hUUH : oddPrimeDFT ℓ m * (oddPrimeDFT ℓ m)ᴴ = 1 := by
    ext x z
    rw [Matrix.mul_apply, Matrix.one_apply]
    have hterm : ∀ y : Fin m → ZMod ℓ,
        oddPrimeDFT ℓ m x y * (oddPrimeDFT ℓ m)ᴴ y z =
          ((ℓ : ℂ) ^ m)⁻¹ * oddPrimeChar ℓ (∑ i : Fin m, (x i - z i) * y i) := fun y => by
      dsimp only [oddPrimeDFT, Matrix.conjTranspose_apply]
      rw [star_mul', Complex.star_def, Complex.conj_inv, Complex.conj_ofReal,
        ← Complex.star_def, ← oddPrimeChar_neg hℓ]
      have hmul : (((Real.sqrt ((ℓ : ℝ) ^ m) : ℝ) : ℂ)⁻¹ * oddPrimeChar ℓ (∑ i, x i * y i)) *
          ((((Real.sqrt ((ℓ : ℝ) ^ m) : ℝ) : ℂ)⁻¹) * oddPrimeChar ℓ (-(∑ i, z i * y i))) =
          ((((Real.sqrt ((ℓ : ℝ) ^ m) : ℝ) : ℂ)⁻¹) * (((Real.sqrt ((ℓ : ℝ) ^ m) : ℝ) : ℂ)⁻¹)) *
            (oddPrimeChar ℓ (∑ i, x i * y i) * oddPrimeChar ℓ (-(∑ i, z i * y i))) := by ring
      rw [hmul, oddPrimeDFT_norm_sq hℓ, ← oddPrimeChar_add hℓ]
      congr 2
      rw [← sub_eq_add_neg, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun i _ => by ring
    simp_rw [hterm]
    rw [← Finset.mul_sum, oddPrimeChar_dot_sum_eq_ite hℓ (fun i => x i - z i)]
    have hiff : (fun i => x i - z i) = 0 ↔ x = z := by
      constructor
      · intro h; funext i; exact sub_eq_zero.mp (congrFun h i)
      · rintro rfl; funext i; exact sub_self _
    by_cases hxz : x = z
    · rw [hiff.mpr hxz]
      simp only [hxz, ↓reduceIte, inv_mul_cancel₀ hℓm]
    · have hne : (fun i => x i - z i) ≠ 0 := mt hiff.mp hxz
      simp only [hxz, hne, ↓reduceIte, mul_zero]
  have hUHU : (oddPrimeDFT ℓ m)ᴴ * oddPrimeDFT ℓ m = 1 := by
    ext x z
    rw [Matrix.mul_apply, Matrix.one_apply]
    have hterm : ∀ y : Fin m → ZMod ℓ,
        (oddPrimeDFT ℓ m)ᴴ x y * oddPrimeDFT ℓ m y z =
          ((ℓ : ℂ) ^ m)⁻¹ * oddPrimeChar ℓ (∑ i : Fin m, (z i - x i) * y i) := fun y => by
      dsimp only [oddPrimeDFT, Matrix.conjTranspose_apply]
      rw [star_mul', Complex.star_def, Complex.conj_inv, Complex.conj_ofReal,
        ← Complex.star_def, ← oddPrimeChar_neg hℓ]
      have hmul : ((((Real.sqrt ((ℓ : ℝ) ^ m) : ℝ) : ℂ)⁻¹) * oddPrimeChar ℓ (-(∑ i, y i * x i))) *
          ((((Real.sqrt ((ℓ : ℝ) ^ m) : ℝ) : ℂ)⁻¹) * oddPrimeChar ℓ (∑ i, y i * z i)) =
          ((((Real.sqrt ((ℓ : ℝ) ^ m) : ℝ) : ℂ)⁻¹) * (((Real.sqrt ((ℓ : ℝ) ^ m) : ℝ) : ℂ)⁻¹)) *
            (oddPrimeChar ℓ (∑ i, y i * z i) * oddPrimeChar ℓ (-(∑ i, y i * x i))) := by ring
      rw [hmul, oddPrimeDFT_norm_sq hℓ, ← oddPrimeChar_add hℓ]
      congr 2
      rw [← sub_eq_add_neg, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun i _ => by ring
    simp_rw [hterm]
    rw [← Finset.mul_sum, oddPrimeChar_dot_sum_eq_ite hℓ (fun i => z i - x i)]
    have hiff : (fun i => z i - x i) = 0 ↔ x = z := by
      constructor
      · intro h; funext i; exact (sub_eq_zero.mp (congrFun h i)).symm
      · rintro rfl; funext i; exact sub_self _
    by_cases hxz : x = z
    · rw [hiff.mpr hxz]
      simp only [hxz, ↓reduceIte, inv_mul_cancel₀ hℓm]
    · have hne : (fun i => z i - x i) ≠ 0 := mt hiff.mp hxz
      simp only [hxz, hne, ↓reduceIte, mul_zero]
  exact ⟨hUUH, hUHU⟩

/-- **Square of `oddPrimeDFT ℓ m` Negates Labels (`(U * U) x y = δ_{x, -y}`):** -/
theorem oddPrimeDFT_sq_neg {ℓ m : ℕ} (hℓ : 0 < ℓ) (x z : Fin m → ZMod ℓ) :
    haveI : NeZero ℓ := ⟨hℓ.ne'⟩
    (oddPrimeDFT ℓ m * oddPrimeDFT ℓ m) x z = if x = -z then 1 else 0 := by
  have : NeZero ℓ := ⟨hℓ.ne'⟩
  have hℓm : (ℓ : ℂ) ^ m ≠ 0 := pow_ne_zero m (Nat.cast_ne_zero.mpr hℓ.ne')
  rw [Matrix.mul_apply]
  have hterm : ∀ y : Fin m → ZMod ℓ,
      oddPrimeDFT ℓ m x y * oddPrimeDFT ℓ m y z =
        ((ℓ : ℂ) ^ m)⁻¹ * oddPrimeChar ℓ (∑ i : Fin m, (x i + z i) * y i) := fun y => by
    dsimp only [oddPrimeDFT]
    have hmul : (((Real.sqrt ((ℓ : ℝ) ^ m) : ℝ) : ℂ)⁻¹ * oddPrimeChar ℓ (∑ i, x i * y i)) *
        ((((Real.sqrt ((ℓ : ℝ) ^ m) : ℝ) : ℂ)⁻¹) * oddPrimeChar ℓ (∑ i, y i * z i)) =
        ((((Real.sqrt ((ℓ : ℝ) ^ m) : ℝ) : ℂ)⁻¹) * (((Real.sqrt ((ℓ : ℝ) ^ m) : ℝ) : ℂ)⁻¹)) *
          (oddPrimeChar ℓ (∑ i, x i * y i) * oddPrimeChar ℓ (∑ i, y i * z i)) := by ring
    rw [hmul, oddPrimeDFT_norm_sq hℓ, ← oddPrimeChar_add hℓ]
    congr 2
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => by ring
  simp_rw [hterm]
  rw [← Finset.mul_sum, oddPrimeChar_dot_sum_eq_ite hℓ (fun i => x i + z i)]
  have hiff : (fun i => x i + z i) = 0 ↔ x = -z := by
    constructor
    · intro h; funext i; exact eq_neg_of_add_eq_zero_left (congrFun h i)
    · rintro rfl; funext i; exact neg_add_cancel _
  by_cases hxz : x = -z
  · rw [hiff.mpr hxz]
    simp only [hxz, ↓reduceIte, inv_mul_cancel₀ hℓm]
  · have hne : (fun i => x i + z i) ≠ 0 := mt hiff.mp hxz
    simp only [hxz, hne, ↓reduceIte, mul_zero]

/-- **Shear Inverse-Transpose Identity Under Opposite Fourier Transforms (`v1` §4.1):**
Summing opposite DFTs on `(u, u + f x)` over `u : Fin m₂ → ZMod ℓ` leaves the phase
`oddPrimeChar ℓ (∑ j, z j * f x j)` when `z = w` (and `0` otherwise); for a linear shear
`f x = A.mulVec x`, the combined `(x, u)`-sum shifts the `x`-frequency by `Aᵀ.mulVec z`! -/
theorem oddPrimeDFT_shear_inv_transpose {ℓ m₁ m₂ : ℕ} (hℓ : 0 < ℓ)
    (f : (Fin m₁ → ZMod ℓ) → (Fin m₂ → ZMod ℓ))
    (x : Fin m₁ → ZMod ℓ) (z w : Fin m₂ → ZMod ℓ) :
    haveI : NeZero ℓ := ⟨hℓ.ne'⟩
    (∑ u : Fin m₂ → ZMod ℓ,
      oddPrimeDFT ℓ m₂ z (u + f x) * star (oddPrimeDFT ℓ m₂ w u)) =
      if z = w then oddPrimeChar ℓ (∑ j : Fin m₂, z j * f x j) else 0 := by
  have : NeZero ℓ := ⟨hℓ.ne'⟩
  have hℓm : (ℓ : ℂ) ^ m₂ ≠ 0 := pow_ne_zero m₂ (Nat.cast_ne_zero.mpr hℓ.ne')
  have hterm : ∀ u : Fin m₂ → ZMod ℓ,
      oddPrimeDFT ℓ m₂ z (u + f x) * star (oddPrimeDFT ℓ m₂ w u) =
        (((ℓ : ℂ) ^ m₂)⁻¹ * oddPrimeChar ℓ (∑ j : Fin m₂, z j * f x j)) *
          oddPrimeChar ℓ (∑ j : Fin m₂, (z j - w j) * u j) := fun u => by
    dsimp only [oddPrimeDFT]
    rw [star_mul', Complex.star_def, Complex.conj_inv, Complex.conj_ofReal,
      ← Complex.star_def, ← oddPrimeChar_neg hℓ]
    have hsplit : (∑ j : Fin m₂, z j * (u + f x) j) =
        (∑ j : Fin m₂, z j * u j) + (∑ j : Fin m₂, z j * f x j) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun j _ => by simp [mul_add]
    rw [hsplit, oddPrimeChar_add hℓ]
    have hmul : (((Real.sqrt ((ℓ : ℝ) ^ m₂) : ℝ) : ℂ)⁻¹ *
          (oddPrimeChar ℓ (∑ j, z j * u j) * oddPrimeChar ℓ (∑ j, z j * f x j))) *
        ((((Real.sqrt ((ℓ : ℝ) ^ m₂) : ℝ) : ℂ)⁻¹) * oddPrimeChar ℓ (-(∑ j, w j * u j))) =
        (((((Real.sqrt ((ℓ : ℝ) ^ m₂) : ℝ) : ℂ)⁻¹) * (((Real.sqrt ((ℓ : ℝ) ^ m₂) : ℝ) : ℂ)⁻¹)) *
          oddPrimeChar ℓ (∑ j, z j * f x j)) *
          (oddPrimeChar ℓ (∑ j, z j * u j) * oddPrimeChar ℓ (-(∑ j, w j * u j))) := by ring
    rw [hmul, oddPrimeDFT_norm_sq hℓ, ← oddPrimeChar_add hℓ]
    congr 2
    rw [← sub_eq_add_neg, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun j _ => by ring
  simp_rw [hterm]
  rw [← Finset.mul_sum, oddPrimeChar_dot_sum_eq_ite hℓ (fun j => z j - w j)]
  have hiff : (fun j => z j - w j) = 0 ↔ z = w := by
    constructor
    · intro h; funext j; exact sub_eq_zero.mp (congrFun h j)
    · rintro rfl; funext j; exact sub_self _
  by_cases hzw : z = w
  · rw [hiff.mpr hzw]
    simp only [hzw, ↓reduceIte]
    calc (((ℓ : ℂ) ^ m₂)⁻¹ * oddPrimeChar ℓ (∑ j, w j * f x j)) * (ℓ : ℂ) ^ m₂
        = (((ℓ : ℂ) ^ m₂)⁻¹ * (ℓ : ℂ) ^ m₂) * oddPrimeChar ℓ (∑ j, w j * f x j) := by ring
      _ = oddPrimeChar ℓ (∑ j, w j * f x j) := by rw [inv_mul_cancel₀ hℓm, one_mul]
  · have hne : (fun j => z j - w j) ≠ 0 := mt hiff.mp hzw
    simp only [hzw, hne, ↓reduceIte, mul_zero]

theorem oddPrimeDFT_linear_shear_inv_transpose {ℓ m₁ m₂ : ℕ} (hℓ : 0 < ℓ)
    (A : Matrix (Fin m₂) (Fin m₁) (ZMod ℓ))
    (p q : Fin m₁ → ZMod ℓ) (z w : Fin m₂ → ZMod ℓ) :
    haveI : NeZero ℓ := ⟨hℓ.ne'⟩
    (∑ x : Fin m₁ → ZMod ℓ, ∑ u : Fin m₂ → ZMod ℓ,
      star (oddPrimeDFT ℓ m₁ p x) * oddPrimeDFT ℓ m₁ q x *
        (oddPrimeDFT ℓ m₂ z (u + A.mulVec x) * star (oddPrimeDFT ℓ m₂ w u))) =
      if z = w ∧ p = q + A.transpose.mulVec z then 1 else 0 := by
  have : NeZero ℓ := ⟨hℓ.ne'⟩
  have hℓm₁ : (ℓ : ℂ) ^ m₁ ≠ 0 := pow_ne_zero m₁ (Nat.cast_ne_zero.mpr hℓ.ne')
  have hinner : ∀ x : Fin m₁ → ZMod ℓ,
      (∑ u : Fin m₂ → ZMod ℓ,
        star (oddPrimeDFT ℓ m₁ p x) * oddPrimeDFT ℓ m₁ q x *
          (oddPrimeDFT ℓ m₂ z (u + A.mulVec x) * star (oddPrimeDFT ℓ m₂ w u))) =
      (star (oddPrimeDFT ℓ m₁ p x) * oddPrimeDFT ℓ m₁ q x) *
        (if z = w then oddPrimeChar ℓ (∑ j : Fin m₂, z j * A.mulVec x j) else 0) := fun x => by
    rw [← Finset.mul_sum, oddPrimeDFT_shear_inv_transpose hℓ A.mulVec x z w]
  simp_rw [hinner]
  by_cases hzw : z = w
  · simp only [hzw, ↓reduceIte, true_and]
    have hadj : ∀ x : Fin m₁ → ZMod ℓ,
        (∑ j : Fin m₂, w j * A.mulVec x j) = ∑ i : Fin m₁, (A.transpose.mulVec w i) * x i := fun x => by
      simp_rw [Matrix.mulVec, dotProduct, Finset.mul_sum, Finset.sum_mul, Matrix.transpose_apply]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
    have hterm : ∀ x : Fin m₁ → ZMod ℓ,
        (star (oddPrimeDFT ℓ m₁ p x) * oddPrimeDFT ℓ m₁ q x) *
          oddPrimeChar ℓ (∑ j : Fin m₂, w j * A.mulVec x j) =
        ((ℓ : ℂ) ^ m₁)⁻¹ *
          oddPrimeChar ℓ (∑ i : Fin m₁, (q i + A.transpose.mulVec w i - p i) * x i) := fun x => by
      rw [hadj x]
      dsimp only [oddPrimeDFT]
      rw [star_mul', Complex.star_def, Complex.conj_inv, Complex.conj_ofReal,
        ← Complex.star_def, ← oddPrimeChar_neg hℓ]
      have hmul : (((((Real.sqrt ((ℓ : ℝ) ^ m₁) : ℝ) : ℂ)⁻¹) * oddPrimeChar ℓ (-(∑ i, p i * x i))) *
            ((((Real.sqrt ((ℓ : ℝ) ^ m₁) : ℝ) : ℂ)⁻¹) * oddPrimeChar ℓ (∑ i, q i * x i))) *
          oddPrimeChar ℓ (∑ i, A.transpose.mulVec w i * x i) =
          ((((Real.sqrt ((ℓ : ℝ) ^ m₁) : ℝ) : ℂ)⁻¹) * (((Real.sqrt ((ℓ : ℝ) ^ m₁) : ℝ) : ℂ)⁻¹)) *
            ((oddPrimeChar ℓ (∑ i, q i * x i) * oddPrimeChar ℓ (∑ i, A.transpose.mulVec w i * x i)) *
              oddPrimeChar ℓ (-(∑ i, p i * x i))) := by ring
      rw [hmul, oddPrimeDFT_norm_sq hℓ, ← oddPrimeChar_add hℓ, ← oddPrimeChar_add hℓ]
      congr 2
      rw [← sub_eq_add_neg, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun i _ => by ring
    simp_rw [hterm]
    rw [← Finset.mul_sum, oddPrimeChar_dot_sum_eq_ite hℓ (fun i => q i + A.transpose.mulVec w i - p i)]
    have hiff : (fun i => q i + A.transpose.mulVec w i - p i) = 0 ↔ p = q + A.transpose.mulVec w := by
      constructor
      · intro h; funext i; exact (sub_eq_zero.mp (congrFun h i)).symm
      · rintro rfl; funext i; exact sub_self _
    by_cases hpq : p = q + A.transpose.mulVec w
    · rw [hiff.mpr hpq]
      simp only [hpq, ↓reduceIte, inv_mul_cancel₀ hℓm₁]
    · have hne : (fun i => q i + A.transpose.mulVec w i - p i) ≠ 0 := mt hiff.mp hpq
      simp only [hpq, hne, ↓reduceIte, mul_zero]
  · simp [hzw]

/-- **Explicit `q = p - Aᵀ z` Inverse-Transpose Convention (`v1` §4.1):** -/
theorem oddPrimeDFT_linear_shear_inv_transpose_sub {ℓ m₁ m₂ : ℕ} (hℓ : 0 < ℓ)
    (A : Matrix (Fin m₂) (Fin m₁) (ZMod ℓ))
    (p q : Fin m₁ → ZMod ℓ) (z w : Fin m₂ → ZMod ℓ) :
    haveI : NeZero ℓ := ⟨hℓ.ne'⟩
    (∑ x : Fin m₁ → ZMod ℓ, ∑ u : Fin m₂ → ZMod ℓ,
      star (oddPrimeDFT ℓ m₁ p x) * oddPrimeDFT ℓ m₁ q x *
        (oddPrimeDFT ℓ m₂ z (u + A.mulVec x) * star (oddPrimeDFT ℓ m₂ w u))) =
      if z = w ∧ q = p - A.transpose.mulVec z then 1 else 0 := by
  rw [oddPrimeDFT_linear_shear_inv_transpose hℓ A p q z w]
  have heq : (p = q + A.transpose.mulVec z) ↔ (q = p - A.transpose.mulVec z) := by
    constructor
    · intro h; rw [h, add_sub_cancel_right]
    · intro h; rw [h, sub_add_cancel]
  simp [heq]

/-- **Field Trace Pairing in Dual Bases (`v1` §4.1):**
For a finite field `K` over `ZMod ℓ` (`ℓ` prime) and any `ZMod ℓ`-basis `b` of `K`, expanding the
first leg in `b` and the second leg in the trace-dual basis `b.traceDual` converts
`Tr_{K/𝔽_ℓ}(x * y)` into the standard dot product on `Fin m → ZMod ℓ`. -/
theorem trace_mul_eq_dual_basis_dot {ℓ m : ℕ} [Fact (Nat.Prime ℓ)]
    {K : Type*} [Field K] [Finite K] [Algebra (ZMod ℓ) K]
    (b : Module.Basis (Fin m) (ZMod ℓ) K) (x y : K) :
    Algebra.trace (ZMod ℓ) K (x * y) =
      ∑ i : Fin m, b.repr x i * b.traceDual.repr y i := by
  have hx : x = ∑ i : Fin m, (b.repr x i) • b i := (b.sum_repr x).symm
  have hy : y = ∑ j : Fin m, (b.traceDual.repr y j) • b.traceDual j :=
    (b.traceDual.sum_repr y).symm
  conv_lhs => rw [hx, hy]
  rw [Finset.sum_mul]
  simp_rw [Finset.mul_sum, smul_mul_smul_comm, map_sum, LinearMap.map_smul, smul_eq_mul,
    Module.Basis.trace_mul_traceDual]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp

/-- Unitary discrete Fourier transform on a finite field `K` over `ZMod ℓ` using the field trace
form `Tr_{K/𝔽_ℓ}(x * y)` (`v1` §4.1). -/
noncomputable def finiteFieldTraceDFT (ℓ : ℕ) (K : Type*)
    [Field K] [Fintype K] [Algebra (ZMod ℓ) K] : Matrix K K ℂ :=
  fun x y => ((Real.sqrt (Fintype.card K : ℝ) : ℝ) : ℂ)⁻¹ *
    oddPrimeChar ℓ (Algebra.trace (ZMod ℓ) K (x * y))

/-- **Exact Dual-Basis Identification of `finiteFieldTraceDFT` with `oddPrimeDFT`:** -/
theorem finiteFieldTraceDFT_eq_oddPrimeDFT_dualBasis {ℓ m : ℕ} [Fact (Nat.Prime ℓ)]
    {K : Type*} [Field K] [Fintype K] [Algebra (ZMod ℓ) K]
    (b : Module.Basis (Fin m) (ZMod ℓ) K) (x y : K) :
    finiteFieldTraceDFT ℓ K x y =
      oddPrimeDFT ℓ m (fun i => b.repr x i) (fun i => b.traceDual.repr y i) := by
  have hcard : Fintype.card K = ℓ ^ m := by
    rw [Module.card_eq_pow_finrank (K := ZMod ℓ) (V := K), ZMod.card,
      Module.finrank_eq_card_basis b, Fintype.card_fin]
  unfold finiteFieldTraceDFT oddPrimeDFT
  rw [hcard, trace_mul_eq_dual_basis_dot b x y]
  push_cast
  rfl

/-- **Unitarity of `finiteFieldTraceDFT ℓ K` (`U * Uᴴ = 1` and `Uᴴ * U = 1`):** -/
theorem finiteFieldTraceDFT_unitary {ℓ : ℕ} [Fact (Nat.Prime ℓ)]
    {K : Type*} [Field K] [Fintype K] [Algebra (ZMod ℓ) K] [DecidableEq K] :
    finiteFieldTraceDFT ℓ K * (finiteFieldTraceDFT ℓ K)ᴴ = 1 ∧
    (finiteFieldTraceDFT ℓ K)ᴴ * finiteFieldTraceDFT ℓ K = 1 := by
  have hℓ : 0 < ℓ := (Fact.out : Nat.Prime ℓ).pos
  have : NeZero ℓ := ⟨hℓ.ne'⟩
  set m := Module.finrank (ZMod ℓ) K
  let b : Module.Basis (Fin m) (ZMod ℓ) K := Module.finBasis (ZMod ℓ) K
  let e₁ : K ≃ (Fin m → ZMod ℓ) := b.equivFun.toEquiv
  let e₂ : K ≃ (Fin m → ZMod ℓ) := b.traceDual.equivFun.toEquiv
  have hU := oddPrimeDFT_unitary (m := m) hℓ
  constructor
  · ext x z
    rw [Matrix.mul_apply, Matrix.one_apply]
    have hterm : ∀ y : K,
        finiteFieldTraceDFT ℓ K x y * (finiteFieldTraceDFT ℓ K)ᴴ y z =
          oddPrimeDFT ℓ m (e₁ x) (e₂ y) * (oddPrimeDFT ℓ m)ᴴ (e₂ y) (e₁ z) := fun y => by
      dsimp only [Matrix.conjTranspose_apply, e₁, e₂, LinearEquiv.coe_toEquiv,
        Module.Basis.equivFun_apply]
      rw [finiteFieldTraceDFT_eq_oddPrimeDFT_dualBasis b x y,
        finiteFieldTraceDFT_eq_oddPrimeDFT_dualBasis b z y]
    simp_rw [hterm]
    rw [Equiv.sum_comp e₂
      (fun u => oddPrimeDFT ℓ m (e₁ x) u * (oddPrimeDFT ℓ m)ᴴ u (e₁ z))]
    change (oddPrimeDFT ℓ m * (oddPrimeDFT ℓ m)ᴴ) (e₁ x) (e₁ z) = if x = z then 1 else 0
    rw [hU.1, Matrix.one_apply]
    simp [e₁.injective.eq_iff]
  · ext x z
    rw [Matrix.mul_apply, Matrix.one_apply]
    have hterm : ∀ y : K,
        (finiteFieldTraceDFT ℓ K)ᴴ x y * finiteFieldTraceDFT ℓ K y z =
          (oddPrimeDFT ℓ m)ᴴ (e₂ x) (e₁ y) * oddPrimeDFT ℓ m (e₁ y) (e₂ z) := fun y => by
      dsimp only [Matrix.conjTranspose_apply, e₁, e₂, LinearEquiv.coe_toEquiv,
        Module.Basis.equivFun_apply]
      rw [finiteFieldTraceDFT_eq_oddPrimeDFT_dualBasis b y x,
        finiteFieldTraceDFT_eq_oddPrimeDFT_dualBasis b y z]
    simp_rw [hterm]
    rw [Equiv.sum_comp e₁
      (fun u => (oddPrimeDFT ℓ m)ᴴ (e₂ x) u * oddPrimeDFT ℓ m u (e₂ z))]
    change ((oddPrimeDFT ℓ m)ᴴ * oddPrimeDFT ℓ m) (e₂ x) (e₂ z) = if x = z then 1 else 0
    rw [hU.2, Matrix.one_apply]
    simp [e₂.injective.eq_iff]

/-- **Square of `finiteFieldTraceDFT ℓ K` Negates Labels (`(U * U) x z = δ_{x, -z}`):**
Uses primal coordinates `b` on the outer legs and swaps the two bases via trace symmetry on the
second factor so the shared middle index `y` uses `b.traceDual` in both factors (no self-dual basis
needed). -/
theorem finiteFieldTraceDFT_sq_neg {ℓ : ℕ} [Fact (Nat.Prime ℓ)]
    {K : Type*} [Field K] [Fintype K] [Algebra (ZMod ℓ) K] [DecidableEq K] (x z : K) :
    (finiteFieldTraceDFT ℓ K * finiteFieldTraceDFT ℓ K) x z = if x = -z then 1 else 0 := by
  have hℓ : 0 < ℓ := (Fact.out : Nat.Prime ℓ).pos
  have : NeZero ℓ := ⟨hℓ.ne'⟩
  set m := Module.finrank (ZMod ℓ) K
  let b : Module.Basis (Fin m) (ZMod ℓ) K := Module.finBasis (ZMod ℓ) K
  let e₁ : K ≃ (Fin m → ZMod ℓ) := b.equivFun.toEquiv
  let e₂ : K ≃ (Fin m → ZMod ℓ) := b.traceDual.equivFun.toEquiv
  rw [Matrix.mul_apply]
  have hsymm_odd : ∀ u v : Fin m → ZMod ℓ, oddPrimeDFT ℓ m u v = oddPrimeDFT ℓ m v u := fun u v => by
    unfold oddPrimeDFT
    congr 2
    exact Finset.sum_congr rfl fun i _ => mul_comm _ _
  have hsymm_K : ∀ a c : K, finiteFieldTraceDFT ℓ K a c = finiteFieldTraceDFT ℓ K c a := fun a c => by
    unfold finiteFieldTraceDFT
    rw [mul_comm a c]
  have hterm : ∀ y : K,
      finiteFieldTraceDFT ℓ K x y * finiteFieldTraceDFT ℓ K y z =
        oddPrimeDFT ℓ m (e₁ x) (e₂ y) * oddPrimeDFT ℓ m (e₂ y) (e₁ z) := fun y => by
    have h1 : finiteFieldTraceDFT ℓ K x y = oddPrimeDFT ℓ m (e₁ x) (e₂ y) :=
      finiteFieldTraceDFT_eq_oddPrimeDFT_dualBasis b x y
    have h2 : finiteFieldTraceDFT ℓ K y z = oddPrimeDFT ℓ m (e₂ y) (e₁ z) := by
      rw [hsymm_K y z, finiteFieldTraceDFT_eq_oddPrimeDFT_dualBasis b z y, hsymm_odd]
      rfl
    rw [h1, h2]
  simp_rw [hterm]
  rw [Equiv.sum_comp e₂ (fun u => oddPrimeDFT ℓ m (e₁ x) u * oddPrimeDFT ℓ m u (e₁ z))]
  change (oddPrimeDFT ℓ m * oddPrimeDFT ℓ m) (e₁ x) (e₁ z) = if x = -z then 1 else 0
  rw [oddPrimeDFT_sq_neg hℓ]
  have hneg : e₁ (-z) = -(e₁ z) := map_neg b.equivFun z
  rw [← hneg]
  simp [e₁.injective.eq_iff]

/-- Unitary trace-form Fourier transform on `Fin n → K` (`v1` §4.1). -/
noncomputable def finiteFieldVecTraceDFT (ℓ : ℕ) (K : Type*) (n : ℕ)
    [Field K] [Fintype K] [Algebra (ZMod ℓ) K] :
    Matrix (Fin n → K) (Fin n → K) ℂ :=
  fun x y => ((Real.sqrt ((Fintype.card K : ℝ) ^ n) : ℝ) : ℂ)⁻¹ *
    oddPrimeChar ℓ (∑ r : Fin n, Algebra.trace (ZMod ℓ) K (x r * y r))

/-- **Exact Dual-Basis Identification of `finiteFieldVecTraceDFT ℓ K n` with `oddPrimeDFT ℓ (n * m)`:** -/
theorem finiteFieldVecTraceDFT_eq_oddPrimeDFT_dualBasis {ℓ m n : ℕ} [Fact (Nat.Prime ℓ)]
    {K : Type*} [Field K] [Fintype K] [Algebra (ZMod ℓ) K]
    (b : Module.Basis (Fin m) (ZMod ℓ) K) (x y : Fin n → K) :
    finiteFieldVecTraceDFT ℓ K n x y =
      oddPrimeDFT ℓ (n * m)
        (fun k => b.repr (x (finProdFinEquiv.symm k).1) (finProdFinEquiv.symm k).2)
        (fun k => b.traceDual.repr (y (finProdFinEquiv.symm k).1) (finProdFinEquiv.symm k).2) := by
  have hcard : Fintype.card K = ℓ ^ m := by
    rw [Module.card_eq_pow_finrank (K := ZMod ℓ) (V := K), ZMod.card,
      Module.finrank_eq_card_basis b, Fintype.card_fin]
  have hpow : ((Fintype.card K : ℝ) ^ n) = (ℓ : ℝ) ^ (n * m) := by
    rw [hcard]
    push_cast
    rw [← pow_mul, mul_comm m n]
  have hdot : (∑ k : Fin (n * m),
      b.repr (x (finProdFinEquiv.symm k).1) (finProdFinEquiv.symm k).2 *
        b.traceDual.repr (y (finProdFinEquiv.symm k).1) (finProdFinEquiv.symm k).2) =
      ∑ r : Fin n, Algebra.trace (ZMod ℓ) K (x r * y r) := by
    rw [← finProdFinEquiv.sum_comp]
    simp_rw [Equiv.symm_apply_apply]
    rw [Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun r _ => (trace_mul_eq_dual_basis_dot b (x r) (y r)).symm
  unfold finiteFieldVecTraceDFT oddPrimeDFT
  rw [hpow, hdot]

private lemma oddPrimeChar_trace_dot_sum_eq_ite {ℓ n : ℕ} [Fact (Nat.Prime ℓ)]
    {K : Type*} [Field K] [Fintype K] [Algebra (ZMod ℓ) K] [DecidableEq K]
    (a : Fin n → K) :
    (∑ x : Fin n → K, oddPrimeChar ℓ (∑ r : Fin n, Algebra.trace (ZMod ℓ) K (a r * x r))) =
      if a = 0 then (Fintype.card K : ℂ) ^ n else 0 := by
  have hℓ : 0 < ℓ := (Fact.out : Nat.Prime ℓ).pos
  have : NeZero ℓ := ⟨hℓ.ne'⟩
  let b := Module.finBasis (ZMod ℓ) K
  let m := Module.finrank (ZMod ℓ) K
  have hcard : Fintype.card K = ℓ ^ m := by
    rw [Module.card_eq_pow_finrank (K := ZMod ℓ) (V := K), ZMod.card]
  let e : (Fin n → K) ≃ (Fin (n * m) → ZMod ℓ) :=
    { toFun := fun x k => b.traceDual.repr (x (finProdFinEquiv.symm k).1) (finProdFinEquiv.symm k).2
      invFun := fun v r => b.traceDual.equivFun.symm (fun i => v (finProdFinEquiv (r, i)))
      left_inv := fun x => by
        funext r
        apply b.traceDual.equivFun.injective
        dsimp only
        rw [LinearEquiv.apply_symm_apply]
        funext i
        dsimp only [Module.Basis.equivFun_apply]
        rw [Equiv.symm_apply_apply]
      right_inv := fun v => by
        funext k
        dsimp only
        change b.traceDual.equivFun (b.traceDual.equivFun.symm
          (fun i => v (finProdFinEquiv ((finProdFinEquiv.symm k).1, i))))
          (finProdFinEquiv.symm k).2 = v k
        rw [LinearEquiv.apply_symm_apply]
        exact congrArg v (Equiv.apply_symm_apply finProdFinEquiv k) }
  let aCoord : Fin (n * m) → ZMod ℓ :=
    fun k => b.repr (a (finProdFinEquiv.symm k).1) (finProdFinEquiv.symm k).2
  have hsum_eq : ∀ x : Fin n → K,
      (∑ r : Fin n, Algebra.trace (ZMod ℓ) K (a r * x r)) =
        ∑ k : Fin (n * m), aCoord k * e x k := fun x => by
    symm
    rw [← finProdFinEquiv.sum_comp, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun r _ => ?_
    rw [trace_mul_eq_dual_basis_dot b (a r) (x r)]
    refine Finset.sum_congr rfl fun i _ => ?_
    dsimp only [aCoord, e, Equiv.coe_fn_mk]
    rw [Equiv.symm_apply_apply]
  simp_rw [hsum_eq]
  rw [Equiv.sum_comp e (fun v => oddPrimeChar ℓ (∑ k : Fin (n * m), aCoord k * v k)),
    oddPrimeChar_dot_sum_eq_ite hℓ aCoord]
  have ha_iff : aCoord = 0 ↔ a = 0 := by
    constructor
    · intro h
      funext r
      apply b.repr.injective
      ext i
      have hk := congrFun h (finProdFinEquiv (r, i))
      dsimp only [aCoord, Pi.zero_apply] at hk
      rw [Equiv.symm_apply_apply] at hk
      simpa using hk
    · rintro rfl
      funext k
      simp [aCoord]
  have hpow : (ℓ : ℂ) ^ (n * m) = (Fintype.card K : ℂ) ^ n := by
    rw [hcard]
    push_cast
    rw [← pow_mul, mul_comm m n]
  by_cases ha : a = 0
  · rw [ha_iff.mpr ha]
    simp [ha, hpow]
  · have hne : aCoord ≠ 0 := mt ha_iff.mp ha
    simp [ha, hne]

private lemma finiteFieldVecTraceDFT_norm_sq {ℓ n : ℕ} [Fact (Nat.Prime ℓ)]
    {K : Type*} [Field K] [Fintype K] [Algebra (ZMod ℓ) K] :
    (((Real.sqrt ((Fintype.card K : ℝ) ^ n) : ℝ) : ℂ)⁻¹) *
      (((Real.sqrt ((Fintype.card K : ℝ) ^ n) : ℝ) : ℂ)⁻¹) =
      ((Fintype.card K : ℂ) ^ n)⁻¹ := by
  have hnn : (0 : ℝ) ≤ (Fintype.card K : ℝ) ^ n := by positivity
  rw [← mul_inv, ← Complex.ofReal_mul, Real.mul_self_sqrt hnn]
  push_cast; rfl

/-- **Unitarity of `finiteFieldVecTraceDFT ℓ K n` (`U * Uᴴ = 1` and `Uᴴ * U = 1`):** -/
theorem finiteFieldVecTraceDFT_unitary {ℓ n : ℕ} [Fact (Nat.Prime ℓ)]
    {K : Type*} [Field K] [Fintype K] [Algebra (ZMod ℓ) K] [DecidableEq K] :
    finiteFieldVecTraceDFT ℓ K n * (finiteFieldVecTraceDFT ℓ K n)ᴴ = 1 ∧
    (finiteFieldVecTraceDFT ℓ K n)ᴴ * finiteFieldVecTraceDFT ℓ K n = 1 := by
  have hℓ : 0 < ℓ := (Fact.out : Nat.Prime ℓ).pos
  have hKpos : 0 < Fintype.card K := Fintype.card_pos
  have hKn : (Fintype.card K : ℂ) ^ n ≠ 0 := pow_ne_zero n (Nat.cast_ne_zero.mpr hKpos.ne')
  have hUUH : finiteFieldVecTraceDFT ℓ K n * (finiteFieldVecTraceDFT ℓ K n)ᴴ = 1 := by
    ext x z
    rw [Matrix.mul_apply, Matrix.one_apply]
    have hterm : ∀ y : Fin n → K,
        finiteFieldVecTraceDFT ℓ K n x y * (finiteFieldVecTraceDFT ℓ K n)ᴴ y z =
          ((Fintype.card K : ℂ) ^ n)⁻¹ *
            oddPrimeChar ℓ (∑ r : Fin n, Algebra.trace (ZMod ℓ) K ((x r - z r) * y r)) := fun y => by
      dsimp only [finiteFieldVecTraceDFT, Matrix.conjTranspose_apply]
      rw [star_mul', Complex.star_def, Complex.conj_inv, Complex.conj_ofReal,
        ← Complex.star_def, ← oddPrimeChar_neg hℓ]
      have hmul : (((Real.sqrt ((Fintype.card K : ℝ) ^ n) : ℝ) : ℂ)⁻¹ *
            oddPrimeChar ℓ (∑ r, Algebra.trace (ZMod ℓ) K (x r * y r))) *
          ((((Real.sqrt ((Fintype.card K : ℝ) ^ n) : ℝ) : ℂ)⁻¹) *
            oddPrimeChar ℓ (-(∑ r, Algebra.trace (ZMod ℓ) K (z r * y r)))) =
          ((((Real.sqrt ((Fintype.card K : ℝ) ^ n) : ℝ) : ℂ)⁻¹) *
            (((Real.sqrt ((Fintype.card K : ℝ) ^ n) : ℝ) : ℂ)⁻¹)) *
            (oddPrimeChar ℓ (∑ r, Algebra.trace (ZMod ℓ) K (x r * y r)) *
              oddPrimeChar ℓ (-(∑ r, Algebra.trace (ZMod ℓ) K (z r * y r)))) := by ring
      rw [hmul, finiteFieldVecTraceDFT_norm_sq (ℓ := ℓ), ← oddPrimeChar_add hℓ]
      congr 2
      rw [← sub_eq_add_neg, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun r _ => by rw [← map_sub, sub_mul]
    simp_rw [hterm]
    rw [← Finset.mul_sum, oddPrimeChar_trace_dot_sum_eq_ite (fun r => x r - z r)]
    have hiff : (fun r => x r - z r) = 0 ↔ x = z := by
      constructor
      · intro h; funext r; exact sub_eq_zero.mp (congrFun h r)
      · rintro rfl; funext r; exact sub_self _
    by_cases hxz : x = z
    · rw [hiff.mpr hxz]
      simp only [hxz, ↓reduceIte, inv_mul_cancel₀ hKn]
    · have hne : (fun r => x r - z r) ≠ 0 := mt hiff.mp hxz
      simp only [hxz, hne, ↓reduceIte, mul_zero]
  have hsymm : (finiteFieldVecTraceDFT ℓ K n).transpose = finiteFieldVecTraceDFT ℓ K n := by
    ext x y
    dsimp [finiteFieldVecTraceDFT, Matrix.transpose_apply]
    congr 2
    refine Finset.sum_congr rfl fun r _ => by rw [mul_comm]
  have hUHU : (finiteFieldVecTraceDFT ℓ K n)ᴴ * finiteFieldVecTraceDFT ℓ K n = 1 := by
    have h1 : ((finiteFieldVecTraceDFT ℓ K n * (finiteFieldVecTraceDFT ℓ K n)ᴴ).transpose) = 1 := by
      rw [hUUH, Matrix.transpose_one]
    rw [Matrix.transpose_mul, hsymm] at h1
    have hstar : (finiteFieldVecTraceDFT ℓ K n)ᴴ.transpose =
        (finiteFieldVecTraceDFT ℓ K n).map star := by
      ext x y; rfl
    have h2 : (finiteFieldVecTraceDFT ℓ K n)ᴴ = (finiteFieldVecTraceDFT ℓ K n).map star := by
      ext x y
      dsimp [Matrix.conjTranspose_apply, Matrix.map_apply]
      have := congrFun (congrFun hsymm x) y
      dsimp [Matrix.transpose_apply] at this
      rw [this]
    rw [hstar, ← h2] at h1
    exact h1
  exact ⟨hUUH, hUHU⟩

/-- **Finite-Field Trace-Form Linear Shear Inverse-Transpose Identity (`q = p - Aᵀ z`, `v1` §4.1):**
For any finite field `K` over `ZMod ℓ` and any `K`-linear shear `u ↦ u + A.mulVec x`, summing
opposite trace-form DFTs gives `1` iff `z = w ∧ q = p - Aᵀ z` (and `0` otherwise). -/
theorem finiteFieldVecTraceDFT_linear_shear_inv_transpose {ℓ n₁ n₂ : ℕ} [Fact (Nat.Prime ℓ)]
    {K : Type*} [Field K] [Fintype K] [Algebra (ZMod ℓ) K] [DecidableEq K]
    (A : Matrix (Fin n₂) (Fin n₁) K)
    (p q : Fin n₁ → K) (z w : Fin n₂ → K) :
    (∑ x : Fin n₁ → K, ∑ u : Fin n₂ → K,
      star (finiteFieldVecTraceDFT ℓ K n₁ p x) * finiteFieldVecTraceDFT ℓ K n₁ q x *
        (finiteFieldVecTraceDFT ℓ K n₂ z (u + A.mulVec x) *
          star (finiteFieldVecTraceDFT ℓ K n₂ w u))) =
      if z = w ∧ q = p - A.transpose.mulVec z then 1 else 0 := by
  have hℓ : 0 < ℓ := (Fact.out : Nat.Prime ℓ).pos
  have hKpos : 0 < Fintype.card K := Fintype.card_pos
  have hKn₁ : (Fintype.card K : ℂ) ^ n₁ ≠ 0 := pow_ne_zero n₁ (Nat.cast_ne_zero.mpr hKpos.ne')
  have hKn₂ : (Fintype.card K : ℂ) ^ n₂ ≠ 0 := pow_ne_zero n₂ (Nat.cast_ne_zero.mpr hKpos.ne')
  have hshear : ∀ x : Fin n₁ → K,
      (∑ u : Fin n₂ → K,
        finiteFieldVecTraceDFT ℓ K n₂ z (u + A.mulVec x) *
          star (finiteFieldVecTraceDFT ℓ K n₂ w u)) =
      if z = w then
        oddPrimeChar ℓ (∑ r : Fin n₂, Algebra.trace (ZMod ℓ) K (z r * A.mulVec x r))
      else 0 := fun x => by
    have hterm : ∀ u : Fin n₂ → K,
        finiteFieldVecTraceDFT ℓ K n₂ z (u + A.mulVec x) *
          star (finiteFieldVecTraceDFT ℓ K n₂ w u) =
        (((Fintype.card K : ℂ) ^ n₂)⁻¹ *
          oddPrimeChar ℓ (∑ r : Fin n₂, Algebra.trace (ZMod ℓ) K (z r * A.mulVec x r))) *
          oddPrimeChar ℓ (∑ r : Fin n₂, Algebra.trace (ZMod ℓ) K ((z r - w r) * u r)) := fun u => by
      dsimp only [finiteFieldVecTraceDFT]
      rw [star_mul', Complex.star_def, Complex.conj_inv, Complex.conj_ofReal,
        ← Complex.star_def, ← oddPrimeChar_neg hℓ]
      have hsplit : (∑ r : Fin n₂, Algebra.trace (ZMod ℓ) K (z r * (u + A.mulVec x) r)) =
          (∑ r : Fin n₂, Algebra.trace (ZMod ℓ) K (z r * u r)) +
          (∑ r : Fin n₂, Algebra.trace (ZMod ℓ) K (z r * A.mulVec x r)) := by
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun r _ => by simp [mul_add, map_add]
      rw [hsplit, oddPrimeChar_add hℓ]
      have hmul : (((Real.sqrt ((Fintype.card K : ℝ) ^ n₂) : ℝ) : ℂ)⁻¹ *
            (oddPrimeChar ℓ (∑ r, Algebra.trace (ZMod ℓ) K (z r * u r)) *
              oddPrimeChar ℓ (∑ r, Algebra.trace (ZMod ℓ) K (z r * A.mulVec x r)))) *
          ((((Real.sqrt ((Fintype.card K : ℝ) ^ n₂) : ℝ) : ℂ)⁻¹) *
            oddPrimeChar ℓ (-(∑ r, Algebra.trace (ZMod ℓ) K (w r * u r)))) =
          (((((Real.sqrt ((Fintype.card K : ℝ) ^ n₂) : ℝ) : ℂ)⁻¹) *
            (((Real.sqrt ((Fintype.card K : ℝ) ^ n₂) : ℝ) : ℂ)⁻¹)) *
            oddPrimeChar ℓ (∑ r, Algebra.trace (ZMod ℓ) K (z r * A.mulVec x r))) *
            (oddPrimeChar ℓ (∑ r, Algebra.trace (ZMod ℓ) K (z r * u r)) *
              oddPrimeChar ℓ (-(∑ r, Algebra.trace (ZMod ℓ) K (w r * u r)))) := by ring
      rw [hmul, finiteFieldVecTraceDFT_norm_sq (ℓ := ℓ), ← oddPrimeChar_add hℓ]
      congr 2
      rw [← sub_eq_add_neg, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun r _ => by rw [← map_sub, sub_mul]
    simp_rw [hterm]
    rw [← Finset.mul_sum, oddPrimeChar_trace_dot_sum_eq_ite (fun r => z r - w r)]
    have hiff : (fun r => z r - w r) = 0 ↔ z = w := by
      constructor
      · intro h; funext r; exact sub_eq_zero.mp (congrFun h r)
      · rintro rfl; funext r; exact sub_self _
    by_cases hzw : z = w
    · rw [hiff.mpr hzw]
      simp only [hzw, ↓reduceIte]
      calc (((Fintype.card K : ℂ) ^ n₂)⁻¹ *
            oddPrimeChar ℓ (∑ r, Algebra.trace (ZMod ℓ) K (w r * A.mulVec x r))) *
              (Fintype.card K : ℂ) ^ n₂
          = (((Fintype.card K : ℂ) ^ n₂)⁻¹ * (Fintype.card K : ℂ) ^ n₂) *
            oddPrimeChar ℓ (∑ r, Algebra.trace (ZMod ℓ) K (w r * A.mulVec x r)) := by ring
        _ = oddPrimeChar ℓ (∑ r, Algebra.trace (ZMod ℓ) K (w r * A.mulVec x r)) := by
            rw [inv_mul_cancel₀ hKn₂, one_mul]
    · have hne : (fun r => z r - w r) ≠ 0 := mt hiff.mp hzw
      simp only [hzw, hne, ↓reduceIte, mul_zero]
  have hinner : ∀ x : Fin n₁ → K,
      (∑ u : Fin n₂ → K,
        star (finiteFieldVecTraceDFT ℓ K n₁ p x) * finiteFieldVecTraceDFT ℓ K n₁ q x *
          (finiteFieldVecTraceDFT ℓ K n₂ z (u + A.mulVec x) *
            star (finiteFieldVecTraceDFT ℓ K n₂ w u))) =
      (star (finiteFieldVecTraceDFT ℓ K n₁ p x) * finiteFieldVecTraceDFT ℓ K n₁ q x) *
        (if z = w then
          oddPrimeChar ℓ (∑ r : Fin n₂, Algebra.trace (ZMod ℓ) K (z r * A.mulVec x r))
        else 0) := fun x => by
    rw [← Finset.mul_sum, hshear x]
  simp_rw [hinner]
  by_cases hzw : z = w
  · simp only [hzw, ↓reduceIte, true_and]
    have hadj : ∀ x : Fin n₁ → K,
        (∑ r : Fin n₂, Algebra.trace (ZMod ℓ) K (w r * A.mulVec x r)) =
          ∑ c : Fin n₁, Algebra.trace (ZMod ℓ) K ((A.transpose.mulVec w c) * x c) := fun x => by
      simp_rw [Matrix.mulVec, dotProduct, Finset.mul_sum, Finset.sum_mul, Matrix.transpose_apply,
        map_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun c _ => Finset.sum_congr rfl fun r _ => by ring_nf
    have hterm : ∀ x : Fin n₁ → K,
        (star (finiteFieldVecTraceDFT ℓ K n₁ p x) * finiteFieldVecTraceDFT ℓ K n₁ q x) *
          oddPrimeChar ℓ (∑ r : Fin n₂, Algebra.trace (ZMod ℓ) K (w r * A.mulVec x r)) =
        ((Fintype.card K : ℂ) ^ n₁)⁻¹ *
          oddPrimeChar ℓ (∑ c : Fin n₁,
            Algebra.trace (ZMod ℓ) K ((q c + A.transpose.mulVec w c - p c) * x c)) := fun x => by
      rw [hadj x]
      dsimp only [finiteFieldVecTraceDFT]
      rw [star_mul', Complex.star_def, Complex.conj_inv, Complex.conj_ofReal,
        ← Complex.star_def, ← oddPrimeChar_neg hℓ]
      have hmul : (((((Real.sqrt ((Fintype.card K : ℝ) ^ n₁) : ℝ) : ℂ)⁻¹) *
            oddPrimeChar ℓ (-(∑ c, Algebra.trace (ZMod ℓ) K (p c * x c)))) *
            ((((Real.sqrt ((Fintype.card K : ℝ) ^ n₁) : ℝ) : ℂ)⁻¹) *
              oddPrimeChar ℓ (∑ c, Algebra.trace (ZMod ℓ) K (q c * x c)))) *
          oddPrimeChar ℓ (∑ c, Algebra.trace (ZMod ℓ) K (A.transpose.mulVec w c * x c)) =
          ((((Real.sqrt ((Fintype.card K : ℝ) ^ n₁) : ℝ) : ℂ)⁻¹) *
            (((Real.sqrt ((Fintype.card K : ℝ) ^ n₁) : ℝ) : ℂ)⁻¹)) *
            ((oddPrimeChar ℓ (∑ c, Algebra.trace (ZMod ℓ) K (q c * x c)) *
              oddPrimeChar ℓ (∑ c, Algebra.trace (ZMod ℓ) K (A.transpose.mulVec w c * x c))) *
              oddPrimeChar ℓ (-(∑ c, Algebra.trace (ZMod ℓ) K (p c * x c)))) := by ring
      rw [hmul, finiteFieldVecTraceDFT_norm_sq (ℓ := ℓ), ← oddPrimeChar_add hℓ,
        ← oddPrimeChar_add hℓ]
      congr 2
      rw [← sub_eq_add_neg, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun c _ => by
        rw [← map_add, ← map_sub]
        congr 1; ring
    simp_rw [hterm]
    rw [← Finset.mul_sum,
      oddPrimeChar_trace_dot_sum_eq_ite (fun c => q c + A.transpose.mulVec w c - p c)]
    have hiff : (fun c => q c + A.transpose.mulVec w c - p c) = 0 ↔
        q = p - A.transpose.mulVec w := by
      constructor
      · intro h
        funext c
        have hc : q c + A.transpose.mulVec w c - p c = 0 := congrFun h c
        have hp : q c + A.transpose.mulVec w c = p c := sub_eq_zero.mp hc
        exact eq_sub_of_add_eq hp
      · rintro rfl
        funext c
        simp
    by_cases hqp : q = p - A.transpose.mulVec w
    · rw [hiff.mpr hqp]
      simp only [hqp, ↓reduceIte, inv_mul_cancel₀ hKn₁]
    · have hne : (fun c => q c + A.transpose.mulVec w c - p c) ≠ 0 := mt hiff.mp hqp
      simp only [hqp, hne, ↓reduceIte, mul_zero]
  · simp [hzw]

/-! ##### Concrete `A §B8` `(W, J, H)` Mask Flattening, Block Orders & Actual `Matrix.rank` -/

/-- Disjoint all-ones block matrix indexed by common class labels `f : α → Z` and `g : β → Z`. -/
def blockOnesMatrix {α β Z R : Type*} [DecidableEq Z] [Zero R] [One R]
    (f : α → Z) (g : β → Z) : Matrix α β R :=
  fun i j => if f i = g j then 1 else 0

/-- **Exact Matrix Rank & Independent Block Rows of a Disjoint All-Ones Block Matrix:**
When every block `z : Z` is nonempty on both sides (`f` and `g` surjective), the block-indicator
matrix `blockOnesMatrix f g` has exact `Matrix.rank = Fintype.card Z` over any commutative ring
with strong rank condition (in particular over `ℂ`), witnessed by `Fintype.card Z` linearly
independent block rows. -/
theorem blockOnesMatrix_rank {α β Z R : Type*}
    [Fintype α] [Fintype β] [Fintype Z] [DecidableEq Z]
    [CommRing R] [StrongRankCondition R]
    (f : α → Z) (g : β → Z)
    (hf : Function.Surjective f) (hg : Function.Surjective g) :
    (blockOnesMatrix (R := R) f g).rank = Fintype.card Z ∧
    ∃ r : Z → α, LinearIndependent R (fun z : Z => (blockOnesMatrix (R := R) f g).row (r z)) := by
  let M : Matrix α β R := blockOnesMatrix f g
  let P : Matrix α Z R := fun i z => if f i = z then 1 else 0
  let Q : Matrix Z β R := fun z j => if z = g j then 1 else 0
  have hPQ : P * Q = M := by
    ext i j
    rw [Matrix.mul_apply]
    simp only [P, Q, M, blockOnesMatrix, mul_ite, mul_one, mul_zero]
    rw [Finset.sum_ite_eq' Finset.univ (g j)]
    simp
  have hle : M.rank ≤ Fintype.card Z := by
    rw [← hPQ]
    exact (Matrix.rank_mul_le_left P Q).trans (Matrix.rank_le_card_width P)
  choose r hr using hf
  choose c hc using hg
  have hsub : M.submatrix r c = (1 : Matrix Z Z R) := by
    ext z₁ z₂
    simp [M, blockOnesMatrix, hr z₁, hc z₂, Matrix.one_apply]
  have hge : Fintype.card Z ≤ M.rank := by
    calc Fintype.card Z = (1 : Matrix Z Z R).rank := (Matrix.rank_one (R := R)).symm
      _ = (M.submatrix r c).rank := by rw [hsub]
      _ ≤ M.rank := Matrix.rank_submatrix_le M r c
  have hli : LinearIndependent R (fun z : Z => M.row (r z)) := by
    rw [Fintype.linearIndependent_iff]
    intro v hv z₀
    have heval := congrFun hv (c z₀)
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at heval
    have hrow : ∀ z : Z, M.row (r z) (c z₀) = if z = z₀ then 1 else 0 := fun z => by
      simp [M, blockOnesMatrix, hr z, hc z₀]
    simp_rw [hrow, mul_ite, mul_one, mul_zero] at heval
    simpa using heval
  exact ⟨le_antisymm hle hge, r, hli⟩

/-- Parameter space `(x, u_W, u_J, u_H)` of the `A §B8` mask code partitioned into opposite-only
pairs `W` (`b - j`), straddling pairs `J` (`j`), and hub-only pairs `H` (`2n - b`). -/
abbrev MaskB8Param (D : Type*) (n : ℕ) (W J H : Type*) :=
  (Fin n → D) × (W → D) × (J → D) × (H → D)

/-- Hub-side ambient word `(x, lab_J_hub, pairs_H)`. -/
abbrev MaskB8HubAmbient (D : Type*) (n : ℕ) (J H : Type*) :=
  (Fin n → D) × (J → D) × (H → D × D)

/-- Opposite-side ambient word `(pairs_W, lab_J_opp)`. -/
abbrev MaskB8OppAmbient (D : Type*) (W J : Type*) :=
  (W → D × D) × (J → D)

/-- Hub-side projection of a masked codeword in `A §B8`: keeps `x`, the straddling hub labels
`u_J + F_J x`, and both legs `(u_H, u_H + F_H x)` of every hub-only pair `H`. -/
def maskB8HubProj {D W J H : Type*} [Add D] {n : ℕ}
    (F_J : (Fin n → D) → (J → D)) (F_H : (Fin n → D) → (H → D))
    (c : MaskB8Param D n W J H) : MaskB8HubAmbient D n J H :=
  (c.1, fun e => c.2.2.1 e + F_J c.1 e, fun e => (c.2.2.2 e, c.2.2.2 e + F_H c.1 e))

/-- Opposite-side projection of a masked codeword in `A §B8`: keeps both legs `(u_W, u_W + F_W x)`
of every opposite-only pair `W`, and the straddling opposite labels `u_J`. -/
def maskB8OppProj {D W J H : Type*} [Add D] {n : ℕ}
    (F_W : (Fin n → D) → (W → D))
    (c : MaskB8Param D n W J H) : MaskB8OppAmbient D W J :=
  (fun e => (c.2.1 e, c.2.1 e + F_W c.1 e), c.2.2.1)

/-- Full codeword map `(hubWord, oppWord)` of the `A §B8` mask code. -/
def maskB8CodeWord {D W J H : Type*} [Add D] {n : ℕ}
    (F_W : (Fin n → D) → (W → D))
    (F_J : (Fin n → D) → (J → D))
    (F_H : (Fin n → D) → (H → D))
    (c : MaskB8Param D n W J H) : MaskB8HubAmbient D n J H × MaskB8OppAmbient D W J :=
  (maskB8HubProj F_J F_H c, maskB8OppProj F_W c)

/-- Common-data block index `z = (F_W(x), opp_J) ∈ range(F_W) × D^J` across the cut (`A p.46`). -/
abbrev MaskB8Class {D W : Type*} {n : ℕ} (F_W : (Fin n → D) → (W → D)) (J : Type*) :=
  Set.range F_W × (J → D)

/-- Class label recovered uniquely from any hub-side word in `range(maskB8HubProj)`. -/
def maskB8HubClass {D W J H : Type*} [AddCommGroup D] {n : ℕ}
    (F_W : (Fin n → D) → (W → D))
    (F_J : (Fin n → D) → (J → D))
    (F_H : (Fin n → D) → (H → D))
    (h : Set.range (maskB8HubProj (W := W) F_J F_H)) : MaskB8Class F_W J :=
  (⟨F_W h.1.1, ⟨h.1.1, rfl⟩⟩, fun e => h.1.2.1 e - F_J h.1.1 e)

/-- Class label recovered uniquely from any opposite-side word in `range(maskB8OppProj)`. -/
def maskB8OppClass {D W J H : Type*} [AddCommGroup D] {n : ℕ}
    (F_W : (Fin n → D) → (W → D))
    (o : Set.range (maskB8OppProj (J := J) (H := H) F_W)) : MaskB8Class F_W J :=
  (⟨fun e => (o.1.1 e).2 - (o.1.1 e).1, by
    rcases o.2 with ⟨c, hc⟩
    refine ⟨c.1, ?_⟩
    funext e
    have he : o.1.1 e = (c.2.1 e, c.2.1 e + F_W c.1 e) := congrFun (congrArg Prod.fst hc.symm) e
    rw [he]
    simp⟩, o.1.2)

/-- Restricted cut-flattening matrix on `range(maskB8HubProj) × range(maskB8OppProj)` with `1` on
compatible codeword pairs and `0` elsewhere. -/
noncomputable def maskB8Flattening {D W J H R : Type*} [Add D] [Zero R] [One R] {n : ℕ}
    (F_W : (Fin n → D) → (W → D))
    (F_J : (Fin n → D) → (J → D))
    (F_H : (Fin n → D) → (H → D)) :
    Matrix (Set.range (maskB8HubProj (W := W) F_J F_H))
      (Set.range (maskB8OppProj (J := J) (H := H) F_W)) R :=
  fun h o =>
    letI := Classical.dec
    if ∃ c : MaskB8Param D n W J H,
        maskB8HubProj F_J F_H c = h.1 ∧ maskB8OppProj F_W c = o.1 then 1 else 0

/-- Full ambient cut-flattening matrix on `MaskB8HubAmbient × MaskB8OppAmbient`. -/
noncomputable def maskB8AmbientFlattening {D W J H R : Type*} [Add D] [Zero R] [One R] {n : ℕ}
    (F_W : (Fin n → D) → (W → D))
    (F_J : (Fin n → D) → (J → D))
    (F_H : (Fin n → D) → (H → D)) :
    Matrix (MaskB8HubAmbient D n J H) (MaskB8OppAmbient D W J) R :=
  fun h o =>
    letI := Classical.dec
    if ∃ c : MaskB8Param D n W J H,
        maskB8HubProj F_J F_H c = h ∧ maskB8OppProj F_W c = o then 1 else 0

/-- **Concrete `A §B8` `(W, J, H)` Block Flattening, Exact Projection Orders & Actual `Matrix.rank`:**
For any forms `F_W, F_J, F_H` on a partition of `2n` pairs into `W` (`b - j`), `J` (`j`), and `H`
(`2n - b`), proves:
1. Full code order `|C| = |D|^{3n}`, hub projection order `|D|^{3n + j - b}`, and opposite
   projection order `|range F_W| * |D|^b`.
2. Exact disjoint all-ones block structure `maskB8Flattening = blockOnesMatrix hubClass oppClass`.
3. Every block `z = (y, opp_J) ∈ range(F_W) × D^J` has nonempty opposite side of exact order
   `|D|^{b - j}` and nonempty hub side of exact order `|{x | F_W x = y}| * |D|^{2n - b}`.
4. Actual `Matrix.rank` of BOTH the restricted and full ambient flattening matrices equals
   `|range F_W| * |D|^j` (over any commutative ring with strong rank condition, e.g. `ℂ`),
   witnessed by linearly independent block rows. -/
theorem maskB8_flattening_block_structure_and_rank
    {D W J H R : Type*}
    [AddCommGroup D] [Fintype D] [DecidableEq D]
    [Fintype W] [Fintype J] [Fintype H]
    [DecidableEq W] [DecidableEq J] [DecidableEq H]
    [CommRing R] [StrongRankCondition R]
    {n b j : ℕ}
    (hj : j ≤ b) (hb : b ≤ 2 * n)
    (hW : Fintype.card W = b - j) (hJ : Fintype.card J = j) (hH : Fintype.card H = 2 * n - b)
    (F_W : (Fin n → D) → (W → D))
    (F_J : (Fin n → D) → (J → D))
    (F_H : (Fin n → D) → (H → D)) :
    Nat.card (Set.range (maskB8CodeWord F_W F_J F_H)) = (Fintype.card D) ^ (3 * n) ∧
    Nat.card (Set.range (maskB8HubProj (W := W) F_J F_H)) = (Fintype.card D) ^ (3 * n + j - b) ∧
    Nat.card (Set.range (maskB8OppProj (J := J) (H := H) F_W)) =
      Nat.card (Set.range F_W) * (Fintype.card D) ^ b ∧
    maskB8Flattening (R := R) F_W F_J F_H =
      blockOnesMatrix (R := R) (maskB8HubClass F_W F_J F_H) (maskB8OppClass F_W) ∧
    (∀ z : MaskB8Class F_W J,
      Nat.card {o : Set.range (maskB8OppProj (J := J) (H := H) F_W) //
        maskB8OppClass F_W o = z} = (Fintype.card D) ^ (b - j) ∧
      Nat.card {h : Set.range (maskB8HubProj (W := W) F_J F_H) //
        maskB8HubClass F_W F_J F_H h = z} =
        Nat.card {x : Fin n → D // F_W x = z.1.1} * (Fintype.card D) ^ (2 * n - b)) ∧
    (maskB8Flattening (R := R) F_W F_J F_H).rank =
      Nat.card (Set.range F_W) * (Fintype.card D) ^ j ∧
    (maskB8AmbientFlattening (R := R) F_W F_J F_H).rank =
      Nat.card (Set.range F_W) * (Fintype.card D) ^ j ∧
    ∃ r : MaskB8Class F_W J → Set.range (maskB8HubProj (W := W) F_J F_H),
      LinearIndependent R (fun z => (maskB8Flattening (R := R) F_W F_J F_H).row (r z)) := by
  classical
  -- 1. Injectivity of full codeword map gives |C| = |D|^(3n).
  have hcode_inj : Function.Injective (maskB8CodeWord F_W F_J F_H) := by
    rintro ⟨x₁, uW₁, uJ₁, uH₁⟩ ⟨x₂, uW₂, uJ₂, uH₂⟩ h
    have hhub : maskB8HubProj (W := W) F_J F_H (x₁, uW₁, uJ₁, uH₁) =
        maskB8HubProj (W := W) F_J F_H (x₂, uW₂, uJ₂, uH₂) := congrArg Prod.fst h
    have hopp : maskB8OppProj (J := J) (H := H) F_W (x₁, uW₁, uJ₁, uH₁) =
        maskB8OppProj (J := J) (H := H) F_W (x₂, uW₂, uJ₂, uH₂) := congrArg Prod.snd h
    have hx : x₁ = x₂ := congrArg Prod.fst hhub
    have huJ : uJ₁ = uJ₂ := congrArg Prod.snd hopp
    have huW : uW₁ = uW₂ := by
      funext e
      have he := congrFun (congrArg Prod.fst hopp) e
      exact congrArg Prod.fst he
    have huH : uH₁ = uH₂ := by
      funext e
      have he := congrFun (congrArg (fun p => p.2.2) hhub) e
      exact congrArg Prod.fst he
    subst hx; subst huW; subst huJ; subst huH; rfl
  have hcard_code : Nat.card (Set.range (maskB8CodeWord F_W F_J F_H)) =
      (Fintype.card D) ^ (3 * n) := by
    rw [Nat.card_coe_set_eq, Set.ncard_range_of_injective hcode_inj]
    change Nat.card ((Fin n → D) × (W → D) × (J → D) × (H → D)) = (Fintype.card D) ^ (3 * n)
    rw [Nat.card_eq_fintype_card]
    simp only [Fintype.card_prod, Fintype.card_fun, Fintype.card_fin, hW, hJ, hH]
    rw [← pow_add, ← pow_add, ← pow_add]
    congr 1; omega
  -- 2. Bijection for hub-side projection: range(maskB8HubProj) ≃ (Fin n → D) × (J → D) × (H → D).
  let hubEquiv : ((Fin n → D) × (J → D) × (H → D)) ≃
      Set.range (maskB8HubProj (W := W) F_J F_H) :=
    { toFun := fun p =>
        ⟨maskB8HubProj (W := W) F_J F_H (p.1, 0, p.2.1, p.2.2), ⟨(p.1, 0, p.2.1, p.2.2), rfl⟩⟩
      invFun := fun h =>
        (h.1.1, fun e => h.1.2.1 e - F_J h.1.1 e, fun e => (h.1.2.2 e).1)
      left_inv := fun ⟨x, uJ, uH⟩ => by
        ext <;> simp [maskB8HubProj]
      right_inv := fun ⟨v, ⟨⟨x, uW, uJ, uH⟩, hv⟩⟩ => by
        subst hv
        apply Subtype.ext
        ext <;> simp [maskB8HubProj] }
  have hcard_hub : Nat.card (Set.range (maskB8HubProj (W := W) F_J F_H)) =
      (Fintype.card D) ^ (3 * n + j - b) := by
    rw [← Nat.card_congr hubEquiv, Nat.card_eq_fintype_card]
    simp only [Fintype.card_prod, Fintype.card_fun, Fintype.card_fin, hJ, hH]
    rw [← pow_add, ← pow_add]
    congr 1; omega
  -- 3. Bijection for opposite-side projection: range(maskB8OppProj) ≃ MaskB8Class F_W J × (W → D).
  let oppEquiv : (MaskB8Class F_W J × (W → D)) ≃
      Set.range (maskB8OppProj (J := J) (H := H) F_W) :=
    { toFun := fun p =>
        ⟨(fun e => (p.2 e, p.2 e + p.1.1.1 e), p.1.2), by
          rcases p.1.1.2 with ⟨x, hx⟩
          refine ⟨(x, p.2, p.1.2, 0), ?_⟩
          simp [maskB8OppProj, hx]⟩
      invFun := fun o => (maskB8OppClass F_W o, fun e => (o.1.1 e).1)
      left_inv := fun ⟨⟨⟨y, hy⟩, uJ⟩, uW⟩ => by
        apply Prod.ext
        · apply Prod.ext
          · apply Subtype.ext; funext e; simp [maskB8OppClass]
          · rfl
        · funext e; rfl
      right_inv := fun ⟨v, ⟨⟨x, uW, uJ, uH⟩, hv⟩⟩ => by
        subst hv
        apply Subtype.ext
        apply Prod.ext
        · funext e; simp [maskB8OppClass, maskB8OppProj]
        · rfl }
  have hcard_opp : Nat.card (Set.range (maskB8OppProj (J := J) (H := H) F_W)) =
      Nat.card (Set.range F_W) * (Fintype.card D) ^ b := by
    rw [← Nat.card_congr oppEquiv, Nat.card_prod, Nat.card_prod]
    rw [Nat.card_eq_fintype_card (α := J → D), Nat.card_eq_fintype_card (α := W → D)]
    simp only [Fintype.card_fun, hJ, hW]
    rw [mul_assoc, ← pow_add]
    congr 2; omega
  -- 4. Exact disjoint all-ones block structure on range(hub) × range(opp).
  have hcompat_iff : ∀ (h : Set.range (maskB8HubProj (W := W) F_J F_H))
      (o : Set.range (maskB8OppProj (J := J) (H := H) F_W)),
      (∃ c : MaskB8Param D n W J H,
        maskB8HubProj F_J F_H c = h.1 ∧ maskB8OppProj F_W c = o.1) ↔
        maskB8HubClass F_W F_J F_H h = maskB8OppClass F_W o := by
    intro h o
    constructor
    · rintro ⟨⟨x, uW, uJ, uH⟩, hh, ho⟩
      apply Prod.ext
      · apply Subtype.ext
        funext e
        have hx : h.1.1 = x := congrArg Prod.fst hh.symm
        have he : o.1.1 e = (uW e, uW e + F_W x e) := congrFun (congrArg Prod.fst ho.symm) e
        simp [maskB8HubClass, maskB8OppClass, hx, he]
      · funext e
        have hx : h.1.1 = x := congrArg Prod.fst hh.symm
        have hjh : h.1.2.1 e = uJ e + F_J x e := congrFun (congrArg (fun p => p.2.1) hh.symm) e
        have hjo : o.1.2 e = uJ e := congrFun (congrArg Prod.snd ho.symm) e
        simp [maskB8HubClass, maskB8OppClass, hx, hjh, hjo]
    · intro heq
      rcases h.2 with ⟨⟨x, _uW', uJ, uH⟩, hh⟩
      rcases o.2 with ⟨⟨x', uW, uJ', _uH'⟩, ho⟩
      have hFW : F_W x = F_W x' := by
        have h1 := congrArg (fun z => z.1.1) heq
        funext e
        have hx : h.1.1 = x := congrArg Prod.fst hh.symm
        have he : o.1.1 e = (uW e, uW e + F_W x' e) := congrFun (congrArg Prod.fst ho.symm) e
        have h1e := congrFun h1 e
        simpa [maskB8HubClass, maskB8OppClass, hx, he] using h1e
      have huJ : uJ = uJ' := by
        have h2 := congrArg Prod.snd heq
        funext e
        have hx : h.1.1 = x := congrArg Prod.fst hh.symm
        have hjh : h.1.2.1 e = uJ e + F_J x e := congrFun (congrArg (fun p => p.2.1) hh.symm) e
        have hjo : o.1.2 e = uJ' e := congrFun (congrArg Prod.snd ho.symm) e
        have h2e := congrFun h2 e
        simpa [maskB8HubClass, maskB8OppClass, hx, hjh, hjo] using h2e
      refine ⟨(x, uW, uJ, uH), ?_, ?_⟩
      · exact hh
      · rw [← ho]
        simp [maskB8OppProj, hFW, huJ]
  have hflat_eq : maskB8Flattening (R := R) F_W F_J F_H =
      blockOnesMatrix (R := R) (maskB8HubClass F_W F_J F_H) (maskB8OppClass F_W) := by
    ext h o
    dsimp [maskB8Flattening, blockOnesMatrix]
    by_cases hc : maskB8HubClass F_W F_J F_H h = maskB8OppClass F_W o
    · simp [(hcompat_iff h o).mpr hc, hc]
    · simp [mt (hcompat_iff h o).mp hc, hc]
  -- 5. Exact fiber cardinalities & surjectivity of both class maps.
  have hfibers : ∀ z : MaskB8Class F_W J,
      Nat.card {o : Set.range (maskB8OppProj (J := J) (H := H) F_W) //
        maskB8OppClass F_W o = z} = (Fintype.card D) ^ (b - j) ∧
      Nat.card {h : Set.range (maskB8HubProj (W := W) F_J F_H) //
        maskB8HubClass F_W F_J F_H h = z} =
        Nat.card {x : Fin n → D // F_W x = z.1.1} * (Fintype.card D) ^ (2 * n - b) := by
    intro z
    constructor
    · let eOppFib : (W → D) ≃
          {o : Set.range (maskB8OppProj (J := J) (H := H) F_W) // maskB8OppClass F_W o = z} :=
        { toFun := fun uW => ⟨oppEquiv (z, uW), by
            have := oppEquiv.left_inv (z, uW)
            exact congrArg Prod.fst this⟩
          invFun := fun o => (oppEquiv.symm o.1).2
          left_inv := fun uW => by
            have := oppEquiv.left_inv (z, uW)
            exact congrArg Prod.snd this
          right_inv := fun ⟨o, ho⟩ => by
            apply Subtype.ext
            have hfst : (oppEquiv.symm o).1 = z := ho
            calc oppEquiv (z, (oppEquiv.symm o).2)
                = oppEquiv ((oppEquiv.symm o).1, (oppEquiv.symm o).2) := by rw [hfst]
              _ = oppEquiv (oppEquiv.symm o) := rfl
              _ = o := oppEquiv.apply_symm_apply o }
      rw [← Nat.card_congr eOppFib, Nat.card_eq_fintype_card, Fintype.card_fun, hW]
    · let eHubFib : ({x : Fin n → D // F_W x = z.1.1} × (H → D)) ≃
          {h : Set.range (maskB8HubProj (W := W) F_J F_H) //
            maskB8HubClass F_W F_J F_H h = z} :=
        { toFun := fun p => ⟨hubEquiv (p.1.1, z.2, p.2), by
            apply Prod.ext
            · apply Subtype.ext; exact p.1.2
            · funext e; simp [maskB8HubClass, hubEquiv, maskB8HubProj]⟩
          invFun := fun h =>
            (⟨h.1.1.1, congrArg (fun w => w.1.1) h.2⟩, fun e => (h.1.1.2.2 e).1)
          left_inv := fun ⟨⟨x, hx⟩, uH⟩ => by
            apply Prod.ext
            · apply Subtype.ext; rfl
            · funext e; rfl
          right_inv := fun ⟨h, hh⟩ => by
            apply Subtype.ext
            have h2 : (fun e => h.1.2.1 e - F_J h.1.1 e) = z.2 := congrArg Prod.snd hh
            calc hubEquiv (h.1.1, z.2, fun e => (h.1.2.2 e).1)
                = hubEquiv (h.1.1, fun e => h.1.2.1 e - F_J h.1.1 e, fun e => (h.1.2.2 e).1) := by
                  rw [h2]
              _ = hubEquiv (hubEquiv.symm h) := rfl
              _ = h := hubEquiv.apply_symm_apply h }
      rw [← Nat.card_congr eHubFib, Nat.card_prod, Nat.card_eq_fintype_card (α := H → D),
        Fintype.card_fun, hH]
  have hhub_surj : Function.Surjective (maskB8HubClass F_W F_J F_H) := by
    intro ⟨⟨y, ⟨x, hx⟩⟩, uJ⟩
    refine ⟨hubEquiv (x, uJ, 0), ?_⟩
    apply Prod.ext
    · apply Subtype.ext; exact hx
    · funext e; simp [maskB8HubClass, hubEquiv, maskB8HubProj]
  have hopp_surj : Function.Surjective (maskB8OppClass (J := J) (H := H) F_W) := by
    intro z
    refine ⟨oppEquiv (z, 0), ?_⟩
    exact congrArg Prod.fst (oppEquiv.left_inv (z, 0))
  -- 6. Restricted & full ambient Matrix.rank = |range F_W| * |D|^j + independent block rows.
  have hblk := blockOnesMatrix_rank (R := R) (maskB8HubClass F_W F_J F_H)
    (maskB8OppClass (J := J) (H := H) F_W) hhub_surj hopp_surj
  have hcard_Z : Fintype.card (MaskB8Class F_W J) =
      Nat.card (Set.range F_W) * (Fintype.card D) ^ j := by
    rw [Fintype.card_prod, Fintype.card_fun, hJ, ← Nat.card_eq_fintype_card]
  have hrank_restr : (maskB8Flattening (R := R) F_W F_J F_H).rank =
      Nat.card (Set.range F_W) * (Fintype.card D) ^ j := by
    rw [hflat_eq, hblk.1, hcard_Z]
  have hrank_amb : (maskB8AmbientFlattening (R := R) F_W F_J F_H).rank =
      Nat.card (Set.range F_W) * (Fintype.card D) ^ j := by
    let P_amb : Matrix (MaskB8HubAmbient D n J H) (MaskB8Class F_W J) R :=
      fun h z => if hh : h ∈ Set.range (maskB8HubProj (W := W) F_J F_H) then
        if maskB8HubClass F_W F_J F_H ⟨h, hh⟩ = z then 1 else 0 else 0
    let Q_amb : Matrix (MaskB8Class F_W J) (MaskB8OppAmbient D W J) R :=
      fun z o => if ho : o ∈ Set.range (maskB8OppProj (J := J) (H := H) F_W) then
        if z = maskB8OppClass F_W ⟨o, ho⟩ then 1 else 0 else 0
    have hPQ_amb : P_amb * Q_amb = maskB8AmbientFlattening (R := R) F_W F_J F_H := by
      ext h o
      rw [Matrix.mul_apply]
      dsimp only [P_amb, Q_amb, maskB8AmbientFlattening]
      by_cases hh : h ∈ Set.range (maskB8HubProj (W := W) F_J F_H)
      · by_cases ho : o ∈ Set.range (maskB8OppProj (J := J) (H := H) F_W)
        · simp only [hh, ho, ↓reduceDIte, mul_ite, mul_one, mul_zero]
          rw [Finset.sum_ite_eq' Finset.univ (maskB8OppClass F_W ⟨o, ho⟩)]
          simp only [Finset.mem_univ, ↓reduceIte]
          by_cases heq : maskB8HubClass F_W F_J F_H ⟨h, hh⟩ = maskB8OppClass F_W ⟨o, ho⟩
          · simp [(hcompat_iff ⟨h, hh⟩ ⟨o, ho⟩).mpr heq, heq]
          · simp [mt (hcompat_iff ⟨h, hh⟩ ⟨o, ho⟩).mp heq, heq]
        · have hno : ¬ ∃ c : MaskB8Param D n W J H,
              maskB8HubProj F_J F_H c = h ∧ maskB8OppProj F_W c = o := by
            rintro ⟨c, _, rfl⟩; exact ho ⟨c, rfl⟩
          simp [hh, ho, hno]
      · have hno : ¬ ∃ c : MaskB8Param D n W J H,
            maskB8HubProj F_J F_H c = h ∧ maskB8OppProj F_W c = o := by
          rintro ⟨c, rfl, _⟩; exact hh ⟨c, rfl⟩
        simp [hh, hno]
    have hle : (maskB8AmbientFlattening (R := R) F_W F_J F_H).rank ≤
        Fintype.card (MaskB8Class F_W J) := by
      rw [← hPQ_amb]
      exact (Matrix.rank_mul_le_left P_amb Q_amb).trans (Matrix.rank_le_card_width P_amb)
    have hsub_eq : (maskB8AmbientFlattening (R := R) F_W F_J F_H).submatrix Subtype.val Subtype.val =
        maskB8Flattening (R := R) F_W F_J F_H := by
      ext h o; rfl
    have hge : Fintype.card (MaskB8Class F_W J) ≤
        (maskB8AmbientFlattening (R := R) F_W F_J F_H).rank := by
      calc Fintype.card (MaskB8Class F_W J)
          = (maskB8Flattening (R := R) F_W F_J F_H).rank := by rw [hrank_restr, hcard_Z]
        _ = ((maskB8AmbientFlattening (R := R) F_W F_J F_H).submatrix Subtype.val Subtype.val).rank := by
            rw [hsub_eq]
        _ ≤ (maskB8AmbientFlattening (R := R) F_W F_J F_H).rank :=
            Matrix.rank_submatrix_le _ Subtype.val Subtype.val
    rw [le_antisymm hle hge, hcard_Z]
  have hli : ∃ r : MaskB8Class F_W J → Set.range (maskB8HubProj (W := W) F_J F_H),
      LinearIndependent R (fun z => (maskB8Flattening (R := R) F_W F_J F_H).row (r z)) := by
    rw [hflat_eq]
    exact hblk.2
  exact ⟨hcard_code, hcard_hub, hcard_opp, hflat_eq, hfibers, hrank_restr, hrank_amb, hli⟩

/-- **Concrete `A §B8` Cut-Rank & Exact Block Orders for Any Additive Homomorphism `F_W`:**
When `F_W : (Fin n → D) →+ (W → D)` is an additive homomorphism with image cardinality `|D|^a`
(`a ≤ n`), Lagrange's theorem automatically gives uniform fiber size `|D|^{n - a}`, yielding:
- Code order `|D|^{3n}`, opposite projection order `|D|^{b + a}`, hub projection order
  `|D|^{3n + j - b}`.
- Nonempty opposite blocks of order `|D|^{b - j}` and hub blocks of order `|D|^{n - a + (2n - b)}`.
- Actual `Matrix.rank = |D|^{a + j}` (both restricted and full ambient) matching
  `|OppImg| * |HubImg| / |C|`. -/
theorem maskB8_addHom_cut_rank_and_block_orders
    {D W J H R : Type*}
    [AddCommGroup D] [Fintype D] [DecidableEq D]
    [Fintype W] [Fintype J] [Fintype H]
    [DecidableEq W] [DecidableEq J] [DecidableEq H]
    [CommRing R] [StrongRankCondition R]
    {n b j a : ℕ}
    (ha : a ≤ n) (hj : j ≤ b) (hb : b ≤ 2 * n)
    (hW : Fintype.card W = b - j) (hJ : Fintype.card J = j) (hH : Fintype.card H = 2 * n - b)
    (F_W : (Fin n → D) →+ (W → D))
    (hFW_range : Nat.card (Set.range F_W) = (Fintype.card D) ^ a)
    (F_J : (Fin n → D) → (J → D))
    (F_H : (Fin n → D) → (H → D)) :
    Nat.card (Set.range (maskB8CodeWord F_W F_J F_H)) = (Fintype.card D) ^ (3 * n) ∧
    Nat.card (Set.range (maskB8OppProj (J := J) (H := H) F_W)) = (Fintype.card D) ^ (b + a) ∧
    Nat.card (Set.range (maskB8HubProj (W := W) F_J F_H)) = (Fintype.card D) ^ (3 * n + j - b) ∧
    (∀ z : MaskB8Class F_W J,
      Nat.card {o : Set.range (maskB8OppProj (J := J) (H := H) F_W) //
        maskB8OppClass F_W o = z} = (Fintype.card D) ^ (b - j) ∧
      Nat.card {h : Set.range (maskB8HubProj (W := W) F_J F_H) //
        maskB8HubClass F_W F_J F_H h = z} = (Fintype.card D) ^ (n - a + (2 * n - b))) ∧
    (maskB8Flattening (R := R) F_W F_J F_H).rank = (Fintype.card D) ^ (a + j) ∧
    (maskB8AmbientFlattening (R := R) F_W F_J F_H).rank = (Fintype.card D) ^ (a + j) ∧
    ((Nat.card (Set.range (maskB8OppProj (J := J) (H := H) F_W)) : ℝ) *
      (Nat.card (Set.range (maskB8HubProj (W := W) F_J F_H)) : ℝ)) /
      (Nat.card (Set.range (maskB8CodeWord F_W F_J F_H)) : ℝ) =
      ((maskB8Flattening (R := R) F_W F_J F_H).rank : ℝ) := by
  have hmain := maskB8_flattening_block_structure_and_rank (R := R) hj hb hW hJ hH
    F_W F_J F_H
  rcases hmain with ⟨hcode, hhub, hopp, _hflat, hfib, hrank, hamb, _hli⟩
  have hD_pos : 0 < Fintype.card D := Fintype.card_pos
  have hker_card : Nat.card F_W.ker = (Fintype.card D) ^ (n - a) := by
    have hrange_eq : Nat.card F_W.range = (Fintype.card D) ^ a := by
      have hset : (F_W.range : Set (W → D)) = Set.range F_W := AddMonoidHom.coe_range F_W
      change Nat.card {y : W → D // y ∈ (F_W.range : Set (W → D))} = (Fintype.card D) ^ a
      rw [hset]
      exact hFW_range
    have hlag : Nat.card (Fin n → D) = Nat.card F_W.range * Nat.card F_W.ker := by
      have hquot : Nat.card ((Fin n → D) ⧸ F_W.ker) = Nat.card F_W.range :=
        Nat.card_congr (QuotientAddGroup.quotientKerEquivRange F_W).toEquiv
      have hsub := AddSubgroup.card_mul_index F_W.ker
      have hidx : F_W.ker.index = Nat.card ((Fin n → D) ⧸ F_W.ker) := rfl
      rw [hidx, hquot, mul_comm] at hsub
      exact hsub.symm
    rw [Nat.card_eq_fintype_card, Fintype.card_fun, Fintype.card_fin, hrange_eq] at hlag
    have hpow : (Fintype.card D) ^ n = (Fintype.card D) ^ a * (Fintype.card D) ^ (n - a) := by
      rw [← pow_add]; congr 1; omega
    rw [hpow] at hlag
    exact (Nat.mul_left_cancel (pow_pos hD_pos a) hlag).symm
  have hfiber_FW : ∀ y : Set.range F_W,
      Nat.card {x : Fin n → D // F_W x = y.1} = (Fintype.card D) ^ (n - a) := by
    rintro ⟨y, ⟨x₀, rfl⟩⟩
    let e : F_W.ker ≃ {x : Fin n → D // F_W x = F_W x₀} :=
      { toFun := fun k => ⟨x₀ + k.1, by rw [map_add, AddMonoidHom.mem_ker.mp k.2, add_zero]⟩
        invFun := fun x => ⟨x.1 - x₀, by rw [AddMonoidHom.mem_ker, map_sub, x.2, sub_self]⟩
        left_inv := fun k => by apply Subtype.ext; simp
        right_inv := fun x => by apply Subtype.ext; simp }
    rw [← Nat.card_congr e, hker_card]
  have hopp_pow : Nat.card (Set.range (maskB8OppProj (J := J) (H := H) F_W)) =
      (Fintype.card D) ^ (b + a) := by
    rw [hopp, hFW_range, ← pow_add, add_comm]
  have hrank_pow : (maskB8Flattening (R := R) F_W F_J F_H).rank =
      (Fintype.card D) ^ (a + j) := by
    rw [hrank, hFW_range, ← pow_add]
  have hamb_pow : (maskB8AmbientFlattening (R := R) F_W F_J F_H).rank =
      (Fintype.card D) ^ (a + j) := by
    rw [hamb, hFW_range, ← pow_add]
  have hfib_pow : ∀ z : MaskB8Class F_W J,
      Nat.card {o : Set.range (maskB8OppProj (J := J) (H := H) F_W) //
        maskB8OppClass F_W o = z} = (Fintype.card D) ^ (b - j) ∧
      Nat.card {h : Set.range (maskB8HubProj (W := W) F_J F_H) //
        maskB8HubClass F_W F_J F_H h = z} = (Fintype.card D) ^ (n - a + (2 * n - b)) := by
    intro z
    rcases hfib z with ⟨h1, h2⟩
    refine ⟨h1, ?_⟩
    rw [h2, hfiber_FW z.1, ← pow_add]
  have hratio : ((Nat.card (Set.range (maskB8OppProj (J := J) (H := H) F_W)) : ℝ) *
      (Nat.card (Set.range (maskB8HubProj (W := W) F_J F_H)) : ℝ)) /
      (Nat.card (Set.range (maskB8CodeWord F_W F_J F_H)) : ℝ) =
      ((maskB8Flattening (R := R) F_W F_J F_H).rank : ℝ) := by
    have hnat : Nat.card (Set.range (maskB8OppProj (J := J) (H := H) F_W)) *
        Nat.card (Set.range (maskB8HubProj (W := W) F_J F_H)) =
        Nat.card (Set.range (maskB8CodeWord F_W F_J F_H)) *
          (maskB8Flattening (R := R) F_W F_J F_H).rank := by
      rw [hopp_pow, hhub, hcode, hrank_pow, ← pow_add, ← pow_add]
      congr 1; omega
    have hcode_pos : (0 : ℝ) < (Nat.card (Set.range (maskB8CodeWord F_W F_J F_H)) : ℝ) := by
      rw [hcode]; exact_mod_cast pow_pos hD_pos (3 * n)
    rw [div_eq_iff hcode_pos.ne']
    have hc : ((Nat.card (Set.range (maskB8OppProj (J := J) (H := H) F_W)) *
        Nat.card (Set.range (maskB8HubProj (W := W) F_J F_H)) : ℕ) : ℝ) =
        ((Nat.card (Set.range (maskB8CodeWord F_W F_J F_H)) *
          (maskB8Flattening (R := R) F_W F_J F_H).rank : ℕ) : ℝ) := by
      exact_mod_cast hnat
    push_cast at hc
    linarith
  exact ⟨hcode, hopp_pow, hhub, hfib_pow, hrank_pow, hamb_pow, hratio⟩

/-- **Additive-Code Cut-Rank Cardinality (`v1` lines 750--758, `A §B8` mask at prime `ℓ`):**
Exact cut-rank cardinality identity `|D|^{b+a} * |D|^{3n+j-b} / |D|^{3n} = |D|^{j+a}`. -/
theorem additive_code_cut_rank_card {D_card n b a j : ℕ}
    (hD : 0 < D_card) (hb : b ≤ 3 * n + j)
    {cTot cLeft cRight : ℕ}
    (hTot : cTot = D_card ^ (3 * n))
    (hLeft : cLeft = D_card ^ (b + a))
    (hRight : cRight = D_card ^ (3 * n + j - b)) :
    cLeft * cRight = cTot * D_card ^ (j + a) ∧
    ((cLeft : ℝ) * (cRight : ℝ)) / (cTot : ℝ) = (D_card : ℝ) ^ (j + a) := by
  have hnat : cLeft * cRight = cTot * D_card ^ (j + a) := by
    rw [hTot, hLeft, hRight, ← pow_add, ← pow_add]
    congr 1; omega
  have hTot_pos : (0 : ℝ) < (cTot : ℝ) := by
    rw [hTot]; exact_mod_cast pow_pos hD (3 * n)
  have hR : ((cLeft : ℝ) * (cRight : ℝ)) / (cTot : ℝ) = (D_card : ℝ) ^ (j + a) := by
    rw [div_eq_iff hTot_pos.ne']
    have hc : ((cLeft * cRight : ℕ) : ℝ) = ((cTot * D_card ^ (j + a) : ℕ) : ℝ) := by
      exact_mod_cast hnat
    push_cast at hc
    linarith
  exact ⟨hnat, hR⟩

/-- **Exact `ZMod ℓ` Linear-Code Cut-Rank Identity:**
Over `ZMod ℓ` (`ℓ` prime) with block alphabet `|D| = ℓ^m`, proves rank-nullity on both
projections together with the exact finrank and cardinality cut-rank equations. -/
theorem zmod_linear_cut_rank_finrank {ℓ m n b a j : ℕ} [Fact (Nat.Prime ℓ)]
    {V V₁ V₂ : Type*}
    [AddCommGroup V] [Module (ZMod ℓ) V] [Finite V]
    [AddCommGroup V₁] [Module (ZMod ℓ) V₁] [Finite V₁]
    [AddCommGroup V₂] [Module (ZMod ℓ) V₂] [Finite V₂]
    (C : Submodule (ZMod ℓ) V) (π₁ : V →ₗ[ZMod ℓ] V₁) (π₂ : V →ₗ[ZMod ℓ] V₂)
    (hb : b ≤ 3 * n + j)
    (hC : Module.finrank (ZMod ℓ) C = m * (3 * n))
    (h1 : Module.finrank (ZMod ℓ) (C.map π₁) = m * (b + a))
    (h2 : Module.finrank (ZMod ℓ) (C.map π₂) = m * (3 * n + j - b)) :
    Module.finrank (ZMod ℓ) (C.map π₁) +
      Module.finrank (ZMod ℓ) (LinearMap.ker (π₁.domRestrict C)) =
      Module.finrank (ZMod ℓ) C ∧
    Module.finrank (ZMod ℓ) (C.map π₁) + Module.finrank (ZMod ℓ) (C.map π₂) =
      Module.finrank (ZMod ℓ) C + m * (j + a) ∧
    Nat.card (C.map π₁) * Nat.card (C.map π₂) = Nat.card C * (ℓ ^ m) ^ (j + a) ∧
    ((Nat.card (C.map π₁) : ℝ) * (Nat.card (C.map π₂) : ℝ)) / (Nat.card C : ℝ) =
      ((ℓ ^ m : ℕ) : ℝ) ^ (j + a) := by
  have hℓ_pos : 0 < ℓ := (Fact.out : Nat.Prime ℓ).pos
  have hD_pos : 0 < ℓ ^ m := pow_pos hℓ_pos m
  have hrange_eq : LinearMap.range (π₁.domRestrict C) = C.map π₁ := by
    ext y
    simp [Submodule.mem_map]
  have hrn : Module.finrank (ZMod ℓ) (C.map π₁) +
      Module.finrank (ZMod ℓ) (LinearMap.ker (π₁.domRestrict C)) =
      Module.finrank (ZMod ℓ) C := by
    rw [← hrange_eq]
    exact LinearMap.finrank_range_add_finrank_ker (π₁.domRestrict C)
  have hsum_rk : Module.finrank (ZMod ℓ) (C.map π₁) + Module.finrank (ZMod ℓ) (C.map π₂) =
      Module.finrank (ZMod ℓ) C + m * (j + a) := by
    rw [hC, h1, h2]
    have hsub : b + a + (3 * n + j - b) = 3 * n + (j + a) := by omega
    calc m * (b + a) + m * (3 * n + j - b) = m * (b + a + (3 * n + j - b)) := (mul_add _ _ _).symm
      _ = m * (3 * n + (j + a)) := by rw [hsub]
      _ = m * (3 * n) + m * (j + a) := mul_add _ _ _
  have hcard_C : Nat.card C = (ℓ ^ m) ^ (3 * n) := by
    have : Fintype C := Fintype.ofFinite C
    rw [Nat.card_eq_fintype_card, Module.card_eq_pow_finrank (K := ZMod ℓ) (V := C),
      ZMod.card, hC, pow_mul]
  have hcard_1 : Nat.card (C.map π₁) = (ℓ ^ m) ^ (b + a) := by
    have : Fintype (C.map π₁) := Fintype.ofFinite (C.map π₁)
    rw [Nat.card_eq_fintype_card, Module.card_eq_pow_finrank (K := ZMod ℓ) (V := C.map π₁),
      ZMod.card, h1, pow_mul]
  have hcard_2 : Nat.card (C.map π₂) = (ℓ ^ m) ^ (3 * n + j - b) := by
    have : Fintype (C.map π₂) := Fintype.ofFinite (C.map π₂)
    rw [Nat.card_eq_fintype_card, Module.card_eq_pow_finrank (K := ZMod ℓ) (V := C.map π₂),
      ZMod.card, h2, pow_mul]
  have hcut := additive_code_cut_rank_card hD_pos hb hcard_C hcard_1 hcard_2
  exact ⟨hrn, hsum_rk, hcut.1, hcut.2⟩

end OddPrimeDFTAndCutRankPart1

/-! #### Part 2: `v1` §4.2 Mixed Relabeling, Carry Truncation, Rare-Error Entropy & Convergence -/

section MixedPadAndCarryPart2

/-- **Mixed Relabeling Stability (`v1` lines 1034--1048):**
Under `j ↦ j + 1`, `mixedPadExtend` maps `(q, v₀, t)` to `(d₋ + 2*q, v₀, t + 2^(j-b)*d₊)`,
keeping the retained mixed coordinate `v₀ : Fin (2^(a+b) * ℓ)` identically fixed! -/
theorem mixedPadExtend_preserves_retained (a b ℓ j : ℕ)
    (ha : a ≤ j) (hb : b ≤ j) (hℓ : 0 < ℓ)
    (d_lo : Fin 2) (i : Fin (2 ^ (2 * j) * ℓ)) (d_hi : Fin 2) :
    let dec := mixedPadDecomp a b ℓ j ha hb hℓ i
    let dec' := mixedPadDecomp a b ℓ (j + 1) (Nat.le_succ_of_le ha) (Nat.le_succ_of_le hb) hℓ
      (mixedPadExtend ℓ j (d_lo, i, d_hi))
    dec'.1.1 = d_lo.1 + 2 * dec.1.1 ∧
    dec'.2.1 = dec.2.1 ∧
    dec'.2.2.1 = dec.2.2.1 + 2 ^ (j - b) * d_hi.1 := by
  intro dec dec'
  set q := dec.1
  set v₀ := dec.2.1
  set t := dec.2.2
  have hi_eq : i = (mixedPadDecomp a b ℓ j ha hb hℓ).symm (q, v₀, t) :=
    ((mixedPadDecomp a b ℓ j ha hb hℓ).symm_apply_apply i).symm
  let q' : Fin (2 ^ (j + 1 - a)) := ⟨d_lo.1 + 2 * q.1, by
    have hpow : 2 ^ (j + 1 - a) = 2 * 2 ^ (j - a) := by
      have : j + 1 - a = (j - a) + 1 := by omega
      rw [this, pow_succ]; ring
    rw [hpow]; have := d_lo.2; have := q.2; omega⟩
  let t' : Fin (2 ^ (j + 1 - b)) := ⟨t.1 + 2 ^ (j - b) * d_hi.1, by
    have hpow : 2 ^ (j + 1 - b) = 2 ^ (j - b) * 2 := by
      have : j + 1 - b = (j - b) + 1 := by omega
      rw [this, pow_succ]
    rw [hpow]; have := t.2; have := d_hi.2; nlinarith⟩
  have heq : dec' = (q', v₀, t') := by
    apply (mixedPadDecomp a b ℓ (j + 1) (Nat.le_succ_of_le ha) (Nat.le_succ_of_le hb) hℓ).symm.injective
    rw [Equiv.symm_apply_apply]
    apply Fin.ext
    change d_lo.1 + 2 * i.1 + 2 ^ (2 * j + 1) * ℓ * d_hi.1 =
      (d_lo.1 + 2 * q.1) + 2 ^ (j + 1 - a) * (v₀.1 + (2 ^ (a + b) * ℓ) * (t.1 + 2 ^ (j - b) * d_hi.1))
    have hi_val : i.1 = q.1 + 2 ^ (j - a) * (v₀.1 + (2 ^ (a + b) * ℓ) * t.1) :=
      congrArg Fin.val hi_eq
    rw [hi_val]
    have hpowA : 2 ^ (j + 1 - a) = 2 * 2 ^ (j - a) := by
      have : j + 1 - a = (j - a) + 1 := by omega
      rw [this, pow_succ]; ring
    have hpowTot : 2 * 2 ^ (j - a) * (2 ^ (a + b) * ℓ) * 2 ^ (j - b) = 2 ^ (2 * j + 1) * ℓ := by
      calc 2 * 2 ^ (j - a) * (2 ^ (a + b) * ℓ) * 2 ^ (j - b)
          = 2 * (2 ^ (j - a) * (2 ^ (a + b) * ℓ * 2 ^ (j - b))) := by ring
        _ = 2 * (2 ^ (2 * j) * ℓ) := by rw [mixedPad_dim_eq ha hb]
        _ = 2 ^ (2 * j + 1) * ℓ := by rw [pow_succ]; ring
    rw [hpowA]
    calc d_lo.1 + 2 * (q.1 + 2 ^ (j - a) * (v₀.1 + 2 ^ (a + b) * ℓ * t.1)) + 2 ^ (2 * j + 1) * ℓ * d_hi.1
        = d_lo.1 + 2 * q.1 + 2 * 2 ^ (j - a) * (v₀.1 + 2 ^ (a + b) * ℓ * t.1) +
            (2 * 2 ^ (j - a) * (2 ^ (a + b) * ℓ) * 2 ^ (j - b)) * d_hi.1 := by rw [hpowTot]; ring
      _ = d_lo.1 + 2 * q.1 + 2 * 2 ^ (j - a) * (v₀.1 + 2 ^ (a + b) * ℓ * (t.1 + 2 ^ (j - b) * d_hi.1)) := by ring
  rw [heq]
  exact ⟨rfl, rfl, rfl⟩

/-- **General Cyclic Addition Carry-Truncation Exact Count & Bound (`v1` lines 1010--1012,
1054--1067):**
For any total bit width `w`, discarded lower-bit width `h ≤ w` (`M = 2^w`, `H = 2^h`,
`Q = 2^(w - h)`), and every fixed control `y : Fin (2^w)`:
1. Keeping the control `y` whole after truncating `x` gives the IDENTICAL carry as truncating both
   `x` and `y`: `((x / H) * H + y) / M = ((x / H) * H + (y / H) * H) / M`.
2. The bad inputs `x : Fin M` are EXACTLY `[M - y, M - H * (y / H))`, with exact cardinality
   `bad.card = y % 2^h < 2^h` (hence `bad.card ≤ 2^h`).
3. The exceptional fraction satisfies `bad.card / 2^w ≤ 2^{-(w - h)}`. -/
theorem cyclic_add_carry_trunc_width_card_le {w h : ℕ} (hh : h ≤ w) (y : Fin (2 ^ w)) :
    let M : ℕ := 2 ^ w
    let H : ℕ := 2 ^ h
    let bad := Finset.univ.filter (fun x : Fin M =>
      (x.1 + y.1) / M ≠ ((x.1 / H) * H + (y.1 / H) * H) / M)
    (∀ x : Fin M, ((x.1 / H) * H + y.1) / M = ((x.1 / H) * H + (y.1 / H) * H) / M) ∧
    (∀ x : Fin M, x ∈ bad ↔ M - y.1 ≤ x.1 ∧ x.1 < M - (y.1 / H) * H) ∧
    bad.card = y.1 % H ∧
    bad.card ≤ H ∧
    (bad.card : ℝ) / ((M : ℕ) : ℝ) ≤ (2 : ℝ) ^ (-(w - h : ℤ)) := by
  intro M H bad
  let Q : ℕ := 2 ^ (w - h)
  have hH_pos : 0 < H := Nat.pow_pos Nat.zero_lt_two
  have hQ_pos : 0 < Q := Nat.pow_pos Nat.zero_lt_two
  have hM_pos : 0 < M := Nat.pow_pos Nat.zero_lt_two
  have hM_split : M = H * Q := by
    dsimp [M, H, Q]; rw [← pow_add]; congr 1; omega
  have hwhole : ∀ x : Fin M, ((x.1 / H) * H + y.1) / M = ((x.1 / H) * H + (y.1 / H) * H) / M := by
    intro x
    set qx := x.1 / H
    set qy := y.1 / H
    set ry := y.1 % H
    have hy_eq : y.1 = qy * H + ry := by
      rw [mul_comm]; exact (Nat.div_add_mod y.1 H).symm
    have hry_div : ry / H = 0 := Nat.div_eq_of_lt (Nat.mod_lt _ hH_pos)
    rw [hM_split, ← Nat.div_div_eq_div_mul, ← Nat.div_div_eq_div_mul]
    congr 1
    rw [hy_eq, ← add_assoc, ← add_mul, mul_comm (qx + qy) H, Nat.mul_add_div hH_pos, hry_div,
      add_zero, Nat.mul_div_right _ hH_pos]
  have hmem : ∀ x : Fin M, x ∈ bad ↔ M - y.1 ≤ x.1 ∧ x.1 < M - (y.1 / H) * H := by
    intro x
    simp only [bad, Finset.mem_filter, Finset.mem_univ, true_and]
    set qx := x.1 / H
    set rx := x.1 % H
    set qy := y.1 / H
    set ry := y.1 % H
    have hx_eq : x.1 = qx * H + rx := by
      rw [mul_comm]; exact (Nat.div_add_mod x.1 H).symm
    have hy_eq : y.1 = qy * H + ry := by
      rw [mul_comm]; exact (Nat.div_add_mod y.1 H).symm
    have hrx : rx < H := Nat.mod_lt _ hH_pos
    have hry : ry < H := Nat.mod_lt _ hH_pos
    have hhi_le : qx * H + qy * H ≤ x.1 + y.1 := by omega
    have hlt2M : x.1 + y.1 < 2 * M := by have := x.2; have := y.2; omega
    have hdiv_le1 : ∀ t : ℕ, t < 2 * M → t / M = 0 ∨ t / M = 1 := fun t ht => by
      have hlt2 : t / M < 2 := Nat.div_lt_of_lt_mul (by rw [mul_comm]; exact ht)
      match hq : t / M with
      | 0 => left; rfl
      | 1 => right; rfl
      | n + 2 => omega
    have hhi_lt_iff : qx * H + qy * H < M ↔ x.1 < M - qy * H := by
      have hqy_le : qy ≤ Q := by
        have hlt : qy * H < Q * H := by rw [mul_comm Q H, ← hM_split]; have := y.2; omega
        exact (Nat.lt_of_mul_lt_mul_right hlt).le
      have hM_sub : M - qy * H = (Q - qy) * H := by
        rw [hM_split, mul_comm H Q, Nat.sub_mul]
      rw [hM_sub]
      constructor
      · intro hlt
        have hsum_lt : (qx + qy) * H < Q * H := by rw [mul_comm Q H, ← hM_split]; linarith
        have hqx_lt : qx < Q - qy := by
          have := Nat.lt_of_mul_lt_mul_right hsum_lt; omega
        have hle : (qx + 1) * H ≤ (Q - qy) * H := Nat.mul_le_mul_right H hqx_lt
        nlinarith
      · intro hlt
        have hqx_lt : qx < Q - qy := by
          have h1 : qx * H < (Q - qy) * H := by omega
          exact Nat.lt_of_mul_lt_mul_right h1
        have hsum_lt : (qx + qy) * H < Q * H := Nat.mul_lt_mul_of_pos_right (by omega) hH_pos
        rw [mul_comm Q H, ← hM_split] at hsum_lt
        linarith
    constructor
    · intro hne
      have h0 : (qx * H + qy * H) / M = 0 := by
        have hlt : (qx * H + qy * H) / M < (x.1 + y.1) / M :=
          lt_of_le_of_ne (Nat.div_le_div_right hhi_le) hne.symm
        rcases hdiv_le1 _ (lt_of_le_of_lt hhi_le hlt2M) with h0 | h1
        · exact h0
        · rcases hdiv_le1 _ hlt2M with h0' | h1' <;> omega
      have h1 : (x.1 + y.1) / M = 1 := by
        have hlt : (qx * H + qy * H) / M < (x.1 + y.1) / M :=
          lt_of_le_of_ne (Nat.div_le_div_right hhi_le) hne.symm
        rcases hdiv_le1 _ hlt2M with h0' | h1' <;> omega
      have hhi_lt_M : qx * H + qy * H < M := by
        by_contra hge; push Not at hge
        have : 1 ≤ (qx * H + qy * H) / M := Nat.div_pos hge hM_pos
        omega
      have hM_le_xy : M ≤ x.1 + y.1 := by
        by_contra hlt; push Not at hlt
        have : (x.1 + y.1) / M = 0 := Nat.div_eq_of_lt hlt
        omega
      exact ⟨by omega, hhi_lt_iff.mp hhi_lt_M⟩
    · rintro ⟨hlo, hhi⟩
      have hhi_lt_M : qx * H + qy * H < M := hhi_lt_iff.mpr hhi
      have hM_le_xy : M ≤ x.1 + y.1 := by have := y.2; omega
      have h0 : (qx * H + qy * H) / M = 0 := Nat.div_eq_of_lt hhi_lt_M
      have h1 : 1 ≤ (x.1 + y.1) / M := Nat.div_pos hM_le_xy hM_pos
      omega
  have hcard_eq : bad.card = y.1 % H := by
    have hy_div_le : (y.1 / H) * H ≤ y.1 := by
      have := Nat.div_add_mod y.1 H; rw [mul_comm] at this; omega
    have hy_lt : y.1 < M := y.2
    let ψ : Fin (y.1 % H) → Fin M := fun t => ⟨M - y.1 + t.1, by
      have ht := t.2
      have := Nat.div_add_mod y.1 H
      omega⟩
    have hψ_inj : Function.Injective ψ := fun t₁ t₂ hEq => by
      apply Fin.ext
      have hval : M - y.1 + t₁.1 = M - y.1 + t₂.1 := congrArg Fin.val hEq
      omega
    have hbad_eq : bad = Finset.univ.image ψ := by
      ext x
      rw [hmem x, Finset.mem_image]
      have hrem : y.1 - (y.1 / H) * H = y.1 % H := by
        have := Nat.div_add_mod y.1 H; rw [mul_comm] at this; omega
      constructor
      · rintro ⟨hlo, hhi⟩
        refine ⟨⟨x.1 - (M - y.1), by omega⟩, Finset.mem_univ _, ?_⟩
        apply Fin.ext; dsimp [ψ]; omega
      · rintro ⟨t, _, rfl⟩
        have ht := t.2
        dsimp [ψ]
        omega
    rw [hbad_eq, Finset.card_image_of_injective _ hψ_inj, Finset.card_univ, Fintype.card_fin]
  have hcard_le : bad.card ≤ H := by
    rw [hcard_eq]
    exact (Nat.mod_lt _ hH_pos).le
  have hfrac : (bad.card : ℝ) / ((M : ℕ) : ℝ) ≤ (2 : ℝ) ^ (-(w - h : ℤ)) := by
    have hdiv : (bad.card : ℝ) / ((M : ℕ) : ℝ) ≤ ((H : ℕ) : ℝ) / ((M : ℕ) : ℝ) :=
      div_le_div_of_nonneg_right (by exact_mod_cast hcard_le) (by positivity)
    refine hdiv.trans_eq ?_
    have hpow : ((M : ℕ) : ℝ) = ((H : ℕ) : ℝ) * ((Q : ℕ) : ℝ) := by exact_mod_cast hM_split
    rw [hpow, div_mul_eq_div_div, div_self (by positivity), one_div]
    dsimp only [Q]
    rw [Nat.cast_pow, Nat.cast_ofNat, ← zpow_natCast, ← zpow_neg]
    congr 1; omega
  exact ⟨hwhole, hmem, hcard_eq, hcard_le, hfrac⟩

/-- **Exact `L_j` Grid Cyclic Addition Carry-Truncation Bound (`v1` lines 1010--1012, 1058--1063):**
On the scaled `L_j` grid (`X = 2^j x ∈ Fin (2^(2*j))`), keeping precisely the hot digits
`[⌊j/2⌋, j)` discards `h = j + j / 2` bits (`H = 2^(j + j / 2)`, `Q = 2^(j - j / 2)`,
`M = 2^(2*j) = Q * H`). Gives exact control-whole equivalence, exact bad interval
`[M - Y, M - H * (Y / H))`, exact count `bad.card = Y % H < H`, and fraction
`≤ 2^{-(j - j / 2)} ≤ 2^{-(j / 2)}`. -/
theorem cyclic_add_carry_trunc_Lj_card_le {j : ℕ} (hj : 1 ≤ j) (y : Fin (2 ^ (2 * j))) :
    let h := j + j / 2
    let q := j - j / 2
    let M : ℕ := 2 ^ (2 * j)
    let H : ℕ := 2 ^ h
    let bad := Finset.univ.filter (fun x : Fin M =>
      (x.1 + y.1) / M ≠ ((x.1 / H) * H + (y.1 / H) * H) / M)
    (∀ x : Fin M, ((x.1 / H) * H + y.1) / M = ((x.1 / H) * H + (y.1 / H) * H) / M) ∧
    (∀ x : Fin M, x ∈ bad ↔ M - y.1 ≤ x.1 ∧ x.1 < M - (y.1 / H) * H) ∧
    bad.card = y.1 % H ∧
    bad.card ≤ H ∧
    (bad.card : ℝ) / ((M : ℕ) : ℝ) ≤ (2 : ℝ) ^ (-(q : ℤ)) ∧
    (2 : ℝ) ^ (-(q : ℤ)) ≤ (2 : ℝ) ^ (-((j / 2 : ℕ) : ℤ)) := by
  intro h q M H bad
  have hh_le : h ≤ 2 * j := by dsimp [h]; omega
  have hgen := cyclic_add_carry_trunc_width_card_le hh_le y
  rcases hgen with ⟨hwhole, hmem, hcard_eq, hcard_le, hfrac⟩
  have hexp : -(((2 * j : ℕ) : ℤ) - (h : ℤ)) = -(q : ℤ) := by
    dsimp [h, q]; omega
  rw [hexp] at hfrac
  have hmon : (2 : ℝ) ^ (-(q : ℤ)) ≤ (2 : ℝ) ^ (-((j / 2 : ℕ) : ℤ)) := by
    refine zpow_le_zpow_right₀ (by norm_num) ?_
    dsimp [q]; omega
  exact ⟨hwhole, hmem, hcard_eq, hcard_le, hfrac, hmon⟩

/-- **Cyclic Addition Carry-Truncation Bound (`(j, j / 2)` Specialization):** -/
theorem cyclic_add_carry_trunc_card_le {j : ℕ} (hj : 1 ≤ j) (y : Fin (2 ^ j)) :
    let h := j / 2
    let bad := Finset.univ.filter (fun x : Fin (2 ^ j) =>
      (x.1 + y.1) / 2 ^ j ≠ ((x.1 / 2 ^ h) * 2 ^ h + (y.1 / 2 ^ h) * 2 ^ h) / 2 ^ j)
    bad.card ≤ 2 ^ h ∧
    (bad.card : ℝ) / ((2 ^ j : ℕ) : ℝ) ≤ (2 : ℝ) ^ (-(j - h : ℤ)) ∧
    (2 : ℝ) ^ (-(j - h : ℤ)) ≤ (2 : ℝ) ^ (-(h : ℤ)) := by
  intro h bad
  have hh_le : h ≤ j := by dsimp [h]; omega
  have hgen := cyclic_add_carry_trunc_width_card_le hh_le y
  have hmon : (2 : ℝ) ^ (-(j - h : ℤ)) ≤ (2 : ℝ) ^ (-(h : ℤ)) := by
    refine zpow_le_zpow_right₀ (by norm_num) ?_
    dsimp [h]; omega
  exact ⟨hgen.2.2.2.1, hgen.2.2.2.2, hmon⟩

private lemma matrix_carry_row_card_le {m Q H : ℕ} (hQ_pos : 0 < Q) (hH_pos : 0 < H)
    (row : Fin m → ℤ) :
    let M : ℕ := Q * H
    let badRow := Finset.univ.filter (fun x : Fin m → Fin M =>
      (∑ c : Fin m, row c * ((x c).1 : ℤ)) / (M : ℤ) ≠
      (∑ c : Fin m, row c * ((((x c).1 / H) * H : ℕ) : ℤ)) / (M : ℤ))
    badRow.card * Q ≤ (∑ c : Fin m, (row c).natAbs) * M ^ m := by
  classical
  intro M badRow
  have hM_pos : 0 < M := Nat.mul_pos hQ_pos hH_pos
  have : NeZero Q := ⟨hQ_pos.ne'⟩
  let P_r : ℕ := ∑ c : Fin m, (row c).toNat
  let N_r : ℕ := ∑ c : Fin m, (-row c).toNat
  let A_r : ℕ := ∑ c : Fin m, (row c).natAbs
  have hPN_eq : P_r + N_r = A_r := by
    dsimp only [P_r, N_r, A_r]
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun c _ => by omega
  by_cases hAQ : Q ≤ A_r
  · have hle1 : badRow.card ≤ M ^ m := by
      calc badRow.card ≤ (Finset.univ : Finset (Fin m → Fin M)).card :=
            Finset.card_le_card (Finset.subset_univ _)
        _ = M ^ m := by simp
    calc badRow.card * Q ≤ M ^ m * A_r := Nat.mul_le_mul hle1 hAQ
      _ = A_r * M ^ m := mul_comm _ _
  · push Not at hAQ
    by_cases hA0 : A_r = 0
    · have hg0 : ∀ c : Fin m, row c = 0 := fun c => by
        have hc : (row c).natAbs = 0 :=
          Nat.eq_zero_of_le_zero ((Finset.single_le_sum (f := fun c => (row c).natAbs)
            (fun _ _ => Nat.zero_le _) (Finset.mem_univ c)).trans hA0.le)
        exact Int.natAbs_eq_zero.mp hc
      have hempty : badRow = ∅ := by
        ext x; simp [badRow, hg0]
      rw [hempty, Finset.card_empty, zero_mul]; exact Nat.zero_le _
    · let L : (Fin m → ZMod Q) →+ ZMod Q :=
        { toFun := fun q => ∑ c : Fin m, (row c : ZMod Q) * q c
          map_zero' := by simp
          map_add' := fun u w => by simp [mul_add, Finset.sum_add_distrib] }
      let K := Fintype.card L.range
      have hK_pos : 0 < K := Fintype.card_pos
      have hK_dvd : K ∣ Q := by
        have hpart := Finset.card_eq_sum_card_fiberwise
          (s := (Finset.univ : Finset (ZMod Q)))
          (t := (Finset.univ : Finset (ZMod Q ⧸ L.range)))
          (f := QuotientAddGroup.mk' L.range) (fun _ _ => Finset.mem_univ _)
        have hfib : ∀ q : ZMod Q ⧸ L.range,
            (Finset.univ.filter (fun z : ZMod Q => QuotientAddGroup.mk' L.range z = q)).card = K := fun q => by
          induction q using QuotientAddGroup.induction_on with | H z₀ =>
          let φ : L.range → ZMod Q := fun u => u.1 + z₀
          have hφ_inj : Function.Injective φ := fun u₁ u₂ h => Subtype.ext (add_right_cancel h)
          have hEq : Finset.univ.filter (fun z : ZMod Q => QuotientAddGroup.mk' L.range z = (z₀ : ZMod Q ⧸ L.range)) =
              Finset.univ.image φ := by
            ext z
            simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
            constructor
            · intro hq
              have hmem : z - z₀ ∈ L.range := by
                change (z : ZMod Q ⧸ L.range) = (z₀ : ZMod Q ⧸ L.range) at hq
                have h1 : -z + z₀ ∈ L.range := QuotientAddGroup.eq.mp hq
                have h2 : -(z - z₀) = -z + z₀ := by abel
                have h3 : -(-z + z₀) ∈ L.range := L.range.neg_mem h1
                have h4 : -(-z + z₀) = z - z₀ := by abel
                rwa [h4] at h3
              exact ⟨⟨z - z₀, hmem⟩, sub_add_cancel z z₀⟩
            · rintro ⟨u, rfl⟩
              change ((u.1 + z₀ : ZMod Q) : ZMod Q ⧸ L.range) = (z₀ : ZMod Q ⧸ L.range)
              rw [QuotientAddGroup.eq]
              have : -(u.1 + z₀) + z₀ = -u.1 := by abel
              rw [this]; exact L.range.neg_mem u.2
          rw [hEq, Finset.card_image_of_injective _ hφ_inj, Finset.card_univ]
        rw [Finset.sum_congr rfl fun q _ => hfib q, Finset.sum_const, smul_eq_mul,
          Finset.card_univ, ZMod.card] at hpart
        exact ⟨(Finset.univ : Finset (ZMod Q ⧸ L.range)).card, by linarith⟩
      let d := Q / K
      have hdK : d * K = Q := Nat.div_mul_cancel hK_dvd
      have hd_pos : 0 < d := by
        by_contra hd0; push Not at hd0
        have h0 : d = 0 := Nat.le_zero.mp hd0
        rw [h0, zero_mul] at hdK
        exact hQ_pos.ne' hdK.symm
      have hd_dvd_val : ∀ z : ZMod Q, z ∈ L.range → d ∣ z.val := fun z hz => by
        have hKz : K • (⟨z, hz⟩ : L.range) = 0 := card_nsmul_eq_zero (x := (⟨z, hz⟩ : L.range))
        have hKz' : K • z = 0 := congrArg Subtype.val hKz
        have hcast : ((K * z.val : ℕ) : ZMod Q) = 0 := by
          rw [Nat.cast_mul, ZMod.natCast_zmod_val, ← nsmul_eq_mul]; exact hKz'
        have hQdvd : Q ∣ K * z.val := (ZMod.natCast_eq_zero_iff _ _).mp hcast
        have hQdvd' : K * d ∣ K * z.val := (mul_comm d K ▸ hdK).symm ▸ hQdvd
        exact (Nat.mul_dvd_mul_iff_left hK_pos).mp hQdvd'
      have hd_dvd_g : ∀ c : Fin m, (d : ℤ) ∣ row c := fun c => by
        let e_c : Fin m → ZMod Q := Pi.single c (1 : ZMod Q)
        have hmem : (row c : ZMod Q) ∈ L.range :=
          ⟨e_c, by
            change (∑ k : Fin m, (row k : ZMod Q) * e_c k) = (row c : ZMod Q)
            rw [Finset.sum_eq_single c]
            · simp [e_c]
            · intro k _ hkc; simp [e_c, Pi.single_eq_of_ne hkc]
            · intro hc; exact absurd (Finset.mem_univ c) hc⟩
        have hKz : K • (⟨(row c : ZMod Q), hmem⟩ : L.range) = 0 :=
          card_nsmul_eq_zero (x := (⟨(row c : ZMod Q), hmem⟩ : L.range))
        have hKz' : (((K : ℤ) * row c : ℤ) : ZMod Q) = 0 := by
          have := congrArg Subtype.val hKz
          simpa [nsmul_eq_mul] using this
        have hQdvd : (Q : ℤ) ∣ (K : ℤ) * row c :=
          (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp hKz'
        have hdKZ : (Q : ℤ) = (K : ℤ) * (d : ℤ) := by
          have : Q = K * d := by rw [mul_comm, hdK]
          exact_mod_cast this
        rw [hdKZ] at hQdvd
        exact (mul_dvd_mul_iff_left (Nat.cast_ne_zero.mpr hK_pos.ne')).mp hQdvd
      have hd_dvd_P : d ∣ P_r := by
        dsimp only [P_r]
        refine Finset.dvd_sum fun c _ => ?_
        have hdc := hd_dvd_g c
        rcases le_or_gt 0 (row c) with hge | hlt
        · have hcast : ((row c).toNat : ℤ) = row c := Int.toNat_of_nonneg hge
          exact Int.ofNat_dvd.mp (hcast.symm ▸ hdc)
        · have h0 : (row c).toNat = 0 := Int.toNat_of_nonpos hlt.le
          rw [h0]; exact dvd_zero d
      have hd_dvd_N : d ∣ N_r := by
        dsimp only [N_r]
        refine Finset.dvd_sum fun c _ => ?_
        have hdc := dvd_neg.mpr (hd_dvd_g c)
        rcases le_or_gt 0 (-row c) with hge | hlt
        · have hcast : ((-row c).toNat : ℤ) = -row c := Int.toNat_of_nonneg hge
          exact Int.ofNat_dvd.mp (hcast.symm ▸ hdc)
        · have h0 : (-row c).toNat = 0 := Int.toNat_of_nonpos hlt.le
          rw [h0]; exact dvd_zero d
      let badZ : Finset L.range := Finset.univ.filter (fun z : L.range =>
        z.1.val < N_r ∨ Q - P_r < z.1.val)
      have hbadZ_card : badZ.card ≤ A_r / d := by
        let badLo := Finset.univ.filter (fun z : L.range => z.1.val < N_r)
        let badHi := Finset.univ.filter (fun z : L.range => Q - P_r < z.1.val)
        have hsub : badZ ⊆ badLo ∪ badHi := fun z hz => by
          rcases (Finset.mem_filter.mp hz).2 with hlo | hhi
          · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlo⟩)
          · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hhi⟩)
        have hlo_card : badLo.card ≤ N_r / d := by
          by_cases hN0 : N_r = 0
          · have hem : badLo = ∅ := by ext z; simp [badLo, hN0]
            rw [hem, Finset.card_empty]; exact Nat.zero_le _
          · have hNd_pos : 0 < N_r / d := Nat.div_pos (Nat.le_of_dvd (by omega) hd_dvd_N) hd_pos
            let ψ₁ : L.range → Fin (N_r / d) := fun z =>
              if hz : z.1.val < N_r then
                ⟨z.1.val / d, by
                  have hlt : z.1.val < d * (N_r / d) := by rwa [Nat.mul_div_cancel' hd_dvd_N]
                  exact Nat.div_lt_of_lt_mul hlt⟩
              else ⟨0, hNd_pos⟩
            have hinj₁ : Set.InjOn ψ₁ badLo := fun z₁ hz₁ z₂ hz₂ hEq => by
              have h1 := (Finset.mem_filter.mp hz₁).2
              have h2 := (Finset.mem_filter.mp hz₂).2
              simp only [ψ₁, h1, h2, ↓reduceDIte] at hEq
              have hdiv_eq : z₁.1.val / d = z₂.1.val / d := congrArg Fin.val hEq
              have hval_eq : z₁.1.val = z₂.1.val := by
                rw [← Nat.mul_div_cancel' (hd_dvd_val z₁.1 z₁.2),
                  ← Nat.mul_div_cancel' (hd_dvd_val z₂.1 z₂.2), hdiv_eq]
              exact Subtype.ext (ZMod.val_injective Q hval_eq)
            calc badLo.card = (badLo.image ψ₁).card := (Finset.card_image_of_injOn hinj₁).symm
              _ ≤ (Finset.univ : Finset (Fin (N_r / d))).card := Finset.card_le_card (Finset.subset_univ _)
              _ = N_r / d := by simp
        have hhi_card : badHi.card ≤ P_r / d := by
          by_cases hP0 : P_r = 0
          · have hem : badHi = ∅ := by
              ext z; simp only [badHi, Finset.mem_filter, Finset.mem_univ, true_and,
                Finset.notMem_empty, iff_false, not_lt, hP0, Nat.sub_zero]
              exact (ZMod.val_lt z.1).le
            rw [hem, Finset.card_empty]; exact Nat.zero_le _
          · have hPd_pos : 0 < P_r / d := Nat.div_pos (Nat.le_of_dvd (by omega) hd_dvd_P) hd_pos
            have hd_dvd_QP : d ∣ Q - P_r := Nat.dvd_sub (hdK ▸ dvd_mul_right d K) hd_dvd_P
            let ψ₂ : L.range → Fin (P_r / d) := fun z =>
              if hz : Q - P_r < z.1.val then
                ⟨(z.1.val - (Q - P_r)) / d, by
                  have hltz : z.1.val < Q := ZMod.val_lt z.1
                  have hlt : z.1.val - (Q - P_r) < d * (P_r / d) := by
                    rw [Nat.mul_div_cancel' hd_dvd_P]; omega
                  exact Nat.div_lt_of_lt_mul hlt⟩
              else ⟨0, hPd_pos⟩
            have hinj₂ : Set.InjOn ψ₂ badHi := fun z₁ hz₁ z₂ hz₂ hEq => by
              have h1 := (Finset.mem_filter.mp hz₁).2
              have h2 := (Finset.mem_filter.mp hz₂).2
              simp only [ψ₂, h1, h2, ↓reduceDIte] at hEq
              have hdiv_eq : (z₁.1.val - (Q - P_r)) / d = (z₂.1.val - (Q - P_r)) / d :=
                congrArg Fin.val hEq
              have hd1 : d ∣ z₁.1.val - (Q - P_r) := Nat.dvd_sub (hd_dvd_val z₁.1 z₁.2) hd_dvd_QP
              have hd2 : d ∣ z₂.1.val - (Q - P_r) := Nat.dvd_sub (hd_dvd_val z₂.1 z₂.2) hd_dvd_QP
              have hsub_eq : z₁.1.val - (Q - P_r) = z₂.1.val - (Q - P_r) := by
                rw [← Nat.mul_div_cancel' hd1, ← Nat.mul_div_cancel' hd2, hdiv_eq]
              exact Subtype.ext (ZMod.val_injective Q (by omega))
            calc badHi.card = (badHi.image ψ₂).card := (Finset.card_image_of_injOn hinj₂).symm
              _ ≤ (Finset.univ : Finset (Fin (P_r / d))).card := Finset.card_le_card (Finset.subset_univ _)
              _ = P_r / d := by simp
        have hsum_div : N_r / d + P_r / d = A_r / d := by
          have h1 : (N_r / d + P_r / d) * d = A_r := by
            rw [add_mul, Nat.div_mul_cancel hd_dvd_N, Nat.div_mul_cancel hd_dvd_P]; omega
          rw [← h1, Nat.mul_div_cancel _ hd_pos]
        calc badZ.card ≤ (badLo ∪ badHi).card := Finset.card_le_card hsub
          _ ≤ badLo.card + badHi.card := Finset.card_union_le _ _
          _ ≤ N_r / d + P_r / d := Nat.add_le_add hlo_card hhi_card
          _ = A_r / d := hsum_div
      let splitX : (Fin m → Fin M) → (Fin m → ZMod Q) × (Fin m → Fin H) := fun x =>
        (fun c => (((x c).1 / H : ℕ) : ZMod Q), fun c => ⟨(x c).1 % H, Nat.mod_lt _ hH_pos⟩)
      have hsplit_inj : Function.Injective splitX := fun x₁ x₂ hEq => by
        funext c
        have hq := congrFun (congrArg Prod.fst hEq) c
        have hr := congrFun (congrArg Prod.snd hEq) c
        have hq1 : (x₁ c).1 / H < Q :=
          Nat.div_lt_of_lt_mul (by rw [mul_comm]; exact (x₁ c).2)
        have hq2 : (x₂ c).1 / H < Q :=
          Nat.div_lt_of_lt_mul (by rw [mul_comm]; exact (x₂ c).2)
        have hq_val : (x₁ c).1 / H = (x₂ c).1 / H := by
          have hv := congrArg ZMod.val hq
          dsimp only [splitX] at hv
          simpa [ZMod.val_natCast, Nat.mod_eq_of_lt hq1, Nat.mod_eq_of_lt hq2] using hv
        have hr_val : (x₁ c).1 % H = (x₂ c).1 % H := congrArg Fin.val hr
        apply Fin.ext
        have e1 := Nat.div_add_mod (x₁ c).1 H
        have e2 := Nat.div_add_mod (x₂ c).1 H
        rw [← e1, ← e2, hq_val, hr_val]
      let badQ : Finset (Fin m → ZMod Q) := Finset.univ.filter (fun q =>
        (⟨L q, ⟨q, rfl⟩⟩ : L.range) ∈ badZ)
      have hmaps : badRow.image splitX ⊆ badQ ×ˢ (Finset.univ : Finset (Fin m → Fin H)) := by
        intro p hp
        rcases Finset.mem_image.mp hp with ⟨x, hx, rfl⟩
        refine Finset.mem_product.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _,
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩⟩, Finset.mem_univ _⟩
        have hne := (Finset.mem_filter.mp hx).2
        set S_full : ℤ := ∑ c : Fin m, row c * ((x c).1 : ℤ)
        set S_hi : ℤ := ∑ c : Fin m, row c * ((((x c).1 / H) * H : ℕ) : ℤ)
        set S_q : ℤ := ∑ c : Fin m, row c * (((x c).1 / H : ℕ) : ℤ)
        have hShi_eq : S_hi = (H : ℤ) * S_q := by
          dsimp only [S_hi, S_q]
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun c _ => by push_cast; ring
        have hrem_c : ∀ c : Fin m,
            ((x c).1 : ℤ) - ((((x c).1 / H) * H : ℕ) : ℤ) = (((x c).1 % H : ℕ) : ℤ) := fun c => by
          have hnat : ((x c).1 / H) * H + (x c).1 % H = (x c).1 := by
            rw [mul_comm]; exact Nat.div_add_mod (x c).1 H
          have hZ : ((((x c).1 / H) * H : ℕ) : ℤ) + (((x c).1 % H : ℕ) : ℤ) = ((x c).1 : ℤ) := by
            exact_mod_cast hnat
          omega
        have hΔ_lo : -((N_r : ℤ) * ((H : ℤ) - 1)) ≤ S_full - S_hi := by
          dsimp only [S_full, S_hi, N_r]
          rw [← Finset.sum_sub_distrib, Nat.cast_sum, Finset.sum_mul, ← Finset.sum_neg_distrib]
          refine Finset.sum_le_sum fun c _ => ?_
          have hfac : row c * ((x c).1 : ℤ) - row c * ((((x c).1 / H) * H : ℕ) : ℤ) =
              row c * (((x c).1 % H : ℕ) : ℤ) := by rw [← mul_sub, hrem_c c]
          rw [hfac]
          have hr_le : (((x c).1 % H : ℕ) : ℤ) ≤ (H : ℤ) - 1 := by
            have := Nat.mod_lt (x c).1 hH_pos; omega
          rcases le_or_gt 0 (row c) with hge | hlt
          · have h0 : (-row c).toNat = 0 := Int.toNat_of_nonpos (by omega)
            rw [h0, Nat.cast_zero, zero_mul, neg_zero]
            exact mul_nonneg hge (Nat.cast_nonneg _)
          · have hneg : ((-row c).toNat : ℤ) = -row c := Int.toNat_of_nonneg (by omega)
            rw [hneg]; nlinarith
        have hΔ_hi : S_full - S_hi ≤ (P_r : ℤ) * ((H : ℤ) - 1) := by
          dsimp only [S_full, S_hi, P_r]
          rw [← Finset.sum_sub_distrib, Nat.cast_sum, Finset.sum_mul]
          refine Finset.sum_le_sum fun c _ => ?_
          have hfac : row c * ((x c).1 : ℤ) - row c * ((((x c).1 / H) * H : ℕ) : ℤ) =
              row c * (((x c).1 % H : ℕ) : ℤ) := by rw [← mul_sub, hrem_c c]
          rw [hfac]
          have hr_le : (((x c).1 % H : ℕ) : ℤ) ≤ (H : ℤ) - 1 := by
            have := Nat.mod_lt (x c).1 hH_pos; omega
          rcases le_or_gt 0 (row c) with hge | hlt
          · have hpos : ((row c).toNat : ℤ) = row c := Int.toNat_of_nonneg hge
            rw [hpos]; nlinarith
          · have h0 : (row c).toNat = 0 := Int.toNat_of_nonpos hlt.le
            rw [h0, Nat.cast_zero, zero_mul]
            exact mul_nonpos_of_nonpos_of_nonneg hlt.le (Nat.cast_nonneg _)
        have hL_cast : (S_q : ZMod Q) = L (splitX x).1 := by
          dsimp only [S_q, L, splitX, AddMonoidHom.coe_mk, ZeroHom.coe_mk]
          rw [Int.cast_sum]
          refine Finset.sum_congr rfl fun c _ => by simp only [Int.cast_mul, Int.cast_natCast]
        set z := L (splitX x).1
        have hz_mod : (z.val : ℤ) = S_q % (Q : ℤ) := by
          rw [← hL_cast]; exact ZMod.val_intCast S_q
        set k := S_q / (Q : ℤ)
        have hSq_decomp : S_q = (Q : ℤ) * k + (z.val : ℤ) := by
          rw [hz_mod]; exact (Int.mul_ediv_add_emod S_q (Q : ℤ)).symm
        have hMZ : (M : ℤ) = (Q : ℤ) * (H : ℤ) := Nat.cast_mul Q H
        have hShi_decomp : S_hi = (M : ℤ) * k + (H : ℤ) * (z.val : ℤ) := by
          rw [hShi_eq, hSq_decomp, hMZ]; ring
        have hz_lt : (z.val : ℤ) < (Q : ℤ) := by exact_mod_cast ZMod.val_lt z
        have hH_posZ : (0 : ℤ) < (H : ℤ) := by exact_mod_cast hH_pos
        have hShi_div : S_hi / (M : ℤ) = k := by
          rw [hShi_decomp, Int.mul_add_ediv_left _ _ (Nat.cast_ne_zero.mpr hM_pos.ne')]
          have hsmall : (H : ℤ) * (z.val : ℤ) < (M : ℤ) := by
            rw [hMZ, mul_comm (Q : ℤ) (H : ℤ)]
            exact mul_lt_mul_of_pos_left hz_lt hH_posZ
          have h0 : ((H : ℤ) * (z.val : ℤ)) / (M : ℤ) = 0 :=
            Int.ediv_eq_zero_of_lt (by positivity) hsmall
          omega
        by_contra hgood
        push Not at hgood
        rcases hgood with ⟨hgeN, hleQP⟩
        have hfull_lo : 0 ≤ (H : ℤ) * (z.val : ℤ) + (S_full - S_hi) := by
          have h1 : (N_r : ℤ) ≤ (z.val : ℤ) := by exact_mod_cast hgeN
          have h2 : (N_r : ℤ) * ((H : ℤ) - 1) ≤ (H : ℤ) * (z.val : ℤ) := by
            have h3 : (N_r : ℤ) * ((H : ℤ) - 1) ≤ (N_r : ℤ) * (H : ℤ) :=
              mul_le_mul_of_nonneg_left (by omega) (Nat.cast_nonneg _)
            have h4 : (N_r : ℤ) * (H : ℤ) ≤ (z.val : ℤ) * (H : ℤ) :=
              mul_le_mul_of_nonneg_right h1 hH_posZ.le
            linarith
          linarith
        have hfull_hi : (H : ℤ) * (z.val : ℤ) + (S_full - S_hi) < (M : ℤ) := by
          have hPQ : P_r ≤ Q := by omega
          have h1 : (z.val : ℤ) ≤ (Q : ℤ) - (P_r : ℤ) := by
            have : (z.val : ℤ) ≤ ((Q - P_r : ℕ) : ℤ) := by exact_mod_cast hleQP
            rwa [Nat.cast_sub hPQ] at this
          have h2 : (H : ℤ) * (z.val : ℤ) ≤ (H : ℤ) * ((Q : ℤ) - (P_r : ℤ)) :=
            mul_le_mul_of_nonneg_left h1 hH_posZ.le
          have h3 : (H : ℤ) * ((Q : ℤ) - (P_r : ℤ)) + (P_r : ℤ) * ((H : ℤ) - 1) = (M : ℤ) - (P_r : ℤ) := by
            rw [hMZ]; ring
          have h4 : (P_r : ℤ) * ((H : ℤ) - 1) ≤ (M : ℤ) - (H : ℤ) * (z.val : ℤ) - (P_r : ℤ) := by linarith
          by_cases hP0 : P_r = 0
          · have hΔ0 : S_full - S_hi ≤ 0 := by rw [hP0, Nat.cast_zero, zero_mul] at hΔ_hi; exact hΔ_hi
            have hsmall : (H : ℤ) * (z.val : ℤ) < (M : ℤ) := by
              rw [hMZ, mul_comm (Q : ℤ) (H : ℤ)]; exact mul_lt_mul_of_pos_left hz_lt hH_posZ
            linarith
          · have hP_pos : (0 : ℤ) < (P_r : ℤ) := by exact_mod_cast Nat.pos_of_ne_zero hP0
            linarith
        have hfull_eq : S_full = (M : ℤ) * k + ((H : ℤ) * (z.val : ℤ) + (S_full - S_hi)) := by
          linarith [hShi_decomp]
        have hfull_div : S_full / (M : ℤ) = k := by
          rw [hfull_eq, Int.mul_add_ediv_left _ _ (Nat.cast_ne_zero.mpr hM_pos.ne'),
            Int.ediv_eq_zero_of_lt hfull_lo hfull_hi, add_zero]
        exact hne (hfull_div.trans hShi_div.symm)
      have hfib_eq : ∀ z : L.range,
          (Finset.univ.filter (fun q : Fin m → ZMod Q => (⟨L q, ⟨q, rfl⟩⟩ : L.range) = z)).card =
            Fintype.card L.ker := fun z => by
        rcases z.2 with ⟨q₀, hq₀⟩
        let φ : L.ker → (Fin m → ZMod Q) := fun u => u.1 + q₀
        have hφ_inj : Function.Injective φ := fun u₁ u₂ h => Subtype.ext (add_right_cancel h)
        have hEq : Finset.univ.filter (fun q : Fin m → ZMod Q => (⟨L q, ⟨q, rfl⟩⟩ : L.range) = z) =
            Finset.univ.image φ := by
          ext q
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image, Subtype.ext_iff]
          constructor
          · intro hLq
            refine ⟨⟨q - q₀, ?_⟩, sub_add_cancel q q₀⟩
            change L (q - q₀) = 0; rw [map_sub, hLq, hq₀, sub_self]
          · rintro ⟨u, rfl⟩
            change L (u.1 + q₀) = z.1; rw [map_add, u.2, zero_add, hq₀]
        rw [hEq, Finset.card_image_of_injective _ hφ_inj, Finset.card_univ]
      have hbadQ_card : badQ.card = badZ.card * Fintype.card L.ker := by
        have hpart := Finset.card_eq_sum_card_fiberwise
          (s := badQ) (t := badZ) (f := fun q => (⟨L q, ⟨q, rfl⟩⟩ : L.range))
          (fun q hq => (Finset.mem_filter.mp hq).2)
        rw [hpart]
        have hcongr : ∀ z ∈ badZ,
            (badQ.filter (fun q => (⟨L q, ⟨q, rfl⟩⟩ : L.range) = z)).card = Fintype.card L.ker :=
          fun z hz => by
            have hfeq : badQ.filter (fun q => (⟨L q, ⟨q, rfl⟩⟩ : L.range) = z) =
                Finset.univ.filter (fun q => (⟨L q, ⟨q, rfl⟩⟩ : L.range) = z) := by
              ext q
              simp only [badQ, Finset.mem_filter, Finset.mem_univ, true_and, and_iff_right_iff_imp]
              intro hq; rwa [hq]
            rw [hfeq, hfib_eq z]
        rw [Finset.sum_congr rfl hcongr, Finset.sum_const, smul_eq_mul]
      have hker_mul_K : Fintype.card L.ker * K = Q ^ m := by
        have hpart := Finset.card_eq_sum_card_fiberwise
          (s := (Finset.univ : Finset (Fin m → ZMod Q)))
          (t := (Finset.univ : Finset L.range))
          (f := fun q => (⟨L q, ⟨q, rfl⟩⟩ : L.range)) (fun _ _ => Finset.mem_univ _)
        rw [Finset.sum_congr rfl fun z _ => hfib_eq z, Finset.sum_const, smul_eq_mul,
          Finset.card_univ, Finset.card_univ, Fintype.card_fun, ZMod.card, Fintype.card_fin] at hpart
        dsimp only [K]; linarith
      have hbadRow_le : badRow.card ≤ badZ.card * Fintype.card L.ker * H ^ m := by
        calc badRow.card = (badRow.image splitX).card :=
              (Finset.card_image_of_injective _ hsplit_inj).symm
          _ ≤ (badQ ×ˢ (Finset.univ : Finset (Fin m → Fin H))).card := Finset.card_le_card hmaps
          _ = badQ.card * H ^ m := by rw [Finset.card_product]; simp
          _ = badZ.card * Fintype.card L.ker * H ^ m := by rw [hbadQ_card]
      have hd_dvd_A : d ∣ A_r := hPN_eq ▸ dvd_add hd_dvd_P hd_dvd_N
      have hmul_Q : badZ.card * Fintype.card L.ker * H ^ m * Q =
          badZ.card * Fintype.card L.ker * H ^ m * (d * K) :=
        congrArg (badZ.card * Fintype.card L.ker * H ^ m * ·) hdK.symm
      calc badRow.card * Q
          ≤ (badZ.card * Fintype.card L.ker * H ^ m) * Q := Nat.mul_le_mul_right Q hbadRow_le
        _ = (badZ.card * Fintype.card L.ker * H ^ m) * (d * K) := hmul_Q
        _ ≤ ((A_r / d) * Fintype.card L.ker * H ^ m) * (d * K) :=
            Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ hbadZ_card))
        _ = ((A_r / d) * d) * (Fintype.card L.ker * K) * H ^ m := by ring
        _ = A_r * Q ^ m * H ^ m := by rw [Nat.div_mul_cancel hd_dvd_A, hker_mul_K]
        _ = A_r * M ^ m := by dsimp [M]; rw [mul_pow]; ring

private lemma matrix_carry_row_card_congr {m Q H M : ℕ} (hM : Q * H = M)
    (hQ_pos : 0 < Q) (hH_pos : 0 < H) (row : Fin m → ℤ) :
    (Finset.univ.filter (fun x : Fin m → Fin M =>
      (∑ c : Fin m, row c * ((x c).1 : ℤ)) / (M : ℤ) ≠
      (∑ c : Fin m, row c * ((((x c).1 / H) * H : ℕ) : ℤ)) / (M : ℤ))).card * Q ≤
      (∑ c : Fin m, (row c).natAbs) * M ^ m := by
  subst hM
  exact matrix_carry_row_card_le hQ_pos hH_pos row

/-- **General Matrix Carry-Truncation Bound (`v1` lines 1086--1099):**
For EVERY integer matrix `g : Matrix (Fin m) (Fin m) ℤ`, any total bit width `w`, and any discarded
bit width `h ≤ w` (`M = 2^w`, `H = 2^h`, `Q = 2^(w - h)`), the fraction of `x : Fin m → Fin M`
where the componentwise floor `⌊(∑ c, g r c * x c) / M⌋` disagrees with the truncated floor
(replacing `x c` by `(x c / H) * H`) is at most
`(∑ r, ∑ c, (g r c).natAbs : ℝ) * (2 : ℝ) ^ (-(w - h : ℤ))`. -/
theorem matrix_carry_trunc_width_card_le {m w h : ℕ} (hh : h ≤ w)
    (g : Matrix (Fin m) (Fin m) ℤ) :
    let M : ℕ := 2 ^ w
    let H : ℕ := 2 ^ h
    let bad := Finset.univ.filter (fun x : Fin m → Fin M =>
      ∃ r : Fin m,
        (∑ c : Fin m, g r c * ((x c).1 : ℤ)) / (M : ℤ) ≠
        (∑ c : Fin m, g r c * ((((x c).1 / H) * H : ℕ) : ℤ)) / (M : ℤ))
    (bad.card : ℝ) / ((M ^ m : ℕ) : ℝ) ≤
      (∑ r : Fin m, ∑ c : Fin m, ((g r c).natAbs : ℝ)) * (2 : ℝ) ^ (-(w - h : ℤ)) := by
  classical
  intro M H bad
  let Q : ℕ := 2 ^ (w - h)
  have hH_pos : 0 < H := Nat.pow_pos Nat.zero_lt_two
  have hQ_pos : 0 < Q := Nat.pow_pos Nat.zero_lt_two
  have hM_pos : 0 < M := Nat.pow_pos Nat.zero_lt_two
  have hM_eq : Q * H = M := by
    dsimp [M, Q, H]; rw [← pow_add]; congr 1; omega
  let badRow : Fin m → Finset (Fin m → Fin M) := fun r =>
    Finset.univ.filter (fun x : Fin m → Fin M =>
      (∑ c : Fin m, g r c * ((x c).1 : ℤ)) / (M : ℤ) ≠
      (∑ c : Fin m, g r c * ((((x c).1 / H) * H : ℕ) : ℤ)) / (M : ℤ))
  have hrow_bound : ∀ r : Fin m,
      (badRow r).card * Q ≤ (∑ c : Fin m, (g r c).natAbs) * M ^ m := fun r =>
    matrix_carry_row_card_congr hM_eq hQ_pos hH_pos (g r)
  have hbad_sub : bad ⊆ Finset.univ.biUnion badRow := fun x hx => by
    rcases (Finset.mem_filter.mp hx).2 with ⟨r, hr⟩
    exact Finset.mem_biUnion.mpr ⟨r, Finset.mem_univ r, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hr⟩⟩
  have htot : bad.card * Q ≤ (∑ r : Fin m, ∑ c : Fin m, (g r c).natAbs) * M ^ m := by
    calc bad.card * Q
        ≤ (Finset.univ.biUnion badRow).card * Q := Nat.mul_le_mul_right Q (Finset.card_le_card hbad_sub)
      _ ≤ (∑ r : Fin m, (badRow r).card) * Q := Nat.mul_le_mul_right Q Finset.card_biUnion_le
      _ = ∑ r : Fin m, (badRow r).card * Q := Finset.sum_mul _ _ _
      _ ≤ ∑ r : Fin m, (∑ c : Fin m, (g r c).natAbs) * M ^ m := Finset.sum_le_sum fun r _ => hrow_bound r
      _ = (∑ r : Fin m, ∑ c : Fin m, (g r c).natAbs) * M ^ m := (Finset.sum_mul _ _ _).symm
  have htotR : (bad.card : ℝ) * (Q : ℝ) ≤
      (∑ r : Fin m, ∑ c : Fin m, ((g r c).natAbs : ℝ)) * ((M ^ m : ℕ) : ℝ) := by
    have hcast : ((bad.card * Q : ℕ) : ℝ) ≤
        (((∑ r : Fin m, ∑ c : Fin m, (g r c).natAbs) * M ^ m : ℕ) : ℝ) := by
      exact_mod_cast htot
    simpa [Nat.cast_mul, Nat.cast_sum] using hcast
  have hMm_pos : (0 : ℝ) < ((M ^ m : ℕ) : ℝ) := by exact_mod_cast pow_pos hM_pos m
  have hQ_posR : (0 : ℝ) < (Q : ℝ) := by exact_mod_cast hQ_pos
  have hdiv : (bad.card : ℝ) / ((M ^ m : ℕ) : ℝ) ≤
      (∑ r : Fin m, ∑ c : Fin m, ((g r c).natAbs : ℝ)) / (Q : ℝ) := by
    rw [div_le_div_iff₀ hMm_pos hQ_posR]
    exact htotR
  refine hdiv.trans_eq ?_
  rw [div_eq_mul_inv]
  congr 1
  dsimp only [Q]
  rw [Nat.cast_pow, Nat.cast_ofNat, ← zpow_natCast, ← zpow_neg]
  congr 1; omega

/-- **Exact `L_j` Grid Matrix Carry-Truncation Bound (`v1` lines 1010--1012, 1091--1099):**
On the scaled `L_j` grid (`M = 2^(2*j)`, `H = 2^(j + j / 2)`, `Q = 2^(j - j / 2)`), keeping
precisely the hot digits `[⌊j/2⌋, j)` yields componentwise floor-carry disagreement fraction at
most `(∑ r, ∑ c, (g r c).natAbs : ℝ) * (2 : ℝ) ^ (-(j - j / 2 : ℤ))` for EVERY integer matrix
`g : Matrix (Fin m) (Fin m) ℤ`. -/
theorem matrix_carry_trunc_Lj_card_le {m j : ℕ} (hj : 1 ≤ j) (g : Matrix (Fin m) (Fin m) ℤ) :
    let h := j + j / 2
    let q := j - j / 2
    let M : ℕ := 2 ^ (2 * j)
    let H : ℕ := 2 ^ h
    let bad := Finset.univ.filter (fun x : Fin m → Fin M =>
      ∃ r : Fin m,
        (∑ c : Fin m, g r c * ((x c).1 : ℤ)) / (M : ℤ) ≠
        (∑ c : Fin m, g r c * ((((x c).1 / H) * H : ℕ) : ℤ)) / (M : ℤ))
    (bad.card : ℝ) / ((M ^ m : ℕ) : ℝ) ≤
      (∑ r : Fin m, ∑ c : Fin m, ((g r c).natAbs : ℝ)) * (2 : ℝ) ^ (-(q : ℤ)) := by
  intro h q M H bad
  have hh_le : h ≤ 2 * j := by dsimp [h]; omega
  have hgen := matrix_carry_trunc_width_card_le hh_le g
  have hexp : -(((2 * j : ℕ) : ℤ) - (h : ℤ)) = -(q : ℤ) := by
    dsimp [h, q]; omega
  rw [hexp] at hgen
  exact hgen

/-- **Matrix Carry-Truncation Bound (`(j, j / 2)` Specialization):** -/
theorem matrix_carry_trunc_card_le {m j : ℕ} (hj : 1 ≤ j) (g : Matrix (Fin m) (Fin m) ℤ) :
    let h := j / 2
    let M : ℕ := 2 ^ j
    let H : ℕ := 2 ^ h
    let bad := Finset.univ.filter (fun x : Fin m → Fin M =>
      ∃ r : Fin m,
        (∑ c : Fin m, g r c * ((x c).1 : ℤ)) / (M : ℤ) ≠
        (∑ c : Fin m, g r c * ((((x c).1 / H) * H : ℕ) : ℤ)) / (M : ℤ))
    (bad.card : ℝ) / ((M ^ m : ℕ) : ℝ) ≤
      (∑ r : Fin m, ∑ c : Fin m, ((g r c).natAbs : ℝ)) * (2 : ℝ) ^ (-(j - h : ℤ)) := by
  intro h M H bad
  exact matrix_carry_trunc_width_card_le (by dsimp [h]; omega) g

/-- **Pure-Mathlib Rare-Error Shannon Entropy Bound (`v1` lines 1072--1080):**
For any uniform finite space `Ω`, `1 ≤ K`, and error reading `E : Ω → Fin K` whose nonzero support
fraction is `p = |{ ω | E ω ≠ 0 }| / |Ω|`:
- if `p = 0`, then `shannonH E = 0`;
- if `0 < p` and `p ≤ 1 / 2`, then
  `shannonH E ≤ p * (1 + Real.log (1 / p)) + p * Real.log (K : ℝ)`. -/
theorem shannonH_rare_error_le {Ω : Type*} [Fintype Ω] [Nonempty Ω]
    {K : ℕ} (hK : 1 ≤ K) (E : Ω → Fin K) :
    let zeroIdx : Fin K := ⟨0, by omega⟩
    let p : ℝ := ((Finset.univ.filter (fun ω : Ω => E ω ≠ zeroIdx)).card : ℝ) / (Fintype.card Ω : ℝ)
    (p = 0 → shannonH E = 0) ∧
    (0 < p → p ≤ 1 / 2 →
      shannonH E ≤ p * (1 + Real.log (1 / p)) + p * Real.log (K : ℝ)) := by
  classical
  intro zeroIdx p
  have hΩ_pos : (0 : ℝ) < (Fintype.card Ω : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  have hcard_split :
      (readingFiber E zeroIdx).card + (Finset.univ.filter (fun ω : Ω => E ω ≠ zeroIdx)).card =
        Fintype.card Ω := by
    have hdisj : Disjoint (readingFiber E zeroIdx) (Finset.univ.filter (fun ω : Ω => E ω ≠ zeroIdx)) := by
      unfold readingFiber
      rw [Finset.disjoint_filter]; intro _ _ h1 h2; exact h2 h1
    have hunion : readingFiber E zeroIdx ∪ Finset.univ.filter (fun ω : Ω => E ω ≠ zeroIdx) = Finset.univ := by
      ext ω; simp only [readingFiber, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
      exact em (E ω = zeroIdx)
    rw [← Finset.card_union_of_disjoint hdisj, hunion, Finset.card_univ]
  have hp0_eq : readingProb E zeroIdx = 1 - p := by
    dsimp only [readingProb, p]
    have hR : ((readingFiber E zeroIdx).card : ℝ) +
        ((Finset.univ.filter (fun ω : Ω => E ω ≠ zeroIdx)).card : ℝ) = (Fintype.card Ω : ℝ) := by
      exact_mod_cast hcard_split
    field_simp [hΩ_pos.ne']
    linarith
  let S : Finset (Fin K) := Finset.univ.erase zeroIdx
  have hsum_S : S.sum (readingProb E) = p := by
    have htot := sum_readingProb E
    have hsplit : Finset.univ.sum (readingProb E) = readingProb E zeroIdx + S.sum (readingProb E) :=
      (Finset.add_sum_erase Finset.univ (readingProb E) (Finset.mem_univ zeroIdx)).symm
    linarith
  constructor
  · intro hp0
    have hS0 : ∀ a ∈ S, readingProb E a = 0 := fun a ha => by
      by_contra hne
      have hpos : 0 < readingProb E a := lt_of_le_of_ne (readingProb_nonneg E a) (Ne.symm hne)
      have hle : readingProb E a ≤ S.sum (readingProb E) :=
        Finset.single_le_sum (fun b _ => readingProb_nonneg E b) ha
      linarith
    unfold shannonH
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ zeroIdx)]
    have hzeroS : S.sum (fun a => readingProb E a * Real.log (readingProb E a)) = 0 :=
      Finset.sum_eq_zero fun a ha => by rw [hS0 a ha, zero_mul]
    rw [hzeroS, hp0_eq, hp0, sub_zero, Real.log_one, mul_zero, add_zero, neg_zero]
  · intro hp_pos hp_le
    -- 1. Zero-class contribution: `-(1 - p) * log (1 - p) ≤ p`
    have h1mp_pos : 0 < 1 - p := by linarith
    have hzero_term : -(readingProb E zeroIdx * Real.log (readingProb E zeroIdx)) ≤ p := by
      rw [hp0_eq]
      have hlog := Real.log_le_sub_one_of_pos (div_pos one_pos h1mp_pos)
      rw [Real.log_div one_ne_zero h1mp_pos.ne', Real.log_one, zero_sub] at hlog
      have hmul := mul_le_mul_of_nonneg_left hlog h1mp_pos.le
      have hrhs : (1 - p) * (1 / (1 - p) - 1) = p := by field_simp [h1mp_pos.ne']; ring
      linarith
    -- 2. Nonzero-class contribution via `gibbs_entropy_le_log` on normalized weights `q_a / p`:
    let r : Fin K → ℝ := fun a => readingProb E a / p
    have hS_card : S.card ≤ K := by
      calc S.card ≤ (Finset.univ : Finset (Fin K)).card := Finset.card_le_card (Finset.subset_univ _)
        _ = K := by simp
    have hr_nn : ∀ a ∈ S, 0 ≤ r a := fun a _ => div_nonneg (readingProb_nonneg E a) hp_pos.le
    have hr_sum : S.sum r = 1 := by
      dsimp only [r]
      rw [← Finset.sum_div, hsum_S, div_self hp_pos.ne']
    have hgibbs := gibbs_entropy_le_log (by omega : 0 < K) hS_card hr_nn hr_sum
    have hmul_gibbs := mul_le_mul_of_nonneg_left hgibbs hp_pos.le
    have hnonzero_eq : p * (-S.sum (fun a => r a * Real.log (r a))) =
        -S.sum (fun a => readingProb E a * Real.log (readingProb E a)) - p * Real.log (1 / p) := by
      have hterm : ∀ a ∈ S,
          p * (r a * Real.log (r a)) =
            readingProb E a * Real.log (readingProb E a) + readingProb E a * Real.log (1 / p) := fun a _ => by
        rcases lt_or_eq_of_le (readingProb_nonneg E a) with hpos | h0
        · dsimp only [r]
          rw [Real.log_div hpos.ne' hp_pos.ne', Real.log_div one_ne_zero hp_pos.ne', Real.log_one]
          field_simp [hp_pos.ne']
          ring
        · dsimp only [r]; rw [← h0]; simp
      calc p * (-S.sum (fun a => r a * Real.log (r a)))
          = -(S.sum (fun a => p * (r a * Real.log (r a)))) := by rw [mul_neg, Finset.mul_sum]
        _ = -(S.sum (fun a => readingProb E a * Real.log (readingProb E a) +
              readingProb E a * Real.log (1 / p))) := by
            congr 1; exact Finset.sum_congr rfl hterm
        _ = -(S.sum (fun a => readingProb E a * Real.log (readingProb E a)) +
              S.sum (fun a => readingProb E a) * Real.log (1 / p)) := by
            rw [Finset.sum_add_distrib, ← Finset.sum_mul]
        _ = -S.sum (fun a => readingProb E a * Real.log (readingProb E a)) - p * Real.log (1 / p) := by
            rw [hsum_S]; ring
    have hnonzero_term : -S.sum (fun a => readingProb E a * Real.log (readingProb E a)) ≤
        p * Real.log (1 / p) + p * Real.log (K : ℝ) := by linarith
    unfold shannonH
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ zeroIdx), neg_add]
    linarith

/-- **Geometric-Series Cauchy Distance Bound (`v1` lines 1048--1053):**
If `d (f (k + 1)) (f k) ≤ C₂ * exp(-c₂ * k)` (`C₂ ≥ 0`, `c₂ > 0`), then for all `j, r : ℕ`,
`d (f j) (f (j + r)) ≤ (C₂ / (1 - exp(-c₂))) * exp(-c₂ * j)`. -/
theorem geom_cauchy_dist_le {α : Type*} (d : α → α → ℝ)
    (hd_self : ∀ x, d x x = 0)
    (hd_symm : ∀ x y, d x y = d y x)
    (hd_tri : ∀ x y z, d x z ≤ d x y + d y z)
    (f : ℕ → α) {C₂ c₂ : ℝ} (hC₂ : 0 ≤ C₂) (hc₂ : 0 < c₂)
    (hstep : ∀ k : ℕ, d (f (k + 1)) (f k) ≤ C₂ * Real.exp (-c₂ * (k : ℝ)))
    (j r : ℕ) :
    d (f j) (f (j + r)) ≤ (C₂ / (1 - Real.exp (-c₂))) * Real.exp (-c₂ * (j : ℝ)) := by
  have hsum : ∀ r : ℕ, d (f j) (f (j + r)) ≤
      C₂ * ∑ t ∈ Finset.range r, Real.exp (-c₂ * ((j + t : ℕ) : ℝ)) := by
    intro r
    induction r with
    | zero => simp [hd_self]
    | succ r ih =>
      rw [Finset.sum_range_succ, mul_add]
      have htri := hd_tri (f j) (f (j + r)) (f (j + (r + 1)))
      have h1 : d (f (j + r)) (f (j + (r + 1))) = d (f ((j + r) + 1)) (f (j + r)) := by
        rw [hd_symm]; congr 1
      have h2 := hstep (j + r)
      linarith
  have hq_lt1 : Real.exp (-c₂) < 1 := Real.exp_lt_one_iff.mpr (by linarith)
  have h1mq_pos : 0 < 1 - Real.exp (-c₂) := by linarith
  have hq_nn : 0 ≤ Real.exp (-c₂) := (Real.exp_pos _).le
  have hgeom : (∑ t ∈ Finset.range r, Real.exp (-c₂ * ((j + t : ℕ) : ℝ))) ≤
      Real.exp (-c₂ * (j : ℝ)) / (1 - Real.exp (-c₂)) := by
    have hfac : (∑ t ∈ Finset.range r, Real.exp (-c₂ * ((j + t : ℕ) : ℝ))) =
        Real.exp (-c₂ * (j : ℝ)) * ∑ t ∈ Finset.range r, (Real.exp (-c₂)) ^ t := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun t _ => ?_
      rw [← Real.exp_nat_mul, ← Real.exp_add]
      congr 1; push_cast; ring
    have hnum : (Real.exp (-c₂) ^ r - 1) / (Real.exp (-c₂) - 1) =
        (1 - Real.exp (-c₂) ^ r) / (1 - Real.exp (-c₂)) := by
      rw [← neg_sub 1 (Real.exp (-c₂) ^ r), ← neg_sub 1 (Real.exp (-c₂)), neg_div_neg_eq]
    rw [hfac, geom_sum_eq hq_lt1.ne, hnum, div_eq_mul_inv]
    have hle1 : (1 - Real.exp (-c₂) ^ r) / (1 - Real.exp (-c₂)) ≤ (1 - Real.exp (-c₂))⁻¹ := by
      rw [← one_div]
      exact div_le_div_of_nonneg_right (by linarith [pow_nonneg hq_nn r]) h1mq_pos.le
    exact mul_le_mul_of_nonneg_left hle1 (Real.exp_pos _).le
  calc d (f j) (f (j + r))
      ≤ C₂ * ∑ t ∈ Finset.range r, Real.exp (-c₂ * ((j + t : ℕ) : ℝ)) := hsum r
    _ ≤ C₂ * (Real.exp (-c₂ * (j : ℝ)) / (1 - Real.exp (-c₂))) :=
        mul_le_mul_of_nonneg_left hgeom hC₂
    _ = (C₂ / (1 - Real.exp (-c₂))) * Real.exp (-c₂ * (j : ℝ)) := by ring

private lemma tendsto_lin_mul_exp_neg_zero {a : ℝ} (ha : 0 < a) :
    Filter.Tendsto (fun j : ℕ => ((j : ℝ) + 1) * Real.exp (-a * (j : ℝ))) Filter.atTop (nhds 0) := by
  have hupper : Filter.Tendsto (fun j : ℕ => (16 / a ^ 2) / ((j : ℝ) + 1)) Filter.atTop (nhds 0) :=
    tendsto_const_nhds.div_atTop
      (Filter.tendsto_atTop_add_const_right _ 1 tendsto_natCast_atTop_atTop)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hupper
    (Filter.Eventually.of_forall fun j => by positivity)
    (Filter.eventually_atTop.mpr ⟨1, fun j hj => ?_⟩)
  have hjR : (1 : ℝ) ≤ (j : ℝ) := Nat.one_le_cast.mpr hj
  have h1 : (a / 4) * ((j : ℝ) + 1) ≤ Real.exp ((a / 2) * (j : ℝ)) := by
    have hlin : (a / 4) * ((j : ℝ) + 1) ≤ (a / 2) * (j : ℝ) := by nlinarith
    linarith [Real.add_one_le_exp ((a / 2) * (j : ℝ))]
  have hsq : ((a / 4) * ((j : ℝ) + 1)) ^ 2 ≤ Real.exp (a * (j : ℝ)) := by
    have hpow := pow_le_pow_left₀ (by positivity) h1 2
    rw [← Real.exp_nat_mul] at hpow
    convert hpow using 2; push_cast; ring
  have hexp_pos : 0 < Real.exp (a * (j : ℝ)) := Real.exp_pos _
  have hj1_pos : (0 : ℝ) < (j : ℝ) + 1 := by positivity
  rw [show -a * (j : ℝ) = -(a * (j : ℝ)) by ring, Real.exp_neg, ← div_eq_mul_inv,
    div_le_div_iff₀ hexp_pos hj1_pos]
  have hmul : (16 / a ^ 2) * ((a / 4) * ((j : ℝ) + 1)) ^ 2 = ((j : ℝ) + 1) ^ 2 := by
    field_simp [ha.ne']; ring
  have hle := mul_le_mul_of_nonneg_left hsq (by positivity : (0 : ℝ) ≤ 16 / a ^ 2)
  linarith [hmul, hle]

/-- **Inner Defect-Error Vanishing (`v1` lines 1096--1130):**
At any fixed `C_G ≥ 0`, `c > 0`, `m : ℕ`, `1 ≤ ℓ`, the inner defect-error product
`√(2 j log 2 + log ℓ) * C_G * (exp(-c j) + √((1 + j + m log ℓ) * 2^(-j/2)))` vanishes as `j → ∞`. -/
theorem inner_defect_error_tendsto_zero {C_G c : ℝ} (hC_G : 0 ≤ C_G) (hc : 0 < c)
    (m : ℕ) {ℓ : ℕ} (hℓ : 1 ≤ ℓ) :
    Filter.Tendsto
      (fun j : ℕ =>
        Real.sqrt (2 * (j : ℝ) * Real.log 2 + Real.log (ℓ : ℝ)) *
          (C_G * (Real.exp (-c * (j : ℝ)) +
            Real.sqrt ((1 + (j : ℝ) + (m : ℝ) * Real.log (ℓ : ℝ)) *
              (2 : ℝ) ^ (-(j : ℝ) / 2)))))
      Filter.atTop (nhds 0) := by
  have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hlogℓ : 0 ≤ Real.log (ℓ : ℝ) := Real.log_nonneg (Nat.one_le_cast.mpr hℓ)
  let A : ℝ := 2 * Real.log 2 + Real.log (ℓ : ℝ) + 1
  let B : ℝ := 1 + (m : ℝ) * Real.log (ℓ : ℝ)
  have hA_pos : 0 < A := by dsimp [A]; linarith
  have hB_pos : 0 < B := by dsimp [B]; positivity
  have hterm1 : Filter.Tendsto
      (fun j : ℕ => C_G * Real.sqrt A * (((j : ℝ) + 1) * Real.exp (-c * (j : ℝ))))
      Filter.atTop (nhds 0) := by
    simpa using (tendsto_const_nhds (x := C_G * Real.sqrt A)).mul (tendsto_lin_mul_exp_neg_zero hc)
  have hterm2 : Filter.Tendsto
      (fun j : ℕ => C_G * Real.sqrt (A * B) *
        (((j : ℝ) + 1) * Real.exp (-(Real.log 2 / 4) * (j : ℝ))))
      Filter.atTop (nhds 0) := by
    have ha : 0 < Real.log 2 / 4 := by positivity
    simpa using (tendsto_const_nhds (x := C_G * Real.sqrt (A * B))).mul
      (tendsto_lin_mul_exp_neg_zero ha)
  have hupper : Filter.Tendsto
      (fun j : ℕ =>
        C_G * Real.sqrt A * (((j : ℝ) + 1) * Real.exp (-c * (j : ℝ))) +
        C_G * Real.sqrt (A * B) * (((j : ℝ) + 1) * Real.exp (-(Real.log 2 / 4) * (j : ℝ))))
      Filter.atTop (nhds 0) := by
    simpa using hterm1.add hterm2
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hupper
    (Filter.Eventually.of_forall fun j => by positivity)
    (Filter.Eventually.of_forall fun j => ?_)
  have hj1_ge1 : (1 : ℝ) ≤ (j : ℝ) + 1 := by linarith [Nat.cast_nonneg (α := ℝ) j]
  have hsq1 : Real.sqrt (2 * (j : ℝ) * Real.log 2 + Real.log (ℓ : ℝ)) ≤
      Real.sqrt A * ((j : ℝ) + 1) := by
    have h1 : 2 * (j : ℝ) * Real.log 2 + Real.log (ℓ : ℝ) ≤ A * ((j : ℝ) + 1) ^ 2 := by
      have hj_le : (j : ℝ) ≤ ((j : ℝ) + 1) ^ 2 := by nlinarith [Nat.cast_nonneg (α := ℝ) j]
      have h1_le : (1 : ℝ) ≤ ((j : ℝ) + 1) ^ 2 := by nlinarith
      dsimp [A]; nlinarith
    calc Real.sqrt (2 * (j : ℝ) * Real.log 2 + Real.log (ℓ : ℝ))
        ≤ Real.sqrt (A * ((j : ℝ) + 1) ^ 2) := Real.sqrt_le_sqrt h1
      _ = Real.sqrt A * Real.sqrt (((j : ℝ) + 1) ^ 2) := Real.sqrt_mul hA_pos.le _
      _ = Real.sqrt A * ((j : ℝ) + 1) := by rw [Real.sqrt_sq (by positivity)]
  have hsq_lin : 2 * (j : ℝ) * Real.log 2 + Real.log (ℓ : ℝ) ≤ A * ((j : ℝ) + 1) := by
    dsimp [A]; nlinarith [Nat.cast_nonneg (α := ℝ) j]
  have hsq_B : 1 + (j : ℝ) + (m : ℝ) * Real.log (ℓ : ℝ) ≤ B * ((j : ℝ) + 1) := by
    dsimp [B]; nlinarith [Nat.cast_nonneg (α := ℝ) j, mul_nonneg (Nat.cast_nonneg (α := ℝ) m) hlogℓ]
  have h2pow : (2 : ℝ) ^ (-(j : ℝ) / 2) = Real.exp (-(Real.log 2 / 2) * (j : ℝ)) := by
    rw [Real.rpow_def_of_pos zero_lt_two]
    congr 1; ring
  have hpart1 : Real.sqrt (2 * (j : ℝ) * Real.log 2 + Real.log (ℓ : ℝ)) * Real.exp (-c * (j : ℝ)) ≤
      Real.sqrt A * (((j : ℝ) + 1) * Real.exp (-c * (j : ℝ))) := by
    have := mul_le_mul_of_nonneg_right hsq1 (Real.exp_pos (-c * (j : ℝ))).le
    linarith
  have hpart2 :
      Real.sqrt (2 * (j : ℝ) * Real.log 2 + Real.log (ℓ : ℝ)) *
        Real.sqrt ((1 + (j : ℝ) + (m : ℝ) * Real.log (ℓ : ℝ)) * (2 : ℝ) ^ (-(j : ℝ) / 2)) ≤
      Real.sqrt (A * B) * (((j : ℝ) + 1) * Real.exp (-(Real.log 2 / 4) * (j : ℝ))) := by
    rw [← Real.sqrt_mul (by positivity), h2pow]
    have hprod_le :
        (2 * (j : ℝ) * Real.log 2 + Real.log (ℓ : ℝ)) *
          ((1 + (j : ℝ) + (m : ℝ) * Real.log (ℓ : ℝ)) * Real.exp (-(Real.log 2 / 2) * (j : ℝ))) ≤
        (A * B) * (((j : ℝ) + 1) * Real.exp (-(Real.log 2 / 4) * (j : ℝ))) ^ 2 := by
      have hexp_sq : (Real.exp (-(Real.log 2 / 4) * (j : ℝ))) ^ 2 =
          Real.exp (-(Real.log 2 / 2) * (j : ℝ)) := by
        rw [← Real.exp_nat_mul]; congr 1; push_cast; ring
      rw [mul_pow, hexp_sq]
      have hmulAB : (2 * (j : ℝ) * Real.log 2 + Real.log (ℓ : ℝ)) *
            (1 + (j : ℝ) + (m : ℝ) * Real.log (ℓ : ℝ)) ≤
          (A * ((j : ℝ) + 1)) * (B * ((j : ℝ) + 1)) :=
        mul_le_mul hsq_lin hsq_B (by positivity) (by positivity)
      have hmul_exp := mul_le_mul_of_nonneg_right hmulAB (Real.exp_pos (-(Real.log 2 / 2) * (j : ℝ))).le
      linarith
    calc Real.sqrt ((2 * (j : ℝ) * Real.log 2 + Real.log (ℓ : ℝ)) *
            ((1 + (j : ℝ) + (m : ℝ) * Real.log (ℓ : ℝ)) * Real.exp (-(Real.log 2 / 2) * (j : ℝ))))
        ≤ Real.sqrt ((A * B) * (((j : ℝ) + 1) * Real.exp (-(Real.log 2 / 4) * (j : ℝ))) ^ 2) :=
          Real.sqrt_le_sqrt hprod_le
      _ = Real.sqrt (A * B) * Real.sqrt ((((j : ℝ) + 1) * Real.exp (-(Real.log 2 / 4) * (j : ℝ))) ^ 2) :=
          Real.sqrt_mul (by positivity) _
      _ = Real.sqrt (A * B) * (((j : ℝ) + 1) * Real.exp (-(Real.log 2 / 4) * (j : ℝ))) := by
          rw [Real.sqrt_sq (by positivity)]
  calc Real.sqrt (2 * (j : ℝ) * Real.log 2 + Real.log (ℓ : ℝ)) *
          (C_G * (Real.exp (-c * (j : ℝ)) +
            Real.sqrt ((1 + (j : ℝ) + (m : ℝ) * Real.log (ℓ : ℝ)) * (2 : ℝ) ^ (-(j : ℝ) / 2))))
      = C_G * (Real.sqrt (2 * (j : ℝ) * Real.log 2 + Real.log (ℓ : ℝ)) * Real.exp (-c * (j : ℝ))) +
        C_G * (Real.sqrt (2 * (j : ℝ) * Real.log 2 + Real.log (ℓ : ℝ)) *
          Real.sqrt ((1 + (j : ℝ) + (m : ℝ) * Real.log (ℓ : ℝ)) * (2 : ℝ) ^ (-(j : ℝ) / 2))) := by ring
    _ ≤ C_G * (Real.sqrt A * (((j : ℝ) + 1) * Real.exp (-c * (j : ℝ)))) +
        C_G * (Real.sqrt (A * B) * (((j : ℝ) + 1) * Real.exp (-(Real.log 2 / 4) * (j : ℝ)))) :=
        add_le_add (mul_le_mul_of_nonneg_left hpart1 hC_G) (mul_le_mul_of_nonneg_left hpart2 hC_G)
    _ = C_G * Real.sqrt A * (((j : ℝ) + 1) * Real.exp (-c * (j : ℝ))) +
        C_G * Real.sqrt (A * B) * (((j : ℝ) + 1) * Real.exp (-(Real.log 2 / 4) * (j : ℝ))) := by ring

end MixedPadAndCarryPart2

/-! #### Part 3: Common-Ultrafilter Fixed-Section Grading Derivation -/

section UltrafilterFixedSectionGradingPart3

/-- **Quantitative Shear Stability from Common-Ultrafilter Fixed-Section Grading:**
From ONE shared ultrafilter `U_col ≤ atTop`, a nonexpansive fixed-axis grading
`gradeFst : ProdState m → FstState m`, Lipschitz first-axis length `fstLen`, shear-equivariant
representations `colRep`, and represented first-axis inclusion `U_fst → Z` (with ZERO
`colBoxRate` or box-calibration premises!), proves
`W.size (W.restrict colInl P) - W.size (W.restrict (colGraphIncl v) P) ≤ C_fstLen * B_disp`. -/
theorem quantitative_shear_stability_of_ultrafilter_grading
    {W : WireOrderSystem} {kSeq : ℕ → ℝ} {NSeq : ℕ → ℕ} {n : ℕ}
    (real : FiniteWireSeqRealization W kSeq NSeq)
    (v : ℕ → Fin n → ℤ)
    (P : W.State (real.realObj (MixedSubquotSeq.fullSeq (2 + 2 * n) NSeq)))
    (U_col : Ultrafilter ℕ) (hU_atTop : (U_col : Filter ℕ) ≤ Filter.atTop)
    {ProdState FstState : ℕ → Type*}
    (prodDist : ∀ m, ProdState m → ProdState m → ℝ)
    (prodShear : ∀ m, (Fin n → ℤ) → ProdState m → ProdState m)
    (fstDist : ∀ m, FstState m → FstState m → ℝ)
    (fstLen : ∀ m, FstState m → ℝ)
    {C_fstLen : ℝ} (hC_fstLen : 0 ≤ C_fstLen)
    (hfstLen_lip : ∀ (m : ℕ) (x y : FstState m),
      |fstLen m x - fstLen m y| ≤ C_fstLen * fstDist m x y)
    (gradeFst : ∀ m, ProdState m → FstState m)
    (hgradeFst_nonexp : ∀ (m : ℕ) (u w : ProdState m),
      fstDist m (gradeFst m u) (gradeFst m w) ≤ prodDist m u w)
    (colRep : (∀ m, ProdState m) →
      W.State (real.realObj (MixedSubquotSeq.fullSeq (2 + 2 * n) NSeq)) → Prop)
    (fstRep : (∀ m, FstState m) →
      W.State (real.realObj (MixedSubquotSeq.fullSeq 2 NSeq)) → Prop)
    (actualProd : ∀ m, ProdState m)
    (hcolRep_P : colRep actualProd P)
    (hcolRep_shear : ∀ (a : ℕ → Fin n → ℤ) (u : ∀ m, ProdState m) (Z),
      colRep u Z →
      colRep (fun m => prodShear m (a m) (u m))
        (W.pushforward (real.realHom (colGraphShearSeqHom (NSeq := NSeq) a)) Z))
    (hfstRep_size_tendsto : ∀ (x : ∀ m, FstState m) (S),
      fstRep x S → Filter.Tendsto (fun m => fstLen m (x m)) U_col (nhds (W.size S)))
    (hgradeFst_P_rep : fstRep (fun m => gradeFst m (actualProd m))
      (W.restrict (real.realHom (colInlSeqHom (n := n) (NSeq := NSeq))) P))
    (hgradeFst_rep_incl : ∀ (u : ∀ m, ProdState m) (Z), colRep u Z →
      ∃ U_fst, fstRep (fun m => gradeFst m (u m)) U_fst ∧
        W.Arrow (real.realHom (colInlSeqHom (n := n) (NSeq := NSeq))) U_fst Z)
    {B_disp : ℝ} (hB_disp : 0 ≤ B_disp)
    (hdisp_limsup : ∀ η : ℝ, 0 < η → ∃ m₀ : ℕ, ∀ m : ℕ, m₀ ≤ m →
      prodDist m (prodShear m (-(v m)) (actualProd m)) (actualProd m) ≤ B_disp + η) :
    W.size (W.restrict (real.realHom (colInlSeqHom (n := n) (NSeq := NSeq))) P) -
      W.size (W.restrict (real.realHom (colGraphInclSeqHom (NSeq := NSeq) v)) P) ≤
      C_fstLen * B_disp := by
  have _hCB_nn : 0 ≤ C_fstLen * B_disp := mul_nonneg hC_fstLen hB_disp
  let i0 := real.realHom (colInlSeqHom (n := n) (NSeq := NSeq))
  have hi0_inj : W.IsInj i0 :=
    real.realHom_inj _ ⟨0, fun m _ => (col_biproduct_identities m).2.2.2.2.1⟩
  let u_neg : ∀ m, ProdState m := fun m => prodShear m (-(v m)) (actualProd m)
  let Z := W.pushforward (real.realHom (colGraphShearSeqHom (NSeq := NSeq) (-v))) P
  have hcolRep_Z : colRep u_neg Z := hcolRep_shear (-v) actualProd P hcolRep_P
  rcases hgradeFst_rep_incl u_neg Z hcolRep_Z with ⟨U_fst, hfstRep_U, harr_U⟩
  have hU_le_resZ : W.le U_fst (W.restrict i0 Z) :=
    W.le_of_arrow_id ((W.arrow_restrict_iff i0 hi0_inj (W.idHom _) U_fst Z).mpr
      (by rwa [W.compHom_id]))
  have hdesc : W.restrict i0 Z =
      W.restrict (real.realHom (colGraphInclSeqHom (NSeq := NSeq) v)) P :=
    restrict_colInl_pushforward_neg_shear real v P
  have hU_size_le : W.size U_fst ≤
      W.size (W.restrict (real.realHom (colGraphInclSeqHom (NSeq := NSeq) v)) P) := by
    rw [← hdesc]
    exact W.size_mono hU_le_resZ
  have hlim_P : Filter.Tendsto (fun m => fstLen m (gradeFst m (actualProd m)))
      (U_col : Filter ℕ) (nhds (W.size (W.restrict i0 P))) :=
    hfstRep_size_tendsto _ _ hgradeFst_P_rep
  have hlim_U : Filter.Tendsto (fun m => fstLen m (gradeFst m (u_neg m)))
      (U_col : Filter ℕ) (nhds (W.size U_fst)) :=
    hfstRep_size_tendsto _ _ hfstRep_U
  have hlim_diff : Filter.Tendsto
      (fun m => fstLen m (gradeFst m (actualProd m)) - fstLen m (gradeFst m (u_neg m)))
      (U_col : Filter ℕ) (nhds (W.size (W.restrict i0 P) - W.size U_fst)) :=
    hlim_P.sub hlim_U
  have hdiff_le : W.size (W.restrict i0 P) - W.size U_fst ≤ C_fstLen * B_disp := by
    apply le_of_forall_pos_le_add
    intro ε hε
    let η : ℝ := ε / (C_fstLen + 1)
    have hη : 0 < η := by positivity
    rcases hdisp_limsup η hη with ⟨m₀, hm₀⟩
    have hev : ∀ᶠ m in (U_col : Filter ℕ),
        fstLen m (gradeFst m (actualProd m)) - fstLen m (gradeFst m (u_neg m)) ≤
          C_fstLen * B_disp + ε := by
      filter_upwards [hU_atTop (Filter.Ici_mem_atTop m₀)] with m hm
      have hlip := (abs_le.mp (hfstLen_lip m (gradeFst m (u_neg m)) (gradeFst m (actualProd m)))).1
      have hne := hgradeFst_nonexp m (u_neg m) (actualProd m)
      have hdisp := hm₀ m hm
      have h1 : fstLen m (gradeFst m (actualProd m)) - fstLen m (gradeFst m (u_neg m)) ≤
          C_fstLen * (B_disp + η) := by
        have hstep1 : C_fstLen * fstDist m (gradeFst m (u_neg m)) (gradeFst m (actualProd m)) ≤
            C_fstLen * prodDist m (u_neg m) (actualProd m) :=
          mul_le_mul_of_nonneg_left hne hC_fstLen
        have hstep2 : C_fstLen * prodDist m (u_neg m) (actualProd m) ≤ C_fstLen * (B_disp + η) :=
          mul_le_mul_of_nonneg_left hdisp hC_fstLen
        linarith
      have hCη : C_fstLen * η ≤ ε := by
        have hle1 : C_fstLen * η ≤ (C_fstLen + 1) * η :=
          mul_le_mul_of_nonneg_right (by linarith) hη.le
        have heq1 : (C_fstLen + 1) * η = ε := by
          dsimp [η]; field_simp [(by linarith : C_fstLen + 1 ≠ 0)]
        linarith
      linarith
    exact le_of_tendsto hlim_diff hev
  linarith

/-- **Universal Column Arrow from Common-Ultrafilter Fixed-Section Grading:**
Discharges per-column product states, per-column graph comparisons, and box-calibration premises:
derives `W.Arrow (singleColSeqHom v) X Y` for ANY integral column `v` with vanishing `-v` product
displacement directly from ONE common product `P`, ONE ultrafilter `U_col`, nonexpansive
`gradeFst`, Lipschitz `fstLen`, and represented inclusion `U_fst → Z`. -/
theorem col_arrow_of_ultrafilter_fixed_section_grading
    {W : WireOrderSystem} {kSeq : ℕ → ℝ} {NSeq : ℕ → ℕ} {n : ℕ}
    (real : FiniteWireSeqRealization W kSeq NSeq)
    (v : ℕ → Fin n → ℤ)
    (X : W.State (real.realObj (MixedSubquotSeq.fullSeq 2 NSeq)))
    (Y : W.State (real.realObj (MixedSubquotSeq.fullSeq (2 * n) NSeq)))
    (P : W.State (real.realObj (MixedSubquotSeq.fullSeq (2 + 2 * n) NSeq)))
    (hfst : W.Arrow (real.realHom (colFstSeqHom (n := n) (NSeq := NSeq))) P X)
    (hsnd : W.Arrow (real.realHom (colSndSeqHom (n := n) (NSeq := NSeq))) P Y)
    (hsize_ge : W.size X + W.size Y ≤ W.size P)
    (U_col : Ultrafilter ℕ) (hU_atTop : (U_col : Filter ℕ) ≤ Filter.atTop)
    {ProdState FstState : ℕ → Type*}
    (prodDist : ∀ m, ProdState m → ProdState m → ℝ)
    (prodShear : ∀ m, (Fin n → ℤ) → ProdState m → ProdState m)
    (fstDist : ∀ m, FstState m → FstState m → ℝ)
    (fstLen : ∀ m, FstState m → ℝ)
    {C_fstLen : ℝ} (hC_fstLen : 0 ≤ C_fstLen)
    (hfstLen_lip : ∀ (m : ℕ) (x y : FstState m),
      |fstLen m x - fstLen m y| ≤ C_fstLen * fstDist m x y)
    (gradeFst : ∀ m, ProdState m → FstState m)
    (hgradeFst_nonexp : ∀ (m : ℕ) (u w : ProdState m),
      fstDist m (gradeFst m u) (gradeFst m w) ≤ prodDist m u w)
    (colRep : (∀ m, ProdState m) →
      W.State (real.realObj (MixedSubquotSeq.fullSeq (2 + 2 * n) NSeq)) → Prop)
    (fstRep : (∀ m, FstState m) →
      W.State (real.realObj (MixedSubquotSeq.fullSeq 2 NSeq)) → Prop)
    (actualProd : ∀ m, ProdState m)
    (hcolRep_P : colRep actualProd P)
    (hcolRep_shear : ∀ (a : ℕ → Fin n → ℤ) (u : ∀ m, ProdState m) (Z),
      colRep u Z →
      colRep (fun m => prodShear m (a m) (u m))
        (W.pushforward (real.realHom (colGraphShearSeqHom (NSeq := NSeq) a)) Z))
    (hfstRep_size_tendsto : ∀ (x : ∀ m, FstState m) (S),
      fstRep x S → Filter.Tendsto (fun m => fstLen m (x m)) U_col (nhds (W.size S)))
    (hgradeFst_P_rep : fstRep (fun m => gradeFst m (actualProd m))
      (W.restrict (real.realHom (colInlSeqHom (n := n) (NSeq := NSeq))) P))
    (hgradeFst_rep_incl : ∀ (u : ∀ m, ProdState m) (Z), colRep u Z →
      ∃ U_fst, fstRep (fun m => gradeFst m (u m)) U_fst ∧
        W.Arrow (real.realHom (colInlSeqHom (n := n) (NSeq := NSeq))) U_fst Z)
    (hvanish_neg_shear : ∀ ε : ℝ, 0 < ε → ∃ m₀ : ℕ, ∀ m : ℕ, m₀ ≤ m →
      prodDist m (prodShear m (-(v m)) (actualProd m)) (actualProd m) ≤ ε) :
    W.Arrow (real.realHom (singleColSeqHom (NSeq := NSeq) v)) X Y := by
  have hprod := col_product_state_identities real X Y P hfst hsnd hsize_ge
  have hstab := quantitative_shear_stability_of_ultrafilter_grading real v P U_col hU_atTop
    prodDist prodShear fstDist fstLen hC_fstLen hfstLen_lip gradeFst hgradeFst_nonexp
    colRep fstRep actualProd hcolRep_P hcolRep_shear hfstRep_size_tendsto
    hgradeFst_P_rep hgradeFst_rep_incl (B_disp := 0) le_rfl
    (fun η hη => by simpa using hvanish_neg_shear η hη)
  rw [hprod.1, mul_zero] at hstab
  have hsize : W.size X ≤
      W.size (W.restrict (real.realHom (colGraphInclSeqHom (NSeq := NSeq) v)) P) := by linarith
  exact (col_arrow_of_graph_subgroup_size_ge real v X Y P hfst hsnd hsize).2.2

/-- Cast-transported wrapper of `col_arrow_of_ultrafilter_fixed_section_grading`. -/
theorem col_arrow_of_ultrafilter_fixed_section_grading_cast
    {W : WireOrderSystem} {kSeq : ℕ → ℝ} {NSeq : ℕ → ℕ} {n : ℕ}
    (real : FiniteWireSeqRealization W kSeq NSeq)
    (v : ℕ → Fin n → ℤ)
    {ColSrc A : W.Obj} (colHom : W.Hom ColSrc A)
    (hColSrc : ColSrc = real.realObj (MixedSubquotSeq.fullSeq 2 NSeq))
    (hA : A = real.realObj (MixedSubquotSeq.fullSeq (2 * n) NSeq))
    (hcolHom : W.castHom hColSrc hA colHom = real.realHom (singleColSeqHom (NSeq := NSeq) v))
    (X : W.State ColSrc) (Y : W.State A)
    (P : W.State (real.realObj (MixedSubquotSeq.fullSeq (2 + 2 * n) NSeq)))
    (hfst : W.Arrow (W.castHom rfl hColSrc.symm (real.realHom (colFstSeqHom (n := n) (NSeq := NSeq)))) P X)
    (hsnd : W.Arrow (W.castHom rfl hA.symm (real.realHom (colSndSeqHom (n := n) (NSeq := NSeq)))) P Y)
    (hsize_ge : W.size X + W.size Y ≤ W.size P)
    (U_col : Ultrafilter ℕ) (hU_atTop : (U_col : Filter ℕ) ≤ Filter.atTop)
    {ProdState FstState : ℕ → Type*}
    (prodDist : ∀ m, ProdState m → ProdState m → ℝ)
    (prodShear : ∀ m, (Fin n → ℤ) → ProdState m → ProdState m)
    (fstDist : ∀ m, FstState m → FstState m → ℝ)
    (fstLen : ∀ m, FstState m → ℝ)
    {C_fstLen : ℝ} (hC_fstLen : 0 ≤ C_fstLen)
    (hfstLen_lip : ∀ (m : ℕ) (x y : FstState m),
      |fstLen m x - fstLen m y| ≤ C_fstLen * fstDist m x y)
    (gradeFst : ∀ m, ProdState m → FstState m)
    (hgradeFst_nonexp : ∀ (m : ℕ) (u w : ProdState m),
      fstDist m (gradeFst m u) (gradeFst m w) ≤ prodDist m u w)
    (colRep : (∀ m, ProdState m) →
      W.State (real.realObj (MixedSubquotSeq.fullSeq (2 + 2 * n) NSeq)) → Prop)
    (fstRep : (∀ m, FstState m) →
      W.State (real.realObj (MixedSubquotSeq.fullSeq 2 NSeq)) → Prop)
    (actualProd : ∀ m, ProdState m)
    (hcolRep_P : colRep actualProd P)
    (hcolRep_shear : ∀ (a : ℕ → Fin n → ℤ) (u : ∀ m, ProdState m) (Z),
      colRep u Z →
      colRep (fun m => prodShear m (a m) (u m))
        (W.pushforward (real.realHom (colGraphShearSeqHom (NSeq := NSeq) a)) Z))
    (hfstRep_size_tendsto : ∀ (x : ∀ m, FstState m) (S),
      fstRep x S → Filter.Tendsto (fun m => fstLen m (x m)) U_col (nhds (W.size S)))
    (hgradeFst_P_rep : fstRep (fun m => gradeFst m (actualProd m))
      (W.restrict (real.realHom (colInlSeqHom (n := n) (NSeq := NSeq))) P))
    (hgradeFst_rep_incl : ∀ (u : ∀ m, ProdState m) (Z), colRep u Z →
      ∃ U_fst, fstRep (fun m => gradeFst m (u m)) U_fst ∧
        W.Arrow (real.realHom (colInlSeqHom (n := n) (NSeq := NSeq))) U_fst Z)
    (hvanish_neg_shear : ∀ ε : ℝ, 0 < ε → ∃ m₀ : ℕ, ∀ m : ℕ, m₀ ≤ m →
      prodDist m (prodShear m (-(v m)) (actualProd m)) (actualProd m) ≤ ε) :
    W.Arrow colHom X Y := by
  subst hColSrc; subst hA
  change colHom = _ at hcolHom
  subst hcolHom
  exact col_arrow_of_ultrafilter_fixed_section_grading real v X Y P hfst hsnd hsize_ge
    U_col hU_atTop prodDist prodShear fstDist fstLen hC_fstLen hfstLen_lip
    gradeFst hgradeFst_nonexp colRep fstRep actualProd hcolRep_P hcolRep_shear
    hfstRep_size_tendsto hgradeFst_P_rep hgradeFst_rep_incl hvanish_neg_shear

end UltrafilterFixedSectionGradingPart3

end

end IntegralMTBrauer
