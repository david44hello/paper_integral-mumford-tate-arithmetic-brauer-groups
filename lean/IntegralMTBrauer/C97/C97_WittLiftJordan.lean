-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Data.ZMod.Basic
public import Mathlib.FieldTheory.IntermediateField.Adjoin.Defs
public import Mathlib.FieldTheory.IntermediateField.Basic
public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs
public import Mathlib.NumberTheory.Padics.PadicIntegers
public import Mathlib.NumberTheory.Padics.RingHoms

import Mathlib.Analysis.Complex.Cardinality
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Basic.Countable.Defs
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.FieldTheory.IntermediateField.Adjoin.Basic
import Mathlib.FieldTheory.IsAlgClosed.Basic
import Mathlib.GroupTheory.Index
import Mathlib.GroupTheory.OrderOfElement
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.NumberTheory.Padics.PadicNumbers
import Mathlib.RingTheory.Polynomial.Basic
import Mathlib.Tactic

namespace IntegralMTBrauer

@[expose] public section

/-! ### Witt / `H²`-Averaging Lift to `ℤ_[ℓ]`, Countable Subfield Embedding into `ℂ`,
and Characteristic-0 Jordan Deduction of Mod-`ℓ` Commutativity (`v1` lines 2409–2417)

1. **Part 1 (`padic_witt_lift_gl_of_coprime`):**
   Given a prime `ℓ`, dimension `m`, finite group `K` with `Nat.Coprime ℓ (Fintype.card K)`, and
   homomorphism `ρ₀ : K →* GL_m(ZMod ℓ)`, lifts `ρ₀` inductively mod `ℓ^(r+1)` via `H²`-averaging
   of the additive `Mat_m(ZMod ℓ)` 2-cocycle (`b(g) = -|K|⁻¹ ∑_k c(g, k)`), and assembles the
   compatible inverse limit into `ρ : K →* GL_m(ℤ_[ℓ])` reducing mod `ℓ` to `ρ₀` (preserving
   injectivity).
2. **Part 2 (`exists_ringHom_adjoin_finset_complex`, `exists_complex_gl_rep_of_padic`):**
   Embeds `IntermediateField.adjoin ℚ (S : Set L)` into `ℂ` for any finite subset `S` of a
   characteristic-0 field `L` (by induction on `S`: `IsAlgClosed.lift` in the algebraic step and
   uncountability of `ℂ` vs. countability of the algebraic closure of a countable subfield in the
   transcendental step), producing an injective representation `K →* GL_m(ℂ)`.
3. **Part 3 (`hJordan_comm_of_complex_jordan`, `not_prime_dvd_factorial_of_lt`):**
   Deduces the mod-`ℓ` prime-to-`ℓ` commutativity bound
   `a ^ (J_0 !) * b ^ (J_0 !) = b ^ (J_0 !) * a ^ (J_0 !)` on `LieS ⧸ U` directly from
   prime-independent classical characteristic-0 Jordan's theorem on `GL_m(ℂ)` (`m ≤ dimS`),
   together with `¬ (ℓ ∣ J_0 !)` whenever `J_0 < ℓ`. -/

/-! #### Part 1: Inductive `H²`-Averaging Lift `GL_m(ZMod ℓ) → GL_m(ℤ_[ℓ])` -/

section WittLiftPart1

/-- Additive kernel embedding `a ↦ ℓ^r * a.val (mod ℓ^(r+1))` from `ZMod ℓ` into `ZMod (ℓ^(r+1))`. -/
private def zmodPowEmbed (ℓ r : ℕ) : ZMod ℓ → ZMod (ℓ ^ (r + 1)) :=
  fun a => ((ℓ : ZMod (ℓ ^ (r + 1))) ^ r) * ((a.val : ℕ) : ZMod (ℓ ^ (r + 1)))

private lemma zmodPowEmbed_natCast {ℓ r : ℕ} [Fact ℓ.Prime] (k : ℕ) :
    zmodPowEmbed ℓ r (k : ZMod ℓ) =
      ((ℓ : ZMod (ℓ ^ (r + 1))) ^ r) * (k : ZMod (ℓ ^ (r + 1))) := by
  have hℓ : 0 < ℓ := (Fact.out : ℓ.Prime).pos
  have : NeZero ℓ := ⟨hℓ.ne'⟩
  unfold zmodPowEmbed
  rw [ZMod.val_natCast]
  have hdiv : k = k % ℓ + ℓ * (k / ℓ) := (Nat.mod_add_div k ℓ).symm
  have hmul : ℓ ^ r * k = ℓ ^ r * (k % ℓ) + ℓ ^ (r + 1) * (k / ℓ) := by
    calc ℓ ^ r * k = ℓ ^ r * (k % ℓ + ℓ * (k / ℓ)) := by rw [← hdiv]
      _ = ℓ ^ r * (k % ℓ) + (ℓ ^ r * ℓ) * (k / ℓ) := by ring
      _ = ℓ ^ r * (k % ℓ) + ℓ ^ (r + 1) * (k / ℓ) := by rw [pow_succ]
  have hcast := congrArg (fun t : ℕ => (t : ZMod (ℓ ^ (r + 1)))) hmul
  rw [Nat.cast_mul, Nat.cast_add, Nat.cast_mul, Nat.cast_mul,
    ZMod.natCast_self, zero_mul, add_zero, Nat.cast_pow] at hcast
  exact hcast.symm

private lemma zmodPowEmbed_zero (ℓ r : ℕ) : zmodPowEmbed ℓ r 0 = 0 := by
  simp [zmodPowEmbed]

private lemma zmodPowEmbed_add {ℓ r : ℕ} [Fact ℓ.Prime] (a b : ZMod ℓ) :
    zmodPowEmbed ℓ r (a + b) = zmodPowEmbed ℓ r a + zmodPowEmbed ℓ r b := by
  have : NeZero ℓ := ⟨(Fact.out : ℓ.Prime).pos.ne'⟩
  have hab : a + b = ((a.val + b.val : ℕ) : ZMod ℓ) := by push_cast; simp
  rw [hab, zmodPowEmbed_natCast]
  unfold zmodPowEmbed
  push_cast
  ring

private lemma zmodPowEmbed_neg {ℓ r : ℕ} [Fact ℓ.Prime] (a : ZMod ℓ) :
    zmodPowEmbed ℓ r (-a) = -zmodPowEmbed ℓ r a := by
  have h := zmodPowEmbed_add (ℓ := ℓ) (r := r) a (-a)
  rw [add_neg_cancel, zmodPowEmbed_zero] at h
  exact eq_neg_of_add_eq_zero_right h.symm

private lemma zmodPowEmbed_injective {ℓ r : ℕ} [Fact ℓ.Prime] :
    Function.Injective (zmodPowEmbed ℓ r) := by
  have hℓ : 0 < ℓ := (Fact.out : ℓ.Prime).pos
  have : NeZero ℓ := ⟨hℓ.ne'⟩
  intro a b hEq
  have hsub : zmodPowEmbed ℓ r (a - b) = 0 := by
    rw [sub_eq_add_neg, zmodPowEmbed_add, zmodPowEmbed_neg, hEq, add_neg_cancel]
  unfold zmodPowEmbed at hsub
  have hcast : ((ℓ ^ r * (a - b).val : ℕ) : ZMod (ℓ ^ (r + 1))) = 0 := by
    push_cast; exact hsub
  rw [ZMod.natCast_eq_zero_iff, pow_succ] at hcast
  have hdvd : ℓ ∣ (a - b).val := (Nat.mul_dvd_mul_iff_left (pow_pos hℓ r)).mp hcast
  have hlt : (a - b).val < ℓ := ZMod.val_lt (a - b)
  have hval0 : (a - b).val = 0 := Nat.eq_zero_of_dvd_of_lt hdvd hlt
  exact sub_eq_zero.mp ((ZMod.val_eq_zero (a - b)).mp hval0)

private lemma zmodPowEmbed_mul_left {ℓ r : ℕ} [Fact ℓ.Prime]
    (x : ZMod (ℓ ^ (r + 1))) (a : ZMod ℓ) :
    x * zmodPowEmbed ℓ r a =
      zmodPowEmbed ℓ r (ZMod.castHom (dvd_pow_self ℓ (Nat.succ_ne_zero r)) (ZMod ℓ) x * a) := by
  have hℓ : 0 < ℓ := (Fact.out : ℓ.Prime).pos
  have : NeZero ℓ := ⟨hℓ.ne'⟩
  have : NeZero (ℓ ^ (r + 1)) := ⟨(pow_pos hℓ (r + 1)).ne'⟩
  have hcast_x : ZMod.castHom (dvd_pow_self ℓ (Nat.succ_ne_zero r)) (ZMod ℓ) x = (x.val : ZMod ℓ) := by
    conv_lhs => rw [← ZMod.natCast_zmod_val x]
    rw [map_natCast]
  have hprod : (x.val : ZMod ℓ) * a = ((x.val * a.val : ℕ) : ZMod ℓ) := by push_cast; simp
  rw [hcast_x, hprod, zmodPowEmbed_natCast]
  unfold zmodPowEmbed
  push_cast
  rw [ZMod.natCast_zmod_val]
  ring

private lemma zmodPowEmbed_mul_zmodPowEmbed {ℓ r : ℕ} [Fact ℓ.Prime] (hr : 1 ≤ r)
    (a b : ZMod ℓ) :
    zmodPowEmbed ℓ r a * zmodPowEmbed ℓ r b = 0 := by
  unfold zmodPowEmbed
  have hpow : ((ℓ : ZMod (ℓ ^ (r + 1))) ^ r) * ((ℓ : ZMod (ℓ ^ (r + 1))) ^ r) = 0 := by
    have hcast : ((ℓ ^ r * ℓ ^ r : ℕ) : ZMod (ℓ ^ (r + 1))) = 0 := by
      rw [ZMod.natCast_eq_zero_iff, ← pow_add]
      exact pow_dvd_pow ℓ (by omega)
    push_cast at hcast
    exact hcast
  calc (((ℓ : ZMod (ℓ ^ (r + 1))) ^ r) * (a.val : ZMod (ℓ ^ (r + 1)))) *
        (((ℓ : ZMod (ℓ ^ (r + 1))) ^ r) * (b.val : ZMod (ℓ ^ (r + 1))))
      = (((ℓ : ZMod (ℓ ^ (r + 1))) ^ r) * ((ℓ : ZMod (ℓ ^ (r + 1))) ^ r)) *
          ((a.val : ZMod (ℓ ^ (r + 1))) * (b.val : ZMod (ℓ ^ (r + 1)))) := by ring
    _ = 0 := by rw [hpow, zero_mul]

private lemma castHom_zmodPowEmbed {ℓ r : ℕ} [Fact ℓ.Prime] (a : ZMod ℓ) :
    ZMod.castHom (pow_dvd_pow ℓ (Nat.le_succ r)) (ZMod (ℓ ^ r)) (zmodPowEmbed ℓ r a) = 0 := by
  unfold zmodPowEmbed
  rw [map_mul, map_pow, map_natCast, ← Nat.cast_pow, ZMod.natCast_self, zero_mul]

private lemma exists_zmodPowEmbed_of_castHom_eq_zero {ℓ r : ℕ} [Fact ℓ.Prime]
    {y : ZMod (ℓ ^ (r + 1))}
    (hy : ZMod.castHom (pow_dvd_pow ℓ (Nat.le_succ r)) (ZMod (ℓ ^ r)) y = 0) :
    ∃ a : ZMod ℓ, y = zmodPowEmbed ℓ r a := by
  have hℓ : 0 < ℓ := (Fact.out : ℓ.Prime).pos
  have : NeZero (ℓ ^ (r + 1)) := ⟨(pow_pos hℓ (r + 1)).ne'⟩
  have hcast : ((y.val : ℕ) : ZMod (ℓ ^ r)) = 0 := by
    have := hy
    conv_lhs at this => rw [← ZMod.natCast_zmod_val y]
    rwa [map_natCast] at this
  rcases (ZMod.natCast_eq_zero_iff y.val (ℓ ^ r)).mp hcast with ⟨q, hq⟩
  refine ⟨(q : ZMod ℓ), ?_⟩
  rw [zmodPowEmbed_natCast]
  have hEq : y = ((y.val : ℕ) : ZMod (ℓ ^ (r + 1))) := (ZMod.natCast_zmod_val y).symm
  rw [hEq, hq]
  push_cast
  rfl

/-- Matrix-level kernel embedding `A ↦ A.map (zmodPowEmbed ℓ r)` from `Mat_m(ZMod ℓ)` into
`Mat_m(ZMod (ℓ^(r+1)))`. -/
private def matPowEmbed (ℓ r m : ℕ) (A : Matrix (Fin m) (Fin m) (ZMod ℓ)) :
    Matrix (Fin m) (Fin m) (ZMod (ℓ ^ (r + 1))) :=
  A.map (zmodPowEmbed ℓ r)

private lemma matPowEmbed_zero (ℓ r m : ℕ) : matPowEmbed ℓ r m 0 = 0 := by
  ext i j; simp [matPowEmbed, zmodPowEmbed_zero]

private lemma matPowEmbed_add {ℓ r m : ℕ} [Fact ℓ.Prime]
    (A B : Matrix (Fin m) (Fin m) (ZMod ℓ)) :
    matPowEmbed ℓ r m (A + B) = matPowEmbed ℓ r m A + matPowEmbed ℓ r m B := by
  ext i j; simp [matPowEmbed, zmodPowEmbed_add]

private lemma matPowEmbed_injective {ℓ r m : ℕ} [Fact ℓ.Prime] :
    Function.Injective (matPowEmbed ℓ r m) := fun A B hEq => by
  ext i j
  exact zmodPowEmbed_injective (congrFun (congrFun hEq i) j)

private lemma matPowEmbed_mul_left {ℓ r m : ℕ} [Fact ℓ.Prime]
    (X : Matrix (Fin m) (Fin m) (ZMod (ℓ ^ (r + 1))))
    (A : Matrix (Fin m) (Fin m) (ZMod ℓ)) :
    X * matPowEmbed ℓ r m A =
      matPowEmbed ℓ r m
        (X.map (ZMod.castHom (dvd_pow_self ℓ (Nat.succ_ne_zero r)) (ZMod ℓ)) * A) := by
  ext i j
  simp only [Matrix.mul_apply, matPowEmbed, Matrix.map_apply]
  have hsum : ∀ s : Finset (Fin m),
      s.sum (fun k => X i k * zmodPowEmbed ℓ r (A k j)) =
      zmodPowEmbed ℓ r (s.sum fun k =>
        ZMod.castHom (dvd_pow_self ℓ (Nat.succ_ne_zero r)) (ZMod ℓ) (X i k) * A k j) := by
    intro s
    induction s using Finset.induction_on with
    | empty => simp [zmodPowEmbed_zero]
    | @insert a s ha ih =>
      rw [Finset.sum_insert ha, Finset.sum_insert ha, zmodPowEmbed_add, ih, zmodPowEmbed_mul_left]
  exact hsum Finset.univ

private lemma matPowEmbed_mul_right {ℓ r m : ℕ} [Fact ℓ.Prime]
    (A : Matrix (Fin m) (Fin m) (ZMod ℓ))
    (X : Matrix (Fin m) (Fin m) (ZMod (ℓ ^ (r + 1)))) :
    matPowEmbed ℓ r m A * X =
      matPowEmbed ℓ r m
        (A * X.map (ZMod.castHom (dvd_pow_self ℓ (Nat.succ_ne_zero r)) (ZMod ℓ))) := by
  ext i j
  simp only [Matrix.mul_apply, matPowEmbed, Matrix.map_apply]
  have hsum : ∀ s : Finset (Fin m),
      s.sum (fun k => zmodPowEmbed ℓ r (A i k) * X k j) =
      zmodPowEmbed ℓ r (s.sum fun k =>
        A i k * ZMod.castHom (dvd_pow_self ℓ (Nat.succ_ne_zero r)) (ZMod ℓ) (X k j)) := by
    intro s
    induction s using Finset.induction_on with
    | empty => simp [zmodPowEmbed_zero]
    | @insert a s ha ih =>
      rw [Finset.sum_insert ha, Finset.sum_insert ha, zmodPowEmbed_add, ih,
        mul_comm (zmodPowEmbed ℓ r (A i a)), zmodPowEmbed_mul_left, mul_comm (A i a)]
  exact hsum Finset.univ

private lemma matPowEmbed_mul_matPowEmbed {ℓ r m : ℕ} [Fact ℓ.Prime] (hr : 1 ≤ r)
    (A B : Matrix (Fin m) (Fin m) (ZMod ℓ)) :
    matPowEmbed ℓ r m A * matPowEmbed ℓ r m B = 0 := by
  ext i j
  simp only [Matrix.mul_apply, matPowEmbed, Matrix.map_apply, Matrix.zero_apply]
  exact Finset.sum_eq_zero fun k _ => zmodPowEmbed_mul_zmodPowEmbed hr (A i k) (B k j)

private lemma one_add_matPowEmbed_mul {ℓ r m : ℕ} [Fact ℓ.Prime] (hr : 1 ≤ r)
    (A B : Matrix (Fin m) (Fin m) (ZMod ℓ)) :
    (1 + matPowEmbed ℓ r m A) * (1 + matPowEmbed ℓ r m B) =
      1 + matPowEmbed ℓ r m (A + B) := by
  rw [add_mul, mul_add, mul_add, Matrix.one_mul, Matrix.one_mul, Matrix.mul_one,
    matPowEmbed_mul_matPowEmbed hr, add_zero, add_assoc, add_comm (matPowEmbed ℓ r m B),
    ← matPowEmbed_add]

private lemma matPowEmbed_map_castHom {ℓ r m : ℕ} [Fact ℓ.Prime]
    (A : Matrix (Fin m) (Fin m) (ZMod ℓ)) :
    (matPowEmbed ℓ r m A).map (ZMod.castHom (pow_dvd_pow ℓ (Nat.le_succ r)) (ZMod (ℓ ^ r))) = 0 := by
  ext i j
  exact castHom_zmodPowEmbed (A i j)

private lemma exists_matPowEmbed_of_map_eq_zero {ℓ r m : ℕ} [Fact ℓ.Prime]
    {M : Matrix (Fin m) (Fin m) (ZMod (ℓ ^ (r + 1)))}
    (hM : M.map (ZMod.castHom (pow_dvd_pow ℓ (Nat.le_succ r)) (ZMod (ℓ ^ r))) = 0) :
    ∃ A : Matrix (Fin m) (Fin m) (ZMod ℓ), M = matPowEmbed ℓ r m A := by
  have hex : ∀ i j, ∃ a : ZMod ℓ, M i j = zmodPowEmbed ℓ r a := fun i j =>
    exists_zmodPowEmbed_of_castHom_eq_zero (congrFun (congrFun hM i) j)
  choose A hA using hex
  exact ⟨A, by ext i j; exact hA i j⟩

/-- `1 + matPowEmbed ℓ r m A` as a unit in `GL_m(ZMod (ℓ^(r+1)))` when `1 ≤ r`. -/
private def oneAddMatPowUnit {ℓ r m : ℕ} [Fact ℓ.Prime] (hr : 1 ≤ r)
    (A : Matrix (Fin m) (Fin m) (ZMod ℓ)) :
    Matrix.GeneralLinearGroup (Fin m) (ZMod (ℓ ^ (r + 1))) where
  val := 1 + matPowEmbed ℓ r m A
  inv := 1 + matPowEmbed ℓ r m (-A)
  val_inv := by rw [one_add_matPowEmbed_mul hr, add_neg_cancel, matPowEmbed_zero, add_zero]
  inv_val := by rw [one_add_matPowEmbed_mul hr, neg_add_cancel, matPowEmbed_zero, add_zero]

/-- Any matrix over `ZMod (ℓ^(r+1))` (`1 ≤ r`) whose mod-`ℓ^r` reduction is a unit in `GL_m(ZMod (ℓ^r))`
is itself a unit in `GL_m(ZMod (ℓ^(r+1)))`. -/
private noncomputable def liftGLMatrixStep {ℓ r m : ℕ} [Fact ℓ.Prime] (hr : 1 ≤ r)
    (U : Matrix.GeneralLinearGroup (Fin m) (ZMod (ℓ ^ r))) :
    { V : Matrix.GeneralLinearGroup (Fin m) (ZMod (ℓ ^ (r + 1))) //
      V.val.map (ZMod.castHom (pow_dvd_pow ℓ (Nat.le_succ r)) (ZMod (ℓ ^ r))) = U.val } := by
  let π : ZMod (ℓ ^ (r + 1)) →+* ZMod (ℓ ^ r) :=
    ZMod.castHom (pow_dvd_pow ℓ (Nat.le_succ r)) (ZMod (ℓ ^ r))
  have hℓ : 0 < ℓ := (Fact.out : ℓ.Prime).pos
  have : NeZero (ℓ ^ r) := ⟨(pow_pos hℓ r).ne'⟩
  let A : Matrix (Fin m) (Fin m) (ZMod (ℓ ^ (r + 1))) := fun i j => ((U.val i j).val : ZMod (ℓ ^ (r + 1)))
  let B : Matrix (Fin m) (Fin m) (ZMod (ℓ ^ (r + 1))) := fun i j => ((U.inv i j).val : ZMod (ℓ ^ (r + 1)))
  have hA : A.map π = U.val := by
    ext i j
    change π (((U.val i j).val : ℕ) : ZMod (ℓ ^ (r + 1))) = U.val i j
    rw [map_natCast, ZMod.natCast_zmod_val]
  have hB : B.map π = U.inv := by
    ext i j
    change π (((U.inv i j).val : ℕ) : ZMod (ℓ ^ (r + 1))) = U.inv i j
    rw [map_natCast, ZMod.natCast_zmod_val]
  have hAB : (A * B - 1).map π = 0 := by
    rw [Matrix.map_sub _ (map_sub π), Matrix.map_mul, hA, hB,
      Matrix.map_one π (map_zero π) (map_one π), U.val_inv, sub_self]
  have hBA : (B * A - 1).map π = 0 := by
    rw [Matrix.map_sub _ (map_sub π), Matrix.map_mul, hB, hA,
      Matrix.map_one π (map_zero π) (map_one π), U.inv_val, sub_self]
  let E₁ := Classical.choose (exists_matPowEmbed_of_map_eq_zero hAB)
  have hE₁ : A * B = 1 + matPowEmbed ℓ r m E₁ :=
    eq_add_of_sub_eq' (Classical.choose_spec (exists_matPowEmbed_of_map_eq_zero hAB))
  let E₂ := Classical.choose (exists_matPowEmbed_of_map_eq_zero hBA)
  have hE₂ : B * A = 1 + matPowEmbed ℓ r m E₂ :=
    eq_add_of_sub_eq' (Classical.choose_spec (exists_matPowEmbed_of_map_eq_zero hBA))
  let R : Matrix (Fin m) (Fin m) (ZMod (ℓ ^ (r + 1))) := B * (1 + matPowEmbed ℓ r m (-E₁))
  let L : Matrix (Fin m) (Fin m) (ZMod (ℓ ^ (r + 1))) := (1 + matPowEmbed ℓ r m (-E₂)) * B
  have hAR : A * R = 1 := by
    calc A * R = (A * B) * (1 + matPowEmbed ℓ r m (-E₁)) := by rw [Matrix.mul_assoc]
      _ = (1 + matPowEmbed ℓ r m E₁) * (1 + matPowEmbed ℓ r m (-E₁)) := by rw [hE₁]
      _ = 1 := by rw [one_add_matPowEmbed_mul hr, add_neg_cancel, matPowEmbed_zero, add_zero]
  have hLA : L * A = 1 := by
    calc L * A = (1 + matPowEmbed ℓ r m (-E₂)) * (B * A) := by rw [Matrix.mul_assoc]
      _ = (1 + matPowEmbed ℓ r m (-E₂)) * (1 + matPowEmbed ℓ r m E₂) := by rw [hE₂]
      _ = 1 := by rw [one_add_matPowEmbed_mul hr, neg_add_cancel, matPowEmbed_zero, add_zero]
  have hLR : L = R := by
    calc L = L * 1 := (Matrix.mul_one L).symm
      _ = L * (A * R) := by rw [hAR]
      _ = (L * A) * R := (Matrix.mul_assoc L A R).symm
      _ = R := by rw [hLA, Matrix.one_mul]
  exact ⟨⟨A, R, hAR, hLR ▸ hLA⟩, hA⟩

/-- **Inductive `H²`-Averaging Lift Step (`ZMod (ℓ^r) → ZMod (ℓ^(r+1))`):**
Given `1 ≤ r`, a finite group `K` with `Nat.Coprime ℓ (Fintype.card K)`, `ρ₀ : K →* GL_m(ZMod ℓ)`,
and `ρ_r : K →* GL_m(ZMod (ℓ^r))` reducing mod `ℓ` to `ρ₀`, produces a group homomorphism
`ρ_{r+1} : K →* GL_m(ZMod (ℓ^(r+1)))` reducing mod `ℓ^r` to `ρ_r`. -/
private theorem lift_hom_step {ℓ r m : ℕ} [Fact ℓ.Prime] (hr : 1 ≤ r)
    {K : Type*} [Group K] [Fintype K]
    (hcop : Nat.Coprime ℓ (Fintype.card K))
    (ρ₀ : K →* Matrix.GeneralLinearGroup (Fin m) (ZMod ℓ))
    (ρ_r : K →* Matrix.GeneralLinearGroup (Fin m) (ZMod (ℓ ^ r)))
    (hred₀ : ∀ g : K,
      (ρ_r g).val.map (ZMod.castHom (dvd_pow_self ℓ (by omega)) (ZMod ℓ)) = (ρ₀ g).val) :
    ∃ ρ_next : K →* Matrix.GeneralLinearGroup (Fin m) (ZMod (ℓ ^ (r + 1))),
      ∀ g : K,
        (ρ_next g).val.map (ZMod.castHom (pow_dvd_pow ℓ (Nat.le_succ r)) (ZMod (ℓ ^ r))) =
          (ρ_r g).val := by
  let π : ZMod (ℓ ^ (r + 1)) →+* ZMod (ℓ ^ r) :=
    ZMod.castHom (pow_dvd_pow ℓ (Nat.le_succ r)) (ZMod (ℓ ^ r))
  let red₁ : ZMod (ℓ ^ (r + 1)) →+* ZMod ℓ :=
    ZMod.castHom (dvd_pow_self ℓ (Nat.succ_ne_zero r)) (ZMod ℓ)
  let red_r : ZMod (ℓ ^ r) →+* ZMod ℓ :=
    ZMod.castHom (dvd_pow_self ℓ (by omega)) (ZMod ℓ)
  have hcomp_red : red_r.comp π = red₁ := by
    exact ZMod.castHom_comp (dvd_pow_self ℓ (by omega)) (pow_dvd_pow ℓ (Nat.le_succ r))
  -- Step 1: Set-theoretic lift `f : K → GL_m(ZMod (ℓ^(r+1)))`
  let f : K → Matrix.GeneralLinearGroup (Fin m) (ZMod (ℓ ^ (r + 1))) :=
    fun g => (liftGLMatrixStep hr (ρ_r g)).1
  have hf_red : ∀ g : K, (f g).val.map π = (ρ_r g).val :=
    fun g => (liftGLMatrixStep hr (ρ_r g)).2
  have hf_red₁ : ∀ g : K, (f g).val.map red₁ = (ρ₀ g).val := fun g => by
    rw [← hcomp_red]
    have hmap : ((f g).val.map π).map red_r = (f g).val.map (red_r.comp π) := by
      ext i j; rfl
    rw [← hmap, hf_red g, hred₀ g]
  have hf_inv_red₁ : ∀ g : K, (f g).inv.map red₁ = (ρ₀ g).inv := fun g => by
    have hmul : (ρ₀ g).val * (f g).inv.map red₁ = 1 := by
      rw [← hf_red₁ g, ← Matrix.map_mul, (f g).val_inv, Matrix.map_one red₁ (map_zero _) (map_one _)]
    calc (f g).inv.map red₁ = 1 * (f g).inv.map red₁ := (Matrix.one_mul _).symm
      _ = ((ρ₀ g).inv * (ρ₀ g).val) * (f g).inv.map red₁ := by rw [(ρ₀ g).inv_val]
      _ = (ρ₀ g).inv * ((ρ₀ g).val * (f g).inv.map red₁) := Matrix.mul_assoc _ _ _
      _ = (ρ₀ g).inv := by rw [hmul, Matrix.mul_one]
  -- Step 2: Extract additive 2-cocycle `c : K → K → Mat_m(ZMod ℓ)` with
  -- `(f g * f h * (f (g * h))⁻¹).val = 1 + matPowEmbed ℓ r m (c g h)`.
  have hc_ex : ∀ g h : K, ∃ C : Matrix (Fin m) (Fin m) (ZMod ℓ),
      (f g * f h * (f (g * h))⁻¹).val = 1 + matPowEmbed ℓ r m C := by
    intro g h
    have hsub0 : ((f g * f h * (f (g * h))⁻¹).val - 1).map π = 0 := by
      have hinv_π : ((f (g * h))⁻¹).val.map π = (ρ_r (g * h)).inv := by
        have h1 : (ρ_r (g * h)).val * ((f (g * h))⁻¹).val.map π = 1 := by
          rw [← hf_red (g * h), ← Matrix.map_mul]
          change ((f (g * h)).val * (f (g * h)).inv).map π = 1
          rw [(f (g * h)).val_inv, Matrix.map_one π (map_zero _) (map_one _)]
        calc ((f (g * h))⁻¹).val.map π = 1 * ((f (g * h))⁻¹).val.map π := (Matrix.one_mul _).symm
          _ = ((ρ_r (g * h)).inv * (ρ_r (g * h)).val) * ((f (g * h))⁻¹).val.map π := by
              rw [(ρ_r (g * h)).inv_val]
          _ = (ρ_r (g * h)).inv * ((ρ_r (g * h)).val * ((f (g * h))⁻¹).val.map π) :=
              Matrix.mul_assoc _ _ _
          _ = (ρ_r (g * h)).inv := by rw [h1, Matrix.mul_one]
      rw [Matrix.map_sub _ (map_sub π), Matrix.map_one π (map_zero _) (map_one _)]
      change (((f g).val * (f h).val) * ((f (g * h))⁻¹).val).map π - 1 = 0
      rw [Matrix.map_mul, Matrix.map_mul, hf_red g, hf_red h, hinv_π]
      have hmul_r : (ρ_r g).val * (ρ_r h).val = (ρ_r (g * h)).val := by
        rw [map_mul]; rfl
      rw [hmul_r, (ρ_r (g * h)).val_inv, sub_self]
    rcases exists_matPowEmbed_of_map_eq_zero hsub0 with ⟨C, hC⟩
    exact ⟨C, eq_add_of_sub_eq' hC⟩
  choose c hc using hc_ex
  have hmul_f : ∀ g h : K, (f g).val * (f h).val = (1 + matPowEmbed ℓ r m (c g h)) * (f (g * h)).val := by
    intro g h
    have h1 := hc g h
    change ((f g).val * (f h).val) * (f (g * h)).inv = 1 + matPowEmbed ℓ r m (c g h) at h1
    calc (f g).val * (f h).val
        = ((f g).val * (f h).val) * 1 := (Matrix.mul_one _).symm
      _ = ((f g).val * (f h).val) * ((f (g * h)).inv * (f (g * h)).val) := by
          rw [(f (g * h)).inv_val]
      _ = (((f g).val * (f h).val) * (f (g * h)).inv) * (f (g * h)).val :=
          (Matrix.mul_assoc _ _ _).symm
      _ = (1 + matPowEmbed ℓ r m (c g h)) * (f (g * h)).val := by rw [h1]
  -- Helper: conjugation of `1 + matPowEmbed A` by `f g`
  have hconj : ∀ (g : K) (A : Matrix (Fin m) (Fin m) (ZMod ℓ)),
      (f g).val * (1 + matPowEmbed ℓ r m A) =
        (1 + matPowEmbed ℓ r m ((ρ₀ g).val * A * (ρ₀ g).inv)) * (f g).val := by
    intro g A
    rw [mul_add, add_mul, Matrix.mul_one, Matrix.one_mul,
      matPowEmbed_mul_left, matPowEmbed_mul_right, hf_red₁ g]
    congr 1
    congr 1
    rw [Matrix.mul_assoc, Matrix.mul_assoc, (ρ₀ g).inv_val, Matrix.mul_one]
  -- Step 3: 2-cocycle identity `c g h + c (g * h) k = ρ₀ g * c h k * (ρ₀ g)⁻¹ + c g (h * k)`
  have hcocycle : ∀ g h k : K,
      c g h + c (g * h) k = (ρ₀ g).val * c h k * (ρ₀ g).inv + c g (h * k) := by
    intro g h k
    have hlhs : ((f g).val * (f h).val) * (f k).val =
        (1 + matPowEmbed ℓ r m (c g h + c (g * h) k)) * (f (g * h * k)).val := by
      rw [hmul_f g h, Matrix.mul_assoc, hmul_f (g * h) k, ← Matrix.mul_assoc,
        one_add_matPowEmbed_mul hr]
    have hrhs : (f g).val * ((f h).val * (f k).val) =
        (1 + matPowEmbed ℓ r m ((ρ₀ g).val * c h k * (ρ₀ g).inv + c g (h * k))) *
          (f (g * h * k)).val := by
      rw [hmul_f h k, ← Matrix.mul_assoc, hconj g (c h k), Matrix.mul_assoc, hmul_f g (h * k),
        ← Matrix.mul_assoc, one_add_matPowEmbed_mul hr, mul_assoc g h k]
    have heq_mul : (1 + matPowEmbed ℓ r m (c g h + c (g * h) k)) * (f (g * h * k)).val =
        (1 + matPowEmbed ℓ r m ((ρ₀ g).val * c h k * (ρ₀ g).inv + c g (h * k))) *
          (f (g * h * k)).val := by
      rw [← hlhs, ← hrhs, Matrix.mul_assoc]
    have heq_one : 1 + matPowEmbed ℓ r m (c g h + c (g * h) k) =
        1 + matPowEmbed ℓ r m ((ρ₀ g).val * c h k * (ρ₀ g).inv + c g (h * k)) := by
      have hmul_inv := congrArg (fun M => M * (f (g * h * k)).inv) heq_mul
      simp only [Matrix.mul_assoc, (f (g * h * k)).val_inv, Matrix.mul_one] at hmul_inv
      simpa only [Matrix.mul_assoc] using hmul_inv
    exact matPowEmbed_injective (add_left_cancel heq_one)
  -- Step 4: Average `b g := - |K|⁻¹ • ∑_k c g k` using `Nat.Coprime ℓ (Fintype.card K)`
  have hK_ne : ((Fintype.card K : ℕ) : ZMod ℓ) ≠ 0 := by
    rw [Ne, ZMod.natCast_eq_zero_iff]
    intro hdvd
    have hgcd := Nat.dvd_gcd (dvd_refl ℓ) hdvd
    rw [hcop.gcd_eq_one] at hgcd
    exact (Fact.out : ℓ.Prime).ne_one (Nat.dvd_one.mp hgcd)
  let invK : ZMod ℓ := ((Fintype.card K : ℕ) : ZMod ℓ)⁻¹
  have hinvK : invK * ((Fintype.card K : ℕ) : ZMod ℓ) = 1 := inv_mul_cancel₀ hK_ne
  let b : K → Matrix (Fin m) (Fin m) (ZMod ℓ) :=
    fun g => -(invK • (Finset.univ.sum fun k : K => c g k))
  have hcoboundary : ∀ g h : K,
      b g + (ρ₀ g).val * b h * (ρ₀ g).inv + c g h = b (g * h) := by
    intro g h
    have hsum : Finset.univ.sum (fun k : K => c g h + c (g * h) k) =
        Finset.univ.sum (fun k : K => (ρ₀ g).val * c h k * (ρ₀ g).inv + c g (h * k)) :=
      Finset.sum_congr rfl fun k _ => hcocycle g h k
    rw [Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ] at hsum
    have hshift : (Finset.univ.sum fun k : K => c g (h * k)) =
        Finset.univ.sum fun k : K => c g k :=
      Fintype.sum_equiv (Equiv.mulLeft h) _ _ (fun _ => rfl)
    have hconj_sum : (Finset.univ.sum fun k : K => (ρ₀ g).val * c h k * (ρ₀ g).inv) =
        (ρ₀ g).val * (Finset.univ.sum fun k : K => c h k) * (ρ₀ g).inv := by
      rw [Matrix.mul_sum, Matrix.sum_mul]
    rw [hshift, hconj_sum] at hsum
    have hscaled := congrArg (fun M => invK • M) hsum
    simp only [smul_add] at hscaled
    have hcancel_K : invK • (Fintype.card K • c g h) = c g h := by
      rw [← Nat.cast_smul_eq_nsmul (ZMod ℓ), smul_smul, hinvK, one_smul]
    rw [hcancel_K] at hscaled
    have hconj_smul : invK • ((ρ₀ g).val * (Finset.univ.sum fun k : K => c h k) * (ρ₀ g).inv) =
        (ρ₀ g).val * (invK • (Finset.univ.sum fun k : K => c h k)) * (ρ₀ g).inv := by
      rw [← Matrix.smul_mul, ← Matrix.mul_smul]
    rw [hconj_smul] at hscaled
    dsimp only [b]
    rw [Matrix.mul_neg, Matrix.neg_mul]
    ext i j
    have hij := congrFun (congrFun hscaled i) j
    simp only [Matrix.add_apply, Matrix.neg_apply] at hij ⊢
    linear_combination hij
  -- Step 5: Corrected multiplicative lift `ρ_next g := oneAddMatPowUnit hr (b g) * f g`
  let ρ_fun : K → Matrix.GeneralLinearGroup (Fin m) (ZMod (ℓ ^ (r + 1))) :=
    fun g => oneAddMatPowUnit hr (b g) * f g
  have hρ_mul : ∀ g h : K, ρ_fun (g * h) = ρ_fun g * ρ_fun h := by
    intro g h
    ext i j
    change ((1 + matPowEmbed ℓ r m (b (g * h))) * (f (g * h)).val) i j =
      (((1 + matPowEmbed ℓ r m (b g)) * (f g).val) *
        ((1 + matPowEmbed ℓ r m (b h)) * (f h).val)) i j
    have hmat : ((1 + matPowEmbed ℓ r m (b g)) * (f g).val) *
        ((1 + matPowEmbed ℓ r m (b h)) * (f h).val) =
        (1 + matPowEmbed ℓ r m (b (g * h))) * (f (g * h)).val := by
      calc ((1 + matPowEmbed ℓ r m (b g)) * (f g).val) *
            ((1 + matPowEmbed ℓ r m (b h)) * (f h).val)
          = (1 + matPowEmbed ℓ r m (b g)) *
              (((f g).val * (1 + matPowEmbed ℓ r m (b h))) * (f h).val) := by
              simp only [Matrix.mul_assoc]
        _ = (1 + matPowEmbed ℓ r m (b g)) *
              (((1 + matPowEmbed ℓ r m ((ρ₀ g).val * b h * (ρ₀ g).inv)) * (f g).val) * (f h).val) := by
              rw [hconj g (b h)]
        _ = ((1 + matPowEmbed ℓ r m (b g)) *
              (1 + matPowEmbed ℓ r m ((ρ₀ g).val * b h * (ρ₀ g).inv))) *
              ((f g).val * (f h).val) := by
              simp only [Matrix.mul_assoc]
        _ = (1 + matPowEmbed ℓ r m (b g + (ρ₀ g).val * b h * (ρ₀ g).inv)) *
              ((1 + matPowEmbed ℓ r m (c g h)) * (f (g * h)).val) := by
              rw [one_add_matPowEmbed_mul hr, hmul_f g h]
        _ = ((1 + matPowEmbed ℓ r m (b g + (ρ₀ g).val * b h * (ρ₀ g).inv)) *
              (1 + matPowEmbed ℓ r m (c g h))) * (f (g * h)).val :=
              (Matrix.mul_assoc _ _ _).symm
        _ = (1 + matPowEmbed ℓ r m (b g + (ρ₀ g).val * b h * (ρ₀ g).inv + c g h)) *
              (f (g * h)).val := by
              rw [one_add_matPowEmbed_mul hr]
        _ = (1 + matPowEmbed ℓ r m (b (g * h))) * (f (g * h)).val := by
              rw [hcoboundary g h]
    rw [hmat]
  have hρ_one : ρ_fun 1 = 1 := by
    have h1 := hρ_mul 1 1
    rw [mul_one] at h1
    exact mul_left_cancel (by rw [← h1, mul_one] : ρ_fun 1 * ρ_fun 1 = ρ_fun 1 * 1)
  refine ⟨{ toFun := ρ_fun, map_one' := hρ_one, map_mul' := fun g h => (hρ_mul g h) }, fun g => ?_⟩
  change ((1 + matPowEmbed ℓ r m (b g)) * (f g).val).map π = (ρ_r g).val
  rw [Matrix.map_mul, Matrix.map_add _ (map_add π), Matrix.map_one π (map_zero _) (map_one _),
    matPowEmbed_map_castHom, add_zero, Matrix.one_mul, hf_red g]

/-- Compatibility between `PadicInt.toZModPow 1` and `PadicInt.toZMod`. -/
private lemma zmod_cast_comp_toZModPow_one (ℓ : ℕ) [Fact ℓ.Prime] :
    (ZMod.castHom (by simp : ℓ ∣ ℓ ^ 1) (ZMod ℓ)).comp (PadicInt.toZModPow (p := ℓ) 1) =
      (PadicInt.toZMod : ℤ_[ℓ] →+* ZMod ℓ) := by
  apply ZMod.ringHom_eq_of_ker_eq
  ext x
  simp only [RingHom.mem_ker, RingHom.comp_apply]
  have hcast_inj : Function.Injective (ZMod.castHom (by simp : ℓ ∣ ℓ ^ 1) (ZMod ℓ)) := by
    intro a b hEq
    have hval : a.val = b.val := by
      have : NeZero ℓ := ⟨(Fact.out : ℓ.Prime).pos.ne'⟩
      have : NeZero (ℓ ^ 1) := ⟨(pow_pos (Fact.out : ℓ.Prime).pos 1).ne'⟩
      have ha : ZMod.castHom (by simp : ℓ ∣ ℓ ^ 1) (ZMod ℓ) a = (a.val : ZMod ℓ) := by
        conv_lhs => rw [← ZMod.natCast_zmod_val a]; rw [map_natCast]
      have hb : ZMod.castHom (by simp : ℓ ∣ ℓ ^ 1) (ZMod ℓ) b = (b.val : ZMod ℓ) := by
        conv_lhs => rw [← ZMod.natCast_zmod_val b]; rw [map_natCast]
      rw [ha, hb] at hEq
      have hva : a.val < ℓ := by simpa [pow_one] using ZMod.val_lt a
      have hvb : b.val < ℓ := by simpa [pow_one] using ZMod.val_lt b
      have hval_eq := congrArg ZMod.val hEq
      rw [ZMod.val_natCast, ZMod.val_natCast, Nat.mod_eq_of_lt hva, Nat.mod_eq_of_lt hvb] at hval_eq
      exact hval_eq
    exact ZMod.val_injective (ℓ ^ 1) hval
  have hker1 : (ZMod.castHom (by simp : ℓ ∣ ℓ ^ 1) (ZMod ℓ) (PadicInt.toZModPow 1 x) = 0) ↔
      PadicInt.toZModPow 1 x = 0 := by
    constructor
    · intro h; exact hcast_inj (h.trans (map_zero _).symm)
    · intro h; rw [h, map_zero]
  rw [hker1, ← RingHom.mem_ker, PadicInt.ker_toZModPow 1, pow_one,
    ← PadicInt.maximalIdeal_eq_span_p, ← PadicInt.ker_toZMod, RingHom.mem_ker]

/-- **Part 1 Main Theorem (Witt / `H²`-Averaging Lift from `GL_m(ZMod ℓ)` to `GL_m(ℤ_[ℓ])`):**
For any prime `ℓ`, dimension `m`, finite group `K` with `Nat.Coprime ℓ (Fintype.card K)`, and
representation `ρ₀ : K →* GL_m(ZMod ℓ)`, there exists a representation `ρ : K →* GL_m(ℤ_[ℓ])`
reducing mod `ℓ` to `ρ₀`; in particular, if `ρ₀` is injective then `ρ` is injective. -/
theorem padic_witt_lift_gl_of_coprime {ℓ m : ℕ} [Fact ℓ.Prime]
    {K : Type*} [Group K] [Fintype K]
    (hcop : Nat.Coprime ℓ (Fintype.card K))
    (ρ₀ : K →* Matrix.GeneralLinearGroup (Fin m) (ZMod ℓ)) :
    ∃ ρ : K →* Matrix.GeneralLinearGroup (Fin m) ℤ_[ℓ],
      (∀ g : K, (ρ g).val.map PadicInt.toZMod = (ρ₀ g).val) ∧
      (Function.Injective ρ₀ → Function.Injective ρ) := by
  have hℓ : 0 < ℓ := (Fact.out : ℓ.Prime).pos
  -- Build a compatible tower `ρ_tower r : K →* GL_m(ZMod (ℓ^(r+1)))` by recursion on `r`
  let e₁ : ZMod ℓ ≃+* ZMod (ℓ ^ 1) := ZMod.ringEquivCongr (pow_one ℓ).symm
  let ρ_base : K →* Matrix.GeneralLinearGroup (Fin m) (ZMod (ℓ ^ 1)) :=
    (Matrix.GeneralLinearGroup.map e₁.toRingHom).comp ρ₀
  have hbase_red : ∀ g : K,
      (ρ_base g).val.map (ZMod.castHom (dvd_pow_self ℓ (by omega)) (ZMod ℓ)) = (ρ₀ g).val := by
    intro g
    ext i j
    change ZMod.castHom (dvd_pow_self ℓ (by omega)) (ZMod ℓ) (e₁ ((ρ₀ g).val i j)) = (ρ₀ g).val i j
    have : NeZero ℓ := ⟨hℓ.ne'⟩
    conv_lhs => rw [← ZMod.natCast_zmod_val ((ρ₀ g).val i j)]
    rw [map_natCast, map_natCast, ZMod.natCast_zmod_val]
  -- Inductive tower carrying `ρ_r` together with its mod-`ℓ` reduction to `ρ₀`
  let TowerType (r : ℕ) :=
    { ρ_r : K →* Matrix.GeneralLinearGroup (Fin m) (ZMod (ℓ ^ (r + 1))) //
      ∀ g : K, (ρ_r g).val.map (ZMod.castHom (dvd_pow_self ℓ (Nat.succ_ne_zero r)) (ZMod ℓ)) =
        (ρ₀ g).val }
  let stepFn : ∀ (r : ℕ) (prev : TowerType r),
      { next : TowerType (r + 1) //
        ∀ g : K, (next.1 g).val.map (ZMod.castHom (pow_dvd_pow ℓ (Nat.le_succ (r + 1)))
          (ZMod (ℓ ^ (r + 1)))) = (prev.1 g).val } := fun r prev => by
    have hex := lift_hom_step (r := r + 1) (by omega) hcop ρ₀ prev.1 prev.2
    let ρ_next := Classical.choose hex
    have hnext := Classical.choose_spec hex
    have hnext_red₀ : ∀ g : K,
        (ρ_next g).val.map (ZMod.castHom (dvd_pow_self ℓ (Nat.succ_ne_zero (r + 1))) (ZMod ℓ)) =
          (ρ₀ g).val := fun g => by
      have hcomp :
          (ZMod.castHom (dvd_pow_self ℓ (Nat.succ_ne_zero r)) (ZMod ℓ)).comp
            (ZMod.castHom (pow_dvd_pow ℓ (Nat.le_succ (r + 1))) (ZMod (ℓ ^ (r + 1)))) =
          ZMod.castHom (dvd_pow_self ℓ (Nat.succ_ne_zero (r + 1))) (ZMod ℓ) :=
        ZMod.castHom_comp _ _
      rw [← hcomp]
      have hmap : ((ρ_next g).val.map
          (ZMod.castHom (pow_dvd_pow ℓ (Nat.le_succ (r + 1))) (ZMod (ℓ ^ (r + 1))))).map
          (ZMod.castHom (dvd_pow_self ℓ (Nat.succ_ne_zero r)) (ZMod ℓ)) =
          (ρ_next g).val.map
            ((ZMod.castHom (dvd_pow_self ℓ (Nat.succ_ne_zero r)) (ZMod ℓ)).comp
              (ZMod.castHom (pow_dvd_pow ℓ (Nat.le_succ (r + 1))) (ZMod (ℓ ^ (r + 1))))) := by
        ext i j; rfl
      rw [← hmap, hnext g, prev.2 g]
    exact ⟨⟨ρ_next, hnext_red₀⟩, hnext⟩
  let tower : ∀ r : ℕ, TowerType r := Nat.rec ⟨ρ_base, hbase_red⟩ (fun r prev => (stepFn r prev).1)
  have hcompat : ∀ r (g : K),
      ((tower (r + 1)).1 g).val.map
        (ZMod.castHom (pow_dvd_pow ℓ (Nat.le_succ (r + 1))) (ZMod (ℓ ^ (r + 1)))) =
      ((tower r).1 g).val :=
    fun r g => (stepFn r (tower r)).2 g
  -- Assemble the `ℤ_[ℓ]` matrix `A g` entrywise via `PadicInt.ofIntSeq`
  let seq (g : K) (i j : Fin m) : ℕ → ℤ
    | 0 => 0
    | r + 1 => ((((tower r).1 g).val i j).val : ℤ)
  have hdvd : ∀ (g : K) (i j : Fin m) (n : ℕ), (ℓ : ℤ) ^ n ∣ seq g i j (n + 1) - seq g i j n := by
    intro g i j n
    cases n with
    | zero => simp [seq]
    | succ r =>
      have : NeZero (ℓ ^ (r + 2)) := ⟨(pow_pos hℓ (r + 2)).ne'⟩
      have : NeZero (ℓ ^ (r + 1)) := ⟨(pow_pos hℓ (r + 1)).ne'⟩
      have hc := congrFun (congrFun (hcompat r g) i) j
      simp only [Matrix.map_apply] at hc
      have hcast : ((seq g i j (r + 2) : ℤ) : ZMod (ℓ ^ (r + 1))) =
          ((seq g i j (r + 1) : ℤ) : ZMod (ℓ ^ (r + 1))) := by
        dsimp only [seq]
        rw [Int.cast_natCast, Int.cast_natCast, ZMod.natCast_zmod_val]
        conv_rhs => rw [← hc]
        conv_rhs => rw [← ZMod.natCast_zmod_val (((tower (r + 1)).1 g).val i j)]
        rw [map_natCast]
      have hsub := (ZMod.intCast_eq_intCast_iff_dvd_sub _ _ _).mp hcast
      push_cast at hsub
      exact (dvd_neg.mp (by simpa [neg_sub] using hsub))
  let A (g : K) : Matrix (Fin m) (Fin m) ℤ_[ℓ] :=
    fun i j => PadicInt.ofIntSeq (seq g i j) (PadicInt.isCauSeq_padicNorm_of_pow_dvd_sub _ ℓ (hdvd g i j))
  have hA_mod : ∀ (g : K) (r : ℕ),
      (A g).map (PadicInt.toZModPow (r + 1)) = ((tower r).1 g).val := by
    intro g r
    have : NeZero (ℓ ^ (r + 1)) := ⟨(pow_pos hℓ (r + 1)).ne'⟩
    refine Matrix.ext fun i j => ?_
    change PadicInt.toZModPow (r + 1)
      (PadicInt.ofIntSeq (seq g i j) (PadicInt.isCauSeq_padicNorm_of_pow_dvd_sub _ ℓ (hdvd g i j))) =
      ((tower r).1 g).val i j
    rw [PadicInt.toZModPow_ofIntSeq_of_pow_dvd_sub (seq g i j) ℓ (hdvd g i j)]
    dsimp only [seq]
    rw [Int.cast_natCast, ZMod.natCast_zmod_val]
  have hA_mul : ∀ g h : K, A (g * h) = A g * A h := by
    intro g h
    refine Matrix.ext fun i j => PadicInt.ext_of_toZModPow.mp fun n => ?_
    cases n with
    | zero =>
      have : Subsingleton (ZMod (ℓ ^ 0)) := by rw [pow_zero]; infer_instance
      exact Subsingleton.elim _ _
    | succ r =>
      have hlhs := congrFun (congrFun (hA_mod (g * h) r) i) j
      have hrhs : PadicInt.toZModPow (r + 1) ((A g * A h) i j) =
          (((A g).map (PadicInt.toZModPow (r + 1))) *
            ((A h).map (PadicInt.toZModPow (r + 1)))) i j := by
        rw [← Matrix.map_mul]; rfl
      rw [hrhs, hA_mod g r, hA_mod h r]
      simp only [Matrix.map_apply] at hlhs
      rw [hlhs, map_mul]; rfl
  have hA_one : A 1 = 1 := by
    refine Matrix.ext fun i j => PadicInt.ext_of_toZModPow.mp fun n => ?_
    cases n with
    | zero =>
      have : Subsingleton (ZMod (ℓ ^ 0)) := by rw [pow_zero]; infer_instance
      exact Subsingleton.elim _ _
    | succ r =>
      have hlhs := congrFun (congrFun (hA_mod 1 r) i) j
      simp only [Matrix.map_apply, map_one] at hlhs
      rw [hlhs]
      by_cases hij : i = j
      · subst hij; simp
      · simp [Matrix.one_apply_ne hij]
  let ρ : K →* Matrix.GeneralLinearGroup (Fin m) ℤ_[ℓ] :=
    { toFun := fun g =>
        { val := A g
          inv := A g⁻¹
          val_inv := by rw [← hA_mul, mul_inv_cancel, hA_one]
          inv_val := by rw [← hA_mul, inv_mul_cancel, hA_one] }
      map_one' := Units.ext hA_one
      map_mul' := fun g h => Units.ext (hA_mul g h) }
  have hρ_mod : ∀ g : K, (ρ g).val.map PadicInt.toZMod = (ρ₀ g).val := by
    intro g
    rw [← zmod_cast_comp_toZModPow_one ℓ]
    have hmap : ((A g).map (PadicInt.toZModPow 1)).map
        (ZMod.castHom (by simp : ℓ ∣ ℓ ^ 1) (ZMod ℓ)) =
        (A g).map ((ZMod.castHom (by simp : ℓ ∣ ℓ ^ 1) (ZMod ℓ)).comp (PadicInt.toZModPow 1)) := by
      ext i j; rfl
    change (A g).map _ = (ρ₀ g).val
    rw [← hmap, hA_mod g 0]
    exact (tower 0).2 g
  refine ⟨ρ, hρ_mod, fun hinj g h hEq => ?_⟩
  apply hinj
  ext i j
  rw [← hρ_mod g, ← hρ_mod h, hEq]

end WittLiftPart1

/-! #### Part 2: Countable Finitely Generated `ℚ`-Subfield Embedding into `ℂ` -/

section SubfieldEmbedPart2

/-- Elementary countability of `Polynomial R` over any countable semiring `R` via coefficient lists. -/
private lemma countable_polynomial {R : Type*} [Semiring R] [Countable R] :
    Countable (Polynomial R) := by
  let enc : Polynomial R → List R := fun p => (List.range (p.natDegree + 1)).map p.coeff
  have henc_inj : Function.Injective enc := by
    intro p q hEq
    ext k
    have hlen : p.natDegree + 1 = q.natDegree + 1 := by
      have := congrArg List.length hEq
      simpa [enc] using this
    by_cases hk : k < p.natDegree + 1
    · have hk' : k < q.natDegree + 1 := by omega
      have hget := congrArg (fun l : List R => l[k]?) hEq
      simpa [enc, List.getElem?_map, List.getElem?_range hk, List.getElem?_range hk'] using hget
    · have hp0 : p.coeff k = 0 := Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)
      have hq0 : q.coeff k = 0 := Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)
      rw [hp0, hq0]
  exact henc_inj.countable

/-- Every element of `IntermediateField.adjoin ℚ (insert a S)` is a quotient `aeval a p / aeval a q`
of polynomials over `F := IntermediateField.adjoin ℚ S` with `aeval a q ≠ 0`. -/
private lemma mem_adjoin_insert_iff_exists_poly_div
    {L : Type*} [Field L] [CharZero L] [DecidableEq L] (S : Finset L) (a : L) :
    let F := IntermediateField.adjoin ℚ (S : Set L)
    let E := IntermediateField.adjoin ℚ ((insert a S : Finset L) : Set L)
    ∀ x : E, ∃ (p q : Polynomial F),
      Polynomial.aeval a q ≠ 0 ∧ (x : L) = Polynomial.aeval a p / Polynomial.aeval a q := by
  intro F E
  -- Build the subfield `R ⊆ L` of all `aeval a p / aeval a q` with `aeval a q ≠ 0`
  let R : IntermediateField ℚ L :=
    { carrier := { y : L | ∃ (p q : Polynomial F),
        Polynomial.aeval a q ≠ 0 ∧ y = Polynomial.aeval a p / Polynomial.aeval a q }
      zero_mem' := ⟨0, 1, by simp, by simp⟩
      one_mem' := ⟨1, 1, by simp, by simp⟩
      add_mem' := by
        rintro x₁ x₂ ⟨p₁, q₁, hq₁, rfl⟩ ⟨p₂, q₂, hq₂, rfl⟩
        refine ⟨p₁ * q₂ + p₂ * q₁, q₁ * q₂, by simp [hq₁, hq₂], ?_⟩
        simp only [map_add, map_mul]
        field_simp [hq₁, hq₂]
      mul_mem' := by
        rintro x₁ x₂ ⟨p₁, q₁, hq₁, rfl⟩ ⟨p₂, q₂, hq₂, rfl⟩
        refine ⟨p₁ * p₂, q₁ * q₂, by simp [hq₁, hq₂], ?_⟩
        simp only [map_mul]
        field_simp [hq₁, hq₂]
      inv_mem' := by
        rintro x ⟨p, q, hq, rfl⟩
        by_cases hp : Polynomial.aeval a p = 0
        · refine ⟨0, 1, by simp, ?_⟩
          simp [hp]
        · exact ⟨q, p, hp, by simp [inv_div]⟩
      algebraMap_mem' := fun r => ⟨Polynomial.C (algebraMap ℚ F r), 1, by simp, by simp⟩ }
  have hE_le : E ≤ R := by
    rw [IntermediateField.adjoin_le_iff]
    intro y hy
    simp only [Finset.mem_coe, Finset.mem_insert] at hy
    rcases hy with rfl | hyS
    · exact ⟨Polynomial.X, 1, by simp, by simp⟩
    · exact ⟨Polynomial.C ⟨y, IntermediateField.subset_adjoin ℚ (S : Set L) hyS⟩, 1,
        by simp, by simp⟩
  exact fun x => hE_le x.2

/-- Every finitely generated `ℚ`-subfield `IntermediateField.adjoin ℚ (S : Set L)` is countable
and admits a field homomorphism into `ℂ`. -/
theorem countable_and_exists_ringHom_adjoin_finset_complex
    {L : Type*} [Field L] [CharZero L] (S : Finset L) :
    Countable (IntermediateField.adjoin ℚ (S : Set L)) ∧
      Nonempty ((IntermediateField.adjoin ℚ (S : Set L)) →+* ℂ) := by
  classical
  induction S using Finset.induction_on with
  | empty =>
    have hbot : IntermediateField.adjoin ℚ ((∅ : Finset L) : Set L) = ⊥ := by
      simp [IntermediateField.adjoin_empty]
    let e : (IntermediateField.adjoin ℚ ((∅ : Finset L) : Set L)) ≃+* ℚ :=
      (IntermediateField.equivOfEq hbot).toRingEquiv.trans
        (IntermediateField.botEquiv ℚ L).toRingEquiv
    exact ⟨e.injective.countable, ⟨(Rat.castHom ℂ).comp e.toRingHom⟩⟩
  | @insert a S ha ih =>
    rcases ih with ⟨hF_cnt, ⟨φ⟩⟩
    set F := IntermediateField.adjoin ℚ (S : Set L)
    set E := IntermediateField.adjoin ℚ ((insert a S : Finset L) : Set L)
    have hFE : F ≤ E := IntermediateField.adjoin.mono ℚ _ _ (by
      simp only [Finset.coe_insert]; exact Set.subset_insert a (S : Set L))
    have : Countable F := hF_cnt
    have : Countable (Polynomial F) := countable_polynomial
    -- Step 1: `E` is countable since `Polynomial F × Polynomial F` surjects onto `E`
    have hE_cnt : Countable E := by
      let f : Polynomial F × Polynomial F → L :=
        fun pq => Polynomial.aeval a pq.1 / Polynomial.aeval a pq.2
      have hsurj : ∀ x : E, ∃ pq : Polynomial F × Polynomial F, f pq = x.1 := fun x => by
        rcases mem_adjoin_insert_iff_exists_poly_div S a x with ⟨p, q, _, hEq⟩
        exact ⟨(p, q), hEq.symm⟩
      choose g hg using hsurj
      have hg_inj : Function.Injective g := fun x y hEq => by
        apply Subtype.ext
        rw [← hg x, ← hg y, hEq]
      exact hg_inj.countable
    refine ⟨hE_cnt, ?_⟩
    -- Step 2: Case split on whether `a` is algebraic or transcendental over `F`
    by_cases halg : IsAlgebraic F a
    · -- Algebraic step: `E` is algebraic over `F`, so `IsAlgClosed.lift` embeds `E` into `ℂ`!
      let : Algebra F ℂ := φ.toAlgebra
      let incl : F →+* E := (IntermediateField.inclusion hFE).toRingHom
      let : Algebra F E := incl.toAlgebra
      have : Algebra.IsAlgebraic F E := by
        -- Every element of `E` is `aeval a p / aeval a q`, hence algebraic over `F`!
        let aE : E := ⟨a, IntermediateField.subset_adjoin ℚ _ (by simp)⟩
        have hev : ∀ r : Polynomial F, (Polynomial.aeval aE r : L) = Polynomial.aeval a r := by
          intro r
          induction r using Polynomial.induction_on' with
          | add p₁ p₂ ih₁ ih₂ => simp [ih₁, ih₂]
          | monomial k c =>
            simp only [Polynomial.aeval_monomial]
            rfl
        have haE_alg : IsAlgebraic F aE := by
          rcases halg with ⟨p, hp0, hp⟩
          refine ⟨p, hp0, ?_⟩
          apply Subtype.ext
          rw [hev p, hp]; rfl
        have hpoly_int : ∀ r : Polynomial F, IsIntegral F (Polynomial.aeval aE r) := by
          have hint : IsIntegral F aE := haE_alg.isIntegral
          intro r
          induction r using Polynomial.induction_on' with
          | add p₁ p₂ ih₁ ih₂ => rw [map_add]; exact ih₁.add ih₂
          | monomial k c =>
            rw [Polynomial.aeval_monomial]
            exact isIntegral_algebraMap.mul (hint.pow k)
        refine ⟨fun x => ?_⟩
        rcases mem_adjoin_insert_iff_exists_poly_div S a x with ⟨p, q, _, hx⟩
        have hxE : x = Polynomial.aeval aE p / Polynomial.aeval aE q := by
          apply Subtype.ext
          simp only [IntermediateField.coe_div, hev p, hev q]
          exact hx
        rw [hxE, div_eq_mul_inv]
        exact ((hpoly_int p).mul (hpoly_int q).isAlgebraic.inv.isIntegral).isAlgebraic
      exact ⟨(IsAlgClosed.lift (R := F) (S := E) (M := ℂ)).toRingHom⟩
    · -- Transcendental step: pick `z : ℂ` not a root of any nonzero `p.map φ`, send `a ↦ z`
      let algSet : Set ℂ :=
        ⋃ (p : { p : Polynomial F // p ≠ 0 }), ((p.1.map φ).roots.toFinset : Set ℂ)
      have halgSet_cnt : algSet.Countable :=
        Set.countable_iUnion fun p => (p.1.map φ).roots.toFinset.countable_toSet
      have hex_z : ∃ z : ℂ, z ∉ algSet := by
        by_contra h
        push Not at h
        have huniv : algSet = (Set.univ : Set ℂ) := Set.eq_univ_of_forall h
        rw [huniv] at halgSet_cnt
        exact not_countable_complex halgSet_cnt
      rcases hex_z with ⟨z, hz⟩
      -- Both `evA : Polynomial F →+* L` and `evZ : Polynomial F →+* ℂ` are injective!
      let evA : Polynomial F →+* L := (Polynomial.aeval a).toRingHom
      let evZ : Polynomial F →+* ℂ := Polynomial.eval₂RingHom φ z
      have hevA_ne : ∀ p : Polynomial F, p ≠ 0 → evA p ≠ 0 := fun p hp h0 =>
        halg ⟨p, hp, h0⟩
      have hevA_inj : Function.Injective evA := fun p₁ p₂ hEq => by
        by_contra hne
        have hsub : evA (p₁ - p₂) = 0 := by rw [map_sub, hEq, sub_self]
        exact hevA_ne (p₁ - p₂) (sub_ne_zero.mpr hne) hsub
      have hevZ_ne : ∀ p : Polynomial F, p ≠ 0 → evZ p ≠ 0 := fun p hp h0 => by
        apply hz
        refine Set.mem_iUnion.mpr ⟨⟨p, hp⟩, ?_⟩
        have hmap_ne : p.map φ ≠ 0 := fun hmap0 =>
          hp (Polynomial.map_injective φ φ.injective (hmap0.trans (Polynomial.map_zero φ).symm))
        rw [Finset.mem_coe, Multiset.mem_toFinset, Polynomial.mem_roots hmap_ne]
        simpa [evZ, Polynomial.eval_map] using h0
      have hrep_ex : ∀ x : E, ∃ pq : Polynomial F × Polynomial F,
          pq.2 ≠ 0 ∧ (x : L) = evA pq.1 / evA pq.2 := fun x => by
        rcases mem_adjoin_insert_iff_exists_poly_div S a x with ⟨p, q, hq, hEq⟩
        have hq0 : q ≠ 0 := fun h0 => hq (by rw [h0, map_zero])
        exact ⟨(p, q), hq0, hEq⟩
      let rep : E → Polynomial F × Polynomial F := fun x => Classical.choose (hrep_ex x)
      have hrep_q : ∀ x : E, (rep x).2 ≠ 0 := fun x => (Classical.choose_spec (hrep_ex x)).1
      have hrep_eq : ∀ x : E, (x : L) = evA (rep x).1 / evA (rep x).2 :=
        fun x => (Classical.choose_spec (hrep_ex x)).2
      have hwell : ∀ (p₁ q₁ p₂ q₂ : Polynomial F), q₁ ≠ 0 → q₂ ≠ 0 →
          evA p₁ / evA q₁ = evA p₂ / evA q₂ → evZ p₁ / evZ q₁ = evZ p₂ / evZ q₂ := by
        intro p₁ q₁ p₂ q₂ hq₁ hq₂ hEq
        have ha1 : evA q₁ ≠ 0 := hevA_ne q₁ hq₁
        have ha2 : evA q₂ ≠ 0 := hevA_ne q₂ hq₂
        have hz1 : evZ q₁ ≠ 0 := hevZ_ne q₁ hq₁
        have hz2 : evZ q₂ ≠ 0 := hevZ_ne q₂ hq₂
        have hcrossA : evA (p₁ * q₂) = evA (p₂ * q₁) := by
          rw [map_mul, map_mul]
          exact (div_eq_div_iff ha1 ha2).mp hEq
        have hpoly : p₁ * q₂ = p₂ * q₁ := hevA_inj hcrossA
        have hcrossZ : evZ p₁ * evZ q₂ = evZ p₂ * evZ q₁ := by
          rw [← map_mul, ← map_mul, hpoly]
        exact (div_eq_div_iff hz1 hz2).mpr hcrossZ
      let ψ : E →+* ℂ :=
        { toFun := fun x => evZ (rep x).1 / evZ (rep x).2
          map_one' := by
            have h1 := hwell (rep 1).1 (rep 1).2 1 1 (hrep_q 1) one_ne_zero
              (by rw [← hrep_eq 1]; simp)
            simpa using h1
          map_zero' := by
            have h0 := hwell (rep 0).1 (rep 0).2 0 1 (hrep_q 0) one_ne_zero
              (by rw [← hrep_eq 0]; simp)
            simpa using h0
          map_mul' := fun x y => by
            have hq : (rep x).2 * (rep y).2 ≠ 0 := mul_ne_zero (hrep_q x) (hrep_q y)
            have heq : evA (rep (x * y)).1 / evA (rep (x * y)).2 =
                evA ((rep x).1 * (rep y).1) / evA ((rep x).2 * (rep y).2) := by
              rw [← hrep_eq (x * y), IntermediateField.coe_mul, hrep_eq x, hrep_eq y,
                map_mul, map_mul, div_mul_div_comm]
            have hw := hwell _ _ _ _ (hrep_q (x * y)) hq heq
            simpa [map_mul, div_mul_div_comm] using hw
          map_add' := fun x y => by
            have hq : (rep x).2 * (rep y).2 ≠ 0 := mul_ne_zero (hrep_q x) (hrep_q y)
            have ha1 : evA (rep x).2 ≠ 0 := hevA_ne _ (hrep_q x)
            have ha2 : evA (rep y).2 ≠ 0 := hevA_ne _ (hrep_q y)
            have hz1 : evZ (rep x).2 ≠ 0 := hevZ_ne _ (hrep_q x)
            have hz2 : evZ (rep y).2 ≠ 0 := hevZ_ne _ (hrep_q y)
            have heq : evA (rep (x + y)).1 / evA (rep (x + y)).2 =
                evA ((rep x).1 * (rep y).2 + (rep y).1 * (rep x).2) /
                  evA ((rep x).2 * (rep y).2) := by
              rw [← hrep_eq (x + y), IntermediateField.coe_add, hrep_eq x, hrep_eq y,
                map_add, map_mul, map_mul, map_mul]
              field_simp [ha1, ha2]
            have hw := hwell _ _ _ _ (hrep_q (x + y)) hq heq
            rw [hw, map_add, map_mul, map_mul, map_mul]
            field_simp [hz1, hz2] }
      exact ⟨ψ⟩

/-- Convenience projection: any finite subset `S : Finset ℚ_[ℓ]` generates a `ℚ`-subfield
admitting a field homomorphism into `ℂ`. -/
theorem exists_ringHom_adjoin_finset_complex
    {L : Type*} [Field L] [CharZero L] (S : Finset L) :
    Nonempty ((IntermediateField.adjoin ℚ (S : Set L)) →+* ℂ) :=
  (countable_and_exists_ringHom_adjoin_finset_complex S).2

/-- **Transfer of Finite `GL_m(ℤ_[ℓ])` Representations to `GL_m(ℂ)`:**
Any injective representation `ρ : K →* GL_m(ℤ_[ℓ])` of a finite group `K` induces an injective
representation `ρC : K →* GL_m(ℂ)` by embedding the finitely generated `ℚ`-subfield of all
matrix entries of `ρ(K)` into `ℂ`. -/
theorem exists_complex_gl_rep_of_padic {ℓ m : ℕ} [Fact ℓ.Prime]
    {K : Type*} [Group K] [Fintype K]
    (ρ : K →* Matrix.GeneralLinearGroup (Fin m) ℤ_[ℓ])
    (hinj : Function.Injective ρ) :
    ∃ ρC : K →* Matrix.GeneralLinearGroup (Fin m) ℂ, Function.Injective ρC := by
  classical
  -- Collect all matrix entries of `(ρ g).val` and `(ρ g).inv` inside `ℚ_[ℓ]`
  let entriesVal : Finset ℚ_[ℓ] :=
    (Finset.univ : Finset (K × Fin m × Fin m)).image fun t =>
      ((ρ t.1).val t.2.1 t.2.2 : ℚ_[ℓ])
  let entriesInv : Finset ℚ_[ℓ] :=
    (Finset.univ : Finset (K × Fin m × Fin m)).image fun t =>
      ((ρ t.1).inv t.2.1 t.2.2 : ℚ_[ℓ])
  let S : Finset ℚ_[ℓ] := entriesVal ∪ entriesInv
  let E := IntermediateField.adjoin ℚ (S : Set ℚ_[ℓ])
  rcases exists_ringHom_adjoin_finset_complex S with ⟨φ⟩
  have hval_mem : ∀ (g : K) (i j : Fin m), (((ρ g).val i j : ℚ_[ℓ])) ∈ E := fun g i j =>
    IntermediateField.subset_adjoin ℚ (S : Set ℚ_[ℓ])
      (Finset.mem_coe.mpr (Finset.mem_union_left _
        (Finset.mem_image.mpr ⟨(g, i, j), Finset.mem_univ _, rfl⟩)))
  have hinv_mem : ∀ (g : K) (i j : Fin m), (((ρ g).inv i j : ℚ_[ℓ])) ∈ E := fun g i j =>
    IntermediateField.subset_adjoin ℚ (S : Set ℚ_[ℓ])
      (Finset.mem_coe.mpr (Finset.mem_union_right _
        (Finset.mem_image.mpr ⟨(g, i, j), Finset.mem_univ _, rfl⟩)))
  let matE (g : K) : Matrix (Fin m) (Fin m) E :=
    fun i j => ⟨((ρ g).val i j : ℚ_[ℓ]), hval_mem g i j⟩
  let invE (g : K) : Matrix (Fin m) (Fin m) E :=
    fun i j => ⟨((ρ g).inv i j : ℚ_[ℓ]), hinv_mem g i j⟩
  let coeHom : ℤ_[ℓ] →+* ℚ_[ℓ] :=
    { toFun := fun x => (x : ℚ_[ℓ])
      map_one' := PadicInt.coe_one
      map_mul' := PadicInt.coe_mul
      map_zero' := PadicInt.coe_zero
      map_add' := PadicInt.coe_add }
  have hmatE_mul : ∀ g h : K, matE (g * h) = matE g * matE h := fun g h => by
    refine Matrix.ext fun i j => Subtype.ext ?_
    have hmul : (ρ (g * h)).val i j = ((ρ g).val * (ρ h).val) i j := by rw [map_mul]; rfl
    change (((ρ (g * h)).val i j : ℚ_[ℓ])) =
      ((Finset.univ.sum fun k : Fin m => matE g i k * matE h k j : E) : ℚ_[ℓ])
    rw [hmul, Matrix.mul_apply]
    simp only [IntermediateField.coe_sum, IntermediateField.coe_mul, matE]
    exact (map_sum coeHom _ _).trans (Finset.sum_congr rfl fun k _ => map_mul coeHom _ _)
  have hmatE_one : matE 1 = 1 := by
    refine Matrix.ext fun i j => Subtype.ext ?_
    have h1 : (ρ 1).val i j = (1 : Matrix (Fin m) (Fin m) ℤ_[ℓ]) i j := by rw [map_one]; rfl
    change (((ρ 1).val i j : ℚ_[ℓ])) = ((1 : Matrix (Fin m) (Fin m) E) i j : ℚ_[ℓ])
    rw [h1]
    by_cases hij : i = j
    · subst hij; simp
    · simp [Matrix.one_apply_ne hij]
  have hmatE_val_inv : ∀ g : K, matE g * invE g = 1 := fun g => by
    refine Matrix.ext fun i j => Subtype.ext ?_
    have h1 : ((ρ g).val * (ρ g).inv) i j = (1 : Matrix (Fin m) (Fin m) ℤ_[ℓ]) i j := by
      rw [(ρ g).val_inv]
    change ((Finset.univ.sum fun k : Fin m => matE g i k * invE g k j : E) : ℚ_[ℓ]) =
      ((1 : Matrix (Fin m) (Fin m) E) i j : ℚ_[ℓ])
    simp only [IntermediateField.coe_sum, IntermediateField.coe_mul, matE, invE]
    have hsum : (Finset.univ.sum fun k : Fin m =>
        (((ρ g).val i k : ℚ_[ℓ])) * (((ρ g).inv k j : ℚ_[ℓ]))) =
        ((((ρ g).val * (ρ g).inv) i j : ℤ_[ℓ]) : ℚ_[ℓ]) := by
      rw [Matrix.mul_apply]
      exact ((map_sum coeHom _ _).trans (Finset.sum_congr rfl fun k _ => map_mul coeHom _ _)).symm
    rw [hsum, h1]
    by_cases hij : i = j
    · subst hij; simp
    · simp [Matrix.one_apply_ne hij]
  have hmatE_inv_val : ∀ g : K, invE g * matE g = 1 := fun g => by
    refine Matrix.ext fun i j => Subtype.ext ?_
    have h1 : ((ρ g).inv * (ρ g).val) i j = (1 : Matrix (Fin m) (Fin m) ℤ_[ℓ]) i j := by
      rw [(ρ g).inv_val]
    change ((Finset.univ.sum fun k : Fin m => invE g i k * matE g k j : E) : ℚ_[ℓ]) =
      ((1 : Matrix (Fin m) (Fin m) E) i j : ℚ_[ℓ])
    simp only [IntermediateField.coe_sum, IntermediateField.coe_mul, matE, invE]
    have hsum : (Finset.univ.sum fun k : Fin m =>
        (((ρ g).inv i k : ℚ_[ℓ])) * (((ρ g).val k j : ℚ_[ℓ]))) =
        ((((ρ g).inv * (ρ g).val) i j : ℤ_[ℓ]) : ℚ_[ℓ]) := by
      rw [Matrix.mul_apply]
      exact ((map_sum coeHom _ _).trans (Finset.sum_congr rfl fun k _ => map_mul coeHom _ _)).symm
    rw [hsum, h1]
    by_cases hij : i = j
    · subst hij; simp
    · simp [Matrix.one_apply_ne hij]
  let ρE : K →* Matrix.GeneralLinearGroup (Fin m) E :=
    { toFun := fun g => ⟨matE g, invE g, hmatE_val_inv g, hmatE_inv_val g⟩
      map_one' := Units.ext hmatE_one
      map_mul' := fun g h => Units.ext (hmatE_mul g h) }
  refine ⟨(Matrix.GeneralLinearGroup.map φ).comp ρE, fun g h hEq => ?_⟩
  apply hinj
  refine Units.ext (Matrix.ext fun i j => ?_)
  have hij := congrArg (fun M : Matrix.GeneralLinearGroup (Fin m) ℂ => M.val i j) hEq
  change φ (matE g i j) = φ (matE h i j) at hij
  have hE_eq : matE g i j = matE h i j := φ.injective hij
  have hQ_eq : (((ρ g).val i j : ℚ_[ℓ])) = (((ρ h).val i j : ℚ_[ℓ])) :=
    congrArg (fun x : E => (x : ℚ_[ℓ])) hE_eq
  exact PadicInt.coe_inj.mp hQ_eq

/-- **Combined Characteristic-0 Lift Theorem:**
Any injective mod-`ℓ` representation `ρ₀ : K →* GL_m(ZMod ℓ)` of a finite group `K` with
`Nat.Coprime ℓ (Fintype.card K)` lifts to an injective complex representation `ρC : K →* GL_m(ℂ)`. -/
theorem exists_complex_gl_lift_of_mod_prime {ℓ m : ℕ} [Fact ℓ.Prime]
    {K : Type*} [Group K] [Fintype K]
    (hcop : Nat.Coprime ℓ (Fintype.card K))
    (ρ₀ : K →* Matrix.GeneralLinearGroup (Fin m) (ZMod ℓ))
    (hinj : Function.Injective ρ₀) :
    ∃ ρC : K →* Matrix.GeneralLinearGroup (Fin m) ℂ, Function.Injective ρC := by
  rcases padic_witt_lift_gl_of_coprime hcop ρ₀ with ⟨ρ, _, hρ_inj⟩
  exact exists_complex_gl_rep_of_padic ρ (hρ_inj hinj)

end SubfieldEmbedPart2

/-! #### Part 3: Deduction of `hJordan_comm` on `LieS ⧸ U` from Complex Jordan's Theorem -/

section JordanCommPart3

/-- Prime-to-factorial check: whenever `ℓ` is prime and `J_0 < ℓ`, `ℓ` does not divide `J_0 !`
(so `L_S` only needs `J_0 < L_S`, NOT `J_0 ! < L_S`). -/
theorem not_prime_dvd_factorial_of_lt {ℓ J_0 : ℕ} [Fact ℓ.Prime] (hlt : J_0 < ℓ) :
    ¬ (ℓ ∣ Nat.factorial J_0) := by
  have hprime : ℓ.Prime := Fact.out
  induction J_0 with
  | zero => simpa using hprime.not_dvd_one
  | succ k ih =>
    rw [Nat.factorial_succ, hprime.dvd_mul]
    rintro (h1 | h2)
    · exact absurd (Nat.le_of_dvd (Nat.succ_pos k) h1) (by omega)
    · exact ih (by omega) h2

/-- **Deduction of `hJordan_comm` on `LieS ⧸ U` from Classical Complex Jordan's Theorem (`v1` lines 2409–2417):**
Given prime-independent characteristic-0 Jordan's theorem on `GL_m(ℂ)` (`m ≤ dimS`) with constant
`J_0`, for EVERY prime `ℓ`, EVERY pair `LieS, U : Submodule (ZMod ℓ) (Matrix (Fin n) (Fin n) (ZMod ℓ))`
with `Module.finrank (ZMod ℓ) LieS = dimS`, and EVERY subgroup `K` of `Aut(LieS ⧸ U)` with
`Nat.Coprime ℓ (Nat.card K)`:
  `∀ a ∈ K, ∀ b ∈ K, a ^ (Nat.factorial J_0) * b ^ (Nat.factorial J_0) = b ^ (Nat.factorial J_0) * a ^ (Nat.factorial J_0)`. -/
theorem hJordan_comm_of_complex_jordan
    {n dimS J_0 : ℕ}
    (hJordan_C : ∀ (m : ℕ), m ≤ dimS →
      ∀ (G : Subgroup (Matrix.GeneralLinearGroup (Fin m) ℂ)), Finite G →
        ∃ A : Subgroup G, A.Normal ∧ (∀ x y : A, x * y = y * x) ∧ A.index ≤ J_0)
    (ℓ : ℕ) [Fact ℓ.Prime]
    (LieS U : Submodule (ZMod ℓ) (Matrix (Fin n) (Fin n) (ZMod ℓ)))
    (hfinrank : Module.finrank (ZMod ℓ) LieS = dimS)
    (K : Subgroup ((LieS ⧸ U.comap LieS.subtype) ≃ₗ[ZMod ℓ] (LieS ⧸ U.comap LieS.subtype)))
    (hcop : Nat.Coprime ℓ (Nat.card K)) :
    ∀ a ∈ K, ∀ b ∈ K,
      a ^ (Nat.factorial J_0) * b ^ (Nat.factorial J_0) =
        b ^ (Nat.factorial J_0) * a ^ (Nat.factorial J_0) := by
  classical
  let V := LieS ⧸ U.comap LieS.subtype
  let m : ℕ := Module.finrank (ZMod ℓ) V
  have hm_le : m ≤ dimS := by
    rw [← hfinrank]
    have hrk := LinearMap.finrank_range_add_finrank_ker (Submodule.mkQ (U.comap LieS.subtype))
    rw [Submodule.range_mkQ, finrank_top] at hrk
    dsimp only [m, V]
    omega
  -- Choose a basis of `V` and realize `Aut(V) ↪ GL_m(ZMod ℓ)`
  let bV : Module.Basis (Fin m) (ZMod ℓ) V := Module.finBasis (ZMod ℓ) V
  let toGL : (V ≃ₗ[ZMod ℓ] V) →* Matrix.GeneralLinearGroup (Fin m) (ZMod ℓ) :=
    { toFun := fun e =>
        { val := LinearMap.toMatrix bV bV e.toLinearMap
          inv := LinearMap.toMatrix bV bV e.symm.toLinearMap
          val_inv := by
            rw [← LinearMap.toMatrix_comp, LinearEquiv.comp_coe,
              LinearEquiv.symm_trans_self, LinearEquiv.refl_toLinearMap, LinearMap.toMatrix_id]
          inv_val := by
            rw [← LinearMap.toMatrix_comp, LinearEquiv.comp_coe,
              LinearEquiv.self_trans_symm, LinearEquiv.refl_toLinearMap, LinearMap.toMatrix_id] }
      map_one' := Units.ext (by
        change LinearMap.toMatrix bV bV (LinearEquiv.refl (ZMod ℓ) V).toLinearMap = 1
        rw [LinearEquiv.refl_toLinearMap, LinearMap.toMatrix_id])
      map_mul' := fun e₁ e₂ => Units.ext (by
        change LinearMap.toMatrix bV bV (e₁.toLinearMap.comp e₂.toLinearMap) = _
        rw [LinearMap.toMatrix_comp bV bV bV]; rfl) }
  have htoGL_inj : Function.Injective toGL := fun e₁ e₂ hEq => by
    have hmat : LinearMap.toMatrix bV bV e₁.toLinearMap = LinearMap.toMatrix bV bV e₂.toLinearMap :=
      congrArg Units.val hEq
    have hlin : e₁.toLinearMap = e₂.toLinearMap := (LinearMap.toMatrix bV bV).injective hmat
    exact LinearEquiv.toLinearMap_injective hlin
  -- `K` is finite since `toGL.comp K.subtype` injects `K` into the finite type `GL_m(ZMod ℓ)`
  let ρ₀ : K →* Matrix.GeneralLinearGroup (Fin m) (ZMod ℓ) := toGL.comp K.subtype
  have hρ₀_inj : Function.Injective ρ₀ := htoGL_inj.comp Subtype.val_injective
  have : Finite K := Finite.of_injective ρ₀ hρ₀_inj
  let : Fintype K := Fintype.ofFinite K
  have hcop' : Nat.Coprime ℓ (Fintype.card K) := by
    rwa [← Nat.card_eq_fintype_card]
  -- Lift `ρ₀ : K ↪ GL_m(ZMod ℓ)` to `ρC : K ↪ GL_m(ℂ)`
  rcases exists_complex_gl_lift_of_mod_prime hcop' ρ₀ hρ₀_inj with ⟨ρC, hρC_inj⟩
  -- Apply complex Jordan's theorem to `G := ρC.range ≤ GL_m(ℂ)`
  let G : Subgroup (Matrix.GeneralLinearGroup (Fin m) ℂ) := ρC.range
  have hG_fin : Finite G := by
    let e : K → G := fun k => ⟨ρC k, ⟨k, rfl⟩⟩
    have he_surj : Function.Surjective e := fun ⟨_, k, hk⟩ => ⟨k, Subtype.ext hk⟩
    exact Finite.of_surjective e he_surj
  rcases hJordan_C m hm_le G hG_fin with ⟨A, hAnorm, hAcomm, hAindex⟩
  have : A.Normal := hAnorm
  -- Every `g : G` satisfies `g ^ (J_0 !) ∈ A` because `A.index = Nat.card (G ⧸ A) ∣ J_0 !`
  have hpow_mem : ∀ g : G, g ^ (Nat.factorial J_0) ∈ A := by
    intro g
    have : Finite (G ⧸ A) := Quotient.finite _
    let : Fintype (G ⧸ A) := Fintype.ofFinite (G ⧸ A)
    have hcard_eq : Fintype.card (G ⧸ A) = A.index := by
      rw [← Nat.card_eq_fintype_card]; rfl
    have hindex_pos : 0 < A.index := by
      rw [← hcard_eq]; exact Fintype.card_pos
    have hdvd : A.index ∣ Nat.factorial J_0 := Nat.dvd_factorial hindex_pos hAindex
    rcases hdvd with ⟨q, hq⟩
    have hq1 : (QuotientGroup.mk g : G ⧸ A) ^ A.index = 1 := by
      rw [← hcard_eq]; exact pow_card_eq_one
    have hq_fac : (QuotientGroup.mk g : G ⧸ A) ^ (Nat.factorial J_0) = 1 := by
      rw [hq, pow_mul, hq1, one_pow]
    rw [← QuotientGroup.mk_pow] at hq_fac
    exact (QuotientGroup.eq_one_iff _).mp hq_fac
  -- Deduce commutativity of `a ^ (J_0 !)` and `b ^ (J_0 !)` via injectivity of `ρC`
  intro a ha b hb
  let ga : G := ⟨ρC ⟨a, ha⟩, ⟨⟨a, ha⟩, rfl⟩⟩
  let gb : G := ⟨ρC ⟨b, hb⟩, ⟨⟨b, hb⟩, rfl⟩⟩
  have hcomm_A := hAcomm ⟨ga ^ (Nat.factorial J_0), hpow_mem ga⟩
    ⟨gb ^ (Nat.factorial J_0), hpow_mem gb⟩
  have hcomm_C :
      ρC (⟨a, ha⟩ ^ (Nat.factorial J_0) * ⟨b, hb⟩ ^ (Nat.factorial J_0)) =
        ρC (⟨b, hb⟩ ^ (Nat.factorial J_0) * ⟨a, ha⟩ ^ (Nat.factorial J_0)) := by
    rw [map_mul, map_mul, map_pow, map_pow]
    have hG_eq := congrArg (fun x : A => (x.1 : Matrix.GeneralLinearGroup (Fin m) ℂ)) hcomm_A
    simpa [ga, gb] using hG_eq
  have hK_eq := hρC_inj hcomm_C
  simpa using congrArg Subtype.val hK_eq

end JordanCommPart3

end

end IntegralMTBrauer
