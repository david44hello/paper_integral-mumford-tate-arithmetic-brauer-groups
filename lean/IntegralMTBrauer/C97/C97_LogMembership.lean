-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import IntegralMTBrauer.Defs.GroupTheory
public import IntegralMTBrauer.Defs.IntegralMTAndBrauer
public import IntegralMTBrauer.Proofs.P2_CommutatorJacobian
public import IntegralMTBrauer.C97.C97_ResidualLieTransfer
public import IntegralMTBrauer.C97.C97_LogSpanEquality
public import Mathlib.Algebra.DualNumber
public import Mathlib.Algebra.Polynomial.Basic

import Mathlib.Algebra.MvPolynomial.Degrees
import Mathlib.Algebra.Polynomial.Degree.Lemmas
import Mathlib.Algebra.Polynomial.Eval.Defs
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Data.Nat.Choose.Dvd
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic

namespace IntegralMTBrauer

@[expose] public section

/-! ### Section 6.2 Unipotent Logarithm Membership `hlog_mem` (`v1` lines 2381–2387)

Proves `truncLog u.val ∈ LieS` for every unipotent element `u ∈ GL_n(ZMod ℓ)` with `u ^ ℓ = 1`
whose powers `u ^ k` satisfy the degree-`≤ E` defining equations of `M_k` (for prime
`ℓ > max (2 * n) (E * (n - 1))`):
1. Constructs the formal polynomial matrix `truncExpPoly X : Matrix (Fin n) (Fin n) (Polynomial (ZMod ℓ))`
   of entrywise `natDegree ≤ n - 1`, evaluating to `truncExp (t • X)` at `t : ZMod ℓ` and to
   `dualTangentMat X = 1 + ε X` at `ε : DualNumber (ZMod ℓ)`.
2. For any `f : MvPolynomial (MatInvVar n) (ZMod ℓ)` with `f.totalDegree ≤ E` vanishing on all
   powers `u ^ k`, substituting `(truncExpPoly X, truncExpPoly (-X))` yields a univariate
   polynomial `q : Polynomial (ZMod ℓ)` of `natDegree ≤ E * (n - 1) < ℓ` vanishing at every
   `t : ZMod ℓ`, hence `q = 0`.
3. Evaluating `q = 0` at `ε : DualNumber (ZMod ℓ)` gives `evalDualTangent f (truncLog u.val) = 0`,
   proving `truncLog u.val ∈ LieM`, and nilpotency `(truncLog u.val) ^ n = 0` places it in the
   kernel `LieS` of the torus differential (`hlog_mem`), feeding directly into
   `unipotent_log_span_eq_LieS_and_inv_form_zero`. -/

/-- Formal univariate polynomial matrix `∑_{k < n} (k!)⁻¹ T^k • X^k` over `Polynomial (ZMod ℓ)`. -/
noncomputable def truncExpPoly {n ℓ : ℕ} [Fact ℓ.Prime]
    (X : Matrix (Fin n) (Fin n) (ZMod ℓ)) :
    Matrix (Fin n) (Fin n) (Polynomial (ZMod ℓ)) :=
  (Finset.range n).sum fun k =>
    (Polynomial.C ((k.factorial : ZMod ℓ)⁻¹) * Polynomial.X ^ k) • (X ^ k).map Polynomial.C

/-- Every entry of `truncExpPoly X` has `natDegree ≤ n - 1`. -/
theorem truncExpPoly_natDegree_le {n ℓ : ℕ} [Fact ℓ.Prime]
    (X : Matrix (Fin n) (Fin n) (ZMod ℓ)) (i j : Fin n) :
    (truncExpPoly X i j).natDegree ≤ n - 1 := by
  unfold truncExpPoly
  simp only [Matrix.sum_apply, Matrix.smul_apply, Matrix.map_apply, smul_eq_mul]
  refine Polynomial.natDegree_sum_le_of_forall_le _ _ fun k hk => ?_
  have hk_lt : k < n := Finset.mem_range.mp hk
  calc (Polynomial.C ((k.factorial : ZMod ℓ)⁻¹) * Polynomial.X ^ k * Polynomial.C ((X ^ k) i j)).natDegree
      = (Polynomial.C (((k.factorial : ZMod ℓ)⁻¹) * (X ^ k) i j) * Polynomial.X ^ k).natDegree := by
        congr 1; rw [map_mul]; ring
    _ ≤ (Polynomial.X ^ k : Polynomial (ZMod ℓ)).natDegree := Polynomial.natDegree_C_mul_le _ _
    _ ≤ k := Polynomial.natDegree_X_pow_le k
    _ ≤ n - 1 := by omega

/-- Evaluating `truncExpPoly X` entrywise at `t : ZMod ℓ` recovers `truncExp (t • X)`. -/
theorem eval_truncExpPoly {n ℓ : ℕ} [Fact ℓ.Prime]
    (X : Matrix (Fin n) (Fin n) (ZMod ℓ)) (t : ZMod ℓ) (i j : Fin n) :
    Polynomial.eval t (truncExpPoly X i j) = truncExp (t • X) i j := by
  unfold truncExpPoly truncExp
  simp only [Matrix.sum_apply, Matrix.smul_apply, Matrix.map_apply, smul_eq_mul,
    Polynomial.eval_finsetSum, Polynomial.eval_mul, Polynomial.eval_C,
    Polynomial.eval_pow, Polynomial.eval_X, smul_pow]
  refine Finset.sum_congr rfl fun k _ => ?_
  ring

/-- Evaluating `truncExpPoly X` at `DualNumber.eps` (`ε² = 0`) recovers `dualTangentMat X = 1 + ε X`
for `2 ≤ n`. -/
theorem evalDual_truncExpPoly {n ℓ : ℕ} [Fact ℓ.Prime] (hn2 : 2 ≤ n)
    (X : Matrix (Fin n) (Fin n) (ZMod ℓ)) (i j : Fin n) :
    Polynomial.eval₂ (TrivSqZeroExt.inlHom (ZMod ℓ) (ZMod ℓ)) DualNumber.eps (truncExpPoly X i j) =
      dualTangentMat X i j := by
  have heps_pow : ∀ k : ℕ, 2 ≤ k → (DualNumber.eps : DualNumber (ZMod ℓ)) ^ k = 0 := by
    intro k hk
    rw [← Nat.add_sub_cancel' hk, pow_add, sq, DualNumber.eps_mul_eps, zero_mul]
  unfold truncExpPoly
  simp only [Matrix.sum_apply, Matrix.smul_apply, Matrix.map_apply, smul_eq_mul,
    Polynomial.eval₂_finsetSum, Polynomial.eval₂_mul, Polynomial.eval₂_C,
    Polynomial.eval₂_pow, Polynomial.eval₂_X, TrivSqZeroExt.inlHom_apply]
  have hsplit : Finset.range n = insert 0 (insert 1 (Finset.Ico 2 n)) := by
    ext k
    simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Ico]
    omega
  rw [hsplit, Finset.sum_insert (by simp), Finset.sum_insert (by simp)]
  have hrest : (Finset.Ico 2 n).sum (fun k =>
      TrivSqZeroExt.inl ((k.factorial : ZMod ℓ)⁻¹) * (DualNumber.eps : DualNumber (ZMod ℓ)) ^ k *
        TrivSqZeroExt.inl ((X ^ k) i j)) = 0 := by
    refine Finset.sum_eq_zero fun k hk => ?_
    rw [heps_pow k (Finset.mem_Ico.mp hk).1, mul_zero, zero_mul]
  rw [hrest, add_zero]
  simp only [Nat.factorial_zero, Nat.cast_one, inv_one, pow_zero, mul_one,
    Nat.factorial_one, pow_one, dualTangentMat]
  apply TrivSqZeroExt.ext
  · simp only [DualNumber.eps, TrivSqZeroExt.fst_add, TrivSqZeroExt.fst_mul,
      TrivSqZeroExt.fst_inl, TrivSqZeroExt.fst_inr, one_mul, mul_zero, zero_mul, add_zero]
  · simp only [DualNumber.eps, TrivSqZeroExt.snd_add, TrivSqZeroExt.snd_mul,
      TrivSqZeroExt.fst_mul, TrivSqZeroExt.fst_inl, TrivSqZeroExt.snd_inl,
      TrivSqZeroExt.fst_inr, TrivSqZeroExt.snd_inr, smul_eq_mul,
      MulOpposite.smul_eq_mul_unop, MulOpposite.unop_op, one_mul, mul_one,
      zero_mul, mul_zero, add_zero, zero_add]

private lemma mvPolynomial_eval₂_natDegree_le {σ R : Type*} [CommRing R]
    (val : σ → Polynomial R) (d : ℕ) (hval : ∀ v, (val v).natDegree ≤ d)
    (f : MvPolynomial σ R) :
    (MvPolynomial.eval₂ Polynomial.C val f).natDegree ≤ f.totalDegree * d := by
  classical
  conv_lhs => rw [f.as_sum]
  rw [MvPolynomial.eval₂_sum]
  refine Polynomial.natDegree_sum_le_of_forall_le _ _ fun m hm => ?_
  rw [MvPolynomial.eval₂_monomial]
  refine (Polynomial.natDegree_C_mul_le _ _).trans ?_
  have hprod : (m.prod fun v e => (val v) ^ e).natDegree ≤ (m.sum fun _ e => e) * d := by
    rw [Finsupp.prod, Finsupp.sum, Finset.sum_mul]
    refine (Polynomial.natDegree_prod_le m.support (fun v => (val v) ^ m v)).trans ?_
    refine Finset.sum_le_sum fun v _ => ?_
    exact (Polynomial.natDegree_pow_le).trans (Nat.mul_le_mul_left (m v) (hval v))
  have hdeg : m.sum (fun _ e => e) ≤ f.totalDegree := by
    rw [MvPolynomial.totalDegree]
    exact Finset.le_sup (f := fun s : σ →₀ ℕ => s.sum fun _ e => e) hm
  exact hprod.trans (Nat.mul_le_mul_right d hdeg)

private lemma poly_eq_zero_of_eval_all_zmod {ℓ : ℕ} [Fact ℓ.Prime]
    (q : Polynomial (ZMod ℓ)) (hdeg : q.natDegree < ℓ)
    (hzero : ∀ t : ZMod ℓ, q.eval t = 0) :
    q = 0 := by
  by_contra hq
  have hle : Fintype.card (ZMod ℓ) ≤ q.roots.card := by
    have hsub : (Finset.univ : Finset (ZMod ℓ)).val ⊆ q.roots := by
      intro t _
      exact (Polynomial.mem_roots hq).mpr (hzero t)
    have hnodup : (Finset.univ : Finset (ZMod ℓ)).val.Nodup := Finset.univ.nodup
    exact Multiset.card_le_card ((Multiset.le_iff_subset hnodup).mpr hsub)
  have hroots : q.roots.card ≤ q.natDegree := Polynomial.card_roots' q
  have hcard : Fintype.card (ZMod ℓ) = ℓ := ZMod.card ℓ
  omega

private lemma pow_n_eq_zero_of_pow_prime_eq_one' {n ℓ : ℕ} [Fact ℓ.Prime]
    (hℓ : 2 * n < ℓ) (u : Matrix.GeneralLinearGroup (Fin n) (ZMod ℓ)) (hu : u ^ ℓ = 1) :
    (u.val - 1) ^ n = 0 := by
  have hℓPrime : Nat.Prime ℓ := Fact.out
  have hu_pow : u.val ^ ℓ = 1 := by
    have h1 := congrArg Units.val hu
    simpa using h1
  have hUsub_ℓ : (u.val - 1) ^ ℓ = 0 := by
    have hdecomp : u.val = 1 + (u.val - 1) := by abel
    have h1 : (1 + (u.val - 1)) ^ ℓ = 1 := by rw [← hdecomp]; exact hu_pow
    have hcomm : Commute (u.val - 1) (1 : Matrix (Fin n) (Fin n) (ZMod ℓ)) := Commute.one_right _
    have hexpand : (1 + (u.val - 1)) ^ ℓ = 1 + (u.val - 1) ^ ℓ := by
      rw [add_comm, hcomm.add_pow, Finset.sum_range_succ]
      have htop : (u.val - 1) ^ ℓ * 1 ^ (ℓ - ℓ) * (ℓ.choose ℓ : Matrix (Fin n) (Fin n) (ZMod ℓ)) =
          (u.val - 1) ^ ℓ := by simp
      rw [htop]
      have hbot : ∑ k ∈ Finset.range ℓ, (u.val - 1) ^ k * 1 ^ (ℓ - k) *
          (ℓ.choose k : Matrix (Fin n) (Fin n) (ZMod ℓ)) = 1 := by
        have hsplit : Finset.range ℓ = insert 0 (Finset.image Nat.succ (Finset.range (ℓ - 1))) := by
          ext k
          simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_image]
          constructor
          · intro hk; cases k with
            | zero => exact Or.inl rfl
            | succ k => exact Or.inr ⟨k, by omega, rfl⟩
          · rintro (rfl | ⟨k, hk, rfl⟩) <;> omega
        rw [hsplit, Finset.sum_insert (by simp), Finset.sum_image (fun _ _ _ _ h => Nat.succ.inj h)]
        have hmid : ∑ k ∈ Finset.range (ℓ - 1), (u.val - 1) ^ (k + 1) * 1 ^ (ℓ - (k + 1)) *
            (ℓ.choose (k + 1) : Matrix (Fin n) (Fin n) (ZMod ℓ)) = 0 := by
          refine Finset.sum_eq_zero fun k hk => ?_
          rw [Finset.mem_range] at hk
          have hdvd : ℓ ∣ ℓ.choose (k + 1) :=
            Nat.Prime.dvd_choose_self hℓPrime (Nat.succ_ne_zero k) (by omega)
          have hz : (ℓ.choose (k + 1) : ZMod ℓ) = 0 := (ZMod.natCast_eq_zero_iff _ ℓ).mpr hdvd
          have hzm : (ℓ.choose (k + 1) : Matrix (Fin n) (Fin n) (ZMod ℓ)) = 0 := by
            ext i j; rw [Matrix.natCast_apply]; by_cases hij : i = j <;> simp [hij, hz]
          rw [hzm, mul_zero]
        rw [hmid, add_zero]
        simp
      rw [hbot]
    rw [hexpand] at h1
    exact add_left_cancel (h1.trans (add_zero 1).symm)
  let f : Module.End (ZMod ℓ) (Fin n → ZMod ℓ) := Matrix.toLin' (u.val - 1)
  have hf_pow : ∀ k : ℕ, f ^ k = Matrix.toLin' ((u.val - 1) ^ k) := fun k => by
    induction k with
    | zero => rw [pow_zero, pow_zero, Matrix.toLin'_one]; rfl
    | succ k ih => rw [pow_succ, pow_succ, ih]; exact (Matrix.toLin'_mul _ _).symm
  have hfm : f ^ ℓ = 0 := by rw [hf_pow ℓ, hUsub_ℓ, map_zero]
  have hrange_anti : ∀ k : ℕ, LinearMap.range (f ^ (k + 1)) ≤ LinearMap.range (f ^ k) := by
    intro k y hy; rcases hy with ⟨x, rfl⟩; refine ⟨f x, ?_⟩; rw [pow_succ]; rfl
  have hstab : ∀ k : ℕ, LinearMap.range (f ^ (k + 1)) = LinearMap.range (f ^ k) →
      ∀ j : ℕ, LinearMap.range (f ^ (k + j)) = LinearMap.range (f ^ k) := by
    intro k hk j
    induction j with
    | zero => simp
    | succ j ih =>
      apply le_antisymm
      · exact (hrange_anti (k + j)).trans (le_of_eq ih)
      · rw [← hk]
        intro y hy
        rcases hy with ⟨x, rfl⟩
        have hx : (f ^ k) x ∈ LinearMap.range (f ^ (k + j)) := ih.symm ▸ ⟨x, rfl⟩
        rcases hx with ⟨z, hz⟩
        refine ⟨z, ?_⟩
        change (f ^ (k + j + 1)) z = (f ^ (k + 1)) x
        rw [pow_succ', pow_succ']
        exact congrArg f hz
  have hexists_eq : ∃ k ≤ n, LinearMap.range (f ^ (k + 1)) = LinearMap.range (f ^ k) := by
    by_contra hno
    push Not at hno
    have hstrict : ∀ k ≤ n,
        Module.finrank (ZMod ℓ) (LinearMap.range (f ^ (k + 1))) <
        Module.finrank (ZMod ℓ) (LinearMap.range (f ^ k)) := by
      intro k hk
      exact Submodule.finrank_lt_finrank_of_lt (lt_of_le_of_ne (hrange_anti k) (hno k hk))
    have hdesc : ∀ k ≤ n + 1,
        Module.finrank (ZMod ℓ) (LinearMap.range (f ^ k)) + k ≤ n := by
      intro k
      induction k with
      | zero =>
        intro _
        rw [pow_zero, add_zero]
        have htop : Module.finrank (ZMod ℓ) (LinearMap.range (1 : Module.End (ZMod ℓ) (Fin n → ZMod ℓ))) ≤
            Module.finrank (ZMod ℓ) (Fin n → ZMod ℓ) := Submodule.finrank_le _
        simpa [Module.finrank_fin_fun] using htop
      | succ k ih =>
        intro hk
        have h1 := hstrict k (by omega)
        have h2 := ih (by omega)
        omega
    have := hdesc (n + 1) le_rfl
    omega
  obtain ⟨k, hk_le, hk_eq⟩ := hexists_eq
  have hbot : LinearMap.range (f ^ k) = ⊥ := by
    have hk_le_ℓ : k ≤ ℓ := by omega
    have h1 := hstab k hk_eq (ℓ - k)
    rw [Nat.add_sub_cancel' hk_le_ℓ, hfm, LinearMap.range_zero] at h1
    exact h1.symm
  have hn_bot : LinearMap.range (f ^ n) = ⊥ := by
    have h1 := hstab k hk_eq (n - k)
    rw [Nat.add_sub_cancel' hk_le, hbot] at h1
    exact h1
  have hfn : f ^ n = 0 := LinearMap.range_eq_bot.mp hn_bot
  rw [hf_pow n] at hfn
  exact Matrix.toLin'.injective (by simpa using hfn)

/-- For `2 * n < ℓ` and `u ^ ℓ = 1`, the truncated logarithm `truncLog u.val` is nilpotent:
`(truncLog u.val) ^ n = 0`. -/
theorem truncLog_nilpotent {n ℓ : ℕ} [Fact ℓ.Prime]
    (hℓ : 2 * n < ℓ) (u : Matrix.GeneralLinearGroup (Fin n) (ZMod ℓ)) (hu : u ^ ℓ = 1) :
    (truncLog u.val) ^ n = 0 := by
  have hN : (u.val - 1) ^ n = 0 := pow_n_eq_zero_of_pow_prime_eq_one' hℓ u hu
  let N := u.val - 1
  let B : Matrix (Fin n) (Fin n) (ZMod ℓ) :=
    (Finset.Ico 1 n).sum fun k =>
      (((-1 : ZMod ℓ) ^ (k - 1)) * ((k : ZMod ℓ))⁻¹) • (N ^ (k - 1))
  have hfact : truncLog u.val = N * B := by
    unfold truncLog
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun k hk => ?_
    have hk1 : 1 ≤ k := (Finset.mem_Ico.mp hk).1
    rw [Matrix.mul_smul, ← pow_succ', Nat.sub_add_cancel hk1]
  have hcomm : Commute N B := by
    show N * B = B * N
    rw [Finset.mul_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [Matrix.mul_smul, Matrix.smul_mul, ← pow_succ', ← pow_succ]
  rw [hfact, hcomm.mul_pow, hN, zero_mul]

/-- **Core tangent-vanishing theorem (`v1` lines 2381–2387):**
For `1 ≤ n`, prime `ℓ > max (2 * n) (E * (n - 1))`, `u ∈ GL_n(ZMod ℓ)` with `u ^ ℓ = 1`, and
any polynomial `f : MvPolynomial (MatInvVar n) (ZMod ℓ)` with `f.totalDegree ≤ E` vanishing on
every power `u ^ k`, substituting `(exp(t X), exp(-t X))` forces the resulting univariate
polynomial to vanish identically, so `evalDualTangent f (truncLog u.val) = 0` (and in particular
its `ε`-coefficient `.snd` is `0`). -/
theorem evalDualTangent_zero_of_unipotent_vanish
    {n ℓ E : ℕ} [Fact ℓ.Prime] (hn : 1 ≤ n) (hℓ : 2 * n < ℓ) (hE : E * (n - 1) < ℓ)
    (u : Matrix.GeneralLinearGroup (Fin n) (ZMod ℓ)) (hu : u ^ ℓ = 1)
    (f : MvPolynomial (MatInvVar n) (ZMod ℓ)) (hf_deg : f.totalDegree ≤ E)
    (hf_vanish : ∀ k : ℕ, evalGL f (u ^ k) = 0) :
    evalDualTangent f (truncLog u.val) = 0 ∧ (evalDualTangent f (truncLog u.val)).snd = 0 := by
  by_cases hn1 : n = 1
  · -- When `n = 1`, `truncLog u.val = 0`, so `dualTangentGL 0 = 1`
    have hlog0 : truncLog u.val = 0 := by
      have hemp : Finset.Ico 1 n = ∅ := by ext k; simp; omega
      unfold truncLog
      rw [hemp, Finset.sum_empty]
    rw [hlog0]
    have hev0 : evalDualTangent f 0 = TrivSqZeroExt.inl (evalGL f 1) := by
      unfold evalDualTangent evalGL evalMatInv dualTangentGL
      rw [MvPolynomial.eval_map]
      have hfun : (fun v : MatInvVar n => match v with
            | Sum.inl (i, j) => dualTangentMat (0 : Matrix (Fin n) (Fin n) (ZMod ℓ)) i j
            | Sum.inr (i, j) => dualTangentInvMat (0 : Matrix (Fin n) (Fin n) (ZMod ℓ)) i j) =
          (fun v : MatInvVar n => TrivSqZeroExt.inlHom (ZMod ℓ) (ZMod ℓ) (match v with
            | Sum.inl (i, j) => (1 : Matrix.GeneralLinearGroup (Fin n) (ZMod ℓ)).val i j
            | Sum.inr (i, j) => (1 : Matrix.GeneralLinearGroup (Fin n) (ZMod ℓ)).inv i j)) := by
        funext v
        rcases v with ⟨i, j⟩ | ⟨i, j⟩ <;> simp [dualTangentMat, dualTangentInvMat]
      change MvPolynomial.eval₂ (TrivSqZeroExt.inlHom (ZMod ℓ) (ZMod ℓ))
        (fun v : MatInvVar n => match v with
          | Sum.inl (i, j) => dualTangentMat (0 : Matrix (Fin n) (Fin n) (ZMod ℓ)) i j
          | Sum.inr (i, j) => dualTangentInvMat (0 : Matrix (Fin n) (Fin n) (ZMod ℓ)) i j) f = _
      rw [hfun]
      exact (MvPolynomial.hom_eval₂ f (RingHom.id (ZMod ℓ))
        (TrivSqZeroExt.inlHom (ZMod ℓ) (ZMod ℓ)) _).symm
    have h1 : evalGL f 1 = 0 := by simpa using hf_vanish 0
    rw [hev0, h1, TrivSqZeroExt.inl_zero]
    exact ⟨rfl, rfl⟩
  · have hn2 : 2 ≤ n := by omega
    let X : Matrix (Fin n) (Fin n) (ZMod ℓ) := truncLog u.val
    let val : MatInvVar n → Polynomial (ZMod ℓ) := fun v =>
      match v with
      | Sum.inl (i, j) => truncExpPoly X i j
      | Sum.inr (i, j) => truncExpPoly (-X) i j
    let q : Polynomial (ZMod ℓ) := MvPolynomial.eval₂ Polynomial.C val f
    have hval_deg : ∀ v, (val v).natDegree ≤ n - 1 := by
      intro v
      rcases v with ⟨i, j⟩ | ⟨i, j⟩
      · exact truncExpPoly_natDegree_le X i j
      · exact truncExpPoly_natDegree_le (-X) i j
    have hq_deg : q.natDegree < ℓ := by
      calc q.natDegree
          ≤ f.totalDegree * (n - 1) := mvPolynomial_eval₂_natDegree_le val (n - 1) hval_deg f
        _ ≤ E * (n - 1) := Nat.mul_le_mul_right (n - 1) hf_deg
        _ < ℓ := hE
    have hq_zero : ∀ t : ZMod ℓ, q.eval t = 0 := by
      intro t
      have hpow_pos : truncExp (t • X) = (u ^ t.val).val :=
        truncExp_smul_truncLog_eq_pow hn hℓ u hu t
      have hpow_neg : truncExp (t • (-X)) = (u ^ t.val).inv := by
        have h1 := truncExp_smul_truncLog_eq_pow hn hℓ u hu (-t)
        have hsmul : t • (-X) = (-t) • X := by simp [smul_neg, neg_smul]
        rw [hsmul, h1]
        have hinv : u ^ (-t).val = (u ^ t.val)⁻¹ := by
          apply mul_left_cancel (a := u ^ t.val)
          rw [mul_inv_cancel, ← pow_add]
          by_cases ht0 : t = 0
          · subst ht0; simp
          · have : NeZero ℓ := ⟨(Fact.out : Nat.Prime ℓ).ne_zero⟩
            have hsum : t.val + (-t).val = ℓ := by
              have hmod : (t.val + (-t).val) % ℓ = 0 := by
                rw [← ZMod.val_add]; simp
              have ht_pos : 0 < t.val := Nat.pos_of_ne_zero fun h =>
                ht0 (by rw [← ZMod.natCast_zmod_val t, h, Nat.cast_zero])
              have hnt_pos : 0 < (-t).val := Nat.pos_of_ne_zero fun h =>
                ht0 (neg_eq_zero.mp (by rw [← ZMod.natCast_zmod_val (-t), h, Nat.cast_zero]))
              have h1 : t.val < ℓ := ZMod.val_lt t
              have h2 : (-t).val < ℓ := ZMod.val_lt (-t)
              have hdvd : ℓ ∣ (t.val + (-t).val) := Nat.dvd_of_mod_eq_zero hmod
              obtain ⟨k, hk⟩ := hdvd
              have hk1 : k = 1 := by nlinarith
              rw [hk, hk1, mul_one]
            rw [hsum, hu]
        rw [hinv]
        rfl
      have hev_t : q.eval t = evalGL f (u ^ t.val) := by
        unfold q evalGL evalMatInv
        change Polynomial.evalRingHom t (MvPolynomial.eval₂ Polynomial.C val f) = _
        rw [MvPolynomial.hom_eval₂]
        have hC : (Polynomial.evalRingHom t).comp Polynomial.C = RingHom.id (ZMod ℓ) := by
          ext r; simp
        rw [hC, MvPolynomial.eval₂_id]
        refine congrArg (fun g => MvPolynomial.eval g f) ?_
        funext v
        rcases v with ⟨i, j⟩ | ⟨i, j⟩
        · change Polynomial.eval t (truncExpPoly X i j) = (u ^ t.val).val i j
          rw [eval_truncExpPoly, hpow_pos]
        · change Polynomial.eval t (truncExpPoly (-X) i j) = (u ^ t.val).inv i j
          rw [eval_truncExpPoly, hpow_neg]
      rw [hev_t]
      exact hf_vanish t.val
    have hq0 : q = 0 := poly_eq_zero_of_eval_all_zmod q hq_deg hq_zero
    have hev_eps : Polynomial.eval₂ (TrivSqZeroExt.inlHom (ZMod ℓ) (ZMod ℓ)) DualNumber.eps q =
        evalDualTangent f X := by
      unfold q evalDualTangent evalGL evalMatInv dualTangentGL
      change Polynomial.eval₂RingHom (TrivSqZeroExt.inlHom (ZMod ℓ) (ZMod ℓ)) DualNumber.eps
          (MvPolynomial.eval₂ Polynomial.C val f) = _
      rw [MvPolynomial.hom_eval₂, MvPolynomial.eval_map]
      have hC : (Polynomial.eval₂RingHom (TrivSqZeroExt.inlHom (ZMod ℓ) (ZMod ℓ)) DualNumber.eps).comp
          Polynomial.C = TrivSqZeroExt.inlHom (ZMod ℓ) (ZMod ℓ) := by
        ext r <;> simp
      rw [hC]
      refine congrArg (fun g => MvPolynomial.eval₂ (TrivSqZeroExt.inlHom (ZMod ℓ) (ZMod ℓ)) g f) ?_
      funext v
      rcases v with ⟨i, j⟩ | ⟨i, j⟩
      · exact evalDual_truncExpPoly hn2 X i j
      · exact evalDual_truncExpPoly hn2 (-X) i j
    have hzero_dual : evalDualTangent f X = 0 := by
      rw [← hev_eps, hq0, Polynomial.eval₂_zero]
    exact ⟨hzero_dual, by rw [hzero_dual]; rfl⟩

/-- **Derived `hlog_mem` (`v1` lines 2381–2387):**
If `LieM` is characterized by first-order vanishing of a set `Eq_M` of degree-`≤ E` defining
equations (each vanishing on `reducedImage Γ`), and nilpotent matrices in `LieM` lie in `LieS`
(they map trivially into the torus Lie algebra `LieT`), then for every `g ∈ Γ` with
`(padicReductionHom g) ^ ℓ = 1`, we have `truncLog (padicReductionHom g).val ∈ LieS`. -/
theorem truncLog_mem_LieS_of_defining_eqs
    {n ℓ E : ℕ} [Fact ℓ.Prime] (hn : 1 ≤ n) (hℓ : 2 * n < ℓ) (hE : E * (n - 1) < ℓ)
    (Γ : Subgroup (Matrix.GeneralLinearGroup (Fin n) ℤ_[ℓ]))
    (Eq_M : Set (MvPolynomial (MatInvVar n) (ZMod ℓ)))
    (hEq_deg : ∀ f ∈ Eq_M, f.totalDegree ≤ E)
    (hEq_vanish : ∀ f ∈ Eq_M, ∀ h ∈ reducedImage Γ, evalGL f h = 0)
    (LieM LieS : Submodule (ZMod ℓ) (Matrix (Fin n) (Fin n) (ZMod ℓ)))
    (hLieM_char : ∀ Y : Matrix (Fin n) (Fin n) (ZMod ℓ),
      (∀ f ∈ Eq_M, (evalDualTangent f Y).snd = 0) → Y ∈ LieM)
    (hNilp_in_LieS : ∀ Y ∈ LieM, Y ^ n = 0 → Y ∈ LieS) :
    ∀ g ∈ Γ, (padicReductionHom g) ^ ℓ = 1 →
      truncLog (padicReductionHom g).val ∈ LieS := by
  intro g hg hpow
  have hu_mem : padicReductionHom g ∈ reducedImage Γ := ⟨g, hg, rfl⟩
  have hmem_LieM : truncLog (padicReductionHom g).val ∈ LieM := by
    apply hLieM_char
    intro f hf
    exact (evalDualTangent_zero_of_unipotent_vanish hn hℓ hE (padicReductionHom g) hpow
      f (hEq_deg f hf) (fun k => hEq_vanish f hf _ ((reducedImage Γ).pow_mem hu_mem k))).2
  exact hNilp_in_LieS _ hmem_LieM (truncLog_nilpotent hℓ (padicReductionHom g) hpow)

/-- **Complete Section 6.2 theorem (`hlog_mem` + `U = LieS` + `hinv_zero`):**
Combines `truncLog_mem_LieS_of_defining_eqs` with `unipotent_log_span_eq_LieS_and_inv_form_zero`
to derive ALL THREE Section 6.2 conditions (`hlog_mem`, `hlog_span`, and `hinv_zero`) directly
from good-model defining equations, nilpotent-in-torus-kernel, `HasResidualEquationsAt`,
`htangent`, `hperfect`, and Jordan's theorem (`hJordan`). -/
theorem sec_6_2_log_mem_span_and_inv_form_zero
    {n ℓ E J D : ℕ} [Fact ℓ.Prime] (hn : 1 ≤ n) (hℓ : 2 * n < ℓ) (hE : E * (n - 1) < ℓ)
    (hJ_pos : 1 ≤ J) (hJ_ndvd : ¬ (ℓ ∣ J)) (hD : 2 * J ≤ D)
    (M_complex : Set (Matrix.GeneralLinearGroup (Fin n) ℂ))
    (Γ : Subgroup (Matrix.GeneralLinearGroup (Fin n) ℤ_[ℓ]))
    (hres : HasResidualEquationsAt M_complex (reducedImage Γ) D)
    (Eq_M : Set (MvPolynomial (MatInvVar n) (ZMod ℓ)))
    (hEq_deg : ∀ f ∈ Eq_M, f.totalDegree ≤ E)
    (hEq_vanish : ∀ f ∈ Eq_M, ∀ h ∈ reducedImage Γ, evalGL f h = 0)
    (LieM LieS : Submodule (ZMod ℓ) (Matrix (Fin n) (Fin n) (ZMod ℓ)))
    (hLieM_char : ∀ Y : Matrix (Fin n) (Fin n) (ZMod ℓ),
      (∀ f ∈ Eq_M, (evalDualTangent f Y).snd = 0) → Y ∈ LieM)
    (hNilp_in_LieS : ∀ Y ∈ LieM, Y ^ n = 0 → Y ∈ LieS)
    (hAd_H : ∀ h ∈ reducedImage Γ, ∀ X ∈ LieS, h.val * X * h.inv ∈ LieS)
    (htangent : ∀ F ∈ IntegralMatrixRelations M_complex D,
      ∀ Y ∈ LieS, (evalDualTangent (redMatInvPoly ℓ F) Y).snd = 0)
    (hperfect : Submodule.span (ZMod ℓ)
      { Z : Matrix (Fin n) (Fin n) (ZMod ℓ) |
        ∃ Y ∈ LieS, ∃ X ∈ LieS, Z = Y * X - X * Y } = LieS)
    (hJordan : ∀ (U : Submodule (ZMod ℓ) (Matrix (Fin n) (Fin n) (ZMod ℓ)))
      (K : Subgroup ((LieS ⧸ U.comap LieS.subtype) ≃ₗ[ZMod ℓ] (LieS ⧸ U.comap LieS.subtype))),
      Nat.Coprime ℓ (Nat.card K) →
      ∀ a ∈ K, ∀ b ∈ K, a ^ J * b ^ J = b ^ J * a ^ J) :
    (∀ g ∈ Γ, (padicReductionHom g) ^ ℓ = 1 →
      truncLog (padicReductionHom g).val ∈ LieS) ∧
    Submodule.span (ZMod ℓ)
      (Set.range (fun u : { g : Matrix.GeneralLinearGroup (Fin n) ℤ_[ℓ] //
          g ∈ Γ ∧ (padicReductionHom g) ^ ℓ = 1 } =>
        truncLog (padicReductionHom u.1).val)) = LieS ∧
    (∀ φ : LieS →ₗ[ZMod ℓ] ZMod ℓ,
      (∀ h (hh : h ∈ reducedImage Γ) (x : LieS),
        φ ⟨h.val * x.1 * h.inv, hAd_H h hh x.1 x.2⟩ = φ x) →
      φ = 0) := by
  have hlog_mem := truncLog_mem_LieS_of_defining_eqs hn hℓ hE Γ Eq_M hEq_deg hEq_vanish
    LieM LieS hLieM_char hNilp_in_LieS
  have hrest := unipotent_log_span_eq_LieS_and_inv_form_zero hn hℓ hJ_pos hJ_ndvd hD
    M_complex Γ hres LieS hAd_H hlog_mem htangent hperfect hJordan
  exact ⟨hlog_mem, hrest.1, hrest.2⟩

end

end IntegralMTBrauer
