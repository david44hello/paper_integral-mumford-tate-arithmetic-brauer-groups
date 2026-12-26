-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import Mathlib.Algebra.MvPolynomial.Eval
public import Mathlib.Algebra.MvPolynomial.PDeriv
public import Mathlib.Data.Matrix.Basic
public import Mathlib.Data.ZMod.Basic
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic

import Mathlib.Algebra.MvPolynomial.Degrees
import Mathlib.Algebra.Polynomial.Coeff
import Mathlib.Algebra.Polynomial.Eval.Defs
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Card
import Mathlib.LinearAlgebra.Matrix.Invertible
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.LinearIndependent.Defs
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.Tactic

@[expose] public section

namespace IntegralMTBrauer

/-! ## Elementary Affine Bézout Bound for Nonsingular Fibers over `ZMod ℓ` (`v1` Section 6.2)

Proves `affine_bezout_nonsingular_fiber_card_le` unconditionally in pure Mathlib (zero
intersection theory, valid in every prime characteristic `ℓ` and even when the fiber has
positive-dimensional components):
For `F : Fin d → MvPolynomial (Fin d) (ZMod ℓ)` of degrees `≤ D₀`, `J = det(∂F_i/∂X_j)`, and any
target `y : Fin d → ZMod ℓ`, the set `S` of nonsingular fiber points (`eval s J ≠ 0` and
`∀ i, eval s (F i) = y i`) has cardinality at most `(max 1 D₀) ^ d`.

Method:
1. Build point indicators `P_s = ∏_j (1 - (X_j - s_j)^(ℓ - 1))` of degree `≤ C = d (ℓ - 1)`.
2. For every `m`, prove `{ P_s * ∏_i (F_i - y_i)^(α i) | s ∈ S, |α| ≤ m }` is linearly independent
   over `ZMod ℓ` by taking a minimal-total-exponent `e = |α|` and substituting
   `X ↦ s + t · (Jac F(s))⁻¹ · Z` in `(ZMod ℓ)[Z][t]`, isolating the exact coefficient of `t^e`.
3. Count dimensions (`|S| · N(m) ≤ N(D m + C)`) and iterate `j` times from `m = 0`:
   `|S|^j ≤ ((C + 1)(j + 1))^d · (D^d)^j`, forcing `|S| ≤ D^d` by exponential vs. polynomial growth. -/

section AffineBezout

/-- Total exponent `|α| = ∑_i α_i` of a multi-index `α : Fin d →₀ ℕ`. -/
private def multiDeg {d : ℕ} (α : Fin d →₀ ℕ) : ℕ :=
  α.sum fun _ k => k

/-- Finite set of all multi-indices `α : Fin d →₀ ℕ` with total degree `|α| ≤ m`. -/
private noncomputable def monSet (d m : ℕ) : Finset (Fin d →₀ ℕ) :=
  ((Fintype.piFinset fun _ : Fin d => Finset.range (m + 1)).image
    (Finsupp.equivFunOnFinite.symm)).filter (fun α => multiDeg α ≤ m)

private lemma mem_monSet_iff {d m : ℕ} {α : Fin d →₀ ℕ} :
    α ∈ monSet d m ↔ multiDeg α ≤ m := by
  classical
  simp only [monSet, Finset.mem_filter, Finset.mem_image, Fintype.mem_piFinset, Finset.mem_range]
  constructor
  · exact fun h => h.2
  · intro hdeg
    refine ⟨⟨fun i => α i, ?_, ?_⟩, hdeg⟩
    · intro i
      have hle : α i ≤ multiDeg α := by
        unfold multiDeg
        by_cases hi : i ∈ α.support
        · exact Finset.single_le_sum (f := fun j => α j) (fun _ _ => Nat.zero_le _) hi
        · simp [Finsupp.notMem_support_iff.mp hi]
      exact Nat.lt_succ_of_le (hle.trans hdeg)
    · ext i; rfl

private lemma zero_mem_monSet (d m : ℕ) : (0 : Fin d →₀ ℕ) ∈ monSet d m := by
  rw [mem_monSet_iff]
  simp [multiDeg]

private lemma card_monSet_le (d m : ℕ) : (monSet d m).card ≤ (m + 1) ^ d := by
  classical
  have hsub : monSet d m ⊆
      (Fintype.piFinset fun _ : Fin d => Finset.range (m + 1)).image
        (Finsupp.equivFunOnFinite.symm) := Finset.filter_subset _ _
  calc (monSet d m).card
      ≤ ((Fintype.piFinset fun _ : Fin d => Finset.range (m + 1)).image
          (Finsupp.equivFunOnFinite.symm)).card := Finset.card_le_card hsub
    _ ≤ (Fintype.piFinset fun _ : Fin d => Finset.range (m + 1)).card := Finset.card_image_le
    _ = (m + 1) ^ d := by simp [Fintype.card_piFinset]

/-- Point indicator polynomial `∏_j (1 - (X_j - s_j)^(ℓ - 1))` over `ZMod ℓ`. -/
private noncomputable def pointIndicator {d ℓ : ℕ} (s : Fin d → ZMod ℓ) :
    MvPolynomial (Fin d) (ZMod ℓ) :=
  ∏ j : Fin d, (1 - (MvPolynomial.X j - MvPolynomial.C (s j)) ^ (ℓ - 1))

private lemma eval_pointIndicator {d ℓ : ℕ} [Fact ℓ.Prime] (s t : Fin d → ZMod ℓ) :
    MvPolynomial.eval t (pointIndicator s) = if t = s then 1 else 0 := by
  have hℓp : Nat.Prime ℓ := Fact.out
  have hℓ_sub_pos : 0 < ℓ - 1 := Nat.sub_pos_of_lt hℓp.one_lt
  unfold pointIndicator
  rw [map_prod]
  by_cases hts : t = s
  · subst hts
    rw [ite_eq_left_iff.mpr (fun h => (h rfl).elim)]
    refine Finset.prod_eq_one fun j _ => ?_
    simp [zero_pow hℓ_sub_pos.ne']
  · rw [ite_eq_right_iff.mpr (fun h => (hts h).elim)]
    have hex : ∃ j : Fin d, t j ≠ s j := by
      by_contra h
      push Not at h
      exact hts (funext h)
    obtain ⟨j₀, hj₀⟩ := hex
    refine Finset.prod_eq_zero (Finset.mem_univ j₀) ?_
    simp only [map_sub, map_one, map_pow, MvPolynomial.eval_X, MvPolynomial.eval_C]
    have hne : t j₀ - s j₀ ≠ 0 := sub_ne_zero.mpr hj₀
    rw [ZMod.pow_card_sub_one_eq_one hne, sub_self]

private lemma totalDegree_pointIndicator_le {d ℓ : ℕ} [Fact ℓ.Prime] (s : Fin d → ZMod ℓ) :
    (pointIndicator s).totalDegree ≤ d * (ℓ - 1) := by
  unfold pointIndicator
  calc (∏ j : Fin d, (1 - (MvPolynomial.X j - MvPolynomial.C (s j)) ^ (ℓ - 1))).totalDegree
      ≤ ∑ j : Fin d, (1 - (MvPolynomial.X j - MvPolynomial.C (s j)) ^ (ℓ - 1)).totalDegree :=
        MvPolynomial.totalDegree_finsetProd _ _
    _ ≤ ∑ _j : Fin d, (ℓ - 1) := by
        refine Finset.sum_le_sum fun j _ => ?_
        have h1 : (1 : MvPolynomial (Fin d) (ZMod ℓ)).totalDegree ≤ ℓ - 1 := by
          rw [MvPolynomial.totalDegree_one]; exact Nat.zero_le _
        have h2 : ((MvPolynomial.X j - MvPolynomial.C (s j)) ^ (ℓ - 1)).totalDegree ≤ ℓ - 1 := by
          have hlin : (MvPolynomial.X j - MvPolynomial.C (s j)).totalDegree ≤ 1 := by
            refine (MvPolynomial.totalDegree_sub _ _).trans (max_le ?_ ?_)
            · exact (MvPolynomial.totalDegree_X j).le
            · rw [MvPolynomial.totalDegree_C]; exact Nat.zero_le 1
          calc ((MvPolynomial.X j - MvPolynomial.C (s j)) ^ (ℓ - 1)).totalDegree
              ≤ (ℓ - 1) * (MvPolynomial.X j - MvPolynomial.C (s j)).totalDegree :=
                MvPolynomial.totalDegree_pow _ _
            _ ≤ (ℓ - 1) * 1 := Nat.mul_le_mul_left _ hlin
            _ = ℓ - 1 := mul_one _
        exact (MvPolynomial.totalDegree_sub _ _).trans (max_le h1 h2)
    _ = d * (ℓ - 1) := by simp

/-- Ring hom substituting `X_j ↦ s_j + t * v_j` from `K[X_0..X_{d-1}]` into `R[t]`. -/
private noncomputable def taylorSubHom {d : ℕ} {K : Type*} [CommRing K]
    (s : Fin d → K) (v : Fin d → MvPolynomial (Fin d) K) :
    MvPolynomial (Fin d) K →+* Polynomial (MvPolynomial (Fin d) K) :=
  MvPolynomial.eval₂Hom
    (Polynomial.C.comp MvPolynomial.C)
    (fun j => Polynomial.C (MvPolynomial.C (s j)) + Polynomial.X * Polynomial.C (v j))

private lemma coeff_zero_taylorSubHom {d : ℕ} {K : Type*} [CommRing K]
    (s : Fin d → K) (v : Fin d → MvPolynomial (Fin d) K)
    (G : MvPolynomial (Fin d) K) :
    (taylorSubHom s v G).coeff 0 = MvPolynomial.C (MvPolynomial.eval s G) := by
  have h0 : ((Polynomial.evalRingHom 0).comp (taylorSubHom s v)) =
      MvPolynomial.C.comp (MvPolynomial.eval s) := by
    apply MvPolynomial.ringHom_ext
    · intro a; simp [taylorSubHom]
    · intro j; simp [taylorSubHom]
  have h1 := congrArg (fun φ => φ G) h0
  rw [Polynomial.coeff_zero_eq_eval_zero]
  simpa using h1

private lemma coeff_one_taylorSubHom {d : ℕ} {K : Type*} [CommRing K]
    (s : Fin d → K) (v : Fin d → MvPolynomial (Fin d) K)
    (G : MvPolynomial (Fin d) K) :
    (taylorSubHom s v G).coeff 1 =
      ∑ j : Fin d, MvPolynomial.C (MvPolynomial.eval s (MvPolynomial.pderiv j G)) * v j := by
  induction G using MvPolynomial.induction_on with
  | C a =>
    simp [taylorSubHom]
  | add p q ihp ihq =>
    rw [map_add, Polynomial.coeff_add, ihp, ihq, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [map_add, map_add, map_add, add_mul]
  | mul_X p k ihp =>
    rw [map_mul]
    have hXk : taylorSubHom s v (MvPolynomial.X k) =
        Polynomial.C (MvPolynomial.C (s k)) + Polynomial.X * Polynomial.C (v k) := by
      simp [taylorSubHom]
    rw [hXk, mul_add, Polynomial.coeff_add, Polynomial.coeff_mul_C,
      ← mul_assoc, Polynomial.coeff_mul_C, Polynomial.coeff_mul_X,
      ihp, coeff_zero_taylorSubHom]
    rw [Finset.sum_mul]
    have hrhs :
        ∑ j : Fin d, MvPolynomial.C (MvPolynomial.eval s (MvPolynomial.pderiv j (p * MvPolynomial.X k))) * v j =
        (∑ j : Fin d, MvPolynomial.C (MvPolynomial.eval s (MvPolynomial.pderiv j p)) * v j * MvPolynomial.C (s k)) +
        MvPolynomial.C (MvPolynomial.eval s p) * v k := by
      have hsplit : ∀ j : Fin d,
          MvPolynomial.C (MvPolynomial.eval s (MvPolynomial.pderiv j (p * MvPolynomial.X k))) * v j =
          MvPolynomial.C (MvPolynomial.eval s (MvPolynomial.pderiv j p)) * v j * MvPolynomial.C (s k) +
          (if j = k then MvPolynomial.C (MvPolynomial.eval s p) * v k else 0) := by
        intro j
        rw [Derivation.leibniz, MvPolynomial.pderiv_X]
        by_cases hjk : j = k
        · subst hjk
          simp only [Pi.single_eq_same, smul_eq_mul, map_add, map_mul, MvPolynomial.eval_X,
            mul_one, ↓reduceIte]
          ring
        · simp only [Pi.single_eq_of_ne (Ne.symm hjk), smul_eq_mul, mul_zero, zero_add,
            map_mul, MvPolynomial.eval_X, hjk, ↓reduceIte, add_zero]
          ring
      simp_rw [hsplit]
      rw [Finset.sum_add_distrib, Finset.sum_ite_eq' Finset.univ k]
      simp
    exact hrhs.symm

private lemma coeff_mul_eq_zero_of_vanish {R : Type*} [CommRing R]
    {p q : Polynomial R} {e₁ e₂ : ℕ}
    (hp : ∀ k < e₁, p.coeff k = 0) (hq : ∀ k < e₂, q.coeff k = 0) :
    ∀ k < e₁ + e₂, (p * q).coeff k = 0 := by
  intro k hk
  rw [Polynomial.coeff_mul]
  refine Finset.sum_eq_zero fun ab hab => ?_
  have hsum : ab.1 + ab.2 = k := Finset.mem_antidiagonal.mp hab
  by_cases h1 : ab.1 < e₁
  · rw [hp ab.1 h1, zero_mul]
  · have h2 : ab.2 < e₂ := by omega
    rw [hq ab.2 h2, mul_zero]

private lemma coeff_mul_exact_of_vanish {R : Type*} [CommRing R]
    {p q : Polynomial R} {e₁ e₂ : ℕ}
    (hp : ∀ k < e₁, p.coeff k = 0) (hq : ∀ k < e₂, q.coeff k = 0) :
    (p * q).coeff (e₁ + e₂) = p.coeff e₁ * q.coeff e₂ := by
  rw [Polynomial.coeff_mul, Finset.sum_eq_single (e₁, e₂)]
  · rintro ⟨a, b⟩ hab hne
    have hsum : a + b = e₁ + e₂ := Finset.mem_antidiagonal.mp hab
    by_cases h1 : a < e₁
    · rw [hp a h1, zero_mul]
    · by_cases h2 : b < e₂
      · rw [hq b h2, mul_zero]
      · exfalso; apply hne; ext <;> omega
  · intro hmem
    exact (hmem (Finset.mem_antidiagonal.mpr rfl)).elim

private lemma coeff_pow_vanish_and_exact {R : Type*} [CommRing R]
    {p : Polynomial R} (hp0 : p.coeff 0 = 0) (k : ℕ) :
    (∀ j < k, (p ^ k).coeff j = 0) ∧ (p ^ k).coeff k = (p.coeff 1) ^ k := by
  induction k with
  | zero =>
    refine ⟨fun j hj => by omega, by simp⟩
  | succ k ih =>
    rw [pow_succ]
    have hp1 : ∀ j < 1, p.coeff j = 0 := fun j hj => by
      have : j = 0 := by omega
      subst this; exact hp0
    refine ⟨coeff_mul_eq_zero_of_vanish ih.1 hp1, ?_⟩
    rw [coeff_mul_exact_of_vanish ih.1 hp1, ih.2, pow_succ]

private lemma coeff_prod_pow_vanish_and_exact {d : ℕ} {R : Type*} [CommRing R]
    (p : Fin d → Polynomial R) (hp0 : ∀ i, (p i).coeff 0 = 0) (α : Fin d →₀ ℕ) :
    (∀ j < multiDeg α, (∏ i : Fin d, (p i) ^ (α i)).coeff j = 0) ∧
    (∏ i : Fin d, (p i) ^ (α i)).coeff (multiDeg α) = ∏ i : Fin d, ((p i).coeff 1) ^ (α i) := by
  have hgen : ∀ (s : Finset (Fin d)),
      (∀ j < ∑ i ∈ s, α i, (∏ i ∈ s, (p i) ^ (α i)).coeff j = 0) ∧
      (∏ i ∈ s, (p i) ^ (α i)).coeff (∑ i ∈ s, α i) = ∏ i ∈ s, ((p i).coeff 1) ^ (α i) := by
    intro s
    induction s using Finset.induction_on with
    | empty =>
      refine ⟨fun j hj => by simp at hj, by simp⟩
    | @insert i s hi ih =>
      rw [Finset.prod_insert hi, Finset.sum_insert hi, Finset.prod_insert hi]
      have h1 := coeff_pow_vanish_and_exact (hp0 i) (α i)
      refine ⟨coeff_mul_eq_zero_of_vanish h1.1 ih.1, ?_⟩
      rw [coeff_mul_exact_of_vanish h1.1 ih.1, h1.2, ih.2]
  have hsum : ∑ i : Fin d, α i = multiDeg α := by
    unfold multiDeg
    rw [Finsupp.sum_fintype]
    intro _; rfl
  simpa [hsum] using hgen Finset.univ

private lemma totalDegree_prod_pow_le {d : ℕ} {K : Type*} [CommRing K]
    (A : Fin d → MvPolynomial (Fin d) K) (D : ℕ) (hA : ∀ i, (A i).totalDegree ≤ D)
    (α : Fin d →₀ ℕ) :
    (∏ i : Fin d, (A i) ^ (α i)).totalDegree ≤ D * multiDeg α := by
  calc (∏ i : Fin d, (A i) ^ (α i)).totalDegree
      ≤ ∑ i : Fin d, ((A i) ^ (α i)).totalDegree := MvPolynomial.totalDegree_finsetProd _ _
    _ ≤ ∑ i : Fin d, α i * D := by
        refine Finset.sum_le_sum fun i _ => ?_
        exact (MvPolynomial.totalDegree_pow _ _).trans (Nat.mul_le_mul_left _ (hA i))
    _ = (∑ i : Fin d, α i) * D := (Finset.sum_mul _ _ _).symm
    _ = D * multiDeg α := by
        rw [mul_comm]
        congr 1
        unfold multiDeg
        rw [Finsupp.sum_fintype]
        intro _; rfl

/-- **Elementary Affine Bézout Bound for Nonsingular Fibers over `ZMod ℓ` (`v1` Section 6.2):**
Proved unconditionally in pure Mathlib without intersection theory. -/
theorem affine_bezout_nonsingular_fiber_card_le
    {dimS ℓ : ℕ} [Fact ℓ.Prime] (_hdimS : 0 < dimS)
    (D₀ : ℕ) (F : Fin dimS → MvPolynomial (Fin dimS) (ZMod ℓ))
    (hdeg : ∀ i, (F i).totalDegree ≤ D₀)
    (y : Fin dimS → ZMod ℓ) :
    let J := Matrix.det (fun i j : Fin dimS => MvPolynomial.pderiv j (F i))
    Nat.card { x : Fin dimS → ZMod ℓ //
      MvPolynomial.eval x J ≠ 0 ∧ ∀ i, MvPolynomial.eval x (F i) = y i } ≤
    (max 1 D₀) ^ dimS := by
  classical
  intro J
  set D : ℕ := max 1 D₀
  have hD_pos : 1 ≤ D := le_max_left 1 D₀
  set C : ℕ := dimS * (ℓ - 1)
  set A : Fin dimS → MvPolynomial (Fin dimS) (ZMod ℓ) :=
    fun i => F i - MvPolynomial.C (y i)
  have hA_deg : ∀ i, (A i).totalDegree ≤ D := fun i => by
    refine (MvPolynomial.totalDegree_sub _ _).trans (max_le ?_ ?_)
    · exact (hdeg i).trans (le_max_right 1 D₀)
    · rw [MvPolynomial.totalDegree_C]; exact Nat.zero_le D
  set S : Finset (Fin dimS → ZMod ℓ) :=
    Finset.univ.filter fun x => MvPolynomial.eval x J ≠ 0 ∧ ∀ i, MvPolynomial.eval x (F i) = y i
  have hcard_eq : Nat.card { x : Fin dimS → ZMod ℓ //
      MvPolynomial.eval x J ≠ 0 ∧ ∀ i, MvPolynomial.eval x (F i) = y i } = S.card := by
    rw [Nat.card_eq_fintype_card]
    simp [S, Fintype.card_subtype]
  rw [hcard_eq]
  -- Step 1: For every `m`, `{ P_s * A^α | (s, α) ∈ S ×ˢ monSet dimS m }` is linearly independent.
  have hlin_indep : ∀ m : ℕ,
      LinearIndependent (ZMod ℓ)
        (fun p : ↥(S ×ˢ monSet dimS m) =>
          pointIndicator p.1.1 * ∏ i : Fin dimS, (A i) ^ (p.1.2 i)) := by
    intro m
    rw [Fintype.linearIndependent_iff]
    intro c hsum
    by_contra hne
    push Not at hne
    let supp : Finset ↥(S ×ˢ monSet dimS m) := Finset.univ.filter fun p => c p ≠ 0
    have hsupp_ne : supp.Nonempty := by
      rcases hne with ⟨p₀, hp₀⟩
      exact ⟨p₀, Finset.mem_filter.mpr ⟨Finset.mem_univ p₀, hp₀⟩⟩
    obtain ⟨p₀, hp₀_mem, hp₀_min⟩ := Finset.exists_min_image supp (fun p => multiDeg p.1.2) hsupp_ne
    have hc_p0_ne : c p₀ ≠ 0 := (Finset.mem_filter.mp hp₀_mem).2
    set s : Fin dimS → ZMod ℓ := p₀.1.1
    set α₀ : Fin dimS →₀ ℕ := p₀.1.2
    set e : ℕ := multiDeg α₀
    have hs_mem : s ∈ S := (Finset.mem_product.mp p₀.2).1
    have hs_spec := (Finset.mem_filter.mp hs_mem).2
    have hJ_ne : MvPolynomial.eval s J ≠ 0 := hs_spec.1
    have hF_eq : ∀ i, MvPolynomial.eval s (F i) = y i := hs_spec.2
    -- Jacobian matrix `M_s` at `s` is invertible over the field `ZMod ℓ`!
    let M_s : Matrix (Fin dimS) (Fin dimS) (ZMod ℓ) :=
      fun i j => MvPolynomial.eval s (MvPolynomial.pderiv j (F i))
    have hM_det : M_s.det ≠ 0 := by
      have hdet_eq : MvPolynomial.eval s J = M_s.det := by
        let M_poly : Matrix (Fin dimS) (Fin dimS) (MvPolynomial (Fin dimS) (ZMod ℓ)) :=
          fun i j => MvPolynomial.pderiv j (F i)
        change (MvPolynomial.eval s) M_poly.det = M_s.det
        rw [RingHom.map_det (MvPolynomial.eval s) M_poly]
        rfl
      rwa [← hdet_eq]
    have hM_mul_inv : M_s * M_s⁻¹ = 1 := Matrix.mul_nonsing_inv M_s (isUnit_iff_ne_zero.mpr hM_det)
    let v_s : Fin dimS → MvPolynomial (Fin dimS) (ZMod ℓ) :=
      fun j => ∑ k : Fin dimS, MvPolynomial.C (M_s⁻¹ j k) * MvPolynomial.X k
    let Φ := taylorSubHom s v_s
    have hΦA0 : ∀ i, (Φ (A i)).coeff 0 = 0 := fun i => by
      rw [coeff_zero_taylorSubHom]
      simp [A, hF_eq i]
    have hΦA1 : ∀ i, (Φ (A i)).coeff 1 = MvPolynomial.X i := fun i => by
      rw [coeff_one_taylorSubHom]
      have hpderiv_A : ∀ j, MvPolynomial.pderiv j (A i) = MvPolynomial.pderiv j (F i) := fun j => by
        simp [A]
      simp_rw [hpderiv_A]
      change ∑ j : Fin dimS, MvPolynomial.C (M_s i j) *
        (∑ k : Fin dimS, MvPolynomial.C (M_s⁻¹ j k) * MvPolynomial.X k) = MvPolynomial.X i
      simp_rw [Finset.mul_sum, ← mul_assoc, ← map_mul]
      rw [Finset.sum_comm]
      have hinner : ∀ k : Fin dimS,
          (∑ j : Fin dimS, MvPolynomial.C (M_s i j * M_s⁻¹ j k) * MvPolynomial.X k) =
          MvPolynomial.C ((M_s * M_s⁻¹) i k) * MvPolynomial.X k := fun k => by
        rw [← Finset.sum_mul, ← map_sum]
        rfl
      simp_rw [hinner, hM_mul_inv]
      rw [Finset.sum_eq_single i]
      · simp
      · intro k _ hki; simp [Matrix.one_apply_ne (Ne.symm hki)]
      · intro hi; exact (hi (Finset.mem_univ i)).elim
    -- Apply `(Φ ·).coeff e` to `hsum`!
    have hcoeff_zero : (Φ (∑ p : ↥(S ×ˢ monSet dimS m),
        c p • (pointIndicator p.1.1 * ∏ i : Fin dimS, (A i) ^ (p.1.2 i)))).coeff e = 0 := by
      rw [hsum, map_zero, Polynomial.coeff_zero]
    rw [map_sum, Polynomial.finsetSum_coeff] at hcoeff_zero
    have hterm : ∀ p : ↥(S ×ˢ monSet dimS m),
        (Φ (c p • (pointIndicator p.1.1 * ∏ i : Fin dimS, (A i) ^ (p.1.2 i)))).coeff e =
        if p.1.1 = s ∧ multiDeg p.1.2 = e then
          MvPolynomial.monomial p.1.2 (c p)
        else 0 := by
      intro p
      by_cases hcp : c p = 0
      · rw [hcp, zero_smul, map_zero, Polynomial.coeff_zero]
        by_cases hcond : p.1.1 = s ∧ multiDeg p.1.2 = e
        · simp [hcond]
        · simp [hcond]
      · have hp_supp : p ∈ supp := Finset.mem_filter.mpr ⟨Finset.mem_univ p, hcp⟩
        have he_le : e ≤ multiDeg p.1.2 := hp₀_min p hp_supp
        have hsmul : c p • (pointIndicator p.1.1 * ∏ i : Fin dimS, (A i) ^ (p.1.2 i)) =
            MvPolynomial.C (c p) * (pointIndicator p.1.1 * ∏ i : Fin dimS, (A i) ^ (p.1.2 i)) := by
          rw [MvPolynomial.smul_eq_C_mul]
        rw [hsmul, map_mul]
        have hC_eq : Φ (MvPolynomial.C (c p)) = Polynomial.C (MvPolynomial.C (c p)) := by
          simp [Φ, taylorSubHom]
        rw [hC_eq, Polynomial.coeff_C_mul, map_mul, map_prod]
        have hprod_pow : (∏ i : Fin dimS, Φ ((A i) ^ (p.1.2 i))) =
            ∏ i : Fin dimS, (Φ (A i)) ^ (p.1.2 i) := by
          refine Finset.prod_congr rfl fun i _ => map_pow _ _ _
        rw [hprod_pow]
        have hA_ve := coeff_prod_pow_vanish_and_exact (fun i => Φ (A i)) hΦA0 p.1.2
        by_cases hgt : e < multiDeg p.1.2
        · have hne_e : ¬ (p.1.1 = s ∧ multiDeg p.1.2 = e) := fun h => by omega
          rw [ite_eq_right_iff.mpr (fun h => (hne_e h).elim)]
          have h0 : (Φ (pointIndicator p.1.1) * ∏ i : Fin dimS, (Φ (A i)) ^ (p.1.2 i)).coeff e = 0 :=
            coeff_mul_eq_zero_of_vanish (p := Φ (pointIndicator p.1.1))
              (q := ∏ i : Fin dimS, (Φ (A i)) ^ (p.1.2 i)) (e₁ := 0) (e₂ := multiDeg p.1.2)
              (fun _ hk => by omega) hA_ve.1 e (by omega)
          rw [h0, mul_zero]
        · have hdeg_eq : multiDeg p.1.2 = e := by omega
          by_cases hps : p.1.1 = s
          · rw [ite_eq_left_iff.mpr (fun h => (h ⟨hps, hdeg_eq⟩).elim), hps]
            have hP0 : (Φ (pointIndicator s)).coeff 0 = 1 := by
              rw [coeff_zero_taylorSubHom, eval_pointIndicator,
                ite_eq_left_iff.mpr (fun h => (h rfl).elim), map_one]
            have hmul_e : (Φ (pointIndicator s) * ∏ i : Fin dimS, (Φ (A i)) ^ (p.1.2 i)).coeff e =
                (∏ i : Fin dimS, (Φ (A i)) ^ (p.1.2 i)).coeff e := by
              have h := coeff_mul_exact_of_vanish (p := Φ (pointIndicator s))
                (q := ∏ i : Fin dimS, (Φ (A i)) ^ (p.1.2 i)) (e₁ := 0) (e₂ := e)
                (fun _ hk => by omega) (hdeg_eq ▸ hA_ve.1)
              simpa [hP0] using h
            rw [hmul_e, ← hdeg_eq, hA_ve.2]
            simp_rw [hΦA1]
            rw [MvPolynomial.monomial_eq, Finsupp.prod_fintype _ _ (fun _ => pow_zero _)]
          · rw [ite_eq_right_iff.mpr (fun h => (hps h.1).elim)]
            have hP0 : (Φ (pointIndicator p.1.1)).coeff 0 = 0 := by
              rw [coeff_zero_taylorSubHom, eval_pointIndicator,
                ite_eq_right_iff.mpr (fun h => (hps h.symm).elim), map_zero]
            have hP1 : ∀ k < 1, (Φ (pointIndicator p.1.1)).coeff k = 0 := fun k hk => by
              have : k = 0 := by omega
              subst this; exact hP0
            have h0 : (Φ (pointIndicator p.1.1) * ∏ i : Fin dimS, (Φ (A i)) ^ (p.1.2 i)).coeff e = 0 :=
              coeff_mul_eq_zero_of_vanish (p := Φ (pointIndicator p.1.1))
                (q := ∏ i : Fin dimS, (Φ (A i)) ^ (p.1.2 i)) hP1 (hdeg_eq ▸ hA_ve.1) e (by omega)
            rw [h0, mul_zero]
    simp_rw [hterm] at hcoeff_zero
    have hcoeff_α0 := congrArg (fun f : MvPolynomial (Fin dimS) (ZMod ℓ) => f.coeff α₀) hcoeff_zero
    rw [MvPolynomial.coeff_sum] at hcoeff_α0
    have hzero_α0 : (0 : MvPolynomial (Fin dimS) (ZMod ℓ)).coeff α₀ = 0 := rfl
    rw [hzero_α0] at hcoeff_α0
    rw [Finset.sum_eq_single p₀] at hcoeff_α0
    · simp only [s, e, α₀, and_self, ↓reduceIte, MvPolynomial.coeff_monomial] at hcoeff_α0
      exact hc_p0_ne hcoeff_α0
    · intro p _ hne_p
      by_cases hcond : p.1.1 = s ∧ multiDeg p.1.2 = e
      · rw [ite_eq_left_iff.mpr (fun h => (h hcond).elim), MvPolynomial.coeff_monomial]
        have hne_α : p.1.2 ≠ α₀ := by
          intro hα
          apply hne_p
          apply Subtype.ext
          exact Prod.ext hcond.1 hα
        rw [ite_eq_right_iff.mpr (fun h => (hne_α h).elim)]
      · rw [ite_eq_right_iff.mpr (fun h => (hcond h).elim)]
        rfl
    · intro hmem; exact (hmem (Finset.mem_univ p₀)).elim
  -- Step 2: Dimension bound `S.card * (monSet dimS m).card ≤ (monSet dimS (D * m + C)).card`.
  have hstep_card : ∀ m : ℕ, S.card * (monSet dimS m).card ≤ (monSet dimS (D * m + C)).card := by
    intro m
    let V : Submodule (ZMod ℓ) (MvPolynomial (Fin dimS) (ZMod ℓ)) :=
      Submodule.span (ZMod ℓ) ((monSet dimS (D * m + C)).image
        fun β => MvPolynomial.monomial β (1 : ZMod ℓ))
    have hmem_V : ∀ p : ↥(S ×ˢ monSet dimS m),
        pointIndicator p.1.1 * ∏ i : Fin dimS, (A i) ^ (p.1.2 i) ∈ V := by
      intro p
      set G := pointIndicator p.1.1 * ∏ i : Fin dimS, (A i) ^ (p.1.2 i)
      have hG_deg : G.totalDegree ≤ D * m + C := by
        have hα_le : multiDeg p.1.2 ≤ m := mem_monSet_iff.mp (Finset.mem_product.mp p.2).2
        calc G.totalDegree
            ≤ (pointIndicator p.1.1).totalDegree + (∏ i : Fin dimS, (A i) ^ (p.1.2 i)).totalDegree :=
              MvPolynomial.totalDegree_mul _ _
          _ ≤ C + D * multiDeg p.1.2 :=
              Nat.add_le_add (totalDegree_pointIndicator_le p.1.1)
                (totalDegree_prod_pow_le A D hA_deg p.1.2)
          _ ≤ C + D * m := Nat.add_le_add_left (Nat.mul_le_mul_left D hα_le) C
          _ = D * m + C := add_comm _ _
      rw [G.as_sum]
      refine Submodule.sum_mem V fun β hβ => ?_
      have hβ_deg : multiDeg β ≤ D * m + C := by
        have h1 : multiDeg β ≤ G.totalDegree := Finset.le_sup (f := multiDeg) hβ
        exact h1.trans hG_deg
      have hβ_mem : β ∈ monSet dimS (D * m + C) := mem_monSet_iff.mpr hβ_deg
      have hmon : MvPolynomial.monomial β (G.coeff β) =
          G.coeff β • MvPolynomial.monomial β (1 : ZMod ℓ) := by
        rw [MvPolynomial.smul_monomial, smul_eq_mul, mul_one]
      rw [hmon]
      exact V.smul_mem _ (Submodule.subset_span (Finset.mem_image_of_mem _ hβ_mem))
    let fV : ↥(S ×ˢ monSet dimS m) → V :=
      fun p => ⟨pointIndicator p.1.1 * ∏ i : Fin dimS, (A i) ^ (p.1.2 i), hmem_V p⟩
    have hfV_li : LinearIndependent (ZMod ℓ) fV :=
      LinearIndependent.of_comp V.subtype (hlin_indep m)
    have hV_fin : Module.Finite (ZMod ℓ) V :=
      Module.Finite.span_of_finite (ZMod ℓ) (Finset.finite_toSet _)
    have hcard_le_rank : Fintype.card ↥(S ×ˢ monSet dimS m) ≤ Module.finrank (ZMod ℓ) V :=
      hfV_li.fintype_card_le_finrank
    have hrank_le : Module.finrank (ZMod ℓ) V ≤ (monSet dimS (D * m + C)).card := by
      calc Module.finrank (ZMod ℓ) V
          ≤ ((monSet dimS (D * m + C)).image
              fun β => MvPolynomial.monomial β (1 : ZMod ℓ)).card := by
            simpa [V] using finrank_span_le_card (R := ZMod ℓ)
              ((monSet dimS (D * m + C)).image fun β => MvPolynomial.monomial β (1 : ZMod ℓ) :
                Set (MvPolynomial (Fin dimS) (ZMod ℓ)))
        _ ≤ (monSet dimS (D * m + C)).card := Finset.card_image_le
    have hprod_card : Fintype.card ↥(S ×ˢ monSet dimS m) = S.card * (monSet dimS m).card := by
      rw [Fintype.card_coe, Finset.card_product]
    omega
  -- Step 3: Iterate `m_{j+1} = D * m_j + C` from `m_0 = 0` and beat polynomial growth.
  let mSeq : ℕ → ℕ := Nat.rec 0 (fun _ prev => D * prev + C)
  have hpow_le : ∀ j : ℕ, S.card ^ j ≤ (monSet dimS (mSeq j)).card := by
    intro j
    induction j with
    | zero =>
      change 1 ≤ (monSet dimS 0).card
      exact Finset.card_pos.mpr ⟨0, zero_mem_monSet dimS 0⟩
    | succ j ih =>
      calc S.card ^ (j + 1) = S.card * S.card ^ j := by rw [pow_succ']
        _ ≤ S.card * (monSet dimS (mSeq j)).card := Nat.mul_le_mul_left _ ih
        _ ≤ (monSet dimS (D * mSeq j + C)).card := hstep_card (mSeq j)
        _ = (monSet dimS (mSeq (j + 1))).card := rfl
  have hmSeq_le : ∀ j : ℕ, mSeq j ≤ C * j * D ^ j := by
    intro j
    induction j with
    | zero => simp [mSeq]
    | succ j ih =>
      change D * mSeq j + C ≤ C * (j + 1) * D ^ (j + 1)
      have h1 : D * mSeq j ≤ C * j * D ^ (j + 1) := by
        calc D * mSeq j ≤ D * (C * j * D ^ j) := Nat.mul_le_mul_left D ih
          _ = C * j * D ^ (j + 1) := by rw [pow_succ]; ring
      have h2 : C ≤ C * D ^ (j + 1) :=
        Nat.le_mul_of_pos_right C (Nat.pow_pos hD_pos)
      calc D * mSeq j + C ≤ C * j * D ^ (j + 1) + C * D ^ (j + 1) := Nat.add_le_add h1 h2
        _ = C * (j + 1) * D ^ (j + 1) := by ring
  by_contra hgt
  push Not at hgt
  have hDpow_pos : (0 : ℝ) < ((D ^ dimS : ℕ) : ℝ) := by exact_mod_cast Nat.pow_pos hD_pos
  have hr_gt1 : (1 : ℝ) < (S.card : ℝ) / ((D ^ dimS : ℕ) : ℝ) := by
    rw [one_lt_div hDpow_pos]
    exact_mod_cast hgt
  set r : ℝ := (S.card : ℝ) / ((D ^ dimS : ℕ) : ℝ)
  have hbound_real : ∀ j : ℕ,
      1 ≤ ((C + 1 : ℝ) ^ dimS) * (((j + 1 : ℕ) : ℝ) ^ dimS / r ^ j) := by
    intro j
    have h1 : S.card ^ j ≤ ((C + 1) * (j + 1) * D ^ j) ^ dimS := by
      have hm1 : mSeq j + 1 ≤ (C + 1) * (j + 1) * D ^ j := by
        have hDj_ge1 : 1 ≤ D ^ j := Nat.one_le_pow j D hD_pos
        calc mSeq j + 1 ≤ C * j * D ^ j + 1 := Nat.add_le_add_right (hmSeq_le j) 1
          _ ≤ C * j * D ^ j + D ^ j := Nat.add_le_add_left hDj_ge1 _
          _ = (C * j + 1) * D ^ j := by ring
          _ ≤ (C + 1) * (j + 1) * D ^ j := by
              refine Nat.mul_le_mul_right _ ?_
              nlinarith
      exact (hpow_le j).trans ((card_monSet_le dimS (mSeq j)).trans (Nat.pow_le_pow_left hm1 dimS))
    have h2 : ((S.card : ℝ) ^ j) ≤
        ((C + 1 : ℝ) ^ dimS) * (((j + 1 : ℕ) : ℝ) ^ dimS) * (((D ^ dimS : ℕ) : ℝ) ^ j) := by
      have hcast : ((S.card ^ j : ℕ) : ℝ) ≤ ((((C + 1) * (j + 1) * D ^ j) ^ dimS : ℕ) : ℝ) := by
        exact_mod_cast h1
      have hrhs : ((((C + 1) * (j + 1) * D ^ j) ^ dimS : ℕ) : ℝ) =
          ((C + 1 : ℝ) ^ dimS) * (((j + 1 : ℕ) : ℝ) ^ dimS) * (((D ^ dimS : ℕ) : ℝ) ^ j) := by
        push_cast
        rw [mul_pow, mul_pow, ← pow_mul, ← pow_mul, mul_comm j dimS]
      simpa [hrhs] using hcast
    have hr_pos : 0 < r ^ j := pow_pos (lt_trans zero_lt_one hr_gt1) j
    have hdiv : r ^ j ≤ ((C + 1 : ℝ) ^ dimS) * (((j + 1 : ℕ) : ℝ) ^ dimS) := by
      have h3 : r ^ j = (S.card : ℝ) ^ j / ((D ^ dimS : ℕ) : ℝ) ^ j := by
        simp [r, div_pow]
      rw [h3, div_le_iff₀ (pow_pos hDpow_pos j)]
      exact h2
    rw [← mul_div_assoc, le_div_iff₀ hr_pos, one_mul]
    exact hdiv
  have htend : Filter.Tendsto (fun j : ℕ => ((j : ℝ) ^ dimS) / r ^ j) Filter.atTop (nhds 0) :=
    tendsto_pow_const_div_const_pow_of_one_lt dimS hr_gt1
  have htend_shift :
      Filter.Tendsto (fun j : ℕ => (((j + 1 : ℕ) : ℝ) ^ dimS) / r ^ (j + 1)) Filter.atTop (nhds 0) :=
    htend.comp (Filter.tendsto_add_atTop_nat 1)
  have htend_mul :
      Filter.Tendsto (fun j : ℕ => ((C + 1 : ℝ) ^ dimS * r) * ((((j + 1 : ℕ) : ℝ) ^ dimS) / r ^ (j + 1)))
        Filter.atTop (nhds 0) := by
    simpa using htend_shift.const_mul ((C + 1 : ℝ) ^ dimS * r)
  have hlt1 : ∀ᶠ j in Filter.atTop,
      ((C + 1 : ℝ) ^ dimS * r) * ((((j + 1 : ℕ) : ℝ) ^ dimS) / r ^ (j + 1)) < 1 :=
    htend_mul.eventually (gt_mem_nhds zero_lt_one)
  obtain ⟨j, hj⟩ := hlt1.exists
  have hge1 := hbound_real j
  have heq : ((C + 1 : ℝ) ^ dimS * r) * ((((j + 1 : ℕ) : ℝ) ^ dimS) / r ^ (j + 1)) =
      ((C + 1 : ℝ) ^ dimS) * (((j + 1 : ℕ) : ℝ) ^ dimS / r ^ j) := by
    have hr_ne : r ≠ 0 := (lt_trans zero_lt_one hr_gt1).ne'
    rw [pow_succ]
    field_simp [hr_ne]
  linarith

end AffineBezout

end IntegralMTBrauer
