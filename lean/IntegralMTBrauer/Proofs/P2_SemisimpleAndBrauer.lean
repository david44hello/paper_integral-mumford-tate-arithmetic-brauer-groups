-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import IntegralMTBrauer.Defs.GroupTheory

import Mathlib.RingTheory.Artinian.Module
import Mathlib.RingTheory.Jacobson.Semiprimary
import Mathlib.RingTheory.SimpleModule.Basic
import Mathlib.LinearAlgebra.Trace
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.Data.Fintype.Pigeonhole
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic

namespace IntegralMTBrauer

section SemisimpleAndBrauerHelpers

/-- `HasLift B G ℓ j x` means `x` is a `G`-invariant `ℓ^j`-torsion element admitting `G`-invariant
lifts of order dividing `ℓ^(j + m)` under multiplication by `ℓ^m` for every `m : ℕ`. -/
private def HasLift {B : Type*} (G : Type*) [AddCommGroup B] [Group G] [DistribMulAction G B]
    (ℓ j : ℕ) (x : B) : Prop :=
  (ℓ ^ j) • x = 0 ∧ (∀ g : G, g • x = x) ∧
  ∀ m : ℕ, ∃ y : B, (ℓ ^ (j + m)) • y = 0 ∧ (∀ g : G, g • y = y) ∧ (ℓ ^ m) • y = x

/-- A `G`-action distributing over addition preserves `ℕ`-scalar multiplication. -/
private lemma smul_nsmul_eq {B G : Type*} [AddCommGroup B] [Group G] [DistribMulAction G B]
    (g : G) (k : ℕ) (b : B) : g • (k • b) = k • (g • b) := by
  induction k with
  | zero => simp
  | succ k ih => rw [succ_nsmul, smul_add, ih, succ_nsmul]

end SemisimpleAndBrauerHelpers

@[expose] public section

/-- **Residual semisimplicity from nondegenerate regular trace Gram matrix** (§7.1):
If `A ≤ Mat_n(F_ℓ)` has an `F_ℓ`-basis `e : Fin r → A` with structure constants `c i j k`
(`e i * e j = ∑ k, c i j k • e k`) whose regular trace Gram matrix
`G i j = ∑ k, ∑ l, c i j k * c k l l` has nonzero determinant, then `A` is a semisimple ring
and `(ZMod ℓ)^n` is a semisimple `A`-module. -/
theorem semisimple_of_nondeg_trace_gram
    {n r ℓ : ℕ} [Fact ℓ.Prime]
    (A : Subalgebra (ZMod ℓ) (Matrix (Fin n) (Fin n) (ZMod ℓ)))
    (e : Module.Basis (Fin r) (ZMod ℓ) A)
    (c : Fin r → Fin r → Fin r → ZMod ℓ)
    (hmul : ∀ i j : Fin r, e i * e j = ∑ k : Fin r, c i j k • e k)
    (hdet : Matrix.det (fun i j : Fin r => ∑ k : Fin r, ∑ l : Fin r, c i j k * c k l l) ≠ 0) :
    IsSemisimpleRing A ∧ IsSemisimpleModule A (Fin n → ZMod ℓ) := by
  classical
  have : Module.Finite (ZMod ℓ) A := Module.Finite.of_basis e
  have : Finite A := Module.finite_of_finite (ZMod ℓ)
  have : IsArtinianRing A := isArtinian_of_finite (R := A) (M := A)
  -- Compute the regular trace of left multiplication `L_{e k}` in basis `e`
  have htrace_ek : ∀ k : Fin r,
      LinearMap.trace (ZMod ℓ) A (LinearMap.mul (ZMod ℓ) A (e k)) = ∑ l : Fin r, c k l l := by
    intro k
    rw [LinearMap.trace_eq_matrix_trace (ZMod ℓ) e, Matrix.trace]
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [Matrix.diag_apply, LinearMap.toMatrix_apply]
    change e.repr (e k * e l) l = c k l l
    rw [hmul k l, map_sum]
    simp only [map_smul, Module.Basis.repr_self, Finsupp.finsetSum_apply, Finsupp.smul_apply,
      Finsupp.single_apply, smul_eq_mul, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq',
      Finset.mem_univ, ↓reduceIte]
  let G : Matrix (Fin r) (Fin r) (ZMod ℓ) :=
    fun i j => ∑ k : Fin r, ∑ l : Fin r, c i j k * c k l l
  have htrace_prod : ∀ i j : Fin r,
      LinearMap.trace (ZMod ℓ) A (LinearMap.mul (ZMod ℓ) A (e i * e j)) = G i j := by
    intro i j
    rw [hmul i j, map_sum, map_sum]
    dsimp [G]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [map_smul, map_smul, smul_eq_mul, htrace_ek k, Finset.mul_sum]
  -- Show `Ring.jacobson A = ⊥`
  have hjac : Ring.jacobson A = ⊥ := by
    rw [eq_bot_iff]
    intro x hx
    change x = 0
    have htrace_zero : ∀ y : A,
        LinearMap.trace (ZMod ℓ) A (LinearMap.mul (ZMod ℓ) A (x * y)) = 0 := by
      intro y
      have hxy_mem : x * y ∈ Ring.jacobson A := Ideal.IsTwoSided.mul_mem_of_left y hx
      obtain ⟨m, hm⟩ := IsSemiprimaryRing.isNilpotent (R := A)
      have hxy_pow : (x * y) ^ m = 0 := by
        have hmem : (x * y) ^ m ∈ (Ring.jacobson A) ^ m := Ideal.pow_mem_pow hxy_mem m
        rw [hm] at hmem
        exact hmem
      have hlmul_nil : IsNilpotent (LinearMap.mul (ZMod ℓ) A (x * y)) := by
        refine ⟨m, ?_⟩
        change (Algebra.lmul (ZMod ℓ) A (x * y)) ^ m = 0
        rw [← map_pow (Algebra.lmul (ZMod ℓ) A), hxy_pow, map_zero]
      exact (LinearMap.isNilpotent_trace_of_isNilpotent hlmul_nil).eq_zero
    let a : Fin r → ZMod ℓ := fun i => e.repr x i
    have hmulVec0 : G.transpose.mulVec a = 0 := by
      funext j
      have h0 := htrace_zero (e j)
      have hx_repr : x = ∑ i : Fin r, a i • e i := (e.sum_repr x).symm
      rw [hx_repr, Finset.sum_mul, map_sum, map_sum] at h0
      have hsum_eq : ∑ i : Fin r,
          LinearMap.trace (ZMod ℓ) A (LinearMap.mul (ZMod ℓ) A ((a i • e i) * e j)) =
          G.transpose.mulVec a j := by
        rw [Matrix.mulVec, dotProduct]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [smul_mul_assoc, map_smul, map_smul, smul_eq_mul, htrace_prod i j,
          Matrix.transpose_apply, mul_comm]
      rw [← hsum_eq]
      exact h0
    have hdetT : Matrix.det G.transpose ≠ 0 := by
      rw [Matrix.det_transpose]
      exact hdet
    have ha0 : a = 0 := by
      have hunit : IsUnit G.transpose.det := isUnit_iff_ne_zero.mpr hdetT
      have hmul_inv := congrArg (G.transpose⁻¹.mulVec ·) hmulVec0
      rw [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ hunit, Matrix.one_mulVec,
        Matrix.mulVec_zero] at hmul_inv
      exact hmul_inv
    rw [← e.sum_repr x]
    refine Finset.sum_eq_zero fun i _ => ?_
    have hai : e.repr x i = 0 := congrFun ha0 i
    rw [hai, zero_smul]
  have hssA : IsSemisimpleRing A := IsArtinianRing.isSemisimpleRing_iff_jacobson.mpr hjac
  exact ⟨hssA, inferInstance⟩

/-- **König inverse-limit lemma for `ℓ`-primary Galois-invariant torsion** (§7.2):
If each `ℓ^a`-torsion layer `B[ℓ^a]` is finite and there is no nontrivial compatible `ℓ`-adic
Tate-module invariant sequence `c_j ∈ B[ℓ^j]^G` (`c_1 ≠ 0`, `ℓ • c_{j+1} = c_j`), then the
full `ℓ`-primary invariant group `B[ℓ^∞]^G` is finite. -/
theorem konig_inverse_limit_torsion
    {B G : Type*} [AddCommGroup B] [Group G] [DistribMulAction G B]
    {ℓ : ℕ} [Fact ℓ.Prime]
    (hfin : ∀ a : ℕ, 1 ≤ a → Finite { b : B // (ℓ ^ a) • b = 0 })
    (hno : ¬ ∃ c : ℕ → B, c 1 ≠ 0 ∧
      (∀ j : ℕ, 1 ≤ j → (ℓ ^ j) • c j = 0) ∧
      (∀ j : ℕ, 1 ≤ j → ∀ g : G, g • c j = c j) ∧
      (∀ j : ℕ, 1 ≤ j → ℓ • c (j + 1) = c j)) :
    Finite { b : B // (∃ a : ℕ, (ℓ ^ a) • b = 0) ∧ ∀ g : G, g • b = b } := by
  classical
  by_contra hinf
  -- Step 1: For every `k ≥ 1`, there exists an invariant element `x` of exact order `ℓ^k`
  have hexact : ∀ k : ℕ, 1 ≤ k →
      ∃ x : B, (ℓ ^ k) • x = 0 ∧ (ℓ ^ (k - 1)) • x ≠ 0 ∧ ∀ g : G, g • x = x := by
    intro k hk
    have hex_gt : ∃ b : B, (∃ a : ℕ, (ℓ ^ a) • b = 0) ∧ (∀ g : G, g • b = b) ∧ (ℓ ^ k) • b ≠ 0 := by
      by_contra hall
      push Not at hall
      apply hinf
      let ι : { b : B // (∃ a : ℕ, (ℓ ^ a) • b = 0) ∧ ∀ g : G, g • b = b } →
          { b : B // (ℓ ^ k) • b = 0 } := fun b => ⟨b.1, hall b.1 b.2.1 b.2.2⟩
      have hι_inj : Function.Injective ι := fun b₁ b₂ h =>
        Subtype.ext (congrArg (fun z : { b : B // (ℓ ^ k) • b = 0 } => z.1) h)
      have := hfin k hk
      exact Finite.of_injective ι hι_inj
    obtain ⟨b, ⟨a, ha⟩, hginv, hbk⟩ := hex_gt
    let m := Nat.find (⟨a, ha⟩ : ∃ r : ℕ, (ℓ ^ r) • b = 0)
    have hm0 : (ℓ ^ m) • b = 0 := Nat.find_spec (⟨a, ha⟩ : ∃ r : ℕ, (ℓ ^ r) • b = 0)
    have hmk : k < m := by
      by_contra hle
      have hmk_le : m ≤ k := Nat.le_of_not_lt hle
      apply hbk
      calc (ℓ ^ k) • b = (ℓ ^ (m + (k - m))) • b := by rw [Nat.add_sub_cancel' hmk_le]
        _ = (ℓ ^ (k - m)) • ((ℓ ^ m) • b) := by rw [pow_add, mul_nsmul]
        _ = (ℓ ^ (k - m)) • 0 := by rw [hm0]
        _ = 0 := smul_zero _
    have hm_min : (ℓ ^ (m - 1)) • b ≠ 0 :=
      Nat.find_min (⟨a, ha⟩ : ∃ r : ℕ, (ℓ ^ r) • b = 0) (by omega : m - 1 < m)
    refine ⟨(ℓ ^ (m - k)) • b, ?_, ?_, ?_⟩
    · rw [← mul_nsmul, ← pow_add, Nat.sub_add_cancel (le_of_lt hmk), hm0]
    · rw [← mul_nsmul, ← pow_add]
      have hexp : m - k + (k - 1) = m - 1 := by omega
      rw [hexp]
      exact hm_min
    · intro g
      rw [smul_nsmul_eq, hginv g]
  -- Step 2: Existence of `x₁ ≠ 0` with `HasLift ℓ 1 x₁`
  have hbase : ∃ x₁ : B, x₁ ≠ 0 ∧ HasLift G ℓ 1 x₁ := by
    choose bm hbm_zero hbm_ne hbm_inv using fun m : ℕ => hexact (1 + m) (by omega)
    let f : ℕ → { b : B // (ℓ ^ 1) • b = 0 } := fun m =>
      ⟨(ℓ ^ m) • bm m, by
        rw [← mul_nsmul, ← pow_add, add_comm]
        exact hbm_zero m⟩
    have : Finite { b : B // (ℓ ^ 1) • b = 0 } := hfin 1 le_rfl
    obtain ⟨z, hz_inf⟩ := Finite.exists_infinite_fiber f
    have hne : z.1 ≠ 0 := by
      obtain ⟨m, hm⟩ := hz_inf.nonempty
      have hzm : (ℓ ^ m) • bm m = z.1 := congrArg Subtype.val hm
      rw [← hzm]
      simpa using hbm_ne m
    refine ⟨z.1, hne, z.2, ?_, ?_⟩
    · obtain ⟨m, hm⟩ := hz_inf.nonempty
      have hzm : (ℓ ^ m) • bm m = z.1 := congrArg Subtype.val hm
      intro g
      rw [← hzm, smul_nsmul_eq, hbm_inv m g]
    · intro m₀
      have hex_ge : ∃ m : ℕ, m₀ ≤ m ∧ f m = z := by
        by_contra h
        push Not at h
        have hsub : f ⁻¹' {z} ⊆ Set.Iio m₀ := fun m hm => by
          by_contra hge
          exact h m (Nat.le_of_not_lt hge) hm
        exact (Set.infinite_coe_iff.mp hz_inf) ((Set.finite_Iio m₀).subset hsub)
      obtain ⟨m, hm_ge, hfm⟩ := hex_ge
      have hzm : (ℓ ^ m) • bm m = z.1 := congrArg Subtype.val hfm
      refine ⟨(ℓ ^ (m - m₀)) • bm m, ?_, ?_, ?_⟩
      · rw [← mul_nsmul, ← pow_add]
        have hexp : m - m₀ + (1 + m₀) = 1 + m := by omega
        rw [hexp]
        exact hbm_zero m
      · intro g
        rw [smul_nsmul_eq, hbm_inv m g]
      · rw [← mul_nsmul, ← pow_add, Nat.sub_add_cancel hm_ge, hzm]
  -- Step 3: Inductive lifting step `HasLift ℓ j x → ∃ x', HasLift ℓ (j + 1) x' ∧ ℓ • x' = x`
  have hstep : ∀ (j : ℕ), 1 ≤ j → ∀ x : B, HasLift G ℓ j x →
      ∃ x' : B, HasLift G ℓ (j + 1) x' ∧ ℓ • x' = x := by
    intro j hj x hx
    choose ym hym_zero hym_inv hym_lift using fun m : ℕ => hx.2.2 (1 + m)
    let f : ℕ → { b : B // (ℓ ^ (j + 1)) • b = 0 } := fun m =>
      ⟨(ℓ ^ m) • ym m, by
        rw [← mul_nsmul, ← pow_add]
        have hexp : m + (j + 1) = j + (1 + m) := by omega
        rw [hexp]
        exact hym_zero m⟩
    have : Finite { b : B // (ℓ ^ (j + 1)) • b = 0 } := hfin (j + 1) (by omega)
    obtain ⟨z, hz_inf⟩ := Finite.exists_infinite_fiber f
    obtain ⟨m₁, hm₁⟩ := hz_inf.nonempty
    have hzm₁ : (ℓ ^ m₁) • ym m₁ = z.1 := congrArg Subtype.val hm₁
    refine ⟨z.1, ⟨z.2, ?_, ?_⟩, ?_⟩
    · intro g
      rw [← hzm₁, smul_nsmul_eq, hym_inv m₁ g]
    · intro m₀
      have hex_ge : ∃ m : ℕ, m₀ ≤ m ∧ f m = z := by
        by_contra h
        push Not at h
        have hsub : f ⁻¹' {z} ⊆ Set.Iio m₀ := fun m hm => by
          by_contra hge
          exact h m (Nat.le_of_not_lt hge) hm
        exact (Set.infinite_coe_iff.mp hz_inf) ((Set.finite_Iio m₀).subset hsub)
      obtain ⟨m, hm_ge, hfm⟩ := hex_ge
      have hzm : (ℓ ^ m) • ym m = z.1 := congrArg Subtype.val hfm
      refine ⟨(ℓ ^ (m - m₀)) • ym m, ?_, ?_, ?_⟩
      · rw [← mul_nsmul, ← pow_add]
        have hexp : m - m₀ + (j + 1 + m₀) = j + (1 + m) := by omega
        rw [hexp]
        exact hym_zero m
      · intro g
        rw [smul_nsmul_eq, hym_inv m g]
      · rw [← mul_nsmul, ← pow_add, Nat.sub_add_cancel hm_ge, hzm]
    · rw [← hzm₁, ← mul_nsmul, ← pow_succ, add_comm m₁ 1]
      exact hym_lift m₁
  -- Step 4: Recursively build the compatible sequence `c : ℕ → B` and contradict `hno`
  obtain ⟨x₁, hx₁_ne, hx₁_lift⟩ := hbase
  let next : ∀ j : ℕ, { x : B // HasLift G ℓ (j + 1) x } → { x : B // HasLift G ℓ (j + 2) x } :=
    fun j x =>
      let h := hstep (j + 1) (Nat.succ_pos j) x.1 x.2
      ⟨h.choose, h.choose_spec.1⟩
  let seq : ∀ k : ℕ, { x : B // HasLift G ℓ (k + 1) x } :=
    Nat.rec ⟨x₁, hx₁_lift⟩ (fun k prev => next k prev)
  let c : ℕ → B := fun j =>
    match j with
    | 0 => 0
    | k + 1 => (seq k).1
  apply hno
  refine ⟨c, hx₁_ne, ?_, ?_, ?_⟩
  · intro j hj
    obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : j ≠ 0)
    exact (seq k).2.1
  · intro j hj g
    obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : j ≠ 0)
    exact (seq k).2.2.1 g
  · intro j hj
    obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : j ≠ 0)
    exact (hstep (k + 1) (Nat.succ_pos k) (seq k).1 (seq k).2).choose_spec.2

/-- **Finite `d`-torsion from finite prime torsion** (§7.2):
In an additive abelian group `A`, if `A[p]` is finite for every prime `p`, then `A[d]` is finite
for every positive integer `d > 0`. -/
theorem finite_d_torsion_of_prime_torsion
    {A : Type*} [AddCommGroup A]
    (hprime : ∀ p : ℕ, Nat.Prime p → Finite { x : A // p • x = 0 })
    {d : ℕ} (hd : 0 < d) :
    Finite { x : A // d • x = 0 } := by
  classical
  induction d using Nat.strong_induction_on with
  | _ d ih =>
    by_cases hd1 : d = 1
    · subst hd1
      have : Subsingleton { x : A // (1 : ℕ) • x = 0 } :=
        ⟨fun a b => Subtype.ext (by
          have ha : a.1 = 0 := by simpa using a.2
          have hb : b.1 = 0 := by simpa using b.2
          rw [ha, hb])⟩
      exact Finite.of_subsingleton
    · let p := d.minFac
      have hp : Nat.Prime p := Nat.minFac_prime hd1
      have hdvd : p ∣ d := Nat.minFac_dvd d
      let q := d / p
      have hdpq : p * q = d := Nat.mul_div_cancel' hdvd
      have hq_pos : 0 < q := Nat.div_pos (Nat.le_of_dvd hd hdvd) hp.pos
      have hq_lt : q < d := Nat.div_lt_self hd hp.one_lt
      have : Finite { y : A // q • y = 0 } := ih q hq_lt hq_pos
      have : Finite { z : A // p • z = 0 } := hprime p hp
      let f : { x : A // d • x = 0 } → { y : A // q • y = 0 } := fun x =>
        ⟨p • x.1, by rw [← mul_nsmul, hdpq, x.2]⟩
      have hfiber_fin : ∀ y : { y : A // q • y = 0 },
          Finite { x : { x : A // d • x = 0 } // f x = y } := by
        intro y
        by_cases hne : Nonempty { x : { x : A // d • x = 0 } // f x = y }
        · obtain ⟨x₀⟩ := hne
          let ι : { x : { x : A // d • x = 0 } // f x = y } → { z : A // p • z = 0 } := fun x =>
            ⟨x.1.1 - x₀.1.1, by
              rw [smul_sub]
              have hx : p • x.1.1 = y.1 := congrArg Subtype.val x.2
              have hx₀ : p • x₀.1.1 = y.1 := congrArg Subtype.val x₀.2
              rw [hx, hx₀, sub_self]⟩
          have hι_inj : Function.Injective ι := fun x₁ x₂ h => by
            apply Subtype.ext
            apply Subtype.ext
            exact sub_left_injective (congrArg Subtype.val h)
          exact Finite.of_injective ι hι_inj
        · have : IsEmpty { x : { x : A // d • x = 0 } // f x = y } := not_nonempty_iff.mp hne
          exact Finite.of_subsingleton
      exact Finite.of_equiv _ (Equiv.sigmaFiberEquiv f)

end

end IntegralMTBrauer
