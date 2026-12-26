-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import IntegralMTBrauer.Defs.GroupTheory
public import IntegralMTBrauer.Proofs.P2_CongruenceAndCounting

import Mathlib.Algebra.Polynomial.AlgebraMap
import Mathlib.Algebra.Polynomial.RingDivision
import Mathlib.Algebra.Polynomial.Eval.Defs
import Mathlib.Data.Rat.Defs
import Mathlib.Data.ZMod.Basic
import Mathlib.RingTheory.Coprime.Basic
import Mathlib.Tactic

namespace IntegralMTBrauer

section FrobSplitAndCommHelpers

/-- Pairwise coprime polynomials over `ℚ` on a nonempty finite set have a Bézout partition of
unity `∑ j ∈ s, A j * (s.erase j).prod Q = 1`. -/
private lemma exists_bezout_partition_of_unity
    (s : Finset ℤ) (hs : s.Nonempty) (Q : ℤ → Polynomial ℚ)
    (hcop : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → IsCoprime (Q i) (Q j)) :
    ∃ A : ℤ → Polynomial ℚ,
      s.sum (fun j => A j * (s.erase j).prod Q) = 1 := by
  classical
  induction s using Finset.induction_on with
  | empty => exact (Finset.not_nonempty_empty hs).elim
  | @insert a s ha ih =>
    by_cases hs_ne : s.Nonempty
    · have hcop_s : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → IsCoprime (Q i) (Q j) :=
        fun i hi j hj hij =>
          hcop i (Finset.mem_insert_of_mem hi) j (Finset.mem_insert_of_mem hj) hij
      obtain ⟨A₀, hA₀⟩ := ih hs_ne hcop_s
      have hcop_prod : IsCoprime (Q a) (s.prod Q) :=
        IsCoprime.prod_right fun j hj =>
          hcop a (Finset.mem_insert_self _ _) j (Finset.mem_insert_of_mem hj) (fun h => ha (h ▸ hj))
      obtain ⟨u, v, huv⟩ := hcop_prod
      refine ⟨fun j => if j = a then v else u * A₀ j, ?_⟩
      rw [Finset.sum_insert ha]
      simp only [↓reduceIte, Finset.erase_insert ha]
      have hrest : s.sum (fun j => (if j = a then v else u * A₀ j) *
          ((insert a s).erase j).prod Q) = u * Q a := by
        have hterm : ∀ j ∈ s,
            (if j = a then v else u * A₀ j) * ((insert a s).erase j).prod Q =
              (u * Q a) * (A₀ j * (s.erase j).prod Q) := by
          intro j hj
          have hja : j ≠ a := fun h => ha (h ▸ hj)
          simp only [hja, ↓reduceIte]
          have herase : (insert a s).erase j = insert a (s.erase j) :=
            Finset.erase_insert_of_ne hja.symm
          have ha_not : a ∉ s.erase j := fun h => ha (Finset.mem_of_mem_erase h)
          rw [herase, Finset.prod_insert ha_not]
          ring
        rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum, hA₀, mul_one]
      rw [hrest, add_comm]
      exact huv
    · have hs_emp : s = ∅ := Finset.not_nonempty_iff_eq_empty.mp hs_ne
      subst hs_emp
      refine ⟨fun _ => 1, ?_⟩
      simp

/-- Clearing denominators of a single polynomial `p : Polynomial ℚ` by a positive integer `c`
divisible by all coefficient denominators of `p`. -/
private lemma exists_int_poly_of_dvd_den
    (p : Polynomial ℚ) (c : ℕ) (hdvd : ∀ m ∈ p.support, (p.coeff m).den ∣ c) :
    ∃ q : Polynomial ℤ, q.map (Int.castRingHom ℚ) = Polynomial.C (c : ℚ) * p := by
  classical
  let f : ℕ → ℤ := fun m =>
    if m ∈ p.support then (p.coeff m).num * ((c / (p.coeff m).den : ℕ) : ℤ) else 0
  let q : Polynomial ℤ := ∑ m ∈ p.support, Polynomial.monomial m (f m)
  refine ⟨q, ?_⟩
  ext m
  rw [Polynomial.coeff_map, Polynomial.coeff_C_mul]
  dsimp [q]
  rw [Polynomial.finsetSum_coeff]
  simp only [Polynomial.coeff_monomial]
  rw [Finset.sum_ite_eq']
  by_cases hm : m ∈ p.support
  · simp only [hm, ↓reduceIte, f, Int.cast_mul, Int.cast_natCast]
    have hden_pos : (0 : ℚ) < ((p.coeff m).den : ℚ) := by
      exact_mod_cast (p.coeff m).den_pos
    have hmul_div : ((c / (p.coeff m).den : ℕ) : ℚ) * ((p.coeff m).den : ℚ) = (c : ℚ) := by
      exact_mod_cast Nat.div_mul_cancel (hdvd m hm)
    have hnum_div : ((p.coeff m).num : ℚ) = p.coeff m * ((p.coeff m).den : ℚ) := by
      have h := Rat.num_div_den (p.coeff m)
      field_simp [ne_of_gt hden_pos] at h ⊢
      linarith
    calc ((p.coeff m).num : ℚ) * ((c / (p.coeff m).den : ℕ) : ℚ)
        = (p.coeff m * ((p.coeff m).den : ℚ)) * ((c / (p.coeff m).den : ℕ) : ℚ) := by rw [hnum_div]
      _ = p.coeff m * (((c / (p.coeff m).den : ℕ) : ℚ) * ((p.coeff m).den : ℚ)) := by ring
      _ = p.coeff m * (c : ℚ) := by rw [hmul_div]
      _ = (c : ℚ) * p.coeff m := mul_comm _ _
  · have h0 : p.coeff m = 0 := Polynomial.notMem_support_iff.mp hm
    simp [hm, h0]

/-- If `S ≤ V` is invariant under `T : V →ₗ[R] V`, then `S` is invariant under `Polynomial.aeval T p`
for every polynomial `p : Polynomial R`. -/
private lemma aeval_mem_of_invariant
    {R V : Type*} [CommRing R] [AddCommGroup V] [Module R V]
    (T : V →ₗ[R] V) (S : Submodule R V) (hS : ∀ v ∈ S, T v ∈ S)
    (p : Polynomial R) : ∀ v ∈ S, Polynomial.aeval T p v ∈ S := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq =>
    intro v hv
    rw [map_add, LinearMap.add_apply]
    exact S.add_mem (hp v hv) (hq v hv)
  | monomial n a =>
    intro v hv
    rw [Polynomial.aeval_monomial, Algebra.algebraMap_eq_smul_one]
    have hpow : ∀ k : ℕ, ∀ w ∈ S, (T ^ k) w ∈ S := by
      intro k
      induction k with
      | zero => intro w hw; exact hw
      | succ k ih =>
        intro w hw
        rw [pow_succ']
        exact hS _ (ih w hw)
    change (a • (1 : Module.End R V) * T ^ n) v ∈ S
    rw [smul_mul_assoc, one_mul, LinearMap.smul_apply]
    exact S.smul_mem a (hpow n v hv)

end FrobSplitAndCommHelpers

@[expose] public section

/-- **Frobenius weight splitting via cleared-denominator Bézout projectors** (Proposition 5.2):
Given pairwise coprime integer polynomials `P j` over `ℚ` indexed by `weights : Finset ℤ` and a
positive integer `badFactor` (recording bad reduction primes such as residue cardinality `Q` and
other denominators), there exists `c_D > 0` divisible by `badFactor` such that for every prime
`ℓ ∤ c_D`, every `T`-invariant submodule `S` killed by `∏_{j ∈ weights} (P j mod ℓ)(T)` splits
into a sum of `S`-components killed by the individual factors `(P j mod ℓ)(T)`. -/
theorem frob_weight_splitting_of_bezout
    (weights : Finset ℤ)
    (P : ℤ → Polynomial ℤ)
    (hcop : ∀ i ∈ weights, ∀ j ∈ weights, i ≠ j →
      IsCoprime ((P i).map (Int.castRingHom ℚ)) ((P j).map (Int.castRingHom ℚ)))
    (badFactor : ℕ) (hbad : 0 < badFactor) :
    ∃ c_D : ℕ, 0 < c_D ∧ badFactor ∣ c_D ∧
      ∀ (ℓ : ℕ) [Fact ℓ.Prime], ¬ (ℓ ∣ c_D) →
        ∀ {V : Type*} [AddCommGroup V] [Module (ZMod ℓ) V]
          (T : V →ₗ[ZMod ℓ] V) (S : Submodule (ZMod ℓ) V),
          (∀ v ∈ S, T v ∈ S) →
          (∀ v ∈ S,
            Polynomial.aeval T
              (weights.prod (fun j => (P j).map (Int.castRingHom (ZMod ℓ)))) v = 0) →
          ∀ v ∈ S,
            ∃ comp : ℤ → V,
              (∀ j ∈ weights, comp j ∈ S ∧
                Polynomial.aeval T ((P j).map (Int.castRingHom (ZMod ℓ))) (comp j) = 0) ∧
              v = weights.sum comp := by
  classical
  by_cases hne : weights.Nonempty
  · let Q : ℤ → Polynomial ℚ := fun j => (P j).map (Int.castRingHom ℚ)
    obtain ⟨A, hA⟩ := exists_bezout_partition_of_unity weights hne Q hcop
    -- Clear denominators of all `A j` (`j ∈ weights`) by a single positive integer `c₀`
    let c₀ : ℕ := weights.prod (fun j => (A j).support.prod (fun m => ((A j).coeff m).den))
    have hc₀_pos : 0 < c₀ :=
      Finset.prod_pos fun j _ => Finset.prod_pos fun m _ => ((A j).coeff m).den_pos
    have hdvd_den : ∀ j ∈ weights, ∀ m ∈ (A j).support, ((A j).coeff m).den ∣ c₀ := by
      intro j hj m hm
      have h1 : ((A j).coeff m).den ∣ (A j).support.prod (fun k => ((A j).coeff k).den) :=
        Finset.dvd_prod_of_mem _ hm
      have h2 : (A j).support.prod (fun k => ((A j).coeff k).den) ∣ c₀ :=
        Finset.dvd_prod_of_mem (fun i => (A i).support.prod (fun k => ((A i).coeff k).den)) hj
      exact dvd_trans h1 h2
    have hexB : ∀ j ∈ weights, ∃ B : Polynomial ℤ,
        B.map (Int.castRingHom ℚ) = Polynomial.C (c₀ : ℚ) * A j :=
      fun j hj => exists_int_poly_of_dvd_den (A j) c₀ (hdvd_den j hj)
    choose Bfun hBfun using hexB
    let B : ℤ → Polynomial ℤ := fun j => if hj : j ∈ weights then Bfun j hj else 0
    have hB_map : ∀ j ∈ weights, (B j).map (Int.castRingHom ℚ) = Polynomial.C (c₀ : ℚ) * A j := by
      intro j hj
      dsimp [B]
      split_ifs
      exact hBfun j hj
    -- Exact integer polynomial identity `∑ j ∈ weights, B j * (weights.erase j).prod P = C c₀`
    have hint_id : weights.sum (fun j => B j * (weights.erase j).prod P) = Polynomial.C (c₀ : ℤ) := by
      apply Polynomial.map_injective (Int.castRingHom ℚ) (Int.cast_injective)
      rw [Polynomial.map_sum, Polynomial.map_C]
      have hterm : ∀ j ∈ weights,
          (B j * (weights.erase j).prod P).map (Int.castRingHom ℚ) =
            Polynomial.C (c₀ : ℚ) * (A j * (weights.erase j).prod Q) := by
        intro j hj
        rw [Polynomial.map_mul, Polynomial.map_prod, hB_map j hj, mul_assoc]
      rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum, hA, mul_one]
      simp
    refine ⟨c₀ * badFactor, Nat.mul_pos hc₀_pos hbad, dvd_mul_left badFactor c₀, ?_⟩
    intro ℓ _ hndvd V _ _ T S hSinv hprod v hv
    have hndvd_c₀ : ¬ (ℓ ∣ c₀) := fun h => hndvd (dvd_mul_of_dvd_left h badFactor)
    have hc₀_ne : (c₀ : ZMod ℓ) ≠ 0 := by
      intro h0
      exact hndvd_c₀ ((ZMod.natCast_eq_zero_iff c₀ ℓ).mp h0)
    let Pmod : ℤ → Polynomial (ZMod ℓ) := fun j => (P j).map (Int.castRingHom (ZMod ℓ))
    let Bmod : ℤ → Polynomial (ZMod ℓ) := fun j => (B j).map (Int.castRingHom (ZMod ℓ))
    -- Reduced identity over `ZMod ℓ`
    have hmod_id : weights.sum (fun j => Bmod j * (weights.erase j).prod Pmod) =
        Polynomial.C (c₀ : ZMod ℓ) := by
      have h := congrArg (Polynomial.map (Int.castRingHom (ZMod ℓ))) hint_id
      simpa [Pmod, Bmod, Polynomial.map_sum, Polynomial.map_mul, Polynomial.map_prod] using h
    let comp : ℤ → V := fun j =>
      ((c₀ : ZMod ℓ)⁻¹) • Polynomial.aeval T (Bmod j * (weights.erase j).prod Pmod) v
    refine ⟨comp, ?_, ?_⟩
    · intro j hj
      constructor
      · exact S.smul_mem _ (aeval_mem_of_invariant T S hSinv _ v hv)
      · dsimp [comp]
        rw [map_smul]
        have hkill : Polynomial.aeval T (Pmod j)
            (Polynomial.aeval T (Bmod j * (weights.erase j).prod Pmod) v) = 0 := by
          have hcomp : Polynomial.aeval T (Pmod j)
              (Polynomial.aeval T (Bmod j * (weights.erase j).prod Pmod) v) =
              Polynomial.aeval T (Bmod j * (Pmod j * (weights.erase j).prod Pmod)) v := by
            change (Polynomial.aeval T (Pmod j) *
              Polynomial.aeval T (Bmod j * (weights.erase j).prod Pmod)) v = _
            rw [← map_mul]
            congr 2
            ring
          rw [hcomp, Finset.mul_prod_erase weights Pmod hj, map_mul]
          change Polynomial.aeval T (Bmod j) (Polynomial.aeval T (weights.prod Pmod) v) = 0
          rw [hprod v hv, map_zero]
        rw [hkill, smul_zero]
    · dsimp [comp]
      rw [← Finset.smul_sum]
      have hsum : weights.sum (fun j => Polynomial.aeval T (Bmod j * (weights.erase j).prod Pmod) v) =
          (c₀ : ZMod ℓ) • v := by
        have h1 : weights.sum (fun j => Polynomial.aeval T (Bmod j * (weights.erase j).prod Pmod) v) =
            Polynomial.aeval T (weights.sum (fun j => Bmod j * (weights.erase j).prod Pmod)) v := by
          rw [map_sum, LinearMap.sum_apply]
        rw [h1, hmod_id, Polynomial.aeval_C, Algebra.algebraMap_eq_smul_one]
        rfl
      rw [hsum, inv_smul_smul₀ hc₀_ne]
  · -- Empty `weights`: `weights.prod = 1`, so `hprod` gives `v = 0`
    have hemp : weights = ∅ := Finset.not_nonempty_iff_eq_empty.mp hne
    subst hemp
    refine ⟨badFactor, hbad, dvd_refl badFactor, ?_⟩
    intro ℓ _ _ V _ _ T S _ hprod v hv
    refine ⟨fun _ => 0, fun j hj => (Finset.notMem_empty j hj).elim, ?_⟩
    have hv0 := hprod v hv
    simp only [Finset.prod_empty, map_one] at hv0
    change v = 0 at hv0
    simpa using hv0

/-- **Commutator expansion of unipotent `ℓ`-th powers in `GL_n(ℤ_ℓ)`** (§6.3):
For prime `ℓ > 2n` and `H, G ∈ GL_n(ℤ_ℓ)` with `(padicReductionHom G) ^ ℓ = 1`,
`H * G^ℓ * H⁻¹ * (G^ℓ)⁻¹ = 1 + ℓ • Z_first` where `Z_first mod ℓ = Ad(red H)(truncLog (red G)) - truncLog (red G)`. -/
theorem padic_commutator_unipotent_pow_log
    {n ℓ : ℕ} [Fact ℓ.Prime] (hℓ : 2 * n < ℓ)
    (H G : Matrix.GeneralLinearGroup (Fin n) ℤ_[ℓ])
    (hu : (padicReductionHom G) ^ ℓ = 1) :
    ∃ Z_first : Matrix (Fin n) (Fin n) ℤ_[ℓ],
      (H * G ^ ℓ * H⁻¹ * (G ^ ℓ)⁻¹).val = 1 + (ℓ : ℤ_[ℓ]) • Z_first ∧
      Z_first.map PadicInt.toZMod =
        (padicReductionHom H).val * truncLog (padicReductionHom G).val *
          (padicReductionHom H)⁻¹.val - truncLog (padicReductionHom G).val := by
  obtain ⟨Zhat, W, hZhat_map, hGpow⟩ := padic_unipotent_pow_log hℓ G hu
  let M : Matrix (Fin n) (Fin n) ℤ_[ℓ] :=
    H.val * Zhat * H.inv - Zhat + (ℓ : ℤ_[ℓ]) • (H.val * W * H.inv - W)
  let Z_first : Matrix (Fin n) (Fin n) ℤ_[ℓ] := M * (G ^ ℓ)⁻¹.val
  refine ⟨Z_first, ?_, ?_⟩
  · -- Part 1: exact algebraic identity `(H * G^ℓ * H⁻¹ * (G^ℓ)⁻¹).val = 1 + ℓ • Z_first`
    have hGpow_val : (G ^ ℓ).val = G.val ^ ℓ := by simp
    have hdiff : H.val * (G ^ ℓ).val * H.inv - (G ^ ℓ).val = (ℓ : ℤ_[ℓ]) • M := by
      rw [hGpow_val, hGpow]
      have hconj : H.val * (1 + (ℓ : ℤ_[ℓ]) • Zhat + ((ℓ : ℤ_[ℓ]) ^ 2) • W) * H.inv =
          1 + (ℓ : ℤ_[ℓ]) • (H.val * Zhat * H.inv) +
            ((ℓ : ℤ_[ℓ]) ^ 2) • (H.val * W * H.inv) := by
        rw [Matrix.mul_add, Matrix.mul_add, Matrix.add_mul, Matrix.add_mul, Matrix.mul_one,
          H.val_inv, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_smul, Matrix.smul_mul]
      rw [hconj]
      dsimp [M]
      rw [smul_add, smul_sub, smul_smul, sq, smul_sub]
      abel
    have hcomm_sub : (H * G ^ ℓ * H⁻¹ * (G ^ ℓ)⁻¹).val - 1 =
        (H.val * (G ^ ℓ).val * H.inv - (G ^ ℓ).val) * (G ^ ℓ)⁻¹.val := by
      have hval : (H * G ^ ℓ * H⁻¹ * (G ^ ℓ)⁻¹).val =
          H.val * (G ^ ℓ).val * H.inv * (G ^ ℓ)⁻¹.val := rfl
      have hinv : (G ^ ℓ).val * (G ^ ℓ)⁻¹.val = 1 := (G ^ ℓ).val_inv
      rw [hval, Matrix.sub_mul, hinv]
    have hcomm_eq : (H * G ^ ℓ * H⁻¹ * (G ^ ℓ)⁻¹).val - 1 = (ℓ : ℤ_[ℓ]) • Z_first := by
      rw [hcomm_sub, hdiff, Matrix.smul_mul]
    exact eq_add_of_sub_eq' hcomm_eq
  · -- Part 2: reduction modulo `ℓ`
    have hGpow_inv_mod : ((G ^ ℓ)⁻¹.val).map PadicInt.toZMod = 1 := by
      have h1 : padicReductionHom ((G ^ ℓ)⁻¹) = 1 := by
        rw [map_inv, map_pow, hu, inv_one]
      have h2 := congrArg Units.val h1
      exact h2
    have hH_val : H.val.map PadicInt.toZMod = (padicReductionHom H).val := rfl
    have hH_inv : (H⁻¹).val.map PadicInt.toZMod = (padicReductionHom H)⁻¹.val := rfl
    have hℓ_zero : PadicInt.toZMod (ℓ : ℤ_[ℓ]) = 0 := by
      rw [map_natCast, ZMod.natCast_self]
    change (M * (G ^ ℓ)⁻¹.val).map PadicInt.toZMod = _
    rw [Matrix.map_mul, hGpow_inv_mod, Matrix.mul_one]
    dsimp [M]
    rw [Matrix.map_add _ (map_add _), Matrix.map_sub _ (map_sub _), Matrix.map_mul, Matrix.map_mul,
      hH_val, hH_inv, hZhat_map]
    have hsmul0 : (((ℓ : ℤ_[ℓ]) • (H.val * W * (H⁻¹).val - W)).map PadicInt.toZMod) = 0 := by
      ext i j
      simp only [Matrix.map_apply, Matrix.smul_apply, smul_eq_mul, map_mul, hℓ_zero, zero_mul,
        Matrix.zero_apply]
    rw [hsmul0, add_zero]

end

end IntegralMTBrauer
