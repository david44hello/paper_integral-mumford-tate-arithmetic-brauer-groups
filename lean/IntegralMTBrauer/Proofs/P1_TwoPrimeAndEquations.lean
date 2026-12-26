-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import IntegralMTBrauer.Defs.GroupTheory
public import IntegralMTBrauer.Defs.MixedTransport
public import IntegralMTBrauer.Defs.ResidualEquations
public import IntegralMTBrauer.Defs.IntegralMTAndBrauer
public import IntegralMTBrauer.Proofs.P1_RadiusAndMixed
public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Mathlib.Data.Nat.Log
public import Mathlib.RingTheory.Ideal.Span

@[expose] public section

namespace IntegralMTBrauer.Proofs

open IntegralMTBrauer

/-! ## Section 5 Opening: Surjection Pushforward Preserves Hot States -/

/-- Section 5 ("Arrows on subquotients"): for any surjective wire homomorphism `f : G ↠ G'`,
the pushforward `f_! (hot G)` equals `hot G'`, proved purely from conservation of size,
cardinality additivity, upper bounds by `hot`, and strict monotonicity of `size`. -/
theorem wire_pushforward_hot (W : WireOrderSystem) {G G' : W.Obj}
    (f : W.Hom G G') (hf : W.IsSurj f) :
    W.pushforward f (W.hot G) = W.hot G' := by
  have hcard := W.logCard_surj f hf
  have hcons := W.size_conservation f hf (W.hot G)
  have hker_le : W.size (W.kerState f (W.hot G)) ≤ W.logCard (W.kerObj f) := by
    rw [← W.size_hot (W.kerObj f)]
    exact W.size_mono (W.le_hot _)
  have hpf_le : W.size (W.pushforward f (W.hot G)) ≤ W.logCard G' := by
    rw [← W.size_hot G']
    exact W.size_mono (W.le_hot _)
  have hhot_G : W.size (W.hot G) = W.logCard G := W.size_hot G
  have hpf_eq : W.size (W.pushforward f (W.hot G)) = W.size (W.hot G') := by
    rw [W.size_hot G']
    linarith
  exact W.eq_of_le_of_size_eq (W.le_hot _) hpf_eq

/-! ## Section 5.1: Lemma 5.1 (Two-Prime Rational Subspace Stability) -/

/-- Helper: if `m : ℤ` is nonzero, then `2 ^ (c + Nat.log 2 m.natAbs + 1)` does not divide
`((2 ^ c * m : ℤ) : ℤ_[2])` in `ℤ_[2]`. -/
private theorem padic2_not_dvd_mul_pow (c : ℕ) (m : ℤ) (hm : m ≠ 0) :
    ¬ ((2 : ℤ_[2]) ^ (c + Nat.log 2 m.natAbs + 1) ∣ (((2 : ℤ) ^ c * m : ℤ) : ℤ_[2])) := by
  set k := c + Nat.log 2 m.natAbs + 1
  intro hdvd
  -- Map the divisibility via `PadicInt.toZModPow k : ℤ_[2] →+* ZMod (2 ^ k)`.
  have hzero : PadicInt.toZModPow k ((((2 : ℤ) ^ c * m : ℤ) : ℤ_[2])) = 0 := by
    obtain ⟨q, hq⟩ := hdvd
    rw [hq, map_mul, map_pow]
    have h2 : (PadicInt.toZModPow k (2 : ℤ_[2])) ^ k = 0 := by
      have : PadicInt.toZModPow k (2 : ℤ_[2]) = ((2 : ℕ) : ZMod (2 ^ k)) := by
        simp [map_ofNat]
      rw [this, ← Nat.cast_pow, ZMod.natCast_self]
    rw [h2, zero_mul]
  have hcast : PadicInt.toZModPow k ((((2 : ℤ) ^ c * m : ℤ) : ℤ_[2])) =
      (((2 : ℤ) ^ c * m : ℤ) : ZMod (2 ^ k)) := by
    rw [map_intCast]
  rw [hcast, ZMod.intCast_zmod_eq_zero_iff_dvd] at hzero
  have hnat_dvd : 2 ^ k ∣ 2 ^ c * m.natAbs := by
    have h1 : ((2 ^ k : ℕ) : ℤ) ∣ (2 : ℤ) ^ c * m := hzero
    have h2 : (2 ^ k : ℕ) ∣ ((2 : ℤ) ^ c * m).natAbs := Int.natCast_dvd.mp h1
    simpa [Int.natAbs_mul, Int.natAbs_pow] using h2
  have hmul_dvd : 2 ^ c * 2 ^ (Nat.log 2 m.natAbs + 1) ∣ 2 ^ c * m.natAbs := by
    have hk_eq : 2 ^ k = 2 ^ c * 2 ^ (Nat.log 2 m.natAbs + 1) := by
      simp only [k, Nat.pow_add, mul_assoc]
    rwa [← hk_eq]
  have hm_dvd : 2 ^ (Nat.log 2 m.natAbs + 1) ∣ m.natAbs :=
    (Nat.mul_dvd_mul_iff_left (pow_pos (by norm_num : 0 < 2) c)).mp hmul_dvd
  have hm_pos : 0 < m.natAbs := Int.natAbs_pos.mpr hm
  have hle : 2 ^ (Nat.log 2 m.natAbs + 1) ≤ m.natAbs := Nat.le_of_dvd hm_pos hm_dvd
  have hlt : m.natAbs < 2 ^ (Nat.log 2 m.natAbs + 1) :=
    Nat.lt_pow_succ_log_self (by norm_num : 1 < 2) m.natAbs
  omega

/-- **Lemma 5.1** (Two-prime rational subspace stability inside a fixed kernel). -/
theorem lem_5_1_stable_kernel_proof
    {n : ℕ} (inp : StableKernelInput n) :
    ∃ L₀ : ℕ, ∀ (ℓ : ℕ), Nat.Prime ℓ → L₀ ≤ ℓ →
      ∀ (Δ : Submodule (ZMod ℓ) (Fin n → ZMod ℓ)),
        inp.IsGaloisStable ℓ Δ →
        (∀ w ∈ Δ, evalLinearMod ℓ inp.lam w = 0) →
        ∀ w ∈ Δ, w ∈ saturatedReduction (rowSpaceAnnihilator inp.rowSpace) ℓ := by
  classical
  by_contra hno
  push_neg at hno
  -- Build an unbounded sequence of failing primes `ℓSeq m ≥ m + 3` and subspaces `ΔSeq m`.
  have hex : ∀ m : ℕ, ∃ (ℓ : ℕ) (Δ : Submodule (ZMod ℓ) (Fin n → ZMod ℓ)),
      Nat.Prime ℓ ∧ m + 3 ≤ ℓ ∧ inp.IsGaloisStable ℓ Δ ∧
      (∀ w ∈ Δ, evalLinearMod ℓ inp.lam w = 0) ∧
      ¬ (∀ w ∈ Δ, w ∈ saturatedReduction (rowSpaceAnnihilator inp.rowSpace) ℓ) := by
    intro m
    obtain ⟨ℓ, hℓp, hℓge, Δ, hst, hlam, w, hw, hwnot⟩ := hno (m + 3)
    exact ⟨ℓ, Δ, hℓp, hℓge, hst, hlam, fun hall => hwnot (hall w hw)⟩
  let ℓSeq : ℕ → ℕ := fun m => Classical.choose (hex m)
  let ΔSeq : ∀ m, Submodule (ZMod (ℓSeq m)) (Fin n → ZMod (ℓSeq m)) :=
    fun m => Classical.choose (Classical.choose_spec (hex m))
  have hspec : ∀ m, Nat.Prime (ℓSeq m) ∧ m + 3 ≤ ℓSeq m ∧ inp.IsGaloisStable (ℓSeq m) (ΔSeq m) ∧
      (∀ w ∈ ΔSeq m, evalLinearMod (ℓSeq m) inp.lam w = 0) ∧
      ¬ (∀ w ∈ ΔSeq m, w ∈ saturatedReduction (rowSpaceAnnihilator inp.rowSpace) (ℓSeq m)) :=
    fun m => Classical.choose_spec (Classical.choose_spec (hex m))
  obtain ⟨d, ε_gap, sub, vSeq, hd1, hdn, hε_pos, _, hsub_tendsto, hv_not_mem, hp_subpower,
      htransport⟩ :=
    inp.hContainer_and_transport ℓSeq ΔSeq
      (fun m => (hspec m).1)
      (fun M => ⟨M, fun m hm => by have := (hspec m).2.1; omega⟩)
      (fun m => (hspec m).2.2.1)
      (fun m => (hspec m).2.2.2.1)
      (fun m => (hspec m).2.2.2.2)
  have hn_pos : 0 < n := lt_of_lt_of_le (by omega : 0 < d) hdn
  have hn_r_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn_pos
  -- Choose `ν` and `τ` obeying Section 5.1's exact inequalities.
  have hBw_pos : 0 < inp.B_res + (inp.weight : ℝ) / 2 := by
    have hw0 : (0 : ℝ) ≤ (inp.weight : ℝ) / 2 := by positivity
    linarith [inp.hB_res]
  let ν : ℝ := min 1 (ε_gap / (4 * (inp.B_res + (inp.weight : ℝ) / 2)))
  have hν_pos : 0 < ν := lt_min zero_lt_one (by positivity)
  have hν_bound : ν * (inp.B_res + (inp.weight : ℝ) / 2) < ε_gap / 2 := by
    have h1 : ν ≤ ε_gap / (4 * (inp.B_res + (inp.weight : ℝ) / 2)) := min_le_right _ _
    have h2 : ν * (inp.B_res + (inp.weight : ℝ) / 2) ≤ ε_gap / 4 := by
      calc ν * (inp.B_res + (inp.weight : ℝ) / 2)
          ≤ (ε_gap / (4 * (inp.B_res + (inp.weight : ℝ) / 2))) *
              (inp.B_res + (inp.weight : ℝ) / 2) :=
            mul_le_mul_of_nonneg_right h1 hBw_pos.le
        _ = ε_gap / 4 := by
            rw [div_mul_eq_mul_div, mul_comm ε_gap, ← div_mul_eq_mul_div,
                div_mul_cancel_right₀ hBw_pos.ne']
            ring
    linarith
  let τ : ℝ := 1 / (8 * (n : ℝ) ^ 2)
  have hτ_pos : 0 < τ := by positivity
  have hτ_bound : τ * (4 * (n : ℝ) ^ 2) < 1 := by
    have h4 : τ * (4 * (n : ℝ) ^ 2) = 1 / 2 := by
      simp only [τ]; field_simp [hn_r_pos.ne']; ring
    linarith
  -- Uniform subpower cutoff `R_sub` across the finite basis `Fin inp.numBasis` with exponent `δ_sub = ν * τ / 4`.
  let δ_sub : ℝ := ν * τ / 4
  have hδ_sub_pos : 0 < δ_sub := by positivity
  have hR_each : ∀ i : Fin inp.numBasis, ∃ r₁ : ℕ, ∀ r : ℕ, r₁ ≤ r →
      ((inp.pBasis i (vSeq r)).natAbs : ℝ) ≤ (ℓSeq (sub r) : ℝ) ^ δ_sub :=
    fun i => hp_subpower i δ_sub hδ_sub_pos
  let R_sub : ℕ := Finset.univ.sup (fun i : Fin inp.numBasis => Classical.choose (hR_each i))
  have hR_sub : ∀ r : ℕ, R_sub ≤ r → ∀ i : Fin inp.numBasis,
      ((inp.pBasis i (vSeq r)).natAbs : ℝ) ≤ (ℓSeq (sub r) : ℝ) ^ δ_sub := by
    intro r hr i
    have hle_i : Classical.choose (hR_each i) ≤ R_sub :=
      Finset.le_sup (f := fun j : Fin inp.numBasis => Classical.choose (hR_each j)) (Finset.mem_univ i)
    exact Classical.choose_spec (hR_each i) r (le_trans hle_i hr)
  -- Choose `L_big` so large that for `ℓ ≥ L_big`:
  -- (1) `ℓ ≥ 3`,
  -- (2) `c + 2 < (3 / 4) * ν * τ * logb 2 ℓ` (giving `t < s`),
  -- (3) `degE ≤ (ℓ^ν)^{1/4}` and `2 ≤ ℓ^ν` (giving packet mass bound).
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  let A_exp : ℝ := max (2 : ℝ) ((2 * (inp.degE : ℝ)) ^ (4 : ℕ))
  have hA_pos : 0 < A_exp := lt_of_lt_of_le (by norm_num) (le_max_left _ _)
  let M_mass : ℝ := A_exp ^ (1 / ν)
  let M_ts : ℝ := (2 : ℝ) ^ (4 * ((inp.dyadicDenomExp : ℝ) + 2) / (ν * τ))
  let L_big : ℕ := max 3 (max (Nat.ceil M_mass + 1) (Nat.ceil M_ts + 1))
  obtain ⟨r₀, hr₀⟩ := hsub_tendsto L_big
  let r := max R_sub r₀
  have hr_sub : R_sub ≤ r := le_max_left _ _
  have hr_big : L_big ≤ ℓSeq (sub r) := hr₀ r (le_max_right _ _)
  set ℓ := ℓSeq (sub r)
  have hℓ_prime : Nat.Prime ℓ := (hspec (sub r)).1
  have hℓ_ge3 : 3 ≤ ℓ := le_trans (le_max_left _ _) hr_big
  have hℓ_pos : (0 : ℝ) < (ℓ : ℝ) := by exact_mod_cast hℓ_prime.pos
  have hℓ_gt1 : (1 : ℝ) < (ℓ : ℝ) := by exact_mod_cast hℓ_prime.one_lt
  -- Shallow dyadic displacement at index `r`.
  obtain ⟨i₀, hi₀_ne⟩ := inp.hpBasis_sep (vSeq r) (hv_not_mem r)
  obtain ⟨b, hb_span⟩ := inp.hSpan_dyadic i₀ (vSeq r)
  set m_val := (inp.pBasis i₀ (vSeq r)).natAbs
  have hm_pos : 0 < m_val := Int.natAbs_pos.mpr hi₀_ne
  set M_val := inp.dyadicDenomExp + Nat.log 2 m_val
  have hnot_all_dvd : ∃ j : Fin inp.numGamma,
      ¬ ((2 : ℤ_[2]) ^ (M_val + 1) ∣ inp.gammaRow j (vSeq r)) := by
    by_contra hall
    push_neg at hall
    have hsum_dvd : (2 : ℤ_[2]) ^ (M_val + 1) ∣
        Finset.univ.sum (fun j : Fin inp.numGamma => b j * inp.gammaRow j (vSeq r)) := by
      refine Finset.dvd_sum (fun j _ => dvd_mul_of_dvd_right (hall j) (b j))
    rw [← hb_span] at hsum_dvd
    exact padic2_not_dvd_mul_pow inp.dyadicDenomExp (inp.pBasis i₀ (vSeq r)) hi₀_ne hsum_dvd
  obtain ⟨j₀, hj₀_not_dvd⟩ := hnot_all_dvd
  -- Let `t` be the least `k` with `2^(k+1) ∤ gammaRow j₀ (vSeq r)`.
  have hex_t : ∃ k : ℕ, ¬ ((2 : ℤ_[2]) ^ (k + 1) ∣ inp.gammaRow j₀ (vSeq r)) :=
    ⟨M_val, hj₀_not_dvd⟩
  let t : ℕ := Nat.find hex_t
  have ht_le : t ≤ M_val := Nat.find_min' hex_t hj₀_not_dvd
  have ht_not_succ : ¬ ((2 : ℤ_[2]) ^ (t + 1) ∣ inp.gammaRow j₀ (vSeq r)) :=
    Nat.find_spec hex_t
  have ht_dvd : (2 : ℤ_[2]) ^ t ∣ inp.gammaRow j₀ (vSeq r) := by
    cases ht_eq : t with
    | zero => simp
    | succ k =>
      have hk_lt : k < t := by omega
      have hmin := Nat.find_min hex_t hk_lt
      push_neg at hmin
      exact hmin
  -- Set `s = ⌊τ * logb 2 (ℓ^ν)⌋` and prove `t < s`, `Coprime (2^s) ℓ`, and packet mass bound.
  let s : ℕ := Nat.floor (τ * Real.logb 2 ((ℓ : ℝ) ^ ν))
  have hlogb_pow : Real.logb 2 ((ℓ : ℝ) ^ ν) = ν * Real.logb 2 (ℓ : ℝ) := by
    simp only [Real.logb, Real.log_rpow hℓ_pos, mul_div_assoc]
  have hℓ_ge_Mts : M_ts ≤ (ℓ : ℝ) := by
    have h1 : Nat.ceil M_ts + 1 ≤ ℓ := le_trans (le_max_right _ _) (le_trans (le_max_right _ _) hr_big)
    have h2 : M_ts ≤ (Nat.ceil M_ts : ℝ) := Nat.le_ceil M_ts
    have h3 : ((Nat.ceil M_ts : ℝ)) ≤ (ℓ : ℝ) := by exact_mod_cast (by omega : Nat.ceil M_ts ≤ ℓ)
    linarith
  have hlogb_big : 4 * ((inp.dyadicDenomExp : ℝ) + 2) / (ν * τ) ≤ Real.logb 2 (ℓ : ℝ) := by
    have h1 : Real.logb 2 M_ts ≤ Real.logb 2 (ℓ : ℝ) :=
      Real.logb_le_logb_of_le (by norm_num) (Real.rpow_pos_of_pos (by norm_num) _) hℓ_ge_Mts
    have h2 : Real.logb 2 M_ts = 4 * ((inp.dyadicDenomExp : ℝ) + 2) / (ν * τ) := by
      simp only [M_ts, Real.logb_rpow (by norm_num : (0 : ℝ) < 2) (by norm_num : (2 : ℝ) ≠ 1)]
    rwa [h2] at h1
  have hnatlog_le : (Nat.log 2 m_val : ℝ) ≤ δ_sub * Real.logb 2 (ℓ : ℝ) := by
    have hpow_le : (2 : ℝ) ^ (Nat.log 2 m_val) ≤ (m_val : ℝ) := by
      exact_mod_cast Nat.pow_log_le_self 2 hm_pos.ne'
    have hm_le : (m_val : ℝ) ≤ (ℓ : ℝ) ^ δ_sub := hR_sub r hr_sub i₀
    have hlog1 : (Nat.log 2 m_val : ℝ) ≤ Real.logb 2 (m_val : ℝ) := by
      have := Real.logb_le_logb_of_le (b := 2) (by norm_num)
        (by positivity : (0 : ℝ) < (2 : ℝ) ^ (Nat.log 2 m_val)) hpow_le
      simpa [Real.logb_pow, Real.logb_self_eq_one (by norm_num : (1 : ℝ) < 2)] using this
    have hlog2 : Real.logb 2 (m_val : ℝ) ≤ Real.logb 2 ((ℓ : ℝ) ^ δ_sub) :=
      Real.logb_le_logb_of_le (by norm_num) (by exact_mod_cast hm_pos) hm_le
    have hlog3 : Real.logb 2 ((ℓ : ℝ) ^ δ_sub) = δ_sub * Real.logb 2 (ℓ : ℝ) := by
      simp only [Real.logb, Real.log_rpow hℓ_pos, mul_div_assoc]
    linarith
  have ht_lt_s : t < s := by
    have ht_real : (t : ℝ) ≤ (inp.dyadicDenomExp : ℝ) + δ_sub * Real.logb 2 (ℓ : ℝ) := by
      have : (t : ℝ) ≤ (inp.dyadicDenomExp : ℝ) + (Nat.log 2 m_val : ℝ) := by exact_mod_cast ht_le
      linarith
    have hmul_big : (inp.dyadicDenomExp : ℝ) + 2 ≤ (ν * τ / 4) * Real.logb 2 (ℓ : ℝ) := by
      have := mul_le_mul_of_nonneg_left hlogb_big (by positivity : 0 ≤ ν * τ / 4)
      have heq : (ν * τ / 4) * (4 * ((inp.dyadicDenomExp : ℝ) + 2) / (ν * τ)) =
          (inp.dyadicDenomExp : ℝ) + 2 := by
        field_simp [hν_pos.ne', hτ_pos.ne']
      linarith
    have hfloor_gt : τ * Real.logb 2 ((ℓ : ℝ) ^ ν) - 1 < (s : ℝ) :=
      Nat.sub_one_lt_floor _
    have hcomp : (t : ℝ) < (s : ℝ) := by
      rw [hlogb_pow] at hfloor_gt
      simp only [δ_sub] at ht_real
      linarith
    exact_mod_cast hcomp
  have hcop : Nat.Coprime (2 ^ s) ℓ := by
    have h2ne : 2 ≠ ℓ := by omega
    exact ((Nat.coprime_primes Nat.prime_two hℓ_prime).mpr h2ne).pow_left s
  -- Packet mass bound: `(⌈ℓ^ν⌉)^{-3/8} ≤ 2^{-s n^2} / degE`.
  have hmass :
      ((Nat.ceil ((ℓ : ℝ) ^ ν) : ℝ) ^ (-(1 : ℝ) / 2 + 1 / 8)) ≤
        ((2 : ℝ) ^ (-(s * n ^ 2 : ℤ))) / (inp.degE : ℝ) := by
    have hℓ_ge_Mmass : M_mass ≤ (ℓ : ℝ) := by
      have h1 : Nat.ceil M_mass + 1 ≤ ℓ := le_trans (le_max_left _ _) (le_trans (le_max_right _ _) hr_big)
      have h2 : M_mass ≤ (Nat.ceil M_mass : ℝ) := Nat.le_ceil M_mass
      have h3 : (Nat.ceil M_mass : ℝ) ≤ (ℓ : ℝ) := by exact_mod_cast (by omega : Nat.ceil M_mass ≤ ℓ)
      linarith
    have hℓν_ge_A : A_exp ≤ (ℓ : ℝ) ^ ν := by
      have h1 := Real.rpow_le_rpow (Real.rpow_nonneg hA_pos.le _) hℓ_ge_Mmass hν_pos.le
      rw [← Real.rpow_mul hA_pos.le, one_div_mul_cancel hν_pos.ne', Real.rpow_one] at h1
      exact h1
    have hℓν_pos : 0 < (ℓ : ℝ) ^ ν := Real.rpow_pos_of_pos hℓ_pos ν
    have hℓν_ge1 : 1 ≤ (ℓ : ℝ) ^ ν := by
      have : (2 : ℝ) ≤ A_exp := le_max_left _ _
      linarith
    have hdeg_le : (inp.degE : ℝ) ≤ ((ℓ : ℝ) ^ ν) ^ ((1 : ℝ) / 4) := by
      have h1 : (2 * (inp.degE : ℝ)) ^ (4 : ℕ) ≤ (ℓ : ℝ) ^ ν :=
        le_trans (le_max_right _ _) hℓν_ge_A
      have h2 : ((2 * (inp.degE : ℝ)) ^ (4 : ℝ)) ^ ((1 : ℝ) / 4) ≤ ((ℓ : ℝ) ^ ν) ^ ((1 : ℝ) / 4) := by
        apply Real.rpow_le_rpow (by positivity)
        · simpa [Real.rpow_natCast] using h1
        · norm_num
      rw [← Real.rpow_mul (by positivity)] at h2
      norm_num at h2
      have hdeg_pos : (0 : ℝ) < (inp.degE : ℝ) := Nat.cast_pos.mpr inp.hdegE
      linarith
    have hsn2_le : ((s * n ^ 2 : ℕ) : ℝ) ≤ ((1 : ℝ) / 8) * Real.logb 2 ((ℓ : ℝ) ^ ν) := by
      have hs_le : (s : ℝ) ≤ τ * Real.logb 2 ((ℓ : ℝ) ^ ν) :=
        Nat.floor_le (mul_nonneg hτ_pos.le (Real.logb_nonneg (by norm_num) hℓν_ge1))
      have hmul := mul_le_mul_of_nonneg_right hs_le (by positivity : (0 : ℝ) ≤ (n : ℝ) ^ 2)
      have hcoef : τ * Real.logb 2 ((ℓ : ℝ) ^ ν) * (n : ℝ) ^ 2 =
          ((1 : ℝ) / 8) * Real.logb 2 ((ℓ : ℝ) ^ ν) := by
        simp only [τ]; field_simp [hn_r_pos.ne']
      push_cast
      linarith
    have h2pow_ge : ((ℓ : ℝ) ^ ν) ^ (-(1 : ℝ) / 8) ≤ (2 : ℝ) ^ (-(s * n ^ 2 : ℤ)) := by
      rw [show (-(s * n ^ 2 : ℤ) : ℤ) = -((s * n ^ 2 : ℕ) : ℤ) by push_cast; rfl]
      rw [zpow_neg, zpow_natCast, ← Real.rpow_natCast]
      rw [neg_div, Real.rpow_neg hℓν_pos.le]
      rw [inv_le_inv₀ (Real.rpow_pos_of_pos hℓν_pos _) (Real.rpow_pos_of_pos (by norm_num) _)]
      have hrew' : ((ℓ : ℝ) ^ ν) ^ ((1 : ℝ) / 8) =
          (2 : ℝ) ^ (Real.logb 2 ((ℓ : ℝ) ^ ν) * ((1 : ℝ) / 8)) := by
        rw [Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2),
            Real.rpow_logb (by norm_num) (by norm_num) hℓν_pos]
      rw [hrew', mul_comm (Real.logb 2 _)]
      exact Real.rpow_le_rpow_of_exponent_le (by norm_num) hsn2_le
    have hceil_ge : (ℓ : ℝ) ^ ν ≤ (Nat.ceil ((ℓ : ℝ) ^ ν) : ℝ) := Nat.le_ceil _
    have hceil_rpow :
        ((Nat.ceil ((ℓ : ℝ) ^ ν) : ℝ) ^ (-(1 : ℝ) / 2 + 1 / 8)) ≤
          ((ℓ : ℝ) ^ ν) ^ (-(3 : ℝ) / 8) := by
      have hexp : (-(1 : ℝ) / 2 + 1 / 8) = -((3 : ℝ) / 8) := by norm_num
      have hexp2 : (-(3 : ℝ) / 8) = -((3 : ℝ) / 8) := by norm_num
      rw [hexp, hexp2, Real.rpow_neg (by linarith), Real.rpow_neg hℓν_pos.le]
      exact inv_anti₀ (Real.rpow_pos_of_pos hℓν_pos _)
        (Real.rpow_le_rpow hℓν_pos.le hceil_ge (by norm_num))
    have hsplit : ((ℓ : ℝ) ^ ν) ^ (-(3 : ℝ) / 8) =
        ((ℓ : ℝ) ^ ν) ^ (-(1 : ℝ) / 8) / ((ℓ : ℝ) ^ ν) ^ ((1 : ℝ) / 4) := by
      rw [← Real.rpow_sub hℓν_pos]
      congr 1; norm_num
    have hdeg_pos : (0 : ℝ) < (inp.degE : ℝ) := Nat.cast_pos.mpr inp.hdegE
    calc ((Nat.ceil ((ℓ : ℝ) ^ ν) : ℝ) ^ (-(1 : ℝ) / 2 + 1 / 8))
        ≤ ((ℓ : ℝ) ^ ν) ^ (-(3 : ℝ) / 8) := hceil_rpow
      _ = ((ℓ : ℝ) ^ ν) ^ (-(1 : ℝ) / 8) / ((ℓ : ℝ) ^ ν) ^ ((1 : ℝ) / 4) := hsplit
      _ ≤ (2 : ℝ) ^ (-(s * n ^ 2 : ℤ)) / (inp.degE : ℝ) := by
          exact div_le_div₀ (by positivity) h2pow_ge hdeg_pos hdeg_le
  -- Invoke `htransport` and then call Theorem 4.3 (`thm_4_3_simultaneous_residues_proof`)!
  obtain ⟨mt, AmodΔ, AUmodΔ, qR, D', q, incl_qR, incl_D', c_ref, q_AU, i_bar, qR_to_AU,
      r_tr, lam_bar, f₁, hq_surj, hincl_qR, hincl_D', hqAU_surj, hf₁_surj,
      hlog_qR, hlog_D', hlog_B1, hadd, _hν_eq, _hk_bind, hcomm_ref1, hcomm_ref2, hhot_AU,
      hcomm_tr1, hcomm_tr2⟩ :=
    htransport r t s ν τ j₀ hν_pos hν_bound hτ_pos hτ_bound ht_lt_s hcop hmass ht_dvd ht_not_succ
  obtain ⟨_, σ₁, σ₂, heq_res1, heq_res2, hcol, hrow⟩ := thm_4_3_simultaneous_residues_proof mt
  -- Step 1: Reference packet — prove `hot qR ≤ (X₁ / Δ)_{qR}`, so `size((X₁ / Δ)_{qR}) = 2 d τ`.
  have hJ_arrow : mt.W.Arrow (mt.W.prodHom (fun k => mt.colHom (c_ref k)))
      (mt.W.prodState (fun k => mt.markerState (c_ref k))) (mt.limState₁ σ₁) :=
    mt.W.arrow_prod _ _ _ (fun k => (hcol (c_ref k)).1)
  have hcomp_arrow : mt.W.Arrow (mt.W.compHom q (mt.W.prodHom (fun k => mt.colHom (c_ref k))))
      (mt.W.prodState (fun k => mt.markerState (c_ref k))) (mt.W.pushforward q (mt.limState₁ σ₁)) :=
    mt.W.arrow_comp hJ_arrow (mt.W.arrow_pushforward_proj q hq_surj (mt.limState₁ σ₁))
  rw [hcomm_ref1] at hcomp_arrow
  have hibar_arrow : mt.W.Arrow i_bar (mt.W.hot AUmodΔ) (mt.W.pushforward q (mt.limState₁ σ₁)) := by
    rw [← hhot_AU]
    exact mt.W.arrow_quot_descend q_AU hqAU_surj i_bar _ _ hcomp_arrow
  have hqR_to_Amod : mt.W.Arrow incl_qR (mt.W.hot qR) (mt.W.pushforward q (mt.limState₁ σ₁)) := by
    rw [← hcomm_ref2]
    exact mt.W.arrow_comp (mt.W.arrow_to_hot qR_to_AU (mt.W.hot qR)) hibar_arrow
  have hhot_le_ref :
      mt.W.le (mt.W.hot qR) (mt.W.restrict incl_qR (mt.W.pushforward q (mt.limState₁ σ₁))) := by
    have hid : mt.W.Arrow (mt.W.idHom qR) (mt.W.hot qR)
        (mt.W.restrict incl_qR (mt.W.pushforward q (mt.limState₁ σ₁))) := by
      rw [mt.W.arrow_restrict_iff incl_qR hincl_qR, mt.W.compHom_id]
      exact hqR_to_Amod
    exact mt.W.le_of_arrow_id hid
  have hsize_ref :
      mt.W.size (mt.W.restrict incl_qR (mt.W.pushforward q (mt.limState₁ σ₁))) =
        2 * (d : ℝ) * τ := by
    have h1 := mt.W.size_mono hhot_le_ref
    have h2 := mt.W.size_mono (mt.W.le_hot (mt.W.restrict incl_qR (mt.W.pushforward q (mt.limState₁ σ₁))))
    rw [mt.W.size_hot qR, hlog_qR] at h1 h2
    linarith
  -- Step 2: By Theorem 4.3 simultaneous residue equalities + split additivity,
  -- `size((X₂ / Δ)_{D'}) = 2 d τ = logCard D'`, so `(X₂ / Δ)_{D'} = hot D'`.
  have hsize_tr :
      mt.W.size (mt.W.restrict incl_D' (mt.W.pushforward q (mt.limState₂ σ₂))) =
        mt.W.size (mt.W.hot D') := by
    have ⟨hadd1, hadd2⟩ := hadd σ₁ σ₂
    rw [mt.W.size_hot D', hlog_D']
    linarith [heq_res1, heq_res2, hsize_ref]
  have htr_hot :
      mt.W.restrict incl_D' (mt.W.pushforward q (mt.limState₂ σ₂)) = mt.W.hot D' :=
    mt.W.eq_of_le_of_size_eq (mt.W.le_hot _) hsize_tr
  -- Step 3: Translated packet — `f₁ : hot D' → cold B₁`, contradicting `wire_pushforward_hot`!
  obtain ⟨_, hrow_tr, hcold_B1⟩ := hrow r_tr
  rw [hcomm_tr1] at hrow_tr
  have hlam_bar : mt.W.Arrow lam_bar (mt.W.pushforward q (mt.limState₂ σ₂)) (mt.rowState r_tr) :=
    mt.W.arrow_quot_descend q hq_surj lam_bar _ _ hrow_tr
  have hf1_comp :
      mt.W.Arrow (mt.W.compHom lam_bar incl_D')
        (mt.W.restrict incl_D' (mt.W.pushforward q (mt.limState₂ σ₂))) (mt.rowState r_tr) :=
    mt.W.arrow_comp (mt.W.arrow_restrict_incl incl_D' hincl_D' _) hlam_bar
  rw [hcomm_tr2, htr_hot] at hf1_comp
  have hf1_arrow : mt.W.Arrow f₁ (mt.W.hot D') (mt.W.cold (mt.LowSub r_tr)) := by
    rw [← hcold_B1]
    exact (mt.W.arrow_restrict_iff (mt.lowIncl r_tr) (mt.hlowIncl r_tr) f₁ _ _).mpr hf1_comp
  have hhot_le_cold :
      mt.W.le (mt.W.hot (mt.LowSub r_tr)) (mt.W.cold (mt.LowSub r_tr)) := by
    rw [← wire_pushforward_hot mt.W f₁ hf₁_surj]
    exact (mt.W.arrow_iff_pushforward_le f₁ hf₁_surj _ _).mp hf1_arrow
  have hsize_contra := mt.W.size_mono hhot_le_cold
  rw [mt.W.size_hot, mt.W.size_cold, hlog_B1] at hsize_contra
  linarith

/-! ## Section 5.2: Frobenius Bézout Weight-Splitting and Proposition 5.2 -/

/-- Pure Mathlib Chinese Remainder / Bézout splitting over `ℚ[T]` with cleared integer
denominator `c_D > 0`: for any finite set `W` of pairwise coprime polynomials `F_j ∈ ℚ[T]`,
there exist `c_D > 0` and polynomials `e_j ∈ ℚ[T]` congruent to `δ_{ij} mod F_i` such that
every coefficient of `c_D * e_j` is an integer. -/
theorem frob_bezout_split (W : Finset ℤ) (F : ℤ → Polynomial ℚ)
    (hcop : ∀ i ∈ W, ∀ j ∈ W, i ≠ j → IsCoprime (F i) (F j)) :
    ∃ c_D : ℕ, 0 < c_D ∧
      ∀ j ∈ W, ∃ e : Polynomial ℚ,
        (∀ i ∈ W,
          (if i = j then (1 : Polynomial ℚ) else 0) - e ∈ Ideal.span {F i}) ∧
        ∀ k : ℕ, ∃ z : ℤ, (c_D : ℚ) * e.coeff k = z := by
  classical
  have hex_e : ∀ j : ℤ, j ∈ W →
      ∃ e : Polynomial ℚ,
        ∀ i ∈ W, (if i = j then (1 : Polynomial ℚ) else 0) - e ∈ Ideal.span {F i} := by
    intro j hj
    have hcop_prod : IsCoprime (F j) ((W.erase j).prod F) := by
      refine IsCoprime.prod_right (fun i hi => ?_)
      have hi_mem := Finset.mem_of_mem_erase hi
      have hne : j ≠ i := (Finset.mem_erase.mp hi).1.symm
      exact hcop j hj i hi_mem hne
    obtain ⟨u, v, huv⟩ := hcop_prod
    refine ⟨v * (W.erase j).prod F, fun i hi => ?_⟩
    by_cases hij : i = j
    · subst hij
      simp only [↓reduceIte]
      have hsub : 1 - v * (W.erase i).prod F = u * F i := by
        linear_combination -huv
      rw [hsub]
      exact Ideal.mem_span_singleton.mpr (dvd_mul_left (F i) u)
    · simp only [hij, ↓reduceIte, zero_sub]
      have hi_er : i ∈ W.erase j := Finset.mem_erase.mpr ⟨hij, hi⟩
      have hdvd : F i ∣ (W.erase j).prod F := Finset.dvd_prod_of_mem F hi_er
      exact Ideal.mem_span_singleton.mpr (dvd_neg.mpr (dvd_mul_of_dvd_right hdvd v))
  let eOf : ℤ → Polynomial ℚ := fun j =>
    if hj : j ∈ W then Classical.choose (hex_e j hj) else 0
  let c_D : ℕ := W.prod (fun j => (eOf j).support.prod (fun k => ((eOf j).coeff k).den))
  have hc_pos : 0 < c_D := by
    refine Finset.prod_pos (fun j _ => Finset.prod_pos (fun k _ => Rat.den_pos _))
  refine ⟨c_D, hc_pos, fun j hj => ⟨eOf j, ?_, ?_⟩⟩
  · simpa [eOf, hj] using Classical.choose_spec (hex_e j hj)
  · intro k
    by_cases hk : k ∈ (eOf j).support
    · have hdvd1 : ((eOf j).coeff k).den ∣ (eOf j).support.prod (fun k' => ((eOf j).coeff k').den) :=
        Finset.dvd_prod_of_mem _ hk
      have hdvd2 : (eOf j).support.prod (fun k' => ((eOf j).coeff k').den) ∣ c_D :=
        Finset.dvd_prod_of_mem _ hj
      obtain ⟨q, hq⟩ := hdvd1.trans hdvd2
      refine ⟨(q : ℤ) * ((eOf j).coeff k).num, ?_⟩
      set r := (eOf j).coeff k
      have hden_ne : (r.den : ℚ) ≠ 0 := by exact_mod_cast (Rat.den_pos r).ne'
      have hrat : r = (r.num : ℚ) / (r.den : ℚ) := (Rat.num_div_den r).symm
      calc (c_D : ℚ) * r
          = ((r.den * q : ℕ) : ℚ) * ((r.num : ℚ) / (r.den : ℚ)) := by rw [hq, ← hrat]
        _ = (r.den : ℚ) * (q : ℚ) * ((r.num : ℚ) / (r.den : ℚ)) := by push_cast; rfl
        _ = (q : ℚ) * (r.num : ℚ) := by field_simp [hden_ne]
        _ = (((q : ℤ) * r.num : ℤ) : ℚ) := by push_cast; rfl
    · have hzero : (eOf j).coeff k = 0 := Polynomial.notMem_support_iff.mp hk
      exact ⟨0, by simp [hzero]⟩

/-- `ResidualMatrixRelations H D` as a `ZMod ℓ`-submodule of `MvPolynomial (MatInvVar n) (ZMod ℓ)`. -/
def residualMatrixRelationsSubmodule {n ℓ : ℕ}
    (H : Subgroup (Matrix.GeneralLinearGroup (Fin n) (ZMod ℓ)))
    (D : ℕ) : Submodule (ZMod ℓ) (MvPolynomial (MatInvVar n) (ZMod ℓ)) where
  carrier := ResidualMatrixRelations H D
  add_mem' := fun {a b} ha hb => ⟨(MvPolynomial.totalDegree_add a b).trans (max_le ha.1 hb.1),
    fun g hg => by
      have h1 := ha.2 g hg
      have h2 := hb.2 g hg
      simp only [evalGL, evalMatInv] at h1 h2 ⊢
      rw [map_add, h1, h2, add_zero]⟩
  zero_mem' := ⟨by simp, fun _ _ => by simp [evalGL, evalMatInv]⟩
  smul_mem' := fun c a ha => by
    have hsm : c • a = MvPolynomial.C c * a := Algebra.smul_def c a
    rw [hsm]
    refine ⟨?_, fun g hg => ?_⟩
    · calc (MvPolynomial.C c * a).totalDegree
          ≤ (MvPolynomial.C c).totalDegree + a.totalDegree := MvPolynomial.totalDegree_mul _ _
        _ = 0 + a.totalDegree := by rw [MvPolynomial.totalDegree_C]
        _ = a.totalDegree := zero_add _
        _ ≤ D := ha.1
    · have h1 := ha.2 g hg
      simp only [evalGL, evalMatInv] at h1 ⊢
      rw [map_mul, h1, mul_zero]

/-- Pure-Mathlib helper: if integer polynomials `P_i` (`i ∈ weights`) are pairwise coprime
over `ℚ`, there exists a positive integer `c_cop` such that for every prime `ℓ ∤ c_cop`,
the reductions `P_i mod ℓ` remain pairwise coprime in `(ZMod ℓ)[X]`. -/
private theorem pairwise_coprime_mod_of_rat
    (weights : Finset ℤ) (P : ℤ → Polynomial ℤ)
    (hcop : ∀ i ∈ weights, ∀ j ∈ weights, i ≠ j →
      IsCoprime ((P i).map (Int.castRingHom ℚ)) ((P j).map (Int.castRingHom ℚ))) :
    ∃ c_cop : ℕ, 0 < c_cop ∧
      ∀ (ℓ : ℕ) [Fact ℓ.Prime], ¬ (ℓ ∣ c_cop) →
        ∀ a ∈ weights, ∀ b ∈ weights, a ≠ b →
          IsCoprime ((P a).map (Int.castRingHom (ZMod ℓ)))
            ((P b).map (Int.castRingHom (ZMod ℓ))) := by
  classical
  have hpair : ∀ a b : ℤ, a ∈ weights → b ∈ weights → a ≠ b →
      ∃ c : ℕ, 0 < c ∧ ∃ U V : Polynomial ℤ,
        U * P a + V * P b = Polynomial.C (c : ℤ) := by
    intro a b ha hb hne
    obtain ⟨u, v, huv⟩ := hcop a ha b hb hne
    let c : ℕ := (u.support.prod (fun k => (u.coeff k).den)) *
      (v.support.prod (fun k => (v.coeff k).den))
    have hc_pos : 0 < c := Nat.mul_pos
      (Finset.prod_pos (fun k _ => Rat.den_pos _))
      (Finset.prod_pos (fun k _ => Rat.den_pos _))
    have hclear : ∀ (q : Polynomial ℚ) (m : ℕ),
        (∀ k ∈ q.support, (q.coeff k).den ∣ m) →
        ∃ Q : Polynomial ℤ, Q.map (Int.castRingHom ℚ) = Polynomial.C (m : ℚ) * q := by
      intro q m hm
      let Q : Polynomial ℤ :=
        q.support.sum (fun k => Polynomial.monomial k
          ((q.coeff k).num * ((m / (q.coeff k).den : ℕ) : ℤ)))
      refine ⟨Q, ?_⟩
      ext k
      simp only [Q, Polynomial.map_sum, Polynomial.map_monomial, Polynomial.finset_sum_coeff,
        Polynomial.coeff_monomial, Polynomial.coeff_C_mul, eq_intCast]
      by_cases hk : k ∈ q.support
      · rw [Finset.sum_eq_single k]
        · simp only [↓reduceIte, Int.cast_mul, Int.cast_natCast]
          have hdvd := hm k hk
          have hden_ne : ((q.coeff k).den : ℚ) ≠ 0 := by exact_mod_cast (Rat.den_pos _).ne'
          have hdiv : ((m / (q.coeff k).den : ℕ) : ℚ) * ((q.coeff k).den : ℚ) = (m : ℚ) := by
            exact_mod_cast Nat.div_mul_cancel hdvd
          have hrat : q.coeff k = ((q.coeff k).num : ℚ) / ((q.coeff k).den : ℚ) :=
            (Rat.num_div_den _).symm
          conv_rhs => rw [hrat]
          field_simp [hden_ne]
          linear_combination ((q.coeff k).num : ℚ) * hdiv
        · intro j _ hjk; simp [hjk]
        · intro h; exact (h hk).elim
      · have hq0 : q.coeff k = 0 := Polynomial.notMem_support_iff.mp hk
        rw [hq0, mul_zero]
        refine Finset.sum_eq_zero (fun j hj => ?_)
        have hjk : j ≠ k := fun h => hk (h ▸ hj)
        simp [hjk]
    obtain ⟨U, hU⟩ := hclear u c (fun k hk =>
      (Finset.dvd_prod_of_mem (fun k => (u.coeff k).den) hk).trans (dvd_mul_right _ _))
    obtain ⟨V, hV⟩ := hclear v c (fun k hk =>
      (Finset.dvd_prod_of_mem (fun k => (v.coeff k).den) hk).trans (dvd_mul_left _ _))
    refine ⟨c, hc_pos, U, V, ?_⟩
    have hmap_eq : (U * P a + V * P b).map (Int.castRingHom ℚ) =
        (Polynomial.C (c : ℤ)).map (Int.castRingHom ℚ) := by
      rw [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_mul, hU, hV,
          Polynomial.map_C, eq_intCast, Int.cast_natCast]
      calc Polynomial.C (c : ℚ) * u * (P a).map (Int.castRingHom ℚ) +
            Polynomial.C (c : ℚ) * v * (P b).map (Int.castRingHom ℚ)
          = Polynomial.C (c : ℚ) * (u * (P a).map (Int.castRingHom ℚ) +
              v * (P b).map (Int.castRingHom ℚ)) := by ring
        _ = Polynomial.C (c : ℚ) * 1 := by rw [huv]
        _ = Polynomial.C (c : ℚ) := mul_one _
    exact Polynomial.map_injective (Int.castRingHom ℚ) Int.cast_injective hmap_eq
  let cOf (p : ℤ × ℤ) : ℕ :=
    if h : p.1 ∈ weights ∧ p.2 ∈ weights ∧ p.1 ≠ p.2 then
      Classical.choose (hpair p.1 p.2 h.1 h.2.1 h.2.2)
    else 1
  let c_cop : ℕ := (weights ×ˢ weights).prod cOf
  have hc_pos : 0 < c_cop := by
    refine Finset.prod_pos (fun p _ => ?_)
    show 0 < if h : p.1 ∈ weights ∧ p.2 ∈ weights ∧ p.1 ≠ p.2 then
      Classical.choose (hpair p.1 p.2 h.1 h.2.1 h.2.2) else 1
    split_ifs with h
    · exact (Classical.choose_spec (hpair p.1 p.2 h.1 h.2.1 h.2.2)).1
    · exact zero_lt_one
  refine ⟨c_cop, hc_pos, fun ℓ hfact hndvd a ha b hb hne => ?_⟩
  have hmem : (a, b) ∈ weights ×ˢ weights := Finset.mem_product.mpr ⟨ha, hb⟩
  have hcond : a ∈ weights ∧ b ∈ weights ∧ a ≠ b := ⟨ha, hb, hne⟩
  have hdvd : cOf (a, b) ∣ c_cop := Finset.dvd_prod_of_mem cOf hmem
  have hndvd_ab : ¬ (ℓ ∣ cOf (a, b)) := fun h => hndvd (h.trans hdvd)
  have hspec := Classical.choose_spec (hpair a b ha hb hne)
  obtain ⟨U, V, hUV⟩ := hspec.2
  have hcab : cOf (a, b) = Classical.choose (hpair a b ha hb hne) := dif_pos hcond
  rw [← hcab] at hUV
  have hmod_ne : ((cOf (a, b) : ℕ) : ZMod ℓ) ≠ 0 := by
    intro h0
    exact hndvd_ab ((ZMod.natCast_eq_zero_iff _ _).mp h0)
  let invc : ZMod ℓ := ((cOf (a, b) : ℕ) : ZMod ℓ)⁻¹
  refine ⟨Polynomial.C invc * U.map (Int.castRingHom (ZMod ℓ)),
    Polynomial.C invc * V.map (Int.castRingHom (ZMod ℓ)), ?_⟩
  have hred := congrArg (Polynomial.map (Int.castRingHom (ZMod ℓ))) hUV
  simp only [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_C, eq_intCast,
    Int.cast_natCast, Polynomial.map_natCast] at hred
  calc Polynomial.C invc * U.map (Int.castRingHom (ZMod ℓ)) * (P a).map (Int.castRingHom (ZMod ℓ)) +
        Polynomial.C invc * V.map (Int.castRingHom (ZMod ℓ)) * (P b).map (Int.castRingHom (ZMod ℓ))
      = Polynomial.C invc * (U.map (Int.castRingHom (ZMod ℓ)) * (P a).map (Int.castRingHom (ZMod ℓ)) +
          V.map (Int.castRingHom (ZMod ℓ)) * (P b).map (Int.castRingHom (ZMod ℓ))) := by ring
    _ = Polynomial.C invc * Polynomial.C ((cOf (a, b) : ℕ) : ZMod ℓ) := by
          rw [hred, Polynomial.C_eq_natCast]
    _ = Polynomial.C (invc * ((cOf (a, b) : ℕ) : ZMod ℓ)) := by rw [← Polynomial.C_mul]
    _ = Polynomial.C 1 := by rw [inv_mul_cancel₀ hmod_ne]
    _ = 1 := map_one _

/-- **Proposition 5.2** (Bounded-degree residual matrix equations over a number field),
deriving the Frobenius weight-piece decomposition directly from `frobOp D ℓ` and
`hfrob_split` (`frob_weight_splitting_of_bezout`). -/
theorem prop_5_2_residual_equations_proof
    {n : ℕ} (inp : ResidualEquationsInput n) (D : ℕ)
    (hfrob_split :
      ∀ (weights : Finset ℤ) (P : ℤ → Polynomial ℤ),
        (∀ i ∈ weights, ∀ j ∈ weights, i ≠ j →
          IsCoprime ((P i).map (Int.castRingHom ℚ)) ((P j).map (Int.castRingHom ℚ))) →
        ∀ (badFactor : ℕ), 0 < badFactor →
          ∃ c_D : ℕ, 0 < c_D ∧ badFactor ∣ c_D ∧
            ∀ (ℓ : ℕ) [Fact ℓ.Prime], ¬ (ℓ ∣ c_D) →
              ∀ {V : Type} [AddCommGroup V] [Module (ZMod ℓ) V]
                (T : V →ₗ[ZMod ℓ] V) (S : Submodule (ZMod ℓ) V),
                (∀ v ∈ S, T v ∈ S) →
                (∀ v ∈ S,
                  Polynomial.aeval T
                    (weights.prod (fun j => (P j).map (Int.castRingHom (ZMod ℓ)))) v = 0) →
                ∀ v ∈ S,
                  ∃ comp : ℤ → V,
                    (∀ j ∈ weights, comp j ∈ S ∧
                      Polynomial.aeval T ((P j).map (Int.castRingHom (ZMod ℓ))) (comp j) = 0) ∧
                    v = weights.sum comp) :
    ∃ L_D : ℕ, ∀ (ℓ : ℕ) [Fact ℓ.Prime], L_D ≤ ℓ →
      HasResidualEquationsAt inp.M_complex (reducedImage (inp.Gamma ℓ)) D := by
  classical
  obtain ⟨c_D, hc_D_pos, hbad_dvd_c, hsplit_fn⟩ :=
    hfrob_split (inp.weights D) (inp.frobCharPoly D)
      (fun i hi j hj hne => inp.hfrob_coprime D i j hi hj hne)
      (inp.badFrobFactor D) (inp.hbadFrobFactor_pos D)
  obtain ⟨c_cop, hc_cop_pos, hcop_fn⟩ :=
    pairwise_coprime_mod_of_rat (inp.weights D) (inp.frobCharPoly D)
      (fun i hi j hj hne => inp.hfrob_coprime D i j hi hj hne)
  -- For each weight `j ∈ weights D`, Lemma 5.1 gives a prime threshold `L_j`.
  have hlem51 : ∀ j : ℤ, ∃ L_j : ℕ, ∀ (ℓ : ℕ), Nat.Prime ℓ → L_j ≤ ℓ →
      ∀ (Δ : Submodule (ZMod ℓ) (Fin (inp.auxRank D j) → ZMod ℓ)),
        (inp.auxInput D j).IsGaloisStable ℓ Δ →
        (∀ w ∈ Δ, evalLinearMod ℓ (inp.auxInput D j).lam w = 0) →
        ∀ w ∈ Δ, w ∈ saturatedReduction (rowSpaceAnnihilator (inp.auxInput D j).rowSpace) ℓ :=
    fun j => lem_5_1_stable_kernel_proof (inp.auxInput D j)
  let L_wt : ℕ := (inp.weights D).sup (fun j =>
    max (Classical.choose (hlem51 j)) ((inp.auxMinor D j).natAbs + 1))
  refine ⟨max (max (c_D + 1) (c_cop + 1)) L_wt, fun ℓ _ hℓ_ge f => ?_⟩
  have hℓ_prime : Nat.Prime ℓ := Fact.out
  constructor
  · -- Forward direction: `f ∈ ResidualMatrixRelations H_ℓ D → ∃ F ∈ IntegralMatrixRelations M D, red F = f`.
    intro hf
    have hndvd_c : ¬ (ℓ ∣ c_D) := by
      intro hdvd
      have hle : ℓ ≤ c_D := Nat.le_of_dvd hc_D_pos hdvd
      have : c_D + 1 ≤ ℓ := le_trans (le_max_left _ _) (le_trans (le_max_left _ _) hℓ_ge)
      omega
    have hndvd_cop : ¬ (ℓ ∣ c_cop) := by
      intro hdvd
      have hle : ℓ ≤ c_cop := Nat.le_of_dvd hc_cop_pos hdvd
      have : c_cop + 1 ≤ ℓ := le_trans (le_max_right _ _) (le_trans (le_max_left _ _) hℓ_ge)
      omega
    have hndvd_bad : ¬ (ℓ ∣ inp.badFrobFactor D) := fun h => hndvd_c (h.trans hbad_dvd_c)
    have hcop_mod := hcop_fn ℓ hndvd_cop
    let S_rel := residualMatrixRelationsSubmodule (reducedImage (inp.Gamma ℓ)) D
    obtain ⟨pieces, hpieces, hf_sum⟩ :=
      hsplit_fn ℓ hndvd_c (V := MvPolynomial (MatInvVar n) (ZMod ℓ))
        (inp.frobOp D ℓ hndvd_bad) S_rel
        (fun g hg => inp.hfrobOp_preserves D ℓ hndvd_bad g hg)
        (fun g hg => inp.hfrobOp_annihil D ℓ hndvd_bad g hg)
        f (show f ∈ S_rel from hf)
    -- Lift each weight piece `pieces j` to an integral equation `F_j ∈ IntegralMatrixRelations M D`.
    have hlift_each : ∀ j : ℤ, j ∈ inp.weights D →
        ∃ F : MvPolynomial (MatInvVar n) ℤ,
          F ∈ IntegralMatrixRelations inp.M_complex D ∧ redMatInvPoly ℓ F = pieces j := by
      intro j hj
      have hminor_ne : inp.auxMinor D j ≠ 0 := inp.hauxMinor_ne D j hj
      have hndvd_m : ¬ ((ℓ : ℤ) ∣ inp.auxMinor D j) := by
        intro hdvd
        have hnat : ℓ ∣ (inp.auxMinor D j).natAbs := Int.natCast_dvd.mp hdvd
        have hle : ℓ ≤ (inp.auxMinor D j).natAbs := Nat.le_of_dvd (Int.natAbs_pos.mpr hminor_ne) hnat
        have hge : (inp.auxMinor D j).natAbs + 1 ≤ ℓ := by
          have h1 : max (Classical.choose (hlem51 j)) ((inp.auxMinor D j).natAbs + 1) ≤ L_wt :=
            Finset.le_sup (f := fun j' => max (Classical.choose (hlem51 j')) ((inp.auxMinor D j').natAbs + 1)) hj
          have h2 : L_wt ≤ ℓ := le_trans (le_max_right _ _) hℓ_ge
          omega
        omega
      obtain ⟨F_off, w, hF_off_deg, hF_off_poly, hf_eq⟩ := inp.hpsi_mod_surj D j hj ℓ hndvd_bad hcop_mod hndvd_m
        (pieces j) (hpieces j hj).1 (hpieces j hj).2
      -- PROVE `F_off ∈ IntegralMatrixRelations inp.M_complex D` directly from `IsOffBlockPoly` + `hOffBlock_vanish`!
      have hF_off_int : F_off ∈ IntegralMatrixRelations inp.M_complex D := by
        refine ⟨hF_off_deg, fun g hg => ?_⟩
        simp only [evalGL, evalMatInv]
        rw [MvPolynomial.eval_map]
        let evVal : MatInvVar n → ℂ := fun v => match v with
          | Sum.inl (a, b) => g.val a b
          | Sum.inr (a, b) => g.inv a b
        let zeroOff : MatInvVar n → MvPolynomial (MatInvVar n) ℤ := fun v => match v with
          | Sum.inl (a, b) => if inp.blockId a = inp.blockId b then MvPolynomial.X v else 0
          | Sum.inr (a, b) => if inp.blockId a = inp.blockId b then MvPolynomial.X v else 0
        have hcomp :
            MvPolynomial.eval₂ (Int.castRingHom ℂ) evVal F_off =
              MvPolynomial.eval₂ (Int.castRingHom ℂ) evVal
                (MvPolynomial.eval₂ MvPolynomial.C zeroOff F_off) := by
          have h1 := MvPolynomial.eval₂_comp_left (MvPolynomial.eval₂Hom (Int.castRingHom ℂ) evVal)
            MvPolynomial.C zeroOff F_off
          rw [MvPolynomial.coe_eval₂Hom] at h1
          rw [h1]
          congr 1
          · ext z; simp
          · funext v
            rcases v with ⟨a, b⟩ | ⟨a, b⟩
            · simp only [Function.comp_apply, zeroOff, evVal]
              by_cases hab : inp.blockId a = inp.blockId b
              · simp [hab]
              · simp [hab, (inp.hOffBlock_vanish a b hab g hg).1]
            · simp only [Function.comp_apply, zeroOff, evVal]
              by_cases hab : inp.blockId a = inp.blockId b
              · simp [hab]
              · simp [hab, (inp.hOffBlock_vanish a b hab g hg).2]
        change MvPolynomial.eval₂ (Int.castRingHom ℂ) evVal F_off = 0
        rw [hcomp]
        have hz : MvPolynomial.eval₂ MvPolynomial.C zeroOff F_off = 0 := hF_off_poly
        rw [hz, MvPolynomial.eval₂_zero]
      let Δ := psiPreimageSubmodule (inp.psi D j) (reducedImage (inp.Gamma ℓ)) D
      have hw_sum_eq :
          Finset.univ.sum (fun i =>
            MvPolynomial.C (w i) * redMatInvPoly ℓ (inp.psi D j (Pi.single i 1))) =
            pieces j - redMatInvPoly ℓ F_off := by
        rw [hf_eq, add_sub_cancel_left]
      have hw_mem : w ∈ Δ := by
        show Finset.univ.sum (fun i =>
            MvPolynomial.C (w i) * redMatInvPoly ℓ (inp.psi D j (Pi.single i 1))) ∈ S_rel
        rw [hw_sum_eq]
        exact S_rel.sub_mem (hpieces j hj).1 (inp.hIntegral_vanishes_on_red ℓ D F_off hF_off_int)
      -- PROVE Galois stability of `Δ = ψ̄⁻¹(I_ℓ)` directly from `hpsi_equivariant` + `hpsi_deg` + subgroup closure!
      have hΔ_stable : (inp.auxInput D j).IsGaloisStable ℓ Δ := by
        intro γ x hx
        obtain ⟨g_γ, c_γ, hg_γ_mem, hequiv⟩ := inp.hpsi_equivariant D j hj ℓ γ
        refine ⟨?_, ?_⟩
        · refine (MvPolynomial.totalDegree_finsetSum _ _).trans (Finset.sup_le fun i _ => ?_)
          calc (MvPolynomial.C (((inp.auxInput D j).galOp ℓ γ x) i) *
                  redMatInvPoly ℓ (inp.psi D j (Pi.single i 1))).totalDegree
              ≤ (MvPolynomial.C (((inp.auxInput D j).galOp ℓ γ x) i)).totalDegree +
                  (redMatInvPoly ℓ (inp.psi D j (Pi.single i 1))).totalDegree :=
                MvPolynomial.totalDegree_mul _ _
            _ = 0 + (redMatInvPoly ℓ (inp.psi D j (Pi.single i 1))).totalDegree := by
                  rw [MvPolynomial.totalDegree_C]
            _ = (redMatInvPoly ℓ (inp.psi D j (Pi.single i 1))).totalDegree := zero_add _
            _ ≤ (inp.psi D j (Pi.single i 1)).totalDegree := by
                  unfold redMatInvPoly MvPolynomial.totalDegree
                  refine Finset.sup_mono (fun m hm => ?_)
                  rw [MvPolynomial.mem_support_iff] at hm ⊢
                  rw [MvPolynomial.coeff_map] at hm
                  exact fun h0 => hm (by simp [h0])
            _ ≤ D := inp.hpsi_deg D j hj i
        · intro y hy
          rw [hequiv x y]
          have hyg : y * g_γ ∈ reducedImage (inp.Gamma ℓ) := Subgroup.mul_mem _ hy hg_γ_mem
          rw [hx.2 (y * g_γ) hyg, mul_zero]
      -- Show `λ mod ℓ` kills `Δ` because `1 ∈ reducedImage (inp.Gamma ℓ)`.
      have hΔ_lam : ∀ x ∈ Δ, evalLinearMod ℓ (inp.auxInput D j).lam x = 0 := by
        intro x hx
        have hvan1 := hx.2 1 (Subgroup.one_mem _)
        have hinv1 : (1 : Matrix.GeneralLinearGroup (Fin n) (ZMod ℓ)).inv = 1 := rfl
        simp only [evalGL, evalMatInv, Units.val_one, hinv1] at hvan1
        have hlin :
            evalLinearMod ℓ (inp.auxInput D j).lam x =
              MvPolynomial.eval (fun v : MatInvVar n => match v with
                | Sum.inl (a, b) => (1 : Matrix (Fin n) (Fin n) (ZMod ℓ)) a b
                | Sum.inr (a, b) => (1 : Matrix (Fin n) (Fin n) (ZMod ℓ)) a b)
                (Finset.univ.sum (fun i =>
                  MvPolynomial.C (x i) * redMatInvPoly ℓ (inp.psi D j (Pi.single i 1)))) := by
          rw [map_sum]
          unfold evalLinearMod
          refine Finset.sum_congr rfl (fun i _ => ?_)
          rw [map_mul, MvPolynomial.eval_C, mul_comm (x i), inp.hpsi_lam D j (Pi.single i 1)]
          congr 1
          simp only [evalMatInv, redMatInvPoly]
          rw [MvPolynomial.eval_map]
          have hhom :
              (Int.castRingHom (ZMod ℓ))
                (MvPolynomial.eval (fun v : MatInvVar n => match v with
                  | Sum.inl (a, b) => (1 : Matrix (Fin n) (Fin n) ℤ) a b
                  | Sum.inr (a, b) => (1 : Matrix (Fin n) (Fin n) ℤ) a b)
                  (inp.psi D j (Pi.single i 1))) =
              MvPolynomial.eval₂ (Int.castRingHom (ZMod ℓ))
                (fun v : MatInvVar n => match v with
                  | Sum.inl (a, b) => (1 : Matrix (Fin n) (Fin n) (ZMod ℓ)) a b
                  | Sum.inr (a, b) => (1 : Matrix (Fin n) (Fin n) (ZMod ℓ)) a b)
                (inp.psi D j (Pi.single i 1)) := by
            unfold MvPolynomial.eval
            rw [MvPolynomial.coe_eval₂Hom, MvPolynomial.hom_eval₂]
            congr 1
            funext v
            rcases v with ⟨a, b⟩ | ⟨a, b⟩ <;> simp [Matrix.one_apply]
          exact hhom
        rw [hlin]
        exact hvan1
      have hℓ_ge_Lj : Classical.choose (hlem51 j) ≤ ℓ := by
        have h1 : Classical.choose (hlem51 j) ≤
            max (Classical.choose (hlem51 j)) ((inp.auxMinor D j).natAbs + 1) := le_max_left _ _
        have h2 : max (Classical.choose (hlem51 j)) ((inp.auxMinor D j).natAbs + 1) ≤ L_wt :=
          Finset.le_sup (f := fun j' => max (Classical.choose (hlem51 j')) ((inp.auxMinor D j').natAbs + 1)) hj
        exact h1.trans (h2.trans (le_trans (le_max_right _ _) hℓ_ge))
      have hw_sat := Classical.choose_spec (hlem51 j) ℓ hℓ_prime hℓ_ge_Lj Δ hΔ_stable hΔ_lam w hw_mem
      obtain ⟨v, hv_sat, hv_red⟩ := hw_sat
      have hF_block_int := inp.hpsi_annihilator D j hj v hv_sat
      have hred_block : redMatInvPoly ℓ (inp.psi D j v) =
          Finset.univ.sum (fun i =>
            MvPolynomial.C (w i) * redMatInvPoly ℓ (inp.psi D j (Pi.single i 1))) := by
        have hv_expand : v = Finset.univ.sum (fun i => (v i) • Pi.single i (1 : ℤ)) := by
          ext k
          simp [Finset.sum_apply, Pi.single_apply]
        calc redMatInvPoly ℓ (inp.psi D j v)
            = redMatInvPoly ℓ (inp.psi D j (Finset.univ.sum (fun i => (v i) • Pi.single i (1 : ℤ)))) := by
              rw [← hv_expand]
          _ = Finset.univ.sum (fun i =>
                MvPolynomial.C (w i) * redMatInvPoly ℓ (inp.psi D j (Pi.single i 1))) := by
              rw [map_sum, map_sum]
              refine Finset.sum_congr rfl (fun i _ => ?_)
              rw [map_zsmul, map_zsmul]
              have hwi : w i = (v i : ZMod ℓ) := (congrFun hv_red i).symm
              rw [hwi, zsmul_eq_mul, map_intCast]
      refine ⟨F_off + inp.psi D j v, ?_, ?_⟩
      · refine ⟨(MvPolynomial.totalDegree_add _ _).trans (max_le hF_off_int.1 hF_block_int.1),
          fun g hg => ?_⟩
        have h1 := hF_off_int.2 g hg
        have h2 := hF_block_int.2 g hg
        simp only [evalGL, evalMatInv, map_add] at h1 h2 ⊢
        rw [h1, h2, add_zero]
      · rw [map_add, hred_block, ← hf_eq]
    let F_piece : ℤ → MvPolynomial (MatInvVar n) ℤ := fun j =>
      if hj : j ∈ inp.weights D then Classical.choose (hlift_each j hj) else 0
    refine ⟨(inp.weights D).sum F_piece, ?_, ?_⟩
    · -- Sum of integral relations of degree `≤ D` is an integral relation of degree `≤ D`.
      refine ⟨?_, ?_⟩
      · exact (MvPolynomial.totalDegree_finsetSum _ _).trans
          (Finset.sup_le fun j hj => by
            simpa [F_piece, hj] using (Classical.choose_spec (hlift_each j hj)).1.1)
      · intro g hg
        rw [map_sum]
        have heval : evalGL ((inp.weights D).sum (fun j =>
            MvPolynomial.map (Int.castRingHom ℂ) (F_piece j))) g =
          (inp.weights D).sum (fun j =>
            evalGL (MvPolynomial.map (Int.castRingHom ℂ) (F_piece j)) g) := by
          simp only [evalGL, evalMatInv, map_sum]
        rw [heval]
        refine Finset.sum_eq_zero (fun j hj => ?_)
        simpa [F_piece, hj] using (Classical.choose_spec (hlift_each j hj)).1.2 g hg
    · rw [map_sum, hf_sum]
      refine Finset.sum_congr rfl (fun j hj => ?_)
      simpa [F_piece, hj] using (Classical.choose_spec (hlift_each j hj)).2
  · -- Reverse direction: reductions of integral equations vanish on `H_ℓ`.
    rintro ⟨F, hF, rfl⟩
    exact inp.hIntegral_vanishes_on_red ℓ D F hF

end IntegralMTBrauer.Proofs
