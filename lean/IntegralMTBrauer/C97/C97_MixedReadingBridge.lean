-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import IntegralMTBrauer.Defs.MixedTransport
public import IntegralMTBrauer.C97.C97_QuotientSeparation
import IntegralMTBrauer.Proofs.P1_RadiusAndMixed
public import Mathlib.Data.ZMod.Basic
public import Mathlib.Topology.Algebra.Order.LiminfLimsup
public import Mathlib.Order.Filter.AtTopBot.Basic

@[expose] public section

namespace IntegralMTBrauer

/-! ## C97 Bridge (Section 4, v1 lines 853--932 & 1309--1316):
1. Symmetric mixed reading inequality `d(r_S(t), r_T(t)) ≤ t (√H(S|T) + √H(T|S))`
   derived directly from `lem_4_1_mixed_refine` + finite Shannon conditional entropies;
2. Exact two-prime scale rate `((a_m + b_m) log 2 + log ℓ_m) / log k_m → B + C + 1/ν`;
3. Odd-prime Chinese Remainder isomorphism `ZMod (2^a * ℓ^b) ≃+* ZMod (2^a) × ZMod (ℓ^b)`
   preserving labels, subtraction, and cyclic factor projections. -/

/-- **C97 Bridge Theorem (Section 4.1, v1 lines 853--862):**
Applying `lem_4_1_mixed_refine` twice to a common refinement `(S, T)` of two finite readings
`S : Ω → α` and `T : Ω → β` on a uniform finite label space `Ω` (whose limiting rates are
`L_P = shannonH (S, T)`, `L_{Q₁} = shannonH T`, `L_{Q₂} = shannonH S`) yields the symmetric
conditional-entropy reading inequality
  `d_ST ≤ t * (√H(S | T) + √H(T | S))`. -/
theorem mixed_reading_ineq_from_shannon
    {Ω α β : Type*} [Fintype Ω] [Nonempty Ω]
    [Fintype α] [Fintype β] [DecidableEq α] [DecidableEq β]
    (S : Ω → α) (T : Ω → β)
    (inp₁ inp₂ : BusemannCloudInput) (d_ST : ℝ)
    (ht : inp₁.t = inp₂.t)
    (hLP₁ : inp₁.L_P = shannonH (fun ω => (S ω, T ω)))
    (hLP₂ : inp₂.L_P = shannonH (fun ω => (S ω, T ω)))
    (hLQ₁ : inp₁.L_Q = shannonH T)
    (hLQ₂ : inp₂.L_Q = shannonH S)
    (htri : d_ST ≤ inp₁.dist + inp₂.dist) :
    d_ST ≤ inp₁.t * (Real.sqrt (condH S T) + Real.sqrt (condH T S)) := by
  have hdiff₁ : inp₁.L_P - inp₁.L_Q = condH S T := by
    rw [hLP₁, hLQ₁]
    rfl
  have hdiff₂ : inp₂.L_P - inp₂.L_Q = condH T S := by
    rw [hLP₂, hLQ₂, shannonH_prod_comm S T]
    rfl
  have hnonneg₁ : 0 ≤ inp₁.L_P - inp₁.L_Q := by
    rw [hdiff₁]
    exact condH_nonneg S T
  have hnonneg₂ : 0 ≤ inp₂.L_P - inp₂.L_Q := by
    rw [hdiff₂]
    exact condH_nonneg T S
  have hmain := Proofs.lem_4_1_mixed_refine_proof.2 inp₁ inp₂ d_ST ht (by rw [hLP₁, hLP₂])
    hnonneg₁ hnonneg₂ htri
  rwa [hdiff₁, hdiff₂] at hmain

/-- **C97 Bridge Theorem (Section 4.3, v1 line 1311):**
For primes `ℓ_m → ∞`, fixed `ν > 0`, scale `k_m` within `1` of `ℓ_m^ν` (e.g. `k_m = ⌈ℓ_m^ν⌉`),
and `r_m = log k_m`, if `(a_m log 2) / r_m → B` and `(b_m log 2) / r_m → C`, then the
normalized mixed wire log-order satisfies
  `((a_m + b_m) * log 2 + log ℓ_m) / r_m → B + C + 1 / ν`. -/
theorem two_prime_scale_rate_limit
    {ν B C : ℝ} (hν : 0 < ν)
    (ℓSeq : ℕ → ℕ) (kSeq : ℕ → ℝ) (aSeq bSeq : ℕ → ℕ)
    (hℓ_tendsto : ∀ M : ℕ, ∃ m₀ : ℕ, ∀ m, m₀ ≤ m → M ≤ ℓSeq m)
    (hk_lo : ∀ m, (ℓSeq m : ℝ) ^ ν ≤ kSeq m)
    (hk_hi : ∀ m, kSeq m ≤ (ℓSeq m : ℝ) ^ ν + 1)
    (ha_lim : Filter.Tendsto
      (fun m => ((aSeq m : ℝ) * Real.log 2) / Real.log (kSeq m))
      Filter.atTop (nhds B))
    (hb_lim : Filter.Tendsto
      (fun m => ((bSeq m : ℝ) * Real.log 2) / Real.log (kSeq m))
      Filter.atTop (nhds C)) :
    Filter.Tendsto
      (fun m => (((aSeq m + bSeq m : ℕ) : ℝ) * Real.log 2 + Real.log (ℓSeq m : ℝ)) /
        Real.log (kSeq m))
      Filter.atTop (nhds (B + C + ν⁻¹)) := by
  -- Show `log ℓ_m / log k_m → ν⁻¹`.
  have hlogℓ_div_logk :
      Filter.Tendsto (fun m => Real.log (ℓSeq m : ℝ) / Real.log (kSeq m))
        Filter.atTop (nhds ν⁻¹) := by
    rw [Metric.tendsto_atTop]
    intro ε hε
    -- For large `m`, `ℓ_m^ν ≥ max(2, exp(2 / (ν * ε)))`, so:
    -- `ν * log ℓ_m ≤ log k_m ≤ ν * log ℓ_m + log 2`,
    -- hence `ν⁻¹ - log 2 / (ν * (ν * log ℓ_m)) ≤ log ℓ_m / log k_m ≤ ν⁻¹`.
    have hthresh : ∃ M : ℕ, ∀ m : ℕ, M ≤ ℓSeq m →
        2 ≤ (ℓSeq m : ℝ) ^ ν ∧
        Real.log 2 / (ν * (ν * Real.log (ℓSeq m : ℝ))) < ε := by
      -- Choose real `L > 1` so `L^ν ≥ 2` and `log 2 / (ν^2 * log L) < ε`.
      set L1 : ℝ := (2 : ℝ) ^ (ν⁻¹)
      set L2 : ℝ := Real.exp (Real.log 2 / (ν * ν * ε) + 1)
      obtain ⟨M, hM⟩ := exists_nat_gt (max L1 (max L2 2))
      refine ⟨M, fun m hm => ?_⟩
      have hℓ_gt : max L1 (max L2 2) < (ℓSeq m : ℝ) :=
        lt_of_lt_of_le hM (Nat.cast_le.mpr hm)
      have hℓ_gt_L1 : L1 < (ℓSeq m : ℝ) := lt_of_le_of_lt (le_max_left _ _) hℓ_gt
      have hℓ_gt_L2 : L2 < (ℓSeq m : ℝ) :=
        lt_of_le_of_lt ((le_max_left _ _).trans (le_max_right _ _)) hℓ_gt
      have hℓ_gt_2 : (2 : ℝ) < (ℓSeq m : ℝ) :=
        lt_of_le_of_lt ((le_max_right _ _).trans (le_max_right _ _)) hℓ_gt
      have hℓ_pos : (0 : ℝ) < (ℓSeq m : ℝ) := by linarith
      constructor
      · have hpow := Real.rpow_le_rpow (by positivity) hℓ_gt_L1.le hν.le
        have hL1_pow : L1 ^ ν = 2 := by
          dsimp only [L1]
          rw [← Real.rpow_mul (by positivity), inv_mul_cancel₀ hν.ne', Real.rpow_one]
        rwa [hL1_pow] at hpow
      · have hlog_gt : Real.log 2 / (ν * ν * ε) + 1 < Real.log (ℓSeq m : ℝ) := by
          have := Real.log_lt_log (Real.exp_pos _) hℓ_gt_L2
          rwa [Real.log_exp] at this
        have hlog_pos : 0 < Real.log (ℓSeq m : ℝ) :=
          Real.log_pos (by linarith)
        have hden_pos : 0 < ν * (ν * Real.log (ℓSeq m : ℝ)) := by positivity
        rw [div_lt_iff₀ hden_pos]
        have h1 : Real.log 2 / (ν * ν * ε) < Real.log (ℓSeq m : ℝ) := by linarith
        have h2 : Real.log 2 < Real.log (ℓSeq m : ℝ) * (ν * ν * ε) :=
          (div_lt_iff₀ (by positivity)).mp h1
        linarith
    rcases hthresh with ⟨M, hM⟩
    rcases hℓ_tendsto (max M 2) with ⟨m₀, hm₀⟩
    refine ⟨m₀, fun m hm => ?_⟩
    have hmM : M ≤ ℓSeq m := le_trans (le_max_left _ _) (hm₀ m hm)
    have hm2 : 2 ≤ ℓSeq m := le_trans (le_max_right _ _) (hm₀ m hm)
    rcases hM m hmM with ⟨hpow2, herr⟩
    have hℓ_pos : (0 : ℝ) < (ℓSeq m : ℝ) := by
      have : (2 : ℝ) ≤ (ℓSeq m : ℝ) := by exact_mod_cast hm2
      linarith
    have hlogℓ_pos : 0 < Real.log (ℓSeq m : ℝ) :=
      Real.log_pos (by
        have : (2 : ℝ) ≤ (ℓSeq m : ℝ) := by exact_mod_cast hm2
        linarith)
    have hpow_pos : 0 < (ℓSeq m : ℝ) ^ ν := by linarith
    have hk_pos : 0 < kSeq m := lt_of_lt_of_le hpow_pos (hk_lo m)
    have hlogk_lo : ν * Real.log (ℓSeq m : ℝ) ≤ Real.log (kSeq m) := by
      rw [← Real.log_rpow hℓ_pos]
      exact Real.log_le_log hpow_pos (hk_lo m)
    have hlogk_pos : 0 < Real.log (kSeq m) :=
      lt_of_lt_of_le (mul_pos hν hlogℓ_pos) hlogk_lo
    have hlogk_hi : Real.log (kSeq m) ≤ ν * Real.log (ℓSeq m : ℝ) + Real.log 2 := by
      have hk_le2 : kSeq m ≤ 2 * (ℓSeq m : ℝ) ^ ν := by linarith [hk_hi m, hpow2]
      calc Real.log (kSeq m) ≤ Real.log (2 * (ℓSeq m : ℝ) ^ ν) :=
            Real.log_le_log hk_pos hk_le2
        _ = Real.log 2 + Real.log ((ℓSeq m : ℝ) ^ ν) :=
            Real.log_mul two_ne_zero hpow_pos.ne'
        _ = ν * Real.log (ℓSeq m : ℝ) + Real.log 2 := by
            rw [Real.log_rpow hℓ_pos]; ring
    -- Bound `|log ℓ / log k - ν⁻¹|`.
    have hupper : Real.log (ℓSeq m : ℝ) / Real.log (kSeq m) ≤ ν⁻¹ := by
      rw [div_le_iff₀ hlogk_pos]
      have : Real.log (ℓSeq m : ℝ) = ν⁻¹ * (ν * Real.log (ℓSeq m : ℝ)) := by
        field_simp [hν.ne']
      rw [this]
      exact mul_le_mul_of_nonneg_left hlogk_lo (inv_nonneg.mpr hν.le)
    have hgap : ν⁻¹ - Real.log (ℓSeq m : ℝ) / Real.log (kSeq m) ≤
        Real.log 2 / (ν * (ν * Real.log (ℓSeq m : ℝ))) := by
      have hnum : ν⁻¹ - Real.log (ℓSeq m : ℝ) / Real.log (kSeq m) =
          (Real.log (kSeq m) - ν * Real.log (ℓSeq m : ℝ)) / (ν * Real.log (kSeq m)) := by
        field_simp [hν.ne', hlogk_pos.ne']
      rw [hnum]
      have hnum_le : Real.log (kSeq m) - ν * Real.log (ℓSeq m : ℝ) ≤ Real.log 2 := by linarith
      have hden_le : ν * (ν * Real.log (ℓSeq m : ℝ)) ≤ ν * Real.log (kSeq m) :=
        mul_le_mul_of_nonneg_left hlogk_lo hν.le
      have h1 : (Real.log (kSeq m) - ν * Real.log (ℓSeq m : ℝ)) / (ν * Real.log (kSeq m)) ≤
          Real.log 2 / (ν * Real.log (kSeq m)) :=
        div_le_div_of_nonneg_right hnum_le (by positivity)
      have h2 : Real.log 2 / (ν * Real.log (kSeq m)) ≤
          Real.log 2 / (ν * (ν * Real.log (ℓSeq m : ℝ))) :=
        div_le_div_of_nonneg_left (Real.log_nonneg (by norm_num)) (by positivity) hden_le
      exact h1.trans h2
    rw [Real.dist_eq, abs_of_nonpos (sub_nonpos.mpr hupper)]
    linarith
  -- Combine `a_m log 2 / log k_m → B`, `b_m log 2 / log k_m → C`, and `log ℓ_m / log k_m → ν⁻¹`.
  have hsum := (ha_lim.add hb_lim).add hlogℓ_div_logk
  refine hsum.congr (fun m => ?_)
  push_cast
  ring

/-- **C97 Bridge Theorem (Section 4.1, v1 lines 906--910):**
For any odd prime `ℓ` (`ℓ ≠ 2`) and nonnegative exponents `a, b`, `2^a` and `ℓ^b` are coprime,
so the Chinese Remainder ring isomorphism
  `ZMod (2^a * ℓ^b) ≃+* ZMod (2^a) × ZMod (ℓ^b)`
respects all input labels, subtraction (`x - y`), and both cyclic factor projections. -/
def cyclic_crt_crossing_equiv
    {ℓ : ℕ} [Fact ℓ.Prime] (hodd : ℓ ≠ 2) (a b : ℕ) :
    ZMod (2 ^ a * ℓ ^ b) ≃+* ZMod (2 ^ a) × ZMod (ℓ ^ b) :=
  ZMod.chineseRemainder (by
    have hcop : Nat.Coprime 2 ℓ :=
      (Nat.coprime_primes Nat.prime_two (Fact.out : Nat.Prime ℓ)).mpr hodd.symm
    exact hcop.pow a b)

lemma cyclic_crt_crossing_sub
    {ℓ : ℕ} [Fact ℓ.Prime] (hodd : ℓ ≠ 2) (a b : ℕ)
    (x y : ZMod (2 ^ a * ℓ ^ b)) :
    cyclic_crt_crossing_equiv hodd a b (x - y) =
      cyclic_crt_crossing_equiv hodd a b x - cyclic_crt_crossing_equiv hodd a b y :=
  map_sub (cyclic_crt_crossing_equiv hodd a b) x y

end IntegralMTBrauer
