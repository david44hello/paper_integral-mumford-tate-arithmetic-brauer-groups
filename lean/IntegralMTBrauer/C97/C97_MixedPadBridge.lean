-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import IntegralMTBrauer.Defs.MixedTransport
public import IntegralMTBrauer.Defs.C97Interfaces
public import IntegralMTBrauer.Proofs.P1_RadiusAndMixed
public import IntegralMTBrauer.C97.C97_MixedExtensionCore
public import IntegralMTBrauer.C97.C97_QuotientGradingModel
public import IntegralMTBrauer.C97.C97_NestedDefectInterval

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Topology.MetricSpace.Basic
import Mathlib.Topology.UniformSpace.Cauchy
import Mathlib.Tactic

namespace IntegralMTBrauer

@[expose] public section

/-! ### Exact `v1` §§4.1–4.2 Mixed-Pad Bridge into `MixedPadInput` (`v1` lines 1041–1264)

Connects the finite-scale mixed-pad localization, carry-truncation, polynomial-weighted
Wasserstein-1 barycenter perturbation, collar cutoff, and cusp-tail bounds of `v1` §§4.1–4.2
directly into `MixedPadInput` and `Proofs.lem_4_2_extra_prime_restriction_proof`:

1. **Polynomial-Times-Exponential `σ_j` Absorption (`v1` line 1206):**
   - `poly_mul_exp_neg_le`: for `a > 0` and all `j : ℕ`,
     `((j : ℝ) ^ 3) * Real.exp (-a * j) ≤ (6 / (a / 2) ^ 3) * Real.exp (-(a / 2) * j)`
     (via `Real.sum_le_exp_of_nonneg` at `n = 4`, giving `(a * j / 2) ^ 3 / 6 ≤ exp (a * j / 2)`),
     and `poly_mul_exp_neg_tendsto_zero`.
   - `sigma_tendsto_zero_of_v1_poly_carry`: specializes `a := min c (Real.log 2 / 4) > 0` to
     `v1`'s exact `σ_j ≤ C * (1 + 2 * j^2) * e_j` with
     `e_j ≤ C_e * (exp (-c * j) + √((1 + j + m log ℓ) * 2^(-j/2)))`, proving `σ_j ≤ ε` eventually
     (and `σ_j → 0` when `0 ≤ σ_j`).
2. **Direct Contraction for `Lip_res ≤ Lip_f` (`v1` line 1263):**
   - `rho_nonexp_of_approx_nonexp_and_tendsto` and `lip_res_le_of_contraction`: proves
     `cappedDist (rho u) (rho v) ≤ padDist u v` and `Lip_res ≤ Lip_f` directly from contraction
     without needing `σ_j`.
3. **Fixed-`k` Eventual `+ε` Collar + Cusp-Tail Truncation (`v1` lines 1213–1246):**
   - `collar_energy_le_const_div_j`: bounds `v1`'s collar energy
     `(C / j^2) * ((L_k + σ_j)^2 + T^2 * m * (2 j log 2 + log ℓ))` by `C_collar / j` for `j ≥ 1`
     once `σ_j ≤ 1`.
   - `hJ_diff_trunc_of_v1_collar_and_tail`: from per-fixed-height compact-core discrepancy
     `δ Y j → 0` (as `j → ∞` at each fixed `Y > 0`) and `|J_F j - J_sep j| ≤ C_collar / j + C_tail * (Lip_f + σ_j)^2 / Y + δ Y j`
     for `j ≥ J_Y`, `1 ≤ j`, `Y < j^2`, derives the exact fixed-`Y`, eventual-`j` `+ε` bound
     `∀ Y > 0, ∀ ε > 0, ∃ J₀, ∀ j ≥ J₀, |J_F j - J_sep j| ≤ C_tail * Lip_f^2 / Y + ε`
     matching `MixedPadInput.hJ_diff_trunc` (`MixedTransport.lean` lines 135–138) verbatim!
4. **End-to-End `MixedPadInput` Assembly & Concrete Non-Vacuity Witnesses:**
   - `cauchy_limit_on_completion_of_dense_localized_geom`: proves Cauchy convergence and limit
     existence on the ENTIRE completion `PadPt` from geometric steps only on a dense localized
     subset `IsLocalized` beyond a point-dependent threshold `J_loc` (`v1` lines 1002–1009,
     1041–1048), extending from localized points to arbitrary completed points by contraction
     (without requiring any geometric rate on completed points!).
   - `V1MixedExtensionInput`, `mkMixedPadInput_of_v1_mixed_extension`, and
     `lem_4_2_of_v1_mixed_extension`: constructs `rho` via completeness and
     `cauchy_limit_on_completion_of_dense_localized_geom`, derives `hApprox_tendsto`,
     `hApprox_tensor`, `hApprox_equiv`, `hsigma_tendsto`, and `hJ_diff_trunc` (with per-`Y`
     `delta_core Y j` and per-`Y` threshold `J_Y`), and invokes
     `Proofs.lem_4_2_extra_prime_restriction_proof` to obtain all 6 clauses of Lemma 4.2.
   - `v1_mixed_extension_witness` & `v1_fixed_height_only_core_witness`: positive-parameter
     witnesses on `ℝ` (`Lip_f = C_collar = C_tail = J_f = 1`) carrying a genuine `1 / j` collar
     term violating `|J_F j - J_sep j| ≤ C_tail * Lip_f ^ 2 / Y` at `Y = j ^ 2` for `j ≥ 2`,
     and an input-quantifier test with height-dependent core-error envelope
     `delta_core Y j = if (j : ℝ) ≤ Y then 1 else 0` that tends to `0` at every fixed `Y > 0`
     while remaining `1` at `Y = j` and `Y = j^2 / 2` (both strictly inside `0 < Y < j^2` for
     `j ≥ 2`, excluding any common vanishing `Y`-independent majorant of that supplied envelope).
5. **Nested Nonnegative Physical Energies, Derived Shared Scalar Remainder & Macroscopic Binary Bridge:**
   - `moving_height_core_diff_tendsto_zero`: for nested nonnegative-tail physical energies
     `J_F j = E_F Y j + T_F Y j`, `J_sep j = E_sep Y j + T_sep Y j` with monotone core nesting
     `A ≤ Y → E_F A j ≤ E_F Y j ∧ E_sep A j ≤ E_sep Y j`, fixed-height core convergence
     `∀ A > 0, |E_F A j - E_sep A j| → 0`, and eventual tail bounds
     `T_F A j, T_sep A j ≤ C_tail * (Lip_f + σ j)^2 / A + C_collar / j` (`A < j^2`, `σ j → 0`),
     proves `|E_F (YSeq j) j - E_sep (YSeq j) j| → 0` along ANY moving height `YSeq j → ∞`.
   - `derived_shared_scalar_remainder_tendsto_zero`: constructs the explicit `Y`-independent
     derived scalar remainder `δ_derived j` (`min` over `1 ≤ n ≤ j` with `N n ≤ j` of
     `|E_F n j - E_sep n j| + C_tail * (Lip_f + σ j)^2 / n`, falling back to `|J_F j - J_sep j|`
     on the finite empty prefix), proving `0 ≤ δ_derived j`, `δ_derived j → 0`,
     `|J_F j - J_sep j| ≤ C_collar / j + δ_derived j` for all `j ≥ 1`, and `|J_F j - J_sep j| → 0`.
   - `macroscopic_binary_defect_tendsto_zero_of_nested_bounds`: connects
     `C97_NestedDefectInterval.nested_direct_defects_and_len_bounds` across a scale sequence
     `m → ∞` with `δ m → 0`, proving that both nested-vs-direct binary defects and the length gap
     `|len_nested - len_direct|` vanish as `m → ∞` (bridging fixed-`k` `MixedPadInput.hApprox_bin`
     to `v1`'s macroscopic-order equivalence). -/

/-! #### Part 1: Polynomial-Times-Exponential `σ_j` Absorption (`v1` line 1206) -/

section PolyExpSigmaPart1

/-- **Cubic-Polynomial Exponential Absorption (`v1` line 1206):**
For any `a > 0` and every `j : ℕ`, using `Real.sum_le_exp_of_nonneg` at order `4`
(`x ^ 3 / 6 ≤ exp x` for `x = (a / 2) * j ≥ 0`), proves
`((j : ℝ) ^ 3) * Real.exp (-a * j) ≤ (6 / (a / 2) ^ 3) * Real.exp (-(a / 2) * j)`. -/
theorem poly_mul_exp_neg_le {a : ℝ} (ha : 0 < a) (j : ℕ) :
    ((j : ℝ) ^ 3) * Real.exp (-a * (j : ℝ)) ≤
      (6 / (a / 2) ^ 3) * Real.exp (-(a / 2) * (j : ℝ)) := by
  set x : ℝ := (a / 2) * (j : ℝ)
  have hx : 0 ≤ x := by dsimp [x]; positivity
  have hsum := Real.sum_le_exp_of_nonneg hx 4
  have hterm : x ^ 3 / 6 ≤ Real.exp x := by
    have h4 : (∑ i ∈ Finset.range 4, x ^ i / (i.factorial : ℝ)) =
        1 + x + x ^ 2 / 2 + x ^ 3 / 6 := by
      simp [Finset.sum_range_succ, Nat.factorial]
    rw [h4] at hsum
    have h1 : 0 ≤ 1 + x + x ^ 2 / 2 := by positivity
    linarith
  have ha2_pos : 0 < a / 2 := by positivity
  have hpow : (a / 2) ^ 3 * (j : ℝ) ^ 3 = x ^ 3 := by dsimp [x]; ring
  have hmul : (j : ℝ) ^ 3 ≤ (6 / (a / 2) ^ 3) * Real.exp x := by
    have h6 : x ^ 3 ≤ 6 * Real.exp x := by linarith
    rw [← hpow] at h6
    have hdiv := div_le_div_of_nonneg_right h6 (by positivity : (0 : ℝ) ≤ (a / 2) ^ 3)
    have hlhs : (a / 2) ^ 3 * (j : ℝ) ^ 3 / (a / 2) ^ 3 = (j : ℝ) ^ 3 := by
      field_simp [ha2_pos.ne']
    have hrhs : 6 * Real.exp x / (a / 2) ^ 3 = (6 / (a / 2) ^ 3) * Real.exp x := by ring
    linarith
  have hexp_split : Real.exp x * Real.exp (-a * (j : ℝ)) = Real.exp (-(a / 2) * (j : ℝ)) := by
    rw [← Real.exp_add]
    congr 1
    dsimp [x]; ring
  calc ((j : ℝ) ^ 3) * Real.exp (-a * (j : ℝ))
      ≤ ((6 / (a / 2) ^ 3) * Real.exp x) * Real.exp (-a * (j : ℝ)) :=
        mul_le_mul_of_nonneg_right hmul (Real.exp_pos _).le
    _ = (6 / (a / 2) ^ 3) * (Real.exp x * Real.exp (-a * (j : ℝ))) := by ring
    _ = (6 / (a / 2) ^ 3) * Real.exp (-(a / 2) * (j : ℝ)) := by rw [hexp_split]

/-- **Cubic-Polynomial Exponential Vanishing:**
For any `a > 0`, `((j : ℝ) ^ 3) * Real.exp (-a * j) → 0` as `j → ∞`. -/
theorem poly_mul_exp_neg_tendsto_zero {a : ℝ} (ha : 0 < a) :
    Filter.Tendsto (fun j : ℕ => ((j : ℝ) ^ 3) * Real.exp (-a * (j : ℝ)))
      Filter.atTop (nhds 0) := by
  have ha2 : 0 < a / 2 := by positivity
  have hexp : Filter.Tendsto (fun j : ℕ => Real.exp (-(a / 2) * (j : ℝ))) Filter.atTop (nhds 0) := by
    have hbot : Filter.Tendsto (fun j : ℕ => -(a / 2) * (j : ℝ)) Filter.atTop Filter.atBot := by
      simpa [neg_mul] using Filter.Tendsto.const_mul_atTop_of_neg (neg_lt_zero.mpr ha2)
        tendsto_natCast_atTop_atTop
    exact Real.tendsto_exp_atBot.comp hbot
  have hupper : Filter.Tendsto
      (fun j : ℕ => (6 / (a / 2) ^ 3) * Real.exp (-(a / 2) * (j : ℝ)))
      Filter.atTop (nhds 0) := by
    simpa using (tendsto_const_nhds (x := 6 / (a / 2) ^ 3)).mul hexp
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hupper
    (Filter.Eventually.of_forall fun j => by positivity)
    (Filter.Eventually.of_forall (poly_mul_exp_neg_le ha))

/-- **Exact `v1` Line 1206 Polynomial-Carry `σ_j` Vanishing (`sigma_tendsto_zero_of_v1_poly_carry`):**
With common rate `a := min c (Real.log 2 / 4) > 0`, any Lipschitz perturbation sequence `σ : ℕ → ℝ`
obeying `v1` line 1206's bound
`σ j ≤ C_sig * (1 + 2 * j^2) * (C_e * (exp (-c * j) + √((1 + j + m log ℓ) * 2^(-j/2))))`
satisfies `∀ ε > 0, ∃ J₀, ∀ j ≥ J₀, σ j ≤ ε` (matching `MixedPadInput.hsigma_tendsto`), and if
`∀ j, 0 ≤ σ j`, `Filter.Tendsto σ Filter.atTop (nhds 0)`. -/
theorem sigma_tendsto_zero_of_v1_poly_carry
    {C_sig C_e c : ℝ} (hC_sig : 0 ≤ C_sig) (hC_e : 0 ≤ C_e) (hc : 0 < c)
    (m : ℕ) {ℓ : ℕ} (hℓ : 1 ≤ ℓ)
    (σ : ℕ → ℝ)
    (hσ_le : ∀ j : ℕ,
      σ j ≤ C_sig * (1 + 2 * (j : ℝ) ^ 2) *
        (C_e * (Real.exp (-c * (j : ℝ)) +
          Real.sqrt ((1 + (j : ℝ) + (m : ℝ) * Real.log (ℓ : ℝ)) *
            (2 : ℝ) ^ (-(j : ℝ) / 2))))) :
    (∀ ε : ℝ, 0 < ε → ∃ J₀ : ℕ, ∀ j : ℕ, J₀ ≤ j → σ j ≤ ε) ∧
    ((∀ j : ℕ, 0 ≤ σ j) → Filter.Tendsto σ Filter.atTop (nhds 0)) := by
  have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hlogℓ : 0 ≤ Real.log (ℓ : ℝ) := Real.log_nonneg (Nat.one_le_cast.mpr hℓ)
  set a : ℝ := min c (Real.log 2 / 4)
  have ha : 0 < a := lt_min hc (by positivity)
  have ha_le_c : a ≤ c := min_le_left _ _
  have ha_le_log : a ≤ Real.log 2 / 4 := min_le_right _ _
  set B : ℝ := 1 + (m : ℝ) * Real.log (ℓ : ℝ)
  have hB_pos : 0 < B := by dsimp [B]; positivity
  set K_tot : ℝ := 3 * C_sig * C_e * (1 + Real.sqrt (2 * B))
  have hK_nn : 0 ≤ K_tot := by dsimp [K_tot]; positivity
  have hdom : ∀ j : ℕ, 1 ≤ j →
      σ j ≤ K_tot * (((j : ℝ) ^ 3) * Real.exp (-a * (j : ℝ))) := by
    intro j hj
    have hj1 : (1 : ℝ) ≤ (j : ℝ) := Nat.one_le_cast.mpr hj
    have hquad : 1 + 2 * (j : ℝ) ^ 2 ≤ 3 * (j : ℝ) ^ 2 := by nlinarith
    have hquad_cube : 1 + 2 * (j : ℝ) ^ 2 ≤ 3 * (j : ℝ) ^ 3 := by nlinarith
    have hexp1 : Real.exp (-c * (j : ℝ)) ≤ Real.exp (-a * (j : ℝ)) :=
      Real.exp_le_exp.mpr (by nlinarith)
    have h2pow : (2 : ℝ) ^ (-(j : ℝ) / 2) = Real.exp (-(Real.log 2 / 2) * (j : ℝ)) := by
      rw [Real.rpow_def_of_pos zero_lt_two]; congr 1; ring
    have hsqrt_le :
        Real.sqrt ((1 + (j : ℝ) + (m : ℝ) * Real.log (ℓ : ℝ)) * (2 : ℝ) ^ (-(j : ℝ) / 2)) ≤
        Real.sqrt (2 * B) * ((j : ℝ) * Real.exp (-a * (j : ℝ))) := by
      rw [h2pow]
      have hlin : 1 + (j : ℝ) + (m : ℝ) * Real.log (ℓ : ℝ) ≤ 2 * B * (j : ℝ) ^ 2 := by
        have hj_le_sq : (j : ℝ) ≤ (j : ℝ) ^ 2 := by nlinarith
        have h1_le_sq : (1 : ℝ) ≤ (j : ℝ) ^ 2 := by nlinarith
        dsimp [B]
        nlinarith [mul_nonneg (Nat.cast_nonneg (α := ℝ) m) hlogℓ]
      have hexp_le : Real.exp (-(Real.log 2 / 2) * (j : ℝ)) ≤ (Real.exp (-a * (j : ℝ))) ^ 2 := by
        rw [← Real.exp_nat_mul]
        apply Real.exp_le_exp.mpr
        push_cast; nlinarith
      have hprod :
          (1 + (j : ℝ) + (m : ℝ) * Real.log (ℓ : ℝ)) * Real.exp (-(Real.log 2 / 2) * (j : ℝ)) ≤
          (2 * B) * ((j : ℝ) * Real.exp (-a * (j : ℝ))) ^ 2 := by
        rw [mul_pow]
        have h1 := mul_le_mul hlin hexp_le (Real.exp_pos _).le (by positivity)
        linarith
      calc Real.sqrt ((1 + (j : ℝ) + (m : ℝ) * Real.log (ℓ : ℝ)) *
              Real.exp (-(Real.log 2 / 2) * (j : ℝ)))
          ≤ Real.sqrt ((2 * B) * ((j : ℝ) * Real.exp (-a * (j : ℝ))) ^ 2) :=
            Real.sqrt_le_sqrt hprod
        _ = Real.sqrt (2 * B) * Real.sqrt (((j : ℝ) * Real.exp (-a * (j : ℝ))) ^ 2) :=
            Real.sqrt_mul (by positivity) _
        _ = Real.sqrt (2 * B) * ((j : ℝ) * Real.exp (-a * (j : ℝ))) := by
            rw [Real.sqrt_sq (by positivity)]
    have h1 : (1 + 2 * (j : ℝ) ^ 2) * Real.exp (-c * (j : ℝ)) ≤
        3 * ((j : ℝ) ^ 3 * Real.exp (-a * (j : ℝ))) := by
      have := mul_le_mul hquad_cube hexp1 (Real.exp_pos _).le (by positivity)
      linarith
    have h2 : (1 + 2 * (j : ℝ) ^ 2) *
        Real.sqrt ((1 + (j : ℝ) + (m : ℝ) * Real.log (ℓ : ℝ)) * (2 : ℝ) ^ (-(j : ℝ) / 2)) ≤
        3 * Real.sqrt (2 * B) * ((j : ℝ) ^ 3 * Real.exp (-a * (j : ℝ))) := by
      have := mul_le_mul hquad hsqrt_le (by positivity) (by positivity)
      have hrew : (3 * (j : ℝ) ^ 2) * (Real.sqrt (2 * B) * ((j : ℝ) * Real.exp (-a * (j : ℝ)))) =
          3 * Real.sqrt (2 * B) * ((j : ℝ) ^ 3 * Real.exp (-a * (j : ℝ))) := by ring
      linarith
    have hcomb :
        C_sig * (1 + 2 * (j : ℝ) ^ 2) *
          (C_e * (Real.exp (-c * (j : ℝ)) +
            Real.sqrt ((1 + (j : ℝ) + (m : ℝ) * Real.log (ℓ : ℝ)) *
              (2 : ℝ) ^ (-(j : ℝ) / 2)))) ≤
        K_tot * (((j : ℝ) ^ 3) * Real.exp (-a * (j : ℝ))) := by
      have hfac :
          C_sig * (1 + 2 * (j : ℝ) ^ 2) *
            (C_e * (Real.exp (-c * (j : ℝ)) +
              Real.sqrt ((1 + (j : ℝ) + (m : ℝ) * Real.log (ℓ : ℝ)) *
                (2 : ℝ) ^ (-(j : ℝ) / 2)))) =
          (C_sig * C_e) * ((1 + 2 * (j : ℝ) ^ 2) * Real.exp (-c * (j : ℝ)) +
            (1 + 2 * (j : ℝ) ^ 2) *
              Real.sqrt ((1 + (j : ℝ) + (m : ℝ) * Real.log (ℓ : ℝ)) *
                (2 : ℝ) ^ (-(j : ℝ) / 2))) := by ring
      rw [hfac]
      have hadd := add_le_add h1 h2
      have hmul := mul_le_mul_of_nonneg_left hadd (mul_nonneg hC_sig hC_e)
      have hrhs :
          (C_sig * C_e) * (3 * ((j : ℝ) ^ 3 * Real.exp (-a * (j : ℝ))) +
            3 * Real.sqrt (2 * B) * ((j : ℝ) ^ 3 * Real.exp (-a * (j : ℝ)))) =
          K_tot * (((j : ℝ) ^ 3) * Real.exp (-a * (j : ℝ))) := by
        dsimp [K_tot]; ring
      linarith
    exact (hσ_le j).trans hcomb
  have hupper : Filter.Tendsto
      (fun j : ℕ => K_tot * (((j : ℝ) ^ 3) * Real.exp (-a * (j : ℝ))))
      Filter.atTop (nhds 0) := by
    simpa using (tendsto_const_nhds (x := K_tot)).mul (poly_mul_exp_neg_tendsto_zero ha)
  constructor
  · intro ε hε
    rcases Metric.tendsto_atTop.mp hupper ε hε with ⟨J₁, hJ₁⟩
    refine ⟨max 1 J₁, fun j hj => ?_⟩
    have h1 := hJ₁ j ((le_max_right _ _).trans hj)
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)] at h1
    exact (hdom j ((le_max_left _ _).trans hj)).trans h1.le
  · intro hσ_nn
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hupper
      (Filter.Eventually.of_forall hσ_nn)
      (Filter.eventually_atTop.mpr ⟨1, hdom⟩)

end PolyExpSigmaPart1

/-! #### Part 2: Direct Contraction for `Lip_res ≤ Lip_f` (`v1` line 1263) -/

section DirectContractionPart2

/-- **Direct Nonexpansiveness of the Limiting Restriction (`v1` line 1263):**
Proves `cappedDist (rho u) (rho v) ≤ padDist u v` directly from `hApprox_nonexp` and
`hApprox_tendsto`, without invoking `σ_j`. -/
theorem rho_nonexp_of_approx_nonexp_and_tendsto
    {PadPt CappedPt : Type*}
    (padDist : PadPt → PadPt → ℝ)
    (cappedDist : CappedPt → CappedPt → ℝ)
    (hcappedDist_symm : ∀ x y, cappedDist x y = cappedDist y x)
    (hcappedDist_tri : ∀ x y z, cappedDist x z ≤ cappedDist x y + cappedDist y z)
    (approx : ℕ → PadPt → CappedPt)
    (rho : PadPt → CappedPt)
    (hApprox_nonexp : ∀ j u v, cappedDist (approx j u) (approx j v) ≤ padDist u v)
    (hApprox_tendsto : ∀ v, ∀ ε : ℝ, 0 < ε →
      ∃ J₀ : ℕ, ∀ j : ℕ, J₀ ≤ j → cappedDist (approx j v) (rho v) ≤ ε) :
    ∀ u v : PadPt, cappedDist (rho u) (rho v) ≤ padDist u v := by
  intro u v
  apply le_of_forall_pos_le_add
  intro ε hε
  rcases hApprox_tendsto u (ε / 2) (by linarith) with ⟨J₁, hJ₁⟩
  rcases hApprox_tendsto v (ε / 2) (by linarith) with ⟨J₂, hJ₂⟩
  let j := max J₁ J₂
  have hu : cappedDist (rho u) (approx j u) ≤ ε / 2 := by
    rw [hcappedDist_symm]
    exact hJ₁ j (le_max_left _ _)
  have hv : cappedDist (approx j v) (rho v) ≤ ε / 2 := hJ₂ j (le_max_right _ _)
  have hne := hApprox_nonexp j u v
  have ht1 := hcappedDist_tri (rho u) (approx j u) (rho v)
  have ht2 := hcappedDist_tri (approx j u) (approx j v) (rho v)
  linarith

/-- **Direct Contraction Lipschitz Bound (`v1` line 1263):**
If `f : Domain → PadPt` is `Lip_f`-Lipschitz and `rho` is nonexpansive, then `rho ∘ f` is
`Lip_f`-Lipschitz with constant `1` (hence any optimal Lipschitz constant `Lip_res` bounded by
every Lipschitz constant of `rho ∘ f` satisfies `Lip_res ≤ Lip_f`). -/
theorem lip_res_le_of_contraction
    {Domain PadPt CappedPt : Type*}
    (domDist : Domain → Domain → ℝ)
    (padDist : PadPt → PadPt → ℝ)
    (cappedDist : CappedPt → CappedPt → ℝ)
    (hcappedDist_symm : ∀ x y, cappedDist x y = cappedDist y x)
    (hcappedDist_tri : ∀ x y z, cappedDist x z ≤ cappedDist x y + cappedDist y z)
    (approx : ℕ → PadPt → CappedPt)
    (rho : PadPt → CappedPt)
    (hApprox_nonexp : ∀ j u v, cappedDist (approx j u) (approx j v) ≤ padDist u v)
    (hApprox_tendsto : ∀ v, ∀ ε : ℝ, 0 < ε →
      ∃ J₀ : ℕ, ∀ j : ℕ, J₀ ≤ j → cappedDist (approx j v) (rho v) ≤ ε)
    (f : Domain → PadPt) (Lip_f Lip_res : ℝ)
    (hf_lip : ∀ x y : Domain, padDist (f x) (f y) ≤ Lip_f * domDist x y)
    (hLip_res_opt : ∀ L : ℝ, (∀ x y : Domain, cappedDist (rho (f x)) (rho (f y)) ≤ L * domDist x y) →
      Lip_res ≤ L) :
    (∀ x y : Domain, cappedDist (rho (f x)) (rho (f y)) ≤ Lip_f * domDist x y) ∧
    Lip_res ≤ Lip_f := by
  have hrho := rho_nonexp_of_approx_nonexp_and_tendsto padDist cappedDist
    hcappedDist_symm hcappedDist_tri approx rho hApprox_nonexp hApprox_tendsto
  have hcomp : ∀ x y : Domain, cappedDist (rho (f x)) (rho (f y)) ≤ Lip_f * domDist x y :=
    fun x y => (hrho (f x) (f y)).trans (hf_lip x y)
  exact ⟨hcomp, hLip_res_opt Lip_f hcomp⟩

end DirectContractionPart2

/-! #### Part 3: Fixed-`k` Eventual `+ε` Collar + Cusp-Tail Truncation (`v1` lines 1213–1246) -/

section CollarAndTailPart3

/-- **`v1` Collar Energy Bound by `C_collar / j` (`v1` lines 1217–1220):**
Once `0 ≤ σ j ≤ 1` and `1 ≤ j`, the interpolation collar energy
`(C / j^2) * ((L_k + σ j)^2 + T^2 * m * (2 j log 2 + log ℓ))` is bounded by `C_collar / j`
with the explicit fixed-`k` constant
`C_collar := C * ((L_k + 1)^2 + T^2 * m * (2 * log 2 + log ℓ))`. -/
theorem collar_energy_le_const_div_j
    {C L_k T : ℝ} (hC : 0 ≤ C) (hL_k : 0 ≤ L_k)
    (m : ℕ) {ℓ : ℕ} (hℓ : 1 ≤ ℓ)
    {σ_j : ℝ} (hσ_nn : 0 ≤ σ_j) (hσ_le1 : σ_j ≤ 1)
    {j : ℕ} (hj : 1 ≤ j) :
    (C / ((j : ℝ) ^ 2)) *
      ((L_k + σ_j) ^ 2 + T ^ 2 * (m : ℝ) * (2 * (j : ℝ) * Real.log 2 + Real.log (ℓ : ℝ))) ≤
      (C * ((L_k + 1) ^ 2 + T ^ 2 * (m : ℝ) * (2 * Real.log 2 + Real.log (ℓ : ℝ)))) / (j : ℝ) := by
  have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hlogℓ : 0 ≤ Real.log (ℓ : ℝ) := Real.log_nonneg (Nat.one_le_cast.mpr hℓ)
  have hj1 : (1 : ℝ) ≤ (j : ℝ) := Nat.one_le_cast.mpr hj
  have hj_pos : (0 : ℝ) < (j : ℝ) := by linarith
  have hsq_le : (L_k + σ_j) ^ 2 ≤ (L_k + 1) ^ 2 * (j : ℝ) := by
    have h1 : (L_k + σ_j) ^ 2 ≤ (L_k + 1) ^ 2 := by nlinarith
    have h2 : (L_k + 1) ^ 2 ≤ (L_k + 1) ^ 2 * (j : ℝ) := by nlinarith
    linarith
  have hlog_le : 2 * (j : ℝ) * Real.log 2 + Real.log (ℓ : ℝ) ≤
      (2 * Real.log 2 + Real.log (ℓ : ℝ)) * (j : ℝ) := by nlinarith
  have hterm2 : T ^ 2 * (m : ℝ) * (2 * (j : ℝ) * Real.log 2 + Real.log (ℓ : ℝ)) ≤
      T ^ 2 * (m : ℝ) * (2 * Real.log 2 + Real.log (ℓ : ℝ)) * (j : ℝ) := by
    have h := mul_le_mul_of_nonneg_left hlog_le (by positivity : 0 ≤ T ^ 2 * (m : ℝ))
    linarith
  have hnum : (L_k + σ_j) ^ 2 +
      T ^ 2 * (m : ℝ) * (2 * (j : ℝ) * Real.log 2 + Real.log (ℓ : ℝ)) ≤
      ((L_k + 1) ^ 2 + T ^ 2 * (m : ℝ) * (2 * Real.log 2 + Real.log (ℓ : ℝ))) * (j : ℝ) := by
    linarith
  have hmul := mul_le_mul_of_nonneg_left hnum (by positivity : 0 ≤ C / ((j : ℝ) ^ 2))
  have hrhs : (C / ((j : ℝ) ^ 2)) *
      (((L_k + 1) ^ 2 + T ^ 2 * (m : ℝ) * (2 * Real.log 2 + Real.log (ℓ : ℝ))) * (j : ℝ)) =
      (C * ((L_k + 1) ^ 2 + T ^ 2 * (m : ℝ) * (2 * Real.log 2 + Real.log (ℓ : ℝ)))) / (j : ℝ) := by
    field_simp [hj_pos.ne']
  linarith

/-- **Fixed-`k` Eventual `+ε` Truncation Bound from `v1` Collar & Strip Estimates
(`hJ_diff_trunc_of_v1_collar_and_tail`, `v1` lines 1213–1246):**
Matches `MixedPadInput.hJ_diff_trunc` (`MixedTransport.lean` lines 135–138) verbatim without any
uniform-in-`(j, Y)` moving-height hypothesis or shared `Y`-independent `δ`: from a `1 / j` collar,
`Y < j^2` strip tail `C_tail * (Lip_f + σ j)^2 / Y`, and per-fixed-height compact-core discrepancy
`δ Y j → 0` (valid beyond a `Y`-dependent threshold `J_Y`), proves
`∀ Y > 0, ∀ ε > 0, ∃ J₀, ∀ j ≥ J₀, |J_F j - J_sep j| ≤ C_tail * Lip_f^2 / Y + ε`. -/
theorem hJ_diff_trunc_of_v1_collar_and_tail
    {Lip_f C_collar C_tail : ℝ}
    (hLip_f : 0 ≤ Lip_f) (hC_tail : 0 ≤ C_tail)
    (σ J_F J_sep : ℕ → ℝ)
    (δ : ℝ → ℕ → ℝ)
    (hσ_nn : ∀ j, 0 ≤ σ j)
    (hσ_tendsto : ∀ ε : ℝ, 0 < ε → ∃ J₀ : ℕ, ∀ j : ℕ, J₀ ≤ j → σ j ≤ ε)
    (hδ_tendsto : ∀ Y : ℝ, 0 < Y → ∀ ε : ℝ, 0 < ε → ∃ J₀ : ℕ, ∀ j : ℕ, J₀ ≤ j → δ Y j ≤ ε)
    (hcollar_strip : ∀ Y : ℝ, 0 < Y → ∃ J_Y : ℕ, ∀ j : ℕ, J_Y ≤ j → 1 ≤ j → Y < (j : ℝ) ^ 2 →
      |J_F j - J_sep j| ≤ C_collar / (j : ℝ) + C_tail * (Lip_f + σ j) ^ 2 / Y + δ Y j) :
    ∀ Y : ℝ, 0 < Y → ∀ ε : ℝ, 0 < ε →
      ∃ J₀ : ℕ, ∀ j : ℕ, J₀ ≤ j →
        |J_F j - J_sep j| ≤ C_tail * Lip_f ^ 2 / Y + ε := by
  intro Y hY ε hε
  -- Choose `η > 0` small enough that `C_tail * (2 * Lip_f * η + η^2) / Y ≤ ε / 3`
  let D : ℝ := C_tail * (2 * Lip_f + 1) / Y + 1
  have hD_pos : 0 < D := by dsimp [D]; positivity
  let η : ℝ := min 1 ((ε / 3) / D)
  have hη_pos : 0 < η := lt_min zero_lt_one (by positivity)
  have hη_le1 : η ≤ 1 := min_le_left _ _
  have hη_leD : η ≤ (ε / 3) / D := min_le_right _ _
  rcases hσ_tendsto η hη_pos with ⟨J₁, hJ₁⟩
  rcases hδ_tendsto Y hY (ε / 3) (by linarith) with ⟨J₂, hJ₂⟩
  rcases hcollar_strip Y hY with ⟨J_Y, hJY⟩
  -- Choose `J₃ ≥ 1` large enough that `Y < J₃^2`, `C_collar / J₃ ≤ ε / 3`, and `J_Y ≤ J₃`
  let J₃ : ℕ := max J_Y (max 1 (max (Nat.ceil (Real.sqrt Y) + 1) (Nat.ceil (3 * C_collar / ε) + 1)))
  refine ⟨max J₃ (max J₁ J₂), fun j hj => ?_⟩
  have hj₃ : J₃ ≤ j := (le_max_left _ _).trans hj
  have hj₁ : J₁ ≤ j := (le_max_left _ _).trans ((le_max_right _ _).trans hj)
  have hj₂ : J₂ ≤ j := (le_max_right _ _).trans ((le_max_right _ _).trans hj)
  have hjY : J_Y ≤ j := (le_max_left _ _).trans hj₃
  have hj₃' : max 1 (max (Nat.ceil (Real.sqrt Y) + 1) (Nat.ceil (3 * C_collar / ε) + 1)) ≤ j :=
    (le_max_right _ _).trans hj₃
  have hj_ge1 : 1 ≤ j := (le_max_left _ _).trans hj₃'
  have hj_pos : (0 : ℝ) < (j : ℝ) := Nat.cast_pos.mpr hj_ge1
  have hY_lt_sq : Y < (j : ℝ) ^ 2 := by
    have hsqrt_lt : Real.sqrt Y < (j : ℝ) := by
      have h1 : Real.sqrt Y ≤ (Nat.ceil (Real.sqrt Y) : ℝ) := Nat.le_ceil _
      have h2 : (Nat.ceil (Real.sqrt Y) : ℝ) + 1 ≤ (j : ℝ) := by
        exact_mod_cast ((le_max_left _ _).trans ((le_max_right _ _).trans hj₃'))
      linarith
    have hsq := sq_lt_sq' (by linarith [Real.sqrt_nonneg Y]) hsqrt_lt
    rwa [Real.sq_sqrt hY.le] at hsq
  have hcol_le : C_collar / (j : ℝ) ≤ ε / 3 := by
    have h3 : 3 * C_collar / ε ≤ (j : ℝ) := by
      have h1 : 3 * C_collar / ε ≤ (Nat.ceil (3 * C_collar / ε) : ℝ) := Nat.le_ceil _
      have h2 : (Nat.ceil (3 * C_collar / ε) : ℝ) + 1 ≤ (j : ℝ) := by
        exact_mod_cast ((le_max_right _ _).trans ((le_max_right _ _).trans hj₃'))
      linarith
    rw [div_le_iff₀ hj_pos]
    have hmul := mul_le_mul_of_nonneg_left h3 (by linarith : (0 : ℝ) ≤ ε / 3)
    have heq : ε / 3 * (3 * C_collar / ε) = C_collar := by field_simp [hε.ne']
    linarith
  have hσ_le_η : σ j ≤ η := hJ₁ j hj₁
  have hσ_sq_diff : C_tail * ((Lip_f + σ j) ^ 2 - Lip_f ^ 2) / Y ≤ ε / 3 := by
    have h1 : (Lip_f + σ j) ^ 2 - Lip_f ^ 2 ≤ (2 * Lip_f + 1) * η := by
      have hσ_le1 : σ j ≤ 1 := hσ_le_η.trans hη_le1
      have hσ_sq : (σ j) ^ 2 ≤ η := by nlinarith [hσ_nn j]
      nlinarith [hσ_nn j]
    have h2 : C_tail * ((Lip_f + σ j) ^ 2 - Lip_f ^ 2) / Y ≤
        (C_tail * (2 * Lip_f + 1) / Y) * η := by
      have hmul := mul_le_mul_of_nonneg_left h1 hC_tail
      have hdiv := div_le_div_of_nonneg_right hmul hY.le
      linarith [show C_tail * ((2 * Lip_f + 1) * η) / Y =
        (C_tail * (2 * Lip_f + 1) / Y) * η by ring]
    have h3 : (C_tail * (2 * Lip_f + 1) / Y) * η ≤ D * η := by
      dsimp [D]; nlinarith
    have h4 : D * η ≤ ε / 3 := by
      have hmul := mul_le_mul_of_nonneg_left hη_leD hD_pos.le
      have heq : D * ((ε / 3) / D) = ε / 3 := by field_simp [hD_pos.ne']
      linarith
    linarith
  have hδ_le : δ Y j ≤ ε / 3 := hJ₂ j hj₂
  have hbase := hJY j hjY hj_ge1 hY_lt_sq
  have hrew : C_tail * (Lip_f + σ j) ^ 2 / Y =
      C_tail * Lip_f ^ 2 / Y + C_tail * ((Lip_f + σ j) ^ 2 - Lip_f ^ 2) / Y := by ring
  linarith

end CollarAndTailPart3

/-! #### Part 4: End-to-End `MixedPadInput` Assembly & Concrete Non-Vacuity Witness -/

section EndToEndAssemblyPart4

/-- **Completion Convergence from Dense Localized Eventual Geometric Steps
(`v1` lines 1002–1009, 1041–1048):**
Suppose `approx j : PadPt → CappedPt` is nonexpansive (`dist (approx j u) (approx j v) ≤ padDist u v`),
`CappedPt` is complete, and on a dense subset `IsLocalized : PadPt → Prop`, each localized point `u`
has geometric steps `dist (approx (k + 1) u) (approx k u) ≤ C₂ * exp (-c₂ * k)` starting beyond a
point-dependent threshold `J_loc`. Then:
1. On every localized point `u`, `approx · u` converges to a limit `x` with exponential tail
   `dist (approx j u) x ≤ (C₂ / (1 - exp (-c₂))) * exp (-c₂ * j)` for all `j ≥ J_loc`;
2. On EVERY point `v : PadPt` of the completion (with NO geometric rate assumed at `v`!),
   `approx · v` is Cauchy and converges in `CappedPt` by contraction and completeness. -/
theorem cauchy_limit_on_completion_of_dense_localized_geom
    {PadPt CappedPt : Type*} [MetricSpace CappedPt] [CompleteSpace CappedPt]
    (padDist : PadPt → PadPt → ℝ)
    (hpadDist_symm : ∀ u v, padDist u v = padDist v u)
    (IsLocalized : PadPt → Prop)
    (hLocalized_dense : ∀ v : PadPt, ∀ ε : ℝ, 0 < ε → ∃ u : PadPt, IsLocalized u ∧ padDist u v ≤ ε)
    (approx : ℕ → PadPt → CappedPt)
    (hApprox_nonexp : ∀ (j : ℕ) (u v : PadPt), dist (approx j u) (approx j v) ≤ padDist u v)
    (hApprox_geom_loc : ∀ u : PadPt, IsLocalized u →
      ∃ (J_loc : ℕ) (C₂ c₂ : ℝ), 0 ≤ C₂ ∧ 0 < c₂ ∧
        ∀ k : ℕ, J_loc ≤ k → dist (approx (k + 1) u) (approx k u) ≤ C₂ * Real.exp (-c₂ * (k : ℝ))) :
    (∀ u : PadPt, IsLocalized u →
      ∃ (J_loc : ℕ) (C₂ c₂ : ℝ) (x : CappedPt), 0 ≤ C₂ ∧ 0 < c₂ ∧
        Filter.Tendsto (fun j => approx j u) Filter.atTop (nhds x) ∧
        ∀ j : ℕ, J_loc ≤ j →
          dist (approx j u) x ≤ (C₂ / (1 - Real.exp (-c₂))) * Real.exp (-c₂ * (j : ℝ))) ∧
    (∀ v : PadPt, CauchySeq (fun j => approx j v) ∧
      ∃ x : CappedPt, Filter.Tendsto (fun j => approx j v) Filter.atTop (nhds x)) := by
  have hloc : ∀ u : PadPt, IsLocalized u →
      ∃ (J_loc : ℕ) (C₂ c₂ : ℝ) (x : CappedPt), 0 ≤ C₂ ∧ 0 < c₂ ∧
        Filter.Tendsto (fun j => approx j u) Filter.atTop (nhds x) ∧
        ∀ j : ℕ, J_loc ≤ j →
          dist (approx j u) x ≤ (C₂ / (1 - Real.exp (-c₂))) * Real.exp (-c₂ * (j : ℝ)) := by
    intro u hu
    rcases hApprox_geom_loc u hu with ⟨J_loc, C₂, c₂, hC₂, hc₂, hstep⟩
    let C₂' : ℝ := C₂ * Real.exp (-c₂ * (J_loc : ℝ))
    have hC₂' : 0 ≤ C₂' := by dsimp [C₂']; positivity
    have hstep_shift : ∀ r : ℕ,
        dist (approx (J_loc + (r + 1)) u) (approx (J_loc + r) u) ≤ C₂' * Real.exp (-c₂ * (r : ℝ)) := by
      intro r
      have h1 := hstep (J_loc + r) (Nat.le_add_right J_loc r)
      have heq : J_loc + (r + 1) = (J_loc + r) + 1 := by omega
      rw [heq]
      have hexp : C₂ * Real.exp (-c₂ * ((J_loc + r : ℕ) : ℝ)) = C₂' * Real.exp (-c₂ * (r : ℝ)) := by
        dsimp [C₂']
        rw [mul_assoc, ← Real.exp_add]
        congr 2; push_cast; ring
      rwa [hexp] at h1
    rcases (cauchy_limit_and_tail_of_geom_step (fun r => approx (J_loc + r) u) hC₂' hc₂ hstep_shift).2 with
      ⟨x, hx_shift, htail_shift⟩
    have hx : Filter.Tendsto (fun j => approx j u) Filter.atTop (nhds x) := by
      rw [Metric.tendsto_atTop] at hx_shift ⊢
      intro ε hε
      rcases hx_shift ε hε with ⟨R, hR⟩
      refine ⟨J_loc + R, fun j hj => ?_⟩
      have h := hR (j - J_loc) (by omega)
      rwa [Nat.add_sub_cancel' (by omega)] at h
    refine ⟨J_loc, C₂, c₂, x, hC₂, hc₂, hx, fun j hj => ?_⟩
    have h := htail_shift (j - J_loc)
    rw [Nat.add_sub_cancel' hj] at h
    have hexp_eq : (C₂' / (1 - Real.exp (-c₂))) * Real.exp (-c₂ * ((j - J_loc : ℕ) : ℝ)) =
        (C₂ / (1 - Real.exp (-c₂))) * Real.exp (-c₂ * (j : ℝ)) := by
      dsimp [C₂']
      have hsub : ((j - J_loc : ℕ) : ℝ) = (j : ℝ) - (J_loc : ℝ) := Nat.cast_sub hj
      rw [hsub]
      calc (C₂ * Real.exp (-c₂ * (J_loc : ℝ)) / (1 - Real.exp (-c₂))) *
              Real.exp (-c₂ * ((j : ℝ) - (J_loc : ℝ)))
          = (C₂ / (1 - Real.exp (-c₂))) *
              (Real.exp (-c₂ * (J_loc : ℝ)) * Real.exp (-c₂ * ((j : ℝ) - (J_loc : ℝ)))) := by ring
        _ = (C₂ / (1 - Real.exp (-c₂))) * Real.exp (-c₂ * (j : ℝ)) := by
              rw [← Real.exp_add]; congr 2; ring
    rwa [hexp_eq] at h
  refine ⟨hloc, fun v => ?_⟩
  have hcauchy : CauchySeq (fun j => approx j v) := by
    rw [Metric.cauchySeq_iff]
    intro ε hε
    rcases hLocalized_dense v (ε / 4) (by linarith) with ⟨u, hu, huv⟩
    rcases hloc u hu with ⟨_, _, _, x, _, _, hxu, _⟩
    rcases Metric.tendsto_atTop.mp hxu (ε / 4) (by linarith) with ⟨J₀, hJ₀⟩
    refine ⟨J₀, fun j hj k hk => ?_⟩
    have hju : dist (approx j v) (approx j u) ≤ ε / 4 := by
      calc dist (approx j v) (approx j u) ≤ padDist v u := hApprox_nonexp j v u
        _ = padDist u v := hpadDist_symm v u
        _ ≤ ε / 4 := huv
    have huk : dist (approx k u) (approx k v) ≤ ε / 4 :=
      (hApprox_nonexp k u v).trans huv
    have hjx : dist (approx j u) x < ε / 4 := hJ₀ j hj
    have hkx : dist (approx k u) x < ε / 4 := hJ₀ k hk
    have hjk : dist (approx j u) (approx k u) < ε / 2 := by
      have htri := dist_triangle (approx j u) x (approx k u)
      rw [dist_comm x (approx k u)] at htri
      linarith
    have htri1 := dist_triangle (approx j v) (approx j u) (approx k v)
    have htri2 := dist_triangle (approx j u) (approx k u) (approx k v)
    linarith
  exact ⟨hcauchy, cauchySeq_tendsto_of_complete hcauchy⟩

/-- **Concrete `v1` §§4.1–4.2 Finite-Scale Mixed-Extension Input (`V1MixedExtensionInput`):**
Bundles the finite-scale inputs of `v1` lines 1002–1264 WITHOUT pre-assuming `rho`,
`hApprox_tendsto`, `hsigma_tendsto`, or `hJ_diff_trunc`, and WITHOUT requiring a geometric rate
on completed (non-localized) points:
- Complete metric space `CappedPt` + dense localized subset `IsLocalized` with point-dependent
  threshold `J_loc` and geometric steps `dist (approx (k+1) u) (approx k u) ≤ C₂ exp(-c₂ k)` for
  `k ≥ J_loc` (deriving `rho` and `hApprox_tendsto` on the entire completion `PadPt` via
  `cauchy_limit_on_completion_of_dense_localized_geom`);
- `1`-Lipschitz `cappedTensor`, isometric `cappedAct`, nonexpansive `binProj`, and finite-cutoff
  compatibility `approx j (padTensor u v) ≈ cappedTensor (approx j u) (approx j v)`,
  `approx j (padAct g v) ≈ cappedAct g (approx j v)`, and fixed-scale binary identification
  `binProj (approx j v) → binRes v`;
- Exact `v1` line 1206 polynomial-carry `σ_j ≤ C_sig * (1 + 2 j^2) * e_j`
  (deriving `hsigma_tendsto` via `sigma_tendsto_zero_of_v1_poly_carry`);
- Exact `v1` lines 1213–1246 collar + `Y < j^2` strip bound with per-fixed-height compact-core
  discrepancy `delta_core Y j → 0` and per-height threshold `J_Y`:
  `∀ Y > 0, ∃ J_Y, ∀ j ≥ J_Y, 1 ≤ j → Y < j^2 → |J_F j - J_sep j| ≤ C_collar / j + C_tail * (Lip_f + σ j)^2 / Y + delta_core Y j`
  (deriving `hJ_diff_trunc` via `hJ_diff_trunc_of_v1_collar_and_tail`). -/
structure V1MixedExtensionInput where
  ℓ : ℕ
  m : ℕ
  T : ℝ
  hℓ : 3 ≤ ℓ
  hm : 0 < m
  hT : 0 < T
  PadPt : Type
  CappedPt : Type
  instMetricCapped : MetricSpace CappedPt
  instCompleteCapped : CompleteSpace CappedPt
  BinPt : Type
  padDist : PadPt → PadPt → ℝ
  hpadDist_symm : ∀ u v, padDist u v = padDist v u
  IsLocalized : PadPt → Prop
  hLocalized_dense : ∀ v : PadPt, ∀ ε : ℝ, 0 < ε → ∃ u : PadPt, IsLocalized u ∧ padDist u v ≤ ε
  binDist : BinPt → BinPt → ℝ
  hbinDist_eq_zero : ∀ x y, binDist x y = 0 → x = y
  hbinDist_nonneg : ∀ x y, 0 ≤ binDist x y
  hbinDist_symm : ∀ x y, binDist x y = binDist y x
  hbinDist_tri : ∀ x y z, binDist x z ≤ binDist x y + binDist y z
  Unimod : Type
  padTensor : PadPt → PadPt → PadPt
  cappedTensor : CappedPt → CappedPt → CappedPt
  hcappedTensor_lip : ∀ x₁ x₂ y₁ y₂ : CappedPt,
    let _ := instMetricCapped
    dist (cappedTensor x₁ y₁) (cappedTensor x₂ y₂) ≤ dist x₁ x₂ + dist y₁ y₂
  padAct : Unimod → PadPt → PadPt
  cappedAct : Unimod → CappedPt → CappedPt
  hcappedAct_isom : ∀ (g : Unimod) (x y : CappedPt),
    let _ := instMetricCapped
    dist (cappedAct g x) (cappedAct g y) = dist x y
  binProj : CappedPt → BinPt
  binRes : PadPt → BinPt
  hbinProj_nonexp : ∀ x y : CappedPt,
    let _ := instMetricCapped
    binDist (binProj x) (binProj y) ≤ dist x y
  approx : ℕ → PadPt → CappedPt
  hApprox_nonexp : ∀ (j : ℕ) (u v : PadPt),
    let _ := instMetricCapped
    dist (approx j u) (approx j v) ≤ padDist u v
  hApprox_geom_step_loc : ∀ u : PadPt, IsLocalized u →
    let _ := instMetricCapped
    ∃ (J_loc : ℕ) (C₂ c₂ : ℝ), 0 ≤ C₂ ∧ 0 < c₂ ∧
      ∀ k : ℕ, J_loc ≤ k → dist (approx (k + 1) u) (approx k u) ≤ C₂ * Real.exp (-c₂ * (k : ℝ))
  hApprox_tensor_fin : ∀ (u v : PadPt), ∀ ε : ℝ, 0 < ε →
    let _ := instMetricCapped
    ∃ J₀ : ℕ, ∀ j : ℕ, J₀ ≤ j →
      dist (approx j (padTensor u v)) (cappedTensor (approx j u) (approx j v)) ≤ ε
  hApprox_equiv_fin : ∀ (g : Unimod) (v : PadPt), ∀ ε : ℝ, 0 < ε →
    let _ := instMetricCapped
    ∃ J₀ : ℕ, ∀ j : ℕ, J₀ ≤ j →
      dist (approx j (padAct g v)) (cappedAct g (approx j v)) ≤ ε
  hApprox_bin : ∀ (v : PadPt), ∀ ε : ℝ, 0 < ε →
    ∃ J₀ : ℕ, ∀ j : ℕ, J₀ ≤ j → binDist (binProj (approx j v)) (binRes v) ≤ ε
  Lip_f : ℝ
  J_f : ℝ
  hLip_f : 0 ≤ Lip_f
  hJ_f : 0 ≤ J_f
  Lip_res : ℝ
  J_res : ℝ
  J_F : ℕ → ℝ
  J_PF : ℕ → ℝ
  J_sep : ℕ → ℝ
  sigma : ℕ → ℝ
  hsigma_nn : ∀ j : ℕ, 0 ≤ sigma j
  C_sig : ℝ
  C_e : ℝ
  c_e : ℝ
  hC_sig : 0 ≤ C_sig
  hC_e : 0 ≤ C_e
  hc_e : 0 < c_e
  hsigma_v1_poly_carry : ∀ j : ℕ,
    sigma j ≤ C_sig * (1 + 2 * (j : ℝ) ^ 2) *
      (C_e * (Real.exp (-c_e * (j : ℝ)) +
        Real.sqrt ((1 + (j : ℝ) + (m : ℝ) * Real.log (ℓ : ℝ)) *
          (2 : ℝ) ^ (-(j : ℝ) / 2))))
  hLip_from_nonexp : ∀ j : ℕ, Lip_res ≤ Lip_f + sigma j
  hJ_sep_tendsto : ∀ ε : ℝ, 0 < ε → ∃ J₀ : ℕ, ∀ j : ℕ, J₀ ≤ j → |J_sep j - J_f| ≤ ε
  C_collar : ℝ
  C_tail : ℝ
  hC_collar : 0 ≤ C_collar
  hC_tail : 0 ≤ C_tail
  delta_core : ℝ → ℕ → ℝ
  hdelta_core_tendsto : ∀ Y : ℝ, 0 < Y → ∀ ε : ℝ, 0 < ε →
    ∃ J₀ : ℕ, ∀ j : ℕ, J₀ ≤ j → delta_core Y j ≤ ε
  hJ_collar_strip : ∀ Y : ℝ, 0 < Y → ∃ J_Y : ℕ, ∀ j : ℕ, J_Y ≤ j → 1 ≤ j → Y < (j : ℝ) ^ 2 →
    |J_F j - J_sep j| ≤ C_collar / (j : ℝ) + C_tail * (Lip_f + sigma j) ^ 2 / Y + delta_core Y j
  hGrading_noninc : ∀ j : ℕ, J_PF j ≤ J_F j
  hLSC : ∀ L : ℝ, (∀ ε : ℝ, 0 < ε → ∃ J₀ : ℕ, ∀ j : ℕ, J₀ ≤ j → J_PF j ≤ L + ε) →
    J_res ≤ L

/-- Derived limiting restriction `rho v = lim_{j → ∞} approx j v` on the ENTIRE completion
`inp.PadPt`, constructed from completeness + `cauchy_limit_on_completion_of_dense_localized_geom`
(requiring geometric steps only on the dense `inp.IsLocalized` subset beyond `J_loc`). -/
noncomputable def V1MixedExtensionInput.derivedRho (inp : V1MixedExtensionInput) (v : inp.PadPt) :
    inp.CappedPt :=
  letI := inp.instMetricCapped
  letI := inp.instCompleteCapped
  Classical.choose
    ((cauchy_limit_on_completion_of_dense_localized_geom inp.padDist inp.hpadDist_symm
      inp.IsLocalized inp.hLocalized_dense inp.approx inp.hApprox_nonexp
      inp.hApprox_geom_step_loc).2 v).2

lemma V1MixedExtensionInput.derivedRho_tendsto (inp : V1MixedExtensionInput) (v : inp.PadPt) :
    let _ := inp.instMetricCapped
    Filter.Tendsto (fun j => inp.approx j v) Filter.atTop (nhds (inp.derivedRho v)) := by
  let _ := inp.instMetricCapped
  let _ := inp.instCompleteCapped
  exact Classical.choose_spec
    ((cauchy_limit_on_completion_of_dense_localized_geom inp.padDist inp.hpadDist_symm
      inp.IsLocalized inp.hLocalized_dense inp.approx inp.hApprox_nonexp
      inp.hApprox_geom_step_loc).2 v).2

/-- **End-to-End `MixedPadInput` Construction from `v1` §§4.1–4.2 Finite-Scale Data
(`mkMixedPadInput_of_v1_mixed_extension`):**
Derives `rho`, `hApprox_tendsto`, `hApprox_tensor`, `hApprox_equiv`, `hsigma_tendsto`, and
`hJ_diff_trunc` cleanly from `V1MixedExtensionInput`. -/
noncomputable def mkMixedPadInput_of_v1_mixed_extension
    (inp : V1MixedExtensionInput) : MixedPadInput where
  ℓ := inp.ℓ
  m := inp.m
  T := inp.T
  hℓ := inp.hℓ
  hm := inp.hm
  hT := inp.hT
  PadPt := inp.PadPt
  CappedPt := inp.CappedPt
  BinPt := inp.BinPt
  padDist := inp.padDist
  cappedDist := letI := inp.instMetricCapped; dist
  binDist := inp.binDist
  hcappedDist_eq_zero := fun x y h => letI := inp.instMetricCapped; dist_eq_zero.mp h
  hcappedDist_nonneg := fun x y => letI := inp.instMetricCapped; dist_nonneg
  hcappedDist_symm := fun x y => letI := inp.instMetricCapped; dist_comm x y
  hcappedDist_tri := fun x y z => letI := inp.instMetricCapped; dist_triangle x y z
  hbinDist_eq_zero := inp.hbinDist_eq_zero
  hbinDist_nonneg := inp.hbinDist_nonneg
  hbinDist_symm := inp.hbinDist_symm
  hbinDist_tri := inp.hbinDist_tri
  Unimod := inp.Unimod
  padTensor := inp.padTensor
  cappedTensor := inp.cappedTensor
  padAct := inp.padAct
  cappedAct := inp.cappedAct
  binProj := inp.binProj
  binRes := inp.binRes
  hbinProj_nonexp := inp.hbinProj_nonexp
  rho := inp.derivedRho
  approx := inp.approx
  hApprox_tendsto := fun v ε hε => by
    let _ := inp.instMetricCapped
    rcases Metric.tendsto_atTop.mp (inp.derivedRho_tendsto v) ε hε with ⟨J₀, hJ₀⟩
    exact ⟨J₀, fun j hj => (hJ₀ j hj).le⟩
  hApprox_nonexp := inp.hApprox_nonexp
  hApprox_tensor := fun u v ε hε => by
    let _ := inp.instMetricCapped
    rcases inp.hApprox_tensor_fin u v (ε / 3) (by linarith) with ⟨J₁, hJ₁⟩
    rcases Metric.tendsto_atTop.mp (inp.derivedRho_tendsto u) (ε / 3) (by linarith) with ⟨J₂, hJ₂⟩
    rcases Metric.tendsto_atTop.mp (inp.derivedRho_tendsto v) (ε / 3) (by linarith) with ⟨J₃, hJ₃⟩
    refine ⟨max J₁ (max J₂ J₃), fun j hj => ?_⟩
    have h1 := hJ₁ j ((le_max_left _ _).trans hj)
    have h2 := (hJ₂ j ((le_max_left _ _).trans ((le_max_right _ _).trans hj))).le
    have h3 := (hJ₃ j ((le_max_right _ _).trans ((le_max_right _ _).trans hj))).le
    have hlip := inp.hcappedTensor_lip (inp.approx j u) (inp.derivedRho u)
      (inp.approx j v) (inp.derivedRho v)
    have htri := dist_triangle (inp.approx j (inp.padTensor u v))
      (inp.cappedTensor (inp.approx j u) (inp.approx j v))
      (inp.cappedTensor (inp.derivedRho u) (inp.derivedRho v))
    linarith
  hApprox_equiv := fun g v ε hε => by
    let _ := inp.instMetricCapped
    rcases inp.hApprox_equiv_fin g v (ε / 2) (by linarith) with ⟨J₁, hJ₁⟩
    rcases Metric.tendsto_atTop.mp (inp.derivedRho_tendsto v) (ε / 2) (by linarith) with ⟨J₂, hJ₂⟩
    refine ⟨max J₁ J₂, fun j hj => ?_⟩
    have h1 := hJ₁ j ((le_max_left _ _).trans hj)
    have h2 := (hJ₂ j ((le_max_right _ _).trans hj)).le
    have hisom := inp.hcappedAct_isom g (inp.approx j v) (inp.derivedRho v)
    have htri := dist_triangle (inp.approx j (inp.padAct g v))
      (inp.cappedAct g (inp.approx j v)) (inp.cappedAct g (inp.derivedRho v))
    linarith
  hApprox_bin := inp.hApprox_bin
  Lip_f := inp.Lip_f
  J_f := inp.J_f
  hLip_f := inp.hLip_f
  hJ_f := inp.hJ_f
  Lip_res := inp.Lip_res
  J_res := inp.J_res
  J_F := inp.J_F
  J_PF := inp.J_PF
  J_sep := inp.J_sep
  sigma := inp.sigma
  hsigma_tendsto := (sigma_tendsto_zero_of_v1_poly_carry inp.hC_sig inp.hC_e inp.hc_e
    inp.m (by have := inp.hℓ; omega) inp.sigma inp.hsigma_v1_poly_carry).1
  hLip_from_nonexp := inp.hLip_from_nonexp
  hJ_sep_tendsto := inp.hJ_sep_tendsto
  C_tail := inp.C_tail
  hC_tail := inp.hC_tail
  hJ_diff_trunc := hJ_diff_trunc_of_v1_collar_and_tail inp.hLip_f inp.hC_tail
    inp.sigma inp.J_F inp.J_sep inp.delta_core inp.hsigma_nn
    (sigma_tendsto_zero_of_v1_poly_carry inp.hC_sig inp.hC_e inp.hc_e
      inp.m (by have := inp.hℓ; omega) inp.sigma inp.hsigma_v1_poly_carry).1
    inp.hdelta_core_tendsto inp.hJ_collar_strip
  hGrading_noninc := inp.hGrading_noninc
  hLSC := inp.hLSC

/-- **End-to-End Lemma 4.2 Deduction from `V1MixedExtensionInput` (`lem_4_2_of_v1_mixed_extension`):**
Invokes `Proofs.lem_4_2_extra_prime_restriction_proof` on `mkMixedPadInput_of_v1_mixed_extension inp`,
yielding all 6 conclusions of Lemma 4.2 (nonexpansiveness, tensorization, unimodular equivariance,
nested binary residue recovery, `Lip_res ≤ Lip_f`, and `J_res ≤ J_f`). -/
theorem lem_4_2_of_v1_mixed_extension (inp : V1MixedExtensionInput) :
    let mp := mkMixedPadInput_of_v1_mixed_extension inp
    (∀ u v : mp.PadPt, mp.cappedDist (mp.rho u) (mp.rho v) ≤ mp.padDist u v) ∧
    (∀ u v : mp.PadPt, mp.rho (mp.padTensor u v) = mp.cappedTensor (mp.rho u) (mp.rho v)) ∧
    (∀ (g : mp.Unimod) (v : mp.PadPt), mp.rho (mp.padAct g v) = mp.cappedAct g (mp.rho v)) ∧
    (∀ v : mp.PadPt, mp.binProj (mp.rho v) = mp.binRes v) ∧
    mp.Lip_res ≤ mp.Lip_f ∧
    mp.J_res ≤ mp.J_f :=
  Proofs.lem_4_2_extra_prime_restriction_proof (mkMixedPadInput_of_v1_mixed_extension inp)

/-- **Concrete Positive-Parameter Non-Vacuity Witness (`v1_mixed_extension_witness`):**
Inhabits `V1MixedExtensionInput` on `ℝ` with `ℓ = 3`, `m = 1`, `T = 1`, `Lip_f = 1`,
`C_collar = 1`, `C_tail = 1`, `J_f = 1`, `J_res = 1`, `J_sep j = 1`, and a genuine `1 / j`
collar term `J_F j = if j = 0 then 2 else 1 + 1 / j`:
1. Satisfies all hypotheses of `V1MixedExtensionInput` (hence all 6 clauses of Lemma 4.2 via
   `lem_4_2_of_v1_mixed_extension`);
2. Explicitly violates the naive uniform-in-`(j, Y)` bound `|J_F j - J_sep j| ≤ C_tail * Lip_f^2 / Y`
   at `Y = (j : ℝ) ^ 2` for EVERY `j ≥ 2` (`1 / j > 1 / j^2`), demonstrating why `v1`'s
   eventual-in-`j` `+ε` quantifier at fixed `Y` is strictly required. -/
theorem v1_mixed_extension_witness :
    ∃ inp : V1MixedExtensionInput,
      inp.Lip_f = 1 ∧
      inp.C_collar = 1 ∧
      inp.C_tail = 1 ∧
      inp.J_f = 1 ∧
      inp.J_res ≤ inp.J_f ∧
      (∀ j : ℕ, 2 ≤ j →
        inp.C_tail * inp.Lip_f ^ 2 / ((j : ℝ) ^ 2) < |inp.J_F j - inp.J_sep j|) := by
  let inp : V1MixedExtensionInput :=
    { ℓ := 3
      m := 1
      T := 1
      hℓ := le_rfl
      hm := Nat.zero_lt_one
      hT := zero_lt_one
      PadPt := ℝ
      CappedPt := ℝ
      instMetricCapped := inferInstance
      instCompleteCapped := inferInstance
      BinPt := ℝ
      padDist := dist
      hpadDist_symm := fun _ _ => dist_comm _ _
      IsLocalized := fun _ => True
      hLocalized_dense := fun v _ hε => ⟨v, trivial, by simp [hε.le]⟩
      binDist := dist
      hbinDist_eq_zero := fun _ _ h => dist_eq_zero.mp h
      hbinDist_nonneg := fun _ _ => dist_nonneg
      hbinDist_symm := fun _ _ => dist_comm _ _
      hbinDist_tri := fun _ _ _ => dist_triangle _ _ _
      Unimod := PUnit
      padTensor := fun u v => u + v
      cappedTensor := fun u v => u + v
      hcappedTensor_lip := fun x₁ x₂ y₁ y₂ => by
        simp only [Real.dist_eq]
        have hrew : (x₁ + y₁) - (x₂ + y₂) = (x₁ - x₂) + (y₁ - y₂) := by ring
        rw [hrew]
        exact abs_add_le _ _
      padAct := fun _ v => v
      cappedAct := fun _ v => v
      hcappedAct_isom := fun _ _ _ => rfl
      binProj := id
      binRes := id
      hbinProj_nonexp := fun _ _ => le_rfl
      approx := fun j v => v + Real.exp (-(j : ℝ))
      hApprox_nonexp := fun j u v => by
        simp only [Real.dist_eq]
        have hrew : (u + Real.exp (-(j : ℝ))) - (v + Real.exp (-(j : ℝ))) = u - v := by ring
        rw [hrew]
      hApprox_geom_step_loc := fun v _ => ⟨0, 1, 1, zero_le_one, zero_lt_one, fun k _ => by
        simp only [Real.dist_eq, one_mul, neg_one_mul]
        have hrew : (v + Real.exp (-((k + 1 : ℕ) : ℝ))) - (v + Real.exp (-(k : ℝ))) =
            -(Real.exp (-(k : ℝ)) - Real.exp (-((k + 1 : ℕ) : ℝ))) := by ring
        rw [hrew, abs_neg]
        have hle : Real.exp (-((k + 1 : ℕ) : ℝ)) ≤ Real.exp (-(k : ℝ)) := by
          apply Real.exp_le_exp.mpr; push_cast; linarith
        rw [abs_of_nonneg (sub_nonneg.mpr hle)]
        linarith [Real.exp_pos (-((k + 1 : ℕ) : ℝ))]⟩
      hApprox_tensor_fin := fun u v ε hε => by
        have hexp : Filter.Tendsto (fun j : ℕ => Real.exp (-(j : ℝ))) Filter.atTop (nhds 0) :=
          Real.tendsto_exp_atBot.comp (Filter.tendsto_neg_atTop_atBot.comp tendsto_natCast_atTop_atTop)
        rcases Metric.tendsto_atTop.mp hexp ε hε with ⟨J₀, hJ₀⟩
        refine ⟨J₀, fun j hj => ?_⟩
        simp only [Real.dist_eq]
        have hrew : (u + v + Real.exp (-(j : ℝ))) -
            (u + Real.exp (-(j : ℝ)) + (v + Real.exp (-(j : ℝ)))) = -Real.exp (-(j : ℝ)) := by ring
        rw [hrew, abs_neg]
        have h1 := hJ₀ j hj
        rw [Real.dist_eq, sub_zero] at h1
        exact h1.le
      hApprox_equiv_fin := fun _ _ _ hε => ⟨0, fun _ _ => by simp [hε.le]⟩
      hApprox_bin := fun v ε hε => by
        have hexp : Filter.Tendsto (fun j : ℕ => Real.exp (-(j : ℝ))) Filter.atTop (nhds 0) :=
          Real.tendsto_exp_atBot.comp (Filter.tendsto_neg_atTop_atBot.comp tendsto_natCast_atTop_atTop)
        rcases Metric.tendsto_atTop.mp hexp ε hε with ⟨J₀, hJ₀⟩
        refine ⟨J₀, fun j hj => ?_⟩
        simp only [id, Real.dist_eq, add_sub_cancel_left]
        have h1 := hJ₀ j hj
        rw [Real.dist_eq, sub_zero] at h1
        exact h1.le
      Lip_f := 1
      J_f := 1
      hLip_f := zero_le_one
      hJ_f := zero_le_one
      Lip_res := 1
      J_res := 1
      J_F := fun j => if j = 0 then 2 else 1 + 1 / (j : ℝ)
      J_PF := fun j => if j = 0 then 2 else 1 + 1 / (j : ℝ)
      J_sep := fun _ => 1
      sigma := fun j => (1 + 2 * (j : ℝ) ^ 2) * Real.exp (-(j : ℝ))
      hsigma_nn := fun j => by positivity
      C_sig := 1
      C_e := 1
      c_e := 1
      hC_sig := zero_le_one
      hC_e := zero_le_one
      hc_e := zero_lt_one
      hsigma_v1_poly_carry := fun j => by
        simp only [one_mul, neg_one_mul]
        have hlog3 : 0 ≤ Real.log (3 : ℝ) := Real.log_nonneg (by norm_num)
        have hsq : 0 ≤ Real.sqrt ((1 + (j : ℝ) + (1 : ℝ) * Real.log (3 : ℝ)) *
            (2 : ℝ) ^ (-(j : ℝ) / 2)) := Real.sqrt_nonneg _
        nlinarith [show (0 : ℝ) ≤ 1 + 2 * (j : ℝ) ^ 2 by positivity]
      hLip_from_nonexp := fun j => by
        have : (0 : ℝ) ≤ (1 + 2 * (j : ℝ) ^ 2) * Real.exp (-(j : ℝ)) := by positivity
        linarith
      hJ_sep_tendsto := fun ε hε => ⟨0, fun _ _ => by simp [hε.le]⟩
      C_collar := 1
      C_tail := 1
      hC_collar := zero_le_one
      hC_tail := zero_le_one
      delta_core := fun Y j => if Y ≥ (j : ℝ) then 1 else 0
      hdelta_core_tendsto := fun Y _ ε hε =>
        ⟨Nat.floor Y + 1, fun j hj => by
          have hgt : Y < (j : ℝ) := by
            have h1 : Y < (Nat.floor Y : ℝ) + 1 := Nat.lt_floor_add_one Y
            have h2 : (Nat.floor Y : ℝ) + 1 ≤ (j : ℝ) := by exact_mod_cast hj
            linarith
          have hnot : ¬ (Y ≥ (j : ℝ)) := not_le.mpr hgt
          simp [hnot, hε.le]⟩
      hJ_collar_strip := fun Y hY => ⟨0, fun j _ hj _ => by
        have hj0 : j ≠ 0 := by omega
        simp only [hj0, ↓reduceIte, add_sub_cancel_left]
        have hj_pos : (0 : ℝ) < (j : ℝ) := Nat.cast_pos.mpr hj
        rw [abs_of_pos (one_div_pos.mpr hj_pos)]
        have htail_nn : 0 ≤ 1 * (1 + (1 + 2 * (j : ℝ) ^ 2) * Real.exp (-(j : ℝ))) ^ 2 / Y := by
          positivity
        have hdel_nn : 0 ≤ (if Y ≥ (j : ℝ) then (1 : ℝ) else 0) := by split_ifs <;> norm_num
        linarith⟩
      hGrading_noninc := fun _ => le_rfl
      hLSC := fun L hL => by
        apply le_of_forall_pos_le_add
        intro ε hε
        rcases hL ε hε with ⟨J₀, hJ₀⟩
        have h := hJ₀ (max 1 J₀) (le_max_right _ _)
        have hne : max 1 J₀ ≠ 0 := by omega
        simp only [hne, ↓reduceIte] at h
        have hpos : (0 : ℝ) < 1 / ((max 1 J₀ : ℕ) : ℝ) := by positivity
        linarith }
  refine ⟨inp, rfl, rfl, rfl, rfl, (lem_4_2_of_v1_mixed_extension inp).2.2.2.2.2, fun j hj => ?_⟩
  have hj0 : j ≠ 0 := by omega
  have hj_gt1 : (1 : ℝ) < (j : ℝ) := by exact_mod_cast (by omega : 1 < j)
  have hj_pos : (0 : ℝ) < (j : ℝ) := by linarith
  change 1 * (1 : ℝ) ^ 2 / ((j : ℝ) ^ 2) < |(if j = 0 then (2 : ℝ) else 1 + 1 / (j : ℝ)) - 1|
  simp only [hj0, ↓reduceIte, add_sub_cancel_left, one_mul, one_pow]
  rw [abs_of_pos (one_div_pos.mpr hj_pos), div_lt_div_iff₀ (sq_pos_of_pos hj_pos) hj_pos]
  nlinarith

/-- **Fixed-Height-Only Core-Error Quantifier Witness (`v1_fixed_height_only_core_witness`):**
Inhabits `V1MixedExtensionInput` with the height-dependent compact-core error envelope
`delta_core Y j := if (j : ℝ) ≤ Y then 1 else 0`, proving simultaneously:
1. All `V1MixedExtensionInput` fields and Lemma 4.2 conclusions (`J_res ≤ J_f`) hold;
2. At every FIXED truncation height `Y > 0`, `delta_core Y j → 0` as `j → ∞`;
3. For EVERY `j ≥ 2`, both `Y = j` and `Y = j^2 / 2` lie strictly inside `0 < Y < j^2` yet
   `delta_core j j = 1` and `delta_core (j^2 / 2) j = 1` (testing the input quantifiers by
   excluding any common vanishing `Y`-independent majorant of the supplied core-error envelope);
4. At `Y = j^2` (`j ≥ 2`), `C_tail * Lip_f^2 / j^2 < |J_F j - J_sep j|`. -/
theorem v1_fixed_height_only_core_witness :
    ∃ inp : V1MixedExtensionInput,
      inp.Lip_f = 1 ∧
      inp.C_collar = 1 ∧
      inp.C_tail = 1 ∧
      inp.J_f = 1 ∧
      inp.J_res ≤ inp.J_f ∧
      (∀ Y : ℝ, 0 < Y → ∀ ε : ℝ, 0 < ε → ∃ J₀ : ℕ, ∀ j : ℕ, J₀ ≤ j → inp.delta_core Y j ≤ ε) ∧
      (∀ j : ℕ, 2 ≤ j →
        0 < (j : ℝ) ∧ (j : ℝ) < (j : ℝ) ^ 2 ∧ inp.delta_core (j : ℝ) j = 1 ∧
        (j : ℝ) ^ 2 / 2 < (j : ℝ) ^ 2 ∧ inp.delta_core ((j : ℝ) ^ 2 / 2) j = 1) ∧
      (∀ j : ℕ, 2 ≤ j →
        inp.C_tail * inp.Lip_f ^ 2 / ((j : ℝ) ^ 2) < |inp.J_F j - inp.J_sep j|) := by
  let inp : V1MixedExtensionInput :=
    { ℓ := 3
      m := 1
      T := 1
      hℓ := le_rfl
      hm := Nat.zero_lt_one
      hT := zero_lt_one
      PadPt := ℝ
      CappedPt := ℝ
      instMetricCapped := inferInstance
      instCompleteCapped := inferInstance
      BinPt := ℝ
      padDist := dist
      hpadDist_symm := fun _ _ => dist_comm _ _
      IsLocalized := fun _ => True
      hLocalized_dense := fun v _ hε => ⟨v, trivial, by simp [hε.le]⟩
      binDist := dist
      hbinDist_eq_zero := fun _ _ h => dist_eq_zero.mp h
      hbinDist_nonneg := fun _ _ => dist_nonneg
      hbinDist_symm := fun _ _ => dist_comm _ _
      hbinDist_tri := fun _ _ _ => dist_triangle _ _ _
      Unimod := PUnit
      padTensor := fun u v => u + v
      cappedTensor := fun u v => u + v
      hcappedTensor_lip := fun x₁ x₂ y₁ y₂ => by
        simp only [Real.dist_eq]
        have hrew : (x₁ + y₁) - (x₂ + y₂) = (x₁ - x₂) + (y₁ - y₂) := by ring
        rw [hrew]
        exact abs_add_le _ _
      padAct := fun _ v => v
      cappedAct := fun _ v => v
      hcappedAct_isom := fun _ _ _ => rfl
      binProj := id
      binRes := id
      hbinProj_nonexp := fun _ _ => le_rfl
      approx := fun j v => v + Real.exp (-(j : ℝ))
      hApprox_nonexp := fun j u v => by
        simp only [Real.dist_eq]
        have hrew : (u + Real.exp (-(j : ℝ))) - (v + Real.exp (-(j : ℝ))) = u - v := by ring
        rw [hrew]
      hApprox_geom_step_loc := fun v _ => ⟨0, 1, 1, zero_le_one, zero_lt_one, fun k _ => by
        simp only [Real.dist_eq, one_mul, neg_one_mul]
        have hrew : (v + Real.exp (-((k + 1 : ℕ) : ℝ))) - (v + Real.exp (-(k : ℝ))) =
            -(Real.exp (-(k : ℝ)) - Real.exp (-((k + 1 : ℕ) : ℝ))) := by ring
        rw [hrew, abs_neg]
        have hle : Real.exp (-((k + 1 : ℕ) : ℝ)) ≤ Real.exp (-(k : ℝ)) := by
          apply Real.exp_le_exp.mpr; push_cast; linarith
        rw [abs_of_nonneg (sub_nonneg.mpr hle)]
        linarith [Real.exp_pos (-((k + 1 : ℕ) : ℝ))]⟩
      hApprox_tensor_fin := fun u v ε hε => by
        have hexp : Filter.Tendsto (fun j : ℕ => Real.exp (-(j : ℝ))) Filter.atTop (nhds 0) :=
          Real.tendsto_exp_atBot.comp (Filter.tendsto_neg_atTop_atBot.comp tendsto_natCast_atTop_atTop)
        rcases Metric.tendsto_atTop.mp hexp ε hε with ⟨J₀, hJ₀⟩
        refine ⟨J₀, fun j hj => ?_⟩
        simp only [Real.dist_eq]
        have hrew : (u + v + Real.exp (-(j : ℝ))) -
            (u + Real.exp (-(j : ℝ)) + (v + Real.exp (-(j : ℝ)))) = -Real.exp (-(j : ℝ)) := by ring
        rw [hrew, abs_neg]
        have h1 := hJ₀ j hj
        rw [Real.dist_eq, sub_zero] at h1
        exact h1.le
      hApprox_equiv_fin := fun _ _ _ hε => ⟨0, fun _ _ => by simp [hε.le]⟩
      hApprox_bin := fun v ε hε => by
        have hexp : Filter.Tendsto (fun j : ℕ => Real.exp (-(j : ℝ))) Filter.atTop (nhds 0) :=
          Real.tendsto_exp_atBot.comp (Filter.tendsto_neg_atTop_atBot.comp tendsto_natCast_atTop_atTop)
        rcases Metric.tendsto_atTop.mp hexp ε hε with ⟨J₀, hJ₀⟩
        refine ⟨J₀, fun j hj => ?_⟩
        simp only [id, Real.dist_eq, add_sub_cancel_left]
        have h1 := hJ₀ j hj
        rw [Real.dist_eq, sub_zero] at h1
        exact h1.le
      Lip_f := 1
      J_f := 1
      hLip_f := zero_le_one
      hJ_f := zero_le_one
      Lip_res := 1
      J_res := 1
      J_F := fun j => if j = 0 then 2 else 1 + 1 / (j : ℝ)
      J_PF := fun j => if j = 0 then 2 else 1 + 1 / (j : ℝ)
      J_sep := fun _ => 1
      sigma := fun j => (1 + 2 * (j : ℝ) ^ 2) * Real.exp (-(j : ℝ))
      hsigma_nn := fun j => by positivity
      C_sig := 1
      C_e := 1
      c_e := 1
      hC_sig := zero_le_one
      hC_e := zero_le_one
      hc_e := zero_lt_one
      hsigma_v1_poly_carry := fun j => by
        simp only [one_mul, neg_one_mul]
        have hlog3 : 0 ≤ Real.log (3 : ℝ) := Real.log_nonneg (by norm_num)
        have hsq : 0 ≤ Real.sqrt ((1 + (j : ℝ) + (1 : ℝ) * Real.log (3 : ℝ)) *
            (2 : ℝ) ^ (-(j : ℝ) / 2)) := Real.sqrt_nonneg _
        nlinarith [show (0 : ℝ) ≤ 1 + 2 * (j : ℝ) ^ 2 by positivity]
      hLip_from_nonexp := fun j => by
        have : (0 : ℝ) ≤ (1 + 2 * (j : ℝ) ^ 2) * Real.exp (-(j : ℝ)) := by positivity
        linarith
      hJ_sep_tendsto := fun ε hε => ⟨0, fun _ _ => by simp [hε.le]⟩
      C_collar := 1
      C_tail := 1
      hC_collar := zero_le_one
      hC_tail := zero_le_one
      delta_core := fun Y j => if Y ≥ (j : ℝ) then 1 else 0
      hdelta_core_tendsto := fun Y _ ε hε =>
        ⟨Nat.floor Y + 1, fun j hj => by
          have hgt : Y < (j : ℝ) := by
            have h1 : Y < (Nat.floor Y : ℝ) + 1 := Nat.lt_floor_add_one Y
            have h2 : (Nat.floor Y : ℝ) + 1 ≤ (j : ℝ) := by exact_mod_cast hj
            linarith
          have hnot : ¬ (Y ≥ (j : ℝ)) := not_le.mpr hgt
          simp [hnot, hε.le]⟩
      hJ_collar_strip := fun Y hY => ⟨0, fun j _ hj _ => by
        have hj0 : j ≠ 0 := by omega
        simp only [hj0, ↓reduceIte, add_sub_cancel_left]
        have hj_pos : (0 : ℝ) < (j : ℝ) := Nat.cast_pos.mpr hj
        rw [abs_of_pos (one_div_pos.mpr hj_pos)]
        have htail_nn : 0 ≤ 1 * (1 + (1 + 2 * (j : ℝ) ^ 2) * Real.exp (-(j : ℝ))) ^ 2 / Y := by
          positivity
        have hdel_nn : 0 ≤ (if Y ≥ (j : ℝ) then (1 : ℝ) else 0) := by split_ifs <;> norm_num
        linarith⟩
      hGrading_noninc := fun _ => le_rfl
      hLSC := fun L hL => by
        apply le_of_forall_pos_le_add
        intro ε hε
        rcases hL ε hε with ⟨J₀, hJ₀⟩
        have h := hJ₀ (max 1 J₀) (le_max_right _ _)
        have hne : max 1 J₀ ≠ 0 := by omega
        simp only [hne, ↓reduceIte] at h
        have hpos : (0 : ℝ) < 1 / ((max 1 J₀ : ℕ) : ℝ) := by positivity
        linarith }
  refine ⟨inp, rfl, rfl, rfl, rfl, (lem_4_2_of_v1_mixed_extension inp).2.2.2.2.2,
    inp.hdelta_core_tendsto, fun j hj => ?_, fun j hj => ?_⟩
  · have hj2 : (2 : ℝ) ≤ (j : ℝ) := by exact_mod_cast hj
    have hj_pos : (0 : ℝ) < (j : ℝ) := by linarith
    have hj_lt_sq : (j : ℝ) < (j : ℝ) ^ 2 := by nlinarith
    have hlt : (j : ℝ) ^ 2 / 2 < (j : ℝ) ^ 2 := by nlinarith
    have hge : (j : ℝ) ^ 2 / 2 ≥ (j : ℝ) := by nlinarith
    exact ⟨hj_pos, hj_lt_sq,
      by change (if (j : ℝ) ≥ (j : ℝ) then (1 : ℝ) else 0) = 1; simp,
      hlt,
      by change (if (j : ℝ) ^ 2 / 2 ≥ (j : ℝ) then (1 : ℝ) else 0) = 1; simp [hge]⟩
  · have hj0 : j ≠ 0 := by omega
    have hj_gt1 : (1 : ℝ) < (j : ℝ) := by exact_mod_cast (by omega : 1 < j)
    have hj_pos : (0 : ℝ) < (j : ℝ) := by linarith
    change 1 * (1 : ℝ) ^ 2 / ((j : ℝ) ^ 2) < |(if j = 0 then (2 : ℝ) else 1 + 1 / (j : ℝ)) - 1|
    simp only [hj0, ↓reduceIte, add_sub_cancel_left, one_mul, one_pow]
    rw [abs_of_pos (one_div_pos.mpr hj_pos), div_lt_div_iff₀ (sq_pos_of_pos hj_pos) hj_pos]
    nlinarith

end EndToEndAssemblyPart4

/-! #### Part 5: Nested Physical-Energy Convergence, Derived Shared Scalar Remainder & Macroscopic Binary Bridge -/

section NestedPhysicalEnergyAndMacroBinaryPart5

/-- **Moving-Height Physical Core Convergence (`v1` lines 1213–1246):**
For nested nonnegative-tail physical energies `J_F j = E_F Y j + T_F Y j` and
`J_sep j = E_sep Y j + T_sep Y j` (`Y > 0`) with monotone core nesting
`A ≤ Y → E_F A j ≤ E_F Y j ∧ E_sep A j ≤ E_sep Y j` (so `0 ≤ E_F Y j - E_F A j ≤ T_F A j`),
fixed-height core convergence `∀ A > 0, |E_F A j - E_sep A j| → 0`, and eventual tail bounds
`T_F A j, T_sep A j ≤ C_tail * (Lip_f + σ j)^2 / A + C_collar / j` (for `1 ≤ j`, `A < j^2`,
`0 ≤ σ j → 0`), the actual physical core discrepancy `|E_F (YSeq j) j - E_sep (YSeq j) j|`
converges to `0` along ANY diverging height sequence `YSeq j → ∞`. -/
theorem moving_height_core_diff_tendsto_zero
    {Lip_f C_collar C_tail : ℝ}
    (hLip_f : 0 ≤ Lip_f) (hC_tail : 0 ≤ C_tail)
    (σ J_F J_sep : ℕ → ℝ)
    (E_F E_sep T_F T_sep : ℝ → ℕ → ℝ)
    (hσ_nn : ∀ j : ℕ, 0 ≤ σ j)
    (hσ_tendsto : Filter.Tendsto σ Filter.atTop (nhds 0))
    (hdecomp : ∀ Y : ℝ, 0 < Y → ∀ j : ℕ,
      J_F j = E_F Y j + T_F Y j ∧ J_sep j = E_sep Y j + T_sep Y j)
    (hT_nn : ∀ Y : ℝ, 0 < Y → ∀ j : ℕ, 0 ≤ T_F Y j ∧ 0 ≤ T_sep Y j)
    (hE_mono : ∀ A Y : ℝ, 0 < A → A ≤ Y → ∀ j : ℕ,
      E_F A j ≤ E_F Y j ∧ E_sep A j ≤ E_sep Y j)
    (hcore_tendsto : ∀ A : ℝ, 0 < A →
      Filter.Tendsto (fun j : ℕ => |E_F A j - E_sep A j|) Filter.atTop (nhds 0))
    (htail : ∀ A : ℝ, 0 < A → ∃ J_A : ℕ, ∀ j : ℕ, J_A ≤ j → 1 ≤ j → A < (j : ℝ) ^ 2 →
      T_F A j ≤ C_tail * (Lip_f + σ j) ^ 2 / A + C_collar / (j : ℝ) ∧
      T_sep A j ≤ C_tail * (Lip_f + σ j) ^ 2 / A + C_collar / (j : ℝ))
    (YSeq : ℕ → ℝ)
    (hY_tendsto : Filter.Tendsto YSeq Filter.atTop Filter.atTop) :
    Filter.Tendsto (fun j : ℕ => |E_F (YSeq j) j - E_sep (YSeq j) j|) Filter.atTop (nhds 0) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  let M_tail : ℝ := C_tail * (Lip_f + 1) ^ 2
  have hM_nn : 0 ≤ M_tail := by dsimp [M_tail]; positivity
  let A : ℝ := max 1 (8 * (M_tail + 1) / ε)
  have hA_pos : 0 < A := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  have hA_tail : 2 * M_tail / A ≤ ε / 4 := by
    have hA_ge : 8 * (M_tail + 1) / ε ≤ A := le_max_right _ _
    have h1 : 8 * M_tail ≤ ε * A := by
      have hmul := mul_le_mul_of_nonneg_left hA_ge hε.le
      rw [mul_div_cancel₀ _ hε.ne'] at hmul
      linarith
    rw [div_le_div_iff₀ hA_pos (by norm_num : (0 : ℝ) < 4)]
    linarith
  rcases htail A hA_pos with ⟨J_A, hJ_A⟩
  rcases Metric.tendsto_atTop.mp (hcore_tendsto A hA_pos) (ε / 4) (by positivity) with ⟨J_core, hJ_core⟩
  rcases Metric.tendsto_atTop.mp hσ_tendsto 1 zero_lt_one with ⟨J_σ, hJ_σ⟩
  rcases Filter.eventually_atTop.mp (Filter.tendsto_atTop.mp hY_tendsto A) with ⟨J_Y, hJ_Y⟩
  let J_sq : ℕ := Nat.ceil A + 2
  let J_col : ℕ := Nat.ceil (8 * (C_collar + 1) / ε) + 1
  refine ⟨max (max J_A J_core) (max (max J_σ J_Y) (max J_sq J_col)), fun j hj => ?_⟩
  have hj_A : J_A ≤ j := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hj
  have hj_core : J_core ≤ j := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hj
  have hj_σ : J_σ ≤ j :=
    le_trans (le_trans (le_max_left _ _) (le_trans (le_max_left _ _) (le_max_right _ _))) hj
  have hj_Y : J_Y ≤ j :=
    le_trans (le_trans (le_max_right _ _) (le_trans (le_max_left _ _) (le_max_right _ _))) hj
  have hj_sq : J_sq ≤ j :=
    le_trans (le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_max_right _ _))) hj
  have hj_col : J_col ≤ j :=
    le_trans (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_max_right _ _))) hj
  have hj_ge1 : 1 ≤ j := by dsimp [J_sq] at hj_sq; omega
  have hj_pos : (0 : ℝ) < (j : ℝ) := Nat.cast_pos.mpr hj_ge1
  have hA_lt_jsq : A < (j : ℝ) ^ 2 := by
    have h1 : A ≤ (Nat.ceil A : ℝ) := Nat.le_ceil A
    have h2 : (Nat.ceil A : ℝ) + 2 ≤ (j : ℝ) := by exact_mod_cast hj_sq
    have h3 : A + 1 < (j : ℝ) := by linarith
    have hj_ge2 : (2 : ℝ) ≤ (j : ℝ) := by dsimp [J_sq] at hj_sq; exact_mod_cast (by omega : 2 ≤ j)
    nlinarith
  have hY_ge : A ≤ YSeq j := hJ_Y j hj_Y
  have hY_pos : 0 < YSeq j := lt_of_lt_of_le hA_pos hY_ge
  have hσ_le1 : σ j ≤ 1 := by
    have h1 := hJ_σ j hj_σ
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (hσ_nn j)] at h1
    exact h1.le
  have hcore_le : |E_F A j - E_sep A j| ≤ ε / 4 := by
    have h1 := hJ_core j hj_core
    rw [Real.dist_eq, sub_zero, abs_abs] at h1
    exact h1.le
  have hcol_le : 2 * C_collar / (j : ℝ) ≤ ε / 4 := by
    have hj_ge : 8 * (C_collar + 1) / ε ≤ (j : ℝ) := by
      have h1 : 8 * (C_collar + 1) / ε ≤ (Nat.ceil (8 * (C_collar + 1) / ε) : ℝ) := Nat.le_ceil _
      have h2 : (Nat.ceil (8 * (C_collar + 1) / ε) : ℝ) + 1 ≤ (j : ℝ) := by exact_mod_cast hj_col
      linarith
    have hmul := mul_le_mul_of_nonneg_left hj_ge hε.le
    rw [mul_div_cancel₀ _ hε.ne'] at hmul
    rw [div_le_div_iff₀ hj_pos (by norm_num : (0 : ℝ) < 4)]
    linarith
  have htail_j := hJ_A j hj_A hj_ge1 hA_lt_jsq
  have hdecomp_A := hdecomp A hA_pos j
  have hdecomp_Y := hdecomp (YSeq j) hY_pos j
  have hT_Y_nn := hT_nn (YSeq j) hY_pos j
  have hmono_j := hE_mono A (YSeq j) hA_pos hY_ge j
  have hF_step_nn : 0 ≤ E_F (YSeq j) j - E_F A j := sub_nonneg.mpr hmono_j.1
  have hF_step_le : E_F (YSeq j) j - E_F A j ≤ T_F A j := by linarith [hdecomp_A.1, hdecomp_Y.1, hT_Y_nn.1]
  have hsep_step_nn : 0 ≤ E_sep (YSeq j) j - E_sep A j := sub_nonneg.mpr hmono_j.2
  have hsep_step_le : E_sep (YSeq j) j - E_sep A j ≤ T_sep A j := by
    linarith [hdecomp_A.2, hdecomp_Y.2, hT_Y_nn.2]
  have hLip_sq : (Lip_f + σ j) ^ 2 ≤ (Lip_f + 1) ^ 2 := by
    have hsum_nn : 0 ≤ Lip_f + σ j := by linarith [hσ_nn j]
    nlinarith
  have htail_bound : C_tail * (Lip_f + σ j) ^ 2 / A ≤ M_tail / A :=
    div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hLip_sq hC_tail) hA_pos.le
  have hdiff_split : E_F (YSeq j) j - E_sep (YSeq j) j =
      (E_F (YSeq j) j - E_F A j) + (E_F A j - E_sep A j) - (E_sep (YSeq j) j - E_sep A j) := by
    ring
  have habs_le : |E_F (YSeq j) j - E_sep (YSeq j) j| ≤
      T_F A j + |E_F A j - E_sep A j| + T_sep A j := by
    rw [hdiff_split]
    have htri1 := abs_sub ((E_F (YSeq j) j - E_F A j) + (E_F A j - E_sep A j))
      (E_sep (YSeq j) j - E_sep A j)
    have htri2 := abs_add_le (E_F (YSeq j) j - E_F A j) (E_F A j - E_sep A j)
    rw [abs_of_nonneg hF_step_nn] at htri2
    rw [abs_of_nonneg hsep_step_nn] at htri1
    linarith
  have htotal : |E_F (YSeq j) j - E_sep (YSeq j) j| ≤
      2 * M_tail / A + 2 * C_collar / (j : ℝ) + |E_F A j - E_sep A j| := by
    have hadd_div : M_tail / A + M_tail / A = 2 * M_tail / A := by ring
    have hcol_div : C_collar / (j : ℝ) + C_collar / (j : ℝ) = 2 * C_collar / (j : ℝ) := by ring
    linarith [habs_le, htail_j.1, htail_j.2, htail_bound, hadd_div, hcol_div]
  rw [Real.dist_eq, sub_zero, abs_abs]
  linarith

/-- **Derived Shared `Y`-Independent Scalar Remainder (`v1` lines 1213–1246):**
From nonnegative-tail energy decompositions `J_F j = E_F Y j + T_F Y j` and
`J_sep j = E_sep Y j + T_sep Y j` (`Y > 0`, `0 ≤ T_F, T_sep`), fixed-height core convergence
`∀ A > 0, |E_F A j - E_sep A j| → 0`, and eventual tail bounds
`T_F A j, T_sep A j ≤ C_tail * (Lip_f + σ j)^2 / A + C_collar / j` (`1 ≤ j`, `A < j^2`,
`0 ≤ σ j → 0`), explicitly constructs the shared `Y`-independent scalar remainder
`δ_derived j` (`min` over `1 ≤ n ≤ j` with `N n ≤ j` of
`|E_F n j - E_sep n j| + C_tail * (Lip_f + σ j)^2 / n`, falling back to `|J_F j - J_sep j|`
on the finite empty prefix), and proves:
1. `0 ≤ δ_derived j` for all `j`;
2. `δ_derived j → 0` as `j → ∞`;
3. `|J_F j - J_sep j| ≤ C_collar / j + δ_derived j` for all `j ≥ 1`;
4. `|J_F j - J_sep j| → 0` as `j → ∞`. -/
theorem derived_shared_scalar_remainder_tendsto_zero
    {Lip_f C_collar C_tail : ℝ}
    (hLip_f : 0 ≤ Lip_f) (hC_collar : 0 ≤ C_collar) (hC_tail : 0 ≤ C_tail)
    (σ J_F J_sep : ℕ → ℝ)
    (E_F E_sep T_F T_sep : ℝ → ℕ → ℝ)
    (hσ_nn : ∀ j : ℕ, 0 ≤ σ j)
    (hσ_tendsto : Filter.Tendsto σ Filter.atTop (nhds 0))
    (hdecomp : ∀ Y : ℝ, 0 < Y → ∀ j : ℕ,
      J_F j = E_F Y j + T_F Y j ∧ J_sep j = E_sep Y j + T_sep Y j)
    (hT_nn : ∀ Y : ℝ, 0 < Y → ∀ j : ℕ, 0 ≤ T_F Y j ∧ 0 ≤ T_sep Y j)
    (hcore_tendsto : ∀ A : ℝ, 0 < A →
      Filter.Tendsto (fun j : ℕ => |E_F A j - E_sep A j|) Filter.atTop (nhds 0))
    (htail : ∀ A : ℝ, 0 < A → ∃ J_A : ℕ, ∀ j : ℕ, J_A ≤ j → 1 ≤ j → A < (j : ℝ) ^ 2 →
      T_F A j ≤ C_tail * (Lip_f + σ j) ^ 2 / A + C_collar / (j : ℝ) ∧
      T_sep A j ≤ C_tail * (Lip_f + σ j) ^ 2 / A + C_collar / (j : ℝ)) :
    ∃ δ_derived : ℕ → ℝ,
      (∀ j : ℕ, 0 ≤ δ_derived j) ∧
      Filter.Tendsto δ_derived Filter.atTop (nhds 0) ∧
      (∀ j : ℕ, 1 ≤ j → |J_F j - J_sep j| ≤ C_collar / (j : ℝ) + δ_derived j) ∧
      Filter.Tendsto (fun j : ℕ => |J_F j - J_sep j|) Filter.atTop (nhds 0) := by
  classical
  let N : ℕ → ℕ := fun n =>
    if h : 1 ≤ n then
      max (Classical.choose (htail (n : ℝ) (Nat.cast_pos.mpr h))) (n + 1)
    else 0
  let S : ℕ → Finset ℕ := fun j => (Finset.Icc 1 j).filter (fun n => N n ≤ j)
  let term : ℕ → ℕ → ℝ := fun n j =>
    |E_F (n : ℝ) j - E_sep (n : ℝ) j| + C_tail * (Lip_f + σ j) ^ 2 / (n : ℝ)
  let δ_derived : ℕ → ℝ := fun j =>
    if h : (S j).Nonempty then (S j).inf' h (fun n => term n j) else |J_F j - J_sep j|
  have hδ_nn : ∀ j : ℕ, 0 ≤ δ_derived j := by
    intro j
    dsimp only [δ_derived]
    split_ifs with h
    · rw [Finset.le_inf'_iff]
      intro n hn
      dsimp only [term]
      have hn1 : 1 ≤ n := (Finset.mem_Icc.mp (Finset.mem_filter.mp hn).1).1
      have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn1
      positivity
    · exact abs_nonneg _
  have hbound : ∀ j : ℕ, 1 ≤ j → |J_F j - J_sep j| ≤ C_collar / (j : ℝ) + δ_derived j := by
    intro j hj
    dsimp only [δ_derived]
    split_ifs with h
    · obtain ⟨n₀, hn₀_mem, hn₀_eq⟩ := Finset.exists_mem_eq_inf' h (fun n => term n j)
      rw [hn₀_eq]
      have hn₀_Icc := (Finset.mem_filter.mp hn₀_mem).1
      have hn₀_N : N n₀ ≤ j := (Finset.mem_filter.mp hn₀_mem).2
      have hn₀_ge1 : 1 ≤ n₀ := (Finset.mem_Icc.mp hn₀_Icc).1
      have hn₀_pos : (0 : ℝ) < (n₀ : ℝ) := Nat.cast_pos.mpr hn₀_ge1
      have hN_spec : Classical.choose (htail (n₀ : ℝ) hn₀_pos) ≤ j ∧ n₀ + 1 ≤ j := by
        dsimp only [N] at hn₀_N
        simp only [hn₀_ge1, ↓reduceDIte, max_le_iff] at hn₀_N
        exact hn₀_N
      have hn₀_lt_jsq : (n₀ : ℝ) < (j : ℝ) ^ 2 := by
        have hlt : (n₀ : ℝ) < (j : ℝ) := by exact_mod_cast (by omega : n₀ < j)
        have hj_ge2 : (2 : ℝ) ≤ (j : ℝ) := by exact_mod_cast (by omega : 2 ≤ j)
        nlinarith
      have htail_j :=
        Classical.choose_spec (htail (n₀ : ℝ) hn₀_pos) j hN_spec.1 hj hn₀_lt_jsq
      have hdec := hdecomp (n₀ : ℝ) hn₀_pos j
      have hTnn := hT_nn (n₀ : ℝ) hn₀_pos j
      have hT_diff : |T_F (n₀ : ℝ) j - T_sep (n₀ : ℝ) j| ≤
          C_tail * (Lip_f + σ j) ^ 2 / (n₀ : ℝ) + C_collar / (j : ℝ) := by
        rw [abs_le]
        constructor <;> linarith [hTnn.1, hTnn.2, htail_j.1, htail_j.2]
      have hJ_split : J_F j - J_sep j =
          (E_F (n₀ : ℝ) j - E_sep (n₀ : ℝ) j) + (T_F (n₀ : ℝ) j - T_sep (n₀ : ℝ) j) := by
        linarith [hdec.1, hdec.2]
      have htri : |J_F j - J_sep j| ≤
          |E_F (n₀ : ℝ) j - E_sep (n₀ : ℝ) j| + |T_F (n₀ : ℝ) j - T_sep (n₀ : ℝ) j| := by
        rw [hJ_split]; exact abs_add_le _ _
      dsimp only [term]
      linarith
    · have hcol_nn : 0 ≤ C_collar / (j : ℝ) := by positivity
      linarith
  have hδ_tendsto : Filter.Tendsto δ_derived Filter.atTop (nhds 0) := by
    rw [Metric.tendsto_atTop]
    intro ε hε
    let M_tail : ℝ := C_tail * (Lip_f + 1) ^ 2
    let n₀ : ℕ := max 1 (Nat.ceil (3 * (M_tail + 1) / ε))
    have hn₀_ge1 : 1 ≤ n₀ := le_max_left _ _
    have hn₀_pos : (0 : ℝ) < (n₀ : ℝ) := Nat.cast_pos.mpr hn₀_ge1
    have htail_n₀ : M_tail / (n₀ : ℝ) ≤ ε / 3 := by
      have hn₀_ge : 3 * (M_tail + 1) / ε ≤ (n₀ : ℝ) := by
        have h1 : 3 * (M_tail + 1) / ε ≤ (Nat.ceil (3 * (M_tail + 1) / ε) : ℝ) := Nat.le_ceil _
        have h2 : (Nat.ceil (3 * (M_tail + 1) / ε) : ℝ) ≤ (n₀ : ℝ) :=
          Nat.cast_le.mpr (le_max_right _ _)
        linarith
      have hmul := mul_le_mul_of_nonneg_left hn₀_ge hε.le
      rw [mul_div_cancel₀ _ hε.ne'] at hmul
      rw [div_le_div_iff₀ hn₀_pos (by norm_num : (0 : ℝ) < 3)]
      linarith
    rcases Metric.tendsto_atTop.mp (hcore_tendsto (n₀ : ℝ) hn₀_pos) (ε / 3) (by positivity) with
      ⟨J_core, hJ_core⟩
    rcases Metric.tendsto_atTop.mp hσ_tendsto 1 zero_lt_one with ⟨J_σ, hJ_σ⟩
    refine ⟨max (N n₀) (max J_core J_σ), fun j hj => ?_⟩
    have hj_N : N n₀ ≤ j := le_trans (le_max_left _ _) hj
    have hj_core : J_core ≤ j := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hj
    have hj_σ : J_σ ≤ j := le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hj
    have hn₀_le_j : n₀ ≤ j := by
      have h1 : n₀ + 1 ≤ N n₀ := by
        dsimp only [N]; simp only [hn₀_ge1, ↓reduceDIte]; exact le_max_right _ _
      omega
    have hn₀_mem : n₀ ∈ S j :=
      Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hn₀_ge1, hn₀_le_j⟩, hj_N⟩
    have hne : (S j).Nonempty := ⟨n₀, hn₀_mem⟩
    have hδ_le : δ_derived j ≤ term n₀ j := by
      dsimp only [δ_derived]
      simp only [hne, ↓reduceDIte]
      exact Finset.inf'_le (fun n => term n j) hn₀_mem
    have hcore_le : |E_F (n₀ : ℝ) j - E_sep (n₀ : ℝ) j| ≤ ε / 3 := by
      have h1 := hJ_core j hj_core
      rw [Real.dist_eq, sub_zero, abs_abs] at h1
      exact h1.le
    have hσ_le1 : σ j ≤ 1 := by
      have h1 := hJ_σ j hj_σ
      rw [Real.dist_eq, sub_zero, abs_of_nonneg (hσ_nn j)] at h1
      exact h1.le
    have hLip_sq : (Lip_f + σ j) ^ 2 ≤ (Lip_f + 1) ^ 2 := by
      have hsum_nn : 0 ≤ Lip_f + σ j := by linarith [hσ_nn j]
      nlinarith
    have hterm_le : term n₀ j ≤ ε / 3 + ε / 3 := by
      dsimp only [term]
      have hdiv_le : C_tail * (Lip_f + σ j) ^ 2 / (n₀ : ℝ) ≤ M_tail / (n₀ : ℝ) :=
        div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hLip_sq hC_tail) hn₀_pos.le
      linarith
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (hδ_nn j)]
    linarith
  have hJ_tendsto : Filter.Tendsto (fun j : ℕ => |J_F j - J_sep j|) Filter.atTop (nhds 0) := by
    have hcol_tendsto : Filter.Tendsto (fun j : ℕ => C_collar / (j : ℝ)) Filter.atTop (nhds 0) :=
      tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
    have hrhs_tendsto : Filter.Tendsto (fun j : ℕ => C_collar / (j : ℝ) + δ_derived j)
        Filter.atTop (nhds 0) := by
      simpa using hcol_tendsto.add hδ_tendsto
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hrhs_tendsto ?_ ?_
    · exact Filter.Eventually.of_forall (fun j => abs_nonneg _)
    · filter_upwards [Filter.eventually_ge_atTop 1] with j hj
      exact hbound j hj
  exact ⟨δ_derived, hδ_nn, hδ_tendsto, hbound, hJ_tendsto⟩

/-- **Macroscopic-Order Binary Recovery Bridge (`v1` lines 987–998, 1141–1145):**
Connects `C97_NestedDefectInterval.nested_direct_defects_and_len_bounds` across a scale sequence
`m → ∞` with `δ m → 0`: whenever the nested binary reading `π_bin m (ρ_mix m (x m))` and direct
binary reading `ρ_bin m (x m)` satisfy the mixed `(D4)` bounds and length-difference identity
eventually in `m`, both mutual binary defects and the length gap `|len_nested - len_direct|`
converge to `0` as `m → ∞` (and any limits of the nested and direct binary lengths coincide).
Scope note: this deduces normalized scalar defect and length convergence from supplied nested
bounds and does not supply `MixedPadInput.hApprox_bin` at fixed `k` (which remains an explicit
external hypothesis in `V1MixedExtensionInput` above). -/
theorem macroscopic_binary_defect_tendsto_zero_of_nested_bounds
    {FullState MixState BinState : ℕ → Type*}
    (ρ_mix : ∀ m : ℕ, FullState m → MixState m)
    (π_bin : ∀ m : ℕ, MixState m → BinState m)
    (ρ_bin : ∀ m : ℕ, FullState m → BinState m)
    (binDef : ∀ m : ℕ, BinState m → BinState m → ℝ)
    (binLen : ∀ m : ℕ, BinState m → ℝ)
    (e_f_xy e_g_yd δ : ℕ → ℝ)
    (x : ∀ m : ℕ, FullState m)
    (hδ_tendsto : Filter.Tendsto δ Filter.atTop (nhds 0))
    (hbounds_ev : ∃ m₀ : ℕ, ∀ m : ℕ, m₀ ≤ m →
      0 ≤ binDef m (π_bin m (ρ_mix m (x m))) (ρ_bin m (x m)) ∧
      0 ≤ binDef m (ρ_bin m (x m)) (π_bin m (ρ_mix m (x m))) ∧
      e_g_yd m ≤ δ m ∧
      binDef m (π_bin m (ρ_mix m (x m))) (ρ_bin m (x m)) ≤ e_g_yd m ∧
      e_f_xy m ≤ δ m ∧
      binDef m (ρ_bin m (x m)) (π_bin m (ρ_mix m (x m))) ≤ e_f_xy m ∧
      binLen m (π_bin m (ρ_mix m (x m))) - binLen m (ρ_bin m (x m)) =
        binDef m (ρ_bin m (x m)) (π_bin m (ρ_mix m (x m))) -
          binDef m (π_bin m (ρ_mix m (x m))) (ρ_bin m (x m))) :
    Filter.Tendsto (fun m : ℕ => binDef m (π_bin m (ρ_mix m (x m))) (ρ_bin m (x m)))
      Filter.atTop (nhds 0) ∧
    Filter.Tendsto (fun m : ℕ => binDef m (ρ_bin m (x m)) (π_bin m (ρ_mix m (x m))))
      Filter.atTop (nhds 0) ∧
    Filter.Tendsto (fun m : ℕ => |binLen m (π_bin m (ρ_mix m (x m))) - binLen m (ρ_bin m (x m))|)
      Filter.atTop (nhds 0) ∧
    (∀ L_n L_d : ℝ,
      Filter.Tendsto (fun m : ℕ => binLen m (π_bin m (ρ_mix m (x m)))) Filter.atTop (nhds L_n) →
      Filter.Tendsto (fun m : ℕ => binLen m (ρ_bin m (x m))) Filter.atTop (nhds L_d) →
      L_n = L_d) := by
  rcases hbounds_ev with ⟨m₀, hm₀⟩
  have hstep : ∀ m : ℕ, m₀ ≤ m →
      0 ≤ binDef m (π_bin m (ρ_mix m (x m))) (ρ_bin m (x m)) ∧
      binDef m (π_bin m (ρ_mix m (x m))) (ρ_bin m (x m)) ≤ δ m ∧
      0 ≤ binDef m (ρ_bin m (x m)) (π_bin m (ρ_mix m (x m))) ∧
      binDef m (ρ_bin m (x m)) (π_bin m (ρ_mix m (x m))) ≤ δ m ∧
      |binLen m (π_bin m (ρ_mix m (x m))) - binLen m (ρ_bin m (x m))| ≤ δ m := by
    intro m hm
    rcases hm₀ m hm with ⟨h1, h2, h3, h4, h5, h6, h7⟩
    have hnd := nested_direct_defects_and_len_bounds h1 h2 h3 h4 h5 h6 h7
    refine ⟨h1, hnd.1, h2, hnd.2.1, ?_⟩
    rw [abs_sub_comm]
    exact hnd.2.2
  have hnd_tendsto :
      Filter.Tendsto (fun m : ℕ => binDef m (π_bin m (ρ_mix m (x m))) (ρ_bin m (x m)))
        Filter.atTop (nhds 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hδ_tendsto
      (Filter.eventually_atTop.mpr ⟨m₀, fun m hm => (hstep m hm).1⟩)
      (Filter.eventually_atTop.mpr ⟨m₀, fun m hm => (hstep m hm).2.1⟩)
  have hdn_tendsto :
      Filter.Tendsto (fun m : ℕ => binDef m (ρ_bin m (x m)) (π_bin m (ρ_mix m (x m))))
        Filter.atTop (nhds 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hδ_tendsto
      (Filter.eventually_atTop.mpr ⟨m₀, fun m hm => (hstep m hm).2.2.1⟩)
      (Filter.eventually_atTop.mpr ⟨m₀, fun m hm => (hstep m hm).2.2.2.1⟩)
  have hlen_tendsto :
      Filter.Tendsto (fun m : ℕ => |binLen m (π_bin m (ρ_mix m (x m))) - binLen m (ρ_bin m (x m))|)
        Filter.atTop (nhds 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hδ_tendsto
      (Filter.Eventually.of_forall (fun _ => abs_nonneg _))
      (Filter.eventually_atTop.mpr ⟨m₀, fun m hm => (hstep m hm).2.2.2.2⟩)
  refine ⟨hnd_tendsto, hdn_tendsto, hlen_tendsto, fun L_n L_d hLn hLd => ?_⟩
  have hdiff : Filter.Tendsto
      (fun m : ℕ => |binLen m (π_bin m (ρ_mix m (x m))) - binLen m (ρ_bin m (x m))|)
      Filter.atTop (nhds |L_n - L_d|) := (hLn.sub hLd).abs
  have habs0 : |L_n - L_d| = 0 := tendsto_nhds_unique hdiff hlen_tendsto
  exact sub_eq_zero.mp (abs_eq_zero.mp habs0)

end NestedPhysicalEnergyAndMacroBinaryPart5

end

end IntegralMTBrauer
