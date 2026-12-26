-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import IntegralMTBrauer.C97.C97_BoxWireModel
public import IntegralMTBrauer.C97.C97_RowFlagShearAndBinary

import Mathlib.Data.Nat.Prime.Infinite
import Mathlib.Tactic

namespace IntegralMTBrauer

@[expose] public section

/-! ### Simultaneous Positive-Weight (`w = h = 1`, Arbitrary `n ≥ 1`) BoxWireModel Instantiation

Formalizes a single simultaneous positive-weight (`w = h = 1`, `B = C = 3`, `R₀ = 1`) model in
`C97_BoxWireModel` across a common modulus sequence `N_m = 2^(a_m + b_m) * ℓ_m` with odd primes
`ℓ_m = k_m ≥ 2^(m + 8)`, `q_m = ⌊log₂ k_m⌋`, `s_m = ⌊(1/2) log₂ k_m⌋`, `a_m = b_m = ⌊3 log₂ k_m⌋`:

1. **Five Nested Positive-Weight Radii on One Common Modulus `N_m`:**
   - Single column marker `P_marker` on `G_2` (radius `P_m = 2^(b_m - s_m) ℓ_m`): mixed size `7`, binary size `5`.
   - Lower product `P_box n` on `G_{2n}` (radius `P_m`): mixed size `7n`, binary size `5n`.
   - Intermediate state `M_box n` on `G_{2n}` (radius `M_m = 2^(b_m) ℓ_m`): mixed size `8n`, binary size `6n`.
   - Upper product `U_box n` on `G_{2n}` (radius `U_m = 2^(b_m + q_m - s_m) ℓ_m`): mixed size `9n`, binary size `7n`.
   - Row target `T_row` on `G_2` (radius `T_m = 2^(b_m + q_m) ℓ_m`): mixed size `10`, binary size `8`.
   - Nested order `P_box n ≤ M_box n ≤ U_box n` retaining all binary differences.
2. **Sharp Binary Coldness Boundary at `B - R₀ = 2` (and Positivity Above `2`):**
   - On `D(v_m) = mixedLowBinSub a_m b_m v_m ℓ_m` with `v_m ≤ a_m` and `v_m log 2 / log k_m → α`,
     proves `size (restrict D(v_m) T_row) = 2 * max 0 (α - 2)`: cold (`0`) for all `α ≤ 2`
     (with quotient binary band size `8 = 2*C + 2*h`) and strictly positive (`2(α - 2) > 0`) for `α > 2`.
3. **Simultaneous Subpower Column Arrows & Fixed-Shift Weight-1 Row Arrows:**
   - Every subpower column `c : ℕ → Fin n → ℤ` gives an arrow `P_marker → P_box n` (and hence `→ M_box n → U_box n`).
   - Every integral row `v : ℕ → Fin n → ℤ` with `|v m i| / 2^(s_m)` subpower (specifically including
     `v m i = 2^(s_m)` at weight `w = 1`!) gives an arrow `U_box n → T_row`.
4. **Uniform Dual-Box Conditional-Entropy Calibration Across ALL Subgroups:**
   - Since `P_m * 2^(a_m + s_m) = N_m` with `16 ≤ P_m` and `16 ≤ 2^(a_m + s_m)`, applies
     `uniform_dual_box_condH_calibration` directly on `G_{2d}` for every subgroup `Δ` with uniform error
     `≤ 2d log 120` (`→ 0` after dividing by `log k_m`).

Note: This is a standalone `BoxWireModel` verification witness; it does not construct physical Hodge
states, packet transport, or physical marker calibration. -/

section PosWtParams

/-- Increasing sequence of primes `ℓ_m ≥ 2^(m + 8)` (`≥ 256`, hence odd). -/
noncomputable def posWtEll (m : ℕ) : ℕ :=
  Classical.choose (Nat.exists_infinite_primes (2 ^ (m + 8)))

lemma posWtEll_ge (m : ℕ) : 2 ^ (m + 8) ≤ posWtEll m :=
  (Classical.choose_spec (Nat.exists_infinite_primes (2 ^ (m + 8)))).1

lemma posWtEll_prime (m : ℕ) : (posWtEll m).Prime :=
  (Classical.choose_spec (Nat.exists_infinite_primes (2 ^ (m + 8)))).2

lemma posWtEll_ge_256 (m : ℕ) : 256 ≤ posWtEll m := by
  have h1 : 2 ^ 8 ≤ 2 ^ (m + 8) := Nat.pow_le_pow_right (by norm_num) (by omega)
  exact le_trans (by norm_num) (le_trans h1 (posWtEll_ge m))

lemma posWtEll_pos (m : ℕ) : 0 < posWtEll m :=
  lt_of_lt_of_le (by norm_num) (posWtEll_ge_256 m)

/-- Scale sequence `k_m = ℓ_m`. -/
noncomputable def posWtK (m : ℕ) : ℝ := (posWtEll m : ℝ)

lemma posWtK_ge_256 (m : ℕ) : (256 : ℝ) ≤ posWtK m := by
  dsimp [posWtK]; exact_mod_cast posWtEll_ge_256 m

lemma posWtK_pos (m : ℕ) : 0 < posWtK m :=
  lt_of_lt_of_le (by norm_num) (posWtK_ge_256 m)

lemma logb2_posWtK_ge_8 (m : ℕ) : (8 : ℝ) ≤ Real.logb 2 (posWtK m) := by
  have h1 : (2 : ℝ) ^ (8 : ℕ) ≤ posWtK m := by
    linarith [posWtK_ge_256 m]
  have h2 := Real.logb_le_logb_of_le one_lt_two (by positivity) h1
  rwa [Real.logb_pow, Real.logb_self_eq_one one_lt_two, mul_one] at h2

lemma log_posWtK_pos (m : ℕ) : 0 < Real.log (posWtK m) :=
  Real.log_pos (lt_of_lt_of_le (by norm_num) (posWtK_ge_256 m))

lemma tendsto_log_posWtK : Filter.Tendsto (fun m => Real.log (posWtK m)) Filter.atTop Filter.atTop := by
  have hlin : Filter.Tendsto (fun m : ℕ => ((m : ℝ) + 8) * Real.log 2) Filter.atTop Filter.atTop :=
    Filter.Tendsto.atTop_mul_const (Real.log_pos one_lt_two)
      (Filter.tendsto_atTop_add_const_right _ 8 tendsto_natCast_atTop_atTop)
  refine Filter.tendsto_atTop_mono (fun m => ?_) hlin
  have hpow : (2 : ℝ) ^ (m + 8) ≤ posWtK m := by
    dsimp [posWtK]; exact_mod_cast posWtEll_ge m
  have hlog := Real.log_le_log (by positivity) hpow
  rw [Real.log_pow] at hlog
  push_cast at hlog
  exact hlog

/-- Floor parameters `q_m = ⌊log₂ k_m⌋`, `s_m = ⌊(1/2) log₂ k_m⌋`, `a_m = b_m = ⌊3 log₂ k_m⌋`. -/
noncomputable def posWtQ (m : ℕ) : ℕ := Nat.floor (Real.logb 2 (posWtK m))
noncomputable def posWtS (m : ℕ) : ℕ := Nat.floor (((1 : ℝ) / 2) * Real.logb 2 (posWtK m))
noncomputable def posWtA (m : ℕ) : ℕ := Nat.floor (3 * Real.logb 2 (posWtK m))
noncomputable abbrev posWtB (m : ℕ) : ℕ := posWtA m

/-- Common modulus `N_m = 2^(a_m + b_m) * ℓ_m`. -/
noncomputable abbrev posWtN (m : ℕ) : ℕ := 2 ^ (posWtA m + posWtB m) * posWtEll m

lemma posWtQ_ge_8 (m : ℕ) : 8 ≤ posWtQ m :=
  Nat.le_floor (by simpa using logb2_posWtK_ge_8 m)

lemma posWtS_ge_4 (m : ℕ) : 4 ≤ posWtS m :=
  Nat.le_floor (by linarith [logb2_posWtK_ge_8 m])

lemma two_mul_posWtS_le_posWtQ (m : ℕ) : 2 * posWtS m ≤ posWtQ m := by
  have h1 : (posWtS m : ℝ) ≤ ((1 : ℝ) / 2) * Real.logb 2 (posWtK m) :=
    Nat.floor_le (by linarith [logb2_posWtK_ge_8 m])
  have h2 : ((2 * posWtS m : ℕ) : ℝ) ≤ Real.logb 2 (posWtK m) := by push_cast; linarith
  exact Nat.le_floor h2

lemma posWtS_le_posWtQ (m : ℕ) : posWtS m ≤ posWtQ m := by
  have := two_mul_posWtS_le_posWtQ m; omega

lemma three_mul_posWtQ_le_posWtA (m : ℕ) : 3 * posWtQ m ≤ posWtA m := by
  have h1 : (posWtQ m : ℝ) ≤ Real.logb 2 (posWtK m) :=
    Nat.floor_le (by linarith [logb2_posWtK_ge_8 m])
  have h2 : ((3 * posWtQ m : ℕ) : ℝ) ≤ 3 * Real.logb 2 (posWtK m) := by push_cast; linarith
  exact Nat.le_floor h2

lemma posWtA_ge_24 (m : ℕ) : 24 ≤ posWtA m := by
  have := posWtQ_ge_8 m; have := three_mul_posWtQ_le_posWtA m; omega

lemma posWtS_le_posWtB (m : ℕ) : posWtS m ≤ posWtB m := by
  have := posWtS_le_posWtQ m; have := three_mul_posWtQ_le_posWtA m; dsimp [posWtB]; omega

lemma posWtQ_add_2_lt_posWtA (m : ℕ) : posWtQ m + 2 < posWtA m := by
  have := posWtQ_ge_8 m; have := three_mul_posWtQ_le_posWtA m; omega

/-- Five simultaneous positive-weight radii on the common modulus `N_m`. -/
noncomputable def posWtRadP (m : ℕ) : ℕ := 2 ^ (posWtB m - posWtS m) * posWtEll m
noncomputable def posWtRadM (m : ℕ) : ℕ := 2 ^ (posWtB m) * posWtEll m
noncomputable def posWtRadU (m : ℕ) : ℕ := 2 ^ (posWtB m + posWtQ m - posWtS m) * posWtEll m
noncomputable def posWtRadT (m : ℕ) : ℕ := 2 ^ (posWtB m + posWtQ m) * posWtEll m

/-- Exact complementary quotients `Q_rad` with `Rad * Q_rad = N_m`. -/
noncomputable def posWtQuotP (m : ℕ) : ℕ := 2 ^ (posWtA m + posWtS m)
noncomputable def posWtQuotM (m : ℕ) : ℕ := 2 ^ (posWtA m)
noncomputable def posWtQuotU (m : ℕ) : ℕ := 2 ^ (posWtA m + posWtS m - posWtQ m)
noncomputable def posWtQuotT (m : ℕ) : ℕ := 2 ^ (posWtA m - posWtQ m)

lemma posWtRadP_mul_quot (m : ℕ) : posWtRadP m * posWtQuotP m = posWtN m := by
  have hs := posWtS_le_posWtB m
  dsimp [posWtRadP, posWtQuotP, posWtN]
  have h1 : 2 ^ (posWtB m - posWtS m) * posWtEll m * 2 ^ (posWtA m + posWtS m) =
      (2 ^ (posWtB m - posWtS m) * 2 ^ (posWtA m + posWtS m)) * posWtEll m := by ring
  rw [h1, ← pow_add]
  congr 2; omega

lemma posWtRadM_mul_quot (m : ℕ) : posWtRadM m * posWtQuotM m = posWtN m := by
  dsimp [posWtRadM, posWtQuotM, posWtN]
  have h1 : 2 ^ posWtB m * posWtEll m * 2 ^ posWtA m =
      (2 ^ posWtA m * 2 ^ posWtB m) * posWtEll m := by ring
  rw [h1, ← pow_add]

lemma posWtRadU_mul_quot (m : ℕ) : posWtRadU m * posWtQuotU m = posWtN m := by
  have hs := posWtS_le_posWtQ m
  have hq := posWtQ_add_2_lt_posWtA m
  dsimp [posWtRadU, posWtQuotU, posWtN]
  have h1 : 2 ^ (posWtB m + posWtQ m - posWtS m) * posWtEll m *
        2 ^ (posWtA m + posWtS m - posWtQ m) =
      (2 ^ (posWtB m + posWtQ m - posWtS m) * 2 ^ (posWtA m + posWtS m - posWtQ m)) *
        posWtEll m := by ring
  rw [h1, ← pow_add]
  congr 2; omega

lemma posWtRadT_mul_quot (m : ℕ) : posWtRadT m * posWtQuotT m = posWtN m := by
  have hq := posWtQ_add_2_lt_posWtA m
  dsimp [posWtRadT, posWtQuotT, posWtN]
  have h1 : 2 ^ (posWtB m + posWtQ m) * posWtEll m * 2 ^ (posWtA m - posWtQ m) =
      (2 ^ (posWtB m + posWtQ m) * 2 ^ (posWtA m - posWtQ m)) * posWtEll m := by ring
  rw [h1, ← pow_add]
  congr 2; omega

lemma posWt_rad_chain (m : ℕ) :
    posWtRadP m ≤ posWtRadM m ∧ posWtRadM m ≤ posWtRadU m ∧ posWtRadU m ≤ posWtRadT m := by
  have hs := posWtS_le_posWtQ m
  have hsb := posWtS_le_posWtB m
  dsimp [posWtRadP, posWtRadM, posWtRadU, posWtRadT]
  refine ⟨Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by norm_num) (by omega)),
    Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by norm_num) (by omega)),
    Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by norm_num) (by omega))⟩

lemma posWtRadT_eq_shift_mul_U (m : ℕ) :
    2 ^ posWtS m * posWtRadU m = posWtRadT m := by
  have hs := posWtS_le_posWtQ m
  dsimp [posWtRadU, posWtRadT]
  rw [← mul_assoc, ← pow_add]
  congr 2; omega

lemma eight_mul_posWtRadT_le_N (m : ℕ) : 8 * posWtRadT m ≤ posWtN m := by
  have hq := posWtQ_add_2_lt_posWtA m
  rw [← posWtRadT_mul_quot m]
  have hle : 8 ≤ posWtQuotT m := by
    dsimp [posWtQuotT]
    have h3 : 3 ≤ posWtA m - posWtQ m := by omega
    calc 8 = 2 ^ 3 := by norm_num
      _ ≤ 2 ^ (posWtA m - posWtQ m) := Nat.pow_le_pow_right (by norm_num) h3
  have hTpos : 0 < posWtRadT m := Nat.mul_pos (Nat.pow_pos Nat.zero_lt_two) (posWtEll_pos m)
  nlinarith

lemma two_mul_rad_lt_half_N {R m : ℕ} (hR : R ≤ posWtRadT m) : 2 * R < posWtN m / 2 := by
  have h8 := eight_mul_posWtRadT_le_N m
  have hTpos : 0 < posWtRadT m := Nat.mul_pos (Nat.pow_pos Nat.zero_lt_two) (posWtEll_pos m)
  omega

lemma posWtRadP_ge_16 (m : ℕ) : 16 ≤ posWtRadP m := by
  dsimp [posWtRadP]
  have h1 : 1 ≤ 2 ^ (posWtB m - posWtS m) := Nat.one_le_two_pow
  have h2 := posWtEll_ge_256 m
  nlinarith

lemma posWtQuotP_ge_16 (m : ℕ) : 16 ≤ posWtQuotP m := by
  dsimp [posWtQuotP]
  have h1 : 4 ≤ posWtA m + posWtS m := by have := posWtA_ge_24 m; omega
  calc 16 = 2 ^ 4 := by norm_num
    _ ≤ 2 ^ (posWtA m + posWtS m) := Nat.pow_le_pow_right (by norm_num) h1

/-- General floor asymptotic: `⌊c log₂ k_m⌋ log 2 / log k_m → c` for every `c ≥ 0`. -/
lemma tendsto_floor_mul_logb2_div_log {c : ℝ} (hc : 0 ≤ c) :
    Filter.Tendsto
      (fun m => (Nat.floor (c * Real.logb 2 (posWtK m)) : ℝ) * Real.log 2 / Real.log (posWtK m))
      Filter.atTop (nhds c) := by
  have hlo : Filter.Tendsto (fun m => c - Real.log 2 / Real.log (posWtK m))
      Filter.atTop (nhds c) := by
    have h0 : Filter.Tendsto (fun m => Real.log 2 / Real.log (posWtK m))
        Filter.atTop (nhds 0) :=
      tendsto_const_nhds.div_atTop tendsto_log_posWtK
    simpa using tendsto_const_nhds.sub h0
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlo tendsto_const_nhds
    (Filter.Eventually.of_forall fun m => ?_) (Filter.Eventually.of_forall fun m => ?_)
  · have hr := log_posWtK_pos m
    have hl2 : 0 < Real.log 2 := Real.log_pos one_lt_two
    have hfl := Nat.sub_one_lt_floor (c * Real.logb 2 (posWtK m))
    have hmul : (c * Real.logb 2 (posWtK m) - 1) * Real.log 2 ≤
        (Nat.floor (c * Real.logb 2 (posWtK m)) : ℝ) * Real.log 2 :=
      mul_le_mul_of_nonneg_right hfl.le hl2.le
    have hcb : c * Real.logb 2 (posWtK m) * Real.log 2 = c * Real.log (posWtK m) := by
      rw [Real.logb, mul_assoc, div_mul_cancel₀ _ hl2.ne']
    rw [sub_mul, one_mul, hcb] at hmul
    rw [le_div_iff₀ hr, sub_mul, div_mul_cancel₀ _ hr.ne']
    exact hmul
  · have hr := log_posWtK_pos m
    have hl2 : 0 < Real.log 2 := Real.log_pos one_lt_two
    have hnn : 0 ≤ c * Real.logb 2 (posWtK m) :=
      mul_nonneg hc (by linarith [logb2_posWtK_ge_8 m])
    have hfl := Nat.floor_le hnn
    have hmul : (Nat.floor (c * Real.logb 2 (posWtK m)) : ℝ) * Real.log 2 ≤
        c * Real.logb 2 (posWtK m) * Real.log 2 :=
      mul_le_mul_of_nonneg_right hfl hl2.le
    have hcb : c * Real.logb 2 (posWtK m) * Real.log 2 = c * Real.log (posWtK m) := by
      rw [Real.logb, mul_assoc, div_mul_cancel₀ _ hl2.ne']
    rw [hcb] at hmul
    rwa [div_le_iff₀ hr]

lemma tendsto_posWtQ_rate :
    Filter.Tendsto (fun m => (posWtQ m : ℝ) * Real.log 2 / Real.log (posWtK m))
      Filter.atTop (nhds 1) := by
  simpa [posWtQ, one_mul] using tendsto_floor_mul_logb2_div_log (c := 1) zero_le_one

lemma tendsto_posWtS_rate :
    Filter.Tendsto (fun m => (posWtS m : ℝ) * Real.log 2 / Real.log (posWtK m))
      Filter.atTop (nhds ((1 : ℝ) / 2)) :=
  tendsto_floor_mul_logb2_div_log (c := (1 : ℝ) / 2) (by norm_num)

lemma tendsto_posWtA_rate :
    Filter.Tendsto (fun m => (posWtA m : ℝ) * Real.log 2 / Real.log (posWtK m))
      Filter.atTop (nhds 3) :=
  tendsto_floor_mul_logb2_div_log (c := 3) (by norm_num)

lemma log_pow2_mul_ell_div (e : ℕ → ℕ) (m : ℕ) :
    Real.log (((2 ^ e m * posWtEll m : ℕ) : ℝ)) / Real.log (posWtK m) =
      (e m : ℝ) * Real.log 2 / Real.log (posWtK m) + 1 := by
  have hr := (log_posWtK_pos m).ne'
  have h1 : ((2 ^ e m * posWtEll m : ℕ) : ℝ) = (2 : ℝ) ^ e m * posWtK m := by
    dsimp [posWtK]; push_cast; rfl
  rw [h1, Real.log_mul (by positivity) (posWtK_pos m).ne', Real.log_pow, add_div, div_self hr]

lemma tendsto_log_posWtRadP_div :
    Filter.Tendsto (fun m => Real.log (posWtRadP m : ℝ) / Real.log (posWtK m))
      Filter.atTop (nhds ((7 : ℝ) / 2)) := by
  have hcongr : (fun m => Real.log (posWtRadP m : ℝ) / Real.log (posWtK m)) =
      fun m => (posWtA m : ℝ) * Real.log 2 / Real.log (posWtK m) -
        (posWtS m : ℝ) * Real.log 2 / Real.log (posWtK m) + 1 := by
    funext m
    dsimp [posWtRadP]
    rw [log_pow2_mul_ell_div (fun k => posWtB k - posWtS k) m, Nat.cast_sub (posWtS_le_posWtB m),
      sub_mul, sub_div]
  rw [hcongr]
  have h := (tendsto_posWtA_rate.sub tendsto_posWtS_rate).add (tendsto_const_nhds (x := (1 : ℝ)))
  norm_num at h
  exact h

lemma tendsto_log_posWtRadM_div :
    Filter.Tendsto (fun m => Real.log (posWtRadM m : ℝ) / Real.log (posWtK m))
      Filter.atTop (nhds 4) := by
  have hcongr : (fun m => Real.log (posWtRadM m : ℝ) / Real.log (posWtK m)) =
      fun m => (posWtA m : ℝ) * Real.log 2 / Real.log (posWtK m) + 1 := by
    funext m; exact log_pow2_mul_ell_div posWtB m
  rw [hcongr]
  have h := tendsto_posWtA_rate.add (tendsto_const_nhds (x := (1 : ℝ)))
  norm_num at h
  exact h

lemma tendsto_log_posWtRadU_div :
    Filter.Tendsto (fun m => Real.log (posWtRadU m : ℝ) / Real.log (posWtK m))
      Filter.atTop (nhds ((9 : ℝ) / 2)) := by
  have hcongr : (fun m => Real.log (posWtRadU m : ℝ) / Real.log (posWtK m)) =
      fun m => (posWtA m : ℝ) * Real.log 2 / Real.log (posWtK m) +
        (posWtQ m : ℝ) * Real.log 2 / Real.log (posWtK m) -
        (posWtS m : ℝ) * Real.log 2 / Real.log (posWtK m) + 1 := by
    funext m
    dsimp [posWtRadU]
    have hle : posWtS m ≤ posWtB m + posWtQ m := by have := posWtS_le_posWtQ m; omega
    rw [log_pow2_mul_ell_div (fun k => posWtB k + posWtQ k - posWtS k) m, Nat.cast_sub hle,
      Nat.cast_add, sub_mul, add_mul, sub_div, add_div]
  rw [hcongr]
  have h := ((tendsto_posWtA_rate.add tendsto_posWtQ_rate).sub tendsto_posWtS_rate).add
    (tendsto_const_nhds (x := (1 : ℝ)))
  norm_num at h
  exact h

lemma tendsto_log_posWtRadT_div :
    Filter.Tendsto (fun m => Real.log (posWtRadT m : ℝ) / Real.log (posWtK m))
      Filter.atTop (nhds 5) := by
  have hcongr : (fun m => Real.log (posWtRadT m : ℝ) / Real.log (posWtK m)) =
      fun m => (posWtA m : ℝ) * Real.log 2 / Real.log (posWtK m) +
        (posWtQ m : ℝ) * Real.log 2 / Real.log (posWtK m) + 1 := by
    funext m
    dsimp [posWtRadT]
    rw [log_pow2_mul_ell_div (fun k => posWtB k + posWtQ k) m, Nat.cast_add, add_mul, add_div]
  rw [hcongr]
  have h := (tendsto_posWtA_rate.add tendsto_posWtQ_rate).add (tendsto_const_nhds (x := (1 : ℝ)))
  norm_num at h
  exact h

/-- `BoxWireScaleData` for the simultaneous positive-weight (`w = h = 1`) model. -/
noncomputable def posWtBoxData : BoxWireScaleData where
  U := Ultrafilter.of Filter.atTop
  hU_atTop := Ultrafilter.of_le Filter.atTop
  kSeq := posWtK
  NSeq := posWtN
  hN_pos := fun m => Nat.mul_pos (Nat.pow_pos Nat.zero_lt_two) (posWtEll_pos m)
  hr_tendsto := tendsto_log_posWtK.mono_left (Ultrafilter.of_le Filter.atTop)
  C_mod := 8
  hC_mod := by norm_num
  hN_log_le := Filter.Eventually.of_forall fun m => by
    have hr := log_posWtK_pos m
    have hl2 : 0 < Real.log 2 := Real.log_pos one_lt_two
    have ha : (posWtA m : ℝ) ≤ 3 * Real.logb 2 (posWtK m) :=
      Nat.floor_le (by linarith [logb2_posWtK_ge_8 m])
    have ha_mul : (posWtA m : ℝ) * Real.log 2 ≤ 3 * Real.log (posWtK m) := by
      have h1 := mul_le_mul_of_nonneg_right ha hl2.le
      rwa [mul_assoc, Real.logb, div_mul_cancel₀ _ hl2.ne'] at h1
    have hlogN : Real.log (posWtN m : ℝ) =
        2 * ((posWtA m : ℝ) * Real.log 2) + Real.log (posWtK m) := by
      have h1 : (posWtN m : ℝ) = (2 : ℝ) ^ (posWtA m + posWtB m) * posWtK m := by
        dsimp [posWtN, posWtK]; push_cast; rfl
      rw [h1, Real.log_mul (by positivity) (posWtK_pos m).ne', Real.log_pow]
      push_cast; ring
    linarith

/-- Explicitly typed `FiniteWireSeqRealization` for the positive-weight model. -/
noncomputable def posWtReal :
    FiniteWireSeqRealization posWtBoxData.toWireOrderSystem posWtK posWtN :=
  posWtBoxData.toFiniteWireSeqRealization

/-- Periodic box state `[B_p(RSeq m)]` on `fullSeq p posWtN` in `posWtBoxData.toWireOrderSystem`. -/
noncomputable def posWtBoxState (p : ℕ) (RSeq : ℕ → ℕ) :
    posWtBoxData.toWireOrderSystem.State
      (posWtReal.realObj (MixedSubquotSeq.fullSeq p posWtN)) :=
  posWtBoxData.transportState (MixedSubquotSeq.fullSeq p posWtN)
    (Quotient.out (Quotient.mk posWtBoxData.objSetoid (MixedSubquotSeq.fullSeq p posWtN)))
    (Quotient.mk (posWtBoxData.stateSetoid (MixedSubquotSeq.fullSeq p posWtN))
      (periodicBoxRaw posWtBoxData p RSeq))

/-- The five simultaneous positive-weight states. -/
noncomputable def posWtP_marker := posWtBoxState 2 posWtRadP
noncomputable def posWtP_box (n : ℕ) := posWtBoxState (2 * n) posWtRadP
noncomputable def posWtM_box (n : ℕ) := posWtBoxState (2 * n) posWtRadM
noncomputable def posWtU_box (n : ℕ) := posWtBoxState (2 * n) posWtRadU
noncomputable def posWtT_row := posWtBoxState 2 posWtRadT

end PosWtParams

section PosWtGeneralHelpers

private lemma periodicBox_card_congr' {p N₁ N₂ Q : ℕ} (hN : N₁ = N₂)
    [NeZero N₁] [NeZero N₂] :
    (periodicBox (p := p) (N := N₁) Q).card = (periodicBox (p := p) (N := N₂) Q).card := by
  subst hN; rfl

/-- Exact normalized size of `[B_p(RSeq)]` whenever `RSeq * QSeq = posWtN` and
`log RSeq / log k_m → α`. -/
theorem posWtBoxState_size_eq (p : ℕ) (RSeq QSeq : ℕ → ℕ) (α : ℝ)
    (hRQ : ∀ m, RSeq m * QSeq m = posWtN m)
    (hR_pos : ∀ m, 0 < RSeq m) (hQ_pos : ∀ m, 0 < QSeq m)
    (hα : Filter.Tendsto (fun m => Real.log (RSeq m : ℝ) / Real.log (posWtK m))
      Filter.atTop (nhds α)) :
    posWtBoxData.toWireOrderSystem.size (posWtBoxState p RSeq) = (p : ℝ) * α := by
  classical
  let G : MixedSubquotSeq posWtBoxData.NSeq := MixedSubquotSeq.fullSeq p posWtBoxData.NSeq
  let G_out := Quotient.out (Quotient.mk posWtBoxData.objSetoid G)
  have hG_rel : posWtBoxData.ObjRel G G_out :=
    posWtBoxData.objSetoid.iseqv.symm
      (@Quotient.exact _ posWtBoxData.objSetoid _ _ (Quotient.out_eq _))
  let S_raw := periodicBoxRaw posWtBoxData p RSeq
  change posWtBoxData.setSize G_out (S_raw.imageHom (posWtBoxData.castHomAt G G_out)).sets =
    (p : ℝ) * α
  rw [posWtBoxData.transportState_setSize hG_rel S_raw]
  have hαU : Filter.Tendsto (fun m => Real.log (RSeq m : ℝ) / Real.log (posWtK m))
      (posWtBoxData.U : Filter ℕ) (nhds α) :=
    hα.mono_left (Ultrafilter.of_le Filter.atTop)
  have hlo : Filter.Tendsto (fun m => (p : ℝ) * (Real.log (RSeq m : ℝ) / Real.log (posWtK m)))
      (posWtBoxData.U : Filter ℕ) (nhds ((p : ℝ) * α)) :=
    tendsto_const_nhds.mul hαU
  have hhi : Filter.Tendsto
      (fun m => (p : ℝ) * (Real.log (RSeq m : ℝ) / Real.log (posWtK m)) +
        (p : ℝ) * Real.log 3 / Real.log (posWtK m))
      (posWtBoxData.U : Filter ℕ) (nhds ((p : ℝ) * α)) := by
    have h0 : Filter.Tendsto (fun m => (p : ℝ) * Real.log 3 / Real.log (posWtK m))
        (posWtBoxData.U : Filter ℕ) (nhds 0) :=
      tendsto_const_nhds.div_atTop posWtBoxData.hr_tendsto
    simpa using hlo.add h0
  have hlim : Filter.Tendsto (posWtBoxData.setRatio G S_raw.sets)
      (posWtBoxData.U : Filter ℕ) (nhds ((p : ℝ) * α)) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlo hhi ?_ ?_
    · filter_upwards [posWtBoxData.hr_pos] with m hm
      have : NeZero (posWtN m) := ⟨(posWtBoxData.hN_pos m).ne'⟩
      have : NeZero (RSeq m * QSeq m) := ⟨(Nat.mul_pos (hR_pos m) (hQ_pos m)).ne'⟩
      have hcard : (S_raw.sets m).card = (periodicBox (p := p) (N := posWtN m) (RSeq m)).card :=
        Finset.card_image_of_injective _ (MixedSubquotSeq.fullSeqEquiv p posWtN m).injective
      have hbd := (periodicBox_card_bounds (p := p) (Q := RSeq m) (L := QSeq m)
        (hR_pos m) (hQ_pos m)).1
      have hbd' : (RSeq m) ^ p ≤ (S_raw.sets m).card := by
        rw [hcard, periodicBox_card_congr' (hRQ m).symm]; exact hbd
      have hRposR : (0 : ℝ) < (RSeq m : ℝ) := Nat.cast_pos.mpr (hR_pos m)
      have hlog : (p : ℝ) * Real.log (RSeq m : ℝ) ≤ Real.log ((S_raw.sets m).card : ℝ) := by
        rw [← Real.log_pow]
        exact Real.log_le_log (pow_pos hRposR p) (by exact_mod_cast hbd')
      have hm' : 0 < Real.log (posWtK m) := hm
      change (p : ℝ) * (Real.log (RSeq m : ℝ) / Real.log (posWtK m)) ≤
        Real.log ((S_raw.sets m).card : ℝ) / Real.log (posWtK m)
      rw [← mul_div_assoc]
      exact div_le_div_of_nonneg_right hlog hm'.le
    · filter_upwards [posWtBoxData.hr_pos] with m hm
      have : NeZero (posWtN m) := ⟨(posWtBoxData.hN_pos m).ne'⟩
      have : NeZero (RSeq m * QSeq m) := ⟨(Nat.mul_pos (hR_pos m) (hQ_pos m)).ne'⟩
      have hcard : (S_raw.sets m).card = (periodicBox (p := p) (N := posWtN m) (RSeq m)).card :=
        Finset.card_image_of_injective _ (MixedSubquotSeq.fullSeqEquiv p posWtN m).injective
      have hbd := (periodicBox_card_bounds (p := p) (Q := RSeq m) (L := QSeq m)
        (hR_pos m) (hQ_pos m)).2
      have hbd' : (S_raw.sets m).card ≤ (2 * RSeq m + 1) ^ p := by
        rw [hcard, periodicBox_card_congr' (hRQ m).symm]; exact hbd
      have h3R : ((2 * RSeq m + 1 : ℕ) : ℝ) ≤ 3 * (RSeq m : ℝ) := by
        have h1 : (1 : ℝ) ≤ (RSeq m : ℝ) := Nat.one_le_cast.mpr (hR_pos m)
        push_cast; linarith
      have hcard_pos : (0 : ℝ) < ((S_raw.sets m).card : ℝ) :=
        Nat.cast_pos.mpr (Finset.card_pos.mpr ⟨0, S_raw.zero_mem m⟩)
      have hRposR : (0 : ℝ) < (RSeq m : ℝ) := Nat.cast_pos.mpr (hR_pos m)
      have hlog : Real.log ((S_raw.sets m).card : ℝ) ≤
          (p : ℝ) * Real.log (RSeq m : ℝ) + (p : ℝ) * Real.log 3 := by
        have hcast : ((S_raw.sets m).card : ℝ) ≤ (3 * (RSeq m : ℝ)) ^ p :=
          (by exact_mod_cast hbd' : ((S_raw.sets m).card : ℝ) ≤ ((2 * RSeq m + 1 : ℕ) : ℝ) ^ p).trans
            (pow_le_pow_left₀ (by positivity) h3R p)
        calc Real.log ((S_raw.sets m).card : ℝ)
            ≤ Real.log ((3 * (RSeq m : ℝ)) ^ p) := Real.log_le_log hcard_pos hcast
          _ = (p : ℝ) * Real.log (3 * (RSeq m : ℝ)) := Real.log_pow _ p
          _ = (p : ℝ) * (Real.log 3 + Real.log (RSeq m : ℝ)) := by
              rw [Real.log_mul (by norm_num) hRposR.ne']
          _ = (p : ℝ) * Real.log (RSeq m : ℝ) + (p : ℝ) * Real.log 3 := by ring
      have hm' : 0 < Real.log (posWtK m) := hm
      change Real.log ((S_raw.sets m).card : ℝ) / Real.log (posWtK m) ≤
        (p : ℝ) * (Real.log (RSeq m : ℝ) / Real.log (posWtK m)) +
          (p : ℝ) * Real.log 3 / Real.log (posWtK m)
      rw [← mul_div_assoc, ← add_div]
      exact div_le_div_of_nonneg_right hlog hm'.le
  exact tendsto_nhds_unique (posWtBoxData.setSize_tendsto G S_raw.sets S_raw.nonempty) hlim

/-- Monotonicity of periodic box states under radius inequality. -/
theorem posWtBoxState_le_of_le (p : ℕ) {R₁ R₂ : ℕ → ℕ} (hle : ∀ m, R₁ m ≤ R₂ m) :
    posWtBoxData.toWireOrderSystem.le (posWtBoxState p R₁) (posWtBoxState p R₂) := by
  classical
  let G : MixedSubquotSeq posWtBoxData.NSeq := MixedSubquotSeq.fullSeq p posWtBoxData.NSeq
  let G_out := Quotient.out (Quotient.mk posWtBoxData.objSetoid G)
  change posWtBoxData.SmallCover
    ((periodicBoxRaw posWtBoxData p R₁).imageHom (posWtBoxData.castHomAt G G_out)).sets
    ((periodicBoxRaw posWtBoxData p R₂).imageHom (posWtBoxData.castHomAt G G_out)).sets
  refine posWtBoxData.smallCover_image_hom (posWtBoxData.castHomAt G G_out)
    (posWtBoxData.smallCover_of_subset (Filter.Eventually.of_forall fun m => ?_))
  have : NeZero (posWtBoxData.NSeq m) := ⟨(posWtBoxData.hN_pos m).ne'⟩
  refine Finset.image_subset_image fun x hx => ?_
  rw [mem_periodicBox] at hx ⊢
  exact hx.trans (hle m)

/-- Generic arrow criterion in `posWtBoxData.toWireOrderSystem`: a small cover of raw images
`(S_raw.imageHom f).sets` by `T_raw.sets` yields `W.Arrow (posWtReal.realHom f) S T`. -/
theorem posWt_arrow_of_smallCover {p q : ℕ} {R₁ R₂ : ℕ → ℕ}
    (f : ∀ m, (MixedSubquotSeq.fullSeq p posWtN).carrier m →+
      (MixedSubquotSeq.fullSeq q posWtN).carrier m)
    (hcov : posWtBoxData.SmallCover
      ((periodicBoxRaw posWtBoxData p R₁).imageHom f).sets
      (periodicBoxRaw posWtBoxData q R₂).sets) :
    posWtBoxData.toWireOrderSystem.Arrow (posWtReal.realHom f)
      (posWtBoxState p R₁) (posWtBoxState q R₂) := by
  classical
  let G : MixedSubquotSeq posWtBoxData.NSeq := MixedSubquotSeq.fullSeq p posWtBoxData.NSeq
  let H : MixedSubquotSeq posWtBoxData.NSeq := MixedSubquotSeq.fullSeq q posWtBoxData.NSeq
  let G_out := Quotient.out (Quotient.mk posWtBoxData.objSetoid G)
  let H_out := Quotient.out (Quotient.mk posWtBoxData.objSetoid H)
  rcases @Quotient.exact _ posWtBoxData.objSetoid _ _
    (Quotient.out_eq (Quotient.mk posWtBoxData.objSetoid G)) with ⟨mG, hmG⟩
  change posWtBoxData.SmallCover
    (((periodicBoxRaw posWtBoxData p R₁).imageHom (posWtBoxData.castHomAt G G_out)).imageHom
      (fun m => (posWtBoxData.castHomAt H H_out m).comp
        ((f m).comp (posWtBoxData.castHomAt G_out G m)))).sets
    ((periodicBoxRaw posWtBoxData q R₂).imageHom (posWtBoxData.castHomAt H H_out)).sets
  have h1 := posWtBoxData.smallCover_image_hom (posWtBoxData.castHomAt H H_out) hcov
  refine posWtBoxData.smallCover_trans ?_ h1
  refine posWtBoxData.smallCover_of_subset ?_
  filter_upwards [posWtBoxData.hU_atTop (Filter.Ici_mem_atTop mG)] with m hm
  have hc := posWtBoxData.castHomAt_comp_of_eq (hmG m hm).symm (hmG m hm)
  rw [posWtBoxData.castHomAt_self G m] at hc
  intro y hy
  dsimp only [BoxWireScaleData.ApproxRaw.imageHom] at hy ⊢
  rcases Finset.mem_image.mp hy with ⟨z, hz, rfl⟩
  rcases Finset.mem_image.mp hz with ⟨x, hx, rfl⟩
  refine Finset.mem_image.mpr ⟨f m x, Finset.mem_image.mpr ⟨x, hx, rfl⟩, ?_⟩
  exact congrArg (fun u => posWtBoxData.castHomAt H H_out m (f m u))
    (DFunLike.congr_fun hc x).symm

/-- Exact mixed sizes of all 5 simultaneous positive-weight states and their nested order. -/
theorem posWt_five_mixed_sizes_and_order (n : ℕ) :
    let W := posWtBoxData.toWireOrderSystem
    W.size posWtP_marker = 7 ∧
    W.size (posWtP_box n) = 7 * (n : ℝ) ∧
    W.size (posWtM_box n) = 8 * (n : ℝ) ∧
    W.size (posWtU_box n) = 9 * (n : ℝ) ∧
    W.size posWtT_row = 10 ∧
    W.le (posWtP_box n) (posWtM_box n) ∧
    W.le (posWtM_box n) (posWtU_box n) := by
  have hP := posWtBoxState_size_eq 2 posWtRadP posWtQuotP ((7 : ℝ) / 2)
    posWtRadP_mul_quot (fun m => Nat.mul_pos (Nat.pow_pos Nat.zero_lt_two) (posWtEll_pos m))
    (fun _ => Nat.pow_pos Nat.zero_lt_two) tendsto_log_posWtRadP_div
  have hPn := posWtBoxState_size_eq (2 * n) posWtRadP posWtQuotP ((7 : ℝ) / 2)
    posWtRadP_mul_quot (fun m => Nat.mul_pos (Nat.pow_pos Nat.zero_lt_two) (posWtEll_pos m))
    (fun _ => Nat.pow_pos Nat.zero_lt_two) tendsto_log_posWtRadP_div
  have hMn := posWtBoxState_size_eq (2 * n) posWtRadM posWtQuotM 4
    posWtRadM_mul_quot (fun m => Nat.mul_pos (Nat.pow_pos Nat.zero_lt_two) (posWtEll_pos m))
    (fun _ => Nat.pow_pos Nat.zero_lt_two) tendsto_log_posWtRadM_div
  have hUn := posWtBoxState_size_eq (2 * n) posWtRadU posWtQuotU ((9 : ℝ) / 2)
    posWtRadU_mul_quot (fun m => Nat.mul_pos (Nat.pow_pos Nat.zero_lt_two) (posWtEll_pos m))
    (fun _ => Nat.pow_pos Nat.zero_lt_two) tendsto_log_posWtRadU_div
  have hT := posWtBoxState_size_eq 2 posWtRadT posWtQuotT 5
    posWtRadT_mul_quot (fun m => Nat.mul_pos (Nat.pow_pos Nat.zero_lt_two) (posWtEll_pos m))
    (fun _ => Nat.pow_pos Nat.zero_lt_two) tendsto_log_posWtRadT_div
  refine ⟨by rw [posWtP_marker, hP]; norm_num,
    by rw [posWtP_box, hPn]; push_cast; ring,
    by rw [posWtM_box, hMn]; push_cast; ring,
    by rw [posWtU_box, hUn]; push_cast; ring,
    by rw [posWtT_row, hT]; norm_num,
    posWtBoxState_le_of_le (2 * n) (fun m => (posWt_rad_chain m).1),
    posWtBoxState_le_of_le (2 * n) (fun m => (posWt_rad_chain m).2.1)⟩

end PosWtGeneralHelpers

section PosWtSubgroupBoxCounting

/-- Exact 1D centered-box count for multiples of `step` inside `ZMod (step * q)` when
`R < (step * q) / 2`: `|{ x : ZMod (step * q) | q • x = 0 ∧ torusCoordDist x 0 ≤ R }| = 1 + 2 * (R / step)`. -/
lemma card_torsion_inter_coordBox {step q R : ℕ} (hstep : 0 < step) (hq : 0 < q)
    (hR : R < (step * q) / 2) :
    haveI : NeZero (step * q) := ⟨(Nat.mul_pos hstep hq).ne'⟩
    (Finset.univ.filter (fun x : ZMod (step * q) =>
      q • x = 0 ∧ torusCoordDist x 0 ≤ R)).card = 1 + 2 * (R / step) := by
  classical
  have : NeZero (step * q) := ⟨(Nat.mul_pos hstep hq).ne'⟩
  set K := R / step
  let ι : Fin (1 + 2 * K) → ZMod (step * q) := fun j =>
    (((j.val : ℤ) - (K : ℤ)) * (step : ℤ) : ZMod (step * q))
  have hK_le : K * step ≤ R := Nat.div_mul_le_self R step
  have hval_bound : ∀ j : Fin (1 + 2 * K),
      (((j.val : ℤ) - (K : ℤ)) * (step : ℤ)).natAbs ≤ R := fun j => by
    have hj : j.val ≤ 2 * K := by omega
    have h1 : ((j.val : ℤ) - (K : ℤ)).natAbs ≤ K := by omega
    calc (((j.val : ℤ) - (K : ℤ)) * (step : ℤ)).natAbs
        = ((j.val : ℤ) - (K : ℤ)).natAbs * step := by rw [Int.natAbs_mul, Int.natAbs_natCast]
      _ ≤ K * step := Nat.mul_le_mul_right step h1
      _ ≤ R := hK_le
  have hι_mem : ∀ j : Fin (1 + 2 * K),
      q • ι j = 0 ∧ torusCoordDist (ι j) 0 ≤ R := fun j => by
    constructor
    · rw [nsmul_eq_mul]
      calc (q : ZMod (step * q)) * ι j
          = (((j.val : ℤ) - (K : ℤ)) : ZMod (step * q)) * ((step * q : ℕ) : ZMod (step * q)) := by
            dsimp only [ι]; push_cast; ring
        _ = 0 := by rw [ZMod.natCast_self, mul_zero]
    · set z : ℤ := ((j.val : ℤ) - (K : ℤ)) * (step : ℤ)
      have hz_cast : ι j = (z : ZMod (step * q)) := by
        dsimp only [ι, z]; push_cast; rfl
      have hz_eq : (z : ZMod (step * q)) = z • (1 : ZMod (step * q)) := by simp
      have h1 : torusCoordDist (1 : ZMod (step * q)) 0 ≤ 1 := by
        unfold torusCoordDist
        refine (min_le_left _ _).trans ?_
        rw [sub_zero, ← Nat.cast_one, ZMod.val_natCast]
        exact Nat.mod_le 1 (step * q)
      rw [hz_cast]
      calc torusCoordDist (z : ZMod (step * q)) 0
          = torusCoordDist (z • (1 : ZMod (step * q))) 0 := by rw [hz_eq]
        _ ≤ z.natAbs * torusCoordDist (1 : ZMod (step * q)) 0 := torusCoordDist_zsmul_zero_le z 1
        _ ≤ z.natAbs * 1 := Nat.mul_le_mul_left _ h1
        _ = z.natAbs := mul_one _
        _ ≤ R := hval_bound j
  have hι_inj : Function.Injective ι := fun j₁ j₂ hEq => by
    have hdiff0 : ((((j₁.val : ℤ) - (j₂.val : ℤ)) * (step : ℤ) : ℤ) : ZMod (step * q)) = 0 := by
      have hsub : ι j₁ - ι j₂ = 0 := sub_eq_zero.mpr hEq
      dsimp only [ι] at hsub
      convert hsub using 1
      push_cast; ring
    have hdvd : ((step * q : ℕ) : ℤ) ∣ ((j₁.val : ℤ) - (j₂.val : ℤ)) * (step : ℤ) :=
      (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp hdiff0
    have habs_lt : (((j₁.val : ℤ) - (j₂.val : ℤ)) * (step : ℤ)).natAbs < step * q := by
      have h1 : (j₁.val : ℤ) - (j₂.val : ℤ) =
          ((j₁.val : ℤ) - (K : ℤ)) - ((j₂.val : ℤ) - (K : ℤ)) := by ring
      have h2 : (((j₁.val : ℤ) - (j₂.val : ℤ)) * (step : ℤ)).natAbs ≤
          (((j₁.val : ℤ) - (K : ℤ)) * (step : ℤ)).natAbs +
          (((j₂.val : ℤ) - (K : ℤ)) * (step : ℤ)).natAbs := by
        rw [h1, sub_mul]; exact Int.natAbs_sub_le _ _
      have hb1 := hval_bound j₁
      have hb2 := hval_bound j₂
      omega
    have hzero : ((j₁.val : ℤ) - (j₂.val : ℤ)) * (step : ℤ) = 0 := by
      rcases hdvd with ⟨t, ht⟩
      by_contra hne
      have htne : t ≠ 0 := by intro ht0; subst ht0; rw [mul_zero] at ht; exact hne ht
      have htabs : 1 ≤ t.natAbs := Int.natAbs_pos.mpr htne
      have hge : step * q ≤ (((j₁.val : ℤ) - (j₂.val : ℤ)) * (step : ℤ)).natAbs := by
        rw [ht, Int.natAbs_mul, Int.natAbs_natCast]
        exact Nat.le_mul_of_pos_right _ htabs
      omega
    have hstep_ne : (step : ℤ) ≠ 0 := Nat.cast_ne_zero.mpr hstep.ne'
    have hsub0 : (j₁.val : ℤ) - (j₂.val : ℤ) = 0 := (mul_eq_zero.mp hzero).resolve_right hstep_ne
    exact Fin.ext (by omega)
  have hsurj : ∀ x ∈ Finset.univ.filter (fun x : ZMod (step * q) =>
      q • x = 0 ∧ torusCoordDist x 0 ≤ R), ∃ j : Fin (1 + 2 * K), ι j = x := by
    intro x hx
    rcases (Finset.mem_filter.mp hx).2 with ⟨htors, hdist⟩
    set c : ℤ := centeredLift x
    have hc_cast : (c : ZMod (step * q)) = x := centeredLift_cast_self x
    have hc_abs : c.natAbs ≤ R := by rw [centeredLift_natAbs]; exact hdist
    have hq_c : (((q : ℤ) * c : ℤ) : ZMod (step * q)) = 0 := by
      rw [Int.cast_mul, Int.cast_natCast, hc_cast, ← nsmul_eq_mul]; exact htors
    have hdvd : ((step * q : ℕ) : ℤ) ∣ (q : ℤ) * c :=
      (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp hq_c
    have hstep_dvd : (step : ℤ) ∣ c := by
      rcases hdvd with ⟨t, ht⟩
      refine ⟨t, ?_⟩
      have hqZ : (q : ℤ) ≠ 0 := Nat.cast_ne_zero.mpr hq.ne'
      have h1 : (q : ℤ) * c = (q : ℤ) * ((step : ℤ) * t) := by push_cast at ht; linarith
      exact mul_left_cancel₀ hqZ h1
    rcases hstep_dvd with ⟨t, ht⟩
    have ht_abs : t.natAbs ≤ K := by
      have h1 : t.natAbs * step ≤ R := by
        calc t.natAbs * step = (step : ℤ).natAbs * t.natAbs := by rw [Int.natAbs_natCast, mul_comm]
          _ = ((step : ℤ) * t).natAbs := (Int.natAbs_mul _ _).symm
          _ = c.natAbs := by rw [ht]
          _ ≤ R := hc_abs
      exact (Nat.le_div_iff_mul_le hstep).mpr h1
    have hj_lt : (t + (K : ℤ)).toNat < 1 + 2 * K := by omega
    refine ⟨⟨(t + (K : ℤ)).toNat, hj_lt⟩, ?_⟩
    have htk1 : ((t + (K : ℤ)).toNat : ℤ) - (K : ℤ) = t := by omega
    have htk : (((t + (K : ℤ)).toNat : ℤ) - (K : ℤ)) * (step : ℤ) = c := by
      rw [htk1, mul_comm, ← ht]
    calc ι ⟨(t + (K : ℤ)).toNat, hj_lt⟩
        = ((((t + (K : ℤ)).toNat : ℤ) - (K : ℤ)) * (step : ℤ) : ZMod (step * q)) := rfl
      _ = (c : ZMod (step * q)) := by
          have := congrArg (Int.cast (R := ZMod (step * q))) htk
          simpa using this
      _ = x := hc_cast
  have hEq : Finset.univ.filter (fun x : ZMod (step * q) =>
      q • x = 0 ∧ torusCoordDist x 0 ≤ R) = Finset.univ.image ι := by
    ext x
    simp only [Finset.mem_image, Finset.mem_univ, true_and]
    constructor
    · exact hsurj x
    · rintro ⟨j, rfl⟩
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hι_mem j⟩
  rw [hEq, Finset.card_image_of_injective _ hι_inj, Finset.card_fin]

/-- Exact `p`-dimensional subgroup-box count: for `N = step * q` and `R < N / 2`,
`|{ x : Fin p → ZMod N | q • x = 0 ∧ x ∈ periodicBox R }| = (1 + 2 * (R / step)) ^ p`. -/
theorem card_torsionSubgroup_inter_periodicBox {p N step q R : ℕ}
    (hstep : 0 < step) (hq : 0 < q) (hN : N = step * q) (hR : R < N / 2) [NeZero N] :
    (Finset.univ.filter (fun x : Fin p → ZMod N =>
      q • x = 0 ∧ x ∈ periodicBox R)).card = (1 + 2 * (R / step)) ^ p := by
  classical
  subst hN
  let S1 : Finset (ZMod (step * q)) :=
    Finset.univ.filter (fun a : ZMod (step * q) => q • a = 0 ∧ torusCoordDist a 0 ≤ R)
  have hS_eq : Finset.univ.filter (fun x : Fin p → ZMod (step * q) =>
      q • x = 0 ∧ x ∈ periodicBox R) = Fintype.piFinset (fun _ : Fin p => S1) := by
    ext x
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fintype.mem_piFinset, S1,
      mem_periodicBox, torusDist, Finset.sup_le_iff]
    constructor
    · rintro ⟨ht, hd⟩ i
      exact ⟨by simpa using congrFun ht i, hd i trivial⟩
    · intro h
      exact ⟨funext fun i => (h i).1, fun i _ => (h i).2⟩
  rw [hS_eq, Fintype.card_piFinset, Finset.prod_const, Finset.card_fin]
  exact congrArg (· ^ p) (card_torsion_inter_coordBox hstep hq hR)

/-- Generic normalized restriction size of `[B_p(RSeq)]` onto the `qSeq`-torsion subgroup
`H_m = { x | qSeq m • x = 0 }` when `stepSeq m * qSeq m = posWtN m`, `2 * RSeq m < posWtN m / 2`,
and `log (1 + 2 * (RSeq m / stepSeq m)) / log k_m → β` (and similarly for `2 * RSeq m`). -/
theorem posWt_restrict_torsion_size_eq (p : ℕ) (RSeq stepSeq qSeq : ℕ → ℕ) (β : ℝ)
    (hstep : ∀ m, 0 < stepSeq m) (hq : ∀ m, 0 < qSeq m)
    (hN : ∀ m, posWtN m = stepSeq m * qSeq m)
    (hR : ∀ m, 2 * RSeq m < posWtN m / 2)
    (H : ∀ m, AddSubgroup (Fin p → ZMod (posWtN m)))
    (hH_iff : ∀ m (x : Fin p → ZMod (posWtN m)), x ∈ H m ↔ qSeq m • x = 0)
    (hlo_lim : Filter.Tendsto
      (fun m => Real.log ((1 + 2 * (RSeq m / stepSeq m) : ℕ) : ℝ) / Real.log (posWtK m))
      Filter.atTop (nhds β))
    (hhi_lim : Filter.Tendsto
      (fun m => Real.log ((1 + 2 * ((2 * RSeq m) / stepSeq m) : ℕ) : ℝ) / Real.log (posWtK m))
      Filter.atTop (nhds β)) :
    let W := posWtBoxData.toWireOrderSystem
    let G := MixedSubquotSeq.fullSeq p posWtN
    W.size (W.restrict (posWtReal.realHom (G.subIncl H (fun _ => bot_le) (fun _ => le_top)))
      (posWtBoxState p RSeq)) = (p : ℝ) * β := by
  classical
  intro W G
  let G' : MixedSubquotSeq posWtBoxData.NSeq := MixedSubquotSeq.fullSeq p posWtBoxData.NSeq
  let H' : ∀ m, AddSubgroup (Fin p → ZMod (posWtBoxData.NSeq m)) := H
  let G_out := Quotient.out (Quotient.mk posWtBoxData.objSetoid G')
  have hG_rel : posWtBoxData.ObjRel G' G_out :=
    posWtBoxData.objSetoid.iseqv.symm
      (@Quotient.exact _ posWtBoxData.objSetoid _ _ (Quotient.out_eq _))
  let H_seq : MixedSubquotSeq posWtBoxData.NSeq := G'.subSeq H' (fun _ => bot_le) (fun _ => le_top)
  let H_out := Quotient.out (Quotient.mk posWtBoxData.objSetoid H_seq)
  rcases @Quotient.exact _ posWtBoxData.objSetoid _ _
    (Quotient.out_eq (Quotient.mk posWtBoxData.objSetoid H_seq)) with ⟨mH, hmH⟩
  rcases hG_rel with ⟨mG, hmG⟩
  let S_raw := periodicBoxRaw posWtBoxData p RSeq
  let resRaw : posWtBoxData.ApproxRaw H_out :=
    (S_raw.imageHom (posWtBoxData.castHomAt G' G_out)).restrictHom
      (fun m => (posWtBoxData.castHomAt G' G_out m).comp
        ((G'.subIncl H' (fun _ => bot_le) (fun _ => le_top) m).comp
          (posWtBoxData.castHomAt H_out H_seq m)))
  change posWtBoxData.setSize H_out resRaw.sets = (p : ℝ) * β
  have hloU : Filter.Tendsto
      (fun m => (p : ℝ) * (Real.log ((1 + 2 * (RSeq m / stepSeq m) : ℕ) : ℝ) / Real.log (posWtK m)))
      (posWtBoxData.U : Filter ℕ) (nhds ((p : ℝ) * β)) :=
    tendsto_const_nhds.mul (hlo_lim.mono_left (Ultrafilter.of_le Filter.atTop))
  have hhiU : Filter.Tendsto
      (fun m => (p : ℝ) * (Real.log ((1 + 2 * ((2 * RSeq m) / stepSeq m) : ℕ) : ℝ) / Real.log (posWtK m)))
      (posWtBoxData.U : Filter ℕ) (nhds ((p : ℝ) * β)) :=
    tendsto_const_nhds.mul (hhi_lim.mono_left (Ultrafilter.of_le Filter.atTop))
  have hlim : Filter.Tendsto (posWtBoxData.setRatio H_out resRaw.sets)
      (posWtBoxData.U : Filter ℕ) (nhds ((p : ℝ) * β)) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hloU hhiU ?_ ?_
    · filter_upwards [posWtBoxData.hr_pos,
        posWtBoxData.hU_atTop (Filter.Ici_mem_atTop (max mH mG))] with m hrpos hm
      have : NeZero (posWtBoxData.NSeq m) := ⟨(posWtBoxData.hN_pos m).ne'⟩
      have : NeZero (posWtN m) := ⟨(posWtBoxData.hN_pos m).ne'⟩
      have hmH' : mH ≤ m := (le_max_left _ _).trans hm
      have hmG' : mG ≤ m := (le_max_right _ _).trans hm
      have hH_inv : ∀ y : H_seq.carrier m,
          posWtBoxData.castHomAt H_out H_seq m (posWtBoxData.castHomAt H_seq H_out m y) = y := by
        have hc := posWtBoxData.castHomAt_comp_of_eq (hmH m hmH').symm (hmH m hmH')
        rw [posWtBoxData.castHomAt_self H_seq m] at hc
        exact fun y => DFunLike.congr_fun hc y
      let φ : (Fin p → ZMod (posWtBoxData.NSeq m)) → H_out.carrier m := fun v =>
        if hv : v ∈ H' m then
          posWtBoxData.castHomAt H_seq H_out m
            (QuotientAddGroup.mk' ((⊥ : AddSubgroup _).addSubgroupOf (H' m)) ⟨v, hv⟩)
        else 0
      let B1 := Finset.univ.filter (fun v : Fin p → ZMod (posWtBoxData.NSeq m) =>
        qSeq m • v = 0 ∧ v ∈ periodicBox (RSeq m))
      have hφ_inj : Set.InjOn φ B1 := fun v₁ hv₁ v₂ hv₂ hEq => by
        have h1 : v₁ ∈ H' m := (hH_iff m v₁).mpr (Finset.mem_filter.mp hv₁).2.1
        have h2 : v₂ ∈ H' m := (hH_iff m v₂).mpr (Finset.mem_filter.mp hv₂).2.1
        simp only [φ, h1, h2, ↓reduceDIte] at hEq
        have h3 := (posWtBoxData.castHomAt_bijective_of_eq (hmH m hmH').symm).1 hEq
        have h4 := (QuotientAddGroup.eq).mp h3
        have h6 : -v₁ + v₂ = 0 := AddSubgroup.mem_bot.mp h4
        exact neg_add_eq_zero.mp h6
      have hφ_sub : B1.image φ ⊆ resRaw.sets m := by
        intro x hx
        rcases Finset.mem_image.mp hx with ⟨v, hv, rfl⟩
        rcases (Finset.mem_filter.mp hv).2 with ⟨htors, hvB⟩
        have hvH : v ∈ H' m := (hH_iff m v).mpr htors
        refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
        have hmap : G'.subIncl H' (fun _ => bot_le) (fun _ => le_top) m
            (posWtBoxData.castHomAt H_out H_seq m (φ v)) =
            MixedSubquotSeq.fullSeqEquiv p posWtBoxData.NSeq m v := by
          have hφv : φ v = posWtBoxData.castHomAt H_seq H_out m
              (QuotientAddGroup.mk' ((⊥ : AddSubgroup _).addSubgroupOf (H' m)) ⟨v, hvH⟩) := by
            simp only [φ, hvH, ↓reduceDIte]
          rw [hφv]
          exact congrArg (G'.subIncl H' (fun _ => bot_le) (fun _ => le_top) m) (hH_inv _)
        change (posWtBoxData.castHomAt G' G_out m)
            (G'.subIncl H' (fun _ => bot_le) (fun _ => le_top) m
              (posWtBoxData.castHomAt H_out H_seq m (φ v))) ∈
          finsetAdd ((S_raw.sets m).image (posWtBoxData.castHomAt G' G_out m))
            ((S_raw.sets m).image (posWtBoxData.castHomAt G' G_out m))
        rw [hmap]
        have hmemS : MixedSubquotSeq.fullSeqEquiv p posWtBoxData.NSeq m v ∈ S_raw.sets m :=
          Finset.mem_image.mpr ⟨v, hvB, rfl⟩
        have h0S : (0 : G'.carrier m) ∈ S_raw.sets m := S_raw.zero_mem m
        refine mem_finsetAdd.mpr ⟨_, Finset.mem_image.mpr ⟨_, hmemS, rfl⟩,
          _, Finset.mem_image.mpr ⟨0, h0S, rfl⟩, ?_⟩
        rw [map_zero, add_zero]
      have hcard_ge : (1 + 2 * (RSeq m / stepSeq m)) ^ p ≤ (resRaw.sets m).card := by
        have hB1 : B1.card = (1 + 2 * (RSeq m / stepSeq m)) ^ p :=
          card_torsionSubgroup_inter_periodicBox (N := posWtN m) (hstep m) (hq m) (hN m)
            (by have := hR m; omega)
        calc (1 + 2 * (RSeq m / stepSeq m)) ^ p = B1.card := hB1.symm
          _ = (B1.image φ).card := (Finset.card_image_of_injOn hφ_inj).symm
          _ ≤ (resRaw.sets m).card := Finset.card_le_card hφ_sub
      have hrpos' : 0 < Real.log (posWtK m) := hrpos
      have hlog : (p : ℝ) * Real.log ((1 + 2 * (RSeq m / stepSeq m) : ℕ) : ℝ) ≤
          Real.log ((resRaw.sets m).card : ℝ) := by
        rw [← Real.log_pow]
        exact Real.log_le_log (by positivity) (by exact_mod_cast hcard_ge)
      change (p : ℝ) * (Real.log ((1 + 2 * (RSeq m / stepSeq m) : ℕ) : ℝ) / Real.log (posWtK m)) ≤
        Real.log ((resRaw.sets m).card : ℝ) / Real.log (posWtK m)
      rw [← mul_div_assoc]
      exact div_le_div_of_nonneg_right hlog hrpos'.le
    · filter_upwards [posWtBoxData.hr_pos,
        posWtBoxData.hU_atTop (Filter.Ici_mem_atTop (max mH mG))] with m hrpos hm
      have : NeZero (posWtBoxData.NSeq m) := ⟨(posWtBoxData.hN_pos m).ne'⟩
      have : NeZero (posWtN m) := ⟨(posWtBoxData.hN_pos m).ne'⟩
      have hmH' : mH ≤ m := (le_max_left _ _).trans hm
      have hmG' : mG ≤ m := (le_max_right _ _).trans hm
      have hG_inj := (posWtBoxData.castHomAt_bijective_of_eq (hmG m hmG')).1
      have hH_inj := (posWtBoxData.castHomAt_bijective_of_eq (hmH m hmH')).1
      have hsub_inj := G'.subIncl_injective H' (fun _ => bot_le) (fun _ => le_top) m
      let ψ : H_out.carrier m → Fin p → ZMod (posWtBoxData.NSeq m) := fun x =>
        (MixedSubquotSeq.fullSeqEquiv p posWtBoxData.NSeq m).symm
          (G'.subIncl H' (fun _ => bot_le) (fun _ => le_top) m
            (posWtBoxData.castHomAt H_out H_seq m x))
      have hψ_inj : Function.Injective ψ :=
        (MixedSubquotSeq.fullSeqEquiv p posWtBoxData.NSeq m).symm.injective.comp (hsub_inj.comp hH_inj)
      let B2 := Finset.univ.filter (fun v : Fin p → ZMod (posWtBoxData.NSeq m) =>
        qSeq m • v = 0 ∧ v ∈ periodicBox (2 * RSeq m))
      have hmaps : (resRaw.sets m).image ψ ⊆ B2 := by
        intro v hv
        rcases Finset.mem_image.mp hv with ⟨x, hx, rfl⟩
        have hx' : (posWtBoxData.castHomAt G' G_out m)
            (G'.subIncl H' (fun _ => bot_le) (fun _ => le_top) m
              (posWtBoxData.castHomAt H_out H_seq m x)) ∈
            finsetAdd ((S_raw.sets m).image (posWtBoxData.castHomAt G' G_out m))
              ((S_raw.sets m).image (posWtBoxData.castHomAt G' G_out m)) :=
          (Finset.mem_filter.mp hx).2
        refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_, ?_⟩
        · have hvH : ψ x ∈ H' m := by
            dsimp only [ψ]
            set z := posWtBoxData.castHomAt H_out H_seq m x
            induction z using QuotientAddGroup.induction_on with | H u =>
            change (MixedSubquotSeq.fullSeqEquiv p posWtBoxData.NSeq m).symm
              (QuotientAddGroup.mk' ((⊥ : AddSubgroup _).addSubgroupOf ⊤) ⟨u.1, trivial⟩) ∈ H' m
            have heq : (MixedSubquotSeq.fullSeqEquiv p posWtBoxData.NSeq m).symm
                (QuotientAddGroup.mk' ((⊥ : AddSubgroup _).addSubgroupOf ⊤) ⟨u.1, trivial⟩) = u.1 :=
              (MixedSubquotSeq.fullSeqEquiv p posWtBoxData.NSeq m).symm_apply_apply u.1
            rw [heq]; exact u.2
          exact (hH_iff m _).mp hvH
        · rcases mem_finsetAdd.mp hx' with ⟨a₁, ha₁, a₂, ha₂, hab⟩
          rcases Finset.mem_image.mp ha₁ with ⟨g₁, hg₁, rfl⟩
          rcases Finset.mem_image.mp ha₂ with ⟨g₂, hg₂, rfl⟩
          rcases Finset.mem_image.mp hg₁ with ⟨w₁, hw₁, rfl⟩
          rcases Finset.mem_image.mp hg₂ with ⟨w₂, hw₂, rfl⟩
          have hEq : MixedSubquotSeq.fullSeqEquiv p posWtBoxData.NSeq m w₁ +
              MixedSubquotSeq.fullSeqEquiv p posWtBoxData.NSeq m w₂ =
              G'.subIncl H' (fun _ => bot_le) (fun _ => le_top) m
                (posWtBoxData.castHomAt H_out H_seq m x) :=
            hG_inj ((map_add (posWtBoxData.castHomAt G' G_out m) _ _).trans hab)
          have hψ_eq : ψ x = w₁ + w₂ :=
            (MixedSubquotSeq.fullSeqEquiv p posWtBoxData.NSeq m).symm_apply_eq.mpr
              (hEq.symm.trans (map_add (MixedSubquotSeq.fullSeqEquiv p posWtBoxData.NSeq m) w₁ w₂).symm)
          rw [hψ_eq]
          have hsub := finsetAdd_periodicBox_subset (p := p) (N := posWtBoxData.NSeq m) (RSeq m) (RSeq m)
          rw [← two_mul] at hsub
          exact hsub (mem_finsetAdd.mpr ⟨w₁, hw₁, w₂, hw₂, rfl⟩)
      have hcard_le : (resRaw.sets m).card ≤ (1 + 2 * ((2 * RSeq m) / stepSeq m)) ^ p := by
        calc (resRaw.sets m).card = ((resRaw.sets m).image ψ).card :=
              (Finset.card_image_of_injective _ hψ_inj).symm
          _ ≤ B2.card := Finset.card_le_card hmaps
          _ = (1 + 2 * ((2 * RSeq m) / stepSeq m)) ^ p :=
              card_torsionSubgroup_inter_periodicBox (N := posWtN m) (hstep m) (hq m) (hN m) (hR m)
      have hpos : (0 : ℝ) < ((resRaw.sets m).card : ℝ) :=
        Nat.cast_pos.mpr (Finset.card_pos.mpr ⟨0, resRaw.zero_mem m⟩)
      have hrpos' : 0 < Real.log (posWtK m) := hrpos
      have hlog : Real.log ((resRaw.sets m).card : ℝ) ≤
          (p : ℝ) * Real.log ((1 + 2 * ((2 * RSeq m) / stepSeq m) : ℕ) : ℝ) := by
        rw [← Real.log_pow]
        exact Real.log_le_log hpos (by exact_mod_cast hcard_le)
      change Real.log ((resRaw.sets m).card : ℝ) / Real.log (posWtK m) ≤
        (p : ℝ) * (Real.log ((1 + 2 * ((2 * RSeq m) / stepSeq m) : ℕ) : ℝ) / Real.log (posWtK m))
      rw [← mul_div_assoc]
      exact div_le_div_of_nonneg_right hlog hrpos'.le
  exact tendsto_nhds_unique (posWtBoxData.setSize_tendsto H_out resRaw.sets resRaw.nonempty) hlim

private lemma tendsto_log_one_add_two_mul_pow2 (e : ℕ → ℕ) (γ : ℝ)
    (he : Filter.Tendsto (fun m => (e m : ℝ) * Real.log 2 / Real.log (posWtK m))
      Filter.atTop (nhds γ)) :
    Filter.Tendsto
      (fun m => Real.log ((1 + 2 * 2 ^ e m : ℕ) : ℝ) / Real.log (posWtK m))
      Filter.atTop (nhds γ) := by
  have hhi : Filter.Tendsto
      (fun m => (e m : ℝ) * Real.log 2 / Real.log (posWtK m) + Real.log 3 / Real.log (posWtK m))
      Filter.atTop (nhds γ) := by
    have h0 : Filter.Tendsto (fun m => Real.log 3 / Real.log (posWtK m))
        Filter.atTop (nhds 0) := tendsto_const_nhds.div_atTop tendsto_log_posWtK
    simpa using he.add h0
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' he hhi
    (Filter.Eventually.of_forall fun m => ?_) (Filter.Eventually.of_forall fun m => ?_)
  · have hr := log_posWtK_pos m
    have hle : (2 : ℝ) ^ e m ≤ ((1 + 2 * 2 ^ e m : ℕ) : ℝ) := by
      have : 2 ^ e m ≤ 1 + 2 * 2 ^ e m := by omega
      exact_mod_cast this
    have hlog : (e m : ℝ) * Real.log 2 ≤ Real.log ((1 + 2 * 2 ^ e m : ℕ) : ℝ) := by
      rw [← Real.log_pow]; exact Real.log_le_log (by positivity) hle
    exact div_le_div_of_nonneg_right hlog hr.le
  · have hr := log_posWtK_pos m
    have hle : ((1 + 2 * 2 ^ e m : ℕ) : ℝ) ≤ 3 * (2 : ℝ) ^ e m := by
      have h1 : 1 ≤ 2 ^ e m := Nat.one_le_two_pow
      have h2 : 1 + 2 * 2 ^ e m ≤ 3 * 2 ^ e m := by omega
      exact_mod_cast h2
    have hlog : Real.log ((1 + 2 * 2 ^ e m : ℕ) : ℝ) ≤
        (e m : ℝ) * Real.log 2 + Real.log 3 := by
      calc Real.log ((1 + 2 * 2 ^ e m : ℕ) : ℝ)
          ≤ Real.log (3 * (2 : ℝ) ^ e m) := Real.log_le_log (by positivity) hle
        _ = Real.log 3 + Real.log ((2 : ℝ) ^ e m) := Real.log_mul (by norm_num) (by positivity)
        _ = (e m : ℝ) * Real.log 2 + Real.log 3 := by rw [Real.log_pow]; ring
    rw [← add_div]
    exact div_le_div_of_nonneg_right hlog hr.le

/-- Exact binary-band sizes (`K_bin` = `2^(a+b)`-torsion = multiples of `ℓ_m`) of all 5 states:
`5, 5n, 6n, 7n, 8`. -/
theorem posWt_five_binary_sizes (n : ℕ) :
    let W := posWtBoxData.toWireOrderSystem
    let K_2 := fun m => mixedFullBinSub (posWtA m) (posWtB m) (posWtEll m)
    let K_2n := fun m =>
      ({ carrier := { x : Fin (2 * n) → ZMod (posWtN m) | (2 ^ (posWtA m + posWtB m) : ℕ) • x = 0 }
         zero_mem' := by simp
         add_mem' := fun ha hb => by
           change (2 ^ (posWtA m + posWtB m) : ℕ) • (_ + _) = 0
           rw [smul_add, ha, hb, add_zero]
         neg_mem' := fun ha => by
           change (2 ^ (posWtA m + posWtB m) : ℕ) • (-_) = 0
           rw [smul_neg, ha, neg_zero] } : AddSubgroup (Fin (2 * n) → ZMod (posWtN m)))
    let G2 := MixedSubquotSeq.fullSeq 2 posWtN
    let G2n := MixedSubquotSeq.fullSeq (2 * n) posWtN
    W.size (W.restrict (posWtReal.realHom (G2.subIncl K_2 (fun _ => bot_le) (fun _ => le_top)))
      posWtP_marker) = 5 ∧
    W.size (W.restrict (posWtReal.realHom (G2n.subIncl K_2n (fun _ => bot_le) (fun _ => le_top)))
      (posWtP_box n)) = 5 * (n : ℝ) ∧
    W.size (W.restrict (posWtReal.realHom (G2n.subIncl K_2n (fun _ => bot_le) (fun _ => le_top)))
      (posWtM_box n)) = 6 * (n : ℝ) ∧
    W.size (W.restrict (posWtReal.realHom (G2n.subIncl K_2n (fun _ => bot_le) (fun _ => le_top)))
      (posWtU_box n)) = 7 * (n : ℝ) ∧
    W.size (W.restrict (posWtReal.realHom (G2.subIncl K_2 (fun _ => bot_le) (fun _ => le_top)))
      posWtT_row) = 8 := by
  intro W K_2 K_2n G2 G2n
  have hN_mul : ∀ m, posWtN m = posWtEll m * 2 ^ (posWtA m + posWtB m) := fun m => by
    dsimp [posWtN]; ring
  have hstep_pos := posWtEll_pos
  have hq_pos : ∀ m, 0 < 2 ^ (posWtA m + posWtB m) := fun _ => Nat.pow_pos Nat.zero_lt_two
  have h1_div : ∀ (e : ℕ → ℕ) (m : ℕ), (2 ^ e m * posWtEll m) / posWtEll m = 2 ^ e m := fun e m =>
    Nat.mul_div_cancel _ (posWtEll_pos m)
  have h2_div : ∀ (e : ℕ → ℕ) (m : ℕ), (2 * (2 ^ e m * posWtEll m)) / posWtEll m = 2 ^ (e m + 1) :=
    fun e m => by
      have h : 2 * (2 ^ e m * posWtEll m) = 2 ^ (e m + 1) * posWtEll m := by rw [pow_succ]; ring
      rw [h, Nat.mul_div_cancel _ (posWtEll_pos m)]
  have he_succ : ∀ (e : ℕ → ℕ) (γ : ℝ),
      Filter.Tendsto (fun m => (e m : ℝ) * Real.log 2 / Real.log (posWtK m)) Filter.atTop (nhds γ) →
      Filter.Tendsto (fun m => ((e m + 1 : ℕ) : ℝ) * Real.log 2 / Real.log (posWtK m))
        Filter.atTop (nhds γ) := fun e γ he => by
    have hcongr : (fun m => ((e m + 1 : ℕ) : ℝ) * Real.log 2 / Real.log (posWtK m)) =
        fun m => (e m : ℝ) * Real.log 2 / Real.log (posWtK m) + Real.log 2 / Real.log (posWtK m) := by
      funext m; push_cast; rw [add_mul, one_mul, add_div]
    rw [hcongr]
    simpa using he.add (tendsto_const_nhds.div_atTop tendsto_log_posWtK)
  have hbm_s : Filter.Tendsto
      (fun m => ((posWtB m - posWtS m : ℕ) : ℝ) * Real.log 2 / Real.log (posWtK m))
      Filter.atTop (nhds ((5 : ℝ) / 2)) := by
    have hcongr : (fun m => ((posWtB m - posWtS m : ℕ) : ℝ) * Real.log 2 / Real.log (posWtK m)) =
        fun m => (posWtA m : ℝ) * Real.log 2 / Real.log (posWtK m) -
          (posWtS m : ℝ) * Real.log 2 / Real.log (posWtK m) := by
      funext m; rw [Nat.cast_sub (posWtS_le_posWtB m), sub_mul, sub_div]
    rw [hcongr]
    have h := tendsto_posWtA_rate.sub tendsto_posWtS_rate
    norm_num at h; exact h
  have hbm_qs : Filter.Tendsto
      (fun m => ((posWtB m + posWtQ m - posWtS m : ℕ) : ℝ) * Real.log 2 / Real.log (posWtK m))
      Filter.atTop (nhds ((7 : ℝ) / 2)) := by
    have hcongr : (fun m => ((posWtB m + posWtQ m - posWtS m : ℕ) : ℝ) * Real.log 2 / Real.log (posWtK m)) =
        fun m => (posWtA m : ℝ) * Real.log 2 / Real.log (posWtK m) +
          (posWtQ m : ℝ) * Real.log 2 / Real.log (posWtK m) -
          (posWtS m : ℝ) * Real.log 2 / Real.log (posWtK m) := by
      funext m
      have hle : posWtS m ≤ posWtB m + posWtQ m := by have := posWtS_le_posWtQ m; omega
      rw [Nat.cast_sub hle, Nat.cast_add, sub_mul, add_mul, sub_div, add_div]
    rw [hcongr]
    have h := (tendsto_posWtA_rate.add tendsto_posWtQ_rate).sub tendsto_posWtS_rate
    norm_num at h; exact h
  have hbm_q : Filter.Tendsto
      (fun m => ((posWtB m + posWtQ m : ℕ) : ℝ) * Real.log 2 / Real.log (posWtK m))
      Filter.atTop (nhds 4) := by
    have hcongr : (fun m => ((posWtB m + posWtQ m : ℕ) : ℝ) * Real.log 2 / Real.log (posWtK m)) =
        fun m => (posWtA m : ℝ) * Real.log 2 / Real.log (posWtK m) +
          (posWtQ m : ℝ) * Real.log 2 / Real.log (posWtK m) := by
      funext m; rw [Nat.cast_add, add_mul, add_div]
    rw [hcongr]
    have h := tendsto_posWtA_rate.add tendsto_posWtQ_rate
    norm_num at h; exact h
  have hP2 := posWt_restrict_torsion_size_eq 2 posWtRadP posWtEll (fun m => 2 ^ (posWtA m + posWtB m))
    ((5 : ℝ) / 2) hstep_pos hq_pos hN_mul
    (fun m => two_mul_rad_lt_half_N ((posWt_rad_chain m).1.trans ((posWt_rad_chain m).2.1.trans (posWt_rad_chain m).2.2)))
    K_2 (fun _ _ => Iff.rfl)
    ((tendsto_log_one_add_two_mul_pow2 _ _ hbm_s).congr fun m => by
      dsimp only [posWtRadP]; rw [h1_div (fun k => posWtB k - posWtS k) m])
    ((tendsto_log_one_add_two_mul_pow2 _ _ (he_succ _ _ hbm_s)).congr fun m => by
      dsimp only [posWtRadP]; rw [h2_div (fun k => posWtB k - posWtS k) m])
  have hPn := posWt_restrict_torsion_size_eq (2 * n) posWtRadP posWtEll (fun m => 2 ^ (posWtA m + posWtB m))
    ((5 : ℝ) / 2) hstep_pos hq_pos hN_mul
    (fun m => two_mul_rad_lt_half_N ((posWt_rad_chain m).1.trans ((posWt_rad_chain m).2.1.trans (posWt_rad_chain m).2.2)))
    K_2n (fun _ _ => Iff.rfl)
    ((tendsto_log_one_add_two_mul_pow2 _ _ hbm_s).congr fun m => by
      dsimp only [posWtRadP]; rw [h1_div (fun k => posWtB k - posWtS k) m])
    ((tendsto_log_one_add_two_mul_pow2 _ _ (he_succ _ _ hbm_s)).congr fun m => by
      dsimp only [posWtRadP]; rw [h2_div (fun k => posWtB k - posWtS k) m])
  have hMn := posWt_restrict_torsion_size_eq (2 * n) posWtRadM posWtEll (fun m => 2 ^ (posWtA m + posWtB m))
    3 hstep_pos hq_pos hN_mul
    (fun m => two_mul_rad_lt_half_N ((posWt_rad_chain m).2.1.trans (posWt_rad_chain m).2.2))
    K_2n (fun _ _ => Iff.rfl)
    ((tendsto_log_one_add_two_mul_pow2 _ _ tendsto_posWtA_rate).congr fun m => by
      dsimp only [posWtRadM]; rw [h1_div posWtB m])
    ((tendsto_log_one_add_two_mul_pow2 _ _ (he_succ _ _ tendsto_posWtA_rate)).congr fun m => by
      dsimp only [posWtRadM]; rw [h2_div posWtB m])
  have hUn := posWt_restrict_torsion_size_eq (2 * n) posWtRadU posWtEll (fun m => 2 ^ (posWtA m + posWtB m))
    ((7 : ℝ) / 2) hstep_pos hq_pos hN_mul
    (fun m => two_mul_rad_lt_half_N (posWt_rad_chain m).2.2)
    K_2n (fun _ _ => Iff.rfl)
    ((tendsto_log_one_add_two_mul_pow2 _ _ hbm_qs).congr fun m => by
      dsimp only [posWtRadU]; rw [h1_div (fun k => posWtB k + posWtQ k - posWtS k) m])
    ((tendsto_log_one_add_two_mul_pow2 _ _ (he_succ _ _ hbm_qs)).congr fun m => by
      dsimp only [posWtRadU]; rw [h2_div (fun k => posWtB k + posWtQ k - posWtS k) m])
  have hT2 := posWt_restrict_torsion_size_eq 2 posWtRadT posWtEll (fun m => 2 ^ (posWtA m + posWtB m))
    4 hstep_pos hq_pos hN_mul
    (fun m => two_mul_rad_lt_half_N le_rfl)
    K_2 (fun _ _ => Iff.rfl)
    ((tendsto_log_one_add_two_mul_pow2 _ _ hbm_q).congr fun m => by
      dsimp only [posWtRadT]; rw [h1_div (fun k => posWtB k + posWtQ k) m])
    ((tendsto_log_one_add_two_mul_pow2 _ _ (he_succ _ _ hbm_q)).congr fun m => by
      dsimp only [posWtRadT]; rw [h2_div (fun k => posWtB k + posWtQ k) m])
  refine ⟨by simpa [posWtP_marker] using (by rw [hP2]; norm_num),
    by simpa [posWtP_box] using (by rw [hPn]; push_cast; ring),
    by simpa [posWtM_box] using (by rw [hMn]; push_cast; ring),
    by simpa [posWtU_box] using (by rw [hUn]; push_cast; ring),
    by simpa [posWtT_row] using (by rw [hT2]; norm_num)⟩

private lemma tendsto_log_one_add_two_div_pow2 (e₁ e₂ : ℕ → ℕ) (γ : ℝ)
    (hdiff : Filter.Tendsto
      (fun m => ((e₁ m : ℝ) - (e₂ m : ℝ)) * Real.log 2 / Real.log (posWtK m))
      Filter.atTop (nhds γ)) :
    Filter.Tendsto
      (fun m => Real.log ((1 + 2 * (2 ^ e₁ m / 2 ^ e₂ m) : ℕ) : ℝ) / Real.log (posWtK m))
      Filter.atTop (nhds (max 0 γ)) := by
  have hlo : Filter.Tendsto
      (fun m => max 0 (((e₁ m : ℝ) - (e₂ m : ℝ)) * Real.log 2 / Real.log (posWtK m)))
      Filter.atTop (nhds (max 0 γ)) := tendsto_const_nhds.max hdiff
  have hhi : Filter.Tendsto
      (fun m => max 0 (((e₁ m : ℝ) - (e₂ m : ℝ)) * Real.log 2 / Real.log (posWtK m)) +
        Real.log 3 / Real.log (posWtK m))
      Filter.atTop (nhds (max 0 γ)) := by
    have h0 : Filter.Tendsto (fun m => Real.log 3 / Real.log (posWtK m))
        Filter.atTop (nhds 0) := tendsto_const_nhds.div_atTop tendsto_log_posWtK
    simpa using hlo.add h0
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlo hhi
    (Filter.Eventually.of_forall fun m => ?_) (Filter.Eventually.of_forall fun m => ?_)
  · have hr := log_posWtK_pos m
    rw [max_le_iff]
    constructor
    · exact div_nonneg (Real.log_nonneg (by norm_cast; omega)) hr.le
    · by_cases hle : e₂ m ≤ e₁ m
      · have hdiv : 2 ^ e₁ m / 2 ^ e₂ m = 2 ^ (e₁ m - e₂ m) := by
          have h1 : 2 ^ e₁ m = 2 ^ (e₁ m - e₂ m) * 2 ^ e₂ m := by
            rw [← pow_add, Nat.sub_add_cancel hle]
          rw [h1, Nat.mul_div_cancel _ (Nat.pow_pos Nat.zero_lt_two)]
        rw [hdiv]
        have hpow_le : (2 : ℝ) ^ (e₁ m - e₂ m) ≤ ((1 + 2 * 2 ^ (e₁ m - e₂ m) : ℕ) : ℝ) := by
          have : 2 ^ (e₁ m - e₂ m) ≤ 1 + 2 * 2 ^ (e₁ m - e₂ m) := by omega
          exact_mod_cast this
        have hlog : ((e₁ m : ℝ) - (e₂ m : ℝ)) * Real.log 2 ≤
            Real.log ((1 + 2 * 2 ^ (e₁ m - e₂ m) : ℕ) : ℝ) := by
          have hcast : ((e₁ m : ℝ) - (e₂ m : ℝ)) = ((e₁ m - e₂ m : ℕ) : ℝ) :=
            (Nat.cast_sub hle).symm
          rw [hcast, ← Real.log_pow]
          exact Real.log_le_log (by positivity) hpow_le
        exact div_le_div_of_nonneg_right hlog hr.le
      · have hlt : (e₁ m : ℝ) - (e₂ m : ℝ) ≤ 0 := by
          have : e₁ m ≤ e₂ m := by omega
          have : (e₁ m : ℝ) ≤ (e₂ m : ℝ) := Nat.cast_le.mpr this
          linarith
        have hneg : ((e₁ m : ℝ) - (e₂ m : ℝ)) * Real.log 2 / Real.log (posWtK m) ≤ 0 :=
          div_nonpos_of_nonpos_of_nonneg
            (mul_nonpos_of_nonpos_of_nonneg hlt (Real.log_pos one_lt_two).le) hr.le
        exact hneg.trans (div_nonneg (Real.log_nonneg (by norm_cast; omega)) hr.le)
  · have hr := log_posWtK_pos m
    by_cases hle : e₂ m ≤ e₁ m
    · have hdiv : 2 ^ e₁ m / 2 ^ e₂ m = 2 ^ (e₁ m - e₂ m) := by
        have h1 : 2 ^ e₁ m = 2 ^ (e₁ m - e₂ m) * 2 ^ e₂ m := by
          rw [← pow_add, Nat.sub_add_cancel hle]
        rw [h1, Nat.mul_div_cancel _ (Nat.pow_pos Nat.zero_lt_two)]
      rw [hdiv]
      have h3 : ((1 + 2 * 2 ^ (e₁ m - e₂ m) : ℕ) : ℝ) ≤ 3 * (2 : ℝ) ^ (e₁ m - e₂ m) := by
        have h1 : 1 ≤ 2 ^ (e₁ m - e₂ m) := Nat.one_le_two_pow
        have h2 : 1 + 2 * 2 ^ (e₁ m - e₂ m) ≤ 3 * 2 ^ (e₁ m - e₂ m) := by omega
        exact_mod_cast h2
      have hlog : Real.log ((1 + 2 * 2 ^ (e₁ m - e₂ m) : ℕ) : ℝ) ≤
          ((e₁ m : ℝ) - (e₂ m : ℝ)) * Real.log 2 + Real.log 3 := by
        have hcast : ((e₁ m - e₂ m : ℕ) : ℝ) = (e₁ m : ℝ) - (e₂ m : ℝ) := Nat.cast_sub hle
        calc Real.log ((1 + 2 * 2 ^ (e₁ m - e₂ m) : ℕ) : ℝ)
            ≤ Real.log (3 * (2 : ℝ) ^ (e₁ m - e₂ m)) := Real.log_le_log (by positivity) h3
          _ = Real.log 3 + Real.log ((2 : ℝ) ^ (e₁ m - e₂ m)) :=
              Real.log_mul (by norm_num) (by positivity)
          _ = ((e₁ m : ℝ) - (e₂ m : ℝ)) * Real.log 2 + Real.log 3 := by
              rw [Real.log_pow, hcast]; ring
      have hdiv_le : Real.log ((1 + 2 * 2 ^ (e₁ m - e₂ m) : ℕ) : ℝ) / Real.log (posWtK m) ≤
          ((e₁ m : ℝ) - (e₂ m : ℝ)) * Real.log 2 / Real.log (posWtK m) +
            Real.log 3 / Real.log (posWtK m) := by
        rw [← add_div]; exact div_le_div_of_nonneg_right hlog hr.le
      linarith [le_max_right (0 : ℝ) (((e₁ m : ℝ) - (e₂ m : ℝ)) * Real.log 2 / Real.log (posWtK m))]
    · have hlt : 2 ^ e₁ m < 2 ^ e₂ m := Nat.pow_lt_pow_right (by norm_num) (by omega)
      have hdiv0 : 2 ^ e₁ m / 2 ^ e₂ m = 0 := Nat.div_eq_of_lt hlt
      rw [hdiv0]
      simp only [mul_zero, add_zero, Nat.cast_one, Real.log_one, zero_div]
      have h1 : 0 ≤ max 0 (((e₁ m : ℝ) - (e₂ m : ℝ)) * Real.log 2 / Real.log (posWtK m)) :=
        le_max_left _ _
      have h2 : 0 ≤ Real.log 3 / Real.log (posWtK m) :=
        div_nonneg (Real.log_nonneg (by norm_num)) hr.le
      linarith

/-- **Sharp Binary Coldness Boundary (`B - R₀ = 2`) & Positivity Immediately Above `2`:**
For ANY cut sequence `vSeq ≤ posWtA` with `vSeq m * log 2 / log k_m → α`:
  `W.size (W.restrict (D(vSeq)) posWtT_row) = 2 * max 0 (α - 2)`.
In particular:
- For `α ≤ 2` (including the sharp boundary `α = 2 = B - R₀`!), `D(vSeq)` is **cold** on `posWtT_row`
  AND the quotient binary band size on `K_bin / D(vSeq)` equals `8 = 2*C + 2*h` (`C = 3, h = w = 1`).
- For `2 < α`, `W.size (W.restrict (D(vSeq)) posWtT_row) = 2 * (α - 2) > 0` (strictly positive!). -/
theorem posWt_T_row_lowBin_size (vSeq : ℕ → ℕ) (α : ℝ)
    (hv_le : ∀ m, vSeq m ≤ posWtA m)
    (hv_lim : Filter.Tendsto (fun m => (vSeq m : ℝ) * Real.log 2 / Real.log (posWtK m))
      Filter.atTop (nhds α)) :
    let W := posWtBoxData.toWireOrderSystem
    let G2 := MixedSubquotSeq.fullSeq 2 posWtN
    let Dv := fun m => mixedLowBinSub (posWtA m) (posWtB m) (vSeq m) (posWtEll m)
    W.size (W.restrict (posWtReal.realHom (G2.subIncl Dv (fun _ => bot_le) (fun _ => le_top)))
      posWtT_row) = 2 * max 0 (α - 2) := by
  intro W G2 Dv
  let stepSeq := fun m => 2 ^ (posWtA m + posWtB m - vSeq m) * posWtEll m
  let qSeq := fun m => 2 ^ (vSeq m)
  have hN_mul : ∀ m, posWtN m = stepSeq m * qSeq m := fun m => by
    have hle : vSeq m ≤ posWtA m + posWtB m := (hv_le m).trans (Nat.le_add_right _ _)
    dsimp [posWtN, stepSeq, qSeq]
    have h1 : 2 ^ (posWtA m + posWtB m - vSeq m) * posWtEll m * 2 ^ vSeq m =
        (2 ^ (posWtA m + posWtB m - vSeq m) * 2 ^ vSeq m) * posWtEll m := by ring
    rw [h1, ← pow_add, Nat.sub_add_cancel hle]
  have hDv_iff : ∀ m (x : Fin 2 → ZMod (posWtN m)), x ∈ Dv m ↔ qSeq m • x = 0 := fun m x => by
    change (2 ^ min (vSeq m) (posWtA m) : ℕ) • x = 0 ↔ (2 ^ vSeq m : ℕ) • x = 0
    rw [Nat.min_eq_left (hv_le m)]
  have hdiv1 : ∀ m, posWtRadT m / stepSeq m =
      2 ^ (posWtB m + posWtQ m) / 2 ^ (posWtA m + posWtB m - vSeq m) := fun m =>
    Nat.mul_div_mul_right _ _ (posWtEll_pos m)
  have hdiv2 : ∀ m, (2 * posWtRadT m) / stepSeq m =
      2 ^ (posWtB m + posWtQ m + 1) / 2 ^ (posWtA m + posWtB m - vSeq m) := fun m => by
    have h1 : 2 * posWtRadT m = 2 ^ (posWtB m + posWtQ m + 1) * posWtEll m := by
      dsimp [posWtRadT]; rw [pow_succ]; ring
    rw [h1]
    exact Nat.mul_div_mul_right _ _ (posWtEll_pos m)
  have hdiff1 : Filter.Tendsto
      (fun m => (((posWtB m + posWtQ m : ℕ) : ℝ) - ((posWtA m + posWtB m - vSeq m : ℕ) : ℝ)) *
        Real.log 2 / Real.log (posWtK m))
      Filter.atTop (nhds (α - 2)) := by
    have hcongr : (fun m =>
        (((posWtB m + posWtQ m : ℕ) : ℝ) - ((posWtA m + posWtB m - vSeq m : ℕ) : ℝ)) *
          Real.log 2 / Real.log (posWtK m)) =
        fun m => (vSeq m : ℝ) * Real.log 2 / Real.log (posWtK m) +
          (posWtQ m : ℝ) * Real.log 2 / Real.log (posWtK m) -
          (posWtA m : ℝ) * Real.log 2 / Real.log (posWtK m) := by
      funext m
      have hle : vSeq m ≤ posWtA m + posWtB m := (hv_le m).trans (Nat.le_add_right _ _)
      rw [Nat.cast_sub hle, Nat.cast_add, Nat.cast_add]
      ring
    rw [hcongr]
    have h := (hv_lim.add tendsto_posWtQ_rate).sub tendsto_posWtA_rate
    convert h using 2; ring
  have hdiff2 : Filter.Tendsto
      (fun m => (((posWtB m + posWtQ m + 1 : ℕ) : ℝ) - ((posWtA m + posWtB m - vSeq m : ℕ) : ℝ)) *
        Real.log 2 / Real.log (posWtK m))
      Filter.atTop (nhds (α - 2)) := by
    have hcongr : (fun m =>
        (((posWtB m + posWtQ m + 1 : ℕ) : ℝ) - ((posWtA m + posWtB m - vSeq m : ℕ) : ℝ)) *
          Real.log 2 / Real.log (posWtK m)) =
        fun m => (((posWtB m + posWtQ m : ℕ) : ℝ) - ((posWtA m + posWtB m - vSeq m : ℕ) : ℝ)) *
          Real.log 2 / Real.log (posWtK m) + Real.log 2 / Real.log (posWtK m) := by
      funext m; push_cast; ring
    rw [hcongr]
    simpa using hdiff1.add (tendsto_const_nhds.div_atTop tendsto_log_posWtK)
  have hres := posWt_restrict_torsion_size_eq 2 posWtRadT stepSeq qSeq (max 0 (α - 2))
    (fun m => Nat.mul_pos (Nat.pow_pos Nat.zero_lt_two) (posWtEll_pos m))
    (fun _ => Nat.pow_pos Nat.zero_lt_two) hN_mul
    (fun m => two_mul_rad_lt_half_N le_rfl) Dv hDv_iff
    (by simpa [hdiv1] using tendsto_log_one_add_two_div_pow2 _ _ _ hdiff1)
    (by simpa [hdiv2] using tendsto_log_one_add_two_div_pow2 _ _ _ hdiff2)
  simpa [posWtT_row] using hres

theorem posWt_T_row_sharp_cold_and_band (vSeq : ℕ → ℕ) (α : ℝ)
    (hv_le : ∀ m, vSeq m ≤ posWtA m)
    (hv_lim : Filter.Tendsto (fun m => (vSeq m : ℝ) * Real.log 2 / Real.log (posWtK m))
      Filter.atTop (nhds α)) (hα : α ≤ 2) :
    let W := posWtBoxData.toWireOrderSystem
    let G2 := MixedSubquotSeq.fullSeq 2 posWtN
    let Dv := fun m => mixedLowBinSub (posWtA m) (posWtB m) (vSeq m) (posWtEll m)
    let K := fun m => mixedFullBinSub (posWtA m) (posWtB m) (posWtEll m)
    W.restrict (posWtReal.realHom (G2.subIncl Dv (fun _ => bot_le) (fun _ => le_top)))
      posWtT_row = W.cold _ ∧
    W.size (W.restrict (posWtReal.realHom ((G2.quotSeq Dv (fun _ => bot_le) (fun _ => le_top)).subIncl K
      (fun _ => mixedLowBinSub_le_fullBinSub _ _ _ _) (fun _ => le_top)))
      (W.pushforward (posWtReal.realHom (G2.quotMk Dv (fun _ => bot_le) (fun _ => le_top)))
        posWtT_row)) = 8 := by
  intro W G2 Dv K
  have hsz := posWt_T_row_lowBin_size vSeq α hv_le hv_lim
  have hsz0 : W.size (W.restrict (posWtReal.realHom (G2.subIncl Dv (fun _ => bot_le) (fun _ => le_top)))
      posWtT_row) = 0 := by
    rw [hsz, max_eq_left (by linarith), mul_zero]
  have hcold : W.restrict (posWtReal.realHom (G2.subIncl Dv (fun _ => bot_le) (fun _ => le_top)))
      posWtT_row = W.cold _ :=
    (W.eq_of_le_of_size_eq (W.cold_le _) (by rw [W.size_cold, hsz0])).symm
  have hsub := (real_quotient_flag_size_sub posWtReal G2 Dv K
    (fun _ => bot_le) (fun _ => mixedLowBinSub_le_fullBinSub _ _ _ _) (fun _ => le_top)
    posWtT_row).2.2
  have hK8 := (posWt_five_binary_sizes 0).2.2.2.2
  refine ⟨hcold, ?_⟩
  have hK8' : W.size (W.restrict (posWtReal.realHom (G2.subIncl K (fun _ => bot_le) (fun _ => le_top)))
      posWtT_row) = 8 := hK8
  linarith [hsub, hK8', hsz0]

end PosWtSubgroupBoxCounting

section PosWtArrowsAndCalibration

private lemma torusCoordDist_sum_zero_le {ι : Type*} {N : ℕ} [NeZero N]
    (s : Finset ι) (f : ι → ZMod N) :
    torusCoordDist (s.sum f) 0 ≤ s.sum (fun i => torusCoordDist (f i) 0) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [torusCoordDist_self]
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    have htri := torusCoordDist_triangle (f a + s.sum f) (f a) 0
    have hsh : torusCoordDist (f a + s.sum f) (f a) = torusCoordDist (s.sum f) 0 := by
      have h := torusCoordDist_add_right (s.sum f) 0 (f a)
      simpa [add_comm, zero_add] using h
    rw [hsh] at htri
    exact htri.trans (by rw [add_comm]; exact Nat.add_le_add_left ih _)

private lemma isSmall_pow_two_mul_add_one (p : ℕ) (K : ℕ → ℕ)
    (hK : ∀ δ : ℝ, 0 < δ → ∃ m₀ : ℕ, ∀ m : ℕ, m₀ ≤ m → (K m : ℝ) ≤ (posWtK m) ^ δ) :
    posWtBoxData.IsSmall (fun m => (2 * K m + 1) ^ p) := by
  rw [BoxWireScaleData.IsSmall, Metric.tendsto_nhds]
  intro ε hε
  by_cases hp0 : p = 0
  · subst hp0
    filter_upwards with m
    simp [hε]
  · have hp_pos : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hp0)
    have hδ : 0 < ε / (2 * (p : ℝ)) := by positivity
    rcases hK (ε / (2 * (p : ℝ))) hδ with ⟨m₀, hm₀⟩
    have hlog3 : Filter.Tendsto (fun m => (p : ℝ) * Real.log 3 / Real.log (posWtK m))
        (posWtBoxData.U : Filter ℕ) (nhds 0) :=
      tendsto_const_nhds.div_atTop posWtBoxData.hr_tendsto
    filter_upwards [posWtBoxData.hr_pos,
      posWtBoxData.hU_atTop (Filter.Ici_mem_atTop m₀),
      hlog3 (Iio_mem_nhds (half_pos hε))] with m hm hm0 h3
    have hm' : 0 < Real.log (posWtK m) := hm
    have h3' : (p : ℝ) * Real.log 3 / Real.log (posWtK m) < ε / 2 := h3
    have hKm : (K m : ℝ) ≤ (posWtK m) ^ (ε / (2 * (p : ℝ))) := hm₀ m hm0
    have hpow_ge1 : (1 : ℝ) ≤ (posWtK m) ^ (ε / (2 * (p : ℝ))) :=
      Real.one_le_rpow (le_trans (by norm_num) (posWtK_ge_256 m)) hδ.le
    have h2K : ((2 * K m + 1 : ℕ) : ℝ) ≤ 3 * (posWtK m) ^ (ε / (2 * (p : ℝ))) := by
      push_cast; linarith
    have hmax_eq : max (1 : ℝ) (((2 * K m + 1) ^ p : ℕ) : ℝ) = (((2 * K m + 1) ^ p : ℕ) : ℝ) :=
      max_eq_right (by norm_cast; exact Nat.one_le_pow p _ (by omega))
    change dist (Real.log (max (1 : ℝ) (((2 * K m + 1) ^ p : ℕ) : ℝ)) / Real.log (posWtK m)) 0 < ε
    rw [hmax_eq]
    have hnonneg : 0 ≤ Real.log (((2 * K m + 1) ^ p : ℕ) : ℝ) / Real.log (posWtK m) :=
      div_nonneg (Real.log_nonneg (by norm_cast; exact Nat.one_le_pow p _ (by omega))) hm'.le
    have hlog_le : Real.log (((2 * K m + 1) ^ p : ℕ) : ℝ) ≤
        (p : ℝ) * Real.log 3 + (ε / 2) * Real.log (posWtK m) := by
      have hcast : (((2 * K m + 1) ^ p : ℕ) : ℝ) ≤ (3 * (posWtK m) ^ (ε / (2 * (p : ℝ)))) ^ p := by
        rw [Nat.cast_pow]; exact pow_le_pow_left₀ (by positivity) h2K p
      calc Real.log (((2 * K m + 1) ^ p : ℕ) : ℝ)
          ≤ Real.log ((3 * (posWtK m) ^ (ε / (2 * (p : ℝ)))) ^ p) :=
            Real.log_le_log (by positivity) hcast
        _ = (p : ℝ) * Real.log (3 * (posWtK m) ^ (ε / (2 * (p : ℝ)))) := Real.log_pow _ p
        _ = (p : ℝ) * (Real.log 3 + Real.log ((posWtK m) ^ (ε / (2 * (p : ℝ))))) := by
            rw [Real.log_mul (by norm_num) (Real.rpow_pos_of_pos (posWtK_pos m) _).ne']
        _ = (p : ℝ) * Real.log 3 + (p : ℝ) * ((ε / (2 * (p : ℝ))) * Real.log (posWtK m)) := by
            rw [Real.log_rpow (posWtK_pos m)]; ring
        _ = (p : ℝ) * Real.log 3 + (ε / 2) * Real.log (posWtK m) := by
            field_simp [hp_pos.ne']
    have hdiv_lt : Real.log (((2 * K m + 1) ^ p : ℕ) : ℝ) / Real.log (posWtK m) < ε := by
      have hle := div_le_div_of_nonneg_right hlog_le hm'.le
      rw [add_div, mul_div_cancel_right₀ _ hm'.ne'] at hle
      linarith
    rw [Real.dist_eq, sub_zero, abs_of_nonneg hnonneg]
    exact hdiv_lt

/-- **Simultaneous Column Arrows for Every Subpower Column:**
For ANY `n : ℕ` and ANY subpower column `c : ℕ → Fin n → ℤ`, `singleColSeqHom c` is a wire arrow
`posWtP_marker → posWtP_box n` (and by nesting, also `→ posWtM_box n → posWtU_box n`). -/
theorem posWt_col_arrow (n : ℕ) (c : ℕ → Fin n → ℤ)
    (hc_sub : ∀ δ : ℝ, 0 < δ → ∃ m₀ : ℕ, ∀ m : ℕ, m₀ ≤ m →
      ∀ i : Fin n, |(c m i : ℝ)| ≤ (posWtK m) ^ δ) :
    posWtBoxData.toWireOrderSystem.Arrow
      (posWtReal.realHom (singleColSeqHom (NSeq := posWtN) c))
      posWtP_marker (posWtP_box n) := by
  classical
  apply posWt_arrow_of_smallCover
  let K : ℕ → ℕ := fun m => Finset.univ.sup (fun i : Fin n => (c m i).natAbs)
  have hK_sub : ∀ δ : ℝ, 0 < δ → ∃ m₀ : ℕ, ∀ m : ℕ, m₀ ≤ m → (K m : ℝ) ≤ (posWtK m) ^ δ := by
    intro δ hδ
    rcases hc_sub δ hδ with ⟨m₀, hm₀⟩
    refine ⟨m₀, fun m hm => ?_⟩
    by_cases hn : n = 0
    · subst hn
      have hK0 : K m = 0 := by simp [K]
      rw [hK0, Nat.cast_zero]
      exact Real.rpow_nonneg (posWtK_pos m).le δ
    · have hne : (Finset.univ : Finset (Fin n)).Nonempty :=
        Finset.univ_nonempty_iff.mpr ⟨⟨0, Nat.pos_of_ne_zero hn⟩⟩
      obtain ⟨i₀, _, hi₀⟩ := Finset.exists_mem_eq_sup Finset.univ hne (fun i : Fin n => (c m i).natAbs)
      have hle : (K m : ℝ) = |(c m i₀ : ℝ)| := by
        dsimp only [K]; rw [hi₀]
        exact ((Int.cast_natCast (c m i₀).natAbs).symm.trans
          (congrArg (Int.cast : ℤ → ℝ) (Int.abs_eq_natAbs (c m i₀)).symm)).trans Int.cast_abs
      rw [hle]; exact hm₀ m hm i₀
  refine ⟨fun m => (2 * K m + 1) ^ (2 * n), isSmall_pow_two_mul_add_one (2 * n) K hK_sub,
    Filter.Eventually.of_forall fun m => ?_⟩
  have : NeZero (posWtBoxData.NSeq m) := ⟨(posWtBoxData.hN_pos m).ne'⟩
  let colMap : (Fin 2 → ZMod (posWtBoxData.NSeq m)) →+ (Fin (2 * n) → ZMod (posWtBoxData.NSeq m)) :=
    { toFun := fun x i =>
        if h : i.1 < n then (c m ⟨i.1, h⟩ : ZMod (posWtBoxData.NSeq m)) * x 0
        else (c m ⟨i.1 - n, by omega⟩ : ZMod (posWtBoxData.NSeq m)) * x 1
      map_zero' := by funext i; by_cases h : i.1 < n <;> simp [h]
      map_add' := fun u w => by funext i; by_cases h : i.1 < n <;> simp [h, mul_add] }
  have hsub : ((periodicBox (p := 2) (N := posWtBoxData.NSeq m) (posWtRadP m)).image colMap) ⊆
      periodicBox (p := 2 * n) (N := posWtBoxData.NSeq m) (K m * posWtRadP m) := by
    intro y hy
    rcases Finset.mem_image.mp hy with ⟨x, hx, rfl⟩
    rw [mem_periodicBox] at hx ⊢
    unfold torusDist
    rw [Finset.sup_le_iff]
    intro i _
    by_cases h : i.1 < n
    · have hci : (c m ⟨i.1, h⟩).natAbs ≤ K m :=
        Finset.le_sup (f := fun j : Fin n => (c m j).natAbs) (Finset.mem_univ _)
      have hx0 : torusCoordDist (x 0) 0 ≤ posWtRadP m :=
        (torusCoordDist_le_torusDist x 0 0).trans hx
      dsimp only [colMap, AddMonoidHom.coe_mk, ZeroHom.coe_mk, Pi.zero_apply]
      simp only [h, ↓reduceDIte]
      rw [← zsmul_eq_mul]
      exact (torusCoordDist_zsmul_zero_le (c m ⟨i.1, h⟩) (x 0)).trans (Nat.mul_le_mul hci hx0)
    · have hci : (c m ⟨i.1 - n, by omega⟩).natAbs ≤ K m :=
        Finset.le_sup (f := fun j : Fin n => (c m j).natAbs) (Finset.mem_univ _)
      have hx1 : torusCoordDist (x 1) 0 ≤ posWtRadP m :=
        (torusCoordDist_le_torusDist x 0 1).trans hx
      dsimp only [colMap, AddMonoidHom.coe_mk, ZeroHom.coe_mk, Pi.zero_apply]
      simp only [h, ↓reduceDIte]
      rw [← zsmul_eq_mul]
      exact (torusCoordDist_zsmul_zero_le (c m ⟨i.1 - n, by omega⟩) (x 1)).trans
        (Nat.mul_le_mul hci hx1)
  rcases (box_partition_cover_and_subgroup_card (k := K m) (u := posWtRadP m) _ hsub).1 with
    ⟨T, _, hT_card, hT_cov⟩
  have hcov_fin : CoversBy ((2 * K m + 1) ^ (2 * n))
      ((periodicBox (p := 2) (N := posWtBoxData.NSeq m) (posWtRadP m)).image colMap)
      (periodicBox (p := 2 * n) (N := posWtBoxData.NSeq m) (posWtRadP m)) :=
    ⟨T, hT_card, fun y hy => by
      rcases hT_cov y hy with ⟨t, ht, hyt⟩
      exact ⟨t, ht, y - t, hyt, (add_sub_cancel t y).symm⟩⟩
  have hcov_eq := coversBy_image_hom
    (MixedSubquotSeq.fullSeqEquiv (2 * n) posWtBoxData.NSeq m).toAddMonoidHom hcov_fin
  have himg_eq : (((periodicBox (p := 2) (N := posWtBoxData.NSeq m) (posWtRadP m)).image colMap).image
      (MixedSubquotSeq.fullSeqEquiv (2 * n) posWtBoxData.NSeq m).toAddMonoidHom) =
      (((periodicBoxRaw posWtBoxData 2 posWtRadP).imageHom
        (singleColSeqHom (NSeq := posWtBoxData.NSeq) c)).sets m) := by
    ext z
    dsimp only [BoxWireScaleData.ApproxRaw.imageHom, periodicBoxRaw]
    simp only [Finset.mem_image]
    constructor
    · rintro ⟨_, ⟨x, hx, rfl⟩, rfl⟩
      refine ⟨MixedSubquotSeq.fullSeqEquiv 2 posWtBoxData.NSeq m x, ⟨x, hx, rfl⟩, ?_⟩
      change (MixedSubquotSeq.fullSeqEquiv (2 * n) posWtBoxData.NSeq m)
        (colMap ((MixedSubquotSeq.fullSeqEquiv 2 posWtBoxData.NSeq m).symm
          (MixedSubquotSeq.fullSeqEquiv 2 posWtBoxData.NSeq m x))) = _
      rw [AddEquiv.symm_apply_apply]; rfl
    · rintro ⟨_, ⟨x, hx, rfl⟩, rfl⟩
      refine ⟨colMap x, ⟨x, hx, rfl⟩, ?_⟩
      change _ = (MixedSubquotSeq.fullSeqEquiv (2 * n) posWtBoxData.NSeq m)
        (colMap ((MixedSubquotSeq.fullSeqEquiv 2 posWtBoxData.NSeq m).symm
          (MixedSubquotSeq.fullSeqEquiv 2 posWtBoxData.NSeq m x)))
      rw [AddEquiv.symm_apply_apply]; rfl
  exact himg_eq ▸ hcov_eq

/-- **Simultaneous Fixed-Shift Weight-1 Row Arrows (`s_m = ⌊(1/2) log₂ k_m⌋`):**
For ANY `n : ℕ` and ANY integral row `v : ℕ → Fin n → ℤ` whose weight-shifted norm
`|v m i| / 2^(posWtS m)` is subpower in `posWtK m`, `rowVecSeqHom v` is a wire arrow
`posWtU_box n → posWtT_row`. -/
theorem posWt_row_arrow_of_weight_shifted_subpower (n : ℕ) (v : ℕ → Fin n → ℤ)
    (hv_sub : ∀ δ : ℝ, 0 < δ → ∃ m₀ : ℕ, ∀ m : ℕ, m₀ ≤ m →
      ∀ i : Fin n, |(v m i : ℝ)| / ((2 ^ posWtS m : ℕ) : ℝ) ≤ (posWtK m) ^ δ) :
    posWtBoxData.toWireOrderSystem.Arrow
      (posWtReal.realHom (rowVecSeqHom (NSeq := posWtN) v))
      (posWtU_box n) posWtT_row := by
  classical
  apply posWt_arrow_of_smallCover
  let Vmax : ℕ → ℕ := fun m => Finset.univ.sup (fun i : Fin n => (v m i).natAbs)
  let K : ℕ → ℕ := fun m => n * (Vmax m / 2 ^ posWtS m + 1)
  have hK_sub : ∀ δ : ℝ, 0 < δ → ∃ m₀ : ℕ, ∀ m : ℕ, m₀ ≤ m → (K m : ℝ) ≤ (posWtK m) ^ δ := by
    intro δ hδ
    by_cases hn : n = 0
    · subst hn
      refine ⟨0, fun m _ => ?_⟩
      simp only [K, zero_mul, Nat.cast_zero]
      exact Real.rpow_nonneg (posWtK_pos m).le δ
    · have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn)
      rcases hv_sub (δ / 2) (half_pos hδ) with ⟨m₁, hm₁⟩
      have hlog_const : Filter.Tendsto (fun m => (2 * (n : ℝ)) / (posWtK m) ^ (δ / 2))
          Filter.atTop (nhds 0) := by
        have hpow : Filter.Tendsto (fun m => (posWtK m) ^ (δ / 2)) Filter.atTop Filter.atTop := by
          have hexp : Filter.Tendsto (fun m => Real.exp ((δ / 2) * Real.log (posWtK m)))
              Filter.atTop Filter.atTop :=
            Real.tendsto_exp_atTop.comp
              (Filter.Tendsto.const_mul_atTop (half_pos hδ) tendsto_log_posWtK)
          exact hexp.congr fun m => by rw [Real.rpow_def_of_pos (posWtK_pos m), mul_comm]
        exact tendsto_const_nhds.div_atTop hpow
      obtain ⟨m₂, hm₂⟩ := Filter.eventually_atTop.mp (hlog_const (Iio_mem_nhds zero_lt_one))
      refine ⟨max m₁ m₂, fun m hm => ?_⟩
      have hne : (Finset.univ : Finset (Fin n)).Nonempty :=
        Finset.univ_nonempty_iff.mpr ⟨⟨0, Nat.pos_of_ne_zero hn⟩⟩
      obtain ⟨i₀, _, hi₀⟩ := Finset.exists_mem_eq_sup Finset.univ hne (fun i : Fin n => (v m i).natAbs)
      have hV_le : (Vmax m / 2 ^ posWtS m : ℕ) ≤ (posWtK m) ^ (δ / 2) := by
        have hdiv : ((Vmax m / 2 ^ posWtS m : ℕ) : ℝ) ≤ (Vmax m : ℝ) / ((2 ^ posWtS m : ℕ) : ℝ) :=
          Nat.cast_div_le
        have hVeq : (Vmax m : ℝ) = |(v m i₀ : ℝ)| := by
          dsimp only [Vmax]; rw [hi₀]
          exact ((Int.cast_natCast (v m i₀).natAbs).symm.trans
            (congrArg (Int.cast : ℤ → ℝ) (Int.abs_eq_natAbs (v m i₀)).symm)).trans Int.cast_abs
        rw [hVeq] at hdiv
        exact hdiv.trans (hm₁ m ((le_max_left _ _).trans hm) i₀)
      have hpow_ge1 : (1 : ℝ) ≤ (posWtK m) ^ (δ / 2) :=
        Real.one_le_rpow (le_trans (by norm_num) (posWtK_ge_256 m)) (half_pos hδ).le
      have h2n_lt : 2 * (n : ℝ) ≤ (posWtK m) ^ (δ / 2) := by
        have hlt : 2 * (n : ℝ) / (posWtK m) ^ (δ / 2) < 1 := hm₂ m ((le_max_right _ _).trans hm)
        rw [div_lt_one (Real.rpow_pos_of_pos (posWtK_pos m) _)] at hlt
        exact hlt.le
      calc (K m : ℝ) = (n : ℝ) * (((Vmax m / 2 ^ posWtS m : ℕ) : ℝ) + 1) := by
            dsimp [K]; push_cast; rfl
        _ ≤ (n : ℝ) * ((posWtK m) ^ (δ / 2) + (posWtK m) ^ (δ / 2)) :=
            mul_le_mul_of_nonneg_left (by linarith) hn_pos.le
        _ = (2 * (n : ℝ)) * (posWtK m) ^ (δ / 2) := by ring
        _ ≤ (posWtK m) ^ (δ / 2) * (posWtK m) ^ (δ / 2) :=
            mul_le_mul_of_nonneg_right h2n_lt (Real.rpow_nonneg (posWtK_pos m).le _)
        _ = (posWtK m) ^ δ := by
            rw [← Real.rpow_add (posWtK_pos m), add_halves]
  refine ⟨fun m => (2 * K m + 1) ^ 2, isSmall_pow_two_mul_add_one 2 K hK_sub,
    Filter.Eventually.of_forall fun m => ?_⟩
  have : NeZero (posWtBoxData.NSeq m) := ⟨(posWtBoxData.hN_pos m).ne'⟩
  let rowMap : (Fin (2 * n) → ZMod (posWtBoxData.NSeq m)) →+ (Fin 2 → ZMod (posWtBoxData.NSeq m)) :=
    { toFun := fun x j =>
        if j.1 = 0 then
          Finset.univ.sum fun i : Fin n => (v m i : ZMod (posWtBoxData.NSeq m)) * x ⟨i.1, by omega⟩
        else
          Finset.univ.sum fun i : Fin n => (v m i : ZMod (posWtBoxData.NSeq m)) * x ⟨n + i.1, by omega⟩
      map_zero' := by funext j; by_cases hj : j = 0 <;> simp [hj]
      map_add' := fun u w => by
        funext j; by_cases hj : j = 0 <;> simp [hj, mul_add, Finset.sum_add_distrib] }
  have hV_mul_U : n * (Vmax m * posWtRadU m) ≤ K m * posWtRadT m := by
    have hV_le : Vmax m ≤ (Vmax m / 2 ^ posWtS m + 1) * 2 ^ posWtS m := by
      have hlt := Nat.lt_div_mul_add (a := Vmax m) (Nat.pow_pos (a := 2) (n := posWtS m) Nat.zero_lt_two)
      rw [add_mul, one_mul]
      omega
    calc n * (Vmax m * posWtRadU m)
        ≤ n * (((Vmax m / 2 ^ posWtS m + 1) * 2 ^ posWtS m) * posWtRadU m) :=
          Nat.mul_le_mul_left n (Nat.mul_le_mul_right _ hV_le)
      _ = K m * (2 ^ posWtS m * posWtRadU m) := by dsimp [K]; ring
      _ = K m * posWtRadT m := by rw [posWtRadT_eq_shift_mul_U m]
  have hsub : ((periodicBox (p := 2 * n) (N := posWtBoxData.NSeq m) (posWtRadU m)).image rowMap) ⊆
      periodicBox (p := 2) (N := posWtBoxData.NSeq m) (K m * posWtRadT m) := by
    intro y hy
    rcases Finset.mem_image.mp hy with ⟨x, hx, rfl⟩
    rw [mem_periodicBox] at hx ⊢
    unfold torusDist
    rw [Finset.sup_le_iff]
    intro j _
    by_cases hj : j.1 = 0
    · dsimp only [rowMap, AddMonoidHom.coe_mk, ZeroHom.coe_mk, Pi.zero_apply]
      simp only [hj, ↓reduceIte]
      refine (torusCoordDist_sum_zero_le Finset.univ _).trans ?_
      have hterm : ∀ i : Fin n,
          torusCoordDist ((v m i : ZMod (posWtBoxData.NSeq m)) * x ⟨i.1, by omega⟩) 0 ≤
            Vmax m * posWtRadU m := fun i => by
        rw [← zsmul_eq_mul]
        exact (torusCoordDist_zsmul_zero_le (v m i) _).trans
          (Nat.mul_le_mul
            (Finset.le_sup (f := fun k : Fin n => (v m k).natAbs) (Finset.mem_univ i))
            ((torusCoordDist_le_torusDist x 0 _).trans hx))
      calc (Finset.univ.sum fun i : Fin n =>
              torusCoordDist ((v m i : ZMod (posWtBoxData.NSeq m)) * x ⟨i.1, by omega⟩) 0)
          ≤ Finset.univ.sum (fun _ : Fin n => Vmax m * posWtRadU m) :=
            Finset.sum_le_sum fun i _ => hterm i
        _ = n * (Vmax m * posWtRadU m) := by simp
        _ ≤ K m * posWtRadT m := hV_mul_U
    · dsimp only [rowMap, AddMonoidHom.coe_mk, ZeroHom.coe_mk, Pi.zero_apply]
      simp only [hj, ↓reduceIte]
      refine (torusCoordDist_sum_zero_le Finset.univ _).trans ?_
      have hterm : ∀ i : Fin n,
          torusCoordDist ((v m i : ZMod (posWtBoxData.NSeq m)) * x ⟨n + i.1, by omega⟩) 0 ≤
            Vmax m * posWtRadU m := fun i => by
        rw [← zsmul_eq_mul]
        exact (torusCoordDist_zsmul_zero_le (v m i) _).trans
          (Nat.mul_le_mul
            (Finset.le_sup (f := fun k : Fin n => (v m k).natAbs) (Finset.mem_univ i))
            ((torusCoordDist_le_torusDist x 0 _).trans hx))
      calc (Finset.univ.sum fun i : Fin n =>
              torusCoordDist ((v m i : ZMod (posWtBoxData.NSeq m)) * x ⟨n + i.1, by omega⟩) 0)
          ≤ Finset.univ.sum (fun _ : Fin n => Vmax m * posWtRadU m) :=
            Finset.sum_le_sum fun i _ => hterm i
        _ = n * (Vmax m * posWtRadU m) := by simp
        _ ≤ K m * posWtRadT m := hV_mul_U
  rcases (box_partition_cover_and_subgroup_card (k := K m) (u := posWtRadT m) _ hsub).1 with
    ⟨T, _, hT_card, hT_cov⟩
  have hcov_fin : CoversBy ((2 * K m + 1) ^ 2)
      ((periodicBox (p := 2 * n) (N := posWtBoxData.NSeq m) (posWtRadU m)).image rowMap)
      (periodicBox (p := 2) (N := posWtBoxData.NSeq m) (posWtRadT m)) :=
    ⟨T, hT_card, fun y hy => by
      rcases hT_cov y hy with ⟨t, ht, hyt⟩
      exact ⟨t, ht, y - t, hyt, (add_sub_cancel t y).symm⟩⟩
  have hcov_eq := coversBy_image_hom
    (MixedSubquotSeq.fullSeqEquiv 2 posWtBoxData.NSeq m).toAddMonoidHom hcov_fin
  have himg_eq : (((periodicBox (p := 2 * n) (N := posWtBoxData.NSeq m) (posWtRadU m)).image rowMap).image
      (MixedSubquotSeq.fullSeqEquiv 2 posWtBoxData.NSeq m).toAddMonoidHom) =
      (((periodicBoxRaw posWtBoxData (2 * n) posWtRadU).imageHom
        (rowVecSeqHom (NSeq := posWtBoxData.NSeq) v)).sets m) := by
    ext z
    dsimp only [BoxWireScaleData.ApproxRaw.imageHom, periodicBoxRaw]
    simp only [Finset.mem_image]
    constructor
    · rintro ⟨_, ⟨x, hx, rfl⟩, rfl⟩
      refine ⟨MixedSubquotSeq.fullSeqEquiv (2 * n) posWtBoxData.NSeq m x, ⟨x, hx, rfl⟩, ?_⟩
      change (MixedSubquotSeq.fullSeqEquiv 2 posWtBoxData.NSeq m)
        (rowMap ((MixedSubquotSeq.fullSeqEquiv (2 * n) posWtBoxData.NSeq m).symm
          (MixedSubquotSeq.fullSeqEquiv (2 * n) posWtBoxData.NSeq m x))) = _
      rw [AddEquiv.symm_apply_apply]; rfl
    · rintro ⟨_, ⟨x, hx, rfl⟩, rfl⟩
      refine ⟨rowMap x, ⟨x, hx, rfl⟩, ?_⟩
      change _ = (MixedSubquotSeq.fullSeqEquiv 2 posWtBoxData.NSeq m)
        (rowMap ((MixedSubquotSeq.fullSeqEquiv (2 * n) posWtBoxData.NSeq m).symm
          (MixedSubquotSeq.fullSeqEquiv (2 * n) posWtBoxData.NSeq m x)))
      rw [AddEquiv.symm_apply_apply]; rfl
  exact himg_eq ▸ hcov_eq

/-- Explicit weight-`1` shift instantiation: `v m _ = 2^(posWtS m)` (`≍ k_m^(1/2)`) IS an arrow
`posWtU_box n → posWtT_row`! -/
theorem posWt_row_arrow_at_weight_shift (n : ℕ) :
    posWtBoxData.toWireOrderSystem.Arrow
      (posWtReal.realHom (rowVecSeqHom (NSeq := posWtN) (fun m _ => (2 ^ posWtS m : ℤ))))
      (posWtU_box n) posWtT_row := by
  refine posWt_row_arrow_of_weight_shifted_subpower n _ (fun δ hδ => ⟨0, fun m _ _ => ?_⟩)
  have hpos : (0 : ℝ) < ((2 ^ posWtS m : ℕ) : ℝ) := by positivity
  have h1 : |(((2 ^ posWtS m : ℤ) : ℝ))| / ((2 ^ posWtS m : ℕ) : ℝ) = 1 := by
    rw [Int.cast_pow, Int.cast_ofNat, abs_of_pos (by positivity), Nat.cast_pow, Nat.cast_ofNat,
      div_self (by positivity)]
  rw [h1]
  exact Real.one_le_rpow (le_trans (by norm_num) (posWtK_ge_256 m)) hδ.le

/-- **Strict Separation of Fixed Weight-Shift Invariance from Ordinary Subpower Invariance:**
On two equal-radius boxes `posWtT_row` (`n = 1`), EVERY ordinary subpower row `v` gives a wire
arrow `posWtT_row → posWtT_row`, YET the weight-`1` shift row `v m _ = 2^(posWtS m)` fails to be
an arrow `posWtT_row → posWtT_row` (requiring `≥ 2^(2 s_m) / 25 ≍ k_m` translates!), whereas it
succeeds on the unequal-radius pair `posWtU_box 1 → posWtT_row` (`posWt_row_arrow_at_weight_shift 1`). -/
theorem posWt_equal_radius_subpower_row_arrow (v : ℕ → Fin 1 → ℤ)
    (hv_sub : ∀ δ : ℝ, 0 < δ → ∃ m₀ : ℕ, ∀ m : ℕ, m₀ ≤ m →
      |(v m 0 : ℝ)| ≤ (posWtK m) ^ δ) :
    posWtBoxData.toWireOrderSystem.Arrow
      (posWtReal.realHom (rowVecSeqHom (NSeq := posWtN) v))
      posWtT_row posWtT_row := by
  classical
  apply posWt_arrow_of_smallCover
  let K : ℕ → ℕ := fun m => (v m 0).natAbs
  have hK_sub : ∀ δ : ℝ, 0 < δ → ∃ m₀ : ℕ, ∀ m : ℕ, m₀ ≤ m → (K m : ℝ) ≤ (posWtK m) ^ δ := by
    intro δ hδ
    rcases hv_sub δ hδ with ⟨m₀, hm₀⟩
    refine ⟨m₀, fun m hm => ?_⟩
    have hEq : (K m : ℝ) = |(v m 0 : ℝ)| :=
      ((Int.cast_natCast (v m 0).natAbs).symm.trans
        (congrArg (Int.cast : ℤ → ℝ) (Int.abs_eq_natAbs (v m 0)).symm)).trans Int.cast_abs
    rw [hEq]; exact hm₀ m hm
  refine ⟨fun m => (2 * K m + 1) ^ 2, isSmall_pow_two_mul_add_one 2 K hK_sub,
    Filter.Eventually.of_forall fun m => ?_⟩
  have : NeZero (posWtBoxData.NSeq m) := ⟨(posWtBoxData.hN_pos m).ne'⟩
  let rowMap : (Fin 2 → ZMod (posWtBoxData.NSeq m)) →+ (Fin 2 → ZMod (posWtBoxData.NSeq m)) :=
    { toFun := fun x j => (v m 0 : ZMod (posWtBoxData.NSeq m)) * x j
      map_zero' := by funext j; simp
      map_add' := fun u w => by funext j; simp [mul_add] }
  have hcov_fin : CoversBy ((2 * K m + 1) ^ 2)
      ((periodicBox (p := 2) (N := posWtBoxData.NSeq m) (posWtRadT m)).image rowMap)
      (periodicBox (p := 2) (N := posWtBoxData.NSeq m) (posWtRadT m)) := by
    have hz := periodicBox_zsmul_coversBy (p := 2) (N := posWtBoxData.NSeq m) (u := posWtRadT m) (v m 0)
    have himg : ((periodicBox (p := 2) (N := posWtBoxData.NSeq m) (posWtRadT m)).image
        (fun x => (v m 0) • x)) =
        ((periodicBox (p := 2) (N := posWtBoxData.NSeq m) (posWtRadT m)).image rowMap) := by
      congr 1; funext x; funext j; exact zsmul_eq_mul (x j) (v m 0)
    rwa [himg] at hz
  have hcov_eq := coversBy_image_hom
    (MixedSubquotSeq.fullSeqEquiv 2 posWtBoxData.NSeq m).toAddMonoidHom hcov_fin
  have himg_eq : (((periodicBox (p := 2) (N := posWtBoxData.NSeq m) (posWtRadT m)).image rowMap).image
      (MixedSubquotSeq.fullSeqEquiv 2 posWtBoxData.NSeq m).toAddMonoidHom) =
      (((periodicBoxRaw posWtBoxData 2 posWtRadT).imageHom
        (rowVecSeqHom (NSeq := posWtBoxData.NSeq) v)).sets m) := by
    ext z
    dsimp only [BoxWireScaleData.ApproxRaw.imageHom, periodicBoxRaw]
    simp only [Finset.mem_image]
    constructor
    · rintro ⟨_, ⟨x, hx, rfl⟩, rfl⟩
      refine ⟨MixedSubquotSeq.fullSeqEquiv 2 posWtBoxData.NSeq m x, ⟨x, hx, rfl⟩, ?_⟩
      change (MixedSubquotSeq.fullSeqEquiv 2 posWtBoxData.NSeq m) _ =
        (MixedSubquotSeq.fullSeqEquiv 2 posWtBoxData.NSeq m) (rowMap x)
      apply congrArg (MixedSubquotSeq.fullSeqEquiv 2 posWtBoxData.NSeq m)
      have hsymm : (MixedSubquotSeq.fullSeqEquiv (2 * 1) posWtBoxData.NSeq m).symm.toAddMonoidHom
          (MixedSubquotSeq.fullSeqEquiv 2 posWtBoxData.NSeq m x) = x :=
        AddEquiv.symm_apply_apply (MixedSubquotSeq.fullSeqEquiv 2 posWtBoxData.NSeq m) x
      dsimp only [AddMonoidHom.coe_mk, ZeroHom.coe_mk]
      change (fun j => if j.1 = 0 then _ else _) = rowMap x
      rw [hsymm]; funext j; fin_cases j <;> simp [rowMap]
    · rintro ⟨_, ⟨x, hx, rfl⟩, rfl⟩
      refine ⟨rowMap x, ⟨x, hx, rfl⟩, ?_⟩
      change (MixedSubquotSeq.fullSeqEquiv 2 posWtBoxData.NSeq m) (rowMap x) =
        (MixedSubquotSeq.fullSeqEquiv 2 posWtBoxData.NSeq m) _
      apply congrArg (MixedSubquotSeq.fullSeqEquiv 2 posWtBoxData.NSeq m)
      have hsymm : (MixedSubquotSeq.fullSeqEquiv (2 * 1) posWtBoxData.NSeq m).symm.toAddMonoidHom
          (MixedSubquotSeq.fullSeqEquiv 2 posWtBoxData.NSeq m x) = x :=
        AddEquiv.symm_apply_apply (MixedSubquotSeq.fullSeqEquiv 2 posWtBoxData.NSeq m) x
      dsimp only [AddMonoidHom.coe_mk, ZeroHom.coe_mk]
      change rowMap x = (fun j => if j.1 = 0 then _ else _)
      rw [hsymm]; funext j; fin_cases j <;> simp [rowMap]
  exact himg_eq ▸ hcov_eq

theorem posWt_not_row_arrow_equal_radius_at_weight_shift :
    ¬ posWtBoxData.toWireOrderSystem.Arrow
      (posWtReal.realHom (rowVecSeqHom (NSeq := posWtN) (fun m (_ : Fin 1) => (2 ^ posWtS m : ℤ))))
      posWtT_row posWtT_row := by
  classical
  intro harrow
  let G : MixedSubquotSeq posWtBoxData.NSeq := MixedSubquotSeq.fullSeq 2 posWtBoxData.NSeq
  let G_out := Quotient.out (Quotient.mk posWtBoxData.objSetoid G)
  rcases @Quotient.exact _ posWtBoxData.objSetoid _ _
    (Quotient.out_eq (Quotient.mk posWtBoxData.objSetoid G)) with ⟨mG, hmG⟩
  let f : ∀ m, G.carrier m →+ G.carrier m :=
    rowVecSeqHom (n := 1) (NSeq := posWtBoxData.NSeq) (fun m _ => (2 ^ posWtS m : ℤ))
  have hcov : posWtBoxData.SmallCover
      (((periodicBoxRaw posWtBoxData 2 posWtRadT).imageHom (posWtBoxData.castHomAt G G_out)).imageHom
        (fun m => (posWtBoxData.castHomAt G G_out m).comp
          ((f m).comp (posWtBoxData.castHomAt G_out G m)))).sets
      ((periodicBoxRaw posWtBoxData 2 posWtRadT).imageHom (posWtBoxData.castHomAt G G_out)).sets :=
    harrow
  rcases hcov with ⟨cSeq, hcSmall, hcEv⟩
  have hlim_zero : Filter.Tendsto
      (fun m => Real.log (max (1 : ℝ) (cSeq m : ℝ)) / Real.log (posWtK m))
      (posWtBoxData.U : Filter ℕ) (nhds 0) := hcSmall
  have hlim_one : Filter.Tendsto
      (fun m => 2 * ((posWtS m : ℝ) * Real.log 2 / Real.log (posWtK m)) -
        Real.log 25 / Real.log (posWtK m))
      (posWtBoxData.U : Filter ℕ) (nhds 1) := by
    have h1 := (tendsto_const_nhds (x := (2 : ℝ))).mul
      (tendsto_posWtS_rate.mono_left (Ultrafilter.of_le Filter.atTop))
    have h2 : Filter.Tendsto (fun m => Real.log 25 / Real.log (posWtK m))
        (posWtBoxData.U : Filter ℕ) (nhds 0) :=
      tendsto_const_nhds.div_atTop posWtBoxData.hr_tendsto
    have h3 := h1.sub h2
    norm_num at h3
    exact h3
  have hle : (1 : ℝ) ≤ 0 := by
    refine le_of_tendsto_of_tendsto hlim_one hlim_zero ?_
    filter_upwards [posWtBoxData.hr_pos,
      posWtBoxData.hU_atTop (Filter.Ici_mem_atTop mG), hcEv] with m hrpos hmG' hcov_m
    have : NeZero (posWtBoxData.NSeq m) := ⟨(posWtBoxData.hN_pos m).ne'⟩
    have : NeZero (posWtN m) := ⟨(posWtBoxData.hN_pos m).ne'⟩
    have hG_inj := (posWtBoxData.castHomAt_bijective_of_eq (hmG m hmG').symm).1
    have hcancel : ∀ x : G.carrier m,
        posWtBoxData.castHomAt G_out G m (posWtBoxData.castHomAt G G_out m x) = x := by
      have hc := posWtBoxData.castHomAt_comp_of_eq (hmG m hmG').symm (hmG m hmG')
      rw [posWtBoxData.castHomAt_self G m] at hc
      exact fun x => DFunLike.congr_fun hc x
    let B := periodicBox (p := 2) (N := posWtN m) (posWtRadT m)
    let sh : (Fin 2 → ZMod (posWtN m)) →+ (Fin 2 → ZMod (posWtN m)) :=
      { toFun := fun x => (2 ^ posWtS m : ℕ) • x
        map_zero' := smul_zero _
        map_add' := fun u w => smul_add _ u w }
    let img := B.image sh
    -- 1. Injectivity of `sh` on `B`: `2^(s_m) * (2 T_m) < N_m`
    have hsh_inj : Set.InjOn sh B := fun x hx y hy hEq => by
      funext j
      have hx' : (centeredLift (x j)).natAbs ≤ posWtRadT m := by
        rw [centeredLift_natAbs]; exact (torusCoordDist_le_torusDist x 0 j).trans (mem_periodicBox.mp hx)
      have hy' : (centeredLift (y j)).natAbs ≤ posWtRadT m := by
        rw [centeredLift_natAbs]; exact (torusCoordDist_le_torusDist y 0 j).trans (mem_periodicBox.mp hy)
      have h0 : ((2 ^ posWtS m : ℕ) : ZMod (posWtN m)) *
          ((centeredLift (x j) - centeredLift (y j) : ℤ) : ZMod (posWtN m)) = 0 := by
        have hj := congrFun hEq j
        dsimp only [sh, AddMonoidHom.coe_mk, ZeroHom.coe_mk] at hj
        rw [Int.cast_sub, centeredLift_cast_self, centeredLift_cast_self, mul_sub,
          ← nsmul_eq_mul, ← nsmul_eq_mul, sub_eq_zero]
        exact hj
      have hdvd : (posWtN m : ℤ) ∣ (2 ^ posWtS m : ℤ) * (centeredLift (x j) - centeredLift (y j)) :=
        (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp (by
          rw [Int.cast_mul]; simpa [Nat.cast_pow] using h0)
      have hlt : ((2 ^ posWtS m : ℤ) * (centeredLift (x j) - centeredLift (y j))).natAbs < posWtN m := by
        have hsub : (centeredLift (x j) - centeredLift (y j)).natAbs ≤ 2 * posWtRadT m := by
          have := Int.natAbs_sub_le (centeredLift (x j)) (centeredLift (y j)); omega
        have hmul_lt : 2 ^ posWtS m * (2 * posWtRadT m) < posWtN m := by
          have hs := posWtS_le_posWtQ m
          have hq := posWtQ_ge_8 m
          have ha := three_mul_posWtQ_le_posWtA m
          have hpow_lt : 2 ^ (posWtS m + 1) < posWtQuotT m := by
            dsimp [posWtQuotT]
            exact Nat.pow_lt_pow_right (by norm_num) (by omega)
          have hTpos : 0 < posWtRadT m := Nat.mul_pos (Nat.pow_pos Nat.zero_lt_two) (posWtEll_pos m)
          calc 2 ^ posWtS m * (2 * posWtRadT m)
              = 2 ^ (posWtS m + 1) * posWtRadT m := by rw [pow_succ]; ring
            _ < posWtQuotT m * posWtRadT m := Nat.mul_lt_mul_of_pos_right hpow_lt hTpos
            _ = posWtN m := by rw [mul_comm, posWtRadT_mul_quot m]
        calc ((2 ^ posWtS m : ℤ) * (centeredLift (x j) - centeredLift (y j))).natAbs
            = 2 ^ posWtS m * (centeredLift (x j) - centeredLift (y j)).natAbs := by
              rw [Int.natAbs_mul]; simp
          _ ≤ 2 ^ posWtS m * (2 * posWtRadT m) := Nat.mul_le_mul_left _ hsub
          _ < posWtN m := hmul_lt
      have hzero : (2 ^ posWtS m : ℤ) * (centeredLift (x j) - centeredLift (y j)) = 0 := by
        rcases hdvd with ⟨t, ht⟩
        by_contra hne
        have htne : t ≠ 0 := by intro ht0; subst ht0; rw [mul_zero] at ht; exact hne ht
        have hge : posWtN m ≤ ((2 ^ posWtS m : ℤ) * (centeredLift (x j) - centeredLift (y j))).natAbs := by
          rw [ht, Int.natAbs_mul, Int.natAbs_natCast]
          exact Nat.le_mul_of_pos_right _ (Int.natAbs_pos.mpr htne)
        omega
      have hdiff0 : centeredLift (x j) = centeredLift (y j) :=
        sub_eq_zero.mp ((mul_eq_zero.mp hzero).resolve_left (by positivity))
      rw [← centeredLift_cast_self (x j), ← centeredLift_cast_self (y j), hdiff0]
    have himg_card_ge : (posWtRadT m) ^ 2 ≤ img.card := by
      have hQpos : 0 < posWtQuotT m := Nat.pow_pos Nat.zero_lt_two
      have hTpos : 0 < posWtRadT m := Nat.mul_pos (Nat.pow_pos Nat.zero_lt_two) (posWtEll_pos m)
      have : NeZero (posWtRadT m * posWtQuotT m) := ⟨(Nat.mul_pos hTpos hQpos).ne'⟩
      have hBge : (posWtRadT m) ^ 2 ≤ B.card := by
        rw [periodicBox_card_congr' (posWtRadT_mul_quot m).symm]
        exact (periodicBox_card_bounds (p := 2) hTpos hQpos).1
      rw [Finset.card_image_of_injOn hsh_inj]; exact hBge
    -- 2. Pull the cover of `G_out` back to `Fin 2 → ZMod (posWtN m)` and bound each fiber!
    rcases hcov_m with ⟨T_out, hT_card, hT_cov⟩
    let qS := 2 ^ (posWtA m + posWtB m - posWtS m) * posWtEll m
    have hN_split : posWtN m = 2 ^ posWtS m * qS := by
      have hs := posWtS_le_posWtB m
      dsimp [posWtN, qS]
      have h1 : 2 ^ posWtS m * (2 ^ (posWtA m + posWtB m - posWtS m) * posWtEll m) =
          (2 ^ posWtS m * 2 ^ (posWtA m + posWtB m - posWtS m)) * posWtEll m := by ring
      rw [h1, ← pow_add]
      congr 2; omega
    let fiberOf : G_out.carrier m → Finset (Fin 2 → ZMod (posWtN m)) := fun t =>
      img.filter (fun y => ∃ b ∈ B,
        posWtBoxData.castHomAt G G_out m (MixedSubquotSeq.fullSeqEquiv 2 posWtN m y) =
          t + posWtBoxData.castHomAt G G_out m (MixedSubquotSeq.fullSeqEquiv 2 posWtN m b))
    have himg_sub : img ⊆ T_out.biUnion fiberOf := by
      intro y hy
      rcases Finset.mem_image.mp hy with ⟨x, hxB, rfl⟩
      have hmem_lhs :
          ((posWtBoxData.castHomAt G G_out m).comp
            ((f m).comp (posWtBoxData.castHomAt G_out G m)))
            (posWtBoxData.castHomAt G G_out m (MixedSubquotSeq.fullSeqEquiv 2 posWtN m x)) ∈
          (((periodicBoxRaw posWtBoxData 2 posWtRadT).imageHom (posWtBoxData.castHomAt G G_out)).imageHom
            (fun k => (posWtBoxData.castHomAt G G_out k).comp
              ((f k).comp (posWtBoxData.castHomAt G_out G k)))).sets m := by
        dsimp only [BoxWireScaleData.ApproxRaw.imageHom, periodicBoxRaw]
        exact Finset.mem_image.mpr ⟨_, Finset.mem_image.mpr ⟨_, Finset.mem_image.mpr ⟨x, hxB, rfl⟩, rfl⟩, rfl⟩
      rcases hT_cov _ hmem_lhs with ⟨t, htT, b_out, hb_out, hEq_out⟩
      dsimp only [BoxWireScaleData.ApproxRaw.imageHom, periodicBoxRaw] at hb_out
      rcases Finset.mem_image.mp hb_out with ⟨g_b, hg_b, rfl⟩
      rcases Finset.mem_image.mp hg_b with ⟨b, hbB, rfl⟩
      refine Finset.mem_biUnion.mpr ⟨t, htT, Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨x, hxB, rfl⟩,
        b, hbB, ?_⟩⟩
      have hfx : f m (MixedSubquotSeq.fullSeqEquiv 2 posWtBoxData.NSeq m x) =
          MixedSubquotSeq.fullSeqEquiv 2 posWtBoxData.NSeq m (sh x) := by
        change (MixedSubquotSeq.fullSeqEquiv 2 posWtBoxData.NSeq m) _ =
          (MixedSubquotSeq.fullSeqEquiv 2 posWtBoxData.NSeq m) (sh x)
        apply congrArg (MixedSubquotSeq.fullSeqEquiv 2 posWtBoxData.NSeq m)
        have hsymm : (MixedSubquotSeq.fullSeqEquiv (2 * 1) posWtBoxData.NSeq m).symm.toAddMonoidHom
            (MixedSubquotSeq.fullSeqEquiv 2 posWtBoxData.NSeq m x) = x :=
          AddEquiv.symm_apply_apply (MixedSubquotSeq.fullSeqEquiv 2 posWtBoxData.NSeq m) x
        dsimp only [AddMonoidHom.coe_mk, ZeroHom.coe_mk]
        change (fun j => if j.1 = 0 then _ else _) = sh x
        rw [hsymm]; funext j; fin_cases j <;> (simp [sh, nsmul_eq_mul]; rfl)
      calc posWtBoxData.castHomAt G G_out m (MixedSubquotSeq.fullSeqEquiv 2 posWtBoxData.NSeq m (sh x))
          = posWtBoxData.castHomAt G G_out m (f m (MixedSubquotSeq.fullSeqEquiv 2 posWtBoxData.NSeq m x)) := by
            rw [hfx]
        _ = ((posWtBoxData.castHomAt G G_out m).comp
              ((f m).comp (posWtBoxData.castHomAt G_out G m)))
              (posWtBoxData.castHomAt G G_out m (MixedSubquotSeq.fullSeqEquiv 2 posWtBoxData.NSeq m x)) := by
            exact congrArg (fun u => posWtBoxData.castHomAt G G_out m (f m u))
              (hcancel (MixedSubquotSeq.fullSeqEquiv 2 posWtBoxData.NSeq m x)).symm
        _ = t + posWtBoxData.castHomAt G G_out m (MixedSubquotSeq.fullSeqEquiv 2 posWtBoxData.NSeq m b) := hEq_out
    have hfiber_le : ∀ t ∈ T_out,
        (fiberOf t).card ≤ (1 + 2 * ((2 * posWtRadT m) / 2 ^ posWtS m)) ^ 2 := fun t _ => by
      by_cases hne : (fiberOf t).Nonempty
      · rcases hne with ⟨y₀, hy₀⟩
        rcases (Finset.mem_filter.mp hy₀).2 with ⟨b₀, hb₀, hEq₀⟩
        have hy₀_tors : qS • y₀ = 0 := by
          rcases Finset.mem_image.mp (Finset.mem_filter.mp hy₀).1 with ⟨x₀, _, rfl⟩
          change qS • ((2 ^ posWtS m : ℕ) • x₀) = 0
          rw [← mul_smul, mul_comm, ← hN_split]
          funext j; simp [nsmul_eq_mul]
        let S_diff := Finset.univ.filter (fun z : Fin 2 → ZMod (posWtN m) =>
          qS • z = 0 ∧ z ∈ periodicBox (2 * posWtRadT m))
        have hmaps : (fiberOf t).image (fun y => y - y₀) ⊆ S_diff := by
          intro z hz
          rcases Finset.mem_image.mp hz with ⟨y, hy, rfl⟩
          rcases (Finset.mem_filter.mp hy).2 with ⟨b, hb, hEq⟩
          have hy_tors : qS • y = 0 := by
            rcases Finset.mem_image.mp (Finset.mem_filter.mp hy).1 with ⟨x, _, rfl⟩
            change qS • ((2 ^ posWtS m : ℕ) • x) = 0
            rw [← mul_smul, mul_comm, ← hN_split]
            funext j; simp [nsmul_eq_mul]
          refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, by rw [smul_sub, hy_tors, hy₀_tors, sub_zero], ?_⟩
          have hcast_eq : posWtBoxData.castHomAt G G_out m
              (MixedSubquotSeq.fullSeqEquiv 2 posWtBoxData.NSeq m (y - y₀)) =
              posWtBoxData.castHomAt G G_out m
                (MixedSubquotSeq.fullSeqEquiv 2 posWtBoxData.NSeq m (b - b₀)) := by
            let y' : Fin 2 → ZMod (posWtBoxData.NSeq m) := y
            let y₀' : Fin 2 → ZMod (posWtBoxData.NSeq m) := y₀
            let b' : Fin 2 → ZMod (posWtBoxData.NSeq m) := b
            let b₀' : Fin 2 → ZMod (posWtBoxData.NSeq m) := b₀
            change posWtBoxData.castHomAt G G_out m
                (MixedSubquotSeq.fullSeqEquiv 2 posWtBoxData.NSeq m (y' - y₀')) =
              posWtBoxData.castHomAt G G_out m
                (MixedSubquotSeq.fullSeqEquiv 2 posWtBoxData.NSeq m (b' - b₀'))
            rw [map_sub (MixedSubquotSeq.fullSeqEquiv 2 posWtBoxData.NSeq m),
              map_sub (MixedSubquotSeq.fullSeqEquiv 2 posWtBoxData.NSeq m),
              map_sub (posWtBoxData.castHomAt G G_out m),
              map_sub (posWtBoxData.castHomAt G G_out m)]
            have h1 : posWtBoxData.castHomAt G G_out m (MixedSubquotSeq.fullSeqEquiv 2 posWtBoxData.NSeq m y') =
                t + posWtBoxData.castHomAt G G_out m (MixedSubquotSeq.fullSeqEquiv 2 posWtBoxData.NSeq m b') := hEq
            have h0' : posWtBoxData.castHomAt G G_out m (MixedSubquotSeq.fullSeqEquiv 2 posWtBoxData.NSeq m y₀') =
                t + posWtBoxData.castHomAt G G_out m (MixedSubquotSeq.fullSeqEquiv 2 posWtBoxData.NSeq m b₀') := hEq₀
            rw [h1, h0']; abel
          have hyb : y - y₀ = b - b₀ :=
            (MixedSubquotSeq.fullSeqEquiv 2 posWtBoxData.NSeq m).injective (hG_inj hcast_eq)
          rw [hyb, sub_eq_add_neg]
          have hsub := finsetAdd_periodicBox_subset (p := 2) (N := posWtN m) (posWtRadT m) (posWtRadT m)
          rw [← two_mul] at hsub
          exact hsub (mem_finsetAdd.mpr ⟨b, hb, -b₀, neg_mem_periodicBox hb₀, rfl⟩)
        have hinj_sub : Function.Injective (fun y : Fin 2 → ZMod (posWtN m) => y - y₀) :=
          sub_left_injective
        calc (fiberOf t).card = ((fiberOf t).image (fun y => y - y₀)).card :=
              (Finset.card_image_of_injective _ hinj_sub).symm
          _ ≤ S_diff.card := Finset.card_le_card hmaps
          _ = (1 + 2 * ((2 * posWtRadT m) / 2 ^ posWtS m)) ^ 2 :=
              card_torsionSubgroup_inter_periodicBox (Nat.pow_pos Nat.zero_lt_two)
                (Nat.mul_pos (Nat.pow_pos Nat.zero_lt_two) (posWtEll_pos m))
                hN_split (two_mul_rad_lt_half_N le_rfl)
      · rw [Finset.not_nonempty_iff_eq_empty.mp hne, Finset.card_empty]
        exact Nat.zero_le _
    have hcard_upper : img.card ≤ cSeq m * (1 + 2 * ((2 * posWtRadT m) / 2 ^ posWtS m)) ^ 2 := by
      calc img.card ≤ (T_out.biUnion fiberOf).card := Finset.card_le_card himg_sub
        _ ≤ T_out.sum (fun t => (fiberOf t).card) := Finset.card_biUnion_le
        _ ≤ T_out.sum (fun _ => (1 + 2 * ((2 * posWtRadT m) / 2 ^ posWtS m)) ^ 2) :=
            Finset.sum_le_sum hfiber_le
        _ = T_out.card * (1 + 2 * ((2 * posWtRadT m) / 2 ^ posWtS m)) ^ 2 := by simp
        _ ≤ cSeq m * (1 + 2 * ((2 * posWtRadT m) / 2 ^ posWtS m)) ^ 2 :=
            Nat.mul_le_mul_right _ hT_card
    -- 3. Deduce `2^(2 * s_m) ≤ 25 * cSeq m`, contradicting `cSeq` small!
    have hdiv_U : (2 * posWtRadT m) / 2 ^ posWtS m = 2 * posWtRadU m := by
      have h1 : 2 * posWtRadT m = 2 ^ posWtS m * (2 * posWtRadU m) := by
        rw [← posWtRadT_eq_shift_mul_U m]; ring
      rw [h1, Nat.mul_div_cancel_left _ (Nat.pow_pos Nat.zero_lt_two)]
    have hUpos : 0 < posWtRadU m := Nat.mul_pos (Nat.pow_pos Nat.zero_lt_two) (posWtEll_pos m)
    have h5U : 1 + 2 * ((2 * posWtRadT m) / 2 ^ posWtS m) ≤ 5 * posWtRadU m := by
      rw [hdiv_U]; omega
    have hpow_le : (2 ^ posWtS m) ^ 2 ≤ 25 * cSeq m := by
      have h1 : (2 ^ posWtS m) ^ 2 * (posWtRadU m) ^ 2 ≤ 25 * cSeq m * (posWtRadU m) ^ 2 := by
        calc (2 ^ posWtS m) ^ 2 * (posWtRadU m) ^ 2
            = (2 ^ posWtS m * posWtRadU m) ^ 2 := by ring
          _ = (posWtRadT m) ^ 2 := by rw [posWtRadT_eq_shift_mul_U m]
          _ ≤ img.card := himg_card_ge
          _ ≤ cSeq m * (1 + 2 * ((2 * posWtRadT m) / 2 ^ posWtS m)) ^ 2 := hcard_upper
          _ ≤ cSeq m * (5 * posWtRadU m) ^ 2 := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left h5U 2)
          _ = 25 * cSeq m * (posWtRadU m) ^ 2 := by ring
      exact Nat.le_of_mul_le_mul_right h1 (pow_pos hUpos 2)
    have hrpos' : 0 < Real.log (posWtK m) := hrpos
    have h25_le : ((2 : ℝ) ^ posWtS m) ^ 2 ≤ 25 * max (1 : ℝ) (cSeq m : ℝ) := by
      have hcast : ((2 : ℝ) ^ posWtS m) ^ 2 ≤ 25 * (cSeq m : ℝ) := by exact_mod_cast hpow_le
      exact hcast.trans (mul_le_mul_of_nonneg_left (le_max_right _ _) (by norm_num))
    have hlog := Real.log_le_log (by positivity) h25_le
    rw [Real.log_pow, Real.log_pow, Real.log_mul (by norm_num) (lt_of_lt_of_le zero_lt_one (le_max_left _ _)).ne'] at hlog
    have hsub_le : 2 * ((posWtS m : ℝ) * Real.log 2) - Real.log 25 ≤
        Real.log (max (1 : ℝ) (cSeq m : ℝ)) := by push_cast at hlog; linarith
    have hdiv_le := div_le_div_of_nonneg_right hsub_le hrpos'.le
    rw [sub_div, mul_div_assoc] at hdiv_le
    exact hdiv_le
  linarith

/-- **Uniform Dual-Box Conditional-Entropy Calibration Across ALL Subgroups `Δ` on `G_{2d}`:**
At the exact marker radius `Q = posWtRadP m` and dual side `L = posWtQuotP m` (`Q * L = posWtN m`,
`16 ≤ Q`, `16 ≤ L`), the normalized finite image log size `log |q_Δ(B_{2d}(P_m))|` agrees with
`condH(torusBoxIdx L Q | X mod Δ^⊥)` within `2 * d * log 120` for EVERY subgroup `Δ`! -/
theorem posWt_uniform_dual_box_calibration (d m : ℕ)
    (Δ : AddSubgroup (Fin (2 * d) → ZMod (posWtRadP m * posWtQuotP m)))
    [DecidableEq ((Fin (2 * d) → ZMod (posWtRadP m * posWtQuotP m)) ⧸ Δ)]
    [Fintype ((Fin (2 * d) → ZMod (posWtRadP m * posWtQuotP m)) ⧸ pontryaginAnnihilator Δ)]
    [DecidableEq ((Fin (2 * d) → ZMod (posWtRadP m * posWtQuotP m)) ⧸ pontryaginAnnihilator Δ)] :
    let _ : NeZero (posWtRadP m) := ⟨(lt_of_lt_of_le (by norm_num) (posWtRadP_ge_16 m)).ne'⟩
    let _ : NeZero (posWtRadP m * posWtQuotP m) :=
      ⟨(Nat.mul_pos (lt_of_lt_of_le (by norm_num) (posWtRadP_ge_16 m))
        (lt_of_lt_of_le (by norm_num) (posWtQuotP_ge_16 m))).ne'⟩
    |Real.log ((((periodicBox (p := 2 * d) (N := posWtRadP m * posWtQuotP m) (posWtRadP m)).image
        (QuotientAddGroup.mk' Δ)).card : ℕ) : ℝ) -
      condH (torusBoxIdx (k := 2 * d) (posWtQuotP m) (posWtRadP m))
        (QuotientAddGroup.mk' (pontryaginAnnihilator Δ))| ≤
      ((2 * d : ℕ) : ℝ) * Real.log 120 :=
  uniform_dual_box_condH_calibration (posWtRadP_ge_16 m) (posWtQuotP_ge_16 m) Δ

end PosWtArrowsAndCalibration

end

end IntegralMTBrauer
