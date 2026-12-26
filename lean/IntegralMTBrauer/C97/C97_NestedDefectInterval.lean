-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import IntegralMTBrauer.Defs.C97Interfaces
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Topology.Algebra.Order.LiminfLimsup
public import Mathlib.Topology.MetricSpace.Isometry

import Mathlib.Tactic

namespace IntegralMTBrauer

@[expose] public section

/-! ### Nested Quotient Defect Bounds, Finite Two-Defect Flag-Interval Telescoping, and Limiting Realized Two-Defect Interval Retention

1. **Part 1 — Finite Nested-vs-Direct Quotient Defects, Signed Length Gap & Two-Shear Metric:**
   - `nested_direct_defects_and_len_bounds`: from mixed `(D4)` bounds `e_nd ≤ e_g_yd ≤ δ`,
     `e_dn ≤ e_f_xy ≤ δ`, and length-difference identity `len_n - len_d = e_dn - e_nd`, proves
     `e_nd ≤ δ`, `e_dn ≤ δ`, and `|len_d - len_n| ≤ δ`.
   - `nested_length_ge_direct_of_busemann_contraction`: from split Busemann contraction
     `dist_sq_split t + d_w ^ 2 ≤ dist_sq_orig t` for all `t > 0` and Busemann limit convergence
     at common speed `c_Z`, proves `h_y_g ≤ h_x_gf`, hence `len_n ≥ len_d`, and combined with
     the upper defect bound proves `0 ≤ len_n - len_d ∧ len_n - len_d ≤ δ`.
   - `twoShearS`, `twoShearR`, `twoShearR_comp_twoShearS`, `nested_direct_dist_le_two_shear`:
     explicit `AddEquiv` two-shear decomposition `(R ∘ S) (u, v) = (v, v - u)` and metric bound
     `dist n d_pt ≤ 2 * Real.sqrt (2 * T * δ)` via isometry of `R_act` and contractivity of
     `fstGrade`.
   - `chain_quotient_defects_le_self_defect`: stage-count-independent chain defect bound for any
     finite quotient chain length `k`.
2. **Part 2 — Finite Two-Defect `(a, b)` Flag-Interval Telescoping:**
   - `finite_flag_interval_defect_telescoping`: for any finite flag chain length `m` and any
     number of grading stages `N`, bounds the total forward-defect loss
     `∑ i, (a i 0 - a i (Fin.last N)) ≤ B`, every intermediate stage forward/reverse defect loss,
     every edge length-increment loss `-(b i 0) ≤ Δ_i^0 - Δ_i^t ≤ B`, and `-(b i 0) ≤ Δ_i^t`.
   - `finite_flag_interval_two_sided_defect_telescoping`: two-sided endpoint specialization with
     `B' = E + δ₀ + δ_top + ∑ i, b i 0`.
3. **Part 3 — Limiting Realized Two-Defect & Four-`(D4)` Interval Retention & Arrow Transfers:**
   - `two_defect_interval_retention_and_order`, `col_arrow_of_two_defect_interval`, and
     `row_arrows_of_two_defect_interval`: derives step bounds, nested binary endpoint resolution,
     exact zero-loss retention on every sub-interval `[U, V] ⊆ [flagMin, flagMax]`, order
     preservation `W.le (ρ_mix U) (ρ_mix V)`, and column/row arrow transfers.
   - `four_D4_cross_defects_and_endpoint_eq`, `four_D4_finite_middle_edge_loss_le`,
     `four_D4_interval_retention_and_order`, `col_arrow_of_four_D4_interval`, and
     `row_arrows_of_four_D4_interval`: concrete four-`(D4)` cross-defect factorization
     (`F : FullState → W.State A → ℝ`, `G : W.State A → BinState → ℝ`, direct map
     `d_bin : FullState → BinState` on the SAME `BinState` with `binSize ∘ d_bin`, eliminating any
     free scalar `dirBinSize` and needing NO endpoint self-defect or sign premise for the
     middle-edge interval retention!). -/

/-! #### Part 1: Finite Nested-vs-Direct Quotient Defects, Signed Length Gap & Two-Shear Metric -/

section NestedDirectDefectsPart1

/-- **Finite Nested-vs-Direct Quotient Defect & Absolute Length-Gap Bound:**
From nonnegative defects `e_nd, e_dn` bounded via `(D4)` by `e_g_yd ≤ δ` and `e_f_xy ≤ δ` together
with the length-difference identity `len_n - len_d = e_dn - e_nd`, proves
`e_nd ≤ δ`, `e_dn ≤ δ`, and `|len_d - len_n| ≤ δ`. -/
theorem nested_direct_defects_and_len_bounds
    {δ e_f_xy e_g_yd e_nd e_dn len_n len_d : ℝ}
    (he_nd_nonneg : 0 ≤ e_nd) (he_dn_nonneg : 0 ≤ e_dn)
    (he_g_le : e_g_yd ≤ δ) (he_nd_le : e_nd ≤ e_g_yd)
    (he_f_le : e_f_xy ≤ δ) (he_dn_le : e_dn ≤ e_f_xy)
    (hlen_diff : len_n - len_d = e_dn - e_nd) :
    e_nd ≤ δ ∧ e_dn ≤ δ ∧ |len_d - len_n| ≤ δ := by
  refine ⟨by linarith, by linarith, ?_⟩
  rw [abs_le]
  constructor <;> linarith

/-- **Signed Nested-vs-Direct Length Comparison via Split Busemann Contraction:**
From `dist_sq_split t + d_w ^ 2 ≤ dist_sq_orig t` for all `t > 0` and Busemann limit convergence
at common speed `c_Z ≥ 0`, proves `h_y_g ≤ h_x_gf`, hence `len_n ≥ len_d` for
`len_n = -h_y_g - l_off` and `len_d = -h_x_gf - l_off`, and combined with `e_dn ≤ δ`, `0 ≤ e_nd`,
`len_n - len_d = e_dn - e_nd` gives `0 ≤ len_n - len_d ∧ len_n - len_d ≤ δ`. -/
theorem nested_length_ge_direct_of_busemann_contraction
    {c_Z d_w h_y_g h_x_gf l_off δ e_nd e_dn : ℝ}
    (dist_sq_split dist_sq_orig : ℝ → ℝ)
    (hsplit_le : ∀ t : ℝ, 0 < t → dist_sq_split t + d_w ^ 2 ≤ dist_sq_orig t)
    (htend_split : Filter.Tendsto
      (fun t => (dist_sq_split t - t ^ 2 * c_Z) / (2 * t)) Filter.atTop (nhds h_y_g))
    (htend_orig : Filter.Tendsto
      (fun t => (dist_sq_orig t - t ^ 2 * c_Z) / (2 * t)) Filter.atTop (nhds h_x_gf))
    (he_nd_nonneg : 0 ≤ e_nd)
    (he_dn_le : e_dn ≤ δ)
    (hlen_diff : (-h_y_g - l_off) - (-h_x_gf - l_off) = e_dn - e_nd) :
    h_y_g ≤ h_x_gf ∧
    0 ≤ (-h_y_g - l_off) - (-h_x_gf - l_off) ∧
    (-h_y_g - l_off) - (-h_x_gf - l_off) ≤ δ := by
  have hle_ev : ∀ᶠ t : ℝ in Filter.atTop,
      (dist_sq_split t - t ^ 2 * c_Z) / (2 * t) ≤
        (dist_sq_orig t - t ^ 2 * c_Z) / (2 * t) := by
    filter_upwards [Filter.eventually_gt_atTop (0 : ℝ)] with t ht
    have hsq : dist_sq_split t ≤ dist_sq_orig t := by
      have hd : 0 ≤ d_w ^ 2 := sq_nonneg d_w
      linarith [hsplit_le t ht]
    exact div_le_div_of_nonneg_right (by linarith) (by linarith)
  have hh_le : h_y_g ≤ h_x_gf := le_of_tendsto_of_tendsto htend_split htend_orig hle_ev
  refine ⟨hh_le, by linarith, by linarith⟩

/-- First shear automorphism `S(u, v) = (u, v - u)` on `A × A`. -/
def twoShearS (A : Type*) [AddCommGroup A] : A × A ≃+ A × A where
  toFun p := (p.1, p.2 - p.1)
  invFun p := (p.1, p.2 + p.1)
  left_inv p := by ext <;> simp
  right_inv p := by ext <;> simp
  map_add' p q := by ext <;> simp [sub_eq_add_neg, add_assoc, add_comm, add_left_comm]

/-- Second shear automorphism `R(u, v) = (u + v, v)` on `A × A`. -/
def twoShearR (A : Type*) [AddCommGroup A] : A × A ≃+ A × A where
  toFun p := (p.1 + p.2, p.2)
  invFun p := (p.1 - p.2, p.2)
  left_inv p := by ext <;> simp
  right_inv p := by ext <;> simp
  map_add' p q := by ext <;> simp [add_comm, add_left_comm]

/-- **Algebraic Two-Shear Swap Identity:**
`(R ∘ S)(u, v) = (v, v - u)`, sending the kernel of the second projection (`v = 0`) onto the
kernel of the first projection (`first = 0`) and acting as the identity between those quotients. -/
theorem twoShearR_comp_twoShearS {A : Type*} [AddCommGroup A] (p : A × A) :
    twoShearR A (twoShearS A p) = (p.2, p.2 - p.1) := by
  ext
  · simp [twoShearR, twoShearS]
  · simp [twoShearR, twoShearS]

/-- **Two-Shear Metric Distance Bound Between Nested and Direct Quotients:**
Given an isometry `R_act`, a contractive first-coordinate grading `fstGrade` with `fstGrade p = n`
and `fstGrade (R_act (S_act p)) = d_pt`, and shear displacements `d(S_act p, p) ≤ √(2 T δ)` and
`d(R_act p, p) ≤ √(2 T δ)`, proves `dist n d_pt ≤ 2 * Real.sqrt (2 * T * δ)`. -/
theorem nested_direct_dist_le_two_shear
    {State : Type*} [PseudoMetricSpace State]
    {T δ : ℝ}
    (R_act S_act fstGrade : State → State)
    (p n d_pt : State)
    (hR_iso : Isometry R_act)
    (hfst_contr : ∀ x y : State, dist (fstGrade x) (fstGrade y) ≤ dist x y)
    (hgrade_p : fstGrade p = n)
    (hgrade_RS : fstGrade (R_act (S_act p)) = d_pt)
    (hS_disp : dist (S_act p) p ≤ Real.sqrt (2 * T * δ))
    (hR_disp : dist (R_act p) p ≤ Real.sqrt (2 * T * δ)) :
    dist n d_pt ≤ 2 * Real.sqrt (2 * T * δ) := by
  calc dist n d_pt
      = dist (fstGrade p) (fstGrade (R_act (S_act p))) := by rw [hgrade_p, hgrade_RS]
    _ ≤ dist p (R_act (S_act p)) := hfst_contr p (R_act (S_act p))
    _ = dist (R_act (S_act p)) p := dist_comm _ _
    _ ≤ dist (R_act (S_act p)) (R_act p) + dist (R_act p) p := dist_triangle _ _ _
    _ = dist (S_act p) p + dist (R_act p) p := by rw [hR_iso.dist_eq]
    _ ≤ Real.sqrt (2 * T * δ) + Real.sqrt (2 * T * δ) := add_le_add hS_disp hR_disp
    _ = 2 * Real.sqrt (2 * T * δ) := by ring

/-- **Stage-Count-Independent Chain Quotient Defect Bound:**
For any finite quotient chain length `k`, if nonnegative defect sequences `a, b : Fin (k + 1) → ℝ`
are antitone (`a (i+1) ≤ a i`, `b (i+1) ≤ b i`) with `a 0 ≤ δ` and `b 0 ≤ δ`, then every stage
(and in particular `Fin.last k`) satisfies `0 ≤ a i ≤ δ` and `0 ≤ b i ≤ δ`. -/
theorem chain_quotient_defects_le_self_defect
    {k : ℕ} {a b : Fin (k + 1) → ℝ} {δ : ℝ}
    (ha_nonneg : ∀ i : Fin (k + 1), 0 ≤ a i)
    (hb_nonneg : ∀ i : Fin (k + 1), 0 ≤ b i)
    (ha_anti : ∀ i : Fin k, a i.succ ≤ a i.castSucc)
    (hb_anti : ∀ i : Fin k, b i.succ ≤ b i.castSucc)
    (ha0 : a 0 ≤ δ) (hb0 : b 0 ≤ δ) :
    (∀ i : Fin (k + 1), 0 ≤ a i ∧ a i ≤ δ ∧ 0 ≤ b i ∧ b i ≤ δ) ∧
    a (Fin.last k) ≤ δ ∧ b (Fin.last k) ≤ δ := by
  have hall : ∀ i : Fin (k + 1), a i ≤ δ ∧ b i ≤ δ := by
    intro i
    rcases i with ⟨idx, hidx⟩
    induction idx with
    | zero => exact ⟨ha0, hb0⟩
    | succ r ih =>
      have hr : r < k := Nat.lt_of_succ_lt_succ hidx
      have hprev := ih (Nat.lt_trans (Nat.lt_succ_self r) hidx)
      have ha_step := ha_anti ⟨r, hr⟩
      have hb_step := hb_anti ⟨r, hr⟩
      exact ⟨le_trans ha_step hprev.1, le_trans hb_step hprev.2⟩
  refine ⟨fun i => ⟨ha_nonneg i, (hall i).1, hb_nonneg i, (hall i).2⟩,
    (hall (Fin.last k)).1, (hall (Fin.last k)).2⟩

end NestedDirectDefectsPart1

/-! #### Part 2: Finite Two-Defect `(a, b)` Flag-Interval Telescoping -/

section FiniteFlagIntervalTelescopingPart2

private lemma fin_sum_sub_telescope :
    ∀ {m : ℕ} (f : Fin (m + 1) → ℝ),
      (∑ i : Fin m, (f i.succ - f i.castSucc)) = f (Fin.last m) - f 0
  | 0, f => by simp
  | m + 1, f => by
    rw [Fin.sum_univ_castSucc]
    have hprev := fin_sum_sub_telescope (fun k : Fin (m + 1) => f k.castSucc)
    have hcong : (∑ i : Fin m, (f i.castSucc.succ - f i.castSucc.castSucc)) =
        ∑ i : Fin m, (f i.succ.castSucc - f i.castSucc.castSucc) :=
      Finset.sum_congr rfl fun i _ => by rw [Fin.succ_castSucc]
    rw [hcong, hprev]
    change (f (Fin.last m).castSucc - f 0) +
      (f (Fin.last (m + 1)) - f (Fin.last m).castSucc) = f (Fin.last (m + 1)) - f 0
    ring

/-- **Finite Two-Defect `(a, b)` Flag-Interval Telescoping:**
For any finite flag chain length `m` (e.g. `m = 3` for `flagMin, U, V, flagMax`) and any number of
grading stages `N`, given nonnegative stage-antitone forward/reverse defects `a, b` with
`len i.succ t - len i.castSucc t = a i t - b i t` and final-stage endpoint lower bound
`len (Fin.last m) (Fin.last N) - len 0 (Fin.last N) ≥ Δ_D - δ₀`, sets
`E := max 0 ((len (Fin.last m) 0 - len 0 0) - Δ_D)` and `B := E + δ₀ + ∑ i, b i 0` and proves:
1. Total forward-defect decrease `∑ i, (a i 0 - a i (Fin.last N)) ≤ B`.
2. For every edge `i` and every intermediate stage `t`:
   - `0 ≤ a i 0 - a i t ≤ B`,
   - `0 ≤ b i 0 - b i t ≤ b i 0`,
   - `-(b i 0) ≤ Δ_i^0 - Δ_i^t ≤ B`,
   - `-(b i 0) ≤ Δ_i^t`. -/
theorem finite_flag_interval_defect_telescoping
    {m N : ℕ}
    (a b : Fin m → Fin (N + 1) → ℝ)
    (len : Fin (m + 1) → Fin (N + 1) → ℝ)
    (Δ_D δ₀ : ℝ)
    (hab_nonneg : ∀ (i : Fin m) (t : Fin (N + 1)), 0 ≤ a i t ∧ 0 ≤ b i t)
    (hab_anti : ∀ (i : Fin m) (t₁ t₂ : Fin (N + 1)), t₁ ≤ t₂ →
      a i t₂ ≤ a i t₁ ∧ b i t₂ ≤ b i t₁)
    (hlen_diff : ∀ (i : Fin m) (t : Fin (N + 1)),
      len i.succ t - len i.castSucc t = a i t - b i t)
    (hend_lb : Δ_D - δ₀ ≤ len (Fin.last m) (Fin.last N) - len 0 (Fin.last N)) :
    let E : ℝ := max 0 ((len (Fin.last m) 0 - len 0 0) - Δ_D)
    let B : ℝ := E + δ₀ + ∑ i : Fin m, b i 0
    (∑ i : Fin m, (a i 0 - a i (Fin.last N))) ≤ B ∧
    ∀ (i : Fin m) (t : Fin (N + 1)),
      (0 ≤ a i 0 - a i t ∧ a i 0 - a i t ≤ B) ∧
      (0 ≤ b i 0 - b i t ∧ b i 0 - b i t ≤ b i 0) ∧
      (-(b i 0) ≤ (len i.succ 0 - len i.castSucc 0) - (len i.succ t - len i.castSucc t) ∧
        (len i.succ 0 - len i.castSucc 0) - (len i.succ t - len i.castSucc t) ≤ B) ∧
      (-(b i 0) ≤ len i.succ t - len i.castSucc t) := by
  intro E B
  have htel0 : len (Fin.last m) 0 - len 0 0 =
      (∑ i : Fin m, a i 0) - (∑ i : Fin m, b i 0) := by
    rw [← fin_sum_sub_telescope (fun k => len k 0)]
    simp_rw [hlen_diff _ 0, Finset.sum_sub_distrib]
  have htelN : len (Fin.last m) (Fin.last N) - len 0 (Fin.last N) =
      (∑ i : Fin m, a i (Fin.last N)) - (∑ i : Fin m, b i (Fin.last N)) := by
    rw [← fin_sum_sub_telescope (fun k => len k (Fin.last N))]
    simp_rw [hlen_diff _ (Fin.last N), Finset.sum_sub_distrib]
  have hsum_id : (∑ i : Fin m, (a i 0 - a i (Fin.last N))) =
      (len (Fin.last m) 0 - len 0 0) - (len (Fin.last m) (Fin.last N) - len 0 (Fin.last N)) +
        ∑ i : Fin m, (b i 0 - b i (Fin.last N)) := by
    rw [htel0, htelN, Finset.sum_sub_distrib, Finset.sum_sub_distrib]
    ring
  have hb_sum_le : (∑ i : Fin m, (b i 0 - b i (Fin.last N))) ≤ ∑ i : Fin m, b i 0 := by
    refine Finset.sum_le_sum fun i _ => ?_
    have hbN : 0 ≤ b i (Fin.last N) := (hab_nonneg i (Fin.last N)).2
    linarith
  have hE_ge : (len (Fin.last m) 0 - len 0 0) - Δ_D ≤ E := le_max_right _ _
  have htot_le : (∑ i : Fin m, (a i 0 - a i (Fin.last N))) ≤ B := by
    dsimp only [B]
    linarith
  refine ⟨htot_le, fun i t => ?_⟩
  have ha_0t : a i t ≤ a i 0 := (hab_anti i 0 t (Fin.zero_le t)).1
  have ha_tN : a i (Fin.last N) ≤ a i t := (hab_anti i t (Fin.last N) (Fin.le_last t)).1
  have hb_0t : b i t ≤ b i 0 := (hab_anti i 0 t (Fin.zero_le t)).2
  have ha_t_nn : 0 ≤ a i t := (hab_nonneg i t).1
  have hb_t_nn : 0 ≤ b i t := (hab_nonneg i t).2
  have hsingle : a i 0 - a i (Fin.last N) ≤ ∑ j : Fin m, (a j 0 - a j (Fin.last N)) := by
    refine Finset.single_le_sum (f := fun j : Fin m => a j 0 - a j (Fin.last N)) (fun j _ => ?_)
      (Finset.mem_univ i)
    have h0N := (hab_anti j 0 (Fin.last N) (Fin.zero_le _)).1
    linarith
  have ha_loss_le : a i 0 - a i t ≤ B := by linarith
  have hΔ0 := hlen_diff i 0
  have hΔt := hlen_diff i t
  refine ⟨⟨by linarith, ha_loss_le⟩, ⟨by linarith, by linarith⟩,
    ⟨by linarith, by linarith⟩, by linarith⟩

/-- **Two-Sided Endpoint Specialization of `finite_flag_interval_defect_telescoping`:**
Handles the two-sided endpoint lower bound `Δ_D - δ₀ - δ_top ≤ Δ^N` with
`B' := E + δ₀ + δ_top + ∑ i, b i 0`. -/
theorem finite_flag_interval_two_sided_defect_telescoping
    {m N : ℕ}
    (a b : Fin m → Fin (N + 1) → ℝ)
    (len : Fin (m + 1) → Fin (N + 1) → ℝ)
    (Δ_D δ₀ δ_top : ℝ)
    (hab_nonneg : ∀ (i : Fin m) (t : Fin (N + 1)), 0 ≤ a i t ∧ 0 ≤ b i t)
    (hab_anti : ∀ (i : Fin m) (t₁ t₂ : Fin (N + 1)), t₁ ≤ t₂ →
      a i t₂ ≤ a i t₁ ∧ b i t₂ ≤ b i t₁)
    (hlen_diff : ∀ (i : Fin m) (t : Fin (N + 1)),
      len i.succ t - len i.castSucc t = a i t - b i t)
    (hend_lb : Δ_D - δ₀ - δ_top ≤ len (Fin.last m) (Fin.last N) - len 0 (Fin.last N)) :
    let E : ℝ := max 0 ((len (Fin.last m) 0 - len 0 0) - Δ_D)
    let B' : ℝ := E + δ₀ + δ_top + ∑ i : Fin m, b i 0
    (∑ i : Fin m, (a i 0 - a i (Fin.last N))) ≤ B' ∧
    ∀ (i : Fin m) (t : Fin (N + 1)),
      (0 ≤ a i 0 - a i t ∧ a i 0 - a i t ≤ B') ∧
      (0 ≤ b i 0 - b i t ∧ b i 0 - b i t ≤ b i 0) ∧
      (-(b i 0) ≤ (len i.succ 0 - len i.castSucc 0) - (len i.succ t - len i.castSucc t) ∧
        (len i.succ 0 - len i.castSucc 0) - (len i.succ t - len i.castSucc t) ≤ B') ∧
      (-(b i 0) ≤ len i.succ t - len i.castSucc t) := by
  intro E B'
  have hmain := finite_flag_interval_defect_telescoping a b len Δ_D (δ₀ + δ_top)
    hab_nonneg hab_anti hlen_diff (by linarith)
  dsimp only at hmain
  have hB_eq : max 0 ((len (Fin.last m) 0 - len 0 0) - Δ_D) + (δ₀ + δ_top) +
      ∑ i : Fin m, b i 0 = B' := by
    dsimp only [B', E]; ring
  rw [hB_eq] at hmain
  exact hmain

end FiniteFlagIntervalTelescopingPart2

/-! #### Part 3: Limiting Realized Two-Defect Interval Retention & Arrow Transfers -/

section LimitingTwoDefectIntervalPart3

/-- Derives BOTH step bounds (`hstep_mix`, `hstep_bin`), nested binary endpoint resolution
(`hbin_full_resolution`), exact zero-loss retention across every sub-interval `[U, V] ⊆ [flagMin, flagMax]`,
AND order preservation (`W.le (ρ_mix U) (ρ_mix V)`) from realized two-defect mixed `(D4)` laws
+ direct binary endpoint resolution + vanishing lower-endpoint self-defect! -/
theorem two_defect_interval_retention_and_order
    {W : WireOrderSystem} {A : W.Obj}
    {FullState BinState : Type*}
    (fullSize : FullState → ℝ)
    (ρ_mix : FullState → W.State A)
    (π_bin : W.State A → BinState)
    (binSize : BinState → ℝ)
    (dirBinSize : FullState → ℝ)
    (fullDef : FullState → FullState → ℝ)
    (mixDef : W.State A → W.State A → ℝ)
    (binDef : BinState → BinState → ℝ)
    (hfullDef_nonneg : ∀ X Y, 0 ≤ fullDef X Y)
    (hmixDef_nonneg : ∀ X Y, 0 ≤ mixDef X Y)
    (hbinDef_nonneg : ∀ X Y, 0 ≤ binDef X Y)
    (hfull_len_diff : ∀ X Y, fullSize Y - fullSize X = fullDef X Y - fullDef Y X)
    (hmix_len_diff : ∀ X Y, W.size Y - W.size X = mixDef X Y - mixDef Y X)
    (hbin_len_diff : ∀ X Y, binSize Y - binSize X = binDef X Y - binDef Y X)
    (hmix_D4 : ∀ X Y, mixDef (ρ_mix X) (ρ_mix Y) ≤ fullDef X Y)
    (hbin_D4 : ∀ X Y, binDef (π_bin X) (π_bin Y) ≤ mixDef X Y)
    (hW_le_of_mixDef_zero : ∀ X Y, mixDef Y X = 0 → W.le X Y)
    (flagMin flagMax : FullState)
    (hdir_bin_endpoint_res : fullSize flagMax - fullSize flagMin ≤ dirBinSize flagMax - dirBinSize flagMin)
    (hnested_ge_direct_max : dirBinSize flagMax ≤ binSize (π_bin (ρ_mix flagMax)))
    (hnested_le_direct_min : binSize (π_bin (ρ_mix flagMin)) ≤ dirBinSize flagMin + fullDef flagMin flagMin)
    (hflagMin_self_defect : fullDef flagMin flagMin = 0) :
    (∀ U V, fullDef V U = 0 →
      0 ≤ W.size (ρ_mix V) - W.size (ρ_mix U) ∧
      W.size (ρ_mix V) - W.size (ρ_mix U) ≤ fullSize V - fullSize U ∧
      0 ≤ binSize (π_bin (ρ_mix V)) - binSize (π_bin (ρ_mix U)) ∧
      binSize (π_bin (ρ_mix V)) - binSize (π_bin (ρ_mix U)) ≤ W.size (ρ_mix V) - W.size (ρ_mix U) ∧
      W.le (ρ_mix U) (ρ_mix V)) ∧
    (∀ U V, fullDef U flagMin = 0 → fullDef V U = 0 → fullDef flagMax V = 0 →
      binSize (π_bin (ρ_mix V)) - binSize (π_bin (ρ_mix U)) = fullSize V - fullSize U ∧
      W.size (ρ_mix V) - W.size (ρ_mix U) = fullSize V - fullSize U ∧
      W.le (ρ_mix U) (ρ_mix V)) := by
  have hstep : ∀ U V : FullState, fullDef V U = 0 →
      0 ≤ W.size (ρ_mix V) - W.size (ρ_mix U) ∧
      W.size (ρ_mix V) - W.size (ρ_mix U) ≤ fullSize V - fullSize U ∧
      0 ≤ binSize (π_bin (ρ_mix V)) - binSize (π_bin (ρ_mix U)) ∧
      binSize (π_bin (ρ_mix V)) - binSize (π_bin (ρ_mix U)) ≤ W.size (ρ_mix V) - W.size (ρ_mix U) ∧
      W.le (ρ_mix U) (ρ_mix V) := fun U V hVU => by
    have _hfull_nn := hfullDef_nonneg U V
    have hmix_rev : mixDef (ρ_mix V) (ρ_mix U) = 0 :=
      le_antisymm (by linarith [hmix_D4 V U]) (hmixDef_nonneg _ _)
    have hbin_rev : binDef (π_bin (ρ_mix V)) (π_bin (ρ_mix U)) = 0 :=
      le_antisymm (by linarith [hbin_D4 (ρ_mix V) (ρ_mix U)]) (hbinDef_nonneg _ _)
    have hfull_eq : fullSize V - fullSize U = fullDef U V := by
      linarith [hfull_len_diff U V]
    have hmix_eq : W.size (ρ_mix V) - W.size (ρ_mix U) = mixDef (ρ_mix U) (ρ_mix V) := by
      linarith [hmix_len_diff (ρ_mix U) (ρ_mix V)]
    have hbin_eq : binSize (π_bin (ρ_mix V)) - binSize (π_bin (ρ_mix U)) =
        binDef (π_bin (ρ_mix U)) (π_bin (ρ_mix V)) := by
      linarith [hbin_len_diff (π_bin (ρ_mix U)) (π_bin (ρ_mix V))]
    refine ⟨?_, ?_, ?_, ?_, hW_le_of_mixDef_zero (ρ_mix U) (ρ_mix V) hmix_rev⟩
    · linarith [hmixDef_nonneg (ρ_mix U) (ρ_mix V)]
    · linarith [hmix_D4 U V]
    · linarith [hbinDef_nonneg (π_bin (ρ_mix U)) (π_bin (ρ_mix V))]
    · linarith [hbin_D4 (ρ_mix U) (ρ_mix V)]
  refine ⟨hstep, fun U V hminU hUV hVmax => ?_⟩
  have h1 := hstep flagMin U hminU
  have h2 := hstep U V hUV
  have h3 := hstep V flagMax hVmax
  have hbin_ge_full :
      fullSize flagMax - fullSize flagMin ≤
        binSize (π_bin (ρ_mix flagMax)) - binSize (π_bin (ρ_mix flagMin)) := by
    linarith
  have hbin_eq : binSize (π_bin (ρ_mix V)) - binSize (π_bin (ρ_mix U)) = fullSize V - fullSize U := by
    linarith [h1.2.1, h1.2.2.2.1, h2.2.1, h2.2.2.2.1, h3.2.1, h3.2.2.2.1]
  have hmix_eq : W.size (ρ_mix V) - W.size (ρ_mix U) = fullSize V - fullSize U := by
    linarith [h2.2.1, h2.2.2.2.1]
  exact ⟨hbin_eq, hmix_eq, h2.2.2.2.2⟩

/-- **Column Arrow Transfer via Realized Two-Defect Interval Retention:**
Directly transfers `W.Arrow colHom X (ρ_mix Y₀_full)` to `ρ_mix S₁` and `ρ_mix S₂` using
`two_defect_interval_retention_and_order`. -/
theorem col_arrow_of_two_defect_interval
    {W : WireOrderSystem} {A ColSrc : W.Obj}
    {FullState BinState : Type*}
    (fullSize : FullState → ℝ)
    (ρ_mix : FullState → W.State A)
    (π_bin : W.State A → BinState)
    (binSize : BinState → ℝ)
    (dirBinSize : FullState → ℝ)
    (fullDef : FullState → FullState → ℝ)
    (mixDef : W.State A → W.State A → ℝ)
    (binDef : BinState → BinState → ℝ)
    (hfullDef_nonneg : ∀ X Y, 0 ≤ fullDef X Y)
    (hmixDef_nonneg : ∀ X Y, 0 ≤ mixDef X Y)
    (hbinDef_nonneg : ∀ X Y, 0 ≤ binDef X Y)
    (hfull_len_diff : ∀ X Y, fullSize Y - fullSize X = fullDef X Y - fullDef Y X)
    (hmix_len_diff : ∀ X Y, W.size Y - W.size X = mixDef X Y - mixDef Y X)
    (hbin_len_diff : ∀ X Y, binSize Y - binSize X = binDef X Y - binDef Y X)
    (hmix_D4 : ∀ X Y, mixDef (ρ_mix X) (ρ_mix Y) ≤ fullDef X Y)
    (hbin_D4 : ∀ X Y, binDef (π_bin X) (π_bin Y) ≤ mixDef X Y)
    (hW_le_of_mixDef_zero : ∀ X Y, mixDef Y X = 0 → W.le X Y)
    (flagMin flagMax : FullState)
    (hdir_bin_endpoint_res : fullSize flagMax - fullSize flagMin ≤ dirBinSize flagMax - dirBinSize flagMin)
    (hnested_ge_direct_max : dirBinSize flagMax ≤ binSize (π_bin (ρ_mix flagMax)))
    (hnested_le_direct_min : binSize (π_bin (ρ_mix flagMin)) ≤ dirBinSize flagMin + fullDef flagMin flagMin)
    (hflagMin_self_defect : fullDef flagMin flagMin = 0)
    (colHom : W.Hom ColSrc A) (X : W.State ColSrc)
    (Y₀_full S₁ S₂ : FullState)
    (hmin_Y₀ : fullDef Y₀_full flagMin = 0)
    (hY₀_S₁ : fullDef S₁ Y₀_full = 0)
    (hY₀_S₂ : fullDef S₂ Y₀_full = 0)
    (hS₁_max : fullDef flagMax S₁ = 0)
    (hS₂_max : fullDef flagMax S₂ = 0)
    (harrow_Y₀ : W.Arrow colHom X (ρ_mix Y₀_full))
    (hcolHom_id : W.compHom (W.idHom A) colHom = colHom) :
    W.Arrow colHom X (ρ_mix S₁) ∧ W.Arrow colHom X (ρ_mix S₂) := by
  have hret := two_defect_interval_retention_and_order fullSize ρ_mix π_bin binSize dirBinSize
    fullDef mixDef binDef hfullDef_nonneg hmixDef_nonneg hbinDef_nonneg
    hfull_len_diff hmix_len_diff hbin_len_diff hmix_D4 hbin_D4 hW_le_of_mixDef_zero
    flagMin flagMax hdir_bin_endpoint_res hnested_ge_direct_max hnested_le_direct_min
    hflagMin_self_defect
  have hle1 : W.le (ρ_mix Y₀_full) (ρ_mix S₁) :=
    (hret.2 Y₀_full S₁ hmin_Y₀ hY₀_S₁ hS₁_max).2.2
  have hle2 : W.le (ρ_mix Y₀_full) (ρ_mix S₂) :=
    (hret.2 Y₀_full S₂ hmin_Y₀ hY₀_S₂ hS₂_max).2.2
  refine ⟨?_, ?_⟩
  · have h := W.arrow_comp harrow_Y₀ (W.arrow_of_le hle1)
    rwa [hcolHom_id] at h
  · have h := W.arrow_comp harrow_Y₀ (W.arrow_of_le hle2)
    rwa [hcolHom_id] at h

/-- **Row Arrow Transfers via Graph Factorization + Realized Two-Defect Interval Retention:**
Combines graph factorization `rowHom = rowProj ∘ rowShearHom ∘ rowInl` at `Y_h_full` with
`two_defect_interval_retention_and_order` to derive `W.Arrow rowHom (ρ_mix S₁) rowState` and
`W.Arrow rowHom (ρ_mix S₂) rowState`. -/
theorem row_arrows_of_two_defect_interval
    {W : WireOrderSystem} {A RowTgt RowSumObj : W.Obj}
    {FullState BinState : Type*}
    (fullSize : FullState → ℝ)
    (ρ_mix : FullState → W.State A)
    (π_bin : W.State A → BinState)
    (binSize : BinState → ℝ)
    (dirBinSize : FullState → ℝ)
    (fullDef : FullState → FullState → ℝ)
    (mixDef : W.State A → W.State A → ℝ)
    (binDef : BinState → BinState → ℝ)
    (hfullDef_nonneg : ∀ X Y, 0 ≤ fullDef X Y)
    (hmixDef_nonneg : ∀ X Y, 0 ≤ mixDef X Y)
    (hbinDef_nonneg : ∀ X Y, 0 ≤ binDef X Y)
    (hfull_len_diff : ∀ X Y, fullSize Y - fullSize X = fullDef X Y - fullDef Y X)
    (hmix_len_diff : ∀ X Y, W.size Y - W.size X = mixDef X Y - mixDef Y X)
    (hbin_len_diff : ∀ X Y, binSize Y - binSize X = binDef X Y - binDef Y X)
    (hmix_D4 : ∀ X Y, mixDef (ρ_mix X) (ρ_mix Y) ≤ fullDef X Y)
    (hbin_D4 : ∀ X Y, binDef (π_bin X) (π_bin Y) ≤ mixDef X Y)
    (hW_le_of_mixDef_zero : ∀ X Y, mixDef Y X = 0 → W.le X Y)
    (flagMin flagMax : FullState)
    (hdir_bin_endpoint_res : fullSize flagMax - fullSize flagMin ≤ dirBinSize flagMax - dirBinSize flagMin)
    (hnested_ge_direct_max : dirBinSize flagMax ≤ binSize (π_bin (ρ_mix flagMax)))
    (hnested_le_direct_min : binSize (π_bin (ρ_mix flagMin)) ≤ dirBinSize flagMin + fullDef flagMin flagMin)
    (hflagMin_self_defect : fullDef flagMin flagMin = 0)
    (rowHom : W.Hom A RowTgt) (rowState : W.State RowTgt)
    (rowInl : W.Hom A RowSumObj) (rowShearHom : W.Hom RowSumObj RowSumObj)
    (rowProj : W.Hom RowSumObj RowTgt) (rowSumState : W.State RowSumObj)
    (hgraph : W.compHom rowProj (W.compHom rowShearHom rowInl) = rowHom)
    (Y_h_full S₁ S₂ : FullState)
    (hmin_S₁ : fullDef S₁ flagMin = 0)
    (hmin_S₂ : fullDef S₂ flagMin = 0)
    (hS₁_Yh : fullDef Y_h_full S₁ = 0)
    (hS₂_Yh : fullDef Y_h_full S₂ = 0)
    (hYh_max : fullDef flagMax Y_h_full = 0)
    (hinl : W.Arrow rowInl (ρ_mix Y_h_full) rowSumState)
    (hshear : W.Arrow rowShearHom rowSumState rowSumState)
    (hproj : W.Arrow rowProj rowSumState rowState)
    (hrowHom_id : W.compHom rowHom (W.idHom A) = rowHom) :
    W.Arrow rowHom (ρ_mix S₁) rowState ∧ W.Arrow rowHom (ρ_mix S₂) rowState := by
  have harrow_Yh : W.Arrow rowHom (ρ_mix Y_h_full) rowState := by
    have h1 := W.arrow_comp hinl hshear
    have h2 := W.arrow_comp h1 hproj
    rwa [hgraph] at h2
  have hret := two_defect_interval_retention_and_order fullSize ρ_mix π_bin binSize dirBinSize
    fullDef mixDef binDef hfullDef_nonneg hmixDef_nonneg hbinDef_nonneg
    hfull_len_diff hmix_len_diff hbin_len_diff hmix_D4 hbin_D4 hW_le_of_mixDef_zero
    flagMin flagMax hdir_bin_endpoint_res hnested_ge_direct_max hnested_le_direct_min
    hflagMin_self_defect
  have hle1 : W.le (ρ_mix S₁) (ρ_mix Y_h_full) :=
    (hret.2 S₁ Y_h_full hmin_S₁ hS₁_Yh hYh_max).2.2
  have hle2 : W.le (ρ_mix S₂) (ρ_mix Y_h_full) :=
    (hret.2 S₂ Y_h_full hmin_S₂ hS₂_Yh hYh_max).2.2
  refine ⟨?_, ?_⟩
  · have h := W.arrow_comp (W.arrow_of_le hle1) harrow_Yh
    rwa [hrowHom_id] at h
  · have h := W.arrow_comp (W.arrow_of_le hle2) harrow_Yh
    rwa [hrowHom_id] at h

/-- **Concrete Four-`(D4)` Cross-Defect Bounds & Individual Endpoint Equality:**
With mixed/direct maps `ρ_mix : FullState → W.State A`, `π_bin : W.State A → BinState`,
`d_bin : FullState → BinState` on the SAME `BinState` and projection defects `F, G`, the four
`(D4)` laws yield BOTH cross-defect bounds `binDef (π_bin (ρ_mix x)) (d_bin x') ≤ fullDef x x'`
and `binDef (d_bin x) (π_bin (ρ_mix x')) ≤ fullDef x x'` — and for any point `x` with vanishing
self-defect `fullDef x x = 0`, exact equality `binSize (π_bin (ρ_mix x)) = binSize (d_bin x)`
with no sign premise. -/
theorem four_D4_cross_defects_and_endpoint_eq
    {W : WireOrderSystem} {A : W.Obj}
    {FullState BinState : Type*}
    (ρ_mix : FullState → W.State A)
    (π_bin : W.State A → BinState)
    (d_bin : FullState → BinState)
    (binSize : BinState → ℝ)
    (fullDef : FullState → FullState → ℝ)
    (binDef : BinState → BinState → ℝ)
    (F : FullState → W.State A → ℝ)
    (G : W.State A → BinState → ℝ)
    (hbinDef_nonneg : ∀ u v, 0 ≤ binDef u v)
    (hbin_len_diff : ∀ u v, binSize v - binSize u = binDef u v - binDef v u)
    (hF_D4 : ∀ x x', F x (ρ_mix x') ≤ fullDef x x')
    (hG_D4 : ∀ x x', G (ρ_mix x) (d_bin x') ≤ fullDef x x')
    (hbin_G_D4 : ∀ y z, binDef (π_bin y) z ≤ G y z)
    (hbin_F_D4 : ∀ x y, binDef (d_bin x) (π_bin y) ≤ F x y) :
    (∀ x x',
      binDef (π_bin (ρ_mix x)) (d_bin x') ≤ fullDef x x' ∧
      binDef (d_bin x) (π_bin (ρ_mix x')) ≤ fullDef x x') ∧
    (∀ x, fullDef x x = 0 →
      binDef (π_bin (ρ_mix x)) (d_bin x) = 0 ∧
      binDef (d_bin x) (π_bin (ρ_mix x)) = 0 ∧
      binSize (π_bin (ρ_mix x)) = binSize (d_bin x)) := by
  have hcross : ∀ x x',
      binDef (π_bin (ρ_mix x)) (d_bin x') ≤ fullDef x x' ∧
      binDef (d_bin x) (π_bin (ρ_mix x')) ≤ fullDef x x' := fun x x' =>
    ⟨le_trans (hbin_G_D4 (ρ_mix x) (d_bin x')) (hG_D4 x x'),
     le_trans (hbin_F_D4 x (ρ_mix x')) (hF_D4 x x')⟩
  refine ⟨hcross, fun x hx => ?_⟩
  have h1 : binDef (π_bin (ρ_mix x)) (d_bin x) = 0 :=
    le_antisymm (by linarith [(hcross x x).1]) (hbinDef_nonneg _ _)
  have h2 : binDef (d_bin x) (π_bin (ρ_mix x)) = 0 :=
    le_antisymm (by linarith [(hcross x x).2]) (hbinDef_nonneg _ _)
  have hlen := hbin_len_diff (d_bin x) (π_bin (ρ_mix x))
  exact ⟨h1, h2, by linarith⟩

/-- **Finite Four-`(D4)` Middle-Edge Loss Bound (No Endpoint Self-Defect, No Sign Premise):**
Along the mixed-direct chain `d_bin flagMin, π_bin (ρ_mix U), π_bin (ρ_mix V), d_bin flagMax`,
the finite binary loss on the middle edge `(U, V)` is bounded solely by the direct-binary endpoint
deficit plus the two outer reverse defects `fullDef U flagMin + fullDef flagMax V`. -/
theorem four_D4_finite_middle_edge_loss_le
    {W : WireOrderSystem} {A : W.Obj}
    {FullState BinState : Type*}
    (fullSize : FullState → ℝ)
    (ρ_mix : FullState → W.State A)
    (π_bin : W.State A → BinState)
    (d_bin : FullState → BinState)
    (binSize : BinState → ℝ)
    (fullDef : FullState → FullState → ℝ)
    (binDef : BinState → BinState → ℝ)
    (F : FullState → W.State A → ℝ)
    (G : W.State A → BinState → ℝ)
    (hbinDef_nonneg : ∀ u v, 0 ≤ binDef u v)
    (hfull_len_diff : ∀ X Y, fullSize Y - fullSize X = fullDef X Y - fullDef Y X)
    (hbin_len_diff : ∀ u v, binSize v - binSize u = binDef u v - binDef v u)
    (hF_D4 : ∀ x x', F x (ρ_mix x') ≤ fullDef x x')
    (hG_D4 : ∀ x x', G (ρ_mix x) (d_bin x') ≤ fullDef x x')
    (hbin_G_D4 : ∀ y z, binDef (π_bin y) z ≤ G y z)
    (hbin_F_D4 : ∀ x y, binDef (d_bin x) (π_bin y) ≤ F x y)
    (flagMin U V flagMax : FullState) :
    (fullSize V - fullSize U) - (binSize (π_bin (ρ_mix V)) - binSize (π_bin (ρ_mix U))) ≤
      ((fullSize flagMax - fullSize flagMin) - (binSize (d_bin flagMax) - binSize (d_bin flagMin))) +
        fullDef U flagMin + fullDef flagMax V := by
  have hcross := (four_D4_cross_defects_and_endpoint_eq ρ_mix π_bin d_bin binSize fullDef binDef
    F G hbinDef_nonneg hbin_len_diff hF_D4 hG_D4 hbin_G_D4 hbin_F_D4).1
  have hfirst : binSize (π_bin (ρ_mix U)) - binSize (d_bin flagMin) ≤
      fullSize U - fullSize flagMin + fullDef U flagMin := by
    have hb := hbin_len_diff (d_bin flagMin) (π_bin (ρ_mix U))
    have hbn := hbinDef_nonneg (π_bin (ρ_mix U)) (d_bin flagMin)
    have hc := (hcross flagMin U).2
    have hf := hfull_len_diff flagMin U
    linarith
  have hlast : binSize (d_bin flagMax) - binSize (π_bin (ρ_mix V)) ≤
      fullSize flagMax - fullSize V + fullDef flagMax V := by
    have hb := hbin_len_diff (π_bin (ρ_mix V)) (d_bin flagMax)
    have hbn := hbinDef_nonneg (d_bin flagMax) (π_bin (ρ_mix V))
    have hc := (hcross V flagMax).1
    have hf := hfull_len_diff V flagMax
    linarith
  linarith

/-- **Limiting Four-`(D4)` Interval Retention & Order Preservation (Zero Free Scalar, Zero
Endpoint Self-Defect, Zero Sign Premise):**
Uses `binSize ∘ d_bin` on the SAME `BinState`, the four concrete `(D4)` links `F, G`, the two
stage contractions `hmix_D4`, `hbin_D4`, and direct binary endpoint resolution
`fullSize flagMax - fullSize flagMin ≤ binSize (d_bin flagMax) - binSize (d_bin flagMin)` to
derive step bounds, exact zero-loss retention on every middle edge `[U, V] ⊆ [flagMin, flagMax]`,
and order preservation `W.le (ρ_mix U) (ρ_mix V)` without assuming any endpoint self-defect or
nested-vs-direct sign inequality. -/
theorem four_D4_interval_retention_and_order
    {W : WireOrderSystem} {A : W.Obj}
    {FullState BinState : Type*}
    (fullSize : FullState → ℝ)
    (ρ_mix : FullState → W.State A)
    (π_bin : W.State A → BinState)
    (d_bin : FullState → BinState)
    (binSize : BinState → ℝ)
    (fullDef : FullState → FullState → ℝ)
    (mixDef : W.State A → W.State A → ℝ)
    (binDef : BinState → BinState → ℝ)
    (F : FullState → W.State A → ℝ)
    (G : W.State A → BinState → ℝ)
    (hfullDef_nonneg : ∀ X Y, 0 ≤ fullDef X Y)
    (hmixDef_nonneg : ∀ X Y, 0 ≤ mixDef X Y)
    (hbinDef_nonneg : ∀ u v, 0 ≤ binDef u v)
    (hfull_len_diff : ∀ X Y, fullSize Y - fullSize X = fullDef X Y - fullDef Y X)
    (hmix_len_diff : ∀ X Y, W.size Y - W.size X = mixDef X Y - mixDef Y X)
    (hbin_len_diff : ∀ u v, binSize v - binSize u = binDef u v - binDef v u)
    (hmix_D4 : ∀ X Y, mixDef (ρ_mix X) (ρ_mix Y) ≤ fullDef X Y)
    (hbin_D4 : ∀ X Y, binDef (π_bin X) (π_bin Y) ≤ mixDef X Y)
    (hF_D4 : ∀ x x', F x (ρ_mix x') ≤ fullDef x x')
    (hG_D4 : ∀ x x', G (ρ_mix x) (d_bin x') ≤ fullDef x x')
    (hbin_G_D4 : ∀ y z, binDef (π_bin y) z ≤ G y z)
    (hbin_F_D4 : ∀ x y, binDef (d_bin x) (π_bin y) ≤ F x y)
    (hW_le_of_mixDef_zero : ∀ X Y, mixDef Y X = 0 → W.le X Y)
    (flagMin flagMax : FullState)
    (hdir_bin_endpoint_res :
      fullSize flagMax - fullSize flagMin ≤ binSize (d_bin flagMax) - binSize (d_bin flagMin)) :
    (∀ U V, fullDef V U = 0 →
      0 ≤ W.size (ρ_mix V) - W.size (ρ_mix U) ∧
      W.size (ρ_mix V) - W.size (ρ_mix U) ≤ fullSize V - fullSize U ∧
      0 ≤ binSize (π_bin (ρ_mix V)) - binSize (π_bin (ρ_mix U)) ∧
      binSize (π_bin (ρ_mix V)) - binSize (π_bin (ρ_mix U)) ≤ W.size (ρ_mix V) - W.size (ρ_mix U) ∧
      W.le (ρ_mix U) (ρ_mix V)) ∧
    (∀ U V, fullDef U flagMin = 0 → fullDef V U = 0 → fullDef flagMax V = 0 →
      binSize (π_bin (ρ_mix V)) - binSize (π_bin (ρ_mix U)) = fullSize V - fullSize U ∧
      W.size (ρ_mix V) - W.size (ρ_mix U) = fullSize V - fullSize U ∧
      W.le (ρ_mix U) (ρ_mix V)) := by
  have hstep : ∀ U V : FullState, fullDef V U = 0 →
      0 ≤ W.size (ρ_mix V) - W.size (ρ_mix U) ∧
      W.size (ρ_mix V) - W.size (ρ_mix U) ≤ fullSize V - fullSize U ∧
      0 ≤ binSize (π_bin (ρ_mix V)) - binSize (π_bin (ρ_mix U)) ∧
      binSize (π_bin (ρ_mix V)) - binSize (π_bin (ρ_mix U)) ≤ W.size (ρ_mix V) - W.size (ρ_mix U) ∧
      W.le (ρ_mix U) (ρ_mix V) := fun U V hVU => by
    have _hfull_nn := hfullDef_nonneg U V
    have hmix_rev : mixDef (ρ_mix V) (ρ_mix U) = 0 :=
      le_antisymm (by linarith [hmix_D4 V U]) (hmixDef_nonneg _ _)
    have hbin_rev : binDef (π_bin (ρ_mix V)) (π_bin (ρ_mix U)) = 0 :=
      le_antisymm (by linarith [hbin_D4 (ρ_mix V) (ρ_mix U)]) (hbinDef_nonneg _ _)
    have hfull_eq : fullSize V - fullSize U = fullDef U V := by
      linarith [hfull_len_diff U V]
    have hmix_eq : W.size (ρ_mix V) - W.size (ρ_mix U) = mixDef (ρ_mix U) (ρ_mix V) := by
      linarith [hmix_len_diff (ρ_mix U) (ρ_mix V)]
    have hbin_eq : binSize (π_bin (ρ_mix V)) - binSize (π_bin (ρ_mix U)) =
        binDef (π_bin (ρ_mix U)) (π_bin (ρ_mix V)) := by
      linarith [hbin_len_diff (π_bin (ρ_mix U)) (π_bin (ρ_mix V))]
    refine ⟨?_, ?_, ?_, ?_, hW_le_of_mixDef_zero (ρ_mix U) (ρ_mix V) hmix_rev⟩
    · linarith [hmixDef_nonneg (ρ_mix U) (ρ_mix V)]
    · linarith [hmix_D4 U V]
    · linarith [hbinDef_nonneg (π_bin (ρ_mix U)) (π_bin (ρ_mix V))]
    · linarith [hbin_D4 (ρ_mix U) (ρ_mix V)]
  refine ⟨hstep, fun U V hminU hUV hVmax => ?_⟩
  have hmid := four_D4_finite_middle_edge_loss_le fullSize ρ_mix π_bin d_bin binSize fullDef
    binDef F G hbinDef_nonneg hfull_len_diff hbin_len_diff hF_D4 hG_D4 hbin_G_D4 hbin_F_D4
    flagMin U V flagMax
  have h2 := hstep U V hUV
  have hbin_eq : binSize (π_bin (ρ_mix V)) - binSize (π_bin (ρ_mix U)) = fullSize V - fullSize U := by
    linarith [hmid, hdir_bin_endpoint_res, hminU, hVmax, h2.2.1, h2.2.2.2.1]
  have hmix_eq : W.size (ρ_mix V) - W.size (ρ_mix U) = fullSize V - fullSize U := by
    linarith [h2.2.1, h2.2.2.2.1]
  exact ⟨hbin_eq, hmix_eq, h2.2.2.2.2⟩

/-- **Column Arrow Transfer via Concrete Four-`(D4)` Interval Retention:** -/
theorem col_arrow_of_four_D4_interval
    {W : WireOrderSystem} {A ColSrc : W.Obj}
    {FullState BinState : Type*}
    (fullSize : FullState → ℝ)
    (ρ_mix : FullState → W.State A)
    (π_bin : W.State A → BinState)
    (d_bin : FullState → BinState)
    (binSize : BinState → ℝ)
    (fullDef : FullState → FullState → ℝ)
    (mixDef : W.State A → W.State A → ℝ)
    (binDef : BinState → BinState → ℝ)
    (F : FullState → W.State A → ℝ)
    (G : W.State A → BinState → ℝ)
    (hfullDef_nonneg : ∀ X Y, 0 ≤ fullDef X Y)
    (hmixDef_nonneg : ∀ X Y, 0 ≤ mixDef X Y)
    (hbinDef_nonneg : ∀ u v, 0 ≤ binDef u v)
    (hfull_len_diff : ∀ X Y, fullSize Y - fullSize X = fullDef X Y - fullDef Y X)
    (hmix_len_diff : ∀ X Y, W.size Y - W.size X = mixDef X Y - mixDef Y X)
    (hbin_len_diff : ∀ u v, binSize v - binSize u = binDef u v - binDef v u)
    (hmix_D4 : ∀ X Y, mixDef (ρ_mix X) (ρ_mix Y) ≤ fullDef X Y)
    (hbin_D4 : ∀ X Y, binDef (π_bin X) (π_bin Y) ≤ mixDef X Y)
    (hF_D4 : ∀ x x', F x (ρ_mix x') ≤ fullDef x x')
    (hG_D4 : ∀ x x', G (ρ_mix x) (d_bin x') ≤ fullDef x x')
    (hbin_G_D4 : ∀ y z, binDef (π_bin y) z ≤ G y z)
    (hbin_F_D4 : ∀ x y, binDef (d_bin x) (π_bin y) ≤ F x y)
    (hW_le_of_mixDef_zero : ∀ X Y, mixDef Y X = 0 → W.le X Y)
    (flagMin flagMax : FullState)
    (hdir_bin_endpoint_res :
      fullSize flagMax - fullSize flagMin ≤ binSize (d_bin flagMax) - binSize (d_bin flagMin))
    (colHom : W.Hom ColSrc A) (X : W.State ColSrc)
    (Y₀_full S₁ S₂ : FullState)
    (hmin_Y₀ : fullDef Y₀_full flagMin = 0)
    (hY₀_S₁ : fullDef S₁ Y₀_full = 0)
    (hY₀_S₂ : fullDef S₂ Y₀_full = 0)
    (hS₁_max : fullDef flagMax S₁ = 0)
    (hS₂_max : fullDef flagMax S₂ = 0)
    (harrow_Y₀ : W.Arrow colHom X (ρ_mix Y₀_full))
    (hcolHom_id : W.compHom (W.idHom A) colHom = colHom) :
    W.Arrow colHom X (ρ_mix S₁) ∧ W.Arrow colHom X (ρ_mix S₂) := by
  have hret := four_D4_interval_retention_and_order fullSize ρ_mix π_bin d_bin binSize
    fullDef mixDef binDef F G hfullDef_nonneg hmixDef_nonneg hbinDef_nonneg
    hfull_len_diff hmix_len_diff hbin_len_diff hmix_D4 hbin_D4 hF_D4 hG_D4 hbin_G_D4 hbin_F_D4
    hW_le_of_mixDef_zero flagMin flagMax hdir_bin_endpoint_res
  have hle1 : W.le (ρ_mix Y₀_full) (ρ_mix S₁) :=
    (hret.2 Y₀_full S₁ hmin_Y₀ hY₀_S₁ hS₁_max).2.2
  have hle2 : W.le (ρ_mix Y₀_full) (ρ_mix S₂) :=
    (hret.2 Y₀_full S₂ hmin_Y₀ hY₀_S₂ hS₂_max).2.2
  refine ⟨?_, ?_⟩
  · have h := W.arrow_comp harrow_Y₀ (W.arrow_of_le hle1)
    rwa [hcolHom_id] at h
  · have h := W.arrow_comp harrow_Y₀ (W.arrow_of_le hle2)
    rwa [hcolHom_id] at h

/-- **Row Arrow Transfers via Graph Factorization + Concrete Four-`(D4)` Interval Retention:** -/
theorem row_arrows_of_four_D4_interval
    {W : WireOrderSystem} {A RowTgt RowSumObj : W.Obj}
    {FullState BinState : Type*}
    (fullSize : FullState → ℝ)
    (ρ_mix : FullState → W.State A)
    (π_bin : W.State A → BinState)
    (d_bin : FullState → BinState)
    (binSize : BinState → ℝ)
    (fullDef : FullState → FullState → ℝ)
    (mixDef : W.State A → W.State A → ℝ)
    (binDef : BinState → BinState → ℝ)
    (F : FullState → W.State A → ℝ)
    (G : W.State A → BinState → ℝ)
    (hfullDef_nonneg : ∀ X Y, 0 ≤ fullDef X Y)
    (hmixDef_nonneg : ∀ X Y, 0 ≤ mixDef X Y)
    (hbinDef_nonneg : ∀ u v, 0 ≤ binDef u v)
    (hfull_len_diff : ∀ X Y, fullSize Y - fullSize X = fullDef X Y - fullDef Y X)
    (hmix_len_diff : ∀ X Y, W.size Y - W.size X = mixDef X Y - mixDef Y X)
    (hbin_len_diff : ∀ u v, binSize v - binSize u = binDef u v - binDef v u)
    (hmix_D4 : ∀ X Y, mixDef (ρ_mix X) (ρ_mix Y) ≤ fullDef X Y)
    (hbin_D4 : ∀ X Y, binDef (π_bin X) (π_bin Y) ≤ mixDef X Y)
    (hF_D4 : ∀ x x', F x (ρ_mix x') ≤ fullDef x x')
    (hG_D4 : ∀ x x', G (ρ_mix x) (d_bin x') ≤ fullDef x x')
    (hbin_G_D4 : ∀ y z, binDef (π_bin y) z ≤ G y z)
    (hbin_F_D4 : ∀ x y, binDef (d_bin x) (π_bin y) ≤ F x y)
    (hW_le_of_mixDef_zero : ∀ X Y, mixDef Y X = 0 → W.le X Y)
    (flagMin flagMax : FullState)
    (hdir_bin_endpoint_res :
      fullSize flagMax - fullSize flagMin ≤ binSize (d_bin flagMax) - binSize (d_bin flagMin))
    (rowHom : W.Hom A RowTgt) (rowState : W.State RowTgt)
    (rowInl : W.Hom A RowSumObj) (rowShearHom : W.Hom RowSumObj RowSumObj)
    (rowProj : W.Hom RowSumObj RowTgt) (rowSumState : W.State RowSumObj)
    (hgraph : W.compHom rowProj (W.compHom rowShearHom rowInl) = rowHom)
    (Y_h_full S₁ S₂ : FullState)
    (hmin_S₁ : fullDef S₁ flagMin = 0)
    (hmin_S₂ : fullDef S₂ flagMin = 0)
    (hS₁_Yh : fullDef Y_h_full S₁ = 0)
    (hS₂_Yh : fullDef Y_h_full S₂ = 0)
    (hYh_max : fullDef flagMax Y_h_full = 0)
    (hinl : W.Arrow rowInl (ρ_mix Y_h_full) rowSumState)
    (hshear : W.Arrow rowShearHom rowSumState rowSumState)
    (hproj : W.Arrow rowProj rowSumState rowState)
    (hrowHom_id : W.compHom rowHom (W.idHom A) = rowHom) :
    W.Arrow rowHom (ρ_mix S₁) rowState ∧ W.Arrow rowHom (ρ_mix S₂) rowState := by
  have harrow_Yh : W.Arrow rowHom (ρ_mix Y_h_full) rowState := by
    have h1 := W.arrow_comp hinl hshear
    have h2 := W.arrow_comp h1 hproj
    rwa [hgraph] at h2
  have hret := four_D4_interval_retention_and_order fullSize ρ_mix π_bin d_bin binSize
    fullDef mixDef binDef F G hfullDef_nonneg hmixDef_nonneg hbinDef_nonneg
    hfull_len_diff hmix_len_diff hbin_len_diff hmix_D4 hbin_D4 hF_D4 hG_D4 hbin_G_D4 hbin_F_D4
    hW_le_of_mixDef_zero flagMin flagMax hdir_bin_endpoint_res
  have hle1 : W.le (ρ_mix S₁) (ρ_mix Y_h_full) :=
    (hret.2 S₁ Y_h_full hmin_S₁ hS₁_Yh hYh_max).2.2
  have hle2 : W.le (ρ_mix S₂) (ρ_mix Y_h_full) :=
    (hret.2 S₂ Y_h_full hmin_S₂ hS₂_Yh hYh_max).2.2
  refine ⟨?_, ?_⟩
  · have h := W.arrow_comp (W.arrow_of_le hle1) harrow_Yh
    rwa [hrowHom_id] at h
  · have h := W.arrow_comp (W.arrow_of_le hle2) harrow_Yh
    rwa [hrowHom_id] at h

end LimitingTwoDefectIntervalPart3

end

end IntegralMTBrauer
