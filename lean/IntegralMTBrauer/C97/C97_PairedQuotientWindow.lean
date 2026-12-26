-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import IntegralMTBrauer.C97.C97_SimultaneousWindowCost
public import IntegralMTBrauer.C97.C97_MixedTransportBounds

@[expose] public section

namespace IntegralMTBrauer

/-! ## Paired-Quotient Scale-Independent Centering, Two-Point Moment Transfer, & Window Bounds

Connects `scale_independent_centering_identity` and `two_point_law_tail_gap_le` (from
`C97_SimultaneousWindowCost`) directly to `tail_mesh_to_test_distance_diff_le` and
`busemann_length_diff_from_tail_and_windows` (from `C97_MixedTransportBounds`), enabling
`MixedTransportInputC97` and `thm_4_3_c97` to handle genuine varying scale-dependent quotient
orders `L_a, L_b ∈ [0, J_order]` and reading times `U ∈ [u, K_scale * u]` for paired quotient
differences `(aᵢ - bᵢ) / h_cap` without assuming fixed constants `L_Q1, L_Q2`! -/

open scoped BigOperators

/-- **Euclidean Norm Stability for Combined Centered Squares:**
For any `x₁, x₂, y₁, y₂, R ≥ 0`,
`|√(x₁² + x₂² + R) - √(y₁² + y₂² + R)| ≤ |x₁ - y₁| + |x₂ - y₂|`. -/
theorem abs_sqrt_add_sq_sub_le {x₁ x₂ y₁ y₂ R : ℝ}
    (hx₁ : 0 ≤ x₁) (hx₂ : 0 ≤ x₂) (hy₁ : 0 ≤ y₁) (hy₂ : 0 ≤ y₂) (hR : 0 ≤ R) :
    |Real.sqrt (x₁ ^ 2 + x₂ ^ 2 + R) - Real.sqrt (y₁ ^ 2 + y₂ ^ 2 + R)| ≤
      |x₁ - y₁| + |x₂ - y₂| := by
  have hhalf : ∀ {a₁ a₂ b₁ b₂ : ℝ}, 0 ≤ a₁ → 0 ≤ a₂ → 0 ≤ b₁ → 0 ≤ b₂ →
      Real.sqrt (a₁ ^ 2 + a₂ ^ 2 + R) ≤
        Real.sqrt (b₁ ^ 2 + b₂ ^ 2 + R) + (|a₁ - b₁| + |a₂ - b₂|) := by
    intro a₁ a₂ b₁ b₂ ha₁ ha₂ hb₁ hb₂
    have hS : Real.sqrt (b₁ ^ 2 + b₂ ^ 2 + R) ≥ 0 := Real.sqrt_nonneg _
    have hb₁_le : b₁ ≤ Real.sqrt (b₁ ^ 2 + b₂ ^ 2 + R) :=
      Real.le_sqrt_of_sq_le (by nlinarith [sq_nonneg b₂])
    have hb₂_le : b₂ ≤ Real.sqrt (b₁ ^ 2 + b₂ ^ 2 + R) :=
      Real.le_sqrt_of_sq_le (by nlinarith [sq_nonneg b₁])
    have ha₁_le : a₁ ≤ b₁ + |a₁ - b₁| := by linarith [le_abs_self (a₁ - b₁)]
    have ha₂_le : a₂ ≤ b₂ + |a₂ - b₂| := by linarith [le_abs_self (a₂ - b₂)]
    have ha₁_sq : a₁ ^ 2 ≤ (b₁ + |a₁ - b₁|) ^ 2 :=
      pow_le_pow_left₀ ha₁ ha₁_le 2
    have ha₂_sq : a₂ ^ 2 ≤ (b₂ + |a₂ - b₂|) ^ 2 :=
      pow_le_pow_left₀ ha₂ ha₂_le 2
    have hmul1 : b₁ * |a₁ - b₁| ≤ Real.sqrt (b₁ ^ 2 + b₂ ^ 2 + R) * |a₁ - b₁| :=
      mul_le_mul_of_nonneg_right hb₁_le (abs_nonneg _)
    have hmul2 : b₂ * |a₂ - b₂| ≤ Real.sqrt (b₁ ^ 2 + b₂ ^ 2 + R) * |a₂ - b₂| :=
      mul_le_mul_of_nonneg_right hb₂_le (abs_nonneg _)
    have hprod_nn : 0 ≤ |a₁ - b₁| * |a₂ - b₂| := mul_nonneg (abs_nonneg _) (abs_nonneg _)
    have hsq_b : Real.sqrt (b₁ ^ 2 + b₂ ^ 2 + R) ^ 2 = b₁ ^ 2 + b₂ ^ 2 + R :=
      Real.sq_sqrt (by positivity)
    have hsq_le : a₁ ^ 2 + a₂ ^ 2 + R ≤
        (Real.sqrt (b₁ ^ 2 + b₂ ^ 2 + R) + (|a₁ - b₁| + |a₂ - b₂|)) ^ 2 := by
      have hexp :
          (Real.sqrt (b₁ ^ 2 + b₂ ^ 2 + R) + (|a₁ - b₁| + |a₂ - b₂|)) ^ 2 =
            (b₁ ^ 2 + b₂ ^ 2 + R) +
              (|a₁ - b₁| ^ 2 + 2 * |a₁ - b₁| * |a₂ - b₂| + |a₂ - b₂| ^ 2) +
              2 * (Real.sqrt (b₁ ^ 2 + b₂ ^ 2 + R) * |a₁ - b₁| +
                Real.sqrt (b₁ ^ 2 + b₂ ^ 2 + R) * |a₂ - b₂|) := by
        calc
          (Real.sqrt (b₁ ^ 2 + b₂ ^ 2 + R) + (|a₁ - b₁| + |a₂ - b₂|)) ^ 2
              = Real.sqrt (b₁ ^ 2 + b₂ ^ 2 + R) ^ 2 +
                  (|a₁ - b₁| + |a₂ - b₂|) ^ 2 +
                  2 * Real.sqrt (b₁ ^ 2 + b₂ ^ 2 + R) * (|a₁ - b₁| + |a₂ - b₂|) := by ring
          _ = (b₁ ^ 2 + b₂ ^ 2 + R) +
                (|a₁ - b₁| ^ 2 + 2 * |a₁ - b₁| * |a₂ - b₂| + |a₂ - b₂| ^ 2) +
                2 * (Real.sqrt (b₁ ^ 2 + b₂ ^ 2 + R) * |a₁ - b₁| +
                  Real.sqrt (b₁ ^ 2 + b₂ ^ 2 + R) * |a₂ - b₂|) := by
              rw [hsq_b]; ring
      have ha_expand : (b₁ + |a₁ - b₁|) ^ 2 + (b₂ + |a₂ - b₂|) ^ 2 =
          b₁ ^ 2 + b₂ ^ 2 + |a₁ - b₁| ^ 2 + |a₂ - b₂| ^ 2 +
            2 * (b₁ * |a₁ - b₁| + b₂ * |a₂ - b₂|) := by ring
      linarith
    exact (Real.sqrt_le_left (by positivity)).mpr hsq_le
  rw [abs_le]
  constructor
  · have h := hhalf hy₁ hy₂ hx₁ hx₂
    rw [abs_sub_comm y₁ x₁, abs_sub_comm y₂ x₂] at h
    linarith
  · have h := hhalf hx₁ hx₂ hy₁ hy₂
    linarith

/-- **Mesh-Term Absorption by Reducing the Larger Squared Moment:**
If `0 ≤ A, B` and `|A - B| ≤ Δ_tau + Δ_rho` (`Δ_tau, Δ_rho ≥ 0`), then reducing the larger of
`(A, B)` by at most `Δ_rho` produces `0 ≤ A' ≤ A` and `0 ≤ B' ≤ B` with `|A' - B'| ≤ Δ_tau`,
`|√A - √A'| ≤ √Δ_rho`, and `|√B - √B'| ≤ √Δ_rho`! -/
theorem exists_adjusted_squares_le {A B Δ_tau Δ_rho : ℝ}
    (hA : 0 ≤ A) (hB : 0 ≤ B) (hτ : 0 ≤ Δ_tau) (_hρ : 0 ≤ Δ_rho)
    (hdiff : |A - B| ≤ Δ_tau + Δ_rho) :
    ∃ A' B' : ℝ,
      0 ≤ A' ∧ A' ≤ A ∧ 0 ≤ B' ∧ B' ≤ B ∧
      |A' - B'| ≤ Δ_tau ∧
      |Real.sqrt A - Real.sqrt A'| ≤ Real.sqrt Δ_rho ∧
      |Real.sqrt B - Real.sqrt B'| ≤ Real.sqrt Δ_rho := by
  have hsqrt_sub : ∀ {u v : ℝ}, 0 ≤ v → v ≤ u → Real.sqrt u - Real.sqrt v ≤ Real.sqrt (u - v) := by
    intro u v hv hvu
    have hle : Real.sqrt u ≤ Real.sqrt v + Real.sqrt (u - v) := by
      refine (Real.sqrt_le_left (by positivity)).mpr ?_
      have hsq : (Real.sqrt v + Real.sqrt (u - v)) ^ 2 =
          v + (u - v) + 2 * Real.sqrt v * Real.sqrt (u - v) := by
        rw [add_sq, Real.sq_sqrt hv, Real.sq_sqrt (by linarith)]
        ring
      have hprod : 0 ≤ 2 * Real.sqrt v * Real.sqrt (u - v) := by positivity
      linarith
    linarith
  by_cases hle : |A - B| ≤ Δ_tau
  · refine ⟨A, B, hA, le_rfl, hB, le_rfl, hle, ?_, ?_⟩ <;> simp [Real.sqrt_nonneg]
  · push Not at hle
    rcases le_total B A with hBA | hAB
    · have hgt : Δ_tau < A - B := by rwa [abs_of_nonneg (by linarith)] at hle
      have hle_sum : A - B ≤ Δ_tau + Δ_rho := by rwa [abs_of_nonneg (by linarith)] at hdiff
      refine ⟨B + Δ_tau, B, by linarith, by linarith, hB, le_rfl, ?_, ?_, ?_⟩
      · have : B + Δ_tau - B = Δ_tau := by ring
        rw [this, abs_of_nonneg hτ]
      · have hge : Real.sqrt (B + Δ_tau) ≤ Real.sqrt A := Real.sqrt_le_sqrt (by linarith)
        rw [abs_of_nonneg (by linarith)]
        exact (hsqrt_sub (by linarith) (by linarith)).trans (Real.sqrt_le_sqrt (by linarith))
      · simp [Real.sqrt_nonneg]
    · have hgt : Δ_tau < B - A := by
        have : |A - B| = B - A := by rw [abs_sub_comm, abs_of_nonneg (by linarith)]
        linarith
      have hle_sum : B - A ≤ Δ_tau + Δ_rho := by
        have : |A - B| = B - A := by rw [abs_sub_comm, abs_of_nonneg (by linarith)]
        linarith
      refine ⟨A, A + Δ_tau, hA, le_rfl, by linarith, by linarith, ?_, ?_, ?_⟩
      · have : A - (A + Δ_tau) = -Δ_tau := by ring
        rw [this, abs_neg, abs_of_nonneg hτ]
      · simp [Real.sqrt_nonneg]
      · have hge : Real.sqrt (A + Δ_tau) ≤ Real.sqrt B := Real.sqrt_le_sqrt (by linarith)
        rw [abs_of_nonneg (by linarith)]
        exact (hsqrt_sub (by linarith) (by linarith)).trans (Real.sqrt_le_sqrt (by linarith))

private lemma sum_sq_le_bound_sq {Ω : Type*} [Fintype Ω] (w Z : Ω → ℝ) {L_sup : ℝ}
    (hw : ∀ x, 0 ≤ w x) (hw_sum : ∑ x : Ω, w x = 1) (hsupp : ∀ x, -L_sup ≤ Z x ∧ Z x ≤ L_sup) :
    ∑ x : Ω, w x * (Z x) ^ 2 ≤ L_sup ^ 2 := by
  calc
    ∑ x : Ω, w x * (Z x) ^ 2
        ≤ ∑ x : Ω, w x * L_sup ^ 2 := by
          refine Finset.sum_le_sum fun x _ => ?_
          have habs : |Z x| ≤ L_sup := abs_le.mpr (hsupp x)
          have hsq : (Z x) ^ 2 ≤ L_sup ^ 2 := by
            rw [← sq_abs (Z x)]
            exact pow_le_pow_left₀ (abs_nonneg _) habs 2
          exact mul_le_mul_of_nonneg_left hsq (hw x)
    _ = (∑ x : Ω, w x) * L_sup ^ 2 := (Finset.sum_mul _ _ _).symm
    _ = L_sup ^ 2 := by rw [hw_sum, one_mul]

private lemma centered_sq_to_busemann {u D L d e C₃ : ℝ} (hu : 0 < u)
    (hd : d ^ 2 = u ^ 2 * D - 2 * u * L + e) (he0 : 0 ≤ e) (heC : e ≤ C₃ ^ 2) :
    0 ≤ L + (d ^ 2 - u ^ 2 * D) / (2 * u) ∧
    L + (d ^ 2 - u ^ 2 * D) / (2 * u) ≤ C₃ ^ 2 / (2 * u) := by
  rw [hd]
  have hrew : L + (u ^ 2 * D - 2 * u * L + e - u ^ 2 * D) / (2 * u) = e / (2 * u) := by
    field_simp [hu.ne']; ring
  rw [hrew]
  exact ⟨div_nonneg he0 (by linarith), div_le_div_of_nonneg_right heC (by linarith)⟩

private lemma window_err_transfer {α R h_cap da db ma mb ξ_out rem : ℝ}
    (hh : 0 < h_cap) (hα_pos : 0 < α) (hα_le : α ≤ 1 / h_cap) (hR_nn : 0 ≤ R)
    (hda : 0 ≤ da) (hdb : 0 ≤ db) (hma : 0 ≤ ma) (hmb : 0 ≤ mb)
    (hwa : |da - Real.sqrt (2 * ma)| ≤
      (5 * Real.sqrt 2 + 2) * (ξ_out / (2 * Real.sqrt (1 / h_cap))) + rem / 2)
    (hwb : |db - Real.sqrt (2 * mb)| ≤
      (5 * Real.sqrt 2 + 2) * (ξ_out / (2 * Real.sqrt (1 / h_cap))) + rem / 2) :
    |Real.sqrt (α * (da ^ 2 + db ^ 2) + R) - Real.sqrt (α * (2 * ma + 2 * mb) + R)| ≤
      (5 * Real.sqrt 2 + 2) * ξ_out + Real.sqrt (1 / h_cap) * rem := by
  have hsqrt_h_pos : 0 < Real.sqrt (1 / h_cap) := Real.sqrt_pos.mpr (div_pos zero_lt_one hh)
  have hD_rw : Real.sqrt (α * (da ^ 2 + db ^ 2) + R) =
      Real.sqrt ((Real.sqrt α * da) ^ 2 + (Real.sqrt α * db) ^ 2 + R) := by
    congr 1; rw [mul_pow, mul_pow, Real.sq_sqrt hα_pos.le]; ring
  have hW_rw : Real.sqrt (α * (2 * ma + 2 * mb) + R) =
      Real.sqrt ((Real.sqrt α * Real.sqrt (2 * ma)) ^ 2 +
        (Real.sqrt α * Real.sqrt (2 * mb)) ^ 2 + R) := by
    congr 1
    rw [mul_pow, mul_pow, Real.sq_sqrt hα_pos.le,
      Real.sq_sqrt (by linarith), Real.sq_sqrt (by linarith)]; ring
  rw [hD_rw, hW_rw]
  have htri := abs_sqrt_add_sq_sub_le
    (x₁ := Real.sqrt α * da) (x₂ := Real.sqrt α * db)
    (y₁ := Real.sqrt α * Real.sqrt (2 * ma)) (y₂ := Real.sqrt α * Real.sqrt (2 * mb))
    (mul_nonneg (Real.sqrt_nonneg α) hda)
    (mul_nonneg (Real.sqrt_nonneg α) hdb)
    (mul_nonneg (Real.sqrt_nonneg α) (Real.sqrt_nonneg (2 * ma)))
    (mul_nonneg (Real.sqrt_nonneg α) (Real.sqrt_nonneg (2 * mb))) hR_nn
  have hfact1 : |Real.sqrt α * da - Real.sqrt α * Real.sqrt (2 * ma)| =
      Real.sqrt α * |da - Real.sqrt (2 * ma)| := by
    rw [← mul_sub, abs_mul, abs_of_nonneg (Real.sqrt_nonneg α)]
  have hfact2 : |Real.sqrt α * db - Real.sqrt α * Real.sqrt (2 * mb)| =
      Real.sqrt α * |db - Real.sqrt (2 * mb)| := by
    rw [← mul_sub, abs_mul, abs_of_nonneg (Real.sqrt_nonneg α)]
  have hsqrt_α_le : Real.sqrt α ≤ Real.sqrt (1 / h_cap) := Real.sqrt_le_sqrt hα_le
  have hsum_err : |da - Real.sqrt (2 * ma)| + |db - Real.sqrt (2 * mb)| ≤
      2 * ((5 * Real.sqrt 2 + 2) * (ξ_out / (2 * Real.sqrt (1 / h_cap)))) + rem := by
    linarith
  have hcancel : Real.sqrt (1 / h_cap) *
      (2 * ((5 * Real.sqrt 2 + 2) * (ξ_out / (2 * Real.sqrt (1 / h_cap)))) + rem) =
      (5 * Real.sqrt 2 + 2) * ξ_out + Real.sqrt (1 / h_cap) * rem := by
    field_simp [hsqrt_h_pos.ne']
  calc
    |Real.sqrt ((Real.sqrt α * da) ^ 2 + (Real.sqrt α * db) ^ 2 + R) -
      Real.sqrt ((Real.sqrt α * Real.sqrt (2 * ma)) ^ 2 +
        (Real.sqrt α * Real.sqrt (2 * mb)) ^ 2 + R)|
        ≤ Real.sqrt α * (|da - Real.sqrt (2 * ma)| + |db - Real.sqrt (2 * mb)|) := by
          rw [hfact1, hfact2] at htri; linarith
    _ ≤ Real.sqrt (1 / h_cap) *
          (2 * ((5 * Real.sqrt 2 + 2) * (ξ_out / (2 * Real.sqrt (1 / h_cap)))) + rem) :=
          mul_le_mul hsqrt_α_le hsum_err (add_nonneg (abs_nonneg _) (abs_nonneg _))
            hsqrt_h_pos.le
    _ = (5 * Real.sqrt 2 + 2) * ξ_out + Real.sqrt (1 / h_cap) * rem := hcancel

/-- **End-to-End Paired-Quotient Scale-Independent Centering & Two-Point Moment Transfer:**
Combines two varying-order quotient comparisons (`a` with order `L_a ∈ [0, J_order]`, `b` with
order `L_b ∈ [0, J_order]`, common reading scale `U ∈ [u, K_scale * u]`, cap width `h_cap > 0`)
by chaining:
1. `tail_mesh_to_test_distance_diff_le` on each component's ordinary `8 * q_star * τ` mesh bound;
2. `scale_independent_centering_identity` (cancelling `L_a, L_b` into scale-independent `D`);
3. `abs_sqrt_add_sq_sub_le` (transferring window errors without losing factors of `u` or `U`);
4. `exists_adjusted_squares_le` (absorbing `(48 * L_sup / h_cap) * ρ` into the vanishing remainder);
5. `two_point_law_tail_gap_le` (constructing explicit two-point laws on `[-L', L']` with exact
   tail gap `≤ 8 * q' * τ` for `q' = 12 * L_sup * q_star / h_cap`);
6. `busemann_length_diff_from_tail_and_windows`! -/
theorem paired_quotient_length_diff_le
    {Ω₁a Ω₂a Ω₁b Ω₂b : Type*} [Fintype Ω₁a] [Fintype Ω₂a] [Fintype Ω₁b] [Fintype Ω₂b]
    (w₁a Z₁a : Ω₁a → ℝ) (w₂a Z₂a : Ω₂a → ℝ)
    (w₁b Z₁b : Ω₁b → ℝ) (w₂b Z₂b : Ω₂b → ℝ)
    {h_cap u U K_scale J_order M_len A_err L_sup q_star τ ρ ξ_out rem : ℝ}
    {L_a L_b a₁ a₂ b₁ b₂ d₁a d₂a d₁b d₂b e₁a e₂a e₁b e₂b : ℝ}
    (hh : 0 < h_cap) (hu : 1 ≤ u) (hU : u ≤ U) (hUK : U / u ≤ K_scale)
    (hJ : 0 ≤ J_order) (hM : 0 ≤ M_len) (hA : 0 ≤ A_err)
    (hL : 0 ≤ L_sup) (hq : 0 ≤ q_star) (hτ : 0 ≤ τ) (hρ : 0 ≤ ρ)
    (_hξ_out : 0 < ξ_out) (_hrem_nn : 0 ≤ rem)
    (hLa : 0 ≤ L_a ∧ L_a ≤ J_order) (hLb : 0 ≤ L_b ∧ L_b ≤ J_order)
    (ha₁ : |a₁| ≤ M_len) (ha₂ : |a₂| ≤ M_len) (hb₁ : |b₁| ≤ M_len) (hb₂ : |b₂| ≤ M_len)
    (hd₁a_nn : 0 ≤ d₁a) (hd₂a_nn : 0 ≤ d₂a) (hd₁b_nn : 0 ≤ d₁b) (hd₂b_nn : 0 ≤ d₂b)
    (he₁a : 0 ≤ e₁a ∧ e₁a ≤ A_err ^ 2) (he₂a : 0 ≤ e₂a ∧ e₂a ≤ A_err ^ 2)
    (he₁b : 0 ≤ e₁b ∧ e₁b ≤ A_err ^ 2) (he₂b : 0 ≤ e₂b ∧ e₂b ≤ A_err ^ 2)
    (hd₁a : d₁a ^ 2 = U ^ 2 * L_a - 2 * U * a₁ + e₁a)
    (hd₂a : d₂a ^ 2 = U ^ 2 * L_a - 2 * U * a₂ + e₂a)
    (hd₁b : d₁b ^ 2 = U ^ 2 * L_b - 2 * U * b₁ + e₁b)
    (hd₂b : d₂b ^ 2 = U ^ 2 * L_b - 2 * U * b₂ + e₂b)
    (hw₁a : ∀ x, 0 ≤ w₁a x) (hw₁a_sum : ∑ x : Ω₁a, w₁a x = 1)
    (hw₂a : ∀ x, 0 ≤ w₂a x) (hw₂a_sum : ∑ x : Ω₂a, w₂a x = 1)
    (hw₁b : ∀ x, 0 ≤ w₁b x) (hw₁b_sum : ∑ x : Ω₁b, w₁b x = 1)
    (hw₂b : ∀ x, 0 ≤ w₂b x) (hw₂b_sum : ∑ x : Ω₂b, w₂b x = 1)
    (hsupp₁a : ∀ x, -L_sup ≤ Z₁a x ∧ Z₁a x ≤ L_sup)
    (hsupp₂a : ∀ x, -L_sup ≤ Z₂a x ∧ Z₂a x ≤ L_sup)
    (hsupp₁b : ∀ x, -L_sup ≤ Z₁b x ∧ Z₁b x ≤ L_sup)
    (hsupp₂b : ∀ x, -L_sup ≤ Z₂b x ∧ Z₂b x ≤ L_sup)
    (hmesh_a : ∀ t : ℝ, -L_sup ≤ t → t ≤ L_sup →
      ∃ t₀ : ℝ, |t - t₀| ≤ ρ ∧
        |(∑ x : Ω₁a, w₁a x * max (Z₁a x - t₀) 0) -
          (∑ x : Ω₂a, w₂a x * max (Z₂a x - t₀) 0)| ≤ 8 * q_star * τ)
    (hmesh_b : ∀ t : ℝ, -L_sup ≤ t → t ≤ L_sup →
      ∃ t₀ : ℝ, |t - t₀| ≤ ρ ∧
        |(∑ x : Ω₁b, w₁b x * max (Z₁b x - t₀) 0) -
          (∑ x : Ω₂b, w₂b x * max (Z₂b x - t₀) 0)| ≤ 8 * q_star * τ)
    (hwin₁a : |d₁a - Real.sqrt (2 * ∑ x : Ω₁a, w₁a x * (Z₁a x) ^ 2)| ≤
      (5 * Real.sqrt 2 + 2) * (ξ_out / (2 * Real.sqrt (1 / h_cap))) + rem / 2)
    (hwin₂a : |d₂a - Real.sqrt (2 * ∑ x : Ω₂a, w₂a x * (Z₂a x) ^ 2)| ≤
      (5 * Real.sqrt 2 + 2) * (ξ_out / (2 * Real.sqrt (1 / h_cap))) + rem / 2)
    (hwin₁b : |d₁b - Real.sqrt (2 * ∑ x : Ω₁b, w₁b x * (Z₁b x) ^ 2)| ≤
      (5 * Real.sqrt 2 + 2) * (ξ_out / (2 * Real.sqrt (1 / h_cap))) + rem / 2)
    (hwin₂b : |d₂b - Real.sqrt (2 * ∑ x : Ω₂b, w₂b x * (Z₂b x) ^ 2)| ≤
      (5 * Real.sqrt 2 + 2) * (ξ_out / (2 * Real.sqrt (1 / h_cap))) + rem / 2) :
    let C₃ := max (2 * M_len / h_cap) (A_err * Real.sqrt (2 / h_cap))
    let D := 1 + (2 * K_scale * J_order + 4 * M_len) / h_cap
    let L' := max 1 (Real.sqrt ((4 / h_cap) * L_sup ^ 2 + u ^ 2 * D + 4 * u * M_len / h_cap))
    let q' := 12 * L_sup * q_star / h_cap
    |(a₁ - b₁) / h_cap - (a₂ - b₂) / h_cap| ≤
      C₃ ^ 2 / (2 * u) +
        (C₃ + Real.sqrt D) *
          (2 * (5 * Real.sqrt 2 + 2) * ξ_out +
            Real.sqrt (12 * L' * (8 * q' * τ)) +
            (2 * Real.sqrt (1 / h_cap) * rem + 2 * Real.sqrt (48 * L_sup * ρ / h_cap))) := by
  intro C₃ D L' q'
  have hu_pos : 0 < u := lt_of_lt_of_le zero_lt_one hu
  have hU_pos : 0 < U := lt_of_lt_of_le hu_pos hU
  have hα_pos : 0 < u / (h_cap * U) := div_pos hu_pos (mul_pos hh hU_pos)
  have hα_le : u / (h_cap * U) ≤ 1 / h_cap := by
    rw [div_le_div_iff₀ (mul_pos hh hU_pos) hh]
    have := mul_le_mul_of_nonneg_left hU hh.le
    linarith
  have hC₃_nn : 0 ≤ C₃ := le_trans (div_nonneg (by linarith) hh.le) (le_max_left _ _)
  have hK_nn : 0 ≤ K_scale := le_trans (div_nonneg hU_pos.le hu_pos.le) hUK
  have hD_nn : 0 ≤ D := by
    dsimp [D]
    have : 0 ≤ (2 * K_scale * J_order + 4 * M_len) / h_cap := by positivity
    linarith
  -- Step 1: Apply `scale_independent_centering_identity` to cancel `L_a` and `L_b`
  set α : ℝ := u / (h_cap * U)
  set R : ℝ := u ^ 2 * D - α * U ^ 2 * (L_a + L_b) + 2 * u * (b₁ + b₂) / h_cap
  set D₁ : ℝ := Real.sqrt (α * (d₁a ^ 2 + d₂b ^ 2) + R)
  set D₂ : ℝ := Real.sqrt (α * (d₂a ^ 2 + d₁b ^ 2) + R)
  have hcent := scale_independent_centering_identity hh hu hU hUK hM hJ hA hLa hLb
    ha₁ ha₂ hb₁ hb₂ he₁a he₂a he₁b he₂b hd₁a hd₂a hd₁b hd₂b
    (le_rfl : 1 + (2 * K_scale * J_order + 4 * M_len) / h_cap ≤ D)
    (le_max_left _ _ : 2 * M_len / h_cap ≤ C₃)
    (le_max_right _ _ : A_err * Real.sqrt (2 / h_cap) ≤ C₃)
  rcases hcent with ⟨hR_nn, hD₁_sq, hD₂_sq, he1_nn, he1_le, he2_nn, he2_le, hD₁_le, hD₂_le⟩
  -- Step 2: Second-moment bounds on both components via `tail_mesh_to_test_distance_diff_le`
  set m₁a : ℝ := ∑ x : Ω₁a, w₁a x * (Z₁a x) ^ 2
  set m₂a : ℝ := ∑ x : Ω₂a, w₂a x * (Z₂a x) ^ 2
  set m₁b : ℝ := ∑ x : Ω₁b, w₁b x * (Z₁b x) ^ 2
  set m₂b : ℝ := ∑ x : Ω₂b, w₂b x * (Z₂b x) ^ 2
  have hm₁a_nn : 0 ≤ m₁a := Finset.sum_nonneg fun x _ => mul_nonneg (hw₁a x) (sq_nonneg _)
  have hm₂a_nn : 0 ≤ m₂a := Finset.sum_nonneg fun x _ => mul_nonneg (hw₂a x) (sq_nonneg _)
  have hm₁b_nn : 0 ≤ m₁b := Finset.sum_nonneg fun x _ => mul_nonneg (hw₁b x) (sq_nonneg _)
  have hm₂b_nn : 0 ≤ m₂b := Finset.sum_nonneg fun x _ => mul_nonneg (hw₂b x) (sq_nonneg _)
  have hm_a := (tail_mesh_to_test_distance_diff_le w₁a Z₁a w₂a Z₂a hL (by positivity) hρ
    hw₁a hw₁a_sum hw₂a hw₂a_sum hsupp₁a hsupp₂a hmesh_a).1
  have hm_b := (tail_mesh_to_test_distance_diff_le w₁b Z₁b w₂b Z₂b hL (by positivity) hρ
    hw₁b hw₁b_sum hw₂b hw₂b_sum hsupp₁b hsupp₂b hmesh_b).1
  -- Step 3: Combined test squared distances `W₁_sq, W₂_sq` and their difference
  set W₁_sq : ℝ := α * (2 * m₁a + 2 * m₂b) + R
  set W₂_sq : ℝ := α * (2 * m₂a + 2 * m₁b) + R
  have hW₁_nn : 0 ≤ W₁_sq := add_nonneg (mul_nonneg hα_pos.le (by linarith)) hR_nn
  have hW₂_nn : 0 ≤ W₂_sq := add_nonneg (mul_nonneg hα_pos.le (by linarith)) hR_nn
  have hW_diff : |W₁_sq - W₂_sq| ≤
      (192 * L_sup * q_star / h_cap) * τ + (48 * L_sup * ρ / h_cap) := by
    have hsub : W₁_sq - W₂_sq = 2 * α * ((m₁a - m₂a) - (m₁b - m₂b)) := by
      dsimp [W₁_sq, W₂_sq]; ring
    rw [hsub, abs_mul, abs_of_nonneg (by positivity : 0 ≤ 2 * α)]
    have htri : |(m₁a - m₂a) - (m₁b - m₂b)| ≤ |m₁a - m₂a| + |m₁b - m₂b| := abs_sub _ _
    have h2α : 2 * α ≤ 2 / h_cap := by
      have h1 := mul_le_mul_of_nonneg_left hα_le (by norm_num : (0 : ℝ) ≤ 2)
      have h2 : 2 * (1 / h_cap) = 2 / h_cap := by ring
      linarith
    calc
      2 * α * |(m₁a - m₂a) - (m₁b - m₂b)|
          ≤ (2 / h_cap) * (6 * L_sup * (8 * q_star * τ + 2 * ρ) +
              6 * L_sup * (8 * q_star * τ + 2 * ρ)) :=
            mul_le_mul h2α (by linarith) (abs_nonneg _) (by positivity)
      _ = (192 * L_sup * q_star / h_cap) * τ + (48 * L_sup * ρ / h_cap) := by ring
  -- Step 4: Absorb `(48 * L_sup * ρ / h_cap)` via `exists_adjusted_squares_le`
  obtain ⟨A', B', hA'_nn, hA'_le, hB'_nn, hB'_le, hAB'_diff, hA'_sqrt, hB'_sqrt⟩ :=
    exists_adjusted_squares_le hW₁_nn hW₂_nn (by positivity) (by positivity) hW_diff
  -- Step 5: Bound `A', B' ≤ 2 * (L')^2` independently of `m, L_a, L_b, U`
  have hR_ub : R ≤ u ^ 2 * D + 4 * u * M_len / h_cap := by
    have hL_nn : 0 ≤ α * U ^ 2 * (L_a + L_b) :=
      mul_nonneg (mul_nonneg hα_pos.le (sq_nonneg U)) (by linarith [hLa.1, hLb.1])
    have hb_ub : b₁ + b₂ ≤ 2 * M_len := by
      linarith [(abs_le.mp hb₁).2, (abs_le.mp hb₂).2]
    have h2u : 2 * u * (b₁ + b₂) / h_cap ≤ 4 * u * M_len / h_cap := by
      have hnum : 2 * u * (b₁ + b₂) ≤ 4 * u * M_len := by
        have := mul_le_mul_of_nonneg_left hb_ub (by linarith : 0 ≤ 2 * u)
        linarith
      exact div_le_div_of_nonneg_right hnum hh.le
    dsimp [R]
    linarith
  have hW_ub : ∀ {ma mb : ℝ}, ma ≤ L_sup ^ 2 → mb ≤ L_sup ^ 2 → 0 ≤ ma → 0 ≤ mb →
      α * (2 * ma + 2 * mb) + R ≤ 2 * L' ^ 2 := by
    intro ma mb hma hmb hma0 hmb0
    have h1 : α * (2 * ma + 2 * mb) ≤ (4 / h_cap) * L_sup ^ 2 := by
      calc
        α * (2 * ma + 2 * mb) ≤ (1 / h_cap) * (4 * L_sup ^ 2) :=
          mul_le_mul hα_le (by linarith) (by linarith) (by positivity)
        _ = (4 / h_cap) * L_sup ^ 2 := by ring
    have hL'_sq : (4 / h_cap) * L_sup ^ 2 + u ^ 2 * D + 4 * u * M_len / h_cap ≤ L' ^ 2 := by
      have hrad_nn : 0 ≤ (4 / h_cap) * L_sup ^ 2 + u ^ 2 * D + 4 * u * M_len / h_cap := by
        positivity
      have hle_L' : Real.sqrt ((4 / h_cap) * L_sup ^ 2 + u ^ 2 * D + 4 * u * M_len / h_cap) ≤ L' :=
        le_max_right _ _
      have hsq := pow_le_pow_left₀ (Real.sqrt_nonneg _) hle_L' 2
      rwa [Real.sq_sqrt hrad_nn] at hsq
    have hL'2_nn : 0 ≤ L' ^ 2 := sq_nonneg L'
    linarith
  have hm₁a_le : m₁a ≤ L_sup ^ 2 := sum_sq_le_bound_sq w₁a Z₁a hw₁a hw₁a_sum hsupp₁a
  have hm₂a_le : m₂a ≤ L_sup ^ 2 := sum_sq_le_bound_sq w₂a Z₂a hw₂a hw₂a_sum hsupp₂a
  have hm₁b_le : m₁b ≤ L_sup ^ 2 := sum_sq_le_bound_sq w₁b Z₁b hw₁b hw₁b_sum hsupp₁b
  have hm₂b_le : m₂b ≤ L_sup ^ 2 := sum_sq_le_bound_sq w₂b Z₂b hw₂b hw₂b_sum hsupp₂b
  have hA'_le_2L2 : Real.sqrt A' ^ 2 ≤ 2 * L' ^ 2 := by
    rw [Real.sq_sqrt hA'_nn]
    exact hA'_le.trans (hW_ub hm₁a_le hm₂b_le hm₁a_nn hm₂b_nn)
  have hB'_le_2L2 : Real.sqrt B' ^ 2 ≤ 2 * L' ^ 2 := by
    rw [Real.sq_sqrt hB'_nn]
    exact hB'_le.trans (hW_ub hm₂a_le hm₁b_le hm₂a_nn hm₁b_nn)
  -- Step 6: Construct explicit two-point laws via `two_point_law_tail_gap_le`!
  have hL'_ge1 : 1 ≤ L' := le_max_left _ _
  have h2pt := two_point_law_tail_gap_le hL'_ge1 hA'_le_2L2 hB'_le_2L2
  rcases h2pt with ⟨htw₁_nn, htw₁_sum, htw₂_nn, htw₂_sum, htZ_supp, htm₁, htm₂, httail⟩
  -- Step 7: Transfer window errors `|D₁ - √A'|` and `|D₂ - √B'|` using `window_err_transfer`
  have hD₁_W₁ : |D₁ - Real.sqrt W₁_sq| ≤
      (5 * Real.sqrt 2 + 2) * ξ_out + Real.sqrt (1 / h_cap) * rem :=
    window_err_transfer hh hα_pos hα_le hR_nn hd₁a_nn hd₂b_nn hm₁a_nn hm₂b_nn hwin₁a hwin₂b
  have hD₂_W₂ : |D₂ - Real.sqrt W₂_sq| ≤
      (5 * Real.sqrt 2 + 2) * ξ_out + Real.sqrt (1 / h_cap) * rem :=
    window_err_transfer hh hα_pos hα_le hR_nn hd₂a_nn hd₁b_nn hm₂a_nn hm₁b_nn hwin₂a hwin₁b
  have hwin1_final :
      |D₁ - Real.sqrt (2 * ∑ i : Fin 2,
          (![Real.sqrt A' ^ 2 / (2 * L' ^ 2), 1 - Real.sqrt A' ^ 2 / (2 * L' ^ 2)] i) *
          (![L', 0] i) ^ 2)| ≤
        (5 * Real.sqrt 2 + 2) * ξ_out +
          (Real.sqrt (1 / h_cap) * rem + Real.sqrt (48 * L_sup * ρ / h_cap)) := by
    rw [htm₁, Real.sqrt_sq (Real.sqrt_nonneg A')]
    have htri := abs_sub_le D₁ (Real.sqrt W₁_sq) (Real.sqrt A')
    linarith
  have hwin2_final :
      |D₂ - Real.sqrt (2 * ∑ i : Fin 2,
          (![Real.sqrt B' ^ 2 / (2 * L' ^ 2), 1 - Real.sqrt B' ^ 2 / (2 * L' ^ 2)] i) *
          (![L', 0] i) ^ 2)| ≤
        (5 * Real.sqrt 2 + 2) * ξ_out +
          (Real.sqrt (1 / h_cap) * rem + Real.sqrt (48 * L_sup * ρ / h_cap)) := by
    rw [htm₂, Real.sqrt_sq (Real.sqrt_nonneg B')]
    have htri := abs_sub_le D₂ (Real.sqrt W₂_sq) (Real.sqrt B')
    linarith
  -- Step 8: Feed exact `8 * q' * τ` two-point tail gap straight into `busemann_length_diff_from_tail_and_windows`!
  have hmesh_2pt : ∀ t : ℝ, -L' ≤ t → t ≤ L' →
      ∃ t₀ : ℝ, |t - t₀| ≤ 0 ∧
        |(∑ i : Fin 2, (![Real.sqrt A' ^ 2 / (2 * L' ^ 2), 1 - Real.sqrt A' ^ 2 / (2 * L' ^ 2)] i) *
            max (![L', 0] i - t₀) 0) -
         (∑ i : Fin 2, (![Real.sqrt B' ^ 2 / (2 * L' ^ 2), 1 - Real.sqrt B' ^ 2 / (2 * L' ^ 2)] i) *
            max (![L', 0] i - t₀) 0)| ≤ 8 * q' * τ := by
    intro t ht_lo ht_hi
    refine ⟨t, by simp, ?_⟩
    have ht1 := httail t ht_lo ht_hi
    have hdiv_le : |Real.sqrt A' ^ 2 - Real.sqrt B' ^ 2| / (2 * L') ≤ 8 * q' * τ := by
      rw [Real.sq_sqrt hA'_nn, Real.sq_sqrt hB'_nn]
      have h1 : |A' - B'| / (2 * L') ≤ |A' - B'| / 2 :=
        div_le_div_of_nonneg_left (abs_nonneg _) (by norm_num) (by linarith)
      have h2 : |A' - B'| / 2 ≤ ((192 * L_sup * q_star / h_cap) * τ) / 2 :=
        div_le_div_of_nonneg_right hAB'_diff (by norm_num)
      have h3 : ((192 * L_sup * q_star / h_cap) * τ) / 2 = 8 * q' * τ := by
        dsimp [q']; ring
      linarith
    exact ht1.trans hdiv_le
  obtain ⟨hB₁_lo, hB₁_hi⟩ := centered_sq_to_busemann hu_pos hD₁_sq he1_nn he1_le
  obtain ⟨hB₂_lo, hB₂_hi⟩ := centered_sq_to_busemann hu_pos hD₂_sq he2_nn he2_le
  have hres := busemann_length_diff_from_tail_and_windows
    ![Real.sqrt A' ^ 2 / (2 * L' ^ 2), 1 - Real.sqrt A' ^ 2 / (2 * L' ^ 2)] ![L', 0]
    ![Real.sqrt B' ^ 2 / (2 * L' ^ 2), 1 - Real.sqrt B' ^ 2 / (2 * L' ^ 2)] ![L', 0]
    (L₁ := (a₁ - b₁) / h_cap) (L₂ := (a₂ - b₂) / h_cap)
    (d₁ := D₁) (d₂ := D₂) (L_Q := D) (C₃ := C₃) (u := u)
    (L := L') (q_star := q') (τ := τ) (ρ := 0) (ξ := ξ_out)
    (η_err := Real.sqrt (1 / h_cap) * rem + Real.sqrt (48 * L_sup * ρ / h_cap))
    hC₃_nn hu (by linarith : 0 ≤ L') (by positivity : 0 ≤ q') hτ le_rfl
    htw₁_nn htw₁_sum htw₂_nn htw₂_sum htZ_supp htZ_supp hmesh_2pt
    hwin1_final hwin2_final (Real.sqrt_nonneg _) (Real.sqrt_nonneg _) hD₁_le hD₂_le
    hB₁_lo hB₁_hi hB₂_lo hB₂_hi
  have hsimp :
      C₃ ^ 2 / (2 * u) + (C₃ + Real.sqrt D) *
        (2 * ((5 * Real.sqrt 2 + 2) * ξ_out +
            (Real.sqrt (1 / h_cap) * rem + Real.sqrt (48 * L_sup * ρ / h_cap))) +
          Real.sqrt (12 * L' * (8 * q' * τ + 2 * 0))) =
      C₃ ^ 2 / (2 * u) + (C₃ + Real.sqrt D) *
        (2 * (5 * Real.sqrt 2 + 2) * ξ_out +
          Real.sqrt (12 * L' * (8 * q' * τ)) +
          (2 * Real.sqrt (1 / h_cap) * rem + 2 * Real.sqrt (48 * L_sup * ρ / h_cap))) := by
    simp only [mul_zero, add_zero]; ring
  exact hres.trans_eq hsimp

end IntegralMTBrauer
