-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import IntegralMTBrauer.Defs.C97Interfaces
public import IntegralMTBrauer.C97.C97_TorusQuotient
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic

@[expose] public section

namespace IntegralMTBrauer

/-! ## C97 Bridge (Sections 4.2–4.3 — Concrete Mixed-Register, Markov, Moment & Busemann Estimates)

Proves six self-contained analytical and algebraic estimates directly from `v1` Sections 4.2–4.3:
1. `mixed_carry_scalar` & `mixed_carry_matrix` (`v1` lines 1091–1095): exact modular
   quotient-remainder carry decomposition for an integer linear action `g` on `x + M * z mod (M * ℓ)`.
2. `shannonH_carry_error_le_of_le` (`v1` lines 1065–1079): exact Shannon entropy bound for a carry
   error `E : Ω → Option (Fin M)` including BOTH the no-error branch `p = 0` (`shannonH E = 0`)
   and monotonicity up to any bound `p ≤ p_ub ≤ 1 / 2`:
   `shannonH E ≤ p_ub * (1 + Real.log (1 / p_ub) + Real.log M)`,
   plus `condH_shifted_register_le` bounding BOTH conditional entropies of `(x, z + E)` vs `(x, z)`
   by `shannonH E`.
3. `two_step_markov_failure_prob_le` (`v1` lines 1731–1748): derives the two-packet failure
   probability bound directly from TWO applications of Markov's inequality + union over both
   packets and any finite test list `ℱ`!
4. `two_packet_failure_prob_seq_eventually_le_half` (`v1` lines 1754–1768): tail-only sequence
   version (for any diverging scale sequence `kSeq m → ∞` and tail mass lower bound
   `kSeq m ^ (-1/2 + ε) ≤ δSeq m`), proving the post-`B'→∞` failure bound drops `≤ 1 / 2`.
5. `second_moment_eq_tail_integral` & `tail_mesh_to_test_distance_diff_le` (`v1` lines 1818–1836):
   proves the exact tail-integral second-moment identity
   `𝔼[Z^2] = L^2 - 2 * L * C(-L) + 2 * ∫_{-L}^L C(t) dt` for any finitely supported law on `[-L, L]`,
   1-Lipschitz mesh transfer `E = 8 * q_* * τ + 2 * ρ`, and `|√(2 𝔼[Z₁^2]) - √(2 𝔼[Z₂^2])| ≤ √(12 * L * E)`.
6. `busemann_length_comparison` & `busemann_length_diff_from_tail_and_windows` (`v1` lines 1838–1854):
   applies the stronger centered Busemann bound `C₃^2 / (2 * u) + (C₃ + √L_Q) * |d₁ - d₂|` directly
   to the actual common-sample distances `(d₁, d₂)` combined with the `√(12 * L * E)` tail-moment
   bound and the two middle-window errors `(5 * √2 + 2) * ξ` (without any existential `happrox`!). -/

/-! ### 1. Exact Mixed-Register Carry Decomposition (`v1` lines 1091–1095) -/

/-- Exact scalar modular carry identity for `M, ℓ > 0` and any integers `A, B`. -/
theorem mixed_carry_scalar (A B : ℤ) {M ℓ : ℕ} (hM : 0 < M) (hℓ : 0 < ℓ) :
    (A + (M : ℤ) * B) % ((M * ℓ : ℕ) : ℤ) =
      A % (M : ℤ) + (M : ℤ) * ((B + A / (M : ℤ)) % (ℓ : ℤ)) := by
  have hM_pos : (0 : ℤ) < (M : ℤ) := Nat.cast_pos.mpr hM
  have hℓ_pos : (0 : ℤ) < (ℓ : ℤ) := Nat.cast_pos.mpr hℓ
  have hA : A = A % (M : ℤ) + (M : ℤ) * (A / (M : ℤ)) := by
    have := Int.emod_add_mul_ediv A (M : ℤ); linarith
  have hB : B + A / (M : ℤ) =
      (B + A / (M : ℤ)) % (ℓ : ℤ) + (ℓ : ℤ) * ((B + A / (M : ℤ)) / (ℓ : ℤ)) := by
    have := Int.emod_add_mul_ediv (B + A / (M : ℤ)) (ℓ : ℤ); linarith
  have hdecomp : A + (M : ℤ) * B =
      (A % (M : ℤ) + (M : ℤ) * ((B + A / (M : ℤ)) % (ℓ : ℤ))) +
      ((M * ℓ : ℕ) : ℤ) * ((B + A / (M : ℤ)) / (ℓ : ℤ)) := by
    push_cast
    linear_combination hA + (M : ℤ) * hB
  rw [hdecomp, Int.add_mul_emod_self_left]
  have h1 : 0 ≤ A % (M : ℤ) := Int.emod_nonneg A hM_pos.ne'
  have h2 : A % (M : ℤ) < (M : ℤ) := Int.emod_lt_of_pos A hM_pos
  have h3 : 0 ≤ (B + A / (M : ℤ)) % (ℓ : ℤ) := Int.emod_nonneg _ hℓ_pos.ne'
  have h4 : (B + A / (M : ℤ)) % (ℓ : ℤ) < (ℓ : ℤ) := Int.emod_lt_of_pos _ hℓ_pos
  have hnn : 0 ≤ A % (M : ℤ) + (M : ℤ) * ((B + A / (M : ℤ)) % (ℓ : ℤ)) := by nlinarith
  have hlt : A % (M : ℤ) + (M : ℤ) * ((B + A / (M : ℤ)) % (ℓ : ℤ)) < ((M * ℓ : ℕ) : ℤ) := by
    push_cast
    have h4' : (B + A / (M : ℤ)) % (ℓ : ℤ) ≤ (ℓ : ℤ) - 1 := by omega
    nlinarith
  exact Int.emod_eq_of_lt hnn hlt

/-- Exact matrix mixed-register carry decomposition (`v1` lines 1091–1095). -/
theorem mixed_carry_matrix {m M ℓ : ℕ} (hM : 0 < M) (hℓ : 0 < ℓ)
    (g : Fin m → Fin m → ℤ) (x z : Fin m → ℤ) (i : Fin m) :
    (∑ k : Fin m, g i k * (x k + (M : ℤ) * z k)) % ((M * ℓ : ℕ) : ℤ) =
      (∑ k : Fin m, g i k * x k) % (M : ℤ) +
        (M : ℤ) * (((∑ k : Fin m, g i k * z k) +
          (∑ k : Fin m, g i k * x k) / (M : ℤ)) % (ℓ : ℤ)) := by
  have hsum :
      (∑ k : Fin m, g i k * (x k + (M : ℤ) * z k)) =
        (∑ k : Fin m, g i k * x k) + (M : ℤ) * (∑ k : Fin m, g i k * z k) := by
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun k _ => ?_
    ring
  rw [hsum]
  exact mixed_carry_scalar _ _ hM hℓ

/-! ### 2. Carry-Error Entropy (Including `p = 0`, Upper-Bound Monotonicity & Shifted-Register `condH`) -/

private lemma neg_one_sub_mul_log_le {p : ℝ} (hp1 : p < 1) :
    -((1 - p) * Real.log (1 - p)) ≤ p := by
  have h1p : 0 < 1 - p := sub_pos.mpr hp1
  have hlog : Real.log (1 / (1 - p)) ≤ 1 / (1 - p) - 1 :=
    Real.log_le_sub_one_of_pos (div_pos one_pos h1p)
  have hmul : (1 - p) * Real.log (1 / (1 - p)) ≤ (1 - p) * (1 / (1 - p) - 1) :=
    mul_le_mul_of_nonneg_left hlog h1p.le
  have hlhs : (1 - p) * Real.log (1 / (1 - p)) = -((1 - p) * Real.log (1 - p)) := by
    rw [one_div, Real.log_inv]; ring
  have hrhs : (1 - p) * (1 / (1 - p) - 1) = p := by field_simp; ring
  linarith

private lemma neg_sum_mul_log_le_of_sum_eq {M : ℕ} (hM : 0 < M) (w : Fin M → ℝ) (p : ℝ)
    (hw_nn : ∀ e, 0 ≤ w e) (hsum : ∑ e : Fin M, w e = p) (hp : 0 < p) :
    -(∑ e : Fin M, w e * Real.log (w e)) ≤ p * Real.log (1 / p) + p * Real.log (M : ℝ) := by
  have hM_pos : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr hM
  have hterm : ∀ e : Fin M,
      -(w e * Real.log (w e)) - w e * Real.log (1 / p) - w e * Real.log (M : ℝ) ≤
        p / (M : ℝ) - w e := by
    intro e
    rcases eq_or_lt_of_le (hw_nn e) with h0 | hpos
    · rw [← h0]; simp only [zero_mul, sub_zero, neg_zero]
      exact div_nonneg hp.le hM_pos.le
    · have harg : 0 < p / ((M : ℝ) * w e) := div_pos hp (mul_pos hM_pos hpos)
      have hlog := Real.log_le_sub_one_of_pos harg
      have hmul := mul_le_mul_of_nonneg_left hlog hpos.le
      have hlhs : w e * Real.log (p / ((M : ℝ) * w e)) =
          -(w e * Real.log (w e)) - w e * Real.log (1 / p) - w e * Real.log (M : ℝ) := by
        rw [Real.log_div hp.ne' (mul_pos hM_pos hpos).ne',
          Real.log_mul hM_pos.ne' hpos.ne', one_div, Real.log_inv]
        ring
      have hrhs : w e * (p / ((M : ℝ) * w e) - 1) = p / (M : ℝ) - w e := by field_simp
      linarith
  have htot := Finset.sum_le_sum (fun e (_ : e ∈ Finset.univ) => hterm e)
  have hrhs_sum : ∑ e : Fin M, (p / (M : ℝ) - w e) = 0 := by
    rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul, hsum]
    field_simp; ring
  have hlhs_sum :
      ∑ e : Fin M, (-(w e * Real.log (w e)) - w e * Real.log (1 / p) - w e * Real.log (M : ℝ)) =
        -(∑ e : Fin M, w e * Real.log (w e)) - p * Real.log (1 / p) - p * Real.log (M : ℝ) := by
    rw [Finset.sum_sub_distrib, Finset.sum_sub_distrib, Finset.sum_neg_distrib,
      ← Finset.sum_mul, ← Finset.sum_mul, hsum]
  linarith

/-- Monotonicity of `p ↦ p * (1 + log (1 / p) + log M)` on `(0, 1]` for `M ≥ 1`:
for `0 < p ≤ q ≤ 1`, `p * (1 + log (1 / p) + log M) ≤ q * (1 + log (1 / q) + log M)`. -/
theorem carry_entropy_bound_mono {M : ℕ} (hM : 1 ≤ M) {p q : ℝ}
    (hp : 0 < p) (hpq : p ≤ q) (hq : q ≤ 1) :
    p * (1 + Real.log (1 / p) + Real.log (M : ℝ)) ≤
      q * (1 + Real.log (1 / q) + Real.log (M : ℝ)) := by
  have hq_pos : 0 < q := lt_of_lt_of_le hp hpq
  -- `f(q) - f(p) = (q - p) * (1 + log (1 / q) + log M) - p * log (q / p)` and `p * log (q / p) ≤ q - p`.
  have hlog_qp : Real.log (q / p) ≤ q / p - 1 := Real.log_le_sub_one_of_pos (div_pos hq_pos hp)
  have hp_log : p * Real.log (q / p) ≤ q - p := by
    have h := mul_le_mul_of_nonneg_left hlog_qp hp.le
    have : p * (q / p - 1) = q - p := by field_simp
    linarith
  have h1q : 0 ≤ Real.log (1 / q) := Real.log_nonneg (by rw [one_le_div hq_pos]; exact hq)
  have hlogM : 0 ≤ Real.log (M : ℝ) := Real.log_nonneg (by exact_mod_cast hM)
  have hident :
      q * (1 + Real.log (1 / q) + Real.log (M : ℝ)) -
        p * (1 + Real.log (1 / p) + Real.log (M : ℝ)) =
      (q - p) * (1 + Real.log (1 / q) + Real.log (M : ℝ)) - p * Real.log (q / p) := by
    have hlog_sub : Real.log (1 / p) - Real.log (1 / q) = Real.log (q / p) := by
      rw [one_div, one_div, Real.log_inv, Real.log_inv, Real.log_div hq_pos.ne' hp.ne']
      ring
    nlinarith
  have hge : 0 ≤ (q - p) * (Real.log (1 / q) + Real.log (M : ℝ)) :=
    mul_nonneg (sub_nonneg.mpr hpq) (add_nonneg h1q hlogM)
  linarith

/-- Exact carry-error Shannon entropy bound (`v1` lines 1065–1079) for `0 < p < 1`. -/
theorem shannonH_carry_error_le
    {Ω : Type} [Fintype Ω] [DecidableEq Ω] [Nonempty Ω]
    {M : ℕ} (hM : 0 < M)
    (E : Ω → Option (Fin M))
    (hp_pos : 0 < ((Finset.univ.filter (fun ω => E ω ≠ none)).card : ℝ) / (Fintype.card Ω : ℝ))
    (hp_lt_one : ((Finset.univ.filter (fun ω => E ω ≠ none)).card : ℝ) / (Fintype.card Ω : ℝ) < 1) :
    let p := ((Finset.univ.filter (fun ω => E ω ≠ none)).card : ℝ) / (Fintype.card Ω : ℝ)
    shannonH E ≤ p * (1 + Real.log (1 / p) + Real.log (M : ℝ)) := by
  intro p
  have hΩ_pos : (0 : ℝ) < (Fintype.card Ω : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  let w : Fin M → ℝ := fun e =>
    ((Finset.univ.filter (fun ω => E ω = some e)).card : ℝ) / (Fintype.card Ω : ℝ)
  let pNone : ℝ :=
    ((Finset.univ.filter (fun ω => E ω = none)).card : ℝ) / (Fintype.card Ω : ℝ)
  have hcard_split :
      (Finset.univ.filter (fun ω => E ω = none)).card +
      (Finset.univ.filter (fun ω => E ω ≠ none)).card = Fintype.card Ω := by
    have hdisj : Disjoint (Finset.univ.filter (fun ω => E ω = none))
        (Finset.univ.filter (fun ω => E ω ≠ none)) := by
      rw [Finset.disjoint_left]
      intro ω h1 h2
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at h1 h2
      exact h2 h1
    have hunion : (Finset.univ.filter (fun ω => E ω = none)) ∪
        (Finset.univ.filter (fun ω => E ω ≠ none)) = Finset.univ := by
      ext ω
      simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
      exact em (E ω = none)
    rw [← Finset.card_union_of_disjoint hdisj, hunion, Finset.card_univ]
  have hpNone_eq : pNone = 1 - p := by
    dsimp [pNone, p]
    have hc : ((Finset.univ.filter (fun ω => E ω = none)).card : ℝ) +
        ((Finset.univ.filter (fun ω => E ω ≠ none)).card : ℝ) = (Fintype.card Ω : ℝ) := by
      exact_mod_cast hcard_split
    field_simp; linarith
  have hw_sum : ∑ e : Fin M, w e = p := by
    dsimp [w, p]
    rw [← Finset.sum_div]
    congr 1
    have hbi : (Finset.univ.filter (fun ω => E ω ≠ none)) =
        Finset.univ.biUnion (fun e : Fin M => Finset.univ.filter (fun ω => E ω = some e)) := by
      ext ω
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_biUnion, ne_eq]
      cases h : E ω with
      | none => simp
      | some e => exact ⟨fun _ => ⟨e, rfl⟩, fun _ => Option.some_ne_none e⟩
    have hdisj : Set.PairwiseDisjoint (Finset.univ : Finset (Fin M))
        (fun e => Finset.univ.filter (fun ω => E ω = some e)) := by
      intro e₁ _ e₂ _ hne
      dsimp [Function.onFun]
      rw [Finset.disjoint_left]
      intro ω h1 h2
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at h1 h2
      exact hne (Option.some.inj (h1.symm.trans h2))
    have hcard : (Finset.univ.filter (fun ω => E ω ≠ none)).card =
        ∑ e : Fin M, (Finset.univ.filter (fun ω => E ω = some e)).card := by
      rw [hbi, Finset.card_biUnion hdisj]
    exact_mod_cast hcard.symm
  have hshannon_eq : shannonH E = -(pNone * Real.log pNone) - ∑ e : Fin M, w e * Real.log (w e) := by
    unfold shannonH readingProb readingFiber
    rw [Fintype.sum_option]
    dsimp [pNone, w]
    ring
  rw [hshannon_eq, hpNone_eq]
  have h1 := neg_one_sub_mul_log_le hp_lt_one
  have h2 := neg_sum_mul_log_le_of_sum_eq hM w p
    (fun e => div_nonneg (Nat.cast_nonneg _) hΩ_pos.le) hw_sum hp_pos
  linarith

/-- **Complete Carry-Error Entropy Bound with `p = 0` & Upper Bound `p ≤ p_ub ≤ 1 / 2` (`v1` 1065–1079):**
Works even when `E ω = none` identically (`p = 0`, where `shannonH E = 0`) and transfers cleanly
to any positive upper bound `p_ub ∈ (0, 1]` satisfying `p ≤ p_ub` (in particular `p_j ≤ 1 / 2`)! -/
theorem shannonH_carry_error_le_of_le
    {Ω : Type} [Fintype Ω] [DecidableEq Ω] [Nonempty Ω]
    {M : ℕ} (hM : 0 < M)
    (E : Ω → Option (Fin M))
    {p_ub : ℝ} (hp_ub_pos : 0 < p_ub) (hp_ub_le_one : p_ub ≤ 1)
    (hp_le : ((Finset.univ.filter (fun ω => E ω ≠ none)).card : ℝ) / (Fintype.card Ω : ℝ) ≤ p_ub) :
    shannonH E ≤ p_ub * (1 + Real.log (1 / p_ub) + Real.log (M : ℝ)) := by
  set p : ℝ := ((Finset.univ.filter (fun ω => E ω ≠ none)).card : ℝ) / (Fintype.card Ω : ℝ)
  have hΩ_pos : (0 : ℝ) < (Fintype.card Ω : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  have hp_nn : 0 ≤ p := div_nonneg (Nat.cast_nonneg _) hΩ_pos.le
  have hrhs_nn : 0 ≤ p_ub * (1 + Real.log (1 / p_ub) + Real.log (M : ℝ)) := by
    have h1 : 0 ≤ Real.log (1 / p_ub) := Real.log_nonneg (by rw [one_le_div hp_ub_pos]; exact hp_ub_le_one)
    have h2 : 0 ≤ Real.log (M : ℝ) := Real.log_nonneg (by exact_mod_cast hM)
    positivity
  rcases eq_or_lt_of_le hp_nn with hp0 | hp_pos
  · -- Zero-error case: `E ω = none` for every `ω`, so `shannonH E = 0`.
    have hall_none : ∀ ω : Ω, E ω = none := by
      have hcard0 : (Finset.univ.filter (fun ω => E ω ≠ none)).card = 0 := by
        have h0 : ((Finset.univ.filter (fun ω => E ω ≠ none)).card : ℝ) = 0 := by
          have : ((Finset.univ.filter (fun ω => E ω ≠ none)).card : ℝ) / (Fintype.card Ω : ℝ) = 0 :=
            hp0.symm
          exact (div_eq_zero_iff.mp this).resolve_right hΩ_pos.ne'
        exact_mod_cast h0
      intro ω
      by_contra hne
      have hmem : ω ∈ Finset.univ.filter (fun ω => E ω ≠ none) :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, hne⟩
      have hpos := Finset.card_pos.mpr ⟨ω, hmem⟩
      omega
    have hsh0 : shannonH E = 0 := by
      unfold shannonH readingProb readingFiber
      rw [Fintype.sum_option]
      have hnone : Finset.univ.filter (fun ω => E ω = none) = Finset.univ := by
        ext ω; simp [hall_none ω]
      have hsome : ∀ e : Fin M, Finset.univ.filter (fun ω => E ω = some e) = ∅ := by
        intro e; ext ω; simp [hall_none ω]
      simp [hnone, hsome]
    linarith
  · rcases eq_or_lt_of_le (show p ≤ 1 by exact le_trans hp_le hp_ub_le_one) with hp1 | hp_lt1
    · -- `p = 1` forces `p_ub = 1`, and `shannonH E ≤ log M ≤ 1 * (1 + 0 + log M)`.
      have hpub1 : p_ub = 1 := le_antisymm hp_ub_le_one (hp1 ▸ hp_le)
      have hall_some : ∀ ω : Ω, E ω ≠ none := by
        have hcard_eq : (Finset.univ.filter (fun ω => E ω ≠ none)).card = Fintype.card Ω := by
          have h1 : ((Finset.univ.filter (fun ω => E ω ≠ none)).card : ℝ) = (Fintype.card Ω : ℝ) := by
            have := hp1
            dsimp [p] at this
            rwa [div_eq_one_iff_eq hΩ_pos.ne'] at this
          exact_mod_cast h1
        intro ω
        have hfilt : Finset.univ.filter (fun ω => E ω ≠ none) = Finset.univ :=
          Finset.eq_univ_of_card _ hcard_eq
        have hmem : ω ∈ Finset.univ.filter (fun ω => E ω ≠ none) :=
          hfilt.symm ▸ Finset.mem_univ ω
        exact (Finset.mem_filter.mp hmem).2
      let w : Fin M → ℝ := fun e =>
        ((Finset.univ.filter (fun ω => E ω = some e)).card : ℝ) / (Fintype.card Ω : ℝ)
      have hw_sum : ∑ e : Fin M, w e = 1 := by
        dsimp [w]
        rw [← Finset.sum_div, div_eq_one_iff_eq hΩ_pos.ne']
        have hbi : (Finset.univ : Finset Ω) =
            Finset.univ.biUnion (fun e : Fin M => Finset.univ.filter (fun ω => E ω = some e)) := by
          ext ω
          simp only [Finset.mem_univ, Finset.mem_biUnion, Finset.mem_filter, true_and, true_iff]
          cases h : E ω with
          | none => exact (hall_some ω h).elim
          | some e => exact ⟨e, rfl⟩
        have hdisj : Set.PairwiseDisjoint (Finset.univ : Finset (Fin M))
            (fun e => Finset.univ.filter (fun ω => E ω = some e)) := by
          intro e₁ _ e₂ _ hne
          dsimp [Function.onFun]; rw [Finset.disjoint_left]
          intro ω h1 h2
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at h1 h2
          exact hne (Option.some.inj (h1.symm.trans h2))
        have hcard : Fintype.card Ω =
            ∑ e : Fin M, (Finset.univ.filter (fun ω => E ω = some e)).card := by
          conv_lhs => rw [← Finset.card_univ, hbi]
          exact Finset.card_biUnion hdisj
        exact_mod_cast hcard.symm
      have hsh_eq : shannonH E = -(∑ e : Fin M, w e * Real.log (w e)) := by
        unfold shannonH readingProb readingFiber
        rw [Fintype.sum_option]
        have hnone : Finset.univ.filter (fun ω => E ω = none) = ∅ := by
          ext ω; simp [hall_some ω]
        simp [hnone, w]
      have hle := neg_sum_mul_log_le_of_sum_eq hM w 1
        (fun e => div_nonneg (Nat.cast_nonneg _) hΩ_pos.le) hw_sum one_pos
      rw [hsh_eq, hpub1]
      simp only [div_one, Real.log_one, zero_add, one_mul, add_zero] at hle ⊢
      linarith
    · have h1 := shannonH_carry_error_le hM E hp_pos hp_lt1
      have h2 := carry_entropy_bound_mono hM hp_pos hp_le hp_ub_le_one
      exact le_trans h1 h2

/-- **Both Conditional Entropies of a Shifted Register Bounded by `shannonH E` (`v1` 1067–1070):**
For any register `R : Ω → β`, additive group value `z : Ω → G`, and error `E : Ω → G`,
the joint distributions of `((R ω, z ω + E ω), (R ω, z ω))` and `((R ω, z ω), E ω)` are in
explicit bijection, so BOTH `condH (R, z + E) (R, z)` and `condH (R, z) (R, z + E)` are
bounded above by `shannonH E` (using subadditivity `H(X, E) ≤ H(X) + H(E)`)! -/
theorem shannonH_prod_le_add
    {Ω α β : Type} [Fintype Ω] [Fintype α] [Fintype β]
    [DecidableEq α] [DecidableEq β] [Nonempty Ω]
    (X : Ω → α) (Y : Ω → β) :
    shannonH (fun ω => (X ω, Y ω)) ≤ shannonH X + shannonH Y := by
  classical
  have hΩ_pos : (0 : ℝ) < (Fintype.card Ω : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  -- Gibbs inequality: `∑_{a, b} p(a, b) * log (p(a) * p(b) / p(a, b)) ≤ 0`!
  have hterm : ∀ a : α, ∀ b : β,
      -(readingProb (fun ω => (X ω, Y ω)) (a, b) *
          Real.log (readingProb (fun ω => (X ω, Y ω)) (a, b))) +
        readingProb (fun ω => (X ω, Y ω)) (a, b) * Real.log (readingProb X a) +
        readingProb (fun ω => (X ω, Y ω)) (a, b) * Real.log (readingProb Y b) ≤
      readingProb X a * readingProb Y b - readingProb (fun ω => (X ω, Y ω)) (a, b) := by
    intro a b
    set pab := readingProb (fun ω => (X ω, Y ω)) (a, b)
    set pa := readingProb X a
    set pb := readingProb Y b
    have hpab_nn : 0 ≤ pab := div_nonneg (Nat.cast_nonneg _) hΩ_pos.le
    have hpa_nn : 0 ≤ pa := div_nonneg (Nat.cast_nonneg _) hΩ_pos.le
    have hpb_nn : 0 ≤ pb := div_nonneg (Nat.cast_nonneg _) hΩ_pos.le
    rcases eq_or_lt_of_le hpab_nn with h0 | hpab_pos
    · rw [← h0]; simp only [zero_mul, neg_zero, add_zero, sub_zero]
      exact mul_nonneg hpa_nn hpb_nn
    · -- `pab > 0` forces `pa > 0` and `pb > 0` (since fiber `(a, b)` is nonempty).
      have hcard_pos : 0 < (readingFiber (fun ω => (X ω, Y ω)) (a, b)).card := by
        by_contra hle; push Not at hle
        have h0' : (readingFiber (fun ω => (X ω, Y ω)) (a, b)).card = 0 := Nat.eq_zero_of_le_zero hle
        have : pab = 0 := by simp [pab, readingProb, h0']
        linarith
      obtain ⟨ω₀, hω₀⟩ := Finset.card_pos.mp hcard_pos
      have hω₀' := (Finset.mem_filter.mp hω₀).2
      have hpa_pos : 0 < pa := by
        apply div_pos _ hΩ_pos
        exact Nat.cast_pos.mpr (Finset.card_pos.mpr ⟨ω₀, Finset.mem_filter.mpr
          ⟨Finset.mem_univ _, congrArg Prod.fst hω₀'⟩⟩)
      have hpb_pos : 0 < pb := by
        apply div_pos _ hΩ_pos
        exact Nat.cast_pos.mpr (Finset.card_pos.mpr ⟨ω₀, Finset.mem_filter.mpr
          ⟨Finset.mem_univ _, congrArg Prod.snd hω₀'⟩⟩)
      have harg : 0 < pa * pb / pab := div_pos (mul_pos hpa_pos hpb_pos) hpab_pos
      have hlog := Real.log_le_sub_one_of_pos harg
      have hmul := mul_le_mul_of_nonneg_left hlog hpab_pos.le
      have hlhs : pab * Real.log (pa * pb / pab) =
          -(pab * Real.log pab) + pab * Real.log pa + pab * Real.log pb := by
        rw [Real.log_div (mul_pos hpa_pos hpb_pos).ne' hpab_pos.ne',
          Real.log_mul hpa_pos.ne' hpb_pos.ne']
        ring
      have hrhs : pab * (pa * pb / pab - 1) = pa * pb - pab := by field_simp
      linarith
  have hsum := Finset.sum_le_sum (fun a (_ : a ∈ Finset.univ) =>
    Finset.sum_le_sum (fun b (_ : b ∈ Finset.univ) => hterm a b))
  have hmargX : ∀ a : α, ∑ b : β, readingProb (fun ω => (X ω, Y ω)) (a, b) = readingProb X a := by
    intro a
    simp only [readingProb, ← Finset.sum_div]
    congr 1
    have hbi : readingFiber X a =
        Finset.univ.biUnion (fun b : β => readingFiber (fun ω => (X ω, Y ω)) (a, b)) := by
      ext ω; simp [readingFiber]
    have hdisj : Set.PairwiseDisjoint (Finset.univ : Finset β)
        (fun b => readingFiber (fun ω => (X ω, Y ω)) (a, b)) := by
      intro b₁ _ b₂ _ hne
      dsimp [Function.onFun]; rw [Finset.disjoint_left]
      intro ω h1 h2
      simp only [readingFiber, Finset.mem_filter, Finset.mem_univ, true_and, Prod.mk.injEq] at h1 h2
      exact hne (h1.2.symm.trans h2.2)
    have hcard : (readingFiber X a).card =
        ∑ b : β, (readingFiber (fun ω => (X ω, Y ω)) (a, b)).card := by
      rw [hbi, Finset.card_biUnion hdisj]
    exact_mod_cast hcard.symm
  have hmargY : ∀ b : β, ∑ a : α, readingProb (fun ω => (X ω, Y ω)) (a, b) = readingProb Y b := by
    intro b
    simp only [readingProb, ← Finset.sum_div]
    congr 1
    have hbi : readingFiber Y b =
        Finset.univ.biUnion (fun a : α => readingFiber (fun ω => (X ω, Y ω)) (a, b)) := by
      ext ω; simp [readingFiber]
    have hdisj : Set.PairwiseDisjoint (Finset.univ : Finset α)
        (fun a => readingFiber (fun ω => (X ω, Y ω)) (a, b)) := by
      intro a₁ _ a₂ _ hne
      dsimp [Function.onFun]; rw [Finset.disjoint_left]
      intro ω h1 h2
      simp only [readingFiber, Finset.mem_filter, Finset.mem_univ, true_and, Prod.mk.injEq] at h1 h2
      exact hne (h1.1.symm.trans h2.1)
    have hcard : (readingFiber Y b).card =
        ∑ a : α, (readingFiber (fun ω => (X ω, Y ω)) (a, b)).card := by
      rw [hbi, Finset.card_biUnion hdisj]
    exact_mod_cast hcard.symm
  have hprob_sum : ∀ {γ : Type} [Fintype γ] [DecidableEq γ] (Z : Ω → γ),
      ∑ c : γ, readingProb Z c = 1 := by
    intro γ _ _ Z
    simp only [readingProb, ← Finset.sum_div, div_eq_one_iff_eq hΩ_pos.ne']
    have hbi : (Finset.univ : Finset Ω) = Finset.univ.biUnion (fun c : γ => readingFiber Z c) := by
      ext ω; simp [readingFiber]
    have hdisj : Set.PairwiseDisjoint (Finset.univ : Finset γ) (fun c => readingFiber Z c) := by
      intro c₁ _ c₂ _ hne
      dsimp [Function.onFun]; rw [Finset.disjoint_left]
      intro ω h1 h2
      simp only [readingFiber, Finset.mem_filter, Finset.mem_univ, true_and] at h1 h2
      exact hne (h1.symm.trans h2)
    have hcard : Fintype.card Ω = ∑ c : γ, (readingFiber Z c).card := by
      conv_lhs => rw [← Finset.card_univ, hbi]
      exact Finset.card_biUnion hdisj
    exact_mod_cast hcard.symm
  have hrhs0 : ∑ a : α, ∑ b : β,
      (readingProb X a * readingProb Y b - readingProb (fun ω => (X ω, Y ω)) (a, b)) = 0 := by
    simp only [Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.sum_mul, hprob_sum Y, hprob_sum X]
    have htot : ∑ a : α, ∑ b : β, readingProb (fun ω => (X ω, Y ω)) (a, b) = 1 := by
      rw [← Fintype.sum_prod_type']; exact hprob_sum (fun ω => (X ω, Y ω))
    linarith
  have hlhs_eq : ∑ a : α, ∑ b : β,
      (-(readingProb (fun ω => (X ω, Y ω)) (a, b) *
          Real.log (readingProb (fun ω => (X ω, Y ω)) (a, b))) +
        readingProb (fun ω => (X ω, Y ω)) (a, b) * Real.log (readingProb X a) +
        readingProb (fun ω => (X ω, Y ω)) (a, b) * Real.log (readingProb Y b)) =
      shannonH (fun ω => (X ω, Y ω)) - shannonH X - shannonH Y := by
    have h1 : ∑ a : α, ∑ b : β, -(readingProb (fun ω => (X ω, Y ω)) (a, b) *
        Real.log (readingProb (fun ω => (X ω, Y ω)) (a, b))) = shannonH (fun ω => (X ω, Y ω)) := by
      unfold shannonH
      rw [Fintype.sum_prod_type]
      simp only [Finset.sum_neg_distrib]
    have h2 : ∑ a : α, ∑ b : β,
        readingProb (fun ω => (X ω, Y ω)) (a, b) * Real.log (readingProb X a) = -shannonH X := by
      unfold shannonH
      simp only [← Finset.sum_mul, hmargX, neg_neg]
    have h3 : ∑ a : α, ∑ b : β,
        readingProb (fun ω => (X ω, Y ω)) (a, b) * Real.log (readingProb Y b) = -shannonH Y := by
      unfold shannonH
      rw [Finset.sum_comm]
      simp only [← Finset.sum_mul, hmargY, neg_neg]
    simp only [Finset.sum_add_distrib, h1, h2, h3]
    ring
  linarith

/-- Shifted-register conditional entropy bound (`v1` lines 1067–1070):
BOTH `condH (R, z + E) (R, z)` and `condH (R, z) (R, z + E)` are at most `shannonH E`! -/
theorem condH_shifted_register_le
    {Ω β G : Type} [Fintype Ω] [Fintype β] [Fintype G]
    [DecidableEq β] [DecidableEq G] [AddGroup G] [Nonempty Ω]
    (R : Ω → β) (z E : Ω → G) :
    condH (fun ω => (R ω, z ω + E ω)) (fun ω => (R ω, z ω)) ≤ shannonH E ∧
    condH (fun ω => (R ω, z ω)) (fun ω => (R ω, z ω + E ω)) ≤ shannonH E := by
  have hcomp_le : ∀ {γ₁ γ₂ : Type} [Fintype γ₁] [Fintype γ₂] [DecidableEq γ₁] [DecidableEq γ₂]
      (f : Ω → γ₁) (φ : γ₁ → γ₂), shannonH (φ ∘ f) ≤ shannonH f := by
    intro γ₁ γ₂ _ _ _ _ f φ
    have hnn := condH_nonneg f (φ ∘ f)
    have heq : shannonH (fun ω => (f ω, (φ ∘ f) ω)) = shannonH f := by
      unfold shannonH
      rw [Fintype.sum_prod_type]
      congr 1
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [Finset.sum_eq_single (φ a)]
      · have hfib : readingFiber (fun ω => (f ω, (φ ∘ f) ω)) (a, φ a) = readingFiber f a := by
          ext ω; simp only [readingFiber, Finset.mem_filter, Finset.mem_univ, true_and,
            Function.comp_apply, Prod.mk.injEq, and_iff_left_iff_imp]
          intro h; rw [h]
        simp only [readingProb, hfib]
      · intro b _ hne
        have hf0 : readingFiber (fun ω => (f ω, (φ ∘ f) ω)) (a, b) = ∅ := by
          ext ω; simp only [readingFiber, Finset.mem_filter, Finset.mem_univ, true_and,
            Finset.notMem_empty, iff_false, Prod.mk.injEq, Function.comp_apply]
          rintro ⟨rfl, rfl⟩; exact hne rfl
        simp only [readingProb, hf0, Finset.card_empty, Nat.cast_zero, zero_div, zero_mul]
      · intro h; exact absurd (Finset.mem_univ _) h
    unfold condH at hnn
    linarith
  have h1 : condH (fun ω => (R ω, z ω + E ω)) (fun ω => (R ω, z ω)) ≤ shannonH E := by
    unfold condH
    have hmap := hcomp_le (fun ω => ((R ω, z ω), E ω))
      (fun p : (β × G) × G => ((p.1.1, p.1.2 + p.2), p.1))
    have hsub := shannonH_prod_le_add (fun ω => (R ω, z ω)) E
    have hcomp_eq : ((fun p : (β × G) × G => ((p.1.1, p.1.2 + p.2), p.1)) ∘
        fun ω => ((R ω, z ω), E ω)) = fun ω => ((R ω, z ω + E ω), (R ω, z ω)) := rfl
    rw [hcomp_eq] at hmap
    linarith
  have h2 : condH (fun ω => (R ω, z ω)) (fun ω => (R ω, z ω + E ω)) ≤ shannonH E := by
    unfold condH
    have hmap := hcomp_le (fun ω => ((R ω, z ω + E ω), E ω))
      (fun p : (β × G) × G => ((p.1.1, p.1.2 - p.2), p.1))
    have hrew : (fun p : (β × G) × G => ((p.1.1, p.1.2 - p.2), p.1)) ∘
        (fun ω => ((R ω, z ω + E ω), E ω)) =
        fun ω => ((R ω, z ω), (R ω, z ω + E ω)) := by
      ext ω <;> simp [Function.comp]
    rw [hrew] at hmap
    have hsub := shannonH_prod_le_add (fun ω => (R ω, z ω + E ω)) E
    linarith
  exact ⟨h1, h2⟩

/-! ### 3. Two-Step Markov + Union Failure-Probability Derivation (`v1` lines 1731–1748) -/

/-- **Two-Step Markov Failure-Probability Bound (`v1` Section 4.3, lines 1731–1748):**
Derives `hpFail_bound` directly from TWO applications of Markov's inequality + union bound over
both packets (`ι : Fin 2`) and any finite test list (`f ∈ ℱ`) on finite weighted sample/phase spaces:
- A phase pair `φ` is bad at sample `ω` if some `(ι, f)` is discarded (`1 ≤ disc`) or has
  error `> τ / P`.
- A sample `ω` fails if its bad-phase weight is at least `τ`.
- Assuming `0 < τ ≤ 1 ≤ P` and every single test has expected `(disc + err) ≤ bound`,
  proves **`Pr_ω(fail ω) ≤ (2 * |ℱ| * P / τ ^ 2) * bound`**! -/
theorem two_step_markov_failure_prob_le
    {Ω Φ FIdx : Type*} [Fintype Ω] [Fintype Φ] [Fintype FIdx]
    [DecidableEq Ω] [DecidableEq Φ] [DecidableEq FIdx]
    (wΩ : Ω → ℝ) (wΦ : Φ → ℝ)
    (hwΩ_nn : ∀ ω, 0 ≤ wΩ ω) (hwΦ_nn : ∀ φ, 0 ≤ wΦ φ)
    (disc err : Ω → Φ → Fin 2 → FIdx → ℝ)
    (hdisc_nn : ∀ ω φ ι f, 0 ≤ disc ω φ ι f)
    (herr_nn : ∀ ω φ ι f, 0 ≤ err ω φ ι f)
    {τ P bound : ℝ} (hτ_pos : 0 < τ) (hτ_le : τ ≤ 1) (hP_ge : 1 ≤ P)
    (hsingle : ∀ (ι : Fin 2) (f : FIdx),
      ∑ ω : Ω, wΩ ω * (∑ φ : Φ, wΦ φ * (disc ω φ ι f + err ω φ ι f)) ≤ bound) :
    let badPhase : Ω → Φ → Prop :=
      fun ω φ => ∃ (ι : Fin 2) (f : FIdx), 1 ≤ disc ω φ ι f ∨ τ / P < err ω φ ι f
    let badMass : Ω → ℝ := fun ω =>
      ∑ φ ∈ Finset.univ.filter (fun φ => badPhase ω φ), wΦ φ
    ∑ ω ∈ Finset.univ.filter (fun ω => τ ≤ badMass ω), wΩ ω ≤
      (2 * (Fintype.card FIdx : ℝ) * P / τ ^ 2) * bound := by
  classical
  intro badPhase badMass
  have hP_pos : 0 < P := lt_of_lt_of_le zero_lt_one hP_ge
  have hPdiv_ge1 : 1 ≤ P / τ := (one_le_div hτ_pos).mpr (le_trans hτ_le hP_ge)
  -- Step 1 (Inner Markov + union over `Fin 2 × FIdx`): for each `ω, φ`,
  -- `1_{badPhase ω φ} ≤ (P / τ) * ∑_{ι, f} (disc ω φ ι f + err ω φ ι f)`.
  have hpoint : ∀ ω φ,
      (if badPhase ω φ then (1 : ℝ) else 0) ≤
        (P / τ) * ∑ ι : Fin 2, ∑ f : FIdx, (disc ω φ ι f + err ω φ ι f) := by
    intro ω φ
    split_ifs with hbad
    · rcases hbad with ⟨ι₀, f₀, h1 | h2⟩
      · have hterm_ge : 1 ≤ (P / τ) * (disc ω φ ι₀ f₀ + err ω φ ι₀ f₀) := by
          have : 1 ≤ disc ω φ ι₀ f₀ + err ω φ ι₀ f₀ := by linarith [herr_nn ω φ ι₀ f₀]
          nlinarith
        have hle_sum : disc ω φ ι₀ f₀ + err ω φ ι₀ f₀ ≤
            ∑ ι : Fin 2, ∑ f : FIdx, (disc ω φ ι f + err ω φ ι f) := by
          refine le_trans (Finset.single_le_sum (fun f _ => add_nonneg (hdisc_nn ω φ ι₀ f) (herr_nn ω φ ι₀ f))
            (Finset.mem_univ f₀)) ?_
          exact Finset.single_le_sum (fun ι _ => Finset.sum_nonneg fun f _ =>
            add_nonneg (hdisc_nn ω φ ι f) (herr_nn ω φ ι f)) (Finset.mem_univ ι₀)
        exact le_trans hterm_ge (mul_le_mul_of_nonneg_left hle_sum (by positivity))
      · have hterm_ge : 1 ≤ (P / τ) * (disc ω φ ι₀ f₀ + err ω φ ι₀ f₀) := by
          have hmul : 1 < (P / τ) * err ω φ ι₀ f₀ := by
            have := mul_lt_mul_of_pos_left h2 (div_pos hP_pos hτ_pos)
            have hcancel : (P / τ) * (τ / P) = 1 := by field_simp
            linarith
          have hnn : 0 ≤ (P / τ) * disc ω φ ι₀ f₀ := mul_nonneg (by positivity) (hdisc_nn ω φ ι₀ f₀)
          linarith
        have hle_sum : disc ω φ ι₀ f₀ + err ω φ ι₀ f₀ ≤
            ∑ ι : Fin 2, ∑ f : FIdx, (disc ω φ ι f + err ω φ ι f) := by
          refine le_trans (Finset.single_le_sum (fun f _ => add_nonneg (hdisc_nn ω φ ι₀ f) (herr_nn ω φ ι₀ f))
            (Finset.mem_univ f₀)) ?_
          exact Finset.single_le_sum (fun ι _ => Finset.sum_nonneg fun f _ =>
            add_nonneg (hdisc_nn ω φ ι f) (herr_nn ω φ ι f)) (Finset.mem_univ ι₀)
        exact le_trans hterm_ge (mul_le_mul_of_nonneg_left hle_sum (by positivity))
    · apply mul_nonneg (by positivity)
      exact Finset.sum_nonneg fun ι _ => Finset.sum_nonneg fun f _ =>
        add_nonneg (hdisc_nn ω φ ι f) (herr_nn ω φ ι f)
  -- Step 2 (Outer Markov at threshold `τ`):
  have houter :
      τ * ∑ ω ∈ Finset.univ.filter (fun ω => τ ≤ badMass ω), wΩ ω ≤
        ∑ ω : Ω, wΩ ω * badMass ω := by
    rw [Finset.mul_sum]
    calc ∑ ω ∈ Finset.univ.filter (fun ω => τ ≤ badMass ω), τ * wΩ ω
        ≤ ∑ ω ∈ Finset.univ.filter (fun ω => τ ≤ badMass ω), wΩ ω * badMass ω := by
          refine Finset.sum_le_sum fun ω hω => ?_
          have hle : τ ≤ badMass ω := (Finset.mem_filter.mp hω).2
          nlinarith [hwΩ_nn ω]
      _ ≤ ∑ ω : Ω, wΩ ω * badMass ω := by
          refine Finset.sum_le_univ_sum_of_nonneg fun ω => ?_
          exact mul_nonneg (hwΩ_nn ω) (Finset.sum_nonneg fun φ _ => hwΦ_nn φ)
  -- Step 3 (Bound `∑_ω wΩ ω * badMass ω` using Step 1 and `hsingle`):
  have hbm_le : ∀ ω : Ω, badMass ω ≤
      (P / τ) * ∑ ι : Fin 2, ∑ f : FIdx,
        ∑ φ : Φ, wΦ φ * (disc ω φ ι f + err ω φ ι f) := by
    intro ω
    have h1 : badMass ω = ∑ φ : Φ, wΦ φ * (if badPhase ω φ then (1 : ℝ) else 0) := by
      dsimp [badMass]
      rw [Finset.sum_filter]
      refine Finset.sum_congr rfl fun φ _ => ?_
      split_ifs <;> ring
    rw [h1]
    calc ∑ φ : Φ, wΦ φ * (if badPhase ω φ then (1 : ℝ) else 0)
        ≤ ∑ φ : Φ, wΦ φ * ((P / τ) * ∑ ι : Fin 2, ∑ f : FIdx, (disc ω φ ι f + err ω φ ι f)) :=
          Finset.sum_le_sum fun φ _ => mul_le_mul_of_nonneg_left (hpoint ω φ) (hwΦ_nn φ)
      _ = (P / τ) * ∑ φ : Φ, ∑ ι : Fin 2, ∑ f : FIdx, wΦ φ * (disc ω φ ι f + err ω φ ι f) := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun φ _ => ?_
          rw [← mul_assoc, mul_comm (wΦ φ) (P / τ), mul_assoc, Finset.mul_sum]
          congr 1
          refine Finset.sum_congr rfl fun ι _ => ?_
          rw [Finset.mul_sum]
      _ = (P / τ) * ∑ ι : Fin 2, ∑ f : FIdx, ∑ φ : Φ, wΦ φ * (disc ω φ ι f + err ω φ ι f) := by
          congr 1
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun ι _ => Finset.sum_comm
  have hE_le : ∑ ω : Ω, wΩ ω * badMass ω ≤
      (P / τ) * (2 * (Fintype.card FIdx : ℝ) * bound) := by
    calc ∑ ω : Ω, wΩ ω * badMass ω
        ≤ ∑ ω : Ω, wΩ ω * ((P / τ) * ∑ ι : Fin 2, ∑ f : FIdx,
            ∑ φ : Φ, wΦ φ * (disc ω φ ι f + err ω φ ι f)) :=
          Finset.sum_le_sum fun ω _ => mul_le_mul_of_nonneg_left (hbm_le ω) (hwΩ_nn ω)
      _ = (P / τ) * ∑ ι : Fin 2, ∑ f : FIdx,
            ∑ ω : Ω, wΩ ω * (∑ φ : Φ, wΦ φ * (disc ω φ ι f + err ω φ ι f)) := by
          have hswap : ∀ ω : Ω,
              wΩ ω * ((P / τ) * ∑ ι : Fin 2, ∑ f : FIdx,
                ∑ φ : Φ, wΦ φ * (disc ω φ ι f + err ω φ ι f)) =
              (P / τ) * ∑ ι : Fin 2, ∑ f : FIdx,
                wΩ ω * (∑ φ : Φ, wΦ φ * (disc ω φ ι f + err ω φ ι f)) := by
            intro ω
            rw [← mul_assoc, mul_comm (wΩ ω) (P / τ), mul_assoc, Finset.mul_sum]
            congr 1
            refine Finset.sum_congr rfl fun ι _ => ?_
            rw [Finset.mul_sum]
          simp_rw [hswap]
          rw [← Finset.mul_sum]
          congr 1
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun ι _ => Finset.sum_comm
      _ ≤ (P / τ) * ∑ ι : Fin 2, ∑ f : FIdx, bound := by
          apply mul_le_mul_of_nonneg_left _ (by positivity)
          exact Finset.sum_le_sum fun ι _ => Finset.sum_le_sum fun f _ => hsingle ι f
      _ = (P / τ) * (2 * (Fintype.card FIdx : ℝ) * bound) := by
          simp [Finset.sum_const, nsmul_eq_mul, mul_assoc]
  have hcomb : τ * ∑ ω ∈ Finset.univ.filter (fun ω => τ ≤ badMass ω), wΩ ω ≤
      (P / τ) * (2 * (Fintype.card FIdx : ℝ) * bound) := le_trans houter hE_le
  have hdiv := (le_div_iff₀' hτ_pos).mpr hcomb
  calc ∑ ω ∈ Finset.univ.filter (fun ω => τ ≤ badMass ω), wΩ ω
      ≤ (P / τ) * (2 * (Fintype.card FIdx : ℝ) * bound) / τ := hdiv
    _ = (2 * (Fintype.card FIdx : ℝ) * P / τ ^ 2) * bound := by field_simp

/-! ### 4. Tail-Only Sequence Markov Decay (`v1` lines 1754–1768) -/

private lemma log_le_rpow_div {x s : ℝ} (hx : 0 < x) (hs : 0 < s) :
    Real.log x ≤ x ^ s / s := by
  have hpos : 0 < x ^ s := Real.rpow_pos_of_pos hx s
  have h1 : Real.log (x ^ s) ≤ x ^ s - 1 := Real.log_le_sub_one_of_pos hpos
  rw [Real.log_rpow hx] at h1
  rw [le_div_iff₀ hs]
  linarith

/-- **Tail-Only Sequence Failure-Probability Cutoff (`v1` lines 1754–1768):**
Along ANY actual diverging sequence `kSeq : ℕ → ℝ` (`kSeq m → ∞`) and packet-mass sequence
`δSeq : ℕ → ℝ` satisfying `(kSeq m) ^ (-1/2 + ε) ≤ δSeq m` eventually (only on a tail `m ≥ m₀`,
avoiding any `k = 1` requirement and handling distinct primes with equal rounded `k`!),
the post-`B'→∞` failure bound drops `≤ 1 / 2` eventually! -/
theorem two_packet_failure_prob_seq_eventually_le_half
    {β_minus ε C_F τ : ℝ}
    (hβ1 : (3 : ℝ) / 4 < β_minus)
    (hε : 0 < ε)
    (hCF : 0 ≤ C_F)
    (hτ : 0 < τ)
    (kSeq δSeq : ℕ → ℝ)
    (hk_grow : ∀ R : ℝ, ∃ m₁ : ℕ, ∀ m : ℕ, m₁ ≤ m → R ≤ kSeq m)
    (hδ_tail : ∃ m₀ : ℕ, ∀ m : ℕ, m₀ ≤ m → (kSeq m) ^ (-(1 : ℝ) / 2 + ε) ≤ δSeq m) :
    ∃ m_cut : ℕ, ∀ m : ℕ, m_cut ≤ m →
      (C_F * (kSeq m) ^ (1 - β_minus) / (τ ^ 2 * δSeq m)) *
        (1 / kSeq m + (1 + Real.log (kSeq m)) / (kSeq m) ^ β_minus) ≤ 1 / 2 := by
  set η : ℝ := (2 * β_minus - 3 / 2) / 2
  have hη : 0 < η := by dsimp [η]; linarith
  set M : ℝ := (C_F / τ ^ 2) * (2 + 1 / η)
  have hM_nn : 0 ≤ M := by positivity
  rcases hδ_tail with ⟨m₀, hm₀⟩
  rcases hk_grow (max 1 ((2 * M + 1) ^ (1 / η))) with ⟨m₁, hm₁⟩
  refine ⟨max m₀ m₁, fun m hm => ?_⟩
  have hm0 : m₀ ≤ m := le_trans (le_max_left _ _) hm
  have hm1 : m₁ ≤ m := le_trans (le_max_right _ _) hm
  have hk_one : (1 : ℝ) ≤ kSeq m := le_trans (le_max_left _ _) (hm₁ m hm1)
  have hk_pos : 0 < kSeq m := lt_of_lt_of_le zero_lt_one hk_one
  have hδ_pos : 0 < δSeq m := lt_of_lt_of_le (Real.rpow_pos_of_pos hk_pos _) (hm₀ m hm0)
  have hδ_inv : 1 / δSeq m ≤ (kSeq m) ^ ((1 : ℝ) / 2) := by
    have h1 : (kSeq m) ^ (-(1 : ℝ) / 2) ≤ (kSeq m) ^ (-(1 : ℝ) / 2 + ε) :=
      Real.rpow_le_rpow_of_exponent_le hk_one (by linarith)
    have h2 : (kSeq m) ^ (-(1 : ℝ) / 2) ≤ δSeq m := le_trans h1 (hm₀ m hm0)
    rw [div_le_iff₀ hδ_pos]
    have hmul : (kSeq m) ^ ((1 : ℝ) / 2) * (kSeq m) ^ (-(1 : ℝ) / 2) = 1 := by
      rw [← Real.rpow_add hk_pos]; norm_num
    nlinarith [Real.rpow_pos_of_pos hk_pos ((1 : ℝ) / 2)]
  have hlog_k : Real.log (kSeq m) ≤ (kSeq m) ^ η / η := log_le_rpow_div hk_pos hη
  have hterm1 : (kSeq m) ^ (1 - β_minus) * (kSeq m) ^ ((1 : ℝ) / 2) * (1 / kSeq m) ≤
      (kSeq m) ^ (-η) := by
    have heq : (kSeq m) ^ (1 - β_minus) * (kSeq m) ^ ((1 : ℝ) / 2) * (1 / kSeq m) =
        (kSeq m) ^ ((1 : ℝ) / 2 - β_minus) := by
      calc (kSeq m) ^ (1 - β_minus) * (kSeq m) ^ ((1 : ℝ) / 2) * (1 / kSeq m)
          = (kSeq m) ^ (1 - β_minus + (1 : ℝ) / 2) / (kSeq m) ^ (1 : ℝ) := by
            rw [← Real.rpow_add hk_pos, Real.rpow_one, mul_one_div]
        _ = (kSeq m) ^ ((1 : ℝ) / 2 - β_minus) := by
            rw [← Real.rpow_sub hk_pos]; congr 1; ring
    rw [heq]
    exact Real.rpow_le_rpow_of_exponent_le hk_one (by dsimp [η]; linarith)
  have hterm2 : (kSeq m) ^ (1 - β_minus) * (kSeq m) ^ ((1 : ℝ) / 2) * (1 / (kSeq m) ^ β_minus) ≤
      (kSeq m) ^ (-η) := by
    have heq : (kSeq m) ^ (1 - β_minus) * (kSeq m) ^ ((1 : ℝ) / 2) * (1 / (kSeq m) ^ β_minus) =
        (kSeq m) ^ ((3 : ℝ) / 2 - 2 * β_minus) := by
      rw [← Real.rpow_add hk_pos, mul_one_div, ← Real.rpow_sub hk_pos]
      congr 1; ring
    rw [heq]
    exact Real.rpow_le_rpow_of_exponent_le hk_one (by dsimp [η]; linarith)
  have hterm3 : (kSeq m) ^ (1 - β_minus) * (kSeq m) ^ ((1 : ℝ) / 2) *
      (Real.log (kSeq m) / (kSeq m) ^ β_minus) ≤ (1 / η) * (kSeq m) ^ (-η) := by
    have hstep : (kSeq m) ^ (1 - β_minus) * (kSeq m) ^ ((1 : ℝ) / 2) *
        (Real.log (kSeq m) / (kSeq m) ^ β_minus) ≤
        (kSeq m) ^ (1 - β_minus) * (kSeq m) ^ ((1 : ℝ) / 2) *
        (((kSeq m) ^ η / η) / (kSeq m) ^ β_minus) := by
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      exact div_le_div_of_nonneg_right hlog_k (Real.rpow_nonneg hk_pos.le _)
    have heq : (kSeq m) ^ (1 - β_minus) * (kSeq m) ^ ((1 : ℝ) / 2) *
        (((kSeq m) ^ η / η) / (kSeq m) ^ β_minus) = (1 / η) * (kSeq m) ^ (-η) := by
      have hpow : (kSeq m) ^ (1 - β_minus) * (kSeq m) ^ ((1 : ℝ) / 2) * (kSeq m) ^ η /
          (kSeq m) ^ β_minus = (kSeq m) ^ (-η) := by
        rw [← Real.rpow_add hk_pos, ← Real.rpow_add hk_pos, ← Real.rpow_sub hk_pos]
        congr 1; simp only [η]; ring
      calc (kSeq m) ^ (1 - β_minus) * (kSeq m) ^ ((1 : ℝ) / 2) *
            (((kSeq m) ^ η / η) / (kSeq m) ^ β_minus)
          = (1 / η) * ((kSeq m) ^ (1 - β_minus) * (kSeq m) ^ ((1 : ℝ) / 2) *
              (kSeq m) ^ η / (kSeq m) ^ β_minus) := by ring
        _ = (1 / η) * (kSeq m) ^ (-η) := by rw [hpow]
    linarith
  have hbracket_nn : 0 ≤ 1 / kSeq m + (1 + Real.log (kSeq m)) / (kSeq m) ^ β_minus := by
    have hlog_nn : 0 ≤ Real.log (kSeq m) := Real.log_nonneg hk_one
    positivity
  have hmain :
      (C_F * (kSeq m) ^ (1 - β_minus) / (τ ^ 2 * δSeq m)) *
        (1 / kSeq m + (1 + Real.log (kSeq m)) / (kSeq m) ^ β_minus) ≤
      M * (kSeq m) ^ (-η) := by
    have h1 : C_F * (kSeq m) ^ (1 - β_minus) / (τ ^ 2 * δSeq m) ≤
        (C_F / τ ^ 2) * ((kSeq m) ^ (1 - β_minus) * (kSeq m) ^ ((1 : ℝ) / 2)) := by
      have heq : C_F * (kSeq m) ^ (1 - β_minus) / (τ ^ 2 * δSeq m) =
          (C_F / τ ^ 2) * ((kSeq m) ^ (1 - β_minus) * (1 / δSeq m)) := by ring
      rw [heq]
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      exact mul_le_mul_of_nonneg_left hδ_inv (Real.rpow_nonneg hk_pos.le _)
    have h2 := mul_le_mul_of_nonneg_right h1 hbracket_nn
    have h3 : (kSeq m) ^ (1 - β_minus) * (kSeq m) ^ ((1 : ℝ) / 2) *
        (1 / kSeq m + (1 + Real.log (kSeq m)) / (kSeq m) ^ β_minus) ≤
        (2 + 1 / η) * (kSeq m) ^ (-η) := by
      have hsplit : (kSeq m) ^ (1 - β_minus) * (kSeq m) ^ ((1 : ℝ) / 2) *
          (1 / kSeq m + (1 + Real.log (kSeq m)) / (kSeq m) ^ β_minus) =
          (kSeq m) ^ (1 - β_minus) * (kSeq m) ^ ((1 : ℝ) / 2) * (1 / kSeq m) +
          (kSeq m) ^ (1 - β_minus) * (kSeq m) ^ ((1 : ℝ) / 2) * (1 / (kSeq m) ^ β_minus) +
          (kSeq m) ^ (1 - β_minus) * (kSeq m) ^ ((1 : ℝ) / 2) *
            (Real.log (kSeq m) / (kSeq m) ^ β_minus) := by ring
      linarith
    have h4 := mul_le_mul_of_nonneg_left h3 (show 0 ≤ C_F / τ ^ 2 by positivity)
    calc (C_F * (kSeq m) ^ (1 - β_minus) / (τ ^ 2 * δSeq m)) *
            (1 / kSeq m + (1 + Real.log (kSeq m)) / (kSeq m) ^ β_minus)
        ≤ (C_F / τ ^ 2) * ((kSeq m) ^ (1 - β_minus) * (kSeq m) ^ ((1 : ℝ) / 2)) *
            (1 / kSeq m + (1 + Real.log (kSeq m)) / (kSeq m) ^ β_minus) := h2
      _ = (C_F / τ ^ 2) * ((kSeq m) ^ (1 - β_minus) * (kSeq m) ^ ((1 : ℝ) / 2) *
            (1 / kSeq m + (1 + Real.log (kSeq m)) / (kSeq m) ^ β_minus)) := by ring
      _ ≤ (C_F / τ ^ 2) * ((2 + 1 / η) * (kSeq m) ^ (-η)) := h4
      _ = M * (kSeq m) ^ (-η) := by simp only [M]; ring
  have hk_ge_pow : (2 * M + 1) ^ (1 / η) ≤ kSeq m := le_trans (le_max_right _ _) (hm₁ m hm1)
  have hkη_ge : 2 * M + 1 ≤ (kSeq m) ^ η := by
    have h1 := Real.rpow_le_rpow (by positivity) hk_ge_pow hη.le
    rw [← Real.rpow_mul (by positivity), one_div_mul_cancel hη.ne', Real.rpow_one] at h1
    exact h1
  have hfinal : M * (kSeq m) ^ (-η) ≤ 1 / 2 := by
    rw [Real.rpow_neg hk_pos.le, ← div_eq_mul_inv, div_le_iff₀ (Real.rpow_pos_of_pos hk_pos η)]
    linarith
  exact le_trans hmain hfinal

/-! ### 5. Exact Tail-Integral Second-Moment Identity & `√(12 * L * E)` Bound (`v1` lines 1818–1836) -/

/-- Pointwise tail-integral second-moment identity on `[-L, L]`:
for any `z ∈ [-L, L]`, `L^2 - 2 * L * max (z - (-L)) 0 + 2 * ∫ t in (-L)..L, max (z - t) 0 = z^2`. -/
theorem point_sq_eq_tail_integral {L z : ℝ} (hz1 : -L ≤ z) (hz2 : z ≤ L) :
    L ^ 2 - 2 * L * max (z - (-L)) 0 + 2 * ∫ t in (-L)..L, max (z - t) 0 = z ^ 2 := by
  have hcont : Continuous (fun t : ℝ => max (z - t) 0) :=
    (continuous_const.sub continuous_id).max continuous_const
  have hsplit :
      ∫ t in (-L)..L, max (z - t) 0 =
        (∫ t in (-L)..z, max (z - t) 0) + (∫ t in z..L, max (z - t) 0) :=
    (intervalIntegral.integral_add_adjacent_intervals
      (hcont.intervalIntegrable (-L) z) (hcont.intervalIntegrable z L)).symm
  have hleft : ∫ t in (-L)..z, max (z - t) 0 = (z + L) ^ 2 / 2 := by
    have hcongr : ∫ t in (-L)..z, max (z - t) 0 = ∫ t in (-L)..z, (z - t) := by
      refine intervalIntegral.integral_congr fun t ht => ?_
      rw [Set.uIcc_of_le hz1] at ht
      exact max_eq_left (sub_nonneg.mpr ht.2)
    have hid : IntervalIntegrable (fun t : ℝ => t) MeasureTheory.volume (-L) z :=
      continuous_id.intervalIntegrable (-L) z
    rw [hcongr, intervalIntegral.integral_sub intervalIntegrable_const hid,
      intervalIntegral.integral_const, smul_eq_mul, integral_id]
    ring
  have hright : ∫ t in z..L, max (z - t) 0 = 0 := by
    have hcongr : ∫ t in z..L, max (z - t) 0 = ∫ t in z..L, (0 : ℝ) := by
      refine intervalIntegral.integral_congr fun t ht => ?_
      rw [Set.uIcc_of_le hz2] at ht
      exact max_eq_right (sub_nonpos.mpr ht.1)
    rw [hcongr, intervalIntegral.integral_zero]
  have hmax_left : max (z - (-L)) 0 = z + L := by
    rw [sub_neg_eq_add]
    exact max_eq_left (by linarith)
  rw [hsplit, hleft, hright, add_zero, hmax_left]
  ring

/-- **Exact Tail-Integral Second-Moment Identity (`v1` Section 4.3, line 1827):**
For any finitely supported probability law `(w, Z)` supported on `[-L, L]` (`∑ w = 1`, `|Z ω| ≤ L`),
defining `C(t) := ∑ ω, w ω * max (Z ω - t) 0`, we have
`∑ ω, w ω * (Z ω)^2 = L^2 - 2 * L * C (-L) + 2 * ∫ t in (-L)..L, C t`. -/
theorem second_moment_eq_tail_integral
    {Ω : Type*} [Fintype Ω]
    (w Z : Ω → ℝ) {L : ℝ}
    (hw_sum : ∑ ω : Ω, w ω = 1)
    (hsupp : ∀ ω : Ω, -L ≤ Z ω ∧ Z ω ≤ L) :
    ∑ ω : Ω, w ω * (Z ω) ^ 2 =
      L ^ 2 - 2 * L * (∑ ω : Ω, w ω * max (Z ω - (-L)) 0) +
        2 * ∫ t in (-L)..L, (∑ ω : Ω, w ω * max (Z ω - t) 0) := by
  have hint : ∀ ω ∈ (Finset.univ : Finset Ω),
      IntervalIntegrable (fun t : ℝ => w ω * max (Z ω - t) 0) MeasureTheory.volume (-L) L := by
    intro ω _
    exact (continuous_const.mul ((continuous_const.sub continuous_id).max continuous_const)).intervalIntegrable _ _
  rw [intervalIntegral.integral_finsetSum hint]
  simp_rw [intervalIntegral.integral_const_mul]
  have hrew :
      L ^ 2 - 2 * L * (∑ ω : Ω, w ω * max (Z ω - (-L)) 0) +
        2 * ∑ ω : Ω, w ω * ∫ t in (-L)..L, max (Z ω - t) 0 =
      ∑ ω : Ω, w ω * (L ^ 2 - 2 * L * max (Z ω - (-L)) 0 + 2 * ∫ t in (-L)..L, max (Z ω - t) 0) := by
    simp only [mul_add, mul_sub, Finset.sum_add_distrib, Finset.sum_sub_distrib,
      ← Finset.sum_mul, hw_sum, one_mul]
    have h1 : 2 * L * ∑ ω : Ω, w ω * max (Z ω - (-L)) 0 =
        ∑ ω : Ω, w ω * (2 * L * max (Z ω - (-L)) 0) := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun ω _ => by ring
    have h2 : 2 * ∑ ω : Ω, w ω * ∫ t in (-L)..L, max (Z ω - t) 0 =
        ∑ ω : Ω, w ω * (2 * ∫ t in (-L)..L, max (Z ω - t) 0) := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun ω _ => by ring
    linarith
  rw [hrew]
  refine Finset.sum_congr rfl fun ω _ => ?_
  rw [point_sq_eq_tail_integral (hsupp ω).1 (hsupp ω).2]

/-- **1-Lipschitz Tail Integral (`v1` line 1822):**
`t ↦ C(t) = ∑ ω, w ω * max (Z ω - t) 0` is 1-Lipschitz whenever `w ω ≥ 0` and `∑ w = 1`. -/
theorem tail_integral_one_lipschitz
    {Ω : Type*} [Fintype Ω] (w Z : Ω → ℝ)
    (hw_nn : ∀ ω, 0 ≤ w ω) (hw_sum : ∑ ω : Ω, w ω = 1) (t₁ t₂ : ℝ) :
    |(∑ ω : Ω, w ω * max (Z ω - t₁) 0) - (∑ ω : Ω, w ω * max (Z ω - t₂) 0)| ≤ |t₁ - t₂| := by
  have hrew : (∑ ω : Ω, w ω * max (Z ω - t₁) 0) - (∑ ω : Ω, w ω * max (Z ω - t₂) 0) =
      ∑ ω : Ω, w ω * (max (Z ω - t₁) 0 - max (Z ω - t₂) 0) := by
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun ω _ => by ring
  rw [hrew]
  calc |∑ ω : Ω, w ω * (max (Z ω - t₁) 0 - max (Z ω - t₂) 0)|
      ≤ ∑ ω : Ω, |w ω * (max (Z ω - t₁) 0 - max (Z ω - t₂) 0)| :=
        Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ ω : Ω, w ω * |t₁ - t₂| := by
        refine Finset.sum_le_sum fun ω _ => ?_
        rw [abs_mul, abs_of_nonneg (hw_nn ω)]
        apply mul_le_mul_of_nonneg_left _ (hw_nn ω)
        have hlip := abs_max_sub_max_le_abs (Z ω - t₁) (Z ω - t₂) 0
        have heq : |(Z ω - t₁) - (Z ω - t₂)| = |t₁ - t₂| := by
          rw [show (Z ω - t₁) - (Z ω - t₂) = -(t₁ - t₂) by ring, abs_neg]
        exact hlip.trans_eq heq
    _ = |t₁ - t₂| := by rw [← Finset.sum_mul, hw_sum, one_mul]

/-- Square-root second-moment stability (`v1` Section 4.3, line 1829):
for `m₁, m₂ ≥ 0`, `|√(2 * m₁) - √(2 * m₂)| ≤ √(2 * |m₁ - m₂|)`. -/
theorem abs_sqrt_two_mul_sub_le {m₁ m₂ : ℝ} (hm₁ : 0 ≤ m₁) (hm₂ : 0 ≤ m₂) :
    |Real.sqrt (2 * m₁) - Real.sqrt (2 * m₂)| ≤ Real.sqrt (2 * |m₁ - m₂|) := by
  have hsq : |Real.sqrt (2 * m₁) - Real.sqrt (2 * m₂)| ^ 2 ≤ 2 * |m₁ - m₂| := by
    rw [sq_abs]
    have hs₁ : Real.sqrt (2 * m₁) ^ 2 = 2 * m₁ := Real.sq_sqrt (by linarith)
    have hs₂ : Real.sqrt (2 * m₂) ^ 2 = 2 * m₂ := Real.sq_sqrt (by linarith)
    have hprod : Real.sqrt (2 * m₁) * Real.sqrt (2 * m₂) ≥ min (2 * m₁) (2 * m₂) := by
      rcases le_total m₁ m₂ with hle | hle
      · rw [min_eq_left (by linarith)]
        have h1 : Real.sqrt (2 * m₁) ≤ Real.sqrt (2 * m₂) := Real.sqrt_le_sqrt (by linarith)
        calc 2 * m₁ = Real.sqrt (2 * m₁) * Real.sqrt (2 * m₁) := (Real.mul_self_sqrt (by linarith)).symm
          _ ≤ Real.sqrt (2 * m₁) * Real.sqrt (2 * m₂) :=
            mul_le_mul_of_nonneg_left h1 (Real.sqrt_nonneg _)
      · rw [min_eq_right (by linarith)]
        have h1 : Real.sqrt (2 * m₂) ≤ Real.sqrt (2 * m₁) := Real.sqrt_le_sqrt (by linarith)
        calc 2 * m₂ = Real.sqrt (2 * m₂) * Real.sqrt (2 * m₂) := (Real.mul_self_sqrt (by linarith)).symm
          _ ≤ Real.sqrt (2 * m₁) * Real.sqrt (2 * m₂) :=
            mul_le_mul_of_nonneg_right h1 (Real.sqrt_nonneg _)
    rcases le_total m₁ m₂ with hle | hle
    · rw [abs_of_nonpos (by linarith)]; rw [min_eq_left (by linarith)] at hprod; nlinarith
    · rw [abs_of_nonneg (by linarith)]; rw [min_eq_right (by linarith)] at hprod; nlinarith
  have h1 := Real.sqrt_le_sqrt hsq
  rwa [Real.sqrt_sq (abs_nonneg _)] at h1

/-- **Full Tail-Mesh to Test-Distance Bound (`v1` lines 1818–1830):**
For two finitely supported laws `(w₁, Z₁)`, `(w₂, Z₂)` on `[-L, L]` (`L ≥ 0`), if their tail
integrals differ by at most `δ_mesh` on a `ρ`-dense mesh of `[-L, L]` (e.g. `δ_mesh = 8 * q_* * τ`),
then for `E := δ_mesh + 2 * ρ`:
1. `|C₁(t) - C₂(t)| ≤ E` for ALL `t ∈ [-L, L]`,
2. `|𝔼[Z₁^2] - 𝔼[Z₂^2]| ≤ 6 * L * E`, and
3. **`|√(2 * 𝔼[Z₁^2]) - √(2 * 𝔼[Z₂^2])| ≤ √(12 * L * E)`**! -/
theorem tail_mesh_to_test_distance_diff_le
    {Ω₁ Ω₂ : Type*} [Fintype Ω₁] [Fintype Ω₂]
    (w₁ Z₁ : Ω₁ → ℝ) (w₂ Z₂ : Ω₂ → ℝ)
    {L δ_mesh ρ : ℝ} (hL : 0 ≤ L) (hδ : 0 ≤ δ_mesh) (hρ : 0 ≤ ρ)
    (hw₁_nn : ∀ ω, 0 ≤ w₁ ω) (hw₁_sum : ∑ ω : Ω₁, w₁ ω = 1)
    (hw₂_nn : ∀ ω, 0 ≤ w₂ ω) (hw₂_sum : ∑ ω : Ω₂, w₂ ω = 1)
    (hsupp₁ : ∀ ω, -L ≤ Z₁ ω ∧ Z₁ ω ≤ L)
    (hsupp₂ : ∀ ω, -L ≤ Z₂ ω ∧ Z₂ ω ≤ L)
    (hmesh : ∀ t : ℝ, -L ≤ t → t ≤ L →
      ∃ t₀ : ℝ, |t - t₀| ≤ ρ ∧
        |(∑ ω : Ω₁, w₁ ω * max (Z₁ ω - t₀) 0) - (∑ ω : Ω₂, w₂ ω * max (Z₂ ω - t₀) 0)| ≤ δ_mesh) :
    let m₁ := ∑ ω : Ω₁, w₁ ω * (Z₁ ω) ^ 2
    let m₂ := ∑ ω : Ω₂, w₂ ω * (Z₂ ω) ^ 2
    |m₁ - m₂| ≤ 6 * L * (δ_mesh + 2 * ρ) ∧
    |Real.sqrt (2 * m₁) - Real.sqrt (2 * m₂)| ≤ Real.sqrt (12 * L * (δ_mesh + 2 * ρ)) := by
  intro m₁ m₂
  let C₁ : ℝ → ℝ := fun t => ∑ ω : Ω₁, w₁ ω * max (Z₁ ω - t) 0
  let C₂ : ℝ → ℝ := fun t => ∑ ω : Ω₂, w₂ ω * max (Z₂ ω - t) 0
  set E : ℝ := δ_mesh + 2 * ρ
  have hE_nn : 0 ≤ E := by dsimp [E]; linarith
  -- Step 1: Uniform bound `|C₁ t - C₂ t| ≤ E` on `[-L, L]` via 1-Lipschitz + mesh.
  have hunif : ∀ t : ℝ, -L ≤ t → t ≤ L → |C₁ t - C₂ t| ≤ E := by
    intro t ht1 ht2
    rcases hmesh t ht1 ht2 with ⟨t₀, ht₀, hdiff₀⟩
    have hL1 := tail_integral_one_lipschitz w₁ Z₁ hw₁_nn hw₁_sum t t₀
    have hL2 := tail_integral_one_lipschitz w₂ Z₂ hw₂_nn hw₂_sum t₀ t
    rw [abs_sub_comm t₀ t] at hL2
    have htri : |C₁ t - C₂ t| ≤ |C₁ t - C₁ t₀| + |C₁ t₀ - C₂ t₀| + |C₂ t₀ - C₂ t| := by
      have h1 := abs_sub_le (C₁ t) (C₁ t₀) (C₂ t)
      have h2 := abs_sub_le (C₁ t₀) (C₂ t₀) (C₂ t)
      linarith
    dsimp [C₁, C₂] at htri ⊢
    dsimp [E]
    linarith
  -- Step 2: Second-moment difference `|m₁ - m₂| ≤ 6 * L * E`.
  have hm1_eq := second_moment_eq_tail_integral w₁ Z₁ hw₁_sum hsupp₁
  have hm2_eq := second_moment_eq_tail_integral w₂ Z₂ hw₂_sum hsupp₂
  have hC1_int : IntervalIntegrable C₁ MeasureTheory.volume (-L) L :=
    (continuous_finsetSum _ fun ω _ =>
      continuous_const.mul ((continuous_const.sub continuous_id).max continuous_const)).intervalIntegrable _ _
  have hC2_int : IntervalIntegrable C₂ MeasureTheory.volume (-L) L :=
    (continuous_finsetSum _ fun ω _ =>
      continuous_const.mul ((continuous_const.sub continuous_id).max continuous_const)).intervalIntegrable _ _
  have hint_diff : |∫ t in (-L)..L, (C₁ t - C₂ t)| ≤ E * (2 * L) := by
    have hbound := intervalIntegral.norm_integral_le_of_norm_le_const (a := -L) (b := L)
      (f := fun t => C₁ t - C₂ t) (C := E) (fun t ht => by
        rw [Set.uIoc_of_le (by linarith)] at ht
        simpa [Real.norm_eq_abs] using hunif t ht.1.le ht.2)
    have h2L : |2 * L| = 2 * L := abs_of_nonneg (by linarith)
    rw [Real.norm_eq_abs, sub_neg_eq_add, ← two_mul, h2L] at hbound
    exact hbound
  have hleft_diff : |C₁ (-L) - C₂ (-L)| ≤ E := hunif (-L) le_rfl (by linarith)
  have hm_diff : |m₁ - m₂| ≤ 6 * L * E := by
    have hsub : m₁ - m₂ =
        -(2 * L) * (C₁ (-L) - C₂ (-L)) + 2 * ∫ t in (-L)..L, (C₁ t - C₂ t) := by
      have h1 : (∫ t in (-L)..L, C₁ t) - (∫ t in (-L)..L, C₂ t) =
          ∫ t in (-L)..L, (C₁ t - C₂ t) :=
        (intervalIntegral.integral_sub hC1_int hC2_int).symm
      dsimp only [m₁, m₂, C₁, C₂] at h1 ⊢
      linarith [hm1_eq, hm2_eq, h1]
    rw [hsub]
    calc |-(2 * L) * (C₁ (-L) - C₂ (-L)) + 2 * ∫ t in (-L)..L, (C₁ t - C₂ t)|
        ≤ |-(2 * L) * (C₁ (-L) - C₂ (-L))| + |2 * ∫ t in (-L)..L, (C₁ t - C₂ t)| := abs_add_le _ _
      _ = 2 * L * |C₁ (-L) - C₂ (-L)| + 2 * |∫ t in (-L)..L, (C₁ t - C₂ t)| := by
          rw [abs_mul (-(2 * L)), abs_neg, abs_of_nonneg (show 0 ≤ 2 * L by linarith),
            abs_mul (2 : ℝ), abs_of_nonneg (show (0 : ℝ) ≤ 2 by norm_num)]
      _ ≤ 2 * L * E + 2 * (E * (2 * L)) := by
          gcongr
      _ = 6 * L * E := by ring
  refine ⟨hm_diff, ?_⟩
  have hm1_nn : 0 ≤ m₁ := Finset.sum_nonneg fun ω _ => mul_nonneg (hw₁_nn ω) (sq_nonneg _)
  have hm2_nn : 0 ≤ m₂ := Finset.sum_nonneg fun ω _ => mul_nonneg (hw₂_nn ω) (sq_nonneg _)
  have hsq := abs_sqrt_two_mul_sub_le hm1_nn hm2_nn
  have h12 : 2 * |m₁ - m₂| ≤ 12 * L * E := by linarith
  exact le_trans hsq (Real.sqrt_le_sqrt h12)

/-! ### 6. Centered Busemann Finite Comparison on Actual Common-Sample Distances (`v1` 1838–1854) -/

/-- Stronger finite centered Busemann length inequality (`v1` lines 1838–1854):
`|L₁ - L₂| ≤ C₃^2 / (2 * u) + (C₃ + √L_Q) * |d₁ - d₂|`. -/
theorem busemann_length_comparison
    {L₁ L₂ d₁ d₂ L_Q C₃ u : ℝ}
    (hC₃ : 0 ≤ C₃) (hu : 1 ≤ u)
    (hd₁_nn : 0 ≤ d₁) (hd₂_nn : 0 ≤ d₂)
    (hd₁_le : d₁ ≤ C₃ + u * Real.sqrt L_Q)
    (hd₂_le : d₂ ≤ C₃ + u * Real.sqrt L_Q)
    (hB₁_lo : 0 ≤ L₁ + (d₁ ^ 2 - u ^ 2 * L_Q) / (2 * u))
    (hB₁_hi : L₁ + (d₁ ^ 2 - u ^ 2 * L_Q) / (2 * u) ≤ C₃ ^ 2 / (2 * u))
    (hB₂_lo : 0 ≤ L₂ + (d₂ ^ 2 - u ^ 2 * L_Q) / (2 * u))
    (hB₂_hi : L₂ + (d₂ ^ 2 - u ^ 2 * L_Q) / (2 * u) ≤ C₃ ^ 2 / (2 * u)) :
    |L₁ - L₂| ≤ C₃ ^ 2 / (2 * u) + (C₃ + Real.sqrt L_Q) * |d₁ - d₂| := by
  have hu_pos : 0 < u := lt_of_lt_of_le zero_lt_one hu
  set r₁ : ℝ := L₁ + (d₁ ^ 2 - u ^ 2 * L_Q) / (2 * u)
  set r₂ : ℝ := L₂ + (d₂ ^ 2 - u ^ 2 * L_Q) / (2 * u)
  have hr_diff : |r₁ - r₂| ≤ C₃ ^ 2 / (2 * u) := by
    rw [abs_le]; constructor <;> linarith
  have hsum_bound : (d₁ + d₂) / (2 * u) ≤ C₃ + Real.sqrt L_Q := by
    rw [div_le_iff₀ (by linarith)]
    have hC₃_le : C₃ ≤ u * C₃ := by nlinarith
    nlinarith [Real.sqrt_nonneg L_Q]
  have hsum_nn : 0 ≤ (d₁ + d₂) / (2 * u) := div_nonneg (by linarith) (by linarith)
  have hident : L₁ - L₂ = (r₁ - r₂) - ((d₁ + d₂) / (2 * u)) * (d₁ - d₂) := by
    simp only [r₁, r₂]; field_simp; ring
  rw [hident]
  calc |(r₁ - r₂) - ((d₁ + d₂) / (2 * u)) * (d₁ - d₂)|
      ≤ |r₁ - r₂| + |((d₁ + d₂) / (2 * u)) * (d₁ - d₂)| := abs_sub _ _
    _ = |r₁ - r₂| + ((d₁ + d₂) / (2 * u)) * |d₁ - d₂| := by
        rw [abs_mul, abs_of_nonneg hsum_nn]
    _ ≤ C₃ ^ 2 / (2 * u) + (C₃ + Real.sqrt L_Q) * |d₁ - d₂| :=
        add_le_add hr_diff (mul_le_mul_of_nonneg_right hsum_bound (abs_nonneg _))

/-- **End-to-End Finite Common-Sample Length Discrepancy (`v1` lines 1818–1854):**
Chains `tail_mesh_to_test_distance_diff_le` + middle-window errors `(5 * √2 + 2) * ξ + η_err`
on BOTH packets + `busemann_length_comparison` directly on the ACTUAL common-sample distances
`(d₁, d₂)` (no existential `happrox` premise!), yielding the exact display of `v1` line 1852:
`|L₁ - L₂| ≤ C₃^2 / (2 * u) + (C₃ + √L_Q) * (2 * ((5 * √2 + 2) * ξ + η_err) + √(12 * L * (8 * q_* * τ + 2 * ρ)))`! -/
theorem busemann_length_diff_from_tail_and_windows
    {Ω₁ Ω₂ : Type*} [Fintype Ω₁] [Fintype Ω₂]
    (w₁ Z₁ : Ω₁ → ℝ) (w₂ Z₂ : Ω₂ → ℝ)
    {L₁ L₂ d₁ d₂ L_Q C₃ u L q_star τ ρ ξ η_err : ℝ}
    (hC₃ : 0 ≤ C₃) (hu : 1 ≤ u) (hL : 0 ≤ L) (hq : 0 ≤ q_star) (hτ : 0 ≤ τ) (hρ : 0 ≤ ρ)
    (hw₁_nn : ∀ ω, 0 ≤ w₁ ω) (hw₁_sum : ∑ ω : Ω₁, w₁ ω = 1)
    (hw₂_nn : ∀ ω, 0 ≤ w₂ ω) (hw₂_sum : ∑ ω : Ω₂, w₂ ω = 1)
    (hsupp₁ : ∀ ω, -L ≤ Z₁ ω ∧ Z₁ ω ≤ L)
    (hsupp₂ : ∀ ω, -L ≤ Z₂ ω ∧ Z₂ ω ≤ L)
    (hmesh : ∀ t : ℝ, -L ≤ t → t ≤ L →
      ∃ t₀ : ℝ, |t - t₀| ≤ ρ ∧
        |(∑ ω : Ω₁, w₁ ω * max (Z₁ ω - t₀) 0) - (∑ ω : Ω₂, w₂ ω * max (Z₂ ω - t₀) 0)| ≤
          8 * q_star * τ)
    (hwin₁ : |d₁ - Real.sqrt (2 * ∑ ω : Ω₁, w₁ ω * (Z₁ ω) ^ 2)| ≤ (5 * Real.sqrt 2 + 2) * ξ + η_err)
    (hwin₂ : |d₂ - Real.sqrt (2 * ∑ ω : Ω₂, w₂ ω * (Z₂ ω) ^ 2)| ≤ (5 * Real.sqrt 2 + 2) * ξ + η_err)
    (hd₁_nn : 0 ≤ d₁) (hd₂_nn : 0 ≤ d₂)
    (hd₁_le : d₁ ≤ C₃ + u * Real.sqrt L_Q)
    (hd₂_le : d₂ ≤ C₃ + u * Real.sqrt L_Q)
    (hB₁_lo : 0 ≤ L₁ + (d₁ ^ 2 - u ^ 2 * L_Q) / (2 * u))
    (hB₁_hi : L₁ + (d₁ ^ 2 - u ^ 2 * L_Q) / (2 * u) ≤ C₃ ^ 2 / (2 * u))
    (hB₂_lo : 0 ≤ L₂ + (d₂ ^ 2 - u ^ 2 * L_Q) / (2 * u))
    (hB₂_hi : L₂ + (d₂ ^ 2 - u ^ 2 * L_Q) / (2 * u) ≤ C₃ ^ 2 / (2 * u)) :
    |L₁ - L₂| ≤
      C₃ ^ 2 / (2 * u) +
        (C₃ + Real.sqrt L_Q) *
          (2 * ((5 * Real.sqrt 2 + 2) * ξ + η_err) +
            Real.sqrt (12 * L * (8 * q_star * τ + 2 * ρ))) := by
  have htail := (tail_mesh_to_test_distance_diff_le w₁ Z₁ w₂ Z₂ hL (by positivity) hρ
    hw₁_nn hw₁_sum hw₂_nn hw₂_sum hsupp₁ hsupp₂ hmesh).2
  set t₁ : ℝ := Real.sqrt (2 * ∑ ω : Ω₁, w₁ ω * (Z₁ ω) ^ 2)
  set t₂ : ℝ := Real.sqrt (2 * ∑ ω : Ω₂, w₂ ω * (Z₂ ω) ^ 2)
  have hd_diff : |d₁ - d₂| ≤
      2 * ((5 * Real.sqrt 2 + 2) * ξ + η_err) +
        Real.sqrt (12 * L * (8 * q_star * τ + 2 * ρ)) := by
    have htri1 := abs_sub_le d₁ t₁ d₂
    have htri2 := abs_sub_le t₁ t₂ d₂
    rw [abs_sub_comm t₂ d₂] at htri2
    linarith
  have hbus := busemann_length_comparison hC₃ hu hd₁_nn hd₂_nn hd₁_le hd₂_le
    hB₁_lo hB₁_hi hB₂_lo hB₂_hi
  have hcoeff : 0 ≤ C₃ + Real.sqrt L_Q := add_nonneg hC₃ (Real.sqrt_nonneg _)
  have hmul_le := mul_le_mul_of_nonneg_left hd_diff hcoeff
  linarith

end IntegralMTBrauer
