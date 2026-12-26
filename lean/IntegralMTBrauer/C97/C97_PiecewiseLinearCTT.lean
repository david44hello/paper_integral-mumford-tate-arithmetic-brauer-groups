-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import IntegralMTBrauer.Defs.RadiusAndDifferent
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Tactic

@[expose] public section

namespace IntegralMTBrauer

/-! ## C97 Bridge (Proposition 3.2 — Piecewise-Linear CTT Integral Deduction)

Eliminates `hD_integral` as a raw integral-comparison hypothesis on Berkovich radial different
functions `D : ℝ → ℝ` by proving the fundamental theorem of calculus directly on any finite
piecewise-linear breakpoint grid `u_join = t 0 < t 1 < ... < t m = b` where on each open
subinterval `(t i, t (i + 1))` the function `D` is affine with slope equal to `Dslope` at the
midpoint `(t i + t (i + 1)) / 2` (or any interior generic cut). -/

/-- Telescoping identity on a finite grid `t : Fin (m + 1) → ℝ`:
`∑_{i : Fin m} (D (t i.succ) - D (t i.castSucc)) = D (t (Fin.last m)) - D (t 0)`. -/
theorem fin_grid_telescope {m : ℕ} (t : Fin (m + 1) → ℝ) (D : ℝ → ℝ) :
    Finset.univ.sum (fun i : Fin m => D (t i.succ) - D (t i.castSucc)) =
      D (t (Fin.last m)) - D (t 0) := by
  induction m with
  | zero =>
    simp [Fin.last]
  | succ k ih =>
    rw [Fin.sum_univ_castSucc]
    have hih := ih (fun j : Fin (k + 1) => t j.castSucc)
    have hcast : ∀ i : Fin k,
        D (t i.castSucc.succ) - D (t i.castSucc.castSucc) =
          D (t i.succ.castSucc) - D (t i.castSucc.castSucc) := fun i => rfl
    simp only [hcast]
    rw [hih]
    have hzero : (Fin.castSucc (0 : Fin (k + 1))) = (0 : Fin (k + 2)) := rfl
    have hsucc : (Fin.last k).succ = Fin.last (k + 1) := rfl
    rw [hzero, hsucc]
    ring

/-- **Derived `hD_integral` from Finite Piecewise-Linearity of the Radial Different:**
If `D : ℝ → ℝ` is bounded above by `hD_upper` at `b` (`D b ≤ hD_upper`) and piecewise-linear on
a finite strictly increasing breakpoint grid `u_join = t 0 < t 1 < ... < t m = b` (with slope
`Dslope` on each open piece), then for EVERY `c ≥ 0` such that `c ≤ Dslope u` on `(u_join, b)`,
we have `c * (b - u_join) ≤ hD_upper - D u_join`! -/
theorem ctt_integral_of_piecewise_linear
    {u_join b hD_upper : ℝ}
    (D Dslope : ℝ → ℝ)
    (hub_le : u_join ≤ b)
    (hD_upper_bound : D b ≤ hD_upper)
    (hPL : u_join < b →
      ∃ (m : ℕ) (t : Fin (m + 1) → ℝ),
        t 0 = u_join ∧
        t (Fin.last m) = b ∧
        (∀ i : Fin m, t i.castSucc < t i.succ) ∧
        (∀ i : Fin m,
          ∃ u : ℝ, t i.castSucc < u ∧ u < t i.succ ∧
            D (t i.succ) - D (t i.castSucc) = Dslope u * (t i.succ - t i.castSucc))) :
    ∀ c : ℝ, 0 ≤ c →
      (∀ u, u_join < u → u < b → c ≤ Dslope u) →
      c * (b - u_join) ≤ hD_upper - D u_join := by
  intro c _hc hslope
  rcases eq_or_lt_of_le hub_le with rfl | hlt
  · simp only [sub_self, mul_zero]
    linarith
  · rcases hPL hlt with ⟨m, t, ht0, htb, hinc, hpiece⟩
    -- Monotonicity of the grid endpoints: `t 0 ≤ t j` and `t j ≤ t (Fin.last m)`.
    have hmono : ∀ a b' : Fin (m + 1), a ≤ b' → t a ≤ t b' := by
      intro a b' hab
      have hstep : ∀ k : ℕ, (hk : a.val + k ≤ b'.val) →
          t a ≤ t ⟨a.val + k, lt_of_le_of_lt hk b'.isLt⟩ := by
        intro k
        induction k with
        | zero =>
          intro _
          simp
        | succ k ih =>
          intro hk
          have hprev := ih (by omega)
          let idx : Fin m := ⟨a.val + k, by omega⟩
          have h1 : t idx.castSucc < t idx.succ := hinc idx
          exact le_trans hprev h1.le
      have hfin := hstep (b'.val - a.val) (by omega)
      have heq : (⟨a.val + (b'.val - a.val), lt_of_le_of_lt (by omega) b'.isLt⟩ : Fin (m + 1)) = b' := by
        ext; dsimp; omega
      rwa [heq] at hfin
    have hterm : ∀ i : Fin m,
        c * (t i.succ - t i.castSucc) ≤ D (t i.succ) - D (t i.castSucc) := by
      intro i
      rcases hpiece i with ⟨u, hu1, hu2, hD_eq⟩
      have hu_gt : u_join < u := by
        rw [← ht0]
        exact lt_of_le_of_lt (hmono 0 i.castSucc (Fin.zero_le _)) hu1
      have hu_lt : u < b := by
        rw [← htb]
        exact lt_of_lt_of_le hu2 (hmono i.succ (Fin.last m) (Fin.le_last _))
      have hlen : 0 ≤ t i.succ - t i.castSucc := sub_nonneg.mpr (hinc i).le
      rw [hD_eq]
      exact mul_le_mul_of_nonneg_right (hslope u hu_gt hu_lt) hlen
    have hsum_le :
        Finset.univ.sum (fun i : Fin m => c * (t i.succ - t i.castSucc)) ≤
          Finset.univ.sum (fun i : Fin m => D (t i.succ) - D (t i.castSucc)) :=
      Finset.sum_le_sum (fun i _ => hterm i)
    have hlhs :
        Finset.univ.sum (fun i : Fin m => c * (t i.succ - t i.castSucc)) =
          c * (b - u_join) := by
      have ht := fin_grid_telescope t id
      simp only [id_eq] at ht
      rw [← Finset.mul_sum, ht, ht0, htb]
    have hrhs :
        Finset.univ.sum (fun i : Fin m => D (t i.succ) - D (t i.castSucc)) =
          D b - D u_join := by
      rw [fin_grid_telescope t D, ht0, htb]
    rw [hlhs, hrhs] at hsum_le
    linarith

/-- **Open-Endpoint Piecewise-Linear CTT Integral Deduction (`v1` line 504):**
Matches the Berkovich radial different setting where `D` is piecewise-linear on every smaller
closed disk `[u_join, b']` (`u_join < b' < b = log a / log p`) with `D b' ≤ hD_upper`,
letting `b' ↑ b` to deduce `c * (b - u_join) ≤ hD_upper - D u_join` without requiring
`D` to be evaluated at the open endpoint `b`! -/
theorem ctt_integral_of_open_piecewise_linear
    {u_join b hD_upper : ℝ}
    (D Dslope : ℝ → ℝ)
    (hub_lt : u_join < b)
    (hD_upper_bound : ∀ b' : ℝ, u_join < b' → b' < b → D b' ≤ hD_upper)
    (hPL : ∀ b' : ℝ, u_join < b' → b' < b →
      ∃ (m : ℕ) (t : Fin (m + 1) → ℝ),
        t 0 = u_join ∧
        t (Fin.last m) = b' ∧
        (∀ i : Fin m, t i.castSucc < t i.succ) ∧
        (∀ i : Fin m,
          ∃ u : ℝ, t i.castSucc < u ∧ u < t i.succ ∧
            D (t i.succ) - D (t i.castSucc) = Dslope u * (t i.succ - t i.castSucc))) :
    ∀ c : ℝ, 0 ≤ c →
      (∀ u, u_join < u → u < b → c ≤ Dslope u) →
      c * (b - u_join) ≤ hD_upper - D u_join := by
  intro c hc hslope
  have hbound : ∀ b' : ℝ, u_join < b' → b' < b →
      c * (b' - u_join) ≤ hD_upper - D u_join := by
    intro b' hb1 hb2
    exact ctt_integral_of_piecewise_linear D Dslope hb1.le (hD_upper_bound b' hb1 hb2)
      (fun _ => hPL b' hb1 hb2) c hc (fun u hu1 hu2 => hslope u hu1 (lt_trans hu2 hb2))
  rcases eq_or_lt_of_le hc with rfl | hc_pos
  · have hmid1 : u_join < (u_join + b) / 2 := by linarith
    have hmid2 : (u_join + b) / 2 < b := by linarith
    have hm := hbound ((u_join + b) / 2) hmid1 hmid2
    simpa using hm
  · by_contra hgt
    push Not at hgt
    set gap : ℝ := c * (b - u_join) - (hD_upper - D u_join)
    have hgap_pos : 0 < gap := sub_pos.mpr hgt
    set δ : ℝ := min ((b - u_join) / 2) (gap / (2 * c))
    have hδ_pos : 0 < δ := lt_min (by linarith) (div_pos hgap_pos (by positivity))
    have hδ1 : δ ≤ (b - u_join) / 2 := min_le_left _ _
    have hδ2 : δ ≤ gap / (2 * c) := min_le_right _ _
    have hb'1 : u_join < b - δ := by linarith
    have hb'2 : b - δ < b := by linarith
    have hle := hbound (b - δ) hb'1 hb'2
    have hcδ : c * δ ≤ gap / 2 := by
      calc c * δ ≤ c * (gap / (2 * c)) := mul_le_mul_of_nonneg_left hδ2 hc_pos.le
        _ = gap / 2 := by field_simp
    have hcalc : c * ((b - δ) - u_join) = c * (b - u_join) - c * δ := by ring
    linarith

/-- Degenerate-safe wrapper allowing `u_join ≤ b` when `D u_join ≤ hD_upper` is also known. -/
theorem ctt_integral_of_open_piecewise_linear_le
    {u_join b hD_upper : ℝ}
    (D Dslope : ℝ → ℝ)
    (hub_le : u_join ≤ b)
    (hD_start : D u_join ≤ hD_upper)
    (hD_upper_bound : ∀ b' : ℝ, u_join < b' → b' < b → D b' ≤ hD_upper)
    (hPL : ∀ b' : ℝ, u_join < b' → b' < b →
      ∃ (m : ℕ) (t : Fin (m + 1) → ℝ),
        t 0 = u_join ∧
        t (Fin.last m) = b' ∧
        (∀ i : Fin m, t i.castSucc < t i.succ) ∧
        (∀ i : Fin m,
          ∃ u : ℝ, t i.castSucc < u ∧ u < t i.succ ∧
            D (t i.succ) - D (t i.castSucc) = Dslope u * (t i.succ - t i.castSucc))) :
    ∀ c : ℝ, 0 ≤ c →
      (∀ u, u_join < u → u < b → c ≤ Dslope u) →
      c * (b - u_join) ≤ hD_upper - D u_join := by
  rcases eq_or_lt_of_le hub_le with rfl | hlt
  · intro c _ _
    simp only [sub_self, mul_zero]
    linarith
  · exact ctt_integral_of_open_piecewise_linear D Dslope hlt hD_upper_bound hPL

/-- **Cofinal-Cut Piecewise-Linear CTT Integral Deduction (`v1` lines 504 & 554–556):**
Only requires piecewise-linearity and the uniform upper bound `D b' ≤ hD_upper` on a cofinal
family of smaller cuts `b' < b` (e.g., type-2 cuts where the Gauss specialization estimate
applies directly to `D b'`), NEVER requiring `hD_upper` to be attained at any cut or evaluated
at the open endpoint `b`. -/
theorem ctt_integral_of_cofinal_piecewise_linear
    {u_join b hD_upper : ℝ}
    (D Dslope : ℝ → ℝ)
    (hub_lt : u_join < b)
    (hcofinal : ∀ b₀ : ℝ, u_join < b₀ → b₀ < b →
      ∃ b' : ℝ, b₀ ≤ b' ∧ b' < b ∧
        D b' ≤ hD_upper ∧
        ∃ (m : ℕ) (t : Fin (m + 1) → ℝ),
          t 0 = u_join ∧
          t (Fin.last m) = b' ∧
          (∀ i : Fin m, t i.castSucc < t i.succ) ∧
          (∀ i : Fin m,
            ∃ u : ℝ, t i.castSucc < u ∧ u < t i.succ ∧
              D (t i.succ) - D (t i.castSucc) = Dslope u * (t i.succ - t i.castSucc))) :
    ∀ c : ℝ, 0 ≤ c →
      (∀ u, u_join < u → u < b → c ≤ Dslope u) →
      c * (b - u_join) ≤ hD_upper - D u_join := by
  intro c hc hslope
  have hbound : ∀ b₀ : ℝ, u_join < b₀ → b₀ < b →
      c * (b₀ - u_join) ≤ hD_upper - D u_join := by
    intro b₀ hb1 hb2
    rcases hcofinal b₀ hb1 hb2 with ⟨b', hb0_le, hb'_lt, hDb', hgrid⟩
    have hb'_gt : u_join < b' := lt_of_lt_of_le hb1 hb0_le
    have hle' := ctt_integral_of_piecewise_linear D Dslope hb'_gt.le hDb'
      (fun _ => hgrid) c hc (fun u hu1 hu2 => hslope u hu1 (lt_trans hu2 hb'_lt))
    have hmono : c * (b₀ - u_join) ≤ c * (b' - u_join) :=
      mul_le_mul_of_nonneg_left (by linarith) hc
    exact le_trans hmono hle'
  rcases eq_or_lt_of_le hc with rfl | hc_pos
  · have hm := hbound ((u_join + b) / 2) (by linarith) (by linarith)
    simpa using hm
  · by_contra hgt
    push Not at hgt
    set gap : ℝ := c * (b - u_join) - (hD_upper - D u_join)
    have hgap_pos : 0 < gap := sub_pos.mpr hgt
    set δ : ℝ := min ((b - u_join) / 2) (gap / (2 * c))
    have hδ_pos : 0 < δ := lt_min (by linarith) (div_pos hgap_pos (by positivity))
    have hδ1 : δ ≤ (b - u_join) / 2 := min_le_left _ _
    have hδ2 : δ ≤ gap / (2 * c) := min_le_right _ _
    have hle := hbound (b - δ) (by linarith) (by linarith)
    have hcδ : c * δ ≤ gap / 2 := by
      calc c * δ ≤ c * (gap / (2 * c)) := mul_le_mul_of_nonneg_left hδ2 hc_pos.le
        _ = gap / 2 := by field_simp
    have hcalc : c * ((b - δ) - u_join) = c * (b - u_join) - c * δ := by ring
    linarith

end IntegralMTBrauer
