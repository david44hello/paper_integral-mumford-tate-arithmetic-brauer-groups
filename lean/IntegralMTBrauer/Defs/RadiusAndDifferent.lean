-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import IntegralMTBrauer.Defs.GroupTheory
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

@[expose] public section

namespace IntegralMTBrauer

/-! ## Section 3: Different Bound over the Gauss Field and Uniform Radius at a Puncture -/

/-- External local-field specialization + Abrashkin input for Lemma 3.1 (`n ≥ 1`, `p > max(2, n)`):
1. Trivial wild subgroup (`L = E`) has zero different (`D = 0`).
2. Eisenstein/Hensel specialization of the Temkin-defectless monogenic extension `L/E`
   (Temkin, *Stable modification*, Assumption 6.2.1(i) & Theorem 6.3.1(iii); *Metric uniformization*,
   Example 4.2.5) produces, for arbitrarily large ramification index `e_K ≥ e₀`, a finite
   Galois extension `K'/K` of `ℚ_p` containing `μ_p` with `Gal(K'/K) ≅ wildGroup`, additive
   different `vDiff`, and last upper ramification break `u_max`, satisfying the specialization
   lower bound `D ≤ vDiff` and the upper-numbering different integral `vDiff ≤ (1 + u_max) / e_K`.
3. Abrashkin's finite-local-field theorem (Abrashkin, Theorem 4.5): whenever `wildGroup` has
   exponent dividing `p` and nilpotency class `s < p` (`wildGroup.lowerCentralSeries s = ⊥`),
   the last upper break satisfies `u_max ≤ e_K * (1 + s / (p - 1))`.
Crucially, the exponent-`p` and nilpotency-class `s ≤ n - 1` properties of `wildGroup ≤ GL_n(F_p)`
and the `e_K → ∞` limit `D ≤ 1 + (n - 1)/(p - 1)` are PROVED in Lean! -/
structure GaussFieldSpecializationInput (n p : ℕ) [Fact p.Prime] (D : ℝ) where
  /-- The wild Galois `p`-subgroup `J = Gal(L/E) ≤ GL_n(F_p)`. -/
  wildGroup : Subgroup (Matrix.GeneralLinearGroup (Fin n) (ZMod p))
  /-- `J` is a `p`-group. -/
  wildGroup_isPGroup : IsPGroup p wildGroup
  /-- When the wild extension is trivial (`J = ⊥`), the unramified extension `L/F` has
  zero different (`D = 0`). -/
  hTrivial_zero : wildGroup = ⊥ → D = 0
  /-- Specialized finite-local-field family indexed by lower bound `e₀ ≥ 1`:
  ramification index `e_K ≥ e₀`, specialized different `vDiff`, and last upper break `u_max`. -/
  specIndex : ℕ → ℕ
  specDiff : ℕ → ℝ
  specUpperBreak : ℕ → ℝ
  hspecIndex_ge : ∀ e₀ : ℕ, 0 < e₀ → e₀ ≤ specIndex e₀
  /-- Hensel/Eisenstein lower bound `D ≤ v(D_{K'/K})`. -/
  hspec_lower : ∀ e₀ : ℕ, 0 < e₀ → D ≤ specDiff e₀
  /-- Upper-numbering different integral: `v(D_{K'/K}) ≤ (1 + u_max) / e_K`. -/
  hspec_upper_integral : ∀ e₀ : ℕ, 0 < e₀ →
    specDiff e₀ ≤ (1 + specUpperBreak e₀) / (specIndex e₀ : ℝ)
  /-- Abrashkin Theorem 4.5 (finite local fields `K/ℚ_p` with `μ_p ⊂ K`):
  if `wildGroup` has exponent dividing `p` and nilpotency class `s < p`, then
  `u_max ≤ e_K * (1 + s / (p - 1))`. -/
  hAbrashkin_thm_4_5 :
    ∀ s : ℕ, s < p →
      (∀ g : wildGroup, g ^ p = 1) →
      wildGroup.lowerCentralSeries s = ⊥ →
      ∀ e₀ : ℕ, 0 < e₀ →
        specUpperBreak e₀ ≤
          (specIndex e₀ : ℝ) * (1 + (s : ℝ) / ((p : ℝ) - 1))

/-- Legendre `p`-adic factorial valuation `v_p(j!) = (j.factorial).factorization p`. -/
def padicFactVal (p j : ℕ) : ℕ :=
  (j.factorial).factorization p

/-- Explicit radius loss exponent `L_p` from Proposition 3.2:
`2n + 2` when `p = ℓ`, and `2 * C_n * v_p(|G|)` when `p ≠ ℓ`. -/
def radiusLossExponent (n ℓ p : ℕ) (cardG : ℕ) : ℝ :=
  if p = ℓ then (2 * n + 2 : ℝ)
  else (2 * tameBound n * cardG.factorization p : ℝ)

/-- External Berkovich-curve / Cohen--Temkin--Trushin input for Proposition 3.2 on a marked
finite etale `G`-torsor over `0 < |t| < a` over `ℂ_p` with `G ≤ GL_n(F_ℓ)` (`n ≥ 1`,
`ℓ > max(2, n)`) and inertia order `e ∈ {1, ℓ}`.
Captures ONLY the outside inputs (CTT genus formula, CTT `D ≤ v_p(|G|)` for `p ≠ ℓ`,
Hilbert's lower-numbering different formula at the first positive slope with faithful tame
action inside `N_{GL_n(F_ℓ)}(P)`, and Kummer/gluing extension on disks with `m = e`).
All slope lower bounds (`D' ≥ 1/(2e)` and `D'_+ ≥ 1/(2 C_n)`), monotonicity, integration lengths
(`≤ 2n` and `≤ 2 C_n v_p(|G|)`), Legendre Kummer convergence (`η = p^{-p/(p-1)}`), and total
radius loss (`L_p`) are proved in Lean. -/
structure MarkedTorsorRadiusInput
    (n ℓ p : ℕ) [Fact ℓ.Prime] [Fact p.Prime]
    (a : ℝ) (e : ℕ)
    (G : Subgroup (Matrix.GeneralLinearGroup (Fin n) (ZMod ℓ))) where
  /-- Outer radius positivity. -/
  ha : 0 < a
  /-- Inertia order `e = 1` or `e = ℓ`. -/
  he : e = 1 ∨ e = ℓ
  /-- Different function `D(u) = -log_p δ_f(y)` on logarithmic radii `u < log_p a`. -/
  D : ℝ → ℝ
  /-- Right slope `D'_+(u)` on generic cuts. -/
  Dslope : ℝ → ℝ
  /-- Component degree `m(u)` above the closed disk of radius `p^u`. -/
  compDeg : ℝ → ℕ
  /-- Innermost logarithmic radius `u_join ≤ log_p a` where `compDeg u = e` for all `u < u_join`
  and `compDeg u > e` for `u ∈ (u_join, log_p a)` (or `u_join = log_p a` if `m = e` throughout). -/
  u_join : ℝ
  hu_join_le : u_join ≤ Real.log a / Real.log p
  hcompDeg_below : ∀ u, u < u_join → compDeg u = e
  hcompDeg_above : ∀ u, u_join < u → u < Real.log a / Real.log p → e < compDeg u
  /-- Initial value of `D` at `u_join` is at least `v_p(e)` (`1` if `e = p`, `0` otherwise). -/
  hD_init : (if e = p then (1 : ℝ) else 0) ≤ D u_join
  /-- Integral comparison (piecewise-linear fundamental theorem of calculus):
  if `Dslope u ≥ c` on `(u_join, log_p a)` for `c ≥ 0` and `u_join < log_p a`, then
  `c * (log_p a - u_join) ≤ D_sup - D(u_join)` for an upper bound `D_sup` of `D`. -/
  hD_upper : ℝ
  hD_integral :
    ∀ c : ℝ, 0 ≤ c →
      (∀ u, u_join < u → u < Real.log a / Real.log p → c ≤ Dslope u) →
      c * (Real.log a / Real.log p - u_join) ≤ hD_upper - D u_join
  /-- CTT genus formula (Theorem 6.2.3) at every generic cut `u ∈ (u_join, log_p a)` for the
  actual component degree `m = compDeg u`:
  `2g - 2 = -2m + m - m/e + m - b + m D'(u)` with `e ∣ m`, `g ≥ 0`, `b ≥ 1`. -/
  hCTT_genus :
    ∀ u, u_join < u → u < Real.log a / Real.log p →
      ∃ (g b : ℕ), e ∣ compDeg u ∧ 1 ≤ b ∧
        (2 * (g : ℝ) - 2) =
          -(compDeg u : ℝ) / (e : ℝ) - (b : ℝ) + (compDeg u : ℝ) * Dslope u
  /-- CTT annulus genus formula (Theorem 6.2.3) between two generic cuts `u₁ < u₂`:
  `m' (D'(u₂) - D'(u₁)) = 2g' + b' - 2` with `m' ≥ 1`, `g' ≥ 0`, `b' ≥ 2`. -/
  hCTT_annulus :
    ∀ u₁ u₂, u_join ≤ u₁ → u₁ < u₂ → u₂ < Real.log a / Real.log p →
      ∃ (m' g' b' : ℕ), 0 < m' ∧ 2 ≤ b' ∧
        (m' : ℝ) * (Dslope u₂ - Dslope u₁) = 2 * (g' : ℝ) + (b' : ℝ) - 2
  /-- At `p = ℓ`, `hD_upper` satisfies the Gauss specialization input (Lemma 3.1). -/
  hUpper_eq : p = ℓ → GaussFieldSpecializationInput n p hD_upper
  /-- At `p ≠ ℓ`, CTT Theorem 4.2.6(i) bounds `D` by `v_p(|G|)`. -/
  hUpper_ne : p ≠ ℓ → hD_upper ≤ ((Nat.card G).factorization p : ℝ)
  /-- At `p ≠ ℓ`, if `u_join < log_p a` and there is a first positive slope at `u_join`,
  Hilbert's lower-numbering formula gives a nontrivial `p`-subgroup `P ≤ GL_n(F_ℓ)`,
  tame quotient order `t₀ ≥ 1` coprime to `p`, and first break `j ≥ 1` with
  `t₀ / gcd(t₀, j)` dividing `|normalizerAutImage P|` and
  `t₀ * |P| * Dslope u_join ≥ j * (|P| - 1)`. -/
  hHilbert_tame :
    p ≠ ℓ → u_join < Real.log a / Real.log p →
      ∃ (P : Subgroup (Matrix.GeneralLinearGroup (Fin n) (ZMod ℓ)))
        (t₀ j : ℕ),
        IsPGroup p P ∧
        2 ≤ Nat.card P ∧
        0 < t₀ ∧
        Nat.Coprime p t₀ ∧
        1 ≤ j ∧
        (t₀ / Nat.gcd t₀ j) ∣ Nat.card (normalizerAutImage P) ∧
        (t₀ : ℝ) * (Nat.card P : ℝ) * Dslope u_join ≥
          (j : ℝ) * ((Nat.card P : ℝ) - 1)
  /-- Predicate asserting that the marking extends to `0 < |t| < r` (in the original coordinate
  `t` before any growing-degree root extraction). -/
  MarkingExtends : ℝ → Prop
  /-- Kummer + affinoid gluing extension criterion:
  if `log_p a - u_join ≤ δ₀`, then the marking extends to `0 < |t| < a * p^{-(δ₀ + δ_K)}`,
  where `δ_K = 0` when `p ≠ ℓ ∨ e = 1`, and when `p = ℓ ∧ e = p`, any `δ_K ≥ 0` satisfying
  the power-series convergence bound `∀ j ≥ 1, j + v_p(j!) ≤ δ_K * j` suffices. -/
  hKummer_extend :
    ∀ δ₀ δ_K : ℝ,
      0 ≤ δ₀ → 0 ≤ δ_K →
      Real.log a / Real.log p - u_join ≤ δ₀ →
      ((p = ℓ ∧ e = p) → ∀ j : ℕ, 1 ≤ j → (j + padicFactVal p j : ℝ) ≤ δ_K * (j : ℝ)) →
      MarkingExtends (a * (p : ℝ) ^ (-(δ₀ + δ_K)))

end IntegralMTBrauer
