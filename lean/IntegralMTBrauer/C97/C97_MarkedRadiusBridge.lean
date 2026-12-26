-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import IntegralMTBrauer.Defs.GroupTheory
public import IntegralMTBrauer.Defs.RadiusAndDifferent
import IntegralMTBrauer.Proofs.P2_TameAction
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Data.Nat.Factorization.Basic
public import Mathlib.Topology.Connected.Basic

@[expose] public section

namespace IntegralMTBrauer

/-! ## C97 Bridge (Proposition 3.2, v1 lines 571--654):
1. `p ≠ ℓ` first-break slope lower bound `D'_+(u) ≥ 1 / (2 * tameBound n)` derived directly
   from `lem_3_3_tame_action` and Hilbert's lower-numbering formula;
2. Exact `p`-adic binomial coefficient denominator bound `j + v_p(j!) ≤ j * p / (p - 1)` and
   termwise power-series decay `p^{j + v_p(j!)} * (η * ρ_w)^j ≤ ρ_w^j → 0` for
   `(1 + w(t))^{1/p}` on the disk of radius `η * ρ` (`η = p^{-p/(p-1)}`), plus `2n + p/(p-1) ≤ 2n + 2`;
3. Clopen equalizer uniqueness on any connected overlap disk `U` (`v1` lines 644--648). -/

/-- **C97 Bridge Theorem (Proposition 3.2, v1 lines 571--585):**
Directly invoking the unconditional pure-Mathlib `lem_3_3_tame_action`, from a nontrivial
`p`-subgroup `P ≤ GL_n(F_ℓ)` (`p ≠ ℓ`, `|P| ≥ 2`), tame quotient order `t₀ ≥ 1` coprime to `p`,
first upper break `j ≥ 1` with `(t₀ / gcd(t₀, j)) ∣ |normalizerAutImage P|`, and Hilbert's
lower-numbering formula `t₀ * |P| * D'_+ ≥ j * (|P| - 1)`, we prove
  `1 / (2 * tameBound n) ≤ D'_+`. -/
theorem first_break_slope_from_tame_action
    {n p ℓ : ℕ} [Fact p.Prime] [Fact ℓ.Prime] (hpℓ : p ≠ ℓ)
    (P : Subgroup (Matrix.GeneralLinearGroup (Fin n) (ZMod ℓ)))
    (hP : IsPGroup p P) (hP2 : 2 ≤ Nat.card P)
    {t₀ j : ℕ} (ht₀ : 0 < t₀) (hcop : Nat.Coprime p t₀) (hj : 1 ≤ j)
    (hdvd : (t₀ / Nat.gcd t₀ j) ∣ Nat.card (normalizerAutImage P))
    {Dslope : ℝ}
    (hHilbert : (t₀ : ℝ) * (Nat.card P : ℝ) * Dslope ≥ (j : ℝ) * ((Nat.card P : ℝ) - 1)) :
    (1 : ℝ) / (2 * (tameBound n : ℝ)) ≤ Dslope := by
  have htame := lem_3_3_tame_action_proof hpℓ P hP
  -- `t₀ / gcd(t₀, j)` is coprime to `p` and divides `|normalizerAutImage P|`, so it divides
  -- `primeToPPart p |normalizerAutImage P| ≤ tameBound n`.
  have hgcd_pos : 0 < Nat.gcd t₀ j := Nat.gcd_pos_of_pos_left j ht₀
  have hdiv_cop : Nat.Coprime p (t₀ / Nat.gcd t₀ j) :=
    hcop.coprime_dvd_right (Nat.div_dvd_of_dvd (Nat.gcd_dvd_left t₀ j))
  have hcard_pos : 0 < Nat.card (normalizerAutImage P) := Nat.card_pos
  have hptp_pos : 0 < primeToPPart p (Nat.card (normalizerAutImage P)) := by
    unfold primeToPPart
    exact Nat.div_pos (Nat.ordProj_le p (Nat.card_pos.ne'))
      (Nat.pow_pos (Fact.out : Nat.Prime p).pos)
  have hdiv_le_ptp : t₀ / Nat.gcd t₀ j ≤ primeToPPart p (Nat.card (normalizerAutImage P)) := by
    apply Nat.le_of_dvd hptp_pos
    unfold primeToPPart
    have hprod : p ^ ((Nat.card (normalizerAutImage P)).factorization p) *
        (Nat.card (normalizerAutImage P) /
          p ^ ((Nat.card (normalizerAutImage P)).factorization p)) =
        Nat.card (normalizerAutImage P) :=
      Nat.mul_div_cancel' (Nat.ordProj_dvd _ _)
    have hcop_pow : Nat.Coprime (t₀ / Nat.gcd t₀ j)
        (p ^ ((Nat.card (normalizerAutImage P)).factorization p)) :=
      (hdiv_cop.symm).pow_right _
    rw [← hprod] at hdvd
    exact hcop_pow.dvd_of_dvd_mul_left hdvd
  have hdiv_le : t₀ / Nat.gcd t₀ j ≤ tameBound n := hdiv_le_ptp.trans htame
  -- Hence `t₀ = (t₀ / gcd(t₀, j)) * gcd(t₀, j) ≤ tameBound n * j`.
  have ht₀_le : t₀ ≤ tameBound n * j := by
    have h1 : t₀ = (t₀ / Nat.gcd t₀ j) * Nat.gcd t₀ j :=
      (Nat.div_mul_cancel (Nat.gcd_dvd_left t₀ j)).symm
    have h2 : Nat.gcd t₀ j ≤ j := Nat.le_of_dvd (Nat.lt_of_lt_of_le Nat.zero_lt_one hj)
      (Nat.gcd_dvd_right t₀ j)
    calc t₀ = (t₀ / Nat.gcd t₀ j) * Nat.gcd t₀ j := h1
      _ ≤ tameBound n * j := Nat.mul_le_mul hdiv_le h2
  -- Also `|P| - 1 ≥ |P| / 2`, so `2 * (|P| - 1) ≥ |P|`.
  have hP_half : (Nat.card P : ℝ) ≤ 2 * ((Nat.card P : ℝ) - 1) := by
    have : (2 : ℝ) ≤ (Nat.card P : ℝ) := by exact_mod_cast hP2
    linarith
  have htame_pos : (0 : ℝ) < (tameBound n : ℝ) := by
    unfold tameBound
    exact_mod_cast Nat.mul_pos (Nat.factorial_pos n) (Nat.factorial_pos ((Nat.factorial n) ^ 2))
  have ht₀_pos : (0 : ℝ) < (t₀ : ℝ) := Nat.cast_pos.mpr ht₀
  have hP_pos : (0 : ℝ) < (Nat.card P : ℝ) := by
    have : (2 : ℝ) ≤ (Nat.card P : ℝ) := by exact_mod_cast hP2
    linarith
  have hj_pos : (0 : ℝ) < (j : ℝ) := by exact_mod_cast (Nat.lt_of_lt_of_le Nat.zero_lt_one hj)
  have ht₀_le_R : (t₀ : ℝ) ≤ (tameBound n : ℝ) * (j : ℝ) := by exact_mod_cast ht₀_le
  rw [div_le_iff₀ (by positivity)]
  have h1 : (t₀ : ℝ) * (Nat.card P : ℝ) ≤
      (2 * (tameBound n : ℝ)) * ((j : ℝ) * ((Nat.card P : ℝ) - 1)) := by
    have hmul := mul_le_mul ht₀_le_R hP_half hP_pos.le (by positivity)
    linarith
  have h2 : (2 * (tameBound n : ℝ)) * ((j : ℝ) * ((Nat.card P : ℝ) - 1)) ≤
      (2 * (tameBound n : ℝ)) * ((t₀ : ℝ) * (Nat.card P : ℝ) * Dslope) :=
    mul_le_mul_of_nonneg_left hHilbert (by positivity)
  have h3 : (t₀ : ℝ) * (Nat.card P : ℝ) * 1 ≤
      (t₀ : ℝ) * (Nat.card P : ℝ) * (Dslope * (2 * (tameBound n : ℝ))) := by
    linarith
  exact le_of_mul_le_mul_left h3 (mul_pos ht₀_pos hP_pos)

/-- **C97 Bridge Theorem (Proposition 3.2, v1 lines 630--637):**
For any prime `p` and `j ≥ 1`:
1. The numerator product `∏_{i=0}^{j-1} (1 - i * p)` of `binom(1/p, j)` is congruent to `1 mod p`,
   hence coprime to `p` (contributing zero to `v_p(binom(1/p, j))`);
2. The `p`-adic denominator exponent `j + v_p(j!)` satisfies `j + v_p(j!) ≤ j * p / (p - 1)`;
3. Setting `η = p^{-p/(p-1)}`, for any `0 ≤ ρ_w < 1`, the `j`-th term of `(1 + w(t))^{1/p}`
   on the disk `|t| ≤ η * ρ` (where `‖w‖_{ηρ} ≤ η * ρ_w`) satisfies
   `p^{j + v_p(j!)} * (η * ρ_w)^j ≤ ρ_w^j`, which tends to `0` as `j → ∞`;
4. Total logarithmic radius loss at `p = ℓ` satisfies `2n + (if e = p then p/(p-1) else 0) ≤ 2n + 2`. -/
theorem kummer_binomial_p_adic_convergence
    {p : ℕ} [Fact p.Prime] :
    (∀ j : ℕ, (Finset.range j).prod (fun i => ((1 : ZMod p) - (i : ZMod p) * (p : ZMod p))) = 1) ∧
    (∀ j : ℕ, ((j + padicFactVal p j : ℕ) : ℝ) ≤ (j : ℝ) * ((p : ℝ) / ((p : ℝ) - 1))) ∧
    (∀ ρ_w : ℝ, 0 ≤ ρ_w → ρ_w < 1 →
      (∀ j : ℕ,
        (p : ℝ) ^ ((j + padicFactVal p j : ℕ) : ℝ) *
          ((p : ℝ) ^ (-((p : ℝ) / ((p : ℝ) - 1))) * ρ_w) ^ j ≤ ρ_w ^ j) ∧
      Filter.Tendsto (fun j : ℕ =>
        (p : ℝ) ^ ((j + padicFactVal p j : ℕ) : ℝ) *
          ((p : ℝ) ^ (-((p : ℝ) / ((p : ℝ) - 1))) * ρ_w) ^ j)
        Filter.atTop (nhds 0)) ∧
    (∀ (n e : ℕ),
      (2 * n : ℝ) + (if e = p then (p : ℝ) / ((p : ℝ) - 1) else 0) ≤ (2 * n + 2 : ℝ)) := by
  have hp : Nat.Prime p := Fact.out
  have hp2 : 2 ≤ p := hp.two_le
  have hp_pos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast hp.pos
  have hp1_pos : (0 : ℝ) < (p : ℝ) - 1 := by
    have : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp2
    linarith
  have h1 : ∀ j : ℕ,
      (Finset.range j).prod (fun i => ((1 : ZMod p) - (i : ZMod p) * (p : ZMod p))) = 1 := by
    intro j
    refine Finset.prod_eq_one (fun i _ => ?_)
    simp
  have h2 : ∀ j : ℕ, ((j + padicFactVal p j : ℕ) : ℝ) ≤ (j : ℝ) * ((p : ℝ) / ((p : ℝ) - 1)) := by
    intro j
    have hleg : (padicFactVal p j : ℝ) ≤ (j : ℝ) / ((p : ℝ) - 1) := by
      unfold padicFactVal
      have hnat : (j.factorial.factorization p) * (p - 1) ≤ j := by
        have hle := Nat.factorization_factorial_le_div_pred (p := p) (n := j) hp
        exact (Nat.le_div_iff_mul_le (Nat.sub_pos_of_lt hp.one_lt)).mp hle
      have hreal : ((j.factorial.factorization p : ℕ) : ℝ) * ((p : ℝ) - 1) ≤ (j : ℝ) := by
        have hsub : ((p - 1 : ℕ) : ℝ) = (p : ℝ) - 1 := by
          rw [Nat.cast_sub hp.one_lt.le]; simp
        rw [← hsub]
        exact_mod_cast hnat
      exact (le_div_iff₀ hp1_pos).mpr hreal
    push_cast
    have hsplit : (j : ℝ) * ((p : ℝ) / ((p : ℝ) - 1)) = (j : ℝ) + (j : ℝ) / ((p : ℝ) - 1) := by
      field_simp [hp1_pos.ne']
      ring
    linarith
  have h3 : ∀ ρ_w : ℝ, 0 ≤ ρ_w → ρ_w < 1 →
      (∀ j : ℕ,
        (p : ℝ) ^ ((j + padicFactVal p j : ℕ) : ℝ) *
          ((p : ℝ) ^ (-((p : ℝ) / ((p : ℝ) - 1))) * ρ_w) ^ j ≤ ρ_w ^ j) ∧
      Filter.Tendsto (fun j : ℕ =>
        (p : ℝ) ^ ((j + padicFactVal p j : ℕ) : ℝ) *
          ((p : ℝ) ^ (-((p : ℝ) / ((p : ℝ) - 1))) * ρ_w) ^ j)
        Filter.atTop (nhds 0) := by
    intro ρ_w hρ0 hρ1
    have hterm : ∀ j : ℕ,
        (p : ℝ) ^ ((j + padicFactVal p j : ℕ) : ℝ) *
          ((p : ℝ) ^ (-((p : ℝ) / ((p : ℝ) - 1))) * ρ_w) ^ j ≤ ρ_w ^ j := by
      intro j
      rw [mul_pow, ← mul_assoc]
      have hpow_j : ((p : ℝ) ^ (-((p : ℝ) / ((p : ℝ) - 1)))) ^ j =
          (p : ℝ) ^ (-((j : ℝ) * ((p : ℝ) / ((p : ℝ) - 1)))) := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul hp_pos.le]
        congr 1; ring
      rw [hpow_j, ← Real.rpow_add hp_pos]
      have hexp_le : ((j + padicFactVal p j : ℕ) : ℝ) +
          (-((j : ℝ) * ((p : ℝ) / ((p : ℝ) - 1)))) ≤ 0 := by linarith [h2 j]
      have hfactor_le : (p : ℝ) ^ (((j + padicFactVal p j : ℕ) : ℝ) +
          (-((j : ℝ) * ((p : ℝ) / ((p : ℝ) - 1))))) ≤ 1 := by
        have hp_ge1 : (1 : ℝ) ≤ (p : ℝ) := by
          have : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp2
          linarith
        calc _ ≤ (p : ℝ) ^ (0 : ℝ) := Real.rpow_le_rpow_of_exponent_le hp_ge1 hexp_le
          _ = 1 := Real.rpow_zero _
      calc _ ≤ 1 * ρ_w ^ j := mul_le_mul_of_nonneg_right hfactor_le (pow_nonneg hρ0 j)
        _ = ρ_w ^ j := one_mul _
    refine ⟨hterm, ?_⟩
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      (tendsto_pow_atTop_nhds_zero_of_lt_one hρ0 hρ1) (fun j => ?_) hterm
    positivity
  have h4 : ∀ (n e : ℕ),
      (2 * n : ℝ) + (if e = p then (p : ℝ) / ((p : ℝ) - 1) else 0) ≤ (2 * n + 2 : ℝ) := by
    intro n e
    split_ifs
    · have hfrac : (p : ℝ) / ((p : ℝ) - 1) ≤ 2 := by
        rw [div_le_iff₀ hp1_pos]
        have : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp2
        linarith
      linarith
    · linarith
  exact ⟨h1, h2, h3, h4⟩

/-- **C97 Bridge Theorem (Proposition 3.2, v1 lines 644--648):**
Equalizer gluing on a connected punctured overlap disk `U`: if two marked `G`-isomorphisms
`φ₁, φ₂ : U → Y` have a clopen equalizer (`IsClopen {u | φ₁ u = φ₂ u}`) and agree at one point
`u₀ ∈ U` (near zero), then `φ₁ = φ₂` everywhere on `U`. -/
theorem connected_clopen_equalizer_eq
    {U Y : Type*} [TopologicalSpace U] [PreconnectedSpace U]
    {φ₁ φ₂ : U → Y}
    (hclopen : IsClopen {u : U | φ₁ u = φ₂ u})
    {u₀ : U} (hagree : φ₁ u₀ = φ₂ u₀) :
    ∀ u : U, φ₁ u = φ₂ u := by
  have huniv : ({u : U | φ₁ u = φ₂ u} : Set U) = Set.univ :=
    IsClopen.eq_univ hclopen ⟨u₀, hagree⟩
  intro u
  have : u ∈ ({u : U | φ₁ u = φ₂ u} : Set U) := by
    rw [huniv]; trivial
  exact this

end IntegralMTBrauer
