-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import IntegralMTBrauer.Defs.GroupTheory
public import IntegralMTBrauer.Defs.RadiusAndDifferent
public import IntegralMTBrauer.Defs.MixedTransport
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Data.Nat.Choose.Factorization
public import Mathlib.Data.Nat.Factorization.Basic
public import Mathlib.Data.Nat.Prime.Basic
public import Mathlib.MeasureTheory.Measure.Continuity
public import Mathlib.Basic.Finite.Prod

@[expose] public section

namespace IntegralMTBrauer.Proofs

open IntegralMTBrauer

/-! ## Section 3.1: Lemma 3.1 Limit Step -/

/-- **Lemma 3.1 limit step**: given the pure-Mathlib finite-group core (`exponent ∣ p` and
`lowerCentralSeries (n - 1) = ⊥`), Abrashkin's finite-local-field Theorem 4.5 + Eisenstein
specialization yield `D ≤ 1 + (n - 1) / (p - 1)` by letting `e_K → ∞`. -/
theorem lem_3_1_limit_step
    {n p : ℕ} [Fact p.Prime] (hn : 1 ≤ n) (hp : max 2 n < p)
    (D : ℝ) (inp : GaussFieldSpecializationInput n p D)
    (hexp : ∀ g : inp.wildGroup, g ^ p = 1)
    (hnilp : inp.wildGroup.lowerCentralSeries (n - 1) = ⊥) :
    D ≤ 1 + ((n : ℝ) - 1) / ((p : ℝ) - 1) := by
  have hp_gt_n : n < p := lt_of_le_of_lt (le_max_right 2 n) hp
  have hp_gt_2 : 2 < p := lt_of_le_of_lt (le_max_left 2 n) hp
  have hs_lt : n - 1 < p := lt_of_le_of_lt (Nat.sub_le n 1) hp_gt_n
  have hcast_sub : ((n - 1 : ℕ) : ℝ) = (n : ℝ) - 1 := by simpa using Nat.cast_sub (R := ℝ) hn
  have hbound : ∀ e₀ : ℕ, 0 < e₀ →
      D ≤ 1 + ((n : ℝ) - 1) / ((p : ℝ) - 1) + 1 / (e₀ : ℝ) := by
    intro e₀ he₀
    have heK_ge : e₀ ≤ inp.specIndex e₀ := inp.hspecIndex_ge e₀ he₀
    have heK_pos_nat : 0 < inp.specIndex e₀ := lt_of_lt_of_le he₀ heK_ge
    have heK_pos : (0 : ℝ) < (inp.specIndex e₀ : ℝ) := Nat.cast_pos.mpr heK_pos_nat
    have he₀_pos : (0 : ℝ) < (e₀ : ℝ) := Nat.cast_pos.mpr he₀
    have h1 := inp.hspec_lower e₀ he₀
    have h2 := inp.hspec_upper_integral e₀ he₀
    have h3 := inp.hAbrashkin_thm_4_5 (n - 1) hs_lt hexp hnilp e₀ he₀
    rw [hcast_sub] at h3
    have hdiv :
        (1 + inp.specUpperBreak e₀) / (inp.specIndex e₀ : ℝ) ≤
          1 + ((n : ℝ) - 1) / ((p : ℝ) - 1) + 1 / (inp.specIndex e₀ : ℝ) := by
      have hnum :
          1 + inp.specUpperBreak e₀ ≤
            (inp.specIndex e₀ : ℝ) * (1 + ((n : ℝ) - 1) / ((p : ℝ) - 1)) + 1 := by
        linarith
      calc (1 + inp.specUpperBreak e₀) / (inp.specIndex e₀ : ℝ)
          ≤ ((inp.specIndex e₀ : ℝ) * (1 + ((n : ℝ) - 1) / ((p : ℝ) - 1)) + 1) /
              (inp.specIndex e₀ : ℝ) := by
            exact div_le_div_of_nonneg_right hnum heK_pos.le
        _ = 1 + ((n : ℝ) - 1) / ((p : ℝ) - 1) + 1 / (inp.specIndex e₀ : ℝ) := by
            field_simp [heK_pos.ne']
    have hrec : 1 / (inp.specIndex e₀ : ℝ) ≤ 1 / (e₀ : ℝ) :=
      one_div_le_one_div_of_le he₀_pos (by exact_mod_cast heK_ge)
    linarith
  by_contra hlt
  push_neg at hlt
  set δ := D - (1 + ((n : ℝ) - 1) / ((p : ℝ) - 1))
  have hδ : 0 < δ := sub_pos.mpr hlt
  obtain ⟨e₀, he₀⟩ := exists_nat_gt (1 / δ)
  have he₀_pos : 0 < e₀ := by
    by_contra h0
    have h0' : e₀ = 0 := Nat.eq_zero_of_not_pos h0
    subst h0'
    have : (0 : ℝ) < 1 / δ := one_div_pos.mpr hδ
    linarith
  have h1 := hbound e₀ he₀_pos
  have hinv : 1 / (e₀ : ℝ) < δ := by
    rw [div_lt_iff₀ (Nat.cast_pos.mpr he₀_pos)]
    have h1' : 1 < δ * (e₀ : ℝ) := by
      have := (div_lt_iff₀ hδ).mp he₀
      linarith
    linarith
  linarith

/-! ## Section 3.2: Legendre Bound, Slope Bounds, Proposition 3.2, and Global Radius Sum -/

/-- Legendre's inequality: `(p - 1) * v_p(j!) ≤ j` for every prime `p` and `j : ℕ`. -/
theorem legendre_fact_val_le {p : ℕ} (hp : p.Prime) (j : ℕ) :
    (p - 1) * padicFactVal p j ≤ j := by
  unfold padicFactVal
  have h := Nat.factorization_factorial_le_div_pred hp j
  calc (p - 1) * (j.factorial).factorization p
      ≤ (p - 1) * (j / (p - 1)) := Nat.mul_le_mul_left (p - 1) h
    _ ≤ j := Nat.mul_div_le j (p - 1)

/-- Kummer convergence exponent bound: for prime `p ≥ 3` and `j ≥ 1`,
`j + v_p(j!) ≤ (p / (p - 1)) * j`. -/
theorem kummer_series_exponent_le {p : ℕ} (hp : p.Prime) (j : ℕ) :
    (j + padicFactVal p j : ℝ) ≤ ((p : ℝ) / ((p : ℝ) - 1)) * (j : ℝ) := by
  have hp1 : (1 : ℝ) < (p : ℝ) := by exact_mod_cast hp.one_lt
  have hp_sub_pos : (0 : ℝ) < (p : ℝ) - 1 := sub_pos.mpr hp1
  have hleg : ((p - 1 : ℕ) : ℝ) * (padicFactVal p j : ℝ) ≤ (j : ℝ) := by
    exact_mod_cast legendre_fact_val_le hp j
  have hcast : ((p - 1 : ℕ) : ℝ) = (p : ℝ) - 1 := by
    simpa using Nat.cast_sub (R := ℝ) hp.one_lt.le
  rw [hcast] at hleg
  have hval_le : (padicFactVal p j : ℝ) ≤ (j : ℝ) / ((p : ℝ) - 1) := by
    rwa [le_div_iff₀' hp_sub_pos]
  calc (j + padicFactVal p j : ℝ)
      ≤ (j : ℝ) + (j : ℝ) / ((p : ℝ) - 1) := by linarith
    _ = ((p : ℝ) / ((p : ℝ) - 1)) * (j : ℝ) := by
        field_simp [hp_sub_pos.ne']
        ring

/-- For a subgroup `G ≤ GL_n(ZMod ℓ)`, `|G| ≤ ℓ^{n^2}`. -/
theorem card_subgroup_gl_le {n ℓ : ℕ} [Fact ℓ.Prime]
    (G : Subgroup (Matrix.GeneralLinearGroup (Fin n) (ZMod ℓ))) :
    Nat.card G ≤ ℓ ^ (n ^ 2) := by
  have hle1 : Nat.card G ≤ Nat.card (Matrix.GeneralLinearGroup (Fin n) (ZMod ℓ)) :=
    Subgroup.card_le_card_group G
  have hle2 : Nat.card (Matrix.GeneralLinearGroup (Fin n) (ZMod ℓ)) ≤
      Nat.card (Matrix (Fin n) (Fin n) (ZMod ℓ)) := by
    have hinj : Function.Injective
        (fun g : Matrix.GeneralLinearGroup (Fin n) (ZMod ℓ) => g.val) :=
      fun _ _ h => Units.ext h
    exact Nat.card_le_card_of_injective _ hinj
  have hmat : Nat.card (Matrix (Fin n) (Fin n) (ZMod ℓ)) = ℓ ^ (n ^ 2) := by
    rw [Nat.card_eq_fintype_card]
    change Fintype.card (Fin n → Fin n → ZMod ℓ) = ℓ ^ (n ^ 2)
    simp [Fintype.card_fun, ZMod.card, sq, Nat.pow_mul]
  exact hle1.trans (hle2.trans hmat.le)

/-- **Proposition 3.2** (full proof, hypothesis-parametrized on Lemma 3.1's finite-group core
and Lemma 3.3). -/
theorem prop_3_2_marked_radius_proof
    {n ℓ : ℕ} [Fact ℓ.Prime] (hn : 1 ≤ n) (hℓ : max 2 n < ℓ)
    (G : Subgroup (Matrix.GeneralLinearGroup (Fin n) (ZMod ℓ)))
    (hlem31 : ∀ (D : ℝ) (inp : GaussFieldSpecializationInput n ℓ D),
      D ≤ 1 + ((n : ℝ) - 1) / ((ℓ : ℝ) - 1))
    (hlem33 : ∀ (p : ℕ) [Fact p.Prime], p ≠ ℓ →
      ∀ (P : Subgroup (Matrix.GeneralLinearGroup (Fin n) (ZMod ℓ))), IsPGroup p P →
        primeToPPart p (Nat.card (normalizerAutImage P)) ≤ tameBound n) :
    (∀ (p : ℕ) [Fact p.Prime] (a : ℝ) (e : ℕ)
        (inp : MarkedTorsorRadiusInput n ℓ p a e G),
      inp.MarkingExtends (a * (p : ℝ) ^ (-(radiusLossExponent n ℓ p (Nat.card G))))) ∧
    (∀ (S : Finset ℕ) (m₀ : ℝ),
      0 ≤ m₀ → (∀ p ∈ S, Nat.Prime p) → ℓ ∈ S →
      m₀ * (S.sum (fun p => radiusLossExponent n ℓ p (Nat.card G) * Real.log (p : ℝ))) ≤
        m₀ * (((2 * n + 2 + 2 * tameBound n * n ^ 2 : ℕ) : ℝ) * Real.log (ℓ : ℝ))) := by
  have hℓ_prime : ℓ.Prime := Fact.out
  have hℓ_gt_2 : 2 < ℓ := lt_of_le_of_lt (le_max_left 2 n) hℓ
  have hℓ_gt_n : n < ℓ := lt_of_le_of_lt (le_max_right 2 n) hℓ
  constructor
  · -- Part (a): Local marking extension at every prime `p`.
    intro p _ a e inp
    have hp_prime : p.Prime := Fact.out
    have he_pos_nat : 0 < e := by
      rcases inp.he with rfl | rfl
      · omega
      · exact hℓ_prime.pos
    have he_pos : (0 : ℝ) < (e : ℝ) := Nat.cast_pos.mpr he_pos_nat
    -- Radial slope lower bound: `Dslope u ≥ 1 / (2 * e)` on `(u_join, log_p a)`.
    have hslope_radial : ∀ u, inp.u_join < u → u < Real.log a / Real.log p →
        1 / (2 * (e : ℝ)) ≤ inp.Dslope u := by
      intro u hu1 hu2
      obtain ⟨g, b, hdvd, hb, hgen⟩ := inp.hCTT_genus u hu1 hu2
      have hm_gt : e < inp.compDeg u := inp.hcompDeg_above u hu1 hu2
      obtain ⟨k, hk⟩ := hdvd
      have hk_ge2 : 2 ≤ k := by
        by_contra hklt
        interval_cases k <;> omega
      have hm_ge_2e : 2 * (e : ℝ) ≤ (inp.compDeg u : ℝ) := by
        have : 2 * e ≤ inp.compDeg u := by
          rw [hk]
          exact Nat.mul_le_mul_left e hk_ge2 |> fun h => by linarith
        exact_mod_cast this
      have hm_pos : (0 : ℝ) < (inp.compDeg u : ℝ) := by linarith
      -- From `2g - 2 = -m/e - b + m * Dslope u`:
      -- `m * Dslope u = m/e + (2g + b - 2) ≥ m/e - 1` (since `g ≥ 0` and `b ≥ 1`).
      have hb_real : (1 : ℝ) ≤ (b : ℝ) := by exact_mod_cast hb
      have hg_nonneg : (0 : ℝ) ≤ (g : ℝ) := Nat.cast_nonneg g
      have hmD : (inp.compDeg u : ℝ) / (e : ℝ) - 1 ≤ (inp.compDeg u : ℝ) * inp.Dslope u := by
        rw [neg_div] at hgen
        linarith
      -- Since `m ≥ 2e`, `1 / m ≤ 1 / (2e)`, so `1 / e - 1 / m ≥ 1 / (2e)`.
      have h1 : (inp.compDeg u : ℝ) * (1 / (2 * (e : ℝ))) ≤
          (inp.compDeg u : ℝ) / (e : ℝ) - 1 := by
        have hstep : (inp.compDeg u : ℝ) / (2 * (e : ℝ)) ≥ 1 := by
          rw [ge_iff_le, one_le_div (by linarith)]
          linarith
        have : (inp.compDeg u : ℝ) / (e : ℝ) =
            (inp.compDeg u : ℝ) / (2 * (e : ℝ)) + (inp.compDeg u : ℝ) / (2 * (e : ℝ)) := by
          field_simp [he_pos.ne']
          ring
        have hmul : (inp.compDeg u : ℝ) * (1 / (2 * (e : ℝ))) =
            (inp.compDeg u : ℝ) / (2 * (e : ℝ)) := by ring
        linarith
      exact le_of_mul_le_mul_left (h1.trans hmD) hm_pos
    -- Monotonicity of `Dslope`: `Dslope u₁ ≤ Dslope u₂` for `u_join ≤ u₁ < u₂ < log_p a`.
    have hslope_mono : ∀ u₁ u₂, inp.u_join ≤ u₁ → u₁ < u₂ → u₂ < Real.log a / Real.log p →
        inp.Dslope u₁ ≤ inp.Dslope u₂ := by
      intro u₁ u₂ h1 h12 h2
      obtain ⟨m', g', b', hm', hb', hann⟩ := inp.hCTT_annulus u₁ u₂ h1 h12 h2
      have hm'_pos : (0 : ℝ) < (m' : ℝ) := Nat.cast_pos.mpr hm'
      have hb'_real : (2 : ℝ) ≤ (b' : ℝ) := by exact_mod_cast hb'
      have hg'_nonneg : (0 : ℝ) ≤ (g' : ℝ) := Nat.cast_nonneg g'
      have hprod : 0 ≤ (m' : ℝ) * (inp.Dslope u₂ - inp.Dslope u₁) := by linarith
      have hdiff : 0 ≤ inp.Dslope u₂ - inp.Dslope u₁ :=
        nonneg_of_mul_nonneg_right hprod hm'_pos
      linarith
    by_cases hpℓ : p = ℓ
    · -- Case `p = ℓ`: `L_p = 2n + 2`.
      subst hpℓ
      simp only [radiusLossExponent, ↓reduceIte]
      have hupper : inp.hD_upper ≤ 1 + ((n : ℝ) - 1) / ((p : ℝ) - 1) :=
        hlem31 inp.hD_upper (inp.hUpper_eq rfl)
      have hint := inp.hD_integral (1 / (2 * (e : ℝ))) (by positivity) hslope_radial
      have hlen_2n : Real.log a / Real.log p - inp.u_join ≤ (2 * n : ℝ) := by
        have hmul : Real.log a / Real.log p - inp.u_join ≤
            2 * (e : ℝ) * (inp.hD_upper - inp.D inp.u_join) := by
          have h1 : (Real.log a / Real.log p - inp.u_join) / (2 * (e : ℝ)) ≤
              inp.hD_upper - inp.D inp.u_join := by
            rwa [one_div_mul_eq_div] at hint
          have h2 := (div_le_iff₀ (by positivity : (0 : ℝ) < 2 * (e : ℝ))).mp h1
          linarith
        have hinit := inp.hD_init
        have hp1 : (1 : ℝ) < (p : ℝ) := by exact_mod_cast hp_prime.one_lt
        have hp_sub : (0 : ℝ) < (p : ℝ) - 1 := sub_pos.mpr hp1
        have hne_cases := inp.he
        rcases hne_cases with he1 | hep
        · -- `e = 1`: `2 * 1 * (1 + (n-1)/(p-1) - 0) ≤ 2n` since `p > max(2, n)` and `n ≥ 1`.
          have h0 : (0 : ℝ) ≤ inp.D inp.u_join := by
            have hp_ne1 : (1 : ℕ) ≠ p := hp_prime.ne_one.symm
            simpa [he1, hp_ne1] using hinit
          have hfrac : ((n : ℝ) - 1) / ((p : ℝ) - 1) ≤ (n : ℝ) - 1 := by
            have hn1 : (0 : ℝ) ≤ (n : ℝ) - 1 := by
              have : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
              linarith
            have hp2 : (1 : ℝ) ≤ (p : ℝ) - 1 := by
              have : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp_prime.two_le
              linarith
            exact div_le_self hn1 hp2
          calc Real.log a / Real.log p - inp.u_join
              ≤ 2 * (1 : ℝ) * (inp.hD_upper - inp.D inp.u_join) := by simpa [he1] using hmul
            _ ≤ 2 * (1 + ((n : ℝ) - 1) / ((p : ℝ) - 1) - 0) := by linarith
            _ ≤ (2 * n : ℝ) := by linarith
        · -- `e = p`: `2 * p * (1 + (n-1)/(p-1) - 1) = 2 * p * (n-1)/(p-1) ≤ 2n` since `p ≥ n + 1`.
          have h1 : (1 : ℝ) ≤ inp.D inp.u_join := by simpa [hep] using hinit
          have hp_ge_n1 : (n : ℝ) ≤ (p : ℝ) - 1 := by
            have : n + 1 ≤ p := hℓ_gt_n
            have : (n : ℝ) + 1 ≤ (p : ℝ) := by exact_mod_cast this
            linarith
          have hkey : (p : ℝ) * ((n : ℝ) - 1) ≤ (n : ℝ) * ((p : ℝ) - 1) := by
            have hn1 : (0 : ℝ) ≤ (n : ℝ) - 1 := by
              have : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
              linarith
            nlinarith
          have hfrac : (p : ℝ) * (((n : ℝ) - 1) / ((p : ℝ) - 1)) ≤ (n : ℝ) := by
            rw [mul_div_assoc', div_le_iff₀ hp_sub]
            exact hkey
          calc Real.log a / Real.log p - inp.u_join
              ≤ 2 * (p : ℝ) * (inp.hD_upper - inp.D inp.u_join) := by simpa [hep] using hmul
            _ ≤ 2 * (p : ℝ) * (((n : ℝ) - 1) / ((p : ℝ) - 1)) := by
                have : inp.hD_upper - inp.D inp.u_join ≤ ((n : ℝ) - 1) / ((p : ℝ) - 1) := by
                  linarith
                exact mul_le_mul_of_nonneg_left this (by positivity)
            _ ≤ (2 * n : ℝ) := by linarith
      -- Apply Kummer extension with `δ₀ = 2n` and `δ_K = 2` (since `p / (p - 1) ≤ 2` for `p ≥ 3`).
      have hk := inp.hKummer_extend (2 * n : ℝ) (2 : ℝ) (by positivity) (by norm_num) hlen_2n (by
        intro _ j _
        have hleg := kummer_series_exponent_le hp_prime j
        have hp_le2 : (p : ℝ) / ((p : ℝ) - 1) ≤ 2 := by
          have hp2 : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp_prime.two_le
          have hp_sub : (0 : ℝ) < (p : ℝ) - 1 := by linarith
          rw [div_le_iff₀ hp_sub]
          linarith
        have hj0 : (0 : ℝ) ≤ (j : ℝ) := Nat.cast_nonneg j
        exact hleg.trans (mul_le_mul_of_nonneg_right hp_le2 hj0))
      simpa using hk
    · -- Case `p ≠ ℓ`: `L_p = 2 * C_n * v_p(|G|)`.
      simp only [radiusLossExponent, hpℓ, ↓reduceIte]
      have hlen : Real.log a / Real.log p - inp.u_join ≤
          (2 * tameBound n * (Nat.card G).factorization p : ℝ) := by
        by_cases hlt : inp.u_join < Real.log a / Real.log p
        · obtain ⟨P, t₀, j, hP, hP2, ht₀_pos, hcop, hj1, hdvd, hhilb⟩ :=
            inp.hHilbert_tame hpℓ hlt
          -- `t₀ / gcd(t₀, j)` is coprime to `p` and divides `|normalizerAutImage P|`,
          -- so it divides `primeToPPart p |normalizerAutImage P| ≤ tameBound n`.
          set q := t₀ / Nat.gcd t₀ j
          have hq_dvd_t0 : q ∣ t₀ := Nat.div_dvd_of_dvd (Nat.gcd_dvd_left t₀ j)
          have hq_cop : Nat.Coprime p q := hcop.coprime_dvd_right hq_dvd_t0
          have hq_dvd_part : q ∣ primeToPPart p (Nat.card (normalizerAutImage P)) := by
            unfold primeToPPart
            have hpow_cop : Nat.Coprime (p ^ (Nat.card (normalizerAutImage P)).factorization p) q :=
              hq_cop.pow_left _
            have hmul_eq :
                p ^ (Nat.card (normalizerAutImage P)).factorization p *
                  (Nat.card (normalizerAutImage P) /
                    p ^ (Nat.card (normalizerAutImage P)).factorization p) =
                Nat.card (normalizerAutImage P) :=
              Nat.mul_div_cancel' (Nat.ordProj_dvd _ p)
            rw [← hmul_eq] at hdvd
            exact hpow_cop.symm.dvd_of_dvd_mul_left hdvd
          have hcard_pos : 0 < Nat.card (normalizerAutImage P) := Nat.card_pos
          have hpart_pos : 0 < primeToPPart p (Nat.card (normalizerAutImage P)) := by
            unfold primeToPPart
            exact Nat.div_pos (Nat.le_of_dvd hcard_pos (Nat.ordProj_dvd _ p))
              (pow_pos hp_prime.pos _)
          have hq_le_Cn : q ≤ tameBound n :=
            (Nat.le_of_dvd hpart_pos hq_dvd_part).trans (hlem33 p hpℓ P hP)
          have ht₀_le : t₀ ≤ j * tameBound n := by
            have hgcd_le : Nat.gcd t₀ j ≤ j := Nat.gcd_le_right t₀ (by omega)
            have hmul : q * Nat.gcd t₀ j = t₀ := Nat.div_mul_cancel (Nat.gcd_dvd_left t₀ j)
            calc t₀ = q * Nat.gcd t₀ j := hmul.symm
              _ ≤ tameBound n * j := Nat.mul_le_mul hq_le_Cn hgcd_le
              _ = j * tameBound n := Nat.mul_comm _ _
          -- Hence `Dslope u_join ≥ 1 / (2 * C_n)`.
          have hCn_pos : (0 : ℝ) < (tameBound n : ℝ) := by
            have : 0 < tameBound n := Nat.mul_pos (Nat.factorial_pos _) (Nat.factorial_pos _)
            exact_mod_cast this
          have hslope0 : 1 / (2 * (tameBound n : ℝ)) ≤ inp.Dslope inp.u_join := by
            have ht₀_r : (0 : ℝ) < (t₀ : ℝ) := Nat.cast_pos.mpr ht₀_pos
            have hP_r : (2 : ℝ) ≤ (Nat.card P : ℝ) := by exact_mod_cast hP2
            have ht₀_le_r : (t₀ : ℝ) ≤ (j : ℝ) * (tameBound n : ℝ) := by exact_mod_cast ht₀_le
            have hstep1 : (t₀ : ℝ) * (Nat.card P : ℝ) ≤
                2 * (tameBound n : ℝ) * ((j : ℝ) * ((Nat.card P : ℝ) - 1)) := by
              have hP_half : (Nat.card P : ℝ) ≤ 2 * ((Nat.card P : ℝ) - 1) := by linarith
              have hj_nonneg : (0 : ℝ) ≤ (j : ℝ) := Nat.cast_nonneg j
              calc (t₀ : ℝ) * (Nat.card P : ℝ)
                  ≤ ((j : ℝ) * (tameBound n : ℝ)) * (2 * ((Nat.card P : ℝ) - 1)) := by
                    exact mul_le_mul ht₀_le_r hP_half (by linarith) (by positivity)
                _ = 2 * (tameBound n : ℝ) * ((j : ℝ) * ((Nat.card P : ℝ) - 1)) := by ring
            have hprod_pos : 0 < (t₀ : ℝ) * (Nat.card P : ℝ) := by positivity
            have h1 : (t₀ : ℝ) * (Nat.card P : ℝ) * (1 / (2 * (tameBound n : ℝ))) ≤
                (j : ℝ) * ((Nat.card P : ℝ) - 1) := by
              rw [mul_one_div, div_le_iff₀ (by positivity)]
              linarith
            exact le_of_mul_le_mul_left (h1.trans hhilb) hprod_pos
          have hslope_all : ∀ u, inp.u_join < u → u < Real.log a / Real.log p →
              1 / (2 * (tameBound n : ℝ)) ≤ inp.Dslope u := by
            intro u hu1 hu2
            exact hslope0.trans (hslope_mono inp.u_join u le_rfl hu1 hu2)
          have hint := inp.hD_integral (1 / (2 * (tameBound n : ℝ))) (by positivity) hslope_all
          have hupper := inp.hUpper_ne hpℓ
          have hinit : (0 : ℝ) ≤ inp.D inp.u_join := by
            have hep : e ≠ p := by
              rcases inp.he with rfl | rfl
              · exact hp_prime.ne_one.symm
              · exact Ne.symm hpℓ
            simpa [hep] using inp.hD_init
          have hmul : (Real.log a / Real.log p - inp.u_join) / (2 * (tameBound n : ℝ)) ≤
              ((Nat.card G).factorization p : ℝ) := by
            have hint' : (Real.log a / Real.log p - inp.u_join) / (2 * (tameBound n : ℝ)) =
                1 / (2 * (tameBound n : ℝ)) * (Real.log a / Real.log p - inp.u_join) := by ring
            linarith
          have hfin := (div_le_iff₀ (by positivity)).mp hmul
          calc Real.log a / Real.log p - inp.u_join
              ≤ ((Nat.card G).factorization p : ℝ) * (2 * (tameBound n : ℝ)) := hfin
            _ = (2 * tameBound n * (Nat.card G).factorization p : ℝ) := by ring
        · have hsub : Real.log a / Real.log p - inp.u_join ≤ 0 := by linarith
          exact hsub.trans (by positivity)
      have hk := inp.hKummer_extend
        (2 * tameBound n * (Nat.card G).factorization p : ℝ) 0
        (by positivity) le_rfl hlen (fun h => (hpℓ h.1).elim)
      simpa using hk
  · -- Part (b): Global weighted logarithmic radius loss sum (§3.2 final paragraph).
    intro S m₀ hm₀ hSprime hℓS
    have hcard_pos : 0 < Nat.card G := Nat.card_pos
    -- Split `S` into `{ℓ}` and `S.erase ℓ`.
    have hsplit :
        S.sum (fun p => radiusLossExponent n ℓ p (Nat.card G) * Real.log (p : ℝ)) =
        (2 * n + 2 : ℝ) * Real.log (ℓ : ℝ) +
          (S.erase ℓ).sum (fun p =>
            (2 * (tameBound n : ℝ) * ((Nat.card G).factorization p : ℝ)) * Real.log (p : ℝ)) := by
      rw [← Finset.add_sum_erase S _ hℓS]
      congr 1
      · simp [radiusLossExponent]
      · refine Finset.sum_congr rfl (fun p hp => ?_)
        have hpne : p ≠ ℓ := (Finset.mem_erase.mp hp).1
        simp [radiusLossExponent, hpne]
    -- `∑_{p ∈ S.erase ℓ} v_p(|G|) * log p ≤ log |G| ≤ n^2 * log ℓ`.
    have hprod_dvd :
        ((S.erase ℓ).prod (fun p => p ^ (Nat.card G).factorization p)) ∣ Nat.card G := by
      have hgen : ∀ T : Finset ℕ, (∀ p ∈ T, Nat.Prime p) →
          (T.prod (fun p => p ^ (Nat.card G).factorization p)) ∣ Nat.card G := by
        intro T
        induction T using Finset.induction_on with
        | empty =>
          intro _; simp
        | insert a s ha ih =>
          intro hT
          rw [Finset.prod_insert ha]
          have ha_prime : a.Prime := hT a (Finset.mem_insert_self a s)
          have hs_prime : ∀ p ∈ s, p.Prime := fun p hp => hT p (Finset.mem_insert_of_mem hp)
          have hdvd_a : a ^ (Nat.card G).factorization a ∣ Nat.card G := Nat.ordProj_dvd _ a
          have hdvd_s : (s.prod (fun p => p ^ (Nat.card G).factorization p)) ∣ Nat.card G :=
            ih hs_prime
          have hcop_as : Nat.Coprime (a ^ (Nat.card G).factorization a)
              (s.prod (fun p => p ^ (Nat.card G).factorization p)) := by
            refine Nat.Coprime.prod_right (fun p hp => ?_)
            have hne : a ≠ p := fun h => ha (h ▸ hp)
            exact ((Nat.coprime_primes ha_prime (hs_prime p hp)).mpr hne).pow _ _
          exact hcop_as.mul_dvd_of_dvd_of_dvd hdvd_a hdvd_s
      exact hgen (S.erase ℓ) (fun p hp => hSprime p (Finset.mem_of_mem_erase hp))
    have hprod_le :
        ((S.erase ℓ).prod (fun p => p ^ (Nat.card G).factorization p)) ≤ ℓ ^ (n ^ 2) :=
      (Nat.le_of_dvd hcard_pos hprod_dvd).trans (card_subgroup_gl_le G)
    have hprod_pos :
        0 < ((S.erase ℓ).prod (fun p => p ^ (Nat.card G).factorization p)) := by
      refine Finset.prod_pos (fun p hp => ?_)
      exact pow_pos (hSprime p (Finset.mem_of_mem_erase hp)).pos _
    have hlog_sum :
        (S.erase ℓ).sum (fun p =>
          ((Nat.card G).factorization p : ℝ) * Real.log (p : ℝ)) ≤
        ((n ^ 2 : ℕ) : ℝ) * Real.log (ℓ : ℝ) := by
      have hlog_prod :
          Real.log (((S.erase ℓ).prod (fun p => p ^ (Nat.card G).factorization p) : ℕ) : ℝ) =
            (S.erase ℓ).sum (fun p =>
              ((Nat.card G).factorization p : ℝ) * Real.log (p : ℝ)) := by
        rw [Nat.cast_prod, Real.log_prod]
        · refine Finset.sum_congr rfl (fun p _ => ?_)
          rw [Nat.cast_pow, Real.log_pow]
        · intro p hp
          have hp_pos : 0 < p := (hSprime p (Finset.mem_of_mem_erase hp)).pos
          exact_mod_cast (pow_pos hp_pos _).ne'
      rw [← hlog_prod]
      have hle_real :
          (((S.erase ℓ).prod (fun p => p ^ (Nat.card G).factorization p) : ℕ) : ℝ) ≤
            ((ℓ ^ (n ^ 2) : ℕ) : ℝ) := by
        exact_mod_cast hprod_le
      calc Real.log (((S.erase ℓ).prod (fun p => p ^ (Nat.card G).factorization p) : ℕ) : ℝ)
          ≤ Real.log ((ℓ ^ (n ^ 2) : ℕ) : ℝ) :=
            Real.log_le_log (by exact_mod_cast hprod_pos) hle_real
        _ = ((n ^ 2 : ℕ) : ℝ) * Real.log (ℓ : ℝ) := by
            rw [Nat.cast_pow, Real.log_pow]
    have hsum_le :
        S.sum (fun p => radiusLossExponent n ℓ p (Nat.card G) * Real.log (p : ℝ)) ≤
          (((2 * n + 2 + 2 * tameBound n * n ^ 2 : ℕ) : ℝ) * Real.log (ℓ : ℝ)) := by
      rw [hsplit]
      have hfactor :
          (S.erase ℓ).sum (fun p =>
            (2 * (tameBound n : ℝ) * ((Nat.card G).factorization p : ℝ)) * Real.log (p : ℝ)) =
          2 * (tameBound n : ℝ) *
            (S.erase ℓ).sum (fun p =>
              ((Nat.card G).factorization p : ℝ) * Real.log (p : ℝ)) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl (fun p _ => by ring)
      rw [hfactor]
      have hscaled := mul_le_mul_of_nonneg_left hlog_sum (by positivity : (0 : ℝ) ≤ 2 * (tameBound n : ℝ))
      have hrhs : (((2 * n + 2 + 2 * tameBound n * n ^ 2 : ℕ) : ℝ) * Real.log (ℓ : ℝ)) =
          (2 * (n : ℝ) + 2) * Real.log (ℓ : ℝ) +
            2 * (tameBound n : ℝ) * (((n ^ 2 : ℕ) : ℝ) * Real.log (ℓ : ℝ)) := by
        push_cast; ring
      rw [hrhs]
      linarith
    exact mul_le_mul_of_nonneg_left hsum_le hm₀

/-! ## Section 4.1: Lemma 4.1 (Mixed-Alphabet Refinement & Reading Inequality) -/

theorem lem_4_1_mixed_refine_proof :
    (∀ inp : BusemannCloudInput, inp.dist ^ 2 ≤ inp.t ^ 2 * (inp.L_P - inp.L_Q)) ∧
    (∀ (inp₁ inp₂ : BusemannCloudInput) (d_ST : ℝ),
      inp₁.t = inp₂.t → inp₁.L_P = inp₂.L_P →
      0 ≤ inp₁.L_P - inp₁.L_Q → 0 ≤ inp₂.L_P - inp₂.L_Q →
      d_ST ≤ inp₁.dist + inp₂.dist →
      d_ST ≤ inp₁.t * (Real.sqrt (inp₁.L_P - inp₁.L_Q) + Real.sqrt (inp₂.L_P - inp₂.L_Q))) := by
  have h1 : ∀ inp : BusemannCloudInput, inp.dist ^ 2 ≤ inp.t ^ 2 * (inp.L_P - inp.L_Q) := by
    intro inp
    have hhPQ : inp.h_P_Q ≤ -inp.t * inp.L_Q := by
      linarith [inp.hh_U, inp.hh_UQ_sum, inp.h_subadd, inp.h_prod]
    have hmul : 2 * inp.t * inp.h_P_Q ≤ 2 * inp.t * (-inp.t * inp.L_Q) :=
      mul_le_mul_of_nonneg_left hhPQ (by linarith [inp.ht])
    nlinarith [inp.h_prop_D6, hmul]
  refine ⟨h1, ?_⟩
  intro inp₁ inp₂ d_ST ht_eq _ h1_nn h2_nn htri
  have hd1 : inp₁.dist ≤ inp₁.t * Real.sqrt (inp₁.L_P - inp₁.L_Q) := by
    have hsq := h1 inp₁
    have hrhs_nn : 0 ≤ inp₁.t * Real.sqrt (inp₁.L_P - inp₁.L_Q) :=
      mul_nonneg inp₁.ht (Real.sqrt_nonneg _)
    have hsq' : inp₁.dist ^ 2 ≤ (inp₁.t * Real.sqrt (inp₁.L_P - inp₁.L_Q)) ^ 2 := by
      rw [mul_pow, Real.sq_sqrt h1_nn]
      exact hsq
    nlinarith [inp₁.hdist_nonneg]
  have hd2 : inp₂.dist ≤ inp₁.t * Real.sqrt (inp₂.L_P - inp₂.L_Q) := by
    have hsq := h1 inp₂
    rw [← ht_eq] at hsq
    have hrhs_nn : 0 ≤ inp₁.t * Real.sqrt (inp₂.L_P - inp₂.L_Q) :=
      mul_nonneg inp₁.ht (Real.sqrt_nonneg _)
    have hsq' : inp₂.dist ^ 2 ≤ (inp₁.t * Real.sqrt (inp₂.L_P - inp₂.L_Q)) ^ 2 := by
      rw [mul_pow, Real.sq_sqrt h2_nn]
      exact hsq
    nlinarith [inp₂.hdist_nonneg]
  linarith

/-! ## Section 4.2: Lemma 4.2 (Restriction to Cyclic Group with Extra Prime Factor) -/

theorem lem_4_2_extra_prime_restriction_proof
    (inp : MixedPadInput) :
    (∀ u v : inp.PadPt, inp.cappedDist (inp.rho u) (inp.rho v) ≤ inp.padDist u v) ∧
    (∀ u v : inp.PadPt, inp.rho (inp.padTensor u v) = inp.cappedTensor (inp.rho u) (inp.rho v)) ∧
    (∀ (g : inp.Unimod) (v : inp.PadPt), inp.rho (inp.padAct g v) = inp.cappedAct g (inp.rho v)) ∧
    (∀ v : inp.PadPt, inp.binProj (inp.rho v) = inp.binRes v) ∧
    inp.Lip_res ≤ inp.Lip_f ∧
    inp.J_res ≤ inp.J_f := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · -- Nonexpansiveness via `j → ∞`
    intro u v
    apply le_of_forall_pos_le_add
    intro ε hε
    obtain ⟨J₁, hJ₁⟩ := inp.hApprox_tendsto u (ε / 2) (by linarith)
    obtain ⟨J₂, hJ₂⟩ := inp.hApprox_tendsto v (ε / 2) (by linarith)
    let j := max J₁ J₂
    have hu : inp.cappedDist (inp.rho u) (inp.approx j u) ≤ ε / 2 := by
      rw [inp.hcappedDist_symm]
      exact hJ₁ j (le_max_left _ _)
    have hv := hJ₂ j (le_max_right _ _)
    have hne := inp.hApprox_nonexp j u v
    have ht1 := inp.hcappedDist_tri (inp.rho u) (inp.approx j u) (inp.rho v)
    have ht2 := inp.hcappedDist_tri (inp.approx j u) (inp.approx j v) (inp.rho v)
    linarith
  · -- Tensor product compatibility via `j → ∞`
    intro u v
    apply inp.hcappedDist_eq_zero
    apply le_antisymm _ (inp.hcappedDist_nonneg _ _)
    apply le_of_forall_pos_le_add
    intro ε hε
    obtain ⟨J₁, hJ₁⟩ := inp.hApprox_tendsto (inp.padTensor u v) (ε / 2) (by linarith)
    obtain ⟨J₂, hJ₂⟩ := inp.hApprox_tensor u v (ε / 2) (by linarith)
    let j := max J₁ J₂
    have h1 : inp.cappedDist (inp.rho (inp.padTensor u v)) (inp.approx j (inp.padTensor u v)) ≤ ε / 2 := by
      rw [inp.hcappedDist_symm]
      exact hJ₁ j (le_max_left _ _)
    have h2 := hJ₂ j (le_max_right _ _)
    have ht := inp.hcappedDist_tri (inp.rho (inp.padTensor u v))
      (inp.approx j (inp.padTensor u v)) (inp.cappedTensor (inp.rho u) (inp.rho v))
    linarith
  · -- Unimodular equivariance via `j → ∞`
    intro g v
    apply inp.hcappedDist_eq_zero
    apply le_antisymm _ (inp.hcappedDist_nonneg _ _)
    apply le_of_forall_pos_le_add
    intro ε hε
    obtain ⟨J₁, hJ₁⟩ := inp.hApprox_tendsto (inp.padAct g v) (ε / 2) (by linarith)
    obtain ⟨J₂, hJ₂⟩ := inp.hApprox_equiv g v (ε / 2) (by linarith)
    let j := max J₁ J₂
    have h1 : inp.cappedDist (inp.rho (inp.padAct g v)) (inp.approx j (inp.padAct g v)) ≤ ε / 2 := by
      rw [inp.hcappedDist_symm]
      exact hJ₁ j (le_max_left _ _)
    have h2 := hJ₂ j (le_max_right _ _)
    have ht := inp.hcappedDist_tri (inp.rho (inp.padAct g v))
      (inp.approx j (inp.padAct g v)) (inp.cappedAct g (inp.rho v))
    linarith
  · -- Nested binary residue recovery from `binProj (approx j v) → binRes v` + nonexpansiveness of `binProj`
    intro v
    apply inp.hbinDist_eq_zero
    apply le_antisymm _ (inp.hbinDist_nonneg _ _)
    apply le_of_forall_pos_le_add
    intro ε hε
    obtain ⟨J₁, hJ₁⟩ := inp.hApprox_tendsto v (ε / 2) (by linarith)
    obtain ⟨J₂, hJ₂⟩ := inp.hApprox_bin v (ε / 2) (by linarith)
    let j := max J₁ J₂
    have h1 : inp.binDist (inp.binProj (inp.rho v)) (inp.binProj (inp.approx j v)) ≤ ε / 2 := by
      calc inp.binDist (inp.binProj (inp.rho v)) (inp.binProj (inp.approx j v))
          ≤ inp.cappedDist (inp.rho v) (inp.approx j v) := inp.hbinProj_nonexp _ _
        _ = inp.cappedDist (inp.approx j v) (inp.rho v) := inp.hcappedDist_symm _ _
        _ ≤ ε / 2 := hJ₁ j (le_max_left _ _)
    have h2 : inp.binDist (inp.binProj (inp.approx j v)) (inp.binRes v) ≤ ε / 2 :=
      hJ₂ j (le_max_right _ _)
    have ht := inp.hbinDist_tri (inp.binProj (inp.rho v)) (inp.binProj (inp.approx j v)) (inp.binRes v)
    linarith
  · -- Lipschitz bound: `Lip_res ≤ Lip_f` from `Lip_res ≤ Lip_f + sigma j` and `sigma j → 0`.
    apply le_of_forall_pos_le_add
    intro ε hε
    obtain ⟨J₀, hJ₀⟩ := inp.hsigma_tendsto ε hε
    linarith [inp.hLip_from_nonexp J₀, hJ₀ J₀ le_rfl]
  · -- Energy bound: `J_res ≤ J_f` via `J(F_j) → J(f)`, `J(P_j F_j) ≤ J(F_j)`, and LSC.
    apply inp.hLSC inp.J_f
    intro ε hε
    obtain ⟨J₁, hJ₁⟩ := inp.hJ_sep_tendsto (ε / 3) (by linarith)
    -- Pick `Y > 0` large enough so `C_tail * Lip_f^2 / Y ≤ ε / 3`.
    have hCtail_nn : 0 ≤ inp.C_tail := inp.hC_tail
    let Y := 3 * (inp.C_tail * inp.Lip_f ^ 2 + 1) / ε
    have hY_pos : 0 < Y := by positivity
    obtain ⟨J₂, hJ₂⟩ := inp.hJ_diff_trunc Y hY_pos (ε / 3) (by linarith)
    refine ⟨max J₁ J₂, fun j hj => ?_⟩
    have hsep := (abs_le.mp (hJ₁ j (le_trans (le_max_left _ _) hj))).2
    have hdiff := (abs_le.mp (hJ₂ j (le_trans (le_max_right _ _) hj))).2
    have htail : inp.C_tail * inp.Lip_f ^ 2 / Y ≤ ε / 3 := by
      have hdenom : 0 < inp.C_tail * inp.Lip_f ^ 2 + 1 := by positivity
      calc inp.C_tail * inp.Lip_f ^ 2 / Y
          = inp.C_tail * inp.Lip_f ^ 2 * ε / (3 * (inp.C_tail * inp.Lip_f ^ 2 + 1)) := by
            simp only [Y]; field_simp [hε.ne', hdenom.ne']
        _ ≤ (inp.C_tail * inp.Lip_f ^ 2 + 1) * ε / (3 * (inp.C_tail * inp.Lip_f ^ 2 + 1)) := by
            gcongr; linarith
        _ = ε / 3 := by field_simp [hdenom.ne']
    linarith [inp.hGrading_noninc j]

/-! ## Section 4.3: Theorem 4.3 (Simultaneous Transport of Two Subgroup Measurements) -/

/-- Elementary logarithm-vs-power bound: for `k ≥ 1` and `α > 0`, `log k ≤ k^α / α`. -/
theorem log_le_rpow_div_alpha {k α : ℝ} (hk : 1 ≤ k) (hα : 0 < α) :
    Real.log k ≤ k ^ α / α := by
  have hk_pos : 0 < k := by linarith
  have hpow_pos : 0 < k ^ α := Real.rpow_pos_of_pos hk_pos α
  have hlog : Real.log (k ^ α) ≤ k ^ α - 1 := Real.log_le_sub_one_of_pos hpow_pos
  rw [Real.log_rpow hk_pos] at hlog
  rw [le_div_iff₀' hα]
  linarith

/-- **Theorem 4.3(1)** (Column arrows + vanishing marker-step distance). -/
theorem thm_4_3_1_column_arrows_proof
    (inp : MixedTransportInput)
    (σ₁ : ∀ m, inp.Packet₁ m) (σ₂ : ∀ m, inp.Packet₂ m) :
    ∀ c : inp.ColIdx,
      inp.W.Arrow (inp.colHom c) (inp.markerState c) (inp.limState₁ σ₁) ∧
      inp.W.Arrow (inp.colHom c) (inp.markerState c) (inp.limState₂ σ₂) ∧
      inp.markerStepDist c = 0 := by
  intro c
  obtain ⟨h1, h2⟩ := inp.hCol_flag_all σ₁ σ₂ c
  refine ⟨h1, h2, ?_⟩
  apply le_antisymm _ (inp.hmarkerStepDist_nonneg c)
  apply le_of_forall_pos_le_add
  intro ε hε
  linarith [inp.hmarkerStepDist_vanish c ε hε]

/-- **Theorem 4.3(2)** (Row arrows + cold low-binary residue deduced from `size ≤ 0`). -/
theorem thm_4_3_2_row_arrows_cold_proof
    (inp : MixedTransportInput)
    (σ₁ : ∀ m, inp.Packet₁ m) (σ₂ : ∀ m, inp.Packet₂ m) :
    ∀ r : inp.RowIdx,
      inp.W.Arrow (inp.rowHom r) (inp.limState₁ σ₁) (inp.rowState r) ∧
      inp.W.Arrow (inp.rowHom r) (inp.limState₂ σ₂) (inp.rowState r) ∧
      inp.W.restrict (inp.lowIncl r) (inp.rowState r) = inp.W.cold (inp.LowSub r) := by
  intro r
  obtain ⟨h1, h2, hsz⟩ := inp.hRow_flag_all σ₁ σ₂ r
  refine ⟨h1, h2, ?_⟩
  have hle : inp.W.le (inp.W.cold (inp.LowSub r)) (inp.W.restrict (inp.lowIncl r) (inp.rowState r)) :=
    inp.W.cold_le _
  have hge : 0 ≤ inp.W.size (inp.W.restrict (inp.lowIncl r) (inp.rowState r)) := by
    rw [← inp.W.size_cold (inp.LowSub r)]
    exact inp.W.size_mono hle
  have heq_sz : inp.W.size (inp.W.cold (inp.LowSub r)) =
      inp.W.size (inp.W.restrict (inp.lowIncl r) (inp.rowState r)) := by
    rw [inp.W.size_cold]
    linarith
  exact (inp.W.eq_of_le_of_size_eq hle heq_sz).symm

/-- Exact 3-step limit order of Section 4.3:
given two limiting sizes `a, b` approximated along a cluster subsequence `m → ∞` by
`lenA m, lenB m` with per-scale error controlled by `τ_m → 0`, `rhoMesh m → 0`, and
`rem m u ξ → 0`, first send `m → ∞` (at fixed `u ≥ 1, ξ > 0`), then `ξ ↓ 0` (at fixed `u`),
and finally `u → ∞` to conclude `a = b`. -/
private theorem eq_of_three_step_limit
    {a b C₃ L_Q : ℝ}
    {L_sup q_star : ℝ → ℝ → ℝ}
    {lenA lenB τSeq rhoMesh : ℕ → ℝ}
    {rem : ℕ → ℝ → ℝ → ℝ}
    (hC₃ : 0 ≤ C₃) (_hL_Q : 0 ≤ L_Q)
    (hL_sup : ∀ u ξ : ℝ, 1 ≤ u → 0 < ξ → 0 ≤ L_sup u ξ)
    (hq_star : ∀ u ξ : ℝ, 1 ≤ u → 0 < ξ → 0 ≤ q_star u ξ)
    (hτ_nonneg : ∀ m, 0 ≤ τSeq m)
    (hrho_nonneg : ∀ m, 0 ≤ rhoMesh m)
    (hτ_tendsto : ∀ ε : ℝ, 0 < ε → ∃ M : ℕ, ∀ m : ℕ, M ≤ m → τSeq m ≤ ε)
    (hrho_tendsto : ∀ ε : ℝ, 0 < ε → ∃ M : ℕ, ∀ m : ℕ, M ≤ m → rhoMesh m ≤ ε)
    (hrem_tendsto : ∀ (u ξ : ℝ), 1 ≤ u → 0 < ξ →
      ∀ ε : ℝ, 0 < ε → ∃ M : ℕ, ∀ m : ℕ, M ≤ m → rem m u ξ ≤ ε)
    (hcluster : ∀ (ε : ℝ) (M : ℕ), 0 < ε →
      ∃ m : ℕ, M ≤ m ∧ |lenA m - a| ≤ ε ∧ |lenB m - b| ≤ ε)
    (hscale_err : ∃ M₀ : ℕ, ∀ m : ℕ, M₀ ≤ m → ∀ (u ξ : ℝ), 1 ≤ u → 0 < ξ →
      |lenA m - lenB m| ≤
        C₃ ^ 2 / u +
          (C₃ + Real.sqrt L_Q) *
            (2 * (5 * Real.sqrt 2 + 2) * ξ +
              Real.sqrt (12 * L_sup u ξ * (8 * q_star u ξ * τSeq m + 2 * rhoMesh m)) + rem m u ξ)) :
    a = b := by
  let M_const : ℝ := C₃ + Real.sqrt L_Q + 1
  have hM_pos : 0 < M_const := by positivity
  have hleM : C₃ + Real.sqrt L_Q ≤ M_const := by simp only [M_const]; linarith
  let Kξ : ℝ := 2 * (5 * Real.sqrt 2 + 2)
  have hKξ_pos : 0 < Kξ := by positivity
  -- Step 1 (`m → ∞` at fixed `u ≥ 1, ξ > 0`):
  have hstep1 : ∀ (u ξ : ℝ), 1 ≤ u → 0 < ξ →
      |a - b| ≤ C₃ ^ 2 / u + (C₃ + Real.sqrt L_Q) * (Kξ * ξ) := by
    intro u ξ hu hξ
    have hL_nn : 0 ≤ L_sup u ξ := hL_sup u ξ hu hξ
    have hq_nn : 0 ≤ q_star u ξ := hq_star u ξ hu hξ
    apply le_of_forall_pos_le_add
    intro η hη
    obtain ⟨M₀, hM₀⟩ := hscale_err
    have hε_lim_pos : 0 < η / 6 := by positivity
    have hε_rem_pos : 0 < η / (3 * M_const) := by positivity
    let target : ℝ := (η / (3 * M_const)) ^ 2
    have htarget_pos : 0 < target := by positivity
    have hε_τ_pos : 0 < target / (24 * (L_sup u ξ + 1) * (8 * q_star u ξ + 1)) := by positivity
    have hε_ρ_pos : 0 < target / (48 * (L_sup u ξ + 1)) := by positivity
    obtain ⟨M_τ, hM_τ⟩ := hτ_tendsto _ hε_τ_pos
    obtain ⟨M_ρ, hM_ρ⟩ := hrho_tendsto _ hε_ρ_pos
    obtain ⟨M_rem, hM_rem⟩ := hrem_tendsto u ξ hu hξ _ hε_rem_pos
    let M_all : ℕ := max (max M₀ M_τ) (max M_ρ M_rem)
    obtain ⟨m, hm_ge, hlenA, hlenB⟩ := hcluster (η / 6) M_all hε_lim_pos
    have hm0 : M₀ ≤ m := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hm_ge
    have hmτ : M_τ ≤ m := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hm_ge
    have hmρ : M_ρ ≤ m := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hm_ge
    have hmrem : M_rem ≤ m := le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hm_ge
    have hτm : τSeq m ≤ target / (24 * (L_sup u ξ + 1) * (8 * q_star u ξ + 1)) := hM_τ m hmτ
    have hρm : rhoMesh m ≤ target / (48 * (L_sup u ξ + 1)) := hM_ρ m hmρ
    have hremm : rem m u ξ ≤ η / (3 * M_const) := hM_rem m hmrem
    have hrad : 12 * L_sup u ξ * (8 * q_star u ξ * τSeq m + 2 * rhoMesh m) ≤ target := by
      have hden1 : (L_sup u ξ + 1 : ℝ) ≠ 0 := by positivity
      have hden2 : (8 * q_star u ξ + 1 : ℝ) ≠ 0 := by positivity
      have hpart1 : 12 * L_sup u ξ * (8 * q_star u ξ * τSeq m) ≤ target / 2 := by
        have hmul1 : 8 * q_star u ξ * τSeq m ≤
            (8 * q_star u ξ + 1) * (target / (24 * (L_sup u ξ + 1) * (8 * q_star u ξ + 1))) :=
          mul_le_mul (by linarith) hτm (hτ_nonneg m) (by positivity)
        have h1' : 12 * L_sup u ξ * (8 * q_star u ξ * τSeq m) ≤
            12 * (L_sup u ξ + 1) * ((8 * q_star u ξ + 1) *
              (target / (24 * (L_sup u ξ + 1) * (8 * q_star u ξ + 1)))) :=
          mul_le_mul (by linarith) hmul1 (mul_nonneg (by positivity) (hτ_nonneg m)) (by positivity)
        calc 12 * L_sup u ξ * (8 * q_star u ξ * τSeq m)
            ≤ 12 * (L_sup u ξ + 1) * ((8 * q_star u ξ + 1) *
                (target / (24 * (L_sup u ξ + 1) * (8 * q_star u ξ + 1)))) := h1'
          _ = target / 2 := by field_simp [hden1, hden2]; ring
      have hpart2 : 12 * L_sup u ξ * (2 * rhoMesh m) ≤ target / 2 := by
        have h2' : 12 * L_sup u ξ * (2 * rhoMesh m) ≤
            12 * (L_sup u ξ + 1) * (2 * (target / (48 * (L_sup u ξ + 1)))) :=
          mul_le_mul (by linarith) (by linarith) (by linarith [hrho_nonneg m]) (by positivity)
        calc 12 * L_sup u ξ * (2 * rhoMesh m)
            ≤ 12 * (L_sup u ξ + 1) * (2 * (target / (48 * (L_sup u ξ + 1)))) := h2'
          _ = target / 2 := by field_simp [hden1]; ring
      linarith
    have hsqrt : Real.sqrt (12 * L_sup u ξ * (8 * q_star u ξ * τSeq m + 2 * rhoMesh m)) ≤ η / (3 * M_const) := by
      calc Real.sqrt (12 * L_sup u ξ * (8 * q_star u ξ * τSeq m + 2 * rhoMesh m))
          ≤ Real.sqrt target := Real.sqrt_le_sqrt hrad
        _ = η / (3 * M_const) := Real.sqrt_sq (by positivity)
    have hterm_sqrt : (C₃ + Real.sqrt L_Q) *
        Real.sqrt (12 * L_sup u ξ * (8 * q_star u ξ * τSeq m + 2 * rhoMesh m)) ≤ η / 3 := by
      calc (C₃ + Real.sqrt L_Q) * Real.sqrt (12 * L_sup u ξ * (8 * q_star u ξ * τSeq m + 2 * rhoMesh m))
          ≤ M_const * (η / (3 * M_const)) :=
            mul_le_mul hleM hsqrt (Real.sqrt_nonneg _) hM_pos.le
        _ = η / 3 := by field_simp [hM_pos.ne']
    have hterm_rem : (C₃ + Real.sqrt L_Q) * rem m u ξ ≤ η / 3 := by
      have hnn : 0 ≤ C₃ + Real.sqrt L_Q := by positivity
      calc (C₃ + Real.sqrt L_Q) * rem m u ξ
          ≤ (C₃ + Real.sqrt L_Q) * (η / (3 * M_const)) :=
            mul_le_mul_of_nonneg_left hremm hnn
        _ ≤ M_const * (η / (3 * M_const)) :=
            mul_le_mul_of_nonneg_right hleM (by positivity)
        _ = η / 3 := by field_simp [hM_pos.ne']
    have hsc := hM₀ m hm0 u ξ hu hξ
    have hsplit :
        (C₃ + Real.sqrt L_Q) *
          (Kξ * ξ + Real.sqrt (12 * L_sup u ξ * (8 * q_star u ξ * τSeq m + 2 * rhoMesh m)) + rem m u ξ) =
        (C₃ + Real.sqrt L_Q) * (Kξ * ξ) +
          (C₃ + Real.sqrt L_Q) * Real.sqrt (12 * L_sup u ξ * (8 * q_star u ξ * τSeq m + 2 * rhoMesh m)) +
          (C₃ + Real.sqrt L_Q) * rem m u ξ := by ring
    change |lenA m - lenB m| ≤ C₃ ^ 2 / u +
      (C₃ + Real.sqrt L_Q) *
        (Kξ * ξ + Real.sqrt (12 * L_sup u ξ * (8 * q_star u ξ * τSeq m + 2 * rhoMesh m)) + rem m u ξ) at hsc
    have htri : |a - b| ≤ |lenA m - a| + |lenA m - lenB m| + |lenB m - b| := by
      have h1 : a - b = -(lenA m - a) + (lenA m - lenB m) + (lenB m - b) := by ring
      rw [h1]
      calc |-(lenA m - a) + (lenA m - lenB m) + (lenB m - b)|
          ≤ |-(lenA m - a) + (lenA m - lenB m)| + |lenB m - b| := abs_add_le _ _
        _ ≤ |-(lenA m - a)| + |lenA m - lenB m| + |lenB m - b| := by
            gcongr; exact abs_add_le _ _
        _ = |lenA m - a| + |lenA m - lenB m| + |lenB m - b| := by rw [abs_neg]
    linarith
  -- Step 2 (`ξ ↓ 0` at fixed `u ≥ 1`):
  have hstep2 : ∀ u : ℝ, 1 ≤ u → |a - b| ≤ C₃ ^ 2 / u := by
    intro u hu
    apply le_of_forall_pos_le_add
    intro ε hε
    let ξ : ℝ := ε / (M_const * Kξ)
    have hξ_pos : 0 < ξ := by positivity
    have h1 := hstep1 u ξ hu hξ_pos
    have hterm : (C₃ + Real.sqrt L_Q) * (Kξ * ξ) ≤ ε := by
      calc (C₃ + Real.sqrt L_Q) * (Kξ * ξ)
          ≤ M_const * (Kξ * ξ) := by gcongr
        _ = ε := by simp only [ξ]; field_simp [hM_pos.ne', hKξ_pos.ne']
    linarith
  -- Step 3 (`u → ∞`):
  have hab : |a - b| ≤ 0 := by
    apply le_of_forall_pos_le_add
    intro ε hε
    rw [zero_add]
    let u : ℝ := max 1 ((C₃ ^ 2 + 1) / ε)
    have hu1 : 1 ≤ u := le_max_left _ _
    have hu_gt : (C₃ ^ 2 + 1) / ε ≤ u := le_max_right _ _
    have h1 := hstep2 u hu1
    have hterm : C₃ ^ 2 / u ≤ ε := by
      have hC3_pos : 0 < C₃ ^ 2 + 1 := by positivity
      calc C₃ ^ 2 / u
          ≤ (C₃ ^ 2 + 1) / u := by gcongr; linarith
        _ ≤ (C₃ ^ 2 + 1) / ((C₃ ^ 2 + 1) / ε) := by gcongr
        _ = ε := by field_simp [hε.ne', hC3_pos.ne']
    exact h1.trans hterm
  have hzero : |a - b| = 0 := le_antisymm hab (abs_nonneg _)
  exact sub_eq_zero.mp (abs_eq_zero.mp hzero)

/-- **Theorem 4.3 (simultaneous residues)** (full proof). -/
theorem thm_4_3_simultaneous_residues_proof
    (inp : MixedTransportInput) :
    (∀ τ : ℝ, 0 < τ → τ ≤ 1 → ∃ m₀ : ℕ, ∀ m : ℕ, m₀ ≤ m → inp.pFail m τ ≤ 1 / 2) ∧
    ∃ (σ₁ : ∀ m, inp.Packet₁ m) (σ₂ : ∀ m, inp.Packet₂ m),
      inp.W.size (inp.W.restrict inp.incl₁ (inp.limState₁ σ₁)) =
        inp.W.size (inp.W.restrict inp.incl₁' (inp.limState₂ σ₂)) ∧
      inp.W.size (inp.W.restrict inp.incl₂ (inp.limState₁ σ₁)) =
        inp.W.size (inp.W.restrict inp.incl₂' (inp.limState₂ σ₂)) ∧
      (∀ c : inp.ColIdx,
        inp.W.Arrow (inp.colHom c) (inp.markerState c) (inp.limState₁ σ₁) ∧
        inp.W.Arrow (inp.colHom c) (inp.markerState c) (inp.limState₂ σ₂) ∧
        inp.markerStepDist c = 0) ∧
      (∀ r : inp.RowIdx,
        inp.W.Arrow (inp.rowHom r) (inp.limState₁ σ₁) (inp.rowState r) ∧
        inp.W.Arrow (inp.rowHom r) (inp.limState₂ σ₂) (inp.rowState r) ∧
        inp.W.restrict (inp.lowIncl r) (inp.rowState r) = inp.W.cold (inp.LowSub r)) := by
  have hpfail : ∀ τ : ℝ, 0 < τ → τ ≤ 1 →
      ∃ m₀ : ℕ, ∀ m : ℕ, m₀ ≤ m → inp.pFail m τ ≤ 1 / 2 := by
    intro τ hτ_pos hτ_le1
    have hCF_pos : 0 < inp.C_F τ := inp.hC_F τ hτ_pos hτ_le1
    -- Negative exponent `γ = 2 * β_- - 3/2 > 0`, and `α = γ / 2 > 0`.
    let γ : ℝ := 2 * inp.β_minus - (3 : ℝ) / 2
    have hγ_pos : 0 < γ := by simp only [γ]; linarith [inp.hβ_gt]
    let α : ℝ := γ / 2
    have hα_pos : 0 < α := by positivity
    -- Constant `K = C_F τ / τ^2 * (2 + 1/α)`.
    let K : ℝ := inp.C_F τ / τ ^ 2 * (2 + 1 / α)
    have hK_pos : 0 < K := by positivity
    -- Choose `M ≥ 1` large enough that `K * M^(-α) ≤ 1/2`, i.e., `(2 * K)^(1/α) ≤ M`.
    let M : ℝ := max 1 ((2 * K) ^ (1 / α))
    obtain ⟨m₁, hm₁⟩ := inp.hδ_lower
    obtain ⟨m₂, hm₂⟩ := inp.hkSeq_tendsto M
    refine ⟨max m₁ m₂, fun m hm => ?_⟩
    have hm_ge1 : m₁ ≤ m := le_trans (le_max_left _ _) hm
    have hm_ge2 : m₂ ≤ m := le_trans (le_max_right _ _) hm
    have hk_ge_M : M ≤ inp.kSeq m := hm₂ m hm_ge2
    have hk_ge1 : 1 ≤ inp.kSeq m := le_trans (le_max_left _ _) hk_ge_M
    have hk_pos : 0 < inp.kSeq m := by linarith
    have hδ_lb : (inp.kSeq m) ^ (-(1 : ℝ) / 2 + inp.ε_mass) ≤ inp.δ m := hm₁ m hm_ge1
    have hδ_lb' : (inp.kSeq m) ^ (-(1 : ℝ) / 2) ≤ inp.δ m := by
      have hmono : (inp.kSeq m) ^ (-(1 : ℝ) / 2) ≤ (inp.kSeq m) ^ (-(1 : ℝ) / 2 + inp.ε_mass) :=
        Real.rpow_le_rpow_of_exponent_le hk_ge1 (by linarith [inp.hε_mass])
      exact hmono.trans hδ_lb
    have hstep0 := inp.hpFail_bound m hk_ge1 τ hτ_pos hτ_le1
    -- Bound `(1 / k) + (1 + log k) / k^β_- ≤ (2 + 1/α) * k^{α - β_-}` since `β_- < 1` and `log k ≤ k^α / α`.
    have hlog_le : Real.log (inp.kSeq m) ≤ (inp.kSeq m) ^ α / α :=
      log_le_rpow_div_alpha hk_ge1 hα_pos
    have h1_le_kα : (1 : ℝ) ≤ (inp.kSeq m) ^ α :=
      Real.one_le_rpow hk_ge1 hα_pos.le
    have h1_over_k : 1 / inp.kSeq m ≤ (inp.kSeq m) ^ (α - inp.β_minus) := by
      have hk_inv : 1 / inp.kSeq m = (inp.kSeq m) ^ (-(1 : ℝ)) := by
        rw [Real.rpow_neg_one, one_div]
      rw [hk_inv]
      exact Real.rpow_le_rpow_of_exponent_le hk_ge1 (by linarith [inp.hβ_lt])
    have h2_term : (1 + Real.log (inp.kSeq m)) / (inp.kSeq m) ^ inp.β_minus ≤
        (1 + 1 / α) * (inp.kSeq m) ^ (α - inp.β_minus) := by
      have hnum : 1 + Real.log (inp.kSeq m) ≤ (1 + 1 / α) * (inp.kSeq m) ^ α := by
        calc 1 + Real.log (inp.kSeq m)
            ≤ (inp.kSeq m) ^ α + (inp.kSeq m) ^ α / α := add_le_add h1_le_kα hlog_le
          _ = (1 + 1 / α) * (inp.kSeq m) ^ α := by ring
      calc (1 + Real.log (inp.kSeq m)) / (inp.kSeq m) ^ inp.β_minus
          ≤ ((1 + 1 / α) * (inp.kSeq m) ^ α) / (inp.kSeq m) ^ inp.β_minus := by
            exact div_le_div_of_nonneg_right hnum (Real.rpow_pos_of_pos hk_pos _).le
        _ = (1 + 1 / α) * ((inp.kSeq m) ^ α / (inp.kSeq m) ^ inp.β_minus) := by ring
        _ = (1 + 1 / α) * (inp.kSeq m) ^ (α - inp.β_minus) := by
            rw [← Real.rpow_sub hk_pos]
    have hbrack :
        1 / inp.kSeq m + (1 + Real.log (inp.kSeq m)) / (inp.kSeq m) ^ inp.β_minus ≤
          (2 + 1 / α) * (inp.kSeq m) ^ (α - inp.β_minus) := by
      linarith
    have hfront :
        inp.C_F τ * (inp.kSeq m) ^ (1 - inp.β_minus) / (τ ^ 2 * inp.δ m) ≤
          inp.C_F τ / τ ^ 2 * (inp.kSeq m) ^ ((3 : ℝ) / 2 - inp.β_minus) := by
      have hδ_pos : 0 < inp.δ m := inp.hδ_pos m
      have h1 : inp.C_F τ * (inp.kSeq m) ^ (1 - inp.β_minus) / (τ ^ 2 * inp.δ m) ≤
          inp.C_F τ * (inp.kSeq m) ^ (1 - inp.β_minus) / (τ ^ 2 * (inp.kSeq m) ^ (-(1 : ℝ) / 2)) := by
        apply div_le_div_of_nonneg_left (mul_nonneg hCF_pos.le (Real.rpow_pos_of_pos hk_pos _).le)
        · exact mul_pos (pow_pos hτ_pos 2) (Real.rpow_pos_of_pos hk_pos _)
        · exact mul_le_mul_of_nonneg_left hδ_lb' (pow_nonneg hτ_pos.le 2)
      calc inp.C_F τ * (inp.kSeq m) ^ (1 - inp.β_minus) / (τ ^ 2 * inp.δ m)
          ≤ inp.C_F τ * (inp.kSeq m) ^ (1 - inp.β_minus) /
              (τ ^ 2 * (inp.kSeq m) ^ (-(1 : ℝ) / 2)) := h1
        _ = inp.C_F τ / τ ^ 2 * ((inp.kSeq m) ^ (1 - inp.β_minus) /
              (inp.kSeq m) ^ (-(1 : ℝ) / 2)) := by ring
        _ = inp.C_F τ / τ ^ 2 * (inp.kSeq m) ^ ((3 : ℝ) / 2 - inp.β_minus) := by
            rw [← Real.rpow_sub hk_pos]
            congr 2; ring
    have hprod :
        inp.pFail m τ ≤ K * (inp.kSeq m) ^ (-α) := by
      have hbrack_nn : 0 ≤ 1 / inp.kSeq m + (1 + Real.log (inp.kSeq m)) / (inp.kSeq m) ^ inp.β_minus := by
        have hlog_nn : 0 ≤ Real.log (inp.kSeq m) := Real.log_nonneg hk_ge1
        have hrp_nn : 0 ≤ (inp.kSeq m) ^ inp.β_minus := (Real.rpow_pos_of_pos hk_pos _).le
        exact add_nonneg (by positivity) (div_nonneg (by linarith) hrp_nn)
      have hfront_nn : 0 ≤ inp.C_F τ / τ ^ 2 * (inp.kSeq m) ^ ((3 : ℝ) / 2 - inp.β_minus) :=
        mul_nonneg (div_nonneg hCF_pos.le (pow_nonneg hτ_pos.le 2)) (Real.rpow_pos_of_pos hk_pos _).le
      have hmul := mul_le_mul hfront hbrack hbrack_nn hfront_nn
      have hexp :
          (inp.kSeq m) ^ ((3 : ℝ) / 2 - inp.β_minus) * (inp.kSeq m) ^ (α - inp.β_minus) =
            (inp.kSeq m) ^ (-α) := by
        rw [← Real.rpow_add hk_pos]
        congr 1
        simp only [α, γ]; ring
      calc inp.pFail m τ
          ≤ inp.C_F τ * (inp.kSeq m) ^ (1 - inp.β_minus) / (τ ^ 2 * inp.δ m) *
              (1 / inp.kSeq m + (1 + Real.log (inp.kSeq m)) / (inp.kSeq m) ^ inp.β_minus) := hstep0
        _ ≤ (inp.C_F τ / τ ^ 2 * (inp.kSeq m) ^ ((3 : ℝ) / 2 - inp.β_minus)) *
              ((2 + 1 / α) * (inp.kSeq m) ^ (α - inp.β_minus)) := hmul
        _ = K * ((inp.kSeq m) ^ ((3 : ℝ) / 2 - inp.β_minus) *
              (inp.kSeq m) ^ (α - inp.β_minus)) := by simp only [K]; ring
        _ = K * (inp.kSeq m) ^ (-α) := by rw [hexp]
    have hM_bound : (2 * K) ^ (1 / α) ≤ inp.kSeq m := le_trans (le_max_right _ _) hk_ge_M
    have h2K_le : 2 * K ≤ (inp.kSeq m) ^ α := by
      have h1 := Real.rpow_le_rpow (Real.rpow_nonneg (by positivity) _) hM_bound hα_pos.le
      rw [← Real.rpow_mul (by positivity), one_div_mul_cancel hα_pos.ne', Real.rpow_one] at h1
      exact h1
    have hfinal : K * (inp.kSeq m) ^ (-α) ≤ 1 / 2 := by
      rw [Real.rpow_neg hk_pos.le, ← div_eq_mul_inv, div_le_iff₀ (Real.rpow_pos_of_pos hk_pos _)]
      linarith
    exact hprod.trans hfinal
  refine ⟨hpfail, ?_⟩
  -- Step 2: Construct a strictly increasing threshold sequence `M_mono r` where
  -- `pFail m (1 / (r + 1)) ≤ 1/2` for all `m ≥ M_mono r`, giving a growing prefix stage
  -- `rStage m → ∞` with `τSeq m = 1 / (rStage m + 1) → 0`.
  classical
  have hτ_pos_nat : ∀ r : ℕ, (0 : ℝ) < 1 / ((r : ℝ) + 1) := fun _ => by positivity
  have hτ_le1_nat : ∀ r : ℕ, (1 : ℝ) / ((r : ℝ) + 1) ≤ 1 := fun r => by
    rw [div_le_one (by positivity)]; linarith
  let M0 : ℕ → ℕ := fun r =>
    Classical.choose (hpfail (1 / ((r : ℝ) + 1)) (hτ_pos_nat r) (hτ_le1_nat r))
  have hM0_spec : ∀ r m : ℕ, M0 r ≤ m → inp.pFail m (1 / ((r : ℝ) + 1)) ≤ 1 / 2 :=
    fun r => Classical.choose_spec (hpfail (1 / ((r : ℝ) + 1)) (hτ_pos_nat r) (hτ_le1_nat r))
  let M_mono : ℕ → ℕ := Nat.rec (M0 0) (fun r prev => max (prev + 1) (M0 (r + 1)))
  have hM_mono_ge : ∀ r : ℕ, M0 r ≤ M_mono r := by
    intro r; cases r with
    | zero => exact le_rfl
    | succ r => exact le_max_right _ _
  have hM_mono_step : ∀ r : ℕ, M_mono r < M_mono (r + 1) := fun r =>
    Nat.lt_of_lt_of_le (Nat.lt_succ_self _) (le_max_left _ _)
  have hM_mono_strict : StrictMono M_mono := strictMono_nat_of_lt_succ hM_mono_step
  have hM_mono_id_le : ∀ r : ℕ, r ≤ M_mono r := hM_mono_strict.id_le
  -- For each `m`, define `rStage m` as the largest `r` with `M_mono r ≤ m` (or `0` if `m < M_mono 0`).
  have hexists_gt : ∀ m : ℕ, ∃ r : ℕ, m < M_mono r := fun m =>
    ⟨m + 1, Nat.lt_of_lt_of_le (Nat.lt_succ_self m) (hM_mono_id_le (m + 1))⟩
  let firstGt : ℕ → ℕ := fun m =>
    @Nat.find (fun r => m < M_mono r) (fun r => Nat.decLt m (M_mono r)) (hexists_gt m)
  let rStage : ℕ → ℕ := fun m => firstGt m - 1
  have hrStage_spec : ∀ m : ℕ, M_mono 0 ≤ m →
      M_mono (rStage m) ≤ m ∧ m < M_mono (rStage m + 1) := by
    intro m hm0
    have hgt : m < M_mono (firstGt m) :=
      @Nat.find_spec (fun r => m < M_mono r) (fun r => Nat.decLt m (M_mono r)) (hexists_gt m)
    have hpos : 0 < firstGt m := by
      by_contra h0
      have hfg0 : firstGt m = 0 := Nat.eq_zero_of_not_pos h0
      rw [hfg0] at hgt
      omega
    have hpred_lt : firstGt m - 1 < firstGt m := Nat.sub_lt hpos Nat.zero_lt_one
    have hnot_gt : ¬ (m < M_mono (firstGt m - 1)) :=
      @Nat.find_min (fun r => m < M_mono r) (fun r => Nat.decLt m (M_mono r)) (hexists_gt m) _ hpred_lt
    have hsucc : rStage m + 1 = firstGt m := Nat.sub_add_cancel hpos
    exact ⟨Nat.le_of_not_lt hnot_gt, by rwa [hsucc]⟩
  have hrStage_ge : ∀ R m : ℕ, M_mono R ≤ m → R ≤ rStage m := by
    intro R m hmR
    have hm0 : M_mono 0 ≤ m := (hM_mono_strict.monotone (Nat.zero_le R)).trans hmR
    have hlt := (hrStage_spec m hm0).2
    by_contra hnot
    have hle_succ : rStage m + 1 ≤ R := by omega
    have hmono := hM_mono_strict.monotone hle_succ
    omega
  let τSeq : ℕ → ℝ := fun m => 1 / ((rStage m : ℝ) + 1)
  have hτSeq_tendsto : ∀ ε : ℝ, 0 < ε → ∃ M : ℕ, ∀ m : ℕ, M ≤ m → τSeq m ≤ ε := by
    intro ε hε
    obtain ⟨R, hR⟩ := exists_nat_gt (1 / ε)
    refine ⟨M_mono R, fun m hm => ?_⟩
    have hR_le : R ≤ rStage m := hrStage_ge R m hm
    have hR_le' : (R : ℝ) ≤ (rStage m : ℝ) := by exact_mod_cast hR_le
    have hlt : 1 / ε < (rStage m : ℝ) + 1 := by linarith
    simp only [τSeq]
    rw [div_le_iff₀ (by positivity)]
    have := (div_lt_iff₀ hε).mp hlt
    linarith
  -- Step 3: Per-scale continuity from above (`Antitone.measure_iInter`) at every `m ≥ M_mono 0`.
  have hsample_at : ∀ m : ℕ, M_mono 0 ≤ m →
      ∃ ω : inp.SampleSpace m,
        ∀ N : ℕ, ∃ n : ℕ, N ≤ n ∧ ω ∈ inp.Succ m n (τSeq m) := by
    intro m hm0
    letI := inp.instMeas m
    letI := inp.instProb m
    have hτ_pos : 0 < τSeq m := hτ_pos_nat (rStage m)
    have hτ_le1 : τSeq m ≤ 1 := hτ_le1_nat (rStage m)
    have hm_ge_M0 : M0 (rStage m) ≤ m := (hM_mono_ge (rStage m)).trans (hrStage_spec m hm0).1
    have hpfail_le : inp.pFail m (τSeq m) ≤ 1 / 2 := hM0_spec (rStage m) m hm_ge_M0
    let T : ℕ → Set (inp.SampleSpace m) := fun N => ⋃ n : ℕ, ⋃ (_ : N ≤ n), inp.Succ m n (τSeq m)
    have hT_anti : Antitone T := by
      intro N₁ N₂ h12 ω hω
      simp only [T, Set.mem_iUnion] at hω ⊢
      obtain ⟨n, hn, hmem⟩ := hω
      exact ⟨n, h12.trans hn, hmem⟩
    have hT_meas : ∀ N, MeasureTheory.NullMeasurableSet (T N) (inp.probMeasure m) := fun N =>
      (MeasurableSet.iUnion (fun n => MeasurableSet.iUnion (fun _ =>
        inp.hSucc_meas m n (τSeq m)))).nullMeasurableSet
    have hT_lb : ∀ N, ENNReal.ofReal ((1 : ℝ) / 2) ≤ inp.probMeasure m (T N) := by
      intro N
      have hsub : inp.Succ m N (τSeq m) ⊆ T N := by
        intro ω hω
        simp only [T, Set.mem_iUnion]
        exact ⟨N, le_rfl, hω⟩
      have hle_T : inp.probMeasure m (inp.Succ m N (τSeq m)) ≤ inp.probMeasure m (T N) :=
        MeasureTheory.measure_mono hsub
      have hcompl : inp.probMeasure m (inp.Succ m N (τSeq m))ᶜ ≤ ENNReal.ofReal ((1 : ℝ) / 2) :=
        (inp.hSucc_prob m N (τSeq m) hτ_pos hτ_le1).trans (ENNReal.ofReal_le_ofReal hpfail_le)
      have hadd : inp.probMeasure m (inp.Succ m N (τSeq m)) +
          inp.probMeasure m (inp.Succ m N (τSeq m))ᶜ = 1 := by
        rw [MeasureTheory.measure_add_measure_compl (inp.hSucc_meas m N (τSeq m)),
            MeasureTheory.measure_univ]
      have hhalf_add : ENNReal.ofReal ((1 : ℝ) / 2) + ENNReal.ofReal ((1 : ℝ) / 2) = 1 := by
        rw [← ENNReal.ofReal_add (by norm_num) (by norm_num)]
        norm_num
      have hsucc_ge : ENNReal.ofReal ((1 : ℝ) / 2) ≤ inp.probMeasure m (inp.Succ m N (τSeq m)) := by
        by_contra hlt
        push Not at hlt
        have hsum_lt : inp.probMeasure m (inp.Succ m N (τSeq m)) +
            inp.probMeasure m (inp.Succ m N (τSeq m))ᶜ <
            ENNReal.ofReal ((1 : ℝ) / 2) + ENNReal.ofReal ((1 : ℝ) / 2) :=
          ENNReal.add_lt_add_of_lt_of_le (by simp) hlt hcompl
        rw [hadd, hhalf_add] at hsum_lt
        exact lt_irrefl 1 hsum_lt
      exact hsucc_ge.trans hle_T
    have hinter_eq : inp.probMeasure m (⋂ N, T N) = ⨅ N, inp.probMeasure m (T N) :=
      hT_anti.measure_iInter hT_meas ⟨0, MeasureTheory.measure_ne_top _ _⟩
    have hinter_pos : (0 : ENNReal) < inp.probMeasure m (⋂ N, T N) := by
      rw [hinter_eq]
      have hge : ENNReal.ofReal ((1 : ℝ) / 2) ≤ ⨅ N, inp.probMeasure m (T N) := le_iInf hT_lb
      have hpos : (0 : ENNReal) < ENNReal.ofReal ((1 : ℝ) / 2) := by
        rw [ENNReal.ofReal_pos]; norm_num
      exact lt_of_lt_of_le hpos hge
    have hne : (⋂ N, T N).Nonempty := by
      by_contra hempty
      rw [Set.not_nonempty_iff_eq_empty] at hempty
      rw [hempty, MeasureTheory.measure_empty] at hinter_pos
      exact lt_irrefl 0 hinter_pos
    obtain ⟨ω, hω⟩ := hne
    refine ⟨ω, fun N => ?_⟩
    have hωN : ω ∈ T N := Set.mem_iInter.mp hω N
    simp only [T, Set.mem_iUnion] at hωN
    obtain ⟨n, hn, hmem⟩ := hωN
    exact ⟨n, hn, hmem⟩
  -- Define ONE shared embedding sequence `(σ₁, σ₂)` across all scales `m`.
  let σ₁ : ∀ m, inp.Packet₁ m := fun m =>
    @dite _ (M_mono 0 ≤ m) (Nat.decLe _ _)
      (fun hm => inp.emb₁ m (Classical.choose (hsample_at m hm)))
      (fun _ => Classical.choice (inp.hPacket₁_nonempty m))
  let σ₂ : ∀ m, inp.Packet₂ m := fun m =>
    @dite _ (M_mono 0 ≤ m) (Nat.decLe _ _)
      (fun hm => inp.emb₂ m (Classical.choose (hsample_at m hm)))
      (fun _ => Classical.choice (inp.hPacket₂_nonempty m))
  refine ⟨σ₁, σ₂, ?_, ?_, thm_4_3_1_column_arrows_proof inp σ₁ σ₂,
    thm_4_3_2_row_arrows_cold_proof inp σ₁ σ₂⟩
  · refine eq_of_three_step_limit (lenA := fun m => inp.len₁ m (σ₁ m))
      (lenB := fun m => inp.len₁' m (σ₂ m)) (τSeq := τSeq) (rhoMesh := inp.rhoMesh)
      (rem := inp.rem) inp.hC₃ inp.hL_Q1 inp.hL_sup inp.hq_star
      (fun m => (hτ_pos_nat (rStage m)).le) inp.hrhoMesh_nonneg
      hτSeq_tendsto inp.hrhoMesh_tendsto inp.hrem_tendsto ?_ ?_
    · intro ε M hε
      obtain ⟨m, hm, h1, h2, _, _⟩ := inp.hLim_cluster σ₁ σ₂ ε M hε
      exact ⟨m, hm, h1, h2⟩
    · refine ⟨M_mono 0, fun m hm u ξ hu hξ => ?_⟩
      simp only [σ₁, σ₂, dif_pos hm]
      exact (inp.hSample_length_error m (τSeq m) (Classical.choose (hsample_at m hm))
        (hτ_pos_nat (rStage m)) (hτ_le1_nat (rStage m))
        (Classical.choose_spec (hsample_at m hm)) u ξ hu hξ).1
  · refine eq_of_three_step_limit (lenA := fun m => inp.len₂ m (σ₁ m))
      (lenB := fun m => inp.len₂' m (σ₂ m)) (τSeq := τSeq) (rhoMesh := inp.rhoMesh)
      (rem := inp.rem) inp.hC₃ inp.hL_Q2 inp.hL_sup inp.hq_star
      (fun m => (hτ_pos_nat (rStage m)).le) inp.hrhoMesh_nonneg
      hτSeq_tendsto inp.hrhoMesh_tendsto inp.hrem_tendsto ?_ ?_
    · intro ε M hε
      obtain ⟨m, hm, _, _, h3, h4⟩ := inp.hLim_cluster σ₁ σ₂ ε M hε
      exact ⟨m, hm, h3, h4⟩
    · refine ⟨M_mono 0, fun m hm u ξ hu hξ => ?_⟩
      simp only [σ₁, σ₂, dif_pos hm]
      exact (inp.hSample_length_error m (τSeq m) (Classical.choose (hsample_at m hm))
        (hτ_pos_nat (rStage m)) (hτ_le1_nat (rStage m))
        (Classical.choose_spec (hsample_at m hm)) u ξ hu hξ).2

end IntegralMTBrauer.Proofs

