-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import IntegralMTBrauer.Defs.RadiusAndDifferent
public import IntegralMTBrauer.Defs.C97Interfaces
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Data.Fintype.Card
public import Mathlib.GroupTheory.Nilpotent
import IntegralMTBrauer.Proofs.P1_RadiusAndMixed
import IntegralMTBrauer.Proofs.P2_UnitriangularPGroup

@[expose] public section

namespace IntegralMTBrauer

/-! ## C97 Bridge (Lemma 3.1, v1 lines 318--405):
Ultrametric Hensel Root Separation, Exact Galois Multiplication-Table Recovery, and
Strict-Minimum Uniformizer Valuation Bounds for Eisenstein Specialization (`D ≤ v(P'(y')) < D + 1/e_K`) -/

namespace AdditiveValuation

variable {K' : Type*} [AddCommGroup K'] (val : AdditiveValuation K')

/-- Strict-minimum ultrametric rule: if `x ≠ 0`, `y ≠ 0`, and `v x < v y`, then
`x + y ≠ 0` and `v (x + y) = v x`. -/
theorem val_add_eq_left_of_lt {x y : K'} (hx : x ≠ 0) (hy : y ≠ 0)
    (hlt : val.v x < val.v y) :
    x + y ≠ 0 ∧ val.v (x + y) = val.v x := by
  have hne : x + y ≠ 0 := by
    intro h0
    have hy_eq : y = -x := eq_neg_of_add_eq_zero_right h0
    rw [hy_eq, val.hneg] at hlt
    exact lt_irrefl _ hlt
  have hge : val.v x ≤ val.v (x + y) := by
    have h := val.hultra hx hy hne
    rwa [min_eq_left hlt.le] at h
  have hle : val.v (x + y) ≤ val.v x := by
    by_contra hgt
    push Not at hgt
    have hneg_y : -y ≠ 0 := neg_ne_zero.mpr hy
    have hsum_eq : (x + y) + (-y) = x := by abel
    have hsum_ne : (x + y) + (-y) ≠ 0 := by rwa [hsum_eq]
    have h := val.hultra hne hneg_y hsum_ne
    rw [hsum_eq, val.hneg] at h
    have hmin : val.v x < min (val.v (x + y)) (val.v y) := lt_min hgt hlt
    linarith
  exact ⟨hne, le_antisymm hle hge⟩

/-- Finite-sum strict-minimum rule (`v1` lines 370--375):
for a finite sum `∑ i ∈ s, f i` with a unique index `i₀ ∈ s` achieving strictly minimal
valuation (`f i₀ ≠ 0` and for all `i ∈ s` with `i ≠ i₀` and `f i ≠ 0`, `v(f i₀) < v(f i)`),
the sum is nonzero and its valuation equals `v(f i₀)`.
In Lemma 3.1, the powers `(y' - c)^i` (`0 ≤ i < q`) have distinct valuations modulo `(1/e_K)ℤ`,
so the minimum valuation among the `q` terms of `∑_{i<q} c_i (y' - c)^i` is uniquely attained
and lies in `[b, b + 1/e_K)` where `b = min_i v(c_i)`. -/
theorem val_sum_eq_unique_min {ι : Type*} [DecidableEq ι]
    (s : Finset ι) (f : ι → K') {i₀ : ι} (hi₀ : i₀ ∈ s) (hf₀ : f i₀ ≠ 0)
    (hmin : ∀ i ∈ s, i ≠ i₀ → f i ≠ 0 → val.v (f i₀) < val.v (f i)) :
    s.sum f ≠ 0 ∧ val.v (s.sum f) = val.v (f i₀) := by
  -- Prove by induction on `t = s.erase i₀` that `f i₀ + t.sum f ≠ 0` and has valuation `v (f i₀)`.
  have hsplit : s.sum f = f i₀ + (s.erase i₀).sum f := (Finset.add_sum_erase s f hi₀).symm
  rw [hsplit]
  have haux : ∀ (t : Finset ι),
      (∀ i ∈ t, f i ≠ 0 → val.v (f i₀) < val.v (f i)) →
      f i₀ + t.sum f ≠ 0 ∧ val.v (f i₀ + t.sum f) = val.v (f i₀) := by
    intro t
    induction t using Finset.induction_on with
    | empty =>
      intro _
      simp [hf₀]
    | @insert a t ha ih =>
      intro hlt
      have hlt_t : ∀ i ∈ t, f i ≠ 0 → val.v (f i₀) < val.v (f i) :=
        fun i hi => hlt i (Finset.mem_insert_of_mem hi)
      rcases ih hlt_t with ⟨hne_t, hval_t⟩
      rw [Finset.sum_insert ha]
      have hrew : f i₀ + (f a + t.sum f) = (f i₀ + t.sum f) + f a := by abel
      rw [hrew]
      by_cases hfa : f a = 0
      · simp [hfa, hne_t, hval_t]
      · have hlt_a : val.v (f i₀ + t.sum f) < val.v (f a) := by
          rw [hval_t]
          exact hlt a (Finset.mem_insert_self a t) hfa
        rcases val.val_add_eq_left_of_lt hne_t hfa hlt_a with ⟨hne', hval'⟩
        exact ⟨hne', hval'.trans hval_t⟩
  exact haux (s.erase i₀) (fun i hi =>
    hmin i (Finset.mem_of_mem_erase hi) (Finset.ne_of_mem_erase hi))

/-- **C97 Bridge Theorem 1a (Lemma 3.1, v1 lines 370--375 & 386--391):**
Uniformizer polynomial valuation bounds: given coefficients `c : Fin q → K'` with minimum
valuation `b` (achieved at some `i_b` with `v(c i_b) = b`, and `b ≤ v(c i)` for all nonzero
`c i`), and uniformizer powers `term i = c i * π^i` having `v(term i) = v(c i) + i / (q * e_K)`
with distinct valuations for all nonzero terms (since `0 ≤ i < q` have distinct residues mod
`1 / e_K`!), the polynomial evaluation `∑ i : Fin q, term i` is nonzero and satisfies
  `b ≤ v (∑ i, term i) < b + 1 / e_K`. -/
theorem uniformizer_poly_val_bounds
    {q : ℕ} (hq : 0 < q) {b e_K : ℝ} (he_K : 0 < e_K)
    (term : Fin q → K')
    (cVal : Fin q → ℝ)
    (hterm_val : ∀ i : Fin q, term i ≠ 0 →
      val.v (term i) = cVal i + (i.val : ℝ) / ((q : ℝ) * e_K))
    (hcVal_ge : ∀ i : Fin q, term i ≠ 0 → b ≤ cVal i)
    (i_b : Fin q) (hib_ne : term i_b ≠ 0) (hib_val : cVal i_b = b)
    (hdistinct : ∀ i j : Fin q, i ≠ j → term i ≠ 0 → term j ≠ 0 →
      val.v (term i) ≠ val.v (term j)) :
    Finset.univ.sum term ≠ 0 ∧
    b ≤ val.v (Finset.univ.sum term) ∧
    val.v (Finset.univ.sum term) < b + 1 / e_K := by
  classical
  -- Pick the index `i₀` in the nonempty set `S = {i | term i ≠ 0}` minimizing `val.v (term i)`.
  set S : Finset (Fin q) := Finset.univ.filter (fun i => term i ≠ 0)
  have hS_ne : S.Nonempty := ⟨i_b, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hib_ne⟩⟩
  obtain ⟨i₀, hi₀_mem, hi₀_min⟩ := S.exists_min_image (fun i => val.v (term i)) hS_ne
  have hi₀_ne : term i₀ ≠ 0 := (Finset.mem_filter.mp hi₀_mem).2
  have hstrict : ∀ i ∈ Finset.univ, i ≠ i₀ → term i ≠ 0 → val.v (term i₀) < val.v (term i) := by
    intro i _ hne hti
    have hle := hi₀_min i (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hti⟩)
    exact lt_of_le_of_ne hle (hdistinct i₀ i hne.symm hi₀_ne hti)
  rcases val.val_sum_eq_unique_min Finset.univ term (Finset.mem_univ i₀) hi₀_ne hstrict with
    ⟨hsum_ne, hsum_val⟩
  refine ⟨hsum_ne, ?_, ?_⟩
  · rw [hsum_val, hterm_val i₀ hi₀_ne]
    have hge : b ≤ cVal i₀ := hcVal_ge i₀ hi₀_ne
    have hshift : 0 ≤ (i₀.val : ℝ) / ((q : ℝ) * e_K) := by positivity
    linarith
  · rw [hsum_val]
    have hle_ib : val.v (term i₀) ≤ val.v (term i_b) :=
      hi₀_min i_b (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hib_ne⟩)
    rw [hterm_val i_b hib_ne, hib_val] at hle_ib
    have hi_lt : (i_b.val : ℝ) < (q : ℝ) := Nat.cast_lt.mpr i_b.isLt
    have hq_pos : (0 : ℝ) < (q : ℝ) := Nat.cast_pos.mpr hq
    have hfrac_lt : (i_b.val : ℝ) / ((q : ℝ) * e_K) < 1 / e_K := by
      have : (i_b.val : ℝ) / ((q : ℝ) * e_K) < (q : ℝ) / ((q : ℝ) * e_K) :=
        div_lt_div_of_pos_right hi_lt (mul_pos hq_pos he_K)
      rwa [div_mul_cancel_left₀ hq_pos.ne', ← one_div] at this
    linarith

/-- **C97 Bridge Theorem 1b (Lemma 3.1, v1 lines 375--386):**
Ultrametric Hensel root separation and exact Galois multiplication-table recovery:
given a finite group `J`, precision `M > 3 * D + 5`, ramification index `e_K ≥ 1` (`1/e_K ≤ 1`),
approximate root functions `A : J → K' → K'`, approximate roots `a : J → K'`, and Hensel-lifted
roots `r : J → K'` satisfying:
1. Hensel proximity: `r g ≠ a g → M - D - 1/e_K < v(r g - a g)`,
2. Pairwise separation of approximate roots: `g ≠ h → a g ≠ a h ∧ v(a g - a h) < D + 1/e_K`,
3. Composition congruence: `A g (a h) ≠ a (h * g) → M < v(A g (a h) - a (h * g))`,
4. Valuation-ring Lipschitz property of integral polynomial substitution at the specialized
   points `(r h, a h)` (elements of the valuation ring `𝒪_{K'}`):
   `r h ≠ a h → A g (r h) ≠ A g (a h) → v(r h - a h) ≤ v(A g (r h) - A g (a h))`,
then:
(a) The `|J|` Hensel roots `{r g | g ∈ J}` are pairwise distinct (`g ≠ h → r g ≠ r h`) with
    exact pairwise valuation `v(r g - r h) = v(a g - a h) < D + 1/e_K`;
(b) Uniqueness: any `k ∈ J` with `r k ≠ A g (r h) → M - D - 1/e_K < v(r k - A g (r h))`
    MUST equal `h * g`;
(c) Full multiplication-table recovery: for any Galois action `σ : J → K' → K'` that permutes
    the lifted roots `{r k | k ∈ J}` (`∀ h g, ∃ k, σ h (r g) = r k`) and satisfies the
    approximate action congruence `σ h (r g) ≠ A g (r h) → M - D - 1/e_K < v(σ h (r g) - A g (r h))`,
    we have `∀ h g, σ h (r g) = r (h * g)`! -/
theorem hensel_root_separation_and_mul_table
    {J : Type*} [Group J]
    {D e_K M : ℝ} (hD : 0 ≤ D) (he_K : 1 ≤ e_K) (hM : 3 * D + 5 < M)
    (A : J → K' → K') (a r : J → K')
    (hhensel : ∀ g : J, r g ≠ a g → M - D - 1 / e_K < val.v (r g - a g))
    (hsep : ∀ g h : J, g ≠ h → a g ≠ a h ∧ val.v (a g - a h) < D + 1 / e_K)
    (hcomp : ∀ g h : J, A g (a h) ≠ a (h * g) → M < val.v (A g (a h) - a (h * g)))
    (hlip : ∀ g h : J, r h ≠ a h → A g (r h) ≠ A g (a h) →
      val.v (r h - a h) ≤ val.v (A g (r h) - A g (a h))) :
    (∀ g h : J, g ≠ h → r g ≠ r h ∧ val.v (r g - r h) < D + 1 / e_K) ∧
    (∀ g h k : J,
      (r k ≠ A g (r h) → M - D - 1 / e_K < val.v (r k - A g (r h))) →
      k = h * g) ∧
    (∀ σ : J → K' → K',
      (∀ h g : J, ∃ k : J, σ h (r g) = r k) →
      (∀ h g : J, σ h (r g) ≠ A g (r h) → M - D - 1 / e_K < val.v (σ h (r g) - A g (r h))) →
      ∀ h g : J, σ h (r g) = r (h * g)) := by
  have he_pos : 0 < e_K := lt_of_lt_of_le zero_lt_one he_K
  have hinv_le : 1 / e_K ≤ 1 := by
    rw [div_le_iff₀ he_pos]; linarith
  have hgap : D + 1 / e_K < M - D - 1 / e_K := by linarith
  -- Helper: if `x ≠ z` and `x - y` and `y - z` both have valuation `> T`, then `v(x - z) > T`.
  have hultra_step : ∀ {T : ℝ} {x y z : K'},
      x ≠ z →
      (x ≠ y → T < val.v (x - y)) →
      (y ≠ z → T < val.v (y - z)) →
      T < val.v (x - z) := by
    intro T x y z hxz hxy hyz
    by_cases h1 : x = y
    · subst h1; exact hyz hxz
    · by_cases h2 : y = z
      · subst h2; exact hxy hxz
      · have hxy_ne : x - y ≠ 0 := sub_ne_zero.mpr h1
        have hyz_ne : y - z ≠ 0 := sub_ne_zero.mpr h2
        have hsum : (x - y) + (y - z) = x - z := by abel
        have hsum_ne : (x - y) + (y - z) ≠ 0 := by rw [hsum]; exact sub_ne_zero.mpr hxz
        have hu := val.hultra hxy_ne hyz_ne hsum_ne
        rw [hsum] at hu
        exact lt_of_lt_of_le (lt_min (hxy h1) (hyz h2)) hu
  -- Part (a): Distinctness and pairwise valuation `< D + 1/e_K`.
  have hpart_a : ∀ g h : J, g ≠ h → r g ≠ r h ∧ val.v (r g - r h) < D + 1 / e_K := by
    intro g h hgh
    rcases hsep g h hgh with ⟨ha_ne, ha_val⟩
    -- Express `r g - r h = (a g - a h) + ((r g - a g) + (a h - r h))`.
    set d_a : K' := a g - a h
    set err : K' := (r g - a g) + (a h - r h)
    have hda_ne : d_a ≠ 0 := sub_ne_zero.mpr ha_ne
    have hrew : r g - r h = d_a + err := by dsimp [d_a, err]; abel
    by_cases herr0 : err = 0
    · have hrg_rh : r g - r h = d_a := by rw [hrew, herr0, add_zero]
      rw [hrg_rh]
      exact ⟨sub_ne_zero.mp (hrg_rh.symm ▸ hda_ne), ha_val⟩
    · have herr_gt : M - D - 1 / e_K < val.v err := by
        by_cases hg : r g = a g
        · have hh : r h ≠ a h := by
            intro hh'
            apply herr0
            simp [err, hg, hh']
          have hrew_e : err = -(r h - a h) := by dsimp [err]; rw [hg]; abel
          rw [hrew_e, val.hneg]
          exact hhensel h hh
        · by_cases hh : r h = a h
          · have hrew_e : err = r g - a g := by dsimp [err]; rw [hh]; abel
            rw [hrew_e]
            exact hhensel g hg
          · have h1 : r g - a g ≠ 0 := sub_ne_zero.mpr hg
            have h2 : a h - r h ≠ 0 := sub_ne_zero.mpr (Ne.symm hh)
            have hu := val.hultra h1 h2 herr0
            have h2val : val.v (a h - r h) = val.v (r h - a h) := by
              have : a h - r h = -(r h - a h) := by abel
              rw [this, val.hneg]
            rw [h2val] at hu
            exact lt_of_lt_of_le (lt_min (hhensel g hg) (hhensel h hh)) hu
      have hlt : val.v d_a < val.v err := lt_trans ha_val (lt_trans hgap herr_gt)
      rcases val.val_add_eq_left_of_lt hda_ne herr0 hlt with ⟨hne_sum, hval_sum⟩
      rw [← hrew] at hne_sum hval_sum
      exact ⟨sub_ne_zero.mp hne_sum, by rw [hval_sum]; exact ha_val⟩
  -- Part (b): Exact multiplication table recovery `k = h * g`.
  have hpart_b : ∀ g h k : J,
      (r k ≠ A g (r h) → M - D - 1 / e_K < val.v (r k - A g (r h))) →
      k = h * g := by
    intro g h k hk_approx
    by_contra hne
    rcases hpart_a k (h * g) hne with ⟨hr_ne, hr_val⟩
    -- Chain `r k → A g (r h) → A g (a h) → a (h * g) → r (h * g)`, each step having
    -- valuation `> M - D - 1 / e_K` (when distinct).
    have hstep1 : A g (r h) ≠ A g (a h) → M - D - 1 / e_K < val.v (A g (r h) - A g (a h)) := by
      intro hA_ne
      have hrh_ne : r h ≠ a h := fun heq => hA_ne (congrArg (A g) heq)
      exact lt_of_lt_of_le (hhensel h hrh_ne) (hlip g h hrh_ne hA_ne)
    have hstep2 : A g (a h) ≠ a (h * g) → M - D - 1 / e_K < val.v (A g (a h) - a (h * g)) := by
      intro hne2
      have hMgt := hcomp g h hne2
      have hinv_pos : 0 < 1 / e_K := by positivity
      linarith
    have hstep3 : a (h * g) ≠ r (h * g) → M - D - 1 / e_K < val.v (a (h * g) - r (h * g)) := by
      intro hne3
      have : a (h * g) - r (h * g) = -(r (h * g) - a (h * g)) := by abel
      rw [this, val.hneg]
      exact hhensel (h * g) hne3.symm
    have hchain12 : A g (r h) ≠ a (h * g) →
        M - D - 1 / e_K < val.v (A g (r h) - a (h * g)) :=
      fun hne12 => hultra_step hne12 hstep1 hstep2
    have hchain123 : A g (r h) ≠ r (h * g) →
        M - D - 1 / e_K < val.v (A g (r h) - r (h * g)) :=
      fun hne123 => hultra_step hne123 hchain12 hstep3
    have hfinal : M - D - 1 / e_K < val.v (r k - r (h * g)) :=
      hultra_step hr_ne hk_approx hchain123
    linarith
  have hpart_c : ∀ σ : J → K' → K',
      (∀ h g : J, ∃ k : J, σ h (r g) = r k) →
      (∀ h g : J, σ h (r g) ≠ A g (r h) → M - D - 1 / e_K < val.v (σ h (r g) - A g (r h))) →
      ∀ h g : J, σ h (r g) = r (h * g) := by
    intro σ hperm happrox h g
    rcases hperm h g with ⟨k, hk⟩
    have hkeq : k = h * g := hpart_b g h k (by
      intro hne'
      rw [← hk] at hne' ⊢
      exact happrox h g hne')
    rw [hk, hkeq]
  exact ⟨hpart_a, hpart_b, hpart_c⟩

/-- Corollary (`v1` lines 380--386): if the actual Galois automorphism `σ h` preserves the
valuation (`v(σ h x - σ h y) = v(x - y)`), permutes the lifted roots (`∃ k, σ h (r g) = r k`),
and sends the approximate root `a g = A g (y')` to `A g (r h)` (since `σ h` fixes `K` and sends
`y' ↦ r h`), then `hhensel g` AUTOMATICALLY supplies the strict closeness
`M - D - 1/e_K < v(σ h (r g) - A g (r h))`, recovering the exact multiplication table
`∀ h g, σ h (r g) = r (h * g)` without assuming `happrox` separately! -/
theorem hensel_galois_mul_table_of_val_preserving
    {J : Type*} [Group J]
    {D e_K M : ℝ} (hD : 0 ≤ D) (he_K : 1 ≤ e_K) (hM : 3 * D + 5 < M)
    (A : J → K' → K') (a r : J → K')
    (hhensel : ∀ g : J, r g ≠ a g → M - D - 1 / e_K < val.v (r g - a g))
    (hsep : ∀ g h : J, g ≠ h → a g ≠ a h ∧ val.v (a g - a h) < D + 1 / e_K)
    (hcomp : ∀ g h : J, A g (a h) ≠ a (h * g) → M < val.v (A g (a h) - a (h * g)))
    (hlip : ∀ g h : J, r h ≠ a h → A g (r h) ≠ A g (a h) →
      val.v (r h - a h) ≤ val.v (A g (r h) - A g (a h)))
    (σ : J → K' → K')
    (hperm : ∀ h g : J, ∃ k : J, σ h (r g) = r k)
    (hval_pres : ∀ h : J, ∀ x y : K', val.v (σ h x - σ h y) = val.v (x - y))
    (hσ_approx : ∀ h g : J, σ h (a g) = A g (r h)) :
    ∀ h g : J, σ h (r g) = r (h * g) := by
  have hmain := val.hensel_root_separation_and_mul_table hD he_K hM A a r hhensel hsep hcomp hlip
  refine hmain.2.2 σ hperm (fun h g hne => ?_)
  rw [← hσ_approx h g, hval_pres h (r g) (a g)]
  have hne' : r g ≠ a g := fun heq => hne (by rw [← hσ_approx h g, heq])
  exact hhensel g hne'

/-- **C97 Bridge Theorem 1c (Lemma 3.1 — Group Isomorphism to Actual Specialized Galois Group):**
Given an actual group `GalSpec` (`[Group GalSpec]`, representing `Gal(K'/K)`) acting faithfully
on the lifted roots `{r g | g ∈ J}` via a left action `act : GalSpec → K' → K'`
(`act (τ₁ * τ₂) x = act τ₁ (act τ₂ x)` and faithfulness on `{r g}`:
`(∀ g, act τ₁ (r g) = act τ₂ (r g)) → τ₁ = τ₂`), and a map `toGal : J → GalSpec` surjective onto
`GalSpec` whose action `σ h := act (toGal h)` satisfies the Hensel root-table recovery
`∀ h g, act (toGal h) (r g) = r (h * g)` with distinct roots `Function.Injective r`:
1. `toGal` is a group isomorphism `J ≃* GalSpec` (WITHOUT assuming `toGal` preserves multiplication!);
2. Exponent `p` and nilpotency class `s` (`lowerCentralSeries s = ⊥`) transfer directly from `J`
   to the actual specialized Galois group `GalSpec` (ready to feed into Abrashkin Theorem 4.5)! -/
noncomputable def mulEquiv_of_hensel_root_action
    {J GalSpec : Type*} [Group J] [Group GalSpec]
    {r : J → K'} (hr_inj : Function.Injective r)
    (act : GalSpec → K' → K')
    (hact_mul : ∀ τ₁ τ₂ x, act (τ₁ * τ₂) x = act τ₁ (act τ₂ x))
    (hact_faith : ∀ τ₁ τ₂, (∀ g : J, act τ₁ (r g) = act τ₂ (r g)) → τ₁ = τ₂)
    (toGal : J → GalSpec)
    (htoGal_surj : Function.Surjective toGal)
    (htable : ∀ h g : J, act (toGal h) (r g) = r (h * g)) :
    J ≃* GalSpec := by
  have hmul : ∀ h₁ h₂ : J, toGal (h₁ * h₂) = toGal h₁ * toGal h₂ := by
    intro h₁ h₂
    apply hact_faith
    intro g
    rw [hact_mul, htable h₂ g, htable h₁ (h₂ * g), htable (h₁ * h₂) g, mul_assoc]
  have hinj : Function.Injective toGal := by
    intro h₁ h₂ heq
    have h1 : r (h₁ * 1) = r (h₂ * 1) := by
      rw [← htable h₁ 1, ← htable h₂ 1, heq]
    have h2 : h₁ * 1 = h₂ * 1 := hr_inj h1
    simpa using h2
  exact MulEquiv.ofBijective
    (MonoidHom.mk' toGal hmul)
    ⟨hinj, htoGal_surj⟩

lemma exponent_and_nilpotency_transfer
    {J GalSpec : Type*} [Group J] [Group GalSpec]
    (e : J ≃* GalSpec) {p s : ℕ}
    (hexp : ∀ g : J, g ^ p = 1)
    (hnil : (⊤ : Subgroup J).lowerCentralSeries s = ⊥) :
    (∀ τ : GalSpec, τ ^ p = 1) ∧
    (⊤ : Subgroup GalSpec).lowerCentralSeries s = ⊥ := by
  constructor
  · intro τ
    have h := congrArg e (hexp (e.symm τ))
    rw [map_pow, map_one, MulEquiv.apply_symm_apply] at h
    exact h
  · have htop : Subgroup.map e.toMonoidHom (⊤ : Subgroup J) = ⊤ := by
      ext y
      simp only [Subgroup.mem_map, Subgroup.mem_top, true_and, iff_true]
      exact ⟨e.symm y, e.apply_symm_apply y⟩
    have hmap : ∀ k : ℕ,
        Subgroup.map e.toMonoidHom ((⊤ : Subgroup J).lowerCentralSeries k) =
          (⊤ : Subgroup GalSpec).lowerCentralSeries k := by
      intro k
      induction k with
      | zero =>
        simp [Subgroup.lowerCentralSeries_zero]
      | succ k ih =>
        rw [Subgroup.lowerCentralSeries_succ, Subgroup.lowerCentralSeries_succ,
            Subgroup.map_commutator, ih, htop]
    rw [← hmap s, hnil, Subgroup.map_bot]

end AdditiveValuation

/-! ### Lemma 3.1 Ultrametric Specialization Conversion (`GalSpec`) -/

noncomputable def GaussFieldUltrametricSpecInput.galEquiv
    {n p : ℕ} [Fact p.Prime] {D : ℝ}
    (inp : GaussFieldUltrametricSpecInput n p D) (e₀ : ℕ) (he₀ : 0 < e₀) :
    let _ := inp.instGroupGalSpec e₀
    inp.wildGroup ≃* inp.GalSpec e₀ := by
  let _ := inp.instAddCommGroup e₀
  let _ := inp.instGroupGalSpec e₀
  have heK_ge1 : (1 : ℝ) ≤ (inp.specIndex e₀ : ℝ) := by
    exact_mod_cast (Nat.lt_of_lt_of_le he₀ (inp.hspecIndex_ge e₀ he₀))
  have hmain := (inp.val e₀).hensel_root_separation_and_mul_table
    inp.hD_nonneg heK_ge1 (inp.hprecM e₀ he₀)
    (inp.approxPoly e₀) (inp.approxRoot e₀) (inp.liftedRoot e₀)
    (fun g hne => inp.hhensel e₀ g he₀ hne)
    (fun g h hne => inp.hroot_sep e₀ g h he₀ hne)
    (fun g h hne => inp.hcomp_cong e₀ g h he₀ hne)
    (fun g h h1 h2 => inp.hlip_valring e₀ g h he₀ h1 h2)
  have hr_inj : Function.Injective (inp.liftedRoot e₀) := by
    intro g h heq
    by_contra hne
    exact (hmain.1 g h hne).1 heq
  have htable : ∀ h g : inp.wildGroup,
      inp.galActSpec e₀ (inp.toGal e₀ h) (inp.liftedRoot e₀ g) = inp.liftedRoot e₀ (h * g) :=
    (inp.val e₀).hensel_galois_mul_table_of_val_preserving
      inp.hD_nonneg heK_ge1 (inp.hprecM e₀ he₀)
      (inp.approxPoly e₀) (inp.approxRoot e₀) (inp.liftedRoot e₀)
      (fun g hne => inp.hhensel e₀ g he₀ hne)
      (fun g h hne => inp.hroot_sep e₀ g h he₀ hne)
      (fun g h hne => inp.hcomp_cong e₀ g h he₀ hne)
      (fun g h h1 h2 => inp.hlip_valring e₀ g h he₀ h1 h2)
      (fun h => inp.galActSpec e₀ (inp.toGal e₀ h))
      (fun h g => inp.hgal_perm e₀ h g he₀)
      (fun h x y => inp.hgal_val_pres e₀ h x y he₀)
      (fun h g => inp.hgal_approx e₀ h g he₀)
  exact AdditiveValuation.mulEquiv_of_hensel_root_action
    hr_inj (inp.galActSpec e₀) (inp.hgalActSpec_mul e₀)
    (fun τ₁ τ₂ h => inp.hgalActSpec_faith e₀ τ₁ τ₂ he₀ h)
    (inp.toGal e₀) (inp.htoGal_surj e₀ he₀) htable

noncomputable def GaussFieldUltrametricSpecInput.toGaussFieldSpecializationInput
    {n p : ℕ} [Fact p.Prime] {D : ℝ}
    (inp : GaussFieldUltrametricSpecInput n p D) : GaussFieldSpecializationInput n p D where
  wildGroup := inp.wildGroup
  wildGroup_isPGroup := inp.wildGroup_isPGroup
  hTrivial_zero := inp.hTrivial_zero
  specIndex := inp.specIndex
  specDiff := fun e₀ =>
    let _ := inp.instAddCommGroup e₀
    (inp.val e₀).v (Finset.univ.sum (inp.derivTerm e₀))
  specUpperBreak := inp.specUpperBreak
  hspecIndex_ge := inp.hspecIndex_ge
  hspec_lower := by
    intro e₀ he₀
    let _ := inp.instAddCommGroup e₀
    have heK_pos : (0 : ℝ) < (inp.specIndex e₀ : ℝ) :=
      Nat.cast_pos.mpr (Nat.lt_of_lt_of_le he₀ (inp.hspecIndex_ge e₀ he₀))
    rcases inp.hderiv_min_idx e₀ he₀ with ⟨i_b, hib_ne, hib_val⟩
    exact ((inp.val e₀).uniformizer_poly_val_bounds inp.hq_pos heK_pos
      (inp.derivTerm e₀) (inp.derivCoeffVal e₀)
      (fun i hi => inp.hderivTerm_val e₀ i he₀ hi)
      (fun i hi => inp.hderivCoeff_ge e₀ i he₀ hi)
      i_b hib_ne hib_val
      (fun i j hij hi hj => inp.hderiv_distinct e₀ i j he₀ hij hi hj)).2.1
  hspec_upper_integral := inp.hspec_upper_integral
  hAbrashkin_thm_4_5 := by
    intro s hs hexp hnil e₀ he₀
    let _ := inp.instAddCommGroup e₀
    let _ := inp.instGroupGalSpec e₀
    have hnil_top : (⊤ : Subgroup inp.wildGroup).lowerCentralSeries s = ⊥ := by
      have htop_sub : Subgroup.map inp.wildGroup.subtype (⊤ : Subgroup inp.wildGroup) =
          inp.wildGroup := by
        ext x
        simp only [Subgroup.mem_map, Subgroup.mem_top, true_and, Subgroup.coe_subtype]
        exact ⟨fun ⟨y, hy⟩ => hy ▸ y.2, fun hx => ⟨⟨x, hx⟩, rfl⟩⟩
      have hmap : ∀ k : ℕ,
          Subgroup.map inp.wildGroup.subtype ((⊤ : Subgroup inp.wildGroup).lowerCentralSeries k) =
            inp.wildGroup.lowerCentralSeries k := by
        intro k
        induction k with
        | zero =>
          simpa [Subgroup.lowerCentralSeries_zero] using htop_sub
        | succ k ih =>
          rw [Subgroup.lowerCentralSeries_succ, Subgroup.lowerCentralSeries_succ,
              Subgroup.map_commutator, ih, htop_sub]
      have hbot : Subgroup.map inp.wildGroup.subtype
          ((⊤ : Subgroup inp.wildGroup).lowerCentralSeries s) = ⊥ := by
        rw [hmap s, hnil]
      rw [eq_bot_iff]
      intro x hx
      have hmem : inp.wildGroup.subtype x ∈
          Subgroup.map inp.wildGroup.subtype ((⊤ : Subgroup inp.wildGroup).lowerCentralSeries s) :=
        Subgroup.mem_map_of_mem _ hx
      rw [hbot, Subgroup.mem_bot] at hmem
      exact Subgroup.mem_bot.mpr (Subtype.ext hmem)
    have htrans := AdditiveValuation.exponent_and_nilpotency_transfer
      (inp.galEquiv e₀ he₀) hexp hnil_top
    exact inp.hAbrashkin_on_GalSpec e₀ s he₀ hs htrans.1 htrans.2

/-- **C97 End-to-End Lemma 3.1 (Ultrametric Specialization):** -/
theorem lem_3_1_from_ultrametric_specialization
    {n p : ℕ} [Fact p.Prime] (hn : 1 ≤ n) (hp : max 2 n < p)
    (D : ℝ) (inp : GaussFieldUltrametricSpecInput n p D) :
    (∀ g : inp.wildGroup, g ^ p = 1) ∧
    inp.wildGroup.lowerCentralSeries (n - 1) = ⊥ ∧
    D ≤ 1 + ((n : ℝ) - 1) / ((p : ℝ) - 1) ∧
    (∀ e₀ : ℕ, 0 < e₀ →
      let _ := inp.instGroupGalSpec e₀
      Nonempty (inp.wildGroup ≃* inp.GalSpec e₀)) := by
  have hgrp := p_subgroup_exponent_nilpotency hn hp inp.wildGroup inp.wildGroup_isPGroup
  exact ⟨hgrp.1, hgrp.2,
    Proofs.lem_3_1_limit_step hn hp D inp.toGaussFieldSpecializationInput hgrp.1 hgrp.2,
    fun e₀ he₀ => ⟨inp.galEquiv e₀ he₀⟩⟩

end IntegralMTBrauer
