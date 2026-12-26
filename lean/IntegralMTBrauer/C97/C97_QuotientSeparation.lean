-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import IntegralMTBrauer.Defs.MixedTransport
public import IntegralMTBrauer.Defs.ResidualEquations
public import IntegralMTBrauer.Defs.C97Interfaces
import IntegralMTBrauer.Proofs.P1_RadiusAndMixed
public import Mathlib.Algebra.BigOperators.Field
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Data.Fintype.Card
public import Mathlib.Data.Fintype.Prod
public import Mathlib.Topology.MetricSpace.Pseudo.Defs
public import Mathlib.Topology.Order.Basic

@[expose] public section

namespace IntegralMTBrauer

/-! ## C97 Bridge (Lemma 5.1, v1 lines 2046--2089): Quotient Separation, Finite Shannon
Conditional Entropy, Normalized Reading Distance, and Nonexpansive Grading to `hot(A_U/Δ)` -/

section VoronoiSeparation

/-- In any pseudometric space, if `centers` is a maximal `L₀`-separated set (every point lies
within `L₀` of some center, and distinct centers are strictly more than `L₀` apart), then any
nearest-center assignment `assign : X → centers` satisfies:
1. Every cell lies in the closed ball of radius `L₀` around its center;
2. Every point in the closed ball of radius `L₀ / 3` around a center `c` is assigned to `c`
   (strictly closer to `c` than to any other center, regardless of tie-breaking). -/
theorem voronoi_cell_ball_bounds
    {X : Type*} [PseudoMetricSpace X]
    {L₀ : ℝ} (hL₀ : 0 < L₀)
    (centers : Set X)
    (hcover : ∀ x : X, ∃ c ∈ centers, dist x c ≤ L₀)
    (hsep : ∀ c₁ ∈ centers, ∀ c₂ ∈ centers, c₁ ≠ c₂ → L₀ < dist c₁ c₂)
    (assign : X → X)
    (hassign_mem : ∀ x, assign x ∈ centers)
    (hassign_min : ∀ x, ∀ c ∈ centers, dist x (assign x) ≤ dist x c) :
    (∀ x, dist x (assign x) ≤ L₀) ∧
    (∀ c ∈ centers, ∀ x, dist x c ≤ L₀ / 3 → assign x = c) := by
  refine ⟨?_, ?_⟩
  · intro x
    rcases hcover x with ⟨c, hc, hxc⟩
    exact le_trans (hassign_min x c hc) hxc
  · intro c hc x hxc
    by_contra hne
    have hsep' : L₀ < dist (assign x) c := hsep (assign x) (hassign_mem x) c hc hne
    have hmin : dist x (assign x) ≤ dist x c := hassign_min x c hc
    have htri : dist (assign x) c ≤ dist (assign x) x + dist x c := dist_triangle (assign x) x c
    rw [dist_comm (assign x) x] at htri
    linarith

end VoronoiSeparation

section FiniteShannonEntropy

variable {Ω α β : Type*} [Fintype Ω] [Fintype α] [Fintype β] [DecidableEq α] [DecidableEq β]

/-- Exact finite conditional Shannon entropy `H(X | Y) = H(X, Y) - H(Y)`. -/
noncomputable def condH (X : Ω → α) (Y : Ω → β) : ℝ :=
  shannonH (fun ω => (X ω, Y ω)) - shannonH Y

omit [Fintype α] in
lemma readingProb_nonneg (X : Ω → α) (a : α) : 0 ≤ readingProb X a := by
  unfold readingProb
  positivity

lemma sum_readingFiber_card (X : Ω → α) :
    Finset.univ.sum (fun a : α => (readingFiber X a).card) = Fintype.card Ω := by
  have hpart := Finset.card_eq_sum_card_fiberwise
    (s := (Finset.univ : Finset Ω)) (t := (Finset.univ : Finset α)) (f := X)
    (fun ω _ => Finset.mem_univ (X ω))
  simpa [readingFiber] using hpart.symm

lemma sum_readingProb [Nonempty Ω] (X : Ω → α) :
    Finset.univ.sum (fun a : α => readingProb X a) = 1 := by
  unfold readingProb
  rw [← Finset.sum_div]
  have hcast : (Finset.univ.sum (fun a : α => ((readingFiber X a).card : ℝ))) =
      (Fintype.card Ω : ℝ) := by
    exact_mod_cast sum_readingFiber_card X
  rw [hcast]
  have hN : (Fintype.card Ω : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  exact div_self hN

omit [Fintype β] in
lemma sum_jointFiber_card_left (X : Ω → α) (Y : Ω → β) (b : β) :
    Finset.univ.sum (fun a : α => (readingFiber (fun ω => (X ω, Y ω)) (a, b)).card) =
      (readingFiber Y b).card := by
  have hpart := Finset.card_eq_sum_card_fiberwise
    (s := readingFiber Y b) (t := (Finset.univ : Finset α)) (f := X)
    (fun ω _ => Finset.mem_univ (X ω))
  rw [hpart]
  refine Finset.sum_congr rfl (fun a _ => ?_)
  congr 1
  ext ω
  simp [readingFiber, Prod.ext_iff, and_comm]

/-- Symmetry of joint entropy `H(X, Y) = H(Y, X)`. -/
lemma shannonH_prod_comm (X : Ω → α) (Y : Ω → β) :
    shannonH (fun ω => (X ω, Y ω)) = shannonH (fun ω => (Y ω, X ω)) := by
  unfold shannonH
  congr 1
  refine Fintype.sum_equiv (Equiv.prodComm α β) _ _ (fun p => ?_)
  have hcard : (readingFiber (fun ω => (X ω, Y ω)) p).card =
      (readingFiber (fun ω => (Y ω, X ω)) (p.2, p.1)).card := by
    congr 1
    ext ω
    simp [readingFiber, Prod.ext_iff, and_comm]
  simp [readingProb, hcard, Prod.swap]

/-- Exact finite Shannon chain rule: `H(X) + H(Y | X) = H(Y) + H(X | Y)`. -/
theorem shannon_chain_rule (X : Ω → α) (Y : Ω → β) :
    shannonH X + condH Y X = shannonH Y + condH X Y := by
  unfold condH
  rw [shannonH_prod_comm Y X]
  ring

omit [Fintype α] [DecidableEq α] in
/-- Gibbs' inequality on a finite support: for nonnegative weights `q : α → ℝ` summing to `1`
supported on `S : Finset α` with `0 < M` and `S.card ≤ M`, `- ∑_{a ∈ S} q a log(q a) ≤ log M`. -/
lemma gibbs_entropy_le_log {S : Finset α} {q : α → ℝ} {M : ℕ}
    (hM : 0 < M)
    (hS : S.card ≤ M)
    (hq_nonneg : ∀ a ∈ S, 0 ≤ q a)
    (hq_sum : S.sum q = 1) :
    - S.sum (fun a => q a * Real.log (q a)) ≤ Real.log (M : ℝ) := by
  have hMpos : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr hM
  have hterm : ∀ a ∈ S,
      q a * (- Real.log (M : ℝ) - Real.log (q a)) ≤ 1 / (M : ℝ) - q a := by
    intro a ha
    rcases lt_or_eq_of_le (hq_nonneg a ha) with hpos | hzero
    · have harg : 0 < 1 / ((M : ℝ) * q a) := by positivity
      have hlog := Real.log_le_sub_one_of_pos harg
      have hlog_eq : Real.log (1 / ((M : ℝ) * q a)) = - Real.log (M : ℝ) - Real.log (q a) := by
        rw [Real.log_div one_ne_zero (mul_ne_zero hMpos.ne' hpos.ne'), Real.log_one,
            Real.log_mul hMpos.ne' hpos.ne']
        ring
      rw [hlog_eq] at hlog
      have hmul := mul_le_mul_of_nonneg_left hlog hpos.le
      have hrhs : q a * (1 / ((M : ℝ) * q a) - 1) = 1 / (M : ℝ) - q a := by
        field_simp [hMpos.ne', hpos.ne']
      linarith
    · rw [← hzero]
      simp only [zero_mul, sub_zero]
      positivity
  have hsum_le := Finset.sum_le_sum hterm
  have hlhs : S.sum (fun a => q a * (- Real.log (M : ℝ) - Real.log (q a))) =
      - Real.log (M : ℝ) - S.sum (fun a => q a * Real.log (q a)) := by
    have : S.sum (fun a => q a * (- Real.log (M : ℝ) - Real.log (q a))) =
        (- Real.log (M : ℝ)) * S.sum q - S.sum (fun a => q a * Real.log (q a)) := by
      rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl (fun a _ => by ring)
    rw [this, hq_sum, mul_one]
  have hrhs : S.sum (fun a => (1 / (M : ℝ) - q a)) ≤ 0 := by
    rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, hq_sum]
    have hcard : (S.card : ℝ) ≤ (M : ℝ) := Nat.cast_le.mpr hS
    have : (S.card : ℝ) * (1 / (M : ℝ)) ≤ (M : ℝ) * (1 / (M : ℝ)) :=
      mul_le_mul_of_nonneg_right hcard (by positivity)
    rw [mul_one_div_cancel hMpos.ne'] at this
    linarith
  linarith

/-- Nonnegativity of finite conditional Shannon entropy: `0 ≤ H(X | Y)`. -/
theorem condH_nonneg [Nonempty Ω] (X : Ω → α) (Y : Ω → β) :
    0 ≤ condH X Y := by
  unfold condH shannonH
  have hNpos : (0 : ℝ) < (Fintype.card Ω : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  rw [Fintype.sum_prod_type_right]
  have hdiff :
      - (Finset.univ.sum fun b : β => Finset.univ.sum fun a : α =>
          readingProb (fun ω => (X ω, Y ω)) (a, b) *
            Real.log (readingProb (fun ω => (X ω, Y ω)) (a, b))) -
      (- Finset.univ.sum fun b : β =>
          readingProb Y b * Real.log (readingProb Y b)) =
      Finset.univ.sum fun b : β =>
        Finset.univ.sum fun a : α =>
          readingProb (fun ω => (X ω, Y ω)) (a, b) *
            (Real.log (readingProb Y b) - Real.log (readingProb (fun ω => (X ω, Y ω)) (a, b))) := by
    have hmarg : ∀ b : β,
        readingProb Y b * Real.log (readingProb Y b) =
        Finset.univ.sum fun a : α =>
          readingProb (fun ω => (X ω, Y ω)) (a, b) * Real.log (readingProb Y b) := by
      intro b
      rw [← Finset.sum_mul]
      congr 1
      unfold readingProb
      rw [← Finset.sum_div]
      congr 1
      exact_mod_cast (sum_jointFiber_card_left X Y b).symm
    conv_lhs =>
      arg 2
      arg 1
      arg 2
      ext b
      rw [hmarg b]
    rw [sub_neg_eq_add, add_comm, ← sub_eq_add_neg, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl (fun b _ => ?_)
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl (fun a _ => by ring)
  rw [hdiff]
  refine Finset.sum_nonneg (fun b _ => Finset.sum_nonneg (fun a _ => ?_))
  have hle : readingProb (fun ω => (X ω, Y ω)) (a, b) ≤ readingProb Y b := by
    unfold readingProb
    refine div_le_div_of_nonneg_right ?_ hNpos.le
    exact_mod_cast Finset.card_le_card (by
      intro ω hω
      simp only [readingFiber, Finset.mem_filter, Finset.mem_univ, true_and, Prod.mk.injEq] at hω ⊢
      exact hω.2)
  rcases lt_or_eq_of_le (readingProb_nonneg (fun ω => (X ω, Y ω)) (a, b)) with hpos | hzero
  · have hlog : Real.log (readingProb (fun ω => (X ω, Y ω)) (a, b)) ≤ Real.log (readingProb Y b) :=
      Real.log_le_log hpos hle
    exact mul_nonneg hpos.le (sub_nonneg.mpr hlog)
  · rw [← hzero, zero_mul]

/-- Bounded-overlap conditional entropy bound (`v1` lines 2056--2060):
if every `Y`-fiber meets at most `M_ov` values of `X` (`M_ov ≥ 1`), then
`H(X | Y) ≤ log M_ov`. -/
theorem condH_le_log_of_bounded_overlap [Nonempty Ω]
    (X : Ω → α) (Y : Ω → β) {M_ov : ℕ} (hM : 0 < M_ov)
    (hoverlap : ∀ b : β, ((readingFiber Y b).image X).card ≤ M_ov) :
    condH X Y ≤ Real.log (M_ov : ℝ) := by
  unfold condH shannonH
  have hNpos : (0 : ℝ) < (Fintype.card Ω : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  rw [Fintype.sum_prod_type_right]
  have hrewrite :
      - (Finset.univ.sum fun b : β => Finset.univ.sum fun a : α =>
          readingProb (fun ω => (X ω, Y ω)) (a, b) *
            Real.log (readingProb (fun ω => (X ω, Y ω)) (a, b))) -
      (- Finset.univ.sum fun b : β =>
          readingProb Y b * Real.log (readingProb Y b)) =
      Finset.univ.sum fun b : β =>
        readingProb Y b *
          (- ((readingFiber Y b).image X).sum fun a : α =>
            (((readingFiber (fun ω => (X ω, Y ω)) (a, b)).card : ℝ) /
              ((readingFiber Y b).card : ℝ)) *
            Real.log (((readingFiber (fun ω => (X ω, Y ω)) (a, b)).card : ℝ) /
              ((readingFiber Y b).card : ℝ))) := by
    have hmarg : ∀ b : β,
        readingProb Y b * Real.log (readingProb Y b) =
        Finset.univ.sum fun a : α =>
          readingProb (fun ω => (X ω, Y ω)) (a, b) * Real.log (readingProb Y b) := by
      intro b
      rw [← Finset.sum_mul]
      congr 1
      unfold readingProb
      rw [← Finset.sum_div]
      congr 1
      exact_mod_cast (sum_jointFiber_card_left X Y b).symm
    conv_lhs =>
      arg 2
      arg 1
      arg 2
      ext b
      rw [hmarg b]
    rw [sub_neg_eq_add, add_comm, ← sub_eq_add_neg, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl (fun b _ => ?_)
    rw [← Finset.sum_sub_distrib]
    by_cases hYb : (readingFiber Y b).card = 0
    · have hzero : ∀ a : α, (readingFiber (fun ω => (X ω, Y ω)) (a, b)).card = 0 := by
        intro a
        have hsub : readingFiber (fun ω => (X ω, Y ω)) (a, b) ⊆ readingFiber Y b := by
          intro ω hω
          simp only [readingFiber, Finset.mem_filter, Finset.mem_univ, true_and,
            Prod.mk.injEq] at hω ⊢
          exact hω.2
        exact Nat.eq_zero_of_le_zero ((Finset.card_le_card hsub).trans (le_of_eq hYb))
      simp [readingProb, hYb, hzero]
    · have hYb_pos : (0 : ℝ) < ((readingFiber Y b).card : ℝ) :=
        Nat.cast_pos.mpr (Nat.pos_of_ne_zero hYb)
      have hsupp :
          (Finset.univ.sum fun a : α =>
            readingProb (fun ω => (X ω, Y ω)) (a, b) * Real.log (readingProb Y b) -
            readingProb (fun ω => (X ω, Y ω)) (a, b) *
              Real.log (readingProb (fun ω => (X ω, Y ω)) (a, b))) =
          ((readingFiber Y b).image X).sum fun a : α =>
            readingProb (fun ω => (X ω, Y ω)) (a, b) * Real.log (readingProb Y b) -
            readingProb (fun ω => (X ω, Y ω)) (a, b) *
              Real.log (readingProb (fun ω => (X ω, Y ω)) (a, b)) := by
        symm
        refine Finset.sum_subset (Finset.subset_univ _) (fun a _ ha => ?_)
        have hempty : readingFiber (fun ω => (X ω, Y ω)) (a, b) = ∅ := by
          rw [Finset.eq_empty_iff_forall_notMem]
          intro ω hω
          simp only [readingFiber, Finset.mem_filter, Finset.mem_univ, true_and,
            Prod.mk.injEq] at hω
          apply ha
          exact Finset.mem_image.mpr ⟨ω, by simp [readingFiber, hω.2], hω.1⟩
        simp [readingProb, hempty]
      rw [hsupp, ← Finset.sum_neg_distrib, Finset.mul_sum]
      refine Finset.sum_congr rfl (fun a _ => ?_)
      by_cases hab : (readingFiber (fun ω => (X ω, Y ω)) (a, b)).card = 0
      · simp [readingProb, hab]
      · have hab_pos : (0 : ℝ) < ((readingFiber (fun ω => (X ω, Y ω)) (a, b)).card : ℝ) :=
          Nat.cast_pos.mpr (Nat.pos_of_ne_zero hab)
        unfold readingProb
        have hlog :
            Real.log (((readingFiber (fun ω => (X ω, Y ω)) (a, b)).card : ℝ) /
              ((readingFiber Y b).card : ℝ)) =
            Real.log (((readingFiber (fun ω => (X ω, Y ω)) (a, b)).card : ℝ) /
              (Fintype.card Ω : ℝ)) -
            Real.log (((readingFiber Y b).card : ℝ) / (Fintype.card Ω : ℝ)) := by
          rw [Real.log_div hab_pos.ne' hYb_pos.ne',
              Real.log_div hab_pos.ne' hNpos.ne',
              Real.log_div hYb_pos.ne' hNpos.ne']
          ring
        rw [hlog]
        have hmul :
            ((readingFiber Y b).card : ℝ) / (Fintype.card Ω : ℝ) *
              (((readingFiber (fun ω => (X ω, Y ω)) (a, b)).card : ℝ) /
                ((readingFiber Y b).card : ℝ)) =
            ((readingFiber (fun ω => (X ω, Y ω)) (a, b)).card : ℝ) / (Fintype.card Ω : ℝ) := by
          field_simp [hYb_pos.ne', hNpos.ne']
        calc
          ((readingFiber (fun ω => (X ω, Y ω)) (a, b)).card : ℝ) / (Fintype.card Ω : ℝ) *
              Real.log (((readingFiber Y b).card : ℝ) / (Fintype.card Ω : ℝ)) -
            ((readingFiber (fun ω => (X ω, Y ω)) (a, b)).card : ℝ) / (Fintype.card Ω : ℝ) *
              Real.log (((readingFiber (fun ω => (X ω, Y ω)) (a, b)).card : ℝ) /
                (Fintype.card Ω : ℝ))
            = - (((readingFiber (fun ω => (X ω, Y ω)) (a, b)).card : ℝ) / (Fintype.card Ω : ℝ) *
                (Real.log (((readingFiber (fun ω => (X ω, Y ω)) (a, b)).card : ℝ) /
                  (Fintype.card Ω : ℝ)) -
                 Real.log (((readingFiber Y b).card : ℝ) / (Fintype.card Ω : ℝ)))) := by ring
          _ = - (((readingFiber Y b).card : ℝ) / (Fintype.card Ω : ℝ) *
                ((((readingFiber (fun ω => (X ω, Y ω)) (a, b)).card : ℝ) /
                  ((readingFiber Y b).card : ℝ)) *
                (Real.log (((readingFiber (fun ω => (X ω, Y ω)) (a, b)).card : ℝ) /
                  (Fintype.card Ω : ℝ)) -
                 Real.log (((readingFiber Y b).card : ℝ) / (Fintype.card Ω : ℝ))))) := by
              rw [← mul_assoc, hmul]
          _ = ((readingFiber Y b).card : ℝ) / (Fintype.card Ω : ℝ) *
                -((((readingFiber (fun ω => (X ω, Y ω)) (a, b)).card : ℝ) /
                  ((readingFiber Y b).card : ℝ)) *
                (Real.log (((readingFiber (fun ω => (X ω, Y ω)) (a, b)).card : ℝ) /
                  (Fintype.card Ω : ℝ)) -
                 Real.log (((readingFiber Y b).card : ℝ) / (Fintype.card Ω : ℝ)))) := by ring
  rw [hrewrite]
  have hbound :
      (Finset.univ.sum fun b : β =>
        readingProb Y b *
          (- ((readingFiber Y b).image X).sum fun a : α =>
            (((readingFiber (fun ω => (X ω, Y ω)) (a, b)).card : ℝ) /
              ((readingFiber Y b).card : ℝ)) *
            Real.log (((readingFiber (fun ω => (X ω, Y ω)) (a, b)).card : ℝ) /
              ((readingFiber Y b).card : ℝ)))) ≤
      Finset.univ.sum fun b : β => readingProb Y b * Real.log (M_ov : ℝ) := by
    refine Finset.sum_le_sum (fun b _ => ?_)
    by_cases hYb : (readingFiber Y b).card = 0
    · simp [readingProb, hYb]
    · have hYb_pos : (0 : ℝ) < ((readingFiber Y b).card : ℝ) :=
        Nat.cast_pos.mpr (Nat.pos_of_ne_zero hYb)
      refine mul_le_mul_of_nonneg_left ?_ (readingProb_nonneg Y b)
      refine gibbs_entropy_le_log hM (hoverlap b) (fun a _ => by positivity) ?_
      rw [← Finset.sum_div]
      have hsum_img :
          ((readingFiber Y b).image X).sum
            (fun a : α => ((readingFiber (fun ω => (X ω, Y ω)) (a, b)).card : ℝ)) =
          ((readingFiber Y b).card : ℝ) := by
        have hsub_eq :
            ((readingFiber Y b).image X).sum
              (fun a : α => (readingFiber (fun ω => (X ω, Y ω)) (a, b)).card) =
            Finset.univ.sum
              (fun a : α => (readingFiber (fun ω => (X ω, Y ω)) (a, b)).card) := by
          refine Finset.sum_subset (Finset.subset_univ _) (fun a _ ha => ?_)
          have hempty : readingFiber (fun ω => (X ω, Y ω)) (a, b) = ∅ := by
            rw [Finset.eq_empty_iff_forall_notMem]
            intro ω hω
            simp only [readingFiber, Finset.mem_filter, Finset.mem_univ, true_and,
              Prod.mk.injEq] at hω
            apply ha
            exact Finset.mem_image.mpr ⟨ω, by simp [readingFiber, hω.2], hω.1⟩
          simp [hempty]
        rw [← Nat.cast_sum, hsub_eq, sum_jointFiber_card_left]
      rw [hsum_img, div_self hYb_pos.ne']
  calc
    _ ≤ Finset.univ.sum fun b : β => readingProb Y b * Real.log (M_ov : ℝ) := hbound
    _ = (Finset.univ.sum fun b : β => readingProb Y b) * Real.log (M_ov : ℝ) := by
        rw [← Finset.sum_mul]
    _ = Real.log (M_ov : ℝ) := by rw [sum_readingProb, one_mul]

/-- Entropy bounds from fiber cardinality bounds: if every nonempty fiber of `X` has size in
`[A_lo, A_hi]` (`0 < A_lo ≤ A_hi`), then `log(|Ω| / A_hi) ≤ H(X) ≤ log(|Ω| / A_lo)`. -/
theorem shannonH_bounds_of_fiber_card [Nonempty Ω]
    (X : Ω → α) {A_lo A_hi : ℝ} (hlo : 0 < A_lo) (hhi : 0 < A_hi)
    (hcard : ∀ a : α, (readingFiber X a).Nonempty →
      A_lo ≤ ((readingFiber X a).card : ℝ) ∧ ((readingFiber X a).card : ℝ) ≤ A_hi) :
    Real.log ((Fintype.card Ω : ℝ) / A_hi) ≤ shannonH X ∧
    shannonH X ≤ Real.log ((Fintype.card Ω : ℝ) / A_lo) := by
  have hNpos : (0 : ℝ) < (Fintype.card Ω : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  have hrew : shannonH X = Finset.univ.sum (fun a : α =>
      readingProb X a * (- Real.log (readingProb X a))) := by
    unfold shannonH
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl (fun a _ => by ring)
  rw [hrew]
  constructor
  · calc
      Real.log ((Fintype.card Ω : ℝ) / A_hi)
        = (Finset.univ.sum fun a : α => readingProb X a) *
            Real.log ((Fintype.card Ω : ℝ) / A_hi) := by rw [sum_readingProb, one_mul]
      _ = Finset.univ.sum fun a : α =>
            readingProb X a * Real.log ((Fintype.card Ω : ℝ) / A_hi) := by rw [Finset.sum_mul]
      _ ≤ Finset.univ.sum fun a : α => readingProb X a * (- Real.log (readingProb X a)) := by
          refine Finset.sum_le_sum (fun a _ => ?_)
          by_cases hne : (readingFiber X a).Nonempty
          · have ha_pos : (0 : ℝ) < ((readingFiber X a).card : ℝ) :=
              Nat.cast_pos.mpr (Finset.card_pos.mpr hne)
            have hle_hi := (hcard a hne).2
            have hlog : Real.log ((Fintype.card Ω : ℝ) / A_hi) ≤ - Real.log (readingProb X a) := by
              unfold readingProb
              rw [Real.log_div hNpos.ne' hhi.ne', Real.log_div ha_pos.ne' hNpos.ne']
              have : Real.log ((readingFiber X a).card : ℝ) ≤ Real.log A_hi :=
                Real.log_le_log ha_pos hle_hi
              linarith
            exact mul_le_mul_of_nonneg_left hlog (readingProb_nonneg X a)
          · rw [Finset.not_nonempty_iff_eq_empty] at hne
            simp [readingProb, hne]
  · calc
      Finset.univ.sum (fun a : α => readingProb X a * (- Real.log (readingProb X a)))
        ≤ Finset.univ.sum fun a : α =>
            readingProb X a * Real.log ((Fintype.card Ω : ℝ) / A_lo) := by
          refine Finset.sum_le_sum (fun a _ => ?_)
          by_cases hne : (readingFiber X a).Nonempty
          · have ha_pos : (0 : ℝ) < ((readingFiber X a).card : ℝ) :=
              Nat.cast_pos.mpr (Finset.card_pos.mpr hne)
            have hge_lo := (hcard a hne).1
            have hlog : - Real.log (readingProb X a) ≤ Real.log ((Fintype.card Ω : ℝ) / A_lo) := by
              unfold readingProb
              rw [Real.log_div hNpos.ne' hlo.ne', Real.log_div ha_pos.ne' hNpos.ne']
              have : Real.log A_lo ≤ Real.log ((readingFiber X a).card : ℝ) :=
                Real.log_le_log hlo hge_lo
              linarith
            exact mul_le_mul_of_nonneg_left hlog (readingProb_nonneg X a)
          · rw [Finset.not_nonempty_iff_eq_empty] at hne
            simp [readingProb, hne]
      _ = (Finset.univ.sum fun a : α => readingProb X a) *
            Real.log ((Fintype.card Ω : ℝ) / A_lo) := by rw [← Finset.sum_mul]
      _ = Real.log ((Fintype.card Ω : ℝ) / A_lo) := by rw [sum_readingProb, one_mul]

/-- Reverse conditional entropy bound from comparable cell sizes (`v1` lines 2056--2061):
if every `Y`-fiber meets at most `M_ov` values of `X`, every nonempty `X`-fiber has cardinality
in `[A_lo, A_hi]`, and every nonempty `Y`-fiber has cardinality in `[B_lo, B_hi]`, then BOTH
conditional entropies are bounded explicitly:
  `0 ≤ H(X | Y) ≤ log M_ov`   and   `0 ≤ H(Y | X) ≤ log M_ov + log (A_hi / B_lo)`. -/
theorem both_condH_bounded_of_overlap_and_cell_sizes [Nonempty Ω]
    (X : Ω → α) (Y : Ω → β) {M_ov : ℕ} (hM : 0 < M_ov)
    {A_lo A_hi B_lo B_hi : ℝ}
    (hAlo : 0 < A_lo) (hAhi : 0 < A_hi) (hBlo : 0 < B_lo) (hBhi : 0 < B_hi)
    (hoverlap : ∀ b : β, ((readingFiber Y b).image X).card ≤ M_ov)
    (hXcard : ∀ a : α, (readingFiber X a).Nonempty →
      A_lo ≤ ((readingFiber X a).card : ℝ) ∧ ((readingFiber X a).card : ℝ) ≤ A_hi)
    (hYcard : ∀ b : β, (readingFiber Y b).Nonempty →
      B_lo ≤ ((readingFiber Y b).card : ℝ) ∧ ((readingFiber Y b).card : ℝ) ≤ B_hi) :
    (0 ≤ condH X Y ∧ condH X Y ≤ Real.log (M_ov : ℝ)) ∧
    (0 ≤ condH Y X ∧ condH Y X ≤ Real.log (M_ov : ℝ) + Real.log (A_hi / B_lo)) := by
  have hXY_nonneg := condH_nonneg X Y
  have hYX_nonneg := condH_nonneg Y X
  have hXY_le := condH_le_log_of_bounded_overlap X Y hM hoverlap
  have hX_bounds := shannonH_bounds_of_fiber_card X hAlo hAhi hXcard
  have hY_bounds := shannonH_bounds_of_fiber_card Y hBlo hBhi hYcard
  have hchain := shannon_chain_rule X Y
  have hNpos : (0 : ℝ) < (Fintype.card Ω : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  have hlog_sub :
      Real.log ((Fintype.card Ω : ℝ) / B_lo) - Real.log ((Fintype.card Ω : ℝ) / A_hi) =
        Real.log (A_hi / B_lo) := by
    rw [Real.log_div hNpos.ne' hBlo.ne', Real.log_div hNpos.ne' hAhi.ne',
        Real.log_div hAhi.ne' hBlo.ne']
    ring
  refine ⟨⟨hXY_nonneg, hXY_le⟩, ⟨hYX_nonneg, ?_⟩⟩
  linarith

/-- Two-way bounded-overlap conditional entropy bound (`v1` lines 2056--2061, torus-grid
alternative without cell-size lower counts):
if every `Y`-fiber meets at most `M₁` values of `X` (`M₁ ≥ 1`) AND every `X`-fiber meets at
most `M₂` values of `Y` (`M₂ ≥ 1`) — e.g. `M₁ = M₂ = 3^(2d)` when distinct lifted cluster
centers are `> L₀` apart on the torus and every point lies within `L₀` of its cluster label —
then BOTH conditional entropies are bounded directly:
  `0 ≤ H(X | Y) ≤ log M₁`   and   `0 ≤ H(Y | X) ≤ log M₂`. -/
theorem both_condH_bounded_of_two_way_overlap [Nonempty Ω]
    (X : Ω → α) (Y : Ω → β) {M₁ M₂ : ℕ} (hM₁ : 0 < M₁) (hM₂ : 0 < M₂)
    (hoverlap₁ : ∀ b : β, ((readingFiber Y b).image X).card ≤ M₁)
    (hoverlap₂ : ∀ a : α, ((readingFiber X a).image Y).card ≤ M₂) :
    (0 ≤ condH X Y ∧ condH X Y ≤ Real.log (M₁ : ℝ)) ∧
    (0 ≤ condH Y X ∧ condH Y X ≤ Real.log (M₂ : ℝ)) :=
  ⟨⟨condH_nonneg X Y, condH_le_log_of_bounded_overlap X Y hM₁ hoverlap₁⟩,
   ⟨condH_nonneg Y X, condH_le_log_of_bounded_overlap Y X hM₂ hoverlap₂⟩⟩

end FiniteShannonEntropy

section TorusGridOverlap

/-- **C97 Bridge Theorem (Lemma 5.1, v1 lines 2049--2061 — Actual `3^k` Torus Overlap):**
On an actual finite torus grid `Ω` equipped with a `k`-dimensional cyclic box index
`boxIdx : Ω → (Fin k → ZMod Q)` (`Q > 0`) and cluster reading `clustRead : Ω → ClustIdx`
indexed by lifted cluster centers `clustBox : ClustIdx → (Fin k → ZMod Q)`:
if
1. distinct clusters have distinct box indices (`Function.Injective clustBox`, guaranteed when
   distinct lifted cluster centers + fiber shifts are strictly more than `L₀` apart on the torus),
2. every point `ω : Ω` has box index within one cyclic step `{-1, 0, 1}` in each coordinate of
   its cluster center's box index (`∀ ω i, boxIdx ω i - clustBox (clustRead ω) i ∈ ({-1, 0, 1} : Finset (ZMod Q))`,
   guaranteed when every point lies within `L₀` of its cluster label and `L₀ ∣ N`),
then:
- each cluster meets at most `3 ^ k` boxes (`((readingFiber clustRead b).image boxIdx).card ≤ 3 ^ k`),
- each box meets at most `3 ^ k` clusters (`((readingFiber boxIdx a).image clustRead).card ≤ 3 ^ k`),
- and BOTH finite Shannon conditional entropies are bounded explicitly without any cell-size
  lower counts: `condH boxIdx clustRead ≤ Real.log ((3 ^ k : ℕ) : ℝ)` and
  `condH clustRead boxIdx ≤ Real.log ((3 ^ k : ℕ) : ℝ)`! -/
theorem torus_two_way_overlap_and_condH_le_three_pow
    {Ω ClustIdx : Type*} [Fintype Ω] [Nonempty Ω]
    [Fintype ClustIdx] [DecidableEq ClustIdx]
    {k Q : ℕ} [NeZero Q]
    (boxIdx : Ω → (Fin k → ZMod Q))
    (clustRead : Ω → ClustIdx)
    (clustBox : ClustIdx → (Fin k → ZMod Q))
    (hinj : Function.Injective clustBox)
    (hstep : ∀ (ω : Ω) (i : Fin k),
      boxIdx ω i - clustBox (clustRead ω) i ∈ ({-1, 0, 1} : Finset (ZMod Q))) :
    (∀ b : ClustIdx, ((readingFiber clustRead b).image boxIdx).card ≤ 3 ^ k) ∧
    (∀ a : Fin k → ZMod Q, ((readingFiber boxIdx a).image clustRead).card ≤ 3 ^ k) ∧
    (0 ≤ condH boxIdx clustRead ∧ condH boxIdx clustRead ≤ Real.log ((3 ^ k : ℕ) : ℝ)) ∧
    (0 ≤ condH clustRead boxIdx ∧ condH clustRead boxIdx ≤ Real.log ((3 ^ k : ℕ) : ℝ)) := by
  classical
  let stepSet : Finset (ZMod Q) := {-1, 0, 1}
  have hstep_card : stepSet.card ≤ 3 := by
    calc ({-1, 0, 1} : Finset (ZMod Q)).card
        ≤ ({0, 1} : Finset (ZMod Q)).card + 1 := Finset.card_insert_le _ _
      _ ≤ ({1} : Finset (ZMod Q)).card + 1 + 1 := by
          gcongr; exact Finset.card_insert_le _ _
      _ = 3 := by simp
  let nbhd : Finset (Fin k → ZMod Q) := Fintype.piFinset (fun _ : Fin k => stepSet)
  have hnbhd_card : nbhd.card ≤ 3 ^ k := by
    rw [Fintype.card_piFinset]
    calc (Finset.univ.prod fun _ : Fin k => stepSet.card)
        ≤ Finset.univ.prod fun _ : Fin k => (3 : ℕ) :=
          Finset.prod_le_prod (fun _ _ => hstep_card)
      _ = 3 ^ k := by simp
  have h1 : ∀ b : ClustIdx, ((readingFiber clustRead b).image boxIdx).card ≤ 3 ^ k := by
    intro b
    have hsub : (readingFiber clustRead b).image boxIdx ⊆
        nbhd.image (fun δ => clustBox b + δ) := by
      intro a ha
      rcases Finset.mem_image.mp ha with ⟨ω, hω, rfl⟩
      have hωb : clustRead ω = b := (Finset.mem_filter.mp hω).2
      refine Finset.mem_image.mpr ⟨boxIdx ω - clustBox b, ?_, by abel⟩
      rw [Fintype.mem_piFinset]
      intro i
      simpa [hωb, stepSet] using hstep ω i
    exact ((Finset.card_le_card hsub).trans Finset.card_image_le).trans hnbhd_card
  have h2 : ∀ a : Fin k → ZMod Q, ((readingFiber boxIdx a).image clustRead).card ≤ 3 ^ k := by
    intro a
    have hcard_eq :
        ((readingFiber boxIdx a).image clustRead).card =
          (((readingFiber boxIdx a).image clustRead).image clustBox).card :=
      (Finset.card_image_of_injective _ hinj).symm
    rw [hcard_eq]
    have hsub : ((readingFiber boxIdx a).image clustRead).image clustBox ⊆
        nbhd.image (fun δ => a - δ) := by
      intro c hc
      rcases Finset.mem_image.mp hc with ⟨b, hb, rfl⟩
      rcases Finset.mem_image.mp hb with ⟨ω, hω, rfl⟩
      have hωa : boxIdx ω = a := (Finset.mem_filter.mp hω).2
      refine Finset.mem_image.mpr ⟨a - clustBox (clustRead ω), ?_, by abel⟩
      rw [Fintype.mem_piFinset]
      intro i
      simpa [hωa, stepSet] using hstep ω i
    exact ((Finset.card_le_card hsub).trans Finset.card_image_le).trans hnbhd_card
  have h3k_pos : 0 < 3 ^ k := pow_pos (by norm_num) k
  have hcond := both_condH_bounded_of_two_way_overlap boxIdx clustRead h3k_pos h3k_pos h1 h2
  exact ⟨h1, h2, hcond.1, hcond.2⟩

end TorusGridOverlap

section QuotientSeparationToHot

/-- Input bundle for the Lemma 5.1 quotient separation deduction (`v1` lines 2046--2069),
keeping the wire grading, split hot product, and mixed reading inequality as explicit
external rules on arbitrary readings, while **proving** from the actual finite box/cluster
readings `(B_m, R_m)` that:
1. both conditional entropies `H(B_m | R_m)` and `H(R_m | B_m)` are uniformly `O(1)`,
2. the normalized reading distance tends to `0` as `r_m → ∞`,
3. nonexpansive grading + split hot product force `size(J / Δ) = logCard(A_U / Δ)`, and
4. strict size monotonicity of the wire order forces `J / Δ = hot(A_U / Δ)` (supplying the
   exact `StableKernelInput.hhot_AU` field!). -/
structure QuotientSeparationData (W : WireOrderSystem) (AUmodΔ : W.Obj) (J_mod_Δ : W.State AUmodΔ) where
  /-- Sequence of uniform finite label spaces `Ω_m`, box readings `B_m`, and section+fiber
  cluster readings `R_m`. -/
  Ω : ℕ → Type
  BoxIdx : ℕ → Type
  ClustIdx : ℕ → Type
  hFinΩ : ∀ m, Fintype (Ω m)
  hNonΩ : ∀ m, Nonempty (Ω m)
  hFinB : ∀ m, Fintype (BoxIdx m)
  hFinC : ∀ m, Fintype (ClustIdx m)
  hDecB : ∀ m, DecidableEq (BoxIdx m)
  hDecC : ∀ m, DecidableEq (ClustIdx m)
  boxRead : ∀ m, Ω m → BoxIdx m
  clustRead : ∀ m, Ω m → ClustIdx m
  /-- Uniform bounded overlap `M_ov ≥ 1` and uniform cell-size comparability constant `C_cell ≥ 1`
  across scales `m`. -/
  M_ov : ℕ
  hM_ov : 1 ≤ M_ov
  C_cell : ℝ
  hC_cell : 1 ≤ C_cell
  A_lo : ℕ → ℝ
  A_hi : ℕ → ℝ
  B_lo : ℕ → ℝ
  B_hi : ℕ → ℝ
  hAlo : ∀ m, 0 < A_lo m
  hAhi : ∀ m, 0 < A_hi m
  hBlo : ∀ m, 0 < B_lo m
  hBhi : ∀ m, 0 < B_hi m
  hcomp : ∀ m, A_hi m / B_lo m ≤ C_cell
  hoverlap : ∀ m (b : ClustIdx m),
    @Finset.card (BoxIdx m)
      (@Finset.image (Ω m) (BoxIdx m) (hDecB m) (boxRead m)
        (@readingFiber (Ω m) (ClustIdx m) (hFinΩ m) (hDecC m) (clustRead m) b)) ≤ M_ov
  hBcard : ∀ m (a : BoxIdx m),
    (@readingFiber (Ω m) (BoxIdx m) (hFinΩ m) (hDecB m) (boxRead m) a).Nonempty →
      A_lo m ≤ ((@readingFiber (Ω m) (BoxIdx m) (hFinΩ m) (hDecB m) (boxRead m) a).card : ℝ) ∧
      ((@readingFiber (Ω m) (BoxIdx m) (hFinΩ m) (hDecB m) (boxRead m) a).card : ℝ) ≤ A_hi m
  hCcard : ∀ m (b : ClustIdx m),
    (@readingFiber (Ω m) (ClustIdx m) (hFinΩ m) (hDecC m) (clustRead m) b).Nonempty →
      B_lo m ≤ ((@readingFiber (Ω m) (ClustIdx m) (hFinΩ m) (hDecC m) (clustRead m) b).card : ℝ) ∧
      ((@readingFiber (Ω m) (ClustIdx m) (hFinΩ m) (hDecC m) (clustRead m) b).card : ℝ) ≤ B_hi m
  /-- Scale normalization `r_m → ∞` (`r_m > 0`). -/
  rScale : ℕ → ℝ
  hrScale_pos : ∀ m, 0 < rScale m
  hrScale_tendsto : ∀ R : ℝ, ∃ m₀ : ℕ, ∀ m, m₀ ≤ m → R ≤ rScale m
  /-- Finite-scale graded marker size converging to `W.size J_mod_Δ`, together with the
  vanishing marker-to-box approximation error `eps_box m → 0` (`v1` line 2044) and the
  vanishing finite-to-limiting hot-size discrepancy `eps_hot m → 0` (since `W.logCard AUmodΔ`
  is the limiting normalized log order). -/
  size_m : ℕ → ℝ
  hsize_m_tendsto : Filter.Tendsto size_m Filter.atTop (nhds (W.size J_mod_Δ))
  eps_box : ℕ → ℝ
  heps_box_tendsto : Filter.Tendsto eps_box Filter.atTop (nhds 0)
  eps_hot : ℕ → ℝ
  heps_hot_tendsto : Filter.Tendsto eps_hot Filter.atTop (nhds 0)
  /-- Fixed conversion factor `C_conv ≥ 0` from graded reading distance to normalized size. -/
  C_conv : ℝ
  hC_conv : 0 ≤ C_conv
  /-- Actual `BusemannCloudInput` common-refinement instances `(inp₁ m, inp₂ m)` at each scale `m`
  comparing the finite box reading `boxRead m` and the section+fiber cluster reading `clustRead m`
  at normalized amplitude `C_read / √(r_m)`, feeding directly into `lem_4_1_mixed_refine` (`v1` 2061--2065). -/
  C_read : ℝ
  hC_read : 0 ≤ C_read
  inp₁ : ℕ → BusemannCloudInput
  inp₂ : ℕ → BusemannCloudInput
  d_BR : ℕ → ℝ
  hinp₁_t : ∀ m, (inp₁ m).t = C_read / Real.sqrt (rScale m)
  hinp₂_t : ∀ m, (inp₂ m).t = C_read / Real.sqrt (rScale m)
  hinp₁_LP : ∀ m, (inp₁ m).L_P =
    @shannonH (Ω m) (BoxIdx m × ClustIdx m) (hFinΩ m)
      (@instFintypeProd (BoxIdx m) (ClustIdx m) (hFinB m) (hFinC m))
      (@instDecidableEqProd (BoxIdx m) (ClustIdx m) (hDecB m) (hDecC m))
      (fun ω => (boxRead m ω, clustRead m ω))
  hinp₂_LP : ∀ m, (inp₂ m).L_P =
    @shannonH (Ω m) (BoxIdx m × ClustIdx m) (hFinΩ m)
      (@instFintypeProd (BoxIdx m) (ClustIdx m) (hFinB m) (hFinC m))
      (@instDecidableEqProd (BoxIdx m) (ClustIdx m) (hDecB m) (hDecC m))
      (fun ω => (boxRead m ω, clustRead m ω))
  hinp₁_LQ : ∀ m, (inp₁ m).L_Q =
    @shannonH (Ω m) (ClustIdx m) (hFinΩ m) (hFinC m) (hDecC m) (clustRead m)
  hinp₂_LQ : ∀ m, (inp₂ m).L_Q =
    @shannonH (Ω m) (BoxIdx m) (hFinΩ m) (hFinB m) (hDecB m) (boxRead m)
  hd_BR_tri : ∀ m, d_BR m ≤ (inp₁ m).dist + (inp₂ m).dist
  /-- Finite-scale nonexpansive grading + split hot product (`v1` lines 2065--2069):
  at each scale `m`, the discrepancy between the finite-scale graded marker size `size_m m`
  and the limiting split hot factor `W.logCard AUmodΔ` is bounded by the finite-to-limiting
  hot discrepancy `eps_hot m`, the marker-to-box error `eps_box m`, and `C_conv * d_BR m`. -/
  hgraded_scale : ∀ m : ℕ,
    |size_m m - W.logCard AUmodΔ| ≤ eps_hot m + eps_box m + C_conv * d_BR m

/-- **C97 Bridge Theorem (Lemma 5.1, v1 lines 2046--2089):**
From actual finite separated box/cluster readings with uniform bounded overlap `M_ov` and
comparable cell sizes `A_hi / B_lo ≤ C_cell`, actual `BusemannCloudInput` common-refinement
instances `(inp₁ m, inp₂ m)` fed through `lem_4_1_mixed_refine`, finite-scale marker-to-box
error `eps_box m → 0`, and nonexpansive grading to the split hot product on `H = (A_U/Δ)^∨`,
passing to the limit `m → ∞` yields `J_mod_Δ = W.hot AUmodΔ`. This directly supplies the
quotient-hotness clause of `StableKernelInput.hContainer_and_transport`. -/
theorem quotient_hot_of_separation_boxes
    (W : WireOrderSystem) (AUmodΔ : W.Obj) (J_mod_Δ : W.State AUmodΔ)
    (sep : QuotientSeparationData W AUmodΔ J_mod_Δ) :
    J_mod_Δ = W.hot AUmodΔ := by
  have hM_pos : 0 < sep.M_ov := Nat.lt_of_lt_of_le Nat.zero_lt_one sep.hM_ov
  -- Uniform O(1) upper constant for `C_conv * C_read * (√H(B|R) + √H(R|B))`.
  set K : ℝ :=
    sep.C_conv * (sep.C_read * (Real.sqrt (Real.log (sep.M_ov : ℝ)) +
      Real.sqrt (Real.log (sep.M_ov : ℝ) + Real.log sep.C_cell)))
  have hK_nonneg : 0 ≤ K := by
    apply mul_nonneg sep.hC_conv
    apply mul_nonneg sep.hC_read
    exact add_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
  -- Step 1: Invoke `lem_4_1_mixed_refine` on `(sep.inp₁ m, sep.inp₂ m)` and bound
  -- `C_conv * d_BR m ≤ K / √(r_m)` for every scale `m`.
  have hscale_bound : ∀ m : ℕ,
      |sep.size_m m - W.logCard AUmodΔ| ≤
        sep.eps_hot m + sep.eps_box m + K / Real.sqrt (sep.rScale m) := by
    intro m
    let _ : Fintype (sep.Ω m) := sep.hFinΩ m
    let _ : Nonempty (sep.Ω m) := sep.hNonΩ m
    let _ : Fintype (sep.BoxIdx m) := sep.hFinB m
    let _ : Fintype (sep.ClustIdx m) := sep.hFinC m
    let _ : DecidableEq (sep.BoxIdx m) := sep.hDecB m
    let _ : DecidableEq (sep.ClustIdx m) := sep.hDecC m
    have hboth := both_condH_bounded_of_overlap_and_cell_sizes
      (sep.boxRead m) (sep.clustRead m) hM_pos
      (sep.hAlo m) (sep.hAhi m) (sep.hBlo m) (sep.hBhi m)
      (sep.hoverlap m) (sep.hBcard m) (sep.hCcard m)
    -- Apply `lem_4_1_mixed_refine` to `(sep.inp₁ m, sep.inp₂ m)`.
    have hdiff₁ : (sep.inp₁ m).L_P - (sep.inp₁ m).L_Q =
        condH (sep.boxRead m) (sep.clustRead m) := by
      rw [sep.hinp₁_LP m, sep.hinp₁_LQ m]; rfl
    have hdiff₂ : (sep.inp₂ m).L_P - (sep.inp₂ m).L_Q =
        condH (sep.clustRead m) (sep.boxRead m) := by
      rw [sep.hinp₂_LP m, sep.hinp₂_LQ m, shannonH_prod_comm (sep.boxRead m) (sep.clustRead m)]
      rfl
    have hdist_le :
        sep.d_BR m ≤ (sep.C_read / Real.sqrt (sep.rScale m)) *
          (Real.sqrt (condH (sep.boxRead m) (sep.clustRead m)) +
           Real.sqrt (condH (sep.clustRead m) (sep.boxRead m))) := by
      have hmr := Proofs.lem_4_1_mixed_refine_proof.2 (sep.inp₁ m) (sep.inp₂ m) (sep.d_BR m)
        (by rw [sep.hinp₁_t m, sep.hinp₂_t m])
        (by rw [sep.hinp₁_LP m, sep.hinp₂_LP m])
        (by rw [hdiff₁]; exact hboth.1.1)
        (by rw [hdiff₂]; exact hboth.2.1)
        (sep.hd_BR_tri m)
      rwa [sep.hinp₁_t m, hdiff₁, hdiff₂] at hmr
    have hlog_comp : Real.log (sep.A_hi m / sep.B_lo m) ≤ Real.log sep.C_cell :=
      Real.log_le_log (div_pos (sep.hAhi m) (sep.hBlo m)) (sep.hcomp m)
    have hsqrt1 :
        Real.sqrt (condH (sep.boxRead m) (sep.clustRead m)) ≤
          Real.sqrt (Real.log (sep.M_ov : ℝ)) :=
      Real.sqrt_le_sqrt hboth.1.2
    have hsqrt2 :
        Real.sqrt (condH (sep.clustRead m) (sep.boxRead m)) ≤
          Real.sqrt (Real.log (sep.M_ov : ℝ) + Real.log sep.C_cell) :=
      Real.sqrt_le_sqrt (by linarith [hboth.2.2])
    have hnum :
        sep.C_conv * (sep.C_read * (Real.sqrt (condH (sep.boxRead m) (sep.clustRead m)) +
          Real.sqrt (condH (sep.clustRead m) (sep.boxRead m)))) ≤ K :=
      mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_left (add_le_add hsqrt1 hsqrt2) sep.hC_read) sep.hC_conv
    have hden_pos : 0 < Real.sqrt (sep.rScale m) := Real.sqrt_pos.mpr (sep.hrScale_pos m)
    have hd_BR_K : sep.C_conv * sep.d_BR m ≤ K / Real.sqrt (sep.rScale m) := by
      calc sep.C_conv * sep.d_BR m
          ≤ sep.C_conv * ((sep.C_read / Real.sqrt (sep.rScale m)) *
              (Real.sqrt (condH (sep.boxRead m) (sep.clustRead m)) +
               Real.sqrt (condH (sep.clustRead m) (sep.boxRead m)))) :=
            mul_le_mul_of_nonneg_left hdist_le sep.hC_conv
        _ = (sep.C_conv * (sep.C_read * (Real.sqrt (condH (sep.boxRead m) (sep.clustRead m)) +
              Real.sqrt (condH (sep.clustRead m) (sep.boxRead m))))) /
              Real.sqrt (sep.rScale m) := by ring
        _ ≤ K / Real.sqrt (sep.rScale m) := div_le_div_of_nonneg_right hnum hden_pos.le
    linarith [sep.hgraded_scale m]
  -- Step 2: `K / √(r_m) → 0` as `m → ∞`, so passing to the limit gives
  -- `|size(J/Δ) - logCard(A_U/Δ)| ≤ 0`, hence `size(J/Δ) = logCard(A_U/Δ)`.
  have hK_tendsto : Filter.Tendsto (fun m => K / Real.sqrt (sep.rScale m)) Filter.atTop (nhds 0) := by
    rw [Metric.tendsto_atTop]
    intro ε hε
    set R0 : ℝ := (K / ε + 1) ^ 2
    rcases sep.hrScale_tendsto R0 with ⟨m₀, hm₀⟩
    refine ⟨m₀, fun m hm => ?_⟩
    have hr_ge : R0 ≤ sep.rScale m := hm₀ m hm
    have hbase_pos : 0 < K / ε + 1 := by positivity
    have hsqrt_ge : K / ε + 1 ≤ Real.sqrt (sep.rScale m) := by
      have := Real.sqrt_le_sqrt hr_ge
      rwa [Real.sqrt_sq hbase_pos.le] at this
    have hsqrt_pos : 0 < Real.sqrt (sep.rScale m) := lt_of_lt_of_le hbase_pos hsqrt_ge
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (div_nonneg hK_nonneg hsqrt_pos.le),
        div_lt_iff₀ hsqrt_pos]
    have hmul : K / ε * ε = K := div_mul_cancel₀ K hε.ne'
    have : (K / ε + 1) * ε ≤ Real.sqrt (sep.rScale m) * ε :=
      mul_le_mul_of_nonneg_right hsqrt_ge hε.le
    linarith
  have hlhs_tendsto :
      Filter.Tendsto (fun m => |sep.size_m m - W.logCard AUmodΔ|) Filter.atTop
        (nhds |W.size J_mod_Δ - W.logCard AUmodΔ|) :=
    (sep.hsize_m_tendsto.sub tendsto_const_nhds).abs
  have hrhs_tendsto :
      Filter.Tendsto (fun m => sep.eps_hot m + sep.eps_box m + K / Real.sqrt (sep.rScale m))
        Filter.atTop (nhds 0) := by
    simpa using (sep.heps_hot_tendsto.add sep.heps_box_tendsto).add hK_tendsto
  have habs_le : |W.size J_mod_Δ - W.logCard AUmodΔ| ≤ 0 :=
    le_of_tendsto_of_tendsto hlhs_tendsto hrhs_tendsto (Filter.Eventually.of_forall hscale_bound)
  have hsize_eq : W.size J_mod_Δ = W.logCard AUmodΔ :=
    sub_eq_zero.mp (abs_nonpos_iff.mp habs_le)
  -- Step 3: Since `J_mod_Δ ≤ hot(AUmodΔ)` and `size` is strictly monotone on `≤`,
  -- equal sizes force `J_mod_Δ = hot(AUmodΔ)`.
  exact W.eq_of_le_of_size_eq (W.le_hot J_mod_Δ) (hsize_eq.trans (W.size_hot AUmodΔ).symm)

end QuotientSeparationToHot

end IntegralMTBrauer
