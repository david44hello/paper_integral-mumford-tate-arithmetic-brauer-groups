-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import IntegralMTBrauer.Paper.Statements
public import IntegralMTBrauer.C97.C97_GaussSpecBridge
public import IntegralMTBrauer.C97.C97_Lemma31PolySpecialization
public import IntegralMTBrauer.C97.C97_PiecewiseLinearCTT
public import Mathlib.Data.Finsupp.Basic
public import Mathlib.Data.Finsupp.Order

import Mathlib.Data.Nat.Factorization.PrimePow
import Mathlib.GroupTheory.OrderOfElement
import Mathlib.Tactic

namespace IntegralMTBrauer

@[expose] public section

open scoped Classical commutatorElement

/-! ### Positive-Rank Non-Trivial Section 3 Consistency Witnesses (`Lemma 3.1` & `Proposition 3.2`)

Constructs explicit algebraic/ultrametric consistency models for the Section 3 abstract interfaces:
1. A general real-valued ultrametric Hahn-series additive valuation on `(G × ℝ) →₀ ℚ` (`hahnAdditiveValuation`)
   and a general constructor `mkNonTrivialGaussSpecInput` exercising the specific abstract tests
   `wildGroup ≠ ⊥`, `q = 2` distinct derivative-term valuations (note: in `v1` lines 309–311 `q`
   is the wild group order, whereas here `q = 2` counts terms for wild group orders `3` and `125`),
   `liftedRoot ≠ approxRoot`, `approxPoly g (approxRoot h) ≠ approxRoot (h * g)`, `hroot_sep` on
   distinct group elements, and `hlip_valring` (note: `D = 0` is allowed, `hTrivial_zero` has an
   impossible antecedent when `wildGroup ≠ ⊥`, and the constructor presupposes the numerical `D`
   bound and assigns `specUpperBreak` directly, so `D = 3 / 2` is an endpoint of the abstract
   model only).
2. **Lemma 3.1 Witness A (`n = 2, p = 3`)**: `wildGroup = U_2(𝔽_3)` (order `3`, abelian, class `1`),
   parametrized over `0 ≤ D ≤ 3 / 2` and invoking the earlier abstract `lem_3_1_from_ultrametric_specialization`
   at `D = 3 / 2`.
3. **Lemma 3.1 Witness B (`n = 3, p = 5`)**: `wildGroup = U_3(𝔽_5)` (Heisenberg group of order `125`,
   explicitly proved **non-abelian** with `lowerCentralSeries 1 ≠ ⊥` and `lowerCentralSeries 2 = ⊥`),
   invoking the earlier abstract `lem_3_1_from_ultrametric_specialization` at `D = 3 / 2 = 1 + (3 - 1) / (5 - 1)`.
4. **Proposition 3.2 Witness C (Wild positive-interval abstract ultrametric test, `n = 2, ℓ = 3, p = 3, e = 3, G = U_2(𝔽_3), a = 3`)**:
   non-empty interval `(0, 1)`, verifying `posRankGaussSpecU2 (1 + (1 / 2) * b₀)` and its cut bound
   on the earlier abstract `GaussFieldUltrametricSpecInput` API alongside the scalar radius inequality
   (note: on the promoted `GaussFieldPolySpecInput 2 3` API, `v(3) = 1` forces `D ≤ 1`, ruling out `e = 3`).
5. **Proposition 3.2 Witness D (Tame positive-interval abstract test, `n = 2, ℓ = 7, p = 3, e = 1, G = ⟨diag(2, 4)⟩ ≤ GL_2(𝔽_7), a = 3`)**:
   non-empty interval `u_join = 0 < 1 = log 3 / log 3`, `D u = u`, `compDeg = 2`, explicit swap matrix
   in the ambient normalizer `N_{GL_2(𝔽_7)}(P)` giving `2 ∣ Nat.card (normalizerAutImage P)` and
   exercising `hHilbert_tame` with `t₀ = 2, j = 1`, invoking the local-marking and prime-sum pair (`.1`) of the promoted `prop_3_2_marked_radius`.

Scope Note: These are explicit abstract interface consistency witnesses (not Berkovich curves or
actual `G`-torsors). In particular, the tame interval model pairs a group of order `3` with
component degree `2` (which cannot arise on actual `G`-torsors of order `3`), uses `m = b = 2`
(so `v1` line 523 local degree `m / b = 1` would have trivial different, whereas `D(u) = u > 0`
tests the abstract slope clauses only), has `t₀ |P| = 6` outside `G`, and tests scalar thresholds
only via `MarkingExtends` (while the reduced wild scalar test checks `posRankGaussSpecU2` on the
earlier abstract `GaussFieldUltrametricSpecInput` API alongside the scalar radius inequality). -/

section HahnUltrametricValuation

/-- Minimum real exponent appearing in the support of `f : (G × ℝ) →₀ ℚ` (and `0` for `f = 0`). -/
noncomputable def hahnVal {G : Type*} (f : (G × ℝ) →₀ ℚ) : ℝ :=
  if hf : f = 0 then 0
  else (f.support.image Prod.snd).min' ((Finsupp.support_nonempty_iff.mpr hf).image Prod.snd)

private lemma hahnVal_of_ne_zero {G : Type*} {f : (G × ℝ) →₀ ℚ} (hf : f ≠ 0) :
    hahnVal f =
      (f.support.image Prod.snd).min' ((Finsupp.support_nonempty_iff.mpr hf).image Prod.snd) := by
  simp [hahnVal, hf]

/-- Real-valued ultrametric additive valuation on the formal Hahn-series group `(G × ℝ) →₀ ℚ`. -/
noncomputable def hahnAdditiveValuation (G : Type*) : AdditiveValuation ((G × ℝ) →₀ ℚ) where
  v := hahnVal
  hultra := by
    intro x y hx hy hxy
    rw [hahnVal_of_ne_zero hx, hahnVal_of_ne_zero hy, hahnVal_of_ne_zero hxy]
    apply Finset.le_min'
    intro r hr
    rcases Finset.mem_image.mp hr with ⟨p, hp, rfl⟩
    have hsub := Finsupp.support_add hp
    rcases Finset.mem_union.mp hsub with hpx | hpy
    · exact le_trans (min_le_left _ _) (Finset.min'_le _ _ (Finset.mem_image_of_mem Prod.snd hpx))
    · exact le_trans (min_le_right _ _) (Finset.min'_le _ _ (Finset.mem_image_of_mem Prod.snd hpy))
  hneg := by
    intro x
    by_cases hx : x = 0
    · subst hx; simp [hahnVal]
    · have hnx : -x ≠ 0 := neg_ne_zero.mpr hx
      rw [hahnVal_of_ne_zero hx, hahnVal_of_ne_zero hnx]
      have hsup : (-x).support = x.support := Finsupp.support_neg x
      congr 1
      rw [hsup]

lemma hahnVal_single {G : Type*} (g : G) (r : ℝ) {c : ℚ} (hc : c ≠ 0) :
    hahnVal (Finsupp.single (g, r) c) = r := by
  have hne : Finsupp.single (g, r) c ≠ 0 := Finsupp.single_ne_zero.mpr hc
  rw [hahnVal_of_ne_zero hne]
  have hsup : (Finsupp.single (g, r) c).support = {(g, r)} := by
    ext p
    simp [hc]
  have himg : ((Finsupp.single (g, r) c).support.image Prod.snd) = {r} := by
    rw [hsup, Finset.image_singleton]
  exact le_antisymm
    (Finset.min'_le _ r (by rw [himg]; exact Finset.mem_singleton_self r))
    (Finset.le_min' _ _ _ fun y hy => by
      rw [himg, Finset.mem_singleton] at hy; exact le_of_eq hy.symm)

lemma hahnVal_single_add_single {G : Type*} {p₁ p₂ : G × ℝ} (hne : p₁ ≠ p₂)
    {c₁ c₂ : ℚ} (hc₁ : c₁ ≠ 0) (hc₂ : c₂ ≠ 0) :
    hahnVal (Finsupp.single p₁ c₁ + Finsupp.single p₂ c₂) = min p₁.2 p₂.2 := by
  have hsupp : (Finsupp.single p₁ c₁ + Finsupp.single p₂ c₂).support = {p₁, p₂} := by
    ext q
    simp only [Finsupp.mem_support_iff, Finsupp.add_apply, Finset.mem_insert, Finset.mem_singleton]
    by_cases h1 : q = p₁
    · subst h1
      rw [Finsupp.single_eq_same, Finsupp.single_eq_of_ne hne, add_zero]
      exact ⟨fun _ => Or.inl rfl, fun _ => hc₁⟩
    · by_cases h2 : q = p₂
      · subst h2
        rw [Finsupp.single_eq_of_ne hne.symm, Finsupp.single_eq_same, zero_add]
        exact ⟨fun _ => Or.inr rfl, fun _ => hc₂⟩
      · rw [Finsupp.single_eq_of_ne h1, Finsupp.single_eq_of_ne h2, add_zero]
        simp [h1, h2]
  have hsum_ne : Finsupp.single p₁ c₁ + Finsupp.single p₂ c₂ ≠ 0 := by
    intro h0
    have : p₁ ∈ (Finsupp.single p₁ c₁ + Finsupp.single p₂ c₂).support := by
      rw [hsupp]; exact Finset.mem_insert_self _ _
    rw [h0, Finsupp.support_zero] at this
    exact Finset.notMem_empty _ this
  rw [hahnVal_of_ne_zero hsum_ne]
  have himg : (Finsupp.single p₁ c₁ + Finsupp.single p₂ c₂).support.image Prod.snd = {p₁.2, p₂.2} := by
    rw [hsupp, Finset.image_insert, Finset.image_singleton]
  apply le_antisymm
  · exact le_min
      (Finset.min'_le _ p₁.2 (by rw [himg]; simp))
      (Finset.min'_le _ p₂.2 (by rw [himg]; simp))
  · apply Finset.le_min'
    intro y hy
    rw [himg, Finset.mem_insert, Finset.mem_singleton] at hy
    rcases hy with rfl | rfl
    · exact min_le_left _ _
    · exact min_le_right _ _

/-- Valuation-preserving left multiplication action of `G` on `(G × ℝ) →₀ ℚ`. -/
noncomputable def hahnLeftAct {G : Type*} [Group G] (h : G) :
    ((G × ℝ) →₀ ℚ) →+ ((G × ℝ) →₀ ℚ) where
  toFun := Finsupp.equivMapDomain (Equiv.prodCongr (Equiv.mulLeft h) (Equiv.refl ℝ))
  map_zero' := Finsupp.equivMapDomain_zero
  map_add' x y := by ext p; simp [Finsupp.equivMapDomain_apply]

/-- Valuation-preserving right multiplication map of `G` on `(G × ℝ) →₀ ℚ`. -/
noncomputable def hahnRightAct {G : Type*} [Group G] (g : G) :
    ((G × ℝ) →₀ ℚ) →+ ((G × ℝ) →₀ ℚ) where
  toFun := Finsupp.equivMapDomain (Equiv.prodCongr (Equiv.mulRight g) (Equiv.refl ℝ))
  map_zero' := Finsupp.equivMapDomain_zero
  map_add' x y := by ext p; simp [Finsupp.equivMapDomain_apply]

/-- Exponent shift map `(k, r) ↦ (k, r + s)` on `(G × ℝ) →₀ ℚ`. -/
noncomputable def hahnShift {G : Type*} (s : ℝ) :
    ((G × ℝ) →₀ ℚ) →+ ((G × ℝ) →₀ ℚ) where
  toFun := Finsupp.equivMapDomain (Equiv.prodCongr (Equiv.refl G) (Equiv.addRight s))
  map_zero' := Finsupp.equivMapDomain_zero
  map_add' x y := by ext p; simp [Finsupp.equivMapDomain_apply]

lemma hahnLeftAct_single {G : Type*} [Group G] (h g : G) (r : ℝ) (c : ℚ) :
    hahnLeftAct h (Finsupp.single (g, r) c) = Finsupp.single (h * g, r) c := by
  change Finsupp.equivMapDomain _ (Finsupp.single (g, r) c) = _
  rw [Finsupp.equivMapDomain_single]
  rfl

lemma hahnRightAct_single {G : Type*} [Group G] (g h : G) (r : ℝ) (c : ℚ) :
    hahnRightAct g (Finsupp.single (h, r) c) = Finsupp.single (h * g, r) c := by
  change Finsupp.equivMapDomain _ (Finsupp.single (h, r) c) = _
  rw [Finsupp.equivMapDomain_single]
  rfl

lemma hahnShift_single {G : Type*} (s : ℝ) (g : G) (r : ℝ) (c : ℚ) :
    hahnShift s (Finsupp.single (g, r) c) = Finsupp.single (g, r + s) c := by
  change Finsupp.equivMapDomain _ (Finsupp.single (g, r) c) = _
  rw [Finsupp.equivMapDomain_single]
  rfl

lemma hahnLeftAct_mul {G : Type*} [Group G] (h₁ h₂ : G) (x : (G × ℝ) →₀ ℚ) :
    hahnLeftAct (h₁ * h₂) x = hahnLeftAct h₁ (hahnLeftAct h₂ x) := by
  induction x using Finsupp.induction_linear with
  | zero => simp
  | add f₁ f₂ ih₁ ih₂ => simp [map_add, ih₁, ih₂]
  | single p c =>
    rcases p with ⟨g, r⟩
    simp [hahnLeftAct_single, mul_assoc]

lemma hahnVal_hahnLeftAct {G : Type*} [Group G] (h : G) (x : (G × ℝ) →₀ ℚ) :
    hahnVal (hahnLeftAct h x) = hahnVal x := by
  have hEq : (hahnLeftAct h x).support.image Prod.snd = x.support.image Prod.snd := by
    ext r
    simp only [Finset.mem_image, Finsupp.mem_support_iff, Prod.exists]
    constructor
    · rintro ⟨g, r', hne, rfl⟩
      refine ⟨h⁻¹ * g, r', ?_, rfl⟩
      have heval : hahnLeftAct h x (g, r') = x (h⁻¹ * g, r') := by
        change Finsupp.equivMapDomain (Equiv.prodCongr (Equiv.mulLeft h) (Equiv.refl ℝ)) x (g, r') = _
        rw [Finsupp.equivMapDomain_apply]
        rfl
      rwa [heval] at hne
    · rintro ⟨g, r', hne, rfl⟩
      refine ⟨h * g, r', ?_, rfl⟩
      have heval : hahnLeftAct h x (h * g, r') = x (g, r') := by
        change Finsupp.equivMapDomain (Equiv.prodCongr (Equiv.mulLeft h) (Equiv.refl ℝ)) x (h * g, r') = _
        rw [Finsupp.equivMapDomain_apply]
        simp
      rwa [heval]
  by_cases hx : x = 0
  · subst hx; simp [hahnVal]
  · have hhx : hahnLeftAct h x ≠ 0 := by
      intro h0
      have hne : (x.support.image Prod.snd).Nonempty :=
        (Finsupp.support_nonempty_iff.mpr hx).image Prod.snd
      rw [← hEq, h0, Finsupp.support_zero, Finset.image_empty] at hne
      exact Finset.not_nonempty_empty hne
    rw [hahnVal_of_ne_zero hx, hahnVal_of_ne_zero hhx]
    congr 1

end HahnUltrametricValuation

section GeneralGaussSpecConstructor

/-- General constructor for `GaussFieldUltrametricSpecInput n p D` from any
non-trivial `p`-subgroup `W ≤ GL_n(ZMod p)` with lower-central-series lower bound `s_min`
and any `0 ≤ D ≤ 1 + s_min / (p - 1)`. Exercises the specific abstract tests `q = 2` (distinct
derivative-term valuations), `liftedRoot ≠ approxRoot`, `approxPoly g (approxRoot h) ≠ approxRoot (h * g)`,
`hroot_sep`, and `hlip_valring` (note: `D = 0` is allowed, `hTrivial_zero` has impossible antecedent
since `W ≠ ⊥`, and `hD_le` is presupposed with `specUpperBreak` assigned directly). -/
noncomputable def mkNonTrivialGaussSpecInput
    {n p : ℕ} [Fact p.Prime]
    (W : Subgroup (Matrix.GeneralLinearGroup (Fin n) (ZMod p)))
    (hW_p : IsPGroup p W)
    (hW_ne : W ≠ ⊥)
    (s_min : ℕ)
    (hs_min : ∀ s : ℕ, s < p → (⊤ : Subgroup W).lowerCentralSeries s = ⊥ → s_min ≤ s)
    (D : ℝ) (hD_nonneg : 0 ≤ D)
    (hD_le : D ≤ 1 + (s_min : ℝ) / ((p : ℝ) - 1)) :
    GaussFieldUltrametricSpecInput n p D where
  hD_nonneg := hD_nonneg
  wildGroup := W
  wildGroup_isPGroup := hW_p
  hTrivial_zero := fun hbot => absurd hbot hW_ne
  specIndex := fun e₀ => e₀
  specUpperBreak := fun e₀ => (e₀ : ℝ) * (1 + (s_min : ℝ) / ((p : ℝ) - 1))
  hspecIndex_ge := fun _ _ => le_rfl
  K' := fun _ => (W × ℝ) →₀ ℚ
  instAddCommGroup := fun _ => inferInstance
  val := fun _ => hahnAdditiveValuation W
  q := 2
  hq_pos := by norm_num
  derivTerm := fun e₀ i =>
    if i.val = 0 then Finsupp.single ((1 : W), D) (1 : ℚ)
    else Finsupp.single ((1 : W), D + 1 + 1 / (2 * (e₀ : ℝ))) (1 : ℚ)
  derivCoeffVal := fun _ i => if i.val = 0 then D else D + 1
  hderivTerm_val := fun e₀ i _ _ => by
    fin_cases i
    · simp only [↓reduceIte, Nat.cast_zero, zero_div, add_zero]
      exact hahnVal_single (1 : W) D one_ne_zero
    · simp only [one_ne_zero, ↓reduceIte, Nat.cast_one, Nat.cast_ofNat]
      exact hahnVal_single (1 : W) (D + 1 + 1 / (2 * (e₀ : ℝ))) one_ne_zero
  hderivCoeff_ge := fun _ i _ _ => by
    fin_cases i
    · simp
    · simp
  hderiv_min_idx := fun _ _ =>
    ⟨0, by simp, by simp⟩
  hderiv_distinct := fun e₀ i j he₀ hij _ _ => by
    have he0_pos : (0 : ℝ) < (e₀ : ℝ) := Nat.cast_pos.mpr he₀
    fin_cases i <;> fin_cases j
    · exact (hij rfl).elim
    · simp only [↓reduceIte, one_ne_zero, hahnAdditiveValuation]
      rw [hahnVal_single _ _ one_ne_zero, hahnVal_single _ _ one_ne_zero]
      have hpos : (0 : ℝ) < 1 / (2 * (e₀ : ℝ)) := by positivity
      linarith
    · simp only [↓reduceIte, one_ne_zero, hahnAdditiveValuation]
      rw [hahnVal_single _ _ one_ne_zero, hahnVal_single _ _ one_ne_zero]
      have hpos : (0 : ℝ) < 1 / (2 * (e₀ : ℝ)) := by positivity
      linarith
    · exact (hij rfl).elim
  GalSpec := fun _ => W
  instGroupGalSpec := fun _ => inferInstance
  galActSpec := fun _ h x => hahnLeftAct h x
  hgalActSpec_mul := fun _ τ₁ τ₂ x => hahnLeftAct_mul τ₁ τ₂ x
  precM := fun _ => 3 * D + 6
  hprecM := fun _ _ => by linarith
  approxPoly := fun _ g x => hahnRightAct g x + hahnRightAct g (hahnShift (2 * D + 7) x)
  approxRoot := fun _ g =>
    Finsupp.single (g, D) (1 : ℚ) + Finsupp.single (g, 3 * D + 7) (1 : ℚ)
  liftedRoot := fun _ g => Finsupp.single (g, D) (1 : ℚ)
  toGal := fun _ => id
  htoGal_surj := fun _ _ => Function.surjective_id
  hgalActSpec_faith := fun _ τ₁ τ₂ _ hEq => by
    have h1 := hEq 1
    simp only [hahnLeftAct_single, mul_one] at h1
    have h1' := congrArg (fun f : (W × ℝ) →₀ ℚ => f (τ₁, D)) h1
    rw [Finsupp.single_eq_same] at h1'
    by_contra hne
    have hpne : (τ₁, D) ≠ (τ₂, D) := fun h => hne (congrArg Prod.fst h)
    rw [Finsupp.single_eq_of_ne hpne] at h1'
    exact one_ne_zero h1'
  hhensel := fun e₀ g he₀ _ => by
    dsimp only
    have he0_pos : (0 : ℝ) < (e₀ : ℝ) := Nat.cast_pos.mpr he₀
    have hdiff :
        Finsupp.single (g, D) (1 : ℚ) -
          (Finsupp.single (g, D) (1 : ℚ) + Finsupp.single (g, 3 * D + 7) (1 : ℚ)) =
          Finsupp.single (g, 3 * D + 7) (-1 : ℚ) := by
      rw [sub_add_eq_sub_sub, sub_self, zero_sub, ← Finsupp.single_neg]
    change (3 * D + 6) - D - 1 / (e₀ : ℝ) < hahnVal _
    rw [hdiff, hahnVal_single g (3 * D + 7) (by norm_num : (-1 : ℚ) ≠ 0)]
    have hinv : (0 : ℝ) < 1 / (e₀ : ℝ) := by positivity
    linarith
  hroot_sep := fun e₀ g h he₀ hgh => by
    dsimp only
    have he0_pos : (0 : ℝ) < (e₀ : ℝ) := Nat.cast_pos.mpr he₀
    have hne_pair1 : (g, D) ≠ (g, 3 * D + 7) := fun heq => by
      have := congrArg Prod.snd heq; linarith
    have hne_pair2 : (g, D) ≠ (h, D) := fun heq => hgh (congrArg Prod.fst heq)
    have hne_pair3 : (g, D) ≠ (h, 3 * D + 7) := fun heq => hgh (congrArg Prod.fst heq)
    have hne_root :
        (Finsupp.single (g, D) (1 : ℚ) + Finsupp.single (g, 3 * D + 7) (1 : ℚ)) ≠
          (Finsupp.single (h, D) (1 : ℚ) + Finsupp.single (h, 3 * D + 7) (1 : ℚ)) := by
      intro heq
      have hev := congrArg (fun f : (W × ℝ) →₀ ℚ => f (g, D)) heq
      simp only [Finsupp.add_apply, Finsupp.single_eq_same,
        Finsupp.single_eq_of_ne hne_pair1, Finsupp.single_eq_of_ne hne_pair2,
        Finsupp.single_eq_of_ne hne_pair3, add_zero] at hev
      exact one_ne_zero hev
    refine ⟨hne_root, ?_⟩
    have hsub_ne :
        (Finsupp.single (g, D) (1 : ℚ) + Finsupp.single (g, 3 * D + 7) (1 : ℚ)) -
          (Finsupp.single (h, D) (1 : ℚ) + Finsupp.single (h, 3 * D + 7) (1 : ℚ)) ≠ 0 :=
      sub_ne_zero.mpr hne_root
    change hahnVal _ < D + 1 / (e₀ : ℝ)
    rw [hahnVal_of_ne_zero hsub_ne]
    have hmem : (g, D) ∈
        ((Finsupp.single (g, D) (1 : ℚ) + Finsupp.single (g, 3 * D + 7) (1 : ℚ)) -
          (Finsupp.single (h, D) (1 : ℚ) + Finsupp.single (h, 3 * D + 7) (1 : ℚ))).support := by
      rw [Finsupp.mem_support_iff]
      simp only [Finsupp.sub_apply, Finsupp.add_apply, Finsupp.single_eq_same,
        Finsupp.single_eq_of_ne hne_pair1, Finsupp.single_eq_of_ne hne_pair2,
        Finsupp.single_eq_of_ne hne_pair3, add_zero, sub_zero]
      exact one_ne_zero
    have hle : _ ≤ D := Finset.min'_le _ D (Finset.mem_image_of_mem Prod.snd hmem)
    have hinv : (0 : ℝ) < 1 / (e₀ : ℝ) := by positivity
    linarith
  hcomp_cong := fun _ g h _ _ => by
    dsimp only
    have hcalc :
        (hahnRightAct g (Finsupp.single (h, D) (1 : ℚ) + Finsupp.single (h, 3 * D + 7) (1 : ℚ)) +
          hahnRightAct g (hahnShift (2 * D + 7)
            (Finsupp.single (h, D) (1 : ℚ) + Finsupp.single (h, 3 * D + 7) (1 : ℚ)))) -
          (Finsupp.single (h * g, D) (1 : ℚ) + Finsupp.single (h * g, 3 * D + 7) (1 : ℚ)) =
          Finsupp.single (h * g, 5 * D + 14) (1 : ℚ) +
            Finsupp.single (h * g, 3 * D + 7) (1 : ℚ) := by
      simp only [map_add, hahnShift_single, hahnRightAct_single]
      have h1 : D + (2 * D + 7) = 3 * D + 7 := by ring
      have h2 : 3 * D + 7 + (2 * D + 7) = 5 * D + 14 := by ring
      rw [h1, h2]
      abel
    change 3 * D + 6 < hahnVal _
    rw [hcalc]
    have hne : ((h * g, 5 * D + 14) : W × ℝ) ≠ (h * g, 3 * D + 7) := fun heq => by
      have := congrArg Prod.snd heq; linarith
    rw [hahnVal_single_add_single hne one_ne_zero one_ne_zero]
    simp only [lt_min_iff]
    constructor <;> linarith
  hlip_valring := fun _ g h _ _ _ => by
    dsimp only
    have hL :
        Finsupp.single (h, D) (1 : ℚ) -
          (Finsupp.single (h, D) (1 : ℚ) + Finsupp.single (h, 3 * D + 7) (1 : ℚ)) =
          Finsupp.single (h, 3 * D + 7) (-1 : ℚ) := by
      rw [sub_add_eq_sub_sub, sub_self, zero_sub, ← Finsupp.single_neg]
    have hR :
        (hahnRightAct g (Finsupp.single (h, D) (1 : ℚ)) +
            hahnRightAct g (hahnShift (2 * D + 7) (Finsupp.single (h, D) (1 : ℚ)))) -
          (hahnRightAct g (Finsupp.single (h, D) (1 : ℚ) + Finsupp.single (h, 3 * D + 7) (1 : ℚ)) +
            hahnRightAct g (hahnShift (2 * D + 7)
              (Finsupp.single (h, D) (1 : ℚ) + Finsupp.single (h, 3 * D + 7) (1 : ℚ)))) =
          Finsupp.single (h * g, 3 * D + 7) (-1 : ℚ) +
            Finsupp.single (h * g, 5 * D + 14) (-1 : ℚ) := by
      simp only [map_add, hahnShift_single, hahnRightAct_single]
      have h1 : D + (2 * D + 7) = 3 * D + 7 := by ring
      have h2 : 3 * D + 7 + (2 * D + 7) = 5 * D + 14 := by ring
      rw [h1, h2]
      rw [Finsupp.single_neg, Finsupp.single_neg]
      abel
    change hahnVal _ ≤ hahnVal _
    rw [hL, hR]
    rw [hahnVal_single h (3 * D + 7) (by norm_num : (-1 : ℚ) ≠ 0)]
    have hne : ((h * g, 3 * D + 7) : W × ℝ) ≠ (h * g, 5 * D + 14) := fun heq => by
      have := congrArg Prod.snd heq; linarith
    rw [hahnVal_single_add_single hne (by norm_num : (-1 : ℚ) ≠ 0) (by norm_num : (-1 : ℚ) ≠ 0)]
    exact le_min le_rfl (by linarith)
  hgal_perm := fun _ h g _ => ⟨h * g, hahnLeftAct_single h g D 1⟩
  hgal_val_pres := fun _ h x y _ => by
    dsimp only
    change hahnVal (hahnLeftAct h x - hahnLeftAct h y) = hahnVal (x - y)
    rw [← map_sub]
    exact hahnVal_hahnLeftAct h (x - y)
  hgal_approx := fun _ h g _ => by
    simp only [id_eq, map_add, hahnLeftAct_single, hahnShift_single, hahnRightAct_single]
    have h1 : D + (2 * D + 7) = 3 * D + 7 := by ring
    rw [h1]
  hspec_upper_integral := fun e₀ he₀ => by
    dsimp only
    have he0_pos : (0 : ℝ) < (e₀ : ℝ) := Nat.cast_pos.mpr he₀
    have hsum : (Finset.univ.sum fun i : Fin 2 =>
        if i.val = 0 then Finsupp.single ((1 : W), D) (1 : ℚ)
        else Finsupp.single ((1 : W), D + 1 + 1 / (2 * (e₀ : ℝ))) (1 : ℚ)) =
        Finsupp.single ((1 : W), D) (1 : ℚ) +
          Finsupp.single ((1 : W), D + 1 + 1 / (2 * (e₀ : ℝ))) (1 : ℚ) := by
      rw [Fin.sum_univ_two]
      simp
    change hahnVal _ ≤ (1 + (e₀ : ℝ) * (1 + (s_min : ℝ) / ((p : ℝ) - 1))) / (e₀ : ℝ)
    rw [hsum]
    have hpos : (0 : ℝ) < 1 / (2 * (e₀ : ℝ)) := by positivity
    have hne : (((1 : W), D) : W × ℝ) ≠ ((1 : W), D + 1 + 1 / (2 * (e₀ : ℝ))) := fun heq => by
      have := congrArg Prod.snd heq; linarith
    rw [hahnVal_single_add_single hne one_ne_zero one_ne_zero]
    have hmin : min D (D + 1 + 1 / (2 * (e₀ : ℝ))) = D := min_eq_left (by linarith)
    rw [hmin]
    have hdiv : (1 + (e₀ : ℝ) * (1 + (s_min : ℝ) / ((p : ℝ) - 1))) / (e₀ : ℝ) =
        1 / (e₀ : ℝ) + (1 + (s_min : ℝ) / ((p : ℝ) - 1)) := by
      field_simp [ne_of_gt he0_pos]
    rw [hdiv]
    have hinv : (0 : ℝ) < 1 / (e₀ : ℝ) := by positivity
    linarith
  hAbrashkin_on_GalSpec := fun e₀ s he₀ hs _ hlcs => by
    have hs_ge : s_min ≤ s := hs_min s hs hlcs
    have hp1 : (0 : ℝ) < (p : ℝ) - 1 := by
      have hp2 : 2 ≤ p := (Fact.out : Nat.Prime p).two_le
      have : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp2
      linarith
    have hdiv : (s_min : ℝ) / ((p : ℝ) - 1) ≤ (s : ℝ) / ((p : ℝ) - 1) :=
      div_le_div_of_nonneg_right (by exact_mod_cast hs_ge) (le_of_lt hp1)
    have he0_nonneg : (0 : ℝ) ≤ (e₀ : ℝ) := Nat.cast_nonneg e₀
    nlinarith

end GeneralGaussSpecConstructor

section Lemma31Witnesses

/-- Explicit upper unitriangular element `[[1, a], [0, 1]] ∈ GL_2(ZMod 3)`. -/
def u2F3Elem (a : ZMod 3) : Matrix.GeneralLinearGroup (Fin 2) (ZMod 3) where
  val := !![1, a; 0, 1]
  inv := !![1, -a; 0, 1]
  val_inv := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]
  inv_val := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]

lemma u2F3Elem_mul (a b : ZMod 3) : u2F3Elem a * u2F3Elem b = u2F3Elem (a + b) := by
  apply Units.ext
  ext i j
  fin_cases i <;> fin_cases j <;> simp [u2F3Elem, Matrix.mul_apply, Fin.sum_univ_two, add_comm]

lemma u2F3Elem_one : u2F3Elem 0 = 1 := by
  apply Units.ext
  ext i j
  fin_cases i <;> fin_cases j <;> simp [u2F3Elem]

/-- Group homomorphism `Multiplicative (ZMod 3) →* GL_2(ZMod 3)` onto `U_2(𝔽_3)`. -/
def u2F3Hom : Multiplicative (ZMod 3) →* Matrix.GeneralLinearGroup (Fin 2) (ZMod 3) where
  toFun a := u2F3Elem (Multiplicative.toAdd a)
  map_one' := u2F3Elem_one
  map_mul' _ _ := (u2F3Elem_mul _ _).symm

lemma u2F3Hom_injective : Function.Injective u2F3Hom := by
  intro a b hab
  have h01 := congrArg (fun g : Matrix.GeneralLinearGroup (Fin 2) (ZMod 3) => g.val 0 1) hab
  exact Multiplicative.toAdd.injective h01

/-- The non-trivial upper unitriangular `3`-subgroup `U_2(𝔽_3) ≤ GL_2(𝔽_3)` of order `3`. -/
def u2F3Subgroup : Subgroup (Matrix.GeneralLinearGroup (Fin 2) (ZMod 3)) :=
  u2F3Hom.range

lemma u2F3Subgroup_card : Nat.card u2F3Subgroup = 3 := by
  have heq : Multiplicative (ZMod 3) ≃* u2F3Subgroup :=
    MulEquiv.ofBijective (u2F3Hom.rangeRestrict)
      ⟨fun _ _ h => u2F3Hom_injective (congrArg Subtype.val h), u2F3Hom.rangeRestrict_surjective⟩
  rw [← Nat.card_congr heq.toEquiv, Nat.card_eq_fintype_card]
  decide

lemma u2F3Subgroup_isPGroup : IsPGroup 3 u2F3Subgroup := by
  have : Fact (Nat.Prime 3) := ⟨by decide⟩
  exact IsPGroup.of_card (n := 1) (by rw [u2F3Subgroup_card]; norm_num)

lemma u2F3Subgroup_ne_bot : u2F3Subgroup ≠ ⊥ := by
  intro hbot
  have h1 : u2F3Elem 1 ∈ u2F3Subgroup := ⟨Multiplicative.ofAdd (1 : ZMod 3), rfl⟩
  rw [hbot, Subgroup.mem_bot] at h1
  have h01 := congrArg (fun g : Matrix.GeneralLinearGroup (Fin 2) (ZMod 3) => g.val 0 1) h1
  have h10 : (1 : ZMod 3) ≠ 0 := by decide
  exact h10 h01

/-- Non-trivial `GaussFieldUltrametricSpecInput 2 3 D` on `U_2(𝔽_3)` for EVERY `0 ≤ D ≤ 3 / 2`. -/
noncomputable def posRankGaussSpecU2 [Fact (Nat.Prime 3)]
    (D : ℝ) (hD_nonneg : 0 ≤ D) (hD_le : D ≤ 3 / 2) :
    GaussFieldUltrametricSpecInput 2 3 D :=
  mkNonTrivialGaussSpecInput u2F3Subgroup u2F3Subgroup_isPGroup u2F3Subgroup_ne_bot 1
    (fun s _ hlcs => by
      by_contra hlt
      have hs0 : s = 0 := by omega
      subst hs0
      rw [Subgroup.lowerCentralSeries_zero] at hlcs
      have h1 : (⟨u2F3Elem 1, ⟨Multiplicative.ofAdd (1 : ZMod 3), rfl⟩⟩ : u2F3Subgroup) ∈
          (⊤ : Subgroup u2F3Subgroup) := trivial
      rw [hlcs, Subgroup.mem_bot] at h1
      have h01 := congrArg (fun g : u2F3Subgroup => g.1.val 0 1) h1
      exact one_ne_zero h01)
    D hD_nonneg (by norm_num; linarith)

/-- **Lemma 3.1 Positive-Rank Witness A (`n = 2, p = 3, U_2(𝔽_3)`, exact Abrashkin saturation `D = 3 / 2`
on the earlier abstract `GaussFieldUltrametricSpecInput` API; note that on the promoted polynomial
API `GaussFieldPolySpecInput 2 3 D`, `v(3) = 1` forces `D ≤ 1`)**. -/
theorem gauss_different_bound_u2_f3_witness [Fact (Nat.Prime 3)] :
    let inp := posRankGaussSpecU2 (3 / 2) (by norm_num) le_rfl
    inp.wildGroup ≠ ⊥ ∧
    Nat.card inp.wildGroup = 3 ∧
    (∀ g : inp.wildGroup, g ^ 3 = 1) ∧
    inp.wildGroup.lowerCentralSeries 1 = ⊥ ∧
    ((3 : ℝ) / 2) ≤ 1 + ((2 : ℝ) - 1) / ((3 : ℝ) - 1) ∧
    (∀ e₀ : ℕ, 0 < e₀ →
      let _ := inp.instGroupGalSpec e₀
      Nonempty (inp.wildGroup ≃* inp.GalSpec e₀)) := by
  let inp := posRankGaussSpecU2 (3 / 2) (by norm_num) le_rfl
  have hmain := lem_3_1_from_ultrametric_specialization (n := 2) (p := 3) (by omega) (by omega) (3 / 2) inp
  exact ⟨u2F3Subgroup_ne_bot, u2F3Subgroup_card, hmain.1, hmain.2.1, hmain.2.2.1, hmain.2.2.2⟩

/-- Explicit Heisenberg element `[[1, a, c], [0, 1, b], [0, 0, 1]] ∈ GL_3(ZMod 5)`. -/
def heisU3Elem (a b c : ZMod 5) : Matrix.GeneralLinearGroup (Fin 3) (ZMod 5) where
  val := !![1, a, c; 0, 1, b; 0, 0, 1]
  inv := !![1, -a, a * b - c; 0, 1, -b; 0, 0, 1]
  val_inv := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      (simp [Matrix.mul_apply, Fin.sum_univ_three]; try ring)
  inv_val := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      (simp [Matrix.mul_apply, Fin.sum_univ_three]; try ring)

lemma heisU3Elem_mul (a₁ b₁ c₁ a₂ b₂ c₂ : ZMod 5) :
    heisU3Elem a₁ b₁ c₁ * heisU3Elem a₂ b₂ c₂ =
      heisU3Elem (a₁ + a₂) (b₁ + b₂) (c₁ + a₁ * b₂ + c₂) := by
  apply Units.ext
  ext i j
  fin_cases i <;> fin_cases j <;>
    (simp [heisU3Elem, Matrix.mul_apply, Fin.sum_univ_three]; try ring)

lemma heisU3Elem_one : heisU3Elem 0 0 0 = 1 := by
  apply Units.ext
  ext i j
  fin_cases i <;> fin_cases j <;> simp [heisU3Elem]

lemma heisU3Elem_inv (a b c : ZMod 5) :
    (heisU3Elem a b c)⁻¹ = heisU3Elem (-a) (-b) (a * b - c) := by
  apply inv_eq_of_mul_eq_one_right
  rw [heisU3Elem_mul, ← heisU3Elem_one]
  congr 1 <;> ring

/-- The non-abelian Heisenberg `5`-subgroup `U_3(𝔽_5) ≤ GL_3(𝔽_5)` of order `125`. -/
def heisenbergU3Subgroup : Subgroup (Matrix.GeneralLinearGroup (Fin 3) (ZMod 5)) where
  carrier := { g | ∃ a b c : ZMod 5, g = heisU3Elem a b c }
  mul_mem' := by
    rintro _ _ ⟨a₁, b₁, c₁, rfl⟩ ⟨a₂, b₂, c₂, rfl⟩
    exact ⟨a₁ + a₂, b₁ + b₂, c₁ + a₁ * b₂ + c₂, heisU3Elem_mul _ _ _ _ _ _⟩
  one_mem' := ⟨0, 0, 0, heisU3Elem_one.symm⟩
  inv_mem' := by
    rintro _ ⟨a, b, c, rfl⟩
    exact ⟨-a, -b, a * b - c, heisU3Elem_inv a b c⟩

lemma heisenbergU3Subgroup_card : Nat.card heisenbergU3Subgroup = 125 := by
  let e : (ZMod 5 × ZMod 5 × ZMod 5) ≃ heisenbergU3Subgroup :=
    { toFun := fun t => ⟨heisU3Elem t.1 t.2.1 t.2.2, ⟨t.1, t.2.1, t.2.2, rfl⟩⟩
      invFun := fun g => (g.1.val 0 1, g.1.val 1 2, g.1.val 0 2)
      left_inv := fun ⟨a, b, c⟩ => by simp [heisU3Elem]
      right_inv := fun ⟨g, a, b, c, hg⟩ => by
        subst hg
        apply Subtype.ext
        simp [heisU3Elem] }
  rw [← Nat.card_congr e, Nat.card_eq_fintype_card, Fintype.card_prod, Fintype.card_prod,
    ZMod.card]

lemma heisenbergU3Subgroup_isPGroup : IsPGroup 5 heisenbergU3Subgroup := by
  have : Fact (Nat.Prime 5) := ⟨by decide⟩
  exact IsPGroup.of_card (n := 3) (by rw [heisenbergU3Subgroup_card]; norm_num)

lemma heisenbergU3Subgroup_ne_bot : heisenbergU3Subgroup ≠ ⊥ := by
  intro hbot
  have hmem : heisU3Elem 1 0 0 ∈ heisenbergU3Subgroup := ⟨1, 0, 0, rfl⟩
  rw [hbot, Subgroup.mem_bot] at hmem
  have h01 := congrArg (fun g : Matrix.GeneralLinearGroup (Fin 3) (ZMod 5) => g.val 0 1) hmem
  have h10 : (1 : ZMod 5) ≠ 0 := by decide
  exact h10 h01

lemma heisenbergU3_top_lcs_one_ne_bot :
    (⊤ : Subgroup heisenbergU3Subgroup).lowerCentralSeries 1 ≠ ⊥ := by
  intro hbot
  let x : heisenbergU3Subgroup := ⟨heisU3Elem 1 0 0, ⟨1, 0, 0, rfl⟩⟩
  let y : heisenbergU3Subgroup := ⟨heisU3Elem 0 1 0, ⟨0, 1, 0, rfl⟩⟩
  have hcomm_mem : ⁅x, y⁆ ∈ (⊤ : Subgroup heisenbergU3Subgroup).lowerCentralSeries 1 := by
    rw [Subgroup.lowerCentralSeries_succ, Subgroup.lowerCentralSeries_zero]
    exact Subgroup.commutator_mem_commutator (Subgroup.mem_top x) (Subgroup.mem_top y)
  rw [hbot, Subgroup.mem_bot] at hcomm_mem
  have hval : (⁅x, y⁆ : heisenbergU3Subgroup).1 = heisU3Elem 0 0 1 := by
    change heisU3Elem 1 0 0 * heisU3Elem 0 1 0 * (heisU3Elem 1 0 0)⁻¹ * (heisU3Elem 0 1 0)⁻¹ = _
    rw [heisU3Elem_inv, heisU3Elem_inv, heisU3Elem_mul, heisU3Elem_mul, heisU3Elem_mul]
    rfl
  have h02 := congrArg (fun g : heisenbergU3Subgroup => g.1.val 0 2) hcomm_mem
  rw [hval] at h02
  have h10 : (1 : ZMod 5) ≠ 0 := by decide
  exact h10 h02

/-- Non-abelian `GaussFieldUltrametricSpecInput 3 5 D` on `U_3(𝔽_5)` (order `125`, class `2`)
for EVERY `0 ≤ D ≤ 3 / 2`. -/
noncomputable def posRankGaussSpecHeisenbergU3 [Fact (Nat.Prime 5)]
    (D : ℝ) (hD_nonneg : 0 ≤ D) (hD_le : D ≤ 3 / 2) :
    GaussFieldUltrametricSpecInput 3 5 D :=
  mkNonTrivialGaussSpecInput heisenbergU3Subgroup heisenbergU3Subgroup_isPGroup
    heisenbergU3Subgroup_ne_bot 2
    (fun s _ hlcs => by
      by_contra hlt
      have hs : s = 0 ∨ s = 1 := by omega
      rcases hs with rfl | rfl
      · rw [Subgroup.lowerCentralSeries_zero] at hlcs
        have h1 : (⟨heisU3Elem 1 0 0, ⟨1, 0, 0, rfl⟩⟩ : heisenbergU3Subgroup) ∈
            (⊤ : Subgroup heisenbergU3Subgroup) := trivial
        rw [hlcs, Subgroup.mem_bot] at h1
        have h01 := congrArg (fun g : heisenbergU3Subgroup => g.1.val 0 1) h1
        exact one_ne_zero h01
      · exact heisenbergU3_top_lcs_one_ne_bot hlcs)
    D hD_nonneg (by norm_num; linarith)

/-- **Lemma 3.1 Positive-Rank Non-Abelian Witness B (`n = 3, p = 5`, Heisenberg `U_3(𝔽_5)`,
order `125`, exact nilpotency class `2 = 3 - 1`, exact Abrashkin saturation `D = 3 / 2` on the
earlier abstract `GaussFieldUltrametricSpecInput` API)**. -/
theorem gauss_different_bound_heisenberg_u3_f5_witness [Fact (Nat.Prime 5)] :
    let inp := posRankGaussSpecHeisenbergU3 (3 / 2) (by norm_num) le_rfl
    inp.wildGroup ≠ ⊥ ∧
    Nat.card inp.wildGroup = 125 ∧
    (⊤ : Subgroup inp.wildGroup).lowerCentralSeries 1 ≠ ⊥ ∧
    (∀ g : inp.wildGroup, g ^ 5 = 1) ∧
    inp.wildGroup.lowerCentralSeries 2 = ⊥ ∧
    ((3 : ℝ) / 2) ≤ 1 + ((3 : ℝ) - 1) / ((5 : ℝ) - 1) ∧
    (∀ e₀ : ℕ, 0 < e₀ →
      let _ := inp.instGroupGalSpec e₀
      Nonempty (inp.wildGroup ≃* inp.GalSpec e₀)) := by
  let inp := posRankGaussSpecHeisenbergU3 (3 / 2) (by norm_num) le_rfl
  have hmain := lem_3_1_from_ultrametric_specialization (n := 3) (p := 5) (by omega) (by omega) (3 / 2) inp
  exact ⟨heisenbergU3Subgroup_ne_bot, heisenbergU3Subgroup_card, heisenbergU3_top_lcs_one_ne_bot,
    hmain.1, hmain.2.1, hmain.2.2.1, hmain.2.2.2⟩

end Lemma31Witnesses

section Proposition32Witnesses

/-- Wild positive-interval consistency model on the earlier abstract `GaussFieldUltrametricSpecInput`
API (`n = 2, ℓ = 3, p = 3, e = 3, G = U_2(𝔽_3), a = 3`, non-empty interval `u_join = 0 < 1 = log 3 / log 3`,
feeding `posRankGaussSpecU2 (D b')` on every cut `b' ∈ (0, 1)`).
*(Scope note: on the promoted polynomial API `GaussFieldPolySpecInput 2 3 D`, `v(3) = 1` and
`|wildGroup| ≤ 3` force `D ≤ 1`, which excludes any positive interval with `e = 3` (`D(u_join) ≥ 1`);
the promoted `prop_3_2_marked_radius` on `MarkedTorsorRadiusInputC97` is tested below by the tame
positive-interval witness `tamePosIntervalMarkedRadiusInput`.)* -/
theorem prop_3_2_wild_positive_interval_ultrametric_witness [Fact (Nat.Prime 3)] :
    (0 : ℝ) < Real.log (3 : ℝ) / Real.log ((3 : ℕ) : ℝ) ∧
    (∀ b₀ : ℝ, 0 < b₀ → b₀ < Real.log (3 : ℝ) / Real.log ((3 : ℕ) : ℝ) →
      ∃ b' : ℝ, b₀ ≤ b' ∧ b' < Real.log (3 : ℝ) / Real.log ((3 : ℕ) : ℝ) ∧
        Nonempty (GaussFieldUltrametricSpecInput 2 3 (1 + (1 / 2) * b')) ∧
        1 + (1 / 2) * b' ≤ 1 + ((2 : ℝ) - 1) / ((3 : ℝ) - 1)) ∧
    (3 : ℝ) * ((3 : ℕ) : ℝ) ^ (-(radiusLossExponent 2 3 3 (Nat.card u2F3Subgroup))) ≤ (1 : ℝ) / 3 := by
  have hlog_div : Real.log (3 : ℝ) / Real.log ((3 : ℕ) : ℝ) = 1 := by
    have : ((3 : ℕ) : ℝ) = (3 : ℝ) := by norm_num
    rw [this, div_self (ne_of_gt (Real.log_pos (by norm_num)))]
  refine ⟨by rw [hlog_div]; norm_num, fun b₀ hb₀_gt hb₀_lt => ?_, ?_⟩
  · rw [hlog_div] at hb₀_lt ⊢
    let gInp := posRankGaussSpecU2 (1 + (1 / 2) * b₀) (by linarith) (by linarith)
    have hbd := (lem_3_1_from_ultrametric_specialization (n := 2) (p := 3)
      (by omega) (by omega) _ gInp).2.2.1
    exact ⟨b₀, le_rfl, hb₀_lt, ⟨gInp⟩, hbd⟩
  · simp only [radiusLossExponent, ↓reduceIte]
    have h3 : ((3 : ℕ) : ℝ) = (3 : ℝ) := by norm_num
    rw [h3]
    have hpow : (3 : ℝ) ^ (-((2 * 2 + 2 : ℝ))) ≤ (3 : ℝ) ^ (-(2 : ℝ)) :=
      Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
    have hcalc : (3 : ℝ) * (3 : ℝ) ^ (-(2 : ℝ)) = 1 / 3 := by
      rw [Real.rpow_neg (by norm_num), Real.rpow_two]; norm_num
    calc (3 : ℝ) * (3 : ℝ) ^ (-((2 * 2 + 2 : ℝ)))
        ≤ (3 : ℝ) * (3 : ℝ) ^ (-(2 : ℝ)) := mul_le_mul_of_nonneg_left hpow (by norm_num)
      _ = 1 / 3 := hcalc

/-- Explicit order-`3` diagonal matrix `diag(2, 4) ∈ GL_2(ZMod 7)` (since `2^3 = 1, 4^3 = 1` mod `7`). -/
def tameDiagOrder3 : Matrix.GeneralLinearGroup (Fin 2) (ZMod 7) where
  val := !![2, 0; 0, 4]
  inv := !![4, 0; 0, 2]
  val_inv := by
    ext i j; fin_cases i <;> fin_cases j <;> decide
  inv_val := by
    ext i j; fin_cases i <;> fin_cases j <;> decide

/-- Explicit swap matrix `[[0, 1], [1, 0]] ∈ GL_2(ZMod 7)` inverting `tameDiagOrder3` by conjugation. -/
def tameSwapMat : Matrix.GeneralLinearGroup (Fin 2) (ZMod 7) where
  val := !![0, 1; 1, 0]
  inv := !![0, 1; 1, 0]
  val_inv := by
    ext i j; fin_cases i <;> fin_cases j <;> decide
  inv_val := by
    ext i j; fin_cases i <;> fin_cases j <;> decide

lemma tameDiagOrder3_pow3 : tameDiagOrder3 ^ 3 = 1 := by
  apply Units.ext
  ext i j
  fin_cases i <;> fin_cases j <;> decide

lemma tameDiagOrder3_ne_one : tameDiagOrder3 ≠ 1 := by
  intro h
  have h00 := congrArg (fun g : Matrix.GeneralLinearGroup (Fin 2) (ZMod 7) => g.val 0 0) h
  have h21 : (2 : ZMod 7) ≠ 1 := by decide
  exact h21 h00

lemma tameDiagOrder3_orderOf : orderOf tameDiagOrder3 = 3 := by
  have hprime : Nat.Prime 3 := by decide
  have hdvd : orderOf tameDiagOrder3 ∣ 3 := orderOf_dvd_of_pow_eq_one tameDiagOrder3_pow3
  rcases hprime.eq_one_or_self_of_dvd _ hdvd with h1 | h3
  · exact (tameDiagOrder3_ne_one (orderOf_eq_one_iff.mp h1)).elim
  · exact h3

/-- The cyclic `3`-subgroup `P = ⟨diag(2, 4)⟩ ≤ GL_2(𝔽_7)` of order `3`. -/
def tameP3Subgroup : Subgroup (Matrix.GeneralLinearGroup (Fin 2) (ZMod 7)) :=
  Subgroup.zpowers tameDiagOrder3

lemma tameP3Subgroup_card : Nat.card tameP3Subgroup = 3 := by
  rw [tameP3Subgroup, Nat.card_zpowers, tameDiagOrder3_orderOf]

lemma tameP3Subgroup_isPGroup : IsPGroup 3 tameP3Subgroup := by
  have : Fact (Nat.Prime 3) := ⟨by decide⟩
  exact IsPGroup.of_card (n := 1) (by rw [tameP3Subgroup_card]; norm_num)

lemma tameSwap_conj_diag : tameSwapMat * tameDiagOrder3 * tameSwapMat⁻¹ = tameDiagOrder3⁻¹ := by
  apply Units.ext
  ext i j
  fin_cases i <;> fin_cases j <;> decide

lemma tameSwap_mem_normalizer :
    tameSwapMat ∈ Subgroup.normalizer (tameP3Subgroup : Set _) := by
  rw [Subgroup.mem_normalizer_iff]
  have hconj : ∀ g : Matrix.GeneralLinearGroup (Fin 2) (ZMod 7),
      g ∈ tameP3Subgroup → tameSwapMat * g * tameSwapMat⁻¹ ∈ tameP3Subgroup := by
    rintro _ ⟨k, rfl⟩
    have hpow : tameSwapMat * tameDiagOrder3 ^ k * tameSwapMat⁻¹ = (tameDiagOrder3⁻¹) ^ k := by
      rw [← tameSwap_conj_diag, conj_zpow]
    rw [hpow, inv_zpow, ← zpow_neg]
    exact ⟨-k, rfl⟩
  have hsq : tameSwapMat * tameSwapMat = 1 := by
    apply Units.ext; ext i j; fin_cases i <;> fin_cases j <;> decide
  have hinv : tameSwapMat⁻¹ = tameSwapMat :=
    inv_eq_of_mul_eq_one_right hsq
  intro g
  constructor
  · exact hconj g
  · intro h
    have h2 := hconj _ h
    rw [hinv] at h2
    have heq : tameSwapMat * (tameSwapMat * g * tameSwapMat) * tameSwapMat = g := by
      calc tameSwapMat * (tameSwapMat * g * tameSwapMat) * tameSwapMat
          = (tameSwapMat * tameSwapMat) * g * (tameSwapMat * tameSwapMat) := by group
        _ = g := by rw [hsq, one_mul, mul_one]
    rwa [heq] at h2

lemma two_dvd_card_normalizerAutImage_tameP3 :
    2 ∣ Nat.card (normalizerAutImage tameP3Subgroup) := by
  let w : Subgroup.normalizer (tameP3Subgroup : Set _) := ⟨tameSwapMat, tameSwap_mem_normalizer⟩
  let φ : normalizerAutImage tameP3Subgroup :=
    ⟨normalizerAutHom tameP3Subgroup w, ⟨w, rfl⟩⟩
  have hφ_ne : φ ≠ 1 := by
    intro h1
    have hact := congrArg (fun (f : normalizerAutImage tameP3Subgroup) =>
      (f.1 ⟨tameDiagOrder3, Subgroup.mem_zpowers tameDiagOrder3⟩).1) h1
    change tameSwapMat * tameDiagOrder3 * tameSwapMat⁻¹ = tameDiagOrder3 at hact
    rw [tameSwap_conj_diag] at hact
    have h00 := congrArg (fun g : Matrix.GeneralLinearGroup (Fin 2) (ZMod 7) => g.val 0 0) hact
    have h42 : (4 : ZMod 7) ≠ 2 := by decide
    exact h42 h00
  have hsq : tameSwapMat * tameSwapMat = 1 := by
    apply Units.ext; ext i j; fin_cases i <;> fin_cases j <;> decide
  have hφ_sq : φ ^ 2 = 1 := by
    apply Subtype.ext
    apply MulEquiv.ext
    intro ⟨x, hx⟩
    apply Subtype.ext
    change tameSwapMat * (tameSwapMat * x * tameSwapMat⁻¹) * tameSwapMat⁻¹ = x
    have hinv : tameSwapMat⁻¹ = tameSwapMat := inv_eq_of_mul_eq_one_right hsq
    rw [hinv]
    calc tameSwapMat * (tameSwapMat * x * tameSwapMat) * tameSwapMat
        = (tameSwapMat * tameSwapMat) * x * (tameSwapMat * tameSwapMat) := by group
      _ = x := by rw [hsq, one_mul, mul_one]
  have hord : orderOf φ = 2 := by
    have hdvd : orderOf φ ∣ 2 := orderOf_dvd_of_pow_eq_one hφ_sq
    rcases (Nat.prime_two).eq_one_or_self_of_dvd _ hdvd with h1 | h2
    · exact (hφ_ne (orderOf_eq_one_iff.mp h1)).elim
    · exact h2
  have hdvd := orderOf_dvd_natCard φ
  rw [hord] at hdvd
  exact hdvd

/-- Tame positive-interval `MarkedTorsorRadiusInputC97` (`n = 2, ℓ = 7, p = 3, e = 1, G = P = ⟨diag(2, 4)⟩, a = 3`)
with non-empty interval `u_join = 0 < 1 = log 3 / log 3` and non-trivial `t₀ = 2` normalizer automorphism. -/
noncomputable def tamePosIntervalMarkedRadiusInput [Fact (Nat.Prime 7)] [Fact (Nat.Prime 3)] :
    MarkedTorsorRadiusInputC97 2 7 3 3 1 tameP3Subgroup :=
  have hlog_div : Real.log (3 : ℝ) / Real.log ((3 : ℕ) : ℝ) = 1 := by
    have : ((3 : ℕ) : ℝ) = (3 : ℝ) := by norm_num
    rw [this, div_self (ne_of_gt (Real.log_pos (by norm_num)))]
  { ha := by norm_num
    he := Or.inl rfl
    D := fun u => u
    Dslope := fun _ => 1
    compDeg := fun u => if u < 0 then 1 else 2
    u_join := 0
    hu_join_le := by rw [hlog_div]; norm_num
    hcompDeg_below := fun u hu => by simp [hu]
    hcompDeg_above := fun u hu _ => by
      have hnot : ¬ (u < 0) := not_lt.mpr (le_of_lt hu)
      simp [hnot]
    hD_init := by norm_num
    hCTT_genus := fun u hu _ => by
      have hnot : ¬ (u < 0) := not_lt.mpr (le_of_lt hu)
      refine ⟨0, 2, ?_, by norm_num, ?_⟩
      · simp [hnot]
      · simp [hnot]
    hCTT_annulus := fun _ _ _ _ _ => ⟨1, 0, 2, Nat.zero_lt_one, le_rfl, by norm_num⟩
    hcofinal_cuts := fun _ b₀ hb₀_gt hb₀_lt => by
      rw [hlog_div] at hb₀_lt
      have hfac : (Nat.card tameP3Subgroup).factorization 3 = 1 := by
        rw [tameP3Subgroup_card]
        exact Nat.Prime.factorization_self (by decide)
      refine ⟨b₀, le_rfl, by rw [hlog_div]; exact hb₀_lt,
        fun h37 => by omega,
        fun _ => by rw [hfac]; norm_num; linarith,
        1, ![0, b₀], rfl, rfl, ?_, ?_⟩
      · intro i; fin_cases i; simpa using hb₀_gt
      · intro i; fin_cases i
        refine ⟨b₀ / 2, by dsimp; linarith, by dsimp; linarith, ?_⟩
        dsimp; ring
    hHilbert_tame := fun _ _ =>
      ⟨tameP3Subgroup, 2, 1, tameP3Subgroup_isPGroup,
        by rw [tameP3Subgroup_card]; norm_num,
        by norm_num, by decide, le_rfl,
        by simpa using two_dvd_card_normalizerAutImage_tameP3,
        by rw [tameP3Subgroup_card]; norm_num⟩
    K' := ℚ_[3]
    instFieldK' := inferInstance
    instCharZeroK' := inferInstance
    val := padicFieldValuation 3 1 one_pos
    hComp := padicFieldValuation_isComplete 3 1 one_pos
    hv_p := by
      dsimp [padicFieldValuation]
      have h3 : Padic.valuation (3 : ℚ_[3]) = 1 :=
        show Padic.valuation ((3 : ℕ) : ℚ_[3]) = 1 from Padic.valuation_p
      rw [h3]; simp
    AdmissibleCut := fun u => u < 0
    hAdmissible_cofinal := fun b₀ hb₀ => ⟨b₀, hb₀, le_rfl, hb₀⟩
    F₀ := fun _ => 1
    s₀ := fun _ => 1
    hs₀_ne := fun _ _ _ => one_ne_zero
    hs₀_pow := fun _ _ _ => pow_one 1
    w := fun _ _ => 0
    hw0 := fun _ _ _ => rfl
    c_margin := fun _ => 1
    hc_pos := fun _ _ _ => zero_lt_one
    hw_gauss := fun _ _ _ _ _ hne => (hne rfl).elim
    hw_tail := fun _ _ _ _ => ⟨0, fun _ _ hne => (hne rfl).elim⟩
    u₀_tr := fun _ _ => 1
    hu₀_tr_ne := fun _ _ _ _ _ _ => one_ne_zero
    hzero_compat := fun _ _ _ _ _ _ => by simp
    v_tr := fun _ _ _ => 0
    hv_tr0 := fun _ _ _ _ _ _ => rfl
    c_tr := fun _ _ => 1
    hc_tr_pos := fun _ _ _ _ _ _ => zero_lt_one
    hv_tr_gauss := fun _ _ _ _ _ _ _ _ hne => (hne rfl).elim
    hv_tr_tail := fun _ _ _ _ _ _ _ => ⟨0, fun _ _ hne => (hne rfl).elim⟩
    hcoboundary := fun _ _ _ _ _ _ t wt₁ wt₂ vt _ hw₁ hw₂ hv => by
      have h0lim : ∀ L : ℚ_[3], IsSeriesLim (padicFieldValuation 3 1 one_pos) (fun _ => 0) t L → L = 0 := by
        intro L hL
        by_contra hne
        obtain ⟨N, hN⟩ := hL ((padicFieldValuation 3 1 one_pos).v L + 1)
        have hsum0 : (Finset.range (N + 1)).sum (fun k => (0 : ℚ_[3]) * t ^ k) = 0 := by simp
        have hge := hN N le_rfl (by rw [hsum0]; exact hne)
        rw [hsum0, sub_zero] at hge; linarith
      rw [h0lim wt₁ hw₁, h0lim wt₂ hw₂, h0lim vt hv]; simp
    u_ref := -1
    hu_ref_adm := by norm_num
    hu_ref_lt := by norm_num
    idCoord_ref := 1
    hs₀_ref_anchor := rfl
    MarkingExtends := fun r => r ≤ 1
    hMarking_of_compatible_sections := fun r hr hcompat => by
      rcases hcompat with ⟨_, _, _, hreal_cov, _, _, _⟩
      by_contra hgt
      have hr1 : 1 < r := lt_of_not_ge hgt
      have hlogp : (0 : ℝ) < Real.log ((3 : ℕ) : ℝ) := Real.log_pos (by norm_num)
      have hlogr : 0 < Real.log r / Real.log ((3 : ℕ) : ℝ) := div_pos (Real.log_pos hr1) hlogp
      obtain ⟨u, _, hu_lt, hle⟩ := hreal_cov ((Real.log r / Real.log ((3 : ℕ) : ℝ)) / 2) (by linarith)
      simp only [show ¬((1 : ℕ) = 3) by decide, ↓reduceIte, sub_zero] at hle
      linarith }

/-- **Proposition 3.2 Tame Positive-Interval & Weighted-Sum Witness D (`n = 2, ℓ = 7, p = 3, e = 1`,
`G = P = ⟨diag(2, 4)⟩ ≤ GL_2(𝔽_7)`, `t₀ = 2` non-trivial normalizer action, `a = 3`)**:
fires the first two clauses (`.1`: local marking extension and Section 3.2 weighted prime-sum bound
on `{3, 7}`) of `prop_3_2_marked_radius`! -/
theorem prop_3_2_tame_positive_interval_and_weighted_sum_witness
    [Fact (Nat.Prime 7)] [Fact (Nat.Prime 3)] :
    tamePosIntervalMarkedRadiusInput.u_join < Real.log (3 : ℝ) / Real.log ((3 : ℕ) : ℝ) ∧
    2 ∣ Nat.card (normalizerAutImage tameP3Subgroup) ∧
    tamePosIntervalMarkedRadiusInput.MarkingExtends
      (3 * ((3 : ℕ) : ℝ) ^ (-(radiusLossExponent 2 7 3 (Nat.card tameP3Subgroup)))) ∧
    ({3, 7} : Finset ℕ).sum (fun p =>
      radiusLossExponent 2 7 p (Nat.card tameP3Subgroup) * Real.log (p : ℝ)) ≤
      (((2 * 2 + 2 + 2 * tameBound 2 * 2 ^ 2 : ℕ) : ℝ) * Real.log ((7 : ℕ) : ℝ)) := by
  have hlog_div : Real.log (3 : ℝ) / Real.log ((3 : ℕ) : ℝ) = 1 := by
    have : ((3 : ℕ) : ℝ) = (3 : ℝ) := by norm_num
    rw [this, div_self (ne_of_gt (Real.log_pos (by norm_num)))]
  have hboth := (prop_3_2_marked_radius (n := 2) (ℓ := 7) (by omega) (by omega) tameP3Subgroup).1
  have h1 := hboth.1 3 3 1 tamePosIntervalMarkedRadiusInput
  have h2 := hboth.2 {3, 7} 1 zero_le_one
    (fun p hp => by
      simp only [Finset.mem_insert, Finset.mem_singleton] at hp
      rcases hp with rfl | rfl <;> decide)
    (by simp)
  rw [one_mul, one_mul] at h2
  refine ⟨?_, two_dvd_card_normalizerAutImage_tameP3, h1, h2⟩
  change (0 : ℝ) < Real.log (3 : ℝ) / Real.log ((3 : ℕ) : ℝ)
  rw [hlog_div]
  norm_num

end Proposition32Witnesses

end
end IntegralMTBrauer
