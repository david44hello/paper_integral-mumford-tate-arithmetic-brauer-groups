-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import IntegralMTBrauer.Defs.MixedTransport
public import IntegralMTBrauer.Defs.C97Interfaces
public import IntegralMTBrauer.C97.C97_TorusQuotient
public import IntegralMTBrauer.C97.C97_QuotientSeparation
public import IntegralMTBrauer.C97.C97_AdaptedCoordsAndGap

import Mathlib.Analysis.Complex.Exponential
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.GroupTheory.QuotientGroup.Finite
import Mathlib.Order.Filter.Ultrafilter.Basic
import Mathlib.Topology.Compactness.Compact
import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Tactic

namespace IntegralMTBrauer

@[expose] public section

/-! ### Bounded-Doubling Approximate-Subgroup Wire Model, Opposed Periodic Boxes,
and Uniform Dual-Box Conditional-Entropy Calibration

1. **Part 1 (Bounded-Doubling Symmetric-Set `WireOrderSystem` + `FiniteWireSeqRealization`):**
   Along any nonprincipal `Ultrafilter ℕ` extending `atTop` and any scale/modulus sequence
   `(kSeq, NSeq)` with `log kSeq → ∞` and `log NSeq = O(log kSeq)`, models wire states on
   `MixedSubquotSeq NSeq` (`Type 0`) by equivalence classes of symmetric finite sets `0 ∈ S_m`
   whose double `S_m + S_m` is covered by `c_m` translates of `S_m` with `log (max 1 c_m) / log k_m → 0`.
   Proves EVERY `WireOrderSystem` law (including Ruzsa covering strictness, triple size
   conservation `|S| ≤ |qS| · |2S ∩ H| ≤ |3S|`, restriction `f⁻¹(2T)`, and Cartesian product
   states) together with `FiniteWireSeqRealization`.
2. **Part 2 (Opposed Periodic Box Instantiation `S = B(Q)` on `(ZMod (Q * L))^p`):**
   Proves `5^p` doubling (and subgroup-intersected `5^p` doubling), `(2|z| + 1)^p` integer-scalar
   covering, both digit tests on the `L`-torsion subgroup `D` (`|2 B(Q) ∩ D| ≤ 5^p` ⇒ cold,
   `q_D(B(Q)) = G / D` ⇒ hot), and a non-degenerate `Type 0` instantiation passing cold, hot,
   and subpower scalar arrow tests simultaneously.
3. **Part 3 (Uniform Dual-Box Conditional-Entropy Calibration for ALL Subgroups `Δ`):**
   Proves Fourier inversion (`|Δ| · |Δ^⊥| = N^p` and `(Δ^⊥)^⊥ = Δ`), Fourier cube Parseval
   duality `|H ∩ B(L)| ≍_{24^p} |H| · |Δ ∩ B(Q)| / Q^p`, the uniform bound
   `|log |q_Δ(B(Q))| - H(R(X) | X mod H)| ≤ p * log 120` (no separation needed!) for all
   `L, Q ≥ 16` and all subgroups `Δ ≤ (Fin p → ZMod (Q * L))` with `H := pontryaginAnnihilator Δ`,
   exact separated conditional entropy `H(R(X) | X mod H) = log |H|`, and the separated-kernel
   wire pushforward corollary `W.pushforward q [B(Q_m)] = W.hot (G / Δ)` in `D.toWireOrderSystem`. -/

/-! #### Part 1: Elementary Finite Minkowski Sum, Covering, and Bounded-Doubling Wire Model -/

section BoxWirePart1

/-- Elementary finite Minkowski sum `A + B` in any additive commutative group. -/
def finsetAdd {M : Type*} [AddCommGroup M] [DecidableEq M] (A B : Finset M) : Finset M :=
  (A ×ˢ B).image (fun p => p.1 + p.2)

lemma mem_finsetAdd {M : Type*} [AddCommGroup M] [DecidableEq M]
    {A B : Finset M} {x : M} :
    x ∈ finsetAdd A B ↔ ∃ a ∈ A, ∃ b ∈ B, a + b = x := by
  simp only [finsetAdd, Finset.mem_image, Finset.mem_product, Prod.exists]
  exact ⟨fun ⟨a, b, ⟨ha, hb⟩, h⟩ => ⟨a, ha, b, hb, h⟩,
    fun ⟨a, ha, b, hb, h⟩ => ⟨a, b, ⟨ha, hb⟩, h⟩⟩

lemma card_finsetAdd_le {M : Type*} [AddCommGroup M] [DecidableEq M] (A B : Finset M) :
    (finsetAdd A B).card ≤ A.card * B.card :=
  (Finset.card_image_le).trans (by rw [Finset.card_product])

lemma finsetAdd_mono {M : Type*} [AddCommGroup M] [DecidableEq M]
    {A₁ A₂ B₁ B₂ : Finset M} (hA : A₁ ⊆ A₂) (hB : B₁ ⊆ B₂) :
    finsetAdd A₁ B₁ ⊆ finsetAdd A₂ B₂ := by
  intro x hx
  rcases mem_finsetAdd.mp hx with ⟨a, ha, b, hb, rfl⟩
  exact mem_finsetAdd.mpr ⟨a, hA ha, b, hB hb, rfl⟩

lemma finsetAdd_image_hom {M N : Type*} [AddCommGroup M] [AddCommGroup N]
    [DecidableEq M] [DecidableEq N] (f : M →+ N) (A B : Finset M) :
    (finsetAdd A B).image f = finsetAdd (A.image f) (B.image f) := by
  ext y
  simp only [Finset.mem_image, mem_finsetAdd]
  constructor
  · rintro ⟨_, ⟨a, ha, b, hb, rfl⟩, rfl⟩
    exact ⟨f a, ⟨a, ha, rfl⟩, f b, ⟨b, hb, rfl⟩, (map_add f a b).symm⟩
  · rintro ⟨_, ⟨a, ha, rfl⟩, _, ⟨b, hb, rfl⟩, rfl⟩
    exact ⟨a + b, ⟨a, ha, b, hb, rfl⟩, map_add f a b⟩

/-- Iterated Minkowski sum `n • A`: `iterAdd 0 A = {0}`, `iterAdd (n + 1) A = iterAdd n A + A`. -/
def iterAdd {M : Type*} [AddCommGroup M] [DecidableEq M] : ℕ → Finset M → Finset M
  | 0, _ => {0}
  | n + 1, A => finsetAdd (iterAdd n A) A

/-- `CoversBy c A B` means `A` is covered by at most `c` translates of `B`. -/
def CoversBy {M : Type*} [AddCommGroup M] (c : ℕ) (A B : Finset M) : Prop :=
  ∃ T : Finset M, T.card ≤ c ∧ ∀ a ∈ A, ∃ t ∈ T, ∃ b ∈ B, a = t + b

lemma coversBy_refl {M : Type*} [AddCommGroup M] (A : Finset M) : CoversBy 1 A A :=
  ⟨{0}, le_rfl, fun a ha => ⟨0, Finset.mem_singleton_self 0, a, ha, (zero_add a).symm⟩⟩

lemma coversBy_of_subset {M : Type*} [AddCommGroup M] {A B : Finset M} (h : A ⊆ B) :
    CoversBy 1 A B :=
  ⟨{0}, le_rfl, fun a ha => ⟨0, Finset.mem_singleton_self 0, a, h ha, (zero_add a).symm⟩⟩

lemma coversBy_mono_count {M : Type*} [AddCommGroup M] {c₁ c₂ : ℕ} {A B : Finset M}
    (hc : c₁ ≤ c₂) (h : CoversBy c₁ A B) : CoversBy c₂ A B :=
  let ⟨T, hT, hcov⟩ := h; ⟨T, hT.trans hc, hcov⟩

lemma coversBy_mono_left {M : Type*} [AddCommGroup M] {c : ℕ} {A₁ A₂ B : Finset M}
    (hA : A₁ ⊆ A₂) (h : CoversBy c A₂ B) : CoversBy c A₁ B :=
  let ⟨T, hT, hcov⟩ := h; ⟨T, hT, fun a ha => hcov a (hA ha)⟩

lemma coversBy_trans {M : Type*} [AddCommGroup M] [DecidableEq M]
    {c₁ c₂ : ℕ} {A B C : Finset M}
    (h₁ : CoversBy c₁ A B) (h₂ : CoversBy c₂ B C) : CoversBy (c₁ * c₂) A C := by
  rcases h₁ with ⟨T₁, hT₁, hcov₁⟩
  rcases h₂ with ⟨T₂, hT₂, hcov₂⟩
  refine ⟨finsetAdd T₁ T₂, (card_finsetAdd_le T₁ T₂).trans (Nat.mul_le_mul hT₁ hT₂), fun a ha => ?_⟩
  rcases hcov₁ a ha with ⟨t₁, ht₁, b, hb, rfl⟩
  rcases hcov₂ b hb with ⟨t₂, ht₂, c, hc, rfl⟩
  exact ⟨t₁ + t₂, mem_finsetAdd.mpr ⟨t₁, ht₁, t₂, ht₂, rfl⟩, c, hc, (add_assoc t₁ t₂ c).symm⟩

lemma coversBy_add {M : Type*} [AddCommGroup M] [DecidableEq M]
    {c₁ c₂ : ℕ} {A₁ B₁ A₂ B₂ : Finset M}
    (h₁ : CoversBy c₁ A₁ B₁) (h₂ : CoversBy c₂ A₂ B₂) :
    CoversBy (c₁ * c₂) (finsetAdd A₁ A₂) (finsetAdd B₁ B₂) := by
  rcases h₁ with ⟨T₁, hT₁, hcov₁⟩
  rcases h₂ with ⟨T₂, hT₂, hcov₂⟩
  refine ⟨finsetAdd T₁ T₂, (card_finsetAdd_le T₁ T₂).trans (Nat.mul_le_mul hT₁ hT₂), fun x hx => ?_⟩
  rcases mem_finsetAdd.mp hx with ⟨a₁, ha₁, a₂, ha₂, rfl⟩
  rcases hcov₁ a₁ ha₁ with ⟨t₁, ht₁, b₁, hb₁, rfl⟩
  rcases hcov₂ a₂ ha₂ with ⟨t₂, ht₂, b₂, hb₂, rfl⟩
  refine ⟨t₁ + t₂, mem_finsetAdd.mpr ⟨t₁, ht₁, t₂, ht₂, rfl⟩,
    b₁ + b₂, mem_finsetAdd.mpr ⟨b₁, hb₁, b₂, hb₂, rfl⟩, ?_⟩
  abel

lemma coversBy_image_hom {M N : Type*} [AddCommGroup M] [AddCommGroup N]
    [DecidableEq M] [DecidableEq N] (f : M →+ N) {c : ℕ} {A B : Finset M}
    (h : CoversBy c A B) : CoversBy c (A.image f) (B.image f) := by
  rcases h with ⟨T, hT, hcov⟩
  refine ⟨T.image f, Finset.card_image_le.trans hT, fun y hy => ?_⟩
  rcases Finset.mem_image.mp hy with ⟨a, ha, rfl⟩
  rcases hcov a ha with ⟨t, ht, b, hb, rfl⟩
  exact ⟨f t, Finset.mem_image_of_mem f ht, f b, Finset.mem_image_of_mem f hb, map_add f t b⟩

lemma coversBy_card_le {M : Type*} [AddCommGroup M] [DecidableEq M]
    {c : ℕ} {A B : Finset M} (h : CoversBy c A B) : A.card ≤ c * B.card := by
  rcases h with ⟨T, hT, hcov⟩
  have hsub : A ⊆ finsetAdd T B := fun a ha => by
    rcases hcov a ha with ⟨t, ht, b, hb, rfl⟩
    exact mem_finsetAdd.mpr ⟨t, ht, b, hb, rfl⟩
  calc A.card ≤ (finsetAdd T B).card := Finset.card_le_card hsub
    _ ≤ T.card * B.card := card_finsetAdd_le T B
    _ ≤ c * B.card := Nat.mul_le_mul_right _ hT

/-- **Cover Lifting Lemma (for any additive homomorphism `f : H →+ G` and symmetric `T`):**
If `f(A)` is covered by `c` translates of `T`, then `A` is covered by `c` translates of
`f⁻¹(2T)` (choosing one preimage per nonempty translate bucket). -/
lemma coversBy_preimage_double {H G : Type*} [AddCommGroup H] [AddCommGroup G]
    [Fintype H] [DecidableEq H] [DecidableEq G]
    (f : H →+ G) {c : ℕ} {A : Finset H} {T : Finset G}
    (hTsymm : ∀ g ∈ T, -g ∈ T)
    (hcov : CoversBy c (A.image f) T) :
    CoversBy c A (Finset.univ.filter (fun h : H => f h ∈ finsetAdd T T)) := by
  classical
  rcases hcov with ⟨X, hX, hXcov⟩
  let hit : Finset G := X.filter (fun x => ∃ h : H, ∃ t ∈ T, f h = x + t)
  let pick : G → H := fun x =>
    if h : ∃ h : H, ∃ t ∈ T, f h = x + t then Classical.choose h else 0
  refine ⟨hit.image pick, (Finset.card_image_le.trans (Finset.card_filter_le _ _)).trans hX, ?_⟩
  intro a ha
  rcases hXcov (f a) (Finset.mem_image_of_mem f ha) with ⟨x, hxX, t₁, ht₁, hfa⟩
  have hex : ∃ h : H, ∃ t ∈ T, f h = x + t := ⟨a, t₁, ht₁, hfa⟩
  have hx_hit : x ∈ hit := Finset.mem_filter.mpr ⟨hxX, hex⟩
  have hpick_spec : ∃ t₂ ∈ T, f (pick x) = x + t₂ := by
    simpa [pick, hex] using Classical.choose_spec hex
  rcases hpick_spec with ⟨t₂, ht₂, hfpick⟩
  refine ⟨pick x, Finset.mem_image_of_mem pick hx_hit, a - pick x, ?_, (add_sub_cancel _ _).symm⟩
  rw [Finset.mem_filter]
  refine ⟨Finset.mem_univ _, mem_finsetAdd.mpr ⟨t₁, ht₁, -t₂, hTsymm t₂ ht₂, ?_⟩⟩
  rw [map_sub, hfa, hfpick]
  abel

/-- **Ruzsa Maximal-Disjoint-Translate Covering Lemma:**
In any finite abelian group `M`, for any symmetric `S` with `0 ∈ S` and any `T`, there exists
`X ⊆ T` such that `X.card * S.card ≤ (finsetAdd T S).card` and `CoversBy X.card T (finsetAdd S S)`. -/
lemma ruzsa_covering_lemma {M : Type*} [AddCommGroup M] [DecidableEq M]
    (S T : Finset M) (hS0 : 0 ∈ S) (hSsymm : ∀ s ∈ S, -s ∈ S) :
    ∃ X : Finset M, X ⊆ T ∧ X.card * S.card ≤ (finsetAdd T S).card ∧
      CoversBy X.card T (finsetAdd S S) := by
  classical
  let Good : Finset (Finset M) :=
    T.powerset.filter (fun X => ∀ x ∈ X, ∀ y ∈ X, x ≠ y →
      Disjoint (S.image (fun s => x + s)) (S.image (fun s => y + s)))
  have hGood_ne : Good.Nonempty := by
    refine ⟨∅, Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (Finset.empty_subset T), ?_⟩⟩
    intro x hx; exact (Finset.notMem_empty x hx).elim
  obtain ⟨X, hX_mem, hX_max⟩ := Finset.exists_max_image Good Finset.card hGood_ne
  rcases Finset.mem_filter.mp hX_mem with ⟨hX_sub_pow, hX_disj⟩
  have hX_sub : X ⊆ T := Finset.mem_powerset.mp hX_sub_pow
  have hcard : X.card * S.card ≤ (finsetAdd T S).card := by
    have hbi : (X.biUnion (fun x => S.image (fun s => x + s))).card =
        X.sum (fun x => (S.image (fun s => x + s)).card) :=
      Finset.card_biUnion (fun x hx y hy hxy => hX_disj x hx y hy hxy)
    have hconst : ∀ x ∈ X, (S.image (fun s => x + s)).card = S.card := fun x _ =>
      Finset.card_image_of_injective S (fun _ _ h => add_left_cancel h)
    have hsub : X.biUnion (fun x => S.image (fun s => x + s)) ⊆ finsetAdd T S := by
      intro z hz
      rcases Finset.mem_biUnion.mp hz with ⟨x, hx, hz'⟩
      rcases Finset.mem_image.mp hz' with ⟨s, hs, rfl⟩
      exact mem_finsetAdd.mpr ⟨x, hX_sub hx, s, hs, rfl⟩
    calc X.card * S.card = X.sum (fun _ => S.card) := by rw [Finset.sum_const, smul_eq_mul]
      _ = X.sum (fun x => (S.image (fun s => x + s)).card) :=
          (Finset.sum_congr rfl hconst).symm
      _ = (X.biUnion (fun x => S.image (fun s => x + s))).card := hbi.symm
      _ ≤ (finsetAdd T S).card := Finset.card_le_card hsub
  have hcov : CoversBy X.card T (finsetAdd S S) := by
    refine ⟨X, le_rfl, fun t ht => ?_⟩
    by_cases htX : t ∈ X
    · exact ⟨t, htX, 0, mem_finsetAdd.mpr ⟨0, hS0, 0, hS0, add_zero 0⟩, (add_zero t).symm⟩
    · have hnot : insert t X ∉ Good := by
        intro hmem
        have hle := hX_max (insert t X) hmem
        rw [Finset.card_insert_of_notMem htX] at hle
        omega
      have hpow : insert t X ∈ T.powerset :=
        Finset.mem_powerset.mpr (Finset.insert_subset ht hX_sub)
      have hfail : ¬ (∀ x ∈ insert t X, ∀ y ∈ insert t X, x ≠ y →
          Disjoint (S.image (fun s => x + s)) (S.image (fun s => y + s))) :=
        fun hall => hnot (Finset.mem_filter.mpr ⟨hpow, hall⟩)
      push Not at hfail
      rcases hfail with ⟨x, hx, y, hy, hxy, hndisj⟩
      rcases Finset.not_disjoint_iff.mp hndisj with ⟨z, hzx, hzy⟩
      rcases Finset.mem_image.mp hzx with ⟨s₁, hs₁, hzs₁⟩
      rcases Finset.mem_image.mp hzy with ⟨s₂, hs₂, hzs₂⟩
      rcases Finset.mem_insert.mp hx with rfl | hxX <;>
      rcases Finset.mem_insert.mp hy with rfl | hyX
      · exact (hxy rfl).elim
      · refine ⟨y, hyX, s₂ + -s₁, mem_finsetAdd.mpr ⟨s₂, hs₂, -s₁, hSsymm s₁ hs₁, rfl⟩, ?_⟩
        have hEq : x + s₁ = y + s₂ := hzs₁.trans hzs₂.symm
        calc x = (x + s₁) + -s₁ := by abel
          _ = (y + s₂) + -s₁ := by rw [hEq]
          _ = y + (s₂ + -s₁) := by abel
      · refine ⟨x, hxX, s₁ + -s₂, mem_finsetAdd.mpr ⟨s₁, hs₁, -s₂, hSsymm s₂ hs₂, rfl⟩, ?_⟩
        have hEq : x + s₁ = y + s₂ := hzs₁.trans hzs₂.symm
        calc y = (y + s₂) + -s₂ := by abel
          _ = (x + s₁) + -s₂ := by rw [← hEq]
          _ = x + (s₁ + -s₂) := by abel
      · exact (hndisj (hX_disj x hxX y hyX hxy)).elim
  exact ⟨X, hX_sub, hcard, hcov⟩

/-- **Fiber Cardinality Sandwich (`|S| ≤ |f(S)| · |2S ∩ ker f| ≤ |3S|`):**
For ANY additive homomorphism `f : G →+ H` and symmetric `S`. -/
lemma fiber_card_sandwich {G H : Type*} [AddCommGroup G] [AddCommGroup H]
    [Fintype G] [DecidableEq G] [DecidableEq H]
    (f : G →+ H) (S : Finset G) (hSsymm : ∀ s ∈ S, -s ∈ S) :
    let K := (finsetAdd S S).filter (fun g => f g = 0)
    S.card ≤ (S.image f).card * K.card ∧
      (S.image f).card * K.card ≤ (finsetAdd (finsetAdd S S) S).card := by
  classical
  intro K
  let rep : H → G := fun y =>
    if h : ∃ s ∈ S, f s = y then Classical.choose h else 0
  have hrep_spec : ∀ y ∈ S.image f, rep y ∈ S ∧ f (rep y) = y := fun y hy => by
    have hex : ∃ s ∈ S, f s = y := Finset.mem_image.mp hy
    simpa [rep, hex] using Classical.choose_spec hex
  constructor
  · let φ : G → H × G := fun s => (f s, s - rep (f s))
    have hmaps : ∀ s ∈ S, φ s ∈ (S.image f) ×ˢ K := fun s hs => by
      have hy : f s ∈ S.image f := Finset.mem_image_of_mem f hs
      have hr := hrep_spec (f s) hy
      refine Finset.mem_product.mpr ⟨hy, Finset.mem_filter.mpr ⟨?_, ?_⟩⟩
      · exact mem_finsetAdd.mpr ⟨s, hs, -rep (f s), hSsymm _ hr.1, (sub_eq_add_neg _ _).symm⟩
      · rw [map_sub, hr.2, sub_self]
    have hinj : Set.InjOn φ S := fun s₁ _ s₂ _ hEq => by
      have hf : f s₁ = f s₂ := congrArg Prod.fst hEq
      have hsub : s₁ - rep (f s₁) = s₂ - rep (f s₂) := congrArg Prod.snd hEq
      rw [hf] at hsub
      exact sub_left_inj.mp hsub
    calc S.card = (S.image φ).card := (Finset.card_image_of_injOn hinj).symm
      _ ≤ ((S.image f) ×ˢ K).card :=
          Finset.card_le_card (Finset.image_subset_iff.mpr hmaps)
      _ = (S.image f).card * K.card := Finset.card_product _ _
  · let ψ : H × G → G := fun p => p.2 + rep p.1
    have hmaps : ∀ p ∈ (S.image f) ×ˢ K, ψ p ∈ finsetAdd (finsetAdd S S) S := by
      rintro ⟨y, k⟩ hp
      rcases Finset.mem_product.mp hp with ⟨hy, hk⟩
      have hr := hrep_spec y hy
      exact mem_finsetAdd.mpr ⟨k, (Finset.mem_filter.mp hk).1, rep y, hr.1, rfl⟩
    have hinj : Set.InjOn ψ ↑((S.image f) ×ˢ K) := by
      rintro ⟨y₁, k₁⟩ hp₁ ⟨y₂, k₂⟩ hp₂ hEq
      rcases Finset.mem_product.mp (Finset.mem_coe.mp hp₁) with ⟨hy₁, hk₁⟩
      rcases Finset.mem_product.mp (Finset.mem_coe.mp hp₂) with ⟨hy₂, hk₂⟩
      have hr₁ := hrep_spec y₁ hy₁
      have hr₂ := hrep_spec y₂ hy₂
      have hk10 : f k₁ = 0 := (Finset.mem_filter.mp hk₁).2
      have hk20 : f k₂ = 0 := (Finset.mem_filter.mp hk₂).2
      have hyEq : y₁ = y₂ := by
        have hmap := congrArg f hEq
        simpa [ψ, map_add, hk10, hk20, hr₁.2, hr₂.2] using hmap
      subst hyEq
      have hkEq : k₁ = k₂ := add_right_cancel hEq
      exact Prod.ext rfl hkEq
    calc (S.image f).card * K.card = ((S.image f) ×ˢ K).card := (Finset.card_product _ _).symm
      _ = (((S.image f) ×ˢ K).image ψ).card := (Finset.card_image_of_injOn hinj).symm
      _ ≤ (finsetAdd (finsetAdd S S) S).card :=
          Finset.card_le_card (Finset.image_subset_iff.mpr hmaps)

/-- Scale parameters for the bounded-doubling ultrafilter wire model on `MixedSubquotSeq NSeq`. -/
structure BoxWireScaleData where
  U : Ultrafilter ℕ
  hU_atTop : (U : Filter ℕ) ≤ Filter.atTop
  kSeq : ℕ → ℝ
  NSeq : ℕ → ℕ
  hN_pos : ∀ m, 0 < NSeq m
  hr_tendsto : Filter.Tendsto (fun m => Real.log (kSeq m)) (U : Filter ℕ) Filter.atTop
  C_mod : ℝ
  hC_mod : 0 ≤ C_mod
  hN_log_le : ∀ᶠ m in (U : Filter ℕ), Real.log (NSeq m : ℝ) ≤ C_mod * Real.log (kSeq m)

namespace BoxWireScaleData

section ModelBody

open Classical

variable (D : BoxWireScaleData)

lemma hr_pos : ∀ᶠ m in (D.U : Filter ℕ), 0 < Real.log (D.kSeq m) :=
  D.hr_tendsto (Filter.Ioi_mem_atTop 0)

instance instFiniteCarrier (G : MixedSubquotSeq D.NSeq) (m : ℕ) : Finite (G.carrier m) := by
  have : NeZero (D.NSeq m) := ⟨(D.hN_pos m).ne'⟩
  exact Quotient.finite _

noncomputable instance instFintypeCarrier (G : MixedSubquotSeq D.NSeq) (m : ℕ) :
    Fintype (G.carrier m) := by
  have := D.instFiniteCarrier G m
  exact Fintype.ofFinite _

/-- A sequence of translate counts `c : ℕ → ℕ` is small if `log (max 1 (c m)) / log (kSeq m) →_U 0`. -/
def IsSmall (c : ℕ → ℕ) : Prop :=
  Filter.Tendsto (fun m => Real.log (max 1 (c m) : ℝ) / Real.log (D.kSeq m))
    (D.U : Filter ℕ) (nhds 0)

lemma isSmall_const (C : ℕ) : D.IsSmall (fun _ => C) := by
  unfold IsSmall
  have h1 : Filter.Tendsto (fun m => (Real.log (max 1 C : ℝ)) * (Real.log (D.kSeq m))⁻¹)
      (D.U : Filter ℕ) (nhds ((Real.log (max 1 C : ℝ)) * 0)) :=
    tendsto_const_nhds.mul (tendsto_inv_atTop_zero.comp D.hr_tendsto)
  simpa [div_eq_mul_inv] using h1

lemma isSmall_one : D.IsSmall (fun _ => 1) := D.isSmall_const 1

lemma isSmall_of_le {c₁ c₂ : ℕ → ℕ} (h₂ : D.IsSmall c₂)
    (hle : ∀ᶠ m in (D.U : Filter ℕ), c₁ m ≤ c₂ m) : D.IsSmall c₁ := by
  unfold IsSmall at h₂ ⊢
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h₂ ?_ ?_
  · filter_upwards [D.hr_pos] with m hm
    exact div_nonneg (Real.log_nonneg (le_max_left _ _)) hm.le
  · filter_upwards [D.hr_pos, hle] with m hm hcm
    have h1 : (1 : ℝ) ≤ max 1 (c₁ m : ℝ) := le_max_left _ _
    have hleR : max (1 : ℝ) (c₁ m : ℝ) ≤ max 1 (c₂ m : ℝ) :=
      max_le_max_left 1 (Nat.cast_le.mpr hcm)
    exact div_le_div_of_nonneg_right (Real.log_le_log (lt_of_lt_of_le zero_lt_one h1) hleR) hm.le

lemma isSmall_mul {c₁ c₂ : ℕ → ℕ} (h₁ : D.IsSmall c₁) (h₂ : D.IsSmall c₂) :
    D.IsSmall (fun m => c₁ m * c₂ m) := by
  unfold IsSmall at h₁ h₂ ⊢
  have hsum : Filter.Tendsto
      (fun m => Real.log (max 1 (c₁ m) : ℝ) / Real.log (D.kSeq m) +
        Real.log (max 1 (c₂ m) : ℝ) / Real.log (D.kSeq m))
      (D.U : Filter ℕ) (nhds 0) := by
    simpa using h₁.add h₂
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hsum ?_ ?_
  · filter_upwards [D.hr_pos] with m hm
    exact div_nonneg (Real.log_nonneg (le_max_left _ _)) hm.le
  · filter_upwards [D.hr_pos] with m hm
    have hpos₁ : (0 : ℝ) < max 1 (c₁ m : ℝ) := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
    have hpos₂ : (0 : ℝ) < max 1 (c₂ m : ℝ) := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
    have hmul_le : max (1 : ℝ) ((c₁ m * c₂ m : ℕ) : ℝ) ≤
        max (1 : ℝ) (c₁ m : ℝ) * max (1 : ℝ) (c₂ m : ℝ) := by
      apply max_le
      · exact one_le_mul_of_one_le_of_one_le (le_max_left _ _) (le_max_left _ _)
      · rw [Nat.cast_mul]
        exact mul_le_mul (le_max_right _ _) (le_max_right _ _) (Nat.cast_nonneg _) hpos₁.le
    have hlog_le : Real.log (max (1 : ℝ) ((c₁ m * c₂ m : ℕ) : ℝ)) ≤
        Real.log (max (1 : ℝ) (c₁ m : ℝ)) + Real.log (max (1 : ℝ) (c₂ m : ℝ)) := by
      rw [← Real.log_mul hpos₁.ne' hpos₂.ne']
      exact Real.log_le_log (lt_of_lt_of_le zero_lt_one (le_max_left _ _)) hmul_le
    rw [← add_div]
    exact div_le_div_of_nonneg_right hlog_le hm.le

/-- `SmallCover A B` means `A m` is covered by `c m` translates of `B m` with `D.IsSmall c`. -/
def SmallCover {G : MixedSubquotSeq D.NSeq} (A B : ∀ m, Finset (G.carrier m)) : Prop :=
  ∃ c : ℕ → ℕ, D.IsSmall c ∧ ∀ᶠ m in (D.U : Filter ℕ), CoversBy (c m) (A m) (B m)

lemma smallCover_refl {G : MixedSubquotSeq D.NSeq} (A : ∀ m, Finset (G.carrier m)) :
    D.SmallCover A A :=
  ⟨fun _ => 1, D.isSmall_one, Filter.Eventually.of_forall fun m => coversBy_refl (A m)⟩

lemma smallCover_of_subset {G : MixedSubquotSeq D.NSeq} {A B : ∀ m, Finset (G.carrier m)}
    (h : ∀ᶠ m in (D.U : Filter ℕ), A m ⊆ B m) : D.SmallCover A B :=
  ⟨fun _ => 1, D.isSmall_one, Filter.mem_of_superset h fun _ hm => coversBy_of_subset hm⟩

lemma smallCover_trans {G : MixedSubquotSeq D.NSeq} {A B C : ∀ m, Finset (G.carrier m)}
    (h₁ : D.SmallCover A B) (h₂ : D.SmallCover B C) : D.SmallCover A C := by
  rcases h₁ with ⟨c₁, hc₁, hcov₁⟩
  rcases h₂ with ⟨c₂, hc₂, hcov₂⟩
  exact ⟨fun m => c₁ m * c₂ m, D.isSmall_mul hc₁ hc₂,
    Filter.mem_of_superset (Filter.inter_mem hcov₁ hcov₂) fun _ ⟨h1, h2⟩ =>
      coversBy_trans h1 h2⟩

lemma smallCover_add {G : MixedSubquotSeq D.NSeq}
    {A₁ B₁ A₂ B₂ : ∀ m, Finset (G.carrier m)}
    (h₁ : D.SmallCover A₁ B₁) (h₂ : D.SmallCover A₂ B₂) :
    D.SmallCover (fun m => finsetAdd (A₁ m) (A₂ m)) (fun m => finsetAdd (B₁ m) (B₂ m)) := by
  rcases h₁ with ⟨c₁, hc₁, hcov₁⟩
  rcases h₂ with ⟨c₂, hc₂, hcov₂⟩
  exact ⟨fun m => c₁ m * c₂ m, D.isSmall_mul hc₁ hc₂,
    Filter.mem_of_superset (Filter.inter_mem hcov₁ hcov₂) fun _ ⟨h1, h2⟩ =>
      coversBy_add h1 h2⟩

lemma smallCover_image_hom {G H : MixedSubquotSeq D.NSeq}
    (f : ∀ m, G.carrier m →+ H.carrier m)
    {A B : ∀ m, Finset (G.carrier m)} (h : D.SmallCover A B) :
    D.SmallCover (fun m => (A m).image (f m)) (fun m => (B m).image (f m)) := by
  rcases h with ⟨c, hc, hcov⟩
  exact ⟨c, hc, Filter.mem_of_superset hcov fun m hm => coversBy_image_hom (f m) hm⟩

/-- Normalized log-cardinality ratio of a finite set sequence `A m ⊆ G.carrier m`. -/
noncomputable def setRatio (G : MixedSubquotSeq D.NSeq)
    (A : ∀ m, Finset (G.carrier m)) (m : ℕ) : ℝ :=
  Real.log ((A m).card : ℝ) / Real.log (D.kSeq m)

/-- Ultralimit size of a finite set sequence `A m ⊆ G.carrier m`. -/
noncomputable def setSize (G : MixedSubquotSeq D.NSeq)
    (A : ∀ m, Finset (G.carrier m)) : ℝ :=
  Filter.limUnder (D.U : Filter ℕ) (D.setRatio G A)

lemma setSize_tendsto (G : MixedSubquotSeq D.NSeq)
    (A : ∀ m, Finset (G.carrier m)) (hnonempty : ∀ᶠ m in (D.U : Filter ℕ), (A m).Nonempty) :
    Filter.Tendsto (D.setRatio G A) (D.U : Filter ℕ) (nhds (D.setSize G A)) := by
  have hmem : ∀ᶠ m in (D.U : Filter ℕ),
      D.setRatio G A m ∈ Set.Icc (0 : ℝ) ((G.rank : ℝ) * D.C_mod) := by
    filter_upwards [D.hr_pos, D.hN_log_le, hnonempty] with m hlog_pos hN_le hne
    have : NeZero (D.NSeq m) := ⟨(D.hN_pos m).ne'⟩
    have hcard_pos : 0 < (A m).card := Finset.card_pos.mpr hne
    have h1 : (1 : ℝ) ≤ ((A m).card : ℝ) := Nat.one_le_cast.mpr hcard_pos
    have hcard_le : (A m).card ≤ (D.NSeq m) ^ G.rank := by
      let _ := D.instFintypeCarrier G m
      calc (A m).card ≤ Fintype.card (G.carrier m) := Finset.card_le_univ (A m)
        _ = Nat.card (G.carrier m) := (Nat.card_eq_fintype_card).symm
        _ ≤ Nat.card (G.topSub m) :=
            Nat.card_le_card_of_surjective _ (QuotientAddGroup.mk'_surjective _)
        _ ≤ Nat.card (Fin G.rank → ZMod (D.NSeq m)) :=
            Nat.card_le_card_of_injective Subtype.val Subtype.val_injective
        _ = (D.NSeq m) ^ G.rank := by
            rw [Nat.card_eq_fintype_card, Fintype.card_fun, ZMod.card, Fintype.card_fin]
    have hlog_card : Real.log ((A m).card : ℝ) ≤ (G.rank : ℝ) * D.C_mod * Real.log (D.kSeq m) := by
      calc Real.log ((A m).card : ℝ)
          ≤ Real.log (((D.NSeq m : ℝ) ^ G.rank)) :=
            Real.log_le_log (Nat.cast_pos.mpr hcard_pos) (by exact_mod_cast hcard_le)
        _ = (G.rank : ℝ) * Real.log (D.NSeq m : ℝ) := Real.log_pow _ _
        _ ≤ (G.rank : ℝ) * (D.C_mod * Real.log (D.kSeq m)) :=
            mul_le_mul_of_nonneg_left hN_le (Nat.cast_nonneg _)
        _ = (G.rank : ℝ) * D.C_mod * Real.log (D.kSeq m) := by ring
    refine ⟨div_nonneg (Real.log_nonneg h1) hlog_pos.le, ?_⟩
    rw [setRatio, div_le_iff₀ hlog_pos]
    exact hlog_card
  have hcomp : IsCompact (Set.Icc (0 : ℝ) ((G.rank : ℝ) * D.C_mod)) := isCompact_Icc
  obtain ⟨L, _, hL⟩ := hcomp.ultrafilter_le_nhds (D.U.map (D.setRatio G A))
    (Filter.le_principal_iff.mpr hmem)
  have htend : Filter.Tendsto (D.setRatio G A) (D.U : Filter ℕ) (nhds L) := hL
  have heq : D.setSize G A = L := htend.limUnder_eq
  rwa [heq]

lemma setSize_nonneg (G : MixedSubquotSeq D.NSeq)
    (A : ∀ m, Finset (G.carrier m)) (hne : ∀ᶠ m in (D.U : Filter ℕ), (A m).Nonempty) :
    0 ≤ D.setSize G A := by
  refine ge_of_tendsto (D.setSize_tendsto G A hne) ?_
  filter_upwards [D.hr_pos, hne] with m hpos hm
  exact div_nonneg (Real.log_nonneg (Nat.one_le_cast.mpr (Finset.card_pos.mpr hm))) hpos.le

lemma setSize_mono_of_smallCover {G : MixedSubquotSeq D.NSeq}
    {A B : ∀ m, Finset (G.carrier m)}
    (hAne : ∀ᶠ m in (D.U : Filter ℕ), (A m).Nonempty)
    (hBne : ∀ᶠ m in (D.U : Filter ℕ), (B m).Nonempty)
    (hcov : D.SmallCover A B) : D.setSize G A ≤ D.setSize G B := by
  rcases hcov with ⟨c, hc, hcov⟩
  have hsum : Filter.Tendsto
      (fun m => Real.log (max 1 (c m) : ℝ) / Real.log (D.kSeq m) + D.setRatio G B m)
      (D.U : Filter ℕ) (nhds (0 + D.setSize G B)) :=
    hc.add (D.setSize_tendsto G B hBne)
  rw [zero_add] at hsum
  refine le_of_tendsto_of_tendsto (D.setSize_tendsto G A hAne) hsum ?_
  filter_upwards [D.hr_pos, hcov, hAne, hBne] with m hrpos hcm ha hb
  have ha_pos : (0 : ℝ) < ((A m).card : ℝ) := Nat.cast_pos.mpr (Finset.card_pos.mpr ha)
  have hb_pos : (0 : ℝ) < ((B m).card : ℝ) := Nat.cast_pos.mpr (Finset.card_pos.mpr hb)
  have hc_pos : (0 : ℝ) < max 1 (c m : ℝ) := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  have hcard : ((A m).card : ℝ) ≤ max (1 : ℝ) (c m : ℝ) * ((B m).card : ℝ) := by
    have h1 : ((A m).card : ℝ) ≤ (c m : ℝ) * ((B m).card : ℝ) := by
      exact_mod_cast coversBy_card_le hcm
    exact h1.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) hb_pos.le)
  have hlog : Real.log ((A m).card : ℝ) ≤
      Real.log (max (1 : ℝ) (c m : ℝ)) + Real.log ((B m).card : ℝ) := by
    rw [← Real.log_mul hc_pos.ne' hb_pos.ne']
    exact Real.log_le_log ha_pos hcard
  simp only [setRatio, ← add_div]
  exact div_le_div_of_nonneg_right hlog hrpos.le

lemma setSize_eq_of_card_eventually_eq {G₁ G₂ : MixedSubquotSeq D.NSeq}
    (A₁ : ∀ m, Finset (G₁.carrier m)) (A₂ : ∀ m, Finset (G₂.carrier m))
    (h1ne : ∀ᶠ m in (D.U : Filter ℕ), (A₁ m).Nonempty)
    (h2ne : ∀ᶠ m in (D.U : Filter ℕ), (A₂ m).Nonempty)
    (hcard : ∀ᶠ m in (D.U : Filter ℕ), (A₁ m).card = (A₂ m).card) :
    D.setSize G₁ A₁ = D.setSize G₂ A₂ := by
  have hev : D.setRatio G₁ A₁ =ᶠ[(D.U : Filter ℕ)] D.setRatio G₂ A₂ := by
    filter_upwards [hcard] with m hm
    simp [setRatio, hm]
  exact tendsto_nhds_unique (D.setSize_tendsto G₁ A₁ h1ne)
    ((D.setSize_tendsto G₂ A₂ h2ne).congr' hev.symm)

/-- Raw bounded-doubling symmetric set sequence on `G : MixedSubquotSeq D.NSeq`. -/
structure ApproxRaw (G : MixedSubquotSeq D.NSeq) where
  sets : ∀ m, Finset (G.carrier m)
  zero_mem : ∀ m, (0 : G.carrier m) ∈ sets m
  symm : ∀ m, ∀ x ∈ sets m, -x ∈ sets m
  doubling : D.SmallCover (fun m => finsetAdd (sets m) (sets m)) sets

lemma ApproxRaw.nonempty {D : BoxWireScaleData} {G : MixedSubquotSeq D.NSeq} (S : D.ApproxRaw G) :
    ∀ᶠ m in (D.U : Filter ℕ), (S.sets m).Nonempty :=
  Filter.Eventually.of_forall fun m => ⟨0, S.zero_mem m⟩

lemma ApproxRaw.triple_smallCover {D : BoxWireScaleData} {G : MixedSubquotSeq D.NSeq} (S : D.ApproxRaw G) :
    D.SmallCover (fun m => finsetAdd (finsetAdd (S.sets m) (S.sets m)) (S.sets m)) S.sets :=
  D.smallCover_trans (D.smallCover_add S.doubling (D.smallCover_refl S.sets)) S.doubling

lemma ApproxRaw.quad_smallCover {D : BoxWireScaleData} {G : MixedSubquotSeq D.NSeq} (S : D.ApproxRaw G) :
    D.SmallCover (fun m => finsetAdd (finsetAdd (S.sets m) (S.sets m))
      (finsetAdd (S.sets m) (S.sets m))) S.sets :=
  D.smallCover_trans (D.smallCover_add S.doubling S.doubling) S.doubling

lemma ApproxRaw.iterAdd_smallCover {D : BoxWireScaleData} {G : MixedSubquotSeq D.NSeq}
    (S : D.ApproxRaw G) :
    ∀ k : ℕ, D.SmallCover (fun m => iterAdd k (S.sets m)) S.sets
  | 0 => D.smallCover_of_subset (Filter.Eventually.of_forall fun m =>
      Finset.singleton_subset_iff.mpr (S.zero_mem m))
  | k + 1 => D.smallCover_trans
      (D.smallCover_add (S.iterAdd_smallCover k) (D.smallCover_refl S.sets)) S.doubling

/-- Strictness of size on comparable bounded-doubling symmetric states (Ruzsa covering). -/
lemma ApproxRaw.smallCover_rev_of_size_eq {D : BoxWireScaleData} {G : MixedSubquotSeq D.NSeq}
    (S T : D.ApproxRaw G) (hle : D.SmallCover S.sets T.sets)
    (hsz : D.setSize G S.sets = D.setSize G T.sets) :
    D.SmallCover T.sets S.sets := by
  have hST_cov : D.SmallCover (fun m => finsetAdd (T.sets m) (S.sets m)) T.sets :=
    D.smallCover_trans (D.smallCover_add (D.smallCover_refl T.sets) hle) T.doubling
  have hST_ne : ∀ᶠ m in (D.U : Filter ℕ), (finsetAdd (T.sets m) (S.sets m)).Nonempty :=
    Filter.Eventually.of_forall fun m =>
      ⟨0, mem_finsetAdd.mpr ⟨0, T.zero_mem m, 0, S.zero_mem m, add_zero 0⟩⟩
  have hST_le : D.setSize G (fun m => finsetAdd (T.sets m) (S.sets m)) ≤ D.setSize G S.sets := by
    rw [hsz]
    exact D.setSize_mono_of_smallCover hST_ne T.nonempty hST_cov
  have hS_le_ST : D.setSize G S.sets ≤ D.setSize G (fun m => finsetAdd (T.sets m) (S.sets m)) :=
    D.setSize_mono_of_smallCover S.nonempty hST_ne
      (D.smallCover_of_subset (Filter.Eventually.of_forall fun m s hs =>
        mem_finsetAdd.mpr ⟨0, T.zero_mem m, s, hs, zero_add s⟩))
  have hST_eq : D.setSize G (fun m => finsetAdd (T.sets m) (S.sets m)) = D.setSize G S.sets :=
    le_antisymm hST_le hS_le_ST
  have hruz := fun m => ruzsa_covering_lemma (S.sets m) (T.sets m) (S.zero_mem m) (S.symm m)
  let X : ∀ m, Finset (G.carrier m) := fun m => Classical.choose (hruz m)
  have hX_spec : ∀ m, X m ⊆ T.sets m ∧ (X m).card * (S.sets m).card ≤ (finsetAdd (T.sets m) (S.sets m)).card ∧
      CoversBy (X m).card (T.sets m) (finsetAdd (S.sets m) (S.sets m)) :=
    fun m => Classical.choose_spec (hruz m)
  have hX_small : D.IsSmall (fun m => (X m).card) := by
    unfold IsSmall
    have hdiff : Filter.Tendsto
        (fun m => D.setRatio G (fun k => finsetAdd (T.sets k) (S.sets k)) m - D.setRatio G S.sets m)
        (D.U : Filter ℕ) (nhds 0) := by
      have hsub := (D.setSize_tendsto G _ hST_ne).sub (D.setSize_tendsto G S.sets S.nonempty)
      simpa [hST_eq] using hsub
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hdiff ?_ ?_
    · filter_upwards [D.hr_pos] with m hm
      exact div_nonneg (Real.log_nonneg (le_max_left _ _)) hm.le
    · filter_upwards [D.hr_pos] with m hm
      have hS_pos : (0 : ℝ) < ((S.sets m).card : ℝ) :=
        Nat.cast_pos.mpr (Finset.card_pos.mpr ⟨0, S.zero_mem m⟩)
      have hS_le_TS : ((S.sets m).card : ℝ) ≤ ((finsetAdd (T.sets m) (S.sets m)).card : ℝ) :=
        Nat.cast_le.mpr (Finset.card_le_card fun s hs =>
          mem_finsetAdd.mpr ⟨0, T.zero_mem m, s, hs, zero_add s⟩)
      have hmax_mul : max (1 : ℝ) ((X m).card : ℝ) * ((S.sets m).card : ℝ) ≤
          ((finsetAdd (T.sets m) (S.sets m)).card : ℝ) := by
        rcases max_cases (1 : ℝ) ((X m).card : ℝ) with ⟨h1, _⟩ | ⟨h2, _⟩
        · rw [h1, one_mul]; exact hS_le_TS
        · rw [h2]; exact_mod_cast (hX_spec m).2.1
      have hlog : Real.log (max (1 : ℝ) ((X m).card : ℝ)) ≤
          Real.log ((finsetAdd (T.sets m) (S.sets m)).card : ℝ) - Real.log ((S.sets m).card : ℝ) := by
        have hposX : (0 : ℝ) < max 1 ((X m).card : ℝ) := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
        have h1 := Real.log_le_log (mul_pos hposX hS_pos) hmax_mul
        rw [Real.log_mul hposX.ne' hS_pos.ne'] at h1
        linarith
      simp only [setRatio, ← sub_div]
      exact div_le_div_of_nonneg_right hlog hm.le
  have hT_2S : D.SmallCover T.sets (fun m => finsetAdd (S.sets m) (S.sets m)) :=
    ⟨fun m => (X m).card, hX_small, Filter.Eventually.of_forall fun m => (hX_spec m).2.2⟩
  exact D.smallCover_trans hT_2S S.doubling

/-- Image of an `ApproxRaw` state under a homomorphism sequence `f : G →+ H`. -/
noncomputable def ApproxRaw.imageHom {D : BoxWireScaleData} {G H : MixedSubquotSeq D.NSeq}
    (S : D.ApproxRaw G) (f : ∀ m, G.carrier m →+ H.carrier m) : D.ApproxRaw H where
  sets m := (S.sets m).image (f m)
  zero_mem m := Finset.mem_image.mpr ⟨0, S.zero_mem m, map_zero (f m)⟩
  symm m y hy := by
    rcases Finset.mem_image.mp hy with ⟨x, hx, rfl⟩
    exact Finset.mem_image.mpr ⟨-x, S.symm m x hx, map_neg (f m) x⟩
  doubling := by
    have himg := D.smallCover_image_hom f S.doubling
    have heq : (fun m => finsetAdd ((S.sets m).image (f m)) ((S.sets m).image (f m))) =
        (fun m => (finsetAdd (S.sets m) (S.sets m)).image (f m)) :=
      funext fun m => (finsetAdd_image_hom (f m) (S.sets m) (S.sets m)).symm
    simpa [heq] using himg

/-- Preimage-of-double restriction `f⁻¹(2T)` of an `ApproxRaw` state along any homomorphism sequence `f`. -/
noncomputable def ApproxRaw.restrictHom {D : BoxWireScaleData} {H G : MixedSubquotSeq D.NSeq}
    (T : D.ApproxRaw G) (f : ∀ m, H.carrier m →+ G.carrier m) : D.ApproxRaw H where
  sets m :=
    let _ := D.instFintypeCarrier H m
    Finset.univ.filter (fun h : H.carrier m => f m h ∈ finsetAdd (T.sets m) (T.sets m))
  zero_mem m := by
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, map_zero]
    exact mem_finsetAdd.mpr ⟨0, T.zero_mem m, 0, T.zero_mem m, add_zero 0⟩
  symm m h hh := by
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hh ⊢
    rcases mem_finsetAdd.mp hh with ⟨t₁, ht₁, t₂, ht₂, hEq⟩
    rw [map_neg, ← hEq, neg_add]
    exact mem_finsetAdd.mpr ⟨-t₁, T.symm m t₁ ht₁, -t₂, T.symm m t₂ ht₂, rfl⟩
  doubling := by
    rcases T.quad_smallCover with ⟨c, hc, hcov⟩
    refine ⟨c, hc, ?_⟩
    filter_upwards [hcov] with m hcm
    let _ := D.instFintypeCarrier H m
    let A := finsetAdd
      (Finset.univ.filter (fun h : H.carrier m => f m h ∈ finsetAdd (T.sets m) (T.sets m)))
      (Finset.univ.filter (fun h : H.carrier m => f m h ∈ finsetAdd (T.sets m) (T.sets m)))
    have hsub : A.image (f m) ⊆ finsetAdd (finsetAdd (T.sets m) (T.sets m))
        (finsetAdd (T.sets m) (T.sets m)) := by
      intro g hg
      rcases Finset.mem_image.mp hg with ⟨h, hh, rfl⟩
      rcases mem_finsetAdd.mp hh with ⟨h₁, hh₁, h₂, hh₂, rfl⟩
      rw [map_add]
      exact mem_finsetAdd.mpr ⟨f m h₁, (Finset.mem_filter.mp hh₁).2,
        f m h₂, (Finset.mem_filter.mp hh₂).2, rfl⟩
    exact coversBy_preimage_double (f m) (T.symm m) (coversBy_mono_left hsub hcm)

lemma ApproxRaw.restrictHom_mono {D : BoxWireScaleData} {H G : MixedSubquotSeq D.NSeq}
    (f : ∀ m, H.carrier m →+ G.carrier m) {T₁ T₂ : D.ApproxRaw G}
    (hT : D.SmallCover T₁.sets T₂.sets) :
    D.SmallCover (T₁.restrictHom f).sets (T₂.restrictHom f).sets := by
  have h2T : D.SmallCover (fun m => finsetAdd (T₁.sets m) (T₁.sets m)) T₂.sets :=
    D.smallCover_trans T₁.doubling hT
  rcases h2T with ⟨c, hc, hcov⟩
  refine ⟨c, hc, ?_⟩
  filter_upwards [hcov] with m hcm
  let _ := D.instFintypeCarrier H m
  have hsub : ((T₁.restrictHom f).sets m).image (f m) ⊆ finsetAdd (T₁.sets m) (T₁.sets m) := by
    intro g hg
    rcases Finset.mem_image.mp hg with ⟨h, hh, rfl⟩
    exact (Finset.mem_filter.mp hh).2
  exact coversBy_preimage_double (f m) (T₂.symm m) (coversBy_mono_left hsub hcm)

lemma ApproxRaw.restrictHom_arrow_iff {D : BoxWireScaleData} {K H G : MixedSubquotSeq D.NSeq}
    (Y : D.ApproxRaw K) (i : ∀ m, H.carrier m →+ G.carrier m)
    (a : ∀ m, K.carrier m →+ H.carrier m) (Z : D.ApproxRaw G) :
    D.SmallCover (Y.imageHom a).sets (Z.restrictHom i).sets ↔
      D.SmallCover (Y.imageHom (fun m => (i m).comp (a m))).sets Z.sets := by
  constructor
  · intro h
    have himg := D.smallCover_image_hom i h
    have hcomp : (fun m => ((Y.imageHom a).sets m).image (i m)) =
        (Y.imageHom (fun m => (i m).comp (a m))).sets := funext fun m => by
      dsimp [ApproxRaw.imageHom]
      rw [Finset.image_image]
    have hsub : D.SmallCover (fun m => ((Z.restrictHom i).sets m).image (i m))
        (fun m => finsetAdd (Z.sets m) (Z.sets m)) :=
      D.smallCover_of_subset (Filter.Eventually.of_forall fun m g hg => by
        rcases Finset.mem_image.mp hg with ⟨h, hh, rfl⟩
        exact (Finset.mem_filter.mp hh).2)
    rw [hcomp] at himg
    exact D.smallCover_trans himg (D.smallCover_trans hsub Z.doubling)
  · intro h
    rcases h with ⟨c, hc, hcov⟩
    refine ⟨c, hc, ?_⟩
    filter_upwards [hcov] with m hcm
    let _ := D.instFintypeCarrier H m
    have heq : ((Y.imageHom a).sets m).image (i m) =
        (Y.imageHom (fun k => (i k).comp (a k))).sets m := by
      dsimp [ApproxRaw.imageHom]
      rw [Finset.image_image]
    rw [← heq] at hcm
    exact coversBy_preimage_double (i m) (Z.symm m) hcm

/-- Cold raw state `{0}` and hot raw state `Finset.univ`. -/
noncomputable def coldRaw (G : MixedSubquotSeq D.NSeq) : D.ApproxRaw G where
  sets _ := {0}
  zero_mem _ := Finset.mem_singleton_self 0
  symm _ x hx := by rw [Finset.mem_singleton.mp hx, neg_zero]; exact Finset.mem_singleton_self 0
  doubling := D.smallCover_of_subset (Filter.Eventually.of_forall fun m x hx => by
    rcases mem_finsetAdd.mp hx with ⟨a, ha, b, hb, rfl⟩
    rw [Finset.mem_singleton.mp ha, Finset.mem_singleton.mp hb, add_zero]
    exact Finset.mem_singleton_self 0)

noncomputable def hotRaw (G : MixedSubquotSeq D.NSeq) : D.ApproxRaw G where
  sets m := let _ := D.instFintypeCarrier G m; Finset.univ
  zero_mem m := let _ := D.instFintypeCarrier G m; Finset.mem_univ 0
  symm m x _ := let _ := D.instFintypeCarrier G m; Finset.mem_univ (-x)
  doubling := D.smallCover_of_subset (Filter.Eventually.of_forall fun m _ _ => by
    let _ := D.instFintypeCarrier G m; exact Finset.mem_univ _)

/-- `Type 0` entry at scale `m` for `MixedSubquotSeq D.NSeq`. -/
abbrev EntryAt (m : ℕ) : Type :=
  Σ r : ℕ, { p : AddSubgroup (Fin r → ZMod (D.NSeq m)) × AddSubgroup (Fin r → ZMod (D.NSeq m)) //
    p.2 ≤ p.1 }

abbrev entryCarrier {m : ℕ} (e : D.EntryAt m) : Type :=
  ↥e.2.1.1 ⧸ e.2.1.2.addSubgroupOf e.2.1.1

def entryOf (G : MixedSubquotSeq D.NSeq) (m : ℕ) : D.EntryAt m :=
  ⟨G.rank, ⟨(G.topSub m, G.botSub m), G.hbot_le m⟩⟩

def ObjRel (G₁ G₂ : MixedSubquotSeq D.NSeq) : Prop :=
  ∃ m₀ : ℕ, ∀ m, m₀ ≤ m → D.entryOf G₁ m = D.entryOf G₂ m

def objSetoid : Setoid (MixedSubquotSeq D.NSeq) where
  r := D.ObjRel
  iseqv :=
    ⟨fun _ => ⟨0, fun _ _ => rfl⟩,
     fun ⟨m₀, h⟩ => ⟨m₀, fun m hm => (h m hm).symm⟩,
     fun ⟨m₁, h₁⟩ ⟨m₂, h₂⟩ => ⟨max m₁ m₂, fun m hm =>
       (h₁ m ((le_max_left _ _).trans hm)).trans (h₂ m ((le_max_right _ _).trans hm))⟩⟩

def castEntry {m : ℕ} {e₁ e₂ : D.EntryAt m} (h : e₁ = e₂) :
    D.entryCarrier e₁ →+ D.entryCarrier e₂ := by
  cases h; exact AddMonoidHom.id _

lemma castEntry_comp {m : ℕ} {e₁ e₂ e₃ : D.EntryAt m} (h₁ : e₁ = e₂) (h₂ : e₂ = e₃) :
    (D.castEntry h₂).comp (D.castEntry h₁) = D.castEntry (h₁.trans h₂) := by
  cases h₁; cases h₂; rfl

noncomputable def castHomAt (G₁ G₂ : MixedSubquotSeq D.NSeq) (m : ℕ) :
    G₁.carrier m →+ G₂.carrier m :=
  @dite (G₁.carrier m →+ G₂.carrier m) (D.entryOf G₁ m = D.entryOf G₂ m) (Classical.propDecidable _)
    (fun h => D.castEntry h) (fun _ => 0)

lemma castHomAt_eq_castEntry {G₁ G₂ : MixedSubquotSeq D.NSeq} {m : ℕ}
    (h : D.entryOf G₁ m = D.entryOf G₂ m) :
    D.castHomAt G₁ G₂ m = D.castEntry h :=
  @dite_eq_left_of_eq_true (G₁.carrier m →+ G₂.carrier m) (D.entryOf G₁ m = D.entryOf G₂ m)
    (Classical.propDecidable _) (fun h => D.castEntry h) (fun _ => 0) (eq_true h)

lemma castHomAt_self (G : MixedSubquotSeq D.NSeq) (m : ℕ) :
    D.castHomAt G G m = AddMonoidHom.id (G.carrier m) := by
  rw [D.castHomAt_eq_castEntry rfl]; rfl

lemma castHomAt_comp_of_eq {G₁ G₂ G₃ : MixedSubquotSeq D.NSeq} {m : ℕ}
    (h₁₂ : D.entryOf G₁ m = D.entryOf G₂ m) (h₂₃ : D.entryOf G₂ m = D.entryOf G₃ m) :
    (D.castHomAt G₂ G₃ m).comp (D.castHomAt G₁ G₂ m) = D.castHomAt G₁ G₃ m := by
  rw [D.castHomAt_eq_castEntry h₁₂, D.castHomAt_eq_castEntry h₂₃,
      D.castHomAt_eq_castEntry (h₁₂.trans h₂₃)]
  exact D.castEntry_comp h₁₂ h₂₃

lemma castHomAt_bijective_of_eq {G₁ G₂ : MixedSubquotSeq D.NSeq} {m : ℕ}
    (h₁₂ : D.entryOf G₁ m = D.entryOf G₂ m) :
    Function.Bijective (D.castHomAt G₁ G₂ m) := by
  have hL := D.castHomAt_comp_of_eq h₁₂ h₁₂.symm
  have hR := D.castHomAt_comp_of_eq h₁₂.symm h₁₂
  rw [D.castHomAt_self] at hL hR
  exact ⟨Function.LeftInverse.injective (fun x => DFunLike.congr_fun hL x),
    Function.RightInverse.surjective (fun y => DFunLike.congr_fun hR y)⟩

lemma castEntry_ker_entryOf {G₁ G₂ H₁ H₂ : MixedSubquotSeq D.NSeq} {m : ℕ}
    (hG : D.entryOf G₁ m = D.entryOf G₂ m) (hH : D.entryOf H₁ m = D.entryOf H₂ m)
    (f : ∀ k, G₂.carrier k →+ H₂.carrier k)
    (φ : ∀ k, G₁.carrier k →+ H₁.carrier k)
    (hφ : φ m = (D.castEntry hH.symm).comp ((f m).comp (D.castEntry hG))) :
    D.entryOf (G₁.kerSeq φ) m = D.entryOf (G₂.kerSeq f) m := by
  have helper : ∀ {eG₁ eG₂ eH₁ eH₂ : D.EntryAt m} (heG : eG₁ = eG₂) (heH : eH₁ = eH₂)
      (g : D.entryCarrier eG₂ →+ D.entryCarrier eH₂)
      (ψ : D.entryCarrier eG₁ →+ D.entryCarrier eH₁)
      (_hψ : ψ = (D.castEntry heH.symm).comp (g.comp (D.castEntry heG))),
      (⟨eG₁.1, ⟨(((ψ.ker.comap (QuotientAddGroup.mk' (eG₁.2.1.2.addSubgroupOf eG₁.2.1.1))).map eG₁.2.1.1.subtype),
        eG₁.2.1.2), fun y hy => ⟨⟨y, eG₁.2.2 hy⟩, by
          change ψ (QuotientAddGroup.mk' _ ⟨y, eG₁.2.2 hy⟩) = 0
          have h0 : QuotientAddGroup.mk' (eG₁.2.1.2.addSubgroupOf eG₁.2.1.1) ⟨y, eG₁.2.2 hy⟩ = 0 :=
            (QuotientAddGroup.eq_zero_iff (⟨y, eG₁.2.2 hy⟩ : eG₁.2.1.1)).mpr hy
          rw [h0, map_zero], rfl⟩⟩⟩ : D.EntryAt m) =
      ⟨eG₂.1, ⟨(((g.ker.comap (QuotientAddGroup.mk' (eG₂.2.1.2.addSubgroupOf eG₂.2.1.1))).map eG₂.2.1.1.subtype),
        eG₂.2.1.2), fun y hy => ⟨⟨y, eG₂.2.2 hy⟩, by
          change g (QuotientAddGroup.mk' _ ⟨y, eG₂.2.2 hy⟩) = 0
          have h0 : QuotientAddGroup.mk' (eG₂.2.1.2.addSubgroupOf eG₂.2.1.1) ⟨y, eG₂.2.2 hy⟩ = 0 :=
            (QuotientAddGroup.eq_zero_iff (⟨y, eG₂.2.2 hy⟩ : eG₂.2.1.1)).mpr hy
          rw [h0, map_zero], rfl⟩⟩⟩ := by
    intro eG₁ eG₂ eH₁ eH₂ heG heH g ψ hψ
    cases heG; cases heH
    have hψg : ψ = g := by rw [hψ]; apply AddMonoidHom.ext; intro x; rfl
    subst hψg; rfl
  exact helper hG hH (f m) (φ m) hφ

lemma castEntry_ker_incl {G₁ G₂ H₁ H₂ : MixedSubquotSeq D.NSeq} {m : ℕ}
    (hG : D.entryOf G₁ m = D.entryOf G₂ m) (hH : D.entryOf H₁ m = D.entryOf H₂ m)
    (f : ∀ k, G₂.carrier k →+ H₂.carrier k)
    (φ : ∀ k, G₁.carrier k →+ H₁.carrier k)
    (hφ : φ m = (D.castEntry hH.symm).comp ((f m).comp (D.castEntry hG)))
    (hK : D.entryOf (G₁.kerSeq φ) m = D.entryOf (G₂.kerSeq f) m)
    (x : (G₁.kerSeq φ).carrier m) :
    D.castEntry hG.symm (G₂.kerIncl f m (D.castEntry hK x)) = G₁.kerIncl φ m x := by
  have helper : ∀ {eG₁ eG₂ eH₁ eH₂ : D.EntryAt m} (heG : eG₁ = eG₂) (heH : eH₁ = eH₂)
      (g : D.entryCarrier eG₂ →+ D.entryCarrier eH₂)
      (ψ : D.entryCarrier eG₁ →+ D.entryCarrier eH₁)
      (_hψ : ψ = (D.castEntry heH.symm).comp (g.comp (D.castEntry heG))),
      let K₁ : D.EntryAt m :=
        ⟨eG₁.1, ⟨(((ψ.ker.comap (QuotientAddGroup.mk' (eG₁.2.1.2.addSubgroupOf eG₁.2.1.1))).map eG₁.2.1.1.subtype),
          eG₁.2.1.2), fun y hy => ⟨⟨y, eG₁.2.2 hy⟩, by
            change ψ (QuotientAddGroup.mk' _ ⟨y, eG₁.2.2 hy⟩) = 0
            have h0 : QuotientAddGroup.mk' (eG₁.2.1.2.addSubgroupOf eG₁.2.1.1) ⟨y, eG₁.2.2 hy⟩ = 0 :=
              (QuotientAddGroup.eq_zero_iff (⟨y, eG₁.2.2 hy⟩ : eG₁.2.1.1)).mpr hy
            rw [h0, map_zero], rfl⟩⟩⟩
      let K₂ : D.EntryAt m :=
        ⟨eG₂.1, ⟨(((g.ker.comap (QuotientAddGroup.mk' (eG₂.2.1.2.addSubgroupOf eG₂.2.1.1))).map eG₂.2.1.1.subtype),
          eG₂.2.1.2), fun y hy => ⟨⟨y, eG₂.2.2 hy⟩, by
            change g (QuotientAddGroup.mk' _ ⟨y, eG₂.2.2 hy⟩) = 0
            have h0 : QuotientAddGroup.mk' (eG₂.2.1.2.addSubgroupOf eG₂.2.1.1) ⟨y, eG₂.2.2 hy⟩ = 0 :=
              (QuotientAddGroup.eq_zero_iff (⟨y, eG₂.2.2 hy⟩ : eG₂.2.1.1)).mpr hy
            rw [h0, map_zero], rfl⟩⟩⟩
      ∀ (heK : K₁ = K₂) (x : D.entryCarrier K₁),
        D.castEntry heG.symm
          (QuotientAddGroup.lift (K₂.2.1.2.addSubgroupOf K₂.2.1.1)
            ((QuotientAddGroup.mk' (eG₂.2.1.2.addSubgroupOf eG₂.2.1.1)).comp
              (AddSubgroup.inclusion (fun _ ⟨u, _, hu⟩ => hu ▸ u.2)))
            (fun u hu => (QuotientAddGroup.eq_zero_iff _).mpr hu)
            (D.castEntry heK x)) =
        QuotientAddGroup.lift (K₁.2.1.2.addSubgroupOf K₁.2.1.1)
          ((QuotientAddGroup.mk' (eG₁.2.1.2.addSubgroupOf eG₁.2.1.1)).comp
            (AddSubgroup.inclusion (fun _ ⟨u, _, hu⟩ => hu ▸ u.2)))
          (fun u hu => (QuotientAddGroup.eq_zero_iff _).mpr hu) x := by
    intro eG₁ eG₂ eH₁ eH₂ heG heH g ψ hψ K₁ K₂ heK x
    cases heG; cases heH
    have hψg : ψ = g := by rw [hψ]; apply AddMonoidHom.ext; intro z; rfl
    subst hψg; rfl
  exact helper hG hH (f m) (φ m) hφ hK x

lemma castHomAt_ker_objRel {G H : MixedSubquotSeq D.NSeq}
    (f : ∀ m, G.carrier m →+ H.carrier m) :
    let G_out := Quotient.out (Quotient.mk D.objSetoid G)
    let H_out := Quotient.out (Quotient.mk D.objSetoid H)
    let φ : ∀ m, G_out.carrier m →+ H_out.carrier m := fun m =>
      (D.castHomAt H H_out m).comp ((f m).comp (D.castHomAt G_out G m))
    D.ObjRel (G_out.kerSeq φ) (G.kerSeq f) := by
  intro G_out H_out φ
  rcases Quotient.exact (Quotient.out_eq (Quotient.mk D.objSetoid G)) with ⟨mG, hmG⟩
  rcases Quotient.exact (Quotient.out_eq (Quotient.mk D.objSetoid H)) with ⟨mH, hmH⟩
  refine ⟨max mG mH, fun m hm => ?_⟩
  have hGm := hmG m ((le_max_left _ _).trans hm)
  have hHm := hmH m ((le_max_right _ _).trans hm)
  exact D.castEntry_ker_entryOf hGm hHm f φ (by
    dsimp only [φ]
    rw [D.castHomAt_eq_castEntry hGm, D.castHomAt_eq_castEntry hHm.symm]
    rfl)

def homSetoid (G H : MixedSubquotSeq D.NSeq) :
    Setoid (∀ m, G.carrier m →+ H.carrier m) where
  r f g := ∃ m₀ : ℕ, ∀ m, m₀ ≤ m → f m = g m
  iseqv :=
    ⟨fun _ => ⟨0, fun _ _ => rfl⟩,
     fun ⟨m₀, h⟩ => ⟨m₀, fun m hm => (h m hm).symm⟩,
     fun ⟨m₁, h₁⟩ ⟨m₂, h₂⟩ => ⟨max m₁ m₂, fun m hm =>
       (h₁ m ((le_max_left _ _).trans hm)).trans (h₂ m ((le_max_right _ _).trans hm))⟩⟩

def stateSetoid (G : MixedSubquotSeq D.NSeq) : Setoid (D.ApproxRaw G) where
  r S T := D.SmallCover S.sets T.sets ∧ D.SmallCover T.sets S.sets
  iseqv :=
    ⟨fun S => ⟨D.smallCover_refl S.sets, D.smallCover_refl S.sets⟩,
     fun h => ⟨h.2, h.1⟩,
     fun h₁ h₂ => ⟨D.smallCover_trans h₁.1 h₂.1, D.smallCover_trans h₂.2 h₁.2⟩⟩

lemma kerSeq_objRel_of_eventual_eq {G H : MixedSubquotSeq D.NSeq}
    {f₁ f₂ : ∀ m, G.carrier m →+ H.carrier m}
    (hf : ∃ m₀ : ℕ, ∀ m, m₀ ≤ m → f₁ m = f₂ m) :
    D.ObjRel (G.kerSeq f₁) (G.kerSeq f₂) := by
  rcases hf with ⟨m₀, hm₀⟩
  refine ⟨m₀, fun m hm => ?_⟩
  have hfm : f₁ m = f₂ m := hm₀ m hm
  have hker : G.kerSub f₁ m = G.kerSub f₂ m := by simp [MixedSubquotSeq.kerSub, hfm]
  exact Sigma.ext rfl (heq_of_eq (Subtype.ext (Prod.ext hker rfl)))

noncomputable def transportState (G₁ G₂ : MixedSubquotSeq D.NSeq)
    (S : Quotient (D.stateSetoid G₁)) : Quotient (D.stateSetoid G₂) :=
  Quotient.liftOn S (fun S => Quotient.mk (D.stateSetoid G₂) (S.imageHom (D.castHomAt G₁ G₂)))
    (fun _ _ h => Quotient.sound
      ⟨D.smallCover_image_hom (D.castHomAt G₁ G₂) h.1,
       D.smallCover_image_hom (D.castHomAt G₁ G₂) h.2⟩)

lemma transportState_setSize {G₁ G₂ : MixedSubquotSeq D.NSeq} (h : D.ObjRel G₁ G₂)
    (S : D.ApproxRaw G₁) :
    D.setSize G₂ (S.imageHom (D.castHomAt G₁ G₂)).sets = D.setSize G₁ S.sets := by
  rcases h with ⟨m₀, hm₀⟩
  refine D.setSize_eq_of_card_eventually_eq _ _ (S.imageHom _).nonempty S.nonempty ?_
  filter_upwards [D.hU_atTop (Filter.Ici_mem_atTop m₀)] with m hm
  have hinj := (D.castHomAt_bijective_of_eq (hm₀ m hm)).1
  exact Finset.card_image_of_injective (S.sets m) hinj

lemma piMixedIdx_lt {d R r : ℕ} (i : Fin d) (j : Fin r) (hr : r ≤ R) :
    i.val * R + j.val < d * R := by
  have h1 : i.val * R + j.val < i.val * R + R := Nat.add_lt_add_left (lt_of_lt_of_le j.isLt hr) _
  have h2 : i.val * R + R = (i.val + 1) * R := by ring
  have h3 : (i.val + 1) * R ≤ d * R := Nat.mul_le_mul_right R i.isLt
  omega

/-- Finite product `MixedSubquotSeq` of `d` sequences `G : Fin d → MixedSubquotSeq D.NSeq`. -/
def piMixedSeq {d : ℕ} (G : Fin d → MixedSubquotSeq D.NSeq) : MixedSubquotSeq D.NSeq where
  rank := d * (Finset.univ.sup (fun i : Fin d => (G i).rank))
  topSub m :=
    { carrier := { v | ∀ (i : Fin d),
        (fun j : Fin (G i).rank => v ⟨i.val * (Finset.univ.sup fun k => (G k).rank) + j.val,
          piMixedIdx_lt i j (Finset.le_sup (f := fun k : Fin d => (G k).rank) (Finset.mem_univ i))⟩) ∈
          (G i).topSub m ∧
        ∀ (j : Fin (Finset.univ.sup fun k => (G k).rank)), (G i).rank ≤ j.val →
          v ⟨i.val * (Finset.univ.sup fun k => (G k).rank) + j.val,
            piMixedIdx_lt i j le_rfl⟩ = 0 }
      zero_mem' := fun i => ⟨((G i).topSub m).zero_mem, fun _ _ => rfl⟩
      add_mem' := fun ha hb i => ⟨((G i).topSub m).add_mem (ha i).1 (hb i).1,
        fun j hj => by simp only [Pi.add_apply, (ha i).2 j hj, (hb i).2 j hj, add_zero]⟩
      neg_mem' := fun ha i => ⟨((G i).topSub m).neg_mem (ha i).1,
        fun j hj => by simp only [Pi.neg_apply, (ha i).2 j hj, neg_zero]⟩ }
  botSub m :=
    { carrier := { v | ∀ (i : Fin d),
        (fun j : Fin (G i).rank => v ⟨i.val * (Finset.univ.sup fun k => (G k).rank) + j.val,
          piMixedIdx_lt i j (Finset.le_sup (f := fun k : Fin d => (G k).rank) (Finset.mem_univ i))⟩) ∈
          (G i).botSub m ∧
        ∀ (j : Fin (Finset.univ.sup fun k => (G k).rank)), (G i).rank ≤ j.val →
          v ⟨i.val * (Finset.univ.sup fun k => (G k).rank) + j.val,
            piMixedIdx_lt i j le_rfl⟩ = 0 }
      zero_mem' := fun i => ⟨((G i).botSub m).zero_mem, fun _ _ => rfl⟩
      add_mem' := fun ha hb i => ⟨((G i).botSub m).add_mem (ha i).1 (hb i).1,
        fun j hj => by simp only [Pi.add_apply, (ha i).2 j hj, (hb i).2 j hj, add_zero]⟩
      neg_mem' := fun ha i => ⟨((G i).botSub m).neg_mem (ha i).1,
        fun j hj => by simp only [Pi.neg_apply, (ha i).2 j hj, neg_zero]⟩ }
  hbot_le m v hv i := ⟨(G i).hbot_le m (hv i).1, (hv i).2⟩

def piMixedProj {d : ℕ} (G : Fin d → MixedSubquotSeq D.NSeq) (m : ℕ) (i : Fin d) :
    (D.piMixedSeq G).carrier m →+ (G i).carrier m :=
  QuotientAddGroup.lift (((D.piMixedSeq G).botSub m).addSubgroupOf ((D.piMixedSeq G).topSub m))
    ((QuotientAddGroup.mk' (((G i).botSub m).addSubgroupOf ((G i).topSub m))).comp
      { toFun := fun v => ⟨fun j : Fin (G i).rank =>
          v.1 ⟨i.val * (Finset.univ.sup fun k => (G k).rank) + j.val,
            piMixedIdx_lt i j (Finset.le_sup (f := fun k : Fin d => (G k).rank) (Finset.mem_univ i))⟩,
          (v.2 i).1⟩
        map_zero' := by apply Subtype.ext; rfl
        map_add' := fun _ _ => by apply Subtype.ext; rfl })
    (fun v hv => (QuotientAddGroup.eq_zero_iff _).mpr (hv i).1)

/-- Canonical `d`-fold Cartesian product raw state on `piMixedSeq G`. -/
noncomputable def piApproxRaw {d : ℕ} (G : Fin d → MixedSubquotSeq D.NSeq)
    (Z : ∀ i, D.ApproxRaw (G i)) : D.ApproxRaw (D.piMixedSeq G) where
  sets m :=
    let _ := D.instFintypeCarrier (D.piMixedSeq G) m
    Finset.univ.filter (fun x => ∀ i : Fin d, D.piMixedProj G m i x ∈ (Z i).sets m)
  zero_mem m := by
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, map_zero]
    exact fun i => (Z i).zero_mem m
  symm m x hx := by
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢
    exact fun i => by rw [map_neg]; exact (Z i).symm m _ (hx i)
  doubling := by
    choose c hc hcov using fun i : Fin d => (Z i).doubling
    have hprod_small : D.IsSmall (fun m => Finset.univ.prod (fun i : Fin d => c i m)) := by
      have hgen : ∀ (s : Finset (Fin d)), D.IsSmall (fun m => s.prod (fun i => c i m)) := by
        intro s
        induction s using Finset.induction_on with
        | empty => simpa using D.isSmall_one
        | @insert a s ha ih =>
          have heq : (fun m => (insert a s).prod (fun i => c i m)) =
              (fun m => c a m * s.prod (fun i => c i m)) :=
            funext fun m => Finset.prod_insert ha
          rw [heq]; exact D.isSmall_mul (hc a) ih
      exact hgen Finset.univ
    have hall_cov : ∀ᶠ m in (D.U : Filter ℕ),
        ∀ i : Fin d, CoversBy (c i m) (finsetAdd ((Z i).sets m) ((Z i).sets m)) ((Z i).sets m) :=
      Filter.eventually_all.mpr hcov
    refine ⟨fun m => Finset.univ.prod (fun i : Fin d => c i m), hprod_small, ?_⟩
    filter_upwards [hall_cov] with m hm
    choose T hT hTcov using hm
    let _ := D.instFintypeCarrier (D.piMixedSeq G) m
    let tuples : Finset (∀ i : Fin d, (G i).carrier m) := Fintype.piFinset T
    let liftTuple : (∀ i : Fin d, (G i).carrier m) → (D.piMixedSeq G).carrier m := fun t =>
      if h : ∃ x : (D.piMixedSeq G).carrier m, ∀ i, D.piMixedProj G m i x = t i then
        Classical.choose h
      else 0
    have hcard_tup : (tuples.image liftTuple).card ≤ Finset.univ.prod (fun i : Fin d => c i m) := by
      calc (tuples.image liftTuple).card ≤ tuples.card := Finset.card_image_le
        _ = Finset.univ.prod (fun i : Fin d => (T i).card) := Fintype.card_piFinset T
        _ ≤ Finset.univ.prod (fun i : Fin d => c i m) :=
            Finset.prod_le_prod (fun i _ => hT i)
    have hsurj_pi : ∀ (t : ∀ i : Fin d, (G i).carrier m),
        ∃ x : (D.piMixedSeq G).carrier m, ∀ i, D.piMixedProj G m i x = t i := by
      intro t
      choose v hv using fun i : Fin d => QuotientAddGroup.mk'_surjective _ (t i)
      set R := Finset.univ.sup (fun k : Fin d => (G k).rank)
      let w : Fin (d * R) → ZMod (D.NSeq m) := fun idx =>
        if hR : 0 < R then
          let iVal := idx.val / R
          let jVal := idx.val % R
          if hi : iVal < d then
            if hj : jVal < (G ⟨iVal, hi⟩).rank then (v ⟨iVal, hi⟩).1 ⟨jVal, hj⟩ else 0
          else 0
        else 0
      have hdiv_mod : ∀ (i : Fin d) (jVal : ℕ), 0 < R → jVal < R →
          (i.val * R + jVal) / R = i.val ∧ (i.val * R + jVal) % R = jVal := by
        intro i jVal hRp hjR
        constructor
        · rw [mul_comm i.val R, Nat.mul_add_div hRp, Nat.div_eq_of_lt hjR, add_zero]
        · rw [mul_comm i.val R, Nat.mul_add_mod, Nat.mod_eq_of_lt hjR]
      have hw_eval : ∀ (i : Fin d) (jVal : ℕ) (hRp : 0 < R) (hjR : jVal < R)
          (hidx : i.val * R + jVal < d * R),
          w ⟨i.val * R + jVal, hidx⟩ =
            if hj : jVal < (G i).rank then (v i).1 ⟨jVal, hj⟩ else 0 := by
        intro i jVal hRp hjR hidx
        rcases hdiv_mod i jVal hRp hjR with ⟨hdiv, hmod⟩
        have hfin : (⟨(i.val * R + jVal) / R, by rw [hdiv]; exact i.isLt⟩ : Fin d) = i :=
          Fin.ext hdiv
        dsimp only [w]
        have hi' : (i.val * R + jVal) / R < d := by rw [hdiv]; exact i.isLt
        simp only [hRp, hi', ↓reduceDIte]
        have harg : ∀ (a : Fin d) (ha : a = i) (b : ℕ) (hb : b = jVal),
            (if hj : b < (G a).rank then (v a).1 ⟨b, hj⟩ else 0) =
            (if hj : jVal < (G i).rank then (v i).1 ⟨jVal, hj⟩ else 0) := by
          intro a ha b hb; subst ha; subst hb; rfl
        exact harg _ hfin _ hmod
      have hw_top : w ∈ (D.piMixedSeq G).topSub m := by
        intro i
        refine ⟨?_, ?_⟩
        · by_cases hRp : 0 < R
          · convert (v i).2 using 1
            ext j
            have hjR : j.val < R := lt_of_lt_of_le j.isLt
              (Finset.le_sup (f := fun k : Fin d => (G k).rank) (Finset.mem_univ i))
            change w ⟨i.val * R + j.val, _⟩ = (v i).1 j
            rw [hw_eval i j.val hRp hjR]
            simp [j.isLt]
          · have hri0 : (G i).rank = 0 := by
              have hle : (G i).rank ≤ R :=
                Finset.le_sup (f := fun k : Fin d => (G k).rank) (Finset.mem_univ i)
              omega
            convert (v i).2 using 1
            ext j
            have := j.isLt; omega
        · intro j hj
          have hRp : 0 < R := lt_of_le_of_lt (Nat.zero_le _) j.isLt
          have hnot : ¬ (j.val < (G i).rank) := by omega
          change w ⟨i.val * R + j.val, _⟩ = 0
          rw [hw_eval i j.val hRp j.isLt]
          simp [hnot]
      refine ⟨QuotientAddGroup.mk' _ ⟨w, hw_top⟩, fun i => ?_⟩
      change QuotientAddGroup.mk' _ ⟨fun j : Fin (G i).rank => _, _⟩ = t i
      rw [← hv i]
      congr 1
      apply Subtype.ext; ext j
      have hjR : j.val < R := lt_of_lt_of_le j.isLt
        (Finset.le_sup (f := fun k : Fin d => (G k).rank) (Finset.mem_univ i))
      have hRp : 0 < R := lt_of_le_of_lt (Nat.zero_le _) hjR
      change w ⟨i.val * R + j.val, _⟩ = (v i).1 j
      rw [hw_eval i j.val hRp hjR]
      simp [j.isLt]
    refine ⟨tuples.image liftTuple, hcard_tup, fun a ha => ?_⟩
    rcases mem_finsetAdd.mp ha with ⟨a₁, ha₁, a₂, ha₂, rfl⟩
    have ha₁' := (Finset.mem_filter.mp ha₁).2
    have ha₂' := (Finset.mem_filter.mp ha₂).2
    have hcoord : ∀ i : Fin d, ∃ ti ∈ T i, ∃ bi ∈ (Z i).sets m,
        D.piMixedProj G m i (a₁ + a₂) = ti + bi := fun i => by
      rw [map_add]
      exact hTcov i _ (mem_finsetAdd.mpr ⟨_, ha₁' i, _, ha₂' i, rfl⟩)
    choose ti hti bi hbi hEq using hcoord
    have ht_mem : ti ∈ tuples := Fintype.mem_piFinset.mpr hti
    have hlift_eq : ∀ i, D.piMixedProj G m i (liftTuple ti) = ti i := by
      have hex := hsurj_pi ti
      simpa [liftTuple, hex] using Classical.choose_spec hex
    refine ⟨liftTuple ti, Finset.mem_image_of_mem liftTuple ht_mem,
      (a₁ + a₂) - liftTuple ti, ?_, (add_sub_cancel _ _).symm⟩
    rw [Finset.mem_filter]
    refine ⟨Finset.mem_univ _, fun i => ?_⟩
    rw [map_sub, hEq i, hlift_eq i, add_sub_cancel_left]
    exact hbi i

/-- Size conservation for any homomorphism sequence `f : G →+ H` and bounded-doubling
state `S : ApproxRaw G`: `size S = size (kerState f S) + size (pushforward f S)`. -/
lemma size_conservation_raw {G H : MixedSubquotSeq D.NSeq}
    (f : ∀ m, G.carrier m →+ H.carrier m) (S : D.ApproxRaw G) :
    D.setSize G S.sets =
      D.setSize (G.kerSeq f) (S.restrictHom (G.kerIncl f)).sets +
        D.setSize H (S.imageHom f).sets := by
  have hcard_ker : ∀ m, ((S.restrictHom (G.kerIncl f)).sets m).card =
      ((finsetAdd (S.sets m) (S.sets m)).filter (fun g => f m g = 0)).card := fun m => by
    let _ := D.instFintypeCarrier (G.kerSeq f) m
    let _ := D.instFintypeCarrier G m
    have hinj : Function.Injective (G.kerIncl f m) := by
      rw [injective_iff_map_eq_zero]
      intro z hz
      induction z using QuotientAddGroup.induction_on with | H x =>
      change QuotientAddGroup.mk' ((G.botSub m).addSubgroupOf (G.topSub m)) ⟨x.1, G.kerSub_le_top f m x.2⟩ = 0 at hz
      have hx : x.1 ∈ G.botSub m :=
        (QuotientAddGroup.eq_zero_iff (⟨x.1, G.kerSub_le_top f m x.2⟩ : G.topSub m)).mp hz
      exact (QuotientAddGroup.eq_zero_iff x).mpr hx
    have himg : ((S.restrictHom (G.kerIncl f)).sets m).image (G.kerIncl f m) =
        (finsetAdd (S.sets m) (S.sets m)).filter (fun g => f m g = 0) := by
      ext g
      simp only [ApproxRaw.restrictHom, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
      constructor
      · rintro ⟨x, hx, rfl⟩
        refine ⟨hx, ?_⟩
        induction x using QuotientAddGroup.induction_on with | H y =>
        rcases y.2 with ⟨u, hu, huy⟩
        have hyu : (⟨y.1, G.kerSub_le_top f m y.2⟩ : G.topSub m) = u := Subtype.ext huy.symm
        change f m (QuotientAddGroup.mk' _ ⟨y.1, _⟩) = 0
        rw [hyu]; exact hu
      · rintro ⟨hg2S, hfg⟩
        induction g using QuotientAddGroup.induction_on with | H y =>
        have hy_ker : y.1 ∈ G.kerSub f m := ⟨y, hfg, rfl⟩
        exact ⟨QuotientAddGroup.mk' _ ⟨y.1, hy_ker⟩, hg2S, rfl⟩
    rw [← himg, Finset.card_image_of_injective _ hinj]
  have h3S_ne : ∀ᶠ m in (D.U : Filter ℕ),
      (finsetAdd (finsetAdd (S.sets m) (S.sets m)) (S.sets m)).Nonempty :=
    Filter.Eventually.of_forall fun m =>
      ⟨0, mem_finsetAdd.mpr ⟨0, mem_finsetAdd.mpr ⟨0, S.zero_mem m, 0, S.zero_mem m, add_zero 0⟩,
        0, S.zero_mem m, add_zero 0⟩⟩
  have h3S_eq : D.setSize G (fun m => finsetAdd (finsetAdd (S.sets m) (S.sets m)) (S.sets m)) =
      D.setSize G S.sets :=
    le_antisymm
      (D.setSize_mono_of_smallCover h3S_ne S.nonempty S.triple_smallCover)
      (D.setSize_mono_of_smallCover S.nonempty h3S_ne
        (D.smallCover_of_subset (Filter.Eventually.of_forall fun m s hs =>
          mem_finsetAdd.mpr ⟨0, mem_finsetAdd.mpr ⟨0, S.zero_mem m, 0, S.zero_mem m, add_zero 0⟩,
            s, hs, zero_add s⟩)))
  have hsum_tendsto : Filter.Tendsto
      (fun m => D.setRatio (G.kerSeq f) (S.restrictHom (G.kerIncl f)).sets m +
        D.setRatio H (S.imageHom f).sets m)
      (D.U : Filter ℕ)
      (nhds (D.setSize (G.kerSeq f) (S.restrictHom (G.kerIncl f)).sets +
        D.setSize H (S.imageHom f).sets)) :=
    (D.setSize_tendsto _ _ (S.restrictHom _).nonempty).add
      (D.setSize_tendsto _ _ (S.imageHom _).nonempty)
  have hle₁ : D.setSize G S.sets ≤
      D.setSize (G.kerSeq f) (S.restrictHom (G.kerIncl f)).sets +
        D.setSize H (S.imageHom f).sets := by
    refine le_of_tendsto_of_tendsto (D.setSize_tendsto G S.sets S.nonempty) hsum_tendsto ?_
    filter_upwards [D.hr_pos] with m hm
    have hsand := (fiber_card_sandwich (f m) (S.sets m) (S.symm m)).1
    rw [← hcard_ker m] at hsand
    have hS_pos : (0 : ℝ) < ((S.sets m).card : ℝ) :=
      Nat.cast_pos.mpr (Finset.card_pos.mpr ⟨0, S.zero_mem m⟩)
    have hK_pos : (0 : ℝ) < (((S.restrictHom (G.kerIncl f)).sets m).card : ℝ) :=
      Nat.cast_pos.mpr (Finset.card_pos.mpr ⟨0, (S.restrictHom (G.kerIncl f)).zero_mem m⟩)
    have hI_pos : (0 : ℝ) < (((S.imageHom f).sets m).card : ℝ) :=
      Nat.cast_pos.mpr (Finset.card_pos.mpr ⟨0, (S.imageHom f).zero_mem m⟩)
    have hcast : ((S.sets m).card : ℝ) ≤
        (((S.restrictHom (G.kerIncl f)).sets m).card : ℝ) * (((S.imageHom f).sets m).card : ℝ) := by
      have : ((S.sets m).card : ℝ) ≤
          (((S.imageHom f).sets m).card : ℝ) * (((S.restrictHom (G.kerIncl f)).sets m).card : ℝ) := by
        exact_mod_cast hsand
      linarith
    have hlog : Real.log ((S.sets m).card : ℝ) ≤
        Real.log (((S.restrictHom (G.kerIncl f)).sets m).card : ℝ) +
          Real.log (((S.imageHom f).sets m).card : ℝ) := by
      rw [← Real.log_mul hK_pos.ne' hI_pos.ne']
      exact Real.log_le_log hS_pos hcast
    simp only [setRatio, ← add_div]
    exact div_le_div_of_nonneg_right hlog hm.le
  have hle₂ : D.setSize (G.kerSeq f) (S.restrictHom (G.kerIncl f)).sets +
        D.setSize H (S.imageHom f).sets ≤ D.setSize G S.sets := by
    rw [← h3S_eq]
    refine le_of_tendsto_of_tendsto hsum_tendsto (D.setSize_tendsto G _ h3S_ne) ?_
    filter_upwards [D.hr_pos] with m hm
    have hsand := (fiber_card_sandwich (f m) (S.sets m) (S.symm m)).2
    rw [← hcard_ker m] at hsand
    have hK_pos : (0 : ℝ) < (((S.restrictHom (G.kerIncl f)).sets m).card : ℝ) :=
      Nat.cast_pos.mpr (Finset.card_pos.mpr ⟨0, (S.restrictHom (G.kerIncl f)).zero_mem m⟩)
    have hI_pos : (0 : ℝ) < (((S.imageHom f).sets m).card : ℝ) :=
      Nat.cast_pos.mpr (Finset.card_pos.mpr ⟨0, (S.imageHom f).zero_mem m⟩)
    have hcast : (((S.restrictHom (G.kerIncl f)).sets m).card : ℝ) *
        (((S.imageHom f).sets m).card : ℝ) ≤
        ((finsetAdd (finsetAdd (S.sets m) (S.sets m)) (S.sets m)).card : ℝ) := by
      have : (((S.imageHom f).sets m).card : ℝ) *
          (((S.restrictHom (G.kerIncl f)).sets m).card : ℝ) ≤
          ((finsetAdd (finsetAdd (S.sets m) (S.sets m)) (S.sets m)).card : ℝ) := by
        exact_mod_cast hsand
      linarith
    have hlog : Real.log (((S.restrictHom (G.kerIncl f)).sets m).card : ℝ) +
        Real.log (((S.imageHom f).sets m).card : ℝ) ≤
        Real.log ((finsetAdd (finsetAdd (S.sets m) (S.sets m)) (S.sets m)).card : ℝ) := by
      rw [← Real.log_mul hK_pos.ne' hI_pos.ne']
      exact Real.log_le_log (mul_pos hK_pos hI_pos) hcast
    simp only [setRatio, ← add_div]
    exact div_le_div_of_nonneg_right hlog hm.le
  exact le_antisymm hle₁ hle₂

noncomputable def boxSize {X : Quotient D.objSetoid} :
    Quotient (D.stateSetoid (Quotient.out X)) → ℝ :=
  Quotient.lift (fun S => D.setSize (Quotient.out X) S.sets) (fun S T h =>
    le_antisymm
      (D.setSize_mono_of_smallCover S.nonempty T.nonempty h.1)
      (D.setSize_mono_of_smallCover T.nonempty S.nonempty h.2))

noncomputable def boxKerObj {G H : Quotient D.objSetoid}
    (f : Quotient (D.homSetoid (Quotient.out G) (Quotient.out H))) : Quotient D.objSetoid :=
  Quotient.liftOn f (fun f => Quotient.mk D.objSetoid ((Quotient.out G).kerSeq f))
    (fun _ _ hf => Quotient.sound (D.kerSeq_objRel_of_eventual_eq hf))

noncomputable def boxPushforward {G H : Quotient D.objSetoid}
    (f : Quotient (D.homSetoid (Quotient.out G) (Quotient.out H)))
    (Z : Quotient (D.stateSetoid (Quotient.out G))) :
    Quotient (D.stateSetoid (Quotient.out H)) :=
  Quotient.liftOn₂ f Z (fun f S => Quotient.mk (D.stateSetoid _) (S.imageHom f))
    (fun f₁ S₁ f₂ S₂ ⟨mf, hf⟩ hS => by
      have hev12 : D.SmallCover (S₁.imageHom f₁).sets (S₁.imageHom f₂).sets :=
        D.smallCover_of_subset (Filter.mem_of_superset (D.hU_atTop (Filter.Ici_mem_atTop mf))
          fun m hm => by dsimp [ApproxRaw.imageHom]; rw [hf m hm])
      have hev21 : D.SmallCover (S₁.imageHom f₂).sets (S₁.imageHom f₁).sets :=
        D.smallCover_of_subset (Filter.mem_of_superset (D.hU_atTop (Filter.Ici_mem_atTop mf))
          fun m hm => by dsimp [ApproxRaw.imageHom]; rw [hf m hm])
      exact Quotient.sound
        ⟨D.smallCover_trans hev12 (D.smallCover_image_hom f₂ hS.1),
         D.smallCover_trans (D.smallCover_image_hom f₂ hS.2) hev21⟩)

/-- **Genuine `Type 0` Bounded-Doubling Approximate-Subgroup `WireOrderSystem`:**
Every law of `WireOrderSystem` is proved from `BoxWireScaleData`. -/
noncomputable def toWireOrderSystem : WireOrderSystem where
  Obj := Quotient D.objSetoid
  Hom X Y := Quotient (D.homSetoid (Quotient.out X) (Quotient.out Y))
  idHom X := Quotient.mk (D.homSetoid _ _) (fun m => AddMonoidHom.id ((Quotient.out X).carrier m))
  compHom := fun {X Y Z} =>
    Quotient.lift₂ (fun g f => Quotient.mk (D.homSetoid _ _) (fun m => (g m).comp (f m)))
      (fun g₁ f₁ g₂ f₂ ⟨mg, hg⟩ ⟨mf, hf⟩ =>
        Quotient.sound ⟨max mg mf, fun m hm => by
          dsimp only
          rw [hg m ((le_max_left _ _).trans hm), hf m ((le_max_right _ _).trans hm)]⟩)
  compHom_id := fun {X Y} f => by
    induction f using Quotient.inductionOn with | h f =>
    exact Quotient.sound ⟨0, fun _ _ => by apply AddMonoidHom.ext; intro x; rfl⟩
  IsSurj := fun {X Y} =>
    Quotient.lift (fun f => ∃ m₀ : ℕ, ∀ m, m₀ ≤ m → Function.Surjective (f m))
      (fun f₁ f₂ ⟨m₁, h₁⟩ => propext
        ⟨fun ⟨m₀, h₀⟩ => ⟨max m₀ m₁, fun m hm => by
            rw [← h₁ m ((le_max_right _ _).trans hm)]; exact h₀ m ((le_max_left _ _).trans hm)⟩,
         fun ⟨m₀, h₀⟩ => ⟨max m₀ m₁, fun m hm => by
            rw [h₁ m ((le_max_right _ _).trans hm)]; exact h₀ m ((le_max_left _ _).trans hm)⟩⟩)
  IsInj := fun {X Y} =>
    Quotient.lift (fun f => ∃ m₀ : ℕ, ∀ m, m₀ ≤ m → Function.Injective (f m))
      (fun f₁ f₂ ⟨m₁, h₁⟩ => propext
        ⟨fun ⟨m₀, h₀⟩ => ⟨max m₀ m₁, fun m hm => by
            rw [← h₁ m ((le_max_right _ _).trans hm)]; exact h₀ m ((le_max_left _ _).trans hm)⟩,
         fun ⟨m₀, h₀⟩ => ⟨max m₀ m₁, fun m hm => by
            rw [h₁ m ((le_max_right _ _).trans hm)]; exact h₀ m ((le_max_left _ _).trans hm)⟩⟩)
  logCard X := D.setSize (Quotient.out X) (D.hotRaw (Quotient.out X)).sets
  hlogCard_nonneg X := D.setSize_nonneg _ _ (D.hotRaw _).nonempty
  State X := Quotient (D.stateSetoid (Quotient.out X))
  le := fun {X} =>
    Quotient.lift₂ (fun S T => D.SmallCover S.sets T.sets)
      (fun S₁ T₁ S₂ T₂ hS hT => propext
        ⟨fun h => D.smallCover_trans hS.2 (D.smallCover_trans h hT.1),
         fun h => D.smallCover_trans hS.1 (D.smallCover_trans h hT.2)⟩)
  le_refl := fun {X} Z => by
    induction Z using Quotient.inductionOn with | h S => exact D.smallCover_refl S.sets
  le_trans := fun {X} A B C => by
    induction A using Quotient.inductionOn with | h A =>
    induction B using Quotient.inductionOn with | h B =>
    induction C using Quotient.inductionOn with | h C =>
    exact D.smallCover_trans
  le_antisymm := fun {X} A B => by
    induction A using Quotient.inductionOn with | h A =>
    induction B using Quotient.inductionOn with | h B =>
    exact fun h1 h2 => Quotient.sound ⟨h1, h2⟩
  cold X := Quotient.mk (D.stateSetoid _) (D.coldRaw (Quotient.out X))
  hot X := Quotient.mk (D.stateSetoid _) (D.hotRaw (Quotient.out X))
  cold_le := fun {X} Z => by
    induction Z using Quotient.inductionOn with | h S =>
    exact D.smallCover_of_subset (Filter.Eventually.of_forall fun m =>
      Finset.singleton_subset_iff.mpr (S.zero_mem m))
  le_hot := fun {X} Z => by
    induction Z using Quotient.inductionOn with | h S =>
    exact D.smallCover_of_subset (Filter.Eventually.of_forall fun m _ _ => by
      let _ := D.instFintypeCarrier (Quotient.out X) m; exact Finset.mem_univ _)
  size := fun {X} => D.boxSize (X := X)
  size_cold X := by
    show D.setSize (Quotient.out X) (D.coldRaw (Quotient.out X)).sets = 0
    have hzero : D.setRatio (Quotient.out X) (D.coldRaw (Quotient.out X)).sets = fun _ => 0 := by
      funext m
      simp [setRatio, coldRaw]
    exact tendsto_nhds_unique
      (D.setSize_tendsto _ _ (D.coldRaw _).nonempty) (hzero ▸ tendsto_const_nhds)
  size_hot _ := rfl
  size_mono := fun {X} A B => by
    induction A using Quotient.inductionOn with | h A =>
    induction B using Quotient.inductionOn with | h B =>
    exact D.setSize_mono_of_smallCover A.nonempty B.nonempty
  eq_of_le_of_size_eq := fun {X} A B => by
    induction A using Quotient.inductionOn with | h A =>
    induction B using Quotient.inductionOn with | h B =>
    intro hle hsz
    exact Quotient.sound ⟨hle, A.smallCover_rev_of_size_eq B hle hsz⟩
  Arrow := fun {X Y} f A B =>
    Quotient.liftOn f (fun f =>
      Quotient.liftOn₂ A B (fun S T => D.SmallCover (S.imageHom f).sets T.sets)
        (fun S₁ T₁ S₂ T₂ hS hT => propext
          ⟨fun h => D.smallCover_trans (D.smallCover_image_hom f hS.2) (D.smallCover_trans h hT.1),
           fun h => D.smallCover_trans (D.smallCover_image_hom f hS.1) (D.smallCover_trans h hT.2)⟩))
      (fun f₁ f₂ ⟨mf, hf⟩ => by
        induction A using Quotient.inductionOn with | h S =>
        induction B using Quotient.inductionOn with | h T =>
        have h12 : D.SmallCover (S.imageHom f₁).sets (S.imageHom f₂).sets :=
          D.smallCover_of_subset (Filter.mem_of_superset (D.hU_atTop (Filter.Ici_mem_atTop mf))
            fun m hm => by dsimp [ApproxRaw.imageHom]; rw [hf m hm])
        have h21 : D.SmallCover (S.imageHom f₂).sets (S.imageHom f₁).sets :=
          D.smallCover_of_subset (Filter.mem_of_superset (D.hU_atTop (Filter.Ici_mem_atTop mf))
            fun m hm => by dsimp [ApproxRaw.imageHom]; rw [hf m hm])
        exact propext ⟨fun h => D.smallCover_trans h21 h, fun h => D.smallCover_trans h12 h⟩)
  arrow_comp := fun {X Y Z} f g A B C => by
    induction f using Quotient.inductionOn with | h f =>
    induction g using Quotient.inductionOn with | h g =>
    induction A using Quotient.inductionOn with | h A =>
    induction B using Quotient.inductionOn with | h B =>
    induction C using Quotient.inductionOn with | h C =>
    intro h1 h2
    have hstep := D.smallCover_trans (D.smallCover_image_hom g h1) h2
    have heq : (fun m => ((A.imageHom f).sets m).image (g m)) =
        (A.imageHom (fun m => (g m).comp (f m))).sets := funext fun m => by
      dsimp [ApproxRaw.imageHom]; rw [Finset.image_image]
    rwa [heq] at hstep
  arrow_of_le := fun {X} A B => by
    induction A using Quotient.inductionOn with | h A =>
    induction B using Quotient.inductionOn with | h B =>
    intro h
    show D.SmallCover (A.imageHom (fun m => AddMonoidHom.id _)).sets B.sets
    have heq : (A.imageHom (fun m => AddMonoidHom.id _)).sets = A.sets := funext fun m => by
      dsimp [ApproxRaw.imageHom]; simp
    rwa [heq]
  le_of_arrow_id := fun {X} A B => by
    induction A using Quotient.inductionOn with | h A =>
    induction B using Quotient.inductionOn with | h B =>
    intro h
    change D.SmallCover (A.imageHom (fun m => AddMonoidHom.id _)).sets B.sets at h
    have heq : (A.imageHom (fun m => AddMonoidHom.id _)).sets = A.sets := funext fun m => by
      dsimp [ApproxRaw.imageHom]; simp
    rwa [heq] at h
  arrow_to_hot := fun {X Y} f A => by
    induction f using Quotient.inductionOn with | h f =>
    induction A using Quotient.inductionOn with | h A =>
    exact D.smallCover_of_subset (Filter.Eventually.of_forall fun m _ _ => by
      let _ := D.instFintypeCarrier (Quotient.out Y) m; exact Finset.mem_univ _)
  restrict := fun {H G} i Z =>
    Quotient.liftOn₂ i Z (fun i Z => Quotient.mk (D.stateSetoid _) (Z.restrictHom i))
      (fun i₁ Z₁ i₂ Z₂ ⟨mi, hi⟩ hZ => by
        have h12 : D.SmallCover (Z₁.restrictHom i₁).sets (Z₁.restrictHom i₂).sets :=
          D.smallCover_of_subset (Filter.mem_of_superset (D.hU_atTop (Filter.Ici_mem_atTop mi))
            fun m hm => by dsimp [ApproxRaw.restrictHom]; rw [hi m hm])
        have h21 : D.SmallCover (Z₁.restrictHom i₂).sets (Z₁.restrictHom i₁).sets :=
          D.smallCover_of_subset (Filter.mem_of_superset (D.hU_atTop (Filter.Ici_mem_atTop mi))
            fun m hm => by dsimp [ApproxRaw.restrictHom]; rw [hi m hm])
        exact Quotient.sound
          ⟨D.smallCover_trans h12 (ApproxRaw.restrictHom_mono i₂ hZ.1),
           D.smallCover_trans (ApproxRaw.restrictHom_mono i₂ hZ.2) h21⟩)
  arrow_restrict_incl := fun {H G} i _ Z => by
    induction i using Quotient.inductionOn with | h i =>
    induction Z using Quotient.inductionOn with | h Z =>
    have hsub : D.SmallCover ((Z.restrictHom i).imageHom i).sets
        (fun m => finsetAdd (Z.sets m) (Z.sets m)) :=
      D.smallCover_of_subset (Filter.Eventually.of_forall fun m g hg => by
        rcases Finset.mem_image.mp hg with ⟨h, hh, rfl⟩
        exact (Finset.mem_filter.mp hh).2)
    exact D.smallCover_trans hsub Z.doubling
  arrow_restrict_iff := fun {K H G} i _ a Y Z => by
    induction i using Quotient.inductionOn with | h i =>
    induction a using Quotient.inductionOn with | h a =>
    induction Y using Quotient.inductionOn with | h Y =>
    induction Z using Quotient.inductionOn with | h Z =>
    exact Y.restrictHom_arrow_iff i a Z
  kerObj := fun {G H} f => D.boxKerObj f
  kerState := fun {G H} f Z =>
    let K_out := Quotient.out (D.boxKerObj f)
    D.transportState ((Quotient.out G).kerSeq (Quotient.out f)) K_out
      (Quotient.liftOn Z (fun S => Quotient.mk (D.stateSetoid _)
        (S.restrictHom ((Quotient.out G).kerIncl (Quotient.out f))))
        (fun _ _ hS => Quotient.sound
          ⟨ApproxRaw.restrictHom_mono ((Quotient.out G).kerIncl (Quotient.out f)) hS.1,
           ApproxRaw.restrictHom_mono ((Quotient.out G).kerIncl (Quotient.out f)) hS.2⟩))
  pushforward := fun {G H} f Z => D.boxPushforward f Z
  logCard_surj := fun {G H} f hf => by
    have hrel : D.ObjRel ((Quotient.out G).kerSeq (Quotient.out f)) (Quotient.out (D.boxKerObj f)) :=
      @Quotient.exact _ D.objSetoid _ _ (by
        show D.boxKerObj (Quotient.mk (D.homSetoid _ _) (Quotient.out f)) =
          Quotient.mk D.objSetoid (Quotient.out (D.boxKerObj f))
        rw [Quotient.out_eq, Quotient.out_eq])
    have hsurj : ∃ m₀ : ℕ, ∀ m, m₀ ≤ m → Function.Surjective ((Quotient.out f) m) := by
      have hout := Quotient.out_eq f
      rw [← hout] at hf
      exact hf
    have hcons := D.size_conservation_raw (Quotient.out f) (D.hotRaw (Quotient.out G))
    have hker_hot : D.setSize ((Quotient.out G).kerSeq (Quotient.out f))
        ((D.hotRaw (Quotient.out G)).restrictHom ((Quotient.out G).kerIncl (Quotient.out f))).sets =
        D.setSize (Quotient.out (D.boxKerObj f)) (D.hotRaw (Quotient.out (D.boxKerObj f))).sets := by
      have h1 : D.setSize ((Quotient.out G).kerSeq (Quotient.out f))
          ((D.hotRaw (Quotient.out G)).restrictHom ((Quotient.out G).kerIncl (Quotient.out f))).sets =
          D.setSize ((Quotient.out G).kerSeq (Quotient.out f))
            (D.hotRaw ((Quotient.out G).kerSeq (Quotient.out f))).sets := by
        refine D.setSize_eq_of_card_eventually_eq _ _
          ((D.hotRaw _).restrictHom _).nonempty (D.hotRaw _).nonempty
          (Filter.Eventually.of_forall fun m => ?_)
        let _ := D.instFintypeCarrier ((Quotient.out G).kerSeq (Quotient.out f)) m
        let _ := D.instFintypeCarrier (Quotient.out G) m
        congr 1; ext x
        change x ∈ Finset.univ.filter (fun h =>
            (Quotient.out G).kerIncl (Quotient.out f) m h ∈ finsetAdd Finset.univ Finset.univ) ↔
          x ∈ Finset.univ
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
        exact mem_finsetAdd.mpr ⟨_, Finset.mem_univ _, 0, Finset.mem_univ _, add_zero _⟩
      rw [h1, ← D.transportState_setSize hrel (D.hotRaw _)]
      rcases hrel with ⟨m₀, hm₀⟩
      refine D.setSize_eq_of_card_eventually_eq _ _
        ((D.hotRaw _).imageHom _).nonempty (D.hotRaw _).nonempty ?_
      filter_upwards [D.hU_atTop (Filter.Ici_mem_atTop m₀)] with m hm
      let _ := D.instFintypeCarrier ((Quotient.out G).kerSeq (Quotient.out f)) m
      let _ := D.instFintypeCarrier (Quotient.out (D.boxKerObj f)) m
      have hsur := (D.castHomAt_bijective_of_eq (hm₀ m hm)).2
      congr 1; ext y
      simp only [ApproxRaw.imageHom, hotRaw, Finset.mem_image, Finset.mem_univ, true_and, iff_true]
      exact hsur y
    have himg_hot : D.setSize (Quotient.out H)
        ((D.hotRaw (Quotient.out G)).imageHom (Quotient.out f)).sets =
        D.setSize (Quotient.out H) (D.hotRaw (Quotient.out H)).sets := by
      rcases hsurj with ⟨m₀, hm₀⟩
      refine D.setSize_eq_of_card_eventually_eq _ _
        ((D.hotRaw _).imageHom _).nonempty (D.hotRaw _).nonempty ?_
      filter_upwards [D.hU_atTop (Filter.Ici_mem_atTop m₀)] with m hm
      let _ := D.instFintypeCarrier (Quotient.out G) m
      let _ := D.instFintypeCarrier (Quotient.out H) m
      congr 1; ext y
      simp only [ApproxRaw.imageHom, hotRaw, Finset.mem_image, Finset.mem_univ, true_and, iff_true]
      exact hm₀ m hm y
    rw [hker_hot, himg_hot] at hcons
    exact hcons
  size_conservation := fun {G H} f _ Z => by
    have hrel : D.ObjRel ((Quotient.out G).kerSeq (Quotient.out f)) (Quotient.out (D.boxKerObj f)) :=
      @Quotient.exact _ D.objSetoid _ _ (by
        show D.boxKerObj (Quotient.mk (D.homSetoid _ _) (Quotient.out f)) =
          Quotient.mk D.objSetoid (Quotient.out (D.boxKerObj f))
        rw [Quotient.out_eq, Quotient.out_eq])
    induction Z using Quotient.inductionOn with | h S =>
    have hcons := D.size_conservation_raw (Quotient.out f) S
    have hker : D.boxSize (X := D.boxKerObj f)
        (D.transportState ((Quotient.out G).kerSeq (Quotient.out f)) (Quotient.out (D.boxKerObj f))
          (Quotient.mk (D.stateSetoid _) (S.restrictHom ((Quotient.out G).kerIncl (Quotient.out f))))) =
        D.setSize ((Quotient.out G).kerSeq (Quotient.out f))
          (S.restrictHom ((Quotient.out G).kerIncl (Quotient.out f))).sets :=
      D.transportState_setSize hrel _
    have hpush : D.boxSize (X := H) (D.boxPushforward f (Quotient.mk (D.stateSetoid _) S)) =
        D.setSize (Quotient.out H) (S.imageHom (Quotient.out f)).sets := by
      conv_lhs => rw [← Quotient.out_eq f]
      rfl
    change D.setSize (Quotient.out G) S.sets =
      D.boxSize (X := D.boxKerObj f)
        (D.transportState ((Quotient.out G).kerSeq (Quotient.out f)) (Quotient.out (D.boxKerObj f))
          (Quotient.mk (D.stateSetoid _) (S.restrictHom ((Quotient.out G).kerIncl (Quotient.out f))))) +
      D.boxSize (X := H) (D.boxPushforward f (Quotient.mk (D.stateSetoid _) S))
    rw [hker, hpush]
    exact hcons
  arrow_pushforward_proj := fun {G H} f _ Z => by
    induction f using Quotient.inductionOn with | h f =>
    induction Z using Quotient.inductionOn with | h S =>
    exact D.smallCover_refl (S.imageHom f).sets
  arrow_iff_pushforward_le := fun {G H} f _ Z Z' => by
    induction f using Quotient.inductionOn with | h f =>
    induction Z using Quotient.inductionOn with | h S =>
    induction Z' using Quotient.inductionOn with | h T =>
    rfl
  arrow_quot_descend := fun {G G' K} q _ b Z W => by
    induction q using Quotient.inductionOn with | h q =>
    induction b using Quotient.inductionOn with | h b =>
    induction Z using Quotient.inductionOn with | h S =>
    induction W using Quotient.inductionOn with | h T =>
    intro h
    change D.SmallCover (S.imageHom (fun m => (b m).comp (q m))).sets T.sets at h
    show D.SmallCover ((S.imageHom q).imageHom b).sets T.sets
    have heq : ((S.imageHom q).imageHom b).sets = (S.imageHom (fun m => (b m).comp (q m))).sets :=
      funext fun m => by dsimp [ApproxRaw.imageHom]; rw [Finset.image_image]
    rwa [heq]
  prodObj := fun {d} G => Quotient.mk D.objSetoid (D.piMixedSeq (fun i => Quotient.out (G i)))
  prodState := fun {d} {G} Z =>
    D.transportState (D.piMixedSeq (fun i => Quotient.out (G i)))
      (Quotient.out (Quotient.mk D.objSetoid (D.piMixedSeq (fun i => Quotient.out (G i)))))
      (Quotient.mk (D.stateSetoid _)
        (D.piApproxRaw (fun i => Quotient.out (G i)) (fun i => Quotient.out (Z i))))
  prodHom := fun {d} {G} {A} f =>
    let P := D.piMixedSeq (fun i => Quotient.out (G i))
    let P_out := Quotient.out (Quotient.mk D.objSetoid P)
    Quotient.mk (D.homSetoid P_out (Quotient.out A))
      (fun m =>
        Finset.univ.sum (fun i : Fin d =>
          ((Quotient.out (f i) m).comp (D.piMixedProj (fun k => Quotient.out (G k)) m i)).comp
            (D.castHomAt P_out P m)))
  arrow_prod := fun {d} {G} {A} f Z X h => by
    let P := D.piMixedSeq (fun i => Quotient.out (G i))
    let P_out := Quotient.out (Quotient.mk D.objSetoid P)
    have hrel : D.ObjRel P_out P := @Quotient.exact _ D.objSetoid _ _ (Quotient.out_eq _)
    rcases hrel with ⟨m₀, hm₀⟩
    induction X using Quotient.inductionOn with | h T =>
    have hi_cov : ∀ i : Fin d,
        D.SmallCover ((Quotient.out (Z i)).imageHom (Quotient.out (f i))).sets T.sets := fun i => by
      have hi := h i
      rw [← Quotient.out_eq (f i), ← Quotient.out_eq (Z i)] at hi
      exact hi
    choose c hc hcov using hi_cov
    have hprod_small : D.IsSmall (fun m => Finset.univ.prod (fun i : Fin d => c i m)) := by
      have hgen : ∀ (s : Finset (Fin d)), D.IsSmall (fun m => s.prod (fun i => c i m)) := by
        intro s
        induction s using Finset.induction_on with
        | empty => simpa using D.isSmall_one
        | @insert a s ha ih =>
          have heq : (fun m => (insert a s).prod (fun i => c i m)) =
              (fun m => c a m * s.prod (fun i => c i m)) :=
            funext fun m => Finset.prod_insert ha
          rw [heq]; exact D.isSmall_mul (hc a) ih
      exact hgen Finset.univ
    have hall_cov : ∀ᶠ m in (D.U : Filter ℕ),
        ∀ i : Fin d, CoversBy (c i m) (((Quotient.out (Z i)).imageHom (Quotient.out (f i))).sets m) (T.sets m) :=
      Filter.eventually_all.mpr hcov
    have hto_iter : D.SmallCover
        (((D.piApproxRaw (fun i => Quotient.out (G i)) (fun i => Quotient.out (Z i))).imageHom
            (D.castHomAt P P_out)).imageHom
          (fun m => Finset.univ.sum (fun i : Fin d =>
            ((Quotient.out (f i) m).comp (D.piMixedProj (fun k => Quotient.out (G k)) m i)).comp
              (D.castHomAt P_out P m)))).sets
        (fun m => iterAdd d (T.sets m)) := by
      refine ⟨fun m => Finset.univ.prod (fun i : Fin d => c i m), hprod_small, ?_⟩
      filter_upwards [D.hU_atTop (Filter.Ici_mem_atTop m₀), hall_cov] with m hm hcm
      choose U_t hU_t hU_cov using hcm
      let sumCov : ∀ (s : Finset (Fin d)),
          ∃ W : Finset ((Quotient.out A).carrier m),
            W.card ≤ s.prod (fun i => c i m) ∧
            ∀ (v : Fin d → (Quotient.out A).carrier m),
              (∀ i ∈ s, v i ∈ ((Quotient.out (Z i)).imageHom (Quotient.out (f i))).sets m) →
              ∃ w ∈ W, ∃ b ∈ iterAdd s.card (T.sets m), s.sum v = w + b := by
        intro s
        induction s using Finset.induction_on with
        | empty =>
          exact ⟨{0}, le_rfl, fun _ _ => ⟨0, Finset.mem_singleton_self 0, 0,
            Finset.mem_singleton_self 0, by simp⟩⟩
        | @insert a s ha ih =>
          rcases ih with ⟨Ws, hWs_card, hWs_cov⟩
          refine ⟨finsetAdd Ws (U_t a), ?_, fun v hv => ?_⟩
          · rw [Finset.prod_insert ha, mul_comm]
            exact (card_finsetAdd_le Ws (U_t a)).trans (Nat.mul_le_mul hWs_card (hU_t a))
          · rcases hWs_cov v (fun i hi => hv i (Finset.mem_insert_of_mem hi)) with
              ⟨ws, hws, bs, hbs, hsum_s⟩
            rcases hU_cov a (v a) (hv a (Finset.mem_insert_self a s)) with ⟨ua, hua, ba, hba, hva⟩
            refine ⟨ws + ua, mem_finsetAdd.mpr ⟨ws, hws, ua, hua, rfl⟩,
              bs + ba, ?_, ?_⟩
            · rw [Finset.card_insert_of_notMem ha]
              exact mem_finsetAdd.mpr ⟨bs, hbs, ba, hba, rfl⟩
            · rw [Finset.sum_insert ha, hva, hsum_s]; abel
      rcases sumCov Finset.univ with ⟨W, hW_card, hW_cov⟩
      rw [Finset.card_univ, Fintype.card_fin] at hW_cov
      refine ⟨W, hW_card, fun y hy => ?_⟩
      rcases Finset.mem_image.mp hy with ⟨x_out, hx_out, rfl⟩
      rcases Finset.mem_image.mp hx_out with ⟨x, hx_pi, rfl⟩
      have hx_coords := (Finset.mem_filter.mp hx_pi).2
      have hcast_id : D.castHomAt P_out P m (D.castHomAt P P_out m x) = x := by
        have hc := D.castHomAt_comp_of_eq (hm₀ m hm).symm (hm₀ m hm)
        rw [D.castHomAt_self] at hc
        exact DFunLike.congr_fun hc x
      have hsum_eq :
          (Finset.univ.sum (fun i : Fin d =>
            ((Quotient.out (f i) m).comp (D.piMixedProj (fun k => Quotient.out (G k)) m i)).comp
              (D.castHomAt P_out P m))) (D.castHomAt P P_out m x) =
          Finset.univ.sum (fun i : Fin d =>
            Quotient.out (f i) m (D.piMixedProj (fun k => Quotient.out (G k)) m i x)) := by
        simp only [AddMonoidHom.finsetSum_apply, AddMonoidHom.comp_apply, hcast_id]
      rw [hsum_eq]
      exact hW_cov (fun i => Quotient.out (f i) m (D.piMixedProj (fun k => Quotient.out (G k)) m i x))
        (fun i _ => Finset.mem_image_of_mem _ (hx_coords i))
    exact D.smallCover_trans hto_iter (T.iterAdd_smallCover d)

/-- **`FiniteWireSeqRealization` for the Bounded-Doubling Approximate-Subgroup Wire Model:**
Supplies all realization laws including `real_kerObj` and `real_kerState_arrow_iff`. -/
noncomputable def toFiniteWireSeqRealization :
    FiniteWireSeqRealization D.toWireOrderSystem D.kSeq D.NSeq where
  realObj G := Quotient.mk D.objSetoid G
  realHom := fun {G H} f =>
    Quotient.mk (D.homSetoid _ _)
      (fun m => (D.castHomAt H (Quotient.out (Quotient.mk D.objSetoid H)) m).comp
        ((f m).comp (D.castHomAt (Quotient.out (Quotient.mk D.objSetoid G)) G m)))
  realHom_id G := by
    rcases Quotient.exact (Quotient.out_eq (Quotient.mk D.objSetoid G)) with ⟨mG, hmG⟩
    refine Quotient.sound ⟨mG, fun m hm => ?_⟩
    have hc := D.castHomAt_comp_of_eq (hmG m hm) (hmG m hm).symm
    rw [D.castHomAt_self] at hc
    apply AddMonoidHom.ext; intro x
    exact DFunLike.congr_fun hc x
  realHom_comp := fun {G H K} f g => by
    rcases Quotient.exact (Quotient.out_eq (Quotient.mk D.objSetoid H)) with ⟨mH, hmH⟩
    refine Quotient.sound ⟨mH, fun m hm => ?_⟩
    have hc := D.castHomAt_comp_of_eq (hmH m hm).symm (hmH m hm)
    rw [D.castHomAt_self] at hc
    apply AddMonoidHom.ext; intro x
    have hpt : D.castHomAt (Quotient.out (Quotient.mk D.objSetoid H)) H m
        (D.castHomAt H (Quotient.out (Quotient.mk D.objSetoid H)) m
          (f m (D.castHomAt (Quotient.out (Quotient.mk D.objSetoid G)) G m x))) =
        f m (D.castHomAt (Quotient.out (Quotient.mk D.objSetoid G)) G m x) :=
      DFunLike.congr_fun hc _
    change D.castHomAt K _ m (g m (f m (D.castHomAt _ G m x))) =
      D.castHomAt K _ m (g m (D.castHomAt _ H m (D.castHomAt H _ m (f m (D.castHomAt _ G m x)))))
    rw [hpt]
  realHom_eventual_eq := fun {G H} f g ⟨m₀, hm₀⟩ =>
    Quotient.sound ⟨m₀, fun m hm => by dsimp only; rw [hm₀ m hm]⟩
  realHom_surj := fun {G H} f ⟨mf, hmf⟩ => by
    rcases Quotient.exact (Quotient.out_eq (Quotient.mk D.objSetoid G)) with ⟨mG, hmG⟩
    rcases Quotient.exact (Quotient.out_eq (Quotient.mk D.objSetoid H)) with ⟨mH, hmH⟩
    refine ⟨max mf (max mG mH), fun m hm => ?_⟩
    have hG := (D.castHomAt_bijective_of_eq (hmG m ((le_max_left _ _).trans ((le_max_right _ _).trans hm)))).2
    have hH := (D.castHomAt_bijective_of_eq (hmH m ((le_max_right _ _).trans ((le_max_right _ _).trans hm))).symm).2
    exact hH.comp ((hmf m ((le_max_left _ _).trans hm)).comp hG)
  realHom_inj := fun {G H} f ⟨mf, hmf⟩ => by
    rcases Quotient.exact (Quotient.out_eq (Quotient.mk D.objSetoid G)) with ⟨mG, hmG⟩
    rcases Quotient.exact (Quotient.out_eq (Quotient.mk D.objSetoid H)) with ⟨mH, hmH⟩
    refine ⟨max mf (max mG mH), fun m hm => ?_⟩
    have hG := (D.castHomAt_bijective_of_eq (hmG m ((le_max_left _ _).trans ((le_max_right _ _).trans hm)))).1
    have hH := (D.castHomAt_bijective_of_eq (hmH m ((le_max_right _ _).trans ((le_max_right _ _).trans hm))).symm).1
    exact hH.comp ((hmf m ((le_max_left _ _).trans hm)).comp hG)
  realObj_logCard G L hL := by
    let G_out := Quotient.out (Quotient.mk D.objSetoid G)
    rcases Quotient.exact (Quotient.out_eq (Quotient.mk D.objSetoid G)) with ⟨m₀, hm₀⟩
    have hU : Filter.Tendsto
        (fun m => Real.log (Nat.card (G.carrier m) : ℝ) / Real.log (D.kSeq m))
        (D.U : Filter ℕ) (nhds L) := hL.mono_left D.hU_atTop
    have hev : D.setRatio G_out (D.hotRaw G_out).sets =ᶠ[(D.U : Filter ℕ)]
        (fun m => Real.log (Nat.card (G.carrier m) : ℝ) / Real.log (D.kSeq m)) := by
      filter_upwards [D.hU_atTop (Filter.Ici_mem_atTop m₀)] with m hm
      let _ := D.instFintypeCarrier G_out m
      have hcard : ((D.hotRaw G_out).sets m).card = Nat.card (G.carrier m) := by
        change Fintype.card (G_out.carrier m) = Nat.card (G.carrier m)
        rw [← Nat.card_eq_fintype_card]
        exact Nat.card_congr (Equiv.ofBijective _ (D.castHomAt_bijective_of_eq (hm₀ m hm)))
      simp [setRatio, hcard]
    exact tendsto_nhds_unique (D.setSize_tendsto _ _ (D.hotRaw _).nonempty) (hU.congr' hev.symm)
  real_kerObj := fun {G H} f _ => Quotient.sound (D.castHomAt_ker_objRel f)
  real_kerState_arrow_iff := fun {G H} f _ X Y => by
    set φ_hom : D.toWireOrderSystem.Hom (Quotient.mk D.objSetoid G) (Quotient.mk D.objSetoid H) :=
      Quotient.mk (D.homSetoid _ _) (fun m =>
        (D.castHomAt H (Quotient.out (Quotient.mk D.objSetoid H)) m).comp
          ((f m).comp (D.castHomAt (Quotient.out (Quotient.mk D.objSetoid G)) G m)))
    have heq_obj : D.toWireOrderSystem.kerObj φ_hom = Quotient.mk D.objSetoid (G.kerSeq f) :=
      Quotient.sound (D.castHomAt_ker_objRel f)
    set G_out := Quotient.out (Quotient.mk D.objSetoid G)
    set H_out := Quotient.out (Quotient.mk D.objSetoid H)
    set K_out := Quotient.out (Quotient.mk D.objSetoid (G.kerSeq f))
    set φ_out := Quotient.out φ_hom
    have hφ_ev : ∃ mφ : ℕ, ∀ m, mφ ≤ m →
        φ_out m = (D.castHomAt H H_out m).comp ((f m).comp (D.castHomAt G_out G m)) :=
      Quotient.exact (Quotient.out_eq φ_hom)
    rcases hφ_ev with ⟨mφ, hmφ⟩
    rcases Quotient.exact (Quotient.out_eq (Quotient.mk D.objSetoid G)) with ⟨mG, hmG⟩
    rcases Quotient.exact (Quotient.out_eq (Quotient.mk D.objSetoid H)) with ⟨mH, hmH⟩
    rcases Quotient.exact (Quotient.out_eq (Quotient.mk D.objSetoid (G.kerSeq f))) with ⟨mK, hmK⟩
    induction X using Quotient.inductionOn with | h SX =>
    induction Y using Quotient.inductionOn with | h SY =>
    let M₀ := max (max mφ mG) (max mH mK)
    have hK_entry : ∀ m, M₀ ≤ m → D.entryOf (G_out.kerSeq φ_out) m = D.entryOf K_out m := by
      intro m hm
      have hmφ' : mφ ≤ m := (le_max_left _ _).trans ((le_max_left _ _).trans hm)
      have hmG' : mG ≤ m := (le_max_right _ _).trans ((le_max_left _ _).trans hm)
      have hmH' : mH ≤ m := (le_max_left _ _).trans ((le_max_right _ _).trans hm)
      have hmK' : mK ≤ m := (le_max_right _ _).trans ((le_max_right _ _).trans hm)
      have h1 := D.castEntry_ker_entryOf (hmG m hmG') (hmH m hmH') f φ_out (by
        rw [hmφ m hmφ', D.castHomAt_eq_castEntry (hmG m hmG'),
            D.castHomAt_eq_castEntry (hmH m hmH').symm]
        rfl)
      exact h1.trans (hmK m hmK').symm
    have hincl_ev : ∀ m, M₀ ≤ m →
        (G_out.kerIncl φ_out m).comp (D.castHomAt K_out (G_out.kerSeq φ_out) m) =
        (D.castHomAt G G_out m).comp ((G.kerIncl f m).comp (D.castHomAt K_out (G.kerSeq f) m)) := by
      intro m hm
      have hmφ' : mφ ≤ m := (le_max_left _ _).trans ((le_max_left _ _).trans hm)
      have hmG' : mG ≤ m := (le_max_right _ _).trans ((le_max_left _ _).trans hm)
      have hmH' : mH ≤ m := (le_max_left _ _).trans ((le_max_right _ _).trans hm)
      have hmK' : mK ≤ m := (le_max_right _ _).trans ((le_max_right _ _).trans hm)
      have h1 : D.entryOf (G_out.kerSeq φ_out) m = D.entryOf (G.kerSeq f) m :=
        (hK_entry m hm).trans (hmK m hmK')
      apply AddMonoidHom.ext; intro y
      have hcomp := D.castHomAt_comp_of_eq (hK_entry m hm).symm h1
      have hpt : D.castHomAt (G_out.kerSeq φ_out) (G.kerSeq f) m
          (D.castHomAt K_out (G_out.kerSeq φ_out) m y) = D.castHomAt K_out (G.kerSeq f) m y :=
        DFunLike.congr_fun hcomp y
      have hinc := D.castEntry_ker_incl (hmG m hmG') (hmH m hmH') f φ_out
        (by rw [hmφ m hmφ', D.castHomAt_eq_castEntry (hmG m hmG'),
                D.castHomAt_eq_castEntry (hmH m hmH').symm]; rfl)
        h1 (D.castHomAt K_out (G_out.kerSeq φ_out) m y)
      have h1_eq : D.castEntry h1 (D.castHomAt K_out (G_out.kerSeq φ_out) m y) =
          D.castHomAt K_out (G.kerSeq f) m y := by
        rw [← D.castHomAt_eq_castEntry h1]
        exact hpt
      change G_out.kerIncl φ_out m (D.castHomAt K_out (G_out.kerSeq φ_out) m y) =
        D.castHomAt G G_out m (G.kerIncl f m (D.castHomAt K_out (G.kerSeq f) m y))
      rw [D.castHomAt_eq_castEntry (hmG m hmG').symm, ← h1_eq]
      exact hinc.symm
    have hEq_trans : (heq_obj ▸ D.toWireOrderSystem.kerState φ_hom (Quotient.mk (D.stateSetoid _) SX) :
        D.toWireOrderSystem.State (Quotient.mk D.objSetoid (G.kerSeq f))) =
        D.transportState (G_out.kerSeq φ_out) K_out
          (Quotient.mk (D.stateSetoid _) (SX.restrictHom (G_out.kerIncl φ_out))) := by
      have hhelper : ∀ {Obj₁ Obj₂ : D.toWireOrderSystem.Obj} (h : Obj₁ = Obj₂)
          (S : D.toWireOrderSystem.State Obj₁),
          (h ▸ S : D.toWireOrderSystem.State Obj₂) =
            D.transportState (Quotient.out Obj₁) (Quotient.out Obj₂) S := by
        intro Obj₁ Obj₂ h S
        subst h
        induction S using Quotient.inductionOn with | h S =>
        apply Quotient.sound
        constructor
        · exact D.smallCover_of_subset (Filter.Eventually.of_forall fun m x hx => by
            dsimp [ApproxRaw.imageHom]; rw [D.castHomAt_self]; exact Finset.mem_image.mpr ⟨x, hx, rfl⟩)
        · exact D.smallCover_of_subset (Filter.Eventually.of_forall fun m x hx => by
            dsimp [ApproxRaw.imageHom] at hx; rw [D.castHomAt_self] at hx
            rcases Finset.mem_image.mp hx with ⟨a, ha, rfl⟩; exact ha)
      refine (hhelper heq_obj _).trans ?_
      apply Quotient.sound
      have hrel1 : D.ObjRel (G_out.kerSeq φ_out) (Quotient.out (D.boxKerObj φ_hom)) :=
        @Quotient.exact _ D.objSetoid _ _ (by
          show D.boxKerObj (Quotient.mk (D.homSetoid _ _) φ_out) =
            Quotient.mk D.objSetoid (Quotient.out (D.boxKerObj φ_hom))
          rw [Quotient.out_eq, Quotient.out_eq])
      rcases hrel1 with ⟨m₁, hm₁⟩
      have hcomp_ev : ∀ m, max m₁ M₀ ≤ m →
          (D.castHomAt (Quotient.out (D.boxKerObj φ_hom)) K_out m).comp
            (D.castHomAt (G_out.kerSeq φ_out) (Quotient.out (D.boxKerObj φ_hom)) m) =
          D.castHomAt (G_out.kerSeq φ_out) K_out m := fun m hm => by
        have h1 := hm₁ m ((le_max_left _ _).trans hm)
        have h2 := hK_entry m ((le_max_right _ _).trans hm)
        exact D.castHomAt_comp_of_eq h1 (h1.symm.trans h2)
      constructor
      · refine D.smallCover_of_subset ?_
        filter_upwards [D.hU_atTop (Filter.Ici_mem_atTop (max m₁ M₀))] with m hm z hz
        dsimp [ApproxRaw.imageHom] at hz ⊢
        rcases Finset.mem_image.mp hz with ⟨b, hb, rfl⟩
        rcases Finset.mem_image.mp hb with ⟨a, ha, rfl⟩
        exact Finset.mem_image.mpr ⟨a, ha, (DFunLike.congr_fun (hcomp_ev m hm) a).symm⟩
      · refine D.smallCover_of_subset ?_
        filter_upwards [D.hU_atTop (Filter.Ici_mem_atTop (max m₁ M₀))] with m hm z hz
        dsimp [ApproxRaw.imageHom] at hz ⊢
        rcases Finset.mem_image.mp hz with ⟨a, ha, rfl⟩
        refine Finset.mem_image.mpr
          ⟨_, Finset.mem_image.mpr ⟨a, ha, rfl⟩, DFunLike.congr_fun (hcomp_ev m hm) a⟩
    change D.toWireOrderSystem.le (Quotient.mk (D.stateSetoid _) SY)
        (heq_obj ▸ D.toWireOrderSystem.kerState φ_hom (Quotient.mk (D.stateSetoid _) SX)) ↔ _
    rw [hEq_trans]
    change D.SmallCover SY.sets
        ((SX.restrictHom (G_out.kerIncl φ_out)).imageHom (D.castHomAt (G_out.kerSeq φ_out) K_out)).sets ↔
      D.SmallCover (SY.imageHom (fun m =>
        (D.castHomAt G G_out m).comp ((G.kerIncl f m).comp (D.castHomAt K_out (G.kerSeq f) m)))).sets SX.sets
    have hL_iff :
        D.SmallCover SY.sets
          ((SX.restrictHom (G_out.kerIncl φ_out)).imageHom (D.castHomAt (G_out.kerSeq φ_out) K_out)).sets ↔
        D.SmallCover (SY.imageHom (D.castHomAt K_out (G_out.kerSeq φ_out))).sets
          (SX.restrictHom (G_out.kerIncl φ_out)).sets := by
      constructor
      · intro h
        have h1 := D.smallCover_image_hom (D.castHomAt K_out (G_out.kerSeq φ_out)) h
        have heq : D.SmallCover
            (((SX.restrictHom (G_out.kerIncl φ_out)).imageHom (D.castHomAt (G_out.kerSeq φ_out) K_out)).imageHom
              (D.castHomAt K_out (G_out.kerSeq φ_out))).sets
            (SX.restrictHom (G_out.kerIncl φ_out)).sets := by
          refine D.smallCover_of_subset ?_
          filter_upwards [D.hU_atTop (Filter.Ici_mem_atTop M₀)] with m hm
          dsimp [ApproxRaw.imageHom]
          rw [Finset.image_image]
          intro z hz
          rcases Finset.mem_image.mp hz with ⟨a, ha, rfl⟩
          have hc := D.castHomAt_comp_of_eq (hK_entry m hm) (hK_entry m hm).symm
          rw [D.castHomAt_self] at hc
          simpa [Function.comp] using (DFunLike.congr_fun hc a).symm ▸ ha
        exact D.smallCover_trans h1 heq
      · intro h
        have h1 := D.smallCover_image_hom (D.castHomAt (G_out.kerSeq φ_out) K_out) h
        have heq : D.SmallCover SY.sets
            ((SY.imageHom (D.castHomAt K_out (G_out.kerSeq φ_out))).imageHom
              (D.castHomAt (G_out.kerSeq φ_out) K_out)).sets := by
          refine D.smallCover_of_subset ?_
          filter_upwards [D.hU_atTop (Filter.Ici_mem_atTop M₀)] with m hm
          dsimp [ApproxRaw.imageHom]
          rw [Finset.image_image]
          intro z hz
          have hc := D.castHomAt_comp_of_eq (hK_entry m hm).symm (hK_entry m hm)
          rw [D.castHomAt_self] at hc
          exact Finset.mem_image.mpr ⟨z, hz, DFunLike.congr_fun hc z⟩
        exact D.smallCover_trans heq h1
    rw [hL_iff, SY.restrictHom_arrow_iff (G_out.kerIncl φ_out) (D.castHomAt K_out (G_out.kerSeq φ_out)) SX]
    have hcomp_eq₁ :
        D.SmallCover (SY.imageHom (fun m => (G_out.kerIncl φ_out m).comp (D.castHomAt K_out (G_out.kerSeq φ_out) m))).sets
          (SY.imageHom (fun m => (D.castHomAt G G_out m).comp ((G.kerIncl f m).comp (D.castHomAt K_out (G.kerSeq f) m)))).sets := by
      refine D.smallCover_of_subset ?_
      filter_upwards [D.hU_atTop (Filter.Ici_mem_atTop M₀)] with m hm z hz
      dsimp [ApproxRaw.imageHom] at hz ⊢
      rcases Finset.mem_image.mp hz with ⟨a, ha, rfl⟩
      exact Finset.mem_image.mpr ⟨a, ha, (DFunLike.congr_fun (hincl_ev m hm) a).symm⟩
    have hcomp_eq₂ :
        D.SmallCover (SY.imageHom (fun m => (D.castHomAt G G_out m).comp ((G.kerIncl f m).comp (D.castHomAt K_out (G.kerSeq f) m)))).sets
          (SY.imageHom (fun m => (G_out.kerIncl φ_out m).comp (D.castHomAt K_out (G_out.kerSeq φ_out) m))).sets := by
      refine D.smallCover_of_subset ?_
      filter_upwards [D.hU_atTop (Filter.Ici_mem_atTop M₀)] with m hm z hz
      dsimp [ApproxRaw.imageHom] at hz ⊢
      rcases Finset.mem_image.mp hz with ⟨a, ha, rfl⟩
      exact Finset.mem_image.mpr ⟨a, ha, DFunLike.congr_fun (hincl_ev m hm) a⟩
    exact ⟨fun h => D.smallCover_trans hcomp_eq₂ h, fun h => D.smallCover_trans hcomp_eq₁ h⟩

end ModelBody

end BoxWireScaleData

end BoxWirePart1

/-! #### Part 2: Opposed Periodic Box `B(u)` on `(ZMod (Q * L))^p`, Doubling, Scalar Arrows,
and Cold/Hot Digit Tests -/

section BoxWirePart2

open Classical

/-- Closed periodic `L∞` box `B(u) = { x : Fin p → ZMod N | torusDist x 0 ≤ u }`. -/
def periodicBox {p N : ℕ} [NeZero N] (u : ℕ) : Finset (Fin p → ZMod N) :=
  Finset.univ.filter (fun x => torusDist x 0 ≤ u)

lemma mem_periodicBox {p N : ℕ} [NeZero N] {u : ℕ} {x : Fin p → ZMod N} :
    x ∈ periodicBox u ↔ torusDist x 0 ≤ u := by
  simp [periodicBox]

lemma zero_mem_periodicBox {p N : ℕ} [NeZero N] (u : ℕ) :
    (0 : Fin p → ZMod N) ∈ periodicBox u := by
  rw [mem_periodicBox, torusDist_self]
  exact Nat.zero_le u

lemma torusCoordDist_neg_zero {N : ℕ} (a : ZMod N) :
    torusCoordDist (-a) 0 = torusCoordDist a 0 := by
  unfold torusCoordDist
  simp only [sub_zero, zero_sub, neg_neg]
  exact min_comm _ _

lemma neg_mem_periodicBox {p N : ℕ} [NeZero N] {u : ℕ} {x : Fin p → ZMod N}
    (hx : x ∈ periodicBox u) : -x ∈ periodicBox u := by
  rw [mem_periodicBox] at hx ⊢
  have hEq : torusDist (-x) 0 = torusDist x 0 := by
    unfold torusDist
    congr 1; funext i; exact torusCoordDist_neg_zero (x i)
  rwa [hEq]

lemma finsetAdd_periodicBox_subset {p N : ℕ} [NeZero N] (u v : ℕ) :
    finsetAdd (periodicBox (p := p) (N := N) u) (periodicBox v) ⊆ periodicBox (u + v) := by
  intro z hz
  rcases mem_finsetAdd.mp hz with ⟨a, ha, b, hb, rfl⟩
  rw [mem_periodicBox] at ha hb ⊢
  have h1 : torusDist (a + b) 0 ≤ torusDist (a + b) b + torusDist b 0 :=
    torusDist_triangle (a + b) b 0
  have h2 : torusDist (a + b) b = torusDist a 0 := by
    simpa [zero_add] using torusDist_add_right a 0 b
  omega

lemma centeredLift_cast_self {N : ℕ} [NeZero N] (a : ZMod N) :
    (centeredLift a : ZMod N) = a := by
  unfold centeredLift
  split_ifs
  · simp
  · simp

lemma torusCoordDist_le_of_centeredLift_sub {N u : ℕ} [NeZero N] {a b : ZMod N}
    (h : (centeredLift a - centeredLift b).natAbs ≤ u) :
    torusCoordDist a b ≤ u := by
  set z : ℤ := centeredLift a - centeredLift b
  have hz_cast : (z : ZMod N) = a - b := by
    simp [z, centeredLift_cast_self]
  unfold torusCoordDist
  by_cases hz : 0 ≤ z
  · have hnat : ((z.natAbs : ℕ) : ZMod N) = a - b := by
      rw [← hz_cast, ← Int.cast_natCast, Int.natAbs_of_nonneg hz]
    have hval : (a - b).val ≤ z.natAbs := by
      rw [← hnat, ZMod.val_natCast]; exact Nat.mod_le _ _
    exact (min_le_left _ _).trans (hval.trans h)
  · have hneg : 0 ≤ -z := by omega
    have hnat : (((-z).natAbs : ℕ) : ZMod N) = b - a := by
      have : ((-z : ℤ) : ZMod N) = b - a := by rw [Int.cast_neg, hz_cast]; ring
      rw [← this, ← Int.cast_natCast, Int.natAbs_of_nonneg hneg]
    have hval : (b - a).val ≤ z.natAbs := by
      rw [← hnat, ZMod.val_natCast]
      exact (Nat.mod_le _ _).trans (by rw [Int.natAbs_neg])
    exact (min_le_right _ _).trans (hval.trans h)

lemma torusCoordDist_zsmul_zero_le {N : ℕ} [NeZero N] (z : ℤ) (a : ZMod N) :
    torusCoordDist (z • a) 0 ≤ z.natAbs * torusCoordDist a 0 := by
  have h1 : ∀ (k : ℕ), torusCoordDist (k • a) 0 ≤ k * torusCoordDist a 0 := by
    intro k
    induction k with
    | zero => simp [torusCoordDist_self]
    | succ k ih =>
      rw [succ_nsmul]
      have htri := torusCoordDist_triangle (k • a + a) a 0
      have hsh : torusCoordDist (k • a + a) a = torusCoordDist (k • a) 0 := by
        simpa [zero_add] using torusCoordDist_add_right (k • a) 0 a
      rw [hsh] at htri
      have : (k + 1) * torusCoordDist a 0 = k * torusCoordDist a 0 + torusCoordDist a 0 := by ring
      omega
  cases z with
  | ofNat k =>
    simpa [Int.ofNat_eq_natCast] using h1 k
  | negSucc k =>
    have heq : Int.negSucc k • a = -((k + 1) • a) := by
      rw [negSucc_zsmul]
    rw [heq, torusCoordDist_neg_zero]
    exact h1 (k + 1)

/-- **Universal `k`-Scale Box Covering & Subgroup-Box Doubling Lemma:**
For ANY `S ⊆ periodicBox (k * u)` in `Fin p → ZMod N`, `S` can be covered by at most
`(2 * k + 1) ^ p` translates (centered in `S`!) of `periodicBox u`, AND if `S` lies in a
subgroup `U`, then `S.card ≤ (2 * k + 1) ^ p * (U ∩ periodicBox u).card`. -/
theorem box_partition_cover_and_subgroup_card {p N k u : ℕ} [NeZero N]
    (S : Finset (Fin p → ZMod N)) (hS : S ⊆ periodicBox (k * u)) :
    (∃ T : Finset (Fin p → ZMod N), T ⊆ S ∧ T.card ≤ (2 * k + 1) ^ p ∧
      ∀ x ∈ S, ∃ t ∈ T, x - t ∈ periodicBox u) ∧
    (∀ U : AddSubgroup (Fin p → ZMod N), (∀ x ∈ S, x ∈ U) →
      S.card ≤ (2 * k + 1) ^ p * (Finset.univ.filter (fun x => x ∈ U ∧ x ∈ periodicBox u)).card) := by
  classical
  -- Map each `x ∈ S` to a bucket `Fin p → Fin (2 * k + 1)` via `⌊centeredLift (x i) / u⌋ + k`
  let bucket : (Fin p → ZMod N) → (Fin p → Fin (2 * k + 1)) := fun x i =>
    if hu : 0 < u then
      let q : ℤ := centeredLift (x i) / (u : ℤ)
      if hq : 0 ≤ q + (k : ℤ) ∧ (q + (k : ℤ)).toNat < 2 * k + 1 then
        ⟨(q + (k : ℤ)).toNat, hq.2⟩
      else ⟨0, by omega⟩
    else ⟨0, by omega⟩
  have hbucket_close : ∀ x ∈ S, ∀ y ∈ S, bucket x = bucket y → x - y ∈ periodicBox u := by
    intro x hx y hy hbeq
    have hx' : torusDist x 0 ≤ k * u := mem_periodicBox.mp (hS hx)
    have hy' : torusDist y 0 ≤ k * u := mem_periodicBox.mp (hS hy)
    rw [mem_periodicBox]
    unfold torusDist
    rw [Finset.sup_le_iff]
    intro i _
    have hxi : (centeredLift (x i)).natAbs ≤ k * u := by
      rw [centeredLift_natAbs]; exact (torusCoordDist_le_torusDist x 0 i).trans hx'
    have hyi : (centeredLift (y i)).natAbs ≤ k * u := by
      rw [centeredLift_natAbs]; exact (torusCoordDist_le_torusDist y 0 i).trans hy'
    change torusCoordDist (x i - y i) 0 ≤ u
    have hsh : torusCoordDist (x i - y i) 0 = torusCoordDist (x i) (y i) := by
      simpa [sub_add_cancel, zero_add] using (torusCoordDist_add_right (x i - y i) 0 (y i)).symm
    rw [hsh]
    by_cases hu : 0 < u
    · have hq_bounds : ∀ z : ℤ, z.natAbs ≤ k * u →
          0 ≤ z / (u : ℤ) + (k : ℤ) ∧ (z / (u : ℤ) + (k : ℤ)).toNat < 2 * k + 1 := by
        intro z hz
        have huZ : (0 : ℤ) < (u : ℤ) := Nat.cast_pos.mpr hu
        have hlo : -((k : ℤ) * (u : ℤ)) ≤ z := by omega
        have hhi : z ≤ (k : ℤ) * (u : ℤ) := by omega
        have hd_lo : -(k : ℤ) ≤ z / (u : ℤ) := by
          have := Int.ediv_le_ediv huZ hlo
          have hdiv : -((k : ℤ) * (u : ℤ)) / (u : ℤ) = -(k : ℤ) := by
            rw [← neg_mul, Int.mul_ediv_cancel _ huZ.ne']
          linarith
        have hd_hi : z / (u : ℤ) ≤ (k : ℤ) := by
          have := Int.ediv_le_ediv huZ hhi
          rwa [Int.mul_ediv_cancel _ huZ.ne'] at this
        omega
      have hbx := hq_bounds (centeredLift (x i)) hxi
      have hby := hq_bounds (centeredLift (y i)) hyi
      have hbi := congrArg Fin.val (congrFun hbeq i)
      simp only [bucket, hu, hbx, hby, and_self, ↓reduceDIte] at hbi
      have hq_eq : centeredLift (x i) / (u : ℤ) = centeredLift (y i) / (u : ℤ) := by omega
      have huZ : (0 : ℤ) < (u : ℤ) := Nat.cast_pos.mpr hu
      have hdx := Int.emod_add_mul_ediv (centeredLift (x i)) (u : ℤ)
      have hdy := Int.emod_add_mul_ediv (centeredLift (y i)) (u : ℤ)
      have hrx1 := Int.emod_nonneg (centeredLift (x i)) huZ.ne'
      have hrx2 := Int.emod_lt_of_pos (centeredLift (x i)) huZ
      have hry1 := Int.emod_nonneg (centeredLift (y i)) huZ.ne'
      have hry2 := Int.emod_lt_of_pos (centeredLift (y i)) huZ
      have hdiff_eq : centeredLift (x i) - centeredLift (y i) =
          centeredLift (x i) % (u : ℤ) - centeredLift (y i) % (u : ℤ) := by
        rw [hq_eq] at hdx; linarith
      have hsub_abs : (centeredLift (x i) - centeredLift (y i)).natAbs ≤ u := by
        rw [hdiff_eq]; omega
      exact torusCoordDist_le_of_centeredLift_sub hsub_abs
    · have hu0 : u = 0 := by omega
      subst hu0
      have hx0 : centeredLift (x i) = 0 := by omega
      have hy0 : centeredLift (y i) = 0 := by omega
      exact torusCoordDist_le_of_centeredLift_sub (by simp [hx0, hy0])
  -- Pick one representative `rep b ∈ S` in each occupied bucket `b ∈ S.image bucket`
  let B := S.image bucket
  have hB_card : B.card ≤ (2 * k + 1) ^ p := by
    calc B.card ≤ Fintype.card (Fin p → Fin (2 * k + 1)) := Finset.card_le_univ B
      _ = (2 * k + 1) ^ p := by rw [Fintype.card_fun, Fintype.card_fin, Fintype.card_fin]
  let rep : (Fin p → Fin (2 * k + 1)) → (Fin p → ZMod N) := fun b =>
    if h : ∃ x ∈ S, bucket x = b then Classical.choose h else 0
  have hrep_spec : ∀ b ∈ B, rep b ∈ S ∧ bucket (rep b) = b := fun b hb => by
    have hex : ∃ x ∈ S, bucket x = b := Finset.mem_image.mp hb
    simpa [rep, hex] using Classical.choose_spec hex
  let T := B.image rep
  have hT_sub : T ⊆ S := by
    intro t ht
    rcases Finset.mem_image.mp ht with ⟨b, hb, rfl⟩
    exact (hrep_spec b hb).1
  have hT_card : T.card ≤ (2 * k + 1) ^ p := Finset.card_image_le.trans hB_card
  have hT_cov : ∀ x ∈ S, ∃ t ∈ T, x - t ∈ periodicBox u := fun x hx => by
    have hb : bucket x ∈ B := Finset.mem_image_of_mem bucket hx
    refine ⟨rep (bucket x), Finset.mem_image_of_mem rep hb, ?_⟩
    exact hbucket_close x hx (rep (bucket x)) (hrep_spec _ hb).1 (hrep_spec _ hb).2.symm
  refine ⟨⟨T, hT_sub, hT_card, hT_cov⟩, fun U hSU => ?_⟩
  let UB := Finset.univ.filter (fun x : Fin p → ZMod N => x ∈ U ∧ x ∈ periodicBox u)
  have hcov_UB : CoversBy ((2 * k + 1) ^ p) S UB := by
    refine ⟨T, hT_card, fun x hx => ?_⟩
    rcases hT_cov x hx with ⟨t, htT, hxt⟩
    refine ⟨t, htT, x - t, Finset.mem_filter.mpr ⟨Finset.mem_univ _,
      U.sub_mem (hSU x hx) (hSU t (hT_sub htT)), hxt⟩, (add_sub_cancel t x).symm⟩
  exact coversBy_card_le hcov_UB

/-- **Periodic Box Doubling (`5^p`):** `2 B(u)` is covered by at most `5^p` translates of `B(u)`. -/
theorem periodicBox_doubling {p N u : ℕ} [NeZero N] :
    CoversBy (5 ^ p) (finsetAdd (periodicBox (p := p) (N := N) u) (periodicBox u)) (periodicBox u) := by
  have h := (box_partition_cover_and_subgroup_card (k := 2) (u := u)
    (periodicBox (p := p) (N := N) (2 * u)) Finset.Subset.rfl).1
  rcases h with ⟨T, _, hT_card, hT_cov⟩
  refine ⟨T, by simpa using hT_card, fun x hx => ?_⟩
  have hx2 : x ∈ periodicBox (2 * u) := by
    have hsub := finsetAdd_periodicBox_subset (p := p) (N := N) u u
    rw [← two_mul] at hsub
    exact hsub hx
  rcases hT_cov x hx2 with ⟨t, htT, hxt⟩
  exact ⟨t, htT, x - t, hxt, (add_sub_cancel t x).symm⟩

/-- **Subgroup-Intersected Box Doubling (`5^p`):**
For ANY subgroup `U ≤ (Fin p → ZMod N)` and radius `u`, `|U ∩ B(2u)| ≤ 5^p |U ∩ B(u)|`. -/
theorem subgroup_periodicBox_doubling {p N u : ℕ} [NeZero N]
    (U : AddSubgroup (Fin p → ZMod N)) :
    (Finset.univ.filter (fun x : Fin p → ZMod N => x ∈ U ∧ x ∈ periodicBox (2 * u))).card ≤
      5 ^ p * (Finset.univ.filter (fun x : Fin p → ZMod N => x ∈ U ∧ x ∈ periodicBox u)).card := by
  have h := (box_partition_cover_and_subgroup_card (k := 2) (u := u)
    (Finset.univ.filter (fun x : Fin p → ZMod N => x ∈ U ∧ x ∈ periodicBox (2 * u)))
    (fun _ hx => (Finset.mem_filter.mp hx).2.2)).2 U (fun _ hx => (Finset.mem_filter.mp hx).2.1)
  simpa using h

/-- **Integer Scalar Covering (`(2|z| + 1)^p`):**
For ANY `z : ℤ`, `z • B(u)` is covered by at most `(2 * z.natAbs + 1)^p` translates of `B(u)`. -/
theorem periodicBox_zsmul_coversBy {p N u : ℕ} [NeZero N] (z : ℤ) :
    CoversBy ((2 * z.natAbs + 1) ^ p)
      ((periodicBox (p := p) (N := N) u).image (fun x => z • x)) (periodicBox u) := by
  have hsub : (periodicBox (p := p) (N := N) u).image (fun x => z • x) ⊆
      periodicBox (z.natAbs * u) := by
    intro y hy
    rcases Finset.mem_image.mp hy with ⟨x, hx, rfl⟩
    rw [mem_periodicBox] at hx ⊢
    unfold torusDist
    rw [Finset.sup_le_iff]
    intro i _
    exact (torusCoordDist_zsmul_zero_le z (x i)).trans
      (Nat.mul_le_mul_left _ ((torusCoordDist_le_torusDist x 0 i).trans hx))
  rcases (box_partition_cover_and_subgroup_card (k := z.natAbs) (u := u) _ hsub).1 with
    ⟨T, _, hT_card, hT_cov⟩
  exact ⟨T, hT_card, fun y hy => by
    rcases hT_cov y hy with ⟨t, ht, hyt⟩
    exact ⟨t, ht, y - t, hyt, (add_sub_cancel t y).symm⟩⟩

/-- **Periodic Box Cardinality Bounds (`Q^p ≤ |B(Q)| ≤ (2Q + 1)^p`):** -/
theorem periodicBox_card_bounds {p Q L : ℕ} (hQ : 0 < Q) (hL : 0 < L) :
    let _ : NeZero (Q * L) := ⟨(Nat.mul_pos hQ hL).ne'⟩
    Q ^ p ≤ (periodicBox (p := p) (N := Q * L) Q).card ∧
      (periodicBox (p := p) (N := Q * L) Q).card ≤ (2 * Q + 1) ^ p := by
  have : NeZero (Q * L) := ⟨(Nat.mul_pos hQ hL).ne'⟩
  constructor
  · let ι : (Fin p → Fin Q) → (Fin p → ZMod (Q * L)) := fun u i => ((u i).val : ZMod (Q * L))
    have hinj : Function.Injective ι := fun u v hEq => by
      ext i
      have hi := congrArg ZMod.val (congrFun hEq i)
      have hu : (u i).val < Q * L := lt_of_lt_of_le (u i).isLt (Nat.le_mul_of_pos_right Q hL)
      have hv : (v i).val < Q * L := lt_of_lt_of_le (v i).isLt (Nat.le_mul_of_pos_right Q hL)
      simpa [ι, ZMod.val_natCast, Nat.mod_eq_of_lt hu, Nat.mod_eq_of_lt hv] using hi
    have hmaps : Finset.univ.image ι ⊆ periodicBox (p := p) (N := Q * L) Q := by
      intro x hx
      rcases Finset.mem_image.mp hx with ⟨u, _, rfl⟩
      rw [mem_periodicBox]
      unfold torusDist
      rw [Finset.sup_le_iff]
      intro i _
      have hu : (u i).val < Q * L := lt_of_lt_of_le (u i).isLt (Nat.le_mul_of_pos_right Q hL)
      unfold torusCoordDist
      refine (min_le_left _ _).trans ?_
      change (((u i).val : ZMod (Q * L)) - 0).val ≤ Q
      rw [sub_zero, ZMod.val_natCast, Nat.mod_eq_of_lt hu]
      exact (u i).isLt.le
    calc Q ^ p = Fintype.card (Fin p → Fin Q) := by rw [Fintype.card_fun, Fintype.card_fin, Fintype.card_fin]
      _ = (Finset.univ.image ι).card := (Finset.card_image_of_injective Finset.univ hinj).symm
      _ ≤ (periodicBox (p := p) (N := Q * L) Q).card := Finset.card_le_card hmaps
  · let ψ : (Fin p → ZMod (Q * L)) → (Fin p → Fin (2 * Q + 1)) := fun x i =>
      if h : 0 ≤ centeredLift (x i) + (Q : ℤ) ∧ (centeredLift (x i) + (Q : ℤ)).toNat < 2 * Q + 1 then
        ⟨(centeredLift (x i) + (Q : ℤ)).toNat, h.2⟩
      else ⟨0, by omega⟩
    have hinj : Set.InjOn ψ (periodicBox (p := p) (N := Q * L) Q) := by
      intro x hx y hy hEq
      have hx' := mem_periodicBox.mp hx
      have hy' := mem_periodicBox.mp hy
      ext i
      have hxi : (centeredLift (x i)).natAbs ≤ Q := by
        rw [centeredLift_natAbs]; exact (torusCoordDist_le_torusDist x 0 i).trans hx'
      have hyi : (centeredLift (y i)).natAbs ≤ Q := by
        rw [centeredLift_natAbs]; exact (torusCoordDist_le_torusDist y 0 i).trans hy'
      have hbx : 0 ≤ centeredLift (x i) + (Q : ℤ) ∧ (centeredLift (x i) + (Q : ℤ)).toNat < 2 * Q + 1 := by omega
      have hby : 0 ≤ centeredLift (y i) + (Q : ℤ) ∧ (centeredLift (y i) + (Q : ℤ)).toNat < 2 * Q + 1 := by omega
      have hi := congrArg Fin.val (congrFun hEq i)
      simp only [ψ, hbx, hby, and_self, ↓reduceDIte] at hi
      have hcl : centeredLift (x i) = centeredLift (y i) := by omega
      rw [← centeredLift_cast_self (x i), ← centeredLift_cast_self (y i), hcl]
    calc (periodicBox (p := p) (N := Q * L) Q).card
        = ((periodicBox (p := p) (N := Q * L) Q).image ψ).card := (Finset.card_image_of_injOn hinj).symm
      _ ≤ Fintype.card (Fin p → Fin (2 * Q + 1)) := Finset.card_le_univ _
      _ = (2 * Q + 1) ^ p := by rw [Fintype.card_fun, Fintype.card_fin, Fintype.card_fin]

/-- The `L`-torsion digit subgroup `D_L = { x : Fin p → ZMod (Q * L) | L • x = 0 }`. -/
def digitTorsionSubgroup (p Q L : ℕ) : AddSubgroup (Fin p → ZMod (Q * L)) where
  carrier := { x | L • x = 0 }
  zero_mem' := by simp
  add_mem' := fun {a b} ha hb => by
    change L • (a + b) = 0
    rw [smul_add, ha, hb, add_zero]
  neg_mem' := fun {a} ha => by
    change L • (-a) = 0
    rw [smul_neg, ha, neg_zero]

/-- **Opposed Periodic Box Digit Test (Cold & Hot Simultaneously):**
On `G = Fin p → ZMod (Q * L)` with `L`-torsion subgroup `D = digitTorsionSubgroup p Q L`:
1. **Cold digit bound:** `|2 B(Q) ∩ D| ≤ 5^p` (independent of `Q, L`!).
2. **Hot digit surjectivity:** `q_D(B(Q)) = G / D` (every coset of `D` meets `B(Q)`!). -/
theorem opposed_periodicBox_digit_tests {p Q L : ℕ} (hQ : 0 < Q) (hL : 0 < L) :
    let _ : NeZero (Q * L) := ⟨(Nat.mul_pos hQ hL).ne'⟩
    let D := digitTorsionSubgroup p Q L
    let B := periodicBox (p := p) (N := Q * L) Q
    ((finsetAdd B B).filter (fun x => x ∈ D)).card ≤ 5 ^ p ∧
      B.image (QuotientAddGroup.mk' D) = Finset.univ := by
  classical
  intro _ D B
  constructor
  · -- Every `x ∈ D ∩ B(2Q)` has `Q ∣ centeredLift (x i)` and `|centeredLift (x i)| ≤ 2 Q` (≤ 5 choices per coord)
    let code : (Fin p → ZMod (Q * L)) → (Fin p → Fin 5) := fun x i =>
      let q : ℤ := centeredLift (x i) / (Q : ℤ)
      if h : 0 ≤ q + 2 ∧ (q + 2).toNat < 5 then ⟨(q + 2).toNat, h.2⟩ else ⟨0, by omega⟩
    have hinj : Set.InjOn code ↑((finsetAdd B B).filter (fun x => x ∈ D)) := by
      intro x hx y hy hEq
      have hx' := Finset.mem_filter.mp (Finset.mem_coe.mp hx)
      have hy' := Finset.mem_filter.mp (Finset.mem_coe.mp hy)
      have hx2 : torusDist x 0 ≤ 2 * Q := by
        have hsub := finsetAdd_periodicBox_subset (p := p) (N := Q * L) Q Q
        rw [← two_mul] at hsub
        exact mem_periodicBox.mp (hsub hx'.1)
      have hy2 : torusDist y 0 ≤ 2 * Q := by
        have hsub := finsetAdd_periodicBox_subset (p := p) (N := Q * L) Q Q
        rw [← two_mul] at hsub
        exact mem_periodicBox.mp (hsub hy'.1)
      have hdvd_Q : ∀ v : Fin p → ZMod (Q * L), v ∈ D → ∀ i, (Q : ℤ) ∣ centeredLift (v i) := by
        intro v hv i
        have hv0 : (L : ZMod (Q * L)) * v i = 0 := by
          have := congrFun hv i
          simpa [nsmul_eq_mul] using this
        have hcast0 : (((L : ℤ) * centeredLift (v i) : ℤ) : ZMod (Q * L)) = 0 := by
          simpa [centeredLift_cast_self] using hv0
        have hdvdQL : ((Q * L : ℕ) : ℤ) ∣ (L : ℤ) * centeredLift (v i) :=
          (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp hcast0
        rcases hdvdQL with ⟨c, hc⟩
        refine ⟨c, ?_⟩
        have hL_ne : (L : ℤ) ≠ 0 := Nat.cast_ne_zero.mpr hL.ne'
        have hc' : (L : ℤ) * centeredLift (v i) = (L : ℤ) * ((Q : ℤ) * c) := by
          push_cast at hc; linarith
        exact mul_left_cancel₀ hL_ne hc'
      ext i
      have hxi : (centeredLift (x i)).natAbs ≤ 2 * Q := by
        rw [centeredLift_natAbs]; exact (torusCoordDist_le_torusDist x 0 i).trans hx2
      have hyi : (centeredLift (y i)).natAbs ≤ 2 * Q := by
        rw [centeredLift_natAbs]; exact (torusCoordDist_le_torusDist y 0 i).trans hy2
      rcases hdvd_Q x hx'.2 i with ⟨kx, hkx⟩
      rcases hdvd_Q y hy'.2 i with ⟨ky, hky⟩
      have hQZ : (0 : ℤ) < (Q : ℤ) := Nat.cast_pos.mpr hQ
      have hqx : centeredLift (x i) / (Q : ℤ) = kx := by
        rw [hkx, Int.mul_ediv_cancel_left _ hQZ.ne']
      have hqy : centeredLift (y i) / (Q : ℤ) = ky := by
        rw [hky, Int.mul_ediv_cancel_left _ hQZ.ne']
      have hkx_bd : -2 ≤ kx ∧ kx ≤ 2 := by
        have h1 : -((2 : ℤ) * (Q : ℤ)) ≤ (Q : ℤ) * kx := by omega
        have h2 : (Q : ℤ) * kx ≤ (2 : ℤ) * (Q : ℤ) := by omega
        constructor <;> nlinarith
      have hky_bd : -2 ≤ ky ∧ ky ≤ 2 := by
        have h1 : -((2 : ℤ) * (Q : ℤ)) ≤ (Q : ℤ) * ky := by omega
        have h2 : (Q : ℤ) * ky ≤ (2 : ℤ) * (Q : ℤ) := by omega
        constructor <;> nlinarith
      have hbx : 0 ≤ centeredLift (x i) / (Q : ℤ) + 2 ∧ (centeredLift (x i) / (Q : ℤ) + 2).toNat < 5 := by omega
      have hby : 0 ≤ centeredLift (y i) / (Q : ℤ) + 2 ∧ (centeredLift (y i) / (Q : ℤ) + 2).toNat < 5 := by omega
      have hi := congrArg Fin.val (congrFun hEq i)
      simp only [code, hbx, hby, and_self, ↓reduceDIte] at hi
      have hkEq : kx = ky := by omega
      rw [← centeredLift_cast_self (x i), ← centeredLift_cast_self (y i), hkx, hky, hkEq]
    calc ((finsetAdd B B).filter (fun x => x ∈ D)).card
        = (((finsetAdd B B).filter (fun x => x ∈ D)).image code).card :=
          (Finset.card_image_of_injOn hinj).symm
      _ ≤ Fintype.card (Fin p → Fin 5) := Finset.card_le_univ _
      _ = 5 ^ p := by rw [Fintype.card_fun, Fintype.card_fin, Fintype.card_fin]
  · ext z
    simp only [Finset.mem_image, Finset.mem_univ, iff_true]
    induction z using QuotientAddGroup.induction_on with | H y =>
    let r : Fin p → ZMod (Q * L) := fun i => (((y i).val % Q : ℕ) : ZMod (Q * L))
    have hrB : r ∈ B := by
      rw [mem_periodicBox]
      unfold torusDist
      rw [Finset.sup_le_iff]
      intro i _
      have hmod_lt : (y i).val % Q < Q := Nat.mod_lt _ hQ
      have hmod_ltN : (y i).val % Q < Q * L := lt_of_lt_of_le hmod_lt (Nat.le_mul_of_pos_right Q hL)
      unfold torusCoordDist
      refine (min_le_left _ _).trans ?_
      change (((y i).val % Q : ZMod (Q * L)) - 0).val ≤ Q
      rw [sub_zero, ZMod.val_natCast, Nat.mod_eq_of_lt hmod_ltN]
      exact hmod_lt.le
    refine ⟨r, hrB, ?_⟩
    change QuotientAddGroup.mk r = QuotientAddGroup.mk y
    rw [QuotientAddGroup.eq]
    show L • (-r + y) = 0
    ext i
    simp only [Pi.smul_apply, Pi.add_apply, Pi.neg_apply, Pi.zero_apply, nsmul_eq_mul]
    have hdiv : Q * ((y i).val / Q) + (y i).val % Q = (y i).val := Nat.div_add_mod (y i).val Q
    have hdiff : -r i + y i = (((Q * ((y i).val / Q) : ℕ) : ZMod (Q * L))) := by
      have hcast := congrArg (fun k : ℕ => (k : ZMod (Q * L))) hdiv
      push_cast at hcast
      rw [ZMod.natCast_zmod_val] at hcast
      dsimp only [r]
      calc -(((y i).val % Q : ℕ) : ZMod (Q * L)) + y i
          = -(((y i).val % Q : ℕ) : ZMod (Q * L)) +
              ((Q : ZMod (Q * L)) * (((y i).val / Q : ℕ) : ZMod (Q * L)) +
                (((y i).val % Q : ℕ) : ZMod (Q * L))) := by rw [hcast]
        _ = ((Q * ((y i).val / Q) : ℕ) : ZMod (Q * L)) := by push_cast; ring
    rw [hdiff]
    have hmul : (L : ZMod (Q * L)) * (((Q * ((y i).val / Q) : ℕ) : ZMod (Q * L))) =
        (((Q * L : ℕ) : ZMod (Q * L))) * (((y i).val / Q : ℕ) : ZMod (Q * L)) := by
      push_cast; ring
    rw [hmul, ZMod.natCast_self, zero_mul]

def boxModelK (m : ℕ) : ℝ := (m : ℝ) + 16
def boxModelL (m : ℕ) : ℕ := m + 16
def boxModelQ (m : ℕ) : ℕ := m + 16
def boxModelN (m : ℕ) : ℕ := boxModelQ m * boxModelL m

private noncomputable abbrev boxModelData : BoxWireScaleData where
  U := Ultrafilter.of Filter.atTop
  hU_atTop := Ultrafilter.of_le Filter.atTop
  kSeq := boxModelK
  NSeq := boxModelN
  hN_pos := fun m => Nat.mul_pos (by dsimp [boxModelQ]; omega) (by dsimp [boxModelL]; omega)
  hr_tendsto := (Real.tendsto_log_atTop.comp
    (Filter.tendsto_atTop_add_const_right _ 16 tendsto_natCast_atTop_atTop)).mono_left
      (Ultrafilter.of_le Filter.atTop)
  C_mod := 2
  hC_mod := by norm_num
  hN_log_le := Filter.Eventually.of_forall fun m => by
    have hN_cast : (boxModelN m : ℝ) = (boxModelK m) ^ 2 := by
      dsimp [boxModelN, boxModelQ, boxModelL, boxModelK]; push_cast; ring
    rw [hN_cast, Real.log_pow]; norm_num

private noncomputable def boxModelRaw :
    boxModelData.ApproxRaw (MixedSubquotSeq.fullSeq 2 boxModelN) where
  sets m :=
    have : NeZero (boxModelN m) := ⟨(boxModelData.hN_pos m).ne'⟩
    (periodicBox (p := 2) (N := boxModelN m) (boxModelQ m)).image
      (MixedSubquotSeq.fullSeqEquiv 2 boxModelN m)
  zero_mem m := by
    have : NeZero (boxModelN m) := ⟨(boxModelData.hN_pos m).ne'⟩
    exact Finset.mem_image.mpr ⟨0, zero_mem_periodicBox (boxModelQ m), map_zero _⟩
  symm m x hx := by
    have : NeZero (boxModelN m) := ⟨(boxModelData.hN_pos m).ne'⟩
    rcases Finset.mem_image.mp hx with ⟨v, hv, rfl⟩
    exact Finset.mem_image.mpr ⟨-v, neg_mem_periodicBox hv, map_neg _ v⟩
  doubling := by
    refine ⟨fun _ => 5 ^ 2, boxModelData.isSmall_const (5 ^ 2), Filter.Eventually.of_forall fun m => ?_⟩
    have : NeZero (boxModelN m) := ⟨(boxModelData.hN_pos m).ne'⟩
    have hdoub := coversBy_image_hom (MixedSubquotSeq.fullSeqEquiv 2 boxModelN m).toAddMonoidHom
      (periodicBox_doubling (p := 2) (N := boxModelN m) (u := boxModelQ m))
    rw [finsetAdd_image_hom] at hdoub
    exact hdoub

/-- **Concrete Non-Degenerate Opposed-Box Wire Model Instantiation (`Type 0`):**
Exhibits a `BoxWireScaleData` on `k_m = L_m = Q_m = m + 16`, `N_m = (m + 16)^2`, `p = 2`
together with `W : WireOrderSystem`, `real : FiniteWireSeqRealization W kSeq NSeq`,
and the opposed periodic box state `S = [B(Q_m)]` on `G = fullSeq 2 NSeq` such that:
1. `W.logCard (real.realObj G) = 4` and `W.size S = 2` (strictly intermediate: `0 < 2 < 4`);
2. **Cold digit test:** restricting `S` to the `L_m`-torsion subgroup `D_m` yields `W.cold`;
3. **Hot digit test:** pushing `S` forward to `G_m / D_m` yields `W.hot`;
4. **Subpower scalar arrow test:** for EVERY integer sequence `zSeq` with
   `log (2 * |zSeq m| + 1) / log (m + 16) → 0`, `zSeq m • ·` is a `W.Arrow` from `S` to `S`! -/
theorem exists_opposed_box_wire_model :
    let G_seq := MixedSubquotSeq.fullSeq 2 boxModelN
    let D_sub : ∀ m, AddSubgroup (Fin 2 → ZMod (boxModelN m)) :=
      fun m => digitTorsionSubgroup 2 (boxModelQ m) (boxModelL m)
    let D_seq := G_seq.subSeq D_sub (fun _ => bot_le) (fun _ => le_top)
    let GmodD_seq := G_seq.quotSeq D_sub (fun _ => bot_le) (fun _ => le_top)
    ∃ (W : WireOrderSystem) (real : FiniteWireSeqRealization W boxModelK boxModelN)
      (S : W.State (real.realObj G_seq)),
      W.logCard (real.realObj G_seq) = 4 ∧
      W.size S = 2 ∧
      W.restrict (real.realHom (G_seq.subIncl D_sub (fun _ => bot_le) (fun _ => le_top))) S =
        W.cold (real.realObj D_seq) ∧
      W.pushforward (real.realHom (G_seq.quotMk D_sub (fun _ => bot_le) (fun _ => le_top))) S =
        W.hot (real.realObj GmodD_seq) ∧
      (∀ (zSeq : ℕ → ℤ),
        Filter.Tendsto
          (fun m => Real.log (max (1 : ℝ) ((2 * (zSeq m).natAbs + 1 : ℕ) : ℝ)) / Real.log (boxModelK m))
          Filter.atTop (nhds 0) →
        W.Arrow (real.realHom (fun m =>
          ({ toFun := fun x => zSeq m • x
             map_zero' := smul_zero (zSeq m)
             map_add' := fun a b => smul_add (zSeq m) a b } :
            G_seq.carrier m →+ G_seq.carrier m))) S S) := by
  classical
  intro G_seq D_sub D_seq GmodD_seq
  let W := boxModelData.toWireOrderSystem
  let real := boxModelData.toFiniteWireSeqRealization
  let G_out := Quotient.out (Quotient.mk boxModelData.objSetoid G_seq)
  have hG_rel : boxModelData.ObjRel G_seq G_out :=
    boxModelData.objSetoid.iseqv.symm (@Quotient.exact _ boxModelData.objSetoid _ _ (Quotient.out_eq _))
  let S : W.State (real.realObj G_seq) :=
    boxModelData.transportState G_seq G_out (Quotient.mk (boxModelData.stateSetoid G_seq) boxModelRaw)
  have hQ_pos : ∀ m, 0 < boxModelQ m := fun m => by dsimp [boxModelQ]; omega
  have hL_pos : ∀ m, 0 < boxModelL m := fun m => by dsimp [boxModelL]; omega
  refine ⟨W, real, S, ?_, ?_, ?_, ?_, ?_⟩
  · -- (1) `W.logCard (real.realObj G_seq) = 4`
    apply real.realObj_logCard
    have hev : (fun m => Real.log (Nat.card (G_seq.carrier m) : ℝ) / Real.log (boxModelK m)) =
        fun _ => (4 : ℝ) := by
      funext m
      have : NeZero (boxModelN m) := ⟨(boxModelData.hN_pos m).ne'⟩
      have hcard : Nat.card (G_seq.carrier m) = (boxModelN m) ^ 2 := by
        rw [← Nat.card_congr (MixedSubquotSeq.fullSeqEquiv 2 boxModelN m).toEquiv,
          Nat.card_eq_fintype_card, Fintype.card_fun, ZMod.card, Fintype.card_fin]
      have hcardR : (Nat.card (G_seq.carrier m) : ℝ) = (boxModelK m) ^ 4 := by
        rw [hcard]; dsimp [boxModelN, boxModelQ, boxModelL, boxModelK]; push_cast; ring
      have hlog_pos : 0 < Real.log (boxModelK m) := Real.log_pos (by dsimp [boxModelK]; linarith)
      rw [hcardR, Real.log_pow]
      push_cast
      field_simp [hlog_pos.ne']
    rw [hev]; exact tendsto_const_nhds
  · -- (2) `W.size S = 2`
    change boxModelData.setSize G_out (boxModelRaw.imageHom (boxModelData.castHomAt G_seq G_out)).sets = 2
    rw [boxModelData.transportState_setSize hG_rel boxModelRaw]
    have hlog_bd : Filter.Tendsto (boxModelData.setRatio G_seq boxModelRaw.sets)
        (boxModelData.U : Filter ℕ) (nhds 2) := by
      have hhi : Filter.Tendsto
          (fun m => 2 + 2 * Real.log 3 / Real.log (boxModelK m))
          (boxModelData.U : Filter ℕ) (nhds 2) := by
        have h0 : Filter.Tendsto (fun m => (2 * Real.log 3) * (Real.log (boxModelK m))⁻¹)
            (boxModelData.U : Filter ℕ) (nhds 0) := by
          have hinv : Filter.Tendsto (fun m => (Real.log (boxModelK m))⁻¹)
              (boxModelData.U : Filter ℕ) (nhds 0) :=
            tendsto_inv_atTop_zero.comp boxModelData.hr_tendsto
          simpa using tendsto_const_nhds.mul hinv
        simpa [div_eq_mul_inv] using tendsto_const_nhds.add h0
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hhi ?_ ?_
      · filter_upwards [boxModelData.hr_pos] with m hm
        have : NeZero (boxModelN m) := ⟨(boxModelData.hN_pos m).ne'⟩
        have hcard : (boxModelRaw.sets m).card = (periodicBox (p := 2) (N := boxModelN m) (boxModelQ m)).card :=
          Finset.card_image_of_injective _ (MixedSubquotSeq.fullSeqEquiv 2 boxModelN m).injective
        have hlo := (periodicBox_card_bounds (p := 2) (Q := boxModelQ m) (L := boxModelL m)
          (hQ_pos m) (hL_pos m)).1
        have hloR : (boxModelK m) ^ 2 ≤ ((boxModelRaw.sets m).card : ℝ) := by
          rw [hcard]
          have h1 : ((boxModelQ m : ℝ) ^ 2) ≤ ((periodicBox (p := 2) (N := boxModelN m) (boxModelQ m)).card : ℝ) := by
            exact_mod_cast hlo
          simpa [boxModelQ, boxModelK] using h1
        have hlog : 2 * Real.log (boxModelK m) ≤ Real.log ((boxModelRaw.sets m).card : ℝ) := by
          have hk_pos : 0 < boxModelK m := by dsimp [boxModelK]; positivity
          have h2log : (2 : ℝ) * Real.log (boxModelK m) = Real.log ((boxModelK m) ^ 2) := by
            rw [Real.log_pow]; norm_num
          rw [h2log]
          exact Real.log_le_log (pow_pos hk_pos 2) hloR
        change (2 : ℝ) ≤ Real.log ((boxModelRaw.sets m).card : ℝ) / Real.log (boxModelK m)
        rw [le_div_iff₀ hm]
        exact hlog
      · filter_upwards [boxModelData.hr_pos] with m hm
        have : NeZero (boxModelN m) := ⟨(boxModelData.hN_pos m).ne'⟩
        have hcard : (boxModelRaw.sets m).card = (periodicBox (p := 2) (N := boxModelN m) (boxModelQ m)).card :=
          Finset.card_image_of_injective _ (MixedSubquotSeq.fullSeqEquiv 2 boxModelN m).injective
        have hhi_b := (periodicBox_card_bounds (p := 2) (Q := boxModelQ m) (L := boxModelL m)
          (hQ_pos m) (hL_pos m)).2
        have h3k : ((2 * boxModelQ m + 1 : ℕ) : ℝ) ≤ 3 * boxModelK m := by
          dsimp [boxModelQ, boxModelK]; push_cast; linarith
        have hhiR : ((boxModelRaw.sets m).card : ℝ) ≤ (3 * boxModelK m) ^ 2 := by
          rw [hcard]
          have h1 : ((periodicBox (p := 2) (N := boxModelN m) (boxModelQ m)).card : ℝ) ≤
              ((2 * boxModelQ m + 1 : ℕ) : ℝ) ^ 2 := by exact_mod_cast hhi_b
          exact h1.trans (pow_le_pow_left₀ (by positivity) h3k 2)
        have hcard_pos : (0 : ℝ) < ((boxModelRaw.sets m).card : ℝ) :=
          Nat.cast_pos.mpr (Finset.card_pos.mpr ⟨0, boxModelRaw.zero_mem m⟩)
        have hk_pos : 0 < boxModelK m := by dsimp [boxModelK]; positivity
        have hlog : Real.log ((boxModelRaw.sets m).card : ℝ) ≤ 2 * Real.log (boxModelK m) + 2 * Real.log 3 := by
          calc Real.log ((boxModelRaw.sets m).card : ℝ)
              ≤ Real.log ((3 * boxModelK m) ^ 2) := Real.log_le_log hcard_pos hhiR
            _ = 2 * Real.log (3 * boxModelK m) := by rw [Real.log_pow]; push_cast; rfl
            _ = 2 * (Real.log 3 + Real.log (boxModelK m)) := by rw [Real.log_mul (by norm_num) hk_pos.ne']
            _ = 2 * Real.log (boxModelK m) + 2 * Real.log 3 := by ring
        change Real.log ((boxModelRaw.sets m).card : ℝ) / Real.log (boxModelK m) ≤
          2 + 2 * Real.log 3 / Real.log (boxModelK m)
        rw [div_le_iff₀ hm]
        have hrhs : (2 + 2 * Real.log 3 / Real.log (boxModelK m)) * Real.log (boxModelK m) =
            2 * Real.log (boxModelK m) + 2 * Real.log 3 := by
          field_simp [hm.ne']
        linarith
    exact tendsto_nhds_unique (boxModelData.setSize_tendsto G_seq boxModelRaw.sets boxModelRaw.nonempty) hlog_bd
  · -- (3) Cold digit test: `W.restrict incl_D S = W.cold D_seq`
    let i_D := real.realHom (G_seq.subIncl D_sub (fun _ => bot_le) (fun _ => le_top))
    symm
    apply W.eq_of_le_of_size_eq (W.cold_le (W.restrict i_D S))
    rw [W.size_cold]
    have hle0 : W.size (W.restrict i_D S) ≤ 0 := by
      let D_out := Quotient.out (Quotient.mk boxModelData.objSetoid D_seq)
      rcases @Quotient.exact _ boxModelData.objSetoid _ _
        (Quotient.out_eq (Quotient.mk boxModelData.objSetoid D_seq)) with ⟨mD, hmD⟩
      rcases hG_rel with ⟨mG, hmG⟩
      change boxModelData.setSize D_out
        (((boxModelRaw.imageHom (boxModelData.castHomAt G_seq G_out)).restrictHom
          (fun m => (boxModelData.castHomAt G_seq G_out m).comp
            ((G_seq.subIncl D_sub (fun _ => bot_le) (fun _ => le_top) m).comp
              (boxModelData.castHomAt D_out D_seq m)))).sets) ≤ 0
      have hconst : Filter.Tendsto (fun m => Real.log (5 ^ 2 : ℝ) / Real.log (boxModelK m))
          (boxModelData.U : Filter ℕ) (nhds 0) := by
        have hinv : Filter.Tendsto (fun m => (Real.log (boxModelK m))⁻¹)
            (boxModelData.U : Filter ℕ) (nhds 0) :=
          tendsto_inv_atTop_zero.comp boxModelData.hr_tendsto
        simpa [div_eq_mul_inv] using tendsto_const_nhds.mul hinv
      have hle_c : ∀ᶠ m in (boxModelData.U : Filter ℕ),
          boxModelData.setRatio D_out
            (((boxModelRaw.imageHom (boxModelData.castHomAt G_seq G_out)).restrictHom
              (fun m => (boxModelData.castHomAt G_seq G_out m).comp
                ((G_seq.subIncl D_sub (fun _ => bot_le) (fun _ => le_top) m).comp
                  (boxModelData.castHomAt D_out D_seq m)))).sets) m ≤
          Real.log (5 ^ 2 : ℝ) / Real.log (boxModelK m) := by
        filter_upwards [boxModelData.hr_pos, boxModelData.hU_atTop (Filter.Ici_mem_atTop (max mD mG))] with m hrpos hm
        have : NeZero (boxModelN m) := ⟨(boxModelData.hN_pos m).ne'⟩
        have hmD' : mD ≤ m := (le_max_left _ _).trans hm
        have hmG' : mG ≤ m := (le_max_right _ _).trans hm
        have hG_inj := (boxModelData.castHomAt_bijective_of_eq (hmG m hmG')).1
        have hD_inj := (boxModelData.castHomAt_bijective_of_eq (hmD m hmD')).1
        have hsub_inj : Function.Injective (G_seq.subIncl D_sub (fun _ => bot_le) (fun _ => le_top) m) := by
          rw [injective_iff_map_eq_zero]
          intro z hz
          induction z using QuotientAddGroup.induction_on with | H x =>
          change QuotientAddGroup.mk' ((⊥ : AddSubgroup _).addSubgroupOf ⊤) ⟨x.1, trivial⟩ = 0 at hz
          have hx0 : x.1 ∈ (⊥ : AddSubgroup _) :=
            (QuotientAddGroup.eq_zero_iff (⟨x.1, trivial⟩ : (⊤ : AddSubgroup _))).mp hz
          exact (QuotientAddGroup.eq_zero_iff x).mpr hx0
        let ψ : D_out.carrier m → Fin 2 → ZMod (boxModelN m) := fun x =>
          (MixedSubquotSeq.fullSeqEquiv 2 boxModelN m).symm
            (G_seq.subIncl D_sub (fun _ => bot_le) (fun _ => le_top) m (boxModelData.castHomAt D_out D_seq m x))
        have hψ_inj : Function.Injective ψ :=
          (MixedSubquotSeq.fullSeqEquiv 2 boxModelN m).symm.injective.comp (hsub_inj.comp hD_inj)
        let resSet := ((boxModelRaw.imageHom (boxModelData.castHomAt G_seq G_out)).restrictHom
          (fun k => (boxModelData.castHomAt G_seq G_out k).comp
            ((G_seq.subIncl D_sub (fun _ => bot_le) (fun _ => le_top) k).comp
              (boxModelData.castHomAt D_out D_seq k)))).sets m
        have hmaps : resSet.image ψ ⊆
            (finsetAdd (periodicBox (p := 2) (N := boxModelN m) (boxModelQ m))
              (periodicBox (boxModelQ m))).filter (fun v => v ∈ D_sub m) := by
          intro v hv
          rcases Finset.mem_image.mp hv with ⟨x, hx, rfl⟩
          have hx' := (Finset.mem_filter.mp hx).2
          rw [Finset.mem_filter]
          constructor
          · rcases mem_finsetAdd.mp hx' with ⟨a₁, ha₁, a₂, ha₂, hab⟩
            rcases Finset.mem_image.mp ha₁ with ⟨g₁, hg₁, rfl⟩
            rcases Finset.mem_image.mp ha₂ with ⟨g₂, hg₂, rfl⟩
            rcases Finset.mem_image.mp hg₁ with ⟨w₁, hw₁, rfl⟩
            rcases Finset.mem_image.mp hg₂ with ⟨w₂, hw₂, rfl⟩
            have hEq : MixedSubquotSeq.fullSeqEquiv 2 boxModelN m w₁ +
                MixedSubquotSeq.fullSeqEquiv 2 boxModelN m w₂ =
                G_seq.subIncl D_sub (fun _ => bot_le) (fun _ => le_top) m
                  (boxModelData.castHomAt D_out D_seq m x) := by
              apply hG_inj
              rw [map_add]
              exact hab
            have hψ_eq : ψ x = w₁ + w₂ := by
              dsimp only [ψ]
              rw [← hEq, ← map_add, AddEquiv.symm_apply_apply]
            rw [hψ_eq]
            exact mem_finsetAdd.mpr ⟨w₁, hw₁, w₂, hw₂, rfl⟩
          · dsimp only [ψ]
            set z := boxModelData.castHomAt D_out D_seq m x
            induction z using QuotientAddGroup.induction_on with | H u =>
            change (MixedSubquotSeq.fullSeqEquiv 2 boxModelN m).symm
              (QuotientAddGroup.mk' ((⊥ : AddSubgroup _).addSubgroupOf ⊤) ⟨u.1, trivial⟩) ∈ D_sub m
            have heq : (MixedSubquotSeq.fullSeqEquiv 2 boxModelN m).symm
                (QuotientAddGroup.mk' ((⊥ : AddSubgroup _).addSubgroupOf ⊤) ⟨u.1, trivial⟩) = u.1 :=
              (MixedSubquotSeq.fullSeqEquiv 2 boxModelN m).symm_apply_apply u.1
            rw [heq]; exact u.2
        have hcard_le : resSet.card ≤ 5 ^ 2 := by
          calc resSet.card = (resSet.image ψ).card := (Finset.card_image_of_injective _ hψ_inj).symm
            _ ≤ ((finsetAdd (periodicBox (p := 2) (N := boxModelN m) (boxModelQ m))
                  (periodicBox (boxModelQ m))).filter (fun v => v ∈ D_sub m)).card :=
                Finset.card_le_card hmaps
            _ ≤ 5 ^ 2 := (opposed_periodicBox_digit_tests (p := 2) (Q := boxModelQ m) (L := boxModelL m)
                  (hQ_pos m) (hL_pos m)).1
        have hpos : (0 : ℝ) < (resSet.card : ℝ) :=
          Nat.cast_pos.mpr (Finset.card_pos.mpr ⟨0, BoxWireScaleData.ApproxRaw.zero_mem _ m⟩)
        exact div_le_div_of_nonneg_right
          (Real.log_le_log hpos (by exact_mod_cast hcard_le)) hrpos.le
      exact le_of_tendsto_of_tendsto
        (boxModelData.setSize_tendsto _ _ (BoxWireScaleData.ApproxRaw.nonempty _)) hconst hle_c
    have hge0 : 0 ≤ W.size (W.restrict i_D S) := by
      rw [← W.size_cold (real.realObj D_seq)]
      exact W.size_mono (W.cold_le _)
    exact (le_antisymm hle0 hge0).symm
  · -- (4) Hot digit test: `W.pushforward q_D S = W.hot GmodD_seq`
    let q_D := real.realHom (G_seq.quotMk D_sub (fun _ => bot_le) (fun _ => le_top))
    apply W.le_antisymm (W.le_hot _)
    let Q_out := Quotient.out (Quotient.mk boxModelData.objSetoid GmodD_seq)
    rcases @Quotient.exact _ boxModelData.objSetoid _ _
      (Quotient.out_eq (Quotient.mk boxModelData.objSetoid GmodD_seq)) with ⟨mQ, hmQ⟩
    rcases hG_rel with ⟨mG, hmG⟩
    change boxModelData.SmallCover (boxModelData.hotRaw Q_out).sets
      ((boxModelRaw.imageHom (boxModelData.castHomAt G_seq G_out)).imageHom
        (fun m => (boxModelData.castHomAt GmodD_seq Q_out m).comp
          ((G_seq.quotMk D_sub (fun _ => bot_le) (fun _ => le_top) m).comp
            (boxModelData.castHomAt G_out G_seq m)))).sets
    refine boxModelData.smallCover_of_subset ?_
    filter_upwards [boxModelData.hU_atTop (Filter.Ici_mem_atTop (max mQ mG))] with m hm y _
    have : NeZero (boxModelN m) := ⟨(boxModelData.hN_pos m).ne'⟩
    have hmQ' : mQ ≤ m := (le_max_left _ _).trans hm
    have hmG' : mG ≤ m := (le_max_right _ _).trans hm
    have hQ_surj := (boxModelData.castHomAt_bijective_of_eq (hmQ m hmQ').symm).2
    rcases hQ_surj y with ⟨q, rfl⟩
    induction q using QuotientAddGroup.induction_on with | H v =>
    have hhot := (opposed_periodicBox_digit_tests (p := 2) (Q := boxModelQ m) (L := boxModelL m)
      (hQ_pos m) (hL_pos m)).2
    let v1 : Fin 2 → ZMod (boxModelN m) := v.1
    have : NeZero (boxModelQ m * boxModelL m) := ⟨(Nat.mul_pos (hQ_pos m) (hL_pos m)).ne'⟩
    have hmem : QuotientAddGroup.mk' (digitTorsionSubgroup 2 (boxModelQ m) (boxModelL m)) v1 ∈
        (periodicBox (p := 2) (N := boxModelQ m * boxModelL m) (boxModelQ m)).image
          (QuotientAddGroup.mk' (digitTorsionSubgroup 2 (boxModelQ m) (boxModelL m))) := by
      rw [hhot]; exact Finset.mem_univ _
    rcases Finset.mem_image.mp hmem with ⟨b, hb, hbq⟩
    dsimp [BoxWireScaleData.ApproxRaw.imageHom, boxModelRaw]
    refine Finset.mem_image.mpr
      ⟨boxModelData.castHomAt G_seq G_out m (MixedSubquotSeq.fullSeqEquiv 2 boxModelN m b),
       Finset.mem_image.mpr ⟨MixedSubquotSeq.fullSeqEquiv 2 boxModelN m b,
         Finset.mem_image.mpr ⟨b, hb, rfl⟩, rfl⟩, ?_⟩
    have hcast_id : boxModelData.castHomAt G_out G_seq m (boxModelData.castHomAt G_seq G_out m
        (MixedSubquotSeq.fullSeqEquiv 2 boxModelN m b)) = MixedSubquotSeq.fullSeqEquiv 2 boxModelN m b := by
      have hc := boxModelData.castHomAt_comp_of_eq (hmG m hmG') (hmG m hmG').symm
      rw [boxModelData.castHomAt_self] at hc
      exact DFunLike.congr_fun hc _
    change boxModelData.castHomAt GmodD_seq Q_out m
        (G_seq.quotMk D_sub (fun _ => bot_le) (fun _ => le_top) m
          (boxModelData.castHomAt G_out G_seq m (boxModelData.castHomAt G_seq G_out m
            (MixedSubquotSeq.fullSeqEquiv 2 boxModelN m b)))) =
      boxModelData.castHomAt GmodD_seq Q_out m (QuotientAddGroup.mk' _ v)
    rw [hcast_id]
    congr 1
    let b' : Fin 2 → ZMod (boxModelN m) := b
    change QuotientAddGroup.mk' ((D_sub m).addSubgroupOf ⊤) ⟨b', trivial⟩ =
      QuotientAddGroup.mk' ((D_sub m).addSubgroupOf ⊤) v
    have hdiff : -b' + v1 ∈ D_sub m := (QuotientAddGroup.eq).mp hbq
    exact (QuotientAddGroup.eq).mpr hdiff
  · -- (5) Subpower integer scalar arrow test: `W.Arrow (zSeq • ·) S S`
    intro zSeq hz_small
    rcases hG_rel with ⟨mG, hmG⟩
    change boxModelData.SmallCover
      ((boxModelRaw.imageHom (boxModelData.castHomAt G_seq G_out)).imageHom
        (fun m => (boxModelData.castHomAt G_seq G_out m).comp
          (({ toFun := fun x => zSeq m • x
              map_zero' := smul_zero (zSeq m)
              map_add' := fun a b => smul_add (zSeq m) a b } :
            G_seq.carrier m →+ G_seq.carrier m).comp (boxModelData.castHomAt G_out G_seq m)))).sets
      (boxModelRaw.imageHom (boxModelData.castHomAt G_seq G_out)).sets
    have hc_small : boxModelData.IsSmall (fun m => (2 * (zSeq m).natAbs + 1) ^ 2) := by
      have h1 : boxModelData.IsSmall (fun m => 2 * (zSeq m).natAbs + 1) :=
        hz_small.mono_left boxModelData.hU_atTop
      have h2 := boxModelData.isSmall_mul h1 h1
      simpa [sq] using h2
    refine ⟨fun m => (2 * (zSeq m).natAbs + 1) ^ 2, hc_small, ?_⟩
    filter_upwards [boxModelData.hU_atTop (Filter.Ici_mem_atTop mG)] with m hm
    have : NeZero (boxModelN m) := ⟨(boxModelData.hN_pos m).ne'⟩
    have hcov_fin := periodicBox_zsmul_coversBy (p := 2) (N := boxModelN m) (u := boxModelQ m) (zSeq m)
    let φ : (Fin 2 → ZMod (boxModelN m)) →+ G_out.carrier m :=
      (boxModelData.castHomAt G_seq G_out m).comp (MixedSubquotSeq.fullSeqEquiv 2 boxModelN m).toAddMonoidHom
    have hcov_img := coversBy_image_hom φ hcov_fin
    have hcancel : ∀ g : G_seq.carrier m,
        boxModelData.castHomAt G_out G_seq m (boxModelData.castHomAt G_seq G_out m g) = g := by
      have hc := boxModelData.castHomAt_comp_of_eq (hmG m hm) (hmG m hm).symm
      rw [boxModelData.castHomAt_self] at hc
      exact fun g => DFunLike.congr_fun hc g
    have hsrc_eq : ((boxModelRaw.imageHom (boxModelData.castHomAt G_seq G_out)).imageHom
        (fun k => (boxModelData.castHomAt G_seq G_out k).comp
          (({ toFun := fun x => zSeq k • x
              map_zero' := smul_zero (zSeq k)
              map_add' := fun a b => smul_add (zSeq k) a b } :
            G_seq.carrier k →+ G_seq.carrier k).comp (boxModelData.castHomAt G_out G_seq k)))).sets m =
        ((periodicBox (p := 2) (N := boxModelN m) (boxModelQ m)).image (fun x => zSeq m • x)).image φ := by
      ext y
      dsimp only [BoxWireScaleData.ApproxRaw.imageHom, boxModelRaw]
      simp only [Finset.mem_image]
      constructor
      · rintro ⟨_, ⟨_, ⟨b, hb, rfl⟩, rfl⟩, rfl⟩
        refine ⟨zSeq m • b, ⟨b, hb, rfl⟩, ?_⟩
        change φ (zSeq m • b) = boxModelData.castHomAt G_seq G_out m
          (zSeq m • boxModelData.castHomAt G_out G_seq m
            (boxModelData.castHomAt G_seq G_out m (MixedSubquotSeq.fullSeqEquiv 2 boxModelN m b)))
        rw [hcancel]
        change boxModelData.castHomAt G_seq G_out m (MixedSubquotSeq.fullSeqEquiv 2 boxModelN m (zSeq m • b)) = _
        exact congrArg (boxModelData.castHomAt G_seq G_out m)
          (map_zsmul (MixedSubquotSeq.fullSeqEquiv 2 boxModelN m) (zSeq m) b)
      · rintro ⟨_, ⟨b, hb, rfl⟩, rfl⟩
        refine ⟨boxModelData.castHomAt G_seq G_out m (MixedSubquotSeq.fullSeqEquiv 2 boxModelN m b),
          ⟨MixedSubquotSeq.fullSeqEquiv 2 boxModelN m b, ⟨b, hb, rfl⟩, rfl⟩, ?_⟩
        change boxModelData.castHomAt G_seq G_out m
          (zSeq m • boxModelData.castHomAt G_out G_seq m
            (boxModelData.castHomAt G_seq G_out m (MixedSubquotSeq.fullSeqEquiv 2 boxModelN m b))) =
          φ (zSeq m • b)
        rw [hcancel]
        change _ = boxModelData.castHomAt G_seq G_out m (MixedSubquotSeq.fullSeqEquiv 2 boxModelN m (zSeq m • b))
        exact (congrArg (boxModelData.castHomAt G_seq G_out m)
          (map_zsmul (MixedSubquotSeq.fullSeqEquiv 2 boxModelN m) (zSeq m) b)).symm
    have htgt_eq : (boxModelRaw.imageHom (boxModelData.castHomAt G_seq G_out)).sets m =
        (periodicBox (p := 2) (N := boxModelN m) (boxModelQ m)).image φ := by
      ext y
      dsimp only [BoxWireScaleData.ApproxRaw.imageHom, boxModelRaw]
      simp only [Finset.mem_image]
      exact ⟨fun ⟨_, ⟨b, hb, rfl⟩, hy⟩ => ⟨b, hb, hy⟩,
        fun ⟨b, hb, hy⟩ => ⟨MixedSubquotSeq.fullSeqEquiv 2 boxModelN m b, ⟨b, hb, rfl⟩, hy⟩⟩
    rw [hsrc_eq, htgt_eq]
    exact hcov_img

end BoxWirePart2

/-! #### Part 3: Fourier Inversion, Cube Parseval Duality, and Uniform Dual-Box
Conditional-Entropy Calibration (Zero Separation Assumed) -/

section BoxWirePart3

/-! ##### 3.1 Additive Characters and Finite Pontryagin Inversion on `Fin p → ZMod N` -/

/-- Standard additive character `a ↦ exp (2 π i · a.val / N)` on `ZMod N`. -/
private noncomputable def zmodChar {N : ℕ} (a : ZMod N) : ℂ :=
  Complex.exp (2 * Real.pi * Complex.I * ((a.val : ℝ) / (N : ℝ)))

private lemma zmodChar_zero {N : ℕ} : zmodChar (0 : ZMod N) = 1 := by
  simp [zmodChar]

private lemma zmodChar_intCast {N : ℕ} (hN : 0 < N) (k : ℤ) :
    zmodChar (k : ZMod N) =
      Complex.exp (2 * Real.pi * Complex.I * ((k : ℝ) / (N : ℝ))) := by
  have : NeZero N := ⟨hN.ne'⟩
  have hN_ne : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hN.ne'
  have hNZ_ne : (N : ℤ) ≠ 0 := Int.ofNat_ne_zero.mpr hN.ne'
  have hval_eq : (((k : ZMod N).val : ℤ)) = k % (N : ℤ) := by
    have h1 : 0 ≤ k % (N : ℤ) := Int.emod_nonneg k hNZ_ne
    have h2 : k % (N : ℤ) < (N : ℤ) := Int.emod_lt_of_pos k (Int.natCast_pos.mpr hN)
    have hcast : (((k % (N : ℤ)).toNat : ℕ) : ZMod N) = (k : ZMod N) := by
      rw [← Int.cast_natCast, Int.toNat_of_nonneg h1]
      exact (ZMod.intCast_eq_intCast_iff _ _ _).mpr (Int.mod_modEq k N)
    have hval_toNat : (k : ZMod N).val = (k % (N : ℤ)).toNat := by
      rw [← hcast, ZMod.val_natCast, Nat.mod_eq_of_lt (by omega)]
    rw [hval_toNat, Int.toNat_of_nonneg h1]
  have hdiv : (k : ℝ) = (((k : ZMod N).val : ℝ)) + ((k / (N : ℤ) : ℤ) : ℝ) * (N : ℝ) := by
    have hZ : k = k % (N : ℤ) + (N : ℤ) * (k / (N : ℤ)) := (Int.emod_add_mul_ediv k (N : ℤ)).symm
    rw [← hval_eq] at hZ
    have hR := congrArg (fun t : ℤ => (t : ℝ)) hZ
    push_cast at hR
    linarith
  have harg : 2 * (Real.pi : ℂ) * Complex.I * (((k : ℝ) / (N : ℝ) : ℝ) : ℂ) =
      2 * (Real.pi : ℂ) * Complex.I * (((((k : ZMod N).val : ℝ) / (N : ℝ)) : ℝ) : ℂ) +
      ((k / (N : ℤ) : ℤ) : ℂ) * (2 * (Real.pi : ℂ) * Complex.I) := by
    have hfrac : ((k : ℝ) / (N : ℝ)) =
        (((k : ZMod N).val : ℝ)) / (N : ℝ) + ((k / (N : ℤ) : ℤ) : ℝ) := by
      rw [hdiv, add_div, mul_div_cancel_right₀ _ hN_ne]
    rw [hfrac, Complex.ofReal_add, Complex.ofReal_intCast]
    ring
  unfold zmodChar
  rw [← Complex.ofReal_div, ← Complex.ofReal_div, harg, Complex.exp_add,
    Complex.exp_int_mul_two_pi_mul_I, mul_one]

private lemma zmodChar_add {N : ℕ} (hN : 0 < N) (a b : ZMod N) :
    zmodChar (a + b) = zmodChar a * zmodChar b := by
  have : NeZero N := ⟨hN.ne'⟩
  have hab : a + b = (((a.val : ℤ) + (b.val : ℤ) : ℤ) : ZMod N) := by
    push_cast; simp
  rw [hab, zmodChar_intCast hN]
  unfold zmodChar
  rw [← Complex.exp_add]
  congr 1
  push_cast
  ring

private lemma zmodChar_neg {N : ℕ} (hN : 0 < N) (a : ZMod N) :
    zmodChar (-a) = starRingEnd ℂ (zmodChar a) := by
  have : NeZero N := ⟨hN.ne'⟩
  have hneg : -a = ((-(a.val : ℤ) : ℤ) : ZMod N) := by simp
  rw [hneg, zmodChar_intCast hN]
  unfold zmodChar
  rw [← Complex.exp_conj]
  congr 1
  simp only [map_mul, map_div₀, map_ofNat, Complex.conj_ofReal, Complex.conj_I]
  push_cast
  ring

private lemma zmodChar_ne_one_of_ne_zero {N : ℕ} (hN : 0 < N) {a : ZMod N} (ha : a ≠ 0) :
    zmodChar a ≠ 1 := by
  have : NeZero N := ⟨hN.ne'⟩
  intro h1
  unfold zmodChar at h1
  rcases Complex.exp_eq_one_iff.mp h1 with ⟨n, hn⟩
  have hpi_ne : (2 * (Real.pi : ℂ) * Complex.I) ≠ 0 := by
    simp [Real.pi_ne_zero, Complex.I_ne_zero]
  have hmul : (2 * (Real.pi : ℂ) * Complex.I) * (((a.val : ℝ) / (N : ℝ) : ℝ) : ℂ) =
      (2 * (Real.pi : ℂ) * Complex.I) * (n : ℂ) := by
    simpa [mul_comm, mul_left_comm, mul_assoc] using hn
  have heqC : (((a.val : ℝ) / (N : ℝ) : ℝ) : ℂ) = (n : ℂ) := mul_left_cancel₀ hpi_ne hmul
  have heqR : (a.val : ℝ) / (N : ℝ) = (n : ℝ) := by exact_mod_cast heqC
  have ha_pos : 0 < a.val := Nat.pos_of_ne_zero (fun h0 => ha ((ZMod.val_eq_zero a).mp h0))
  have ha_lt : a.val < N := ZMod.val_lt a
  have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
  have hgt0 : (0 : ℝ) < (n : ℝ) := by
    rw [← heqR]; exact div_pos (Nat.cast_pos.mpr ha_pos) hNpos
  have hlt1 : (n : ℝ) < 1 := by
    rw [← heqR, div_lt_one hNpos]; exact Nat.cast_lt.mpr ha_lt
  have hn_pos : (0 : ℤ) < n := by exact_mod_cast hgt0
  have hn_lt1 : n < (1 : ℤ) := by exact_mod_cast hlt1
  omega

/-- Product additive character `χ_v(x) = zmodChar (∑ i, v i * x i)` on `Fin p → ZMod N`. -/
private noncomputable def torusChar {p N : ℕ} (v x : Fin p → ZMod N) : ℂ :=
  zmodChar (Finset.univ.sum fun i : Fin p => v i * x i)

private lemma torusChar_comm {p N : ℕ} (v x : Fin p → ZMod N) :
    torusChar v x = torusChar x v := by
  unfold torusChar
  congr 1
  exact Finset.sum_congr rfl fun i _ => mul_comm (v i) (x i)

private lemma torusChar_add_right {p N : ℕ} (hN : 0 < N) (v x y : Fin p → ZMod N) :
    torusChar v (x + y) = torusChar v x * torusChar v y := by
  unfold torusChar
  have hsum : (Finset.univ.sum fun i : Fin p => v i * (x + y) i) =
      (Finset.univ.sum fun i : Fin p => v i * x i) +
      (Finset.univ.sum fun i : Fin p => v i * y i) := by
    simp only [Pi.add_apply, mul_add, Finset.sum_add_distrib]
  rw [hsum, zmodChar_add hN]

private lemma torusChar_add_left {p N : ℕ} (hN : 0 < N) (v w x : Fin p → ZMod N) :
    torusChar (v + w) x = torusChar v x * torusChar w x := by
  rw [torusChar_comm, torusChar_add_right hN, torusChar_comm, torusChar_comm x w]

private lemma torusChar_neg_right {p N : ℕ} (hN : 0 < N) (v x : Fin p → ZMod N) :
    torusChar v (-x) = starRingEnd ℂ (torusChar v x) := by
  unfold torusChar
  have hsum : (Finset.univ.sum fun i : Fin p => v i * (-x) i) =
      -(Finset.univ.sum fun i : Fin p => v i * x i) := by
    simp only [Pi.neg_apply, mul_neg, Finset.sum_neg_distrib]
  rw [hsum, zmodChar_neg hN]

private lemma torusChar_neg_left {p N : ℕ} (hN : 0 < N) (v x : Fin p → ZMod N) :
    torusChar (-v) x = starRingEnd ℂ (torusChar v x) := by
  rw [torusChar_comm, torusChar_neg_right hN, torusChar_comm]

private lemma torusChar_sub_left {p N : ℕ} (hN : 0 < N) (v w x : Fin p → ZMod N) :
    torusChar (v - w) x = torusChar v x * starRingEnd ℂ (torusChar w x) := by
  rw [sub_eq_add_neg, torusChar_add_left hN, torusChar_neg_left hN]

private lemma torusChar_eq_prod {p N : ℕ} (hN : 0 < N) (v x : Fin p → ZMod N) :
    torusChar v x = Finset.univ.prod (fun i : Fin p => zmodChar (v i * x i)) := by
  unfold torusChar
  have hgen : ∀ s : Finset (Fin p),
      zmodChar (s.sum fun i => v i * x i) = s.prod (fun i => zmodChar (v i * x i)) := by
    intro s
    classical
    induction s using Finset.induction_on with
    | empty => simp [zmodChar_zero]
    | @insert a s ha ih =>
      rw [Finset.sum_insert ha, Finset.prod_insert ha, zmodChar_add hN, ih]
  exact hgen Finset.univ

/-- Character orthogonality on any subgroup `K ≤ (Fin p → ZMod N)`:
`∑_{x ∈ K} χ_v(x) = |K|` if `v ∈ K^⊥`, and `0` otherwise. -/
private lemma sum_torusChar_subgroup {p N : ℕ} (hN : 0 < N)
    (K : AddSubgroup (Fin p → ZMod N)) [Fintype K]
    (v : Fin p → ZMod N) [Decidable (v ∈ pontryaginAnnihilator K)] :
    (Finset.univ.sum fun x : K => torusChar v x.1) =
      if v ∈ pontryaginAnnihilator K then (Fintype.card K : ℂ) else 0 := by
  by_cases hv : v ∈ pontryaginAnnihilator K
  · simp only [hv, ↓reduceIte]
    have hall : ∀ x : K, torusChar v x.1 = 1 := fun x => by
      unfold torusChar
      rw [hv x.1 x.2, zmodChar_zero]
    simp [hall]
  · simp only [hv, ↓reduceIte]
    change ¬ ∀ x ∈ K, (Finset.univ.sum fun r : Fin p => v r * x r) = 0 at hv
    push Not at hv
    rcases hv with ⟨x₀, hx₀, hne⟩
    have hchar_ne : torusChar v x₀ ≠ 1 := zmodChar_ne_one_of_ne_zero hN hne
    set S : ℂ := Finset.univ.sum fun x : K => torusChar v x.1
    have hshift : torusChar v x₀ * S = S := by
      rw [Finset.mul_sum]
      have hrew : (Finset.univ.sum fun x : K => torusChar v x₀ * torusChar v x.1) =
          Finset.univ.sum fun x : K => torusChar v (⟨x₀, hx₀⟩ + x : K).1 := by
        refine Finset.sum_congr rfl fun x _ => ?_
        exact (torusChar_add_right hN v x₀ x.1).symm
      rw [hrew]
      exact Fintype.sum_equiv (Equiv.addLeft (⟨x₀, hx₀⟩ : K)) _ _ (fun _ => rfl)
    have hfac : (1 - torusChar v x₀) * S = 0 := by linear_combination -hshift
    have hne0 : (1 : ℂ) - torusChar v x₀ ≠ 0 := sub_ne_zero.mpr hchar_ne.symm
    exact (mul_eq_zero.mp hfac).resolve_left hne0

/-- Ambient character orthogonality on `Fin p → ZMod N`. -/
private lemma sum_torusChar_univ {p N : ℕ} (hN : 0 < N)
    (y : Fin p → ZMod N) :
    let _ : NeZero N := ⟨hN.ne'⟩
    (Finset.univ.sum fun h : Fin p → ZMod N => torusChar h y) =
      if y = 0 then ((N ^ p : ℕ) : ℂ) else 0 := by
  have : NeZero N := ⟨hN.ne'⟩
  by_cases hy : y = 0
  · subst hy
    have hall : ∀ h : Fin p → ZMod N, torusChar h 0 = 1 := fun h => by
      simp [torusChar, zmodChar_zero]
    simp [hall, ZMod.card]
  · simp only [hy, ↓reduceIte]
    have hex : ∃ i : Fin p, y i ≠ 0 := by
      by_contra h
      push Not at h
      exact hy (funext h)
    rcases hex with ⟨i, hi⟩
    let h₀ : Fin p → ZMod N := Pi.single i 1
    have hchar_ne : torusChar h₀ y ≠ 1 := by
      have hdot : (Finset.univ.sum fun r : Fin p => h₀ r * y r) = y i := by
        have hterm : ∀ r : Fin p, h₀ r * y r = if r = i then y i else 0 := fun r => by
          by_cases hr : r = i
          · subst hr; simp [h₀]
          · simp [h₀, hr]
        simp [hterm]
      unfold torusChar
      rw [hdot]
      exact zmodChar_ne_one_of_ne_zero hN hi
    set S : ℂ := Finset.univ.sum fun h : Fin p → ZMod N => torusChar h y
    have hshift : torusChar h₀ y * S = S := by
      rw [Finset.mul_sum]
      have hrew : (Finset.univ.sum fun h : Fin p → ZMod N => torusChar h₀ y * torusChar h y) =
          Finset.univ.sum fun h : Fin p → ZMod N => torusChar (h₀ + h) y := by
        refine Finset.sum_congr rfl fun h _ => (torusChar_add_left hN h₀ h y).symm
      rw [hrew]
      exact Fintype.sum_equiv (Equiv.addLeft h₀) _ _ (fun _ => rfl)
    have hfac : (1 - torusChar h₀ y) * S = 0 := by linear_combination -hshift
    have hne0 : (1 : ℂ) - torusChar h₀ y ≠ 0 := sub_ne_zero.mpr hchar_ne.symm
    exact (mul_eq_zero.mp hfac).resolve_left hne0

/-- Double-sum Fourier inversion identity on `Fin p → ZMod N` for any subgroup `K`. -/
private lemma fourier_double_sum_subgroup {p N : ℕ} (hN : 0 < N)
    (K : AddSubgroup (Fin p → ZMod N)) (a : Fin p → ZMod N) :
    let _ : NeZero N := ⟨hN.ne'⟩
    letI : Fintype K := by classical exact inferInstance
    letI : Fintype (pontryaginAnnihilator K) := by classical exact inferInstance
    letI : Decidable (a ∈ K) := by classical exact inferInstance
    letI : Decidable (a ∈ pontryaginAnnihilator (pontryaginAnnihilator K)) := by
      classical exact inferInstance
    (if a ∈ K then ((N ^ p : ℕ) : ℂ) else 0) =
      (Fintype.card K : ℂ) *
        (if a ∈ pontryaginAnnihilator (pontryaginAnnihilator K) then
          (Fintype.card (pontryaginAnnihilator K) : ℂ) else 0) := by
  classical
  have : NeZero N := ⟨hN.ne'⟩
  let S : ℂ := Finset.univ.sum fun h : Fin p → ZMod N =>
    Finset.univ.sum fun x : K => torusChar h (x.1 - a)
  have h1 : S = if a ∈ K then ((N ^ p : ℕ) : ℂ) else 0 := by
    dsimp only [S]
    rw [Finset.sum_comm]
    simp_rw [sum_torusChar_univ hN]
    by_cases ha : a ∈ K
    · simp only [ha, ↓reduceIte]
      rw [Finset.sum_eq_single (⟨a, ha⟩ : K)]
      · simp
      · intro x _ hne
        have hsub : x.1 - a ≠ 0 := fun h0 => hne (Subtype.ext (sub_eq_zero.mp h0))
        simp only [hsub, ↓reduceIte]
      · intro hmem; exact (hmem (Finset.mem_univ _)).elim
    · simp only [ha, ↓reduceIte]
      refine Finset.sum_eq_zero fun x _ => ?_
      have hsub : x.1 - a ≠ 0 := fun h0 => ha ((sub_eq_zero.mp h0) ▸ x.2)
      simp only [hsub, ↓reduceIte]
  have h2 : S = (Fintype.card K : ℂ) *
      (if a ∈ pontryaginAnnihilator (pontryaginAnnihilator K) then
        (Fintype.card (pontryaginAnnihilator K) : ℂ) else 0) := by
    dsimp only [S]
    have hinner : ∀ h : Fin p → ZMod N,
        (Finset.univ.sum fun x : K => torusChar h (x.1 - a)) =
          torusChar h (-a) *
            (if h ∈ pontryaginAnnihilator K then (Fintype.card K : ℂ) else 0) := by
      intro h
      have hfac : ∀ x : K, torusChar h (x.1 - a) = torusChar h (-a) * torusChar h x.1 := fun x => by
        rw [sub_eq_add_neg, add_comm, torusChar_add_right hN]
      simp_rw [hfac, ← Finset.mul_sum, sum_torusChar_subgroup hN K h]
    simp_rw [hinner]
    have hsplit : (Finset.univ.sum fun h : Fin p → ZMod N =>
        torusChar h (-a) * (if h ∈ pontryaginAnnihilator K then (Fintype.card K : ℂ) else 0)) =
        (Fintype.card K : ℂ) *
          (Finset.univ.sum fun h : pontryaginAnnihilator K => torusChar (-a) h.1) := by
      rw [Finset.mul_sum]
      have hrew : (Finset.univ.sum fun h : Fin p → ZMod N =>
          torusChar h (-a) * (if h ∈ pontryaginAnnihilator K then (Fintype.card K : ℂ) else 0)) =
          (Finset.univ.filter (fun h => h ∈ pontryaginAnnihilator K)).sum
            (fun h => (Fintype.card K : ℂ) * torusChar (-a) h) := by
        rw [Finset.sum_filter]
        refine Finset.sum_congr rfl fun h _ => ?_
        split_ifs
        · rw [mul_comm, torusChar_comm]
        · simp
      rw [hrew]
      symm
      refine Finset.sum_bij (fun h _ => h.1)
        (fun h _ => Finset.mem_filter.mpr ⟨Finset.mem_univ _, h.2⟩)
        (fun _ _ _ _ hEq => Subtype.ext hEq)
        (fun h hh => ⟨⟨h, (Finset.mem_filter.mp hh).2⟩, Finset.mem_univ _, rfl⟩)
        (fun _ _ => rfl)
    rw [hsplit, sum_torusChar_subgroup hN (pontryaginAnnihilator K) (-a)]
    have hneg_iff : (-a ∈ pontryaginAnnihilator (pontryaginAnnihilator K)) ↔
        (a ∈ pontryaginAnnihilator (pontryaginAnnihilator K)) :=
      (pontryaginAnnihilator (pontryaginAnnihilator K)).neg_mem_iff
    by_cases ha : a ∈ pontryaginAnnihilator (pontryaginAnnihilator K)
    · have hna := hneg_iff.mpr ha
      simp only [hna, ha, ↓reduceIte]
    · have hna : ¬ (-a ∈ pontryaginAnnihilator (pontryaginAnnihilator K)) := fun h => ha (hneg_iff.mp h)
      simp only [hna, ha, ↓reduceIte]
  exact h1.symm.trans h2

/-- **Finite Pontryagin Product Order Identity:**
For any `0 < N` and any subgroup `K ≤ (Fin p → ZMod N)`,
`Nat.card K * Nat.card (pontryaginAnnihilator K) = N ^ p`. -/
theorem card_mul_card_pontryaginAnnihilator {p N : ℕ} (hN : 0 < N)
    (K : AddSubgroup (Fin p → ZMod N)) :
    Nat.card K * Nat.card (pontryaginAnnihilator K) = N ^ p := by
  classical
  have : NeZero N := ⟨hN.ne'⟩
  have h0 := fourier_double_sum_subgroup hN K 0
  simp only [AddSubgroup.zero_mem, ↓reduceIte] at h0
  rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card]
  have hC : ((Fintype.card K * Fintype.card (pontryaginAnnihilator K) : ℕ) : ℂ) =
      ((N ^ p : ℕ) : ℂ) := by
    rw [Nat.cast_mul]; exact h0.symm
  exact Nat.cast_injective hC

/-- **Finite Pontryagin Biduality:**
For any `0 < N` and any subgroup `K ≤ (Fin p → ZMod N)`,
`pontryaginAnnihilator (pontryaginAnnihilator K) = K`. -/
theorem pontryaginAnnihilator_pontryaginAnnihilator {p N : ℕ} (hN : 0 < N)
    (K : AddSubgroup (Fin p → ZMod N)) :
    pontryaginAnnihilator (pontryaginAnnihilator K) = K := by
  classical
  have : NeZero N := ⟨hN.ne'⟩
  ext a
  have h := fourier_double_sum_subgroup hN K a
  dsimp only at h
  have hNp_ne : ((N ^ p : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (pow_ne_zero p hN.ne')
  have hK_ne : (Fintype.card K : ℂ) ≠ 0 := by
    have : Nonempty K := ⟨⟨0, K.zero_mem⟩⟩
    exact Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  have hH_ne : (Fintype.card (pontryaginAnnihilator K) : ℂ) ≠ 0 := by
    have : Nonempty (pontryaginAnnihilator K) := ⟨⟨0, (pontryaginAnnihilator K).zero_mem⟩⟩
    exact Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  constructor
  · intro ha2
    by_contra ha
    simp only [ha, ha2, ↓reduceIte] at h
    exact mul_ne_zero hK_ne hH_ne h.symm
  · intro ha
    by_contra ha2
    simp only [ha, ha2, ↓reduceIte, mul_zero] at h
    exact hNp_ne h

/-- **Quotient-Annihilator Order Identity:**
`Nat.card ((Fin p → ZMod N) ⧸ K) = Nat.card (pontryaginAnnihilator K)` whenever `0 < N`. -/
theorem card_quotient_eq_card_pontryaginAnnihilator {p N : ℕ} (hN : 0 < N)
    (K : AddSubgroup (Fin p → ZMod N)) :
    Nat.card ((Fin p → ZMod N) ⧸ K) = Nat.card (pontryaginAnnihilator K) := by
  classical
  have : NeZero N := ⟨hN.ne'⟩
  have hlag := AddSubgroup.card_eq_card_quotient_mul_card_addSubgroup K
  have h1 : Nat.card ((Fin p → ZMod N) ⧸ K) * Nat.card K = N ^ p := by
    rw [← hlag, Nat.card_eq_fintype_card, Fintype.card_fun, ZMod.card, Fintype.card_fin]
  have h2 := card_mul_card_pontryaginAnnihilator hN K
  have hK_pos : 0 < Nat.card K := by
    rw [Nat.card_eq_fintype_card]
    have : Nonempty K := ⟨⟨0, K.zero_mem⟩⟩
    exact Fintype.card_pos
  have hmul : Nat.card ((Fin p → ZMod N) ⧸ K) * Nat.card K =
      Nat.card (pontryaginAnnihilator K) * Nat.card K := by
    rw [h1, ← h2, mul_comm]
  exact Nat.eq_of_mul_eq_mul_right hK_pos hmul

/-! ##### 3.2 Sharp Fiber Bounds for `q_Δ(B(Q))` -/

/-- Upper bound `|periodicBox u| ≤ (2 * u + 1) ^ p` for any modulus `N > 0` and radius `u`. -/
lemma periodicBox_card_le {p N u : ℕ} [NeZero N] :
    (periodicBox (p := p) (N := N) u).card ≤ (2 * u + 1) ^ p := by
  let ψ : (Fin p → ZMod N) → (Fin p → Fin (2 * u + 1)) := fun x i =>
    if h : 0 ≤ centeredLift (x i) + (u : ℤ) ∧ (centeredLift (x i) + (u : ℤ)).toNat < 2 * u + 1 then
      ⟨(centeredLift (x i) + (u : ℤ)).toNat, h.2⟩
    else ⟨0, by omega⟩
  have hinj : Set.InjOn ψ (periodicBox (p := p) (N := N) u) := by
    intro x hx y hy hEq
    have hx' := mem_periodicBox.mp hx
    have hy' := mem_periodicBox.mp hy
    ext i
    have hxi : (centeredLift (x i)).natAbs ≤ u := by
      rw [centeredLift_natAbs]; exact (torusCoordDist_le_torusDist x 0 i).trans hx'
    have hyi : (centeredLift (y i)).natAbs ≤ u := by
      rw [centeredLift_natAbs]; exact (torusCoordDist_le_torusDist y 0 i).trans hy'
    have hbx : 0 ≤ centeredLift (x i) + (u : ℤ) ∧ (centeredLift (x i) + (u : ℤ)).toNat < 2 * u + 1 := by omega
    have hby : 0 ≤ centeredLift (y i) + (u : ℤ) ∧ (centeredLift (y i) + (u : ℤ)).toNat < 2 * u + 1 := by omega
    have hi := congrArg Fin.val (congrFun hEq i)
    simp only [ψ, hbx, hby, and_self, ↓reduceDIte] at hi
    have hcl : centeredLift (x i) = centeredLift (y i) := by omega
    rw [← centeredLift_cast_self (x i), ← centeredLift_cast_self (y i), hcl]
  calc (periodicBox (p := p) (N := N) u).card
      = ((periodicBox (p := p) (N := N) u).image ψ).card := (Finset.card_image_of_injOn hinj).symm
    _ ≤ Fintype.card (Fin p → Fin (2 * u + 1)) := Finset.card_le_univ _
    _ = (2 * u + 1) ^ p := by rw [Fintype.card_fun, Fintype.card_fin, Fintype.card_fin]

/-- **Step 3a (Sharp Fiber Bounds for `q_Δ(B(Q))`):**
For ANY `0 < Q ≤ N` and ANY subgroup `Δ ≤ (Fin p → ZMod N)`:
  `Q ^ p ≤ |q_Δ(B(Q))| * |Δ ∩ B(Q)| ≤ (5 * Q) ^ p`. -/
theorem quotient_periodicBox_card_bounds {p N Q : ℕ} (hQ : 0 < Q) (hQN : Q ≤ N)
    (Δ : AddSubgroup (Fin p → ZMod N))
    [DecidableEq ((Fin p → ZMod N) ⧸ Δ)]
    [DecidablePred (· ∈ Δ)] :
    let _ : NeZero N := ⟨(lt_of_lt_of_le hQ hQN).ne'⟩
    let B := periodicBox (p := p) (N := N) Q
    let ΔQ := Finset.univ.filter (fun x : Fin p → ZMod N => x ∈ Δ ∧ x ∈ B)
    Q ^ p ≤ (B.image (QuotientAddGroup.mk' Δ)).card * ΔQ.card ∧
      (B.image (QuotientAddGroup.mk' Δ)).card * ΔQ.card ≤ (5 * Q) ^ p := by
  have hN : 0 < N := lt_of_lt_of_le hQ hQN
  have : NeZero N := ⟨hN.ne'⟩
  let B := periodicBox (p := p) (N := N) Q
  let ΔQ := Finset.univ.filter (fun x : Fin p → ZMod N => x ∈ Δ ∧ x ∈ B)
  let q := QuotientAddGroup.mk' Δ
  constructor
  · -- Lower bound: project the cube `C_Q = {0, ..., Q-1}^p ⊆ B(Q)`; fiber differences lie in `Δ ∩ B(Q)`.
    let ι : (Fin p → Fin Q) → (Fin p → ZMod N) := fun u i => ((u i).val : ZMod N)
    have hι_inj : Function.Injective ι := fun u v hEq => by
      ext i
      have hi := congrArg ZMod.val (congrFun hEq i)
      have hu : (u i).val < N := lt_of_lt_of_le (u i).isLt hQN
      have hv : (v i).val < N := lt_of_lt_of_le (v i).isLt hQN
      simpa [ι, ZMod.val_natCast, Nat.mod_eq_of_lt hu, Nat.mod_eq_of_lt hv] using hi
    let C := Finset.univ.image ι
    have hC_card : C.card = Q ^ p := by
      rw [Finset.card_image_of_injective Finset.univ hι_inj, Finset.card_univ,
        Fintype.card_fun, Fintype.card_fin, Fintype.card_fin]
    have hC_sub : C ⊆ B := by
      intro x hx
      rcases Finset.mem_image.mp hx with ⟨u, _, rfl⟩
      rw [mem_periodicBox]
      unfold torusDist
      rw [Finset.sup_le_iff]
      intro i _
      have hu : (u i).val < N := lt_of_lt_of_le (u i).isLt hQN
      unfold torusCoordDist
      refine (min_le_left _ _).trans ?_
      change (((u i).val : ZMod N) - 0).val ≤ Q
      rw [sub_zero, ZMod.val_natCast, Nat.mod_eq_of_lt hu]
      exact (u i).isLt.le
    have hfiber_le : ∀ z ∈ C.image q, (C.filter (fun x => q x = z)).card ≤ ΔQ.card := by
      intro z hz
      rcases Finset.mem_image.mp hz with ⟨x₀, hx₀C, rfl⟩
      rcases Finset.mem_image.mp hx₀C with ⟨u₀, _, rfl⟩
      have hmaps : (C.filter (fun x => q x = q (ι u₀))).image (fun x => x - ι u₀) ⊆ ΔQ := by
        intro d hd
        rcases Finset.mem_image.mp hd with ⟨x, hx, rfl⟩
        rcases Finset.mem_filter.mp hx with ⟨hxC, hqx⟩
        rcases Finset.mem_image.mp hxC with ⟨u, _, rfl⟩
        refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_, ?_⟩
        · have hdiff : -(ι u₀) + ι u ∈ Δ := (QuotientAddGroup.eq).mp hqx.symm
          have hrew : ι u - ι u₀ = -(ι u₀) + ι u := by abel
          rwa [hrew]
        · rw [mem_periodicBox]
          unfold torusDist
          rw [Finset.sup_le_iff]
          intro i _
          change torusCoordDist (ι u i - ι u₀ i) 0 ≤ Q
          have hsh : torusCoordDist (ι u i - ι u₀ i) 0 = torusCoordDist (ι u i) (ι u₀ i) := by
            simpa [sub_add_cancel, zero_add] using
              (torusCoordDist_add_right (ι u i - ι u₀ i) 0 (ι u₀ i)).symm
          rw [hsh]
          unfold torusCoordDist
          by_cases hle : (u₀ i).val ≤ (u i).val
          · refine (min_le_left _ _).trans ?_
            have hcast : ι u i - ι u₀ i = (((u i).val - (u₀ i).val : ℕ) : ZMod N) := by
              simp [ι, Nat.cast_sub hle]
            have hlt : (u i).val - (u₀ i).val < N := lt_of_lt_of_le (by omega) hQN
            rw [hcast, ZMod.val_natCast, Nat.mod_eq_of_lt hlt]
            omega
          · refine (min_le_right _ _).trans ?_
            have hle' : (u i).val ≤ (u₀ i).val := by omega
            have hcast : ι u₀ i - ι u i = (((u₀ i).val - (u i).val : ℕ) : ZMod N) := by
              simp [ι, Nat.cast_sub hle']
            have hlt : (u₀ i).val - (u i).val < N := lt_of_lt_of_le (by omega) hQN
            rw [hcast, ZMod.val_natCast, Nat.mod_eq_of_lt hlt]
            omega
      have hinj : Function.Injective (fun x : Fin p → ZMod N => x - ι u₀) :=
        sub_left_injective
      calc (C.filter (fun x => q x = q (ι u₀))).card
          = ((C.filter (fun x => q x = q (ι u₀))).image (fun x => x - ι u₀)).card :=
            (Finset.card_image_of_injective _ hinj).symm
        _ ≤ ΔQ.card := Finset.card_le_card hmaps
    have hsum := Finset.card_eq_sum_card_fiberwise (s := C) (t := C.image q) (f := q)
      (fun x hx => Finset.mem_image_of_mem q hx)
    calc Q ^ p = C.card := hC_card.symm
      _ = (C.image q).sum (fun z => (C.filter (fun x => q x = z)).card) := hsum
      _ ≤ (C.image q).sum (fun _ => ΔQ.card) := Finset.sum_le_sum hfiber_le
      _ = (C.image q).card * ΔQ.card := by rw [Finset.sum_const, smul_eq_mul]
      _ ≤ (B.image q).card * ΔQ.card :=
          Nat.mul_le_mul_right _ (Finset.card_le_card (Finset.image_subset_image hC_sub))
  · -- Upper bound: disjoint translates `rep z + d` inside `B(2Q)` of card `≤ (4Q + 1)^p ≤ (5Q)^p`.
    classical
    let rep : ((Fin p → ZMod N) ⧸ Δ) → (Fin p → ZMod N) := fun z =>
      if h : ∃ x ∈ B, q x = z then Classical.choose h else 0
    have hrep_spec : ∀ z ∈ B.image q, rep z ∈ B ∧ q (rep z) = z := fun z hz => by
      have hex : ∃ x ∈ B, q x = z := Finset.mem_image.mp hz
      simpa [rep, hex] using Classical.choose_spec hex
    let Φ : (((Fin p → ZMod N) ⧸ Δ) × (Fin p → ZMod N)) → (Fin p → ZMod N) :=
      fun p => rep p.1 + p.2
    have hΦ_inj : Set.InjOn Φ ↑((B.image q) ×ˢ ΔQ) := by
      rintro ⟨z₁, d₁⟩ h₁ ⟨z₂, d₂⟩ h₂ hEq
      rcases Finset.mem_product.mp (Finset.mem_coe.mp h₁) with ⟨hz₁, hd₁⟩
      rcases Finset.mem_product.mp (Finset.mem_coe.mp h₂) with ⟨hz₂, hd₂⟩
      have hd₁Δ : d₁ ∈ Δ := (Finset.mem_filter.mp hd₁).2.1
      have hd₂Δ : d₂ ∈ Δ := (Finset.mem_filter.mp hd₂).2.1
      have hq1 : q (rep z₁ + d₁) = z₁ := by
        rw [map_add, (hrep_spec z₁ hz₁).2]
        have : q d₁ = 0 := (QuotientAddGroup.eq_zero_iff d₁).mpr hd₁Δ
        rw [this, add_zero]
      have hq2 : q (rep z₂ + d₂) = z₂ := by
        rw [map_add, (hrep_spec z₂ hz₂).2]
        have : q d₂ = 0 := (QuotientAddGroup.eq_zero_iff d₂).mpr hd₂Δ
        rw [this, add_zero]
      have hz_eq : z₁ = z₂ := by
        rw [← hq1, ← hq2]; exact congrArg q hEq
      subst hz_eq
      have hd_eq : d₁ = d₂ := add_left_cancel hEq
      exact Prod.ext rfl hd_eq
    have hΦ_maps : ((B.image q) ×ˢ ΔQ).image Φ ⊆ periodicBox (p := p) (N := N) (2 * Q) := by
      intro y hy
      rcases Finset.mem_image.mp hy with ⟨⟨z, d⟩, hzd, rfl⟩
      rcases Finset.mem_product.mp hzd with ⟨hz, hd⟩
      have h1 : rep z ∈ B := (hrep_spec z hz).1
      have h2 : d ∈ B := (Finset.mem_filter.mp hd).2.2
      have hsub := finsetAdd_periodicBox_subset (p := p) (N := N) Q Q
      rw [← two_mul] at hsub
      exact hsub (mem_finsetAdd.mpr ⟨rep z, h1, d, h2, rfl⟩)
    calc (B.image q).card * ΔQ.card
        = ((B.image q) ×ˢ ΔQ).card := (Finset.card_product _ _).symm
      _ = (((B.image q) ×ˢ ΔQ).image Φ).card := (Finset.card_image_of_injOn hΦ_inj).symm
      _ ≤ (periodicBox (p := p) (N := N) (2 * Q)).card := Finset.card_le_card hΦ_maps
      _ ≤ (2 * (2 * Q) + 1) ^ p := periodicBox_card_le
      _ ≤ (5 * Q) ^ p := Nat.pow_le_pow_left (by omega) p

/-! ##### 3.3 Sharp Conditional Entropy Bounds for `condH (torusBoxIdx L Q) (mk' H)` -/

/-- General conditional-entropy lower bound (and exact equality when `M = 1`) when every `Y`-fiber
has constant cardinality `K > 0` and every joint `(X, Y)`-fiber has cardinality `≤ M`. -/
private lemma condH_ge_of_const_fiber_and_joint_le
    {Ω α β : Type*} [Fintype Ω] [Nonempty Ω] [Fintype α] [Fintype β]
    [DecidableEq α] [DecidableEq β]
    (X : Ω → α) (Y : Ω → β) {K M : ℕ} (hK : 0 < K) (hM : 0 < M)
    (hY : ∀ b : β, (readingFiber Y b).card = K)
    (hXY : ∀ a : α, ∀ b : β, (readingFiber (fun ω => (X ω, Y ω)) (a, b)).card ≤ M) :
    Real.log (K : ℝ) - Real.log (M : ℝ) ≤ condH X Y ∧
      (M = 1 → condH X Y = Real.log (K : ℝ)) := by
  have hNpos : (0 : ℝ) < (Fintype.card Ω : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  have hKpos : (0 : ℝ) < (K : ℝ) := Nat.cast_pos.mpr hK
  have hMpos : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr hM
  have hdiff : condH X Y =
      Finset.univ.sum fun b : β =>
        Finset.univ.sum fun a : α =>
          readingProb (fun ω => (X ω, Y ω)) (a, b) *
            (Real.log (readingProb Y b) - Real.log (readingProb (fun ω => (X ω, Y ω)) (a, b))) := by
    unfold condH shannonH
    rw [Fintype.sum_prod_type_right]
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
      arg 2; arg 1; arg 2; ext b; rw [hmarg b]
    rw [sub_neg_eq_add, add_comm, ← sub_eq_add_neg, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun a _ => by ring
  have hsum_prob : (Finset.univ.sum fun b : β =>
      Finset.univ.sum fun a : α => readingProb (fun ω => (X ω, Y ω)) (a, b)) = 1 := by
    rw [← Fintype.sum_prod_type_right]
    exact sum_readingProb (fun ω => (X ω, Y ω))
  constructor
  · rw [hdiff]
    have hlhs : Real.log (K : ℝ) - Real.log (M : ℝ) =
        Finset.univ.sum fun b : β =>
          Finset.univ.sum fun a : α =>
            readingProb (fun ω => (X ω, Y ω)) (a, b) * (Real.log (K : ℝ) - Real.log (M : ℝ)) := by
      simp_rw [← Finset.sum_mul]
      rw [hsum_prob, one_mul]
    rw [hlhs]
    refine Finset.sum_le_sum fun b _ => Finset.sum_le_sum fun a _ => ?_
    by_cases hc : (readingFiber (fun ω => (X ω, Y ω)) (a, b)).card = 0
    · simp [readingProb, hc]
    · have hc_pos : (0 : ℝ) < ((readingFiber (fun ω => (X ω, Y ω)) (a, b)).card : ℝ) :=
        Nat.cast_pos.mpr (Nat.pos_of_ne_zero hc)
      have hlog_eq : Real.log (readingProb Y b) -
          Real.log (readingProb (fun ω => (X ω, Y ω)) (a, b)) =
          Real.log (K : ℝ) - Real.log ((readingFiber (fun ω => (X ω, Y ω)) (a, b)).card : ℝ) := by
        unfold readingProb
        rw [hY b, Real.log_div hKpos.ne' hNpos.ne', Real.log_div hc_pos.ne' hNpos.ne']
        ring
      rw [hlog_eq]
      refine mul_le_mul_of_nonneg_left ?_ (readingProb_nonneg _ _)
      have hle : ((readingFiber (fun ω => (X ω, Y ω)) (a, b)).card : ℝ) ≤ (M : ℝ) :=
        Nat.cast_le.mpr (hXY a b)
      linarith [Real.log_le_log hc_pos hle]
  · intro hM1
    subst hM1
    rw [hdiff]
    have hterm : ∀ (b : β) (a : α),
        readingProb (fun ω => (X ω, Y ω)) (a, b) *
          (Real.log (readingProb Y b) - Real.log (readingProb (fun ω => (X ω, Y ω)) (a, b))) =
        readingProb (fun ω => (X ω, Y ω)) (a, b) * Real.log (K : ℝ) := by
      intro b a
      by_cases hc : (readingFiber (fun ω => (X ω, Y ω)) (a, b)).card = 0
      · simp [readingProb, hc]
      · have hc1 : (readingFiber (fun ω => (X ω, Y ω)) (a, b)).card = 1 := by
          have hle := hXY a b
          omega
        unfold readingProb
        rw [hY b, hc1, Nat.cast_one, Real.log_div hKpos.ne' hNpos.ne',
          Real.log_div one_ne_zero hNpos.ne', Real.log_one]
        ring
    simp_rw [hterm, ← Finset.sum_mul]
    rw [hsum_prob, one_mul]

/-- General conditional-entropy upper bound from any uniform real bound `B` on `log |(Y⁻¹(b)).image X|`
for all nonempty `Y`-fibers. -/
private lemma condH_le_of_log_image_card_le
    {Ω α β : Type*} [Fintype Ω] [Nonempty Ω] [Fintype α] [Fintype β]
    [DecidableEq α] [DecidableEq β]
    (X : Ω → α) (Y : Ω → β) {B : ℝ}
    (hB : ∀ b : β, (readingFiber Y b).Nonempty →
      Real.log (((readingFiber Y b).image X).card : ℝ) ≤ B) :
    condH X Y ≤ B := by
  have hNpos : (0 : ℝ) < (Fintype.card Ω : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  have hrewrite :
      condH X Y =
      Finset.univ.sum fun b : β =>
        readingProb Y b *
          (- ((readingFiber Y b).image X).sum fun a : α =>
            (((readingFiber (fun ω => (X ω, Y ω)) (a, b)).card : ℝ) /
              ((readingFiber Y b).card : ℝ)) *
            Real.log (((readingFiber (fun ω => (X ω, Y ω)) (a, b)).card : ℝ) /
              ((readingFiber Y b).card : ℝ))) := by
    unfold condH shannonH
    rw [Fintype.sum_prod_type_right]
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
      arg 2; arg 1; arg 2; ext b; rw [hmarg b]
    rw [sub_neg_eq_add, add_comm, ← sub_eq_add_neg, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [← Finset.sum_sub_distrib]
    by_cases hYb : (readingFiber Y b).card = 0
    · have hzero : ∀ a : α, (readingFiber (fun ω => (X ω, Y ω)) (a, b)).card = 0 := fun a => by
        have hsub : readingFiber (fun ω => (X ω, Y ω)) (a, b) ⊆ readingFiber Y b := fun ω hω => by
          simp only [readingFiber, Finset.mem_filter, Finset.mem_univ, true_and, Prod.mk.injEq] at hω ⊢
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
        refine Finset.sum_subset (Finset.subset_univ _) fun a _ ha => ?_
        have hempty : readingFiber (fun ω => (X ω, Y ω)) (a, b) = ∅ := by
          rw [Finset.eq_empty_iff_forall_notMem]
          intro ω hω
          simp only [readingFiber, Finset.mem_filter, Finset.mem_univ, true_and, Prod.mk.injEq] at hω
          exact ha (Finset.mem_image.mpr ⟨ω, by simp [readingFiber, hω.2], hω.1⟩)
        simp [readingProb, hempty]
      rw [hsupp, ← Finset.sum_neg_distrib, Finset.mul_sum]
      refine Finset.sum_congr rfl fun a _ => ?_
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
  calc
    (Finset.univ.sum fun b : β =>
        readingProb Y b *
          (- ((readingFiber Y b).image X).sum fun a : α =>
            (((readingFiber (fun ω => (X ω, Y ω)) (a, b)).card : ℝ) /
              ((readingFiber Y b).card : ℝ)) *
            Real.log (((readingFiber (fun ω => (X ω, Y ω)) (a, b)).card : ℝ) /
              ((readingFiber Y b).card : ℝ))))
      ≤ Finset.univ.sum fun b : β => readingProb Y b * B := by
        refine Finset.sum_le_sum fun b _ => ?_
        by_cases hne : (readingFiber Y b).Nonempty
        · have hYb_pos : (0 : ℝ) < ((readingFiber Y b).card : ℝ) :=
            Nat.cast_pos.mpr (Finset.card_pos.mpr hne)
          have hS_pos : 0 < ((readingFiber Y b).image X).card :=
            Finset.card_pos.mpr (hne.image X)
          have hq_sum : ((readingFiber Y b).image X).sum (fun a =>
              ((readingFiber (fun ω => (X ω, Y ω)) (a, b)).card : ℝ) /
                ((readingFiber Y b).card : ℝ)) = 1 := by
            rw [← Finset.sum_div]
            have hsub : ((readingFiber Y b).image X).sum (fun a =>
                ((readingFiber (fun ω => (X ω, Y ω)) (a, b)).card : ℝ)) =
                Finset.univ.sum (fun a =>
                  ((readingFiber (fun ω => (X ω, Y ω)) (a, b)).card : ℝ)) := by
              refine Finset.sum_subset (Finset.subset_univ _) fun a _ ha => ?_
              have hempty : readingFiber (fun ω => (X ω, Y ω)) (a, b) = ∅ := by
                rw [Finset.eq_empty_iff_forall_notMem]
                intro ω hω
                simp only [readingFiber, Finset.mem_filter, Finset.mem_univ, true_and,
                  Prod.mk.injEq] at hω
                exact ha (Finset.mem_image.mpr ⟨ω, by simp [readingFiber, hω.2], hω.1⟩)
              simp [hempty]
            rw [hsub]
            have htot : (Finset.univ.sum fun a =>
                ((readingFiber (fun ω => (X ω, Y ω)) (a, b)).card : ℝ)) =
                ((readingFiber Y b).card : ℝ) := by
              exact_mod_cast sum_jointFiber_card_left X Y b
            rw [htot, div_self hYb_pos.ne']
          have hgibbs := gibbs_entropy_le_log hS_pos le_rfl
            (fun a _ => by positivity) hq_sum
          exact mul_le_mul_of_nonneg_left (hgibbs.trans (hB b hne)) (readingProb_nonneg Y b)
        · rw [Finset.not_nonempty_iff_eq_empty] at hne
          simp [readingProb, hne]
    _ = (Finset.univ.sum fun b : β => readingProb Y b) * B := (Finset.sum_mul _ _ _).symm
    _ = B := by rw [sum_readingProb Y, one_mul]

/-- **Step 3b (Sharp Conditional-Entropy Bounds for `torusBoxIdx L Q` Given `X mod H`):**
For ANY `0 < L`, `0 < Q`, and ANY subgroup `H ≤ (Fin p → ZMod (Q * L))`:
  `log |H| - log |H ∩ B(L)| ≤ condH (torusBoxIdx L Q) (mk' H) ≤ log |H| - log |H ∩ B(L)| + p * log 3`.
Moreover, if `H` is `L`-separated (`∀ h ∈ H, h ≠ 0 → L < torusDist h 0`), then `|H ∩ B(L)| = 1`
and `condH (torusBoxIdx L Q) (mk' H) = log |H|` (exact equality). -/
theorem condH_torusBoxIdx_quotient_bounds {p Q L : ℕ} (hQ : 0 < Q) (hL : 0 < L)
    (H : AddSubgroup (Fin p → ZMod (Q * L)))
    [Fintype ((Fin p → ZMod (Q * L)) ⧸ H)]
    [DecidableEq ((Fin p → ZMod (Q * L)) ⧸ H)]
    [DecidablePred (· ∈ H)] :
    let _ : NeZero Q := ⟨hQ.ne'⟩
    let _ : NeZero (Q * L) := ⟨(Nat.mul_pos hQ hL).ne'⟩
    let HL := Finset.univ.filter (fun x : Fin p → ZMod (Q * L) => x ∈ H ∧ x ∈ periodicBox L)
    (Real.log (Nat.card H : ℝ) - Real.log (HL.card : ℝ) ≤
        condH (torusBoxIdx (k := p) L Q) (QuotientAddGroup.mk' H) ∧
      condH (torusBoxIdx (k := p) L Q) (QuotientAddGroup.mk' H) ≤
        Real.log (Nat.card H : ℝ) - Real.log (HL.card : ℝ) + (p : ℝ) * Real.log 3) ∧
      ((∀ h ∈ H, h ≠ 0 → L < torusDist h 0) →
        HL.card = 1 ∧
        condH (torusBoxIdx (k := p) L Q) (QuotientAddGroup.mk' H) = Real.log (Nat.card H : ℝ)) := by
  classical
  have : NeZero Q := ⟨hQ.ne'⟩
  have : NeZero (Q * L) := ⟨(Nat.mul_pos hQ hL).ne'⟩
  let R := torusBoxIdx (k := p) L Q
  let Y := QuotientAddGroup.mk' H
  let HL := Finset.univ.filter (fun x : Fin p → ZMod (Q * L) => x ∈ H ∧ x ∈ periodicBox L)
  have hHL_pos : 0 < HL.card :=
    Finset.card_pos.mpr ⟨0, Finset.mem_filter.mpr ⟨Finset.mem_univ _, H.zero_mem, zero_mem_periodicBox L⟩⟩
  have hH_pos : 0 < Nat.card H := by
    rw [Nat.card_eq_fintype_card]
    have : Nonempty H := ⟨⟨0, H.zero_mem⟩⟩
    exact Fintype.card_pos
  have hY_card : ∀ b : (Fin p → ZMod (Q * L)) ⧸ H, (readingFiber Y b).card = Nat.card H := by
    intro b
    induction b using QuotientAddGroup.induction_on with | H x₀ =>
    rw [Nat.card_eq_fintype_card]
    let f : H → (Fin p → ZMod (Q * L)) := fun h => x₀ + h.1
    have hf_inj : Function.Injective f := fun h₁ h₂ hEq => Subtype.ext (add_left_cancel hEq)
    have hset : readingFiber Y (QuotientAddGroup.mk x₀) = Finset.univ.image f := by
      ext x
      simp only [readingFiber, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image, f]
      constructor
      · intro hx
        have hmem : -x₀ + x ∈ H := (QuotientAddGroup.eq).mp hx.symm
        exact ⟨⟨-x₀ + x, hmem⟩, add_neg_cancel_left x₀ x⟩
      · rintro ⟨h, rfl⟩
        change QuotientAddGroup.mk (x₀ + h.1) = QuotientAddGroup.mk x₀
        rw [QuotientAddGroup.eq]
        have : -(x₀ + h.1) + x₀ = -h.1 := by abel
        rw [this]
        exact H.neg_mem h.2
    rw [hset, Finset.card_image_of_injective Finset.univ hf_inj, Finset.card_univ]
  have hXY_le : ∀ (a : Fin p → ZMod Q) (b : (Fin p → ZMod (Q * L)) ⧸ H),
      (readingFiber (fun x => (R x, Y x)) (a, b)).card ≤ HL.card := by
    intro a b
    by_cases hne : (readingFiber (fun x => (R x, Y x)) (a, b)).Nonempty
    · rcases hne with ⟨x₀, hx₀⟩
      simp only [readingFiber, Finset.mem_filter, Finset.mem_univ, true_and, Prod.mk.injEq] at hx₀
      have hmaps : (readingFiber (fun x => (R x, Y x)) (a, b)).image (fun x => x - x₀) ⊆ HL := by
        intro d hd
        rcases Finset.mem_image.mp hd with ⟨x, hx, rfl⟩
        simp only [readingFiber, Finset.mem_filter, Finset.mem_univ, true_and, Prod.mk.injEq] at hx
        refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_, ?_⟩
        · have hmem : -x₀ + x ∈ H := (QuotientAddGroup.eq).mp (hx₀.2.trans hx.2.symm)
          have : x - x₀ = -x₀ + x := by abel
          rwa [this]
        · rw [mem_periodicBox, torusDist_sub_eq]
          by_contra hgt
          push Not at hgt
          exact torusBoxIdx_ne_of_le_torusDist hL hQ (Nat.le_of_lt hgt) (hx.1.trans hx₀.1.symm)
      calc (readingFiber (fun x => (R x, Y x)) (a, b)).card
          = ((readingFiber (fun x => (R x, Y x)) (a, b)).image (fun x => x - x₀)).card :=
            (Finset.card_image_of_injective _ sub_left_injective).symm
        _ ≤ HL.card := Finset.card_le_card hmaps
    · rw [Finset.not_nonempty_iff_eq_empty] at hne
      rw [hne, Finset.card_empty]
      exact Nat.zero_le _
  have hlow_and_eq := condH_ge_of_const_fiber_and_joint_le R Y hH_pos hHL_pos hY_card hXY_le
  refine ⟨⟨hlow_and_eq.1, ?_⟩, ?_⟩
  · -- Upper bound via injection `A_b × HL ↪ (readingFiber Y b) × {-1, 0, 1}^p`
    refine condH_le_of_log_image_card_le R Y (fun b _ => ?_)
    let Ab := (readingFiber Y b).image R
    let rep : (Fin p → ZMod Q) → (Fin p → ZMod (Q * L)) := fun a =>
      if h : ∃ x ∈ readingFiber Y b, R x = a then Classical.choose h else 0
    have hrep_spec : ∀ a ∈ Ab, rep a ∈ readingFiber Y b ∧ R (rep a) = a := fun a ha => by
      have hex : ∃ x ∈ readingFiber Y b, R x = a := Finset.mem_image.mp ha
      simpa [rep, hex] using Classical.choose_spec hex
    let stepSet : Finset (Fin p → ZMod Q) :=
      Fintype.piFinset (fun _ : Fin p => ({-1, 0, 1} : Finset (ZMod Q)))
    have hstep_card : stepSet.card ≤ 3 ^ p := by
      rw [Fintype.card_piFinset]
      have h3 : ({-1, 0, 1} : Finset (ZMod Q)).card ≤ 3 := by
        calc ({-1, 0, 1} : Finset (ZMod Q)).card
            ≤ ({0, 1} : Finset (ZMod Q)).card + 1 := Finset.card_insert_le _ _
          _ ≤ ({1} : Finset (ZMod Q)).card + 1 + 1 := Nat.add_le_add_right (Finset.card_insert_le _ _) 1
          _ = 3 := by simp
      calc (Finset.univ.prod fun _ : Fin p => ({-1, 0, 1} : Finset (ZMod Q)).card)
          ≤ Finset.univ.prod fun _ : Fin p => 3 := Finset.prod_le_prod (fun _ _ => h3)
        _ = 3 ^ p := by simp
    let Φ : ((Fin p → ZMod Q) × (Fin p → ZMod (Q * L))) →
        ((Fin p → ZMod (Q * L)) × (Fin p → ZMod Q)) :=
      fun pr => (rep pr.1 + pr.2, fun i => pr.1 i - R (rep pr.1 + pr.2) i)
    have hΦ_inj : Set.InjOn Φ ↑(Ab ×ˢ HL) := by
      rintro ⟨a₁, t₁⟩ _ ⟨a₂, t₂⟩ _ hEq
      have h1 : rep a₁ + t₁ = rep a₂ + t₂ := congrArg Prod.fst hEq
      have h2 : (fun i => a₁ i - R (rep a₁ + t₁) i) = (fun i => a₂ i - R (rep a₂ + t₂) i) :=
        congrArg Prod.snd hEq
      rw [h1] at h2
      have ha : a₁ = a₂ := by
        ext i
        exact sub_left_injective (congrFun h2 i)
      subst ha
      exact Prod.ext rfl (add_left_cancel h1)
    have hΦ_maps : (Ab ×ˢ HL).image Φ ⊆ (readingFiber Y b) ×ˢ stepSet := by
      intro z hz
      rcases Finset.mem_image.mp hz with ⟨⟨a, t⟩, hat, rfl⟩
      rcases Finset.mem_product.mp hat with ⟨ha, ht⟩
      rcases Finset.mem_filter.mp ht with ⟨_, htH, htB⟩
      refine Finset.mem_product.mpr ⟨?_, ?_⟩
      · simp only [readingFiber, Finset.mem_filter, Finset.mem_univ, true_and]
        have hrepY : Y (rep a) = b := (Finset.mem_filter.mp (hrep_spec a ha).1).2
        have htY : Y t = 0 := (QuotientAddGroup.eq_zero_iff t).mpr htH
        rw [map_add, hrepY, htY, add_zero]
      · rw [Fintype.mem_piFinset]
        intro i
        have hclose : torusDist (rep a) (rep a + t) ≤ L := by
          have h1 : torusDist (rep a) (rep a + t) = torusDist 0 t := by
            simpa [zero_add, add_comm] using torusDist_add_right 0 t (rep a)
          rw [h1, torusDist_comm]
          exact mem_periodicBox.mp htB
        have hstep := torusBoxIdx_sub_mem_step_of_torusDist_le hL hQ hclose i
        have ha_eq : torusBoxIdx (k := p) L Q (rep a) = a := (hrep_spec a ha).2
        dsimp only [Φ, R]
        rwa [ha_eq] at hstep
    have hprod_le : Ab.card * HL.card ≤ Nat.card H * 3 ^ p := by
      calc Ab.card * HL.card
          = (Ab ×ˢ HL).card := (Finset.card_product _ _).symm
        _ = ((Ab ×ˢ HL).image Φ).card := (Finset.card_image_of_injOn hΦ_inj).symm
        _ ≤ ((readingFiber Y b) ×ˢ stepSet).card := Finset.card_le_card hΦ_maps
        _ = (readingFiber Y b).card * stepSet.card := Finset.card_product _ _
        _ ≤ Nat.card H * 3 ^ p := by
            rw [hY_card b]; exact Nat.mul_le_mul_left _ hstep_card
    have hAb_pos : (0 : ℝ) < (Ab.card : ℝ) := by
      have hne : (readingFiber Y b).Nonempty :=
        Finset.card_pos.mp (by rw [hY_card b]; exact hH_pos)
      exact Nat.cast_pos.mpr (Finset.card_pos.mpr (hne.image R))
    have hHL_posR : (0 : ℝ) < (HL.card : ℝ) := Nat.cast_pos.mpr hHL_pos
    have hH_posR : (0 : ℝ) < (Nat.card H : ℝ) := Nat.cast_pos.mpr hH_pos
    have h3p_posR : (0 : ℝ) < ((3 ^ p : ℕ) : ℝ) := by positivity
    have hprod_leR : (Ab.card : ℝ) * (HL.card : ℝ) ≤ (Nat.card H : ℝ) * ((3 ^ p : ℕ) : ℝ) := by
      exact_mod_cast hprod_le
    have hlog := Real.log_le_log (mul_pos hAb_pos hHL_posR) hprod_leR
    rw [Real.log_mul hAb_pos.ne' hHL_posR.ne',
        Real.log_mul hH_posR.ne' h3p_posR.ne',
        Nat.cast_pow, Nat.cast_ofNat, Real.log_pow] at hlog
    linarith
  · intro hsep
    have hHL_eq : HL = {0} := by
      ext x
      simp only [HL, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
      constructor
      · rintro ⟨hxH, hxB⟩
        by_contra hne
        have hgt := hsep x hxH hne
        have hle := mem_periodicBox.mp hxB
        omega
      · rintro rfl
        exact ⟨H.zero_mem, zero_mem_periodicBox L⟩
    have hcard1 : HL.card = 1 := by rw [hHL_eq, Finset.card_singleton]
    exact ⟨hcard1, hlow_and_eq.2 hcard1⟩

/-! ##### 3.4 Fourier Cube Parseval Duality (`16 ≤ Q`, `16 ≤ L`) -/

/-- One-sided Fourier cube Parseval bound: for ANY `N = Q * L` with `16 ≤ Q`, `0 < L`,
and ANY subgroup `Δ ≤ (Fin p → ZMod N)` with `H = pontryaginAnnihilator Δ`:
  `Q ^ p * |H ∩ B(L)| ≤ 24 ^ p * |H| * |Δ ∩ B(Q)|`. -/
private lemma parseval_dual_box_one_sided {p N Q L : ℕ}
    (hQ : 16 ≤ Q) (hL : 0 < L) (hQL : Q * L = N)
    (Δ : AddSubgroup (Fin p → ZMod N)) :
    let _ : NeZero N := ⟨by rw [← hQL]; exact (Nat.mul_pos (by omega) hL).ne'⟩
    let H := pontryaginAnnihilator Δ
    letI : DecidablePred (· ∈ H) := by classical exact inferInstance
    letI : DecidablePred (· ∈ Δ) := by classical exact inferInstance
    Q ^ p * (Finset.univ.filter (fun x : Fin p → ZMod N => x ∈ H ∧ x ∈ periodicBox L)).card ≤
      24 ^ p * Nat.card H *
        (Finset.univ.filter (fun x : Fin p → ZMod N => x ∈ Δ ∧ x ∈ periodicBox Q)).card := by
  classical
  have hN : 0 < N := by rw [← hQL]; exact Nat.mul_pos (by omega) hL
  have : NeZero N := ⟨hN.ne'⟩
  let H := pontryaginAnnihilator Δ
  let HL := Finset.univ.filter (fun x : Fin p → ZMod N => x ∈ H ∧ x ∈ periodicBox L)
  let ΔQ := Finset.univ.filter (fun x : Fin p → ZMod N => x ∈ Δ ∧ x ∈ periodicBox Q)
  let m : ℕ := Q / 8
  have hm_ge2 : 2 ≤ m := by dsimp only [m]; omega
  have hm_pos : 0 < m := by omega
  have h8m_le_Q : 8 * m ≤ Q := by dsimp only [m]; omega
  have hQ_le_12m : Q ≤ 12 * m := by dsimp only [m]; omega
  have hm_le_N : m ≤ N := by
    have h1 : m ≤ Q := by omega
    have h2 : Q ≤ Q * L := Nat.le_mul_of_pos_right Q hL
    omega
  -- Embedding `ι : (Fin p → Fin m) → (Fin p → ZMod N)`
  let ι : (Fin p → Fin m) → (Fin p → ZMod N) := fun u i => ((u i).val : ZMod N)
  have hι_inj : Function.Injective ι := fun u v hEq => by
    ext i
    have hi := congrArg ZMod.val (congrFun hEq i)
    have hu : (u i).val < N := lt_of_lt_of_le (u i).isLt hm_le_N
    have hv : (v i).val < N := lt_of_lt_of_le (v i).isLt hm_le_N
    simpa [ι, ZMod.val_natCast, Nat.mod_eq_of_lt hu, Nat.mod_eq_of_lt hv] using hi
  -- Cube character sum `F x = ∑ u, torusChar (ι u) x`
  let F : (Fin p → ZMod N) → ℂ := fun x =>
    Finset.univ.sum fun u : Fin p → Fin m => torusChar (ι u) x
  -- Step 1: Lower bound `‖F x‖^2 ≥ (m^2 / 2)^p` for every `x ∈ periodicBox L`
  have hF_lower : ∀ x ∈ periodicBox (p := p) (N := N) L,
      ((m : ℝ) ^ 2 / 2) ^ p ≤ ‖F x‖ ^ 2 := by
    intro x hx
    have hx' : torusDist x 0 ≤ L := mem_periodicBox.mp hx
    -- Factor `F x = ∏ i, ∑ j : Fin m, zmodChar (j * x i)`
    have hF_prod : F x =
        Finset.univ.prod fun i : Fin p =>
          Finset.univ.sum fun j : Fin m => zmodChar (((j.val : ZMod N)) * x i) := by
      dsimp only [F]
      simp_rw [torusChar_eq_prod hN]
      exact (Fintype.prod_sum (fun i (j : Fin m) => zmodChar (((j.val : ZMod N)) * x i))).symm
    rw [hF_prod, norm_prod, ← Finset.prod_pow]
    have hcoord : ∀ i : Fin p,
        (m : ℝ) ^ 2 / 2 ≤ ‖Finset.univ.sum fun j : Fin m => zmodChar (((j.val : ZMod N)) * x i)‖ ^ 2 := by
      intro i
      have hzi : (centeredLift (x i)).natAbs ≤ L := by
        rw [centeredLift_natAbs]; exact (torusCoordDist_le_torusDist x 0 i).trans hx'
      have hterm_re : ∀ j : Fin m,
          Real.sqrt 2 / 2 ≤ (zmodChar (((j.val : ZMod N)) * x i)).re := by
        intro j
        set z : ℤ := centeredLift (x i)
        have hcast : ((j.val : ZMod N)) * x i = (((j.val : ℤ) * z : ℤ) : ZMod N) := by
          push_cast; rw [centeredLift_cast_self]
        rw [hcast, zmodChar_intCast hN]
        set θ : ℝ := 2 * Real.pi * (((j.val : ℝ) * (z : ℝ)) / (N : ℝ))
        have harg : (2 * (Real.pi : ℂ) * Complex.I * ((((j.val : ℤ) * z : ℤ) : ℝ) / (N : ℝ))) =
            (θ : ℂ) * Complex.I := by
          dsimp only [θ]; push_cast; ring
        rw [harg, Complex.exp_ofReal_mul_I_re]
        have hθ_abs : |θ| ≤ Real.pi / 4 := by
          have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
          have hj_le : (j.val : ℝ) ≤ (m : ℝ) := Nat.cast_le.mpr (j.isLt.le)
          have hz_le : |(z : ℝ)| ≤ (L : ℝ) := by
            rw [← Int.cast_abs, Int.abs_eq_natAbs]
            exact_mod_cast hzi
          have h8mL : (8 : ℝ) * ((m : ℝ) * (L : ℝ)) ≤ (N : ℝ) := by
            have hNat : 8 * m * L ≤ N := by
              rw [← hQL]; exact Nat.mul_le_mul_right L h8m_le_Q
            have hR : ((8 * m * L : ℕ) : ℝ) ≤ (N : ℝ) := Nat.cast_le.mpr hNat
            push_cast at hR; linarith
          have hfrac : |((j.val : ℝ) * (z : ℝ)) / (N : ℝ)| ≤ 1 / 8 := by
            rw [abs_div, abs_mul, abs_of_nonneg (Nat.cast_nonneg j.val), abs_of_pos hNpos]
            rw [div_le_iff₀ hNpos]
            have hprod : (j.val : ℝ) * |(z : ℝ)| ≤ (m : ℝ) * (L : ℝ) :=
              mul_le_mul hj_le hz_le (abs_nonneg _) (Nat.cast_nonneg m)
            linarith
          have hpi_pos : 0 < Real.pi := Real.pi_pos
          dsimp only [θ]
          rw [abs_mul, abs_of_pos (by linarith : (0 : ℝ) < 2 * Real.pi)]
          nlinarith
        rw [← Real.cos_abs θ, ← Real.cos_pi_div_four]
        exact Real.cos_le_cos_of_nonneg_of_le_pi (abs_nonneg θ)
          (by linarith [Real.pi_pos]) hθ_abs
      have hre_sum : (m : ℝ) * (Real.sqrt 2 / 2) ≤
          (Finset.univ.sum fun j : Fin m => zmodChar (((j.val : ZMod N)) * x i)).re := by
        rw [Complex.re_sum]
        calc (m : ℝ) * (Real.sqrt 2 / 2)
            = Finset.univ.sum (fun _ : Fin m => Real.sqrt 2 / 2) := by
              rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
          _ ≤ Finset.univ.sum (fun j : Fin m => (zmodChar (((j.val : ZMod N)) * x i)).re) :=
              Finset.sum_le_sum fun j _ => hterm_re j
      have hre_le_norm :
          (Finset.univ.sum fun j : Fin m => zmodChar (((j.val : ZMod N)) * x i)).re ≤
            ‖Finset.univ.sum fun j : Fin m => zmodChar (((j.val : ZMod N)) * x i)‖ :=
        Complex.re_le_norm _
      have hnonneg : 0 ≤ (m : ℝ) * (Real.sqrt 2 / 2) := by positivity
      have hsq : ((m : ℝ) * (Real.sqrt 2 / 2)) ^ 2 ≤
          ‖Finset.univ.sum fun j : Fin m => zmodChar (((j.val : ZMod N)) * x i)‖ ^ 2 := by
        nlinarith [hre_sum.trans hre_le_norm]
      have hsimp : ((m : ℝ) * (Real.sqrt 2 / 2)) ^ 2 = (m : ℝ) ^ 2 / 2 := by
        rw [mul_pow, div_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
        ring
      linarith
    have hprod_le : ∀ s : Finset (Fin p),
        s.prod (fun _ : Fin p => (m : ℝ) ^ 2 / 2) ≤
        s.prod (fun i : Fin p =>
          ‖Finset.univ.sum fun j : Fin m => zmodChar (((j.val : ZMod N)) * x i)‖ ^ 2) := by
      intro s
      induction s using Finset.induction_on with
      | empty => simp
      | @insert a s ha ih =>
        rw [Finset.prod_insert ha, Finset.prod_insert ha]
        exact mul_le_mul (hcoord a) ih (Finset.prod_nonneg fun _ _ => by positivity) (sq_nonneg _)
    calc ((m : ℝ) ^ 2 / 2) ^ p
        = Finset.univ.prod (fun _ : Fin p => (m : ℝ) ^ 2 / 2) := by
          rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
      _ ≤ Finset.univ.prod (fun i : Fin p =>
            ‖Finset.univ.sum fun j : Fin m => zmodChar (((j.val : ZMod N)) * x i)‖ ^ 2) :=
          hprod_le Finset.univ
  -- Step 2: Parseval identity on `H`: `∑ x : H, ‖F x‖^2 = |H| * #{(u, w) | ι u - ι w ∈ Δ}`
  let pairSet := Finset.univ.filter (fun pr : (Fin p → Fin m) × (Fin p → Fin m) => ι pr.1 - ι pr.2 ∈ Δ)
  have hparseval : (Finset.univ.sum fun x : H => ‖F x.1‖ ^ 2) =
      (Fintype.card H : ℝ) * (pairSet.card : ℝ) := by
    have hC : ((Finset.univ.sum fun x : H => ‖F x.1‖ ^ 2 : ℝ) : ℂ) =
        ((Fintype.card H : ℂ) * (pairSet.card : ℂ)) := by
      push_cast
      have hnorm_sq : ∀ x : H, (‖F x.1‖ : ℂ) ^ 2 = F x.1 * starRingEnd ℂ (F x.1) := fun x => by
        rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.ofReal_pow]
      simp_rw [hnorm_sq]
      have hexpand : ∀ x : H,
          F x.1 * starRingEnd ℂ (F x.1) =
            Finset.univ.sum fun pr : (Fin p → Fin m) × (Fin p → Fin m) =>
              torusChar (ι pr.1 - ι pr.2) x.1 := fun x => by
        dsimp only [F]
        rw [map_sum, Finset.sum_mul_sum, ← Fintype.sum_prod_type']
        refine Finset.sum_congr rfl fun pr _ => (torusChar_sub_left hN (ι pr.1) (ι pr.2) x.1).symm
      simp_rw [hexpand]
      rw [Finset.sum_comm]
      simp_rw [sum_torusChar_subgroup hN H]
      have hbi : pontryaginAnnihilator H = Δ := pontryaginAnnihilator_pontryaginAnnihilator hN Δ
      have hrew_if : (Finset.univ.sum fun pr : (Fin p → Fin m) × (Fin p → Fin m) =>
          if ι pr.1 - ι pr.2 ∈ pontryaginAnnihilator H then (Fintype.card H : ℂ) else 0) =
          Finset.univ.sum fun pr : (Fin p → Fin m) × (Fin p → Fin m) =>
            if ι pr.1 - ι pr.2 ∈ Δ then (Fintype.card H : ℂ) else 0 := by
        refine Finset.sum_congr rfl fun pr _ => ?_
        by_cases h : ι pr.1 - ι pr.2 ∈ Δ <;> simp [hbi, h]
      rw [hrew_if, ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_comm]
    exact_mod_cast hC
  -- Step 3: Upper bound `pairSet.card ≤ m^p * ΔQ.card`
  have hpair_le : pairSet.card ≤ m ^ p * ΔQ.card := by
    have hpart := Finset.card_eq_sum_card_fiberwise (s := pairSet)
      (t := (Finset.univ : Finset (Fin p → Fin m))) (f := Prod.fst) (fun _ _ => Finset.mem_univ _)
    rw [hpart]
    have hfib : ∀ u : Fin p → Fin m,
        (pairSet.filter (fun pr => pr.1 = u)).card ≤ ΔQ.card := by
      intro u
      let g : ((Fin p → Fin m) × (Fin p → Fin m)) → (Fin p → ZMod N) := fun pr => ι u - ι pr.2
      have hg_inj : Set.InjOn g ↑(pairSet.filter (fun pr => pr.1 = u)) := by
        rintro ⟨u₁, w₁⟩ h₁ ⟨u₂, w₂⟩ h₂ hEq
        have hu1 : u₁ = u := (Finset.mem_filter.mp (Finset.mem_coe.mp h₁)).2
        have hu2 : u₂ = u := (Finset.mem_filter.mp (Finset.mem_coe.mp h₂)).2
        subst hu1 hu2
        have hw : ι w₁ = ι w₂ := sub_right_injective hEq
        exact Prod.ext rfl (hι_inj hw)
      have hg_maps : (pairSet.filter (fun pr => pr.1 = u)).image g ⊆ ΔQ := by
        intro d hd
        rcases Finset.mem_image.mp hd with ⟨⟨u', w⟩, hmem, rfl⟩
        rcases Finset.mem_filter.mp hmem with ⟨hpr, rfl⟩
        have hΔ : ι u' - ι w ∈ Δ := (Finset.mem_filter.mp hpr).2
        refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, hΔ, ?_⟩
        rw [mem_periodicBox]
        unfold torusDist
        rw [Finset.sup_le_iff]
        intro i _
        change torusCoordDist (ι u' i - ι w i) 0 ≤ Q
        have hsh : torusCoordDist (ι u' i - ι w i) 0 = torusCoordDist (ι u' i) (ι w i) := by
          simpa [sub_add_cancel, zero_add] using
            (torusCoordDist_add_right (ι u' i - ι w i) 0 (ι w i)).symm
        rw [hsh]
        unfold torusCoordDist
        have hm_le_Q : m ≤ Q := by omega
        by_cases hle : (w i).val ≤ (u' i).val
        · refine (min_le_left _ _).trans ?_
          have hcast : ι u' i - ι w i = (((u' i).val - (w i).val : ℕ) : ZMod N) := by
            simp [ι, Nat.cast_sub hle]
          have hlt : (u' i).val - (w i).val < N := lt_of_lt_of_le (by omega) hm_le_N
          rw [hcast, ZMod.val_natCast, Nat.mod_eq_of_lt hlt]
          have := (u' i).isLt; omega
        · refine (min_le_right _ _).trans ?_
          have hle' : (u' i).val ≤ (w i).val := by omega
          have hcast : ι w i - ι u' i = (((w i).val - (u' i).val : ℕ) : ZMod N) := by
            simp [ι, Nat.cast_sub hle']
          have hlt : (w i).val - (u' i).val < N := lt_of_lt_of_le (by omega) hm_le_N
          rw [hcast, ZMod.val_natCast, Nat.mod_eq_of_lt hlt]
          have := (w i).isLt; omega
      calc (pairSet.filter (fun pr => pr.1 = u)).card
          = ((pairSet.filter (fun pr => pr.1 = u)).image g).card :=
            (Finset.card_image_of_injOn hg_inj).symm
        _ ≤ ΔQ.card := Finset.card_le_card hg_maps
    calc (Finset.univ.sum fun u : Fin p → Fin m => (pairSet.filter (fun pr => pr.1 = u)).card)
        ≤ Finset.univ.sum fun _ : Fin p → Fin m => ΔQ.card := Finset.sum_le_sum fun u _ => hfib u
      _ = m ^ p * ΔQ.card := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_fin,
            Fintype.card_fin, smul_eq_mul]
  -- Step 4: Combine lower bound over `HL ⊆ H` with Parseval upper bound
  let HLsub : Finset H := Finset.univ.filter (fun x : H => x.1 ∈ periodicBox L)
  have hHL_card : HLsub.card = HL.card := by
    refine Finset.card_bij (fun x _ => x.1)
      (fun x hx => Finset.mem_filter.mpr ⟨Finset.mem_univ _, x.2, (Finset.mem_filter.mp hx).2⟩)
      (fun _ _ _ _ hEq => Subtype.ext hEq)
      (fun x hx => by
        rcases Finset.mem_filter.mp hx with ⟨_, hxH, hxB⟩
        exact ⟨⟨x, hxH⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hxB⟩, rfl⟩)
  have hsum_ge : (HL.card : ℝ) * ((m : ℝ) ^ 2 / 2) ^ p ≤
      Finset.univ.sum fun x : H => ‖F x.1‖ ^ 2 := by
    calc (HL.card : ℝ) * ((m : ℝ) ^ 2 / 2) ^ p
        = HLsub.sum (fun _ => ((m : ℝ) ^ 2 / 2) ^ p) := by
          rw [Finset.sum_const, nsmul_eq_mul, hHL_card]
      _ ≤ HLsub.sum (fun x : H => ‖F x.1‖ ^ 2) :=
          Finset.sum_le_sum fun x hx => hF_lower x.1 (Finset.mem_filter.mp hx).2
      _ ≤ Finset.univ.sum (fun x : H => ‖F x.1‖ ^ 2) :=
          Finset.sum_le_univ_sum_of_nonneg fun x => sq_nonneg _
  have hchain : (HL.card : ℝ) * ((m : ℝ) ^ 2 / 2) ^ p ≤
      (Fintype.card H : ℝ) * ((m ^ p : ℕ) : ℝ) * (ΔQ.card : ℝ) := by
    calc (HL.card : ℝ) * ((m : ℝ) ^ 2 / 2) ^ p
        ≤ (Fintype.card H : ℝ) * (pairSet.card : ℝ) := hsum_ge.trans (le_of_eq hparseval)
      _ ≤ (Fintype.card H : ℝ) * ((m ^ p * ΔQ.card : ℕ) : ℝ) :=
          mul_le_mul_of_nonneg_left (Nat.cast_le.mpr hpair_le) (Nat.cast_nonneg _)
      _ = (Fintype.card H : ℝ) * ((m ^ p : ℕ) : ℝ) * (ΔQ.card : ℝ) := by push_cast; ring
  -- Cancel `m^p > 0` and multiply by `2^p`
  have hmp_pos : (0 : ℝ) < (m : ℝ) ^ p := pow_pos (Nat.cast_pos.mpr hm_pos) p
  have h2p_pos : (0 : ℝ) < (2 : ℝ) ^ p := pow_pos (by norm_num) p
  have hm_boundR : ((m ^ p * HL.card : ℕ) : ℝ) ≤ ((2 ^ p * Fintype.card H * ΔQ.card : ℕ) : ℝ) := by
    have hrew1 : (HL.card : ℝ) * ((m : ℝ) ^ 2 / 2) ^ p =
        ((m : ℝ) ^ p * (HL.card : ℝ) / (2 : ℝ) ^ p) * (m : ℝ) ^ p := by
      rw [div_pow, ← pow_mul, mul_comm 2 p, pow_mul, sq]
      ring
    have hrew2 : (Fintype.card H : ℝ) * ((m ^ p : ℕ) : ℝ) * (ΔQ.card : ℝ) =
        ((Fintype.card H : ℝ) * (ΔQ.card : ℝ)) * (m : ℝ) ^ p := by
      push_cast; ring
    rw [hrew1, hrew2] at hchain
    have hdiv : (m : ℝ) ^ p * (HL.card : ℝ) / (2 : ℝ) ^ p ≤ (Fintype.card H : ℝ) * (ΔQ.card : ℝ) :=
      le_of_mul_le_mul_right hchain hmp_pos
    have hmul := (div_le_iff₀ h2p_pos).mp hdiv
    push_cast
    linarith
  have hm_bound : m ^ p * HL.card ≤ 2 ^ p * Nat.card H * ΔQ.card := by
    rw [Nat.card_eq_fintype_card]
    exact_mod_cast hm_boundR
  calc Q ^ p * HL.card
      ≤ (12 * m) ^ p * HL.card := Nat.mul_le_mul_right _ (Nat.pow_le_pow_left hQ_le_12m p)
    _ = 12 ^ p * (m ^ p * HL.card) := by rw [mul_pow, mul_assoc]
    _ ≤ 12 ^ p * (2 ^ p * Nat.card H * ΔQ.card) := Nat.mul_le_mul_left _ hm_bound
    _ = 24 ^ p * Nat.card H * ΔQ.card := by
        have h24 : (24 : ℕ) ^ p = 12 ^ p * 2 ^ p := by rw [← mul_pow]; rfl
        rw [h24]; ring

/-- **Step 3c (Two-Sided Fourier Cube Parseval Duality):**
For ANY `N = Q * L` with `16 ≤ Q`, `16 ≤ L`, and ANY subgroup `Δ ≤ (Fin p → ZMod N)` with
`H = pontryaginAnnihilator Δ`:
1. `Q ^ p * |H ∩ B(L)| ≤ 24 ^ p * |H| * |Δ ∩ B(Q)|`;
2. `|H| * |Δ ∩ B(Q)| ≤ 24 ^ p * Q ^ p * |H ∩ B(L)|`. -/
theorem parseval_dual_box_card_bounds {p N Q L : ℕ}
    (hQ : 16 ≤ Q) (hL : 16 ≤ L) (hQL : Q * L = N)
    (Δ : AddSubgroup (Fin p → ZMod N)) :
    let _ : NeZero N := ⟨by rw [← hQL]; exact (Nat.mul_pos (by omega) (by omega)).ne'⟩
    let H := pontryaginAnnihilator Δ
    letI : DecidablePred (· ∈ H) := by classical exact inferInstance
    letI : DecidablePred (· ∈ Δ) := by classical exact inferInstance
    Q ^ p * (Finset.univ.filter (fun x : Fin p → ZMod N => x ∈ H ∧ x ∈ periodicBox L)).card ≤
      24 ^ p * Nat.card H *
        (Finset.univ.filter (fun x : Fin p → ZMod N => x ∈ Δ ∧ x ∈ periodicBox Q)).card ∧
    Nat.card H *
        (Finset.univ.filter (fun x : Fin p → ZMod N => x ∈ Δ ∧ x ∈ periodicBox Q)).card ≤
      24 ^ p * Q ^ p *
        (Finset.univ.filter (fun x : Fin p → ZMod N => x ∈ H ∧ x ∈ periodicBox L)).card := by
  classical
  have hN : 0 < N := by rw [← hQL]; exact Nat.mul_pos (by omega) (by omega)
  have : NeZero N := ⟨hN.ne'⟩
  refine ⟨parseval_dual_box_one_sided hQ (by omega) hQL Δ, ?_⟩
  -- Swap `(Δ, Q, L)` ↔ `(H, L, Q)` using `pontryaginAnnihilator (pontryaginAnnihilator Δ) = Δ`
  have hrev := parseval_dual_box_one_sided hL (by omega) ((mul_comm L Q).trans hQL)
    (pontryaginAnnihilator Δ)
  rw [pontryaginAnnihilator_pontryaginAnnihilator hN Δ] at hrev
  -- Multiply by `Nat.card H` and cancel `L ^ p > 0` using `|Δ| * |H| = N^p = Q^p * L^p`
  have hprod : Nat.card Δ * Nat.card (pontryaginAnnihilator Δ) = Q ^ p * L ^ p := by
    rw [card_mul_card_pontryaginAnnihilator hN Δ, ← hQL, mul_pow]
  have hLp_pos : 0 < L ^ p := pow_pos (by omega) p
  set HL_card := (Finset.univ.filter (fun x : Fin p → ZMod N =>
    x ∈ pontryaginAnnihilator Δ ∧ x ∈ periodicBox L)).card
  set ΔQ_card := (Finset.univ.filter (fun x : Fin p → ZMod N =>
    x ∈ Δ ∧ x ∈ periodicBox Q)).card
  have hmul : L ^ p * (Nat.card (pontryaginAnnihilator Δ) * ΔQ_card) ≤
      L ^ p * (24 ^ p * Q ^ p * HL_card) := by
    calc L ^ p * (Nat.card (pontryaginAnnihilator Δ) * ΔQ_card)
        = Nat.card (pontryaginAnnihilator Δ) * (L ^ p * ΔQ_card) := by ring
      _ ≤ Nat.card (pontryaginAnnihilator Δ) * (24 ^ p * Nat.card Δ * HL_card) :=
          Nat.mul_le_mul_left _ hrev
      _ = 24 ^ p * (Nat.card Δ * Nat.card (pontryaginAnnihilator Δ)) * HL_card := by ring
      _ = 24 ^ p * (Q ^ p * L ^ p) * HL_card := by rw [hprod]
      _ = L ^ p * (24 ^ p * Q ^ p * HL_card) := by ring
  exact Nat.le_of_mul_le_mul_left hmul hLp_pos

/-! ##### 3.5 Main Calibration Theorem and Separated-Kernel Wire Pushforward Corollary -/

/-- **Main Uniform Dual-Box Conditional-Entropy Calibration Theorem (ZERO Separation Assumed):**
For ALL dimensions `p : ℕ`, ALL box scales `16 ≤ Q` and `16 ≤ L`, and ALL subgroups
`Δ ≤ (Fin p → ZMod (Q * L))` with Pontryagin annihilator `H := pontryaginAnnihilator Δ`:
  `|log |q_Δ(B(Q))| - H(torusBoxIdx L Q (X) | X mod H)| ≤ p * log 120`.
(Remark: the standard dot pairing in `pontryaginAnnihilator` is coordinate-symmetric; negating
any subset of coordinates preserves `torusDist` and `periodicBox` and shifts each box by at most
a coordinatewise reflection.) -/
theorem uniform_dual_box_condH_calibration {p Q L : ℕ}
    (hQ : 16 ≤ Q) (hL : 16 ≤ L)
    (Δ : AddSubgroup (Fin p → ZMod (Q * L)))
    [DecidableEq ((Fin p → ZMod (Q * L)) ⧸ Δ)]
    [Fintype ((Fin p → ZMod (Q * L)) ⧸ pontryaginAnnihilator Δ)]
    [DecidableEq ((Fin p → ZMod (Q * L)) ⧸ pontryaginAnnihilator Δ)] :
    let _ : NeZero Q := ⟨by omega⟩
    let _ : NeZero (Q * L) := ⟨(Nat.mul_pos (by omega) (by omega)).ne'⟩
    |Real.log ((((periodicBox (p := p) (N := Q * L) Q).image
        (QuotientAddGroup.mk' Δ)).card : ℕ) : ℝ) -
      condH (torusBoxIdx (k := p) L Q)
        (QuotientAddGroup.mk' (pontryaginAnnihilator Δ))| ≤
      (p : ℝ) * Real.log 120 := by
  intro instNeQ instNeQL
  have hQ_pos : 0 < Q := by omega
  have hL_pos : 0 < L := by omega
  have : DecidablePred (· ∈ Δ) := Classical.decPred _
  have : DecidablePred (· ∈ pontryaginAnnihilator Δ) := Classical.decPred _
  set H := pontryaginAnnihilator Δ
  set qB := ((periodicBox (p := p) (N := Q * L) Q).image (QuotientAddGroup.mk' Δ)).card
  set ΔQ := (Finset.univ.filter (fun x : Fin p → ZMod (Q * L) =>
    x ∈ Δ ∧ x ∈ periodicBox Q)).card
  set HL := (Finset.univ.filter (fun x : Fin p → ZMod (Q * L) =>
    x ∈ H ∧ x ∈ periodicBox L)).card
  set cH := condH (torusBoxIdx (k := p) L Q) (QuotientAddGroup.mk' H)
  -- Positivity of all cardinalities
  have hqB_pos : (0 : ℝ) < (qB : ℝ) := Nat.cast_pos.mpr (Finset.card_pos.mpr
    ⟨QuotientAddGroup.mk' Δ 0, Finset.mem_image_of_mem _ (zero_mem_periodicBox Q)⟩)
  have hΔQ_pos : (0 : ℝ) < (ΔQ : ℝ) := Nat.cast_pos.mpr (Finset.card_pos.mpr
    ⟨0, Finset.mem_filter.mpr ⟨Finset.mem_univ _, Δ.zero_mem, zero_mem_periodicBox Q⟩⟩)
  have hHL_pos : (0 : ℝ) < (HL : ℝ) := Nat.cast_pos.mpr (Finset.card_pos.mpr
    ⟨0, Finset.mem_filter.mpr ⟨Finset.mem_univ _, H.zero_mem, zero_mem_periodicBox L⟩⟩)
  have hH_pos : (0 : ℝ) < (Nat.card H : ℝ) := by
    have : Fintype H := Fintype.ofFinite H
    rw [Nat.card_eq_fintype_card]
    have : Nonempty H := ⟨⟨0, H.zero_mem⟩⟩
    exact Nat.cast_pos.mpr Fintype.card_pos
  have hQp_pos : (0 : ℝ) < ((Q ^ p : ℕ) : ℝ) := by positivity
  have h24p_pos : (0 : ℝ) < ((24 ^ p : ℕ) : ℝ) := by positivity
  -- Step 3a logs: `p log Q - log ΔQ ≤ log qB ≤ p log Q - log ΔQ + p log 5`
  have h3a := quotient_periodicBox_card_bounds (p := p) (N := Q * L) (Q := Q) hQ_pos
    (Nat.le_mul_of_pos_right Q hL_pos) Δ
  have h3a_lo : (p : ℝ) * Real.log (Q : ℝ) - Real.log (ΔQ : ℝ) ≤ Real.log (qB : ℝ) := by
    have hR : ((Q ^ p : ℕ) : ℝ) ≤ (qB : ℝ) * (ΔQ : ℝ) := by exact_mod_cast h3a.1
    have hlog := Real.log_le_log hQp_pos hR
    rw [Nat.cast_pow, Real.log_pow, Real.log_mul hqB_pos.ne' hΔQ_pos.ne'] at hlog
    linarith
  have h3a_hi : Real.log (qB : ℝ) ≤
      (p : ℝ) * Real.log (Q : ℝ) - Real.log (ΔQ : ℝ) + (p : ℝ) * Real.log 5 := by
    have hR : (qB : ℝ) * (ΔQ : ℝ) ≤ ((5 * Q : ℕ) : ℝ) ^ p := by exact_mod_cast h3a.2
    have hlog := Real.log_le_log (mul_pos hqB_pos hΔQ_pos) hR
    rw [Real.log_mul hqB_pos.ne' hΔQ_pos.ne', Real.log_pow, Nat.cast_mul, Nat.cast_ofNat,
        Real.log_mul (by norm_num) (Nat.cast_pos.mpr hQ_pos).ne'] at hlog
    linarith
  -- Step 3b logs: `log |H| - log HL ≤ cH ≤ log |H| - log HL + p log 3`
  have h3b := (condH_torusBoxIdx_quotient_bounds (p := p) hQ_pos hL_pos H).1
  have h3b_lo : Real.log (Nat.card H : ℝ) - Real.log (HL : ℝ) ≤ cH := by convert h3b.1
  have h3b_hi : cH ≤ Real.log (Nat.card H : ℝ) - Real.log (HL : ℝ) + (p : ℝ) * Real.log 3 := by
    convert h3b.2
  -- Step 3c logs: `|(p log Q - log ΔQ) - (log |H| - log HL)| ≤ p log 24`
  have h3c := parseval_dual_box_card_bounds (p := p) (N := Q * L) hQ hL rfl Δ
  have h3c_1 : (p : ℝ) * Real.log (Q : ℝ) + Real.log (HL : ℝ) ≤
      (p : ℝ) * Real.log 24 + Real.log (Nat.card H : ℝ) + Real.log (ΔQ : ℝ) := by
    have hR : ((Q ^ p : ℕ) : ℝ) * (HL : ℝ) ≤
        ((24 ^ p : ℕ) : ℝ) * (Nat.card H : ℝ) * (ΔQ : ℝ) := by
      have hNat : ((Q ^ p * HL : ℕ) : ℝ) ≤ ((24 ^ p * Nat.card H * ΔQ : ℕ) : ℝ) :=
        Nat.cast_le.mpr (by convert h3c.1)
      simpa only [Nat.cast_mul] using hNat
    have hlog := Real.log_le_log (mul_pos hQp_pos hHL_pos) hR
    rw [Real.log_mul hQp_pos.ne' hHL_pos.ne',
        Real.log_mul (mul_pos h24p_pos hH_pos).ne' hΔQ_pos.ne',
        Real.log_mul h24p_pos.ne' hH_pos.ne',
        Nat.cast_pow, Nat.cast_pow, Nat.cast_ofNat, Real.log_pow, Real.log_pow] at hlog
    linarith
  have h3c_2 : Real.log (Nat.card H : ℝ) + Real.log (ΔQ : ℝ) ≤
      (p : ℝ) * Real.log 24 + (p : ℝ) * Real.log (Q : ℝ) + Real.log (HL : ℝ) := by
    have hR : (Nat.card H : ℝ) * (ΔQ : ℝ) ≤
        ((24 ^ p : ℕ) : ℝ) * ((Q ^ p : ℕ) : ℝ) * (HL : ℝ) := by
      have hNat : ((Nat.card H * ΔQ : ℕ) : ℝ) ≤ ((24 ^ p * Q ^ p * HL : ℕ) : ℝ) :=
        Nat.cast_le.mpr (by convert h3c.2)
      simpa only [Nat.cast_mul] using hNat
    have hlog := Real.log_le_log (mul_pos hH_pos hΔQ_pos) hR
    rw [Real.log_mul hH_pos.ne' hΔQ_pos.ne',
        Real.log_mul (mul_pos h24p_pos hQp_pos).ne' hHL_pos.ne',
        Real.log_mul h24p_pos.ne' hQp_pos.ne',
        Nat.cast_pow, Nat.cast_pow, Nat.cast_ofNat, Real.log_pow, Real.log_pow] at hlog
    linarith
  -- Combine into `|log qB - cH| ≤ p * log 120`
  have hlog120 : Real.log 120 = Real.log 24 + Real.log 5 := by
    rw [← Real.log_mul (by norm_num) (by norm_num)]; norm_num
  have hlog3_le_5 : Real.log 3 ≤ Real.log 5 := Real.log_le_log (by norm_num) (by norm_num)
  have hp_nonneg : (0 : ℝ) ≤ (p : ℝ) := Nat.cast_nonneg p
  suffices hgoal : |Real.log (qB : ℝ) - cH| ≤ (p : ℝ) * Real.log 120 by
    convert hgoal
  rw [hlog120, mul_add, abs_le]
  constructor
  · have hmul35 : (p : ℝ) * Real.log 3 ≤ (p : ℝ) * Real.log 5 :=
      mul_le_mul_of_nonneg_left hlog3_le_5 hp_nonneg
    linarith [h3a_lo, h3b_hi, h3c_2, hmul35]
  · linarith [h3a_hi, h3b_lo, h3c_1]

/-- **Separated-Kernel Quotient Box Coverage Bound:**
For ANY `N = Q * L` with `16 ≤ Q`, `16 ≤ L`, and ANY subgroup `Δ ≤ (Fin p → ZMod N)` whose
annihilator `H := pontryaginAnnihilator Δ` is `L`-separated (`∀ h ∈ H, h ≠ 0 → L < torusDist h 0`):
  `Nat.card ((Fin p → ZMod N) ⧸ Δ) ≤ 24 ^ p * |q_Δ(B(Q))|`. -/
theorem dual_box_separated_quotient_card_le {p N Q L : ℕ}
    (hQ : 16 ≤ Q) (hL : 16 ≤ L) (hQL : Q * L = N)
    (Δ : AddSubgroup (Fin p → ZMod N))
    [DecidableEq ((Fin p → ZMod N) ⧸ Δ)]
    (hsep : ∀ h ∈ pontryaginAnnihilator Δ, h ≠ 0 → L < torusDist h 0) :
    let _ : NeZero N := ⟨by rw [← hQL]; exact (Nat.mul_pos (by omega) (by omega)).ne'⟩
    Nat.card ((Fin p → ZMod N) ⧸ Δ) ≤
      24 ^ p * ((periodicBox (p := p) (N := N) Q).image (QuotientAddGroup.mk' Δ)).card := by
  classical
  have hN : 0 < N := by rw [← hQL]; exact Nat.mul_pos (by omega) (by omega)
  have : NeZero N := ⟨hN.ne'⟩
  have hHL_eq : Finset.univ.filter (fun x : Fin p → ZMod N =>
      x ∈ pontryaginAnnihilator Δ ∧ x ∈ periodicBox L) = {0} := by
    ext x
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
    constructor
    · rintro ⟨hxH, hxB⟩
      by_contra hne
      have hgt := hsep x hxH hne
      have hle := mem_periodicBox.mp hxB
      omega
    · rintro rfl
      exact ⟨(pontryaginAnnihilator Δ).zero_mem, zero_mem_periodicBox L⟩
  have hHL1 : (Finset.univ.filter (fun x : Fin p → ZMod N =>
      x ∈ pontryaginAnnihilator Δ ∧ x ∈ periodicBox L)).card = 1 := by
    rw [hHL_eq, Finset.card_singleton]
  have hQ_le_N : Q ≤ N := by rw [← hQL]; exact Nat.le_mul_of_pos_right Q (by omega)
  have h3a := (quotient_periodicBox_card_bounds (p := p) (N := N) (Q := Q) (by omega) hQ_le_N Δ).1
  have h3c := (parseval_dual_box_card_bounds (p := p) (N := N) hQ hL hQL Δ).2
  rw [hHL1, mul_one] at h3c
  set ΔQ := (Finset.univ.filter (fun x : Fin p → ZMod N => x ∈ Δ ∧ x ∈ periodicBox Q)).card
  have hΔQ_pos : 0 < ΔQ := Finset.card_pos.mpr
    ⟨0, Finset.mem_filter.mpr ⟨Finset.mem_univ _, Δ.zero_mem, zero_mem_periodicBox Q⟩⟩
  rw [card_quotient_eq_card_pontryaginAnnihilator hN Δ]
  have hmul : Nat.card (pontryaginAnnihilator Δ) * ΔQ ≤
      (24 ^ p * ((periodicBox (p := p) (N := N) Q).image (QuotientAddGroup.mk' Δ)).card) * ΔQ := by
    calc Nat.card (pontryaginAnnihilator Δ) * ΔQ
        ≤ 24 ^ p * Q ^ p := h3c
      _ ≤ 24 ^ p * (((periodicBox (p := p) (N := N) Q).image (QuotientAddGroup.mk' Δ)).card * ΔQ) :=
          Nat.mul_le_mul_left _ h3a
      _ = (24 ^ p * ((periodicBox (p := p) (N := N) Q).image (QuotientAddGroup.mk' Δ)).card) * ΔQ := by
          ring
  exact Nat.le_of_mul_le_mul_right hmul hΔQ_pos

/-- Raw bounded-doubling periodic box sequence `B(QSeq m)` on `MixedSubquotSeq.fullSeq p D.NSeq`. -/
noncomputable def periodicBoxRaw (D : BoxWireScaleData) (p : ℕ) (QSeq : ℕ → ℕ) :
    D.ApproxRaw (MixedSubquotSeq.fullSeq p D.NSeq) where
  sets m := by
    classical
    have : NeZero (D.NSeq m) := ⟨(D.hN_pos m).ne'⟩
    exact (periodicBox (p := p) (N := D.NSeq m) (QSeq m)).image
      (MixedSubquotSeq.fullSeqEquiv p D.NSeq m)
  zero_mem m := by
    classical
    have : NeZero (D.NSeq m) := ⟨(D.hN_pos m).ne'⟩
    exact Finset.mem_image.mpr ⟨0, zero_mem_periodicBox (QSeq m), map_zero _⟩
  symm m x hx := by
    classical
    have : NeZero (D.NSeq m) := ⟨(D.hN_pos m).ne'⟩
    rcases Finset.mem_image.mp hx with ⟨v, hv, rfl⟩
    exact Finset.mem_image.mpr ⟨-v, neg_mem_periodicBox hv, map_neg _ v⟩
  doubling := by
    refine ⟨fun _ => 5 ^ p, D.isSmall_const (5 ^ p), Filter.Eventually.of_forall fun m => ?_⟩
    classical
    have : NeZero (D.NSeq m) := ⟨(D.hN_pos m).ne'⟩
    have hdoub := coversBy_image_hom (MixedSubquotSeq.fullSeqEquiv p D.NSeq m).toAddMonoidHom
      (periodicBox_doubling (p := p) (N := D.NSeq m) (u := QSeq m))
    rwa [finsetAdd_image_hom] at hdoub

/-- **Separated-Kernel Wire Pushforward Hot Corollary:**
In `D.toWireOrderSystem` (for ANY `BoxWireScaleData` `D`, fixed dimension `p`, and box scales
`QSeq, LSeq` with `QSeq m * LSeq m = D.NSeq m` and eventually `16 ≤ QSeq m`, `16 ≤ LSeq m`):
for ANY subgroup sequence `ΔSeq : ∀ m, AddSubgroup (Fin p → ZMod (D.NSeq m))` whose Pontryagin
annihilator `pontryaginAnnihilator (ΔSeq m)` is eventually `LSeq m`-separated, the pushforward
of the periodic box state `[B(QSeq m)]` along the quotient `G → G / Δ` equals `W.hot (G / Δ)`. -/
theorem dual_box_separated_pushforward_hot
    (D : BoxWireScaleData) (p : ℕ) (QSeq LSeq : ℕ → ℕ)
    (hQL : ∀ m, QSeq m * LSeq m = D.NSeq m)
    (hQ_ev : ∀ᶠ m in D.U, 16 ≤ QSeq m)
    (hL_ev : ∀ᶠ m in D.U, 16 ≤ LSeq m)
    (ΔSeq : ∀ m, AddSubgroup (Fin p → ZMod (D.NSeq m)))
    (hsep_ev : ∀ᶠ m in D.U,
      ∀ h ∈ pontryaginAnnihilator (ΔSeq m), h ≠ 0 → LSeq m < torusDist h 0) :
    let W := D.toWireOrderSystem
    let real := D.toFiniteWireSeqRealization
    let G_seq := MixedSubquotSeq.fullSeq p D.NSeq
    let GmodΔ_seq := G_seq.quotSeq ΔSeq (fun _ => bot_le) (fun _ => le_top)
    let G_out := Quotient.out (Quotient.mk D.objSetoid G_seq)
    let S : W.State (real.realObj G_seq) :=
      Quotient.mk (D.stateSetoid G_out)
        ((periodicBoxRaw D p QSeq).imageHom (D.castHomAt G_seq G_out))
    let q := real.realHom (G_seq.quotMk ΔSeq (fun _ => bot_le) (fun _ => le_top))
    W.pushforward q S = W.hot (real.realObj GmodΔ_seq) := by
  classical
  intro W real G_seq GmodΔ_seq G_out S q
  let S_raw := periodicBoxRaw D p QSeq
  apply W.eq_of_le_of_size_eq (W.le_hot _)
  have hle_top : W.size (W.pushforward q S) ≤ W.size (W.hot (real.realObj GmodΔ_seq)) :=
    W.size_mono (W.le_hot _)
  refine le_antisymm hle_top ?_
  let Q_out := Quotient.out (Quotient.mk D.objSetoid GmodΔ_seq)
  rcases @Quotient.exact _ D.objSetoid _ _
    (Quotient.out_eq (Quotient.mk D.objSetoid G_seq)) with ⟨mG, hmG⟩
  rcases @Quotient.exact _ D.objSetoid _ _
    (Quotient.out_eq (Quotient.mk D.objSetoid GmodΔ_seq)) with ⟨mQ, hmQ⟩
  -- Unfold `W.size (W.pushforward q S)` and `W.size (W.hot _)` as ultrafilter limits of normalized logs
  let pushRaw : D.ApproxRaw Q_out :=
    (S_raw.imageHom (D.castHomAt G_seq G_out)).imageHom
      (fun m => (D.castHomAt GmodΔ_seq Q_out m).comp
        ((G_seq.quotMk ΔSeq (fun _ => bot_le) (fun _ => le_top) m).comp
          (D.castHomAt G_out G_seq m)))
  have hlim_push : Filter.Tendsto
      (fun m => Real.log ((pushRaw.sets m).card : ℝ) / Real.log (D.kSeq m))
      D.U (nhds (W.size (W.pushforward q S))) :=
    D.setSize_tendsto Q_out pushRaw.sets (BoxWireScaleData.ApproxRaw.nonempty pushRaw)
  have hlim_hot : Filter.Tendsto
      (fun m => Real.log (((D.hotRaw Q_out).sets m).card : ℝ) / Real.log (D.kSeq m))
      D.U (nhds (W.size (W.hot (real.realObj GmodΔ_seq)))) :=
    D.setSize_tendsto Q_out (D.hotRaw Q_out).sets (BoxWireScaleData.ApproxRaw.nonempty _)
  have hlim_err : Filter.Tendsto
      (fun m => Real.log ((24 ^ p : ℕ) : ℝ) / Real.log (D.kSeq m))
      D.U (nhds 0) :=
    tendsto_const_nhds.div_atTop D.hr_tendsto
  have hlim_sub : Filter.Tendsto
      (fun m => Real.log (((D.hotRaw Q_out).sets m).card : ℝ) / Real.log (D.kSeq m) -
        Real.log ((24 ^ p : ℕ) : ℝ) / Real.log (D.kSeq m))
      D.U (nhds (W.size (W.hot (real.realObj GmodΔ_seq)) - 0)) :=
    hlim_hot.sub hlim_err
  rw [sub_zero] at hlim_sub
  refine le_of_tendsto_of_tendsto hlim_sub hlim_push ?_
  filter_upwards [D.hU_atTop (Filter.Ici_mem_atTop (max mG mQ)),
    D.hr_tendsto (Filter.Ioi_mem_atTop 0), hQ_ev, hL_ev, hsep_ev] with m hm hrpos hQm hLm hsepm
  have : NeZero (D.NSeq m) := ⟨(D.hN_pos m).ne'⟩
  have hmG' : mG ≤ m := (le_max_left _ _).trans hm
  have hmQ' : mQ ≤ m := (le_max_right _ _).trans hm
  -- Bijection between `Q_out.carrier m` and `(Fin p → ZMod (D.NSeq m)) ⧸ ΔSeq m`
  let φ_quot : ((Fin p → ZMod (D.NSeq m)) ⧸ ΔSeq m) →+ GmodΔ_seq.carrier m :=
    QuotientAddGroup.lift (ΔSeq m)
      ((G_seq.quotMk ΔSeq (fun _ => bot_le) (fun _ => le_top) m).comp
        (MixedSubquotSeq.fullSeqEquiv p D.NSeq m).toAddMonoidHom)
      (fun x hx => by
        change QuotientAddGroup.mk' ((ΔSeq m).addSubgroupOf ⊤) ⟨x, trivial⟩ = 0
        exact (QuotientAddGroup.eq_zero_iff _).mpr hx)
  have hφ_bij : Function.Bijective φ_quot := by
    constructor
    · intro z₁ z₂ hEq
      induction z₁ using QuotientAddGroup.induction_on with | H x₁ =>
      induction z₂ using QuotientAddGroup.induction_on with | H x₂ =>
      change QuotientAddGroup.mk (s := (ΔSeq m).addSubgroupOf ⊤) (⟨x₁, trivial⟩ : (⊤ : AddSubgroup _)) =
        QuotientAddGroup.mk (s := (ΔSeq m).addSubgroupOf ⊤) (⟨x₂, trivial⟩ : (⊤ : AddSubgroup _)) at hEq
      have hmem : -(⟨x₁, trivial⟩ : (⊤ : AddSubgroup _)) + ⟨x₂, trivial⟩ ∈ (ΔSeq m).addSubgroupOf ⊤ :=
        (QuotientAddGroup.eq).mp hEq
      exact (QuotientAddGroup.eq).mpr hmem
    · intro y
      induction y using QuotientAddGroup.induction_on with | H v =>
      exact ⟨QuotientAddGroup.mk v.1, rfl⟩
  let ψ : ((Fin p → ZMod (D.NSeq m)) ⧸ ΔSeq m) →+ Q_out.carrier m :=
    (D.castHomAt GmodΔ_seq Q_out m).comp φ_quot
  have hψ_bij : Function.Bijective ψ :=
    (D.castHomAt_bijective_of_eq (hmQ m hmQ').symm).comp hφ_bij
  -- Relate `((D.hotRaw Q_out).sets m).card` to `Nat.card ((Fin p → ZMod (D.NSeq m)) ⧸ ΔSeq m)`
  have hhot_card : ((D.hotRaw Q_out).sets m).card =
      Nat.card ((Fin p → ZMod (D.NSeq m)) ⧸ ΔSeq m) := by
    change (Finset.univ : Finset (Q_out.carrier m)).card = _
    rw [Finset.card_univ, Nat.card_eq_fintype_card]
    exact (Fintype.card_of_bijective hψ_bij).symm
  -- Relate `(pushRaw.sets m).card` to `((periodicBox (QSeq m)).image (mk' (ΔSeq m))).card`
  have hpush_eq : pushRaw.sets m =
      ((periodicBox (p := p) (N := D.NSeq m) (QSeq m)).image (QuotientAddGroup.mk' (ΔSeq m))).image ψ := by
    have hcancel : ∀ g : G_seq.carrier m,
        D.castHomAt G_out G_seq m (D.castHomAt G_seq G_out m g) = g := by
      have hc := D.castHomAt_comp_of_eq (hmG m hmG').symm (hmG m hmG')
      rw [D.castHomAt_self] at hc
      exact fun g => DFunLike.congr_fun hc g
    ext y
    dsimp only [pushRaw, BoxWireScaleData.ApproxRaw.imageHom, S_raw, periodicBoxRaw]
    simp only [Finset.mem_image]
    constructor
    · rintro ⟨_, ⟨_, ⟨b, hb, rfl⟩, rfl⟩, rfl⟩
      refine ⟨QuotientAddGroup.mk' (ΔSeq m) b, ⟨b, hb, rfl⟩, ?_⟩
      change D.castHomAt GmodΔ_seq Q_out m (φ_quot (QuotientAddGroup.mk b)) =
        D.castHomAt GmodΔ_seq Q_out m
          (G_seq.quotMk ΔSeq (fun _ => bot_le) (fun _ => le_top) m
            (D.castHomAt G_out G_seq m (D.castHomAt G_seq G_out m
              (MixedSubquotSeq.fullSeqEquiv p D.NSeq m b))))
      rw [hcancel]; rfl
    · rintro ⟨_, ⟨b, hb, rfl⟩, rfl⟩
      refine ⟨D.castHomAt G_seq G_out m (MixedSubquotSeq.fullSeqEquiv p D.NSeq m b),
        ⟨MixedSubquotSeq.fullSeqEquiv p D.NSeq m b, ⟨b, hb, rfl⟩, rfl⟩, ?_⟩
      change D.castHomAt GmodΔ_seq Q_out m
        (G_seq.quotMk ΔSeq (fun _ => bot_le) (fun _ => le_top) m
          (D.castHomAt G_out G_seq m (D.castHomAt G_seq G_out m
            (MixedSubquotSeq.fullSeqEquiv p D.NSeq m b)))) =
        D.castHomAt GmodΔ_seq Q_out m (φ_quot (QuotientAddGroup.mk b))
      rw [hcancel]; rfl
  have hpush_card : (pushRaw.sets m).card =
      ((periodicBox (p := p) (N := D.NSeq m) (QSeq m)).image (QuotientAddGroup.mk' (ΔSeq m))).card := by
    rw [hpush_eq, Finset.card_image_of_injective _ hψ_bij.1]
  have hcov_nat := dual_box_separated_quotient_card_le hQm hLm (hQL m) (ΔSeq m) hsepm
  dsimp only at hcov_nat
  rw [← hhot_card, ← hpush_card] at hcov_nat
  have hhot_pos : (0 : ℝ) < (((D.hotRaw Q_out).sets m).card : ℝ) :=
    Nat.cast_pos.mpr (Finset.card_pos.mpr ⟨0, BoxWireScaleData.ApproxRaw.zero_mem _ m⟩)
  have hpush_pos : (0 : ℝ) < ((pushRaw.sets m).card : ℝ) :=
    Nat.cast_pos.mpr (Finset.card_pos.mpr ⟨0, BoxWireScaleData.ApproxRaw.zero_mem _ m⟩)
  have h24_pos : (0 : ℝ) < ((24 ^ p : ℕ) : ℝ) := by positivity
  have hcovR : (((D.hotRaw Q_out).sets m).card : ℝ) ≤
      ((24 ^ p : ℕ) : ℝ) * ((pushRaw.sets m).card : ℝ) := by
    exact_mod_cast hcov_nat
  have hlog := Real.log_le_log hhot_pos hcovR
  rw [Real.log_mul h24_pos.ne' hpush_pos.ne'] at hlog
  have hsub_le : Real.log (((D.hotRaw Q_out).sets m).card : ℝ) - Real.log ((24 ^ p : ℕ) : ℝ) ≤
      Real.log ((pushRaw.sets m).card : ℝ) := by linarith
  rw [← sub_div]
  exact div_le_div_of_nonneg_right hsub_le hrpos.le

end BoxWirePart3

end

end IntegralMTBrauer
