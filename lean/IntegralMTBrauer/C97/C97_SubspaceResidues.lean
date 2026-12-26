-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import IntegralMTBrauer.Defs.C97Interfaces
public import IntegralMTBrauer.C97.C97_FiniteWireRealization
public import IntegralMTBrauer.C97.C97_MixedLatticeOps

import Mathlib.Tactic

namespace IntegralMTBrauer

@[expose] public section

/-! ### Rational-Subspace Coordinate-Residue Calculus (`v1` 1485--1496, `M` pp. 69--72)

1. **Part 1 — Commuting-Square / Intersection Nested Restriction Equality:**
   - `restrict_commuting_square_eq`: in ANY `WireOrderSystem W`, any commuting square of
     injections `i ∘ u = j ∘ v` gives `W.restrict u (W.restrict i Z) = W.restrict v (W.restrict j Z)`
     purely from `W.arrow_restrict_iff` and `W.le_antisymm` (no associativity or `prodHom` needed).
   - `real_nested_restrict_inf_eq`: specialization to `FiniteWireSeqRealization` for any two
     intermediate subgroups `H, K` of `G` with `D := H ⊓ K`.
2. **Part 2 — One-Binary-Measurement Direct Subspace & Quotient Residues + Two-Step Cusp Chain:**
   - `subspace_quotient_residue_losses_le` & `subspace_quotient_residues_of_one_binary_bound`:
     finite-error loss bounds and exact residue identities `W.restrict i X = U ∧ W.pushforward q X = V`
     from one binary subspace bound and additive size (zero auxiliary flag, zero join, zero valuation).
   - `real_subspace_quotient_residues_of_one_binary_bound`: realized specialization with
     `h_H = W.logCard (H / (H ⊓ K))` derived directly from conservation and the hot bound.
   - `real_cusp_chain_residues_of_one_ambient_binary`: two-step cusp chain `H₀ ⊆ H₁ ⊆ A` deriving
     `R₁ X = U ∧ Q₀₁ (R₁ X) = V` from ONE ambient binary link `π X ≤ X₂` and two mixed sizes.
3. **Part 3 — Intersection-Subgroup Auxiliary-Flag Coordinate Residues (Zero Mixed Sum):**
   - `coordinate_residues_of_intersection_no_sum`: on a common `FiniteWireSeqRealization` with
     `D = H ⊓ K`, derives `Q T = Q X ∧ R M = R X ∧ Q M = Q Y` from dyadic valuation, dyadic
     coordinate quotient, and upper calibration with zero mixed-sum hypothesis.
4. **Part 4 — Single-Sum & Pure-Wire Coordinate Residues:**
   - `coordinate_residues_of_single_sum_dyadic_valuation`: from ONE sum join `U = wireJoin W X Y`,
     `q ∘ σ = [q, q]`, aggregate `[m, j]` contraction, dyadic valuation, and `R U = R Y`, derives
     simultaneously `U = T ∧ R M = R X ∧ Q M = Q Y ∧ R T = R Y ∧ Q T = Q X`.
   - `coordinate_residues_of_lattice_without_valuation`: pure order-and-arrow derivation of
     `R M = R X ∧ Q J = Q X` from `[i, id]` with first inclusion arrow and `q ∘ σ = [q, q]`
     with ZERO valuation identity.
5. **Part 5 — Concrete Saturated-Sublattice Split Exact Sequence Mod `N` & Cross-Modulus Binary-to-Mixed Square:**
   - `splitLatInclMod`, `splitLatProjMod`, `split_lattice_mod_exact`: for any unimodular
     `M, M_inv : Matrix (Fin n) (Fin n) ℤ` (`M * M_inv = 1`, `M_inv * M = 1`) and `d ≤ n`, proves
     injectivity of the first-`d`-columns inclusion, surjectivity of the last-`(n-d)`-rows-of-`M⁻¹`
     projection, exactness `ker q_mod = range i_mod` for EVERY modulus `N`, and same-modulus
     scalar commutation.
   - `zmodMulEll`, `piZModMulEll`, `split_lattice_cross_modulus_square`: for `0 < P` and `0 < ℓ`,
     constructs the exact cross-modulus embedding `ZMod P ↪ ZMod (P * ℓ)` (`[w] ↦ [ℓ * w]`),
     proves injectivity, proves the binary-to-mixed commuting square
     `splitLatInclMod (P * ℓ) M ∘ piZModMulEll d = piZModMulEll n ∘ splitLatInclMod P M`, and
     proves exact subgroup intersection
     `range (piZModMulEll n ∘ splitLatInclMod P M) = range (splitLatInclMod (P * ℓ) M) ⊓ range (piZModMulEll n)`. -/

/-! #### Part 1: Commuting-Square & Intersection Nested Restriction Equality -/

section CommutingSquareRestrictPart1

/-- **Pure-Wire Commuting-Square Nested Restriction Equality:**
In ANY `WireOrderSystem W`, if `u : D ↪ H`, `i : H ↪ A`, `v : D ↪ K`, `j : K ↪ A` are injective
and satisfy `W.compHom i u = W.compHom j v`, then for every `Z : W.State A`,
`W.restrict u (W.restrict i Z) = W.restrict v (W.restrict j Z)`. -/
theorem restrict_commuting_square_eq
    (W : WireOrderSystem) {D H K A : W.Obj}
    (u : W.Hom D H) (i : W.Hom H A) (v : W.Hom D K) (j : W.Hom K A)
    (hu : W.IsInj u) (hi : W.IsInj i) (hv : W.IsInj v) (hj : W.IsInj j)
    (hcomm : W.compHom i u = W.compHom j v)
    (Z : W.State A) :
    W.restrict u (W.restrict i Z) = W.restrict v (W.restrict j Z) := by
  have hiff_L : ∀ V : W.State D,
      W.le V (W.restrict u (W.restrict i Z)) ↔ W.Arrow (W.compHom i u) V Z := fun V => by
    constructor
    · intro hle
      have h1 : W.Arrow (W.idHom D) V (W.restrict u (W.restrict i Z)) := W.arrow_of_le hle
      rw [W.arrow_restrict_iff u hu, W.compHom_id] at h1
      exact (W.arrow_restrict_iff i hi u V Z).mp h1
    · intro harr
      have h1 : W.Arrow u V (W.restrict i Z) := (W.arrow_restrict_iff i hi u V Z).mpr harr
      have h2 : W.Arrow (W.idHom D) V (W.restrict u (W.restrict i Z)) := by
        rw [W.arrow_restrict_iff u hu, W.compHom_id]
        exact h1
      exact W.le_of_arrow_id h2
  have hiff_R : ∀ V : W.State D,
      W.le V (W.restrict v (W.restrict j Z)) ↔ W.Arrow (W.compHom j v) V Z := fun V => by
    constructor
    · intro hle
      have h1 : W.Arrow (W.idHom D) V (W.restrict v (W.restrict j Z)) := W.arrow_of_le hle
      rw [W.arrow_restrict_iff v hv, W.compHom_id] at h1
      exact (W.arrow_restrict_iff j hj v V Z).mp h1
    · intro harr
      have h1 : W.Arrow v V (W.restrict j Z) := (W.arrow_restrict_iff j hj v V Z).mpr harr
      have h2 : W.Arrow (W.idHom D) V (W.restrict v (W.restrict j Z)) := by
        rw [W.arrow_restrict_iff v hv, W.compHom_id]
        exact h1
      exact W.le_of_arrow_id h2
  have hle1 : W.le (W.restrict u (W.restrict i Z)) (W.restrict v (W.restrict j Z)) := by
    rw [hiff_R, ← hcomm, ← hiff_L]
    exact W.le_refl _
  have hle2 : W.le (W.restrict v (W.restrict j Z)) (W.restrict u (W.restrict i Z)) := by
    rw [hiff_L, hcomm, ← hiff_R]
    exact W.le_refl _
  exact W.le_antisymm hle1 hle2

/-- **Realized Nested Restriction Equality on Subgroup Intersections (`D = H ⊓ K`):**
For ANY `FiniteWireSeqRealization W kSeq NSeq`, any `MixedSubquotSeq G`, and any two intermediate
subgroup sequences `H, K` (`G.botSub ≤ H, K ≤ G.topSub`), restricting `Z` first to `H` then to
`D := H ⊓ K` equals restricting `Z` first to `K` then to `D`. -/
theorem real_nested_restrict_inf_eq
    {W : WireOrderSystem} {kSeq : ℕ → ℝ} {NSeq : ℕ → ℕ}
    (real : FiniteWireSeqRealization W kSeq NSeq)
    (G : MixedSubquotSeq NSeq)
    (H K : ∀ m, AddSubgroup (Fin G.rank → ZMod (NSeq m)))
    (hbotH : ∀ m, G.botSub m ≤ H m) (htopH : ∀ m, H m ≤ G.topSub m)
    (hbotK : ∀ m, G.botSub m ≤ K m) (htopK : ∀ m, K m ≤ G.topSub m)
    (Z : W.State (real.realObj G)) :
    let D : ∀ m, AddSubgroup (Fin G.rank → ZMod (NSeq m)) := fun m => H m ⊓ K m
    let hbotD : ∀ m, G.botSub m ≤ D m := fun m => le_inf (hbotH m) (hbotK m)
    let H_seq := G.subSeq H hbotH htopH
    let K_seq := G.subSeq K hbotK htopK
    let u := real.realHom (H_seq.subIncl D hbotD (fun _ => inf_le_left))
    let i := real.realHom (G.subIncl H hbotH htopH)
    let v := real.realHom (K_seq.subIncl D hbotD (fun _ => inf_le_right))
    let j := real.realHom (G.subIncl K hbotK htopK)
    W.restrict u (W.restrict i Z) = W.restrict v (W.restrict j Z) := by
  intro D hbotD H_seq K_seq u i v j
  have hu : W.IsInj u :=
    real.realHom_inj _ ⟨0, fun m _ => H_seq.subIncl_injective D hbotD (fun _ => inf_le_left) m⟩
  have hi : W.IsInj i :=
    real.realHom_inj _ ⟨0, fun m _ => G.subIncl_injective H hbotH htopH m⟩
  have hv : W.IsInj v :=
    real.realHom_inj _ ⟨0, fun m _ => K_seq.subIncl_injective D hbotD (fun _ => inf_le_right) m⟩
  have hj : W.IsInj j :=
    real.realHom_inj _ ⟨0, fun m _ => G.subIncl_injective K hbotK htopK m⟩
  have hcomm : W.compHom i u = W.compHom j v := by
    dsimp only [u, i, v, j]
    rw [← real.realHom_comp, ← real.realHom_comp]
    refine real.realHom_eventual_eq _ _ ⟨0, fun m _ => ?_⟩
    apply AddMonoidHom.ext
    intro z
    induction z using QuotientAddGroup.induction_on with | H x =>
    rfl
  exact restrict_commuting_square_eq W u i v j hu hi hv hj hcomm Z

end CommutingSquareRestrictPart1

/-! #### Part 2: One-Binary-Measurement Direct Subspace & Quotient Residues + Two-Step Cusp Chain -/

section OneBinaryResiduePart2

/-- **Finite-Error One-Binary-Measurement Residue Loss Bounds:**
From `W.Arrow i U X`, `W.Arrow q X V`, exact conservation `s(X) = s(R X) + s(Q X)`, a commuting
square `(u, i) = (v, j)`, and `s(R X) ≤ s(R_u (R X)) + h_H`, bounds BOTH nonnegative losses
`s(R X) - s(U)` and `s(V) - s(Q X)` directly by the single binary measurement `s(R_v (R_j X))`. -/
theorem subspace_quotient_residue_losses_le
    (W : WireOrderSystem) {D H K A B : W.Obj}
    (i : W.Hom H A) (q : W.Hom A B)
    (u : W.Hom D H) (v : W.Hom D K) (j : W.Hom K A)
    (hi : W.IsInj i) (hq : W.IsSurj q)
    (hu : W.IsInj u) (hv : W.IsInj v) (hj : W.IsInj j)
    (hcomm : W.compHom i u = W.compHom j v)
    (X : W.State A) (U : W.State H) (V : W.State B) (h_H : ℝ)
    (hcons : W.size X = W.size (W.restrict i X) + W.size (W.pushforward q X))
    (hH_bound : W.size (W.restrict i X) ≤ W.size (W.restrict u (W.restrict i X)) + h_H)
    (harrow_i : W.Arrow i U X)
    (harrow_q : W.Arrow q X V) :
    W.le U (W.restrict i X) ∧
    W.le (W.pushforward q X) V ∧
    (0 ≤ W.size (W.restrict i X) - W.size U ∧
      W.size (W.restrict i X) - W.size U ≤ W.size (W.restrict v (W.restrict j X)) + h_H - W.size U) ∧
    (0 ≤ W.size V - W.size (W.pushforward q X) ∧
      W.size V - W.size (W.pushforward q X) =
        (W.size (W.restrict i X) - W.size U) + (W.size U + W.size V - W.size X) ∧
      W.size V - W.size (W.pushforward q X) ≤
        (W.size (W.restrict v (W.restrict j X)) + h_H - W.size U) +
          (W.size U + W.size V - W.size X)) := by
  have hU_le : W.le U (W.restrict i X) := by
    have h1 : W.Arrow (W.idHom H) U (W.restrict i X) := by
      rw [W.arrow_restrict_iff i hi, W.compHom_id]
      exact harrow_i
    exact W.le_of_arrow_id h1
  have hQ_le : W.le (W.pushforward q X) V :=
    (W.arrow_iff_pushforward_le q hq X V).mp harrow_q
  have hsq : W.restrict u (W.restrict i X) = W.restrict v (W.restrict j X) :=
    restrict_commuting_square_eq W u i v j hu hi hv hj hcomm X
  have hU_sz : W.size U ≤ W.size (W.restrict i X) := W.size_mono hU_le
  have hQ_sz : W.size (W.pushforward q X) ≤ W.size V := W.size_mono hQ_le
  rw [hsq] at hH_bound
  exact ⟨hU_le, hQ_le, ⟨by linarith, by linarith⟩, ⟨by linarith, by linarith, by linarith⟩⟩

/-- **Exact One-Binary-Measurement Subspace & Quotient Residues (Zero Auxiliary Flag, Zero Join,
Zero Valuation):**
When the single binary bound `s(R_v (R_j X)) + h_H ≤ s(U)` and additive size `s(U) + s(V) ≤ s(X)`
hold, strictness gives BOTH `W.restrict i X = U` and `W.pushforward q X = V`. -/
theorem subspace_quotient_residues_of_one_binary_bound
    (W : WireOrderSystem) {D H K A B : W.Obj}
    (i : W.Hom H A) (q : W.Hom A B)
    (u : W.Hom D H) (v : W.Hom D K) (j : W.Hom K A)
    (hi : W.IsInj i) (hq : W.IsSurj q)
    (hu : W.IsInj u) (hv : W.IsInj v) (hj : W.IsInj j)
    (hcomm : W.compHom i u = W.compHom j v)
    (X : W.State A) (U : W.State H) (V : W.State B) (h_H : ℝ)
    (hcons : W.size X = W.size (W.restrict i X) + W.size (W.pushforward q X))
    (hH_bound : W.size (W.restrict i X) ≤ W.size (W.restrict u (W.restrict i X)) + h_H)
    (harrow_i : W.Arrow i U X)
    (harrow_q : W.Arrow q X V)
    (hbin_bound : W.size (W.restrict v (W.restrict j X)) + h_H ≤ W.size U)
    (hadd_size : W.size U + W.size V ≤ W.size X) :
    W.restrict i X = U ∧ W.pushforward q X = V := by
  have hloss := subspace_quotient_residue_losses_le W i q u v j hi hq hu hv hj hcomm
    X U V h_H hcons hH_bound harrow_i harrow_q
  have hR_sz : W.size U = W.size (W.restrict i X) := by linarith [hloss.2.2.1.1, hloss.2.2.1.2]
  have hQ_sz : W.size (W.pushforward q X) = W.size V := by
    linarith [hloss.2.2.2.1, hloss.2.2.2.2.2]
  exact ⟨(W.eq_of_le_of_size_eq hloss.1 hR_sz).symm, W.eq_of_le_of_size_eq hloss.2.1 hQ_sz⟩

/-- **Realized One-Binary-Measurement Direct Subspace & Quotient Residues:**
Specializes `subspace_quotient_residues_of_one_binary_bound` to any `FiniteWireSeqRealization`,
deriving exact conservation, the hot quotient bound `h_H = W.logCard (H / (H ⊓ K))`, nested
intersection restriction equality, and `s(R_v (π X)) ≤ s(R_v X₂)` from ONE binary link
`W.le (π X) X₂`! -/
theorem real_subspace_quotient_residues_of_one_binary_bound
    {W : WireOrderSystem} {kSeq : ℕ → ℝ} {NSeq : ℕ → ℕ}
    (real : FiniteWireSeqRealization W kSeq NSeq)
    (G : MixedSubquotSeq NSeq)
    (H K : ∀ m, AddSubgroup (Fin G.rank → ZMod (NSeq m)))
    (hbotH : ∀ m, G.botSub m ≤ H m) (htopH : ∀ m, H m ≤ G.topSub m)
    (hbotK : ∀ m, G.botSub m ≤ K m) (htopK : ∀ m, K m ≤ G.topSub m)
    (X : W.State (real.realObj G))
    (U : W.State (real.realObj (G.subSeq H hbotH htopH)))
    (V : W.State (real.realObj (G.quotSeq H hbotH htopH)))
    (X₂ : W.State (real.realObj (G.subSeq K hbotK htopK)))
    (harrow_i : W.Arrow (real.realHom (G.subIncl H hbotH htopH)) U X)
    (harrow_q : W.Arrow (real.realHom (G.quotMk H hbotH htopH)) X V)
    (hπ_le : W.le (W.restrict (real.realHom (G.subIncl K hbotK htopK)) X) X₂)
    (hbin_bound :
      W.size (W.restrict
        (real.realHom ((G.subSeq K hbotK htopK).subIncl (fun m => H m ⊓ K m)
          (fun m => le_inf (hbotH m) (hbotK m)) (fun _ => inf_le_right))) X₂) +
        W.logCard (real.realObj ((G.subSeq H hbotH htopH).quotSeq (fun m => H m ⊓ K m)
          (fun m => le_inf (hbotH m) (hbotK m)) (fun _ => inf_le_left))) ≤ W.size U)
    (hadd_size : W.size U + W.size V ≤ W.size X) :
    W.restrict (real.realHom (G.subIncl H hbotH htopH)) X = U ∧
    W.pushforward (real.realHom (G.quotMk H hbotH htopH)) X = V := by
  let D : ∀ m, AddSubgroup (Fin G.rank → ZMod (NSeq m)) := fun m => H m ⊓ K m
  let hbotD : ∀ m, G.botSub m ≤ D m := fun m => le_inf (hbotH m) (hbotK m)
  let H_seq := G.subSeq H hbotH htopH
  let K_seq := G.subSeq K hbotK htopK
  let i := real.realHom (G.subIncl H hbotH htopH)
  let q := real.realHom (G.quotMk H hbotH htopH)
  let j := real.realHom (G.subIncl K hbotK htopK)
  let u := real.realHom (H_seq.subIncl D hbotD (fun _ => inf_le_left))
  let q_D := real.realHom (H_seq.quotMk D hbotD (fun _ => inf_le_left))
  let v := real.realHom (K_seq.subIncl D hbotD (fun _ => inf_le_right))
  have hi : W.IsInj i := real.realHom_inj _ ⟨0, fun m _ => G.subIncl_injective H hbotH htopH m⟩
  have hq : W.IsSurj q := real.realHom_surj _ ⟨0, fun m _ => G.quotMk_surjective H hbotH htopH m⟩
  have hu : W.IsInj u :=
    real.realHom_inj _ ⟨0, fun m _ => H_seq.subIncl_injective D hbotD (fun _ => inf_le_left) m⟩
  have hqD : W.IsSurj q_D :=
    real.realHom_surj _ ⟨0, fun m _ => H_seq.quotMk_surjective D hbotD (fun _ => inf_le_left) m⟩
  have hv : W.IsInj v :=
    real.realHom_inj _ ⟨0, fun m _ => K_seq.subIncl_injective D hbotD (fun _ => inf_le_right) m⟩
  have hj : W.IsInj j := real.realHom_inj _ ⟨0, fun m _ => G.subIncl_injective K hbotK htopK m⟩
  have hcomm : W.compHom i u = W.compHom j v := by
    dsimp only [i, u, j, v]
    rw [← real.realHom_comp, ← real.realHom_comp]
    refine real.realHom_eventual_eq _ _ ⟨0, fun m _ => ?_⟩
    apply AddMonoidHom.ext; intro z
    induction z using QuotientAddGroup.induction_on with | H x => rfl
  have hcons : W.size X = W.size (W.restrict i X) + W.size (W.pushforward q X) := by
    have h1 := W.size_conservation q hq X
    have h2 : W.size (W.restrict i X) = W.size (W.kerState q X) :=
      real_restrict_size_eq_of_eventual_eq_sub real (G.quotMk H hbotH htopH)
        ⟨0, fun m _ => G.quotMk_surjective H hbotH htopH m⟩ H hbotH htopH
        ⟨0, fun m _ => G.kerSub_quotMk H hbotH htopH m⟩ X
    linarith
  have hH_bound : W.size (W.restrict i X) ≤ W.size (W.restrict u (W.restrict i X)) +
      W.logCard (real.realObj (H_seq.quotSeq D hbotD (fun _ => inf_le_left))) := by
    have h1 := W.size_conservation q_D hqD (W.restrict i X)
    have h2 : W.size (W.restrict u (W.restrict i X)) = W.size (W.kerState q_D (W.restrict i X)) :=
      real_restrict_size_eq_of_eventual_eq_sub real (H_seq.quotMk D hbotD (fun _ => inf_le_left))
        ⟨0, fun m _ => H_seq.quotMk_surjective D hbotD (fun _ => inf_le_left) m⟩ D hbotD
        (fun _ => inf_le_left)
        ⟨0, fun m _ => H_seq.kerSub_quotMk D hbotD (fun _ => inf_le_left) m⟩ (W.restrict i X)
    have hhot : W.size (W.pushforward q_D (W.restrict i X)) ≤
        W.logCard (real.realObj (H_seq.quotSeq D hbotD (fun _ => inf_le_left))) := by
      rw [← W.size_hot]
      exact W.size_mono (W.le_hot _)
    linarith
  have hv_mono : W.size (W.restrict v (W.restrict j X)) ≤ W.size (W.restrict v X₂) := by
    have hm := (real_subgroup_restrict_monotone_and_size_contract real K_seq D hbotD
      (fun _ => inf_le_right) (W.restrict j X) X₂ hπ_le).1
    exact W.size_mono hm
  change W.size (W.restrict v X₂) +
      W.logCard (real.realObj (H_seq.quotSeq D hbotD (fun _ => inf_le_left))) ≤ W.size U at hbin_bound
  exact subspace_quotient_residues_of_one_binary_bound W i q u v j hi hq hu hv hj hcomm
    X U V (W.logCard (real.realObj (H_seq.quotSeq D hbotD (fun _ => inf_le_left))))
    hcons hH_bound harrow_i harrow_q (le_trans (add_le_add hv_mono le_rfl) hbin_bound) hadd_size

/-- **Two-Step Cusp Chain Residues from ONE Ambient Binary Link & Two Mixed Sizes:**
For `G.botSub ≤ H₀ ≤ H₁ ≤ G.topSub` and binary subgroup `K` (`D₀ = H₀ ⊓ K`, `D₁ = H₁ ⊓ K`),
given ambient state `X`, subspace state `U` on `H₁`, quotient state `V` on `H₁ / H₀`, and ONE
ambient binary bound `π X ≤ X₂` together with `W.Arrow i₁ U X`, `W.Arrow q₀₁ U V`, `B₁ ≤ s(U)`,
and `B₀ + s(V) ≤ s(U)` (where `B_k = c_k(X₂) + logCard(H_k / D_k)`), proves BOTH
`R₁ X = U` and `Q₀₁ (R₁ X) = V` (no binary comparison on `U`, no `H₀` assignment, and no ambient
size of `X` needed!). -/
theorem real_cusp_chain_residues_of_one_ambient_binary
    {W : WireOrderSystem} {kSeq : ℕ → ℝ} {NSeq : ℕ → ℕ}
    (real : FiniteWireSeqRealization W kSeq NSeq)
    (G : MixedSubquotSeq NSeq)
    (H₀ H₁ K : ∀ m, AddSubgroup (Fin G.rank → ZMod (NSeq m)))
    (hbot₀ : ∀ m, G.botSub m ≤ H₀ m) (h₀₁ : ∀ m, H₀ m ≤ H₁ m) (htop₁ : ∀ m, H₁ m ≤ G.topSub m)
    (hbotK : ∀ m, G.botSub m ≤ K m) (htopK : ∀ m, K m ≤ G.topSub m)
    (X : W.State (real.realObj G))
    (U : W.State (real.realObj (G.subSeq H₁ (fun m => le_trans (hbot₀ m) (h₀₁ m)) htop₁)))
    (V : W.State (real.realObj
      ((G.subSeq H₁ (fun m => le_trans (hbot₀ m) (h₀₁ m)) htop₁).quotSeq H₀ hbot₀ h₀₁)))
    (X₂ : W.State (real.realObj (G.subSeq K hbotK htopK)))
    (harrow_i₁ :
      W.Arrow (real.realHom (G.subIncl H₁ (fun m => le_trans (hbot₀ m) (h₀₁ m)) htop₁)) U X)
    (harrow_q₀₁ :
      W.Arrow (real.realHom
        ((G.subSeq H₁ (fun m => le_trans (hbot₀ m) (h₀₁ m)) htop₁).quotMk H₀ hbot₀ h₀₁)) U V)
    (hπ_le : W.le (W.restrict (real.realHom (G.subIncl K hbotK htopK)) X) X₂)
    (hB₁_le :
      W.size (W.restrict
        (real.realHom ((G.subSeq K hbotK htopK).subIncl (fun m => H₁ m ⊓ K m)
          (fun m => le_inf (le_trans (hbot₀ m) (h₀₁ m)) (hbotK m)) (fun _ => inf_le_right))) X₂) +
        W.logCard (real.realObj
          ((G.subSeq H₁ (fun m => le_trans (hbot₀ m) (h₀₁ m)) htop₁).quotSeq
            (fun m => H₁ m ⊓ K m)
            (fun m => le_inf (le_trans (hbot₀ m) (h₀₁ m)) (hbotK m))
            (fun _ => inf_le_left))) ≤ W.size U)
    (hB₀_le :
      W.size (W.restrict
        (real.realHom ((G.subSeq K hbotK htopK).subIncl (fun m => H₀ m ⊓ K m)
          (fun m => le_inf (hbot₀ m) (hbotK m)) (fun _ => inf_le_right))) X₂) +
        W.logCard (real.realObj
          ((G.subSeq H₀ hbot₀ (fun m => le_trans (h₀₁ m) (htop₁ m))).quotSeq
            (fun m => H₀ m ⊓ K m)
            (fun m => le_inf (hbot₀ m) (hbotK m))
            (fun _ => inf_le_left))) + W.size V ≤ W.size U) :
    let hbot₁ : ∀ m, G.botSub m ≤ H₁ m := fun m => le_trans (hbot₀ m) (h₀₁ m)
    let i₁ := real.realHom (G.subIncl H₁ hbot₁ htop₁)
    let q₀₁ := real.realHom ((G.subSeq H₁ hbot₁ htop₁).quotMk H₀ hbot₀ h₀₁)
    W.restrict i₁ X = U ∧ W.pushforward q₀₁ (W.restrict i₁ X) = V := by
  intro hbot₁ i₁ q₀₁
  let htop₀ : ∀ m, H₀ m ≤ G.topSub m := fun m => le_trans (h₀₁ m) (htop₁ m)
  let H₀_seq := G.subSeq H₀ hbot₀ htop₀
  let H₁_seq := G.subSeq H₁ hbot₁ htop₁
  let K_seq := G.subSeq K hbotK htopK
  let D₀ : ∀ m, AddSubgroup (Fin G.rank → ZMod (NSeq m)) := fun m => H₀ m ⊓ K m
  let D₁ : ∀ m, AddSubgroup (Fin G.rank → ZMod (NSeq m)) := fun m => H₁ m ⊓ K m
  let hbotD₀ : ∀ m, G.botSub m ≤ D₀ m := fun m => le_inf (hbot₀ m) (hbotK m)
  let hbotD₁ : ∀ m, G.botSub m ≤ D₁ m := fun m => le_inf (hbot₁ m) (hbotK m)
  let i₀ := real.realHom (G.subIncl H₀ hbot₀ htop₀)
  let i₀₁ := real.realHom (H₁_seq.subIncl H₀ hbot₀ h₀₁)
  let j := real.realHom (G.subIncl K hbotK htopK)
  let u₀ := real.realHom (H₀_seq.subIncl D₀ hbotD₀ (fun _ => inf_le_left))
  let qD₀ := real.realHom (H₀_seq.quotMk D₀ hbotD₀ (fun _ => inf_le_left))
  let v₀ := real.realHom (K_seq.subIncl D₀ hbotD₀ (fun _ => inf_le_right))
  let u₁ := real.realHom (H₁_seq.subIncl D₁ hbotD₁ (fun _ => inf_le_left))
  let qD₁ := real.realHom (H₁_seq.quotMk D₁ hbotD₁ (fun _ => inf_le_left))
  let v₁ := real.realHom (K_seq.subIncl D₁ hbotD₁ (fun _ => inf_le_right))
  have hi₀ : W.IsInj i₀ := real.realHom_inj _ ⟨0, fun m _ => G.subIncl_injective H₀ hbot₀ htop₀ m⟩
  have hi₁ : W.IsInj i₁ := real.realHom_inj _ ⟨0, fun m _ => G.subIncl_injective H₁ hbot₁ htop₁ m⟩
  have hi₀₁ : W.IsInj i₀₁ := real.realHom_inj _ ⟨0, fun m _ => H₁_seq.subIncl_injective H₀ hbot₀ h₀₁ m⟩
  have hq₀₁ : W.IsSurj q₀₁ :=
    real.realHom_surj _ ⟨0, fun m _ => H₁_seq.quotMk_surjective H₀ hbot₀ h₀₁ m⟩
  have hqD₀ : W.IsSurj qD₀ :=
    real.realHom_surj _ ⟨0, fun m _ => H₀_seq.quotMk_surjective D₀ hbotD₀ (fun _ => inf_le_left) m⟩
  have hqD₁ : W.IsSurj qD₁ :=
    real.realHom_surj _ ⟨0, fun m _ => H₁_seq.quotMk_surjective D₁ hbotD₁ (fun _ => inf_le_left) m⟩
  -- 1. r_k ≤ B_k for k = 0, 1 from single π X ≤ X₂ + real_nested_restrict_inf_eq + hot bound.
  have hr₁_le : W.size (W.restrict i₁ X) ≤ W.size U := by
    have h1 := W.size_conservation qD₁ hqD₁ (W.restrict i₁ X)
    have h2 : W.size (W.restrict u₁ (W.restrict i₁ X)) = W.size (W.kerState qD₁ (W.restrict i₁ X)) :=
      real_restrict_size_eq_of_eventual_eq_sub real (H₁_seq.quotMk D₁ hbotD₁ (fun _ => inf_le_left))
        ⟨0, fun m _ => H₁_seq.quotMk_surjective D₁ hbotD₁ (fun _ => inf_le_left) m⟩ D₁ hbotD₁
        (fun _ => inf_le_left)
        ⟨0, fun m _ => H₁_seq.kerSub_quotMk D₁ hbotD₁ (fun _ => inf_le_left) m⟩ (W.restrict i₁ X)
    have hsq := real_nested_restrict_inf_eq real G H₁ K hbot₁ htop₁ hbotK htopK X
    have hmon := W.size_mono (real_subgroup_restrict_monotone_and_size_contract real K_seq D₁ hbotD₁
      (fun _ => inf_le_right) (W.restrict j X) X₂ hπ_le).1
    have hhot : W.size (W.pushforward qD₁ (W.restrict i₁ X)) ≤
        W.logCard (real.realObj (H₁_seq.quotSeq D₁ hbotD₁ (fun _ => inf_le_left))) := by
      rw [← W.size_hot]; exact W.size_mono (W.le_hot _)
    have hsq_sz : W.size (W.restrict u₁ (W.restrict i₁ X)) = W.size (W.restrict v₁ (W.restrict j X)) :=
      congrArg W.size hsq
    change W.size (W.restrict v₁ X₂) +
        W.logCard (real.realObj (H₁_seq.quotSeq D₁ hbotD₁ (fun _ => inf_le_left))) ≤ W.size U at hB₁_le
    linarith
  have hr₀_le : W.size (W.restrict i₀ X) + W.size V ≤ W.size U := by
    have h1 := W.size_conservation qD₀ hqD₀ (W.restrict i₀ X)
    have h2 : W.size (W.restrict u₀ (W.restrict i₀ X)) = W.size (W.kerState qD₀ (W.restrict i₀ X)) :=
      real_restrict_size_eq_of_eventual_eq_sub real (H₀_seq.quotMk D₀ hbotD₀ (fun _ => inf_le_left))
        ⟨0, fun m _ => H₀_seq.quotMk_surjective D₀ hbotD₀ (fun _ => inf_le_left) m⟩ D₀ hbotD₀
        (fun _ => inf_le_left)
        ⟨0, fun m _ => H₀_seq.kerSub_quotMk D₀ hbotD₀ (fun _ => inf_le_left) m⟩ (W.restrict i₀ X)
    have hsq := real_nested_restrict_inf_eq real G H₀ K hbot₀ htop₀ hbotK htopK X
    have hmon := W.size_mono (real_subgroup_restrict_monotone_and_size_contract real K_seq D₀ hbotD₀
      (fun _ => inf_le_right) (W.restrict j X) X₂ hπ_le).1
    have hhot : W.size (W.pushforward qD₀ (W.restrict i₀ X)) ≤
        W.logCard (real.realObj (H₀_seq.quotSeq D₀ hbotD₀ (fun _ => inf_le_left))) := by
      rw [← W.size_hot]; exact W.size_mono (W.le_hot _)
    have hsq_sz : W.size (W.restrict u₀ (W.restrict i₀ X)) = W.size (W.restrict v₀ (W.restrict j X)) :=
      congrArg W.size hsq
    change W.size (W.restrict v₀ X₂) +
        W.logCard (real.realObj (H₀_seq.quotSeq D₀ hbotD₀ (fun _ => inf_le_left))) + W.size V ≤
      W.size U at hB₀_le
    linarith
  -- 2. U ≤ R₁ X gives R₁ X = U.
  have hU_le_R₁ : W.le U (W.restrict i₁ X) := by
    have h1 : W.Arrow (W.idHom _) U (W.restrict i₁ X) := by
      rw [W.arrow_restrict_iff i₁ hi₁, W.compHom_id]; exact harrow_i₁
    exact W.le_of_arrow_id h1
  have hR₁_eq : W.restrict i₁ X = U :=
    (W.eq_of_le_of_size_eq hU_le_R₁ (le_antisymm (W.size_mono hU_le_R₁) hr₁_le)).symm
  -- 3. R₀₁ U ≤ R₀ X via composite i₁ ∘ i₀₁ = i₀, then conservation inside H₁ gives Q₀₁ U = V.
  have hcomp_i : W.compHom i₁ i₀₁ = i₀ := by
    dsimp only [i₁, i₀₁, i₀]
    rw [← real.realHom_comp]
    refine real.realHom_eventual_eq _ _ ⟨0, fun m _ => ?_⟩
    apply AddMonoidHom.ext; intro z
    induction z using QuotientAddGroup.induction_on with | H x => rfl
  have hR₀₁_le_R₀ : W.le (W.restrict i₀₁ U) (W.restrict i₀ X) := by
    change W.Arrow i₁ U X at harrow_i₁
    have h1 := W.arrow_comp (W.arrow_restrict_incl i₀₁ hi₀₁ U) harrow_i₁
    have h1' : W.Arrow i₀ (W.restrict i₀₁ U) X := hcomp_i ▸ h1
    have h2 : W.Arrow (W.idHom (real.realObj H₀_seq)) (W.restrict i₀₁ U) (W.restrict i₀ X) :=
      (W.arrow_restrict_iff i₀ hi₀ (W.idHom (real.realObj H₀_seq)) (W.restrict i₀₁ U) X).mpr
        (by rw [W.compHom_id]; exact h1')
    exact W.le_of_arrow_id h2
  have hQ_le_V : W.le (W.pushforward q₀₁ U) V :=
    (W.arrow_iff_pushforward_le q₀₁ hq₀₁ U V).mp harrow_q₀₁
  have hcons_U : W.size U = W.size (W.restrict i₀₁ U) + W.size (W.pushforward q₀₁ U) := by
    have h1 := W.size_conservation q₀₁ hq₀₁ U
    have h2 : W.size (W.restrict i₀₁ U) = W.size (W.kerState q₀₁ U) :=
      real_restrict_size_eq_of_eventual_eq_sub real (H₁_seq.quotMk H₀ hbot₀ h₀₁)
        ⟨0, fun m _ => H₁_seq.quotMk_surjective H₀ hbot₀ h₀₁ m⟩ H₀ hbot₀ h₀₁
        ⟨0, fun m _ => H₁_seq.kerSub_quotMk H₀ hbot₀ h₀₁ m⟩ U
    linarith
  have hR₀₁_sz : W.size (W.restrict i₀₁ U) ≤ W.size (W.restrict i₀ X) := W.size_mono hR₀₁_le_R₀
  have hQ_sz : W.size (W.pushforward q₀₁ U) = W.size V :=
    le_antisymm (W.size_mono hQ_le_V) (by linarith)
  have hQ_eq : W.pushforward q₀₁ U = V := W.eq_of_le_of_size_eq hQ_le_V hQ_sz
  exact ⟨hR₁_eq, by rw [hR₁_eq, hQ_eq]⟩

end OneBinaryResiduePart2

/-! #### Part 3: Intersection-Subgroup Auxiliary-Flag Coordinate Residues (Zero Mixed Sum) -/

section IntersectionNoSumPart3

/-- **Coordinate Residues via Subgroup Intersection `D = H ⊓ K` (Zero Mixed Sum, Zero Lower
Calibration):**
On a common `FiniteWireSeqRealization` with coordinate subgroup `H`, binary subgroup `K`, and
intersection `D := H ⊓ K`, derives ALL THREE exact residue equalities
`Q T = Q X ∧ R M = R X ∧ Q M = Q Y` from dyadic valuation, dyadic coordinate quotient
`b(dj) - b(dx) ≤ c(dj) - c(dx)`, and upper calibration `r(T) ≤ r(Y)` — using ONLY
`real_nested_restrict_inf_eq` and `real_subgroup_restrict_monotone_and_size_contract`! -/
theorem coordinate_residues_of_intersection_no_sum
    {W : WireOrderSystem} {kSeq : ℕ → ℝ} {NSeq : ℕ → ℕ}
    (real : FiniteWireSeqRealization W kSeq NSeq)
    (G : MixedSubquotSeq NSeq)
    (H K : ∀ m, AddSubgroup (Fin G.rank → ZMod (NSeq m)))
    (hbotH : ∀ m, G.botSub m ≤ H m) (htopH : ∀ m, H m ≤ G.topSub m)
    (hbotK : ∀ m, G.botSub m ≤ K m) (htopK : ∀ m, K m ≤ G.topSub m)
    (M X Y T : W.State (real.realObj G))
    (dm dx dy dj : W.State (real.realObj (G.subSeq K hbotK htopK)))
    (S_m S_j : ℝ)
    (hMX : W.le M X) (hMY : W.le M Y) (hXT : W.le X T) (hYT : W.le Y T)
    (hmix_mj : W.size T - W.size M ≤ S_j - S_m)
    (hdir_mj : S_j - S_m ≤ W.size dj - W.size dm)
    (hπM_dm : W.le (W.restrict (real.realHom (G.subIncl K hbotK htopK)) M) dm)
    (hπX_dx : W.le (W.restrict (real.realHom (G.subIncl K hbotK htopK)) X) dx)
    (hdx_πX : W.le dx (W.restrict (real.realHom (G.subIncl K hbotK htopK)) X))
    (hπY_dy : W.le (W.restrict (real.realHom (G.subIncl K hbotK htopK)) Y) dy)
    (hdj_πT : W.le dj (W.restrict (real.realHom (G.subIncl K hbotK htopK)) T))
    (hval : W.size dx + W.size dy ≤ W.size dm + W.size dj)
    (hdyadic_quot :
      W.size dj - W.size dx ≤
        W.size (W.restrict
          (real.realHom ((G.subSeq K hbotK htopK).subIncl (fun m => H m ⊓ K m)
            (fun m => le_inf (hbotH m) (hbotK m)) (fun _ => inf_le_right))) dj) -
        W.size (W.restrict
          (real.realHom ((G.subSeq K hbotK htopK).subIncl (fun m => H m ⊓ K m)
            (fun m => le_inf (hbotH m) (hbotK m)) (fun _ => inf_le_right))) dx))
    (hupper_cal :
      W.size (W.restrict (real.realHom (G.subIncl H hbotH htopH)) T) ≤
        W.size (W.restrict (real.realHom (G.subIncl H hbotH htopH)) Y)) :
    let R := W.restrict (real.realHom (G.subIncl H hbotH htopH))
    let Q := W.pushforward (real.realHom (G.quotMk H hbotH htopH))
    Q T = Q X ∧ R M = R X ∧ Q M = Q Y := by
  intro R Q
  let D : ∀ m, AddSubgroup (Fin G.rank → ZMod (NSeq m)) := fun m => H m ⊓ K m
  let hbotD : ∀ m, G.botSub m ≤ D m := fun m => le_inf (hbotH m) (hbotK m)
  let H_seq := G.subSeq H hbotH htopH
  let K_seq := G.subSeq K hbotK htopK
  let i := real.realHom (G.subIncl H hbotH htopH)
  let q := real.realHom (G.quotMk H hbotH htopH)
  let j := real.realHom (G.subIncl K hbotK htopK)
  let u := real.realHom (H_seq.subIncl D hbotD (fun _ => inf_le_left))
  let v := real.realHom (K_seq.subIncl D hbotD (fun _ => inf_le_right))
  have hq_surj : W.IsSurj q :=
    real.realHom_surj _ ⟨0, fun m _ => G.quotMk_surjective H hbotH htopH m⟩
  have hcons : ∀ Z : W.State (real.realObj G), W.size Z = W.size (R Z) + W.size (Q Z) := fun Z => by
    have h1 := W.size_conservation q hq_surj Z
    have h2 : W.size (R Z) = W.size (W.kerState q Z) :=
      real_restrict_size_eq_of_eventual_eq_sub real (G.quotMk H hbotH htopH)
        ⟨0, fun m _ => G.quotMk_surjective H hbotH htopH m⟩ H hbotH htopH
        ⟨0, fun m _ => G.kerSub_quotMk H hbotH htopH m⟩ Z
    linarith
  have hQ_mono : ∀ {A₁ A₂ : W.State (real.realObj G)}, W.le A₁ A₂ → W.le (Q A₁) (Q A₂) :=
    fun hle => by
      have h1 := W.arrow_comp (W.arrow_of_le hle) (W.arrow_pushforward_proj q hq_surj _)
      rw [W.compHom_id] at h1
      exact (W.arrow_iff_pushforward_le q hq_surj _ _).mp h1
  have hR_MX := real_subgroup_restrict_monotone_and_size_contract real G H hbotH htopH M X hMX
  have hR_XT := real_subgroup_restrict_monotone_and_size_contract real G H hbotH htopH X T hXT
  have hQ_XT : W.le (Q X) (Q T) := hQ_mono hXT
  have hQ_MY : W.le (Q M) (Q Y) := hQ_mono hMY
  -- Step 1: a = b(dj) - b(dx) ≤ c(dj) - c(dx) ≤ c(π T) - c(π X) ≤ r(T) - r(X).
  have hc_X : W.size (W.restrict v (W.restrict j X)) ≤ W.size (W.restrict v dx) :=
    W.size_mono (real_subgroup_restrict_monotone_and_size_contract real K_seq D hbotD
      (fun _ => inf_le_right) (W.restrict j X) dx hπX_dx).1
  have hc_T : W.size (W.restrict v dj) ≤ W.size (W.restrict v (W.restrict j T)) :=
    W.size_mono (real_subgroup_restrict_monotone_and_size_contract real K_seq D hbotD
      (fun _ => inf_le_right) dj (W.restrict j T) hdj_πT).1
  have hsq_X : W.restrict u (R X) = W.restrict v (W.restrict j X) :=
    real_nested_restrict_inf_eq real G H K hbotH htopH hbotK htopK X
  have hsq_T : W.restrict u (R T) = W.restrict v (W.restrict j T) :=
    real_nested_restrict_inf_eq real G H K hbotH htopH hbotK htopK T
  have hD_H_contr := (real_subgroup_restrict_monotone_and_size_contract real H_seq D hbotD
    (fun _ => inf_le_left) (R X) (R T) hR_XT.1).2.2
  rw [hsq_X, hsq_T] at hD_H_contr
  change W.size dj - W.size dx ≤ W.size (W.restrict v dj) - W.size (W.restrict v dx) at hdyadic_quot
  have ha_le_rXT : W.size dj - W.size dx ≤ W.size (R T) - W.size (R X) :=
    calc W.size dj - W.size dx
        ≤ W.size (W.restrict v dj) - W.size (W.restrict v dx) := hdyadic_quot
      _ ≤ W.size (W.restrict v (W.restrict j T)) - W.size (W.restrict v (W.restrict j X)) :=
          sub_le_sub hc_T hc_X
      _ ≤ W.size (R T) - W.size (R X) := hD_H_contr
  -- Step 2: binary contractions along K for M ≤ X and Y ≤ T.
  have hK_MX := (real_subgroup_restrict_monotone_and_size_contract real G K hbotK htopK M X hMX).2.2
  have hK_YT := (real_subgroup_restrict_monotone_and_size_contract real G K hbotK htopK Y T hYT).2.2
  have hsXM_ge : W.size dx - W.size dm ≤ W.size X - W.size M := by
    have h1 := W.size_mono hπM_dm
    have h2 := W.size_mono hdx_πX
    linarith
  have hsTY_ge : W.size dj - W.size dy ≤ W.size T - W.size Y := by
    have h1 := W.size_mono hπY_dy
    have h2 := W.size_mono hdj_πT
    linarith
  -- Step 3: exact losses vanish -> strictness gives Q T = Q X, R M = R X, Q M = Q Y.
  have hQT_sz : W.size (Q X) = W.size (Q T) := by
    have h1 := hcons M; have h2 := hcons X; have h3 := hcons T
    have hQ_sz := W.size_mono hQ_XT
    linarith
  have hRM_sz : W.size (R M) = W.size (R X) := by
    have h1 := hcons M; have h2 := hcons X; have h3 := hcons Y; have h4 := hcons T
    have hRM_le := W.size_mono hR_MX.1
    have hQM_le := W.size_mono hQ_MY
    linarith
  have hQM_sz : W.size (Q M) = W.size (Q Y) := by
    have h1 := hcons M; have h2 := hcons X; have h3 := hcons Y; have h4 := hcons T
    have hRM_le := W.size_mono hR_MX.1
    have hQM_le := W.size_mono hQ_MY
    linarith
  exact ⟨(W.eq_of_le_of_size_eq hQ_XT hQT_sz).symm,
    W.eq_of_le_of_size_eq hR_MX.1 hRM_sz,
    W.eq_of_le_of_size_eq hQ_MY hQM_sz⟩

end IntersectionNoSumPart3

/-! #### Part 4: Single-Sum & Pure-Wire Coordinate Residues -/

section SingleSumAndPureLatticePart4

/-- **Single-Sum Dyadic-Valuation Coordinate Residues:**
From ONE sum join `U = wireJoin W X Y`, `q ∘ σ = [q, q]`, aggregate `[m, j]` bound
`s(T) - s(M) ≤ S(j) - S(m) ≤ b(dj) - b(dm)`, dyadic valuation `b(dx) + b(dy) ≤ b(dm) + b(dj)`,
upper restriction `R U = R Y`, and monotone size-increment-contracting `π`, proves SIMULTANEOUSLY
`U = T ∧ R M = R X ∧ Q M = Q Y ∧ R T = R Y ∧ Q T = Q X` (no second sum, no all-pair join
assumption, and no separate mixed edge contractions needed!). -/
theorem coordinate_residues_of_single_sum_dyadic_valuation
    {W : WireOrderSystem} {A H B : W.Obj} {BinState : Type*}
    (i : W.Hom H A) (q : W.Hom A B)
    (hi : W.IsInj i) (hq : W.IsSurj q)
    (hid_i : W.compHom (W.idHom A) i = i)
    (hq_sum_surj : W.IsSurj (W.prodHom (fun _ : Fin 2 => W.idHom A)))
    (i₀ i₁ : W.Hom A (W.prodObj (fun _ : Fin 2 => A)))
    (hqi₀ : W.compHom (W.prodHom (fun _ : Fin 2 => W.idHom A)) i₀ = W.idHom A)
    (hqi₁ : W.compHom (W.prodHom (fun _ : Fin 2 => W.idHom A)) i₁ = W.idHom A)
    (hqσ : W.compHom q (W.prodHom (fun _ : Fin 2 => W.idHom A)) = W.prodHom (fun _ : Fin 2 => q))
    (hcons : ∀ Z : W.State A, W.size Z = W.size (W.restrict i Z) + W.size (W.pushforward q Z))
    (M X Y T : W.State A)
    (hi₀_arrow : W.Arrow i₀ X (W.prodState ![X, Y]))
    (hi₁_arrow : W.Arrow i₁ Y (W.prodState ![X, Y]))
    (hMX : W.le M X) (hMY : W.le M Y) (hXT : W.le X T) (hYT : W.le Y T)
    (hQY_le_QX : W.le (W.pushforward q Y) (W.pushforward q X))
    (hRU_eq_RY : W.restrict i (wireJoin W X Y) = W.restrict i Y)
    (π : W.State A → BinState)
    (binLe : BinState → BinState → Prop)
    (binSize : BinState → ℝ)
    (hbinLe_trans : ∀ u v w : BinState, binLe u v → binLe v w → binLe u w)
    (hbinSize_mono : ∀ u v : BinState, binLe u v → binSize u ≤ binSize v)
    (hπ_mono : ∀ A₁ A₂ : W.State A, W.le A₁ A₂ → binLe (π A₁) (π A₂))
    (hπ_size_contract : ∀ A₁ A₂ : W.State A, W.le A₁ A₂ →
      binSize (π A₂) - binSize (π A₁) ≤ W.size A₂ - W.size A₁)
    (dm dx dy dj : BinState) (S_m S_j : ℝ)
    (hmix_mj : W.size T - W.size M ≤ S_j - S_m)
    (hdir_mj : S_j - S_m ≤ binSize dj - binSize dm)
    (hval : binSize dx + binSize dy ≤ binSize dm + binSize dj)
    (hdx_le : binLe dx (π X)) (hπx_le : binLe (π X) dx)
    (hdy_le : binLe dy (π Y)) (hπy_le : binLe (π Y) dy)
    (hbin_join : ∀ w : BinState, binLe dx w → binLe dy w → binLe dj w) :
    let U := wireJoin W X Y
    U = T ∧
    W.restrict i M = W.restrict i X ∧
    W.pushforward q M = W.pushforward q Y ∧
    W.restrict i T = W.restrict i Y ∧
    W.pushforward q T = W.pushforward q X := by
  intro U
  let σ := W.prodHom (fun _ : Fin 2 => W.idHom A)
  have hR_mono : ∀ {A₁ A₂ : W.State A}, W.le A₁ A₂ → W.le (W.restrict i A₁) (W.restrict i A₂) := by
    intro A₁ A₂ hle
    have h1 := W.arrow_comp (W.arrow_restrict_incl i hi A₁) (W.arrow_of_le hle)
    rw [hid_i] at h1
    have h2 : W.Arrow (W.idHom H) (W.restrict i A₁) (W.restrict i A₂) := by
      rw [W.arrow_restrict_iff i hi, W.compHom_id]; exact h1
    exact W.le_of_arrow_id h2
  have hQ_mono : ∀ {A₁ A₂ : W.State A}, W.le A₁ A₂ → W.le (W.pushforward q A₁) (W.pushforward q A₂) :=
    fun hle => by
      have h1 := W.arrow_comp (W.arrow_of_le hle) (W.arrow_pushforward_proj q hq _)
      rw [W.compHom_id] at h1
      exact (W.arrow_iff_pushforward_le q hq _ _).mp h1
  -- 1. U = wireJoin W X Y is the least upper bound of X, Y, so X ≤ U, Y ≤ U, U ≤ T.
  have hjoin := wire_join_of_sum_map W hq_sum_surj i₀ i₁ hqi₀ hqi₁ X Y hi₀_arrow hi₁_arrow
  have hXU : W.le X U := hjoin.1.1
  have hYU : W.le Y U := hjoin.1.2
  have hUT : W.le U T := hjoin.2 T hXT hYT
  -- 2. Q U = Q X via q ∘ σ = [q, q] and Q Y ≤ Q X.
  have hQU_eq_QX : W.pushforward q U = W.pushforward q X := by
    have hq_pair : ∀ k : Fin 2,
        W.Arrow q ((![X, Y] : Fin 2 → W.State A) k) (W.pushforward q X) := fun k => by
      fin_cases k
      · exact W.arrow_pushforward_proj q hq X
      · exact (W.arrow_iff_pushforward_le q hq Y (W.pushforward q X)).mpr hQY_le_QX
    have hprod_q : W.Arrow (W.prodHom (fun _ : Fin 2 => q))
        (W.prodState ![X, Y]) (W.pushforward q X) :=
      W.arrow_prod (fun _ : Fin 2 => q) ![X, Y] (W.pushforward q X) hq_pair
    rw [← hqσ] at hprod_q
    have hdesc : W.Arrow q U (W.pushforward q X) :=
      W.arrow_quot_descend σ hq_sum_surj q (W.prodState ![X, Y]) (W.pushforward q X) hprod_q
    have hQU_le : W.le (W.pushforward q U) (W.pushforward q X) :=
      (W.arrow_iff_pushforward_le q hq U (W.pushforward q X)).mp hdesc
    exact W.le_antisymm hQU_le (hQ_mono hXU)
  -- 3. One-line dyadic-valuation squeeze chain.
  have hdj_le_πU : binLe dj (π U) :=
    hbin_join (π U)
      (hbinLe_trans _ _ _ hdx_le (hπ_mono X U hXU))
      (hbinLe_trans _ _ _ hdy_le (hπ_mono Y U hYU))
  have hbdj_le := hbinSize_mono _ _ hdj_le_πU
  have hbπX_le := hbinSize_mono _ _ hπx_le
  have hbπY_le := hbinSize_mono _ _ hπy_le
  have hcXU := hπ_size_contract X U hXU
  have hcYU := hπ_size_contract Y U hYU
  have hRM_le := hR_mono hMX
  have hQM_le := hQ_mono hMY
  have hU_sz : W.size U = W.size (W.restrict i Y) + W.size (W.pushforward q X) := by
    rw [hcons U, hRU_eq_RY, hQU_eq_QX]
  have hUT_sz_eq : W.size U = W.size T := by
    have h1 := hcons M; have h2 := hcons X; have h3 := hcons Y
    have hUT_le := W.size_mono hUT
    have hRM_sz := W.size_mono hRM_le
    have hQM_sz := W.size_mono hQM_le
    linarith
  have hRM_sz_eq : W.size (W.restrict i M) = W.size (W.restrict i X) := by
    have h1 := hcons M; have h2 := hcons X; have h3 := hcons Y
    have hUT_le := W.size_mono hUT
    have hRM_sz := W.size_mono hRM_le
    have hQM_sz := W.size_mono hQM_le
    linarith
  have hQM_sz_eq : W.size (W.pushforward q M) = W.size (W.pushforward q Y) := by
    have h1 := hcons M; have h2 := hcons X; have h3 := hcons Y
    have hUT_le := W.size_mono hUT
    have hRM_sz := W.size_mono hRM_le
    have hQM_sz := W.size_mono hQM_le
    linarith
  have hU_eq_T : U = T := W.eq_of_le_of_size_eq hUT hUT_sz_eq
  exact ⟨hU_eq_T,
    W.eq_of_le_of_size_eq hRM_le hRM_sz_eq,
    W.eq_of_le_of_size_eq hQM_le hQM_sz_eq,
    by rw [← hU_eq_T, hRU_eq_RY],
    by rw [← hU_eq_T, hQU_eq_QX]⟩

/-- **Pure-Wire Coordinate Residues Without Valuation:**
From `[i, id]` with first inclusion arrow + `q ∘ σ = [q, q]` + meet/join properties +
`R X ≤ R Y` and `Q Y ≤ Q X`, proves `R M = R X ∧ Q J = Q X` purely by arrows and order
(ZERO valuation identity and ZERO size hypotheses!). -/
theorem coordinate_residues_of_lattice_without_valuation
    (W : WireOrderSystem) {A H B : W.Obj}
    (i : W.Hom H A) (q : W.Hom A B)
    (hi : W.IsInj i) (hq : W.IsSurj q)
    (hid_i : W.compHom (W.idHom A) i = i)
    (M X Y J : W.State A)
    (hMX : W.le M X) (hMY : W.le M Y)
    (hM_glb : ∀ Z : W.State A, W.le Z X → W.le Z Y → W.le Z M)
    (hXJ : W.le X J) (_hYJ : W.le Y J)
    (hJ_lub : ∀ Z : W.State A, W.le X Z → W.le Y Z → W.le J Z)
    (hRX_le_RY : W.le (W.restrict i X) (W.restrict i Y))
    (hQY_le_QX : W.le (W.pushforward q Y) (W.pushforward q X))
    -- `[i, id] : H × A ↠ A` with first inclusion arrow `e₀ : H → H × A`
    (f_i_id : ∀ k : Fin 2, W.Hom ((![H, A] : Fin 2 → W.Obj) k) A)
    (hf0 : f_i_id 0 = i)
    (hf1 : f_i_id 1 = W.idHom A)
    (hφ_surj : W.IsSurj (W.prodHom f_i_id))
    (Z_iM : ∀ k : Fin 2, W.State ((![H, A] : Fin 2 → W.Obj) k))
    (hZ0 : Z_iM 0 = W.restrict i X)
    (hZ1 : Z_iM 1 = M)
    (e₀ : W.Hom H (W.prodObj (![H, A] : Fin 2 → W.Obj)))
    (hφe₀ : W.compHom (W.prodHom f_i_id) e₀ = i)
    (he₀_arrow : W.Arrow e₀ (W.restrict i X) (W.prodState Z_iM))
    -- Sum map `σ = [id, id] : A × A ↠ A` with `q ∘ σ = [q, q]` and two inclusion arrows
    (hσ_surj : W.IsSurj (W.prodHom (fun _ : Fin 2 => W.idHom A)))
    (hqσ : W.compHom q (W.prodHom (fun _ : Fin 2 => W.idHom A)) = W.prodHom (fun _ : Fin 2 => q))
    (i₀ i₁ : W.Hom A (W.prodObj (fun _ : Fin 2 => A)))
    (hσi₀ : W.compHom (W.prodHom (fun _ : Fin 2 => W.idHom A)) i₀ = W.idHom A)
    (hσi₁ : W.compHom (W.prodHom (fun _ : Fin 2 => W.idHom A)) i₁ = W.idHom A)
    (hi₀_arrow : W.Arrow i₀ X (W.prodState ![X, Y]))
    (hi₁_arrow : W.Arrow i₁ Y (W.prodState ![X, Y])) :
    W.restrict i M = W.restrict i X ∧ W.pushforward q J = W.pushforward q X := by
  -- 1. R M = R X via `[i, id]` into X and Y -> pushforward ≤ M -> arrow along e₀.
  have hR_mono : ∀ {A₁ A₂ : W.State A}, W.le A₁ A₂ → W.le (W.restrict i A₁) (W.restrict i A₂) := by
    intro A₁ A₂ hle
    have h1 := W.arrow_comp (W.arrow_restrict_incl i hi A₁) (W.arrow_of_le hle)
    rw [hid_i] at h1
    have h2 : W.Arrow (W.idHom H) (W.restrict i A₁) (W.restrict i A₂) := by
      rw [W.arrow_restrict_iff i hi, W.compHom_id]; exact h1
    exact W.le_of_arrow_id h2
  have hQ_mono : ∀ {A₁ A₂ : W.State A}, W.le A₁ A₂ → W.le (W.pushforward q A₁) (W.pushforward q A₂) :=
    fun hle => by
      have h1 := W.arrow_comp (W.arrow_of_le hle) (W.arrow_pushforward_proj q hq _)
      rw [W.compHom_id] at h1
      exact (W.arrow_iff_pushforward_le q hq _ _).mp h1
  let φ := W.prodHom f_i_id
  have hφ_to_X : W.le (W.pushforward φ (W.prodState Z_iM)) X := by
    have hpair : ∀ k : Fin 2, W.Arrow (f_i_id k) (Z_iM k) X := fun k => by
      fin_cases k
      · change W.Arrow (f_i_id 0) (Z_iM 0) X
        rw [hf0, hZ0]; exact W.arrow_restrict_incl i hi X
      · change W.Arrow (f_i_id 1) (Z_iM 1) X
        rw [hf1, hZ1]; exact W.arrow_of_le hMX
    exact (W.arrow_iff_pushforward_le φ hφ_surj _ X).mp (W.arrow_prod f_i_id Z_iM X hpair)
  have hφ_to_Y : W.le (W.pushforward φ (W.prodState Z_iM)) Y := by
    have hRX_arr_Y : W.Arrow i (W.restrict i X) Y := by
      have h1 := W.arrow_comp (W.arrow_of_le hRX_le_RY) (W.arrow_restrict_incl i hi Y)
      rwa [W.compHom_id] at h1
    have hpair : ∀ k : Fin 2, W.Arrow (f_i_id k) (Z_iM k) Y := fun k => by
      fin_cases k
      · change W.Arrow (f_i_id 0) (Z_iM 0) Y
        rw [hf0, hZ0]; exact hRX_arr_Y
      · change W.Arrow (f_i_id 1) (Z_iM 1) Y
        rw [hf1, hZ1]; exact W.arrow_of_le hMY
    exact (W.arrow_iff_pushforward_le φ hφ_surj _ Y).mp (W.arrow_prod f_i_id Z_iM Y hpair)
  have hφ_le_M : W.le (W.pushforward φ (W.prodState Z_iM)) M := hM_glb _ hφ_to_X hφ_to_Y
  have hφ_arr_M : W.Arrow φ (W.prodState Z_iM) M :=
    (W.arrow_iff_pushforward_le φ hφ_surj _ M).mpr hφ_le_M
  have hRX_le_RM : W.le (W.restrict i X) (W.restrict i M) := by
    have h1 := W.arrow_comp he₀_arrow hφ_arr_M
    rw [hφe₀] at h1
    have h2 : W.Arrow (W.idHom H) (W.restrict i X) (W.restrict i M) := by
      rw [W.arrow_restrict_iff i hi, W.compHom_id]; exact h1
    exact W.le_of_arrow_id h2
  have hRM_eq : W.restrict i M = W.restrict i X := W.le_antisymm (hR_mono hMX) hRX_le_RM
  -- 2. Q J = Q X via sum join U = wireJoin W X Y ≥ J and q ∘ σ = [q, q].
  let σ := W.prodHom (fun _ : Fin 2 => W.idHom A)
  have hjoin := wire_join_of_sum_map W hσ_surj i₀ i₁ hσi₀ hσi₁ X Y hi₀_arrow hi₁_arrow
  have hJ_le_U : W.le J (wireJoin W X Y) := hJ_lub _ hjoin.1.1 hjoin.1.2
  have hq_pair : ∀ k : Fin 2,
      W.Arrow q ((![X, Y] : Fin 2 → W.State A) k) (W.pushforward q X) := fun k => by
    fin_cases k
    · exact W.arrow_pushforward_proj q hq X
    · exact (W.arrow_iff_pushforward_le q hq Y (W.pushforward q X)).mpr hQY_le_QX
  have hprod_q : W.Arrow (W.prodHom (fun _ : Fin 2 => q))
      (W.prodState ![X, Y]) (W.pushforward q X) :=
    W.arrow_prod (fun _ : Fin 2 => q) ![X, Y] (W.pushforward q X) hq_pair
  rw [← hqσ] at hprod_q
  have hQU_le_QX : W.le (W.pushforward q (wireJoin W X Y)) (W.pushforward q X) :=
    (W.arrow_iff_pushforward_le q hq _ _).mp
      (W.arrow_quot_descend σ hσ_surj q (W.prodState ![X, Y]) (W.pushforward q X) hprod_q)
  have hQJ_le_QX : W.le (W.pushforward q J) (W.pushforward q X) :=
    W.le_trans (hQ_mono hJ_le_U) hQU_le_QX
  have hQJ_eq : W.pushforward q J = W.pushforward q X := W.le_antisymm hQJ_le_QX (hQ_mono hXJ)
  exact ⟨hRM_eq, hQJ_eq⟩

end SingleSumAndPureLatticePart4

/-! #### Part 5: Concrete Saturated-Sublattice Split Exact Sequence Mod `N` -/

section SplitLatticeModExactPart5

/-- First-`d`-columns inclusion `(Fin d → ZMod N) →+ (Fin n → ZMod N)` induced by an integer
matrix `M : Matrix (Fin n) (Fin n) ℤ`. -/
def splitLatInclMod {n d : ℕ} (N : ℕ) (M : Matrix (Fin n) (Fin n) ℤ) :
    (Fin d → ZMod N) →+ (Fin n → ZMod N) where
  toFun v := (M.map (Int.castRingHom (ZMod N))).mulVec
    (fun k : Fin n => if hk : k.1 < d then v ⟨k.1, hk⟩ else 0)
  map_zero' := by
    have hz : (fun k : Fin n => if hk : k.1 < d then (0 : Fin d → ZMod N) ⟨k.1, hk⟩ else 0) = 0 := by
      funext k; split_ifs <;> rfl
    rw [hz, Matrix.mulVec_zero]
  map_add' v₁ v₂ := by
    have hadd : (fun k : Fin n => if hk : k.1 < d then (v₁ + v₂) ⟨k.1, hk⟩ else 0) =
        (fun k : Fin n => if hk : k.1 < d then v₁ ⟨k.1, hk⟩ else 0) +
        (fun k : Fin n => if hk : k.1 < d then v₂ ⟨k.1, hk⟩ else 0) := by
      funext k
      by_cases hk : k.1 < d <;> simp [hk]
    rw [hadd, Matrix.mulVec_add]

/-- Last-`(n - d)`-rows-of-`M_inv` projection `(Fin n → ZMod N) →+ (Fin (n - d) → ZMod N)`. -/
def splitLatProjMod {n d : ℕ} (hd : d ≤ n) (N : ℕ) (M_inv : Matrix (Fin n) (Fin n) ℤ) :
    (Fin n → ZMod N) →+ (Fin (n - d) → ZMod N) where
  toFun w := fun r : Fin (n - d) =>
    ((M_inv.map (Int.castRingHom (ZMod N))).mulVec w) ⟨d + r.1, by omega⟩
  map_zero' := by
    funext r
    simp [Matrix.mulVec_zero]
  map_add' w₁ w₂ := by
    funext r
    simp [Matrix.mulVec_add]

/-- **Saturated-Sublattice Split Exact Sequence Mod EVERY `N` & Commutation with `ℓ`:**
For any unimodular integer basis matrix `M, M_inv : Matrix (Fin n) (Fin n) ℤ` (`M * M_inv = 1`,
`M_inv * M = 1`) and `d ≤ n`, the reduced mod-`N` inclusion `i_mod := splitLatInclMod N M` and
projection `q_mod := splitLatProjMod hd N M_inv` satisfy:
1. `Function.Injective i_mod`,
2. `Function.Surjective q_mod`,
3. exactness `q_mod.ker = i_mod.range` for EVERY modulus `N`, AND
4. `i_mod` commutes with multiplication by any `ℓ : ℕ` (binary-to-mixed embedding square). -/
theorem split_lattice_mod_exact {n d : ℕ} (hd : d ≤ n) (N : ℕ)
    (M M_inv : Matrix (Fin n) (Fin n) ℤ)
    (hMM : M * M_inv = 1) (hM_invM : M_inv * M = 1) :
    let i_mod := splitLatInclMod (d := d) N M
    let q_mod := splitLatProjMod hd N M_inv
    Function.Injective i_mod ∧
    Function.Surjective q_mod ∧
    q_mod.ker = i_mod.range ∧
    (∀ (ℓ : ℕ) (v : Fin d → ZMod N), i_mod (ℓ • v) = ℓ • i_mod v) := by
  intro i_mod q_mod
  let M_N := M.map (Int.castRingHom (ZMod N))
  let M_inv_N := M_inv.map (Int.castRingHom (ZMod N))
  have hMN_inv : M_N * M_inv_N = 1 := by
    dsimp only [M_N, M_inv_N]
    rw [← Matrix.map_mul, hMM, Matrix.map_one (Int.castRingHom (ZMod N)) (map_zero _) (map_one _)]
  have hMinv_N : M_inv_N * M_N = 1 := by
    dsimp only [M_N, M_inv_N]
    rw [← Matrix.map_mul, hM_invM, Matrix.map_one (Int.castRingHom (ZMod N)) (map_zero _) (map_one _)]
  have hinj : Function.Injective i_mod := by
    intro v₁ v₂ h
    have hmul : M_inv_N.mulVec (i_mod v₁) = M_inv_N.mulVec (i_mod v₂) := congrArg M_inv_N.mulVec h
    dsimp only [i_mod, splitLatInclMod, AddMonoidHom.coe_mk, ZeroHom.coe_mk] at hmul
    change M_inv_N.mulVec (M_N.mulVec _) = M_inv_N.mulVec (M_N.mulVec _) at hmul
    rw [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, hMinv_N, Matrix.one_mulVec,
      Matrix.one_mulVec] at hmul
    funext r
    have hr := congrFun hmul ⟨r.1, by omega⟩
    simpa [r.2] using hr
  have hsurj : Function.Surjective q_mod := by
    intro y
    let pad_y : Fin n → ZMod N := fun k => if hk : d ≤ k.1 then y ⟨k.1 - d, by omega⟩ else 0
    refine ⟨M_N.mulVec pad_y, ?_⟩
    funext r
    dsimp only [q_mod, splitLatProjMod, AddMonoidHom.coe_mk, ZeroHom.coe_mk]
    change (M_inv_N.mulVec (M_N.mulVec pad_y)) ⟨d + r.1, by omega⟩ = y r
    rw [Matrix.mulVec_mulVec, hMinv_N, Matrix.one_mulVec]
    dsimp only [pad_y]
    have hle : d ≤ d + r.1 := Nat.le_add_right d r.1
    simp only [hle, ↓reduceDIte]
    congr 1; apply Fin.ext; dsimp; omega
  have hexact : q_mod.ker = i_mod.range := by
    ext w
    rw [AddMonoidHom.mem_ker, AddMonoidHom.mem_range]
    constructor
    · intro hqw
      let z := M_inv_N.mulVec w
      let v : Fin d → ZMod N := fun r => z ⟨r.1, by omega⟩
      refine ⟨v, ?_⟩
      have hz_eq : (fun k : Fin n => if hk : k.1 < d then v ⟨k.1, hk⟩ else 0) = z := by
        funext k
        by_cases hk : k.1 < d
        · simp [hk, v]
        · simp only [hk, ↓reduceDIte]
          have hr : k.1 - d < n - d := by omega
          have hkr := congrFun hqw ⟨k.1 - d, hr⟩
          dsimp only [q_mod, splitLatProjMod, AddMonoidHom.coe_mk, ZeroHom.coe_mk,
            Pi.zero_apply] at hkr
          have heq : (⟨d + (k.1 - d), by omega⟩ : Fin n) = k := by apply Fin.ext; dsimp; omega
          change (M_inv_N.mulVec w) ⟨d + (k.1 - d), by omega⟩ = 0 at hkr
          rw [heq] at hkr
          exact hkr.symm
      dsimp only [i_mod, splitLatInclMod, AddMonoidHom.coe_mk, ZeroHom.coe_mk]
      change M_N.mulVec (fun k : Fin n => if hk : k.1 < d then v ⟨k.1, hk⟩ else 0) = w
      rw [hz_eq]
      dsimp only [z]
      rw [Matrix.mulVec_mulVec, hMN_inv, Matrix.one_mulVec]
    · rintro ⟨v, rfl⟩
      funext r
      dsimp only [q_mod, i_mod, splitLatProjMod, splitLatInclMod, AddMonoidHom.coe_mk,
        ZeroHom.coe_mk, Pi.zero_apply]
      change (M_inv_N.mulVec (M_N.mulVec _)) ⟨d + r.1, by omega⟩ = 0
      rw [Matrix.mulVec_mulVec, hMinv_N, Matrix.one_mulVec]
      have hnotlt : ¬ d + r.1 < d := by omega
      simp [hnotlt]
  have hcomm_ell : ∀ (ℓ : ℕ) (v : Fin d → ZMod N), i_mod (ℓ • v) = ℓ • i_mod v :=
    fun ℓ v => map_nsmul i_mod ℓ v
  exact ⟨hinj, hsurj, hexact, hcomm_ell⟩

/-- Cross-modulus embedding `ZMod P ↪ ZMod (P * ℓ)` sending `[w] mod P ↦ [ℓ * w] mod (P * ℓ)`
(the binary-to-mixed wire embedding for `P = 2^(a+b)`, `N = P * ℓ`). -/
def zmodMulEll (P ℓ : ℕ) (hP : 0 < P) : ZMod P →+ ZMod (P * ℓ) where
  toFun x := ((ℓ * x.val : ℕ) : ZMod (P * ℓ))
  map_zero' := by
    have : NeZero P := ⟨hP.ne'⟩
    simp
  map_add' a b := by
    have : NeZero P := ⟨hP.ne'⟩
    have hdiv : (a + b).val + P * ((a.val + b.val) / P) = a.val + b.val := by
      rw [ZMod.val_add, Nat.mod_add_div]
    have hmul : ℓ * (a + b).val + (P * ℓ) * ((a.val + b.val) / P) = ℓ * a.val + ℓ * b.val := by
      calc ℓ * (a + b).val + (P * ℓ) * ((a.val + b.val) / P)
          = ℓ * ((a + b).val + P * ((a.val + b.val) / P)) := by ring
        _ = ℓ * (a.val + b.val) := by rw [hdiv]
        _ = ℓ * a.val + ℓ * b.val := by ring
    have hcast : ((ℓ * (a + b).val + (P * ℓ) * ((a.val + b.val) / P) : ℕ) : ZMod (P * ℓ)) =
        ((ℓ * a.val + ℓ * b.val : ℕ) : ZMod (P * ℓ)) := congrArg Nat.cast hmul
    have hzero : (((P * ℓ) * ((a.val + b.val) / P) : ℕ) : ZMod (P * ℓ)) = 0 := by
      rw [Nat.cast_mul, ZMod.natCast_self, zero_mul]
    rw [Nat.cast_add, hzero, add_zero, Nat.cast_add] at hcast
    exact hcast

lemma zmodMulEll_injective {P ℓ : ℕ} (hP : 0 < P) (hℓ : 0 < ℓ) :
    Function.Injective (zmodMulEll P ℓ hP) := by
  have : NeZero P := ⟨hP.ne'⟩
  have hPℓ : 0 < P * ℓ := Nat.mul_pos hP hℓ
  have : NeZero (P * ℓ) := ⟨hPℓ.ne'⟩
  intro a b h
  have ha : ℓ * a.val < P * ℓ := by
    rw [mul_comm P ℓ]; exact Nat.mul_lt_mul_of_pos_left a.val_lt hℓ
  have hb : ℓ * b.val < P * ℓ := by
    rw [mul_comm P ℓ]; exact Nat.mul_lt_mul_of_pos_left b.val_lt hℓ
  have hval := congrArg ZMod.val h
  dsimp only [zmodMulEll, AddMonoidHom.coe_mk, ZeroHom.coe_mk] at hval
  rw [ZMod.val_natCast_of_lt ha, ZMod.val_natCast_of_lt hb] at hval
  exact ZMod.val_injective P (Nat.eq_of_mul_eq_mul_left hℓ hval)

lemma zmodMulEll_intCast_mul {P ℓ : ℕ} (hP : 0 < P) (c : ℤ) (x : ZMod P) :
    zmodMulEll P ℓ hP ((c : ZMod P) * x) = (c : ZMod (P * ℓ)) * zmodMulEll P ℓ hP x := by
  have h1 : (c : ZMod P) * x = c • x := by rw [zsmul_eq_mul]
  have h2 : (c : ZMod (P * ℓ)) * zmodMulEll P ℓ hP x = c • zmodMulEll P ℓ hP x := by
    rw [zsmul_eq_mul]
  rw [h1, h2, map_zsmul]

/-- Coordinatewise cross-modulus embedding `(Fin m → ZMod P) →+ (Fin m → ZMod (P * ℓ))`. -/
def piZModMulEll (m P ℓ : ℕ) (hP : 0 < P) :
    (Fin m → ZMod P) →+ (Fin m → ZMod (P * ℓ)) where
  toFun v i := zmodMulEll P ℓ hP (v i)
  map_zero' := by funext i; exact map_zero (zmodMulEll P ℓ hP)
  map_add' v₁ v₂ := by funext i; exact map_add (zmodMulEll P ℓ hP) (v₁ i) (v₂ i)

/-- **Cross-Modulus Binary-to-Mixed Commuting Square & Exact Subgroup Intersection:**
For `0 < P`, `0 < ℓ`, `d ≤ n`, and any unimodular `M, M_inv : Matrix (Fin n) (Fin n) ℤ`
(`M * M_inv = 1`, `M_inv * M = 1`):
1. `piZModMulEll m P ℓ hP` is injective for every `m`.
2. Commuting square:
   `splitLatInclMod (P * ℓ) M (piZModMulEll d P ℓ hP v) = piZModMulEll n P ℓ hP (splitLatInclMod P M v)`.
3. Exact intersection of ranges inside `Fin n → ZMod (P * ℓ)`:
   `((piZModMulEll n P ℓ hP).comp (splitLatInclMod P M)).range = (splitLatInclMod (P * ℓ) M).range ⊓ (piZModMulEll n P ℓ hP).range`. -/
theorem split_lattice_cross_modulus_square {n d P ℓ : ℕ}
    (hd : d ≤ n) (hP : 0 < P) (hℓ : 0 < ℓ)
    (M M_inv : Matrix (Fin n) (Fin n) ℤ)
    (hMM : M * M_inv = 1) (hM_invM : M_inv * M = 1) :
    Function.Injective (piZModMulEll d P ℓ hP) ∧
    Function.Injective (piZModMulEll n P ℓ hP) ∧
    (∀ v : Fin d → ZMod P,
      splitLatInclMod (P * ℓ) M (piZModMulEll d P ℓ hP v) =
        piZModMulEll n P ℓ hP (splitLatInclMod P M v)) ∧
    ((piZModMulEll n P ℓ hP).comp (splitLatInclMod (d := d) P M)).range =
      (splitLatInclMod (d := d) (P * ℓ) M).range ⊓ (piZModMulEll n P ℓ hP).range := by
  have hinj_m : ∀ m : ℕ, Function.Injective (piZModMulEll m P ℓ hP) := fun m v₁ v₂ h => by
    funext i
    exact zmodMulEll_injective hP hℓ (congrFun h i)
  have hmulVec_comm : ∀ (A : Matrix (Fin n) (Fin n) ℤ) (x : Fin n → ZMod P),
      (A.map (Int.castRingHom (ZMod (P * ℓ)))).mulVec (piZModMulEll n P ℓ hP x) =
        piZModMulEll n P ℓ hP ((A.map (Int.castRingHom (ZMod P))).mulVec x) := fun A x => by
    funext r
    simp only [piZModMulEll, AddMonoidHom.coe_mk, ZeroHom.coe_mk, Matrix.mulVec, dotProduct,
      Matrix.map_apply, map_sum, Int.coe_castRingHom]
    refine Finset.sum_congr rfl fun c _ => (zmodMulEll_intCast_mul hP (A r c) (x c)).symm
  have hcomm : ∀ v : Fin d → ZMod P,
      splitLatInclMod (P * ℓ) M (piZModMulEll d P ℓ hP v) =
        piZModMulEll n P ℓ hP (splitLatInclMod P M v) := fun v => by
    have hpad : (fun k : Fin n => if hk : k.1 < d then piZModMulEll d P ℓ hP v ⟨k.1, hk⟩ else 0) =
        piZModMulEll n P ℓ hP (fun k : Fin n => if hk : k.1 < d then v ⟨k.1, hk⟩ else 0) := by
      funext k
      by_cases hk : k.1 < d
      · simp [hk, piZModMulEll]
      · simp [hk, piZModMulEll, map_zero]
    dsimp only [splitLatInclMod, AddMonoidHom.coe_mk, ZeroHom.coe_mk]
    rw [hpad, hmulVec_comm M]
  have hinter : ((piZModMulEll n P ℓ hP).comp (splitLatInclMod (d := d) P M)).range =
      (splitLatInclMod (d := d) (P * ℓ) M).range ⊓ (piZModMulEll n P ℓ hP).range := by
    ext w
    simp only [AddSubgroup.mem_inf, AddMonoidHom.mem_range, AddMonoidHom.comp_apply]
    constructor
    · rintro ⟨v, rfl⟩
      exact ⟨⟨piZModMulEll d P ℓ hP v, hcomm v⟩, ⟨splitLatInclMod P M v, rfl⟩⟩
    · rintro ⟨⟨u, hu⟩, ⟨y, hy⟩⟩
      let M_inv_Pℓ := M_inv.map (Int.castRingHom (ZMod (P * ℓ)))
      let M_Pℓ := M.map (Int.castRingHom (ZMod (P * ℓ)))
      have hMinv_Pℓ : M_inv_Pℓ * M_Pℓ = 1 := by
        dsimp only [M_inv_Pℓ, M_Pℓ]
        rw [← Matrix.map_mul, hM_invM,
          Matrix.map_one (Int.castRingHom (ZMod (P * ℓ))) (map_zero _) (map_one _)]
      have hpad_u : M_inv_Pℓ.mulVec w =
          (fun k : Fin n => if hk : k.1 < d then u ⟨k.1, hk⟩ else 0) := by
        rw [← hu]
        dsimp only [splitLatInclMod, AddMonoidHom.coe_mk, ZeroHom.coe_mk]
        change M_inv_Pℓ.mulVec (M_Pℓ.mulVec _) = _
        rw [Matrix.mulVec_mulVec, hMinv_Pℓ, Matrix.one_mulVec]
      have hy_img : M_inv_Pℓ.mulVec w =
          piZModMulEll n P ℓ hP ((M_inv.map (Int.castRingHom (ZMod P))).mulVec y) := by
        rw [← hy]
        exact hmulVec_comm M_inv y
      let v : Fin d → ZMod P := fun r =>
        ((M_inv.map (Int.castRingHom (ZMod P))).mulVec y) ⟨r.1, by omega⟩
      have hu_eq : u = piZModMulEll d P ℓ hP v := by
        funext r
        have hEq := congrFun (hpad_u.symm.trans hy_img) ⟨r.1, by omega⟩
        simpa [r.2, piZModMulEll, v] using hEq
      refine ⟨v, ?_⟩
      rw [← hcomm v, ← hu_eq, hu]
  have _ := hMM
  exact ⟨hinj_m d, hinj_m n, hcomm, hinter⟩

end SplitLatticeModExactPart5

end

end IntegralMTBrauer
