-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import IntegralMTBrauer.Defs.MixedTransport
public import IntegralMTBrauer.Defs.C97Interfaces
public import IntegralMTBrauer.C97.C97_Lemma51SequenceBinding
public import IntegralMTBrauer.C97.C97_WireQuotientConservation

import Mathlib.GroupTheory.QuotientGroup.Finite
import Mathlib.Order.Filter.Ultrafilter.Basic
import Mathlib.Topology.Compactness.Compact
import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Tactic

namespace IntegralMTBrauer

@[expose] public section

/-! ### Section 5.1 Finite-to-Limiting Wire Realization & Type-0 Subgroup-Limit Model

Connects concrete bounded-rank mixed-level finite abelian subquotient sequences
(`MixedSubquotSeq NSeq`, in `Type 0`) directly to a limiting `WireOrderSystem` via
`FiniteWireSeqRealization`:
1. `wire_pushforward_id`, `wire_pushforward_size_le`, `wire_pushforward_iso_size`:
   identity pushforward and isomorphism size invariance in any `WireOrderSystem`.
2. `real_restrict_eq_kerState` and `real_restrict_size_eq_of_eventual_eq_sub`:
   identifies limiting subgroup restrictions with kernel states from `real_kerObj` and
   `real_kerState_arrow_iff`, transporting across eventual subgroup equality.
3. `real_quotient_flag_size_sub` (and cast wrapper `real_quotient_flag_size_sub_cast`):
   for ANY `MixedSubquotSeq NSeq` and nested subgroup sequences `G.botSub ≤ Δ ≤ R ≤ G.topSub`,
   proves surjectivity of the limiting quotient, injectivity of the quotient flag inclusion,
   and `size(restrict R X) - size(restrict Δ X) = size(restrict (R/Δ) (q_! X))`.
4. `real_lemma51_translated_square` (and cast wrapper):
   lifts the concrete finite translated square `(lam_bar_m, f₁_m)` on `m ≥ m₀` from
   `lemma51_sequence_min_and_factorization` directly into the limiting `WireOrderSystem`
   together with `W.IsSurj f₁`, `lam_fin = lam_bar ∘ q`, `lam_bar ∘ incl_D' = lowIncl ∘ f₁`,
   and the exact limiting orders `logCard qR = 2 d τ`, `logCard D' = 2 d τ`, `logCard B1 = 2 τ`.
5. `adaptedColWireHom_mem_deltaEmbed_iff`, `kerSub_qB_eq_comap`,
   `pontryaginAnnihilator_ker_qB_eq_adaptedAnnihilator`, `card_AUmodΔ_eq_card_adaptedAnnihilator`,
   and `real_lemma51_reference_packet_cast`:
   realizes the reference packet `AUmodΔ = (Δ + im B) / Δ`, derives `W.IsSurj q_AU`,
   `q ∘ B = i_bar ∘ q_AU`, `i_bar ∘ qR_to_AU = incl_qR`, proves `ker(q ∘ B)` equals two
   independent scaled copies of `u(Δ)`, proves `pontryaginAnnihilator (ker (q ∘ B)) = adaptedAnnihilator`,
   and proves `logCard AUmodΔ = 2 d (B_res + C_res) + 2 (d - r_const) / ν` together with the
   `subgroupLogCardRatio` convergence for `H_ann_fin`.
6. `exists_nontrivial_finiteWireSeqRealization`:
   constructs a genuine non-trivial `Type 0` ultrafilter subgroup-sequence model of
   `WireOrderSystem` + `FiniteWireSeqRealization` on `kSeq m = m + 2`, `NSeq m = m + 2`
   with `W.logCard (realObj (fullSeq 1 NSeq)) = 1`. -/

/-! #### Part 1: Identity Pushforward, Isomorphism Size Invariance, and `MixedSubquotSeq` Lemmas -/

/-- For any wire object `G` whose identity morphism is surjective, `pushforward (idHom G) X = X`. -/
theorem wire_pushforward_id (W : WireOrderSystem) {G : W.Obj}
    (hid : W.IsSurj (W.idHom G)) (X : W.State G) :
    W.pushforward (W.idHom G) X = X := by
  have hle₁ : W.le (W.pushforward (W.idHom G) X) X :=
    (W.arrow_iff_pushforward_le (W.idHom G) hid X X).mp (W.arrow_of_le (W.le_refl X))
  have hle₂ : W.le X (W.pushforward (W.idHom G) X) :=
    W.le_of_arrow_id (W.arrow_pushforward_proj (W.idHom G) hid X)
  exact W.le_antisymm hle₁ hle₂

/-- Surjective pushforward cannot increase limiting size (`size (f_! X) ≤ size X`). -/
theorem wire_pushforward_size_le (W : WireOrderSystem) {G H : W.Obj}
    (f : W.Hom G H) (hf : W.IsSurj f) (X : W.State G) :
    W.size (W.pushforward f X) ≤ W.size X := by
  have hcons := W.size_conservation f hf X
  have hker_nn : 0 ≤ W.size (W.kerState f X) := by
    rw [← W.size_cold (W.kerObj f)]
    exact W.size_mono (W.cold_le _)
  linarith

/-- A wire isomorphism (`ψ ∘ φ = id_G` with `φ, ψ, id_G` surjective) preserves pushforward size. -/
theorem wire_pushforward_iso_size (W : WireOrderSystem) {G H : W.Obj}
    (φ : W.Hom G H) (ψ : W.Hom H G)
    (hφ : W.IsSurj φ) (hψ : W.IsSurj ψ) (hid : W.IsSurj (W.idHom G))
    (hcomp : W.compHom ψ φ = W.idHom G) (X : W.State G) :
    W.size (W.pushforward φ X) = W.size X := by
  have hle₁ : W.size (W.pushforward φ X) ≤ W.size X :=
    wire_pushforward_size_le W φ hφ X
  have hle₂ : W.size X ≤ W.size (W.pushforward φ X) := by
    have hcomp_surj : W.IsSurj (W.compHom ψ φ) := by rwa [hcomp]
    have hback : W.pushforward ψ (W.pushforward φ X) = X := by
      rw [← wire_pushforward_comp W φ ψ hφ hψ hcomp_surj X, hcomp, wire_pushforward_id W hid X]
    calc W.size X = W.size (W.pushforward ψ (W.pushforward φ X)) := by rw [hback]
      _ ≤ W.size (W.pushforward φ X) := wire_pushforward_size_le W ψ hψ _
  exact le_antisymm hle₁ hle₂

private lemma wire_size_eqRec (W : WireOrderSystem) {G H : W.Obj} (h : G = H) (X : W.State G) :
    W.size (h ▸ X) = W.size X := by
  cases h; rfl

theorem MixedSubquotSeq.subIncl_injective {NSeq : ℕ → ℕ} (G : MixedSubquotSeq NSeq)
    (K : ∀ m, AddSubgroup (Fin G.rank → ZMod (NSeq m)))
    (hbot : ∀ m, G.botSub m ≤ K m) (htop : ∀ m, K m ≤ G.topSub m) (m : ℕ) :
    Function.Injective (G.subIncl K hbot htop m) := by
  rw [injective_iff_map_eq_zero]
  intro z hz
  induction z using QuotientAddGroup.induction_on with | H x =>
  change QuotientAddGroup.mk' ((G.botSub m).addSubgroupOf (G.topSub m)) ⟨x.1, htop m x.2⟩ = 0 at hz
  have hx : x.1 ∈ G.botSub m :=
    (QuotientAddGroup.eq_zero_iff (⟨x.1, htop m x.2⟩ : G.topSub m)).mp hz
  exact (QuotientAddGroup.eq_zero_iff x).mpr hx

theorem MixedSubquotSeq.quotMk_surjective {NSeq : ℕ → ℕ} (G : MixedSubquotSeq NSeq)
    (K : ∀ m, AddSubgroup (Fin G.rank → ZMod (NSeq m)))
    (hbot : ∀ m, G.botSub m ≤ K m) (htop : ∀ m, K m ≤ G.topSub m) (m : ℕ) :
    Function.Surjective (G.quotMk K hbot htop m) := by
  intro y
  induction y using QuotientAddGroup.induction_on with | H x =>
  exact ⟨QuotientAddGroup.mk' ((G.botSub m).addSubgroupOf (G.topSub m)) x, rfl⟩

theorem MixedSubquotSeq.kerSub_quotMk {NSeq : ℕ → ℕ} (G : MixedSubquotSeq NSeq)
    (K : ∀ m, AddSubgroup (Fin G.rank → ZMod (NSeq m)))
    (hbot : ∀ m, G.botSub m ≤ K m) (htop : ∀ m, K m ≤ G.topSub m) (m : ℕ) :
    G.kerSub (G.quotMk K hbot htop) m = K m := by
  ext y
  simp only [MixedSubquotSeq.kerSub, AddSubgroup.mem_map, AddSubgroup.mem_comap,
    AddMonoidHom.mem_ker, AddSubgroup.coe_subtype]
  constructor
  · rintro ⟨x, hx, rfl⟩
    exact (QuotientAddGroup.eq_zero_iff x).mp hx
  · intro hy
    refine ⟨⟨y, htop m hy⟩, ?_, rfl⟩
    exact (QuotientAddGroup.eq_zero_iff (⟨y, htop m hy⟩ : G.topSub m)).mpr hy

/-! #### Part 2: Kernel-State Identification and Finite-to-Limiting Flag Subtraction -/

/-- For any eventually surjective homomorphism sequence `f`, the realized restriction along
`G.kerIncl f` equals the transported `kerState` of `realHom f`. -/
theorem real_restrict_eq_kerState {W : WireOrderSystem} {kSeq : ℕ → ℝ} {NSeq : ℕ → ℕ}
    (real : FiniteWireSeqRealization W kSeq NSeq)
    {G H : MixedSubquotSeq NSeq}
    (f : ∀ m, G.carrier m →+ H.carrier m)
    (hf : ∃ m₀ : ℕ, ∀ m, m₀ ≤ m → Function.Surjective (f m))
    (X : W.State (real.realObj G)) :
    W.restrict (real.realHom (G.kerIncl f)) X =
      real.real_kerObj f hf ▸ W.kerState (real.realHom f) X := by
  have hinj : W.IsInj (real.realHom (G.kerIncl f)) :=
    real.realHom_inj (G.kerIncl f) ⟨0, fun m _ => G.subIncl_injective _ _ _ m⟩
  set Z_ker : W.State (real.realObj (G.kerSeq f)) :=
    real.real_kerObj f hf ▸ W.kerState (real.realHom f) X
  set Z_res : W.State (real.realObj (G.kerSeq f)) :=
    W.restrict (real.realHom (G.kerIncl f)) X
  have hle₁ : W.le Z_res Z_ker :=
    (real.real_kerState_arrow_iff f hf X Z_res).mpr
      (W.arrow_restrict_incl (real.realHom (G.kerIncl f)) hinj X)
  have hle₂ : W.le Z_ker Z_res := by
    apply W.le_of_arrow_id
    rw [W.arrow_restrict_iff (real.realHom (G.kerIncl f)) hinj, W.compHom_id]
    exact (real.real_kerState_arrow_iff f hf X Z_ker).mp (W.le_refl Z_ker)
  exact W.le_antisymm hle₁ hle₂

private def subquotEqHom {NSeq : ℕ → ℕ} {G : MixedSubquotSeq NSeq}
    {K₁ K₂ : ∀ m, AddSubgroup (Fin G.rank → ZMod (NSeq m))}
    {hbot₁ : ∀ m, G.botSub m ≤ K₁ m} {htop₁ : ∀ m, K₁ m ≤ G.topSub m}
    {hbot₂ : ∀ m, G.botSub m ≤ K₂ m} {htop₂ : ∀ m, K₂ m ≤ G.topSub m}
    {m : ℕ} (h : K₁ m = K₂ m) :
    (G.subSeq K₁ hbot₁ htop₁).carrier m →+ (G.subSeq K₂ hbot₂ htop₂).carrier m :=
  QuotientAddGroup.lift ((G.botSub m).addSubgroupOf (K₁ m))
    ((QuotientAddGroup.mk' ((G.botSub m).addSubgroupOf (K₂ m))).comp
      { toFun := fun x => ⟨x.1, h ▸ x.2⟩
        map_zero' := by apply Subtype.ext; rfl
        map_add' := fun _ _ => by apply Subtype.ext; rfl })
    (fun x hx => (QuotientAddGroup.eq_zero_iff _).mpr hx)

/-- If `G.kerSub f m = K m` eventually and `f` is eventually surjective, then restricting `X`
along `G.subIncl K` has the exact same limiting size as `kerState (realHom f) X`. -/
theorem real_restrict_size_eq_of_eventual_eq_sub {W : WireOrderSystem} {kSeq : ℕ → ℝ} {NSeq : ℕ → ℕ}
    (real : FiniteWireSeqRealization W kSeq NSeq)
    {G H : MixedSubquotSeq NSeq}
    (f : ∀ m, G.carrier m →+ H.carrier m)
    (hf : ∃ m₀ : ℕ, ∀ m, m₀ ≤ m → Function.Surjective (f m))
    (K : ∀ m, AddSubgroup (Fin G.rank → ZMod (NSeq m)))
    (hbot : ∀ m, G.botSub m ≤ K m) (htop : ∀ m, K m ≤ G.topSub m)
    (hK : ∃ m₁ : ℕ, ∀ m, m₁ ≤ m → G.kerSub f m = K m)
    (X : W.State (real.realObj G)) :
    W.size (W.restrict (real.realHom (G.subIncl K hbot htop)) X) =
      W.size (W.kerState (real.realHom f) X) := by
  classical
  rcases hK with ⟨m₁, hm₁⟩
  let e_to : ∀ m, (G.kerSeq f).carrier m →+ (G.subSeq K hbot htop).carrier m := fun m =>
    if h : G.kerSub f m = K m then subquotEqHom h else 0
  let e_inv : ∀ m, (G.subSeq K hbot htop).carrier m →+ (G.kerSeq f).carrier m := fun m =>
    if h : G.kerSub f m = K m then subquotEqHom h.symm else 0
  let φ := real.realHom e_to
  let ψ := real.realHom e_inv
  let i_K := real.realHom (G.subIncl K hbot htop)
  let i_ker := real.realHom (G.kerIncl f)
  have hφ_surj : W.IsSurj φ := real.realHom_surj e_to ⟨m₁, fun m hm => by
    intro y
    induction y using QuotientAddGroup.induction_on with | H y =>
    have hEq := hm₁ m hm
    have hy' : y.1 ∈ G.kerSub f m := hEq.symm ▸ y.2
    refine ⟨QuotientAddGroup.mk' _ ⟨y.1, hy'⟩, ?_⟩
    simp only [e_to, hEq, ↓reduceDIte, subquotEqHom]
    rfl⟩
  have hψ_surj : W.IsSurj ψ := real.realHom_surj e_inv ⟨m₁, fun m hm => by
    intro x
    induction x using QuotientAddGroup.induction_on with | H x =>
    have hEq := hm₁ m hm
    have hx' : x.1 ∈ K m := hEq ▸ x.2
    refine ⟨QuotientAddGroup.mk' _ ⟨x.1, hx'⟩, ?_⟩
    simp only [e_inv, hEq, ↓reduceDIte, subquotEqHom]
    rfl⟩
  have hid_ker : W.IsSurj (W.idHom (real.realObj (G.kerSeq f))) := by
    rw [← real.realHom_id]
    exact real.realHom_surj _ ⟨0, fun _ _ => Function.surjective_id⟩
  have hid_K : W.IsSurj (W.idHom (real.realObj (G.subSeq K hbot htop))) := by
    rw [← real.realHom_id]
    exact real.realHom_surj _ ⟨0, fun _ _ => Function.surjective_id⟩
  have hψφ : W.compHom ψ φ = W.idHom (real.realObj (G.kerSeq f)) := by
    rw [← real.realHom_comp, ← real.realHom_id]
    refine real.realHom_eventual_eq _ _ ⟨m₁, fun m hm => ?_⟩
    apply AddMonoidHom.ext; intro x
    induction x using QuotientAddGroup.induction_on with | H x =>
    simp only [AddMonoidHom.id_apply, e_to, e_inv, hm₁ m hm, ↓reduceDIte, subquotEqHom]
    rfl
  have hφψ : W.compHom φ ψ = W.idHom (real.realObj (G.subSeq K hbot htop)) := by
    rw [← real.realHom_comp, ← real.realHom_id]
    refine real.realHom_eventual_eq _ _ ⟨m₁, fun m hm => ?_⟩
    apply AddMonoidHom.ext; intro x
    induction x using QuotientAddGroup.induction_on with | H x =>
    simp only [AddMonoidHom.id_apply, e_to, e_inv, hm₁ m hm, ↓reduceDIte, subquotEqHom]
    rfl
  have hiK_φ : W.compHom i_K φ = i_ker := by
    rw [← real.realHom_comp]
    refine real.realHom_eventual_eq _ _ ⟨m₁, fun m hm => ?_⟩
    apply AddMonoidHom.ext; intro x
    induction x using QuotientAddGroup.induction_on with | H x =>
    simp only [e_to, hm₁ m hm, ↓reduceDIte, subquotEqHom,
      MixedSubquotSeq.subIncl, MixedSubquotSeq.kerIncl]
    rfl
  have hiker_ψ : W.compHom i_ker ψ = i_K := by
    rw [← real.realHom_comp]
    refine real.realHom_eventual_eq _ _ ⟨m₁, fun m hm => ?_⟩
    apply AddMonoidHom.ext; intro x
    induction x using QuotientAddGroup.induction_on with | H x =>
    simp only [e_inv, hm₁ m hm, ↓reduceDIte, subquotEqHom,
      MixedSubquotSeq.subIncl, MixedSubquotSeq.kerIncl]
    rfl
  have hiK_inj : W.IsInj i_K :=
    real.realHom_inj (G.subIncl K hbot htop) ⟨0, fun m _ => G.subIncl_injective K hbot htop m⟩
  have hiker_inj : W.IsInj i_ker :=
    real.realHom_inj (G.kerIncl f) ⟨0, fun m _ => G.subIncl_injective _ _ _ m⟩
  set Z_K := W.restrict i_K X
  set Z_ker := W.restrict i_ker X
  have hle_φ : W.le (W.pushforward φ Z_ker) Z_K := by
    apply (W.arrow_iff_pushforward_le φ hφ_surj Z_ker Z_K).mp
    rw [W.arrow_restrict_iff i_K hiK_inj, hiK_φ]
    exact W.arrow_restrict_incl i_ker hiker_inj X
  have hle_ψ : W.le (W.pushforward ψ Z_K) Z_ker := by
    apply (W.arrow_iff_pushforward_le ψ hψ_surj Z_K Z_ker).mp
    rw [W.arrow_restrict_iff i_ker hiker_inj, hiker_ψ]
    exact W.arrow_restrict_incl i_K hiK_inj X
  have hsize_le₁ : W.size Z_ker ≤ W.size Z_K := by
    rw [← wire_pushforward_iso_size W φ ψ hφ_surj hψ_surj hid_ker hψφ Z_ker]
    exact W.size_mono hle_φ
  have hsize_le₂ : W.size Z_K ≤ W.size Z_ker := by
    rw [← wire_pushforward_iso_size W ψ φ hψ_surj hφ_surj hid_K hφψ Z_K]
    exact W.size_mono hle_ψ
  have hsize_eq : W.size Z_K = W.size Z_ker := le_antisymm hsize_le₂ hsize_le₁
  rw [hsize_eq]
  change W.size (W.restrict (real.realHom (G.kerIncl f)) X) = _
  rw [real_restrict_eq_kerState real f hf X, wire_size_eqRec W (real.real_kerObj f hf)]

/-- **Finite-to-Limiting Quotient Flag Size-Difference Theorem (`v1` lines 2026–2043):**
For ANY `G : MixedSubquotSeq NSeq` and nested subgroup sequences `G.botSub ≤ Δ ≤ K ≤ G.topSub`
(no coprimality needed), proves from `FiniteWireSeqRealization` + `wire_quotient_kernel_size_sub`:
1. `q := realHom (G.quotMk Δ)` is surjective,
2. `incl_Q := realHom ((G.quotSeq Δ).subIncl K)` is injective,
3. `size (restrict K X) - size (restrict Δ X) = size (restrict incl_Q (q_! X))`. -/
theorem real_quotient_flag_size_sub {W : WireOrderSystem} {kSeq : ℕ → ℝ} {NSeq : ℕ → ℕ}
    (real : FiniteWireSeqRealization W kSeq NSeq)
    (G : MixedSubquotSeq NSeq)
    (Δ K : ∀ m, AddSubgroup (Fin G.rank → ZMod (NSeq m)))
    (hbotΔ : ∀ m, G.botSub m ≤ Δ m) (hΔK : ∀ m, Δ m ≤ K m) (hKtop : ∀ m, K m ≤ G.topSub m)
    (X : W.State (real.realObj G)) :
    let hΔtop : ∀ m, Δ m ≤ G.topSub m := fun m => (hΔK m).trans (hKtop m)
    let hbotK : ∀ m, G.botSub m ≤ K m := fun m => (hbotΔ m).trans (hΔK m)
    let GmodΔ := G.quotSeq Δ hbotΔ hΔtop
    let q := real.realHom (G.quotMk Δ hbotΔ hΔtop)
    let incl_Q := real.realHom (GmodΔ.subIncl K hΔK hKtop)
    W.IsSurj q ∧
    W.IsInj incl_Q ∧
    W.size (W.restrict (real.realHom (G.subIncl K hbotK hKtop)) X) -
      W.size (W.restrict (real.realHom (G.subIncl Δ hbotΔ hΔtop)) X) =
      W.size (W.restrict incl_Q (W.pushforward q X)) := by
  intro hΔtop hbotK GmodΔ q incl_Q
  let q_fin := G.quotMk Δ hbotΔ hΔtop
  let t_fin := GmodΔ.quotMk K hΔK hKtop
  let p_fin : ∀ m, G.carrier m →+ (GmodΔ.quotSeq K hΔK hKtop).carrier m :=
    fun m => (t_fin m).comp (q_fin m)
  have hq_surj_fin : ∃ m₀ : ℕ, ∀ m, m₀ ≤ m → Function.Surjective (q_fin m) :=
    ⟨0, fun m _ => G.quotMk_surjective Δ hbotΔ hΔtop m⟩
  have ht_surj_fin : ∃ m₀ : ℕ, ∀ m, m₀ ≤ m → Function.Surjective (t_fin m) :=
    ⟨0, fun m _ => GmodΔ.quotMk_surjective K hΔK hKtop m⟩
  have hp_surj_fin : ∃ m₀ : ℕ, ∀ m, m₀ ≤ m → Function.Surjective (p_fin m) :=
    ⟨0, fun m _ => (GmodΔ.quotMk_surjective K hΔK hKtop m).comp (G.quotMk_surjective Δ hbotΔ hΔtop m)⟩
  have hq_surj : W.IsSurj q := real.realHom_surj q_fin hq_surj_fin
  have ht_surj : W.IsSurj (real.realHom t_fin) := real.realHom_surj t_fin ht_surj_fin
  have hp_eq : real.realHom p_fin = W.compHom (real.realHom t_fin) q :=
    real.realHom_comp q_fin t_fin
  have hp_surj : W.IsSurj (W.compHom (real.realHom t_fin) q) := by
    rw [← hp_eq]
    exact real.realHom_surj p_fin hp_surj_fin
  have hincl_Q : W.IsInj incl_Q :=
    real.realHom_inj (GmodΔ.subIncl K hΔK hKtop) ⟨0, fun m _ => GmodΔ.subIncl_injective K hΔK hKtop m⟩
  have hker_p : ∀ m, G.kerSub p_fin m = K m := fun m => by
    ext y
    simp only [MixedSubquotSeq.kerSub, AddSubgroup.mem_map, AddSubgroup.mem_comap,
      AddMonoidHom.mem_ker, AddSubgroup.coe_subtype, p_fin, AddMonoidHom.comp_apply]
    constructor
    · rintro ⟨x, hx, rfl⟩
      have hx' : QuotientAddGroup.mk' ((K m).addSubgroupOf (G.topSub m)) x = 0 := hx
      exact (QuotientAddGroup.eq_zero_iff x).mp hx'
    · intro hy
      refine ⟨⟨y, hKtop m hy⟩, ?_, rfl⟩
      change QuotientAddGroup.mk' ((K m).addSubgroupOf (G.topSub m)) ⟨y, hKtop m hy⟩ = 0
      exact (QuotientAddGroup.eq_zero_iff (⟨y, hKtop m hy⟩ : G.topSub m)).mpr hy
  have hbig : W.size (W.restrict (real.realHom (G.subIncl K hbotK hKtop)) X) =
      W.size (W.kerState (W.compHom (real.realHom t_fin) q) X) := by
    rw [← hp_eq]
    exact real_restrict_size_eq_of_eventual_eq_sub real p_fin hp_surj_fin K hbotK hKtop
      ⟨0, fun m _ => hker_p m⟩ X
  have hsmall : W.size (W.restrict (real.realHom (G.subIncl Δ hbotΔ hΔtop)) X) =
      W.size (W.kerState q X) :=
    real_restrict_size_eq_of_eventual_eq_sub real q_fin hq_surj_fin Δ hbotΔ hΔtop
      ⟨0, fun m _ => G.kerSub_quotMk Δ hbotΔ hΔtop m⟩ X
  have hquot : W.size (W.restrict incl_Q (W.pushforward q X)) =
      W.size (W.kerState (real.realHom t_fin) (W.pushforward q X)) :=
    real_restrict_size_eq_of_eventual_eq_sub real t_fin ht_surj_fin K hΔK hKtop
      ⟨0, fun m _ => GmodΔ.kerSub_quotMk K hΔK hKtop m⟩ (W.pushforward q X)
  refine ⟨hq_surj, hincl_Q, ?_⟩
  rw [hbig, hsmall, hquot]
  exact wire_quotient_kernel_size_sub W q (real.realHom t_fin) hq_surj ht_surj hp_surj X

/-- Cast-transported version of `real_quotient_flag_size_sub` for objects identified with
`real.realObj ...` via equalities `hA, hHbig, hHsmall`. -/
theorem real_quotient_flag_size_sub_cast {W : WireOrderSystem} {kSeq : ℕ → ℝ} {NSeq : ℕ → ℕ}
    (real : FiniteWireSeqRealization W kSeq NSeq)
    (G : MixedSubquotSeq NSeq)
    (Δ K : ∀ m, AddSubgroup (Fin G.rank → ZMod (NSeq m)))
    (hbotΔ : ∀ m, G.botSub m ≤ Δ m) (hΔK : ∀ m, Δ m ≤ K m) (hKtop : ∀ m, K m ≤ G.topSub m)
    {A H_big H_small : W.Obj}
    (incl_big : W.Hom H_big A) (incl_small : W.Hom H_small A)
    (hA : A = real.realObj G)
    (hHbig : H_big = real.realObj (G.subSeq K (fun m => (hbotΔ m).trans (hΔK m)) hKtop))
    (hHsmall : H_small = real.realObj (G.subSeq Δ hbotΔ (fun m => (hΔK m).trans (hKtop m))))
    (hincl_big : W.castHom hHbig hA incl_big =
      real.realHom (G.subIncl K (fun m => (hbotΔ m).trans (hΔK m)) hKtop))
    (hincl_small : W.castHom hHsmall hA incl_small =
      real.realHom (G.subIncl Δ hbotΔ (fun m => (hΔK m).trans (hKtop m))))
    (X : W.State A) :
    let hΔtop : ∀ m, Δ m ≤ G.topSub m := fun m => (hΔK m).trans (hKtop m)
    let GmodΔ := G.quotSeq Δ hbotΔ hΔtop
    let q : W.Hom A (real.realObj GmodΔ) :=
      W.castHom hA.symm rfl (real.realHom (G.quotMk Δ hbotΔ hΔtop))
    let incl_Q := real.realHom (GmodΔ.subIncl K hΔK hKtop)
    W.IsSurj q ∧
    W.IsInj incl_Q ∧
    W.size (W.restrict incl_big X) - W.size (W.restrict incl_small X) =
      W.size (W.restrict incl_Q (W.pushforward q X)) := by
  cases hA
  cases hHbig
  cases hHsmall
  change incl_big = _ at hincl_big
  change incl_small = _ at hincl_small
  subst hincl_big
  subst hincl_small
  exact real_quotient_flag_size_sub real G Δ K hbotΔ hΔK hKtop X

/-! #### Part 3: Lifting the Finite Lemma 5.1 Translated Square & Log-Orders into `W` -/

private def quotWireEquivSubquot {n N : ℕ} (Δ : AddSubgroup (WireAmbient n N)) :
    let Δ_fin : AddSubgroup (Fin (2 * n) → ZMod N) := Δ.map (wireAmbientToFin n N).toAddMonoidHom
    (WireAmbient n N ⧸ Δ) ≃+
      ((⊤ : AddSubgroup (Fin (2 * n) → ZMod N)) ⧸ Δ_fin.addSubgroupOf ⊤) := by
  intro Δ_fin
  let toF : (WireAmbient n N ⧸ Δ) →+
      ((⊤ : AddSubgroup (Fin (2 * n) → ZMod N)) ⧸ Δ_fin.addSubgroupOf ⊤) :=
    QuotientAddGroup.lift Δ
      ((QuotientAddGroup.mk' (Δ_fin.addSubgroupOf ⊤)).comp
        { toFun := fun x => ⟨wireAmbientToFin n N x, trivial⟩
          map_zero' := by apply Subtype.ext; simp
          map_add' := fun a b => by apply Subtype.ext; simp })
      (fun x hx => (QuotientAddGroup.eq_zero_iff _).mpr ⟨x, hx, rfl⟩)
  let invF : ((⊤ : AddSubgroup (Fin (2 * n) → ZMod N)) ⧸ Δ_fin.addSubgroupOf ⊤) →+
      (WireAmbient n N ⧸ Δ) :=
    QuotientAddGroup.lift (Δ_fin.addSubgroupOf ⊤)
      ((QuotientAddGroup.mk' Δ).comp
        { toFun := fun v => (wireAmbientToFin n N).symm v.1
          map_zero' := by simp
          map_add' := fun a b => by simp })
      (fun v hv => by
        rcases hv with ⟨x, hx, hxv⟩
        change wireAmbientToFin n N x = v.1 at hxv
        change QuotientAddGroup.mk' Δ ((wireAmbientToFin n N).symm v.1) = 0
        rw [← hxv, AddEquiv.symm_apply_apply]
        exact (QuotientAddGroup.eq_zero_iff x).mpr hx)
  exact
    { toFun := toF
      invFun := invF
      left_inv := fun z => by
        induction z using QuotientAddGroup.induction_on with | H x =>
        change QuotientAddGroup.mk' Δ ((wireAmbientToFin n N).symm (wireAmbientToFin n N x)) =
          QuotientAddGroup.mk' Δ x
        rw [AddEquiv.symm_apply_apply]
      right_inv := fun z => by
        induction z using QuotientAddGroup.induction_on with | H v =>
        change QuotientAddGroup.mk' (Δ_fin.addSubgroupOf ⊤)
            ⟨wireAmbientToFin n N ((wireAmbientToFin n N).symm v.1), trivial⟩ =
          QuotientAddGroup.mk' (Δ_fin.addSubgroupOf ⊤) v
        congr 1; apply Subtype.ext; exact (wireAmbientToFin n N).apply_symm_apply v.1
      map_add' := toF.map_add }

private noncomputable def mapQuotEquivSubquot {n N : ℕ} (Δ R : AddSubgroup (WireAmbient n N)) :
    let Δ_fin : AddSubgroup (Fin (2 * n) → ZMod N) := Δ.map (wireAmbientToFin n N).toAddMonoidHom
    let R_fin : AddSubgroup (Fin (2 * n) → ZMod N) := R.map (wireAmbientToFin n N).toAddMonoidHom
    ↥(R.map (QuotientAddGroup.mk' Δ)) ≃+
      (↥(Δ_fin ⊔ R_fin) ⧸ Δ_fin.addSubgroupOf (Δ_fin ⊔ R_fin)) := by
  intro Δ_fin R_fin
  let toF : ↥(R.map (QuotientAddGroup.mk' Δ)) →+
      (↥(Δ_fin ⊔ R_fin) ⧸ Δ_fin.addSubgroupOf (Δ_fin ⊔ R_fin)) :=
    { toFun := fun z =>
        let r := Classical.choose z.2
        have hr : r ∈ R := (Classical.choose_spec z.2).1
        QuotientAddGroup.mk' (Δ_fin.addSubgroupOf (Δ_fin ⊔ R_fin))
          ⟨wireAmbientToFin n N r, AddSubgroup.mem_sup_right ⟨r, hr, rfl⟩⟩
      map_zero' := by
        have hspec := Classical.choose_spec (AddSubgroup.zero_mem (R.map (QuotientAddGroup.mk' Δ)))
        have h0 : Classical.choose (AddSubgroup.zero_mem (R.map (QuotientAddGroup.mk' Δ))) ∈ Δ :=
          (QuotientAddGroup.eq_zero_iff _).mp hspec.2
        exact (QuotientAddGroup.eq_zero_iff _).mpr ⟨_, h0, rfl⟩
      map_add' := fun a b => by
        set ra := Classical.choose a.2
        set rb := Classical.choose b.2
        set rab := Classical.choose (a + b).2
        have ha := (Classical.choose_spec a.2).2
        have hb := (Classical.choose_spec b.2).2
        have hab : QuotientAddGroup.mk' Δ rab = a.1 + b.1 := (Classical.choose_spec (a + b).2).2
        have hq : QuotientAddGroup.mk' Δ rab = QuotientAddGroup.mk' Δ (ra + rb) := by
          rw [map_add, ha, hb]; exact hab
        have hdiff : -(ra + rb) + rab ∈ Δ := (QuotientAddGroup.eq).mp hq.symm
        change QuotientAddGroup.mk (⟨wireAmbientToFin n N rab, _⟩ : ↥(Δ_fin ⊔ R_fin)) =
          QuotientAddGroup.mk (⟨wireAmbientToFin n N ra, _⟩ : ↥(Δ_fin ⊔ R_fin)) +
          QuotientAddGroup.mk (⟨wireAmbientToFin n N rb, _⟩ : ↥(Δ_fin ⊔ R_fin))
        rw [← QuotientAddGroup.mk_add, QuotientAddGroup.eq]
        refine ⟨-rab + (ra + rb), ?_, ?_⟩
        · have heq : -rab + (ra + rb) = -(-(ra + rb) + rab) := by abel
          rw [heq]; exact Δ.neg_mem hdiff
        · change wireAmbientToFin n N (-rab + (ra + rb)) =
            -(wireAmbientToFin n N rab) + (wireAmbientToFin n N ra + wireAmbientToFin n N rb)
          simp only [map_add, map_neg] }
  let invF : (↥(Δ_fin ⊔ R_fin) ⧸ Δ_fin.addSubgroupOf (Δ_fin ⊔ R_fin)) →+
      ↥(R.map (QuotientAddGroup.mk' Δ)) :=
    QuotientAddGroup.lift (Δ_fin.addSubgroupOf (Δ_fin ⊔ R_fin))
      { toFun := fun v =>
          ⟨QuotientAddGroup.mk' Δ ((wireAmbientToFin n N).symm v.1), by
            rcases AddSubgroup.mem_sup.mp v.2 with ⟨a, ⟨x, hx, rfl⟩, b, ⟨r, hr, rfl⟩, hv⟩
            rw [← hv, map_add]
            change QuotientAddGroup.mk' Δ
                ((wireAmbientToFin n N).symm (wireAmbientToFin n N x) +
                 (wireAmbientToFin n N).symm (wireAmbientToFin n N r)) ∈ _
            rw [AddEquiv.symm_apply_apply, AddEquiv.symm_apply_apply, map_add,
              QuotientAddGroup.mk'_apply, (QuotientAddGroup.eq_zero_iff x).mpr hx, zero_add]
            exact ⟨r, hr, rfl⟩⟩
        map_zero' := by apply Subtype.ext; simp
        map_add' := fun a b => by apply Subtype.ext; simp }
      (fun v hv => by
        rcases hv with ⟨x, hx, hxv⟩
        change wireAmbientToFin n N x = v.1 at hxv
        apply Subtype.ext
        change QuotientAddGroup.mk' Δ ((wireAmbientToFin n N).symm v.1) = 0
        rw [← hxv, AddEquiv.symm_apply_apply]
        exact (QuotientAddGroup.eq_zero_iff x).mpr hx)
  exact
    { toFun := toF
      invFun := invF
      left_inv := fun z => by
        apply Subtype.ext
        change QuotientAddGroup.mk' Δ ((wireAmbientToFin n N).symm (wireAmbientToFin n N (Classical.choose z.2))) = z.1
        rw [AddEquiv.symm_apply_apply]
        exact (Classical.choose_spec z.2).2
      right_inv := fun z => by
        induction z using QuotientAddGroup.induction_on with | H v =>
        have hv_mem : QuotientAddGroup.mk' Δ ((wireAmbientToFin n N).symm v.1) ∈
            R.map (QuotientAddGroup.mk' Δ) := (invF (QuotientAddGroup.mk' _ v)).2
        change toF ⟨QuotientAddGroup.mk' Δ ((wireAmbientToFin n N).symm v.1), hv_mem⟩ =
          QuotientAddGroup.mk' (Δ_fin.addSubgroupOf (Δ_fin ⊔ R_fin)) v
        set r := Classical.choose hv_mem
        have hr_eq : QuotientAddGroup.mk' Δ r = QuotientAddGroup.mk' Δ ((wireAmbientToFin n N).symm v.1) :=
          (Classical.choose_spec hv_mem).2
        have hdiff : -r + (wireAmbientToFin n N).symm v.1 ∈ Δ := (QuotientAddGroup.eq).mp hr_eq
        change QuotientAddGroup.mk (⟨wireAmbientToFin n N r, _⟩ : ↥(Δ_fin ⊔ R_fin)) =
          QuotientAddGroup.mk v
        rw [QuotientAddGroup.eq]
        refine ⟨-r + (wireAmbientToFin n N).symm v.1, hdiff, ?_⟩
        change wireAmbientToFin n N (-r + (wireAmbientToFin n N).symm v.1) = -(wireAmbientToFin n N r) + v.1
        simp [map_add, map_neg]
      map_add' := toF.map_add }

private def subZModProdEquiv {N : ℕ} (B₁ : AddSubgroup (ZMod N × ZMod N)) :
    let B1_fin : AddSubgroup (Fin 2 → ZMod N) := B₁.map (zmodProdToFin N).toAddMonoidHom
    ↥B₁ ≃+ (↥B1_fin ⧸ (⊥ : AddSubgroup (Fin 2 → ZMod N)).addSubgroupOf B1_fin) := by
  intro B1_fin
  let toF : ↥B₁ →+ (↥B1_fin ⧸ (⊥ : AddSubgroup (Fin 2 → ZMod N)).addSubgroupOf B1_fin) :=
    (QuotientAddGroup.mk' ((⊥ : AddSubgroup (Fin 2 → ZMod N)).addSubgroupOf B1_fin)).comp
      { toFun := fun x => ⟨zmodProdToFin N x.1, ⟨x.1, x.2, rfl⟩⟩
        map_zero' := by apply Subtype.ext; simp
        map_add' := fun a b => by apply Subtype.ext; simp }
  let invF : (↥B1_fin ⧸ (⊥ : AddSubgroup (Fin 2 → ZMod N)).addSubgroupOf B1_fin) →+ ↥B₁ :=
    QuotientAddGroup.lift ((⊥ : AddSubgroup (Fin 2 → ZMod N)).addSubgroupOf B1_fin)
      { toFun := fun v => ⟨(zmodProdToFin N).symm v.1, by
          rcases v.2 with ⟨x, hx, hxv⟩
          change zmodProdToFin N x = v.1 at hxv
          rw [← hxv, AddEquiv.symm_apply_apply]
          exact hx⟩
        map_zero' := by apply Subtype.ext; simp
        map_add' := fun a b => by apply Subtype.ext; simp }
      (fun v hv => by
        apply Subtype.ext
        have hv0 : v.1 = 0 := AddSubgroup.mem_bot.mp hv
        change (zmodProdToFin N).symm v.1 = 0
        rw [hv0, map_zero])
  exact
    { toFun := toF
      invFun := invF
      left_inv := fun x => by
        apply Subtype.ext
        change (zmodProdToFin N).symm (zmodProdToFin N x.1) = x.1
        exact (zmodProdToFin N).symm_apply_apply x.1
      right_inv := fun z => by
        induction z using QuotientAddGroup.induction_on with | H v =>
        change QuotientAddGroup.mk' ((⊥ : AddSubgroup (Fin 2 → ZMod N)).addSubgroupOf B1_fin)
            ⟨zmodProdToFin N ((zmodProdToFin N).symm v.1), _⟩ =
          QuotientAddGroup.mk' ((⊥ : AddSubgroup (Fin 2 → ZMod N)).addSubgroupOf B1_fin) v
        congr 1; apply Subtype.ext; exact (zmodProdToFin N).apply_symm_apply v.1
      map_add' := toF.map_add }

/-- **Finite-to-Limiting Translated Square & Exact Log-Orders (`v1` lines 2026–2043, 2108–2123):**
Lifts the tail factorization `(lam_bar_m, f₁_m)` from `lemma51_sequence_min_and_factorization`
into the limiting `WireOrderSystem` via `FiniteWireSeqRealization` on `MixedSubquotSeq NSeq`,
proving `lam_fin = lam_bar ∘ q`, `W.IsSurj f₁`, `lam_bar ∘ incl_D' = lowIncl ∘ f₁`, and
`W.logCard qR = 2 d τ`, `W.logCard D' = 2 d τ`, `W.logCard B1 = 2 τ`. -/
theorem real_lemma51_translated_square
    {W : WireOrderSystem} {d n : ℕ} {B_res C_res ν τ : ℝ} {weight : ℕ}
    (hν : 0 < ν) (hτB : τ < B_res)
    (lam : (Fin n → ℤ) →ₗ[ℤ] ℤ)
    (ℓSeq : ℕ → ℕ) (hprime : ∀ m, Nat.Prime (ℓSeq m))
    (D_adapt : ℕ → ℕ) (hcop2 : ∀ m, Nat.Coprime (D_adapt m) 2)
    (bSeq colSeq : ℕ → Fin d → (Fin n → ℤ))
    (hdual : ∀ m (k j : Fin d),
      Finset.univ.sum (fun i : Fin n => colSeq m k i * bSeq m j i) =
        if k = j then (D_adapt m : ℤ) else 0)
    (ΔSeq : ∀ m, Submodule (ZMod (ℓSeq m)) (Fin n → ZMod (ℓSeq m)))
    (γSeq : ℕ → Matrix (Fin n) (Fin n) ℤ_[2])
    (tSeq : ℕ → ℕ) (m₀ : ℕ)
    (real : FiniteWireSeqRealization W
      (fun m => (Nat.ceil ((ℓSeq m : ℝ) ^ ν) : ℝ))
      (fun m => mixedWireMod B_res C_res weight (Nat.ceil ((ℓSeq m : ℝ) ^ ν) : ℝ) (ℓSeq m)))
    (hlim_qR_num : Filter.Tendsto
      (fun m => (2 * (d : ℝ) * (Nat.floor (τ * Real.logb 2 (Nat.ceil ((ℓSeq m : ℝ) ^ ν) : ℝ)) : ℝ)) *
        Real.log 2 / Real.log (Nat.ceil ((ℓSeq m : ℝ) ^ ν) : ℝ))
      Filter.atTop (nhds (2 * (d : ℝ) * τ)))
    (hlim_B1_num : Filter.Tendsto
      (fun m => (2 * ((Nat.floor (τ * Real.logb 2 (Nat.ceil ((ℓSeq m : ℝ) ^ ν) : ℝ)) - tSeq m : ℕ) : ℝ)) *
        Real.log 2 / Real.log (Nat.ceil ((ℓSeq m : ℝ) ^ ν) : ℝ))
      Filter.atTop (nhds (2 * τ)))
    (hseq_fac :
      let kSeq : ℕ → ℝ := fun m => (Nat.ceil ((ℓSeq m : ℝ) ^ ν) : ℝ)
      let sSeq : ℕ → ℕ := fun m => Nat.floor (τ * Real.logb 2 (kSeq m))
      let NSeq : ℕ → ℕ := fun m => mixedWireMod B_res C_res weight (kSeq m) (ℓSeq m)
      have hk1 : ∀ m, 1 ≤ kSeq m := fun m => by
        have hℓ1 : (1 : ℝ) ≤ (ℓSeq m : ℝ) := by exact_mod_cast (hprime m).one_lt.le
        exact le_trans (Real.one_le_rpow hℓ1 hν.le) (Nat.le_ceil _)
      let hℓN : ∀ m, ℓSeq m ∣ NSeq m := fun m => ell_dvd_mixedWireMod _ _ _ _ _
      let hsN : ∀ m, 2 ^ sSeq m ∣ NSeq m := fun m => pow2_floor_dvd_mixedWireMod hτB (hk1 m)
      ∀ m, m₀ ≤ m →
        Nat.Coprime (2 ^ sSeq m) (ℓSeq m) ∧
        (let Δ_emb := deltaEmbed (hℓN m) (ΔSeq m)
         let q := QuotientAddGroup.mk' Δ_emb
         let R' := (dyadicTranslatedEmbed (hsN m) (γSeq m) (bSeq m)).range
         let D' := R'.map q
         let B₁ := (lowDigitSubgroupOne (sSeq m) (tSeq m) (NSeq m)).prod
           (lowDigitSubgroupOne (sSeq m) (tSeq m) (NSeq m))
         ∃ (lam_bar : (WireAmbient n (NSeq m) ⧸ Δ_emb) →+ (ZMod (NSeq m) × ZMod (NSeq m)))
           (f₁ : D' →+ B₁),
           lamWireHom lam = lam_bar.comp q ∧
           lam_bar.comp D'.subtype = B₁.subtype.comp f₁ ∧
           Function.Surjective f₁ ∧
           Nat.card D' = 2 ^ (2 * d * sSeq m) ∧
           Nat.card B₁ = 2 ^ (2 * (sSeq m - tSeq m)))) :
    let kSeq : ℕ → ℝ := fun m => (Nat.ceil ((ℓSeq m : ℝ) ^ ν) : ℝ)
    let sSeq : ℕ → ℕ := fun m => Nat.floor (τ * Real.logb 2 (kSeq m))
    let NSeq : ℕ → ℕ := fun m => mixedWireMod B_res C_res weight (kSeq m) (ℓSeq m)
    have hk1 : ∀ m, 1 ≤ kSeq m := fun m => by
      have hℓ1 : (1 : ℝ) ≤ (ℓSeq m : ℝ) := by exact_mod_cast (hprime m).one_lt.le
      exact le_trans (Real.one_le_rpow hℓ1 hν.le) (Nat.le_ceil _)
    let hℓN : ∀ m, ℓSeq m ∣ NSeq m := fun m => ell_dvd_mixedWireMod _ _ _ _ _
    let hsN : ∀ m, 2 ^ sSeq m ∣ NSeq m := fun m => pow2_floor_dvd_mixedWireMod hτB (hk1 m)
    let A_seq := MixedSubquotSeq.fullSeq (2 * n) NSeq
    let B0_seq := MixedSubquotSeq.fullSeq 2 NSeq
    let Δ_fin : ∀ m, AddSubgroup (Fin (2 * n) → ZMod (NSeq m)) :=
      fun m => (deltaEmbed (hℓN m) (ΔSeq m)).map (wireAmbientToFin n (NSeq m)).toAddMonoidHom
    let R_ref_fin : ∀ m, AddSubgroup (Fin (2 * n) → ZMod (NSeq m)) :=
      fun m => (dyadicAdaptedEmbed (hsN m) (bSeq m)).range.map
        (wireAmbientToFin n (NSeq m)).toAddMonoidHom
    let R_tr_fin : ∀ m, AddSubgroup (Fin (2 * n) → ZMod (NSeq m)) :=
      fun m => (dyadicTranslatedEmbed (hsN m) (γSeq m) (bSeq m)).range.map
        (wireAmbientToFin n (NSeq m)).toAddMonoidHom
    let AmodΔ_seq := A_seq.quotSeq Δ_fin (fun _ => bot_le) (fun _ => le_top)
    let qR_seq := AmodΔ_seq.subSeq (fun m => Δ_fin m ⊔ R_ref_fin m) (fun _ => le_sup_left) (fun _ => le_top)
    let D'_seq := AmodΔ_seq.subSeq (fun m => Δ_fin m ⊔ R_tr_fin m) (fun _ => le_sup_left) (fun _ => le_top)
    let B1_fin : ∀ m, AddSubgroup (Fin 2 → ZMod (NSeq m)) :=
      fun m => ((lowDigitSubgroupOne (sSeq m) (tSeq m) (NSeq m)).prod
        (lowDigitSubgroupOne (sSeq m) (tSeq m) (NSeq m))).map
        (zmodProdToFin (NSeq m)).toAddMonoidHom
    let B1_seq := B0_seq.subSeq B1_fin (fun _ => bot_le) (fun _ => le_top)
    let lam_fin : ∀ m, A_seq.carrier m →+ B0_seq.carrier m := fun m =>
      ((MixedSubquotSeq.fullSeqEquiv 2 NSeq m).toAddMonoidHom.comp
        (zmodProdToFin (NSeq m)).toAddMonoidHom).comp
        ((lamWireHom lam).comp
          ((wireAmbientToFin n (NSeq m)).symm.toAddMonoidHom.comp
            (MixedSubquotSeq.fullSeqEquiv (2 * n) NSeq m).symm.toAddMonoidHom))
    ∃ (lam_bar : W.Hom (real.realObj AmodΔ_seq) (real.realObj B0_seq))
      (f₁ : W.Hom (real.realObj D'_seq) (real.realObj B1_seq)),
      real.realHom lam_fin =
        W.compHom lam_bar (real.realHom (A_seq.quotMk Δ_fin (fun _ => bot_le) (fun _ => le_top))) ∧
      W.IsSurj f₁ ∧
      W.compHom lam_bar (real.realHom (AmodΔ_seq.subIncl (fun m => Δ_fin m ⊔ R_tr_fin m)
        (fun _ => le_sup_left) (fun _ => le_top))) =
        W.compHom (real.realHom (B0_seq.subIncl B1_fin (fun _ => bot_le) (fun _ => le_top))) f₁ ∧
      W.logCard (real.realObj qR_seq) = 2 * (d : ℝ) * τ ∧
      W.logCard (real.realObj D'_seq) = 2 * (d : ℝ) * τ ∧
      W.logCard (real.realObj B1_seq) = 2 * τ := by
  classical
  intro kSeq sSeq NSeq hk1 hℓN hsN A_seq B0_seq Δ_fin R_ref_fin R_tr_fin AmodΔ_seq qR_seq D'_seq
    B1_fin B1_seq lam_fin
  let Δ_sub : ∀ m, AddSubgroup (WireAmbient n (NSeq m)) := fun m => deltaEmbed (hℓN m) (ΔSeq m)
  let R_ref_sub : ∀ m, AddSubgroup (WireAmbient n (NSeq m)) :=
    fun m => (dyadicAdaptedEmbed (hsN m) (bSeq m)).range
  let R_tr_sub : ∀ m, AddSubgroup (WireAmbient n (NSeq m)) :=
    fun m => (dyadicTranslatedEmbed (hsN m) (γSeq m) (bSeq m)).range
  let B1_sub : ∀ m, AddSubgroup (ZMod (NSeq m) × ZMod (NSeq m)) :=
    fun m => (lowDigitSubgroupOne (sSeq m) (tSeq m) (NSeq m)).prod
      (lowDigitSubgroupOne (sSeq m) (tSeq m) (NSeq m))
  let eB0 : ∀ m, (ZMod (NSeq m) × ZMod (NSeq m)) ≃+ B0_seq.carrier m :=
    fun m => (zmodProdToFin (NSeq m)).trans (MixedSubquotSeq.fullSeqEquiv 2 NSeq m)
  let eAmodΔ : ∀ m, (WireAmbient n (NSeq m) ⧸ Δ_sub m) ≃+ AmodΔ_seq.carrier m :=
    fun m => quotWireEquivSubquot (Δ_sub m)
  let eD' : ∀ m, ↥((R_tr_sub m).map (QuotientAddGroup.mk' (Δ_sub m))) ≃+ D'_seq.carrier m :=
    fun m => mapQuotEquivSubquot (Δ_sub m) (R_tr_sub m)
  let eB1 : ∀ m, ↥(B1_sub m) ≃+ B1_seq.carrier m :=
    fun m => subZModProdEquiv (B1_sub m)
  let lam_bar_ext : ∀ m, AmodΔ_seq.carrier m →+ B0_seq.carrier m := fun m =>
    if hm : m₀ ≤ m then
      ((eB0 m).toAddMonoidHom.comp (Classical.choose (hseq_fac m hm).2)).comp
        (eAmodΔ m).symm.toAddMonoidHom
    else 0
  let f₁_ext : ∀ m, D'_seq.carrier m →+ B1_seq.carrier m := fun m =>
    if hm : m₀ ≤ m then
      ((eB1 m).toAddMonoidHom.comp
        (Classical.choose (Classical.choose_spec (hseq_fac m hm).2))).comp
        (eD' m).symm.toAddMonoidHom
    else 0
  let lam_bar := real.realHom lam_bar_ext
  let f₁ := real.realHom f₁_ext
  have hcomm_lam : real.realHom lam_fin =
      W.compHom lam_bar (real.realHom (A_seq.quotMk Δ_fin (fun _ => bot_le) (fun _ => le_top))) := by
    rw [← real.realHom_comp]
    refine real.realHom_eventual_eq _ _ ⟨m₀, fun m hm => ?_⟩
    set lb := Classical.choose (hseq_fac m hm).2
    have hlb : lamWireHom lam = lb.comp (QuotientAddGroup.mk' (Δ_sub m)) :=
      (Classical.choose_spec (Classical.choose_spec (hseq_fac m hm).2)).1
    apply AddMonoidHom.ext; intro z
    induction z using QuotientAddGroup.induction_on with | H v =>
    have hv_eq : (MixedSubquotSeq.fullSeqEquiv (2 * n) NSeq m).symm
        (QuotientAddGroup.mk' ((⊥ : AddSubgroup (Fin (2 * n) → ZMod (NSeq m))).addSubgroupOf ⊤) v) = v.1 := by
      exact (MixedSubquotSeq.fullSeqEquiv (2 * n) NSeq m).symm_apply_apply v.1
    change eB0 m (lamWireHom lam ((wireAmbientToFin n (NSeq m)).symm
        ((MixedSubquotSeq.fullSeqEquiv (2 * n) NSeq m).symm
          (QuotientAddGroup.mk' ((⊥ : AddSubgroup (Fin (2 * n) → ZMod (NSeq m))).addSubgroupOf ⊤) v)))) =
      lam_bar_ext m (QuotientAddGroup.mk' ((Δ_fin m).addSubgroupOf ⊤) v)
    rw [hv_eq]
    simp only [lam_bar_ext, hm, ↓reduceDIte, AddEquiv.toAddMonoidHom_eq_coe]
    have hstep : lamWireHom lam ((wireAmbientToFin n (NSeq m)).symm v.1) =
        lb ((eAmodΔ m).symm (QuotientAddGroup.mk' ((Δ_fin m).addSubgroupOf ⊤) v)) := by
      rw [hlb]; rfl
    change eB0 m (lamWireHom lam ((wireAmbientToFin n (NSeq m)).symm v.1)) =
      eB0 m (lb ((eAmodΔ m).symm (QuotientAddGroup.mk' ((Δ_fin m).addSubgroupOf ⊤) v)))
    rw [hstep]
  have hf₁_surj : W.IsSurj f₁ := by
    refine real.realHom_surj f₁_ext ⟨m₀, fun m hm => ?_⟩
    simp only [f₁_ext, hm, ↓reduceDIte]
    have hsf := (Classical.choose_spec (Classical.choose_spec (hseq_fac m hm).2)).2.2.1
    exact (eB1 m).surjective.comp (hsf.comp (eD' m).symm.surjective)
  have hcomm_tr : W.compHom lam_bar (real.realHom (AmodΔ_seq.subIncl (fun m => Δ_fin m ⊔ R_tr_fin m)
        (fun _ => le_sup_left) (fun _ => le_top))) =
      W.compHom (real.realHom (B0_seq.subIncl B1_fin (fun _ => bot_le) (fun _ => le_top))) f₁ := by
    rw [← real.realHom_comp, ← real.realHom_comp]
    refine real.realHom_eventual_eq _ _ ⟨m₀, fun m hm => ?_⟩
    set lb := Classical.choose (hseq_fac m hm).2
    set fm := Classical.choose (Classical.choose_spec (hseq_fac m hm).2)
    have hfac : lb.comp ((R_tr_sub m).map (QuotientAddGroup.mk' (Δ_sub m))).subtype =
        (B1_sub m).subtype.comp fm :=
      (Classical.choose_spec (Classical.choose_spec (hseq_fac m hm).2)).2.1
    apply AddMonoidHom.ext; intro z
    induction z using QuotientAddGroup.induction_on with | H v =>
    simp only [AddMonoidHom.comp_apply, lam_bar_ext, f₁_ext, hm, ↓reduceDIte,
      AddEquiv.toAddMonoidHom_eq_coe]
    have h1 : (eAmodΔ m).symm
        (AmodΔ_seq.subIncl (fun m => Δ_fin m ⊔ R_tr_fin m) (fun _ => le_sup_left) (fun _ => le_top) m
          (QuotientAddGroup.mk' ((Δ_fin m).addSubgroupOf (Δ_fin m ⊔ R_tr_fin m)) v)) =
        (((R_tr_sub m).map (QuotientAddGroup.mk' (Δ_sub m))).subtype
          ((eD' m).symm (QuotientAddGroup.mk' ((Δ_fin m).addSubgroupOf (Δ_fin m ⊔ R_tr_fin m)) v))) := rfl
    change eB0 m (lb ((eAmodΔ m).symm (AmodΔ_seq.subIncl (fun m => Δ_fin m ⊔ R_tr_fin m)
        (fun _ => le_sup_left) (fun _ => le_top) m
          (QuotientAddGroup.mk' ((Δ_fin m).addSubgroupOf (Δ_fin m ⊔ R_tr_fin m)) v)))) =
      B0_seq.subIncl B1_fin (fun _ => bot_le) (fun _ => le_top) m
        (eB1 m (fm ((eD' m).symm (QuotientAddGroup.mk' ((Δ_fin m).addSubgroupOf (Δ_fin m ⊔ R_tr_fin m)) v))))
    rw [h1]
    have h2 : lb (((R_tr_sub m).map (QuotientAddGroup.mk' (Δ_sub m))).subtype
        ((eD' m).symm (QuotientAddGroup.mk' ((Δ_fin m).addSubgroupOf (Δ_fin m ⊔ R_tr_fin m)) v))) =
        (B1_sub m).subtype (fm ((eD' m).symm (QuotientAddGroup.mk' ((Δ_fin m).addSubgroupOf (Δ_fin m ⊔ R_tr_fin m)) v))) :=
      DFunLike.congr_fun hfac _
    rw [h2]
    rfl
  have hN_pos : ∀ m, 0 < NSeq m := fun m =>
    Nat.mul_pos (Nat.mul_pos (Nat.pow_pos Nat.zero_lt_two) (hprime m).pos) (Nat.pow_pos Nat.zero_lt_two)
  have hlog_qR : W.logCard (real.realObj qR_seq) = 2 * (d : ℝ) * τ := by
    apply real.realObj_logCard
    refine hlim_qR_num.congr' ?_
    rw [Filter.EventuallyEq, Filter.eventually_atTop]
    refine ⟨m₀, fun m hm => ?_⟩
    have hcop := (hseq_fac m hm).1
    have hdy := dyadicAdaptedEmbed_inj_and_card (hN_pos m) (hsN m) (D_adapt m)
      ((hcop2 m).pow_right (sSeq m)) (bSeq m) (colSeq m) (hdual m)
    have hspl := coprime_torsion_inf_bot_and_quot_equiv
      (Δ_sub m) (R_ref_sub m) hcop (deltaEmbed_torsion (hℓN m) (ΔSeq m)) hdy.2.1
    have hcard : Nat.card (qR_seq.carrier m) = 2 ^ (2 * d * sSeq m) := by
      have hc : Nat.card (qR_seq.carrier m) =
          Nat.card ↥((R_ref_sub m).map (QuotientAddGroup.mk' (Δ_sub m))) :=
        (Nat.card_congr (mapQuotEquivSubquot (Δ_sub m) (R_ref_sub m)).toEquiv).symm
      rw [hc, hspl.2.2, hdy.2.2]
    change (2 * (d : ℝ) * (sSeq m : ℝ)) * Real.log 2 / Real.log (kSeq m) =
      Real.log (Nat.card (qR_seq.carrier m) : ℝ) / Real.log (kSeq m)
    rw [hcard]
    push_cast
    rw [Real.log_pow]
    push_cast; ring
  have hlog_D' : W.logCard (real.realObj D'_seq) = 2 * (d : ℝ) * τ := by
    apply real.realObj_logCard
    refine hlim_qR_num.congr' ?_
    rw [Filter.EventuallyEq, Filter.eventually_atTop]
    refine ⟨m₀, fun m hm => ?_⟩
    have hD'_card := (Classical.choose_spec (Classical.choose_spec (hseq_fac m hm).2)).2.2.2.1
    have hcard : Nat.card (D'_seq.carrier m) = 2 ^ (2 * d * sSeq m) := by
      have hc : Nat.card (D'_seq.carrier m) =
          Nat.card ↥((R_tr_sub m).map (QuotientAddGroup.mk' (Δ_sub m))) :=
        (Nat.card_congr (eD' m).toEquiv).symm
      rw [hc, hD'_card]
    change (2 * (d : ℝ) * (sSeq m : ℝ)) * Real.log 2 / Real.log (kSeq m) =
      Real.log (Nat.card (D'_seq.carrier m) : ℝ) / Real.log (kSeq m)
    rw [hcard]
    push_cast
    rw [Real.log_pow]
    push_cast; ring
  have hlog_B1 : W.logCard (real.realObj B1_seq) = 2 * τ := by
    apply real.realObj_logCard
    refine hlim_B1_num.congr' ?_
    rw [Filter.EventuallyEq, Filter.eventually_atTop]
    refine ⟨m₀, fun m hm => ?_⟩
    have hB1_card := (Classical.choose_spec (Classical.choose_spec (hseq_fac m hm).2)).2.2.2.2
    have hcard : Nat.card (B1_seq.carrier m) = 2 ^ (2 * (sSeq m - tSeq m)) := by
      have hc : Nat.card (B1_seq.carrier m) = Nat.card ↥(B1_sub m) :=
        (Nat.card_congr (eB1 m).toEquiv).symm
      rw [hc, hB1_card]
    change (2 * ((sSeq m - tSeq m : ℕ) : ℝ)) * Real.log 2 / Real.log (kSeq m) =
      Real.log (Nat.card (B1_seq.carrier m) : ℝ) / Real.log (kSeq m)
    rw [hcard]
    push_cast
    rw [Real.log_pow]
    push_cast; ring
  exact ⟨lam_bar, f₁, hcomm_lam, hf₁_surj, hcomm_tr, hlog_qR, hlog_D', hlog_B1⟩

/-- Cast-transported version of `real_lemma51_translated_square` matching arbitrary wire objects
`A, B₀, B₁` identified with `real.realObj A_seq`, `real.realObj B0_seq`, `real.realObj B1_seq`. -/
theorem real_lemma51_translated_square_cast
    {W : WireOrderSystem} {d n : ℕ} {B_res C_res ν τ : ℝ} {weight : ℕ}
    (hν : 0 < ν) (hτB : τ < B_res)
    (lam : (Fin n → ℤ) →ₗ[ℤ] ℤ)
    (ℓSeq : ℕ → ℕ) (hprime : ∀ m, Nat.Prime (ℓSeq m))
    (D_adapt : ℕ → ℕ) (hcop2 : ∀ m, Nat.Coprime (D_adapt m) 2)
    (bSeq colSeq : ℕ → Fin d → (Fin n → ℤ))
    (hdual : ∀ m (k j : Fin d),
      Finset.univ.sum (fun i : Fin n => colSeq m k i * bSeq m j i) =
        if k = j then (D_adapt m : ℤ) else 0)
    (ΔSeq : ∀ m, Submodule (ZMod (ℓSeq m)) (Fin n → ZMod (ℓSeq m)))
    (γSeq : ℕ → Matrix (Fin n) (Fin n) ℤ_[2])
    (tSeq : ℕ → ℕ) (m₀ : ℕ)
    (real : FiniteWireSeqRealization W
      (fun m => (Nat.ceil ((ℓSeq m : ℝ) ^ ν) : ℝ))
      (fun m => mixedWireMod B_res C_res weight (Nat.ceil ((ℓSeq m : ℝ) ^ ν) : ℝ) (ℓSeq m)))
    {A B₀ B₁ : W.Obj}
    (rowHom : W.Hom A B₀) (lowIncl : W.Hom B₁ B₀)
    (hA : A = real.realObj (MixedSubquotSeq.fullSeq (2 * n)
      (fun m => mixedWireMod B_res C_res weight (Nat.ceil ((ℓSeq m : ℝ) ^ ν) : ℝ) (ℓSeq m))))
    (hB₀ : B₀ = real.realObj (MixedSubquotSeq.fullSeq 2
      (fun m => mixedWireMod B_res C_res weight (Nat.ceil ((ℓSeq m : ℝ) ^ ν) : ℝ) (ℓSeq m))))
    (hB₁ :
      let kSeq : ℕ → ℝ := fun m => (Nat.ceil ((ℓSeq m : ℝ) ^ ν) : ℝ)
      let sSeq : ℕ → ℕ := fun m => Nat.floor (τ * Real.logb 2 (kSeq m))
      let NSeq : ℕ → ℕ := fun m => mixedWireMod B_res C_res weight (kSeq m) (ℓSeq m)
      let B0_seq := MixedSubquotSeq.fullSeq 2 NSeq
      let B1_fin : ∀ m, AddSubgroup (Fin 2 → ZMod (NSeq m)) :=
        fun m => ((lowDigitSubgroupOne (sSeq m) (tSeq m) (NSeq m)).prod
          (lowDigitSubgroupOne (sSeq m) (tSeq m) (NSeq m))).map
          (zmodProdToFin (NSeq m)).toAddMonoidHom
      B₁ = real.realObj (B0_seq.subSeq B1_fin (fun _ => bot_le) (fun _ => le_top)))
    (hrowHom :
      let kSeq : ℕ → ℝ := fun m => (Nat.ceil ((ℓSeq m : ℝ) ^ ν) : ℝ)
      let NSeq : ℕ → ℕ := fun m => mixedWireMod B_res C_res weight (kSeq m) (ℓSeq m)
      let A_seq := MixedSubquotSeq.fullSeq (2 * n) NSeq
      let B0_seq := MixedSubquotSeq.fullSeq 2 NSeq
      let lam_fin : ∀ m, A_seq.carrier m →+ B0_seq.carrier m := fun m =>
        ((MixedSubquotSeq.fullSeqEquiv 2 NSeq m).toAddMonoidHom.comp
          (zmodProdToFin (NSeq m)).toAddMonoidHom).comp
          ((lamWireHom lam).comp
            ((wireAmbientToFin n (NSeq m)).symm.toAddMonoidHom.comp
              (MixedSubquotSeq.fullSeqEquiv (2 * n) NSeq m).symm.toAddMonoidHom))
      W.castHom hA hB₀ rowHom = real.realHom lam_fin)
    (hlowIncl :
      let kSeq : ℕ → ℝ := fun m => (Nat.ceil ((ℓSeq m : ℝ) ^ ν) : ℝ)
      let sSeq : ℕ → ℕ := fun m => Nat.floor (τ * Real.logb 2 (kSeq m))
      let NSeq : ℕ → ℕ := fun m => mixedWireMod B_res C_res weight (kSeq m) (ℓSeq m)
      let B0_seq := MixedSubquotSeq.fullSeq 2 NSeq
      let B1_fin : ∀ m, AddSubgroup (Fin 2 → ZMod (NSeq m)) :=
        fun m => ((lowDigitSubgroupOne (sSeq m) (tSeq m) (NSeq m)).prod
          (lowDigitSubgroupOne (sSeq m) (tSeq m) (NSeq m))).map
          (zmodProdToFin (NSeq m)).toAddMonoidHom
      W.castHom hB₁ hB₀ lowIncl = real.realHom (B0_seq.subIncl B1_fin (fun _ => bot_le) (fun _ => le_top)))
    (hlim_qR_num : Filter.Tendsto
      (fun m => (2 * (d : ℝ) * (Nat.floor (τ * Real.logb 2 (Nat.ceil ((ℓSeq m : ℝ) ^ ν) : ℝ)) : ℝ)) *
        Real.log 2 / Real.log (Nat.ceil ((ℓSeq m : ℝ) ^ ν) : ℝ))
      Filter.atTop (nhds (2 * (d : ℝ) * τ)))
    (hlim_B1_num : Filter.Tendsto
      (fun m => (2 * ((Nat.floor (τ * Real.logb 2 (Nat.ceil ((ℓSeq m : ℝ) ^ ν) : ℝ)) - tSeq m : ℕ) : ℝ)) *
        Real.log 2 / Real.log (Nat.ceil ((ℓSeq m : ℝ) ^ ν) : ℝ))
      Filter.atTop (nhds (2 * τ)))
    (hseq_fac :
      let kSeq : ℕ → ℝ := fun m => (Nat.ceil ((ℓSeq m : ℝ) ^ ν) : ℝ)
      let sSeq : ℕ → ℕ := fun m => Nat.floor (τ * Real.logb 2 (kSeq m))
      let NSeq : ℕ → ℕ := fun m => mixedWireMod B_res C_res weight (kSeq m) (ℓSeq m)
      have hk1 : ∀ m, 1 ≤ kSeq m := fun m => by
        have hℓ1 : (1 : ℝ) ≤ (ℓSeq m : ℝ) := by exact_mod_cast (hprime m).one_lt.le
        exact le_trans (Real.one_le_rpow hℓ1 hν.le) (Nat.le_ceil _)
      let hℓN : ∀ m, ℓSeq m ∣ NSeq m := fun m => ell_dvd_mixedWireMod _ _ _ _ _
      let hsN : ∀ m, 2 ^ sSeq m ∣ NSeq m := fun m => pow2_floor_dvd_mixedWireMod hτB (hk1 m)
      ∀ m, m₀ ≤ m →
        Nat.Coprime (2 ^ sSeq m) (ℓSeq m) ∧
        (let Δ_emb := deltaEmbed (hℓN m) (ΔSeq m)
         let q := QuotientAddGroup.mk' Δ_emb
         let R' := (dyadicTranslatedEmbed (hsN m) (γSeq m) (bSeq m)).range
         let D' := R'.map q
         let B₁ := (lowDigitSubgroupOne (sSeq m) (tSeq m) (NSeq m)).prod
           (lowDigitSubgroupOne (sSeq m) (tSeq m) (NSeq m))
         ∃ (lam_bar : (WireAmbient n (NSeq m) ⧸ Δ_emb) →+ (ZMod (NSeq m) × ZMod (NSeq m)))
           (f₁ : D' →+ B₁),
           lamWireHom lam = lam_bar.comp q ∧
           lam_bar.comp D'.subtype = B₁.subtype.comp f₁ ∧
           Function.Surjective f₁ ∧
           Nat.card D' = 2 ^ (2 * d * sSeq m) ∧
           Nat.card B₁ = 2 ^ (2 * (sSeq m - tSeq m)))) :
    let kSeq : ℕ → ℝ := fun m => (Nat.ceil ((ℓSeq m : ℝ) ^ ν) : ℝ)
    let sSeq : ℕ → ℕ := fun m => Nat.floor (τ * Real.logb 2 (kSeq m))
    let NSeq : ℕ → ℕ := fun m => mixedWireMod B_res C_res weight (kSeq m) (ℓSeq m)
    have hk1 : ∀ m, 1 ≤ kSeq m := fun m => by
      have hℓ1 : (1 : ℝ) ≤ (ℓSeq m : ℝ) := by exact_mod_cast (hprime m).one_lt.le
      exact le_trans (Real.one_le_rpow hℓ1 hν.le) (Nat.le_ceil _)
    let hℓN : ∀ m, ℓSeq m ∣ NSeq m := fun m => ell_dvd_mixedWireMod _ _ _ _ _
    let hsN : ∀ m, 2 ^ sSeq m ∣ NSeq m := fun m => pow2_floor_dvd_mixedWireMod hτB (hk1 m)
    let A_seq := MixedSubquotSeq.fullSeq (2 * n) NSeq
    let Δ_fin : ∀ m, AddSubgroup (Fin (2 * n) → ZMod (NSeq m)) :=
      fun m => (deltaEmbed (hℓN m) (ΔSeq m)).map (wireAmbientToFin n (NSeq m)).toAddMonoidHom
    let R_ref_fin : ∀ m, AddSubgroup (Fin (2 * n) → ZMod (NSeq m)) :=
      fun m => (dyadicAdaptedEmbed (hsN m) (bSeq m)).range.map
        (wireAmbientToFin n (NSeq m)).toAddMonoidHom
    let R_tr_fin : ∀ m, AddSubgroup (Fin (2 * n) → ZMod (NSeq m)) :=
      fun m => (dyadicTranslatedEmbed (hsN m) (γSeq m) (bSeq m)).range.map
        (wireAmbientToFin n (NSeq m)).toAddMonoidHom
    let AmodΔ_seq := A_seq.quotSeq Δ_fin (fun _ => bot_le) (fun _ => le_top)
    let qR_seq := AmodΔ_seq.subSeq (fun m => Δ_fin m ⊔ R_ref_fin m) (fun _ => le_sup_left) (fun _ => le_top)
    let D'_seq := AmodΔ_seq.subSeq (fun m => Δ_fin m ⊔ R_tr_fin m) (fun _ => le_sup_left) (fun _ => le_top)
    let q : W.Hom A (real.realObj AmodΔ_seq) :=
      W.castHom hA.symm rfl (real.realHom (A_seq.quotMk Δ_fin (fun _ => bot_le) (fun _ => le_top)))
    ∃ (lam_bar : W.Hom (real.realObj AmodΔ_seq) B₀)
      (f₁ : W.Hom (real.realObj D'_seq) B₁),
      rowHom = W.compHom lam_bar q ∧
      W.IsSurj f₁ ∧
      W.compHom lam_bar (real.realHom (AmodΔ_seq.subIncl (fun m => Δ_fin m ⊔ R_tr_fin m)
        (fun _ => le_sup_left) (fun _ => le_top))) = W.compHom lowIncl f₁ ∧
      W.logCard (real.realObj qR_seq) = 2 * (d : ℝ) * τ ∧
      W.logCard (real.realObj D'_seq) = 2 * (d : ℝ) * τ ∧
      W.logCard B₁ = 2 * τ := by
  cases hA
  cases hB₀
  cases hB₁
  change rowHom = _ at hrowHom
  change lowIncl = _ at hlowIncl
  subst hrowHom
  subst hlowIncl
  exact real_lemma51_translated_square hν hτB lam ℓSeq hprime D_adapt hcop2 bSeq colSeq
    hdual ΔSeq γSeq tSeq m₀ real hlim_qR_num hlim_B1_num hseq_fac

/-! #### Part 3b: Reference Packet `AUmodΔ = (Δ + im B) / Δ`, Exact Kernel of `q ∘ B`,
Pontryagin Annihilator `H_ann = adaptedAnnihilator`, and Exact `logCard AUmodΔ` -/

private lemma scaleEmbed_zsmul_mul {d N : ℕ} (hdN : d ∣ N) (z : ℤ) (a : ZMod d) :
    scaleEmbed d N hdN (a * (z : ZMod d)) = scaleEmbed d N hdN a * (z : ZMod N) := by
  have h1 : a * (z : ZMod d) = z • a := by rw [zsmul_eq_mul, mul_comm]
  have h2 : scaleEmbed d N hdN a * (z : ZMod N) = z • scaleEmbed d N hdN a := by
    rw [zsmul_eq_mul, mul_comm]
  rw [h1, h2, map_zsmul]

private lemma scaleEmbed_mul_castHom {N ℓ : ℕ} (hN : 0 < N) (hℓN : ℓ ∣ N)
    (a : ZMod N) (c : ZMod ℓ) :
    a * scaleEmbed ℓ N hℓN c = scaleEmbed ℓ N hℓN (ZMod.castHom hℓN (ZMod ℓ) a * c) := by
  have : NeZero N := ⟨hN.ne'⟩
  rw [zmod_castHom_eq_val_cast hN hℓN]
  conv_lhs => rw [← ZMod.natCast_zmod_val a]
  rw [← nsmul_eq_mul, ← map_nsmul, nsmul_eq_mul]

private lemma unitInv_mul_scaleEmbed {N ℓ : ℕ} [Fact ℓ.Prime] (hℓN : ℓ ∣ N)
    (D : ℕ) (hcopN : Nat.Coprime D N) (hD_ndvd : ¬ (ℓ ∣ D)) (y : ZMod ℓ) :
    (((ZMod.unitOfCoprime D hcopN)⁻¹ : (ZMod N)ˣ) : ZMod N) * scaleEmbed ℓ N hℓN y =
      scaleEmbed ℓ N hℓN ((D : ZMod ℓ)⁻¹ * y) := by
  let u : (ZMod N)ˣ := ZMod.unitOfCoprime D hcopN
  have hu : (u : ZMod N) = (D : ZMod N) := ZMod.coe_unitOfCoprime D hcopN
  have hD_ne : (D : ZMod ℓ) ≠ 0 := by
    rw [Ne, ZMod.natCast_eq_zero_iff]
    exact hD_ndvd
  have hmul : (D : ZMod N) * scaleEmbed ℓ N hℓN ((D : ZMod ℓ)⁻¹ * y) = scaleEmbed ℓ N hℓN y := by
    rw [← nsmul_eq_mul, ← map_nsmul, nsmul_eq_mul, mul_inv_cancel_left₀ hD_ne]
  calc ((u⁻¹ : (ZMod N)ˣ) : ZMod N) * scaleEmbed ℓ N hℓN y
      = ((u⁻¹ : (ZMod N)ˣ) : ZMod N) *
          ((D : ZMod N) * scaleEmbed ℓ N hℓN ((D : ZMod ℓ)⁻¹ * y)) := by rw [hmul]
    _ = (((u⁻¹ : (ZMod N)ˣ) : ZMod N) * (u : ZMod N)) *
          scaleEmbed ℓ N hℓN ((D : ZMod ℓ)⁻¹ * y) := by rw [← hu, mul_assoc]
    _ = scaleEmbed ℓ N hℓN ((D : ZMod ℓ)⁻¹ * y) := by rw [Units.inv_mul, one_mul]

/-- **Exact Finite Kernel Characterization of `q ∘ B`:**
When `D_adapt` is coprime to `N` (in particular odd and not divisible by `ℓ`) and `Δ ≤ W_ℓ`,
an adapted source vector `x : Fin (2 * d) → ZMod N` satisfies `B(x) ∈ Δ_emb` if and only if
its two halves are independent `scaleEmbed ℓ N`-images of adapted dual coordinates `Φ(w₁), Φ(w₂)`
for some `w₁, w₂ ∈ Δ`. -/
theorem adaptedColWireHom_mem_deltaEmbed_iff {d n N ℓ : ℕ} [Fact ℓ.Prime]
    (hℓN : ℓ ∣ N) (D_adapt : ℕ) (hcopN : Nat.Coprime D_adapt N) (hD_ndvd : ¬ (ℓ ∣ D_adapt))
    (b colVecZ : Fin d → (Fin n → ℤ))
    (hdual : ∀ k j : Fin d,
      Finset.univ.sum (fun i : Fin n => colVecZ k i * b j i) =
        if k = j then (D_adapt : ℤ) else 0)
    (Δ : Submodule (ZMod ℓ) (Fin n → ZMod ℓ))
    (hΔ_le : Δ ≤ adaptedContainer ℓ b)
    (x : Fin (2 * d) → ZMod N) :
    adaptedColWireHom b x ∈ deltaEmbed hℓN Δ ↔
      ∃ w₁ ∈ Δ, ∃ w₂ ∈ Δ,
        (∀ k : Fin d, x ⟨k.val, by omega⟩ =
          scaleEmbed ℓ N hℓN (adaptedCoordMap (adaptedRowMod ℓ D_adapt colVecZ) w₁ k)) ∧
        (∀ k : Fin d, x ⟨d + k.val, by omega⟩ =
          scaleEmbed ℓ N hℓN (adaptedCoordMap (adaptedRowMod ℓ D_adapt colVecZ) w₂ k)) := by
  let u : (ZMod N)ˣ := ZMod.unitOfCoprime D_adapt hcopN
  have hu : (u : ZMod N) = (D_adapt : ZMod N) := ZMod.coe_unitOfCoprime D_adapt hcopN
  let invDN : ZMod N := (u⁻¹ : (ZMod N)ˣ)
  have hinv_mul : invDN * (D_adapt : ZMod N) = 1 := by
    change ((u⁻¹ : (ZMod N)ˣ) : ZMod N) * (D_adapt : ZMod N) = 1
    rw [← hu]
    exact u.inv_val
  have hhalf_to : ∀ (v : Fin d → ZMod N) (w : Fin n → ZMod ℓ),
      (∀ i : Fin n, Finset.univ.sum (fun k : Fin d => v k * (b k i : ZMod N)) =
        scaleEmbed ℓ N hℓN (w i)) →
      ∀ j : Fin d, v j =
        scaleEmbed ℓ N hℓN (adaptedCoordMap (adaptedRowMod ℓ D_adapt colVecZ) w j) := by
    intro v w hv j
    have hlhs :
        (Finset.univ.sum fun i : Fin n =>
          invDN * (colVecZ j i : ZMod N) *
            (Finset.univ.sum fun k : Fin d => v k * (b k i : ZMod N))) = v j := by
      simp_rw [Finset.mul_sum]
      rw [Finset.sum_comm]
      have hinner : ∀ k : Fin d,
          (Finset.univ.sum fun i : Fin n =>
            invDN * (colVecZ j i : ZMod N) * (v k * (b k i : ZMod N))) =
          v k * (if j = k then 1 else 0) := by
        intro k
        have hpull :
            (Finset.univ.sum fun i : Fin n =>
              invDN * (colVecZ j i : ZMod N) * (v k * (b k i : ZMod N))) =
            v k * (invDN * ((Finset.univ.sum fun i : Fin n => colVecZ j i * b k i : ℤ) : ZMod N)) := by
          rw [Int.cast_sum, Finset.mul_sum, Finset.mul_sum]
          refine Finset.sum_congr rfl fun i _ => by push_cast; ring
        rw [hpull, hdual j k]
        by_cases hjk : j = k
        · simp [hjk, hinv_mul]
        · simp [hjk]
      simp_rw [hinner]
      simp
    have hrhs :
        (Finset.univ.sum fun i : Fin n =>
          invDN * (colVecZ j i : ZMod N) * scaleEmbed ℓ N hℓN (w i)) =
        scaleEmbed ℓ N hℓN (adaptedCoordMap (adaptedRowMod ℓ D_adapt colVecZ) w j) := by
      have h1 :
          (Finset.univ.sum fun i : Fin n =>
            invDN * (colVecZ j i : ZMod N) * scaleEmbed ℓ N hℓN (w i)) =
          invDN * (Finset.univ.sum fun i : Fin n =>
            scaleEmbed ℓ N hℓN (w i) * (colVecZ j i : ZMod N)) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ => by ring
      rw [h1]
      have h2 :
          (Finset.univ.sum fun i : Fin n =>
            scaleEmbed ℓ N hℓN (w i) * (colVecZ j i : ZMod N)) =
          scaleEmbed ℓ N hℓN (Finset.univ.sum fun i : Fin n =>
            w i * (colVecZ j i : ZMod ℓ)) := by
        rw [map_sum]
        refine Finset.sum_congr rfl fun i _ => (scaleEmbed_zsmul_mul hℓN (colVecZ j i) (w i)).symm
      rw [h2]
      dsimp [invDN, u]
      rw [unitInv_mul_scaleEmbed hℓN D_adapt hcopN hD_ndvd]
      congr 1
      simp only [adaptedCoordMap, adaptedRowMod, LinearMap.coe_mk, AddHom.coe_mk, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => by ring
    rw [← hlhs]
    simpa [hv] using hrhs
  constructor
  · rintro ⟨w₁, hw₁, w₂, hw₂, hEq⟩
    refine ⟨w₁, hw₁, w₂, hw₂, ?_, ?_⟩
    · exact hhalf_to (fun k => x ⟨k.val, by omega⟩) w₁ (fun i => congrFun (congrArg Prod.fst hEq) i)
    · exact hhalf_to (fun k => x ⟨d + k.val, by omega⟩) w₂ (fun i => congrFun (congrArg Prod.snd hEq) i)
  · rintro ⟨w₁, hw₁, w₂, hw₂, hx₁, hx₂⟩
    refine ⟨w₁, hw₁, w₂, hw₂, ?_⟩
    ext i
    · change (Finset.univ.sum fun k : Fin d => x ⟨k.val, by omega⟩ * (b k i : ZMod N)) =
        scaleEmbed ℓ N hℓN (w₁ i)
      simp_rw [hx₁, ← scaleEmbed_zsmul_mul hℓN]
      rw [← map_sum]
      congr 1
      have hrec := congrFun (adaptedCoordMap_reconstruct_container D_adapt hD_ndvd b colVecZ hdual (hΔ_le hw₁)) i
      simpa [adaptedBasisMod, Finset.sum_apply, Pi.smul_apply, smul_eq_mul] using hrec
    · change (Finset.univ.sum fun k : Fin d => x ⟨d + k.val, by omega⟩ * (b k i : ZMod N)) =
        scaleEmbed ℓ N hℓN (w₂ i)
      simp_rw [hx₂, ← scaleEmbed_zsmul_mul hℓN]
      rw [← map_sum]
      congr 1
      have hrec := congrFun (adaptedCoordMap_reconstruct_container D_adapt hD_ndvd b colVecZ hdual (hΔ_le hw₂)) i
      simpa [adaptedBasisMod, Finset.sum_apply, Pi.smul_apply, smul_eq_mul] using hrec

/-- The `MixedSubquotSeq.kerSub` of `q_fin ∘ B_fin` is literally `(deltaEmbed hℓN Δ).comap (adaptedColWireHom b)`. -/
theorem kerSub_qB_eq_comap {d n : ℕ} {NSeq : ℕ → ℕ}
    (ℓSeq : ℕ → ℕ) (hℓN : ∀ m, ℓSeq m ∣ NSeq m)
    (bSeq : ℕ → Fin d → (Fin n → ℤ))
    (ΔSeq : ∀ m, Submodule (ZMod (ℓSeq m)) (Fin n → ZMod (ℓSeq m))) (m : ℕ) :
    let A_seq := MixedSubquotSeq.fullSeq (2 * n) NSeq
    let U_seq := MixedSubquotSeq.fullSeq (2 * d) NSeq
    let Δ_fin : ∀ m, AddSubgroup (Fin (2 * n) → ZMod (NSeq m)) :=
      fun m => (deltaEmbed (hℓN m) (ΔSeq m)).map (wireAmbientToFin n (NSeq m)).toAddMonoidHom
    U_seq.kerSub (fun k =>
      (A_seq.quotMk Δ_fin (fun _ => bot_le) (fun _ => le_top) k).comp
        (adaptedColSeqHom (NSeq := NSeq) bSeq k)) m =
      (deltaEmbed (hℓN m) (ΔSeq m)).comap (adaptedColWireHom (bSeq m)) := by
  intro A_seq U_seq Δ_fin
  ext x
  simp only [MixedSubquotSeq.kerSub, AddSubgroup.mem_map, AddSubgroup.mem_comap,
    AddMonoidHom.mem_ker, AddSubgroup.coe_subtype, AddMonoidHom.comp_apply]
  constructor
  · rintro ⟨⟨y, _⟩, hy, rfl⟩
    have hstep :
        (A_seq.quotMk Δ_fin (fun _ => bot_le) (fun _ => le_top) m)
          (adaptedColSeqHom (NSeq := NSeq) bSeq m
            (QuotientAddGroup.mk' ((⊥ : AddSubgroup _).addSubgroupOf ⊤) ⟨y, trivial⟩)) =
        QuotientAddGroup.mk' ((Δ_fin m).addSubgroupOf ⊤)
          ⟨wireAmbientToFin n (NSeq m) (adaptedColWireHom (bSeq m) y), trivial⟩ := by
      have hsymm :
          (MixedSubquotSeq.fullSeqEquiv (2 * d) NSeq m).symm
            (QuotientAddGroup.mk' ((⊥ : AddSubgroup _).addSubgroupOf ⊤) ⟨y, trivial⟩) = y :=
        (MixedSubquotSeq.fullSeqEquiv (2 * d) NSeq m).symm_apply_apply y
      change (A_seq.quotMk Δ_fin (fun _ => bot_le) (fun _ => le_top) m)
        (MixedSubquotSeq.fullSeqEquiv (2 * n) NSeq m
          (wireAmbientToFin n (NSeq m) (adaptedColWireHom (bSeq m)
            ((MixedSubquotSeq.fullSeqEquiv (2 * d) NSeq m).symm
              (QuotientAddGroup.mk' ((⊥ : AddSubgroup _).addSubgroupOf ⊤) ⟨y, trivial⟩))))) = _
      rw [hsymm]
      rfl
    have hy0 : QuotientAddGroup.mk' ((Δ_fin m).addSubgroupOf ⊤)
        ⟨wireAmbientToFin n (NSeq m) (adaptedColWireHom (bSeq m) y), trivial⟩ = 0 :=
      hstep.symm.trans hy
    have hmem : wireAmbientToFin n (NSeq m) (adaptedColWireHom (bSeq m) y) ∈ Δ_fin m :=
      (QuotientAddGroup.eq_zero_iff (⟨wireAmbientToFin n (NSeq m) (adaptedColWireHom (bSeq m) y), trivial⟩ :
        (⊤ : AddSubgroup (Fin (2 * n) → ZMod (NSeq m))))).mp hy0
    rcases hmem with ⟨z, hz, hzeq⟩
    have hzy : z = adaptedColWireHom (bSeq m) y := (wireAmbientToFin n (NSeq m)).injective hzeq
    exact show adaptedColWireHom (bSeq m) y ∈ deltaEmbed (hℓN m) (ΔSeq m) from hzy ▸ hz
  · intro hx
    refine ⟨⟨x, trivial⟩, ?_, rfl⟩
    have hsymm :
        (MixedSubquotSeq.fullSeqEquiv (2 * d) NSeq m).symm
          (QuotientAddGroup.mk' ((⊥ : AddSubgroup _).addSubgroupOf ⊤) ⟨x, trivial⟩) = x :=
      (MixedSubquotSeq.fullSeqEquiv (2 * d) NSeq m).symm_apply_apply x
    change (A_seq.quotMk Δ_fin (fun _ => bot_le) (fun _ => le_top) m)
      (MixedSubquotSeq.fullSeqEquiv (2 * n) NSeq m
        (wireAmbientToFin n (NSeq m) (adaptedColWireHom (bSeq m)
          ((MixedSubquotSeq.fullSeqEquiv (2 * d) NSeq m).symm
            (QuotientAddGroup.mk' ((⊥ : AddSubgroup _).addSubgroupOf ⊤) ⟨x, trivial⟩))))) = 0
    rw [hsymm]
    change QuotientAddGroup.mk' ((Δ_fin m).addSubgroupOf ⊤)
      ⟨wireAmbientToFin n (NSeq m) (adaptedColWireHom (bSeq m) x), trivial⟩ = 0
    exact (QuotientAddGroup.eq_zero_iff _).mpr ⟨adaptedColWireHom (bSeq m) x, hx, rfl⟩

/-- **Exact Pontryagin Annihilator Equality:**
`pontryaginAnnihilator (ker (q ∘ B))` equals `adaptedAnnihilator N ℓ hℓN Δ (adaptedRowMod ℓ D_adapt colVecZ)`
verbatim as an `AddSubgroup (Fin (2 * d) → ZMod N)`. -/
theorem pontryaginAnnihilator_ker_qB_eq_adaptedAnnihilator {d n N ℓ : ℕ} [Fact ℓ.Prime]
    (hN : 0 < N) (hℓN : ℓ ∣ N)
    (D_adapt : ℕ) (hcopN : Nat.Coprime D_adapt N) (hD_ndvd : ¬ (ℓ ∣ D_adapt))
    (b colVecZ : Fin d → (Fin n → ℤ))
    (hdual : ∀ k j : Fin d,
      Finset.univ.sum (fun i : Fin n => colVecZ k i * b j i) =
        if k = j then (D_adapt : ℤ) else 0)
    (Δ : Submodule (ZMod ℓ) (Fin n → ZMod ℓ))
    (hΔ_le : Δ ≤ adaptedContainer ℓ b) :
    pontryaginAnnihilator ((deltaEmbed hℓN Δ).comap (adaptedColWireHom b)) =
      adaptedAnnihilator N ℓ hℓN Δ (adaptedRowMod ℓ D_adapt colVecZ) := by
  have hsum_split : ∀ (f : Fin (2 * d) → ZMod N),
      Finset.univ.sum f =
        (Finset.univ.sum fun k : Fin d => f ⟨k.val, by omega⟩) +
        (Finset.univ.sum fun k : Fin d => f ⟨d + k.val, by omega⟩) := by
    intro f
    let e : Fin d ⊕ Fin d ≃ Fin (2 * d) :=
      { toFun := fun s => match s with
          | Sum.inl k => ⟨k.val, by omega⟩
          | Sum.inr k => ⟨d + k.val, by omega⟩
        invFun := fun r =>
          if h : r.val < d then Sum.inl ⟨r.val, h⟩ else Sum.inr ⟨r.val - d, by omega⟩
        left_inv := fun s => by
          cases s with
          | inl k => simp [k.isLt]
          | inr k =>
            have hnot : ¬ (d + k.val < d) := by omega
            simp [hnot]
        right_inv := fun r => by
          by_cases h : r.val < d
          · simp [h]
          · have hsub : d + (r.val - d) = r.val := by omega
            simp [h, hsub] }
    rw [← Equiv.sum_comp e, Fintype.sum_sum_type]
    rfl
  ext h
  change (∀ x ∈ (deltaEmbed hℓN Δ).comap (adaptedColWireHom b),
      Finset.univ.sum (fun r : Fin (2 * d) => h r * x r) = 0) ↔ _
  simp only [AddSubgroup.mem_comap, adaptedColWireHom_mem_deltaEmbed_iff hℓN D_adapt hcopN hD_ndvd
    b colVecZ hdual Δ hΔ_le]
  constructor
  · intro hh
    refine ⟨fun w₁ hw₁ => ?_, fun w₂ hw₂ => ?_⟩
    · let x₁ : Fin (2 * d) → ZMod N := fun r =>
        if hr : r.val < d then
          scaleEmbed ℓ N hℓN (adaptedCoordMap (adaptedRowMod ℓ D_adapt colVecZ) w₁ ⟨r.val, hr⟩)
        else 0
      have hx₁_mem : ∃ u₁ ∈ Δ, ∃ u₂ ∈ Δ,
          (∀ k : Fin d, x₁ ⟨k.val, by omega⟩ =
            scaleEmbed ℓ N hℓN (adaptedCoordMap (adaptedRowMod ℓ D_adapt colVecZ) u₁ k)) ∧
          (∀ k : Fin d, x₁ ⟨d + k.val, by omega⟩ =
            scaleEmbed ℓ N hℓN (adaptedCoordMap (adaptedRowMod ℓ D_adapt colVecZ) u₂ k)) := by
        refine ⟨w₁, hw₁, 0, Δ.zero_mem, fun k => ?_, fun k => ?_⟩
        · simp [x₁, k.isLt]
        · have hnot : ¬ (d + k.val < d) := by omega
          simp [x₁, hnot]
      have h0 := hh x₁ hx₁_mem
      rw [hsum_split] at h0
      have hpart2 : (Finset.univ.sum fun k : Fin d => h ⟨d + k.val, by omega⟩ * x₁ ⟨d + k.val, by omega⟩) = 0 := by
        refine Finset.sum_eq_zero fun k _ => ?_
        have hnot : ¬ (d + k.val < d) := by omega
        simp [x₁, hnot]
      rw [hpart2, add_zero] at h0
      have hpart1 :
          (Finset.univ.sum fun k : Fin d => h ⟨k.val, by omega⟩ * x₁ ⟨k.val, by omega⟩) =
          scaleEmbed ℓ N hℓN (Finset.univ.sum fun k : Fin d =>
            ZMod.castHom hℓN (ZMod ℓ) (h ⟨k.val, by omega⟩) *
              adaptedCoordMap (adaptedRowMod ℓ D_adapt colVecZ) w₁ k) := by
        rw [map_sum]
        refine Finset.sum_congr rfl fun k _ => ?_
        simp only [x₁, k.isLt, ↓reduceDIte]
        exact scaleEmbed_mul_castHom hN hℓN _ _
      rw [hpart1] at h0
      exact scaleEmbed_injective hN hℓN (h0.trans (map_zero _).symm)
    · let x₂ : Fin (2 * d) → ZMod N := fun r =>
        if hr : r.val < d then 0
        else scaleEmbed ℓ N hℓN (adaptedCoordMap (adaptedRowMod ℓ D_adapt colVecZ) w₂ ⟨r.val - d, by omega⟩)
      have hx₂_mem : ∃ u₁ ∈ Δ, ∃ u₂ ∈ Δ,
          (∀ k : Fin d, x₂ ⟨k.val, by omega⟩ =
            scaleEmbed ℓ N hℓN (adaptedCoordMap (adaptedRowMod ℓ D_adapt colVecZ) u₁ k)) ∧
          (∀ k : Fin d, x₂ ⟨d + k.val, by omega⟩ =
            scaleEmbed ℓ N hℓN (adaptedCoordMap (adaptedRowMod ℓ D_adapt colVecZ) u₂ k)) := by
        refine ⟨0, Δ.zero_mem, w₂, hw₂, fun k => ?_, fun k => ?_⟩
        · simp [x₂, k.isLt]
        · have hnot : ¬ (d + k.val < d) := by omega
          have hsub : d + k.val - d = k.val := by omega
          simp only [x₂, hnot, ↓reduceDIte]
          have hfin : (⟨d + k.val - d, by omega⟩ : Fin d) = k := Fin.ext hsub
          rw [hfin]
      have h0 := hh x₂ hx₂_mem
      rw [hsum_split] at h0
      have hpart1 : (Finset.univ.sum fun k : Fin d => h ⟨k.val, by omega⟩ * x₂ ⟨k.val, by omega⟩) = 0 := by
        refine Finset.sum_eq_zero fun k _ => by simp [x₂, k.isLt]
      rw [hpart1, zero_add] at h0
      have hpart2 :
          (Finset.univ.sum fun k : Fin d => h ⟨d + k.val, by omega⟩ * x₂ ⟨d + k.val, by omega⟩) =
          scaleEmbed ℓ N hℓN (Finset.univ.sum fun k : Fin d =>
            ZMod.castHom hℓN (ZMod ℓ) (h ⟨d + k.val, by omega⟩) *
              adaptedCoordMap (adaptedRowMod ℓ D_adapt colVecZ) w₂ k) := by
        rw [map_sum]
        refine Finset.sum_congr rfl fun k _ => ?_
        have hnot : ¬ (d + k.val < d) := by omega
        have hsub : d + k.val - d = k.val := by omega
        simp only [x₂, hnot, ↓reduceDIte]
        have hfin : (⟨d + k.val - d, by omega⟩ : Fin d) = k := Fin.ext hsub
        rw [hfin]
        exact scaleEmbed_mul_castHom hN hℓN _ _
      rw [hpart2] at h0
      exact scaleEmbed_injective hN hℓN (h0.trans (map_zero _).symm)
  · rintro ⟨hh₁, hh₂⟩ x ⟨w₁, hw₁, w₂, hw₂, hx₁, hx₂⟩
    rw [hsum_split]
    have h1 : (Finset.univ.sum fun k : Fin d => h ⟨k.val, by omega⟩ * x ⟨k.val, by omega⟩) = 0 := by
      calc (Finset.univ.sum fun k : Fin d => h ⟨k.val, by omega⟩ * x ⟨k.val, by omega⟩)
          = Finset.univ.sum fun k : Fin d =>
              scaleEmbed ℓ N hℓN (ZMod.castHom hℓN (ZMod ℓ) (h ⟨k.val, by omega⟩) *
                adaptedCoordMap (adaptedRowMod ℓ D_adapt colVecZ) w₁ k) := by
            refine Finset.sum_congr rfl fun k _ => by
              rw [hx₁ k, scaleEmbed_mul_castHom hN hℓN]
        _ = scaleEmbed ℓ N hℓN (Finset.univ.sum fun k : Fin d =>
              ZMod.castHom hℓN (ZMod ℓ) (h ⟨k.val, by omega⟩) *
                adaptedCoordMap (adaptedRowMod ℓ D_adapt colVecZ) w₁ k) := (map_sum _ _ _).symm
        _ = 0 := by rw [hh₁ w₁ hw₁, map_zero]
    have h2 : (Finset.univ.sum fun k : Fin d => h ⟨d + k.val, by omega⟩ * x ⟨d + k.val, by omega⟩) = 0 := by
      calc (Finset.univ.sum fun k : Fin d => h ⟨d + k.val, by omega⟩ * x ⟨d + k.val, by omega⟩)
          = Finset.univ.sum fun k : Fin d =>
              scaleEmbed ℓ N hℓN (ZMod.castHom hℓN (ZMod ℓ) (h ⟨d + k.val, by omega⟩) *
                adaptedCoordMap (adaptedRowMod ℓ D_adapt colVecZ) w₂ k) := by
            refine Finset.sum_congr rfl fun k _ => by
              rw [hx₂ k, scaleEmbed_mul_castHom hN hℓN]
        _ = scaleEmbed ℓ N hℓN (Finset.univ.sum fun k : Fin d =>
              ZMod.castHom hℓN (ZMod ℓ) (h ⟨d + k.val, by omega⟩) *
                adaptedCoordMap (adaptedRowMod ℓ D_adapt colVecZ) w₂ k) := (map_sum _ _ _).symm
        _ = 0 := by rw [hh₂ w₂ hw₂, map_zero]
    rw [h1, h2, add_zero]

/-- `adaptedColQuotHom b Δ_fin` is surjective onto `(Δ_fin ⊔ im B) ⧸ Δ_fin`. -/
theorem adaptedColQuotHom_surjective {d n N : ℕ} (b : Fin d → (Fin n → ℤ))
    (Δ_fin : AddSubgroup (Fin (2 * n) → ZMod N)) :
    Function.Surjective (adaptedColQuotHom (N := N) b Δ_fin) := by
  intro z
  induction z using QuotientAddGroup.induction_on with | H v =>
  rcases AddSubgroup.mem_sup.mp v.2 with ⟨δ, hδ, u, ⟨_, ⟨x, rfl⟩, rfl⟩, hv⟩
  refine ⟨x, ?_⟩
  change QuotientAddGroup.mk
      (⟨wireAmbientToFin n N (adaptedColWireHom b x), _⟩ :
        ↥(Δ_fin ⊔ (adaptedColWireHom (N := N) b).range.map (wireAmbientToFin n N).toAddMonoidHom)) =
    QuotientAddGroup.mk v
  rw [QuotientAddGroup.eq]
  change -(wireAmbientToFin n N (adaptedColWireHom b x)) + v.1 ∈ Δ_fin
  rw [← hv]
  simp only [AddEquiv.toAddMonoidHom_eq_coe, AddMonoidHom.coe_ofClass]
  have hcancel : -(wireAmbientToFin n N (adaptedColWireHom b x)) +
      (δ + wireAmbientToFin n N (adaptedColWireHom b x)) = δ := by abel
  rw [hcancel]
  exact hδ

/-- `R_ref_fin` (the embedded `2^s`-torsion adapted subgroup) lies inside `im B_fin`. -/
theorem dyadicAdaptedEmbed_range_le_adaptedColWireHom_range {d n s N : ℕ}
    (hsN : 2 ^ s ∣ N) (b : Fin d → (Fin n → ℤ)) :
    (dyadicAdaptedEmbed hsN b).range ≤ (adaptedColWireHom (N := N) b).range := by
  rintro _ ⟨⟨u₁, u₂⟩, rfl⟩
  refine ⟨fun r =>
      if hr : r.val < d then scaleEmbed (2 ^ s) N hsN (u₁ ⟨r.val, hr⟩)
      else scaleEmbed (2 ^ s) N hsN (u₂ ⟨r.val - d, by omega⟩), ?_⟩
  ext i
  · change (Finset.univ.sum fun k : Fin d =>
      (if h : k.val < d then scaleEmbed (2 ^ s) N hsN (u₁ ⟨k.val, h⟩)
        else scaleEmbed (2 ^ s) N hsN (u₂ ⟨k.val - d, by omega⟩)) * (b k i : ZMod N)) = _
    refine Finset.sum_congr rfl fun k _ => by simp [k.isLt]
  · change (Finset.univ.sum fun k : Fin d =>
      (if h : d + k.val < d then scaleEmbed (2 ^ s) N hsN (u₁ ⟨d + k.val, h⟩)
        else scaleEmbed (2 ^ s) N hsN (u₂ ⟨d + k.val - d, by omega⟩)) * (b k i : ZMod N)) = _
    refine Finset.sum_congr rfl fun k _ => ?_
    have hnot : ¬ (d + k.val < d) := by omega
    have hsub : d + k.val - d = k.val := by omega
    simp only [hnot, ↓reduceDIte]
    have hfin : (⟨d + k.val - d, by omega⟩ : Fin d) = k := Fin.ext hsub
    rw [hfin]

/-- **Exact Cardinality of `AUmodΔ = (Δ + im B) / Δ`:**
Equals `(N / ℓ)^(2d) * ℓ^(2(d - finrank Δ)) = Nat.card (adaptedAnnihilator ...)`. -/
theorem card_AUmodΔ_eq_card_adaptedAnnihilator {d n N ℓ : ℕ} [Fact ℓ.Prime]
    (hN : 0 < N) (hℓN : ℓ ∣ N)
    (D_adapt : ℕ) (hcopN : Nat.Coprime D_adapt N) (hD_ndvd : ¬ (ℓ ∣ D_adapt))
    (b colVecZ : Fin d → (Fin n → ℤ))
    (hdual : ∀ k j : Fin d,
      Finset.univ.sum (fun i : Fin n => colVecZ k i * b j i) =
        if k = j then (D_adapt : ℤ) else 0)
    (Δ : Submodule (ZMod ℓ) (Fin n → ZMod ℓ))
    (hΔ_le : Δ ≤ adaptedContainer ℓ b) :
    let Δ_fin : AddSubgroup (Fin (2 * n) → ZMod N) :=
      (deltaEmbed hℓN Δ).map (wireAmbientToFin n N).toAddMonoidHom
    let imB_fin : AddSubgroup (Fin (2 * n) → ZMod N) :=
      (adaptedColWireHom (N := N) b).range.map (wireAmbientToFin n N).toAddMonoidHom
    Nat.card (↥(Δ_fin ⊔ imB_fin) ⧸ Δ_fin.addSubgroupOf (Δ_fin ⊔ imB_fin)) =
      (N / ℓ) ^ (2 * d) * ℓ ^ (2 * (d - Module.finrank (ZMod ℓ) Δ)) ∧
    Nat.card (↥(Δ_fin ⊔ imB_fin) ⧸ Δ_fin.addSubgroupOf (Δ_fin ⊔ imB_fin)) =
      Nat.card (adaptedAnnihilator N ℓ hℓN Δ (adaptedRowMod ℓ D_adapt colVecZ)) := by
  intro Δ_fin imB_fin
  have : NeZero N := ⟨hN.ne'⟩
  have : NeZero ℓ := ⟨(Fact.out : Nat.Prime ℓ).ne_zero⟩
  let qB := adaptedColQuotHom (N := N) b Δ_fin
  have hqB_surj : Function.Surjective qB := adaptedColQuotHom_surjective b Δ_fin
  have hker_eq : qB.ker = (deltaEmbed hℓN Δ).comap (adaptedColWireHom b) := by
    ext x
    simp only [AddMonoidHom.mem_ker, AddSubgroup.mem_comap, qB, adaptedColQuotHom,
      AddMonoidHom.comp_apply, AddMonoidHom.coe_mk, ZeroHom.coe_mk]
    constructor
    · intro hx
      have hmem : wireAmbientToFin n N (adaptedColWireHom b x) ∈ Δ_fin :=
        (QuotientAddGroup.eq_zero_iff
          (⟨wireAmbientToFin n N (adaptedColWireHom b x),
            AddSubgroup.mem_sup_right ⟨adaptedColWireHom b x, ⟨x, rfl⟩, rfl⟩⟩ :
            ↥(Δ_fin ⊔ imB_fin))).mp hx
      rcases hmem with ⟨z, hz, hzeq⟩
      have hzx : z = adaptedColWireHom b x := (wireAmbientToFin n N).injective hzeq
      rwa [← hzx]
    · intro hx
      exact (QuotientAddGroup.eq_zero_iff
        (⟨wireAmbientToFin n N (adaptedColWireHom b x),
          AddSubgroup.mem_sup_right ⟨adaptedColWireHom b x, ⟨x, rfl⟩, rfl⟩⟩ :
          ↥(Δ_fin ⊔ imB_fin))).mpr ⟨adaptedColWireHom b x, hx, rfl⟩
  have hinj_coord : Set.InjOn (adaptedCoordMap (adaptedRowMod ℓ D_adapt colVecZ)) (Δ : Set (Fin n → ZMod ℓ)) :=
    adaptedCoordMap_injOn_delta D_adapt hD_ndvd b colVecZ hdual Δ hΔ_le
  -- Bijection `(Δ × Δ) ≃ qB.ker`
  let ΦΔ : Δ →ₗ[ZMod ℓ] (Fin d → ZMod ℓ) :=
    (adaptedCoordMap (adaptedRowMod ℓ D_adapt colVecZ)).comp Δ.subtype
  have hΦΔ_inj : Function.Injective ΦΔ := fun u v huv => Subtype.ext (hinj_coord u.2 v.2 huv)
  have hrank_le : Module.finrank (ZMod ℓ) Δ ≤ d := by
    have hle := LinearMap.finrank_le_finrank_of_injective hΦΔ_inj
    rwa [Module.finrank_fin_fun] at hle
  let fKer : (Δ × Δ) → ↥((deltaEmbed hℓN Δ).comap (adaptedColWireHom b)) :=
    fun p =>
      ⟨fun r =>
          if hr : r.val < d then
            scaleEmbed ℓ N hℓN (adaptedCoordMap (adaptedRowMod ℓ D_adapt colVecZ) p.1.1 ⟨r.val, hr⟩)
          else
            scaleEmbed ℓ N hℓN (adaptedCoordMap (adaptedRowMod ℓ D_adapt colVecZ) p.2.1 ⟨r.val - d, by omega⟩),
       by
        rw [AddSubgroup.mem_comap,
          adaptedColWireHom_mem_deltaEmbed_iff hℓN D_adapt hcopN hD_ndvd b colVecZ hdual Δ hΔ_le]
        refine ⟨p.1.1, p.1.2, p.2.1, p.2.2, fun k => ?_, fun k => ?_⟩
        · simp [k.isLt]
        · have hnot : ¬ (d + k.val < d) := by omega
          have hsub : d + k.val - d = k.val := by omega
          simp only [hnot, ↓reduceDIte]
          have hfin : (⟨d + k.val - d, by omega⟩ : Fin d) = k := Fin.ext hsub
          rw [hfin]⟩
  have hfKer_bij : Function.Bijective fKer := by
    refine ⟨?_, ?_⟩
    · intro p q hpq
      have hfun := congrArg Subtype.val hpq
      have h1 : ΦΔ p.1 = ΦΔ q.1 := by
        ext k
        have hk := congrFun hfun ⟨k.val, by omega⟩
        simp only [fKer, k.isLt, ↓reduceDIte] at hk
        exact scaleEmbed_injective hN hℓN hk
      have h2 : ΦΔ p.2 = ΦΔ q.2 := by
        ext k
        have hk := congrFun hfun ⟨d + k.val, by omega⟩
        have hnot : ¬ (d + k.val < d) := by omega
        have hsub : d + k.val - d = k.val := by omega
        simp only [fKer, hnot, ↓reduceDIte] at hk
        have hfin : (⟨d + k.val - d, by omega⟩ : Fin d) = k := Fin.ext hsub
        rw [hfin] at hk
        exact scaleEmbed_injective hN hℓN hk
      exact Prod.ext (hΦΔ_inj h1) (hΦΔ_inj h2)
    · rintro ⟨x, hx⟩
      rw [AddSubgroup.mem_comap,
        adaptedColWireHom_mem_deltaEmbed_iff hℓN D_adapt hcopN hD_ndvd b colVecZ hdual Δ hΔ_le] at hx
      rcases hx with ⟨w₁, hw₁, w₂, hw₂, hx₁, hx₂⟩
      refine ⟨(⟨w₁, hw₁⟩, ⟨w₂, hw₂⟩), Subtype.ext ?_⟩
      ext r
      by_cases hr : r.val < d
      · simp only [fKer, hr, ↓reduceDIte]
        exact (hx₁ ⟨r.val, hr⟩).symm
      · simp only [fKer, hr, ↓reduceDIte]
        have hsub : d + (r.val - d) = r.val := by omega
        have h := (hx₂ ⟨r.val - d, by omega⟩).symm
        have hfin : (⟨d + (r.val - d), by omega⟩ : Fin (2 * d)) = r := Fin.ext hsub
        rwa [hfin] at h
  have hker_card : Nat.card qB.ker = ℓ ^ (2 * Module.finrank (ZMod ℓ) Δ) := by
    rw [hker_eq, ← Nat.card_congr (Equiv.ofBijective fKer hfKer_bij)]
    let _ : Fintype Δ := Fintype.ofFinite Δ
    rw [Nat.card_prod, Nat.card_eq_fintype_card,
      Module.card_eq_pow_finrank (K := ZMod ℓ) (V := Δ), ZMod.card, ← pow_add, two_mul]
  have hmul : Nat.card (Fin (2 * d) → ZMod N) =
      Nat.card qB.ker * Nat.card (↥(Δ_fin ⊔ imB_fin) ⧸ Δ_fin.addSubgroupOf (Δ_fin ⊔ imB_fin)) := by
    have hq := AddSubgroup.card_mul_index qB.ker
    have heq : qB.ker.index =
        Nat.card (↥(Δ_fin ⊔ imB_fin) ⧸ Δ_fin.addSubgroupOf (Δ_fin ⊔ imB_fin)) := by
      rw [AddSubgroup.index_eq_card]
      exact Nat.card_congr (QuotientAddGroup.quotientKerEquivOfSurjective qB hqB_surj).toEquiv
    rw [heq] at hq
    exact hq.symm
  have hdom : Nat.card (Fin (2 * d) → ZMod N) = N ^ (2 * d) := by
    rw [Nat.card_eq_fintype_card, Fintype.card_fun, ZMod.card, Fintype.card_fin]
  have hN_split : N ^ (2 * d) =
      ℓ ^ (2 * Module.finrank (ZMod ℓ) Δ) *
        ((N / ℓ) ^ (2 * d) * ℓ ^ (2 * (d - Module.finrank (ZMod ℓ) Δ))) := by
    have hexp : 2 * Module.finrank (ZMod ℓ) Δ + 2 * (d - Module.finrank (ZMod ℓ) Δ) = 2 * d := by
      omega
    calc N ^ (2 * d) = ((N / ℓ) * ℓ) ^ (2 * d) := by rw [Nat.div_mul_cancel hℓN]
      _ = (N / ℓ) ^ (2 * d) * ℓ ^ (2 * d) := mul_pow _ _ _
      _ = (N / ℓ) ^ (2 * d) * (ℓ ^ (2 * Module.finrank (ZMod ℓ) Δ) *
            ℓ ^ (2 * (d - Module.finrank (ZMod ℓ) Δ))) := by rw [← pow_add, hexp]
      _ = ℓ ^ (2 * Module.finrank (ZMod ℓ) Δ) *
            ((N / ℓ) ^ (2 * d) * ℓ ^ (2 * (d - Module.finrank (ZMod ℓ) Δ))) := by ring
  rw [hdom, hker_card, hN_split] at hmul
  have hcard_eq : Nat.card (↥(Δ_fin ⊔ imB_fin) ⧸ Δ_fin.addSubgroupOf (Δ_fin ⊔ imB_fin)) =
      (N / ℓ) ^ (2 * d) * ℓ ^ (2 * (d - Module.finrank (ZMod ℓ) Δ)) :=
    Nat.eq_of_mul_eq_mul_left (pow_pos (Fact.out : Nat.Prime ℓ).pos _) hmul.symm
  exact ⟨hcard_eq, hcard_eq.trans (card_adaptedAnnihilator hN hℓN Δ _ hinj_coord).symm⟩

theorem tendsto_floor_logb_mul_log2_div_log {c : ℝ} (hc : 0 ≤ c) {kSeq : ℕ → ℝ}
    (hk_grow : ∀ R : ℝ, ∃ m₀ : ℕ, ∀ m, m₀ ≤ m → R ≤ Real.log (kSeq m)) :
    Filter.Tendsto
      (fun m => (Nat.floor (c * Real.logb 2 (kSeq m)) : ℝ) * Real.log 2 / Real.log (kSeq m))
      Filter.atTop (nhds c) := by
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hinv_tendsto : Filter.Tendsto (fun m => Real.log 2 / Real.log (kSeq m)) Filter.atTop (nhds 0) := by
    rw [Metric.tendsto_atTop]
    intro ε hε
    rcases hk_grow (Real.log 2 / ε + 1) with ⟨m₀, hm₀⟩
    refine ⟨m₀, fun m hm => ?_⟩
    have hlog_ge : Real.log 2 / ε + 1 ≤ Real.log (kSeq m) := hm₀ m hm
    have hlog_pos : 0 < Real.log (kSeq m) := by linarith [div_pos hlog2_pos hε]
    rw [Real.dist_eq, sub_zero, abs_of_pos (div_pos hlog2_pos hlog_pos), div_lt_iff₀ hlog_pos]
    have h1 : Real.log 2 < ε * (Real.log 2 / ε + 1) := by
      have : ε * (Real.log 2 / ε + 1) = Real.log 2 + ε := by field_simp [hε.ne']
      linarith
    exact lt_of_lt_of_le h1 (mul_le_mul_of_nonneg_left hlog_ge hε.le)
  have hlow_tendsto : Filter.Tendsto (fun m => c - Real.log 2 / Real.log (kSeq m)) Filter.atTop (nhds c) := by
    simpa using tendsto_const_nhds.sub hinv_tendsto
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlow_tendsto tendsto_const_nhds ?_ ?_
  · rw [Filter.eventually_atTop]
    rcases hk_grow 1 with ⟨m₀, hm₀⟩
    refine ⟨m₀, fun m hm => ?_⟩
    have hlog_pos : 0 < Real.log (kSeq m) := lt_of_lt_of_le zero_lt_one (hm₀ m hm)
    have hlt := Nat.sub_one_lt_floor (c * Real.logb 2 (kSeq m))
    have hmul := mul_le_mul_of_nonneg_right hlt.le (div_nonneg hlog2_pos.le hlog_pos.le)
    have hid : (c * Real.logb 2 (kSeq m) - 1) * (Real.log 2 / Real.log (kSeq m)) =
        c - Real.log 2 / Real.log (kSeq m) := by
      rw [Real.logb]
      field_simp [hlog2_pos.ne', hlog_pos.ne']
    rw [hid] at hmul
    simpa [mul_div_assoc] using hmul
  · rw [Filter.eventually_atTop]
    rcases hk_grow 1 with ⟨m₀, hm₀⟩
    refine ⟨m₀, fun m hm => ?_⟩
    have hlog_pos : 0 < Real.log (kSeq m) := lt_of_lt_of_le zero_lt_one (hm₀ m hm)
    have hlogb_nn : 0 ≤ Real.logb 2 (kSeq m) := by
      rw [Real.logb]; exact div_nonneg hlog_pos.le hlog2_pos.le
    have hle := Nat.floor_le (mul_nonneg hc hlogb_nn)
    have hmul := mul_le_mul_of_nonneg_right hle (div_nonneg hlog2_pos.le hlog_pos.le)
    have hid : c * Real.logb 2 (kSeq m) * (Real.log 2 / Real.log (kSeq m)) = c := by
      rw [Real.logb]
      field_simp [hlog2_pos.ne', hlog_pos.ne']
    rw [hid] at hmul
    simpa [mul_div_assoc] using hmul

private lemma tendsto_log_ell_div_log_ceil_rpow {ν : ℝ} (hν : 0 < ν)
    (ℓSeq : ℕ → ℕ) (hprime : ∀ m, Nat.Prime (ℓSeq m))
    (hgrow : ∀ M : ℕ, ∃ m₀ : ℕ, ∀ m, m₀ ≤ m → M ≤ ℓSeq m) :
    Filter.Tendsto
      (fun m => Real.log (ℓSeq m : ℝ) / Real.log (Nat.ceil ((ℓSeq m : ℝ) ^ ν) : ℝ))
      Filter.atTop (nhds (1 / ν)) := by
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hk_grow : ∀ R : ℝ, ∃ m₀ : ℕ, ∀ m, m₀ ≤ m →
      R ≤ Real.log (Nat.ceil ((ℓSeq m : ℝ) ^ ν) : ℝ) := by
    intro R
    rcases hgrow (Nat.ceil (Real.exp (max R 1 / ν)) + 2) with ⟨m₀, hm₀⟩
    refine ⟨m₀, fun m hm => ?_⟩
    have hℓ_ge : Real.exp (max R 1 / ν) ≤ (ℓSeq m : ℝ) := by
      have h1 : (Nat.ceil (Real.exp (max R 1 / ν)) : ℝ) ≤ (ℓSeq m : ℝ) := by
        exact_mod_cast le_trans (Nat.le_add_right _ 2) (hm₀ m hm)
      exact le_trans (Nat.le_ceil _) h1
    have hpow_ge : Real.exp (max R 1) ≤ (ℓSeq m : ℝ) ^ ν := by
      calc Real.exp (max R 1) = (Real.exp (max R 1 / ν)) ^ ν := by
            rw [← Real.exp_mul, div_mul_cancel₀ _ hν.ne']
        _ ≤ (ℓSeq m : ℝ) ^ ν := Real.rpow_le_rpow (Real.exp_pos _).le hℓ_ge hν.le
    have hceil_ge : Real.exp (max R 1) ≤ (Nat.ceil ((ℓSeq m : ℝ) ^ ν) : ℝ) :=
      le_trans hpow_ge (Nat.le_ceil _)
    calc R ≤ max R 1 := le_max_left _ _
      _ = Real.log (Real.exp (max R 1)) := (Real.log_exp _).symm
      _ ≤ Real.log (Nat.ceil ((ℓSeq m : ℝ) ^ ν) : ℝ) := Real.log_le_log (Real.exp_pos _) hceil_ge
  have hinv_tendsto :
      Filter.Tendsto
        (fun m => Real.log 2 / (ν * Real.log (Nat.ceil ((ℓSeq m : ℝ) ^ ν) : ℝ)))
        Filter.atTop (nhds 0) := by
    rw [Metric.tendsto_atTop]
    intro ε hε
    rcases hk_grow (Real.log 2 / (ν * ε) + 1) with ⟨m₀, hm₀⟩
    refine ⟨m₀, fun m hm => ?_⟩
    have hlog_ge := hm₀ m hm
    have hlog_pos : 0 < Real.log (Nat.ceil ((ℓSeq m : ℝ) ^ ν) : ℝ) := by
      linarith [div_pos hlog2_pos (mul_pos hν hε)]
    rw [Real.dist_eq, sub_zero, abs_of_pos (div_pos hlog2_pos (mul_pos hν hlog_pos)),
      div_lt_iff₀ (mul_pos hν hlog_pos)]
    have h1 : Real.log 2 < ε * (ν * (Real.log 2 / (ν * ε) + 1)) := by
      have : ε * (ν * (Real.log 2 / (ν * ε) + 1)) = Real.log 2 + ε * ν := by
        field_simp [hν.ne', hε.ne']
      linarith [mul_pos hε hν]
    exact lt_of_lt_of_le h1
      (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hlog_ge hν.le) hε.le)
  have hlow_tendsto :
      Filter.Tendsto
        (fun m => 1 / ν - Real.log 2 / (ν * Real.log (Nat.ceil ((ℓSeq m : ℝ) ^ ν) : ℝ)))
        Filter.atTop (nhds (1 / ν)) := by
    simpa using tendsto_const_nhds.sub hinv_tendsto
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlow_tendsto tendsto_const_nhds ?_ ?_
  · rw [Filter.eventually_atTop]
    rcases hk_grow 1 with ⟨m₀, hm₀⟩
    refine ⟨m₀, fun m hm => ?_⟩
    have hℓ_pos : (0 : ℝ) < (ℓSeq m : ℝ) := by exact_mod_cast (hprime m).pos
    have hℓ_ge1 : (1 : ℝ) ≤ (ℓSeq m : ℝ) := by exact_mod_cast (hprime m).one_lt.le
    have hrpow_ge1 : (1 : ℝ) ≤ (ℓSeq m : ℝ) ^ ν := Real.one_le_rpow hℓ_ge1 hν.le
    have hk_pos : (0 : ℝ) < (Nat.ceil ((ℓSeq m : ℝ) ^ ν) : ℝ) :=
      lt_of_lt_of_le zero_lt_one (le_trans hrpow_ge1 (Nat.le_ceil _))
    have hk_le : (Nat.ceil ((ℓSeq m : ℝ) ^ ν) : ℝ) ≤ 2 * (ℓSeq m : ℝ) ^ ν := by
      have hlt := Nat.ceil_lt_add_one (le_trans zero_le_one hrpow_ge1)
      linarith
    have hlog_le : Real.log (Nat.ceil ((ℓSeq m : ℝ) ^ ν) : ℝ) ≤ Real.log 2 + ν * Real.log (ℓSeq m : ℝ) := by
      calc Real.log (Nat.ceil ((ℓSeq m : ℝ) ^ ν) : ℝ)
          ≤ Real.log (2 * (ℓSeq m : ℝ) ^ ν) := Real.log_le_log hk_pos hk_le
        _ = Real.log 2 + Real.log ((ℓSeq m : ℝ) ^ ν) :=
            Real.log_mul (by norm_num) (Real.rpow_pos_of_pos hℓ_pos _).ne'
        _ = Real.log 2 + ν * Real.log (ℓSeq m : ℝ) := by rw [Real.log_rpow hℓ_pos]
    have hlogk_pos : 0 < Real.log (Nat.ceil ((ℓSeq m : ℝ) ^ ν) : ℝ) :=
      lt_of_lt_of_le zero_lt_one (hm₀ m hm)
    have hνlog_pos : 0 < ν * Real.log (Nat.ceil ((ℓSeq m : ℝ) ^ ν) : ℝ) := mul_pos hν hlogk_pos
    rw [sub_le_iff_le_add]
    have h1 : Real.log (Nat.ceil ((ℓSeq m : ℝ) ^ ν) : ℝ) - Real.log 2 ≤ ν * Real.log (ℓSeq m : ℝ) := by
      linarith
    have h2 := div_le_div_of_nonneg_right h1 hνlog_pos.le
    have hleft :
        (Real.log (Nat.ceil ((ℓSeq m : ℝ) ^ ν) : ℝ) - Real.log 2) /
          (ν * Real.log (Nat.ceil ((ℓSeq m : ℝ) ^ ν) : ℝ)) =
        1 / ν - Real.log 2 / (ν * Real.log (Nat.ceil ((ℓSeq m : ℝ) ^ ν) : ℝ)) := by
      field_simp [hν.ne', hlogk_pos.ne']
    have hright :
        ν * Real.log (ℓSeq m : ℝ) / (ν * Real.log (Nat.ceil ((ℓSeq m : ℝ) ^ ν) : ℝ)) =
        Real.log (ℓSeq m : ℝ) / Real.log (Nat.ceil ((ℓSeq m : ℝ) ^ ν) : ℝ) := by
      field_simp [hν.ne', hlogk_pos.ne']
    rw [hleft, hright] at h2
    linarith
  · rw [Filter.eventually_atTop]
    rcases hk_grow 1 with ⟨m₀, hm₀⟩
    refine ⟨m₀, fun m hm => ?_⟩
    have hℓ_pos : (0 : ℝ) < (ℓSeq m : ℝ) := by exact_mod_cast (hprime m).pos
    have hlog_ge : ν * Real.log (ℓSeq m : ℝ) ≤ Real.log (Nat.ceil ((ℓSeq m : ℝ) ^ ν) : ℝ) := by
      rw [← Real.log_rpow hℓ_pos]
      exact Real.log_le_log (Real.rpow_pos_of_pos hℓ_pos _) (Nat.le_ceil _)
    have hlogk_pos : 0 < Real.log (Nat.ceil ((ℓSeq m : ℝ) ^ ν) : ℝ) :=
      lt_of_lt_of_le zero_lt_one (hm₀ m hm)
    rw [div_le_div_iff₀ hlogk_pos hν]
    linarith

/-- **Finite-to-Limiting Reference-Packet Realization (`v1` lines 2026–2089):**
From `real : FiniteWireSeqRealization W kSeq NSeq` and the two concrete identification equations
`hColSrc` and `hcolHom` identifying `prodObj (ColSrc ∘ c_ref)` and `prodHom (colHom ∘ c_ref)`
with `fullSeq (2 * d) NSeq` and `adaptedColSeqHom bSeq`, derives ALL reference-packet
homomorphisms, surjectivity, commutativity, Pontryagin annihilator equality, and exact limiting
`logCard` (state arrows enter downstream in `C97_ApplicationWiring` from the column/row hypotheses):
1. `q_AU := castHom hColSrc.symm rfl (real.realHom q_AU_fin)` is surjective (`W.IsSurj q_AU`),
2. `q ∘ colHom = i_bar ∘ q_AU`,
3. `i_bar ∘ qR_to_AU = incl_qR`,
4. `∀ m, H_ann_fin m = adaptedAnnihilator (NSeq m) (ℓSeq m) (hℓN m) (ΔSeq m) (adaptedRowMod ...)`,
5. `W.logCard (real.realObj AUmodΔ_seq) = 2 * d * (B_res + C_res) + 2 * (d - r_const) / ν`, and
6. `subgroupLogCardRatio ... (H_ann_fin m) (Real.log (kSeq m)) → W.logCard (real.realObj AUmodΔ_seq)`. -/
theorem real_lemma51_reference_packet_cast
    {W : WireOrderSystem} {d n r_const weight : ℕ} {B_res C_res ν τ : ℝ}
    (hB_res : 0 < B_res) (hC_res : (weight : ℝ) / 2 < C_res)
    (hν : 0 < ν) (hτB : τ < B_res)
    (ℓSeq : ℕ → ℕ) (hprime : ∀ m, Nat.Prime (ℓSeq m))
    (hgrow : ∀ M : ℕ, ∃ m₀ : ℕ, ∀ m, m₀ ≤ m → M ≤ ℓSeq m)
    (ΔSeq : ∀ m, Submodule (ZMod (ℓSeq m)) (Fin n → ZMod (ℓSeq m)))
    (hrank_const : ∀ m,
      let _ : Fact (Nat.Prime (ℓSeq m)) := ⟨hprime m⟩
      Module.finrank (ZMod (ℓSeq m)) (ΔSeq m) = r_const)
    (D_adapt : ℕ → ℕ) (hcop2 : ∀ m, Nat.Coprime (D_adapt m) 2)
    (hD_ndvd : ∀ m, ¬ (ℓSeq m ∣ D_adapt m))
    (bSeq colSeq : ℕ → Fin d → (Fin n → ℤ))
    (hdual : ∀ m (k j : Fin d),
      Finset.univ.sum (fun i : Fin n => colSeq m k i * bSeq m j i) =
        if k = j then (D_adapt m : ℤ) else 0)
    (hΔ_le : ∀ m, ΔSeq m ≤ adaptedContainer (ℓSeq m) (bSeq m))
    (real : FiniteWireSeqRealization W
      (fun m => (Nat.ceil ((ℓSeq m : ℝ) ^ ν) : ℝ))
      (fun m => mixedWireMod B_res C_res weight (Nat.ceil ((ℓSeq m : ℝ) ^ ν) : ℝ) (ℓSeq m)))
    {A U : W.Obj} (colHom : W.Hom U A)
    (hA : A = real.realObj (MixedSubquotSeq.fullSeq (2 * n)
      (fun m => mixedWireMod B_res C_res weight (Nat.ceil ((ℓSeq m : ℝ) ^ ν) : ℝ) (ℓSeq m))))
    (hU : U = real.realObj (MixedSubquotSeq.fullSeq (2 * d)
      (fun m => mixedWireMod B_res C_res weight (Nat.ceil ((ℓSeq m : ℝ) ^ ν) : ℝ) (ℓSeq m))))
    (hcolHom : W.castHom hU hA colHom =
      real.realHom (adaptedColSeqHom
        (NSeq := fun m => mixedWireMod B_res C_res weight (Nat.ceil ((ℓSeq m : ℝ) ^ ν) : ℝ) (ℓSeq m))
        bSeq)) :
    let kSeq : ℕ → ℝ := fun m => (Nat.ceil ((ℓSeq m : ℝ) ^ ν) : ℝ)
    let sSeq : ℕ → ℕ := fun m => Nat.floor (τ * Real.logb 2 (kSeq m))
    let NSeq : ℕ → ℕ := fun m => mixedWireMod B_res C_res weight (kSeq m) (ℓSeq m)
    have hk1 : ∀ m, 1 ≤ kSeq m := fun m => by
      have hℓ1 : (1 : ℝ) ≤ (ℓSeq m : ℝ) := by exact_mod_cast (hprime m).one_lt.le
      exact le_trans (Real.one_le_rpow hℓ1 hν.le) (Nat.le_ceil _)
    let hℓN : ∀ m, ℓSeq m ∣ NSeq m := fun m => ell_dvd_mixedWireMod _ _ _ _ _
    let hsN : ∀ m, 2 ^ sSeq m ∣ NSeq m := fun m => pow2_floor_dvd_mixedWireMod hτB (hk1 m)
    let A_seq := MixedSubquotSeq.fullSeq (2 * n) NSeq
    let Δ_fin : ∀ m, AddSubgroup (Fin (2 * n) → ZMod (NSeq m)) :=
      fun m => (deltaEmbed (hℓN m) (ΔSeq m)).map (wireAmbientToFin n (NSeq m)).toAddMonoidHom
    let R_ref_fin : ∀ m, AddSubgroup (Fin (2 * n) → ZMod (NSeq m)) :=
      fun m => (dyadicAdaptedEmbed (hsN m) (bSeq m)).range.map
        (wireAmbientToFin n (NSeq m)).toAddMonoidHom
    let imB_fin : ∀ m, AddSubgroup (Fin (2 * n) → ZMod (NSeq m)) :=
      fun m => (adaptedColWireHom (N := NSeq m) (bSeq m)).range.map
        (wireAmbientToFin n (NSeq m)).toAddMonoidHom
    let AmodΔ_seq := A_seq.quotSeq Δ_fin (fun _ => bot_le) (fun _ => le_top)
    let qR_seq := AmodΔ_seq.subSeq (fun m => Δ_fin m ⊔ R_ref_fin m) (fun _ => le_sup_left) (fun _ => le_top)
    let AUmodΔ_seq := AmodΔ_seq.subSeq (fun m => Δ_fin m ⊔ imB_fin m) (fun _ => le_sup_left) (fun _ => le_top)
    let q : W.Hom A (real.realObj AmodΔ_seq) :=
      W.castHom hA.symm rfl (real.realHom (A_seq.quotMk Δ_fin (fun _ => bot_le) (fun _ => le_top)))
    let q_AU : W.Hom U (real.realObj AUmodΔ_seq) :=
      W.castHom hU.symm rfl (real.realHom (adaptedColQuotSeqHom (NSeq := NSeq) bSeq Δ_fin))
    let i_bar : W.Hom (real.realObj AUmodΔ_seq) (real.realObj AmodΔ_seq) :=
      real.realHom (AmodΔ_seq.subIncl (fun m => Δ_fin m ⊔ imB_fin m) (fun _ => le_sup_left) (fun _ => le_top))
    let H_ann_fin : ∀ m, AddSubgroup (Fin (2 * d) → ZMod (NSeq m)) :=
      adaptedColKerAnn (NSeq := NSeq) ℓSeq hℓN bSeq ΔSeq
    W.IsSurj q_AU ∧
    W.compHom q colHom = W.compHom i_bar q_AU ∧
    (∃ qR_to_AU : W.Hom (real.realObj qR_seq) (real.realObj AUmodΔ_seq),
      W.compHom i_bar qR_to_AU =
        real.realHom (AmodΔ_seq.subIncl (fun m => Δ_fin m ⊔ R_ref_fin m)
          (fun _ => le_sup_left) (fun _ => le_top))) ∧
    (∀ m,
      let _ : Fact (Nat.Prime (ℓSeq m)) := ⟨hprime m⟩
      H_ann_fin m = adaptedAnnihilator (NSeq m) (ℓSeq m) (hℓN m) (ΔSeq m)
        (adaptedRowMod (ℓSeq m) (D_adapt m) (colSeq m))) ∧
    W.logCard (real.realObj AUmodΔ_seq) =
      2 * (d : ℝ) * (B_res + C_res) + 2 * ((d - r_const : ℕ) : ℝ) / ν ∧
    Filter.Tendsto
      (fun m => subgroupLogCardRatio
        (Nat.mul_pos (Nat.mul_pos (Nat.pow_pos Nat.zero_lt_two) (hprime m).pos) (Nat.pow_pos Nat.zero_lt_two))
        (H_ann_fin m) (Real.log (kSeq m)))
      Filter.atTop (nhds (W.logCard (real.realObj AUmodΔ_seq))) := by
  cases hA
  cases hU
  change colHom = _ at hcolHom
  subst hcolHom
  intro kSeq sSeq NSeq hk1 hℓN hsN A_seq Δ_fin R_ref_fin imB_fin AmodΔ_seq qR_seq AUmodΔ_seq
    q q_AU i_bar H_ann_fin
  have hN_pos : ∀ m, 0 < NSeq m := fun m =>
    Nat.mul_pos (Nat.mul_pos (Nat.pow_pos Nat.zero_lt_two) (hprime m).pos) (Nat.pow_pos Nat.zero_lt_two)
  have hcopN : ∀ m, Nat.Coprime (D_adapt m) (NSeq m) := fun m => by
    have hcop_ell : Nat.Coprime (D_adapt m) (ℓSeq m) :=
      ((hprime m).coprime_iff_not_dvd.mpr (hD_ndvd m)).symm
    exact (((hcop2 m).pow_right _).mul_right hcop_ell).mul_right ((hcop2 m).pow_right _)
  -- (1) Surjectivity of `q_AU`
  have hqAU_surj : W.IsSurj q_AU :=
    real.realHom_surj (adaptedColQuotSeqHom (NSeq := NSeq) bSeq Δ_fin)
      ⟨0, fun m _ => (adaptedColQuotHom_surjective (bSeq m) (Δ_fin m)).comp
        (MixedSubquotSeq.fullSeqEquiv (2 * d) NSeq m).symm.surjective⟩
  -- (2) `q ∘ colHom = i_bar ∘ q_AU`
  have hcomm_ref : W.compHom q (real.realHom (adaptedColSeqHom (NSeq := NSeq) bSeq)) =
      W.compHom i_bar q_AU := by
    have h1 : real.realHom (fun m => (A_seq.quotMk Δ_fin (fun _ => bot_le) (fun _ => le_top) m).comp
          (adaptedColSeqHom (NSeq := NSeq) bSeq m)) =
        W.compHom q (real.realHom (adaptedColSeqHom (NSeq := NSeq) bSeq)) :=
      real.realHom_comp _ _
    have h2 : real.realHom (fun m => (AmodΔ_seq.subIncl (fun m => Δ_fin m ⊔ imB_fin m)
          (fun _ => le_sup_left) (fun _ => le_top) m).comp
          (adaptedColQuotSeqHom (NSeq := NSeq) bSeq Δ_fin m)) =
        W.compHom i_bar q_AU :=
      real.realHom_comp _ _
    rw [← h1, ← h2]
    refine real.realHom_eventual_eq _ _ ⟨0, fun m _ => ?_⟩
    apply AddMonoidHom.ext; intro z
    rfl
  -- (3) `qR_to_AU` and `i_bar ∘ qR_to_AU = incl_qR`
  have hR_le_imB : ∀ m, Δ_fin m ⊔ R_ref_fin m ≤ Δ_fin m ⊔ imB_fin m := fun m =>
    sup_le le_sup_left ((AddSubgroup.map_mono
      (dyadicAdaptedEmbed_range_le_adaptedColWireHom_range (hsN m) (bSeq m))).trans le_sup_right)
  let qR_to_AU_fin : ∀ m, qR_seq.carrier m →+ AUmodΔ_seq.carrier m :=
    AUmodΔ_seq.subIncl (fun m => Δ_fin m ⊔ R_ref_fin m) (fun _ => le_sup_left) hR_le_imB
  have hcomm_qR : W.compHom i_bar (real.realHom qR_to_AU_fin) =
      real.realHom (AmodΔ_seq.subIncl (fun m => Δ_fin m ⊔ R_ref_fin m)
        (fun _ => le_sup_left) (fun _ => le_top)) := by
    rw [← real.realHom_comp]
    refine real.realHom_eventual_eq _ _ ⟨0, fun m _ => ?_⟩
    apply AddMonoidHom.ext; intro z
    induction z using QuotientAddGroup.induction_on with | H x => rfl
  -- (4) Exact Pontryagin annihilator equality
  have hH_eq : ∀ m,
      let _ : Fact (Nat.Prime (ℓSeq m)) := ⟨hprime m⟩
      H_ann_fin m = adaptedAnnihilator (NSeq m) (ℓSeq m) (hℓN m) (ΔSeq m)
        (adaptedRowMod (ℓSeq m) (D_adapt m) (colSeq m)) := fun m => by
    let _ : Fact (Nat.Prime (ℓSeq m)) := ⟨hprime m⟩
    exact (congrArg pontryaginAnnihilator (kerSub_qB_eq_comap ℓSeq hℓN bSeq ΔSeq m)).trans
      (pontryaginAnnihilator_ker_qB_eq_adaptedAnnihilator (hN_pos m) (hℓN m)
        (D_adapt m) (hcopN m) (hD_ndvd m) (bSeq m) (colSeq m) (hdual m) (ΔSeq m) (hΔ_le m))
  -- (5) & (6) Exact `logCard` limit for `AUmodΔ_seq` and `H_ann_fin`
  have hcard_AU : ∀ m,
      Nat.card (AUmodΔ_seq.carrier m) =
        (NSeq m / ℓSeq m) ^ (2 * d) * (ℓSeq m) ^ (2 * (d - r_const)) ∧
      Nat.card (AUmodΔ_seq.carrier m) = Nat.card (H_ann_fin m) := fun m => by
    let _ : Fact (Nat.Prime (ℓSeq m)) := ⟨hprime m⟩
    have hc := card_AUmodΔ_eq_card_adaptedAnnihilator (hN_pos m) (hℓN m)
      (D_adapt m) (hcopN m) (hD_ndvd m) (bSeq m) (colSeq m) (hdual m) (ΔSeq m) (hΔ_le m)
    rw [hrank_const m] at hc
    exact ⟨hc.1, hc.2.trans (by rw [hH_eq m])⟩
  have hdiv_eq : ∀ m, NSeq m / ℓSeq m =
      2 ^ (Nat.floor (C_res * Real.logb 2 (kSeq m)) + Nat.floor (B_res * Real.logb 2 (kSeq m))) := by
    intro m
    have hlogb_nn : 0 ≤ Real.logb 2 (kSeq m) := Real.logb_nonneg (by norm_num) (hk1 m)
    have haW_le : Nat.floor (((weight : ℝ) / 2) * Real.logb 2 (kSeq m)) ≤
        Nat.floor (C_res * Real.logb 2 (kSeq m)) :=
      Nat.floor_mono (mul_le_mul_of_nonneg_right hC_res.le hlogb_nn)
    set aC := Nat.floor (C_res * Real.logb 2 (kSeq m))
    set aW := Nat.floor (((weight : ℝ) / 2) * Real.logb 2 (kSeq m))
    set aB := Nat.floor (B_res * Real.logb 2 (kSeq m))
    have hexp : (aC - aW) + (aB + aW) = aC + aB := by omega
    have hN_fac : NSeq m = 2 ^ (aC + aB) * ℓSeq m := by
      dsimp [NSeq]; unfold mixedWireMod mixedBoxCount mixedBoxSide
      calc 2 ^ (aC - aW) * ℓSeq m * 2 ^ (aB + aW)
          = (2 ^ (aC - aW) * 2 ^ (aB + aW)) * ℓSeq m := by ac_rfl
        _ = 2 ^ ((aC - aW) + (aB + aW)) * ℓSeq m := by rw [← pow_add]
        _ = 2 ^ (aC + aB) * ℓSeq m := by rw [hexp]
    rw [hN_fac, Nat.mul_div_cancel _ (hprime m).pos]
  have hk_grow : ∀ R : ℝ, ∃ m₀ : ℕ, ∀ m, m₀ ≤ m → R ≤ Real.log (kSeq m) := by
    intro R
    rcases hgrow (Nat.ceil (Real.exp (max R 1 / ν)) + 2) with ⟨m₀, hm₀⟩
    refine ⟨m₀, fun m hm => ?_⟩
    have hℓ_ge : Real.exp (max R 1 / ν) ≤ (ℓSeq m : ℝ) := by
      have h1 : (Nat.ceil (Real.exp (max R 1 / ν)) : ℝ) ≤ (ℓSeq m : ℝ) := by
        exact_mod_cast le_trans (Nat.le_add_right _ 2) (hm₀ m hm)
      exact le_trans (Nat.le_ceil _) h1
    have hpow_ge : Real.exp (max R 1) ≤ (ℓSeq m : ℝ) ^ ν := by
      calc Real.exp (max R 1) = (Real.exp (max R 1 / ν)) ^ ν := by
            rw [← Real.exp_mul, div_mul_cancel₀ _ hν.ne']
        _ ≤ (ℓSeq m : ℝ) ^ ν := Real.rpow_le_rpow (Real.exp_pos _).le hℓ_ge hν.le
    calc R ≤ max R 1 := le_max_left _ _
      _ = Real.log (Real.exp (max R 1)) := (Real.log_exp _).symm
      _ ≤ Real.log (kSeq m) := Real.log_le_log (Real.exp_pos _) (le_trans hpow_ge (Nat.le_ceil _))
  have hC_nn : 0 ≤ C_res := le_trans (by positivity) hC_res.le
  have htC := tendsto_floor_logb_mul_log2_div_log hC_nn hk_grow
  have htB := tendsto_floor_logb_mul_log2_div_log hB_res.le hk_grow
  have htEll := tendsto_log_ell_div_log_ceil_rpow hν ℓSeq hprime hgrow
  let L_AU : ℝ := 2 * (d : ℝ) * (B_res + C_res) + 2 * ((d - r_const : ℕ) : ℝ) / ν
  have htAU : Filter.Tendsto
      (fun m => Real.log (Nat.card (AUmodΔ_seq.carrier m) : ℝ) / Real.log (kSeq m))
      Filter.atTop (nhds L_AU) := by
    have hcomb : Filter.Tendsto
        (fun m =>
          (2 * (d : ℝ)) *
            ((Nat.floor (C_res * Real.logb 2 (kSeq m)) : ℝ) * Real.log 2 / Real.log (kSeq m) +
             (Nat.floor (B_res * Real.logb 2 (kSeq m)) : ℝ) * Real.log 2 / Real.log (kSeq m)) +
          (2 * ((d - r_const : ℕ) : ℝ)) * (Real.log (ℓSeq m : ℝ) / Real.log (kSeq m)))
        Filter.atTop (nhds L_AU) := by
      have h1 := (htC.add htB).const_mul (2 * (d : ℝ))
      have h2 := htEll.const_mul (2 * ((d - r_const : ℕ) : ℝ))
      have h3 := h1.add h2
      have hL : 2 * (d : ℝ) * (C_res + B_res) + 2 * ((d - r_const : ℕ) : ℝ) * (1 / ν) = L_AU := by
        dsimp [L_AU]; ring
      rwa [hL] at h3
    refine hcomb.congr' ?_
    rw [Filter.EventuallyEq, Filter.eventually_atTop]
    refine ⟨0, fun m _ => ?_⟩
    rw [(hcard_AU m).1, hdiv_eq m]
    have hpow2_ne : (((2 ^ (Nat.floor (C_res * Real.logb 2 (kSeq m)) +
        Nat.floor (B_res * Real.logb 2 (kSeq m))) : ℕ) ^ (2 * d) : ℕ) : ℝ) ≠ 0 :=
      Nat.cast_ne_zero.mpr (pow_ne_zero _ (pow_ne_zero _ two_ne_zero))
    have hℓ_ne : (((ℓSeq m) ^ (2 * (d - r_const)) : ℕ) : ℝ) ≠ 0 :=
      Nat.cast_ne_zero.mpr (pow_ne_zero _ (hprime m).ne_zero)
    rw [Nat.cast_mul, Real.log_mul hpow2_ne hℓ_ne]
    simp only [Nat.cast_pow, Nat.cast_ofNat, Real.log_pow, Nat.cast_add, Nat.cast_mul]
    ring
  have hlogCard_AU : W.logCard (real.realObj AUmodΔ_seq) = L_AU :=
    real.realObj_logCard AUmodΔ_seq L_AU htAU
  have hH_logCard : Filter.Tendsto
      (fun m => subgroupLogCardRatio
        (Nat.mul_pos (Nat.mul_pos (Nat.pow_pos Nat.zero_lt_two) (hprime m).pos) (Nat.pow_pos Nat.zero_lt_two))
        (H_ann_fin m) (Real.log (kSeq m)))
      Filter.atTop (nhds (W.logCard (real.realObj AUmodΔ_seq))) := by
    rw [hlogCard_AU]
    refine htAU.congr fun m => ?_
    unfold subgroupLogCardRatio
    have : NeZero (NSeq m) := ⟨(hN_pos m).ne'⟩
    classical
    rw [(hcard_AU m).2, Nat.card_eq_fintype_card]
    congr 2
  exact ⟨hqAU_surj, hcomm_ref, ⟨real.realHom qR_to_AU_fin, hcomm_qR⟩, hH_eq, hlogCard_AU, hH_logCard⟩

/-- Exact limiting rate of the two-copy column box-count factor
`Q_box m = mixedBoxCount C_res weight (kSeq m) (ℓSeq m)` in Lemma 5.1 (`v1` lines 1468–1474,
1987–2006): proves `2 * log (Q_box m) / log (kSeq m) → 2 * (C_res + 1 / ν) - weight`. -/
theorem tendsto_two_log_mixedBoxCount_div_log
    {C_res ν : ℝ} {weight : ℕ}
    (hC_res : (weight : ℝ) / 2 < C_res) (hν : 0 < ν)
    (ℓSeq : ℕ → ℕ) (hprime : ∀ m, Nat.Prime (ℓSeq m))
    (hgrow : ∀ M : ℕ, ∃ m₀ : ℕ, ∀ m, m₀ ≤ m → M ≤ ℓSeq m) :
    let kSeq : ℕ → ℝ := fun m => (Nat.ceil ((ℓSeq m : ℝ) ^ ν) : ℝ)
    Filter.Tendsto
      (fun m => 2 * Real.log (mixedBoxCount C_res weight (kSeq m) (ℓSeq m) : ℝ) / Real.log (kSeq m))
      Filter.atTop (nhds (2 * (C_res + 1 / ν) - (weight : ℝ))) := by
  intro kSeq
  have hk1 : ∀ m, 1 ≤ kSeq m := fun m => by
    have hℓ1 : (1 : ℝ) ≤ (ℓSeq m : ℝ) := by exact_mod_cast (hprime m).one_lt.le
    exact le_trans (Real.one_le_rpow hℓ1 hν.le) (Nat.le_ceil _)
  have hk_grow : ∀ R : ℝ, ∃ m₀ : ℕ, ∀ m, m₀ ≤ m → R ≤ Real.log (kSeq m) := by
    intro R
    rcases hgrow (Nat.ceil (Real.exp (max R 1 / ν)) + 2) with ⟨m₀, hm₀⟩
    refine ⟨m₀, fun m hm => ?_⟩
    have hℓ_ge : Real.exp (max R 1 / ν) ≤ (ℓSeq m : ℝ) := by
      have h1 : (Nat.ceil (Real.exp (max R 1 / ν)) : ℝ) ≤ (ℓSeq m : ℝ) := by
        exact_mod_cast le_trans (Nat.le_add_right _ 2) (hm₀ m hm)
      exact le_trans (Nat.le_ceil _) h1
    have hpow_ge : Real.exp (max R 1) ≤ (ℓSeq m : ℝ) ^ ν := by
      calc Real.exp (max R 1) = (Real.exp (max R 1 / ν)) ^ ν := by
            rw [← Real.exp_mul, div_mul_cancel₀ _ hν.ne']
        _ ≤ (ℓSeq m : ℝ) ^ ν := Real.rpow_le_rpow (Real.exp_pos _).le hℓ_ge hν.le
    calc R ≤ max R 1 := le_max_left _ _
      _ = Real.log (Real.exp (max R 1)) := (Real.log_exp _).symm
      _ ≤ Real.log (kSeq m) := Real.log_le_log (Real.exp_pos _) (le_trans hpow_ge (Nat.le_ceil _))
  have hW_nn : (0 : ℝ) ≤ (weight : ℝ) / 2 := by positivity
  have hC_nn : (0 : ℝ) ≤ C_res := le_trans hW_nn hC_res.le
  have htC := tendsto_floor_logb_mul_log2_div_log hC_nn hk_grow
  have htW := tendsto_floor_logb_mul_log2_div_log hW_nn hk_grow
  have htEll := tendsto_log_ell_div_log_ceil_rpow hν ℓSeq hprime hgrow
  have hcomb : Filter.Tendsto
      (fun m => 2 * (((Nat.floor (C_res * Real.logb 2 (kSeq m)) : ℝ) * Real.log 2 / Real.log (kSeq m) -
          (Nat.floor (((weight : ℝ) / 2) * Real.logb 2 (kSeq m)) : ℝ) * Real.log 2 / Real.log (kSeq m)) +
          Real.log (ℓSeq m : ℝ) / Real.log (kSeq m)))
      Filter.atTop (nhds (2 * (C_res + 1 / ν) - (weight : ℝ))) := by
    have h1 := ((htC.sub htW).add htEll).const_mul (2 : ℝ)
    have hL : 2 * ((C_res - (weight : ℝ) / 2) + 1 / ν) = 2 * (C_res + 1 / ν) - (weight : ℝ) := by ring
    rwa [hL] at h1
  refine hcomb.congr' ?_
  rw [Filter.EventuallyEq, Filter.eventually_atTop]
  refine ⟨0, fun m _ => ?_⟩
  have hlogb_nn : 0 ≤ Real.logb 2 (kSeq m) := Real.logb_nonneg (by norm_num) (hk1 m)
  have haW_le : Nat.floor (((weight : ℝ) / 2) * Real.logb 2 (kSeq m)) ≤
      Nat.floor (C_res * Real.logb 2 (kSeq m)) :=
    Nat.floor_mono (mul_le_mul_of_nonneg_right hC_res.le hlogb_nn)
  unfold mixedBoxCount
  have hpow_ne : ((2 ^ (Nat.floor (C_res * Real.logb 2 (kSeq m)) -
      Nat.floor (((weight : ℝ) / 2) * Real.logb 2 (kSeq m))) : ℕ) : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (pow_ne_zero _ two_ne_zero)
  have hℓ_ne : ((ℓSeq m : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (hprime m).ne_zero
  rw [Nat.cast_mul, Real.log_mul hpow_ne hℓ_ne, Nat.cast_pow, Nat.cast_ofNat, Real.log_pow,
    Nat.cast_sub haW_le]
  ring

/-! #### Part 4: Genuine `Type 0` Ultrafilter Subgroup-Sequence Consistency Model -/

section UltrafilterModel

private abbrev kModel (m : ℕ) : ℝ := (m : ℝ) + 2
private abbrev NModel (m : ℕ) : ℕ := m + 2

private noncomputable def UModel : Ultrafilter ℕ := Ultrafilter.of Filter.atTop

private lemma log_kModel_pos (m : ℕ) : 0 < Real.log (kModel m) := by
  apply Real.log_pos
  have : (0 : ℝ) ≤ (m : ℝ) := Nat.cast_nonneg m
  linarith [show kModel m = (m : ℝ) + 2 from rfl]

private instance instFiniteCarrier (G : MixedSubquotSeq NModel) (m : ℕ) :
    Finite (G.carrier m) :=
  Quotient.finite _

private lemma card_mul_sup_inf {M : Type*} [AddCommGroup M] [Finite M]
    (A B : AddSubgroup M) :
    Nat.card (A ⊓ B : AddSubgroup M) * Nat.card (A ⊔ B : AddSubgroup M) =
      Nat.card A * Nat.card B := by
  let φ : (A × B) →+ (A ⊔ B : AddSubgroup M) :=
    { toFun := fun p => ⟨p.1.1 + p.2.1, AddSubgroup.add_mem _ (AddSubgroup.mem_sup_left p.1.2)
        (AddSubgroup.mem_sup_right p.2.2)⟩
      map_zero' := by apply Subtype.ext; simp
      map_add' := fun p q => by apply Subtype.ext; dsimp; abel }
  have hφ_surj : Function.Surjective φ := by
    rintro ⟨x, hx⟩
    rcases AddSubgroup.mem_sup.mp hx with ⟨a, ha, b, hb, rfl⟩
    exact ⟨(⟨a, ha⟩, ⟨b, hb⟩), rfl⟩
  let eKer : (A ⊓ B : AddSubgroup M) ≃ φ.ker :=
    { toFun := fun x => ⟨(⟨x.1, x.2.1⟩, ⟨-x.1, B.neg_mem x.2.2⟩), by
        apply Subtype.ext; simp [φ]⟩
      invFun := fun p => ⟨p.1.1.1, p.1.1.2, by
        have h0 : p.1.1.1 + p.1.2.1 = 0 := congrArg Subtype.val p.2
        have heq : p.1.1.1 = -p.1.2.1 := eq_neg_of_add_eq_zero_left h0
        rw [heq]; exact B.neg_mem p.1.2.2⟩
      left_inv := fun _ => rfl
      right_inv := fun p => by
        apply Subtype.ext
        have h0 : p.1.1.1 + p.1.2.1 = 0 := congrArg Subtype.val p.2
        have heq : -p.1.1.1 = p.1.2.1 := (eq_neg_of_add_eq_zero_right h0).symm
        exact Prod.ext rfl (Subtype.ext heq) }
  have h1 := AddSubgroup.card_mul_index φ.ker
  have hidx : φ.ker.index = Nat.card (A ⊔ B : AddSubgroup M) := by
    rw [AddSubgroup.index_eq_card]
    exact Nat.card_congr (QuotientAddGroup.quotientKerEquivOfSurjective φ hφ_surj).toEquiv
  rw [hidx, ← Nat.card_congr eKer, Nat.card_prod] at h1
  exact h1

private lemma card_sup_trans_ineq {M : Type*} [AddCommGroup M] [Finite M]
    (A B C : AddSubgroup M) :
    Nat.card B * Nat.card (A ⊔ B ⊔ C : AddSubgroup M) ≤
      Nat.card (A ⊔ B : AddSubgroup M) * Nat.card (B ⊔ C : AddSubgroup M) := by
  let φ : ((A ⊔ B : AddSubgroup M) × (B ⊔ C : AddSubgroup M)) →+ (A ⊔ B ⊔ C : AddSubgroup M) :=
    { toFun := fun p => ⟨p.1.1 + p.2.1, AddSubgroup.add_mem _ (AddSubgroup.mem_sup_left p.1.2)
        ((sup_le (fun _ hx => AddSubgroup.mem_sup_left (AddSubgroup.mem_sup_right hx))
          (fun _ hx => AddSubgroup.mem_sup_right hx) : (B ⊔ C) ≤ (A ⊔ B ⊔ C)) p.2.2)⟩
      map_zero' := by apply Subtype.ext; simp
      map_add' := fun p q => by apply Subtype.ext; dsimp; abel }
  have hφ_surj : Function.Surjective φ := by
    rintro ⟨x, hx⟩
    rcases AddSubgroup.mem_sup.mp hx with ⟨u, hu, c, hc, rfl⟩
    exact ⟨(⟨u, hu⟩, ⟨c, AddSubgroup.mem_sup_right hc⟩), rfl⟩
  let ι : B → φ.ker := fun b =>
    ⟨(⟨b.1, AddSubgroup.mem_sup_right b.2⟩, ⟨-b.1, AddSubgroup.mem_sup_left (B.neg_mem b.2)⟩), by
      apply Subtype.ext; simp [φ]⟩
  have hι_inj : Function.Injective ι := fun b₁ b₂ h =>
    Subtype.ext (congrArg (fun p => p.1.1.1) h)
  have hB_le : Nat.card B ≤ Nat.card φ.ker := Nat.card_le_card_of_injective ι hι_inj
  have h1 := AddSubgroup.card_mul_index φ.ker
  have hidx : φ.ker.index = Nat.card (A ⊔ B ⊔ C : AddSubgroup M) := by
    rw [AddSubgroup.index_eq_card]
    exact Nat.card_congr (QuotientAddGroup.quotientKerEquivOfSurjective φ hφ_surj).toEquiv
  rw [hidx, Nat.card_prod] at h1
  calc Nat.card B * Nat.card (A ⊔ B ⊔ C : AddSubgroup M)
      ≤ Nat.card φ.ker * Nat.card (A ⊔ B ⊔ C : AddSubgroup M) :=
        Nat.mul_le_mul_right _ hB_le
    _ = Nat.card (A ⊔ B : AddSubgroup M) * Nat.card (B ⊔ C : AddSubgroup M) := h1

private lemma card_first_iso_subgroup {M N : Type*} [AddCommGroup M] [AddCommGroup N]
    [Finite M] [Finite N] (f : M →+ N) (S : AddSubgroup M) :
    Nat.card S = Nat.card (S.comap f.ker.subtype) * Nat.card (S.map f) := by
  let g : S →+ S.map f :=
    { toFun := fun x => ⟨f x.1, ⟨x.1, x.2, rfl⟩⟩
      map_zero' := by apply Subtype.ext; simp
      map_add' := fun a b => by apply Subtype.ext; simp }
  have hg_surj : Function.Surjective g := by
    rintro ⟨_, ⟨x, hx, rfl⟩⟩
    exact ⟨⟨x, hx⟩, rfl⟩
  let eKer : g.ker ≃ S.comap f.ker.subtype :=
    { toFun := fun x => ⟨⟨x.1.1, congrArg Subtype.val x.2⟩, x.1.2⟩
      invFun := fun y => ⟨⟨y.1.1, y.2⟩, Subtype.ext y.1.2⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  have h1 := AddSubgroup.card_mul_index g.ker
  have hidx : g.ker.index = Nat.card (S.map f) := by
    rw [AddSubgroup.index_eq_card]
    exact Nat.card_congr (QuotientAddGroup.quotientKerEquivOfSurjective g hg_surj).toEquiv
  rw [hidx, Nat.card_congr eKer] at h1
  exact h1.symm

private noncomputable def subSeqRatio (G : MixedSubquotSeq NModel)
    (S : ∀ m, AddSubgroup (G.carrier m)) (m : ℕ) : ℝ :=
  Real.log (Nat.card (S m) : ℝ) / Real.log (kModel m)

private noncomputable def subSize (G : MixedSubquotSeq NModel)
    (S : ∀ m, AddSubgroup (G.carrier m)) : ℝ :=
  Filter.limUnder (UModel : Filter ℕ) (subSeqRatio G S)

private lemma subSize_tendsto (G : MixedSubquotSeq NModel)
    (S : ∀ m, AddSubgroup (G.carrier m)) :
    Filter.Tendsto (subSeqRatio G S) (UModel : Filter ℕ) (nhds (subSize G S)) := by
  have hmem : ∀ᶠ m in (UModel : Filter ℕ), subSeqRatio G S m ∈ Set.Icc (0 : ℝ) (G.rank : ℝ) := by
    refine Filter.Eventually.of_forall fun m => ?_
    have hlog_pos : 0 < Real.log (kModel m) := log_kModel_pos m
    have hS_pos : 0 < Nat.card (S m) := by
      have _ : Nonempty (S m) := ⟨⟨0, (S m).zero_mem⟩⟩
      exact Nat.card_pos
    have h1 : (1 : ℝ) ≤ (Nat.card (S m) : ℝ) := Nat.one_le_cast.mpr hS_pos
    have hcard_le : Nat.card (S m) ≤ (NModel m) ^ G.rank := by
      calc Nat.card (S m) ≤ Nat.card (G.carrier m) :=
            Nat.card_le_card_of_injective Subtype.val Subtype.val_injective
        _ ≤ Nat.card (G.topSub m) :=
            Nat.card_le_card_of_surjective _ (QuotientAddGroup.mk'_surjective _)
        _ ≤ Nat.card (Fin G.rank → ZMod (NModel m)) :=
            Nat.card_le_card_of_injective Subtype.val Subtype.val_injective
        _ = (NModel m) ^ G.rank := by
            rw [Nat.card_eq_fintype_card, Fintype.card_fun, ZMod.card, Fintype.card_fin]
    have hcard_leR : (Nat.card (S m) : ℝ) ≤ (kModel m) ^ G.rank := by
      have hNat : (Nat.card (S m) : ℝ) ≤ ((NModel m : ℝ) ^ G.rank) := by exact_mod_cast hcard_le
      simpa [kModel, NModel] using hNat
    refine ⟨div_nonneg (Real.log_nonneg h1) hlog_pos.le, ?_⟩
    rw [subSeqRatio, div_le_iff₀ hlog_pos]
    calc Real.log (Nat.card (S m) : ℝ)
        ≤ Real.log ((kModel m) ^ G.rank) := Real.log_le_log (Nat.cast_pos.mpr hS_pos) hcard_leR
      _ = (G.rank : ℝ) * Real.log (kModel m) := Real.log_pow _ _
  have hcomp : IsCompact (Set.Icc (0 : ℝ) (G.rank : ℝ)) := isCompact_Icc
  obtain ⟨L, _, hL⟩ := hcomp.ultrafilter_le_nhds (UModel.map (subSeqRatio G S))
    (Filter.le_principal_iff.mpr hmem)
  have htend : Filter.Tendsto (subSeqRatio G S) (UModel : Filter ℕ) (nhds L) := hL
  have heq : subSize G S = L := htend.limUnder_eq
  rwa [heq]

private lemma subSize_nonneg (G : MixedSubquotSeq NModel)
    (S : ∀ m, AddSubgroup (G.carrier m)) : 0 ≤ subSize G S := by
  refine ge_of_tendsto (subSize_tendsto G S) (Filter.Eventually.of_forall fun m => ?_)
  have hS_pos : 0 < Nat.card (S m) := by
    have _ : Nonempty (S m) := ⟨⟨0, (S m).zero_mem⟩⟩
    exact Nat.card_pos
  exact div_nonneg (Real.log_nonneg (Nat.one_le_cast.mpr hS_pos)) (log_kModel_pos m).le

private lemma subSize_mono {G : MixedSubquotSeq NModel}
    (S₁ S₂ : ∀ m, AddSubgroup (G.carrier m))
    (h : ∃ m₀ : ℕ, ∀ m, m₀ ≤ m → S₁ m ≤ S₂ m) :
    subSize G S₁ ≤ subSize G S₂ := by
  rcases h with ⟨m₀, hm₀⟩
  refine le_of_tendsto_of_tendsto (subSize_tendsto G S₁) (subSize_tendsto G S₂) ?_
  refine Filter.mem_of_superset (Ultrafilter.of_le Filter.atTop (Filter.Ici_mem_atTop m₀)) ?_
  intro m hm
  have hS₁_pos : 0 < Nat.card (S₁ m) := by
    have _ : Nonempty (S₁ m) := ⟨⟨0, (S₁ m).zero_mem⟩⟩
    exact Nat.card_pos
  have hle : (Nat.card (S₁ m) : ℝ) ≤ (Nat.card (S₂ m) : ℝ) := by
    refine Nat.cast_le.mpr (Nat.card_le_card_of_injective
      (fun x : S₁ m => (⟨x.1, hm₀ m hm x.2⟩ : S₂ m)) ?_)
    intro a b hab; exact Subtype.ext (congrArg (fun p : S₂ m => p.1) hab)
  exact div_le_div_of_nonneg_right (Real.log_le_log (Nat.cast_pos.mpr hS₁_pos) hle)
    (log_kModel_pos m).le

private lemma subSize_eq_of_card_eventually_eq {G₁ G₂ : MixedSubquotSeq NModel}
    (S₁ : ∀ m, AddSubgroup (G₁.carrier m)) (S₂ : ∀ m, AddSubgroup (G₂.carrier m))
    (h : ∃ m₀ : ℕ, ∀ m, m₀ ≤ m → Nat.card (S₁ m) = Nat.card (S₂ m)) :
    subSize G₁ S₁ = subSize G₂ S₂ := by
  rcases h with ⟨m₀, hm₀⟩
  have hev : subSeqRatio G₁ S₁ =ᶠ[(UModel : Filter ℕ)] subSeqRatio G₂ S₂ := by
    refine Filter.mem_of_superset (Ultrafilter.of_le Filter.atTop (Filter.Ici_mem_atTop m₀)) ?_
    intro m hm
    show Real.log (Nat.card (S₁ m) : ℝ) / Real.log (kModel m) =
      Real.log (Nat.card (S₂ m) : ℝ) / Real.log (kModel m)
    rw [hm₀ m hm]
  exact tendsto_nhds_unique (subSize_tendsto G₁ S₁) ((subSize_tendsto G₂ S₂).congr' hev.symm)

private lemma subSize_sup_trans_ineq (G : MixedSubquotSeq NModel)
    (A B C : ∀ m, AddSubgroup (G.carrier m)) :
    subSize G B + subSize G (fun m => A m ⊔ B m ⊔ C m) ≤
      subSize G (fun m => A m ⊔ B m) + subSize G (fun m => B m ⊔ C m) := by
  refine le_of_tendsto_of_tendsto ((subSize_tendsto G B).add (subSize_tendsto G _))
    ((subSize_tendsto G _).add (subSize_tendsto G _)) (Filter.Eventually.of_forall fun m => ?_)
  have hpos : ∀ K : AddSubgroup (G.carrier m), (0 : ℝ) < (Nat.card K : ℝ) := fun K => by
    have _ : Nonempty K := ⟨⟨0, K.zero_mem⟩⟩
    exact Nat.cast_pos.mpr Nat.card_pos
  have hineq : ((Nat.card (B m) * Nat.card (A m ⊔ B m ⊔ C m : AddSubgroup (G.carrier m)) : ℕ) : ℝ) ≤
      ((Nat.card (A m ⊔ B m : AddSubgroup (G.carrier m)) *
        Nat.card (B m ⊔ C m : AddSubgroup (G.carrier m)) : ℕ) : ℝ) :=
    Nat.cast_le.mpr (card_sup_trans_ineq (A m) (B m) (C m))
  have hlog : Real.log (Nat.card (B m) : ℝ) + Real.log (Nat.card (A m ⊔ B m ⊔ C m : AddSubgroup (G.carrier m)) : ℝ) ≤
      Real.log (Nat.card (A m ⊔ B m : AddSubgroup (G.carrier m)) : ℝ) +
      Real.log (Nat.card (B m ⊔ C m : AddSubgroup (G.carrier m)) : ℝ) := by
    rw [← Real.log_mul (hpos _).ne' (hpos _).ne', ← Real.log_mul (hpos _).ne' (hpos _).ne']
    exact Real.log_le_log (mul_pos (hpos _) (hpos _)) (by simpa [Nat.cast_mul] using hineq)
  simp only [subSeqRatio, ← add_div]
  exact div_le_div_of_nonneg_right hlog (log_kModel_pos m).le

private lemma subSize_sup_add_inf (G : MixedSubquotSeq NModel)
    (A B : ∀ m, AddSubgroup (G.carrier m)) :
    subSize G (fun m => A m ⊓ B m) + subSize G (fun m => A m ⊔ B m) =
      subSize G A + subSize G B := by
  have heq : (fun m => subSeqRatio G (fun m => A m ⊓ B m) m + subSeqRatio G (fun m => A m ⊔ B m) m) =
      (fun m => subSeqRatio G A m + subSeqRatio G B m) := by
    funext m
    have hpos : ∀ K : AddSubgroup (G.carrier m), (0 : ℝ) < (Nat.card K : ℝ) := fun K => by
      have _ : Nonempty K := ⟨⟨0, K.zero_mem⟩⟩
      exact Nat.cast_pos.mpr Nat.card_pos
    have hmul : (Nat.card (A m ⊓ B m : AddSubgroup (G.carrier m)) : ℝ) *
        (Nat.card (A m ⊔ B m : AddSubgroup (G.carrier m)) : ℝ) =
        (Nat.card (A m) : ℝ) * (Nat.card (B m) : ℝ) := by
      exact_mod_cast card_mul_sup_inf (A m) (B m)
    simp only [subSeqRatio, ← add_div, ← Real.log_mul (hpos _).ne' (hpos _).ne', hmul]
  exact tendsto_nhds_unique ((subSize_tendsto G _).add (subSize_tendsto G _))
    (heq ▸ ((subSize_tendsto G A).add (subSize_tendsto G B)))

private lemma card_comap_kerIncl_eq {G H : MixedSubquotSeq NModel}
    (f : ∀ m, G.carrier m →+ H.carrier m) (S : ∀ m, AddSubgroup (G.carrier m)) (m : ℕ) :
    Nat.card ((S m).comap (G.kerIncl f m)) = Nat.card ((S m).comap (f m).ker.subtype) := by
  let e : ((S m).comap (G.kerIncl f m)) ≃ ((S m).comap (f m).ker.subtype) :=
    Equiv.ofBijective (fun x => ⟨⟨G.kerIncl f m x.1, by
        induction x.1 using QuotientAddGroup.induction_on with | H y =>
        rcases y.2 with ⟨u, hu, huy⟩
        have hyu : y.1 = u.1 := huy.symm
        change f m (QuotientAddGroup.mk' _ ⟨y.1, _⟩) = 0
        have hu_eq : (⟨y.1, G.kerSub_le_top f m y.2⟩ : G.topSub m) = u := Subtype.ext hyu
        rw [hu_eq]
        exact hu⟩, x.2⟩)
      ⟨fun a b hab => Subtype.ext (G.subIncl_injective _ _ _ m (congrArg (fun p => p.1.1) hab)),
       fun y => by
        rcases y with ⟨⟨z, hz⟩, hzS⟩
        induction z using QuotientAddGroup.induction_on with | H u =>
        have huK : u.1 ∈ G.kerSub f m := ⟨u, hz, rfl⟩
        refine ⟨⟨QuotientAddGroup.mk' _ ⟨u.1, huK⟩, hzS⟩, ?_⟩
        apply Subtype.ext; apply Subtype.ext; rfl⟩
  exact Nat.card_congr e

private lemma subSize_first_iso {G H : MixedSubquotSeq NModel}
    (f : ∀ m, G.carrier m →+ H.carrier m) (S : ∀ m, AddSubgroup (G.carrier m)) :
    subSize G S =
      subSize (G.kerSeq f) (fun m => (S m).comap (G.kerIncl f m)) +
      subSize H (fun m => (S m).map (f m)) := by
  have heq : subSeqRatio G S = fun m =>
      subSeqRatio (G.kerSeq f) (fun m => (S m).comap (G.kerIncl f m)) m +
      subSeqRatio H (fun m => (S m).map (f m)) m := by
    funext m
    have hposK : (0 : ℝ) < (Nat.card ((S m).comap (G.kerIncl f m)) : ℝ) := by
      have _ : Nonempty ((S m).comap (G.kerIncl f m)) := ⟨⟨0, AddSubgroup.zero_mem _⟩⟩
      exact Nat.cast_pos.mpr Nat.card_pos
    have hposM : (0 : ℝ) < (Nat.card ((S m).map (f m)) : ℝ) := by
      have _ : Nonempty ((S m).map (f m)) := ⟨⟨0, AddSubgroup.zero_mem _⟩⟩
      exact Nat.cast_pos.mpr Nat.card_pos
    have hmul : (Nat.card (S m) : ℝ) =
        (Nat.card ((S m).comap (G.kerIncl f m)) : ℝ) * (Nat.card ((S m).map (f m)) : ℝ) := by
      rw [card_comap_kerIncl_eq]
      exact_mod_cast card_first_iso_subgroup (f m) (S m)
    change Real.log (Nat.card (S m) : ℝ) / Real.log (kModel m) =
      Real.log (Nat.card ((S m).comap (G.kerIncl f m)) : ℝ) / Real.log (kModel m) +
      Real.log (Nat.card ((S m).map (f m)) : ℝ) / Real.log (kModel m)
    rw [← add_div, ← Real.log_mul hposK.ne' hposM.ne', hmul]
  exact tendsto_nhds_unique (subSize_tendsto G S)
    (heq ▸ ((subSize_tendsto _ _).add (subSize_tendsto _ _)))

/-- `Type 0` entry at scale `m` for `MixedSubquotSeq NModel`. -/
private abbrev EntryAt (m : ℕ) : Type :=
  Σ r : ℕ, { p : AddSubgroup (Fin r → ZMod (NModel m)) × AddSubgroup (Fin r → ZMod (NModel m)) // p.2 ≤ p.1 }

private abbrev entryCarrier {m : ℕ} (e : EntryAt m) : Type :=
  ↥e.2.1.1 ⧸ e.2.1.2.addSubgroupOf e.2.1.1

private def entryOf (G : MixedSubquotSeq NModel) (m : ℕ) : EntryAt m :=
  ⟨G.rank, ⟨(G.topSub m, G.botSub m), G.hbot_le m⟩⟩

private def ObjRel (G₁ G₂ : MixedSubquotSeq NModel) : Prop :=
  ∃ m₀ : ℕ, ∀ m, m₀ ≤ m → entryOf G₁ m = entryOf G₂ m

private def objSetoid : Setoid (MixedSubquotSeq NModel) where
  r := ObjRel
  iseqv :=
    ⟨fun _ => ⟨0, fun _ _ => rfl⟩,
     fun ⟨m₀, h⟩ => ⟨m₀, fun m hm => (h m hm).symm⟩,
     fun ⟨m₁, h₁⟩ ⟨m₂, h₂⟩ => ⟨max m₁ m₂, fun m hm =>
       (h₁ m ((le_max_left _ _).trans hm)).trans (h₂ m ((le_max_right _ _).trans hm))⟩⟩

private def castEntry {m : ℕ} {e₁ e₂ : EntryAt m} (h : e₁ = e₂) :
    entryCarrier e₁ →+ entryCarrier e₂ := by
  cases h; exact AddMonoidHom.id _

private lemma castEntry_comp {m : ℕ} {e₁ e₂ e₃ : EntryAt m} (h1 : e₁ = e₂) (h2 : e₂ = e₃) :
    (castEntry h2).comp (castEntry h1) = castEntry (h1.trans h2) := by
  cases h1; cases h2; rfl

private noncomputable def castHomAt (G₁ G₂ : MixedSubquotSeq NModel) (m : ℕ) :
    G₁.carrier m →+ G₂.carrier m :=
  @dite (G₁.carrier m →+ G₂.carrier m) (entryOf G₁ m = entryOf G₂ m) (Classical.propDecidable _)
    (fun h => castEntry h) (fun _ => 0)

private lemma castHomAt_eq_castEntry {G₁ G₂ : MixedSubquotSeq NModel} {m : ℕ}
    (h : entryOf G₁ m = entryOf G₂ m) :
    castHomAt G₁ G₂ m = castEntry h :=
  @dite_eq_left_of_eq_true (G₁.carrier m →+ G₂.carrier m) (entryOf G₁ m = entryOf G₂ m)
    (Classical.propDecidable _) (fun h => castEntry h) (fun _ => 0) (eq_true h)

private lemma castHomAt_self (G : MixedSubquotSeq NModel) (m : ℕ) :
    castHomAt G G m = AddMonoidHom.id (G.carrier m) := by
  rw [castHomAt_eq_castEntry rfl]; rfl

private lemma castHomAt_comp_of_eq {G₁ G₂ G₃ : MixedSubquotSeq NModel} {m : ℕ}
    (h12 : entryOf G₁ m = entryOf G₂ m) (h23 : entryOf G₂ m = entryOf G₃ m) :
    (castHomAt G₂ G₃ m).comp (castHomAt G₁ G₂ m) = castHomAt G₁ G₃ m := by
  rw [castHomAt_eq_castEntry h12, castHomAt_eq_castEntry h23,
      castHomAt_eq_castEntry (h12.trans h23)]
  exact castEntry_comp h12 h23

private lemma castHomAt_bijective_of_eq {G₁ G₂ : MixedSubquotSeq NModel} {m : ℕ}
    (h12 : entryOf G₁ m = entryOf G₂ m) :
    Function.Bijective (castHomAt G₁ G₂ m) := by
  have hL := castHomAt_comp_of_eq h12 h12.symm
  have hR := castHomAt_comp_of_eq h12.symm h12
  rw [castHomAt_self] at hL hR
  exact ⟨Function.LeftInverse.injective (fun x => DFunLike.congr_fun hL x),
         Function.RightInverse.surjective (fun x => DFunLike.congr_fun hR x)⟩

private def homSetoid (G H : MixedSubquotSeq NModel) :
    Setoid (∀ m, G.carrier m →+ H.carrier m) where
  r f g := ∃ m₀ : ℕ, ∀ m, m₀ ≤ m → f m = g m
  iseqv :=
    ⟨fun _ => ⟨0, fun _ _ => rfl⟩,
     fun ⟨m₀, h⟩ => ⟨m₀, fun m hm => (h m hm).symm⟩,
     fun ⟨m₁, h₁⟩ ⟨m₂, h₂⟩ => ⟨max m₁ m₂, fun m hm =>
       (h₁ m ((le_max_left _ _).trans hm)).trans (h₂ m ((le_max_right _ _).trans hm))⟩⟩

private def PreLe {G : MixedSubquotSeq NModel}
    (S T : ∀ m, AddSubgroup (G.carrier m)) : Prop :=
  subSize G (fun m => S m ⊔ T m) = subSize G T

private lemma preLe_refl {G : MixedSubquotSeq NModel}
    (S : ∀ m, AddSubgroup (G.carrier m)) : PreLe S S := by
  unfold PreLe
  exact subSize_eq_of_card_eventually_eq _ _ ⟨0, fun _ _ => by simp⟩

private lemma preLe_trans {G : MixedSubquotSeq NModel}
    {A B C : ∀ m, AddSubgroup (G.carrier m)}
    (hAB : PreLe A B) (hBC : PreLe B C) : PreLe A C := by
  unfold PreLe at hAB hBC ⊢
  have h1 := subSize_sup_trans_ineq G A B C
  have h2 : subSize G (fun m => A m ⊔ C m) ≤ subSize G (fun m => A m ⊔ B m ⊔ C m) :=
    subSize_mono _ _ ⟨0, fun _ _ => sup_le_sup_right le_sup_left _⟩
  have h3 : subSize G C ≤ subSize G (fun m => A m ⊔ C m) :=
    subSize_mono _ _ ⟨0, fun _ _ => le_sup_right⟩
  linarith

private lemma preLe_map_mono {G H : MixedSubquotSeq NModel}
    (f : ∀ m, G.carrier m →+ H.carrier m)
    {S T : ∀ m, AddSubgroup (G.carrier m)} (hST : PreLe S T) :
    PreLe (fun m => (S m).map (f m)) (fun m => (T m).map (f m)) := by
  unfold PreLe at hST ⊢
  have h1 := subSize_first_iso f (fun m => S m ⊔ T m)
  have h2 := subSize_first_iso f T
  have hker_le : subSize (G.kerSeq f) (fun m => (T m).comap (G.kerIncl f m)) ≤
      subSize (G.kerSeq f) (fun m => (S m ⊔ T m).comap (G.kerIncl f m)) :=
    subSize_mono _ _ ⟨0, fun _ _ => AddSubgroup.comap_mono le_sup_right⟩
  have hmap_eq : subSize H (fun m => (S m).map (f m) ⊔ (T m).map (f m)) =
      subSize H (fun m => (S m ⊔ T m).map (f m)) :=
    subSize_eq_of_card_eventually_eq _ _ ⟨0, fun m _ => by
      have h : (S m ⊔ T m).map (f m) = (S m).map (f m) ⊔ (T m).map (f m) := by
        ext z
        simp only [AddSubgroup.mem_map, AddSubgroup.mem_sup]
        constructor
        · rintro ⟨_, ⟨s, hs, t, ht, rfl⟩, rfl⟩
          exact ⟨f m s, ⟨s, hs, rfl⟩, f m t, ⟨t, ht, rfl⟩, (map_add (f m) s t).symm⟩
        · rintro ⟨_, ⟨s, hs, rfl⟩, _, ⟨t, ht, rfl⟩, rfl⟩
          exact ⟨s + t, ⟨s, hs, t, ht, rfl⟩, map_add (f m) s t⟩
      rw [h]⟩
  have hge : subSize H (fun m => (T m).map (f m)) ≤
      subSize H (fun m => (S m).map (f m) ⊔ (T m).map (f m)) :=
    subSize_mono _ _ ⟨0, fun _ _ => le_sup_right⟩
  linarith

private lemma preLe_sup_left {G : MixedSubquotSeq NModel}
    {S₁ S₂ T : ∀ m, AddSubgroup (G.carrier m)} (h1 : PreLe S₁ T) (h2 : PreLe S₂ T) :
    PreLe (fun m => S₁ m ⊔ S₂ m) T := by
  unfold PreLe at h1 h2 ⊢
  have ht := subSize_sup_trans_ineq G S₁ T S₂
  have hT2 : subSize G (fun m => T m ⊔ S₂ m) = subSize G T := by
    rw [← h2]; exact subSize_eq_of_card_eventually_eq _ _ ⟨0, fun _ _ => by rw [sup_comm]⟩
  have hcomm : subSize G (fun m => S₁ m ⊔ S₂ m ⊔ T m) = subSize G (fun m => S₁ m ⊔ T m ⊔ S₂ m) :=
    subSize_eq_of_card_eventually_eq _ _ ⟨0, fun _ _ => by rw [sup_right_comm]⟩
  have hge : subSize G T ≤ subSize G (fun m => S₁ m ⊔ S₂ m ⊔ T m) :=
    subSize_mono _ _ ⟨0, fun _ _ => le_sup_right⟩
  linarith

private lemma preLe_comap_mono {G H : MixedSubquotSeq NModel}
    (i : ∀ m, G.carrier m →+ H.carrier m)
    {Z₁ Z₂ : ∀ m, AddSubgroup (H.carrier m)} (hZ : PreLe Z₁ Z₂) :
    PreLe (fun m => (Z₁ m).comap (i m)) (fun m => (Z₂ m).comap (i m)) := by
  unfold PreLe at hZ ⊢
  have hineq : subSize G (fun m => (Z₁ m ⊔ Z₂ m).comap (i m)) + subSize H Z₂ ≤
      subSize G (fun m => (Z₂ m).comap (i m)) + subSize H (fun m => Z₁ m ⊔ Z₂ m) := by
    have h1 := subSize_first_iso i (fun m => (Z₁ m ⊔ Z₂ m).comap (i m))
    have h2 := subSize_first_iso i (fun m => (Z₂ m).comap (i m))
    have hker_eq : subSize (G.kerSeq i) (fun m => ((Z₁ m ⊔ Z₂ m).comap (i m)).comap (G.kerIncl i m)) =
        subSize (G.kerSeq i) (fun m => ((Z₂ m).comap (i m)).comap (G.kerIncl i m)) := by
      refine subSize_eq_of_card_eventually_eq _ _ ⟨0, fun m _ => ?_⟩
      rw [card_comap_kerIncl_eq i (fun k => (Z₁ k ⊔ Z₂ k).comap (i k)) m,
          card_comap_kerIncl_eq i (fun k => (Z₂ k).comap (i k)) m]
      have htop : ∀ K : AddSubgroup (H.carrier m), (K.comap (i m)).comap (i m).ker.subtype = ⊤ := by
        intro K; ext x; simp only [AddSubgroup.mem_comap, AddSubgroup.coe_subtype, AddSubgroup.mem_top, iff_true]
        have hx : i m x.1 = 0 := x.2
        rw [hx]; exact K.zero_mem
      rw [htop, htop]
    have hmap_inf : ∀ (K : ∀ m, AddSubgroup (H.carrier m)),
        subSize H (fun m => ((K m).comap (i m)).map (i m)) =
        subSize H (fun m => K m ⊓ (i m).range) := fun K =>
      subSize_eq_of_card_eventually_eq _ _ ⟨0, fun m _ => by
        have h : ((K m).comap (i m)).map (i m) = K m ⊓ (i m).range := by
          ext y; simp only [AddSubgroup.mem_map, AddSubgroup.mem_comap, AddSubgroup.mem_inf,
            AddMonoidHom.mem_range]
          exact ⟨fun ⟨x, hx, hxy⟩ => ⟨hxy ▸ hx, x, hxy⟩, fun ⟨hyK, x, hxy⟩ => ⟨x, hxy.symm ▸ hyK, hxy⟩⟩
        rw [h]⟩
    have hsupinf := subSize_sup_add_inf H Z₂ (fun m => (Z₁ m ⊔ Z₂ m) ⊓ (i m).range)
    have hinf_eq : subSize H (fun m => Z₂ m ⊓ ((Z₁ m ⊔ Z₂ m) ⊓ (i m).range)) =
        subSize H (fun m => Z₂ m ⊓ (i m).range) :=
      subSize_eq_of_card_eventually_eq _ _ ⟨0, fun m _ => by
        have h : Z₂ m ⊓ ((Z₁ m ⊔ Z₂ m) ⊓ (i m).range) = Z₂ m ⊓ (i m).range := by
          ext y; simp only [AddSubgroup.mem_inf]
          exact ⟨fun ⟨h2, _, hr⟩ => ⟨h2, hr⟩, fun ⟨h2, hr⟩ => ⟨h2, AddSubgroup.mem_sup_right h2, hr⟩⟩
        rw [h]⟩
    have hsup_le : subSize H (fun m => Z₂ m ⊔ ((Z₁ m ⊔ Z₂ m) ⊓ (i m).range)) ≤
        subSize H (fun m => Z₁ m ⊔ Z₂ m) :=
      subSize_mono _ _ ⟨0, fun _ _ => sup_le le_sup_right inf_le_left⟩
    rw [hmap_inf] at h1 h2
    linarith
  have hle1 : subSize G (fun m => (Z₁ m).comap (i m) ⊔ (Z₂ m).comap (i m)) ≤
      subSize G (fun m => (Z₁ m ⊔ Z₂ m).comap (i m)) :=
    subSize_mono _ _ ⟨0, fun _ _ => sup_le (AddSubgroup.comap_mono le_sup_left) (AddSubgroup.comap_mono le_sup_right)⟩
  have hge : subSize G (fun m => (Z₂ m).comap (i m)) ≤
      subSize G (fun m => (Z₁ m).comap (i m) ⊔ (Z₂ m).comap (i m)) :=
    subSize_mono _ _ ⟨0, fun _ _ => le_sup_right⟩
  linarith

private lemma preLe_comap_iff_of_inj {G H : MixedSubquotSeq NModel}
    (i : ∀ m, G.carrier m →+ H.carrier m)
    (hi : ∃ m₀ : ℕ, ∀ m, m₀ ≤ m → Function.Injective (i m))
    (Y : ∀ m, AddSubgroup (G.carrier m)) (Z : ∀ m, AddSubgroup (H.carrier m)) :
    PreLe Y (fun m => (Z m).comap (i m)) ↔ PreLe (fun m => (Y m).map (i m)) Z := by
  rcases hi with ⟨m₀, hm₀⟩
  unfold PreLe
  have h1 := subSize_sup_add_inf G Y (fun m => (Z m).comap (i m))
  have h2 := subSize_sup_add_inf H (fun m => (Y m).map (i m)) Z
  have hY : subSize G Y = subSize H (fun m => (Y m).map (i m)) := by
    refine subSize_eq_of_card_eventually_eq _ _ ⟨m₀, fun m hm => ?_⟩
    let e : Y m ≃ (Y m).map (i m) :=
      Equiv.ofBijective (fun x => ⟨i m x.1, ⟨x.1, x.2, rfl⟩⟩)
        ⟨fun a b hab => Subtype.ext (hm₀ m hm (congrArg Subtype.val hab)),
         fun ⟨_, ⟨x, hx, rfl⟩⟩ => ⟨⟨x, hx⟩, rfl⟩⟩
    exact Nat.card_congr e
  have hinf : subSize G (fun m => Y m ⊓ (Z m).comap (i m)) =
      subSize H (fun m => (Y m).map (i m) ⊓ Z m) := by
    refine subSize_eq_of_card_eventually_eq _ _ ⟨m₀, fun m hm => ?_⟩
    let e : (Y m ⊓ (Z m).comap (i m) : AddSubgroup (G.carrier m)) ≃
        ((Y m).map (i m) ⊓ Z m : AddSubgroup (H.carrier m)) :=
      Equiv.ofBijective (fun x => ⟨i m x.1, ⟨⟨x.1, x.2.1, rfl⟩, x.2.2⟩⟩)
        ⟨fun a b hab => Subtype.ext (hm₀ m hm (congrArg Subtype.val hab)),
         fun ⟨y, ⟨⟨x, hx, hxy⟩, hyZ⟩⟩ => ⟨⟨x, hx, by simpa [AddSubgroup.mem_comap, hxy] using hyZ⟩,
           Subtype.ext hxy⟩⟩
    exact Nat.card_congr e
  constructor <;> intro h <;> linarith

private def stateSetoid (G : MixedSubquotSeq NModel) :
    Setoid (∀ m, AddSubgroup (G.carrier m)) where
  r S T := PreLe S T ∧ PreLe T S
  iseqv :=
    ⟨fun S => ⟨preLe_refl S, preLe_refl S⟩,
     fun h => ⟨h.2, h.1⟩,
     fun h₁ h₂ => ⟨preLe_trans h₁.1 h₂.1, preLe_trans h₂.2 h₁.2⟩⟩

private noncomputable def transportState (G₁ G₂ : MixedSubquotSeq NModel)
    (S : Quotient (stateSetoid G₁)) : Quotient (stateSetoid G₂) :=
  Quotient.liftOn S (fun S => Quotient.mk (stateSetoid G₂) (fun m => (S m).map (castHomAt G₁ G₂ m)))
    (fun _ _ h => Quotient.sound ⟨preLe_map_mono (castHomAt G₁ G₂) h.1,
      preLe_map_mono (castHomAt G₁ G₂) h.2⟩)

private lemma transportState_subSize {G₁ G₂ : MixedSubquotSeq NModel} (h : ObjRel G₁ G₂)
    (S : ∀ m, AddSubgroup (G₁.carrier m)) :
    subSize G₂ (fun m => (S m).map (castHomAt G₁ G₂ m)) = subSize G₁ S := by
  rcases h with ⟨m₀, hm₀⟩
  refine subSize_eq_of_card_eventually_eq _ _ ⟨m₀, fun m hm => ?_⟩
  have hbij := castHomAt_bijective_of_eq (hm₀ m hm)
  let e : S m ≃ (S m).map (castHomAt G₁ G₂ m) :=
    Equiv.ofBijective (fun x => ⟨castHomAt G₁ G₂ m x.1, ⟨x.1, x.2, rfl⟩⟩)
      ⟨fun a b hab => Subtype.ext (hbij.1 (congrArg Subtype.val hab)),
       fun ⟨_, ⟨x, hx, rfl⟩⟩ => ⟨⟨x, hx⟩, rfl⟩⟩
  exact (Nat.card_congr e).symm

private lemma kerSeq_objRel_of_eventual_eq {G H : MixedSubquotSeq NModel}
    {f₁ f₂ : ∀ m, G.carrier m →+ H.carrier m}
    (hf : ∃ m₀ : ℕ, ∀ m, m₀ ≤ m → f₁ m = f₂ m) :
    ObjRel (G.kerSeq f₁) (G.kerSeq f₂) := by
  rcases hf with ⟨m₀, hm₀⟩
  refine ⟨m₀, fun m hm => ?_⟩
  have hfm : f₁ m = f₂ m := hm₀ m hm
  have hker : G.kerSub f₁ m = G.kerSub f₂ m := by simp [MixedSubquotSeq.kerSub, hfm]
  exact Sigma.ext rfl (heq_of_eq (Subtype.ext (Prod.ext hker rfl)))

private lemma piMixedIdx_lt {d R r : ℕ} (i : Fin d) (j : Fin r) (hr : r ≤ R) :
    i.val * R + j.val < d * R := by
  have h1 : i.val * R + j.val < i.val * R + R := Nat.add_lt_add_left (lt_of_lt_of_le j.isLt hr) _
  have h2 : i.val * R + R = (i.val + 1) * R := by ring
  have h3 : (i.val + 1) * R ≤ d * R := Nat.mul_le_mul_right R i.isLt
  omega

/-- Finite product `MixedSubquotSeq` of `d` sequences `G : Fin d → MixedSubquotSeq NModel`
embedded in `Fin (d * R) → ZMod (NModel m)` where `R = sup_i (G i).rank`. -/
private def piMixedSeq {d : ℕ} (G : Fin d → MixedSubquotSeq NModel) : MixedSubquotSeq NModel where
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

private def piMixedProj {d : ℕ} (G : Fin d → MixedSubquotSeq NModel) (m : ℕ) (i : Fin d) :
    (piMixedSeq G).carrier m →+ (G i).carrier m :=
  QuotientAddGroup.lift (((piMixedSeq G).botSub m).addSubgroupOf ((piMixedSeq G).topSub m))
    ((QuotientAddGroup.mk' (((G i).botSub m).addSubgroupOf ((G i).topSub m))).comp
      { toFun := fun v => ⟨fun j : Fin (G i).rank =>
          v.1 ⟨i.val * (Finset.univ.sup fun k => (G k).rank) + j.val,
            piMixedIdx_lt i j (Finset.le_sup (f := fun k : Fin d => (G k).rank) (Finset.mem_univ i))⟩,
          (v.2 i).1⟩
        map_zero' := by apply Subtype.ext; rfl
        map_add' := fun _ _ => by apply Subtype.ext; rfl })
    (fun v hv => (QuotientAddGroup.eq_zero_iff _).mpr (hv i).1)

private noncomputable def ufSize {X : Quotient objSetoid} :
    Quotient (stateSetoid (Quotient.out X)) → ℝ :=
  Quotient.lift (fun S => subSize (Quotient.out X) S) (fun S T h => by
    have h1 : subSize (Quotient.out X) S ≤ subSize (Quotient.out X) T := by
      rw [← h.1]; exact subSize_mono _ _ ⟨0, fun _ _ => le_sup_left⟩
    have h2 : subSize (Quotient.out X) T ≤ subSize (Quotient.out X) S := by
      rw [← h.2]; exact subSize_mono _ _ ⟨0, fun _ _ => le_sup_left⟩
    exact le_antisymm h1 h2)

private noncomputable def ufKerObj {G H : Quotient objSetoid}
    (f : Quotient (homSetoid (Quotient.out G) (Quotient.out H))) : Quotient objSetoid :=
  Quotient.liftOn f (fun f => Quotient.mk objSetoid ((Quotient.out G).kerSeq f))
    (fun _ _ hf => Quotient.sound (kerSeq_objRel_of_eventual_eq hf))

private noncomputable def ufPushforward {G H : Quotient objSetoid}
    (f : Quotient (homSetoid (Quotient.out G) (Quotient.out H)))
    (Z : Quotient (stateSetoid (Quotient.out G))) : Quotient (stateSetoid (Quotient.out H)) :=
  Quotient.liftOn₂ f Z (fun f S => Quotient.mk (stateSetoid _) (fun m => (S m).map (f m)))
    (fun f₁ S₁ f₂ S₂ ⟨mf, hf⟩ hS => by
      have h12 : ∀ S : ∀ m, AddSubgroup ((Quotient.out G).carrier m),
          PreLe (fun m => (S m).map (f₁ m)) (fun m => (S m).map (f₂ m)) := fun S => by
        unfold PreLe
        exact subSize_eq_of_card_eventually_eq _ _ ⟨mf, fun m hm => by dsimp only; rw [hf m hm, sup_idem]⟩
      have h21 : ∀ S : ∀ m, AddSubgroup ((Quotient.out G).carrier m),
          PreLe (fun m => (S m).map (f₂ m)) (fun m => (S m).map (f₁ m)) := fun S => by
        unfold PreLe
        exact subSize_eq_of_card_eventually_eq _ _ ⟨mf, fun m hm => by dsimp only; rw [hf m hm, sup_idem]⟩
      exact Quotient.sound ⟨preLe_trans (h12 S₁) (preLe_map_mono f₂ hS.1),
        preLe_trans (preLe_map_mono f₂ hS.2) (h21 S₁)⟩)

/-- Genuine `Type 0` ultrafilter subgroup-sequence `WireOrderSystem` on `MixedSubquotSeq NModel`. -/
private noncomputable def ufWireSystem : WireOrderSystem where
  Obj := Quotient objSetoid
  Hom X Y := Quotient (homSetoid (Quotient.out X) (Quotient.out Y))
  idHom X := Quotient.mk (homSetoid _ _) (fun m => AddMonoidHom.id ((Quotient.out X).carrier m))
  compHom := fun {X Y Z} =>
    Quotient.lift₂ (fun g f => Quotient.mk (homSetoid _ _) (fun m => (g m).comp (f m)))
      (fun g₁ f₁ g₂ f₂ ⟨mg, hg⟩ ⟨mf, hf⟩ =>
        Quotient.sound ⟨max mg mf, fun m hm => by
          dsimp only
          rw [hg m ((le_max_left _ _).trans hm), hf m ((le_max_right _ _).trans hm)]⟩)
  compHom_id := fun {X Y} f => by
    induction f using Quotient.inductionOn with | h f =>
    exact Quotient.sound ⟨0, fun _ _ => by apply AddMonoidHom.ext; intro x; rfl⟩
  IsSurj := fun {X Y} =>
    Quotient.lift (fun f => ∃ m₀ : ℕ, ∀ m, m₀ ≤ m → Function.Surjective (f m))
      (fun f₁ f₂ ⟨m₁, h₁⟩ => propext ⟨fun ⟨m₀, h₀⟩ => ⟨max m₀ m₁, fun m hm => by
          rw [← h₁ m ((le_max_right _ _).trans hm)]; exact h₀ m ((le_max_left _ _).trans hm)⟩,
        fun ⟨m₀, h₀⟩ => ⟨max m₀ m₁, fun m hm => by
          rw [h₁ m ((le_max_right _ _).trans hm)]; exact h₀ m ((le_max_left _ _).trans hm)⟩⟩)
  IsInj := fun {X Y} =>
    Quotient.lift (fun f => ∃ m₀ : ℕ, ∀ m, m₀ ≤ m → Function.Injective (f m))
      (fun f₁ f₂ ⟨m₁, h₁⟩ => propext ⟨fun ⟨m₀, h₀⟩ => ⟨max m₀ m₁, fun m hm => by
          rw [← h₁ m ((le_max_right _ _).trans hm)]; exact h₀ m ((le_max_left _ _).trans hm)⟩,
        fun ⟨m₀, h₀⟩ => ⟨max m₀ m₁, fun m hm => by
          rw [h₁ m ((le_max_right _ _).trans hm)]; exact h₀ m ((le_max_left _ _).trans hm)⟩⟩)
  logCard X := subSize (Quotient.out X) (fun _ => ⊤)
  hlogCard_nonneg X := subSize_nonneg _ _
  State X := Quotient (stateSetoid (Quotient.out X))
  le := fun {X} =>
    Quotient.lift₂ (fun S T => PreLe S T) (fun S₁ T₁ S₂ T₂ hS hT =>
      propext ⟨fun h => preLe_trans hS.2 (preLe_trans h hT.1),
        fun h => preLe_trans hS.1 (preLe_trans h hT.2)⟩)
  le_refl := fun {X} Z => by
    induction Z using Quotient.inductionOn with | h S => exact preLe_refl S
  le_trans := fun {X} A B C => by
    induction A using Quotient.inductionOn with | h A =>
    induction B using Quotient.inductionOn with | h B =>
    induction C using Quotient.inductionOn with | h C =>
    exact preLe_trans
  le_antisymm := fun {X} A B => by
    induction A using Quotient.inductionOn with | h A =>
    induction B using Quotient.inductionOn with | h B =>
    exact fun h1 h2 => Quotient.sound ⟨h1, h2⟩
  cold X := Quotient.mk (stateSetoid _) (fun _ => ⊥)
  hot X := Quotient.mk (stateSetoid _) (fun _ => ⊤)
  cold_le := fun {X} Z => by
    induction Z using Quotient.inductionOn with | h S =>
    show PreLe _ S
    unfold PreLe
    exact subSize_eq_of_card_eventually_eq _ _ ⟨0, fun _ _ => by simp⟩
  le_hot := fun {X} Z => by
    induction Z using Quotient.inductionOn with | h S =>
    show PreLe S _
    unfold PreLe
    exact subSize_eq_of_card_eventually_eq _ _ ⟨0, fun _ _ => by simp⟩
  size := fun {X} => ufSize (X := X)
  size_cold X := by
    show subSize (Quotient.out X) (fun _ => ⊥) = 0
    have hzero : subSeqRatio (Quotient.out X) (fun _ => ⊥) = fun _ => 0 := by
      funext m
      have hcard : Nat.card (⊥ : AddSubgroup ((Quotient.out X).carrier m)) = 1 := by
        rw [Nat.card_eq_one_iff_unique]
        exact ⟨⟨fun a b => Subtype.ext ((AddSubgroup.mem_bot.mp a.2).trans (AddSubgroup.mem_bot.mp b.2).symm)⟩,
          ⟨⟨0, AddSubgroup.zero_mem _⟩⟩⟩
      show Real.log (Nat.card (⊥ : AddSubgroup ((Quotient.out X).carrier m)) : ℝ) / Real.log (kModel m) = 0
      rw [hcard]; simp
    exact tendsto_nhds_unique (subSize_tendsto _ _) (hzero ▸ tendsto_const_nhds)
  size_hot _ := rfl
  size_mono := fun {X} A B => by
    induction A using Quotient.inductionOn with | h A =>
    induction B using Quotient.inductionOn with | h B =>
    intro h
    show subSize _ A ≤ subSize _ B
    rw [← h]; exact subSize_mono _ _ ⟨0, fun _ _ => le_sup_left⟩
  eq_of_le_of_size_eq := fun {X} A B => by
    induction A using Quotient.inductionOn with | h A =>
    induction B using Quotient.inductionOn with | h B =>
    intro hle hsz
    change PreLe A B at hle
    change subSize (Quotient.out X) A = subSize (Quotient.out X) B at hsz
    apply Quotient.sound
    refine ⟨hle, ?_⟩
    unfold PreLe at hle ⊢
    have hcomm : subSize (Quotient.out X) (fun m => B m ⊔ A m) =
        subSize (Quotient.out X) (fun m => A m ⊔ B m) :=
      subSize_eq_of_card_eventually_eq _ _ ⟨0, fun _ _ => by rw [sup_comm]⟩
    rw [hcomm, hle, ← hsz]
  Arrow := fun {X Y} f A B =>
    Quotient.liftOn f (fun f =>
      Quotient.liftOn₂ A B (fun S T => PreLe (fun m => (S m).map (f m)) T)
        (fun S₁ T₁ S₂ T₂ hS hT => propext
          ⟨fun h => preLe_trans (preLe_map_mono f hS.2) (preLe_trans h hT.1),
           fun h => preLe_trans (preLe_map_mono f hS.1) (preLe_trans h hT.2)⟩))
      (fun f₁ f₂ ⟨mf, hf⟩ => by
        induction A using Quotient.inductionOn with | h S =>
        induction B using Quotient.inductionOn with | h T =>
        show PreLe _ T = PreLe _ T
        unfold PreLe
        have heq := subSize_eq_of_card_eventually_eq (G₁ := Quotient.out Y) (G₂ := Quotient.out Y)
          (fun m => (S m).map (f₁ m) ⊔ T m) (fun m => (S m).map (f₂ m) ⊔ T m)
          ⟨mf, fun m hm => by rw [hf m hm]⟩
        rw [heq])
  arrow_comp := fun {X Y Z} f g A B C => by
    induction f using Quotient.inductionOn with | h f =>
    induction g using Quotient.inductionOn with | h g =>
    induction A using Quotient.inductionOn with | h A =>
    induction B using Quotient.inductionOn with | h B =>
    induction C using Quotient.inductionOn with | h C =>
    intro h1 h2
    change PreLe (fun m => (A m).map (f m)) B at h1
    change PreLe (fun m => (B m).map (g m)) C at h2
    show PreLe (fun m => (A m).map ((g m).comp (f m))) C
    have hstep := preLe_trans (preLe_map_mono g h1) h2
    unfold PreLe at hstep ⊢
    rw [← hstep]
    exact subSize_eq_of_card_eventually_eq _ _ ⟨0, fun m _ => by
      have hm : (A m).map ((g m).comp (f m)) = ((A m).map (f m)).map (g m) := by
        ext z; simp only [AddSubgroup.mem_map, AddMonoidHom.comp_apply]
        exact ⟨fun ⟨a, ha, hz⟩ => ⟨f m a, ⟨a, ha, rfl⟩, hz⟩,
          fun ⟨_, ⟨a, ha, rfl⟩, hz⟩ => ⟨a, ha, hz⟩⟩
      dsimp only; rw [hm]⟩
  arrow_of_le := fun {X} A B => by
    induction A using Quotient.inductionOn with | h A =>
    induction B using Quotient.inductionOn with | h B =>
    intro h
    change PreLe A B at h
    show PreLe (fun m => (A m).map (AddMonoidHom.id _)) B
    unfold PreLe at h ⊢
    rw [← h]
    exact subSize_eq_of_card_eventually_eq _ _ ⟨0, fun _ _ => by simp⟩
  le_of_arrow_id := fun {X} A B => by
    induction A using Quotient.inductionOn with | h A =>
    induction B using Quotient.inductionOn with | h B =>
    intro h
    change PreLe (fun m => (A m).map (AddMonoidHom.id _)) B at h
    show PreLe A B
    unfold PreLe at h ⊢
    rw [← h]
    exact subSize_eq_of_card_eventually_eq _ _ ⟨0, fun _ _ => by simp⟩
  arrow_to_hot := fun {X Y} f A => by
    induction f using Quotient.inductionOn with | h f =>
    induction A using Quotient.inductionOn with | h A =>
    show PreLe _ _
    unfold PreLe
    exact subSize_eq_of_card_eventually_eq _ _ ⟨0, fun _ _ => by simp⟩
  restrict := fun {H G} i Z =>
    Quotient.liftOn₂ i Z (fun i Z => Quotient.mk (stateSetoid _) (fun m => (Z m).comap (i m)))
      (fun i₁ Z₁ i₂ Z₂ ⟨mi, hi⟩ hZ => by
        have h12 : ∀ Z : ∀ m, AddSubgroup ((Quotient.out G).carrier m),
            PreLe (fun m => (Z m).comap (i₁ m)) (fun m => (Z m).comap (i₂ m)) := fun Z => by
          unfold PreLe
          exact subSize_eq_of_card_eventually_eq _ _ ⟨mi, fun m hm => by dsimp only; rw [hi m hm, sup_idem]⟩
        have h21 : ∀ Z : ∀ m, AddSubgroup ((Quotient.out G).carrier m),
            PreLe (fun m => (Z m).comap (i₂ m)) (fun m => (Z m).comap (i₁ m)) := fun Z => by
          unfold PreLe
          exact subSize_eq_of_card_eventually_eq _ _ ⟨mi, fun m hm => by dsimp only; rw [hi m hm, sup_idem]⟩
        exact Quotient.sound ⟨preLe_trans (h12 Z₁) (preLe_comap_mono i₂ hZ.1),
          preLe_trans (preLe_comap_mono i₂ hZ.2) (h21 Z₁)⟩)
  arrow_restrict_incl := fun {H G} i _ Z => by
    induction i using Quotient.inductionOn with | h i =>
    induction Z using Quotient.inductionOn with | h Z =>
    show PreLe _ Z
    unfold PreLe
    refine le_antisymm ?_ (subSize_mono _ _ ⟨0, fun _ _ => le_sup_right⟩)
    exact subSize_mono _ _ ⟨0, fun m _ => sup_le (AddSubgroup.map_comap_le (i m) (Z m)) le_rfl⟩
  arrow_restrict_iff := fun {K H G} i hi a Y Z => by
    induction i using Quotient.inductionOn with | h i =>
    induction a using Quotient.inductionOn with | h a =>
    induction Y using Quotient.inductionOn with | h Y =>
    induction Z using Quotient.inductionOn with | h Z =>
    have hiff := preLe_comap_iff_of_inj i hi (fun m => (Y m).map (a m)) Z
    change PreLe _ _ ↔ PreLe _ _
    rw [hiff]
    unfold PreLe
    have heq := subSize_eq_of_card_eventually_eq (G₁ := Quotient.out G) (G₂ := Quotient.out G)
      (fun m => ((Y m).map (a m)).map (i m) ⊔ Z m)
      (fun m => (Y m).map ((i m).comp (a m)) ⊔ Z m)
      ⟨0, fun m _ => by
        have hm : ((Y m).map (a m)).map (i m) = (Y m).map ((i m).comp (a m)) := by
          ext z; simp only [AddSubgroup.mem_map, AddMonoidHom.comp_apply]
          exact ⟨fun ⟨_, ⟨y, hy, rfl⟩, hz⟩ => ⟨y, hy, hz⟩,
            fun ⟨y, hy, hz⟩ => ⟨a m y, ⟨y, hy, rfl⟩, hz⟩⟩
        rw [hm]⟩
    rw [heq]
  kerObj := fun {G H} f => ufKerObj f
  kerState := fun {G H} f Z =>
    let K_out := Quotient.out (ufKerObj f)
    transportState ((Quotient.out G).kerSeq (Quotient.out f)) K_out
      (Quotient.liftOn Z (fun S => Quotient.mk (stateSetoid _)
        (fun m => (S m).comap ((Quotient.out G).kerIncl (Quotient.out f) m)))
        (fun _ _ hS => Quotient.sound
          ⟨preLe_comap_mono ((Quotient.out G).kerIncl (Quotient.out f)) hS.1,
           preLe_comap_mono ((Quotient.out G).kerIncl (Quotient.out f)) hS.2⟩))
  pushforward := fun {G H} f Z => ufPushforward f Z
  logCard_surj := fun {G H} f hf => by
    have hf_out : ∃ m₀ : ℕ, ∀ m, m₀ ≤ m → Function.Surjective ((Quotient.out f) m) := by
      have hmk := Quotient.out_eq f; rw [← hmk] at hf; exact hf
    rcases hf_out with ⟨m₀, hm₀⟩
    have hfirst := subSize_first_iso (Quotient.out f) (fun _ => ⊤)
    have hq : ufKerObj f = Quotient.mk objSetoid ((Quotient.out G).kerSeq (Quotient.out f)) := by
      dsimp [ufKerObj]; conv_lhs => rw [← Quotient.out_eq f]
      rfl
    have hrel : ObjRel ((Quotient.out G).kerSeq (Quotient.out f)) (Quotient.out (ufKerObj f)) := by
      rw [hq]
      exact Quotient.exact (Quotient.out_eq (Quotient.mk objSetoid ((Quotient.out G).kerSeq (Quotient.out f)))).symm
    have hker_sz : subSize ((Quotient.out G).kerSeq (Quotient.out f))
        (fun m => (⊤ : AddSubgroup ((Quotient.out G).carrier m)).comap
          ((Quotient.out G).kerIncl (Quotient.out f) m)) =
        subSize (Quotient.out (ufKerObj f)) (fun _ => ⊤) := by
      rcases hrel with ⟨mk, hmk⟩
      refine subSize_eq_of_card_eventually_eq _ _ ⟨mk, fun m hm => ?_⟩
      have hbij := castHomAt_bijective_of_eq (hmk m hm)
      have htop : (⊤ : AddSubgroup ((Quotient.out G).carrier m)).comap
          ((Quotient.out G).kerIncl (Quotient.out f) m) = ⊤ := by ext x; simp
      rw [htop]
      let e : (⊤ : AddSubgroup (((Quotient.out G).kerSeq (Quotient.out f)).carrier m)) ≃
          (⊤ : AddSubgroup ((Quotient.out (ufKerObj f)).carrier m)) :=
        Equiv.ofBijective (fun x => ⟨castHomAt _ _ m x.1, trivial⟩)
          ⟨fun a b hab => Subtype.ext (hbij.1 (congrArg Subtype.val hab)),
           fun y => ⟨⟨(Equiv.ofBijective _ hbij).symm y.1, trivial⟩,
             Subtype.ext ((Equiv.ofBijective _ hbij).apply_symm_apply y.1)⟩⟩
      exact Nat.card_congr e
    have hmap_sz : subSize (Quotient.out H)
        (fun m => (⊤ : AddSubgroup ((Quotient.out G).carrier m)).map ((Quotient.out f) m)) =
        subSize (Quotient.out H) (fun _ => ⊤) := by
      refine subSize_eq_of_card_eventually_eq _ _ ⟨m₀, fun m hm => ?_⟩
      have htop : (⊤ : AddSubgroup ((Quotient.out G).carrier m)).map ((Quotient.out f) m) = ⊤ := by
        ext y; simp only [AddSubgroup.mem_map, AddSubgroup.mem_top, true_and, iff_true]
        exact hm₀ m hm y
      rw [htop]
    rw [hfirst, hker_sz, hmap_sz]
  size_conservation := fun {G H} f _ Z => by
    induction Z using Quotient.inductionOn with | h S =>
    have hfirst := subSize_first_iso (Quotient.out f) S
    have hq : ufKerObj f = Quotient.mk objSetoid ((Quotient.out G).kerSeq (Quotient.out f)) := by
      dsimp [ufKerObj]; conv_lhs => rw [← Quotient.out_eq f]
      rfl
    have hrel : ObjRel ((Quotient.out G).kerSeq (Quotient.out f)) (Quotient.out (ufKerObj f)) := by
      rw [hq]
      exact Quotient.exact (Quotient.out_eq (Quotient.mk objSetoid ((Quotient.out G).kerSeq (Quotient.out f)))).symm
    have hker_eq := transportState_subSize hrel
      (fun m => (S m).comap ((Quotient.out G).kerIncl (Quotient.out f) m))
    have hpf_eq : subSize (Quotient.out H) (fun m => (S m).map ((Quotient.out f) m)) =
        ufSize (ufPushforward f (Quotient.mk (stateSetoid _) S)) := by
      conv_rhs => rw [← Quotient.out_eq f]
      rfl
    change subSize (Quotient.out G) S = _ + _
    rw [hfirst, ← hker_eq, hpf_eq]
    rfl
  arrow_pushforward_proj := fun {G H} f _ Z => by
    induction f using Quotient.inductionOn with | h f =>
    induction Z using Quotient.inductionOn with | h S =>
    exact preLe_refl _
  arrow_iff_pushforward_le := fun {G H} f _ Z Z' => by
    induction f using Quotient.inductionOn with | h f =>
    induction Z using Quotient.inductionOn with | h S =>
    induction Z' using Quotient.inductionOn with | h T =>
    exact Iff.rfl
  arrow_quot_descend := fun {G G' K} q _ b Z W => by
    induction q using Quotient.inductionOn with | h q =>
    induction b using Quotient.inductionOn with | h b =>
    induction Z using Quotient.inductionOn with | h S =>
    induction W using Quotient.inductionOn with | h T =>
    intro h
    show PreLe _ T
    unfold PreLe at h ⊢
    rw [← h]
    exact subSize_eq_of_card_eventually_eq _ _ ⟨0, fun m _ => by
      have hm : ((S m).map (q m)).map (b m) = (S m).map ((b m).comp (q m)) := by
        ext z; simp only [AddSubgroup.mem_map, AddMonoidHom.comp_apply]
        exact ⟨fun ⟨_, ⟨s, hs, rfl⟩, hz⟩ => ⟨s, hs, hz⟩,
          fun ⟨s, hs, hz⟩ => ⟨q m s, ⟨s, hs, rfl⟩, hz⟩⟩
      dsimp only; rw [hm]⟩
  prodObj := fun {d} G => Quotient.mk objSetoid (piMixedSeq (fun i => Quotient.out (G i)))
  prodState := fun {d} {G} Z =>
    let P_seq := piMixedSeq (fun i => Quotient.out (G i))
    transportState P_seq (Quotient.out (Quotient.mk objSetoid P_seq))
      (Quotient.mk (stateSetoid P_seq) (fun m =>
        Finset.univ.inf (fun i : Fin d =>
          (Quotient.out (Z i) m).comap (piMixedProj (fun j => Quotient.out (G j)) m i))))
  prodHom := fun {d} {G} {A} f =>
    let P_seq := piMixedSeq (fun i => Quotient.out (G i))
    Quotient.mk (homSetoid _ _) (fun m =>
      let sumHom : P_seq.carrier m →+ (Quotient.out A).carrier m :=
        { toFun := fun x => Finset.univ.sum fun i : Fin d =>
            (Quotient.out (f i) m) (piMixedProj (fun j => Quotient.out (G j)) m i x)
          map_zero' := by simp
          map_add' := fun x y => by simp [Finset.sum_add_distrib] }
      sumHom.comp (castHomAt (Quotient.out (Quotient.mk objSetoid P_seq)) P_seq m))
  arrow_prod := fun {d} {G} {A} f Z X harr => by
    let P_seq := piMixedSeq (fun i => Quotient.out (G i))
    let P_out := Quotient.out (Quotient.mk objSetoid P_seq)
    have hP_rel : ObjRel P_seq P_out :=
      Quotient.exact (Quotient.out_eq (Quotient.mk objSetoid P_seq)).symm
    rcases hP_rel with ⟨mP, hmP⟩
    induction X using Quotient.inductionOn with | h T =>
    show PreLe _ T
    have hmap_le : ∃ m₀ : ℕ, ∀ m, m₀ ≤ m →
        (((Finset.univ.inf (fun i : Fin d =>
            (Quotient.out (Z i) m).comap (piMixedProj (fun j => Quotient.out (G j)) m i))).map
            (castHomAt P_seq P_out m)).map
          (({ toFun := fun x : P_seq.carrier m =>
                Finset.univ.sum fun i : Fin d =>
                  (Quotient.out (f i) m) (piMixedProj (fun j => Quotient.out (G j)) m i x)
              map_zero' := by simp
              map_add' := fun x y => by simp [Finset.sum_add_distrib] } :
                P_seq.carrier m →+ (Quotient.out A).carrier m).comp
            (castHomAt P_out P_seq m))) ≤
          Finset.univ.sup (fun i : Fin d => (Quotient.out (Z i) m).map (Quotient.out (f i) m)) := by
      refine ⟨mP, fun m hm => ?_⟩
      have hcancel := castHomAt_comp_of_eq (hmP m hm) (hmP m hm).symm
      rw [castHomAt_self] at hcancel
      rintro y ⟨_, ⟨x, hx, rfl⟩, rfl⟩
      have hxc : castHomAt P_out P_seq m (castHomAt P_seq P_out m x) = x :=
        DFunLike.congr_fun hcancel x
      change Finset.univ.sum (fun i : Fin d => (Quotient.out (f i) m)
        (piMixedProj (fun j => Quotient.out (G j)) m i
          (castHomAt P_out P_seq m (castHomAt P_seq P_out m x)))) ∈ _
      rw [hxc]
      refine AddSubgroup.sum_mem _ fun i _ => ?_
      have hx_i : piMixedProj (fun j => Quotient.out (G j)) m i x ∈ Quotient.out (Z i) m :=
        (Finset.inf_le (f := fun j : Fin d =>
          (Quotient.out (Z j) m).comap (piMixedProj (fun k => Quotient.out (G k)) m j))
          (Finset.mem_univ i)) hx
      have hle_i : (Quotient.out (Z i) m).map (Quotient.out (f i) m) ≤
          Finset.univ.sup (fun j : Fin d => (Quotient.out (Z j) m).map (Quotient.out (f j) m)) :=
        Finset.le_sup (f := fun j : Fin d => (Quotient.out (Z j) m).map (Quotient.out (f j) m))
          (Finset.mem_univ i)
      exact hle_i ⟨_, hx_i, rfl⟩
    have hsup_preLe : ∀ s : Finset (Fin d),
        PreLe (fun m => s.sup (fun i : Fin d => (Quotient.out (Z i) m).map (Quotient.out (f i) m))) T := by
      intro s
      induction s using Finset.induction_on with
      | empty =>
        unfold PreLe
        exact subSize_eq_of_card_eventually_eq _ _ ⟨0, fun _ _ => by simp⟩
      | insert a s _ ih =>
        have ha_le : PreLe (fun m => (Quotient.out (Z a) m).map (Quotient.out (f a) m)) T := by
          have h := harr a
          rw [← Quotient.out_eq (f a), ← Quotient.out_eq (Z a)] at h
          exact h
        have hstep := preLe_sup_left ha_le ih
        unfold PreLe at hstep ⊢
        rw [← hstep]
        exact subSize_eq_of_card_eventually_eq _ _ ⟨0, fun _ _ => by simp [Finset.sup_insert]⟩
    have hfin := hsup_preLe Finset.univ
    unfold PreLe at hfin ⊢
    rcases hmap_le with ⟨m₀, hm₀⟩
    refine le_antisymm ?_ (subSize_mono _ _ ⟨0, fun _ _ => le_sup_right⟩)
    calc subSize (Quotient.out A) _
        ≤ subSize (Quotient.out A) (fun m =>
            Finset.univ.sup (fun i : Fin d => (Quotient.out (Z i) m).map (Quotient.out (f i) m)) ⊔ T m) :=
          subSize_mono _ _ ⟨m₀, fun m hm => sup_le_sup_right (hm₀ m hm) (T m)⟩
      _ = subSize (Quotient.out A) T := hfin

private lemma castEntry_ker_entryOf {G₁ G₂ H₁ H₂ : MixedSubquotSeq NModel} {m : ℕ}
    (hG : entryOf G₁ m = entryOf G₂ m) (hH : entryOf H₁ m = entryOf H₂ m)
    (f : ∀ k, G₂.carrier k →+ H₂.carrier k)
    (φ : ∀ k, G₁.carrier k →+ H₁.carrier k)
    (hφ : φ m = (castEntry hH.symm).comp ((f m).comp (castEntry hG))) :
    entryOf (G₁.kerSeq φ) m = entryOf (G₂.kerSeq f) m := by
  have helper : ∀ {eG₁ eG₂ eH₁ eH₂ : EntryAt m} (heG : eG₁ = eG₂) (heH : eH₁ = eH₂)
      (g : entryCarrier eG₂ →+ entryCarrier eH₂)
      (ψ : entryCarrier eG₁ →+ entryCarrier eH₁),
      ψ = (castEntry heH.symm).comp (g.comp (castEntry heG)) →
      (⟨eG₁.1, ⟨(((ψ.ker.comap (QuotientAddGroup.mk' (eG₁.2.1.2.addSubgroupOf eG₁.2.1.1))).map eG₁.2.1.1.subtype),
        eG₁.2.1.2), by
          intro y hy
          refine ⟨⟨y, eG₁.2.2 hy⟩, ?_, rfl⟩
          change ψ (QuotientAddGroup.mk' _ ⟨y, eG₁.2.2 hy⟩) = 0
          have h0 : QuotientAddGroup.mk' (eG₁.2.1.2.addSubgroupOf eG₁.2.1.1) ⟨y, eG₁.2.2 hy⟩ = 0 :=
            (QuotientAddGroup.eq_zero_iff (⟨y, eG₁.2.2 hy⟩ : eG₁.2.1.1)).mpr hy
          rw [h0, map_zero]⟩⟩ : EntryAt m) =
      ⟨eG₂.1, ⟨(((g.ker.comap (QuotientAddGroup.mk' (eG₂.2.1.2.addSubgroupOf eG₂.2.1.1))).map eG₂.2.1.1.subtype),
        eG₂.2.1.2), by
          intro y hy
          refine ⟨⟨y, eG₂.2.2 hy⟩, ?_, rfl⟩
          change g (QuotientAddGroup.mk' _ ⟨y, eG₂.2.2 hy⟩) = 0
          have h0 : QuotientAddGroup.mk' (eG₂.2.1.2.addSubgroupOf eG₂.2.1.1) ⟨y, eG₂.2.2 hy⟩ = 0 :=
            (QuotientAddGroup.eq_zero_iff (⟨y, eG₂.2.2 hy⟩ : eG₂.2.1.1)).mpr hy
          rw [h0, map_zero]⟩⟩ := by
    intro eG₁ eG₂ eH₁ eH₂ heG heH g ψ hψ
    cases heG; cases heH
    have hψg : ψ = g := by
      rw [hψ]; apply AddMonoidHom.ext; intro x; rfl
    subst hψg; rfl
  exact helper hG hH (f m) (φ m) hφ

private lemma castEntry_ker_incl {G₁ G₂ H₁ H₂ : MixedSubquotSeq NModel} {m : ℕ}
    (hG : entryOf G₁ m = entryOf G₂ m) (hH : entryOf H₁ m = entryOf H₂ m)
    (f : ∀ k, G₂.carrier k →+ H₂.carrier k)
    (φ : ∀ k, G₁.carrier k →+ H₁.carrier k)
    (hφ : φ m = (castEntry hH.symm).comp ((f m).comp (castEntry hG)))
    (hK : entryOf (G₁.kerSeq φ) m = entryOf (G₂.kerSeq f) m)
    (x : (G₁.kerSeq φ).carrier m) :
    castEntry hG.symm (G₂.kerIncl f m (castEntry hK x)) = G₁.kerIncl φ m x := by
  have helper : ∀ {eG₁ eG₂ eH₁ eH₂ : EntryAt m} (heG : eG₁ = eG₂) (heH : eH₁ = eH₂)
      (g : entryCarrier eG₂ →+ entryCarrier eH₂)
      (ψ : entryCarrier eG₁ →+ entryCarrier eH₁)
      (hψ : ψ = (castEntry heH.symm).comp (g.comp (castEntry heG))),
      let K₁ : EntryAt m :=
        ⟨eG₁.1, ⟨(((ψ.ker.comap (QuotientAddGroup.mk' (eG₁.2.1.2.addSubgroupOf eG₁.2.1.1))).map eG₁.2.1.1.subtype),
          eG₁.2.1.2), fun y hy => ⟨⟨y, eG₁.2.2 hy⟩, by
            change ψ (QuotientAddGroup.mk' _ ⟨y, eG₁.2.2 hy⟩) = 0
            have h0 : QuotientAddGroup.mk' (eG₁.2.1.2.addSubgroupOf eG₁.2.1.1) ⟨y, eG₁.2.2 hy⟩ = 0 :=
              (QuotientAddGroup.eq_zero_iff (⟨y, eG₁.2.2 hy⟩ : eG₁.2.1.1)).mpr hy
            rw [h0, map_zero], rfl⟩⟩⟩
      let K₂ : EntryAt m :=
        ⟨eG₂.1, ⟨(((g.ker.comap (QuotientAddGroup.mk' (eG₂.2.1.2.addSubgroupOf eG₂.2.1.1))).map eG₂.2.1.1.subtype),
          eG₂.2.1.2), fun y hy => ⟨⟨y, eG₂.2.2 hy⟩, by
            change g (QuotientAddGroup.mk' _ ⟨y, eG₂.2.2 hy⟩) = 0
            have h0 : QuotientAddGroup.mk' (eG₂.2.1.2.addSubgroupOf eG₂.2.1.1) ⟨y, eG₂.2.2 hy⟩ = 0 :=
              (QuotientAddGroup.eq_zero_iff (⟨y, eG₂.2.2 hy⟩ : eG₂.2.1.1)).mpr hy
            rw [h0, map_zero], rfl⟩⟩⟩
      ∀ (heK : K₁ = K₂) (x : entryCarrier K₁),
        castEntry heG.symm
          (QuotientAddGroup.lift (K₂.2.1.2.addSubgroupOf K₂.2.1.1)
            ((QuotientAddGroup.mk' (eG₂.2.1.2.addSubgroupOf eG₂.2.1.1)).comp
              (AddSubgroup.inclusion (fun _ ⟨u, _, hu⟩ => hu ▸ u.2)))
            (fun u hu => (QuotientAddGroup.eq_zero_iff _).mpr hu)
            (castEntry heK x)) =
        QuotientAddGroup.lift (K₁.2.1.2.addSubgroupOf K₁.2.1.1)
          ((QuotientAddGroup.mk' (eG₁.2.1.2.addSubgroupOf eG₁.2.1.1)).comp
            (AddSubgroup.inclusion (fun _ ⟨u, _, hu⟩ => hu ▸ u.2)))
          (fun u hu => (QuotientAddGroup.eq_zero_iff _).mpr hu) x := by
    intro eG₁ eG₂ eH₁ eH₂ heG heH g ψ hψ K₁ K₂ heK x
    cases heG; cases heH
    have hψg : ψ = g := by
      rw [hψ]; apply AddMonoidHom.ext; intro z; rfl
    subst hψg
    rfl
  exact helper hG hH (f m) (φ m) hφ hK x

private lemma castHomAt_ker_objRel {G H : MixedSubquotSeq NModel}
    (f : ∀ m, G.carrier m →+ H.carrier m) :
    let G_out := Quotient.out (Quotient.mk objSetoid G)
    let H_out := Quotient.out (Quotient.mk objSetoid H)
    let φ : ∀ m, G_out.carrier m →+ H_out.carrier m := fun m =>
      (castHomAt H H_out m).comp ((f m).comp (castHomAt G_out G m))
    ObjRel (G_out.kerSeq φ) (G.kerSeq f) := by
  intro G_out H_out φ
  rcases Quotient.exact (Quotient.out_eq (Quotient.mk objSetoid G)) with ⟨mG, hmG⟩
  rcases Quotient.exact (Quotient.out_eq (Quotient.mk objSetoid H)) with ⟨mH, hmH⟩
  refine ⟨max mG mH, fun m hm => ?_⟩
  have hGm := hmG m ((le_max_left _ _).trans hm)
  have hHm := hmH m ((le_max_right _ _).trans hm)
  exact castEntry_ker_entryOf hGm hHm f φ (by
    dsimp only [φ]
    rw [castHomAt_eq_castEntry hGm, castHomAt_eq_castEntry hHm.symm]
    rfl)

private noncomputable def ufRealization :
    FiniteWireSeqRealization ufWireSystem kModel NModel where
  realObj G := Quotient.mk objSetoid G
  realHom := fun {G H} f =>
    Quotient.mk (homSetoid _ _) (fun m =>
      (castHomAt H (Quotient.out (Quotient.mk objSetoid H)) m).comp
        ((f m).comp (castHomAt (Quotient.out (Quotient.mk objSetoid G)) G m)))
  realHom_id G := by
    rcases Quotient.exact (Quotient.out_eq (Quotient.mk objSetoid G)) with ⟨mG, hmG⟩
    refine Quotient.sound ⟨mG, fun m hm => ?_⟩
    have hc := castHomAt_comp_of_eq (hmG m hm) (hmG m hm).symm
    rw [castHomAt_self] at hc
    apply AddMonoidHom.ext; intro x
    exact DFunLike.congr_fun hc x
  realHom_comp := fun {G H K} f g => by
    rcases Quotient.exact (Quotient.out_eq (Quotient.mk objSetoid H)) with ⟨mH, hmH⟩
    refine Quotient.sound ⟨mH, fun m hm => ?_⟩
    have hc := castHomAt_comp_of_eq (hmH m hm).symm (hmH m hm)
    rw [castHomAt_self] at hc
    apply AddMonoidHom.ext; intro x
    have hpt : castHomAt (Quotient.out (Quotient.mk objSetoid H)) H m
        (castHomAt H (Quotient.out (Quotient.mk objSetoid H)) m
          (f m (castHomAt (Quotient.out (Quotient.mk objSetoid G)) G m x))) =
        f m (castHomAt (Quotient.out (Quotient.mk objSetoid G)) G m x) :=
      DFunLike.congr_fun hc _
    change castHomAt K _ m (g m (f m (castHomAt _ G m x))) =
      castHomAt K _ m (g m (castHomAt _ H m (castHomAt H _ m (f m (castHomAt _ G m x)))))
    rw [hpt]
  realHom_eventual_eq := fun {G H} f g ⟨m₀, hm₀⟩ =>
    Quotient.sound ⟨m₀, fun m hm => by dsimp only; rw [hm₀ m hm]⟩
  realHom_surj := fun {G H} f ⟨m₀, hm₀⟩ => by
    rcases Quotient.exact (Quotient.out_eq (Quotient.mk objSetoid G)) with ⟨mG, hmG⟩
    rcases Quotient.exact (Quotient.out_eq (Quotient.mk objSetoid H)) with ⟨mH, hmH⟩
    refine ⟨max m₀ (max mG mH), fun m hm => ?_⟩
    have hG := castHomAt_bijective_of_eq (hmG m ((le_max_left _ _).trans ((le_max_right _ _).trans hm)))
    have hH := castHomAt_bijective_of_eq (hmH m ((le_max_right _ _).trans ((le_max_right _ _).trans hm))).symm
    exact hH.2.comp ((hm₀ m ((le_max_left _ _).trans hm)).comp hG.2)
  realHom_inj := fun {G H} f ⟨m₀, hm₀⟩ => by
    rcases Quotient.exact (Quotient.out_eq (Quotient.mk objSetoid G)) with ⟨mG, hmG⟩
    rcases Quotient.exact (Quotient.out_eq (Quotient.mk objSetoid H)) with ⟨mH, hmH⟩
    refine ⟨max m₀ (max mG mH), fun m hm => ?_⟩
    have hG := castHomAt_bijective_of_eq (hmG m ((le_max_left _ _).trans ((le_max_right _ _).trans hm)))
    have hH := castHomAt_bijective_of_eq (hmH m ((le_max_right _ _).trans ((le_max_right _ _).trans hm))).symm
    exact hH.1.comp ((hm₀ m ((le_max_left _ _).trans hm)).comp hG.1)
  realObj_logCard G L hL := by
    have hrel : ObjRel (Quotient.out (Quotient.mk objSetoid G)) G :=
      Quotient.exact (Quotient.out_eq (Quotient.mk objSetoid G))
    rcases hrel with ⟨mG, hmG⟩
    have hcard_ev : subSeqRatio (Quotient.out (Quotient.mk objSetoid G)) (fun _ => ⊤) =ᶠ[(UModel : Filter ℕ)]
        (fun m => Real.log (Nat.card (G.carrier m) : ℝ) / Real.log (kModel m)) := by
      refine Filter.mem_of_superset (Ultrafilter.of_le Filter.atTop (Filter.Ici_mem_atTop mG)) ?_
      intro m hm
      have hbij := castHomAt_bijective_of_eq (hmG m hm)
      let e : (⊤ : AddSubgroup ((Quotient.out (Quotient.mk objSetoid G)).carrier m)) ≃ G.carrier m :=
        Equiv.ofBijective (fun x => castHomAt _ G m x.1)
          ⟨fun a b hab => Subtype.ext (hbij.1 hab),
           fun y => ⟨⟨(Equiv.ofBijective _ hbij).symm y, trivial⟩,
             (Equiv.ofBijective _ hbij).apply_symm_apply y⟩⟩
      show Real.log (Nat.card (⊤ : AddSubgroup ((Quotient.out (Quotient.mk objSetoid G)).carrier m)) : ℝ) /
        Real.log (kModel m) = Real.log (Nat.card (G.carrier m) : ℝ) / Real.log (kModel m)
      rw [Nat.card_congr e]
    exact tendsto_nhds_unique (subSize_tendsto _ _)
      ((hL.mono_left (Ultrafilter.of_le Filter.atTop)).congr' hcard_ev.symm)
  real_kerObj := fun {G H} f _ => Quotient.sound (castHomAt_ker_objRel f)
  real_kerState_arrow_iff := fun {G H} f _ X Y => by
    set φ_hom : ufWireSystem.Hom (Quotient.mk objSetoid G) (Quotient.mk objSetoid H) :=
      Quotient.mk (homSetoid _ _) (fun m =>
        (castHomAt H (Quotient.out (Quotient.mk objSetoid H)) m).comp
          ((f m).comp (castHomAt (Quotient.out (Quotient.mk objSetoid G)) G m)))
    have heq_obj : ufWireSystem.kerObj φ_hom = Quotient.mk objSetoid (G.kerSeq f) :=
      Quotient.sound (castHomAt_ker_objRel f)
    set G_out := Quotient.out (Quotient.mk objSetoid G)
    set H_out := Quotient.out (Quotient.mk objSetoid H)
    set K_out := Quotient.out (Quotient.mk objSetoid (G.kerSeq f))
    set φ_out := Quotient.out φ_hom
    have hφ_ev : ∃ mφ : ℕ, ∀ m, mφ ≤ m →
        φ_out m = (castHomAt H H_out m).comp ((f m).comp (castHomAt G_out G m)) :=
      Quotient.exact (Quotient.out_eq φ_hom)
    rcases hφ_ev with ⟨mφ, hmφ⟩
    rcases Quotient.exact (Quotient.out_eq (Quotient.mk objSetoid G)) with ⟨mG, hmG⟩
    rcases Quotient.exact (Quotient.out_eq (Quotient.mk objSetoid H)) with ⟨mH, hmH⟩
    rcases Quotient.exact (Quotient.out_eq (Quotient.mk objSetoid (G.kerSeq f))) with ⟨mK, hmK⟩
    induction X using Quotient.inductionOn with | h SX =>
    induction Y using Quotient.inductionOn with | h SY =>
    have hcast_state : ∀ {Obj₁ Obj₂ : Quotient objSetoid} (h : Obj₁ = Obj₂)
        (S : Quotient (stateSetoid (Quotient.out Obj₁)))
        (S_rep : ∀ m, AddSubgroup ((Quotient.out Obj₁).carrier m)),
        S = Quotient.mk (stateSetoid _) S_rep →
        (h ▸ S : Quotient (stateSetoid (Quotient.out Obj₂))) =
          transportState (Quotient.out Obj₁) (Quotient.out Obj₂) (Quotient.mk (stateSetoid _) S_rep) := by
      intro Obj₁ Obj₂ h S S_rep hS
      subst h; subst hS
      apply Quotient.sound
      constructor <;> unfold PreLe <;>
        exact subSize_eq_of_card_eventually_eq _ _ ⟨0, fun m _ => by
          dsimp only; rw [castHomAt_self, AddSubgroup.map_id, sup_idem]⟩
    have hker_tr := hcast_state heq_obj (ufWireSystem.kerState φ_hom (Quotient.mk (stateSetoid _) SX))
      (fun m => ((SX m).comap (G_out.kerIncl φ_out m)).map (castHomAt (G_out.kerSeq φ_out) _ m)) rfl
    show ufWireSystem.le (Quotient.mk (stateSetoid _) SY)
      (heq_obj ▸ ufWireSystem.kerState φ_hom (Quotient.mk (stateSetoid _) SX)) ↔ _
    have hker_tr' : (heq_obj ▸ ufWireSystem.kerState φ_hom (Quotient.mk (stateSetoid _) SX) :
        ufWireSystem.State (Quotient.mk objSetoid (G.kerSeq f))) =
      transportState (Quotient.out (ufWireSystem.kerObj φ_hom)) K_out
        (Quotient.mk (stateSetoid _) (fun m =>
          ((SX m).comap (G_out.kerIncl φ_out m)).map (castHomAt (G_out.kerSeq φ_out) _ m))) := hker_tr
    rw [hker_tr']
    let incl_K : ∀ m, K_out.carrier m →+ G_out.carrier m := fun m =>
      (castHomAt G G_out m).comp ((G.kerIncl f m).comp (castHomAt K_out (G.kerSeq f) m))
    have hincl_inj : ∃ m₀ : ℕ, ∀ m, m₀ ≤ m → Function.Injective (incl_K m) := by
      refine ⟨max mG mK, fun m hm => ?_⟩
      have hG := castHomAt_bijective_of_eq (hmG m ((le_max_left _ _).trans hm)).symm
      have hK := castHomAt_bijective_of_eq (hmK m ((le_max_right _ _).trans hm))
      exact hG.1.comp ((G.subIncl_injective _ _ _ m).comp hK.1)
    have hrel_Kφ : ObjRel (G_out.kerSeq φ_out) (Quotient.out (ufWireSystem.kerObj φ_hom)) := by
      have hq : ufWireSystem.kerObj φ_hom = Quotient.mk objSetoid (G_out.kerSeq φ_out) := by
        change ufKerObj φ_hom = Quotient.mk objSetoid (G_out.kerSeq φ_out)
        dsimp [ufKerObj]
        conv_lhs => rw [← Quotient.out_eq φ_hom]
        rfl
      rw [hq]
      exact Quotient.exact (Quotient.out_eq (Quotient.mk objSetoid (G_out.kerSeq φ_out))).symm
    rcases hrel_Kφ with ⟨mKφ, hmKφ⟩
    have hsame_comap : ∃ m₀ : ℕ, ∀ m, m₀ ≤ m →
        (((SX m).comap (G_out.kerIncl φ_out m)).map
          (castHomAt (G_out.kerSeq φ_out) (Quotient.out (ufWireSystem.kerObj φ_hom)) m)).map
          (castHomAt (Quotient.out (ufWireSystem.kerObj φ_hom)) K_out m) =
        (SX m).comap (incl_K m) := by
      refine ⟨max (max (max mφ mG) (max mH mK)) mKφ, fun m hm => ?_⟩
      have h1 : mφ ≤ m := le_trans (le_max_left _ _) (le_trans (le_max_left _ _) (le_trans (le_max_left _ _) hm))
      have h2 : mG ≤ m := le_trans (le_max_right _ _) (le_trans (le_max_left _ _) (le_trans (le_max_left _ _) hm))
      have h3 : mH ≤ m := le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_trans (le_max_left _ _) hm))
      have h4 : mK ≤ m := le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_trans (le_max_left _ _) hm))
      have h5 : mKφ ≤ m := le_trans (le_max_right _ _) hm
      have hφm := hmφ m h1
      have hGm := hmG m h2
      have hHm := hmH m h3
      have hKm := hmK m h4
      have hKφm := hmKφ m h5
      have hKφ_eq_K : entryOf (Quotient.out (ufWireSystem.kerObj φ_hom)) m = entryOf K_out m :=
        congrArg (fun obj : Quotient objSetoid => entryOf (Quotient.out obj) m) heq_obj
      have hrel_final : entryOf (G_out.kerSeq φ_out) m = entryOf K_out m := hKφm.trans hKφ_eq_K
      have hbij_Kφ := castHomAt_bijective_of_eq hrel_final
      rw [AddSubgroup.map_map, castHomAt_comp_of_eq hKφm hKφ_eq_K]
      have hpt : ∀ x : (G_out.kerSeq φ_out).carrier m,
          incl_K m (castHomAt (G_out.kerSeq φ_out) K_out m x) = G_out.kerIncl φ_out m x := by
        intro x
        have hcomp_K := castHomAt_comp_of_eq hrel_final hKm
        change castHomAt G G_out m (G.kerIncl f m
          ((castHomAt K_out (G.kerSeq f) m) (castHomAt (G_out.kerSeq φ_out) K_out m x))) = _
        rw [show (castHomAt K_out (G.kerSeq f) m) (castHomAt (G_out.kerSeq φ_out) K_out m x) =
            castHomAt (G_out.kerSeq φ_out) (G.kerSeq f) m x from DFunLike.congr_fun hcomp_K x]
        rw [castHomAt_eq_castEntry hGm.symm, castHomAt_eq_castEntry (hrel_final.trans hKm)]
        exact castEntry_ker_incl hGm hHm f φ_out
          (by rw [hφm, castHomAt_eq_castEntry hGm, castHomAt_eq_castEntry hHm.symm]; rfl)
          (hrel_final.trans hKm) x
      ext z
      simp only [AddSubgroup.mem_map, AddSubgroup.mem_comap]
      constructor
      · rintro ⟨x, hx, rfl⟩; rwa [hpt x]
      · intro hz
        obtain ⟨x, rfl⟩ := hbij_Kφ.2 z
        refine ⟨x, ?_, rfl⟩; rwa [hpt x] at hz
    rcases hsame_comap with ⟨mS, hmS⟩
    have hlhs : PreLe SY (fun m =>
        (((SX m).comap (G_out.kerIncl φ_out m)).map
          (castHomAt (G_out.kerSeq φ_out) (Quotient.out (ufWireSystem.kerObj φ_hom)) m)).map
          (castHomAt (Quotient.out (ufWireSystem.kerObj φ_hom)) K_out m)) ↔
        PreLe SY (fun m => (SX m).comap (incl_K m)) := by
      unfold PreLe
      have heq1 := subSize_eq_of_card_eventually_eq (G₁ := K_out) (G₂ := K_out)
        (fun m => SY m ⊔ (((SX m).comap (G_out.kerIncl φ_out m)).map
          (castHomAt (G_out.kerSeq φ_out) (Quotient.out (ufWireSystem.kerObj φ_hom)) m)).map
          (castHomAt (Quotient.out (ufWireSystem.kerObj φ_hom)) K_out m))
        (fun m => SY m ⊔ (SX m).comap (incl_K m)) ⟨mS, fun m hm => by rw [hmS m hm]⟩
      have heq2 := subSize_eq_of_card_eventually_eq (G₁ := K_out) (G₂ := K_out)
        (fun m => (((SX m).comap (G_out.kerIncl φ_out m)).map
          (castHomAt (G_out.kerSeq φ_out) (Quotient.out (ufWireSystem.kerObj φ_hom)) m)).map
          (castHomAt (Quotient.out (ufWireSystem.kerObj φ_hom)) K_out m))
        (fun m => (SX m).comap (incl_K m)) ⟨mS, fun m hm => by rw [hmS m hm]⟩
      rw [heq1, heq2]
    exact hlhs.trans (preLe_comap_iff_of_inj incl_K hincl_inj SY SX)

/-- **Non-Trivial `Type 0` Consistency / Non-Vacuity Theorem for `FiniteWireSeqRealization`:**
Constructs a genuine `Type 0` ultrafilter subgroup-sequence `WireOrderSystem` and
`FiniteWireSeqRealization` on `kSeq m = m + 2`, `NSeq m = m + 2` where the realized object of
`MixedSubquotSeq.fullSeq 1 NModel` (`m ↦ ZMod (m + 2)`) has exact limiting logarithmic
cardinality `1`. -/
theorem exists_nontrivial_finiteWireSeqRealization :
    ∃ (W : WireOrderSystem)
      (real : FiniteWireSeqRealization W (fun m => (m : ℝ) + 2) (fun m => m + 2))
      (G : MixedSubquotSeq (fun m => m + 2)),
      W.logCard (real.realObj G) = 1 := by
  refine ⟨ufWireSystem, ufRealization, MixedSubquotSeq.fullSeq 1 NModel, ?_⟩
  apply ufRealization.realObj_logCard (MixedSubquotSeq.fullSeq 1 NModel) 1
  have hconst : (fun m : ℕ =>
      Real.log (Nat.card ((MixedSubquotSeq.fullSeq 1 NModel).carrier m) : ℝ) / Real.log (kModel m)) =
      fun _ => (1 : ℝ) := by
    funext m
    have hpos : 0 < Real.log (kModel m) := log_kModel_pos m
    have hcard : Nat.card ((MixedSubquotSeq.fullSeq 1 NModel).carrier m) = m + 2 := by
      rw [← Nat.card_congr (MixedSubquotSeq.fullSeqEquiv 1 NModel m).toEquiv,
        Nat.card_eq_fintype_card, Fintype.card_fun, ZMod.card, Fintype.card_fin, pow_one]
    rw [hcard]
    have hcast : ((m + 2 : ℕ) : ℝ) = kModel m := by push_cast; rfl
    rw [hcast, div_self hpos.ne']
  rw [hconst]
  exact tendsto_const_nhds

end UltrafilterModel

end

end IntegralMTBrauer
