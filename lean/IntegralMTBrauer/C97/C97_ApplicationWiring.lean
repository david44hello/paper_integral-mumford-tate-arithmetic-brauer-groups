-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import IntegralMTBrauer.Defs.C97Interfaces
public import IntegralMTBrauer.C97.C97_TorusQuotient
public import IntegralMTBrauer.C97.C97_OffBlockProjection
public import IntegralMTBrauer.C97.C97_GaussSpecBridge
public import IntegralMTBrauer.C97.C97_Lemma31PolySpecialization
public import IntegralMTBrauer.C97.C97_GaussNormAndSheetSpec
public import IntegralMTBrauer.C97.C97_KummerPowerSeries
public import IntegralMTBrauer.C97.C97_SpecAndBrauerBridge
public import IntegralMTBrauer.C97.C97_ResidualLieTransfer
public import IntegralMTBrauer.C97.C97_LogSpanEquality
public import IntegralMTBrauer.C97.C97_LogMembership
public import IntegralMTBrauer.C97.C97_PiecewiseLinearCTT
public import IntegralMTBrauer.C97.C97_IndependentGrading
public import IntegralMTBrauer.C97.C97_MixedTransportBounds
public import IntegralMTBrauer.C97.C97_CoupledSampleMarkov
public import IntegralMTBrauer.C97.C97_SimultaneousWindowCost
public import IntegralMTBrauer.C97.C97_PairedQuotientWindow
public import IntegralMTBrauer.C97.C97_UniformWindowAndCutoffs
public import IntegralMTBrauer.C97.C97_TorusSplitting
public import IntegralMTBrauer.C97.C97_CongruenceClosure
public import IntegralMTBrauer.C97.C97_AdaptedCoordsAndGap
public import IntegralMTBrauer.C97.C97_SmallContainerDescent
public import IntegralMTBrauer.C97.C97_Lemma51SequenceBinding
public import IntegralMTBrauer.C97.C97_WireQuotientConservation
public import IntegralMTBrauer.C97.C97_FiniteWireRealization
public import IntegralMTBrauer.C97.C97_AffineBezout
public import IntegralMTBrauer.C97.C97_WittLiftJordan
public import IntegralMTBrauer.C97.C97_BrauerKummerDescent
public import IntegralMTBrauer.C97.C97_TwistedQuotientBrauer
public import IntegralMTBrauer.C97.C97_ExceptionalPrimeOpenness
public import IntegralMTBrauer.C97.C97_MixedMarkerAndArrows
public import IntegralMTBrauer.C97.C97_ColumnShearCarry
public import IntegralMTBrauer.C97.C97_RowShearAndColdTail
public import IntegralMTBrauer.C97.C97_RowFlagShearAndBinary
public import IntegralMTBrauer.C97.C97_ColumnGraphArrow
public import IntegralMTBrauer.C97.C97_FixedAxisProduct
public import IntegralMTBrauer.C97.C97_MixedExtensionCore
public import IntegralMTBrauer.C97.C97_NestedDefectInterval
public import IntegralMTBrauer.C97.C97_MixedLatticeOps
public import IntegralMTBrauer.C97.C97_MacroFlagTransportBridge
import IntegralMTBrauer.Proofs.P1_RadiusAndMixed
import IntegralMTBrauer.Proofs.P1_TwoPrimeAndEquations
import IntegralMTBrauer.Proofs.P1_LocalIndexAndAssembly
import IntegralMTBrauer.Proofs.P2_TameAction
import IntegralMTBrauer.Proofs.P2_UnitriangularPGroup
import IntegralMTBrauer.Proofs.P2_SemisimpleAndBrauer
import IntegralMTBrauer.Proofs.P2_FrobSplitAndComm
import IntegralMTBrauer.Proofs.P2_CongruenceAndCounting
import IntegralMTBrauer.Proofs.P2_CommutatorJacobian
import Mathlib.LinearAlgebra.Dimension.OrzechProperty

@[expose] public section

namespace IntegralMTBrauer

/-! ## C97 Application Wiring (Pure Proofs Backing the Upgraded `Paper/Statements.lean`)

All interface structures live in `IntegralMTBrauer.Defs.C97Interfaces` (zero proof imports).
This module proves the end-to-end chains from those strengthened interfaces. -/

/-! ### 0. Theorem 4.3 via One-Reading-Per-Stage Selection & Outer-Measure Slack (`v1` Section 4.3) -/

private lemma MixedTransportInputC97.pFail_le_bound (inp : MixedTransportInputC97)
    {m : ℕ} {τ : ℝ} (hk : 1 ≤ inp.kSeq m) (hτ_pos : 0 < τ) (hτ_le : τ ≤ 1) :
    inp.pFail m τ ≤
      inp.C_F τ * (inp.kSeq m) ^ (1 - inp.β_minus) / (τ ^ 2 * inp.δ m) *
        (1 / inp.kSeq m + (1 + Real.log (inp.kSeq m)) / (inp.kSeq m) ^ inp.β_minus) := by
  let _ := inp.instMeas m
  have hRHS_nn :
      0 ≤ inp.C_F τ * (inp.kSeq m) ^ (1 - inp.β_minus) / (τ ^ 2 * inp.δ m) *
        (1 / inp.kSeq m + (1 + Real.log (inp.kSeq m)) / (inp.kSeq m) ^ inp.β_minus) := by
    have hk_pos : 0 < inp.kSeq m := lt_of_lt_of_le zero_lt_one hk
    have hlog_nn : 0 ≤ Real.log (inp.kSeq m) := Real.log_nonneg hk
    have hCF := inp.hC_F τ hτ_pos hτ_le
    have hδ := inp.hδ_pos m
    positivity
  refine ciSup_le (fun n => ?_)
  let _ := inp.instFinPhase m n τ
  let _ := inp.instFinTest m n τ
  have hmk := windowSucc_compl_measure_le (inp.probMeasure m)
    (inp.wPhase m n τ) (inp.hwPhase_nonneg m n τ)
    (inp.disc m n τ) (inp.testEval m n τ) (inp.testTarget m n τ)
    (inp.P_f m n τ) (inp.R_f m n τ)
    (inp.hdisc_nonneg m n τ) (inp.hR_f_pos m n τ)
    (inp.hwPhase_meas m n τ) (inp.hdisc_meas m n τ) (inp.htestEval_meas m n τ)
    hτ_pos (inp.hP_max_ge m n τ) (inp.hP_f_le m n τ) (inp.hSingle_expect m n τ hk hτ_pos hτ_le)
  have hle_enn :
      (inp.probMeasure m) (inp.Succ m n τ)ᶜ ≤
        ENNReal.ofReal (inp.C_F τ * (inp.kSeq m) ^ (1 - inp.β_minus) / (τ ^ 2 * inp.δ m) *
          (1 / inp.kSeq m + (1 + Real.log (inp.kSeq m)) / (inp.kSeq m) ^ inp.β_minus)) :=
    le_trans hmk (ENNReal.ofReal_le_ofReal (inp.hSingle_bound_le m n τ hk hτ_pos hτ_le))
  have hle_real := ENNReal.toReal_mono ENNReal.ofReal_ne_top hle_enn
  rwa [ENNReal.toReal_ofReal hRHS_nn] at hle_real

private lemma MixedTransportInputC97.pFail_eventually_le_half_mul (inp : MixedTransportInputC97)
    {τ a : ℝ} (hτ_pos : 0 < τ) (hτ_le : τ ≤ 1) (ha_pos : 0 < a) :
    ∃ m₀ : ℕ, ∀ m : ℕ, m₀ ≤ m → inp.pFail m τ ≤ a / 2 := by
  have hCF_pos : 0 < inp.C_F τ := inp.hC_F τ hτ_pos hτ_le
  have hCF'_nn : 0 ≤ inp.C_F τ / a := div_nonneg hCF_pos.le ha_pos.le
  obtain ⟨m₁, hm₁⟩ := inp.hkSeq_tendsto 1
  obtain ⟨m₂, hm₂⟩ := two_packet_failure_prob_seq_eventually_le_half
    inp.hβ_gt inp.hε_mass hCF'_nn hτ_pos inp.kSeq inp.δ inp.hkSeq_tendsto inp.hδ_lower
  refine ⟨max m₁ m₂, fun m hm => ?_⟩
  have hk1 : 1 ≤ inp.kSeq m := hm₁ m (le_trans (le_max_left _ _) hm)
  have hbd := inp.pFail_le_bound hk1 hτ_pos hτ_le
  have hscaled := hm₂ m (le_trans (le_max_right _ _) hm)
  have hrew :
      (inp.C_F τ / a * (inp.kSeq m) ^ (1 - inp.β_minus) / (τ ^ 2 * inp.δ m)) *
        (1 / inp.kSeq m + (1 + Real.log (inp.kSeq m)) / (inp.kSeq m) ^ inp.β_minus) =
      (inp.C_F τ * (inp.kSeq m) ^ (1 - inp.β_minus) / (τ ^ 2 * inp.δ m) *
        (1 / inp.kSeq m + (1 + Real.log (inp.kSeq m)) / (inp.kSeq m) ^ inp.β_minus)) / a := by
    ring
  rw [hrew, div_le_iff₀ ha_pos] at hscaled
  linarith

private lemma MixedTransportInputC97.succ_compl_le_pFail (inp : MixedTransportInputC97)
    (m n : ℕ) (τ : ℝ) :
    let _ := inp.instMeas m
    inp.probMeasure m (inp.Succ m n τ)ᶜ ≤ ENNReal.ofReal (inp.pFail m τ) := by
  let _ := inp.instMeas m
  let _ := inp.instProb m
  have hbdd : BddAbove (Set.range (fun k : ℕ => ((inp.probMeasure m) (inp.Succ m k τ)ᶜ).toReal)) := by
    refine ⟨1, ?_⟩
    rintro _ ⟨k, rfl⟩
    have hle : (inp.probMeasure m) (inp.Succ m k τ)ᶜ ≤ 1 := by
      calc
        (inp.probMeasure m) (inp.Succ m k τ)ᶜ ≤ (inp.probMeasure m) Set.univ :=
          MeasureTheory.measure_mono (Set.subset_univ _)
        _ = 1 := MeasureTheory.measure_univ
    have hto : ((inp.probMeasure m) (inp.Succ m k τ)ᶜ).toReal ≤ (1 : ENNReal).toReal :=
      ENNReal.toReal_mono ENNReal.one_ne_top hle
    simpa using hto
  have hle_sup : ((inp.probMeasure m) (inp.Succ m n τ)ᶜ).toReal ≤ inp.pFail m τ :=
    le_ciSup hbdd n
  have hfin : (inp.probMeasure m) (inp.Succ m n τ)ᶜ ≠ ⊤ := MeasureTheory.measure_ne_top _ _
  calc
    (inp.probMeasure m) (inp.Succ m n τ)ᶜ
        = ENNReal.ofReal ((inp.probMeasure m) (inp.Succ m n τ)ᶜ).toReal :=
          (ENNReal.ofReal_toReal hfin).symm
    _ ≤ ENNReal.ofReal (inp.pFail m τ) := ENNReal.ofReal_le_ofReal hle_sup

private lemma card_quot_colDigitTorsionSub {Q L : ℕ} (hQ : 0 < Q) (hL : 0 < L) :
    Nat.card (((MixedSubquotSeq.fullSeq 2 (fun _ => Q * L)).quotSeq
      (fun _ => colDigitTorsionSub Q L) (fun _ => bot_le) (fun _ => le_top)).carrier 0) = Q ^ 2 := by
  have : NeZero Q := ⟨hQ.ne'⟩
  have : NeZero (Q * L) := ⟨(Nat.mul_pos hQ hL).ne'⟩
  let G2 := MixedSubquotSeq.fullSeq 2 (fun _ => Q * L)
  let φ : (Fin 2 → ZMod (Q * L)) →+ (Fin 2 → ZMod Q) :=
    { toFun := fun x i => ZMod.castHom (dvd_mul_right Q L) (ZMod Q) (x i)
      map_zero' := by funext i; exact map_zero _
      map_add' := fun a b => by funext i; exact map_add _ _ _ }
  have hφ_surj : Function.Surjective φ := fun y =>
    ⟨fun i => ((y i).val : ZMod (Q * L)), funext fun i => by
      change ZMod.castHom (dvd_mul_right Q L) (ZMod Q) ((y i).val : ZMod (Q * L)) = y i
      rw [map_natCast, ZMod.natCast_zmod_val]⟩
  have hφ_ker : φ.ker = colDigitTorsionSub Q L := by
    ext x
    simp only [AddMonoidHom.mem_ker, funext_iff, Pi.zero_apply, φ, AddMonoidHom.coe_mk,
      ZeroHom.coe_mk]
    change (∀ i, ZMod.castHom (dvd_mul_right Q L) (ZMod Q) (x i) = 0) ↔ L • x = 0
    rw [funext_iff]
    refine forall_congr' fun i => ?_
    change ZMod.castHom (dvd_mul_right Q L) (ZMod Q) (x i) = 0 ↔ L • x i = 0
    have hcast : ZMod.castHom (dvd_mul_right Q L) (ZMod Q) (x i) = ((x i).val : ZMod Q) := by
      have h1 := ZMod.natCast_zmod_val (x i)
      conv_lhs => rw [← h1]
      exact map_natCast _ _
    rw [hcast, ZMod.natCast_eq_zero_iff]
    have hsmul : L • x i = ((L * (x i).val : ℕ) : ZMod (Q * L)) := by
      rw [nsmul_eq_mul, Nat.cast_mul, ZMod.natCast_zmod_val]
    rw [hsmul, ZMod.natCast_eq_zero_iff, mul_comm L (x i).val]
    exact (Nat.mul_dvd_mul_iff_right hL).symm
  let e1 : ((Fin 2 → ZMod (Q * L)) ⧸ colDigitTorsionSub Q L) ≃+ (Fin 2 → ZMod Q) :=
    (QuotientAddGroup.quotientAddEquivOfEq hφ_ker.symm).trans
      (QuotientAddGroup.quotientKerEquivOfSurjective φ hφ_surj)
  let e2 : ((G2.quotSeq (fun _ => colDigitTorsionSub Q L)
      (fun _ => bot_le) (fun _ => le_top)).carrier 0) ≃
      ((Fin 2 → ZMod (Q * L)) ⧸ colDigitTorsionSub Q L) :=
    Equiv.ofBijective
      (QuotientAddGroup.lift ((colDigitTorsionSub Q L).addSubgroupOf ⊤)
        ((QuotientAddGroup.mk' (colDigitTorsionSub Q L)).comp (AddSubgroup.subtype ⊤))
        (fun _ ha => (QuotientAddGroup.eq_zero_iff _).mpr ha))
      ⟨fun a b hab => by
        induction a using QuotientAddGroup.induction_on with | H u =>
        induction b using QuotientAddGroup.induction_on with | H v =>
        change QuotientAddGroup.mk (s := colDigitTorsionSub Q L) u.1 =
          QuotientAddGroup.mk (s := colDigitTorsionSub Q L) v.1 at hab
        have hmem : -u.1 + v.1 ∈ colDigitTorsionSub Q L := (QuotientAddGroup.eq).mp hab
        exact (QuotientAddGroup.eq).mpr hmem,
       fun y => by
        induction y using QuotientAddGroup.induction_on with | H u =>
        exact ⟨QuotientAddGroup.mk ⟨u, trivial⟩, rfl⟩⟩
  have hcard : Nat.card ((G2.quotSeq (fun _ => colDigitTorsionSub Q L)
      (fun _ => bot_le) (fun _ => le_top)).carrier 0) = Nat.card (Fin 2 → ZMod Q) :=
    Nat.card_congr (e2.trans e1.toEquiv)
  rw [hcard, Nat.card_eq_fintype_card, Fintype.card_fun, ZMod.card, Fintype.card_fin]

private lemma size_le_of_cold_digitTorsion
    {W : WireOrderSystem} {kSeq : ℕ → ℝ} {QSeq LSeq : ℕ → ℕ}
    (real : FiniteWireSeqRealization W kSeq (fun m => QSeq m * LSeq m))
    (hQ_pos : ∀ m, 0 < QSeq m) (hL_pos : ∀ m, 0 < LSeq m)
    {ColSrc : W.Obj}
    (hColSrc : ColSrc = real.realObj (MixedSubquotSeq.fullSeq 2 (fun m => QSeq m * LSeq m)))
    (X : W.State ColSrc) (L_rate : ℝ)
    (hBoxRate : Filter.Tendsto (fun m => 2 * Real.log (QSeq m : ℝ) / Real.log (kSeq m))
      Filter.atTop (nhds L_rate))
    (hcold : W.size (W.restrict
      (W.castHom rfl hColSrc.symm
        (real.realHom
          ((MixedSubquotSeq.fullSeq 2 (fun m => QSeq m * LSeq m)).subIncl
            (fun m => colDigitTorsionSub (QSeq m) (LSeq m))
            (fun _ => bot_le) (fun _ => le_top)))) X) = 0) :
    W.size X ≤ L_rate := by
  subst hColSrc
  let G2 := MixedSubquotSeq.fullSeq 2 (fun m => QSeq m * LSeq m)
  let D_L := fun m => colDigitTorsionSub (QSeq m) (LSeq m)
  let q_D := G2.quotMk D_L (fun _ => bot_le) (fun _ => le_top)
  have hq_surj : W.IsSurj (real.realHom q_D) :=
    real.realHom_surj q_D ⟨0, fun m _ => G2.quotMk_surjective D_L (fun _ => bot_le) (fun _ => le_top) m⟩
  have hcons := W.size_conservation (real.realHom q_D) hq_surj X
  have hker_sz := real_restrict_size_eq_of_eventual_eq_sub real q_D
    ⟨0, fun m _ => G2.quotMk_surjective D_L (fun _ => bot_le) (fun _ => le_top) m⟩
    D_L (fun _ => bot_le) (fun _ => le_top)
    ⟨0, fun m _ => G2.kerSub_quotMk D_L (fun _ => bot_le) (fun _ => le_top) m⟩ X
  have hlogCard : W.logCard (real.realObj (G2.quotSeq D_L (fun _ => bot_le) (fun _ => le_top))) =
      L_rate := by
    apply real.realObj_logCard
    refine hBoxRate.congr fun m => ?_
    have hcard : Nat.card ((G2.quotSeq D_L (fun _ => bot_le) (fun _ => le_top)).carrier m) =
        (QSeq m) ^ 2 := card_quot_colDigitTorsionSub (hQ_pos m) (hL_pos m)
    rw [hcard, Nat.cast_pow, Real.log_pow]
    push_cast; rfl
  have hpf_le : W.size (W.pushforward (real.realHom q_D) X) ≤ L_rate := by
    calc W.size (W.pushforward (real.realHom q_D) X)
        ≤ W.size (W.hot (real.realObj (G2.quotSeq D_L (fun _ => bot_le) (fun _ => le_top)))) :=
          W.size_mono (W.le_hot _)
      _ = W.logCard (real.realObj (G2.quotSeq D_L (fun _ => bot_le) (fun _ => le_top))) :=
          W.size_hot _
      _ = L_rate := hlogCard
  have hcold' : W.size (W.restrict (real.realHom (G2.subIncl D_L (fun _ => bot_le) (fun _ => le_top))) X) = 0 :=
    hcold
  linarith

private lemma castHom_symm_cancel (W : WireOrderSystem) {G H H' : W.Obj}
    (hH : H = H') (f : W.Hom G H') :
    W.castHom rfl hH (W.castHom rfl hH.symm f) = f := by
  subst hH; rfl

private lemma col_product_restrict_eq_cast
    {W : WireOrderSystem} {kSeq : ℕ → ℝ} {NSeq : ℕ → ℕ} {n : ℕ}
    (real : FiniteWireSeqRealization W kSeq NSeq)
    {ColSrc A : W.Obj}
    (hColSrc : ColSrc = real.realObj (MixedSubquotSeq.fullSeq 2 NSeq))
    (hA : A = real.realObj (MixedSubquotSeq.fullSeq (2 * n) NSeq))
    (X : W.State ColSrc) (Y : W.State A)
    (P : W.State (real.realObj (MixedSubquotSeq.fullSeq (2 + 2 * n) NSeq)))
    (hfst : W.Arrow (W.castHom rfl hColSrc.symm (real.realHom (colFstSeqHom' (n := n) (NSeq := NSeq)))) P X)
    (hsnd : W.Arrow (W.castHom rfl hA.symm (real.realHom (colSndSeqHom' (n := n) (NSeq := NSeq)))) P Y)
    (hsize_ge : W.size X + W.size Y ≤ W.size P) :
    W.restrict (real.realHom (colInlSeqHom' (n := n) (NSeq := NSeq))) P = hColSrc ▸ X ∧
    W.Arrow (real.realHom (colFstSeqHom' (n := n) (NSeq := NSeq))) P
      (W.restrict (real.realHom (colInlSeqHom' (n := n) (NSeq := NSeq))) P) ∧
    W.size (W.restrict (real.realHom (colInlSeqHom' (n := n) (NSeq := NSeq))) P) = W.size X := by
  subst hColSrc; subst hA
  have hid := col_product_state_identities real X Y P hfst hsnd hsize_ge
  have hid1 : W.restrict (real.realHom (colInlSeqHom' (n := n) (NSeq := NSeq))) P = X := hid.1
  exact ⟨hid1, by rw [hid1]; exact hfst, by rw [hid1]⟩

private lemma id_comp_castHom_col {W : WireOrderSystem} {kSeq : ℕ → ℝ} {NSeq : ℕ → ℕ} {n : ℕ}
    (real : FiniteWireSeqRealization W kSeq NSeq)
    {A : W.Obj} (hA : A = real.realObj (MixedSubquotSeq.fullSeq (2 * n) NSeq))
    (v : ℕ → Fin n → ℤ) :
    W.compHom (W.idHom A) (W.castHom rfl hA.symm (real.realHom (singleColSeqHom (NSeq := NSeq) v))) =
      W.castHom rfl hA.symm (real.realHom (singleColSeqHom (NSeq := NSeq) v)) := by
  subst hA
  change W.compHom (W.idHom (real.realObj (MixedSubquotSeq.fullSeq (2 * n) NSeq)))
      (real.realHom (singleColSeqHom (NSeq := NSeq) v)) =
    real.realHom (singleColSeqHom (NSeq := NSeq) v)
  rw [← real.realHom_id, ← real.realHom_comp]
  exact real.realHom_eventual_eq _ _ ⟨0, fun _ _ => AddMonoidHom.id_comp _⟩

private lemma arrow_of_cast_colHom {W : WireOrderSystem} {kSeq : ℕ → ℝ} {NSeq : ℕ → ℕ} {n : ℕ}
    (real : FiniteWireSeqRealization W kSeq NSeq)
    {ColSrc A : W.Obj} (hColSrc : ColSrc = real.realObj (MixedSubquotSeq.fullSeq 2 NSeq))
    (hA : A = real.realObj (MixedSubquotSeq.fullSeq (2 * n) NSeq))
    (v : ℕ → Fin n → ℤ) (colHom : W.Hom ColSrc A)
    (hcolHom : W.castHom hColSrc hA colHom = real.realHom (singleColSeqHom (NSeq := NSeq) v))
    (X : W.State ColSrc) (X_mark : W.State (real.realObj (MixedSubquotSeq.fullSeq 2 NSeq)))
    (hX : X_mark = hColSrc ▸ X) (Y : W.State A)
    (harr : W.Arrow (W.castHom rfl hA.symm (real.realHom (singleColSeqHom (NSeq := NSeq) v))) X_mark Y) :
    W.Arrow colHom X Y := by
  subst hColSrc; subst hA
  change colHom = _ at hcolHom
  subst hcolHom; subst hX
  exact harr

/-- **C97 Theorem 4.3(1) — Universal Subpower-Column Quantifier (`v1` line 1311):**
Proves for **EVERY** integral column sequence `v : ℕ → Fin inp.ambDim → ℤ` of subpower norm
`∑ |v m i| ≤ k_m^{o(1)}` (not restricted to `inp.ColIdx`) that BOTH embedded packets receive a wire
arrow along `singleColSeqHom v` from the common weight-`w` marker
`X_mark := W.restrict (colReal.realHom colInlSeqHom') inp.colProdState`, using:
1. Joint finite carry count (`condH_boxProdTwo_shearTwo_le`) + Lemma 4.1 (`shear_box_disp_le_of_lem_4_1`)
   + isometric triangle transfer (`shear_actual_disp_tendsto_zero`) specialized to `-v`;
2. Common-ultrafilter fixed-section grading (`col_arrow_of_ultrafilter_fixed_section_grading_cast`
   in `C97_MixedExtensionCore`: nonexpansive `gradeFst`, `C_fstLen`-Lipschitz `fstLen`, exact
   `U_col`-ultralimit wire size `hfstRep_size_tendsto`, split-product fixing on `actualProd`,
   shear equivariance `hcolRep_shear`, graded-output inclusion `hgradeFst_rep_incl` →
   `W.arrow_restrict_iff`, and pure wire-order descent `restrict_colInl_pushforward_neg_shear` —
   replacing `colBoxRate`, `hcolBoxRate_tendsto`, `hmarker_cold_L`, `colFstGrade`,
   `hcolFstGrade_lip`, `hcolFstGrade_box_cal`, and `hcolFst_late_upper`!);
3. Single-edge mixed-defect order transfer (`col_arrow_of_macro_binary_equiv` in
   `C97_MacroFlagTransportBridge`, using `hY₀_leᵢ` and `hmix_D4` directly without requiring binary
   defect arguments; companion packet-size and two-defect interval-retention theorems
   `thm_4_3_packet_binary_size_eq_c97` and `thm_4_3_two_defect_interval_retention_c97`
   consume `lem_4_2_macro_family_proof` along `U_col` separately)! -/
theorem thm_4_3_1_all_subpower_columns_c97 (inp : MixedTransportInputC97)
    (σ₁ : ∀ m, inp.Packet₁ m) (σ₂ : ∀ m, inp.Packet₂ m)
    (v : ℕ → Fin inp.ambDim → ℤ)
    (hv : ∀ δ : ℝ, 0 < δ → ∃ m₀ : ℕ, ∀ m : ℕ, m₀ ≤ m →
      (∑ i : Fin inp.ambDim, (v m i).natAbs : ℝ) ≤ (inp.kSeq m) ^ δ) :
    let X_mark : inp.W.State (inp.colReal.realObj
        (MixedSubquotSeq.fullSeq 2 (fun m => inp.Q_box m * inp.L_box m))) :=
      inp.W.restrict
        (inp.colReal.realHom (colInlSeqHom' (n := inp.ambDim)
          (NSeq := fun m => inp.Q_box m * inp.L_box m)))
        inp.colProdState
    let colHom_v : inp.W.Hom
        (inp.colReal.realObj (MixedSubquotSeq.fullSeq 2 (fun m => inp.Q_box m * inp.L_box m)))
        inp.A :=
      inp.W.castHom rfl inp.hA_colReal.symm
        (inp.colReal.realHom (singleColSeqHom (NSeq := fun m => inp.Q_box m * inp.L_box m) v))
    inp.W.Arrow colHom_v X_mark (inp.limState₁ σ₁) ∧
    inp.W.Arrow colHom_v X_mark (inp.limState₂ σ₂) := by
  intro X_mark colHom_v
  let c₀ : inp.ColIdx := Classical.choice inp.hColIdx_nonempty
  -- Step 1: Specialize `hBoxShear_busemann` to `-v` and bound box-shear displacement
  have hbox_neg_shear :
      ∃ m₀ : ℕ, ∀ m : ℕ, m₀ ≤ m → 1 < inp.kSeq m →
        inp.prodDist m (inp.prodShear m (-(v m)) (inp.boxProdState m))
            (inp.boxProdState m) ≤
          2 * inp.C_read_col *
            Real.sqrt (2 * Real.log (1 + (∑ i : Fin inp.ambDim, ((-v) m i).natAbs : ℝ)) /
              Real.log (inp.kSeq m)) := by
    refine ⟨0, fun m _ hk1 => ?_⟩
    rcases inp.hBoxShear_busemann m hk1 (-(v m)) with
      ⟨inp₁, inp₂, ht₁, ht₂, hLP₁, hLP₂, hLQ₁, hLQ₂, htri⟩
    exact shear_box_disp_le_of_lem_4_1 (inp.hL_box_pos m) (inp.hQ_box_pos m)
      (-(v m)) inp.hC_read_col hk1 inp₁ inp₂ ht₁ ht₂ hLP₁ hLP₂ hLQ₁ hLQ₂ htri
  -- Step 2: Prove product step distance `prodDist m (actualProd m) (boxProdState m) → 0`
  have hstep_zero : ∀ ε : ℝ, 0 < ε → ∃ m₀ : ℕ, ∀ m : ℕ, m₀ ≤ m →
      inp.prodDist m (inp.actualProd m) (inp.boxProdState m) ≤ ε := by
    intro ε hε
    rcases inp.hprodStep_bound with ⟨m₀, hm₀⟩
    rcases inp.hprodShiftSeq_tendsto (ε / 2) (by linarith) with ⟨m₁, hm₁⟩
    let R_log : ℝ := ((2 * (inp.prodStepUnnormErr + 1) / ε) ^ 2) + 1
    rcases inp.hkSeq_tendsto (Real.exp R_log) with ⟨m₂, hm₂⟩
    refine ⟨max m₀ (max m₁ m₂), fun m hm => ?_⟩
    have hm_0 : m₀ ≤ m := le_trans (le_max_left _ _) hm
    have hm_1 : m₁ ≤ m := le_trans (le_max_left _ _) (le_trans (le_max_right _ _) hm)
    have hm_2 : m₂ ≤ m := le_trans (le_max_right _ _) (le_trans (le_max_right _ _) hm)
    have hk_ge : Real.exp R_log ≤ inp.kSeq m := hm₂ m hm_2
    have hR_pos : 0 < R_log := by positivity
    have hk1 : 1 < inp.kSeq m := lt_of_lt_of_le (Real.one_lt_exp_iff.mpr hR_pos) hk_ge
    have hlog_ge : R_log ≤ Real.log (inp.kSeq m) := by
      have := Real.log_le_log (Real.exp_pos R_log) hk_ge
      rwa [Real.log_exp] at this
    have hsq_pos : 0 < 2 * (inp.prodStepUnnormErr + 1) / ε := by
      have := inp.hprodStepUnnormErr_nonneg
      positivity
    have hsqrt_gt : 2 * (inp.prodStepUnnormErr + 1) / ε < Real.sqrt (Real.log (inp.kSeq m)) := by
      rw [← Real.sqrt_sq hsq_pos.le]
      exact Real.sqrt_lt_sqrt (sq_nonneg _) (by dsimp [R_log] at hlog_ge; linarith)
    have hden_pos : 0 < Real.sqrt (Real.log (inp.kSeq m)) := lt_trans hsq_pos hsqrt_gt
    have hle_half : inp.prodStepUnnormErr / Real.sqrt (Real.log (inp.kSeq m)) ≤ ε / 2 := by
      rw [div_le_iff₀ hden_pos]
      have h1 := (div_lt_iff₀ hε).mp hsqrt_gt
      linarith
    linarith [hm₀ m hm_0 hk1, hm₁ m hm_1]
  -- Step 3: Common-ultrafilter fixed-section grading + product conservation + vanishing `-v` shear
  have hprod_id := col_product_restrict_eq_cast inp.colReal (inp.hColSrc_real c₀) inp.hA_colReal
    (inp.markerState c₀) (inp.ρ_mix inp.Y₀_full) inp.colProdState
    (inp.hcolProd_fst c₀) inp.hcolProd_snd (inp.hcolProd_size_ge c₀)
  have hvanish_neg_shear : ∀ ε : ℝ, 0 < ε → ∃ m₀ : ℕ, ∀ m : ℕ, m₀ ≤ m →
      inp.prodDist m (inp.prodShear m (-(v m)) (inp.actualProd m))
        (inp.actualProd m) ≤ ε :=
    shear_actual_disp_tendsto_zero inp.prodDist inp.hprodDist_symm inp.hprodDist_tri
      (fun m => inp.prodShear m (-(v m)))
      (fun m => inp.hprodShear_isom m (-(v m)))
      inp.actualProd inp.boxProdState inp.hC_read_col inp.hkSeq_tendsto
      (subpower_neg_colVec hv) hstep_zero hbox_neg_shear
  have hcolHom_v_real :
      inp.W.castHom rfl inp.hA_colReal colHom_v =
        inp.colReal.realHom (singleColSeqHom (NSeq := fun m => inp.Q_box m * inp.L_box m) v) := by
    dsimp only [colHom_v]
    exact castHom_symm_cancel inp.W inp.hA_colReal _
  have harrow_Y₀ : inp.W.Arrow colHom_v X_mark (inp.ρ_mix inp.Y₀_full) :=
    col_arrow_of_ultrafilter_fixed_section_grading_cast inp.colReal v
      colHom_v rfl inp.hA_colReal hcolHom_v_real
      X_mark (inp.ρ_mix inp.Y₀_full) inp.colProdState
      hprod_id.2.1 inp.hcolProd_snd
      (by rw [hprod_id.2.2]; exact inp.hcolProd_size_ge c₀)
      inp.U_col inp.hU_col_atTop
      inp.prodDist inp.prodShear inp.fstDist inp.fstLen
      inp.hC_fstLen inp.hfstLen_lip inp.gradeFst inp.hgradeFst_nonexp
      inp.colRep inp.fstRep inp.actualProd
      inp.hcolRep_actualProd inp.hcolRep_shear
      inp.hfstRep_size_tendsto inp.hgradeFst_actualProd_rep inp.hgradeFst_rep_incl
      hvanish_neg_shear
  -- Step 4: Single-edge mixed-defect order (`hmix_D4` + `hW_le_of_mixDef_zero`) → BOTH column arrows!
  have harrows := col_arrow_of_macro_binary_equiv
    inp.ρ_mix inp.fullDef inp.mixDef inp.hmixDef_nonneg inp.hmix_D4 inp.hW_le_of_mixDef_zero
    colHom_v X_mark inp.Y₀_full (inp.fullState₁ σ₁) (inp.fullState₂ σ₂)
    (inp.hY₀_le₁ σ₁) (inp.hY₀_le₂ σ₂)
    harrow_Y₀ (id_comp_castHom_col inp.colReal inp.hA_colReal v)
  rw [inp.hρ_mix_lim₁ σ₁, inp.hρ_mix_lim₂ σ₂] at harrows
  exact harrows

/-- **C97 Theorem 4.3 — Four-Edge Packet Binary Size Equality & Interior Retention
(`C97_MacroFlagTransportBridge`):**
Directly invokes `lem_4_2_macro_family_proof inp.padMacro` on the represented endpoints and packet
states (`flagMin`, `fullState₁ σ₁`, `fullState₂ σ₂`, `flagMax`), lifts both normalized binary
defects along `inp.U_col`, and derives exact nested-vs-direct binary size equality
`binSize (ρ_bin (fullStateᵢ σᵢ)) = binSize (π_bin (ρ_mix (fullStateᵢ σᵢ)))` and exact zero-loss
binary/mixed interior increments (with ZERO `mixProjDef`/`binProjDef` fields!). -/
theorem thm_4_3_packet_binary_size_eq_c97 (inp : MixedTransportInputC97)
    (σ₁ : ∀ m, inp.Packet₁ m) (σ₂ : ∀ m, inp.Packet₂ m) (r : inp.RowIdx) :
    (inp.binSize (inp.ρ_bin (inp.fullState₁ σ₁)) =
        inp.binSize (inp.π_bin (inp.ρ_mix (inp.fullState₁ σ₁))) ∧
      (inp.binSize (inp.π_bin (inp.ρ_mix (inp.fullState₁ σ₁))) -
          inp.binSize (inp.π_bin (inp.ρ_mix inp.Y₀_full)) =
          inp.fullSize (inp.fullState₁ σ₁) - inp.fullSize inp.Y₀_full ∧
        inp.W.size (inp.ρ_mix (inp.fullState₁ σ₁)) - inp.W.size (inp.ρ_mix inp.Y₀_full) =
          inp.fullSize (inp.fullState₁ σ₁) - inp.fullSize inp.Y₀_full ∧
        inp.W.le (inp.ρ_mix inp.Y₀_full) (inp.ρ_mix (inp.fullState₁ σ₁))) ∧
      (inp.binSize (inp.π_bin (inp.ρ_mix (inp.Y_h_full r))) -
          inp.binSize (inp.π_bin (inp.ρ_mix (inp.fullState₁ σ₁))) =
          inp.fullSize (inp.Y_h_full r) - inp.fullSize (inp.fullState₁ σ₁) ∧
        inp.W.size (inp.ρ_mix (inp.Y_h_full r)) - inp.W.size (inp.ρ_mix (inp.fullState₁ σ₁)) =
          inp.fullSize (inp.Y_h_full r) - inp.fullSize (inp.fullState₁ σ₁) ∧
        inp.W.le (inp.ρ_mix (inp.fullState₁ σ₁)) (inp.ρ_mix (inp.Y_h_full r)))) ∧
    (inp.binSize (inp.ρ_bin (inp.fullState₂ σ₂)) =
        inp.binSize (inp.π_bin (inp.ρ_mix (inp.fullState₂ σ₂))) ∧
      (inp.binSize (inp.π_bin (inp.ρ_mix (inp.fullState₂ σ₂))) -
          inp.binSize (inp.π_bin (inp.ρ_mix inp.Y₀_full)) =
          inp.fullSize (inp.fullState₂ σ₂) - inp.fullSize inp.Y₀_full ∧
        inp.W.size (inp.ρ_mix (inp.fullState₂ σ₂)) - inp.W.size (inp.ρ_mix inp.Y₀_full) =
          inp.fullSize (inp.fullState₂ σ₂) - inp.fullSize inp.Y₀_full ∧
        inp.W.le (inp.ρ_mix inp.Y₀_full) (inp.ρ_mix (inp.fullState₂ σ₂))) ∧
      (inp.binSize (inp.π_bin (inp.ρ_mix (inp.Y_h_full r))) -
          inp.binSize (inp.π_bin (inp.ρ_mix (inp.fullState₂ σ₂))) =
          inp.fullSize (inp.Y_h_full r) - inp.fullSize (inp.fullState₂ σ₂) ∧
        inp.W.size (inp.ρ_mix (inp.Y_h_full r)) - inp.W.size (inp.ρ_mix (inp.fullState₂ σ₂)) =
          inp.fullSize (inp.Y_h_full r) - inp.fullSize (inp.fullState₂ σ₂) ∧
        inp.W.le (inp.ρ_mix (inp.fullState₂ σ₂)) (inp.ρ_mix (inp.Y_h_full r)))) :=
  ⟨four_edge_packet_chain_of_macro_binary_equiv
      inp.fullSize inp.ρ_mix inp.π_bin inp.ρ_bin inp.binSize
      inp.fullDef inp.mixDef inp.binDef
      inp.hmixDef_nonneg inp.hbinDef_nonneg
      inp.hfull_len_diff inp.hmix_len_diff inp.hbin_len_diff
      inp.hmix_D4 inp.hbin_D4
      inp.hW_le_of_mixDef_zero inp.flagMin inp.Y₀_full (inp.fullState₁ σ₁) (inp.Y_h_full r) inp.flagMax
      inp.hdir_bin_endpoint_res
      (macro_binary_equiv_of_padMacro_rep inp inp.flagMin inp.hflagMin_rep)
      (macro_binary_equiv_of_padMacro_rep inp (inp.fullState₁ σ₁) (inp.hfullState₁_rep σ₁))
      (macro_binary_equiv_of_padMacro_rep inp inp.flagMax inp.hflagMax_rep)
      inp.hY₀_min (inp.hY₀_le₁ σ₁) (inp.hfullState₁_le_Yh σ₁ r) (inp.hYh_max r),
   four_edge_packet_chain_of_macro_binary_equiv
      inp.fullSize inp.ρ_mix inp.π_bin inp.ρ_bin inp.binSize
      inp.fullDef inp.mixDef inp.binDef
      inp.hmixDef_nonneg inp.hbinDef_nonneg
      inp.hfull_len_diff inp.hmix_len_diff inp.hbin_len_diff
      inp.hmix_D4 inp.hbin_D4
      inp.hW_le_of_mixDef_zero inp.flagMin inp.Y₀_full (inp.fullState₂ σ₂) (inp.Y_h_full r) inp.flagMax
      inp.hdir_bin_endpoint_res
      (macro_binary_equiv_of_padMacro_rep inp inp.flagMin inp.hflagMin_rep)
      (macro_binary_equiv_of_padMacro_rep inp (inp.fullState₂ σ₂) (inp.hfullState₂_rep σ₂))
      (macro_binary_equiv_of_padMacro_rep inp inp.flagMax inp.hflagMax_rep)
      inp.hY₀_min (inp.hY₀_le₂ σ₂) (inp.hfullState₂_le_Yh σ₂ r) (inp.hYh_max r)⟩

/-- **C97 Theorem 4.3 — Derived Two-Defect Flag-Interval Full-Length Retention
(`C97_MacroFlagTransportBridge`):**
Invokes `lem_4_2_macro_family_proof inp.padMacro` at `flagMin` and `flagMax` via `inp.U_col` and
derives zero-loss binary/mixed length retention across EVERY sub-interval
`[U, V] ⊆ [flagMin, flagMax]` (with ZERO `mixProjDef`/`binProjDef` fields!). -/
theorem thm_4_3_two_defect_interval_retention_c97 (inp : MixedTransportInputC97) :
    ∀ U V : inp.FullState,
      inp.fullDef U inp.flagMin = 0 → inp.fullDef V U = 0 → inp.fullDef inp.flagMax V = 0 →
      inp.binSize (inp.π_bin (inp.ρ_mix V)) - inp.binSize (inp.π_bin (inp.ρ_mix U)) =
        inp.fullSize V - inp.fullSize U ∧
      inp.W.size (inp.ρ_mix V) - inp.W.size (inp.ρ_mix U) =
        inp.fullSize V - inp.fullSize U ∧
      inp.W.le (inp.ρ_mix U) (inp.ρ_mix V) :=
  fun U V hU hV hmax =>
    interval_retention_of_macro_binary_equiv
      inp.fullSize inp.ρ_mix inp.π_bin inp.ρ_bin inp.binSize
      inp.fullDef inp.mixDef inp.binDef
      inp.hmixDef_nonneg inp.hbinDef_nonneg
      inp.hfull_len_diff inp.hmix_len_diff inp.hbin_len_diff
      inp.hmix_D4 inp.hbin_D4
      inp.hW_le_of_mixDef_zero
      inp.flagMin inp.flagMax
      inp.hdir_bin_endpoint_res
      (macro_binary_equiv_of_padMacro_rep inp inp.flagMin inp.hflagMin_rep)
      (macro_binary_equiv_of_padMacro_rep inp inp.flagMax inp.hflagMax_rep)
      U V hU hV hmax

/-- **C97 Theorem 4.3(1) — Quantitative All-Integral-Shear Stability Bound:**
Because `hcolRep_shear`, `hgradeFst_rep_incl`, and `hBoxShear_busemann` hold uniformly for **EVERY**
integral shear `v : ℕ → Fin inp.ambDim → ℤ` with fixed `C_fstLen` and `C_read_col`, the
common-ultrafilter fixed-section grading calculus implies the quantitative stability inequality
  `W.size X_mark - W.size (W.restrict (colGraphIncl v) colProdState) ≤ 2 * C_fstLen * C_read_col * √(2 * α)`
for EVERY integral column sequence `v` with growth exponent `limsup log(1 + ∑ |v m i|) / log(k_m) ≤ α`
(an extra conditional consequence reaching small positive exponents `α > 0`, strictly stronger than
all subpower column comparisons combined, with ZERO `colBoxRate` or `hcolFstGrade_box_cal` needed). -/
theorem thm_4_3_1_quantitative_shear_stability_c97 (inp : MixedTransportInputC97)
    (v : ℕ → Fin inp.ambDim → ℤ) (α : ℝ) (hα : 0 ≤ α)
    (hv_exp : ∀ η : ℝ, 0 < η → ∃ m₀ : ℕ, ∀ m : ℕ, m₀ ≤ m → 1 < inp.kSeq m →
      Real.log (1 + (∑ i : Fin inp.ambDim, (v m i).natAbs : ℝ)) / Real.log (inp.kSeq m) ≤ α + η) :
    inp.W.size (inp.W.restrict
        (inp.colReal.realHom (colInlSeqHom' (n := inp.ambDim)
          (NSeq := fun m => inp.Q_box m * inp.L_box m)))
        inp.colProdState) -
      inp.W.size (inp.W.restrict
        (inp.colReal.realHom (colGraphInclSeqHom' (NSeq := fun m => inp.Q_box m * inp.L_box m) v))
        inp.colProdState) ≤
      2 * inp.C_fstLen * inp.C_read_col * Real.sqrt (2 * α) := by
  have hstep_zero : ∀ ε : ℝ, 0 < ε → ∃ m₀ : ℕ, ∀ m : ℕ, m₀ ≤ m →
      inp.prodDist m (inp.actualProd m) (inp.boxProdState m) ≤ ε := by
    intro ε hε
    rcases inp.hprodStep_bound with ⟨m₀, hm₀⟩
    rcases inp.hprodShiftSeq_tendsto (ε / 2) (by linarith) with ⟨m₁, hm₁⟩
    let R_log : ℝ := ((2 * (inp.prodStepUnnormErr + 1) / ε) ^ 2) + 1
    rcases inp.hkSeq_tendsto (Real.exp R_log) with ⟨m₂, hm₂⟩
    refine ⟨max m₀ (max m₁ m₂), fun m hm => ?_⟩
    have hm_0 : m₀ ≤ m := le_trans (le_max_left _ _) hm
    have hm_1 : m₁ ≤ m := le_trans (le_max_left _ _) (le_trans (le_max_right _ _) hm)
    have hm_2 : m₂ ≤ m := le_trans (le_max_right _ _) (le_trans (le_max_right _ _) hm)
    have hk_ge : Real.exp R_log ≤ inp.kSeq m := hm₂ m hm_2
    have hR_pos : 0 < R_log := by positivity
    have hk1 : 1 < inp.kSeq m := lt_of_lt_of_le (Real.one_lt_exp_iff.mpr hR_pos) hk_ge
    have hlog_ge : R_log ≤ Real.log (inp.kSeq m) := by
      have := Real.log_le_log (Real.exp_pos R_log) hk_ge
      rwa [Real.log_exp] at this
    have hsq_pos : 0 < 2 * (inp.prodStepUnnormErr + 1) / ε := by
      have := inp.hprodStepUnnormErr_nonneg
      positivity
    have hsqrt_gt : 2 * (inp.prodStepUnnormErr + 1) / ε < Real.sqrt (Real.log (inp.kSeq m)) := by
      rw [← Real.sqrt_sq hsq_pos.le]
      exact Real.sqrt_lt_sqrt (sq_nonneg _) (by dsimp [R_log] at hlog_ge; linarith)
    have hden_pos : 0 < Real.sqrt (Real.log (inp.kSeq m)) := lt_trans hsq_pos hsqrt_gt
    have hle_half : inp.prodStepUnnormErr / Real.sqrt (Real.log (inp.kSeq m)) ≤ ε / 2 := by
      rw [div_le_iff₀ hden_pos]
      have h1 := (div_lt_iff₀ hε).mp hsqrt_gt
      linarith
    linarith [hm₀ m hm_0 hk1, hm₁ m hm_1]
  have hB_nn : 0 ≤ 2 * inp.C_read_col * Real.sqrt (2 * α) := by
    have := inp.hC_read_col; positivity
  have hdisp_limsup : ∀ η : ℝ, 0 < η → ∃ m₀ : ℕ, ∀ m : ℕ, m₀ ≤ m →
      inp.prodDist m (inp.prodShear m (-(v m)) (inp.actualProd m)) (inp.actualProd m) ≤
        2 * inp.C_read_col * Real.sqrt (2 * α) + η := by
    intro η hη
    let K_r : ℝ := 2 * inp.C_read_col + 1
    have hKr_pos : 0 < K_r := by have := inp.hC_read_col; positivity
    let δ_sq : ℝ := η / (2 * K_r)
    have hδsq_pos : 0 < δ_sq := by positivity
    let ζ : ℝ := δ_sq ^ 2 / 2
    have hζ_pos : 0 < ζ := by positivity
    have hsqrt_inc : Real.sqrt (2 * (α + ζ)) ≤ Real.sqrt (2 * α) + δ_sq := by
      have hnn : 0 ≤ Real.sqrt (2 * α) + δ_sq := by positivity
      rw [Real.sqrt_le_left hnn]
      have hsq : Real.sqrt (2 * α) ^ 2 = 2 * α := Real.sq_sqrt (by linarith)
      nlinarith [Real.sqrt_nonneg (2 * α), hsq, show 2 * ζ = δ_sq ^ 2 by dsimp [ζ]; ring]
    rcases inp.hkSeq_tendsto 2 with ⟨m₁, hm₁⟩
    rcases hstep_zero (η / 4) (by linarith) with ⟨m₂, hm₂⟩
    rcases hv_exp ζ hζ_pos with ⟨m₃, hm₃⟩
    refine ⟨max m₁ (max m₂ m₃), fun m hm => ?_⟩
    have hm1 : m₁ ≤ m := le_trans (le_max_left _ _) hm
    have hm2 : m₂ ≤ m := le_trans (le_max_left _ _) (le_trans (le_max_right _ _) hm)
    have hm3 : m₃ ≤ m := le_trans (le_max_right _ _) (le_trans (le_max_right _ _) hm)
    have hk1 : 1 < inp.kSeq m := lt_of_lt_of_le one_lt_two (hm₁ m hm1)
    have hbox_disp :
        inp.prodDist m (inp.prodShear m (-(v m)) (inp.boxProdState m)) (inp.boxProdState m) ≤
          2 * inp.C_read_col * Real.sqrt (2 * (α + ζ)) := by
      rcases inp.hBoxShear_busemann m hk1 (-(v m)) with
        ⟨inp₁, inp₂, ht₁, ht₂, hLP₁, hLP₂, hLQ₁, hLQ₂, htri⟩
      have h1 := shear_box_disp_le_of_lem_4_1 (inp.hL_box_pos m) (inp.hQ_box_pos m)
        (-(v m)) inp.hC_read_col hk1 inp₁ inp₂ ht₁ ht₂ hLP₁ hLP₂ hLQ₁ hLQ₂ htri
      have hsum_eq : (∑ i : Fin inp.ambDim, ((-(v m)) i).natAbs : ℝ) =
          (∑ i : Fin inp.ambDim, (v m i).natAbs : ℝ) :=
        Finset.sum_congr rfl fun i _ => by simp
      rw [hsum_eq] at h1
      have hrad : 2 * Real.log (1 + (∑ i : Fin inp.ambDim, (v m i).natAbs : ℝ)) / Real.log (inp.kSeq m) ≤
          2 * (α + ζ) := by
        have hexp := hm₃ m hm3 hk1
        have : 2 * Real.log (1 + (∑ i : Fin inp.ambDim, (v m i).natAbs : ℝ)) / Real.log (inp.kSeq m) =
            2 * (Real.log (1 + (∑ i : Fin inp.ambDim, (v m i).natAbs : ℝ)) / Real.log (inp.kSeq m)) := by
          ring
        linarith
      exact h1.trans (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hrad) (by linarith [inp.hC_read_col]))
    have htri1 := inp.hprodDist_tri m
      (inp.prodShear m (-(v m)) (inp.actualProd m))
      (inp.prodShear m (-(v m)) (inp.boxProdState m))
      (inp.actualProd m)
    have htri2 := inp.hprodDist_tri m
      (inp.prodShear m (-(v m)) (inp.boxProdState m))
      (inp.boxProdState m)
      (inp.actualProd m)
    rw [inp.hprodShear_isom] at htri1
    rw [inp.hprodDist_symm m (inp.boxProdState m) (inp.actualProd m)] at htri2
    have hmul_inc : 2 * inp.C_read_col * Real.sqrt (2 * (α + ζ)) ≤
        2 * inp.C_read_col * Real.sqrt (2 * α) + η / 2 := by
      have h1 : 2 * inp.C_read_col * Real.sqrt (2 * (α + ζ)) ≤
          2 * inp.C_read_col * (Real.sqrt (2 * α) + δ_sq) :=
        mul_le_mul_of_nonneg_left hsqrt_inc (by linarith [inp.hC_read_col])
      have h2 : 2 * inp.C_read_col * δ_sq ≤ K_r * δ_sq :=
        mul_le_mul_of_nonneg_right (by dsimp [K_r]; linarith) hδsq_pos.le
      have h3 : K_r * δ_sq = η / 2 := by dsimp [δ_sq]; field_simp [hKr_pos.ne']
      linarith
    linarith [htri1, htri2, hm₂ m hm2, hbox_disp, hmul_inc]
  have hstab := quantitative_shear_stability_of_ultrafilter_grading inp.colReal v inp.colProdState
    inp.U_col inp.hU_col_atTop inp.prodDist inp.prodShear inp.fstDist inp.fstLen
    inp.hC_fstLen inp.hfstLen_lip inp.gradeFst inp.hgradeFst_nonexp
    inp.colRep inp.fstRep inp.actualProd inp.hcolRep_actualProd inp.hcolRep_shear
    inp.hfstRep_size_tendsto inp.hgradeFst_actualProd_rep inp.hgradeFst_rep_incl
    hB_nn hdisp_limsup
  have hmul_eq : inp.C_fstLen * (2 * inp.C_read_col * Real.sqrt (2 * α)) =
      2 * inp.C_fstLen * inp.C_read_col * Real.sqrt (2 * α) := by ring
  exact hstab.trans_eq hmul_eq

/-- **C97 Theorem 4.3(1):**
Immediate corollary of the universal subpower-column theorem `thm_4_3_1_all_subpower_columns_c97`
specialized to `v = inp.colVec c`, together with `markerStepDist c = 0` via
`lim_dist_eq_zero_of_cluster_seq_bound`! -/
theorem thm_4_3_1_c97 (inp : MixedTransportInputC97)
    (σ₁ : ∀ m, inp.Packet₁ m) (σ₂ : ∀ m, inp.Packet₂ m) :
    ∀ c : inp.ColIdx,
      inp.W.Arrow (inp.colHom c) (inp.markerState c) (inp.limState₁ σ₁) ∧
      inp.W.Arrow (inp.colHom c) (inp.markerState c) (inp.limState₂ σ₂) ∧
      inp.markerStepDist c = 0 := by
  intro c
  have hall := thm_4_3_1_all_subpower_columns_c97 inp σ₁ σ₂ (inp.colVec c) (inp.hcolVec_subpower c)
  have hprod_c := col_product_restrict_eq_cast inp.colReal (inp.hColSrc_real c) inp.hA_colReal
    (inp.markerState c) (inp.ρ_mix inp.Y₀_full) inp.colProdState
    (inp.hcolProd_fst c) inp.hcolProd_snd (inp.hcolProd_size_ge c)
  refine ⟨arrow_of_cast_colHom inp.colReal (inp.hColSrc_real c) inp.hA_colReal
      (inp.colVec c) (inp.colHom c) (inp.hcolHom_real c)
      (inp.markerState c) _ hprod_c.1 (inp.limState₁ σ₁) hall.1,
    arrow_of_cast_colHom inp.colReal (inp.hColSrc_real c) inp.hA_colReal
      (inp.colVec c) (inp.colHom c) (inp.hcolHom_real c)
      (inp.markerState c) _ hprod_c.1 (inp.limState₂ σ₂) hall.2, ?_⟩
  have hdist_nn : 0 ≤ inp.markerStepDist c := by
    by_contra hlt
    push Not at hlt
    rcases inp.hmarkerSeqDist_cluster c (-inp.markerStepDist c / 2) 0 (by linarith) with
      ⟨m, _, hm⟩
    have hseq_nn : 0 ≤ inp.markerSeqDist c m := inp.hmarkerSeqDist_nonneg c m
    have hle := (abs_le.mp hm).2
    linarith
  exact lim_dist_eq_zero_of_cluster_seq_bound
    hdist_nn (inp.hmarkerUnnormErr_nonneg c)
    inp.hkSeq_tendsto (inp.hmarkerShiftSeq_tendsto c)
    (inp.hmarkerSeqDist_cluster c) (inp.hmarkerSeqDist_bound c)

private lemma castHom_row_graph_eq {W : WireOrderSystem} {kSeq : ℕ → ℝ} {NSeq : ℕ → ℕ} {n : ℕ}
    (real : FiniteWireSeqRealization W kSeq NSeq)
    (rSeq : ℕ → Fin n → ℤ)
    {A RowTgt : W.Obj} (rowHom : W.Hom A RowTgt)
    (hA : A = real.realObj (MixedSubquotSeq.fullSeq (2 * n) NSeq))
    (hRowTgt : RowTgt = real.realObj (MixedSubquotSeq.fullSeq 2 NSeq))
    (hrowHom : W.castHom hA hRowTgt rowHom = real.realHom (rowVecSeqHom (NSeq := NSeq) rSeq)) :
    W.compHom (W.castHom rfl hRowTgt.symm (real.realHom (rowProjSeqHom (n := n) (NSeq := NSeq))))
      (W.compHom (real.realHom (rowShearSeqHom (NSeq := NSeq) rSeq))
        (W.castHom hA.symm rfl (real.realHom (rowInlSeqHom (n := n) (NSeq := NSeq))))) = rowHom := by
  subst hA; subst hRowTgt
  change W.compHom (real.realHom _) (W.compHom (real.realHom _) (real.realHom _)) = rowHom
  change rowHom = real.realHom (rowVecSeqHom (NSeq := NSeq) rSeq) at hrowHom
  rw [← real.realHom_comp, ← real.realHom_comp, hrowHom]
  exact real.realHom_eventual_eq _ _ ⟨0, fun m _ =>
    rowProjSeqHom_comp_rowShearSeqHom_comp_rowInlSeqHom rSeq m⟩

private lemma castHom_comp_id_real {W : WireOrderSystem} {kSeq : ℕ → ℝ} {NSeq : ℕ → ℕ}
    (real : FiniteWireSeqRealization W kSeq NSeq)
    {G H : MixedSubquotSeq NSeq} {A B : W.Obj}
    (hA : A = real.realObj G) (hB : B = real.realObj H)
    (f : ∀ m, G.carrier m →+ H.carrier m) :
    W.compHom (W.castHom hA.symm hB.symm (real.realHom f)) (W.idHom A) =
      W.castHom hA.symm hB.symm (real.realHom f) := by
  subst hA; subst hB
  change W.compHom (real.realHom f) (W.idHom (real.realObj G)) = real.realHom f
  rw [← real.realHom_id, ← real.realHom_comp]
  exact real.realHom_eventual_eq _ _ ⟨0, fun _ _ => AddMonoidHom.comp_id _⟩

private lemma castHom_symm_eq_of_castHom_eq {W : WireOrderSystem} {A B A' B' : W.Obj}
    (hA : A = A') (hB : B = B') {f : W.Hom A B} {g : W.Hom A' B'}
    (h : W.castHom hA hB f = g) :
    W.castHom hA.symm hB.symm g = f := by
  subst hA; subst hB; exact h.symm

/-- **C97 Theorem 4.3(2) — Universal Subpower-Row Quantifier (`v1` line 1317):**
For any row target `r : inp.RowIdx` and **EVERY** integral row sequence `v : ℕ → Fin inp.ambDim → ℤ`
of subpower norm `∑ |v m i| ≤ k_m^{o(1)}` (not restricted to `inp.rowVec r`), derives BOTH row arrows
along `rowVecSeqHom v` AND `W.restrict (lowIncl r) (rowState r) = W.cold (LowSub r)` from
product-state marginals + weight-shift conjugation + general M §9.2a tempered invariance +
convergent-cut-only M Thm 5.2(1)/(5.3)! -/
theorem thm_4_3_2_all_subpower_rows_c97 (inp : MixedTransportInputC97)
    (σ₁ : ∀ m, inp.Packet₁ m) (σ₂ : ∀ m, inp.Packet₂ m)
    (r : inp.RowIdx) (v : ℕ → Fin inp.ambDim → ℤ)
    (hv : ∀ δ : ℝ, 0 < δ → ∃ m₀ : ℕ, ∀ m : ℕ, m₀ ≤ m →
      (∑ i : Fin inp.ambDim, (v m i).natAbs : ℝ) ≤ (inp.kSeq m) ^ δ) :
    let rowHom_v : inp.W.Hom inp.A (inp.RowTgt r) :=
      inp.W.castHom (inp.hA_rowReal r).symm (inp.hRowTgt_real r).symm
        ((inp.rowReal r).realHom (rowVecSeqHom v))
    inp.W.Arrow rowHom_v (inp.limState₁ σ₁) (inp.rowState r) ∧
    inp.W.Arrow rowHom_v (inp.limState₂ σ₂) (inp.rowState r) ∧
    inp.W.restrict (inp.lowIncl r) (inp.rowState r) = inp.W.cold (inp.LowSub r) := by
  intro rowHom_v
  have hprod_arrows := rowInl_and_rowProj_arrows_of_product_state_cast
    (inp.rowReal r) (inp.hA_rowReal r) (inp.hRowTgt_real r)
    (inp.ρ_mix (inp.Y_h_full r)) (inp.rowState r) (inp.rowSumState r)
    (inp.hrowSum_proj₁ r) (inp.hrowSum_proj₂ r) (inp.hrowSum_size_ge r)
  let s_w : ℕ → ℕ := fun m => Nat.floor (((inp.rowWeight r : ℝ) / 2) * Real.logb 2 (inp.kSeq m))
  let MSeq : ℕ → Matrix (Fin inp.ambDim ⊕ Unit) (Fin inp.ambDim ⊕ Unit) ℝ :=
    fun m => weightShiftDiag inp.ambDim (s_w m) *
      rowShearMat (fun j => (v m j : ℝ)) *
      weightShiftDiagInv inp.ambDim (s_w m)
  let MinvSeq : ℕ → Matrix (Fin inp.ambDim ⊕ Unit) (Fin inp.ambDim ⊕ Unit) ℝ :=
    fun m => weightShiftDiag inp.ambDim (s_w m) *
      rowShearMat (-(fun j => (v m j : ℝ))) *
      weightShiftDiagInv inp.ambDim (s_w m)
  have hinv_left : ∀ m, MinvSeq m * MSeq m = 1 := fun m => by
    dsimp only [MSeq, MinvSeq]
    have hD := weightShiftDiag_mul_inv inp.ambDim (s_w m)
    have hS := rowShearMat_mul_neg (fun j => (v m j : ℝ))
    calc (weightShiftDiag inp.ambDim (s_w m) *
            rowShearMat (-(fun j => (v m j : ℝ))) *
            weightShiftDiagInv inp.ambDim (s_w m)) *
          (weightShiftDiag inp.ambDim (s_w m) *
            rowShearMat (fun j => (v m j : ℝ)) *
            weightShiftDiagInv inp.ambDim (s_w m))
        = weightShiftDiag inp.ambDim (s_w m) *
            rowShearMat (-(fun j => (v m j : ℝ))) *
            (weightShiftDiagInv inp.ambDim (s_w m) *
              weightShiftDiag inp.ambDim (s_w m)) *
            rowShearMat (fun j => (v m j : ℝ)) *
            weightShiftDiagInv inp.ambDim (s_w m) := by simp [Matrix.mul_assoc]
      _ = weightShiftDiag inp.ambDim (s_w m) *
            (rowShearMat (-(fun j => (v m j : ℝ))) *
              rowShearMat (fun j => (v m j : ℝ))) *
            weightShiftDiagInv inp.ambDim (s_w m) := by
          rw [hD.2, Matrix.mul_one]; simp [Matrix.mul_assoc]
      _ = 1 := by rw [hS.2, Matrix.mul_one, hD.1]
  have hinv_right : ∀ m, MSeq m * MinvSeq m = 1 := fun m => by
    dsimp only [MSeq, MinvSeq]
    have hD := weightShiftDiag_mul_inv inp.ambDim (s_w m)
    have hS := rowShearMat_mul_neg (fun j => (v m j : ℝ))
    calc (weightShiftDiag inp.ambDim (s_w m) *
            rowShearMat (fun j => (v m j : ℝ)) *
            weightShiftDiagInv inp.ambDim (s_w m)) *
          (weightShiftDiag inp.ambDim (s_w m) *
            rowShearMat (-(fun j => (v m j : ℝ))) *
            weightShiftDiagInv inp.ambDim (s_w m))
        = weightShiftDiag inp.ambDim (s_w m) *
            rowShearMat (fun j => (v m j : ℝ)) *
            (weightShiftDiagInv inp.ambDim (s_w m) *
              weightShiftDiag inp.ambDim (s_w m)) *
            rowShearMat (-(fun j => (v m j : ℝ))) *
            weightShiftDiagInv inp.ambDim (s_w m) := by simp [Matrix.mul_assoc]
      _ = weightShiftDiag inp.ambDim (s_w m) *
            (rowShearMat (fun j => (v m j : ℝ)) *
              rowShearMat (-(fun j => (v m j : ℝ)))) *
            weightShiftDiagInv inp.ambDim (s_w m) := by
          rw [hD.2, Matrix.mul_one]; simp [Matrix.mul_assoc]
      _ = 1 := by rw [hS.1, Matrix.mul_one, hD.1]
  have htemp : ∀ δ : ℝ, 0 < δ → ∃ m₀ : ℕ, ∀ m : ℕ, m₀ ≤ m →
      (∀ p, ∑ q, |MSeq m p q| ≤ (inp.kSeq m) ^ δ) ∧
      (∀ p, ∑ q, |MinvSeq m p q| ≤ (inp.kSeq m) ^ δ) := by
    intro δ hδ
    rcases weightShift_rowShear_tempered inp.hkSeq_tendsto s_w hv δ hδ with ⟨m₀, hm₀⟩
    exact ⟨m₀, fun m hm => ⟨(hm₀ m hm).2.1, (hm₀ m hm).2.2.1⟩⟩
  have hfull_inv : inp.fullSumAct r MSeq (inp.fullSumState r) = inp.fullSumState r :=
    inp.hFullSum_const_inv r MSeq MinvSeq hinv_left hinv_right htemp
  have hshear_arrow :
      inp.W.Arrow ((inp.rowReal r).realHom (rowShearSeqHom v))
        (inp.rowSumState r) (inp.rowSumState r) := by
    rw [← inp.hρ_sum_eq r]
    exact arrow_rowShearSeqHom_of_mixed_equivariance (inp.rowReal r) v
      (inp.ρ_sum r) (inp.fullSumAct r MSeq) (inp.fullSumState r) hfull_inv
      (inp.hRowShear_equiv r v)
  have hrowHom_v_real :
      inp.W.castHom (inp.hA_rowReal r) (inp.hRowTgt_real r) rowHom_v =
        (inp.rowReal r).realHom (rowVecSeqHom v) := by
    dsimp only [rowHom_v]
    have hcancel : ∀ {A' B' : inp.W.Obj} (h1 : inp.A = A') (h2 : inp.RowTgt r = B') (f : inp.W.Hom A' B'),
        inp.W.castHom h1 h2 (inp.W.castHom h1.symm h2.symm f) = f := by
      intro A' B' h1 h2 f; subst h1; subst h2; rfl
    exact hcancel (inp.hA_rowReal r) (inp.hRowTgt_real r) _
  have hgraph :
      inp.W.compHom
          (inp.W.castHom rfl (inp.hRowTgt_real r).symm
            ((inp.rowReal r).realHom (rowProjSeqHom (n := inp.ambDim))))
          (inp.W.compHom ((inp.rowReal r).realHom (rowShearSeqHom v))
            (inp.W.castHom (inp.hA_rowReal r).symm rfl
              ((inp.rowReal r).realHom (rowInlSeqHom (n := inp.ambDim))))) = rowHom_v :=
    castHom_row_graph_eq (inp.rowReal r) v rowHom_v
      (inp.hA_rowReal r) (inp.hRowTgt_real r) hrowHom_v_real
  have hcomp_id : inp.W.compHom rowHom_v (inp.W.idHom inp.A) = rowHom_v :=
    castHom_comp_id_real (inp.rowReal r) (inp.hA_rowReal r) (inp.hRowTgt_real r) (rowVecSeqHom v)
  have harrows := row_arrows_of_macro_binary_equiv
    inp.ρ_mix inp.fullDef inp.mixDef inp.hmixDef_nonneg inp.hmix_D4 inp.hW_le_of_mixDef_zero
    rowHom_v (inp.rowState r)
    (inp.W.castHom (inp.hA_rowReal r).symm rfl ((inp.rowReal r).realHom (rowInlSeqHom (n := inp.ambDim))))
    ((inp.rowReal r).realHom (rowShearSeqHom v))
    (inp.W.castHom rfl (inp.hRowTgt_real r).symm ((inp.rowReal r).realHom (rowProjSeqHom (n := inp.ambDim))))
    (inp.rowSumState r) hgraph (inp.Y_h_full r)
    (inp.fullState₁ σ₁) (inp.fullState₂ σ₂)
    (inp.hfullState₁_le_Yh σ₁ r) (inp.hfullState₂_le_Yh σ₂ r)
    hprod_arrows.1 hshear_arrow hprod_arrows.2 hcomp_id
  rw [inp.hρ_mix_lim₁ σ₁, inp.hρ_mix_lim₂ σ₂] at harrows
  have hR₀_lt_B : inp.rowResRad r < inp.rowB r := by
    linarith [inp.hrowB_resolved r, inp.hrowLowRate_nonneg r]
  have hvRate_le : inp.rowLowRate r ≤ inp.rowB r - inp.rowResRad r := by
    linarith [inp.hrowB_resolved r]
  have hcold := cold_low_binary_tail_of_convergent_band_law_cast
    inp.hkSeq_tendsto (inp.row_aSeq r) (inp.row_bSeq r) (inp.row_uSeq r) (inp.row_ℓSeq r)
    (inp.hrow_ℓ_pos r) (inp.rowReal r) (inp.lowIncl r)
    (inp.hRowTgt_real r) (inp.hLowSub_real r) (inp.hlowIncl_real r)
    (inp.hrowResRad_nonneg r) hR₀_lt_B hvRate_le
    (inp.hrow_a_tendsto r) (inp.hrow_b_tendsto r)
    (inp.hrow_u_le_a r) (inp.hrow_u_bound r) (inp.rowState r)
    (inp.hRow_resolved_band_size r)
  exact ⟨harrows.1, harrows.2, hcold.2.1⟩

/-- **C97 Theorem 4.3(2) — Universal Sub-Unit Low-Binary Cut Coldness (`v1` lines 1319–1320):**
For any row target `r : inp.RowIdx` and **EVERY** cut sequence `sSeq : ℕ → ℕ` with
`limsup sSeq m * log 2 / log (kSeq m) ≤ 1`, derives coldness of the clipped subgroup
`mixedLowBinSub (a m) (b m) (sSeq m) (ℓ m)` (width `min (sSeq m) (a m)`, which equals the raw
printed subgroup of order `2^{sSeq m}` per real copy eventually for EVERY printed cut with
`limsup < 1` since `rowB r ≥ 1`, plus the clipped endpoint at rate `1`), directly from
`inp.hrowB_unit_margin` (`1 ≤ rowB r - rowResRad r`) and convergent-cut-only
`inp.hRow_resolved_band_size` via `cold_low_binary_tail_of_convergent_band_law`! -/
theorem thm_4_3_2_all_sub_unit_cuts_cold_c97 (inp : MixedTransportInputC97)
    (r : inp.RowIdx) (sSeq : ℕ → ℕ)
    (hs_bound : ∀ η : ℝ, 0 < η → ∃ m₀ : ℕ, ∀ m : ℕ, m₀ ≤ m →
      (sSeq m : ℝ) * Real.log 2 / Real.log (inp.kSeq m) ≤ 1 + η) :
    let G := MixedSubquotSeq.fullSeq 2
      (fun m => 2 ^ (inp.row_aSeq r m + inp.row_bSeq r m) * inp.row_ℓSeq r m)
    let lowSeq_s := G.subSeq
      (fun m => mixedLowBinSub (inp.row_aSeq r m) (inp.row_bSeq r m) (sSeq m) (inp.row_ℓSeq r m))
      (fun _ => bot_le) (fun _ => le_top)
    let lowIncl_s : inp.W.Hom ((inp.rowReal r).realObj lowSeq_s) (inp.RowTgt r) :=
      inp.W.castHom rfl (inp.hRowTgt_real r).symm
        ((inp.rowReal r).realHom
          (G.subIncl
            (fun m => mixedLowBinSub (inp.row_aSeq r m) (inp.row_bSeq r m) (sSeq m) (inp.row_ℓSeq r m))
            (fun _ => bot_le) (fun _ => le_top)))
    inp.W.size (inp.W.restrict lowIncl_s (inp.rowState r)) = 0 ∧
    inp.W.restrict lowIncl_s (inp.rowState r) = inp.W.cold ((inp.rowReal r).realObj lowSeq_s) := by
  intro G lowSeq_s lowIncl_s
  let uSeq : ℕ → ℕ := fun m => min (sSeq m) (inp.row_aSeq r m)
  have hsub_eq : ∀ m,
      mixedLowBinSub (inp.row_aSeq r m) (inp.row_bSeq r m) (uSeq m) (inp.row_ℓSeq r m) =
        mixedLowBinSub (inp.row_aSeq r m) (inp.row_bSeq r m) (sSeq m) (inp.row_ℓSeq r m) := fun m => by
    ext x
    change (2 ^ min (min (sSeq m) (inp.row_aSeq r m)) (inp.row_aSeq r m) : ℕ) • x = 0 ↔
      (2 ^ min (sSeq m) (inp.row_aSeq r m) : ℕ) • x = 0
    rw [min_eq_left (min_le_right _ _)]
  have hR₀_lt_B : inp.rowResRad r < inp.rowB r := by
    linarith [inp.hrowB_unit_margin r]
  have hgeneral := cold_low_binary_tail_of_convergent_band_law
    (h_idx := (inp.rowFlagIdx r : ℝ))
    inp.hkSeq_tendsto (inp.row_aSeq r) (inp.row_bSeq r) (inp.row_ℓSeq r)
    (inp.hrow_ℓ_pos r) (inp.rowReal r) (inp.hrowResRad_nonneg r) hR₀_lt_B
    (inp.hrow_a_tendsto r) (inp.hrow_b_tendsto r)
    ((inp.hRowTgt_real r) ▸ inp.rowState r)
    (fun vSeq vRate hv0 hvlt hvle hvtend => by
      have h0 := inp.hRow_resolved_band_size r vSeq vRate hv0 hvlt hvle hvtend
      have hcast : ∀ {R : inp.W.Obj} (hR : R = (inp.rowReal r).realObj G) (Z : inp.W.State R),
          inp.W.size (inp.W.restrict
            ((inp.rowReal r).realHom
              ((G.quotSeq (fun m => mixedLowBinSub (inp.row_aSeq r m) (inp.row_bSeq r m) (vSeq m) (inp.row_ℓSeq r m))
                (fun _ => bot_le) (fun _ => le_top)).subIncl
                (fun m => mixedFullBinSub (inp.row_aSeq r m) (inp.row_bSeq r m) (inp.row_ℓSeq r m))
                (fun _ => mixedLowBinSub_le_fullBinSub _ _ _ _) (fun _ => le_top)))
            (inp.W.pushforward
              ((inp.rowReal r).realHom
                (G.quotMk (fun m => mixedLowBinSub (inp.row_aSeq r m) (inp.row_bSeq r m) (vSeq m) (inp.row_ℓSeq r m))
                  (fun _ => bot_le) (fun _ => le_top)))
              (hR ▸ Z))) =
          inp.W.size (inp.W.restrict
            ((inp.rowReal r).realHom
              ((G.quotSeq (fun m => mixedLowBinSub (inp.row_aSeq r m) (inp.row_bSeq r m) (vSeq m) (inp.row_ℓSeq r m))
                (fun _ => bot_le) (fun _ => le_top)).subIncl
                (fun m => mixedFullBinSub (inp.row_aSeq r m) (inp.row_bSeq r m) (inp.row_ℓSeq r m))
                (fun _ => mixedLowBinSub_le_fullBinSub _ _ _ _) (fun _ => le_top)))
            (inp.W.pushforward
              (inp.W.castHom hR.symm rfl ((inp.rowReal r).realHom
                (G.quotMk (fun m => mixedLowBinSub (inp.row_aSeq r m) (inp.row_bSeq r m) (vSeq m) (inp.row_ℓSeq r m))
                  (fun _ => bot_le) (fun _ => le_top))))
              Z)) := by
        intro R hR Z; subst hR; rfl
      exact (hcast (inp.hRowTgt_real r) (inp.rowState r)).trans h0)
  have hu_le : ∀ m, uSeq m ≤ inp.row_aSeq r m := fun m => min_le_right _ _
  have hu_bound : ∀ η : ℝ, 0 < η → ∃ m₀ : ℕ, ∀ m : ℕ, m₀ ≤ m →
      (uSeq m : ℝ) * Real.log 2 / Real.log (inp.kSeq m) ≤ inp.rowB r - inp.rowResRad r + η := by
    intro η hη
    rcases hs_bound η hη with ⟨m₁, hm₁⟩
    rcases inp.hkSeq_tendsto 2 with ⟨m₂, hm₂⟩
    refine ⟨max m₁ m₂, fun m hm => ?_⟩
    have hlogk_pos : 0 < Real.log (inp.kSeq m) :=
      Real.log_pos (lt_of_lt_of_le one_lt_two (hm₂ m (le_trans (le_max_right _ _) hm)))
    have hlog2_nn : 0 ≤ Real.log 2 := (Real.log_pos one_lt_two).le
    have hu_le_s : (uSeq m : ℝ) ≤ (sSeq m : ℝ) := by exact_mod_cast min_le_left (sSeq m) (inp.row_aSeq r m)
    have h1 : (uSeq m : ℝ) * Real.log 2 / Real.log (inp.kSeq m) ≤
        (sSeq m : ℝ) * Real.log 2 / Real.log (inp.kSeq m) :=
      div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hu_le_s hlog2_nn) hlogk_pos.le
    linarith [h1, hm₁ m (le_trans (le_max_left _ _) hm), inp.hrowB_unit_margin r]
  have hcold_u := hgeneral.2.1 uSeq hu_le hu_bound
  have hcast_back : ∀ {R : inp.W.Obj} (hR : R = (inp.rowReal r).realObj G) (Z : inp.W.State R),
      let lowSeq_u := G.subSeq
        (fun m => mixedLowBinSub (inp.row_aSeq r m) (inp.row_bSeq r m) (uSeq m) (inp.row_ℓSeq r m))
        (fun _ => bot_le) (fun _ => le_top)
      let incl_u := (inp.rowReal r).realHom
        (G.subIncl (fun m => mixedLowBinSub (inp.row_aSeq r m) (inp.row_bSeq r m) (uSeq m) (inp.row_ℓSeq r m))
          (fun _ => bot_le) (fun _ => le_top))
      (inp.W.size (inp.W.restrict incl_u (hR ▸ Z)) = 0 ∧
        inp.W.restrict incl_u (hR ▸ Z) = inp.W.cold ((inp.rowReal r).realObj lowSeq_u)) →
      let incl_s := inp.W.castHom rfl hR.symm ((inp.rowReal r).realHom
        (G.subIncl (fun m => mixedLowBinSub (inp.row_aSeq r m) (inp.row_bSeq r m) (sSeq m) (inp.row_ℓSeq r m))
          (fun _ => bot_le) (fun _ => le_top)))
      inp.W.size (inp.W.restrict incl_s Z) = 0 ∧
      inp.W.restrict incl_s Z = inp.W.cold ((inp.rowReal r).realObj lowSeq_s) := by
    intro R hR Z lowSeq_u incl_u hu; subst hR
    dsimp only [lowSeq_s, lowSeq_u, incl_u] at hu ⊢
    have hsub_fun : (fun m => mixedLowBinSub (inp.row_aSeq r m) (inp.row_bSeq r m) (uSeq m) (inp.row_ℓSeq r m)) =
        (fun m => mixedLowBinSub (inp.row_aSeq r m) (inp.row_bSeq r m) (sSeq m) (inp.row_ℓSeq r m)) :=
      funext hsub_eq
    have hgen : ∀ (D₁ D₂ : ∀ m, AddSubgroup (Fin 2 → ZMod (2 ^ (inp.row_aSeq r m + inp.row_bSeq r m) * inp.row_ℓSeq r m))),
        D₁ = D₂ →
        (inp.W.size (inp.W.restrict ((inp.rowReal r).realHom (G.subIncl D₁ (fun _ => bot_le) (fun _ => le_top))) Z) = 0 ∧
         inp.W.restrict ((inp.rowReal r).realHom (G.subIncl D₁ (fun _ => bot_le) (fun _ => le_top))) Z =
           inp.W.cold ((inp.rowReal r).realObj (G.subSeq D₁ (fun _ => bot_le) (fun _ => le_top)))) →
        (inp.W.size (inp.W.restrict ((inp.rowReal r).realHom (G.subIncl D₂ (fun _ => bot_le) (fun _ => le_top))) Z) = 0 ∧
         inp.W.restrict ((inp.rowReal r).realHom (G.subIncl D₂ (fun _ => bot_le) (fun _ => le_top))) Z =
           inp.W.cold ((inp.rowReal r).realObj (G.subSeq D₂ (fun _ => bot_le) (fun _ => le_top)))) := by
      intro D₁ D₂ hD h; subst hD; exact h
    exact hgen _ _ hsub_fun hu
  exact hcast_back (inp.hRowTgt_real r) (inp.rowState r) hcold_u

/-- **C97 Theorem 4.3(2) (Weight-Shift Conjugation + General M §9.2a Tempered Invariance +
Product-State Marginals + Concrete Graph Factorization + Convergent-Cut M Thm 5.2(1) Cold Tail):**
Immediate corollary of the universal subpower-row theorem `thm_4_3_2_all_subpower_rows_c97`
specialized to `v = inp.rowVec r`! -/
theorem thm_4_3_2_c97 (inp : MixedTransportInputC97)
    (σ₁ : ∀ m, inp.Packet₁ m) (σ₂ : ∀ m, inp.Packet₂ m) :
    ∀ r : inp.RowIdx,
      inp.W.Arrow (inp.rowHom r) (inp.limState₁ σ₁) (inp.rowState r) ∧
      inp.W.Arrow (inp.rowHom r) (inp.limState₂ σ₂) (inp.rowState r) ∧
      inp.W.restrict (inp.lowIncl r) (inp.rowState r) = inp.W.cold (inp.LowSub r) := by
  intro r
  have h := thm_4_3_2_all_subpower_rows_c97 inp σ₁ σ₂ r (inp.rowVec r) (inp.hrowVec_subpower r)
  have heq : inp.W.castHom (inp.hA_rowReal r).symm (inp.hRowTgt_real r).symm
      ((inp.rowReal r).realHom (rowVecSeqHom (inp.rowVec r))) = inp.rowHom r :=
    castHom_symm_eq_of_castHom_eq (inp.hA_rowReal r) (inp.hRowTgt_real r) (inp.hrowHom_real r)
  simpa only [heq] using h

/-- **C97 End-to-End Theorem 4.3 (simultaneous residues, one-reading-per-stage full-law proof):**
Proves BOTH the original full-law failure decay `pFail m τ ≤ 1/2` AND the existence of ONE shared
sequence `(σ₁, σ₂)` achieving both limiting `WireOrderSystem` residue equalities + flag arrows
directly via outer-measure slack selection, realization cutoffs `N₀`, `paired_quotient_length_diff_le`,
`diagonal_stage_selection`, and `eq_of_vanishing_diff_and_cluster`! -/
theorem thm_4_3_c97 (inp : MixedTransportInputC97) :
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
  refine ⟨fun τ hτ0 hτ1 => by
      simpa using inp.pFail_eventually_le_half_mul hτ0 hτ1 zero_lt_one, ?_⟩
  set C₃ : ℝ := stageC3 inp.h_cap inp.M_len inp.A_err
  set D : ℝ := stageD inp.h_cap inp.K_scale inp.J_order inp.M_len
  set K_const : ℝ := C₃ ^ 2 / 2 + (C₃ + Real.sqrt D) * (2 * (5 * Real.sqrt 2 + 2) + 3)
  have hC₃_nn : 0 ≤ C₃ := le_trans (div_nonneg (by linarith [inp.hM_len]) inp.hh_cap.le) (le_max_left _ _)
  have hK_const_nn : 0 ≤ K_const := by
    dsimp [K_const]
    have hsqD : 0 ≤ Real.sqrt D := Real.sqrt_nonneg D
    positivity
  have hstage_good : ∀ j : ℕ, 1 ≤ j → ∃ M : ℕ, ∀ m : ℕ, M ≤ m →
      ∃ ω : inp.SampleSpace m,
        |inp.len₁ m (inp.emb₁ m ω) - inp.len₁' m (inp.emb₂ m ω)| ≤ K_const / (j : ℝ) ∧
        |inp.len₂ m (inp.emb₁ m ω) - inp.len₂' m (inp.emb₂ m ω)| ≤ K_const / (j : ℝ) := by
    intro j hj
    have hj_ge1 : (1 : ℝ) ≤ (j : ℝ) := Nat.one_le_cast.mpr hj
    have hj_pos : (0 : ℝ) < (j : ℝ) := lt_of_lt_of_le zero_lt_one hj_ge1
    set τ_j : ℝ := stageTau inp.h_cap inp.K_scale inp.J_order inp.M_len (inp.L_sup j) (inp.q_star j) j
    set x_j : ℝ := stageXiIn inp.h_cap j
    set ρ_cap : ℝ := stageMeshCap inp.h_cap (inp.L_sup j) j
    set η_cap : ℝ := stageRemCap inp.h_cap j
    have hL_nn : 0 ≤ inp.L_sup j := inp.hL_sup j hj
    have hq_nn : 0 ≤ inp.q_star j := inp.hq_star j hj
    have ⟨ha_pos, ha_le1⟩ := inp.hstageSlack j hj
    have hbud0 := one_reading_stage_budget_bounds hj inp.hh_cap inp.hK_scale inp.hJ_order inp.hM_len
      hL_nn hq_nn le_rfl (by dsimp [ρ_cap, stageMeshCap]; have hh := inp.hh_cap; positivity : (0 : ℝ) ≤ ρ_cap)
      le_rfl (by dsimp [η_cap, stageRemCap]; positivity : (0 : ℝ) ≤ η_cap)
    have hτ_pos : 0 < τ_j := hbud0.1
    have hτ_le1 : τ_j ≤ 1 := hbud0.2.1
    obtain ⟨M_fail, hM_fail⟩ := inp.pFail_eventually_le_half_mul hτ_pos hτ_le1 ha_pos
    obtain ⟨M_bad, hM_bad⟩ := inp.hStage_outer_measure j hj
    refine ⟨max M_fail M_bad, fun m hm => ?_⟩
    let _ := inp.instMeas m
    let _ := inp.instProb m
    have hpfail_le : inp.pFail m τ_j ≤ inp.stageSlack j / 2 :=
      hM_fail m (le_trans (le_max_left _ _) hm)
    have hS_meas_ge : ENNReal.ofReal (1 - inp.stageSlack j / 2) ≤
        inp.probMeasure m { ω : inp.SampleSpace m | ∀ N : ℕ, ∃ n : ℕ, N ≤ n ∧ ω ∈ inp.Succ m n τ_j } := by
      refine unbounded_succ_measure_ge_of_pFail_le (inp.probMeasure m)
        (fun n => inp.Succ m n τ_j)
        (fun n => by
          let _ := inp.instFinPhase m n τ_j
          let _ := inp.instFinTest m n τ_j
          exact measurableSet_windowSucc (inp.wPhase m n τ_j) (inp.disc m n τ_j)
            (inp.testEval m n τ_j) (inp.testTarget m n τ_j) (inp.P_f m n τ_j) (inp.R_f m n τ_j) τ_j
            (inp.hwPhase_meas m n τ_j) (inp.hdisc_meas m n τ_j) (inp.htestEval_meas m n τ_j))
        ha_pos.le ha_le1 (fun n =>
          (inp.succ_compl_le_pFail m n τ_j).trans (ENNReal.ofReal_le_ofReal hpfail_le))
    have hbad_lt := hM_bad m (le_trans (le_max_right _ _) hm)
    obtain ⟨ω, hinf, hgood1, hgood2⟩ :=
      exists_good_sample_of_outer_measure_lt (inp.probMeasure m)
        { ω : inp.SampleSpace m | ∀ N : ℕ, ∃ n : ℕ, N ≤ n ∧ ω ∈ inp.Succ m n τ_j }
        _ hS_meas_ge hbad_lt
    have hderive_mesh :
        ∀ (n : ℕ) (φ : inp.PhaseSpace m n τ_j)
          (Ω₁ Ω₂ : Type) [Fintype Ω₁] [Fintype Ω₂]
          (w₁ Z₁ : Ω₁ → ℝ) (w₂ Z₂ : Ω₂ → ℝ) (ρ : ℝ),
          (∀ (ι : Fin 2) (f : inp.TestIdx m n τ_j),
            |inp.testEval m n τ_j ω φ ι f - inp.testTarget m n τ_j φ f| ≤
              inp.R_f m n τ_j f * (τ_j / inp.P_f m n τ_j f)) →
          (∀ t : ℝ, -inp.L_sup j ≤ t → t ≤ inp.L_sup j →
            ∃ (t₀ : ℝ) (f : Fin 4 → inp.TestIdx m n τ_j) (c : Fin 4 → ℝ),
              |t - t₀| ≤ ρ ∧
              (∀ r : Fin 4, |c r| ≤ inp.P_f m n τ_j (f r) * inp.q_star j / inp.R_f m n τ_j (f r)) ∧
              |(∑ x : Ω₁, w₁ x * max (Z₁ x - t₀) 0) -
                (∑ x : Ω₂, w₂ x * max (Z₂ x - t₀) 0)| ≤
                ∑ r : Fin 4, |c r| *
                  |inp.testEval m n τ_j ω φ 0 (f r) - inp.testEval m n τ_j ω φ 1 (f r)|) →
          ∀ t : ℝ, -inp.L_sup j ≤ t → t ≤ inp.L_sup j →
            ∃ t₀ : ℝ, |t - t₀| ≤ ρ ∧
              |(∑ x : Ω₁, w₁ x * max (Z₁ x - t₀) 0) -
                (∑ x : Ω₂, w₂ x * max (Z₂ x - t₀) 0)| ≤ 8 * inp.q_star j * τ_j := by
      intro n φ Ω₁ Ω₂ _ _ w₁ Z₁ w₂ Z₂ ρ hφ_err hmesh_bind t ht_lo ht_hi
      obtain ⟨t₀, f, c, ht₀_close, hc_le, htail_le⟩ := hmesh_bind t ht_lo ht_hi
      refine ⟨t₀, ht₀_close, ?_⟩
      have hterm_le : ∀ r : Fin 4,
          |c r| * |inp.testEval m n τ_j ω φ 0 (f r) - inp.testEval m n τ_j ω φ 1 (f r)| ≤
            2 * inp.q_star j * τ_j := by
        intro r
        have hPf_pos : 0 < inp.P_f m n τ_j (f r) := inp.hP_f_pos m n τ_j (f r)
        have hRf_pos : 0 < inp.R_f m n τ_j (f r) := inp.hR_f_pos m n τ_j (f r)
        have hb1 := hφ_err 0 (f r)
        have hb2 := hφ_err 1 (f r)
        have hdiff :
            |inp.testEval m n τ_j ω φ 0 (f r) - inp.testEval m n τ_j ω φ 1 (f r)| ≤
              2 * (inp.R_f m n τ_j (f r) * (τ_j / inp.P_f m n τ_j (f r))) := by
          have htri :
              |inp.testEval m n τ_j ω φ 0 (f r) - inp.testEval m n τ_j ω φ 1 (f r)| ≤
                |inp.testEval m n τ_j ω φ 0 (f r) - inp.testTarget m n τ_j φ (f r)| +
                |inp.testTarget m n τ_j φ (f r) - inp.testEval m n τ_j ω φ 1 (f r)| := by
            have heq :
                inp.testEval m n τ_j ω φ 0 (f r) - inp.testEval m n τ_j ω φ 1 (f r) =
                  (inp.testEval m n τ_j ω φ 0 (f r) - inp.testTarget m n τ_j φ (f r)) +
                  (inp.testTarget m n τ_j φ (f r) - inp.testEval m n τ_j ω φ 1 (f r)) := by ring
            rw [heq]; exact abs_add_le _ _
          rw [abs_sub_comm (inp.testTarget m n τ_j φ (f r))] at htri
          linarith
        calc
          |c r| * |inp.testEval m n τ_j ω φ 0 (f r) - inp.testEval m n τ_j ω φ 1 (f r)|
              ≤ (inp.P_f m n τ_j (f r) * inp.q_star j / inp.R_f m n τ_j (f r)) *
                  (2 * (inp.R_f m n τ_j (f r) * (τ_j / inp.P_f m n τ_j (f r)))) :=
                mul_le_mul (hc_le r) hdiff (abs_nonneg _)
                  (div_nonneg (mul_nonneg hPf_pos.le hq_nn) hRf_pos.le)
          _ = 2 * inp.q_star j * τ_j := by field_simp
      have hsum_le :
          ∑ r : Fin 4, |c r| *
            |inp.testEval m n τ_j ω φ 0 (f r) - inp.testEval m n τ_j ω φ 1 (f r)| ≤
            8 * inp.q_star j * τ_j := by
        calc
          ∑ r : Fin 4, |c r| *
            |inp.testEval m n τ_j ω φ 0 (f r) - inp.testEval m n τ_j ω φ 1 (f r)|
              ≤ ∑ _r : Fin 4, (2 * inp.q_star j * τ_j) :=
                Finset.sum_le_sum (fun r _ => hterm_le r)
          _ = 8 * inp.q_star j * τ_j := by simp; ring
      exact le_trans htail_le hsum_le
    have hsolve_pair :
        ∀ (val₁ val₂ : ℝ),
          (∃ (U L_a L_b a₁ a₂ b₁ b₂ ρ η : ℝ),
            (j : ℝ) ≤ U ∧ U / (j : ℝ) ≤ inp.K_scale ∧
            0 ≤ L_a ∧ L_a ≤ inp.J_order ∧ 0 ≤ L_b ∧ L_b ≤ inp.J_order ∧
            |a₁| ≤ inp.M_len ∧ |a₂| ≤ inp.M_len ∧ |b₁| ≤ inp.M_len ∧ |b₂| ≤ inp.M_len ∧
            0 ≤ ρ ∧ ρ ≤ ρ_cap ∧ 0 ≤ η ∧ η ≤ η_cap ∧
            val₁ = (a₁ - b₁) / inp.h_cap ∧ val₂ = (a₂ - b₂) / inp.h_cap ∧
            (∃ (N₀ : ℕ) (ε_win : ℝ),
              0 < ε_win ∧ ε_win ≤ x_j ∧
              ∀ n : ℕ, N₀ ≤ n →
                (letI := inp.instFinPhase m n τ_j
                 letI := inp.instFinTest m n τ_j
                 ω ∈ windowSucc (inp.wPhase m n τ_j) (inp.disc m n τ_j) (inp.testEval m n τ_j)
                   (inp.testTarget m n τ_j) (inp.P_f m n τ_j) (inp.R_f m n τ_j) τ_j) →
                ∃ (winErr₁ winErr₂ : inp.PhaseSpace m n τ_j → ℝ),
                  (∀ φ, 0 ≤ winErr₁ φ) ∧ (∀ φ, 0 ≤ winErr₂ φ) ∧
                  (letI := inp.instFinPhase m n τ_j
                   ∑ φ : inp.PhaseSpace m n τ_j, inp.wPhase m n τ_j ω φ * (winErr₁ φ) ^ 2 ≤
                     (3 : ℝ) / 2 * ε_win ^ 2) ∧
                  (letI := inp.instFinPhase m n τ_j
                   ∑ φ : inp.PhaseSpace m n τ_j, inp.wPhase m n τ_j ω φ * (winErr₂ φ) ^ 2 ≤
                     (3 : ℝ) / 2 * ε_win ^ 2) ∧
                  ∀ φ : inp.PhaseSpace m n τ_j,
                    0 < inp.wPhase m n τ_j ω φ → winErr₁ φ ≤ 2 * ε_win → winErr₂ φ ≤ 2 * ε_win →
                    (∀ (ι : Fin 2) (f : inp.TestIdx m n τ_j),
                      inp.disc m n τ_j ω φ ι f < 1 ∧
                      |inp.testEval m n τ_j ω φ ι f - inp.testTarget m n τ_j φ f| ≤
                        inp.R_f m n τ_j f * (τ_j / inp.P_f m n τ_j f)) →
                    ∃ (Ω₁ Ω₂ : Type) (_ : Fintype Ω₁) (_ : Fintype Ω₂)
                      (w₁ Z₁ : Ω₁ → ℝ) (w₂ Z₂ : Ω₂ → ℝ) (d₁ d₂ e₁ e₂ : ℝ),
                      (∀ x, 0 ≤ w₁ x) ∧ (∑ x : Ω₁, w₁ x = 1) ∧
                      (∀ x, 0 ≤ w₂ x) ∧ (∑ x : Ω₂, w₂ x = 1) ∧
                      (∀ x, -inp.L_sup j ≤ Z₁ x ∧ Z₁ x ≤ inp.L_sup j) ∧
                      (∀ x, -inp.L_sup j ≤ Z₂ x ∧ Z₂ x ≤ inp.L_sup j) ∧
                      (∀ t : ℝ, -inp.L_sup j ≤ t → t ≤ inp.L_sup j →
                        ∃ (t₀ : ℝ) (f : Fin 4 → inp.TestIdx m n τ_j) (c : Fin 4 → ℝ),
                          |t - t₀| ≤ ρ ∧
                          (∀ r : Fin 4, |c r| ≤ inp.P_f m n τ_j (f r) * inp.q_star j / inp.R_f m n τ_j (f r)) ∧
                          |(∑ x : Ω₁, w₁ x * max (Z₁ x - t₀) 0) -
                            (∑ x : Ω₂, w₂ x * max (Z₂ x - t₀) 0)| ≤
                            ∑ r : Fin 4, |c r| *
                              |inp.testEval m n τ_j ω φ 0 (f r) - inp.testEval m n τ_j ω φ 1 (f r)|) ∧
                      |d₁ - Real.sqrt (2 * ∑ x : Ω₁, w₁ x * (Z₁ x) ^ 2)| ≤
                        ((5 * Real.sqrt 2 + 2) / 2) * winErr₁ φ + η / 2 ∧
                      |d₂ - Real.sqrt (2 * ∑ x : Ω₂, w₂ x * (Z₂ x) ^ 2)| ≤
                        ((5 * Real.sqrt 2 + 2) / 2) * winErr₂ φ + η / 2 ∧
                      0 ≤ d₁ ∧ 0 ≤ d₂ ∧ 0 ≤ e₁ ∧ e₁ ≤ inp.A_err ^ 2 ∧ 0 ≤ e₂ ∧ e₂ ≤ inp.A_err ^ 2 ∧
                      d₁ ^ 2 = U ^ 2 * L_a - 2 * U * a₁ + e₁ ∧ d₂ ^ 2 = U ^ 2 * L_a - 2 * U * a₂ + e₂) ∧
            (∃ (N₀ : ℕ) (ε_win : ℝ),
              0 < ε_win ∧ ε_win ≤ x_j ∧
              ∀ n : ℕ, N₀ ≤ n →
                (letI := inp.instFinPhase m n τ_j
                 letI := inp.instFinTest m n τ_j
                 ω ∈ windowSucc (inp.wPhase m n τ_j) (inp.disc m n τ_j) (inp.testEval m n τ_j)
                   (inp.testTarget m n τ_j) (inp.P_f m n τ_j) (inp.R_f m n τ_j) τ_j) →
                ∃ (winErr₁ winErr₂ : inp.PhaseSpace m n τ_j → ℝ),
                  (∀ φ, 0 ≤ winErr₁ φ) ∧ (∀ φ, 0 ≤ winErr₂ φ) ∧
                  (letI := inp.instFinPhase m n τ_j
                   ∑ φ : inp.PhaseSpace m n τ_j, inp.wPhase m n τ_j ω φ * (winErr₁ φ) ^ 2 ≤
                     (3 : ℝ) / 2 * ε_win ^ 2) ∧
                  (letI := inp.instFinPhase m n τ_j
                   ∑ φ : inp.PhaseSpace m n τ_j, inp.wPhase m n τ_j ω φ * (winErr₂ φ) ^ 2 ≤
                     (3 : ℝ) / 2 * ε_win ^ 2) ∧
                  ∀ φ : inp.PhaseSpace m n τ_j,
                    0 < inp.wPhase m n τ_j ω φ → winErr₁ φ ≤ 2 * ε_win → winErr₂ φ ≤ 2 * ε_win →
                    (∀ (ι : Fin 2) (f : inp.TestIdx m n τ_j),
                      inp.disc m n τ_j ω φ ι f < 1 ∧
                      |inp.testEval m n τ_j ω φ ι f - inp.testTarget m n τ_j φ f| ≤
                        inp.R_f m n τ_j f * (τ_j / inp.P_f m n τ_j f)) →
                    ∃ (Ω₁ Ω₂ : Type) (_ : Fintype Ω₁) (_ : Fintype Ω₂)
                      (w₁ Z₁ : Ω₁ → ℝ) (w₂ Z₂ : Ω₂ → ℝ) (d₁ d₂ e₁ e₂ : ℝ),
                      (∀ x, 0 ≤ w₁ x) ∧ (∑ x : Ω₁, w₁ x = 1) ∧
                      (∀ x, 0 ≤ w₂ x) ∧ (∑ x : Ω₂, w₂ x = 1) ∧
                      (∀ x, -inp.L_sup j ≤ Z₁ x ∧ Z₁ x ≤ inp.L_sup j) ∧
                      (∀ x, -inp.L_sup j ≤ Z₂ x ∧ Z₂ x ≤ inp.L_sup j) ∧
                      (∀ t : ℝ, -inp.L_sup j ≤ t → t ≤ inp.L_sup j →
                        ∃ (t₀ : ℝ) (f : Fin 4 → inp.TestIdx m n τ_j) (c : Fin 4 → ℝ),
                          |t - t₀| ≤ ρ ∧
                          (∀ r : Fin 4, |c r| ≤ inp.P_f m n τ_j (f r) * inp.q_star j / inp.R_f m n τ_j (f r)) ∧
                          |(∑ x : Ω₁, w₁ x * max (Z₁ x - t₀) 0) -
                            (∑ x : Ω₂, w₂ x * max (Z₂ x - t₀) 0)| ≤
                            ∑ r : Fin 4, |c r| *
                              |inp.testEval m n τ_j ω φ 0 (f r) - inp.testEval m n τ_j ω φ 1 (f r)|) ∧
                      |d₁ - Real.sqrt (2 * ∑ x : Ω₁, w₁ x * (Z₁ x) ^ 2)| ≤
                        ((5 * Real.sqrt 2 + 2) / 2) * winErr₁ φ + η / 2 ∧
                      |d₂ - Real.sqrt (2 * ∑ x : Ω₂, w₂ x * (Z₂ x) ^ 2)| ≤
                        ((5 * Real.sqrt 2 + 2) / 2) * winErr₂ φ + η / 2 ∧
                      0 ≤ d₁ ∧ 0 ≤ d₂ ∧ 0 ≤ e₁ ∧ e₁ ≤ inp.A_err ^ 2 ∧ 0 ≤ e₂ ∧ e₂ ≤ inp.A_err ^ 2 ∧
                      d₁ ^ 2 = U ^ 2 * L_b - 2 * U * b₁ + e₁ ∧ d₂ ^ 2 = U ^ 2 * L_b - 2 * U * b₂ + e₂)) →
          |val₁ - val₂| ≤ K_const / (j : ℝ) := by
      intro val₁ val₂ hpair
      rcases hpair with ⟨U, L_a, L_b, a₁, a₂, b₁, b₂, ρ, η, hU, hUK, hLa0, hLaJ, hLb0, hLbJ,
        ha₁, ha₂, hb₁, hb₂, hρ0, hρ_le, hη0, hη_le, hval₁, hval₂, hcomp_a, hcomp_b⟩
      rcases hcomp_a with ⟨Na, εa, hεa_pos, hεa_le, hcut_a⟩
      obtain ⟨na, hna_ge, hωa⟩ := hinf Na
      rcases hcut_a na hna_ge hωa with
        ⟨winErr₁a, winErr₂a, herra1_nn, herra2_nn, hrmsa1, hrmsa2, hphase_a⟩
      let _ := inp.instFinPhase m na τ_j
      let _ := inp.instFinTest m na τ_j
      obtain ⟨φa, hφa_pos, hwina1_le, hwina2_le, hφa_good⟩ :=
        surviving_good_phase_of_two_window_rms
          (inp.wPhase m na τ_j) (inp.hwPhase_nonneg m na τ_j) (inp.hwPhase_sum m na τ_j)
          (inp.disc m na τ_j) (inp.testEval m na τ_j) (inp.testTarget m na τ_j)
          (inp.P_f m na τ_j) (inp.R_f m na τ_j)
          (inp.hdisc_nonneg m na τ_j) (inp.hP_f_pos m na τ_j) (inp.hR_f_pos m na τ_j)
          hτ_le1 hεa_pos hωa winErr₁a winErr₂a herra1_nn herra2_nn hrmsa1 hrmsa2
      rcases hphase_a φa hφa_pos hwina1_le hwina2_le hφa_good with
        ⟨Ω₁a, Ω₂a, _, _, w₁a, Z₁a, w₂a, Z₂a, d₁a, d₂a, e₁a, e₂a,
         hw₁a, hw₁a_sum, hw₂a, hw₂a_sum, hsupp₁a, hsupp₂a, hmesha_bind,
         hwin₁a_raw, hwin₂a_raw, hd₁a_nn, hd₂a_nn, he₁a0, he₁aA, he₂a0, he₂aA, hd₁a, hd₂a⟩
      rcases hcomp_b with ⟨Nb, εb, hεb_pos, hεb_le, hcut_b⟩
      obtain ⟨nb, hnb_ge, hωb⟩ := hinf Nb
      rcases hcut_b nb hnb_ge hωb with
        ⟨winErr₁b, winErr₂b, herrb1_nn, herrb2_nn, hrmsb1, hrmsb2, hphase_b⟩
      let _ := inp.instFinPhase m nb τ_j
      let _ := inp.instFinTest m nb τ_j
      obtain ⟨φb, hφb_pos, hwinb1_le, hwinb2_le, hφb_good⟩ :=
        surviving_good_phase_of_two_window_rms
          (inp.wPhase m nb τ_j) (inp.hwPhase_nonneg m nb τ_j) (inp.hwPhase_sum m nb τ_j)
          (inp.disc m nb τ_j) (inp.testEval m nb τ_j) (inp.testTarget m nb τ_j)
          (inp.P_f m nb τ_j) (inp.R_f m nb τ_j)
          (inp.hdisc_nonneg m nb τ_j) (inp.hP_f_pos m nb τ_j) (inp.hR_f_pos m nb τ_j)
          hτ_le1 hεb_pos hωb winErr₁b winErr₂b herrb1_nn herrb2_nn hrmsb1 hrmsb2
      rcases hphase_b φb hφb_pos hwinb1_le hwinb2_le hφb_good with
        ⟨Ω₁b, Ω₂b, _, _, w₁b, Z₁b, w₂b, Z₂b, d₁b, d₂b, e₁b, e₂b,
         hw₁b, hw₁b_sum, hw₂b, hw₂b_sum, hsupp₁b, hsupp₂b, hmeshb_bind,
         hwin₁b_raw, hwin₂b_raw, hd₁b_nn, hd₂b_nn, he₁b0, he₁bA, he₂b0, he₂bA, hd₁b, hd₂b⟩
      have hc_nn : 0 ≤ (5 * Real.sqrt 2 + 2) / 2 := by positivity
      have hwin₁a : |d₁a - Real.sqrt (2 * ∑ x : Ω₁a, w₁a x * (Z₁a x) ^ 2)| ≤
          (5 * Real.sqrt 2 + 2) * x_j + η / 2 := by
        have hmul := mul_le_mul_of_nonneg_left (hwina1_le.trans (by linarith : 2 * εa ≤ 2 * x_j)) hc_nn
        have hrew : (5 * Real.sqrt 2 + 2) / 2 * (2 * x_j) = (5 * Real.sqrt 2 + 2) * x_j := by ring
        linarith
      have hwin₂a : |d₂a - Real.sqrt (2 * ∑ x : Ω₂a, w₂a x * (Z₂a x) ^ 2)| ≤
          (5 * Real.sqrt 2 + 2) * x_j + η / 2 := by
        have hmul := mul_le_mul_of_nonneg_left (hwina2_le.trans (by linarith : 2 * εa ≤ 2 * x_j)) hc_nn
        have hrew : (5 * Real.sqrt 2 + 2) / 2 * (2 * x_j) = (5 * Real.sqrt 2 + 2) * x_j := by ring
        linarith
      have hwin₁b : |d₁b - Real.sqrt (2 * ∑ x : Ω₁b, w₁b x * (Z₁b x) ^ 2)| ≤
          (5 * Real.sqrt 2 + 2) * x_j + η / 2 := by
        have hmul := mul_le_mul_of_nonneg_left (hwinb1_le.trans (by linarith : 2 * εb ≤ 2 * x_j)) hc_nn
        have hrew : (5 * Real.sqrt 2 + 2) / 2 * (2 * x_j) = (5 * Real.sqrt 2 + 2) * x_j := by ring
        linarith
      have hwin₂b : |d₂b - Real.sqrt (2 * ∑ x : Ω₂b, w₂b x * (Z₂b x) ^ 2)| ≤
          (5 * Real.sqrt 2 + 2) * x_j + η / 2 := by
        have hmul := mul_le_mul_of_nonneg_left (hwinb2_le.trans (by linarith : 2 * εb ≤ 2 * x_j)) hc_nn
        have hrew : (5 * Real.sqrt 2 + 2) / 2 * (2 * x_j) = (5 * Real.sqrt 2 + 2) * x_j := by ring
        linarith
      have hmesh_a := hderive_mesh na φa Ω₁a Ω₂a w₁a Z₁a w₂a Z₂a ρ (fun ι f => (hφa_good ι f).2) hmesha_bind
      have hmesh_b := hderive_mesh nb φb Ω₁b Ω₂b w₁b Z₁b w₂b Z₂b ρ (fun ι f => (hφb_good ι f).2) hmeshb_bind
      have hres := paired_quotient_length_diff_le w₁a Z₁a w₂a Z₂a w₁b Z₁b w₂b Z₂b
        inp.hh_cap hj_ge1 hU hUK inp.hJ_order inp.hM_len inp.hA_err
        hL_nn hq_nn hτ_pos.le hρ0 (div_pos zero_lt_one hj_pos) hη0 ⟨hLa0, hLaJ⟩ ⟨hLb0, hLbJ⟩
        ha₁ ha₂ hb₁ hb₂ hd₁a_nn hd₂a_nn hd₁b_nn hd₂b_nn
        ⟨he₁a0, he₁aA⟩ ⟨he₂a0, he₂aA⟩ ⟨he₁b0, he₁bA⟩ ⟨he₂b0, he₂bA⟩
        hd₁a hd₂a hd₁b hd₂b hw₁a hw₁a_sum hw₂a hw₂a_sum hw₁b hw₁b_sum hw₂b hw₂b_sum
        hsupp₁a hsupp₂a hsupp₁b hsupp₂b hmesh_a hmesh_b hwin₁a hwin₂a hwin₁b hwin₂b
      have hbud := one_reading_stage_budget_bounds hj inp.hh_cap inp.hK_scale inp.hJ_order inp.hM_len
        hL_nn hq_nn hρ0 hρ_le hη0 hη_le
      have hcoef_nn : 0 ≤ C₃ + Real.sqrt D := add_nonneg hC₃_nn (Real.sqrt_nonneg _)
      have hinner_le :
          2 * (5 * Real.sqrt 2 + 2) * (1 / (j : ℝ)) +
            Real.sqrt (12 * stageL' inp.h_cap inp.K_scale inp.J_order inp.M_len (inp.L_sup j) j *
              (8 * stageQ' inp.h_cap (inp.L_sup j) (inp.q_star j) * τ_j)) +
            (2 * Real.sqrt (1 / inp.h_cap) * η + 2 * Real.sqrt (48 * inp.L_sup j * ρ / inp.h_cap)) ≤
          (2 * (5 * Real.sqrt 2 + 2) + 3) / (j : ℝ) := by
        have h1 : Real.sqrt (12 * stageL' inp.h_cap inp.K_scale inp.J_order inp.M_len (inp.L_sup j) j *
            (8 * stageQ' inp.h_cap (inp.L_sup j) (inp.q_star j) * τ_j)) ≤ 1 / (j : ℝ) := hbud.2.2.1
        have h2 : 2 * Real.sqrt (48 * inp.L_sup j * ρ / inp.h_cap) ≤ 1 / (j : ℝ) := hbud.2.2.2.1
        have h3 : 2 * Real.sqrt (1 / inp.h_cap) * η ≤ 1 / (j : ℝ) := hbud.2.2.2.2
        have heq : (2 * (5 * Real.sqrt 2 + 2) + 3) / (j : ℝ) =
            2 * (5 * Real.sqrt 2 + 2) * (1 / (j : ℝ)) + 1 / (j : ℝ) + (1 / (j : ℝ) + 1 / (j : ℝ)) := by
          ring
        linarith
      have hres' :
          |(a₁ - b₁) / inp.h_cap - (a₂ - b₂) / inp.h_cap| ≤
            C₃ ^ 2 / (2 * (j : ℝ)) +
              (C₃ + Real.sqrt D) *
                (2 * (5 * Real.sqrt 2 + 2) * (1 / (j : ℝ)) +
                  Real.sqrt (12 * stageL' inp.h_cap inp.K_scale inp.J_order inp.M_len (inp.L_sup j) j *
                    (8 * stageQ' inp.h_cap (inp.L_sup j) (inp.q_star j) * τ_j)) +
                  (2 * Real.sqrt (1 / inp.h_cap) * η +
                    2 * Real.sqrt (48 * inp.L_sup j * ρ / inp.h_cap))) := hres
      have hfinal_eq :
          C₃ ^ 2 / (2 * (j : ℝ)) + (C₃ + Real.sqrt D) * ((2 * (5 * Real.sqrt 2 + 2) + 3) / (j : ℝ)) =
          K_const / (j : ℝ) := by
        dsimp [K_const]; ring
      rw [hval₁, hval₂]
      have hmul := mul_le_mul_of_nonneg_left hinner_le hcoef_nn
      linarith
    exact ⟨ω,
      hsolve_pair (inp.len₁ m (inp.emb₁ m ω)) (inp.len₁' m (inp.emb₂ m ω)) hgood1,
      hsolve_pair (inp.len₂ m (inp.emb₁ m ω)) (inp.len₂' m (inp.emb₂ m ω)) hgood2⟩
  obtain ⟨M₁, jStage, hj_spec, hj_grow⟩ :=
    diagonal_stage_selection
      (fun m j => ∃ ω : inp.SampleSpace m,
        |inp.len₁ m (inp.emb₁ m ω) - inp.len₁' m (inp.emb₂ m ω)| ≤ K_const / (j : ℝ) ∧
        |inp.len₂ m (inp.emb₁ m ω) - inp.len₂' m (inp.emb₂ m ω)| ≤ K_const / (j : ℝ))
      hstage_good
  let σ₁ : ∀ m, inp.Packet₁ m := fun m =>
    @dite _ (M₁ ≤ m) (Nat.decLe _ _)
      (fun hm => inp.emb₁ m (Classical.choose (hj_spec m hm).2))
      (fun _ => Classical.choice (inp.hPacket₁_nonempty m))
  let σ₂ : ∀ m, inp.Packet₂ m := fun m =>
    @dite _ (M₁ ≤ m) (Nat.decLe _ _)
      (fun hm => inp.emb₂ m (Classical.choose (hj_spec m hm).2))
      (fun _ => Classical.choice (inp.hPacket₂_nonempty m))
  have hdiff_vanish : ∀ ε : ℝ, 0 < ε → ∃ M : ℕ, ∀ m : ℕ, M ≤ m →
      |inp.len₁ m (σ₁ m) - inp.len₁' m (σ₂ m)| ≤ ε ∧
      |inp.len₂ m (σ₁ m) - inp.len₂' m (σ₂ m)| ≤ ε := by
    intro ε hε
    obtain ⟨J, hJ⟩ := exists_nat_gt (K_const / ε)
    obtain ⟨M₂, hM₂⟩ := hj_grow (max 1 J)
    refine ⟨max M₁ M₂, fun m hm => ?_⟩
    have hm1 : M₁ ≤ m := le_trans (le_max_left _ _) hm
    have hm2 : M₂ ≤ m := le_trans (le_max_right _ _) hm
    have hj_ge_J : max 1 J ≤ jStage m := hM₂ m hm2
    have hj_pos : (0 : ℝ) < (jStage m : ℝ) :=
      Nat.cast_pos.mpr (lt_of_lt_of_le Nat.zero_lt_one (le_trans (le_max_left _ _) hj_ge_J))
    have hK_div_le : K_const / (jStage m : ℝ) ≤ ε := by
      have hJ_le : (J : ℝ) ≤ (jStage m : ℝ) :=
        Nat.cast_le.mpr (le_trans (le_max_right _ _) hj_ge_J)
      rw [div_le_iff₀ hj_pos]
      have h1 : K_const < ε * (J : ℝ) := by
        have := mul_lt_mul_of_pos_left hJ hε
        have hc : ε * (K_const / ε) = K_const := by field_simp [hε.ne']
        linarith
      have h2 : ε * (J : ℝ) ≤ ε * (jStage m : ℝ) := mul_le_mul_of_nonneg_left hJ_le hε.le
      linarith
    have hspec := Classical.choose_spec (hj_spec m hm1).2
    have hσ1 : σ₁ m = inp.emb₁ m (Classical.choose (hj_spec m hm1).2) := by
      simp [σ₁, hm1]
    have hσ2 : σ₂ m = inp.emb₂ m (Classical.choose (hj_spec m hm1).2) := by
      simp [σ₂, hm1]
    rw [hσ1, hσ2]
    exact ⟨hspec.1.trans hK_div_le, hspec.2.trans hK_div_le⟩
  refine ⟨σ₁, σ₂, ?_, ?_, thm_4_3_1_c97 inp σ₁ σ₂, thm_4_3_2_c97 inp σ₁ σ₂⟩
  · exact eq_of_vanishing_diff_and_cluster
      (fun ε hε => by
        obtain ⟨M, hM⟩ := hdiff_vanish ε hε
        exact ⟨M, fun m hm => (hM m hm).1⟩)
      (fun ε M hε => by
        obtain ⟨m, hm, h1, h1', _, _⟩ := inp.hLim_cluster σ₁ σ₂ ε M hε
        exact ⟨m, hm, h1, h1'⟩)
  · exact eq_of_vanishing_diff_and_cluster
      (fun ε hε => by
        obtain ⟨M, hM⟩ := hdiff_vanish ε hε
        exact ⟨M, fun m hm => (hM m hm).2⟩)
      (fun ε M hε => by
        obtain ⟨m, hm, _, _, h2, h2'⟩ := inp.hLim_cluster σ₁ σ₂ ε M hε
        exact ⟨m, hm, h2, h2'⟩)

/-! ### 1. Lemma 5.1 Directly Consuming `C97_Lemma51SequenceBinding`, `C97_AdaptedCoordsAndGap`,
`C97_IndependentGrading`, and `thm_4_3_c97` -/

private theorem kerSub_le_of_comp_inj {NSeq : ℕ → ℕ} {G H K : MixedSubquotSeq NSeq}
    (f : ∀ m, G.carrier m →+ H.carrier m)
    (i : ∀ m, H.carrier m →+ K.carrier m)
    (g : ∀ m, G.carrier m →+ K.carrier m)
    (hi : ∀ m, Function.Injective (i m))
    (hcomp : ∀ m z, i m (f m z) = g m z) (m : ℕ) :
    G.kerSub g m ≤ G.kerSub f m := by
  rintro _ ⟨v, hvker, rfl⟩
  refine ⟨v, ?_, rfl⟩
  change f m (QuotientAddGroup.mk' ((G.botSub m).addSubgroupOf (G.topSub m)) v) = 0
  apply hi m
  rw [hcomp m, map_zero]
  exact hvker

/-- Generic First-Isomorphism factorization for ANY `MixedSubquotSeq` homomorphism `f : G → H`
and subgroup sequence `K` with `G.botSub m ≤ K m ≤ G.kerSub f m`: factors `f m` through
`G.quotMk K hbot htop m`. -/
private def mixedSubquotSeq_factorQuot {NSeq : ℕ → ℕ} {G H : MixedSubquotSeq NSeq}
    (K : ∀ m, AddSubgroup (Fin G.rank → ZMod (NSeq m)))
    (hbot : ∀ m, G.botSub m ≤ K m) (htop : ∀ m, K m ≤ G.topSub m)
    (f : ∀ m, G.carrier m →+ H.carrier m)
    (hK : ∀ m, K m ≤ G.kerSub f m) (m : ℕ) :
    (G.quotSeq K hbot htop).carrier m →+ H.carrier m :=
  QuotientAddGroup.lift ((K m).addSubgroupOf (G.topSub m))
    ((f m).comp (QuotientAddGroup.mk' ((G.botSub m).addSubgroupOf (G.topSub m))))
    (fun u hu => by
      rcases hK m hu with ⟨v, hvker, hvEq⟩
      have hvu : v = u := Subtype.ext hvEq
      subst hvu
      exact hvker)

private theorem mixedSubquotSeq_factorQuot_comp {NSeq : ℕ → ℕ} {G H : MixedSubquotSeq NSeq}
    (K : ∀ m, AddSubgroup (Fin G.rank → ZMod (NSeq m)))
    (hbot : ∀ m, G.botSub m ≤ K m) (htop : ∀ m, K m ≤ G.topSub m)
    (f : ∀ m, G.carrier m →+ H.carrier m)
    (hK : ∀ m, K m ≤ G.kerSub f m) (m : ℕ) :
    (mixedSubquotSeq_factorQuot K hbot htop f hK m).comp (G.quotMk K hbot htop m) = f m := by
  apply AddMonoidHom.ext
  intro u
  refine QuotientAddGroup.induction_on u ?_
  intro v
  rfl

/-- **Generic Surjective-Factorization Pushforward Hotness:**
For any `FiniteWireSeqRealization`, any surjective `f : G → H`, and any `K ≤ kerSub f`,
if `J` pushes forward to `hot` on `G / K`, then `J` pushes forward to `hot` on `H`! -/
private theorem real_pushforward_hot_of_factorQuot
    {W : WireOrderSystem} {kSeq : ℕ → ℝ} {NSeq : ℕ → ℕ}
    (real : FiniteWireSeqRealization W kSeq NSeq)
    {G H : MixedSubquotSeq NSeq}
    (K : ∀ m, AddSubgroup (Fin G.rank → ZMod (NSeq m)))
    (hbot : ∀ m, G.botSub m ≤ K m) (htop : ∀ m, K m ≤ G.topSub m)
    (f : ∀ m, G.carrier m →+ H.carrier m)
    (hf_surj : ∀ m, Function.Surjective (f m))
    (hK : ∀ m, K m ≤ G.kerSub f m)
    {U : W.Obj} (hU : U = real.realObj G) (J : W.State U)
    (hhot_K :
      W.pushforward (W.castHom hU.symm rfl (real.realHom (G.quotMk K hbot htop))) J =
        W.hot (real.realObj (G.quotSeq K hbot htop))) :
    W.pushforward (W.castHom hU.symm rfl (real.realHom f)) J = W.hot (real.realObj H) := by
  cases hU
  let iso_fin := mixedSubquotSeq_factorQuot K hbot htop f hK
  have hiso_surj : ∀ m, Function.Surjective (iso_fin m) := by
    intro m y
    rcases hf_surj m y with ⟨u, rfl⟩
    refine ⟨G.quotMk K hbot htop m u, ?_⟩
    exact congrArg (fun g => g u) (mixedSubquotSeq_factorQuot_comp K hbot htop f hK m)
  have hqK_surj : W.IsSurj (real.realHom (G.quotMk K hbot htop)) :=
    real.realHom_surj _ ⟨0, fun m _ => G.quotMk_surjective K hbot htop m⟩
  have hiso_W_surj : W.IsSurj (real.realHom iso_fin) :=
    real.realHom_surj iso_fin ⟨0, fun m _ => hiso_surj m⟩
  have hf_W_surj : W.IsSurj (real.realHom f) :=
    real.realHom_surj f ⟨0, fun m _ => hf_surj m⟩
  have hcomp_eq :
      W.compHom (real.realHom iso_fin) (real.realHom (G.quotMk K hbot htop)) =
        real.realHom f := by
    rw [← real.realHom_comp]
    exact real.realHom_eventual_eq _ _
      ⟨0, fun m _ => mixedSubquotSeq_factorQuot_comp K hbot htop f hK m⟩
  change W.pushforward (real.realHom (G.quotMk K hbot htop)) J = _ at hhot_K
  change W.pushforward (real.realHom f) J = W.hot (real.realObj H)
  rw [← hcomp_eq, wire_pushforward_comp W _ _ hqK_surj hiso_W_surj (hcomp_eq ▸ hf_W_surj), hhot_K]
  exact Proofs.wire_pushforward_hot W (real.realHom iso_fin) hiso_W_surj

/-- **Equal Ambient Kernels Imply Equal Target Capacities (`W.logCard` Transfer):**
If two eventually surjective homomorphism sequences `f₁, f₂` out of the same source `G` have
eventually equal ambient kernels `G.kerSub f₁ m = G.kerSub f₂ m`, then their realized targets
have equal limiting capacity `W.logCard (real.realObj H₁) = W.logCard (real.realObj H₂)`! -/
private theorem real_logCard_eq_of_equal_kerSub
    {W : WireOrderSystem} {kSeq : ℕ → ℝ} {NSeq : ℕ → ℕ}
    (real : FiniteWireSeqRealization W kSeq NSeq)
    {G H₁ H₂ : MixedSubquotSeq NSeq}
    (f₁ : ∀ m, G.carrier m →+ H₁.carrier m)
    (f₂ : ∀ m, G.carrier m →+ H₂.carrier m)
    (hf₁ : ∃ m₀ : ℕ, ∀ m, m₀ ≤ m → Function.Surjective (f₁ m))
    (hf₂ : ∃ m₀ : ℕ, ∀ m, m₀ ≤ m → Function.Surjective (f₂ m))
    (hker_eq : ∃ m₁ : ℕ, ∀ m, m₁ ≤ m → G.kerSub f₁ m = G.kerSub f₂ m) :
    W.logCard (real.realObj H₁) = W.logCard (real.realObj H₂) := by
  let K := G.kerSub f₁
  let X := W.hot (real.realObj G)
  have h1 := real_restrict_size_eq_of_eventual_eq_sub real f₁ hf₁ K
    (G.bot_le_kerSub f₁) (G.kerSub_le_top f₁) ⟨0, fun _ _ => rfl⟩ X
  have h2 := real_restrict_size_eq_of_eventual_eq_sub real f₂ hf₂ K
    (G.bot_le_kerSub f₁) (G.kerSub_le_top f₁)
    (by rcases hker_eq with ⟨m₁, hm₁⟩; exact ⟨m₁, fun m hm => (hm₁ m hm).symm⟩) X
  have hker_sz : W.size (W.kerState (real.realHom f₁) X) = W.size (W.kerState (real.realHom f₂) X) :=
    h1.symm.trans h2
  have hsurj₁ : W.IsSurj (real.realHom f₁) := real.realHom_surj f₁ hf₁
  have hsurj₂ : W.IsSurj (real.realHom f₂) := real.realHom_surj f₂ hf₂
  have hc₁ := W.size_conservation (real.realHom f₁) hsurj₁ X
  have hc₂ := W.size_conservation (real.realHom f₂) hsurj₂ X
  rw [Proofs.wire_pushforward_hot W (real.realHom f₁) hsurj₁, W.size_hot, W.size_hot] at hc₁
  rw [Proofs.wire_pushforward_hot W (real.realHom f₂) hsurj₂, W.size_hot, W.size_hot] at hc₂
  linarith

private theorem kerSub_eq_of_comp_inj
    {NSeq : ℕ → ℕ} {G H K : MixedSubquotSeq NSeq}
    (f : ∀ m, G.carrier m →+ H.carrier m)
    (i : ∀ m, H.carrier m →+ K.carrier m)
    (g : ∀ m, G.carrier m →+ K.carrier m)
    (hi_inj : ∀ m, Function.Injective (i m))
    (hcomp : ∀ m x, i m (f m x) = g m x) (m : ℕ) :
    G.kerSub g m = G.kerSub f m := by
  refine le_antisymm (kerSub_le_of_comp_inj f i g hi_inj hcomp m) ?_
  rintro x ⟨y, hy, rfl⟩
  refine ⟨y, ?_, rfl⟩
  change g m (QuotientAddGroup.mk' ((G.botSub m).addSubgroupOf (G.topSub m)) y) = 0
  have hy0 : f m (QuotientAddGroup.mk' ((G.botSub m).addSubgroupOf (G.topSub m)) y) = 0 := hy
  rw [← hcomp m _, hy0, map_zero]

private lemma isSurj_castHom (W : WireOrderSystem) {G G' H H' : W.Obj}
    (hG : G = G') (hH : H = H') (f : W.Hom G H) (hf : W.IsSurj f) :
    W.IsSurj (W.castHom hG hH f) := by
  cases hG; cases hH; exact hf

private theorem hot_K_of_quotient_grading_link
    {d weight : ℕ} {B_res C_res : ℝ}
    (mt : MixedTransportInputC97) (c_ref : Fin d → mt.ColIdx)
    (kSeq : ℕ → ℝ) (ℓSeq : ℕ → ℕ) (hprime : ∀ m, Nat.Prime (ℓSeq m))
    (real : FiniteWireSeqRealization mt.W kSeq
      (fun m => mixedWireMod B_res C_res weight (kSeq m) (ℓSeq m)))
    (hColSrc : mt.W.prodObj (fun k => mt.ColSrc (c_ref k)) =
      real.realObj (MixedSubquotSeq.fullSeq (2 * d)
        (fun m => mixedWireMod B_res C_res weight (kSeq m) (ℓSeq m))))
    (K_fin : ∀ m, AddSubgroup (Fin (2 * d) → ZMod (mixedWireMod B_res C_res weight (kSeq m) (ℓSeq m))))
    (AUmodΔ_obj : mt.W.Obj)
    (hlogCard_K_eq :
      mt.W.logCard (real.realObj ((MixedSubquotSeq.fullSeq (2 * d)
        (fun m => mixedWireMod B_res C_res weight (kSeq m) (ℓSeq m))).quotSeq K_fin
          (fun _ => bot_le) (fun _ => le_top))) = mt.W.logCard AUmodΔ_obj)
    (hH_logCard_tendsto :
      Filter.Tendsto
        (fun m => subgroupLogCardRatio
          (Nat.mul_pos (Nat.mul_pos (Nat.pow_pos Nat.zero_lt_two) (hprime m).pos)
            (Nat.pow_pos Nat.zero_lt_two))
          (pontryaginAnnihilator (K_fin m)) (Real.log (kSeq m)))
        Filter.atTop (nhds (mt.W.logCard AUmodΔ_obj)))
    (hH_sep_eventually :
      ∃ m₁ : ℕ, ∀ m : ℕ, m₁ ≤ m → ∀ h ∈ pontryaginAnnihilator (K_fin m), h ≠ 0 →
        mixedBoxSide B_res weight (kSeq m) < torusDist h 0)
    (hrScale_pos_eventually : ∃ m₂ : ℕ, ∀ m : ℕ, m₂ ≤ m → 0 < Real.log (kSeq m))
    (hrScale_tendsto : ∀ R : ℝ, ∃ m₁ : ℕ, ∀ m : ℕ, m₁ ≤ m → R ≤ Real.log (kSeq m))
    (hpg :
      let NSeq : ℕ → ℕ := fun m => mixedWireMod B_res C_res weight (kSeq m) (ℓSeq m)
      let U_seq := MixedSubquotSeq.fullSeq (2 * d) NSeq
      ∃ (pg : PreQuotientSourceMarkerGrading mt.W
          (mt.W.prodObj (fun k => mt.ColSrc (c_ref k))) d
          (fun m => mixedBoxSide B_res weight (kSeq m))
          (fun m => mixedBoxCount C_res weight (kSeq m) (ℓSeq m))
          (fun _ => Nat.pow_pos Nat.zero_lt_two)
          (fun m => Nat.mul_pos (Nat.pow_pos Nat.zero_lt_two) (hprime m).pos)
          (fun m => Real.log (kSeq m)))
        (UProdState : ℕ → Type)
        (uProdDist : ∀ m, UProdState m → UProdState m → ℝ)
        (uHybrid : ∀ m, Fin (d + 1) → UProdState m)
        (QuotState : ∀ m, AddSubgroup (Fin (2 * d) → ZMod (NSeq m)) → Type)
        (quotDist : ∀ m K, QuotState m K → QuotState m K → ℝ)
        (quotLen : ∀ m K, QuotState m K → ℝ)
        (C_qLen : ℝ)
        (gradeQuot : ∀ (m : ℕ) (K : AddSubgroup (Fin (2 * d) → ZMod (NSeq m))),
          (((Fin (2 * d) → ZMod (NSeq m)) ⧸ pontryaginAnnihilator K) →
            (Fin (2 * d) → ZMod (NSeq m))) →
          UProdState m → QuotState m K)
        (uProdRep : (∀ m, UProdState m) →
          mt.W.State (mt.W.prodObj (fun k => mt.ColSrc (c_ref k))) → Prop)
        (quotRep : ∀ (K : ∀ m, AddSubgroup (Fin (2 * d) → ZMod (NSeq m))),
          (∀ m, QuotState m (K m)) →
          mt.W.State (real.realObj (U_seq.quotSeq K (fun _ => bot_le) (fun _ => le_top))) →
          Prop),
        (0 ≤ C_qLen) ∧
        (∀ m s, uProdDist m s s = 0) ∧
        (∀ m s₁ s₂ s₃, uProdDist m s₁ s₃ ≤ uProdDist m s₁ s₂ + uProdDist m s₂ s₃) ∧
        (∀ (m : ℕ) (k : Fin d),
          uProdDist m (uHybrid m k.castSucc) (uHybrid m k.succ) ≤
            mt.markerSeqDist (c_ref k) m) ∧
        uProdRep (fun m => uHybrid m 0) (mt.W.prodState (fun k => mt.markerState (c_ref k))) ∧
        (∀ (m : ℕ) (K : AddSubgroup (Fin (2 * d) → ZMod (NSeq m)))
          (x y : QuotState m K),
          |quotLen m K x - quotLen m K y| ≤ C_qLen * quotDist m K x y) ∧
        (∀ (m : ℕ) (K : AddSubgroup (Fin (2 * d) → ZMod (NSeq m)))
          (σ : ((Fin (2 * d) → ZMod (NSeq m)) ⧸ pontryaginAnnihilator K) →
            (Fin (2 * d) → ZMod (NSeq m))),
          (∀ z, QuotientAddGroup.mk (s := pontryaginAnnihilator K) (σ z) = z) →
          ∀ s₁ s₂ : UProdState m,
            quotDist m K (gradeQuot m K σ s₁) (gradeQuot m K σ s₂) ≤ uProdDist m s₁ s₂) ∧
        (∀ (K : ∀ m, AddSubgroup (Fin (2 * d) → ZMod (NSeq m)))
          (x : ∀ m, QuotState m (K m))
          (R : mt.W.State (real.realObj
            (U_seq.quotSeq K (fun _ => bot_le) (fun _ => le_top)))),
          quotRep K x R →
          Filter.Tendsto (fun m => quotLen m (K m) (x m))
            (mt.U_col : Filter ℕ) (nhds (mt.W.size R))) ∧
        (∀ (K : ∀ m, AddSubgroup (Fin (2 * d) → ZMod (NSeq m)))
          (σ : ∀ m, ((Fin (2 * d) → ZMod (NSeq m)) ⧸ pontryaginAnnihilator (K m)) →
            (Fin (2 * d) → ZMod (NSeq m))),
          (∀ m z, QuotientAddGroup.mk (s := pontryaginAnnihilator (K m)) (σ m z) = z) →
          ∀ (u : ∀ m, UProdState m)
            (J : mt.W.State (mt.W.prodObj (fun k => mt.ColSrc (c_ref k)))),
            uProdRep u J →
            ∃ R : mt.W.State (real.realObj
              (U_seq.quotSeq K (fun _ => bot_le) (fun _ => le_top))),
              quotRep K (fun m => gradeQuot m (K m) (σ m) (u m)) R ∧
              (∀ Z : mt.W.State (real.realObj
                  (U_seq.quotSeq K (fun _ => bot_le) (fun _ => le_top))),
                mt.W.Arrow
                  (mt.W.castHom hColSrc.symm rfl
                    (real.realHom (U_seq.quotMk K (fun _ => bot_le) (fun _ => le_top))))
                  J Z →
                mt.W.le R Z)) ∧
        (∀ (m : ℕ) (K : AddSubgroup (Fin (2 * d) → ZMod (NSeq m)))
          (σ : ((Fin (2 * d) → ZMod (NSeq m)) ⧸ pontryaginAnnihilator K) →
            (Fin (2 * d) → ZMod (NSeq m))),
          (∀ z, QuotientAddGroup.mk (s := pontryaginAnnihilator K) (σ z) = z) →
          quotLen m K (gradeQuot m K σ (uHybrid m (Fin.last d))) =
            pg.quotGrade m (pontryaginAnnihilator K) σ
              (fun x => prodMixedDigitStep d
                (Nat.floor (B_res * Real.logb 2 (kSeq m)))
                (Nat.floor (C_res * Real.logb 2 (kSeq m)))
                (Nat.floor (((weight : ℝ) / 2) * Real.logb 2 (kSeq m)))
                (ℓSeq m) (hprime m).pos
                ((colProdToHalfFin d (NSeq m)).symm x)))) :
    mt.W.pushforward
      (mt.W.castHom hColSrc.symm rfl
        (real.realHom ((MixedSubquotSeq.fullSeq (2 * d)
          (fun m => mixedWireMod B_res C_res weight (kSeq m) (ℓSeq m))).quotMk K_fin
            (fun _ => bot_le) (fun _ => le_top))))
      (mt.W.prodState (fun k => mt.markerState (c_ref k))) =
      mt.W.hot (real.realObj ((MixedSubquotSeq.fullSeq (2 * d)
        (fun m => mixedWireMod B_res C_res weight (kSeq m) (ℓSeq m))).quotSeq K_fin
          (fun _ => bot_le) (fun _ => le_top))) := by
  rcases hpg with
    ⟨pg, UProdState, uProdDist, uHybrid, QuotState, quotDist, quotLen, C_qLen, gradeQuot,
     uProdRep, quotRep, hC_qLen, huDist_self, huDist_tri, huHybrid_step, huProdRep_actual,
     hquotLen_lip, hgradeQuot_nonexp, hquotRep_size_tendsto, hgradeQuot_rep_le,
     hquotLen_step_cal⟩
  let NSeq : ℕ → ℕ := fun m => mixedWireMod B_res C_res weight (kSeq m) (ℓSeq m)
  let U_seq := MixedSubquotSeq.fullSeq (2 * d) NSeq
  let q_K : mt.W.Hom (mt.W.prodObj (fun k => mt.ColSrc (c_ref k)))
      (real.realObj (U_seq.quotSeq K_fin (fun _ => bot_le) (fun _ => le_top))) :=
    mt.W.castHom hColSrc.symm rfl
      (real.realHom (U_seq.quotMk K_fin (fun _ => bot_le) (fun _ => le_top)))
  have hq_K_surj : mt.W.IsSurj q_K :=
    isSurj_castHom mt.W hColSrc.symm rfl _
      (real.realHom_surj _ ⟨0, fun m _ => U_seq.quotMk_surjective K_fin (fun _ => bot_le) (fun _ => le_top) m⟩)
  have hquotLen_box_cal :
      ∀ (m : ℕ)
        (σ : ((Fin (2 * d) → ZMod (NSeq m)) ⧸ pontryaginAnnihilator (K_fin m)) →
          (Fin (2 * d) → ZMod (NSeq m))),
        (∀ z, QuotientAddGroup.mk (s := pontryaginAnnihilator (K_fin m)) (σ z) = z) →
        let _ : NeZero (mixedBoxCount C_res weight (kSeq m) (ℓSeq m)) :=
          ⟨(Nat.mul_pos (Nat.pow_pos Nat.zero_lt_two) (hprime m).pos).ne'⟩
        quotLen m (K_fin m) (gradeQuot m (K_fin m) σ (uHybrid m (Fin.last d))) =
          pg.quotGrade m (pontryaginAnnihilator (K_fin m)) σ
            (torusBoxIdx (k := 2 * d)
              (mixedBoxSide B_res weight (kSeq m))
              (mixedBoxCount C_res weight (kSeq m) (ℓSeq m))) := by
    intro m σ hσ
    dsimp only
    have : NeZero (2 ^ (Nat.floor (C_res * Real.logb 2 (kSeq m)) -
        Nat.floor (((weight : ℝ) / 2) * Real.logb 2 (kSeq m))) * ℓSeq m) :=
      ⟨(Nat.mul_pos (Nat.pow_pos Nat.zero_lt_two) (hprime m).pos).ne'⟩
    have hstep_eq := preQuotient_quotGrade_prodMixedDigitStep_eq_torusBoxIdx
      (aSeq := fun r => Nat.floor (B_res * Real.logb 2 (kSeq r)))
      (bSeq := fun r => Nat.floor (C_res * Real.logb 2 (kSeq r)))
      (swSeq := fun r => Nat.floor (((weight : ℝ) / 2) * Real.logb 2 (kSeq r)))
      (ℓSeq := ℓSeq) (fun r => (hprime r).pos) pg m (pontryaginAnnihilator (K_fin m)) σ hσ
    exact (hquotLen_step_cal m (K_fin m) σ hσ).trans hstep_eq
  have hH_logCard_K_U :
      Filter.Tendsto
        (fun m => subgroupLogCardRatio
          (Nat.mul_pos (Nat.mul_pos (Nat.pow_pos Nat.zero_lt_two) (hprime m).pos)
            (Nat.pow_pos Nat.zero_lt_two))
          (pontryaginAnnihilator (K_fin m)) (Real.log (kSeq m)))
        (mt.U_col : Filter ℕ)
        (nhds (mt.W.logCard (real.realObj (U_seq.quotSeq K_fin (fun _ => bot_le) (fun _ => le_top))))) := by
    rw [hlogCard_K_eq]
    exact hH_logCard_tendsto.mono_left mt.hU_col_atTop
  exact (pushforward_hot_of_ultrafilter_quotient_grading pg
    mt.U_col mt.hU_col_atTop
    (mt.W.prodState (fun k => mt.markerState (c_ref k)))
    q_K hq_K_surj (fun m => pontryaginAnnihilator (K_fin m))
    uProdDist (fun m => uHybrid m 0) (fun m => uHybrid m (Fin.last d))
    (fun m => quotDist m (K_fin m)) (fun m => quotLen m (K_fin m))
    hC_qLen (fun m => hquotLen_lip m (K_fin m))
    (fun m => gradeQuot m (K_fin m)) (fun m => hgradeQuot_nonexp m (K_fin m))
    uProdRep (quotRep K_fin) huProdRep_actual
    (hquotRep_size_tendsto K_fin) (hgradeQuot_rep_le K_fin)
    hquotLen_box_cal
    (fun m => Finset.univ.sum fun k : Fin d => mt.markerSeqDist (c_ref k) m)
    (fun m => dist_hybrid_zero_last_le_sum (uProdDist m) (huDist_self m) (huDist_tri m)
      (uHybrid m) (fun k => mt.markerSeqDist (c_ref k) m) (huHybrid_step m))
    (fun _ hε => sum_markerSeqDist_mul_eventually_le mt c_ref hC_qLen hε)
    hH_logCard_K_U hH_sep_eventually hrScale_pos_eventually hrScale_tendsto).1

private theorem lem_5_1_wire_contradiction_from_real
    {d n r_const weight : ℕ} {B_res C_res ν τ : ℝ}
    (hB_res : 0 < B_res) (hC_res : (weight : ℝ) / 2 < C_res)
    (hν0 : 0 < ν) (hτ0 : 0 < τ) (hτB : τ < B_res)
    (lam : (Fin n → ℤ) →ₗ[ℤ] ℤ)
    (ℓSeq : ℕ → ℕ) (hprime : ∀ m, Nat.Prime (ℓSeq m))
    (hgrow : ∀ M : ℕ, ∃ m₀ : ℕ, ∀ m, m₀ ≤ m → M ≤ ℓSeq m)
    (D_adapt : ℕ → ℕ) (hcop2 : ∀ m, Nat.Coprime (D_adapt m) 2)
    (hD_ndvd : ∀ m, ¬ (ℓSeq m ∣ D_adapt m))
    (bSeq colVecZ : ℕ → Fin d → (Fin n → ℤ))
    (hdual : ∀ m (k j : Fin d),
      Finset.univ.sum (fun i : Fin n => colVecZ m k i * bSeq m j i) =
        if k = j then (D_adapt m : ℤ) else 0)
    (ΔSeq : ∀ m, Submodule (ZMod (ℓSeq m)) (Fin n → ZMod (ℓSeq m)))
    (hrank_const : ∀ m,
      let _ : Fact (Nat.Prime (ℓSeq m)) := ⟨hprime m⟩
      Module.finrank (ZMod (ℓSeq m)) (ΔSeq m) = r_const)
    (hΔ_le : ∀ m, ΔSeq m ≤ adaptedContainer (ℓSeq m) (bSeq m))
    (γSeq : ℕ → Matrix (Fin n) (Fin n) ℤ_[2])
    (tSeq : ℕ → ℕ) (m₀ : ℕ)
    (mt : MixedTransportInputC97)
    (hmt_kSeq : ∀ m, mt.kSeq m = (Nat.ceil ((ℓSeq m : ℝ) ^ ν) : ℝ))
    (real : FiniteWireSeqRealization mt.W
      (fun m => (Nat.ceil ((ℓSeq m : ℝ) ^ ν) : ℝ))
      (fun m => mixedWireMod B_res C_res weight (Nat.ceil ((ℓSeq m : ℝ) ^ ν) : ℝ) (ℓSeq m)))
    (c_ref : Fin d → mt.ColIdx)
    (r_tr : mt.RowIdx)
    (hsep_adapt :
      let kSeq : ℕ → ℝ := fun m => (Nat.ceil ((ℓSeq m : ℝ) ^ ν) : ℝ)
      let NSeq : ℕ → ℕ := fun m => mixedWireMod B_res C_res weight (kSeq m) (ℓSeq m)
      let hℓN : ∀ m, ℓSeq m ∣ NSeq m := fun m => ell_dvd_mixedWireMod _ _ _ _ _
      ∃ m₁ : ℕ, ∀ m : ℕ, m₁ ≤ m →
        let _ : Fact (Nat.Prime (ℓSeq m)) := ⟨hprime m⟩
        ∀ h ∈ adaptedAnnihilator (NSeq m) (ℓSeq m) (hℓN m) (ΔSeq m)
          (adaptedRowMod (ℓSeq m) (D_adapt m) (colVecZ m)),
          h ≠ 0 → mixedBoxSide B_res weight (kSeq m) < torusDist h 0)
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
        exact le_trans (Real.one_le_rpow hℓ1 hν0.le) (Nat.le_ceil _)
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
           Nat.card B₁ = 2 ^ (2 * (sSeq m - tSeq m))))
    (hlinks :
      let kSeq : ℕ → ℝ := fun m => (Nat.ceil ((ℓSeq m : ℝ) ^ ν) : ℝ)
      let sSeq : ℕ → ℕ := fun m => Nat.floor (τ * Real.logb 2 (kSeq m))
      let NSeq : ℕ → ℕ := fun m => mixedWireMod B_res C_res weight (kSeq m) (ℓSeq m)
      have hk1 : ∀ m, 1 ≤ kSeq m := fun m => by
        have hℓ1 : (1 : ℝ) ≤ (ℓSeq m : ℝ) := by exact_mod_cast (hprime m).one_lt.le
        exact le_trans (Real.one_le_rpow hℓ1 hν0.le) (Nat.le_ceil _)
      let hℓN : ∀ m, ℓSeq m ∣ NSeq m := fun m => ell_dvd_mixedWireMod _ _ _ _ _
      let hsN : ∀ m, 2 ^ sSeq m ∣ NSeq m := fun m => pow2_floor_dvd_mixedWireMod hτB (hk1 m)
      let A_seq := MixedSubquotSeq.fullSeq (2 * n) NSeq
      let U_seq := MixedSubquotSeq.fullSeq (2 * d) NSeq
      let B0_seq := MixedSubquotSeq.fullSeq 2 NSeq
      let Δ_fin : ∀ m, AddSubgroup (Fin (2 * n) → ZMod (NSeq m)) :=
        fun m => (deltaEmbed (hℓN m) (ΔSeq m)).map (wireAmbientToFin n (NSeq m)).toAddMonoidHom
      let R_ref_fin : ∀ m, AddSubgroup (Fin (2 * n) → ZMod (NSeq m)) :=
        fun m => (dyadicAdaptedEmbed (hsN m) (bSeq m)).range.map
          (wireAmbientToFin n (NSeq m)).toAddMonoidHom
      let R_tr_fin : ∀ m, AddSubgroup (Fin (2 * n) → ZMod (NSeq m)) :=
        fun m => (dyadicTranslatedEmbed (hsN m) (γSeq m) (bSeq m)).range.map
          (wireAmbientToFin n (NSeq m)).toAddMonoidHom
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
      ∃ (hA : mt.A = real.realObj A_seq)
        (hColSrc : mt.W.prodObj (fun k => mt.ColSrc (c_ref k)) = real.realObj U_seq)
        (hColSrc_k : ∀ k : Fin d, mt.ColSrc (c_ref k) = real.realObj B0_seq)
        (hH1 : mt.H₁ = real.realObj (A_seq.subSeq (fun m => Δ_fin m ⊔ R_ref_fin m)
          (fun _ => bot_le) (fun _ => le_top)))
        (hH2 : mt.H₂ = real.realObj (A_seq.subSeq Δ_fin (fun _ => bot_le) (fun _ => le_top)))
        (hH1' : mt.H₁' = real.realObj (A_seq.subSeq (fun m => Δ_fin m ⊔ R_tr_fin m)
          (fun _ => bot_le) (fun _ => le_top)))
        (hH2' : mt.H₂' = real.realObj (A_seq.subSeq Δ_fin (fun _ => bot_le) (fun _ => le_top)))
        (hRowTgt : mt.RowTgt r_tr = real.realObj B0_seq)
        (hLowSub : mt.LowSub r_tr = real.realObj B1_seq),
        mt.W.castHom hH1 hA mt.incl₁ =
          real.realHom (A_seq.subIncl (fun m => Δ_fin m ⊔ R_ref_fin m) (fun _ => bot_le) (fun _ => le_top)) ∧
        mt.W.castHom hH2 hA mt.incl₂ =
          real.realHom (A_seq.subIncl Δ_fin (fun _ => bot_le) (fun _ => le_top)) ∧
        mt.W.castHom hH1' hA mt.incl₁' =
          real.realHom (A_seq.subIncl (fun m => Δ_fin m ⊔ R_tr_fin m) (fun _ => bot_le) (fun _ => le_top)) ∧
        mt.W.castHom hH2' hA mt.incl₂' =
          real.realHom (A_seq.subIncl Δ_fin (fun _ => bot_le) (fun _ => le_top)) ∧
        (∀ k : Fin d,
          mt.W.castHom (hColSrc_k k) hA (mt.colHom (c_ref k)) =
            real.realHom (singleColSeqHom (NSeq := NSeq) (fun m => bSeq m k))) ∧
        (∀ (Y : mt.W.Obj) (f : ∀ k : Fin d, mt.W.Hom (mt.ColSrc (c_ref k)) Y) (k : Fin d),
          mt.W.compHom (mt.W.castHom hColSrc rfl (mt.W.prodHom f))
            (real.realHom (colCoordInjSeqHom (d := d) (NSeq := NSeq) k)) =
          mt.W.castHom (hColSrc_k k) rfl (f k)) ∧
        (∀ (Y : mt.W.Obj) (g₁ g₂ : mt.W.Hom (real.realObj U_seq) Y),
          (∀ k : Fin d,
            mt.W.compHom g₁ (real.realHom (colCoordInjSeqHom (d := d) (NSeq := NSeq) k)) =
              mt.W.compHom g₂ (real.realHom (colCoordInjSeqHom (d := d) (NSeq := NSeq) k))) →
          g₁ = g₂) ∧
        mt.W.castHom hA hRowTgt (mt.rowHom r_tr) = real.realHom lam_fin ∧
        mt.W.castHom hLowSub hRowTgt (mt.lowIncl r_tr) =
          real.realHom (B0_seq.subIncl B1_fin (fun _ => bot_le) (fun _ => le_top)) ∧
        (∃ (pg : PreQuotientSourceMarkerGrading mt.W
            (mt.W.prodObj (fun k => mt.ColSrc (c_ref k))) d
            (fun m => mixedBoxSide B_res weight (kSeq m))
            (fun m => mixedBoxCount C_res weight (kSeq m) (ℓSeq m))
            (fun _ => Nat.pow_pos Nat.zero_lt_two)
            (fun m => Nat.mul_pos (Nat.pow_pos Nat.zero_lt_two) (hprime m).pos)
            (fun m => Real.log (kSeq m)))
          (UProdState : ℕ → Type)
          (uProdDist : ∀ m, UProdState m → UProdState m → ℝ)
          (uHybrid : ∀ m, Fin (d + 1) → UProdState m)
          (QuotState : ∀ m, AddSubgroup (Fin (2 * d) → ZMod (NSeq m)) → Type)
          (quotDist : ∀ m K, QuotState m K → QuotState m K → ℝ)
          (quotLen : ∀ m K, QuotState m K → ℝ)
          (C_qLen : ℝ)
          (gradeQuot : ∀ (m : ℕ) (K : AddSubgroup (Fin (2 * d) → ZMod (NSeq m))),
            (((Fin (2 * d) → ZMod (NSeq m)) ⧸ pontryaginAnnihilator K) →
              (Fin (2 * d) → ZMod (NSeq m))) →
            UProdState m → QuotState m K)
          (uProdRep : (∀ m, UProdState m) →
            mt.W.State (mt.W.prodObj (fun k => mt.ColSrc (c_ref k))) → Prop)
          (quotRep : ∀ (K : ∀ m, AddSubgroup (Fin (2 * d) → ZMod (NSeq m))),
            (∀ m, QuotState m (K m)) →
            mt.W.State (real.realObj (U_seq.quotSeq K (fun _ => bot_le) (fun _ => le_top))) →
            Prop),
          (0 ≤ C_qLen) ∧
          (∀ m s, uProdDist m s s = 0) ∧
          (∀ m s₁ s₂ s₃, uProdDist m s₁ s₃ ≤ uProdDist m s₁ s₂ + uProdDist m s₂ s₃) ∧
          (∀ (m : ℕ) (k : Fin d),
            uProdDist m (uHybrid m k.castSucc) (uHybrid m k.succ) ≤
              mt.markerSeqDist (c_ref k) m) ∧
          uProdRep (fun m => uHybrid m 0) (mt.W.prodState (fun k => mt.markerState (c_ref k))) ∧
          (∀ (m : ℕ) (K : AddSubgroup (Fin (2 * d) → ZMod (NSeq m)))
            (x y : QuotState m K),
            |quotLen m K x - quotLen m K y| ≤ C_qLen * quotDist m K x y) ∧
          (∀ (m : ℕ) (K : AddSubgroup (Fin (2 * d) → ZMod (NSeq m)))
            (σ : ((Fin (2 * d) → ZMod (NSeq m)) ⧸ pontryaginAnnihilator K) →
              (Fin (2 * d) → ZMod (NSeq m))),
            (∀ z, QuotientAddGroup.mk (s := pontryaginAnnihilator K) (σ z) = z) →
            ∀ s₁ s₂ : UProdState m,
              quotDist m K (gradeQuot m K σ s₁) (gradeQuot m K σ s₂) ≤ uProdDist m s₁ s₂) ∧
          (∀ (K : ∀ m, AddSubgroup (Fin (2 * d) → ZMod (NSeq m)))
            (x : ∀ m, QuotState m (K m))
            (R : mt.W.State (real.realObj
              (U_seq.quotSeq K (fun _ => bot_le) (fun _ => le_top)))),
            quotRep K x R →
            Filter.Tendsto (fun m => quotLen m (K m) (x m))
              (mt.U_col : Filter ℕ) (nhds (mt.W.size R))) ∧
          (∀ (K : ∀ m, AddSubgroup (Fin (2 * d) → ZMod (NSeq m)))
            (σ : ∀ m, ((Fin (2 * d) → ZMod (NSeq m)) ⧸ pontryaginAnnihilator (K m)) →
              (Fin (2 * d) → ZMod (NSeq m))),
            (∀ m z, QuotientAddGroup.mk (s := pontryaginAnnihilator (K m)) (σ m z) = z) →
            ∀ (u : ∀ m, UProdState m)
              (J : mt.W.State (mt.W.prodObj (fun k => mt.ColSrc (c_ref k)))),
              uProdRep u J →
              ∃ R : mt.W.State (real.realObj
                (U_seq.quotSeq K (fun _ => bot_le) (fun _ => le_top))),
                quotRep K (fun m => gradeQuot m (K m) (σ m) (u m)) R ∧
                (∀ Z : mt.W.State (real.realObj
                    (U_seq.quotSeq K (fun _ => bot_le) (fun _ => le_top))),
                  mt.W.Arrow
                    (mt.W.castHom hColSrc.symm rfl
                      (real.realHom (U_seq.quotMk K (fun _ => bot_le) (fun _ => le_top))))
                    J Z →
                  mt.W.le R Z)) ∧
          (∀ (m : ℕ) (K : AddSubgroup (Fin (2 * d) → ZMod (NSeq m)))
            (σ : ((Fin (2 * d) → ZMod (NSeq m)) ⧸ pontryaginAnnihilator K) →
              (Fin (2 * d) → ZMod (NSeq m))),
            (∀ z, QuotientAddGroup.mk (s := pontryaginAnnihilator K) (σ z) = z) →
            quotLen m K (gradeQuot m K σ (uHybrid m (Fin.last d))) =
              pg.quotGrade m (pontryaginAnnihilator K) σ
                (fun x => prodMixedDigitStep d
                  (Nat.floor (B_res * Real.logb 2 (kSeq m)))
                  (Nat.floor (C_res * Real.logb 2 (kSeq m)))
                  (Nat.floor (((weight : ℝ) / 2) * Real.logb 2 (kSeq m)))
                  (ℓSeq m) (hprime m).pos
                  ((colProdToHalfFin d (NSeq m)).symm x))))) :
    False := by
  rcases hlinks with
    ⟨hA, hColSrc, hColSrc_k, hH1, hH2, hH1', hH2', hRowTgt, hLowSub,
     hincl1_eq, hincl2_eq, hincl1'_eq, hincl2'_eq, hcol_k, hcoprod_beta, hcoprod_eta,
     hrowHom_eq, hlowIncl_eq, hpg⟩
  let kSeq' : ℕ → ℝ := fun m => (Nat.ceil ((ℓSeq m : ℝ) ^ ν) : ℝ)
  let sSeq' : ℕ → ℕ := fun m => Nat.floor (τ * Real.logb 2 (kSeq' m))
  let NSeq' : ℕ → ℕ := fun m => mixedWireMod B_res C_res weight (kSeq' m) (ℓSeq m)
  have hcolHom_eq :
      mt.W.castHom hColSrc hA (mt.W.prodHom (fun k => mt.colHom (c_ref k))) =
        real.realHom (adaptedColSeqHom (NSeq := NSeq') bSeq) :=
    castHom_prodHom_eq_adaptedColSeqHom real bSeq (fun k => mt.colHom (c_ref k))
      hA hColSrc hColSrc_k hcol_k hcoprod_beta hcoprod_eta
  have hk1 : ∀ m, 1 ≤ kSeq' m := fun m => by
    have hℓ1 : (1 : ℝ) ≤ (ℓSeq m : ℝ) := by exact_mod_cast (hprime m).one_lt.le
    exact le_trans (Real.one_le_rpow hℓ1 hν0.le) (Nat.le_ceil _)
  let hℓN : ∀ m, ℓSeq m ∣ NSeq' m := fun m => ell_dvd_mixedWireMod _ _ _ _ _
  let hsN : ∀ m, 2 ^ sSeq' m ∣ NSeq' m := fun m => pow2_floor_dvd_mixedWireMod hτB (hk1 m)
  let A_seq := MixedSubquotSeq.fullSeq (2 * n) NSeq'
  let Δ_fin : ∀ m, AddSubgroup (Fin (2 * n) → ZMod (NSeq' m)) :=
    fun m => (deltaEmbed (hℓN m) (ΔSeq m)).map (wireAmbientToFin n (NSeq' m)).toAddMonoidHom
  let R_ref_fin : ∀ m, AddSubgroup (Fin (2 * n) → ZMod (NSeq' m)) :=
    fun m => (dyadicAdaptedEmbed (hsN m) (bSeq m)).range.map (wireAmbientToFin n (NSeq' m)).toAddMonoidHom
  let R_tr_fin : ∀ m, AddSubgroup (Fin (2 * n) → ZMod (NSeq' m)) :=
    fun m => (dyadicTranslatedEmbed (hsN m) (γSeq m) (bSeq m)).range.map (wireAmbientToFin n (NSeq' m)).toAddMonoidHom
  let imB_fin : ∀ m, AddSubgroup (Fin (2 * n) → ZMod (NSeq' m)) :=
    fun m => (adaptedColWireHom (N := NSeq' m) (bSeq m)).range.map (wireAmbientToFin n (NSeq' m)).toAddMonoidHom
  let AmodΔ_seq := A_seq.quotSeq Δ_fin (fun _ => bot_le) (fun _ => le_top)
  let qR_seq := AmodΔ_seq.subSeq (fun m => Δ_fin m ⊔ R_ref_fin m) (fun _ => le_sup_left) (fun _ => le_top)
  let D'_seq := AmodΔ_seq.subSeq (fun m => Δ_fin m ⊔ R_tr_fin m) (fun _ => le_sup_left) (fun _ => le_top)
  let AUmodΔ_seq := AmodΔ_seq.subSeq (fun m => Δ_fin m ⊔ imB_fin m) (fun _ => le_sup_left) (fun _ => le_top)
  let q : mt.W.Hom mt.A (real.realObj AmodΔ_seq) :=
    mt.W.castHom hA.symm rfl (real.realHom (A_seq.quotMk Δ_fin (fun _ => bot_le) (fun _ => le_top)))
  let q_AU : mt.W.Hom (mt.W.prodObj (fun k => mt.ColSrc (c_ref k))) (real.realObj AUmodΔ_seq) :=
    mt.W.castHom hColSrc.symm rfl (real.realHom (adaptedColQuotSeqHom (NSeq := NSeq') bSeq Δ_fin))
  let i_bar : mt.W.Hom (real.realObj AUmodΔ_seq) (real.realObj AmodΔ_seq) :=
    real.realHom (AmodΔ_seq.subIncl (fun m => Δ_fin m ⊔ imB_fin m) (fun _ => le_sup_left) (fun _ => le_top))
  let incl_qR := real.realHom (AmodΔ_seq.subIncl (fun m => Δ_fin m ⊔ R_ref_fin m)
    (fun _ => le_sup_left) (fun _ => le_top))
  let incl_D' := real.realHom (AmodΔ_seq.subIncl (fun m => Δ_fin m ⊔ R_tr_fin m)
    (fun _ => le_sup_left) (fun _ => le_top))
  let H_ann_fin : ∀ m, AddSubgroup (Fin (2 * d) → ZMod (NSeq' m)) :=
    adaptedColKerAnn (NSeq := NSeq') ℓSeq hℓN bSeq ΔSeq
  obtain ⟨hqAU_surj, hcomm_ref, ⟨qR_to_AU, hcomm_qR⟩, hH_eq_adapt, _hlog_AU, hH_logCard_tendsto⟩ :=
    real_lemma51_reference_packet_cast hB_res hC_res hν0 hτB ℓSeq hprime hgrow ΔSeq hrank_const
      D_adapt hcop2 hD_ndvd bSeq colVecZ hdual hΔ_le real
      (mt.W.prodHom (fun k => mt.colHom (c_ref k))) hA hColSrc hcolHom_eq
  have hH_sep_eventually :
      ∃ m₁ : ℕ, ∀ m : ℕ, m₁ ≤ m → ∀ h ∈ H_ann_fin m, h ≠ 0 →
        mixedBoxSide B_res weight (kSeq' m) < torusDist h 0 := by
    rcases hsep_adapt with ⟨m₁, hm₁⟩
    refine ⟨m₁, fun m hm h hh hne => ?_⟩
    have hh' : h ∈ adaptedAnnihilator (NSeq' m) (ℓSeq m) (hℓN m) (ΔSeq m)
        (@adaptedRowMod d n (ℓSeq m) ⟨hprime m⟩ (D_adapt m) (colVecZ m)) := by
      rwa [← hH_eq_adapt m]
    exact hm₁ m hm h hh' hne
  have hrScale_tendsto : ∀ R : ℝ, ∃ m₁ : ℕ, ∀ m : ℕ, m₁ ≤ m → R ≤ Real.log (kSeq' m) := by
    intro R
    rcases mt.hkSeq_tendsto (Real.exp R) with ⟨m₁, hm₁⟩
    refine ⟨m₁, fun m hm => ?_⟩
    have h := Real.log_le_log (Real.exp_pos R) ((hm₁ m hm).trans_eq (hmt_kSeq m))
    rwa [Real.log_exp] at h
  have hrScale_pos_eventually : ∃ m₂ : ℕ, ∀ m : ℕ, m₂ ≤ m → 0 < Real.log (kSeq' m) := by
    rcases hrScale_tendsto 1 with ⟨m₂, hm₂⟩
    exact ⟨m₂, fun m hm => lt_of_lt_of_le zero_lt_one (hm₂ m hm)⟩
  -- Derive pushforward hotness on `K_fin = ker(q ∘ B)` via the `d`-fold hybrid-product
  -- contraction (`dist_hybrid_zero_last_le_sum` + `sum_markerSeqDist_mul_eventually_le`),
  -- equal-kernel capacity transfer (`hH_logCard_tendsto` + `real_logCard_eq_of_equal_kerSub`),
  -- and common-ultrafilter (`mt.U_col`) representative quotient grading
  -- (`pushforward_hot_of_ultrafilter_quotient_grading`), then push forward along `U_seq / K_fin ↠ AUmodΔ_seq`!
  let U_seq' := MixedSubquotSeq.fullSeq (2 * d) NSeq'
  let K_fin : ∀ m, AddSubgroup (Fin (2 * d) → ZMod (NSeq' m)) :=
    fun m => U_seq'.kerSub (fun r =>
      (A_seq.quotMk Δ_fin (fun _ => bot_le) (fun _ => le_top) r).comp
        (adaptedColSeqHom (NSeq := NSeq') bSeq r)) m
  -- Transfer `W.logCard` from `AUmodΔ_seq` to `U_seq' / K_fin` via equal ambient kernels!
  have hker_AU_eq : ∀ m,
      U_seq'.kerSub (U_seq'.quotMk K_fin (fun _ => bot_le) (fun _ => le_top)) m =
        U_seq'.kerSub (adaptedColQuotSeqHom (NSeq := NSeq') bSeq Δ_fin) m := fun m =>
    (MixedSubquotSeq.kerSub_quotMk U_seq' K_fin (fun _ => bot_le) (fun _ => le_top) m).trans
      (kerSub_eq_of_comp_inj
        (adaptedColQuotSeqHom (NSeq := NSeq') bSeq Δ_fin)
        (AmodΔ_seq.subIncl (fun r => Δ_fin r ⊔ imB_fin r) (fun _ => le_sup_left) (fun _ => le_top))
        (fun r => (A_seq.quotMk Δ_fin (fun _ => bot_le) (fun _ => le_top) r).comp
          (adaptedColSeqHom (NSeq := NSeq') bSeq r))
        (AmodΔ_seq.subIncl_injective (fun r => Δ_fin r ⊔ imB_fin r) (fun _ => le_sup_left) (fun _ => le_top))
        (fun _ _ => rfl) m)
  have hlogCard_K_eq :
      mt.W.logCard (real.realObj (U_seq'.quotSeq K_fin (fun _ => bot_le) (fun _ => le_top))) =
        mt.W.logCard (real.realObj AUmodΔ_seq) :=
    real_logCard_eq_of_equal_kerSub real
      (U_seq'.quotMk K_fin (fun _ => bot_le) (fun _ => le_top))
      (adaptedColQuotSeqHom (NSeq := NSeq') bSeq Δ_fin)
      ⟨0, fun m _ => U_seq'.quotMk_surjective K_fin (fun _ => bot_le) (fun _ => le_top) m⟩
      ⟨0, fun m _ => (adaptedColQuotHom_surjective (bSeq m) (Δ_fin m)).comp
        (MixedSubquotSeq.fullSeqEquiv (2 * d) NSeq' m).symm.surjective⟩
      ⟨0, fun m _ => hker_AU_eq m⟩
  have hhot_K := hot_K_of_quotient_grading_link mt c_ref kSeq' ℓSeq hprime real hColSrc K_fin
    (real.realObj AUmodΔ_seq) hlogCard_K_eq hH_logCard_tendsto hH_sep_eventually
    hrScale_pos_eventually hrScale_tendsto hpg
  have hhot_AU :
      mt.W.pushforward q_AU (mt.W.prodState (fun k => mt.markerState (c_ref k))) =
        mt.W.hot (real.realObj AUmodΔ_seq) :=
    real_pushforward_hot_of_factorQuot real K_fin (fun _ => bot_le) (fun _ => le_top)
      (adaptedColQuotSeqHom (NSeq := NSeq') bSeq Δ_fin)
      (fun m => (adaptedColQuotHom_surjective (bSeq m) (Δ_fin m)).comp
        (MixedSubquotSeq.fullSeqEquiv (2 * d) NSeq' m).symm.surjective)
      (kerSub_le_of_comp_inj
        (adaptedColQuotSeqHom (NSeq := NSeq') bSeq Δ_fin)
        (AmodΔ_seq.subIncl (fun r => Δ_fin r ⊔ imB_fin r) (fun _ => le_sup_left) (fun _ => le_top))
        (fun r => (A_seq.quotMk Δ_fin (fun _ => bot_le) (fun _ => le_top) r).comp
          (adaptedColSeqHom (NSeq := NSeq') bSeq r))
        (AmodΔ_seq.subIncl_injective (fun r => Δ_fin r ⊔ imB_fin r) (fun _ => le_sup_left) (fun _ => le_top))
        (fun _ _ => rfl))
      hColSrc (mt.W.prodState (fun k => mt.markerState (c_ref k))) hhot_K
  obtain ⟨lam_bar, f₁, hcomm_lam, hf₁_surj, hcomm_tr, hlog_qR_eq, hlog_D'_eq, hlog_B1_eq⟩ :=
    real_lemma51_translated_square_cast hν0 hτB lam ℓSeq hprime D_adapt hcop2 bSeq colVecZ hdual
      ΔSeq γSeq tSeq m₀ real (mt.rowHom r_tr) (mt.lowIncl r_tr) hA hRowTgt hLowSub
      hrowHom_eq hlowIncl_eq hlim_qR_num hlim_B1_num hseq_fac
  obtain ⟨_, σ₁, σ₂, hmeas₁, hmeas₂, hcol, hrow⟩ := thm_4_3_c97 mt
  have harrow_J : mt.W.Arrow (mt.W.prodHom (fun k => mt.colHom (c_ref k)))
      (mt.W.prodState (fun k => mt.markerState (c_ref k))) (mt.limState₁ σ₁) :=
    mt.W.arrow_prod _ _ _ (fun k => (hcol (c_ref k)).1)
  have hrow_tr := hrow r_tr
  have hcold_B1 : mt.W.size (mt.W.restrict (mt.lowIncl r_tr) (mt.rowState r_tr)) ≤ 0 := by
    rw [hrow_tr.2.2, mt.W.size_cold]
  obtain ⟨hq_surj, hincl_qR, hsplit₁⟩ :=
    real_quotient_flag_size_sub_cast real A_seq Δ_fin (fun m => Δ_fin m ⊔ R_ref_fin m)
      (fun _ => bot_le) (fun _ => le_sup_left) (fun _ => le_top)
      mt.incl₁ mt.incl₂ hA hH1 hH2 hincl1_eq hincl2_eq (mt.limState₁ σ₁)
  obtain ⟨_, hincl_D', hsplit₂⟩ :=
    real_quotient_flag_size_sub_cast real A_seq Δ_fin (fun m => Δ_fin m ⊔ R_tr_fin m)
      (fun _ => bot_le) (fun _ => le_sup_left) (fun _ => le_top)
      mt.incl₁' mt.incl₂' hA hH1' hH2' hincl1'_eq hincl2'_eq (mt.limState₂ σ₂)
  exact lemma51_wire_two_residue_contradiction mt.W hτ0
    mt.A (real.realObj AmodΔ_seq) (real.realObj AUmodΔ_seq) (real.realObj qR_seq) (real.realObj D'_seq)
    mt.H₁ mt.H₂ mt.H₁' mt.H₂'
    (mt.W.prodObj (fun k => mt.ColSrc (c_ref k))) (mt.RowTgt r_tr) (mt.LowSub r_tr)
    (mt.limState₁ σ₁) (mt.limState₂ σ₂)
    (mt.W.prodState (fun k => mt.markerState (c_ref k))) (mt.rowState r_tr)
    mt.incl₁ mt.incl₂ mt.incl₁' mt.incl₂'
    q hq_surj incl_qR hincl_qR incl_D' hincl_D'
    (mt.W.prodHom (fun k => mt.colHom (c_ref k))) q_AU hqAU_surj i_bar qR_to_AU
    (mt.rowHom r_tr) lam_bar (mt.lowIncl r_tr) (mt.hlowIncl r_tr) f₁ hf₁_surj
    hlog_qR_eq hlog_D'_eq hlog_B1_eq
    hmeas₁ hmeas₂ hsplit₁ hsplit₂
    harrow_J hcomm_ref hcomm_qR hhot_AU
    hrow_tr.2.1 hcomm_lam hcomm_tr hcold_B1

/-- In Lemma 5.1 (`StableKernelInputFromTorusSeparation`), computes the exact limiting value
`colBoxRate = 2 * (C_res + 1 / ν) - weight` for `Q_box m = mixedBoxCount C_res weight (kSeq m) (ℓSeq m)`. -/
theorem lem_5_1_colBoxRate_eq
    {mt : MixedTransportInputC97} {C_res ν colBoxRate : ℝ} {weight : ℕ}
    (hC_res : (weight : ℝ) / 2 < C_res) (hν : 0 < ν)
    (ℓSeq : ℕ → ℕ) (hprime : ∀ m, Nat.Prime (ℓSeq m))
    (hgrow : ∀ M : ℕ, ∃ m₀ : ℕ, ∀ m, m₀ ≤ m → M ≤ ℓSeq m)
    (hkSeq : mt.kSeq = fun m => (Nat.ceil ((ℓSeq m : ℝ) ^ ν) : ℝ))
    (hQbox : ∀ m, mt.Q_box m = mixedBoxCount C_res weight (mt.kSeq m) (ℓSeq m))
    (hcolBoxRate_tendsto :
      Filter.Tendsto (fun m => 2 * Real.log (mt.Q_box m : ℝ) / Real.log (mt.kSeq m))
        Filter.atTop (nhds colBoxRate)) :
    colBoxRate = 2 * (C_res + 1 / ν) - (weight : ℝ) := by
  have ht₂ := tendsto_two_log_mixedBoxCount_div_log hC_res hν ℓSeq hprime hgrow
  have ht₁' : Filter.Tendsto
      (fun m => 2 * Real.log (mixedBoxCount C_res weight
        (Nat.ceil ((ℓSeq m : ℝ) ^ ν) : ℝ) (ℓSeq m) : ℝ) /
        Real.log (Nat.ceil ((ℓSeq m : ℝ) ^ ν) : ℝ))
      Filter.atTop (nhds colBoxRate) := by
    refine hcolBoxRate_tendsto.congr fun m => ?_
    rw [hQbox m, hkSeq]
  exact tendsto_nhds_unique ht₁' ht₂

/-- In Lemma 5.1 (`StableKernelInputFromTorusSeparation`), `mt.rowB r_tr = B_res` is uniquely
determined by `mt.row_aSeq r_tr`, `mt.hrow_a_tendsto r_tr`, and `mt.hkSeq_tendsto`. -/
theorem lem_5_1_rowB_eq
    (mt : MixedTransportInputC97) (r_tr : mt.RowIdx) {B_res : ℝ} (hB_nn : 0 ≤ B_res)
    (hrowA : mt.row_aSeq r_tr = fun m => Nat.floor (B_res * Real.logb 2 (mt.kSeq m))) :
    mt.rowB r_tr = B_res := by
  have hk_grow : ∀ R : ℝ, ∃ m₀ : ℕ, ∀ m, m₀ ≤ m → R ≤ Real.log (mt.kSeq m) := by
    intro R
    rcases mt.hkSeq_tendsto (Real.exp R) with ⟨m₀, hm₀⟩
    exact ⟨m₀, fun m hm => by
      have h := Real.log_le_log (Real.exp_pos R) (hm₀ m hm)
      rwa [Real.log_exp] at h⟩
  have h1 := mt.hrow_a_tendsto r_tr
  rw [hrowA] at h1
  exact tendsto_nhds_unique h1 (tendsto_floor_logb_mul_log2_div_log hB_nn hk_grow)

/-- In Lemma 5.1 (`StableKernelInputFromTorusSeparation`), `mt.rowC r_tr = C_res` is uniquely
determined by `mt.row_bSeq r_tr`, `mt.hrow_b_tendsto r_tr`, and `mt.hkSeq_tendsto`. -/
theorem lem_5_1_rowC_eq
    (mt : MixedTransportInputC97) (r_tr : mt.RowIdx) {C_res : ℝ} (hC_nn : 0 ≤ C_res)
    (hrowBseq : mt.row_bSeq r_tr = fun m => Nat.floor (C_res * Real.logb 2 (mt.kSeq m))) :
    mt.rowC r_tr = C_res := by
  have hk_grow : ∀ R : ℝ, ∃ m₀ : ℕ, ∀ m, m₀ ≤ m → R ≤ Real.log (mt.kSeq m) := by
    intro R
    rcases mt.hkSeq_tendsto (Real.exp R) with ⟨m₀, hm₀⟩
    exact ⟨m₀, fun m hm => by
      have h := Real.log_le_log (Real.exp_pos R) (hm₀ m hm)
      rwa [Real.log_exp] at h⟩
  have h1 := mt.hrow_b_tendsto r_tr
  rw [hrowBseq] at h1
  exact tendsto_nhds_unique h1 (tendsto_floor_logb_mul_log2_div_log hC_nn hk_grow)

/-- Concrete algebraic equality between `mixedLowBinSub a b (s - t) ℓ` and the two-copy
`lowDigitSubgroupOne s t (2^(a+b) * ℓ)` subgroup whenever `s - t ≤ a` and `0 < ℓ`. -/
private theorem mixedLowBinSub_eq_lowDigitSubgroupOne_prod
    {a b s t ℓ : ℕ} (hℓ : 0 < ℓ) (hst_le : s - t ≤ a) :
    mixedLowBinSub a b (s - t) ℓ =
      ((lowDigitSubgroupOne s t (2 ^ (a + b) * ℓ)).prod
        (lowDigitSubgroupOne s t (2 ^ (a + b) * ℓ))).map
        (zmodProdToFin (2 ^ (a + b) * ℓ)).toAddMonoidHom := by
  set N : ℕ := 2 ^ (a + b) * ℓ
  set d : ℕ := 2 ^ (s - t)
  have hN_pos : 0 < N := Nat.mul_pos (Nat.pow_pos Nat.zero_lt_two) hℓ
  have : NeZero N := ⟨hN_pos.ne'⟩
  have hd_pos : 0 < d := Nat.pow_pos Nat.zero_lt_two
  have hdN : d ∣ N :=
    dvd_mul_of_dvd_left (Nat.pow_dvd_pow 2 (le_trans hst_le (Nat.le_add_right a b))) ℓ
  have hone : ∀ y : ZMod N, d • y = 0 ↔ y ∈ lowDigitSubgroupOne s t N := by
    intro y
    constructor
    · intro hy
      change y ∈ AddSubgroup.zmultiples ((N / d : ℕ) : ZMod N)
      rw [AddSubgroup.mem_zmultiples_iff]
      have hcast : ((d * y.val : ℕ) : ZMod N) = 0 := by
        rw [Nat.cast_mul, ZMod.natCast_zmod_val, ← nsmul_eq_mul]
        exact hy
      have hdvd : N ∣ d * y.val := (ZMod.natCast_eq_zero_iff (d * y.val) N).mp hcast
      have hNd : d * (N / d) = N := Nat.mul_div_cancel' hdN
      have hdvd' : d * (N / d) ∣ d * y.val := by rwa [hNd]
      rcases (Nat.mul_dvd_mul_iff_left hd_pos).mp hdvd' with ⟨q, hq⟩
      refine ⟨(q : ℤ), ?_⟩
      rw [zsmul_eq_mul, Int.cast_natCast, ← Nat.cast_mul, mul_comm q (N / d), ← hq,
        ZMod.natCast_zmod_val]
    · intro hy
      change y ∈ AddSubgroup.zmultiples ((N / d : ℕ) : ZMod N) at hy
      rw [AddSubgroup.mem_zmultiples_iff] at hy
      rcases hy with ⟨k, rfl⟩
      rw [smul_comm, nsmul_eq_mul, ← Nat.cast_mul, Nat.mul_div_cancel' hdN,
        ZMod.natCast_self, smul_zero]
  ext x
  simp only [AddSubgroup.mem_map, AddSubgroup.mem_prod, AddEquiv.coe_toAddMonoidHom]
  constructor
  · intro hx
    have hmin : min (s - t) a = s - t := min_eq_left hst_le
    change (2 ^ min (s - t) a : ℕ) • x = 0 at hx
    rw [hmin] at hx
    refine ⟨(x 0, x 1), ⟨(hone (x 0)).mp (congrFun hx 0), (hone (x 1)).mp (congrFun hx 1)⟩, ?_⟩
    funext k
    fin_cases k <;> rfl
  · rintro ⟨⟨y₀, y₁⟩, ⟨hy₀, hy₁⟩, rfl⟩
    have hmin : min (s - t) a = s - t := min_eq_left hst_le
    change (2 ^ min (s - t) a : ℕ) • zmodProdToFin N (y₀, y₁) = 0
    rw [hmin]
    funext k
    fin_cases k
    · exact (hone y₀).mpr hy₀
    · exact (hone y₁).mpr hy₁

/-- `rowVecSeqHom` evaluated on the coordinate coefficients `lam (Pi.single i 1)` equals `lam_fin`. -/
private theorem rowVecSeqHom_lam_eq_lam_fin {n : ℕ} {NSeq : ℕ → ℕ}
    (lam : (Fin n → ℤ) →ₗ[ℤ] ℤ) (m : ℕ) :
    rowVecSeqHom (NSeq := NSeq) (fun _ i => lam (Pi.single i 1)) m =
      ((MixedSubquotSeq.fullSeqEquiv 2 NSeq m).toAddMonoidHom.comp
        (zmodProdToFin (NSeq m)).toAddMonoidHom).comp
        ((lamWireHom lam).comp
          ((wireAmbientToFin n (NSeq m)).symm.toAddMonoidHom.comp
            (MixedSubquotSeq.fullSeqEquiv (2 * n) NSeq m).symm.toAddMonoidHom)) := by
  apply AddMonoidHom.ext
  intro x
  unfold rowVecSeqHom lamWireHom
  simp only [AddMonoidHom.comp_apply, AddEquiv.coe_toAddMonoidHom]
  congr 1

/-- Transport `mt.hcolHom_real` across `FiniteWireSeqRealization.castMod` and `hAmbDim`. -/
private theorem castMod_singleCol_eq {W : WireOrderSystem} {k₁ k₂ : ℕ → ℝ} {N₁ N₂ : ℕ → ℕ}
    {n₁ n₂ : ℕ} (hk : k₁ = k₂) (hN : N₁ = N₂) (hn : n₁ = n₂)
    (colReal : FiniteWireSeqRealization W k₁ N₁)
    {C A : W.Obj} (hC : C = colReal.realObj (MixedSubquotSeq.fullSeq 2 N₁))
    (hA : A = colReal.realObj (MixedSubquotSeq.fullSeq (2 * n₁) N₁))
    (f : W.Hom C A)
    (v₁ : ℕ → Fin n₁ → ℤ) (v₂ : ℕ → Fin n₂ → ℤ)
    (hv : ∀ m (i : Fin n₂), v₁ m (Fin.cast hn.symm i) = v₂ m i)
    (hf : W.castHom hC hA f = colReal.realHom (singleColSeqHom (NSeq := N₁) v₁)) :
    let real := colReal.castMod hk hN
    have hC' : C = real.realObj (MixedSubquotSeq.fullSeq 2 N₂) :=
      hC.trans (FiniteWireSeqRealization.castMod_realObj_fullSeq hk hN colReal rfl).symm
    have hA' : A = real.realObj (MixedSubquotSeq.fullSeq (2 * n₂) N₂) :=
      hA.trans (FiniteWireSeqRealization.castMod_realObj_fullSeq hk hN colReal (congrArg (2 * ·) hn)).symm
    W.castHom hC' hA' f = real.realHom (singleColSeqHom (NSeq := N₂) v₂) := by
  subst hk; subst hN; subst hn
  have hv_eq : v₁ = v₂ := funext fun m => funext fun i => hv m i
  subst hv_eq
  exact hf

/-- Transport `mt.hRowTgt_real` and `mt.hrowHom_real` across `FiniteWireSeqRealization.castMod`. -/
private theorem castMod_rowHom_eq {W : WireOrderSystem} {k₁ k₂ : ℕ → ℝ} {N₁ N₂ : ℕ → ℕ}
    {n₁ n₂ : ℕ} (hk : k₁ = k₂) (hN : N₁ = N₂) (hn : n₁ = n₂)
    (real : FiniteWireSeqRealization W k₁ N₁)
    {A RowTgt : W.Obj}
    (hA_row : A = (real.castMod hk hN).realObj (MixedSubquotSeq.fullSeq (2 * n₂) N₂))
    (hA : A = real.realObj (MixedSubquotSeq.fullSeq (2 * n₁) N₁))
    (hRowTgt_row : RowTgt = (real.castMod hk hN).realObj (MixedSubquotSeq.fullSeq 2 N₂))
    (f : W.Hom A RowTgt)
    (v₁ : ℕ → Fin n₁ → ℤ) (v₂ : ℕ → Fin n₂ → ℤ)
    (hv : ∀ m (i : Fin n₁), v₂ m (Fin.cast hn i) = v₁ m i)
    (hf : W.castHom hA_row hRowTgt_row f =
      (real.castMod hk hN).realHom (rowVecSeqHom (NSeq := N₂) v₂)) :
    ∃ hRowTgt : RowTgt = real.realObj (MixedSubquotSeq.fullSeq 2 N₁),
      W.castHom hA hRowTgt f = real.realHom (rowVecSeqHom (NSeq := N₁) v₁) := by
  subst hk; subst hN; subst hn
  have hv_eq : v₂ = v₁ := funext fun m => funext fun i => hv m i
  subst hv_eq
  exact ⟨hRowTgt_row, hf⟩

/-- Transport `mt.hLowSub_real` and `mt.hlowIncl_real` across `FiniteWireSeqRealization.castMod`
and the exact subgroup equality `mixedLowBinSub = lowDigitSubgroupOne^2`. -/
private theorem castMod_lowSub_eq {W : WireOrderSystem} {k₁ k₂ : ℕ → ℝ} {N₁ : ℕ → ℕ}
    (aSeq bSeq uSeq ℓSeq sSeq tSeq : ℕ → ℕ)
    (hk : k₁ = k₂)
    (hN : N₁ = fun m => 2 ^ (aSeq m + bSeq m) * ℓSeq m)
    (hℓ : ∀ m, 0 < ℓSeq m)
    (hu : ∀ m, uSeq m = sSeq m - tSeq m)
    (hst_le : ∀ m, sSeq m - tSeq m ≤ aSeq m)
    (real : FiniteWireSeqRealization W k₁ N₁)
    (rowReal : FiniteWireSeqRealization W k₂ (fun m => 2 ^ (aSeq m + bSeq m) * ℓSeq m))
    (hrowReal : rowReal = real.castMod hk hN)
    {LowSub RowTgt : W.Obj}
    (hLow_row : LowSub = rowReal.realObj
      ((MixedSubquotSeq.fullSeq 2 (fun m => 2 ^ (aSeq m + bSeq m) * ℓSeq m)).subSeq
        (fun m => mixedLowBinSub (aSeq m) (bSeq m) (uSeq m) (ℓSeq m))
        (fun _ => bot_le) (fun _ => le_top)))
    (hRow_row : RowTgt = rowReal.realObj
      (MixedSubquotSeq.fullSeq 2 (fun m => 2 ^ (aSeq m + bSeq m) * ℓSeq m)))
    (hRowTgt : RowTgt = real.realObj (MixedSubquotSeq.fullSeq 2 N₁))
    (f : W.Hom LowSub RowTgt)
    (hf : W.castHom hLow_row hRow_row f =
      rowReal.realHom
        ((MixedSubquotSeq.fullSeq 2 (fun m => 2 ^ (aSeq m + bSeq m) * ℓSeq m)).subIncl
          (fun m => mixedLowBinSub (aSeq m) (bSeq m) (uSeq m) (ℓSeq m))
          (fun _ => bot_le) (fun _ => le_top))) :
    let B1_fin : ∀ m, AddSubgroup (Fin 2 → ZMod (N₁ m)) :=
      fun m => ((lowDigitSubgroupOne (sSeq m) (tSeq m) (N₁ m)).prod
        (lowDigitSubgroupOne (sSeq m) (tSeq m) (N₁ m))).map
        (zmodProdToFin (N₁ m)).toAddMonoidHom
    ∃ hLow : LowSub = real.realObj
        ((MixedSubquotSeq.fullSeq 2 N₁).subSeq B1_fin (fun _ => bot_le) (fun _ => le_top)),
      W.castHom hLow hRowTgt f =
        real.realHom ((MixedSubquotSeq.fullSeq 2 N₁).subIncl B1_fin (fun _ => bot_le) (fun _ => le_top)) := by
  subst hrowReal; subst hk; subst hN
  have hu_eq : uSeq = fun m => sSeq m - tSeq m := funext hu
  subst hu_eq
  have hKeq : (fun m => mixedLowBinSub (aSeq m) (bSeq m) (sSeq m - tSeq m) (ℓSeq m)) =
      (fun m => ((lowDigitSubgroupOne (sSeq m) (tSeq m) (2 ^ (aSeq m + bSeq m) * ℓSeq m)).prod
        (lowDigitSubgroupOne (sSeq m) (tSeq m) (2 ^ (aSeq m + bSeq m) * ℓSeq m))).map
        (zmodProdToFin (2 ^ (aSeq m + bSeq m) * ℓSeq m)).toAddMonoidHom) :=
    funext fun m => mixedLowBinSub_eq_lowDigitSubgroupOne_prod (hℓ m) (hst_le m)
  refine ⟨by rwa [← hKeq], ?_⟩
  have hgen : ∀ (K₁ K₂ : ∀ m, AddSubgroup (Fin 2 → ZMod (2 ^ (aSeq m + bSeq m) * ℓSeq m)))
      (hK : K₁ = K₂)
      (hL₁ : LowSub = real.realObj ((MixedSubquotSeq.fullSeq 2 _).subSeq K₁ (fun _ => bot_le) (fun _ => le_top)))
      (hL₂ : LowSub = real.realObj ((MixedSubquotSeq.fullSeq 2 _).subSeq K₂ (fun _ => bot_le) (fun _ => le_top))),
      W.castHom hL₁ hRow_row f =
        real.realHom ((MixedSubquotSeq.fullSeq 2 _).subIncl K₁ (fun _ => bot_le) (fun _ => le_top)) →
      W.castHom hL₂ hRowTgt f =
        real.realHom ((MixedSubquotSeq.fullSeq 2 _).subIncl K₂ (fun _ => bot_le) (fun _ => le_top)) := by
    intro K₁ K₂ hK hL₁ hL₂ h; subst hK; exact h
  exact hgen _ _ hKeq hLow_row _ hf

/-- **C97 End-to-End Lemma 5.1 (Directly Consuming `C97_Lemma51SequenceBinding` &
`C97_FiniteWireRealization`):**
Proves two-prime rational subspace stability directly from `StableKernelInputFromTorusSeparation`
without delegating through the isolated-index `StableKernelInput` shell:
1. Chooses `(ν, τ)` obeying `0 < ν`, `ν * (B_res + w/2) < ε_gap / 2`, `0 < τ < min B_res (1 / (4 n^2))`;
2. Derives the subpower witness bound `|pBasis (i₀ m) (bSeq m (h_wit m))| ≤ ℓ_m^δ` from `hb_sub`
   and invokes `lemma51_sequence_min_and_factorization` (`C97_Lemma51SequenceBinding`) to select
   `(jSeq m, tSeq m)` over the whole adapted basis, derive `ht_sub`, prove `τ < 1`, prove exact
   orders `2^(2 d s_m)`, `2^(2 (s_m - t_m))` on `WireAmbient n (NSeq m)` and exact limits
   `2 d τ`, `2 τ`, `τ`;
3. Instantiates `concrete_galois_orbit_and_lifted_mass_bound` on `adaptedModSubgroup (bSeq m)`
   with `γ_H m` mapping to `γMat (jSeq m) mod 2^(s_m)`, identifying the embedded translate with
   `R'_m` and verifying `mt.δ m = liftedMass(P_ref m) = liftedMass(P_tr m) ≥ k_m^(-1/2+1/8)`;
4. Lifts the finite translated square `(lam_bar, f₁)` AND all three limiting orders
   `mt.W.logCard qR = 2 d τ`, `mt.W.logCard D' = 2 d τ`, and `mt.W.logCard (mt.LowSub r_tr) = 2 τ`
   via `real_lemma51_translated_square` (`real.realObj_logCard` + eventual cardinalities), and
   derives BOTH flag size-difference identities via `real_quotient_flag_size_sub` (`kerSub_quotMk`
   + `wire_quotient_kernel_size_sub`);
5. Derives ambient short-row exclusion, annihilator gap, strict box separation, and
   `J / Δ = hot AUmodΔ` via `ambient_short_row_excl_of_adapted`,
   `eventually_torusDist_ge_gap_and_box_sep`, `dist_hybrid_zero_last_le_sum` +
   `sum_markerSeqDist_mul_eventually_le` + `real_logCard_eq_of_equal_kerSub` +
   `pushforward_hot_of_ultrafilter_quotient_grading` (at `K_fin = ker(q ∘ B)` on `mt.U_col`),
   and surjective pushforward factorization `U_seq / K_fin ↠ AUmodΔ`;
6. Calls `thm_4_3_c97 mt` and `lemma51_wire_two_residue_contradiction` to derive `False`! -/
theorem lem_5_1_from_torus_separation
    {n : ℕ} (inp : StableKernelInputFromTorusSeparation n) :
    ∃ L₀ : ℕ, ∀ (ℓ : ℕ) [Fact ℓ.Prime], L₀ ≤ ℓ →
      ∀ (Δ : Submodule (ZMod ℓ) (Fin n → ZMod ℓ)),
        inp.IsGaloisStable ℓ Δ →
        (∀ w ∈ Δ, evalLinearMod ℓ inp.lam w = 0) →
        ∀ w ∈ Δ, w ∈ saturatedReduction (rowSpaceAnnihilator inp.rowSpace) ℓ := by
  classical
  by_contra hno
  push Not at hno
  -- Build an unbounded sequence of failing primes `ℓSeq m ≥ m + 3` and subspaces `ΔSeq m`
  have hex : ∀ m : ℕ, ∃ (ℓ : ℕ) (Δ : Submodule (ZMod ℓ) (Fin n → ZMod ℓ)),
      Nat.Prime ℓ ∧ m + 3 ≤ ℓ ∧ inp.IsGaloisStable ℓ Δ ∧
      (∀ w ∈ Δ, evalLinearMod ℓ inp.lam w = 0) ∧
      ¬ (∀ w ∈ Δ, w ∈ saturatedReduction (rowSpaceAnnihilator inp.rowSpace) ℓ) := by
    intro m
    obtain ⟨ℓ, hℓp, hℓge, Δ, hst, hlam, w, hw, hwnot⟩ := hno (m + 3)
    exact ⟨ℓ, Δ, hℓp.out, hℓge, hst, hlam, fun hall => hwnot (hall w hw)⟩
  let ℓSeq : ℕ → ℕ := fun m => Classical.choose (hex m)
  let ΔSeq : ∀ m, Submodule (ZMod (ℓSeq m)) (Fin n → ZMod (ℓSeq m)) :=
    fun m => Classical.choose (Classical.choose_spec (hex m))
  have hspec : ∀ m, Nat.Prime (ℓSeq m) ∧ m + 3 ≤ ℓSeq m ∧ inp.IsGaloisStable (ℓSeq m) (ΔSeq m) ∧
      (∀ w ∈ ΔSeq m, evalLinearMod (ℓSeq m) inp.lam w = 0) ∧
      ¬ (∀ w ∈ ΔSeq m, w ∈ saturatedReduction (rowSpaceAnnihilator inp.rowSpace) (ℓSeq m)) :=
    fun m => Classical.choose_spec (Classical.choose_spec (hex m))
  have hprime_all : ∀ m, Nat.Prime (ℓSeq m) := fun m => (hspec m).1
  have hgrow_all : ∀ M : ℕ, ∃ m₀ : ℕ, ∀ m, m₀ ≤ m → M ≤ ℓSeq m :=
    fun M => ⟨M, fun m hm => by have := (hspec m).2.1; omega⟩
  -- Step 0: CONSTRUCT the minimal constant-rank small container in Lean via `C97_SmallContainerDescent`!
  obtain ⟨r_const, d, ε_gap, η_gap, sub, D_adapt, bSeq, colVecZ, h_witSeq,
      hr_le, hd1, hdn, hε0, hε1, hη_gt, hη_lt1, hℓ_ge3, hsub_grow, hrank_const,
      hcop2, hD_ndvd, hdual, hb_sub, hrow_sub, hΔ_le, hadapt_excl, hwit_out, hlam_b⟩ :=
    exists_minimal_const_rank_small_container inp.lam inp.rowSpace ℓSeq ΔSeq hprime_all
      hgrow_all (fun m => (hspec m).2.2.2.1) (fun m => (hspec m).2.2.2.2)
  let m_D : ℕ := 0
  have hm_D : ∀ m, m_D ≤ m → ¬ (ℓSeq (sub m) ∣ D_adapt m) := fun m _ => hD_ndvd m
  have htransport := inp.hContainer_and_torus_sep ℓSeq ΔSeq hprime_all
    hgrow_all (fun m => (hspec m).2.2.1) (fun m => (hspec m).2.2.2.1)
    r_const d ε_gap η_gap sub D_adapt bSeq colVecZ
    hr_le hd1 hdn hε0 hε1 hη_gt hη_lt1 hℓ_ge3 hsub_grow hrank_const
    hcop2 hD_ndvd hdual hb_sub hrow_sub hΔ_le hadapt_excl hlam_b
  have hn1 : 1 ≤ n := le_trans hd1 hdn
  have hn_posR : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  -- Step 1: Choose `(ν, τ)` obeying Section 5.1's inequalities
  have hBw_pos : 0 < inp.B_res + (inp.weight : ℝ) / 2 := by
    have : (0 : ℝ) ≤ (inp.weight : ℝ) / 2 := by positivity
    linarith [inp.hB_res]
  let ν : ℝ := min 1 (ε_gap / (4 * (inp.B_res + (inp.weight : ℝ) / 2)))
  have hν0 : 0 < ν := lt_min zero_lt_one (by positivity)
  have hν_ub : ν * (inp.B_res + (inp.weight : ℝ) / 2) < ε_gap / 2 := by
    have h1 : ν ≤ ε_gap / (4 * (inp.B_res + (inp.weight : ℝ) / 2)) := min_le_right _ _
    have h2 : ν * (inp.B_res + (inp.weight : ℝ) / 2) ≤ ε_gap / 4 := by
      calc ν * (inp.B_res + (inp.weight : ℝ) / 2)
          ≤ (ε_gap / (4 * (inp.B_res + (inp.weight : ℝ) / 2))) *
              (inp.B_res + (inp.weight : ℝ) / 2) :=
            mul_le_mul_of_nonneg_right h1 hBw_pos.le
        _ = ε_gap / 4 := by
            have hne : inp.B_res * 2 + (inp.weight : ℝ) ≠ 0 := by linarith
            field_simp [hBw_pos.ne', hne]
    linarith
  let τ : ℝ := min (inp.B_res / 2) (1 / (8 * (n : ℝ) ^ 2))
  have hτ0 : 0 < τ := lt_min (by linarith [inp.hB_res]) (by positivity)
  have hτB : τ < inp.B_res := lt_of_le_of_lt (min_le_left _ _) (by linarith [inp.hB_res])
  have hτ_ub : τ * (4 * (n : ℝ) ^ 2) < 1 := by
    have h1 : τ ≤ 1 / (8 * (n : ℝ) ^ 2) := min_le_right _ _
    have h2 : τ * (4 * (n : ℝ) ^ 2) ≤ (1 / (8 * (n : ℝ) ^ 2)) * (4 * (n : ℝ) ^ 2) :=
      mul_le_mul_of_nonneg_right h1 (by positivity)
    have h3 : (1 / (8 * (n : ℝ) ^ 2)) * (4 * (n : ℝ) ^ 2) = 1 / 2 := by
      field_simp [hn_posR.ne']; ring
    linarith
  -- Step 2: Derive integral `ℚ`-spanning family `pBasis`, uniform `dyadicDenomExp`, witness index `i₀Seq m`,
  -- nonvanishing, and subpower bound `hwit_subpower` from `inp.hRowSpace_in_gamma_span_Q2` & `hb_sub`
  obtain ⟨numBasis, pBasis, dyadicDenomExp, _hpBasis_mem, hpBasis_sep, hSpan_dyadic⟩ :=
    rowSpace_integral_basis_and_dyadic_span inp.lam inp.rowSpace inp.γMat
      inp.hRowSpace_in_gamma_span_Q2
  let i₀Seq : ℕ → Fin numBasis := fun m =>
    Classical.choose (hpBasis_sep (bSeq m (h_witSeq m)) (hwit_out m))
  have hwit_ne : ∀ m, pBasis (i₀Seq m) (bSeq m (h_witSeq m)) ≠ 0 := fun m =>
    Classical.choose_spec (hpBasis_sep (bSeq m (h_witSeq m)) (hwit_out m))
  have hwit_subpower : ∀ δ : ℝ, 0 < δ → ∃ m₁ : ℕ, ∀ m, m₁ ≤ m →
      ((pBasis (i₀Seq m) (bSeq m (h_witSeq m))).natAbs : ℝ) ≤ (ℓSeq (sub m) : ℝ) ^ δ := by
    intro δ hδ
    let C_p : ℝ := 1 + Finset.univ.sum fun i : Fin numBasis =>
      Finset.univ.sum fun r : Fin n => ((pBasis i (Pi.single r 1)).natAbs : ℝ)
    have hCp_pos : 0 < C_p := by
      have : (0 : ℝ) ≤ Finset.univ.sum fun i : Fin numBasis =>
          Finset.univ.sum fun r : Fin n => ((pBasis i (Pi.single r 1)).natAbs : ℝ) :=
        Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => Nat.cast_nonneg _
      linarith
    obtain ⟨m_b, hm_b⟩ := hb_sub (δ / 2) (by linarith)
    have hCp_pow : ∃ M_p : ℕ, ∀ L : ℕ, M_p ≤ L → C_p ≤ (L : ℝ) ^ (δ / 2) := by
      have ht := Filter.tendsto_atTop_atTop.mp (tendsto_rpow_atTop (by linarith : 0 < δ / 2)) C_p
      rcases ht with ⟨B, hB⟩
      refine ⟨Nat.ceil (max B 1), fun L hL => ?_⟩
      have hLB : B ≤ (L : ℝ) :=
        le_trans (le_max_left _ _) (le_trans (Nat.le_ceil _) (by exact_mod_cast hL))
      exact hB (L : ℝ) hLB
    obtain ⟨M_p, hM_p⟩ := hCp_pow
    obtain ⟨m_p, hm_p⟩ := hsub_grow M_p
    refine ⟨max m_b m_p, fun m hm => ?_⟩
    have hm1 : m_b ≤ m := le_trans (le_max_left _ _) hm
    have hm2 : m_p ≤ m := le_trans (le_max_right _ _) hm
    have hℓ_pos : (0 : ℝ) < (ℓSeq (sub m) : ℝ) := by exact_mod_cast (hprime_all (sub m)).pos
    have hv_decomp : bSeq m (h_witSeq m) =
        Finset.univ.sum fun r : Fin n => (bSeq m (h_witSeq m) r) • Pi.single r (1 : ℤ) := by
      ext r; simp [Pi.single_apply]
    have hlin : pBasis (i₀Seq m) (bSeq m (h_witSeq m)) =
        Finset.univ.sum fun r : Fin n =>
          bSeq m (h_witSeq m) r * pBasis (i₀Seq m) (Pi.single r 1) := by
      conv_lhs => rw [hv_decomp]
      rw [map_sum]
      refine Finset.sum_congr rfl fun r _ => by rw [map_smul, smul_eq_mul]
    have habs_le : ((pBasis (i₀Seq m) (bSeq m (h_witSeq m))).natAbs : ℝ) ≤
        (Finset.univ.sum fun r : Fin n =>
          ((pBasis (i₀Seq m) (Pi.single r 1)).natAbs : ℝ)) *
          (ℓSeq (sub m) : ℝ) ^ (δ / 2) := by
      rw [hlin, Finset.sum_mul]
      have htri : |(Finset.univ.sum fun r : Fin n =>
          (bSeq m (h_witSeq m) r : ℝ) * (pBasis (i₀Seq m) (Pi.single r 1) : ℝ))| ≤
          Finset.univ.sum fun r : Fin n =>
            |(bSeq m (h_witSeq m) r : ℝ) * (pBasis (i₀Seq m) (Pi.single r 1) : ℝ)| :=
        Finset.abs_sum_le_sum_abs _ _
      have hnatAbs_real : ∀ z : ℤ, (z.natAbs : ℝ) = |(z : ℝ)| := fun z => by
        rw [← Int.cast_abs, Int.abs_eq_natAbs, Int.cast_natCast]
      have hcast_lhs : ((Finset.univ.sum fun r : Fin n =>
          bSeq m (h_witSeq m) r * pBasis (i₀Seq m) (Pi.single r 1)).natAbs : ℝ) =
          |(Finset.univ.sum fun r : Fin n =>
            (bSeq m (h_witSeq m) r : ℝ) * (pBasis (i₀Seq m) (Pi.single r 1) : ℝ))| := by
        rw [hnatAbs_real]; push_cast; rfl
      rw [hcast_lhs]
      refine htri.trans (Finset.sum_le_sum fun r _ => ?_)
      rw [abs_mul, mul_comm]
      have hb_r : |(bSeq m (h_witSeq m) r : ℝ)| ≤ (ℓSeq (sub m) : ℝ) ^ (δ / 2) := by
        rw [← hnatAbs_real]
        exact hm_b m hm1 (h_witSeq m) r
      have hp_r : |(pBasis (i₀Seq m) (Pi.single r 1) : ℝ)| =
          ((pBasis (i₀Seq m) (Pi.single r 1)).natAbs : ℝ) :=
        (hnatAbs_real _).symm
      rw [hp_r]
      exact mul_le_mul_of_nonneg_left hb_r (Nat.cast_nonneg _)
    have hsum_le_Cp : (Finset.univ.sum fun r : Fin n =>
        ((pBasis (i₀Seq m) (Pi.single r 1)).natAbs : ℝ)) ≤ C_p := by
      have hmem : (Finset.univ.sum fun r : Fin n =>
          ((pBasis (i₀Seq m) (Pi.single r 1)).natAbs : ℝ)) ≤
          Finset.univ.sum fun i : Fin numBasis =>
            Finset.univ.sum fun r : Fin n => ((pBasis i (Pi.single r 1)).natAbs : ℝ) :=
        Finset.single_le_sum
          (f := fun i : Fin numBasis =>
            Finset.univ.sum fun r : Fin n => ((pBasis i (Pi.single r 1)).natAbs : ℝ))
          (fun i _ => Finset.sum_nonneg fun _ _ => Nat.cast_nonneg _)
          (Finset.mem_univ (i₀Seq m))
      dsimp [C_p]; linarith
    calc ((pBasis (i₀Seq m) (bSeq m (h_witSeq m))).natAbs : ℝ)
        ≤ (Finset.univ.sum fun r : Fin n =>
            ((pBasis (i₀Seq m) (Pi.single r 1)).natAbs : ℝ)) * (ℓSeq (sub m) : ℝ) ^ (δ / 2) := habs_le
      _ ≤ C_p * (ℓSeq (sub m) : ℝ) ^ (δ / 2) :=
          mul_le_mul_of_nonneg_right hsum_le_Cp (Real.rpow_nonneg hℓ_pos.le _)
      _ ≤ (ℓSeq (sub m) : ℝ) ^ (δ / 2) * (ℓSeq (sub m) : ℝ) ^ (δ / 2) :=
          mul_le_mul_of_nonneg_right (hM_p (ℓSeq (sub m)) (hm_p m hm2)) (Real.rpow_nonneg hℓ_pos.le _)
      _ = (ℓSeq (sub m) : ℝ) ^ (δ / 2 + δ / 2) := (Real.rpow_add hℓ_pos _ _).symm
      _ = (ℓSeq (sub m) : ℝ) ^ δ := by congr 1; ring
  -- Step 3: Set up `kSeq`, `sSeq`, `NSeq` and invoke `lemma51_sequence_min_and_factorization`!
  let kSeq : ℕ → ℝ := fun m => (Nat.ceil ((ℓSeq (sub m) : ℝ) ^ ν) : ℝ)
  let sSeq : ℕ → ℕ := fun m => Nat.floor (τ * Real.logb 2 (kSeq m))
  let L₀ : ℕ → ℕ := fun m => mixedBoxSide inp.B_res inp.weight (kSeq m)
  let Q : ℕ → ℕ := fun m => mixedBoxCount inp.C_res inp.weight (kSeq m) (ℓSeq (sub m))
  let NSeq : ℕ → ℕ := fun m => mixedWireMod inp.B_res inp.C_res inp.weight (kSeq m) (ℓSeq (sub m))
  have hk1 : ∀ m, 1 ≤ kSeq m := fun m => by
    have hℓ1 : (1 : ℝ) ≤ (ℓSeq (sub m) : ℝ) := by exact_mod_cast (hprime_all (sub m)).one_lt.le
    exact le_trans (Real.one_le_rpow hℓ1 hν0.le) (Nat.le_ceil _)
  have hL₀ : ∀ m, 0 < L₀ m := fun _ => Nat.pow_pos Nat.zero_lt_two
  have hQ : ∀ m, 0 < Q m := fun m =>
    Nat.mul_pos (Nat.pow_pos Nat.zero_lt_two) (hprime_all (sub m)).pos
  have hN_pos : ∀ m, 0 < NSeq m := fun m => Nat.mul_pos (hQ m) (hL₀ m)
  have hℓN : ∀ m, ℓSeq (sub m) ∣ NSeq m := fun m => ell_dvd_mixedWireMod _ _ _ _ _
  have hsN : ∀ m, 2 ^ sSeq m ∣ NSeq m := fun m => pow2_floor_dvd_mixedWireMod hτB (hk1 m)
  obtain ⟨jSeq, tSeq, m₀, _hτ_lt1, _hsel_all, ht_sub, hlim_qR_num, hlim_B1_num, _hlim_low, hseq_fac⟩ :=
    lemma51_sequence_min_and_factorization (d := d) (n := n) hn1 inp.hdegE hν0 hτ0 hτB hτ_ub
      inp.lam pBasis inp.γMat inp.γInv inp.hγ_inv hSpan_dyadic
      (fun m => ℓSeq (sub m)) (fun m => hprime_all (sub m)) hsub_grow
      D_adapt hcop2 bSeq colVecZ hdual (fun m => ΔSeq (sub m)) (fun m => (hspec (sub m)).2.2.2.1)
      i₀Seq h_witSeq hwit_ne hwit_subpower NSeq hN_pos hℓN hsN
  have ht_sub_pure : ∀ δ : ℝ, 0 < δ → ∃ m₁ : ℕ, ∀ m, m₁ ≤ m →
      (tSeq m : ℝ) ≤ δ * Real.logb 2 (ℓSeq (sub m) : ℝ) := by
    intro δ hδ
    obtain ⟨m₁, hm₁⟩ := ht_sub (δ / 2) (by linarith)
    let K_exp : ℕ := Nat.ceil ((dyadicDenomExp : ℝ) / (δ / 2))
    obtain ⟨m₂, hm₂⟩ := hsub_grow (2 ^ K_exp)
    refine ⟨max m₁ m₂, fun m hm => ?_⟩
    have h1 := hm₁ m (le_trans (le_max_left _ _) hm)
    have h2 : (2 ^ K_exp : ℝ) ≤ (ℓSeq (sub m) : ℝ) := by exact_mod_cast hm₂ m (le_trans (le_max_right _ _) hm)
    have hlog_ge : (K_exp : ℝ) ≤ Real.logb 2 (ℓSeq (sub m) : ℝ) := by
      have hpow_pos : (0 : ℝ) < (2 : ℝ) ^ K_exp := by positivity
      have hle := Real.logb_le_logb_of_le (by norm_num : (1 : ℝ) < 2) hpow_pos h2
      rwa [Real.logb_pow, Real.logb_self_eq_one (by norm_num), mul_one] at hle
    have hD_le : (dyadicDenomExp : ℝ) ≤ (δ / 2) * (K_exp : ℝ) := by
      have hceil : (dyadicDenomExp : ℝ) / (δ / 2) ≤ (K_exp : ℝ) := Nat.le_ceil _
      rwa [div_le_iff₀ (by linarith : (0 : ℝ) < δ / 2), mul_comm] at hceil
    have hD_log : (dyadicDenomExp : ℝ) ≤ (δ / 2) * Real.logb 2 (ℓSeq (sub m) : ℝ) :=
      hD_le.trans (mul_le_mul_of_nonneg_left hlog_ge (by linarith))
    linarith
  -- Step 4: Pass the derived pure asymptotic `ht_sub_pure` (WITHOUT needing `dyadicDenomExp`) into `htransport`
  rcases htransport ν τ hν0 hν_ub hτ0 hτB hτ_ub jSeq tSeq m₀ ht_sub_pure
      (fun m hm => ⟨(hseq_fac m hm).1, (hseq_fac m hm).2.2.1⟩) with
    ⟨G, G', instG, instFG, instG', instFG', H_gal, π, ρ, γ_H,
     hH_idx, hπ_surj, hγH_eq, hmk_mt⟩
  -- Step 5: PROVE the concrete lifted-packet mass lower bound (for BOTH packets, `ε_mass = 1/8`)
  -- from `concrete_galois_orbit_and_lifted_mass_bound` and FEED IT INTO `hmk_mt` to produce `mt`!
  have hδ_lower_concrete :
      ∃ m₁ : ℕ, ∀ m, m₁ ≤ m →
        (kSeq m) ^ (-(1 : ℝ) / 2 + 1 / 8) ≤
          (Nat.card ((π m) ⁻¹' galRefPacket (H_gal m) (ρ m) (bSeq m)) : ℝ) /
            (Nat.card (G' m) : ℝ) ∧
        (kSeq m) ^ (-(1 : ℝ) / 2 + 1 / 8) ≤
          (Nat.card ((π m) ⁻¹' galTrPacket (H_gal m) (ρ m) (bSeq m) (γ_H m)) : ℝ) /
            (Nat.card (G' m) : ℝ) := by
    refine ⟨m₀, fun m hm => ?_⟩
    let _ := instG m; let _ := instFG m; let _ := instG' m; let _ := instFG' m
    have hc := concrete_galois_orbit_and_lifted_mass_bound (hsN m) (bSeq m) (inp.γMat (jSeq m))
      (H_gal m) (hH_idx m) (ρ m) (γ_H m) (hγH_eq m) (π m) (hπ_surj m)
    exact ⟨(hseq_fac m hm).2.2.2.1.trans hc.2.2.2.1, (hseq_fac m hm).2.2.2.1.trans hc.2.2.2.2⟩
  rcases hmk_mt hδ_lower_concrete with
    ⟨mt, c_ref, r_tr,
     hAmbDim, hmt_kSeq, hmt_Lbox, hmt_Qbox, hmt_rowA, hmt_rowBseq, hmt_rowEll,
     hColSrc, hH1, hH2, hH1', hH2',
     _hmt_ν, _hmt_ε, hmt_rowReal_eq, hmt_colVec, hmt_rowVec,
     _hmt_rowWeight, _hmt_rowLowRate, hmt_rowU,
     _hmt_P1, _hmt_P2, _hmt_δ,
     hincl1_eq, hincl2_eq, hincl1'_eq, hincl2'_eq, hcoprod_beta, hcoprod_eta, hpg⟩
  let hN_col : (fun m => mt.Q_box m * mt.L_box m) = NSeq :=
    funext fun m => by rw [hmt_Qbox m, hmt_Lbox m]; rfl
  let real : FiniteWireSeqRealization mt.W kSeq NSeq :=
    mt.colReal.castMod hmt_kSeq hN_col
  have hA : mt.A = real.realObj (MixedSubquotSeq.fullSeq (2 * n) NSeq) :=
    mt.hA_colReal.trans
      (FiniteWireSeqRealization.castMod_realObj_fullSeq hmt_kSeq hN_col
        mt.colReal (congrArg (2 * ·) hAmbDim)).symm
  have hColSrc_k : ∀ k : Fin d, mt.ColSrc (c_ref k) = real.realObj (MixedSubquotSeq.fullSeq 2 NSeq) :=
    fun k => (mt.hColSrc_real (c_ref k)).trans
      (FiniteWireSeqRealization.castMod_realObj_fullSeq hmt_kSeq hN_col mt.colReal rfl).symm
  have hcol_k : ∀ k : Fin d,
      mt.W.castHom (hColSrc_k k) hA (mt.colHom (c_ref k)) =
        real.realHom (singleColSeqHom (NSeq := NSeq) (fun m => bSeq m k)) := fun k =>
    castMod_singleCol_eq hmt_kSeq hN_col hAmbDim mt.colReal
      (mt.hColSrc_real (c_ref k)) mt.hA_colReal (mt.colHom (c_ref k))
      (mt.colVec (c_ref k)) (fun m => bSeq m k) (hmt_colVec k) (mt.hcolHom_real (c_ref k))
  let hN_row : NSeq = fun m => 2 ^ (mt.row_aSeq r_tr m + mt.row_bSeq r_tr m) * mt.row_ℓSeq r_tr m :=
    funext fun m => by
      rw [hmt_rowA, hmt_rowBseq, hmt_rowEll]
      exact mixedWireMod_eq_pow2_mul_ell
        (Nat.floor_mono (mul_le_mul_of_nonneg_right inp.hC_res.le
          (Real.logb_nonneg (by norm_num) (hk1 m))))
  have hA_row' : mt.A = (real.castMod hmt_kSeq.symm hN_row).realObj
      (MixedSubquotSeq.fullSeq (2 * mt.ambDim)
        (fun m => 2 ^ (mt.row_aSeq r_tr m + mt.row_bSeq r_tr m) * mt.row_ℓSeq r_tr m)) := by
    rw [← hmt_rowReal_eq]; exact mt.hA_rowReal r_tr
  have hRowTgt_row' : mt.RowTgt r_tr = (real.castMod hmt_kSeq.symm hN_row).realObj
      (MixedSubquotSeq.fullSeq 2
        (fun m => 2 ^ (mt.row_aSeq r_tr m + mt.row_bSeq r_tr m) * mt.row_ℓSeq r_tr m)) := by
    rw [← hmt_rowReal_eq]; exact mt.hRowTgt_real r_tr
  have hrowHom_row' : mt.W.castHom hA_row' hRowTgt_row' (mt.rowHom r_tr) =
      (real.castMod hmt_kSeq.symm hN_row).realHom (rowVecSeqHom (mt.rowVec r_tr)) := by
    have h := mt.hrowHom_real r_tr
    generalize_proofs at h ⊢
    revert hA_row' hRowTgt_row'
    rw [← hmt_rowReal_eq]
    intro _ _; exact h
  obtain ⟨hRowTgt, hrowHom_vec⟩ := castMod_rowHom_eq hmt_kSeq.symm hN_row hAmbDim.symm real
    hA_row' hA hRowTgt_row' (mt.rowHom r_tr) (fun _ i => inp.lam (Pi.single i 1))
    (mt.rowVec r_tr) hmt_rowVec hrowHom_row'
  have hrowHom_eq :
      mt.W.castHom hA hRowTgt (mt.rowHom r_tr) =
        real.realHom (fun m =>
          ((MixedSubquotSeq.fullSeqEquiv 2 NSeq m).toAddMonoidHom.comp
            (zmodProdToFin (NSeq m)).toAddMonoidHom).comp
            ((lamWireHom inp.lam).comp
              ((wireAmbientToFin n (NSeq m)).symm.toAddMonoidHom.comp
                (MixedSubquotSeq.fullSeqEquiv (2 * n) NSeq m).symm.toAddMonoidHom))) :=
    hrowHom_vec.trans (real.realHom_eventual_eq _ _ ⟨0, fun m _ => rowVecSeqHom_lam_eq_lam_fin inp.lam m⟩)
  obtain ⟨hLowSub, hlowIncl_eq⟩ := castMod_lowSub_eq
    (mt.row_aSeq r_tr) (mt.row_bSeq r_tr) (mt.row_uSeq r_tr) (mt.row_ℓSeq r_tr) sSeq tSeq
    hmt_kSeq.symm hN_row
    (fun m => mt.hrow_ℓ_pos r_tr m) hmt_rowU
    (fun m => by
      rw [hmt_rowA]
      exact le_trans (Nat.sub_le _ _)
        (Nat.floor_mono (mul_le_mul_of_nonneg_right hτB.le
          (Real.logb_nonneg (by norm_num) (hk1 m)))))
    real (mt.rowReal r_tr) hmt_rowReal_eq
    (mt.hLowSub_real r_tr) (mt.hRowTgt_real r_tr) hRowTgt (mt.lowIncl r_tr) (mt.hlowIncl_real r_tr)
  -- Step 6: Derive ambient short-row exclusion, annihilator gap, and strict box separation
  set δ_shr : ℝ := (η_gap - ε_gap) / 2
  have hδ_shr : 0 < δ_shr := by dsimp [δ_shr]; linarith
  rcases hb_sub δ_shr hδ_shr with ⟨m_b, hm_b⟩
  have hn_pow : ∃ M_n : ℕ, ∀ L : ℕ, M_n ≤ L → (n : ℝ) ≤ (L : ℝ) ^ δ_shr := by
    have ht := Filter.tendsto_atTop_atTop.mp (tendsto_rpow_atTop hδ_shr) (n : ℝ)
    rcases ht with ⟨B, hB⟩
    refine ⟨Nat.ceil (max B 1), fun L hL => ?_⟩
    have hLB : B ≤ (L : ℝ) :=
      le_trans (le_max_left _ _) (le_trans (Nat.le_ceil _) (by exact_mod_cast hL))
    exact hB (L : ℝ) hLB
  rcases hn_pow with ⟨M_n, hM_n⟩
  rcases hsub_grow M_n with ⟨m_n, hm_n⟩
  let m_amb : ℕ := max (max m_D m_b) m_n
  have hamb_ev : ∀ m, m_amb ≤ m →
      ∀ r_amb : Fin n → ℤ,
        (∀ i : Fin n, ((r_amb i).natAbs : ℝ) < (ℓSeq (sub m) : ℝ) ^ ε_gap) →
        (∀ w ∈ ΔSeq (sub m),
          Finset.univ.sum (fun i : Fin n => (r_amb i : ZMod (ℓSeq (sub m))) * w i) = 0) →
        ∀ j : Fin d,
          Finset.univ.sum (fun i : Fin n =>
            (r_amb i : ZMod (ℓSeq (sub m))) * (bSeq m j i : ZMod (ℓSeq (sub m)))) = 0 := by
    intro m hm
    have hm1 : m_D ≤ m := le_trans (le_max_left _ _) (le_trans (le_max_left _ _) hm)
    have hm2 : m_b ≤ m := le_trans (le_max_right _ _) (le_trans (le_max_left _ _) hm)
    have hm3 : m_n ≤ m := le_trans (le_max_right _ _) hm
    have : Fact (Nat.Prime (ℓSeq (sub m))) := ⟨hprime_all (sub m)⟩
    have hℓ_pos : (0 : ℝ) < (ℓSeq (sub m) : ℝ) := by exact_mod_cast (hprime_all (sub m)).pos
    have hshrink : (n : ℝ) * (ℓSeq (sub m) : ℝ) ^ δ_shr * (ℓSeq (sub m) : ℝ) ^ ε_gap ≤
        (ℓSeq (sub m) : ℝ) ^ η_gap := by
      calc (n : ℝ) * (ℓSeq (sub m) : ℝ) ^ δ_shr * (ℓSeq (sub m) : ℝ) ^ ε_gap
          ≤ (ℓSeq (sub m) : ℝ) ^ δ_shr * (ℓSeq (sub m) : ℝ) ^ δ_shr * (ℓSeq (sub m) : ℝ) ^ ε_gap := by
            gcongr
            exact hM_n (ℓSeq (sub m)) (hm_n m hm3)
        _ = (ℓSeq (sub m) : ℝ) ^ (δ_shr + δ_shr + ε_gap) := by
            rw [← Real.rpow_add hℓ_pos, ← Real.rpow_add hℓ_pos]
        _ = (ℓSeq (sub m) : ℝ) ^ η_gap := by congr 1; dsimp [δ_shr]; ring
    refine ambient_short_row_excl_of_adapted (Real.rpow_nonneg hℓ_pos.le _)
      (D_adapt m) (hm_D m hm1) (bSeq m) (colVecZ m) (hdual m)
      (hm_b m hm2) hshrink (ΔSeq (sub m)) (hΔ_le m) ?_
    intro a ha_norm ha_ann
    refine hadapt_excl m a ha_norm (fun w hw => ?_)
    have h1 := ha_ann w hw
    have hcoord : ∀ j : Fin d,
        adaptedCoordMap (adaptedRowMod (ℓSeq (sub m)) (D_adapt m) (colVecZ m)) w j =
        (D_adapt m : ZMod (ℓSeq (sub m)))⁻¹ *
          Finset.univ.sum (fun i : Fin n => (colVecZ m j i : ZMod (ℓSeq (sub m))) * w i) := by
      intro j
      simp only [adaptedCoordMap, adaptedRowMod, LinearMap.coe_mk, AddHom.coe_mk,
        Finset.mul_sum, mul_assoc]
    simpa [hcoord] using h1
  have hk_pos : ∀ m, 0 < kSeq m := fun m => lt_of_lt_of_le zero_lt_one (hk1 m)
  have hk_le_add1 : ∀ m, kSeq m ≤ (ℓSeq (sub m) : ℝ) ^ ν + 1 := fun m => by
    have hℓ_pos : (0 : ℝ) < (ℓSeq (sub m) : ℝ) := by exact_mod_cast (hprime_all (sub m)).pos
    exact (Nat.ceil_lt_add_one (Real.rpow_nonneg hℓ_pos.le _)).le
  have hsep_shift := eventually_torusDist_ge_gap_and_box_sep
    hε0 hε1 hν0 inp.hB_res hν_ub
    (fun m => ℓSeq (sub (m + m_amb)))
    (fun m => NSeq (m + m_amb))
    (fun m => D_adapt (m + m_amb))
    (fun m => hprime_all (sub (m + m_amb)))
    (fun m => hN_pos (m + m_amb))
    (fun m => hℓN (m + m_amb))
    (fun M => by
      rcases hsub_grow M with ⟨r₀, hr₀⟩
      exact ⟨r₀, fun m hm => hr₀ (m + m_amb) (Nat.le_trans hm (Nat.le_add_right m m_amb))⟩)
    ⟨0, fun m _ => hm_D (m + m_amb) (le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) (Nat.le_add_left _ _))⟩
    (fun m => kSeq (m + m_amb))
    (fun m => hk_pos (m + m_amb))
    (fun m => hk_le_add1 (m + m_amb))
    (fun m => bSeq (m + m_amb))
    (fun m => colVecZ (m + m_amb))
    (fun m => hdual (m + m_amb))
    (fun δ hδ => by
      rcases hrow_sub δ hδ with ⟨m₁, hm₁⟩
      exact ⟨m₁, fun m hm => hm₁ (m + m_amb) (Nat.le_trans hm (Nat.le_add_right m m_amb))⟩)
    (fun m => ΔSeq (sub (m + m_amb)))
    (fun m => hamb_ev (m + m_amb) (Nat.le_add_left _ _))
  have hsep_adapt :
      ∃ m₁ : ℕ, ∀ m : ℕ, m₁ ≤ m →
        let _ : Fact (Nat.Prime (ℓSeq (sub m))) := ⟨hprime_all (sub m)⟩
        ∀ h ∈ adaptedAnnihilator (NSeq m) (ℓSeq (sub m)) (hℓN m) (ΔSeq (sub m))
          (adaptedRowMod (ℓSeq (sub m)) (D_adapt m) (colVecZ m)),
          h ≠ 0 → L₀ m < torusDist h 0 := by
    rcases hsep_shift.2 with ⟨m_sep, hm_sep⟩
    refine ⟨m_sep + m_amb, fun m hm h hh hne => ?_⟩
    have hm_amb : m_amb ≤ m := le_trans (Nat.le_add_left _ _) hm
    have hsub_eq : (m - m_amb) + m_amb = m := Nat.sub_add_cancel hm_amb
    have hres := hm_sep (m - m_amb) (by omega)
    rw [hsub_eq] at hres
    exact hres h hh hne
  -- Step 7: Finish via `C97_FiniteWireRealization` (reference packet + translated square + flags)
  -- + `C97_IndependentGrading` + `thm_4_3_c97` + `lemma51_wire_two_residue_contradiction`!
  exact lem_5_1_wire_contradiction_from_real inp.hB_res inp.hC_res hν0 hτ0 hτB inp.lam
    (fun m => ℓSeq (sub m)) (fun m => hprime_all (sub m)) hsub_grow
    D_adapt hcop2 hD_ndvd bSeq colVecZ hdual
    (fun m => ΔSeq (sub m)) hrank_const hΔ_le (fun m => inp.γMat (jSeq m)) tSeq m₀
    mt (fun m => congrFun hmt_kSeq m) real c_ref r_tr hsep_adapt hlim_qR_num hlim_B1_num
    (fun m hm => by
      obtain ⟨_, _, hcop, _, hfac⟩ := hseq_fac m hm
      obtain ⟨lb, f1, h1, h2, h3, h4, h5, _⟩ := hfac
      exact ⟨hcop, lb, f1, h1, h2, h3, h4, h5⟩)
    ⟨hA, hColSrc, hColSrc_k, hH1, hH2, hH1', hH2', hRowTgt, hLowSub,
     hincl1_eq, hincl2_eq, hincl1'_eq, hincl2'_eq, hcol_k, hcoprod_beta, hcoprod_eta,
     hrowHom_eq, hlowIncl_eq, hpg⟩

/-- Adapter transporting the directly-proved `lem_5_1_from_torus_separation` across the frozen
`StableKernelInput` boundary for downstream `ResidualEquationsInputFromBlockProj`. -/
noncomputable def StableKernelInputFromTorusSeparation.toStableKernelInput
    {n : ℕ} (inp : StableKernelInputFromTorusSeparation n) : StableKernelInput n :=
  let hEx := rowSpace_integral_basis_and_dyadic_span inp.lam inp.rowSpace inp.γMat
    inp.hRowSpace_in_gamma_span_Q2
  { lam := inp.lam
    rowSpace := inp.rowSpace
    numBasis := Classical.choose hEx
    pBasis := Classical.choose (Classical.choose_spec hEx)
    hpBasis_mem := (Classical.choose_spec (Classical.choose_spec (Classical.choose_spec hEx))).1
    hpBasis_sep := (Classical.choose_spec (Classical.choose_spec (Classical.choose_spec hEx))).2.1
    dyadicDenomExp := Classical.choose (Classical.choose_spec (Classical.choose_spec hEx))
    numGamma := inp.numGamma
    gammaRow := fun j v => gammaRowOfMat inp.lam (inp.γMat j) v
    hSpan_dyadic := (Classical.choose_spec (Classical.choose_spec (Classical.choose_spec hEx))).2.2
    GalIdx := inp.GalIdx
    galOp := inp.galOp
    degE := inp.degE
    hdegE := inp.hdegE
    weight := inp.weight
    B_res := inp.B_res
    C_res := inp.C_res
    hB_res := inp.hB_res
    hC_res := inp.hC_res
    hContainer_and_transport := by
      intro ℓSeq ΔSeq hprime hgrow hstab hlam hfail
      exfalso
      obtain ⟨L₀, hL₀⟩ := lem_5_1_from_torus_separation inp
      obtain ⟨m₀, hm₀⟩ := hgrow L₀
      have : Fact (Nat.Prime (ℓSeq m₀)) := ⟨hprime m₀⟩
      exact hfail m₀ (hL₀ (ℓSeq m₀) (hm₀ m₀ le_rfl) (ΔSeq m₀) (hstab m₀) (hlam m₀)) }

/-! ### 2. Proposition 5.2 Chaining Torus Separation + Block-Diagonal Projection -/

noncomputable def ResidualEquationsInputFromBlockProj.toResidualEquationsInput
    {n : ℕ} (inp : ResidualEquationsInputFromBlockProj n) : ResidualEquationsInput n where
  M_complex := inp.M_complex
  M_padic := inp.M_padic
  Gamma := inp.Gamma
  hGamma_le_M := inp.hGamma_le_M
  hIntegral_vanishes_on_red := inp.hIntegral_vanishes_on_red
  weights := inp.weights
  badFrobFactor := inp.badFrobFactor
  hbadFrobFactor_pos := inp.hbadFrobFactor_pos
  frobCharPoly := inp.frobCharPoly
  hfrob_coprime := inp.hfrob_coprime
  frobOp := inp.frobOp
  hfrobOp_preserves := inp.hfrobOp_preserves
  hfrobOp_annihil := inp.hfrobOp_annihil
  auxRank := inp.auxRank
  auxInput := fun D j => (inp.auxInput D j).toStableKernelInput
  auxMinor := inp.auxMinor
  hauxMinor_ne := inp.hauxMinor_ne
  psi := inp.psi
  hpsi_lam := inp.hpsi_lam
  hpsi_annihilator := inp.hpsi_annihilator
  blockId := inp.blockId
  hOffBlock_vanish := inp.hOffBlock_vanish
  hpsi_deg := inp.hpsi_deg
  hpsi_mod_surj := by
    intro D j hj ℓ _ hndvd hcop hminor f hf hkill
    exact exists_integral_offblock_lift_of_block_proj inp.blockId (inp.psi D j) f hf.1
      (inp.hpsi_block_proj_surj D j hj ℓ hndvd hcop hminor f hf hkill)
  hpsi_equivariant := inp.hpsi_equivariant

/-- **C97 End-to-End Proposition 5.2:** -/
theorem prop_5_2_from_block_projection
    {n : ℕ} (inp : ResidualEquationsInputFromBlockProj n) (D : ℕ) :
    ∃ L_D : ℕ, ∀ (ℓ : ℕ) [Fact ℓ.Prime], L_D ≤ ℓ →
      HasResidualEquationsAt inp.M_complex (reducedImage (inp.Gamma ℓ)) D :=
  Proofs.prop_5_2_residual_equations_proof inp.toResidualEquationsInput D
    (fun weights P hcop badFactor hbad =>
      frob_weight_splitting_of_bezout weights P hcop badFactor hbad)

/-! ### 3. Proposition 3.2 Chaining Rational-Sheet Gauss Specialization (`lem_3_1_of_rational_spec`) -/

/-- **C97 End-to-End Proposition 3.2** (chaining `lem_3_1_of_rational_spec` on
cofinal smaller type-2 cuts via `ctt_integral_of_cofinal_piecewise_linear` — eliminating BOTH
raw `hD_integral` and unattained `hD_upper`, and preserving both trivial and nontrivial wild-group
branches at every cut `D b'`!): -/
theorem prop_3_2_from_ultrametric_gauss
    {n ℓ : ℕ} [Fact ℓ.Prime] (hn : 1 ≤ n) (hℓ : max 2 n < ℓ)
    (G : Subgroup (Matrix.GeneralLinearGroup (Fin n) (ZMod ℓ))) :
    (∀ (p : ℕ) [Fact p.Prime] (a : ℝ) (e : ℕ)
        (inp : MarkedTorsorRadiusInputC97 n ℓ p a e G),
      inp.MarkingExtends (a * (p : ℝ) ^ (-(radiusLossExponent n ℓ p (Nat.card G))))) ∧
    (∀ (S : Finset ℕ) (m₀ : ℝ),
      0 ≤ m₀ → (∀ p ∈ S, Nat.Prime p) → ℓ ∈ S →
      m₀ * (S.sum (fun p => radiusLossExponent n ℓ p (Nat.card G) * Real.log (p : ℝ))) ≤
        m₀ * (((2 * n + 2 + 2 * tameBound n * n ^ 2 : ℕ) : ℝ) * Real.log (ℓ : ℝ))) := by
  have hglobal := (Proofs.prop_3_2_marked_radius_proof hn hℓ G
    (fun D inp =>
      let hgrp := p_subgroup_exponent_nilpotency hn hℓ inp.wildGroup inp.wildGroup_isPGroup
      Proofs.lem_3_1_limit_step hn hℓ D inp hgrp.1 hgrp.2)
    (fun _ _ hpℓ P hP => lem_3_3_tame_action_proof hpℓ P hP)).2
  refine ⟨?_, hglobal⟩
  intro p _ a e inp
  have hℓ_prime : Nat.Prime ℓ := Fact.out
  have hp_prime : Nat.Prime p := Fact.out
  have hℓ_gt_n : n < ℓ := lt_of_le_of_lt (le_max_right 2 n) hℓ
  have he_pos : (0 : ℝ) < (e : ℝ) := by
    rcases inp.he with rfl | rfl
    · norm_num
    · exact Nat.cast_pos.mpr hℓ_prime.pos
  -- Radial slope lower bound: `Dslope u ≥ 1 / (2 * e)` on `(u_join, log_p a)`.
  have hslope_radial : ∀ u, inp.u_join < u → u < Real.log a / Real.log p →
      1 / (2 * (e : ℝ)) ≤ inp.Dslope u := by
    intro u hu1 hu2
    obtain ⟨g, b, hdvd, hb, hgen⟩ := inp.hCTT_genus u hu1 hu2
    have hm_gt : e < inp.compDeg u := inp.hcompDeg_above u hu1 hu2
    obtain ⟨k, hk⟩ := hdvd
    have hk_ge2 : 2 ≤ k := by by_contra hklt; interval_cases k <;> omega
    have hm_ge_2e : 2 * (e : ℝ) ≤ (inp.compDeg u : ℝ) := by
      have : 2 * e ≤ inp.compDeg u := by
        rw [hk]; exact Nat.mul_le_mul_left e hk_ge2 |> fun h => by linarith
      exact_mod_cast this
    have hm_pos : (0 : ℝ) < (inp.compDeg u : ℝ) := by linarith
    have hb_real : (1 : ℝ) ≤ (b : ℝ) := by exact_mod_cast hb
    have hg_nonneg : (0 : ℝ) ≤ (g : ℝ) := Nat.cast_nonneg g
    have hmD : (inp.compDeg u : ℝ) / (e : ℝ) - 1 ≤ (inp.compDeg u : ℝ) * inp.Dslope u := by
      rw [neg_div] at hgen; linarith
    have h1 : (inp.compDeg u : ℝ) * (1 / (2 * (e : ℝ))) ≤
        (inp.compDeg u : ℝ) / (e : ℝ) - 1 := by
      have hstep : (inp.compDeg u : ℝ) / (2 * (e : ℝ)) ≥ 1 := by
        rw [ge_iff_le, one_le_div (by linarith)]; linarith
      have : (inp.compDeg u : ℝ) / (e : ℝ) =
          (inp.compDeg u : ℝ) / (2 * (e : ℝ)) + (inp.compDeg u : ℝ) / (2 * (e : ℝ)) := by
        field_simp [he_pos.ne']; ring
      have hmul : (inp.compDeg u : ℝ) * (1 / (2 * (e : ℝ))) =
          (inp.compDeg u : ℝ) / (2 * (e : ℝ)) := by ring
      linarith
    exact le_of_mul_le_mul_left (h1.trans hmD) hm_pos
  have hslope_mono : ∀ u₁ u₂, inp.u_join ≤ u₁ → u₁ < u₂ → u₂ < Real.log a / Real.log p →
      inp.Dslope u₁ ≤ inp.Dslope u₂ := by
    intro u₁ u₂ h1 h12 h2
    obtain ⟨m', g', b', hm', hb', hann⟩ := inp.hCTT_annulus u₁ u₂ h1 h12 h2
    have hm'_pos : (0 : ℝ) < (m' : ℝ) := Nat.cast_pos.mpr hm'
    have hb'_real : (2 : ℝ) ≤ (b' : ℝ) := by exact_mod_cast hb'
    have hg'_nonneg : (0 : ℝ) ≤ (g' : ℝ) := Nat.cast_nonneg g'
    have hprod : 0 ≤ (m' : ℝ) * (inp.Dslope u₂ - inp.Dslope u₁) := by linarith
    linarith [nonneg_of_mul_nonneg_right hprod hm'_pos]
  by_cases hpℓ : p = ℓ
  · subst hpℓ
    simp only [radiusLossExponent, ↓reduceIte]
    have hlen_2n : Real.log a / Real.log p - inp.u_join ≤ (2 * n : ℝ) := by
      rcases eq_or_lt_of_le inp.hu_join_le with heq | hlt
      · rw [heq, sub_self]; positivity
      · -- Apply `ctt_integral_of_cofinal_piecewise_linear` with uniform upper bound
        -- `U = 1 + (n - 1) / (p - 1)` proved at EVERY cofinal cut `b'` via Lemma 3.1!
        set U : ℝ := 1 + ((n : ℝ) - 1) / ((p : ℝ) - 1)
        have hint : (1 / (2 * (e : ℝ))) * (Real.log a / Real.log p - inp.u_join) ≤
            U - inp.D inp.u_join := by
          refine ctt_integral_of_cofinal_piecewise_linear inp.D inp.Dslope hlt ?_
            (1 / (2 * (e : ℝ))) (by positivity) hslope_radial
          intro b₀ hb1 hb2
          rcases inp.hcofinal_cuts hlt b₀ hb1 hb2 with ⟨b', hb0_le, hb'_lt, hG_eq, _, hgrid⟩
          rcases hG_eq rfl with ⟨gInp⟩
          have hDb' : inp.D b' ≤ U :=
            (lem_3_1_of_rational_spec hn hℓ (inp.D b') gInp).2.2.1
          exact ⟨b', hb0_le, hb'_lt, hDb', hgrid⟩
        have hmul : Real.log a / Real.log p - inp.u_join ≤
            2 * (e : ℝ) * (U - inp.D inp.u_join) := by
          have h1 : (Real.log a / Real.log p - inp.u_join) / (2 * (e : ℝ)) ≤
              U - inp.D inp.u_join := by rwa [one_div_mul_eq_div] at hint
          have h2 := (div_le_iff₀ (by positivity : (0 : ℝ) < 2 * (e : ℝ))).mp h1
          linarith
        have hp1 : (1 : ℝ) < (p : ℝ) := by exact_mod_cast hp_prime.one_lt
        have hp_sub : (0 : ℝ) < (p : ℝ) - 1 := sub_pos.mpr hp1
        rcases inp.he with he1 | hep
        · have h0 : (0 : ℝ) ≤ inp.D inp.u_join := by
            have hp_ne1 : (1 : ℕ) ≠ p := hp_prime.ne_one.symm
            simpa [he1, hp_ne1] using inp.hD_init
          have hfrac : ((n : ℝ) - 1) / ((p : ℝ) - 1) ≤ (n : ℝ) - 1 := by
            have hn1 : (0 : ℝ) ≤ (n : ℝ) - 1 := by
              have : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
              linarith
            have hp2 : (1 : ℝ) ≤ (p : ℝ) - 1 := by
              have : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp_prime.two_le
              linarith
            exact div_le_self hn1 hp2
          calc Real.log a / Real.log p - inp.u_join
              ≤ 2 * (1 : ℝ) * (U - inp.D inp.u_join) := by simpa [he1] using hmul
            _ ≤ 2 * (1 + ((n : ℝ) - 1) / ((p : ℝ) - 1) - 0) := by dsimp [U]; linarith
            _ ≤ (2 * n : ℝ) := by linarith
        · have h1 : (1 : ℝ) ≤ inp.D inp.u_join := by simpa [hep] using inp.hD_init
          have hp_ge_n1 : (n : ℝ) ≤ (p : ℝ) - 1 := by
            have : (n : ℝ) + 1 ≤ (p : ℝ) := by exact_mod_cast hℓ_gt_n
            linarith
          have hkey : (p : ℝ) * ((n : ℝ) - 1) ≤ (n : ℝ) * ((p : ℝ) - 1) := by
            have hn1 : (0 : ℝ) ≤ (n : ℝ) - 1 := by
              have : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
              linarith
            nlinarith
          have hfrac : (p : ℝ) * (((n : ℝ) - 1) / ((p : ℝ) - 1)) ≤ (n : ℝ) := by
            rw [mul_div_assoc', div_le_iff₀ hp_sub]; exact hkey
          calc Real.log a / Real.log p - inp.u_join
              ≤ 2 * (p : ℝ) * (U - inp.D inp.u_join) := by simpa [hep] using hmul
            _ ≤ 2 * (p : ℝ) * (((n : ℝ) - 1) / ((p : ℝ) - 1)) := by
                have : U - inp.D inp.u_join ≤ ((n : ℝ) - 1) / ((p : ℝ) - 1) := by
                  dsimp [U]; linarith
                exact mul_le_mul_of_nonneg_left this (by positivity)
            _ ≤ (2 * n : ℝ) := by linarith
    have hk := marking_extends_of_kummer_series inp (2 * n : ℝ) (2 : ℝ) hlen_2n (by
      split_ifs
      · have hp2 : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp_prime.two_le
        have hp_sub : (0 : ℝ) < (p : ℝ) - 1 := by linarith
        rw [div_le_iff₀ hp_sub]; linarith
      · norm_num)
    simpa using hk
  · simp only [radiusLossExponent, hpℓ, ↓reduceIte]
    have hlen : Real.log a / Real.log p - inp.u_join ≤
        (2 * tameBound n * (Nat.card G).factorization p : ℝ) := by
      by_cases hlt : inp.u_join < Real.log a / Real.log p
      · obtain ⟨P, t₀, j, hP, hP2, ht₀_pos, hcop, hj1, hdvd, hhilb⟩ :=
          inp.hHilbert_tame hpℓ hlt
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
          (Nat.le_of_dvd hpart_pos hq_dvd_part).trans (lem_3_3_tame_action_proof hpℓ P hP)
        have ht₀_le : t₀ ≤ j * tameBound n := by
          have hgcd_le : Nat.gcd t₀ j ≤ j := Nat.gcd_le_right t₀ (by omega)
          have hmul : q * Nat.gcd t₀ j = t₀ := Nat.div_mul_cancel (Nat.gcd_dvd_left t₀ j)
          calc t₀ = q * Nat.gcd t₀ j := hmul.symm
            _ ≤ tameBound n * j := Nat.mul_le_mul hq_le_Cn hgcd_le
            _ = j * tameBound n := Nat.mul_comm _ _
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
            calc (t₀ : ℝ) * (Nat.card P : ℝ)
                ≤ ((j : ℝ) * (tameBound n : ℝ)) * (2 * ((Nat.card P : ℝ) - 1)) :=
                  mul_le_mul ht₀_le_r hP_half (by linarith) (by positivity)
              _ = 2 * (tameBound n : ℝ) * ((j : ℝ) * ((Nat.card P : ℝ) - 1)) := by ring
          have hprod_pos : 0 < (t₀ : ℝ) * (Nat.card P : ℝ) := by positivity
          have h1 : (t₀ : ℝ) * (Nat.card P : ℝ) * (1 / (2 * (tameBound n : ℝ))) ≤
              (j : ℝ) * ((Nat.card P : ℝ) - 1) := by
            rw [mul_one_div, div_le_iff₀ (by positivity)]; linarith
          exact le_of_mul_le_mul_left (h1.trans hhilb) hprod_pos
        have hslope_all : ∀ u, inp.u_join < u → u < Real.log a / Real.log p →
            1 / (2 * (tameBound n : ℝ)) ≤ inp.Dslope u :=
          fun u hu1 hu2 => hslope0.trans (hslope_mono inp.u_join u le_rfl hu1 hu2)
        have hint : (1 / (2 * (tameBound n : ℝ))) * (Real.log a / Real.log p - inp.u_join) ≤
            ((Nat.card G).factorization p : ℝ) - inp.D inp.u_join := by
          refine ctt_integral_of_cofinal_piecewise_linear inp.D inp.Dslope hlt ?_
            (1 / (2 * (tameBound n : ℝ))) (by positivity) hslope_all
          intro b₀ hb1 hb2
          rcases inp.hcofinal_cuts hlt b₀ hb1 hb2 with ⟨b', hb0_le, hb'_lt, _, hG_ne, hgrid⟩
          exact ⟨b', hb0_le, hb'_lt, hG_ne hpℓ, hgrid⟩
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
    have hep_ne : e ≠ p := by
      rcases inp.he with rfl | rfl
      · exact hp_prime.ne_one.symm
      · exact Ne.symm hpℓ
    have hk := marking_extends_of_kummer_series inp
      (2 * tameBound n * (Nat.card G).factorization p : ℝ) 0 hlen
      (by simp [hep_ne])
    simpa [add_zero] using hk

/-! ### 4. Section 6 Chaining Torus/Block-Proj + `C97_LogMembership` + `C97_LogSpanEquality` + Formal Jacobian -/

noncomputable def SemisimpleReductionInputFromTangentAndBezout.toSemisimpleReductionInput
    {n : ℕ}
    {M_complex : Set (Matrix.GeneralLinearGroup (Fin n) ℂ)}
    {M_padic : ∀ (ℓ : ℕ) [Fact ℓ.Prime], Subgroup (Matrix.GeneralLinearGroup (Fin n) ℤ_[ℓ])}
    {S_padic : ∀ (ℓ : ℕ) [Fact ℓ.Prime], Subgroup (Matrix.GeneralLinearGroup (Fin n) ℤ_[ℓ])}
    {Gamma : ∀ (ℓ : ℕ) [Fact ℓ.Prime], Subgroup (Matrix.GeneralLinearGroup (Fin n) ℤ_[ℓ])}
    (hGamma_le_M : ∀ (ℓ : ℕ) [Fact ℓ.Prime], Gamma ℓ ≤ M_padic ℓ)
    (hS_le_M : ∀ (ℓ : ℕ) [Fact ℓ.Prime], S_padic ℓ ≤ M_padic ℓ)
    (ss : SemisimpleReductionInputFromTangentAndBezout n M_complex M_padic S_padic Gamma) :
    SemisimpleReductionInput n M_complex M_padic S_padic Gamma where
  dimS := ss.dimS
  C_S := ss.C_S
  hC_S := ss.hC_S
  L_S := ss.L_S
  D_ss := ss.D_ss
  hComm_in_S := ss.hComm_in_S
  hNoether_card := ss.hNoether_card
  hLie_and_filtration := by
    intro ℓ _ hLS h2n hres
    rcases ss.hLie_tangent ℓ hLS h2n hres with
      ⟨Eq_M, Eq_S, LieM, LieS, hfinrank, hEq_deg, hEq_vanish, hLieM_char, hNilp_in_LieS,
       hAd_mem, htangent, hperfect, hEqS_vanish, hLieS_char⟩
    have hcomplete :
        (∀ r : ℕ, 1 ≤ r → ∀ Z ∈ LieS,
          ∃ (g : Matrix.GeneralLinearGroup (Fin n) ℤ_[ℓ])
            (Zhat : Matrix (Fin n) (Fin n) ℤ_[ℓ]),
            g ∈ Gamma ℓ ⊓ S_padic ℓ ∧
            g.val = 1 + ((ℓ : ℤ_[ℓ]) ^ r) • Zhat ∧
            Zhat.map PadicInt.toZMod = Z) →
        (padicReductionHom (n := n) (ℓ := ℓ)).ker ⊓ S_padic ℓ ≤ Gamma ℓ ⊓ S_padic ℓ := by
      intro hsurj
      refine congruence_kernel_le_closed_subgroup (Gamma ℓ) (S_padic ℓ) LieS
        (ss.hGamma_closed ℓ hLS h2n) ?_ hsurj
      intro r hr y Zhat hy_S hy_val
      apply hLieS_char
      intro F hF
      exact padic_congruence_tangent_vanish hr y Zhat hy_val F
        (hEqS_vanish F hF y hy_S) (hEqS_vanish F hF 1 (S_padic ℓ).one_mem)
    refine ⟨LieS, hfinrank, ?_, hcomplete, ?_⟩
    · intro W hWlt
      have hn_pos : 1 ≤ n := by
        by_contra h0
        have hn0 : n = 0 := by omega
        subst hn0
        have hsub : Subsingleton (Matrix (Fin 0) (Fin 0) (ZMod ℓ)) := inferInstance
        have hW_eq : W = LieS := by
          ext x; constructor
          · exact fun hx => hWlt.le hx
          · intro _
            have hx0 : x = 0 := Subsingleton.elim x 0
            rw [hx0]; exact W.zero_mem
        exact (ne_of_lt hWlt) hW_eq
      have hE_lt : ss.E_def * (n - 1) < ℓ := lt_of_lt_of_le ss.hE_lt_LS hLS
      have hJ_pos : 1 ≤ Nat.factorial ss.J_jordan := Nat.factorial_pos ss.J_jordan
      have hJ_ndvd : ¬ (ℓ ∣ Nat.factorial ss.J_jordan) :=
        not_prime_dvd_factorial_of_lt (lt_of_lt_of_le ss.hJ_lt_LS hLS)
      have hall := sec_6_2_log_mem_span_and_inv_form_zero
        hn_pos h2n hE_lt hJ_pos hJ_ndvd ss.hD_ss M_complex (Gamma ℓ) hres
        Eq_M hEq_deg hEq_vanish LieM LieS hLieM_char hNilp_in_LieS
        hAd_mem htangent hperfect
        (fun U K hcop => hJordan_comm_of_complex_jordan ss.hJordan_complex ℓ LieS U hfinrank K hcop)
      have hspan := ad_diff_span_of_inv_form
        (reducedImage (Gamma ℓ)) LieS hAd_mem
        (fun u : { g : Matrix.GeneralLinearGroup (Fin n) ℤ_[ℓ] //
            g ∈ Gamma ℓ ∧ (padicReductionHom g) ^ ℓ = 1 } =>
          truncLog (padicReductionHom u.1).val)
        (fun u => hall.1 u.1 u.2.1 u.2.2)
        hall.2.1 hall.2.2 W hWlt
      rcases hspan with ⟨h, hh, u, hmem, hnotmem⟩
      rcases hh with ⟨H, hH, rfl⟩
      exact ⟨H, u.1, hH, u.2.1, u.2.2, hmem, hnotmem⟩
    · intro hdimS_pos H_lift G_lift hHG hspan_eq
      have hn_pos : 1 ≤ n := by
        by_contra h0
        have hn0 : n = 0 := by omega
        subst hn0
        have hsub : Subsingleton LieS := inferInstance
        have hfr0 : Module.finrank (ZMod ℓ) LieS = 0 := Module.finrank_zero_of_subsingleton
        omega
      set h : Fin ss.dimS → Matrix.GeneralLinearGroup (Fin n) (ZMod ℓ) :=
        fun j => padicReductionHom (H_lift j)
      set u : Fin ss.dimS → Matrix.GeneralLinearGroup (Fin n) (ZMod ℓ) :=
        fun j => padicReductionHom (G_lift j)
      set v : Fin ss.dimS → Matrix (Fin n) (Fin n) (ZMod ℓ) :=
        fun j => (h j).val * truncLog (u j).val * (h j).inv - truncLog (u j).val
      have hv_span_eq : Submodule.span (ZMod ℓ) (Set.range v) = LieS := by
        simpa [v, h, u] using hspan_eq
      have hv_li : LinearIndependent (ZMod ℓ) v := by
        let v' : Fin ss.dimS → LieS := fun j =>
          ⟨v j, by rw [← hv_span_eq]; exact Submodule.subset_span ⟨j, rfl⟩⟩
        have hv'_span : ⊤ ≤ Submodule.span (ZMod ℓ) (Set.range v') := by
          intro x _
          have hx : x.1 ∈ Submodule.span (ZMod ℓ) (Set.range v) := by
            rw [hv_span_eq]; exact x.2
          have hmap : Submodule.map LieS.subtype (Submodule.span (ZMod ℓ) (Set.range v')) =
              Submodule.span (ZMod ℓ) (Set.range v) := by
            rw [Submodule.map_span]
            congr 1; ext z; simp [v']
          rw [← hmap, Submodule.mem_map] at hx
          rcases hx with ⟨y, hy, hyx⟩
          have : y = x := Subtype.ext hyx
          rwa [← this]
        have hv'_li : LinearIndependent (ZMod ℓ) v' :=
          linearIndependent_of_top_le_span_of_card_eq_finrank hv'_span
            (by rw [Fintype.card_fin, hfinrank])
        exact hv'_li.map' LieS.subtype (LinearMap.ker_eq_bot.mpr Subtype.val_injective)
      rcases commutator_map_jacobian_nonzero hn_pos hdimS_pos h2n h u
          (fun j => (hHG j).2.2) hv_li with
        ⟨Φ, coord, J_poly, hΦ_eval, hΦ_deg, hJ_eq, hJ_eval0, hJ_deg, _⟩
      have hJ_ne : J_poly ≠ 0 := fun h0 => hJ_eval0 (by simp [h0])
      have hJ_deg' : J_poly.totalDegree ≤ ss.dimS * (2 * ss.dimS * (n - 1)) :=
        hJ_deg.trans (Nat.mul_le_mul_left _ (Nat.sub_le _ 1))
      refine ⟨J_poly, hJ_ne, hJ_deg', ?_⟩
      intro y
      let F : Fin ss.dimS → MvPolynomial (Fin ss.dimS) (ZMod ℓ) :=
        fun i => Φ (coord i).1 (coord i).2
      have hbez := affine_bezout_nonsingular_fiber_card_le hdimS_pos (2 * ss.dimS * (n - 1)) F
        (fun i => hΦ_deg (coord i).1 (coord i).2)
        (fun i => y.val (coord i).1 (coord i).2)
      let incl :
          { x : Fin ss.dimS → ZMod ℓ //
            MvPolynomial.eval x J_poly ≠ 0 ∧
            (List.ofFn (fun j : Fin ss.dimS =>
              let hj := padicReductionHom (H_lift j)
              let uj := padicReductionHom (G_lift j)
              hj * uj ^ (x j).val * hj⁻¹ * (uj ^ (x j).val)⁻¹)).prod = y } →
          { x : Fin ss.dimS → ZMod ℓ //
            MvPolynomial.eval x
              (Matrix.det (fun i j : Fin ss.dimS => MvPolynomial.pderiv j (F i))) ≠ 0 ∧
            ∀ i, MvPolynomial.eval x (F i) = y.val (coord i).1 (coord i).2 } :=
        fun p => ⟨p.1, by rw [← hJ_eq]; exact p.2.1, fun i => by
          have hev := congrFun (congrFun (hΦ_eval p.1) (coord i).1) (coord i).2
          simpa [F, Matrix.map_apply, h, u, p.2.2] using hev⟩
      have hinj : Function.Injective incl := fun p₁ p₂ hpeq => by
        have hval : (incl p₁).1 = (incl p₂).1 := congrArg Subtype.val hpeq
        exact Subtype.ext hval
      exact (Nat.card_le_card_of_injective incl hinj).trans hbez
  hExceptional_semisimple := fun ℓ _ hEx => by
    rcases ss.hExceptional_semisimple ℓ hEx with ⟨hS_cl, hGam_cl, hPerf, hDense⟩
    have hiota : padicGLToQℓ n ℓ = iotaQℓ n ℓ :=
      MonoidHom.ext fun g => Units.ext (by ext i j; rfl)
    rw [hiota] at hPerf hDense
    exact exceptional_prime_semisimple_finiteIndex_unconditional
      (S_padic ℓ) (Gamma ℓ) hS_cl hGam_cl ((M_padic ℓ).map (iotaQℓ n ℓ))
      (Subgroup.map_mono (hGamma_le_M ℓ)) (Subgroup.map_mono (hS_le_M ℓ))
      hPerf hDense

/-- Constructively upgrades `TorusQuotientInputC97` into `TorusQuotientInput`, proving ALL THREE
good-prime deductions: `redT.ker ≤ fA.range` (`ker_le_range_of_closed_and_pro_l`),
`(powMonoidHom b_split : TF →* TF).range ≤ fA.range.map redT`
(`pow_range_le_map_range_of_pow_section`), and
`Nat.card ((powMonoidHom b_split : TF →* TF).ker) ≤ b_split ^ dimT`
(`card_pow_ker_le_of_split_torus`). -/
def TorusQuotientInputC97.toTorusQuotientInput
    {n : ℕ}
    {M_padic : ∀ (ℓ : ℕ) [Fact ℓ.Prime], Subgroup (Matrix.GeneralLinearGroup (Fin n) ℤ_[ℓ])}
    {Gamma : ∀ (ℓ : ℕ) [Fact ℓ.Prime], Subgroup (Matrix.GeneralLinearGroup (Fin n) ℤ_[ℓ])}
    (tor : TorusQuotientInputC97 n M_padic Gamma) :
    TorusQuotientInput n M_padic Gamma where
  dimT := tor.dimT
  S_padic := tor.S_padic
  hS_le_M := tor.hS_le_M
  T_padic := tor.T_padic
  instGroupT := tor.instGroupT
  quotHom := tor.quotHom
  hquotHom_ker := tor.hquotHom_ker
  b_split := tor.b_split
  hb_split := tor.hb_split
  L_T := tor.L_T
  C_CM := tor.C_CM
  hC_CM := tor.hC_CM
  hTorus_good := fun ℓ hfact hL hndvd => by
    let _ := tor.instGroupT ℓ
    let _ := tor.instTopT ℓ
    let _ := tor.instTopGroupT ℓ
    rcases tor.hTorus_good ℓ hL hndvd with
      ⟨MA, instMA, Γ_A, fA, s, TF, instTF, instFinTF, redT, K, instK, ι,
       hfin, hidx, hmap, hsurj, hs, hclosed, hpro_l, hι_inj⟩
    exact ⟨MA, instMA, Γ_A, fA, TF, instTF, instFinTF, redT,
      hfin, hidx, hmap, hsurj,
      ker_le_range_of_closed_and_pro_l fA redT hfact.out tor.hb_split hndvd s hs hclosed hpro_l,
      pow_range_le_map_range_of_pow_section fA redT tor.b_split s hs hsurj,
      card_pow_ker_le_of_split_torus tor.dimT tor.b_split tor.hb_split ι hι_inj⟩
  hTorus_bad := fun ℓ _ hBad => by
    let _ := tor.instGroupT ℓ
    let _ := tor.instTopT ℓ
    let _ := tor.instTopGroupT ℓ
    let _ := tor.instCompactT ℓ
    rcases tor.hTorus_bad ℓ hBad with ⟨MA, instMA, Γ_A, fA, hfin, hRange_open, hSub⟩
    exact bad_prime_torus_finiteIndex (tor.quotHom ℓ) Γ_A fA hRange_open hSub

/-- **C97 End-to-End Section 6** (individual local indices only): -/
theorem sec_6_from_tangent_and_jacobian
    {n : ℕ}
    (res : ResidualEquationsInputFromBlockProj n)
    (tor : TorusQuotientInputC97 n res.M_padic res.Gamma)
    (ss : SemisimpleReductionInputFromTangentAndBezout n res.M_complex res.M_padic
      tor.S_padic res.Gamma) :
    ∃ B : ℕ, ∀ (ℓ : ℕ) [Fact ℓ.Prime],
      res.Gamma ℓ ≤ res.M_padic ℓ ∧
      ((res.Gamma ℓ).subgroupOf (res.M_padic ℓ)).FiniteIndex ∧
      0 < ((res.Gamma ℓ).subgroupOf (res.M_padic ℓ)).index ∧
      ((res.Gamma ℓ).subgroupOf (res.M_padic ℓ)).index ≤ B :=
  Proofs.sec_6_integral_index_proof res.toResidualEquationsInput tor.toTorusQuotientInput
    (ss.toSemisimpleReductionInput res.hGamma_le_M tor.hS_le_M)
    (prop_5_2_from_block_projection res ss.D_ss)
    (fun _ _ _ _ hd f hf hdeg => schwartz_zippel_zmod hd f hf hdeg)
    (fun _ _ _ hℓ hr Z => padic_power_congruence hℓ hr Z)
    (fun _ _ hℓ H G hu => padic_commutator_unipotent_pow_log hℓ H G hu)

/-! ### 5. Theorems 1.1(1)--(3), Combined Theorem 1.1, & Theorem 1.2 -/

noncomputable def FinitelyGeneratedSpecializationInputC97.toFG
    {n : ℕ} (fg : FinitelyGeneratedSpecializationInputC97 n) :
    FinitelyGeneratedSpecializationInput n where
  specialRes := fg.specialRes.toResidualEquationsInput
  GammaGeneric := fg.GammaGeneric
  hSpecial_le_Generic := fg.hSpecial_le_Generic
  hGeneric_le_M := fg.hGeneric_le_M
  hGeneric_integral_vanish := fg.hGeneric_integral_vanish

/-- **C97 Theorem 1.1(1)** (Individual local indices only): -/
theorem thm_1_1_1_c97
    {n : ℕ}
    (fg : FinitelyGeneratedSpecializationInputC97 n)
    (tor : TorusQuotientInputC97 n fg.specialRes.M_padic fg.specialRes.Gamma)
    (ss : SemisimpleReductionInputFromTangentAndBezout n fg.specialRes.M_complex
      fg.specialRes.M_padic tor.S_padic fg.specialRes.Gamma) :
    ∃ B : ℕ, ∀ (ℓ : ℕ) [Fact ℓ.Prime],
      fg.GammaGeneric ℓ ≤ fg.specialRes.M_padic ℓ ∧
      ((fg.GammaGeneric ℓ).subgroupOf (fg.specialRes.M_padic ℓ)).FiniteIndex ∧
      0 < ((fg.GammaGeneric ℓ).subgroupOf (fg.specialRes.M_padic ℓ)).index ∧
      ((fg.GammaGeneric ℓ).subgroupOf (fg.specialRes.M_padic ℓ)).index ≤ B :=
  Proofs.thm_1_1_1_proof fg.toFG tor.toTorusQuotientInput
    (ss.toSemisimpleReductionInput fg.specialRes.hGamma_le_M tor.hS_le_M)
    (sec_6_from_tangent_and_jacobian fg.specialRes tor ss)

/-- **C97 Theorem 1.1(2):** -/
theorem thm_1_1_2_c97
    {n : ℕ} (fg : FinitelyGeneratedSpecializationInputC97 n) (D : ℕ) :
    ∃ L_D : ℕ, ∀ (ℓ : ℕ) [Fact ℓ.Prime], L_D ≤ ℓ →
      HasResidualEquationsAt fg.specialRes.M_complex (reducedImage (fg.GammaGeneric ℓ)) D :=
  Proofs.thm_1_1_2_proof fg.toFG D (prop_5_2_from_block_projection fg.specialRes D)

noncomputable def SemisimpleAlgebraInputFromSmithProj.toSemisimpleAlgebraInput
    {n : ℕ}
    {M_complex : Set (Matrix.GeneralLinearGroup (Fin n) ℂ)}
    {Gamma : ∀ (ℓ : ℕ) [Fact ℓ.Prime], Subgroup (Matrix.GeneralLinearGroup (Fin n) ℤ_[ℓ])}
    (alg : SemisimpleAlgebraInputFromSmithProj n M_complex Gamma)
    (hGeneric_vanish : ∀ (ℓ : ℕ) [Fact ℓ.Prime] (D : ℕ) (F : MvPolynomial (MatInvVar n) ℤ),
      F ∈ IntegralMatrixRelations M_complex D →
      redMatInvPoly ℓ F ∈ ResidualMatrixRelations (reducedImage (Gamma ℓ)) D) :
    SemisimpleAlgebraInput n M_complex Gamma := by
  have hLat := rational_semisimple_algebra_lattice_and_trace_det alg.algQ alg.hNatural_semisimple_Q
  let algRank : ℕ := Classical.choose hLat
  let basis : Fin algRank → Matrix (Fin n) (Fin n) ℤ := Classical.choose (Classical.choose_spec hLat)
  let structConst : Fin algRank → Fin algRank → Fin algRank → ℤ :=
    Classical.choose (Classical.choose_spec (Classical.choose_spec hLat))
  let oneCoeff : Fin algRank → ℤ :=
    Classical.choose (Classical.choose_spec (Classical.choose_spec (Classical.choose_spec hLat)))
  have hLat_spec :=
    Classical.choose_spec (Classical.choose_spec (Classical.choose_spec (Classical.choose_spec hLat)))
  have hbasis_in : ∀ i, (basis i).map (Int.castRingHom ℚ) ∈ alg.algQ := hLat_spec.1
  have hclear := hLat_spec.2.1
  have hbasis_mul := hLat_spec.2.2.1
  have hbasis_one := hLat_spec.2.2.2.1
  have hBasis_linIndep_Z := hLat_spec.2.2.2.2.1
  have hTraceGram_det_ne_zero := hLat_spec.2.2.2.2.2
  have hBasis_ann_vanish_on_M :
      ∀ (y : Fin n × Fin n → ℤ),
        (∀ i : Fin algRank,
          Finset.univ.sum (fun p : Fin n × Fin n => y p * basis i p.1 p.2) = 0) →
        ∀ g ∈ M_complex,
          Finset.univ.sum (fun p : Fin n × Fin n => (y p : ℂ) * g.val p.1 p.2) = 0 := by
    intro y hy
    refine (alg.hAnn_iff y).mp (fun M hM => ?_)
    obtain ⟨d, c, hd_pos, hdM⟩ := hclear M hM
    have hd_ne : (d : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hd_pos.ne'
    have hmul0 : (d : ℚ) * Finset.univ.sum (fun p : Fin n × Fin n => (y p : ℚ) * M p.1 p.2) = 0 := by
      rw [Finset.mul_sum]
      have hterm : ∀ p : Fin n × Fin n,
          (d : ℚ) * ((y p : ℚ) * M p.1 p.2) =
            (y p : ℚ) * (Finset.univ.sum fun i : Fin algRank => (c i : ℚ) * (basis i p.1 p.2 : ℚ)) := by
        intro p
        have hp := congrFun (congrFun hdM p.1) p.2
        simp only [Matrix.smul_apply, smul_eq_mul, Matrix.map_apply, Int.coe_castRingHom,
          Matrix.sum_apply, Int.cast_sum, Int.cast_mul] at hp
        calc
          (d : ℚ) * ((y p : ℚ) * M p.1 p.2) = (y p : ℚ) * ((d : ℚ) * M p.1 p.2) := by ring
          _ = (y p : ℚ) * (Finset.univ.sum fun i : Fin algRank => (c i : ℚ) * (basis i p.1 p.2 : ℚ)) := by
              rw [hp]
      simp_rw [hterm, Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_eq_zero fun i _ => ?_
      have hi : Finset.univ.sum (fun p : Fin n × Fin n => (y p : ℚ) * (basis i p.1 p.2 : ℚ)) = 0 := by
        exact_mod_cast hy i
      calc
        Finset.univ.sum (fun p : Fin n × Fin n => (y p : ℚ) * ((c i : ℚ) * (basis i p.1 p.2 : ℚ)))
            = (c i : ℚ) * Finset.univ.sum (fun p : Fin n × Fin n => (y p : ℚ) * (basis i p.1 p.2 : ℚ)) := by
              rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun _ _ => by ring
        _ = 0 := by rw [hi, mul_zero]
    exact (mul_eq_zero.mp hmul0).resolve_left hd_ne
  have hMatrixOnly_vanish_on_basis :
      ∀ Y : integralDeg1RelSubgroup M_complex,
        constInvProj M_complex Y = 0 →
        ∀ i : Fin algRank,
          Finset.univ.sum (fun p : Fin n × Fin n =>
            Y.1.coeff (Finsupp.single (Sum.inl p) 1) * basis i p.1 p.2) = 0 := by
    intro Y hYker i
    let y : Fin n × Fin n → ℤ := fun p => Y.1.coeff (Finsupp.single (Sum.inl p) 1)
    have hY_eq : Y.1 = Finset.univ.sum (fun p : Fin n × Fin n =>
        MvPolynomial.C (y p) * MvPolynomial.X (Sum.inl p)) := by
      have hY0 : Y.1.coeff 0 = 0 := congrArg Prod.fst hYker
      have hYinv : ∀ p : Fin n × Fin n, Y.1.coeff (Finsupp.single (Sum.inr p) 1) = 0 :=
        fun p => congrFun (congrArg Prod.snd hYker) p
      ext m
      rw [MvPolynomial.coeff_sum]
      by_cases hm_inl : ∃ p : Fin n × Fin n, m = Finsupp.single (Sum.inl p) 1
      · rcases hm_inl with ⟨p, rfl⟩
        rw [Finset.sum_eq_single p]
        · rw [MvPolynomial.coeff_C_mul, MvPolynomial.coeff_X]; simp [y]
        · intro q _ hne
          rw [MvPolynomial.coeff_C_mul, MvPolynomial.coeff_X]
          have hne' : (Finsupp.single (Sum.inl q : MatInvVar n) 1) ≠
              Finsupp.single (Sum.inl p : MatInvVar n) 1 := by
            intro heq
            have := congrFun (congrArg DFunLike.coe heq) (Sum.inl q : MatInvVar n)
            simp [hne] at this
          simp [hne']
        · intro hm; exact absurd (Finset.mem_univ p) hm
      · have hrhs : Finset.univ.sum (fun p : Fin n × Fin n =>
            (MvPolynomial.C (y p) * MvPolynomial.X (Sum.inl p : MatInvVar n)).coeff m) = 0 := by
          refine Finset.sum_eq_zero fun p _ => ?_
          rw [MvPolynomial.coeff_C_mul, MvPolynomial.coeff_X]
          have hne : Finsupp.single (Sum.inl p : MatInvVar n) 1 ≠ m :=
            fun heq => hm_inl ⟨p, heq.symm⟩
          simp [hne]
        rw [hrhs]
        by_contra hne0
        have hmem : m ∈ Y.1.support := MvPolynomial.mem_support_iff.mpr hne0
        have hdeg : m.sum (fun _ e => e) ≤ 1 :=
          (Finset.le_sup (f := fun s : MatInvVar n →₀ ℕ => s.sum fun _ e => e) hmem).trans Y.2.1
        by_cases hsupp_empty : m.support = ∅
        · have hm0 : m = 0 := Finsupp.support_eq_empty.mp hsupp_empty
          exact hne0 (hm0 ▸ hY0)
        · obtain ⟨v, hv⟩ := Finset.nonempty_iff_ne_empty.mpr hsupp_empty
          have hv_pos : 1 ≤ m v := Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp hv)
          have hle_sum : m v ≤ m.sum (fun _ e => e) :=
            Finset.single_le_sum (f := fun x => m x) (fun _ _ => Nat.zero_le _) hv
          have hmv1 : m v = 1 := by omega
          have hm_single : m = Finsupp.single v 1 := by
            ext w
            by_cases hwv : w = v
            · subst hwv; simp [hmv1]
            · rw [Finsupp.single_eq_of_ne hwv]
              by_contra hw0
              have hw_mem : w ∈ m.support := Finsupp.mem_support_iff.mpr hw0
              have hpair : m v + m w ≤ m.sum (fun _ e => e) := by
                have hsub : ({v, w} : Finset (MatInvVar n)) ⊆ m.support := by
                  intro z hz
                  simp only [Finset.mem_insert, Finset.mem_singleton] at hz
                  rcases hz with rfl | rfl <;> assumption
                have h2 : ∑ z ∈ ({v, w} : Finset (MatInvVar n)), m z ≤ ∑ z ∈ m.support, m z :=
                  Finset.sum_le_sum_of_subset hsub
                rw [Finset.sum_pair (Ne.symm hwv)] at h2
                exact h2
              have hw_pos : 1 ≤ m w := Nat.pos_of_ne_zero hw0
              omega
          rcases v with p | p
          · exact hm_inl ⟨p, hm_single⟩
          · exact hne0 (hm_single ▸ hYinv p)
    have hM_vanish : ∀ g ∈ M_complex,
        Finset.univ.sum (fun p : Fin n × Fin n => (y p : ℂ) * g.val p.1 p.2) = 0 := by
      intro g hg
      have h1 := Y.2.2 g hg
      rw [hY_eq] at h1
      simpa [evalGL, evalMatInv, map_sum, map_mul, MvPolynomial.map_X, MvPolynomial.eval_X] using h1
    have hQ_vanish := (alg.hAnn_iff y).mpr hM_vanish ((basis i).map (Int.castRingHom ℚ)) (hbasis_in i)
    have hQ_cast :
        ((Finset.univ.sum (fun p : Fin n × Fin n => y p * basis i p.1 p.2) : ℤ) : ℚ) = 0 := by
      simpa [Matrix.map_apply, Int.coe_castRingHom] using hQ_vanish
    exact Int.cast_eq_zero.mp hQ_cast
  have hEx := exists_int_torsion_exponent_of_noetherian_codomain (constInvProj M_complex)
  let M_smith : ℕ := Classical.choose hEx
  have hM_smith_pos : 0 < M_smith := (Classical.choose_spec hEx).1
  have hSmith_tors : ∀ (ℓ : ℕ), 0 < ℓ → ∀ (c : ℤ × (Fin n × Fin n → ℤ)),
      ((ℓ : ℤ) • c) ∈ LinearMap.range (constInvProj M_complex) →
      ((M_smith : ℤ) • c) ∈ LinearMap.range (constInvProj M_complex) :=
    (Classical.choose_spec hEx).2
  have hExB := basis_mod_prime_linIndep_of_int basis hBasis_linIndep_Z
  let M_B : ℕ := Classical.choose hExB
  have hMB_spec := (Classical.choose_spec hExB).2
  have hExBt := reducedImage_subset_basis_span_of_ann M_complex Gamma basis
    hBasis_ann_vanish_on_M hGeneric_vanish
  let M_Bt : ℕ := Classical.choose hExBt
  have hMBt_spec := (Classical.choose_spec hExBt).2
  exact
    { algRank := algRank
      basis := basis
      structConst := structConst
      hbasis_mul := hbasis_mul
      oneCoeff := oneCoeff
      hbasis_one := hbasis_one
      hTraceGram_det_ne_zero := hTraceGram_det_ne_zero
      L_alg := max (max (M_B + 1) (M_Bt + 1)) (M_smith + 1)
      hBasis_linIndep := fun ℓ _ hℓ =>
        hMB_spec ℓ (lt_of_lt_of_le (Nat.lt_succ_self _)
          (le_trans (le_max_left _ _) (le_trans (le_max_left _ _) hℓ)))
      hH_subset_red := fun ℓ _ hℓ =>
        hMBt_spec ℓ (lt_of_lt_of_le (Nat.lt_succ_self _)
          (le_trans (le_max_right _ _) (le_trans (le_max_left _ _) hℓ)))
      hSmith_linear_relation := by
        intro ℓ _ hℓ C F hF hred i
        have hprime : Nat.Prime ℓ := Fact.out
        have hM_lt : M_smith < ℓ := lt_of_lt_of_le (Nat.lt_succ_self _)
          (le_trans (le_max_right _ _) hℓ)
        have hndvd : ¬ ℓ ∣ M_smith :=
          Nat.not_dvd_of_pos_of_lt hM_smith_pos hM_lt
        have hcoeff0_mod : ((F.coeff 0 : ℤ) : ZMod ℓ) = 0 := by
          have h1 : (redMatInvPoly ℓ F).coeff 0 = (linearMatrixPoly C).coeff 0 :=
            congrArg (fun p => p.coeff 0) hred
          rw [redMatInvPoly, MvPolynomial.coeff_map] at h1
          have hlin0 : (linearMatrixPoly C).coeff 0 = 0 := by
            unfold linearMatrixPoly
            rw [MvPolynomial.coeff_sum]
            refine Finset.sum_eq_zero (fun p _ => ?_)
            rw [MvPolynomial.coeff_C_mul, MvPolynomial.coeff_X]
            have hne : (Finsupp.single (Sum.inl p : MatInvVar n) 1) ≠ 0 := by simp
            simp [hne]
          simpa using h1.trans hlin0
        have hcoeff_inv_mod : ∀ p : Fin n × Fin n,
            ((F.coeff (Finsupp.single (Sum.inr p) 1) : ℤ) : ZMod ℓ) = 0 := by
          intro p
          have h1 : (redMatInvPoly ℓ F).coeff (Finsupp.single (Sum.inr p) 1) =
              (linearMatrixPoly C).coeff (Finsupp.single (Sum.inr p) 1) :=
            congrArg (fun q => q.coeff (Finsupp.single (Sum.inr p) 1)) hred
          rw [redMatInvPoly, MvPolynomial.coeff_map] at h1
          have hlin_inv : (linearMatrixPoly C).coeff (Finsupp.single (Sum.inr p) 1) = 0 := by
            unfold linearMatrixPoly
            rw [MvPolynomial.coeff_sum]
            refine Finset.sum_eq_zero (fun q _ => ?_)
            rw [MvPolynomial.coeff_C_mul, MvPolynomial.coeff_X]
            have hne : (Finsupp.single (Sum.inl q : MatInvVar n) 1) ≠
                Finsupp.single (Sum.inr p : MatInvVar n) 1 := by
              intro heq
              have := congrFun (congrArg DFunLike.coe heq) (Sum.inl q : MatInvVar n)
              simp at this
            simp [hne]
          simpa using h1.trans hlin_inv
        have hdvd0 : ((ℓ : ℤ) ∣ F.coeff 0) :=
          (ZMod.intCast_zmod_eq_zero_iff_dvd _ ℓ).mp hcoeff0_mod
        have hdvd_inv : ∀ p : Fin n × Fin n, ((ℓ : ℤ) ∣ F.coeff (Finsupp.single (Sum.inr p) 1)) :=
          fun p => (ZMod.intCast_zmod_eq_zero_iff_dvd _ ℓ).mp (hcoeff_inv_mod p)
        let c0 : ℤ := Classical.choose hdvd0
        have hc0 : F.coeff 0 = (ℓ : ℤ) * c0 := Classical.choose_spec hdvd0
        let cInv : Fin n × Fin n → ℤ := fun p => Classical.choose (hdvd_inv p)
        have hcInv : ∀ p, F.coeff (Finsupp.single (Sum.inr p) 1) = (ℓ : ℤ) * cInv p :=
          fun p => Classical.choose_spec (hdvd_inv p)
        have hproj_eq : constInvProj M_complex ⟨F, hF⟩ = (ℓ : ℤ) • (c0, cInv) := by
          ext
          · simp [constInvProj, hc0]
          · simp [constInvProj, hcInv]
        rcases proj_ker_commutes_with_mod_prime (constInvProj M_complex) hSmith_tors
            hprime hndvd hproj_eq with
          ⟨Y, hYker, Z, hFeq⟩
        have hY_vanish := hMatrixOnly_vanish_on_basis Y (LinearMap.mem_ker.mp hYker) i
        have hC_eq : ∀ p : Fin n × Fin n,
            C p.1 p.2 = ((Y.1.coeff (Finsupp.single (Sum.inl p) 1) : ℤ) : ZMod ℓ) := by
          intro p
          have h1 : (redMatInvPoly ℓ F).coeff (Finsupp.single (Sum.inl p) 1) =
              (linearMatrixPoly C).coeff (Finsupp.single (Sum.inl p) 1) :=
            congrArg (fun q => q.coeff (Finsupp.single (Sum.inl p) 1)) hred
          have hlin_p : (linearMatrixPoly C).coeff (Finsupp.single (Sum.inl p) 1) = C p.1 p.2 := by
            unfold linearMatrixPoly
            rw [MvPolynomial.coeff_sum]
            rw [Finset.sum_eq_single p]
            · rw [MvPolynomial.coeff_C_mul, MvPolynomial.coeff_X]; simp
            · intro q _ hne
              rw [MvPolynomial.coeff_C_mul, MvPolynomial.coeff_X]
              have hne' : (Finsupp.single (Sum.inl q : MatInvVar n) 1) ≠
                  Finsupp.single (Sum.inl p : MatInvVar n) 1 := by
                intro heq
                have := congrFun (congrArg DFunLike.coe heq) (Sum.inl q : MatInvVar n)
                simp [hne] at this
              simp [hne']
            · intro hmem; exact (hmem (Finset.mem_univ p)).elim
          rw [hlin_p] at h1
          rw [← h1, redMatInvPoly, MvPolynomial.coeff_map]
          have hFval : F = Y.1 + (ℓ : ℤ) • Z.1 := congrArg Subtype.val hFeq
          have hcoeff : F.coeff (Finsupp.single (Sum.inl p) 1) =
              Y.1.coeff (Finsupp.single (Sum.inl p) 1) +
                (ℓ : ℤ) * Z.1.coeff (Finsupp.single (Sum.inl p) 1) := by
            have h := congrArg (MvPolynomial.lcoeff ℤ (Finsupp.single (Sum.inl p) 1)) hFval
            rw [map_add, map_zsmul] at h
            simpa [MvPolynomial.lcoeff_apply, smul_eq_mul] using h
          rw [hcoeff]
          simp
        have hsum_eq :
            Finset.univ.sum (fun p : Fin n × Fin n =>
              C p.1 p.2 * ((basis i p.1 p.2 : ℤ) : ZMod ℓ)) =
            ((Finset.univ.sum (fun p : Fin n × Fin n =>
              Y.1.coeff (Finsupp.single (Sum.inl p) 1) * basis i p.1 p.2) : ℤ) : ZMod ℓ) := by
          rw [Int.cast_sum]
          refine Finset.sum_congr rfl (fun p _ => ?_)
          rw [hC_eq p, Int.cast_mul]
        rw [hsum_eq, hY_vanish, Int.cast_zero] }

/-- **C97 Theorem 1.1(3):** -/
theorem thm_1_1_3_c97
    {n : ℕ}
    (fg : FinitelyGeneratedSpecializationInputC97 n)
    (alg : SemisimpleAlgebraInputFromSmithProj n fg.specialRes.M_complex fg.GammaGeneric) :
    ∃ L_ss : ℕ, ∀ (ℓ : ℕ) [Fact ℓ.Prime], L_ss ≤ ℓ →
      IsSemisimpleRing (matrixSpanSubalgebra (reducedImage (fg.GammaGeneric ℓ))) ∧
      IsSemisimpleModule
        (matrixSpanSubalgebra (reducedImage (fg.GammaGeneric ℓ)))
        (Fin n → ZMod ℓ) :=
  Proofs.thm_1_1_3_proof fg.toFG (alg.toSemisimpleAlgebraInput fg.hGeneric_integral_vanish)
    (thm_1_1_2_c97 fg 1)
    (fun _ _ _ A e c hmul hdet => (semisimple_of_nondeg_trace_gram A e c hmul hdet).1)

/-- **C97 Combined Theorem 1.1** (ONE common finite extension `e : ExtIdx` OUTSIDE all three
parts `(1) ∧ (2) ∧ (3)` taken together, chosen before `D` and all primes `ℓ`; individual local
indices only!): -/
theorem thm_1_1_combined_c97
    {n : ℕ} (inp : Theorem11CommonExtensionInput n) :
    ∃ e : inp.ExtIdx,
      (∃ B : ℕ, ∀ (ℓ : ℕ) [Fact ℓ.Prime],
        inp.GammaOfExt e ℓ ≤ inp.M_padic ℓ ∧
        ((inp.GammaOfExt e ℓ).subgroupOf (inp.M_padic ℓ)).FiniteIndex ∧
        0 < ((inp.GammaOfExt e ℓ).subgroupOf (inp.M_padic ℓ)).index ∧
        ((inp.GammaOfExt e ℓ).subgroupOf (inp.M_padic ℓ)).index ≤ B) ∧
      (∀ D : ℕ, ∃ L_D : ℕ, ∀ (ℓ : ℕ) [Fact ℓ.Prime], L_D ≤ ℓ →
        HasResidualEquationsAt inp.M_complex (reducedImage (inp.GammaOfExt e ℓ)) D) ∧
      (∃ L_ss : ℕ, ∀ (ℓ : ℕ) [Fact ℓ.Prime], L_ss ≤ ℓ →
        IsSemisimpleRing (matrixSpanSubalgebra (reducedImage (inp.GammaOfExt e ℓ))) ∧
        IsSemisimpleModule
          (matrixSpanSubalgebra (reducedImage (inp.GammaOfExt e ℓ)))
          (Fin n → ZMod ℓ)) := by
  rcases inp.exists_common_ext with ⟨e, fg, tor, ss, alg, hM_c, hM_p, hGam⟩
  refine ⟨e, ?_, ?_, ?_⟩
  · rcases thm_1_1_1_c97 fg tor ss with ⟨B, hB⟩
    refine ⟨B, fun ℓ _ => ?_⟩
    have h1 := hB ℓ
    rwa [hM_p ℓ, hGam ℓ] at h1
  · intro D
    rcases thm_1_1_2_c97 fg D with ⟨L_D, hLD⟩
    refine ⟨L_D, fun ℓ _ hℓ => ?_⟩
    have h2 := hLD ℓ hℓ
    rwa [hM_c, hGam ℓ] at h2
  · rcases thm_1_1_3_c97 fg alg with ⟨L_ss, hLss⟩
    refine ⟨L_ss, fun ℓ _ hℓ => ?_⟩
    have h3 := hLss ℓ hℓ
    rwa [hGam ℓ] at h3

/-- Convert strengthened `GeometricBrauerInputC97` (built directly on `ℂ^n` with concrete
degree-2 `twistedQuotActPoly`) into `GeometricBrauerInput` by proving:
1. `hactPoly_deg` (`totalDegree ≤ 2`, via `twistedQuotActPoly_totalDegree_le_two`),
2. `W^M = 0` (`hNo_M_inv`, via `twistedQuotient_no_M_inv`),
3. `evalPt`, `rowIdx`, `hevalPt_vanish`, `hinvTestMat_det_ne` (`exists_evalPt_of_no_M_inv`),
4. `hFinite_torsion` (`finite_torsion_of_kummer_system`),
5. `hKummer_inject` from level-`0` of `hKummer_system` (`hKummer_inject_of_level_one_comparison`), and
6. `hNo_tate_inv` from `hKummer_system` + `W^M = 0` (`no_tate_inv_of_kummer_system`). -/
noncomputable def GeometricBrauerInputC97.toGeometricBrauerInput
    {n : ℕ} {M_complex : Set (Matrix.GeneralLinearGroup (Fin n) ℂ)}
    {Gamma : ∀ (ℓ : ℕ) [Fact ℓ.Prime], Subgroup (Matrix.GeneralLinearGroup (Fin n) ℤ_[ℓ])}
    (hGeneric_integral_vanish :
      ∀ (ℓ : ℕ) [Fact ℓ.Prime] (D : ℕ) (F : MvPolynomial (MatInvVar n) ℤ),
        F ∈ IntegralMatrixRelations M_complex D →
        redMatInvPoly ℓ F ∈ ResidualMatrixRelations (reducedImage (Gamma ℓ)) D)
    (br : GeometricBrauerInputC97 n M_complex Gamma) :
    GeometricBrauerInput n M_complex Gamma :=
  let actPoly := twistedQuotActPoly br.P_quot br.S_sec br.t_tate br.τ_tate
  have hactPoly_deg : ∀ i j, (actPoly i j).totalDegree ≤ 2 :=
    twistedQuotActPoly_totalDegree_le_two br.P_quot br.S_sec br.t_tate br.τ_tate
  have hKerP_stable :
      ∀ g ∈ M_complex,
        ∀ v ∈ LinearMap.ker (Matrix.toLin' (br.P_quot.map (Int.castRingHom ℂ))),
          twistedAmbientAction br.t_tate br.τ_tate g v ∈
            LinearMap.ker (Matrix.toLin' (br.P_quot.map (Int.castRingHom ℂ))) := fun g hg v hv => by
    rw [(br.hLefschetz v).mp hv g hg]
    exact hv
  have hNo_M_inv_derived :
      ∀ w : Fin br.transcRank → ℂ,
        (∀ g ∈ M_complex, ∀ i : Fin br.transcRank,
          Finset.univ.sum (fun j : Fin br.transcRank =>
            evalGL (MvPolynomial.map (Int.castRingHom ℂ) (actPoly i j)) g * w j) = 0) →
        w = 0 :=
    twistedQuotient_no_M_inv M_complex br.P_quot br.S_sec br.hPS br.t_tate br.τ_tate
      hKerP_stable br.W_transc br.hCompl br.hW_stable br.hLefschetz
  let hEx := exists_evalPt_of_no_M_inv M_complex actPoly hactPoly_deg hNo_M_inv_derived
  { BrGeom := br.BrGeom
    instAddCommGroup := br.instAddCommGroup
    GalK := br.GalK
    instGroupGalK := br.instGroupGalK
    instDistribMulActionK := br.instDistribMulActionK
    GalK' := br.GalK'
    instGroupGalK' := br.instGroupGalK'
    instDistribMulActionK' := br.instDistribMulActionK'
    resGal := br.resGal
    hresGal_compat := br.hresGal_compat
    hTorsion := br.hTorsion
    hFinite_torsion := fun ℓ a hℓ ha => by
      let _ := br.instAddCommGroup
      let _ := br.instGroupGalK'
      let _ := br.instDistribMulActionK'
      rcases br.hKummer_system ℓ hℓ with
        ⟨NS_mod, H2_mod, instNS, instH2, hH2_fin, actH2, i_kum, π_kum, redNS, redH2,
         _, _, _, hπ_surj, _⟩
      let _ := instH2 (a - 1)
      let _ := hH2_fin (a - 1)
      have ha_eq : a - 1 + 1 = a := Nat.sub_add_cancel ha
      have hfin := finite_torsion_of_kummer_system (BrGeom := br.BrGeom) (ℓ := ℓ) (a := a - 1 + 1)
        (by omega) (π_kum (a - 1)) (hπ_surj (a - 1))
      rwa [ha_eq] at hfin
    transcRank := br.transcRank
    D_Br := 2
    L_Br := br.L_Br
    actPoly := actPoly
    hactPoly_deg := hactPoly_deg
    evalPt := Classical.choose hEx
    rowIdx := Classical.choose (Classical.choose_spec hEx)
    hevalPt_vanish := (Classical.choose_spec (Classical.choose_spec hEx)).1
    hinvTestMat_det_ne := (Classical.choose_spec (Classical.choose_spec hEx)).2
    hKummer_inject := fun ℓ hfact hL => by
      let _ := br.instAddCommGroup
      let _ := br.instGroupGalK'
      let _ := br.instDistribMulActionK'
      rcases br.hKummer_system ℓ hfact.out with
        ⟨NS_mod, H2_mod, instNS, instH2, _, actH2, i_kum, π_kum, redNS, redH2,
         _, _, _, hπ_surj, hexact, _, _, _, hequiv_π, _, _, _, _, _, _, hLevel1⟩
      let _ := instNS 0
      let _ := instH2 0
      let _ := actH2 0
      rcases hLevel1 hL with ⟨U, hUker, hUcompat⟩
      let P_mod : Matrix (Fin br.transcRank) (Fin n) (ZMod ℓ) :=
        br.P_quot.map (Int.castRingHom (ZMod ℓ))
      let R : H2_mod 0 →+ (Fin br.transcRank → ZMod ℓ) :=
        (Matrix.toLin' P_mod).toAddMonoidHom.comp U
      have hRker : ∀ x : H2_mod 0, R x = 0 ↔ ∃ y : NS_mod 0, i_kum 0 y = x := hUker
      have hRcompat :
          ∀ g ∈ reducedImage (Gamma ℓ), ∃ σ : br.GalK',
            ∀ (x : H2_mod 0) (i : Fin br.transcRank),
              evalGL (Finset.univ.sum fun j =>
                MvPolynomial.C (R x j) * redMatInvPoly ℓ (actPoly i j)) g =
              (1 : ZMod ℓ) * R (σ • x - x) i := by
        intro g hg
        rcases hUcompat g hg with ⟨σ, hσ⟩
        refine ⟨σ, fun x i => ?_⟩
        rw [one_mul]
        have hB_zero : ∀ k : Fin n,
            evalGL (redMatInvPoly ℓ (twistedQuotKernelPoly br.P_quot br.S_sec br.t_tate br.τ_tate i k)) g = 0 :=
          fun k =>
            (hGeneric_integral_vanish ℓ 2
              (twistedQuotKernelPoly br.P_quot br.S_sec br.t_tate br.τ_tate i k)
              (twistedQuotKernelPoly_mem_integralRelations M_complex br.P_quot br.S_sec br.hPS
                br.t_tate br.τ_tate hKerP_stable i k)).2 g hg
        have heval := evalGL_red_twistedQuotActPoly_eq_mod br.P_quot br.S_sec br.t_tate br.τ_tate
          g i hB_zero (U x)
        exact heval.trans (by rw [← hσ x]; rfl)
      let π₀ : H2_mod 0 →+ br.BrGeom :=
        (nsmulTorsionSubgroup (B := br.BrGeom) (ℓ ^ 1)).subtype.comp (π_kum 0)
      have hπ₀_surj : ∀ b : br.BrGeom, ℓ • b = 0 → ∃ x : H2_mod 0, π₀ x = b := by
        intro b hb
        have hb' : (ℓ ^ 1) • b = 0 := by simpa [pow_one] using hb
        obtain ⟨x, hx⟩ := hπ_surj 0 ⟨b, hb'⟩
        exact ⟨x, congrArg Subtype.val hx⟩
      have hπ₀_equiv : ∀ (σ : br.GalK') (x : H2_mod 0), π₀ (σ • x) = σ • π₀ x :=
        fun σ x => hequiv_π 0 σ x
      have hexact₀ : ∀ x : H2_mod 0, π₀ x = 0 ↔ ∃ y : NS_mod 0, i_kum 0 y = x := by
        intro x
        constructor
        · intro hx
          exact (hexact 0 x).mp (Subtype.ext hx)
        · intro hy
          exact congrArg Subtype.val ((hexact 0 x).mpr hy)
      exact hKummer_inject_of_level_one_comparison (Gamma := Gamma) (actPoly := actPoly)
        ℓ (i_kum 0) π₀ hπ₀_surj hπ₀_equiv hexact₀ R hRker (1 : ZMod ℓ) hRcompat
    hNo_tate_inv := fun ℓ hℓ => by
      let _ := br.instAddCommGroup
      let _ := br.instGroupGalK'
      let _ := br.instDistribMulActionK'
      let P_C : Matrix (Fin br.transcRank) (Fin n) ℂ := br.P_quot.map (Int.castRingHom ℂ)
      rcases br.hKummer_system ℓ hℓ with
        ⟨NS_mod, H2_mod, instNS, instH2, _, actH2, i_kum, π_kum, redNS, redH2,
         ρ_C, T_V,
         hi_inj, hπ_surj, hexact, hredNS_surj, hcomm_i, hcomm_π, hequiv_π, hequiv_redH2,
         hTV_NS, hTV_ker_tors, hρ_in_M, hTV_equiv, hρ_dense, _⟩
      have hTV_act_compat :
          ∀ (h : ∀ k, H2_mod k), (∀ k, redH2 k (h (k + 1)) = h k) →
            ∀ (g : br.GalK') (i : Fin br.transcRank),
              Finset.univ.sum (fun j : Fin br.transcRank =>
                evalGL (MvPolynomial.map (Int.castRingHom ℂ) (actPoly i j)) (ρ_C g) *
                  P_C.mulVec (T_V h) j) =
              (1 : ℂ) * P_C.mulVec (T_V (fun k => let _ := instH2 k; let _ := actH2 k; g • h k - h k)) i := by
        intro h hh g i
        rw [one_mul, hTV_equiv h hh g]
        exact twistedQuotient_proj_act_eq M_complex br.P_quot br.S_sec br.hPS br.t_tate br.τ_tate
          hKerP_stable (hρ_in_M g) (T_V h) i
      exact no_tate_inv_of_kummer_system (M_complex := M_complex) (actPoly := actPoly)
        hℓ NS_mod H2_mod (instNS := instNS) (instH2 := instH2) (actH2 := actH2)
        i_kum π_kum redNS redH2 ρ_C (fun h => P_C.mulVec (T_V h)) (1 : ℂ)
        hi_inj hπ_surj hexact hredNS_surj hcomm_i hcomm_π hequiv_π hequiv_redH2
        hTV_NS hTV_ker_tors hTV_act_compat hρ_dense hNo_M_inv_derived }

/-- **C97 Theorem 1.2(1) (Eliminating `evalPt`, `rowIdx`, `hevalPt_vanish`, `hinvTestMat_det_ne`
in favor of `W^M = 0`):** -/
theorem thm_1_2_1_c97
    {n : ℕ}
    (fg : FinitelyGeneratedSpecializationInputC97 n)
    (br : GeometricBrauerInputC97 n fg.specialRes.M_complex fg.GammaGeneric) :
    let _ := br.instAddCommGroup
    let _ := br.instGroupGalK
    let _ := br.instDistribMulActionK
    Finite { b : br.BrGeom // ∀ g : br.GalK, g • b = b } := by
  let br' := br.toGeometricBrauerInput fg.hGeneric_integral_vanish
  exact Proofs.thm_1_2_1_proof fg.toFG br' (thm_1_1_2_c97 fg br'.D_Br)
    (fun ℓ hℓ =>
      have : Fact ℓ.Prime := ⟨hℓ⟩
      let _ := br'.instAddCommGroup
      let _ := br'.instGroupGalK'
      let _ := br'.instDistribMulActionK'
      konig_inverse_limit_torsion (fun a ha => br'.hFinite_torsion ℓ a hℓ ha)
        (br'.hNo_tate_inv ℓ hℓ))

def ArithmeticBrauerFromAlterationInput.toArithmeticBrauerInput
    (ar : ArithmeticBrauerFromAlterationInput) : ArithmeticBrauerInput where
  BrX := ar.BrX
  instAddCommGroupX := ar.instAddCommGroupX
  BrY := ar.BrY
  instAddCommGroupY := ar.instAddCommGroupY
  Sha := ar.Sha
  instAddCommGroupSha := ar.instAddCommGroupSha
  BrGeomInvY := ar.BrGeomInvY
  instAddCommGroupGeomY := ar.instAddCommGroupGeomY
  pullback := ar.pullback
  alterationDeg := ar.alterationDeg
  halterationDeg_pos := ar.halterationDeg_pos
  hKer_killed_by_deg :=
    let _ := ar.instAddCommGroupX
    let _ := ar.instAddCommGroupY
    let _ := ar.instAddCommGroupKX
    let _ := ar.instAddCommGroupKY
    brauer_pullback_ker_killed_by_deg ar.pullback ar.ιX ar.hιX_inj ar.ιY
      ar.gres ar.cor ar.hcomm_generic ar.alterationDeg ar.hcor_gres
  hQin_prop_2_2 := ar.hQin_prop_2_2
  qinBeta := ar.qinBeta
  hQin_exact_subquotient :=
    ar.hQin_exact_subquotient
      (fun y =>
        let _ := ar.instCommRingStein y
        let _ := ar.instDedekindStein y
        let _ := ar.instCommRingStalk y
        let _ := ar.instDomainStalk y
        let _ := ar.instAlgebraStein y
        stein_base_dvr_flat_of_injective (ar.hStein_inj y))
      (let _ := ar.instTopY
       let _ := ar.instTopP
       open_closed_range_isClopen ar.hopenImm_open ar.hopenImm_closed)
  hSha_finite := ar.hSha_finite

/-- **C97 Theorem 1.2(2):** -/
theorem thm_1_2_2_c97
    {n : ℕ}
    (fg : FinitelyGeneratedSpecializationInputC97 n)
    (br : GeometricBrauerInputC97 n fg.specialRes.M_complex fg.GammaGeneric)
    (ar : ArithmeticBrauerFromAlterationInput)
    (hGeom_inj :
      let _ := br.instAddCommGroup
      let _ := br.instGroupGalK
      let _ := br.instDistribMulActionK
      ∃ ι : ar.BrGeomInvY → { b : br.BrGeom // ∀ g : br.GalK, g • b = b },
        Function.Injective ι) :
    Finite ar.BrX := by
  let _ := ar.instAddCommGroupX
  exact Proofs.thm_1_2_2_proof fg.toFG (br.toGeometricBrauerInput fg.hGeneric_integral_vanish)
    ar.toArithmeticBrauerInput
    (thm_1_2_1_c97 fg br) hGeom_inj
    (finite_d_torsion_of_prime_torsion ar.hQin_prop_2_2 ar.halterationDeg_pos)

end IntegralMTBrauer
