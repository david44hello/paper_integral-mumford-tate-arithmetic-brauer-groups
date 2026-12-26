-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import IntegralMTBrauer.Defs.C97Interfaces
public import IntegralMTBrauer.Defs.PolySpec
public import IntegralMTBrauer.Defs.CommonFieldAndModel
public import IntegralMTBrauer.Defs.ArithmeticSteinBase
import IntegralMTBrauer.C97.C97_ApplicationWiring
import IntegralMTBrauer.C97.C97_Lemma31PolySpecialization
import IntegralMTBrauer.C97.C97_GaussNormAndSheetSpec
import IntegralMTBrauer.C97.C97_Prop32RationalChain
import IntegralMTBrauer.C97.C97_CommonFieldAndModelBridge
import IntegralMTBrauer.C97.C97_SimultaneousSpecializationBridge
import IntegralMTBrauer.C97.C97_ArithmeticSteinBaseBridge
import IntegralMTBrauer.C97.C97_BoxWireModel
import IntegralMTBrauer.C97.C97_QuotientSeparation
import IntegralMTBrauer.C97.C97_WholeWordRankBridge
import IntegralMTBrauer.Proofs.P1_Nonvacuity
import Mathlib.RingTheory.DedekindDomain.Basic

@[expose] public section

namespace IntegralMTBrauer

open AlgebraicGeometry

/-! ## Constructive Non-Vacuity Witnesses for All Strengthened C97 Application Structures

Certifies that `PrescribedTorusSeparationData` and ALL promoted C97 application input bundles
(`GaussFieldRationalSpecInput 2 3 1` via nontrivial wild `U_2(𝔽_3) ≠ ⊥` on the nontrivial quadratic
étale sheet `H(T, U) = U^2 - (1 + T)` over `K₀ = ℚ_[3][T]/(T^2 + 3) ↪ K e₀ = ℚ_[3][T]/(T^(2(e₀+1)) + 3)`
with `denomPoly = 1 + T`, `gaussNorm = 1`, and `P_sheet = Y^3 - (U - 1)/(1 + T)`, alongside the
trivial-sheet witness `H = U - T`, `P_sheet = Y^3 - T`), upgraded `MarkedTorsorRadiusInputC97`,
`StableKernelInputFromTorusSeparation`, `ResidualEquationsInputFromSharedModel`,
`SemisimpleReductionInputFromTangentAndBezout`, `SemisimpleAlgebraInputFromSmithProj`,
`Theorem11GaloisFieldExtensionInput 2` on `ℚ(√2)`, paired positive-rank
`FinitelyGeneratedSpecializationInputFromSharedModel 2` + `GeometricBrauerInputC97 2`
(`transcRank = 1`, `BrGeom = ZMod 2 × ZMod 3`, nonzero `GalK`-invariant `(1, 0)`), and
`ArithmeticBrauerSchemeInput` on `Spec ℤ[i]` with `BrX = ZMod 2`) are constructively inhabited
(`[propext, Classical.choice, Quot.sound]` only). -/

private lemma witness_gauss_ultrametric :
    ∃ (_ : GaussFieldUltrametricSpecInput 1 3 0), True := by
  refine ⟨{
    hD_nonneg := le_rfl
    wildGroup := ⊥
    wildGroup_isPGroup := IsPGroup.of_bot
    hTrivial_zero := fun _ => rfl
    specIndex := fun e₀ => e₀
    specUpperBreak := fun _ => 0
    hspecIndex_ge := fun _ _ => le_rfl
    K' := fun _ => ℤ
    instAddCommGroup := fun _ => inferInstance
    val := fun _ => {
      v := fun _ => 0
      hultra := fun _ _ _ => by simp
      hneg := fun _ => rfl
    }
    q := 1
    hq_pos := Nat.zero_lt_one
    derivTerm := fun _ _ => (1 : ℤ)
    derivCoeffVal := fun _ _ => 0
    hderivTerm_val := fun _ i _ _ => by
      have hi : i = 0 := Fin.eq_zero i
      subst hi
      simp
    hderivCoeff_ge := fun _ _ _ _ => le_rfl
    hderiv_min_idx := fun _ _ => ⟨0, one_ne_zero, rfl⟩
    hderiv_distinct := fun _ i j _ hij _ _ =>
      False.elim (hij (Subsingleton.elim i j))
    GalSpec := fun _ => PUnit
    instGroupGalSpec := fun _ => inferInstance
    galActSpec := fun _ _ x => x
    hgalActSpec_mul := fun _ _ _ _ => rfl
    precM := fun _ => 6
    hprecM := fun _ _ => by norm_num
    approxPoly := fun _ _ x => x
    approxRoot := fun _ _ => (0 : ℤ)
    liftedRoot := fun _ _ => (0 : ℤ)
    toGal := fun _ _ => PUnit.unit
    htoGal_surj := fun _ _ u => ⟨1, Subsingleton.elim _ u⟩
    hgalActSpec_faith := fun _ τ₁ τ₂ _ _ => Subsingleton.elim τ₁ τ₂
    hhensel := fun _ _ _ hne => (hne rfl).elim
    hroot_sep := fun _ g h _ hne => by
      have hg : g = 1 := Subtype.ext (Subgroup.mem_bot.mp g.2)
      have hh : h = 1 := Subtype.ext (Subgroup.mem_bot.mp h.2)
      exact (hne (hg.trans hh.symm)).elim
    hcomp_cong := fun _ _ _ _ hne => (hne rfl).elim
    hlip_valring := fun _ _ _ _ hne _ => (hne rfl).elim
    hgal_perm := fun _ _ g _ => ⟨g, rfl⟩
    hgal_val_pres := fun _ _ _ _ _ => rfl
    hgal_approx := fun _ _ _ _ => rfl
    hspec_upper_integral := fun e₀ he₀ => by
      have he : (0 : ℝ) < (e₀ : ℝ) := Nat.cast_pos.mpr he₀
      positivity
    hAbrashkin_on_GalSpec := fun e₀ s he₀ _ _ _ => by
      have he : (0 : ℝ) < (e₀ : ℝ) := Nat.cast_pos.mpr he₀
      positivity
  }, trivial⟩

private def stableKernelTorusWitness (n : ℕ) : StableKernelInputFromTorusSeparation n where
  lam := 0
  rowSpace := ⊥
  numGamma := 0
  γMat := fun j => Fin.elim0 j
  γInv := fun j => Fin.elim0 j
  hγ_inv := fun j => Fin.elim0 j
  hRowSpace_in_gamma_span_Q2 := fun f hf =>
    ⟨fun j => Fin.elim0 j, fun r => by rw [(Submodule.mem_bot ℚ).mp hf]; simp⟩
  GalIdx := fun _ => PUnit
  galOp := fun _ _ => LinearMap.id
  degE := 1
  hdegE := Nat.zero_lt_one
  weight := 0
  B_res := 1
  C_res := 1
  hB_res := zero_lt_one
  hC_res := by norm_num
  hContainer_and_torus_sep := fun _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ jSeq _ _ _ _ =>
    Fin.elim0 (jSeq 0)

private noncomputable def residualBlockProjWitness0 : ResidualEquationsInputFromBlockProj 0 where
  M_complex := {1}
  M_padic := fun _ _ => ⊥
  Gamma := fun _ _ => ⊥
  hGamma_le_M := fun _ _ => le_rfl
  hIntegral_vanishes_on_red := fun ℓ _ D F hF => by
    refine ⟨?_, fun g hg => ?_⟩
    · refine (Finset.sup_mono (fun m hm => ?_)).trans hF.1
      rw [MvPolynomial.mem_support_iff] at hm ⊢
      unfold redMatInvPoly at hm
      rw [MvPolynomial.coeff_map] at hm
      exact fun h0 => hm (by simp [h0])
    · have hg1 : g = 1 := Subsingleton.elim g 1
      subst hg1
      have h1 : evalGL (MvPolynomial.map (Int.castRingHom ℂ) F)
          (1 : Matrix.GeneralLinearGroup (Fin 0) ℂ) = 0 := hF.2 1 rfl
      have hF_const : F = MvPolynomial.C (F.coeff 0) := by
        ext m
        have hm0 : m = 0 := by ext v; rcases v with ⟨a, _⟩ | ⟨a, _⟩ <;> exact Fin.elim0 a
        subst hm0
        rw [MvPolynomial.coeff_C]
        simp
      rw [hF_const] at h1 ⊢
      simp only [evalGL, evalMatInv, MvPolynomial.map_C, MvPolynomial.eval_C,
        Int.coe_castRingHom, Int.cast_eq_zero] at h1
      simp [redMatInvPoly, evalGL, evalMatInv, h1]
  weights := fun _ => {0}
  badFrobFactor := fun _ => 1
  hbadFrobFactor_pos := fun _ => Nat.zero_lt_one
  frobCharPoly := fun _ _ => Polynomial.X - 1
  hfrob_coprime := fun _ i j hi hj hne => by
    simp only [Finset.mem_singleton] at hi hj
    exact (hne (hi.trans hj.symm)).elim
  frobOp := fun _ _ _ _ => LinearMap.id
  hfrobOp_preserves := fun _ _ _ _ _ hf => hf
  hfrobOp_annihil := fun _ _ _ _ _ _ => by simp
  auxRank := fun _ _ => 0
  auxInput := fun _ _ => stableKernelTorusWitness 0
  auxMinor := fun _ _ => 1
  hauxMinor_ne := fun _ _ _ => one_ne_zero
  psi := fun _ _ => 0
  hpsi_lam := fun _ _ _ => by simp [stableKernelTorusWitness, evalMatInv]
  hpsi_annihilator := fun _ _ _ _ _ => ⟨by simp, fun _ _ => by simp [evalGL, evalMatInv]⟩
  blockId := fun i => Fin.elim0 i
  hOffBlock_vanish := fun a => Fin.elim0 a
  hpsi_deg := fun _ _ _ i => Fin.elim0 i
  hpsi_block_proj_surj := fun D j _ ℓ _ _ _ _ f hf _ => by
    refine ⟨fun i => Fin.elim0 i, ?_⟩
    have hf_const : f = MvPolynomial.C (f.coeff 0) := by
      ext m
      have hm0 : m = 0 := by ext v; rcases v with ⟨a, _⟩ | ⟨a, _⟩ <;> exact Fin.elim0 a
      subst hm0
      simp
    have h1 : evalGL f (1 : Matrix.GeneralLinearGroup (Fin 0) (ZMod ℓ)) = 0 :=
      hf.2 1 ⟨1, Subgroup.one_mem _, map_one _⟩
    rw [hf_const] at h1 ⊢
    simp only [evalGL, evalMatInv, MvPolynomial.eval_C] at h1
    simp [diagBlockProj, h1]
  hpsi_equivariant := fun _ _ _ ℓ _ _ =>
    ⟨1, 1, ⟨1, Subgroup.one_mem _, map_one _⟩, fun _ _ => by simp⟩

private lemma witness_residual_block_proj :
    Nonempty (ResidualEquationsInputFromBlockProj 0) :=
  ⟨residualBlockProjWitness0⟩

private noncomputable def sharedModelWitness0 : SharedRationalModel 0 where
  defEqs := ∅
  M_complex := {1}
  M_padic := fun _ _ => ⊥
  hM_complex_iff_defEqs := fun g => by
    have hg : g = 1 := Subsingleton.elim g 1
    subst hg
    simp
  hM_padic_iff_defEqs := fun _ _ g => by
    have hg : g = 1 := Subsingleton.elim g 1
    subst hg
    simp

private noncomputable def residualSharedModelWitness0 : ResidualEquationsInputFromSharedModel 0 where
  model := sharedModelWitness0
  Gamma := fun _ _ => ⊥
  hGamma_le_M := fun _ _ => le_rfl
  weights := residualBlockProjWitness0.weights
  badFrobFactor := residualBlockProjWitness0.badFrobFactor
  hbadFrobFactor_pos := residualBlockProjWitness0.hbadFrobFactor_pos
  frobCharPoly := residualBlockProjWitness0.frobCharPoly
  hfrob_coprime := residualBlockProjWitness0.hfrob_coprime
  frobOp := residualBlockProjWitness0.frobOp
  hfrobOp_preserves := residualBlockProjWitness0.hfrobOp_preserves
  hfrobOp_annihil := residualBlockProjWitness0.hfrobOp_annihil
  auxRank := residualBlockProjWitness0.auxRank
  auxInput := residualBlockProjWitness0.auxInput
  auxMinor := residualBlockProjWitness0.auxMinor
  hauxMinor_ne := residualBlockProjWitness0.hauxMinor_ne
  psi := residualBlockProjWitness0.psi
  hpsi_lam := residualBlockProjWitness0.hpsi_lam
  hpsi_annihilator := residualBlockProjWitness0.hpsi_annihilator
  blockId := residualBlockProjWitness0.blockId
  hOffBlock_vanish := residualBlockProjWitness0.hOffBlock_vanish
  hpsi_deg := residualBlockProjWitness0.hpsi_deg
  hpsi_block_proj_surj := residualBlockProjWitness0.hpsi_block_proj_surj
  hpsi_equivariant := residualBlockProjWitness0.hpsi_equivariant

private lemma witness_residual_shared_model :
    Nonempty (ResidualEquationsInputFromSharedModel 0) :=
  ⟨residualSharedModelWitness0⟩

/-- Public trivial wire system used to state the concrete `PrescribedTorusSeparationData`
non-vacuity witness. -/
def witnessWireSystem : WireOrderSystem where
  Obj := Unit
  Hom := fun _ _ => Unit
  idHom := fun _ => ()
  compHom := fun _ _ => ()
  compHom_id := fun _ => rfl
  IsSurj := fun _ => True
  IsInj := fun _ => True
  logCard := fun _ => 0
  hlogCard_nonneg := fun _ => le_rfl
  State := fun _ => Unit
  le := fun _ _ => True
  le_refl := fun _ => trivial
  le_trans := fun _ _ => trivial
  le_antisymm := fun _ _ => rfl
  cold := fun _ => ()
  hot := fun _ => ()
  cold_le := fun _ => trivial
  le_hot := fun _ => trivial
  size := fun _ => 0
  size_cold := fun _ => rfl
  size_hot := fun _ => rfl
  size_mono := fun _ => le_rfl
  eq_of_le_of_size_eq := fun _ _ => rfl
  Arrow := fun _ _ _ => True
  arrow_comp := fun _ _ => trivial
  arrow_of_le := fun _ => trivial
  le_of_arrow_id := fun _ => trivial
  arrow_to_hot := fun _ _ => trivial
  restrict := fun _ _ => ()
  arrow_restrict_incl := fun _ _ _ => trivial
  arrow_restrict_iff := fun _ _ _ _ _ => Iff.rfl
  kerObj := fun _ => ()
  kerState := fun _ _ => ()
  pushforward := fun _ _ => ()
  logCard_surj := fun _ _ => by simp
  size_conservation := fun _ _ _ => by simp
  arrow_pushforward_proj := fun _ _ _ => trivial
  arrow_iff_pushforward_le := fun _ _ _ _ => Iff.rfl
  arrow_quot_descend := fun _ _ _ _ _ _ => trivial
  prodObj := fun _ => ()
  prodState := fun _ => ()
  prodHom := fun _ => ()
  arrow_prod := fun _ _ _ _ => trivial

private lemma shannonH_nonneg' {Ω α : Type*} [Fintype Ω] [Fintype α] [DecidableEq α]
    (R : Ω → α) : 0 ≤ shannonH R := by
  unfold shannonH
  rw [neg_nonneg]
  refine Finset.sum_nonpos (fun a _ => ?_)
  have hp0 : 0 ≤ readingProb R a := by
    unfold readingProb
    positivity
  have hp1 : readingProb R a ≤ 1 := by
    unfold readingProb readingFiber
    by_cases h0 : Fintype.card Ω = 0
    · simp [h0]
    · rw [div_le_one (Nat.cast_pos.mpr (Nat.pos_of_ne_zero h0))]
      exact Nat.cast_le.mpr (Finset.card_filter_le _ _)
  exact mul_nonpos_of_nonneg_of_nonpos hp0 (Real.log_nonpos hp0 hp1)

private lemma witness_prescribed_torus :
    Nonempty (PrescribedTorusSeparationData witnessWireSystem () () 1
      (fun _ => 1) (fun _ => 2) (fun _ => Nat.zero_lt_one) (fun _ => Nat.succ_pos 1)
      (fun _ => ⊥) (fun m => (m : ℝ) + 1)) := by
  refine ⟨{
    hH_sep_eventually := ⟨0, fun _ _ h hh hne => (hne (AddSubgroup.mem_bot.mp hh)).elim⟩
    hrScale_pos_eventually := ⟨0, fun m _ => by positivity⟩
    hrScale_tendsto := fun R => by
      obtain ⟨m₀, hm₀⟩ := exists_nat_gt R
      exact ⟨m₀, fun m hm => by
        have : (m₀ : ℝ) ≤ (m : ℝ) := Nat.cast_le.mpr hm
        linarith⟩
    hH_logCard_tendsto := by
      have hcard_any : ∀ (inst : Fintype (⊥ : AddSubgroup (Fin (2 * 1) → ZMod (2 * 1)))),
          @Fintype.card _ inst = 1 := fun inst =>
        (@Fintype.card_eq_one_iff _ inst).mpr
          ⟨⟨0, AddSubgroup.zero_mem _⟩, fun x => Subtype.ext (AddSubgroup.mem_bot.mp x.2)⟩
      convert (tendsto_const_nhds (x := (0 : ℝ)) (f := (Filter.atTop : Filter ℕ))) using 1
      · funext m
        rw [hcard_any _]
        simp
      · rfl
    gradedSize := fun _ _ _ _ _ _ => 0
    C_conv := 1
    hC_conv := zero_le_one
    C_read := 1
    hC_read_pos := zero_lt_one
    hRuleB0_quotient_zero := fun _ _ _ _ _ _ _ => rfl
    hRuleA_grading_contraction := fun m _ _ _ _ _ _ _ _ R₁ R₂ => by
      have : NeZero (2 * 1) := ⟨by norm_num⟩
      have hLP : 0 ≤ shannonH (fun x => (R₁ x, R₂ x)) := shannonH_nonneg' _
      have hLQ₁ : 0 ≤ shannonH R₂ := shannonH_nonneg' _
      have hLQ₂ : 0 ≤ shannonH R₁ := shannonH_nonneg' _
      have hge₁ : shannonH R₂ ≤ shannonH (fun x => (R₁ x, R₂ x)) := by
        have hc : 0 ≤ condH R₁ R₂ := condH_nonneg R₁ R₂
        unfold condH at hc; linarith
      have hge₂ : shannonH R₁ ≤ shannonH (fun x => (R₁ x, R₂ x)) := by
        have hc : 0 ≤ condH R₂ R₁ := condH_nonneg R₂ R₁
        unfold condH at hc
        rw [shannonH_prod_comm R₂ R₁] at hc
        linarith
      let t : ℝ := 1 / Real.sqrt ((m : ℝ) + 1)
      have ht : 0 ≤ t := by positivity
      let mkB : ∀ (LP LQ : ℝ), 0 ≤ LP → 0 ≤ LQ → LQ ≤ LP → BusemannCloudInput :=
        fun LP LQ hP hQ hge => {
        L_P := LP
        L_Q := LQ
        hL_P := hP
        hL_Q := hQ
        t := t
        ht := ht
        dist := 0
        hdist_nonneg := le_rfl
        h_U := -t * LQ
        h_UQ_sum := -t * LQ
        h_joint := -t * LQ + (-t * LQ)
        h_P_Q := -t * LQ
        hh_U := rfl
        hh_UQ_sum := rfl
        h_subadd := le_rfl
        h_prod := rfl
        h_prop_D6 := by
          have hnn : 0 ≤ t ^ 2 * (LP - LQ) := mul_nonneg (sq_nonneg t) (sub_nonneg.mpr hge)
          linarith
      }
      exact ⟨mkB (shannonH (fun x => (R₁ x, R₂ x))) (shannonH R₂) hLP hLQ₁ hge₁,
        mkB (shannonH (fun x => (R₁ x, R₂ x))) (shannonH R₁) hLP hLQ₂ hge₂,
        0, rfl, rfl, rfl, rfl, rfl, rfl, by simp [mkB], by simp⟩
    hRuleB_split_product := fun m _ _ _ _ _ _ _ _ => by
      have hcard_any : ∀ (inst : Fintype (⊥ : AddSubgroup (Fin (2 * 1) → ZMod (2 * 1)))),
          @Fintype.card _ inst = 1 := fun inst =>
        (@Fintype.card_eq_one_iff _ inst).mpr
          ⟨⟨0, AddSubgroup.zero_mem _⟩, fun x => Subtype.ext (AddSubgroup.mem_bot.mp x.2)⟩
      rw [hcard_any _]
      simp
    markerSize_m := fun _ => 0
    hmarkerSize_tendsto := tendsto_const_nhds
    eps_box := fun _ => 0
    heps_box_tendsto := tendsto_const_nhds
    hRuleC_marker_box := fun _ _ _ => by simp
  }⟩

private lemma evalDualTangent_at_zero_snd {n ℓ : ℕ}
    (f : MvPolynomial (MatInvVar n) (ZMod ℓ)) :
    (evalDualTangent f (0 : Matrix (Fin n) (Fin n) (ZMod ℓ))).snd = 0 := by
  have hdt : dualTangentGL (0 : Matrix (Fin n) (Fin n) (ZMod ℓ)) = 1 := by
    apply Units.ext
    ext i j
    · by_cases hij : i = j <;> simp [dualTangentGL, dualTangentMat, hij]
    · by_cases hij : i = j <;> simp [dualTangentGL, dualTangentMat, hij]
  have hev : ∀ p : MvPolynomial (MatInvVar n) (ZMod ℓ),
      evalDualTangent p 0 = TrivSqZeroExt.inl (evalGL p 1) := by
    intro p
    induction p using MvPolynomial.induction_on with
    | C a => simp [evalDualTangent, evalGL, evalMatInv]
    | add p q hp hq =>
      simp only [evalDualTangent, evalGL, evalMatInv, map_add] at hp hq ⊢
      rw [hp, hq, TrivSqZeroExt.inl_add]
    | mul_X p v hp =>
      simp only [evalDualTangent, evalGL, evalMatInv, map_mul, hdt,
        MvPolynomial.map_X, MvPolynomial.eval_X, Units.val_one, Units.inv_eq_val_inv, inv_one] at hp ⊢
      rw [hp]
      rcases v with ⟨i, j⟩ | ⟨i, j⟩
      · by_cases hij : i = j <;> simp [hij, Matrix.one_apply]
      · by_cases hij : i = j <;> simp [hij, Matrix.one_apply]
  rw [hev f]
  rfl

private lemma padicTangentLieSubmodule_bot (n ℓ : ℕ) [Fact ℓ.Prime] :
    padicTangentLieSubmodule
      ((⊥ : Subgroup (Matrix.GeneralLinearGroup (Fin n) ℤ_[ℓ])).map (padicGLToQℓ n ℓ)) = ⊥ := by
  rw [padicTangentLieSubmodule, Submodule.span_eq_bot]
  rintro X ⟨tSeq, gSeq, _, _, hg_mem, hlim⟩
  have hconst : (fun k => (tSeq k)⁻¹ • ((gSeq k).val - 1)) = fun _ => 0 := by
    funext k
    rcases hg_mem k with ⟨u, hu, hu_eq⟩
    have hu1 : u = 1 := Subgroup.mem_bot.mp hu
    subst hu1
    have hg1 : gSeq k = 1 := by rw [← hu_eq, map_one]
    rw [hg1, Units.val_one, sub_self, smul_zero]
  rw [hconst] at hlim
  exact tendsto_nhds_unique hlim tendsto_const_nhds

private lemma isClosed_bot_gl_padic (n ℓ : ℕ) [Fact ℓ.Prime] :
    IsClosed ((⊥ : Subgroup (Matrix.GeneralLinearGroup (Fin n) ℤ_[ℓ])) :
      Set (Matrix.GeneralLinearGroup (Fin n) ℤ_[ℓ])) := by
  have heq : ((⊥ : Subgroup (Matrix.GeneralLinearGroup (Fin n) ℤ_[ℓ])) :
      Set (Matrix.GeneralLinearGroup (Fin n) ℤ_[ℓ])) = {1} := by
    ext g; simp
  rw [heq]
  exact isClosed_singleton

private lemma witness_semisimple_tangent :
    Nonempty (SemisimpleReductionInputFromTangentAndBezout 1 {1}
      (fun _ _ => ⊥) (fun _ _ => ⊥) (fun _ _ => ⊥)) := by
  refine ⟨{
    dimS := 0
    C_S := 1
    hC_S := Nat.zero_lt_one
    E_def := 0
    J_jordan := 1
    hJ_jordan_pos := le_rfl
    L_S := 2
    hE_lt_LS := by norm_num
    hJ_lt_LS := by norm_num
    D_ss := 2
    hD_ss := le_rfl
    hComm_in_S := fun _ _ _ g h hg hh => by
      have hg1 : g = 1 := Subgroup.mem_bot.mp hg
      have hh1 : h = 1 := Subgroup.mem_bot.mp hh
      subst hg1; subst hh1; simp
    hNoether_card := fun ℓ _ _ => by
      have hsub : reducedImage (⊥ : Subgroup (Matrix.GeneralLinearGroup (Fin 1) ℤ_[ℓ])) = ⊥ := by
        simp [reducedImage]
      rw [hsub]; simp
    hJordan_complex := fun m hm G _ => by
      have hm0 : m = 0 := Nat.eq_zero_of_le_zero hm
      subst hm0
      refine ⟨⊤, inferInstance, fun x y => Subsingleton.elim _ _, ?_⟩
      simp
    hGamma_closed := fun ℓ _ _ _ => by
      have hset : { A : Matrix (Fin 1) (Fin 1) ℤ_[ℓ] |
          ∃ g ∈ (⊥ : Subgroup (Matrix.GeneralLinearGroup (Fin 1) ℤ_[ℓ])), g.val = A } = {1} := by
        ext A; simp only [Set.mem_ofPred_eq, Subgroup.mem_bot, Set.mem_singleton_iff]
        constructor
        · rintro ⟨g, rfl, rfl⟩; rfl
        · rintro rfl; exact ⟨1, rfl, rfl⟩
      rw [hset]
      exact isClosed_singleton
    hLie_tangent := fun ℓ _ _ _ _ => by
      let eqS : Set (MvPolynomial (MatInvVar 1) ℤ) :=
        { MvPolynomial.X (Sum.inl (0, 0)) - MvPolynomial.C (1 : ℤ) }
      refine ⟨∅, eqS, ⊤, ⊥, finrank_bot _ _,
        fun _ hf => False.elim hf,
        fun _ hf => False.elim hf,
        fun _ _ => Submodule.mem_top,
        fun Y _ hY1 => by
          rw [pow_one] at hY1
          exact (Submodule.mem_bot (ZMod ℓ)).mpr hY1,
        fun _ _ X hX => by
          have hX0 : X = 0 := (Submodule.mem_bot (ZMod ℓ)).mp hX
          simp [hX0],
        fun F _ Y hY => by
          have hY0 : Y = 0 := (Submodule.mem_bot (ZMod ℓ)).mp hY
          subst hY0
          exact evalDualTangent_at_zero_snd (redMatInvPoly ℓ F),
        le_antisymm (Submodule.span_le.mpr (fun Z ⟨Y, hY, X, hX, hZ⟩ => by
          have hY0 : Y = 0 := (Submodule.mem_bot (ZMod ℓ)).mp hY
          have hX0 : X = 0 := (Submodule.mem_bot (ZMod ℓ)).mp hX
          rw [hZ, hY0, hX0]; simp)) bot_le,
        fun F hF y hy => by
          have hF' : F = MvPolynomial.X (Sum.inl (0, 0)) - MvPolynomial.C (1 : ℤ) :=
            Set.mem_singleton_iff.mp hF
          have hy1 : y = 1 := Subgroup.mem_bot.mp hy
          subst hF'; subst hy1
          simp [evalGL, evalMatInv],
        fun Y hY => by
          have h0 := hY (MvPolynomial.X (Sum.inl (0, 0)) - MvPolynomial.C (1 : ℤ))
            (Set.mem_singleton _)
          have hY00 : Y 0 0 = 0 := by
            simpa [evalDualTangent, redMatInvPoly, evalGL, evalMatInv, dualTangentGL,
              dualTangentMat] using h0
          rw [Submodule.mem_bot]
          ext i j; fin_cases i; fin_cases j; exact hY00⟩
    hExceptional_semisimple := fun ℓ _ _ => by
      refine ⟨isClosed_bot_gl_padic 1 ℓ, isClosed_bot_gl_padic 1 ℓ, ?_, ?_⟩
      · rw [padicTangentLieSubmodule_bot]
        refine le_antisymm (Submodule.span_le.mpr ?_) bot_le
        rintro Z ⟨X, hX, Y, hY, rfl⟩
        rw [Submodule.mem_bot] at hX hY
        simp [hX, hY]
      · intro Γ₀ _ B a hΓ₀ g hg
        rcases hg with ⟨u, hu, rfl⟩
        have hu1 : u = 1 := Subgroup.mem_bot.mp hu
        subst hu1
        exact hΓ₀ ⟨1, Subgroup.one_mem _⟩ (Subgroup.one_mem Γ₀)
  }⟩

private lemma witness_semisimple_alg_smith :
    Nonempty (SemisimpleAlgebraInputFromSmithProj 1 {1} (fun _ _ => ⊥)) := by
  have hSS : IsSemisimpleModule (⊥ : Subalgebra ℚ (Matrix (Fin 1) (Fin 1) ℚ)) (Fin 1 → ℚ) := by
    have hcomp : ComplementedLattice (Submodule (⊥ : Subalgebra ℚ (Matrix (Fin 1) (Fin 1) ℚ)) (Fin 1 → ℚ)) := by
      refine ⟨fun S => ?_⟩
      by_cases h0 : S = ⊥
      · subst h0; exact ⟨⊤, isCompl_bot_top⟩
      · refine ⟨⊥, ?_⟩
        have htop : S = ⊤ := by
          rw [eq_top_iff]
          obtain ⟨v, hvS, hv0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot h0
          have hv00 : v 0 ≠ 0 := by
            intro h
            apply hv0
            ext i; fin_cases i; exact h
          intro w _
          let q : ℚ := w 0 / v 0
          let A : (⊥ : Subalgebra ℚ (Matrix (Fin 1) (Fin 1) ℚ)) := ⟨algebraMap ℚ _ q, Subalgebra.algebraMap_mem _ _⟩
          have hAw : A • v = w := by
            ext i; fin_cases i
            change (Matrix.mulVec (algebraMap ℚ (Matrix (Fin 1) (Fin 1) ℚ) q) v) 0 = w 0
            simp [Matrix.mulVec, dotProduct, Algebra.algebraMap_eq_smul_one, q, hv00]
          rw [← hAw]
          exact S.smul_mem A hvS
        rw [htop]
        exact isCompl_top_bot
    exact { toComplementedLattice := hcomp }
  refine ⟨{
    algQ := ⊥
    hNatural_semisimple_Q := hSS
    hAnn_iff := fun y => by
      constructor
      · intro h g hg
        rw [Set.mem_singleton_iff] at hg
        subst hg
        have h1 := h 1 (Subalgebra.one_mem _)
        rw [Fintype.sum_prod_type] at h1 ⊢
        simp only [Fin.sum_univ_one, Matrix.one_apply_eq, mul_one, Units.val_one] at h1 ⊢
        have hy0 : y (0, 0) = 0 := Int.cast_eq_zero.mp h1
        simp [hy0]
      · intro h M hM
        rw [Algebra.mem_bot] at hM
        rcases hM with ⟨q, rfl⟩
        have h1 := h 1 rfl
        rw [Fintype.sum_prod_type] at h1 ⊢
        simp only [Fin.sum_univ_one, Units.val_one, Matrix.one_apply_eq, mul_one,
          Algebra.algebraMap_eq_smul_one, Matrix.smul_apply, smul_eq_mul] at h1 ⊢
        have hy0 : y (0, 0) = 0 := Int.cast_eq_zero.mp h1
        simp [hy0]
  }⟩

private lemma witness_arithmetic_brauer_alt :
    ∃ (ar : ArithmeticBrauerFromAlterationInput),
      ar.BrX = ZMod 2 ∧ ar.StalkIdx = PUnit ∧
      (∀ y, ar.SteinBase y = ℤ) ∧ (∀ y, ar.StalkDom y = ℤ) := by
  refine ⟨{
    BrX := ZMod 2
    instAddCommGroupX := inferInstance
    BrY := PUnit
    instAddCommGroupY := inferInstance
    BrKX := ZMod 2
    instAddCommGroupKX := inferInstance
    BrKY := ZMod 2
    instAddCommGroupKY := inferInstance
    Sha := PUnit
    instAddCommGroupSha := inferInstance
    BrGeomInvY := PUnit
    instAddCommGroupGeomY := inferInstance
    pullback := 0
    ιX := AddMonoidHom.id (ZMod 2)
    hιX_inj := Function.injective_id
    ιY := 0
    gres := 0
    cor := 0
    hcomm_generic := fun _ => rfl
    alterationDeg := 2
    halterationDeg_pos := by norm_num
    hcor_gres := fun g => by
      change (0 : ZMod 2) = (2 : ℕ) • g
      fin_cases g <;> decide
    StalkIdx := PUnit
    SteinBase := fun _ => ℤ
    instCommRingStein := fun _ => inferInstance
    instDedekindStein := fun _ => inferInstance
    StalkDom := fun _ => ℤ
    instCommRingStalk := fun _ => inferInstance
    instDomainStalk := fun _ => inferInstance
    instAlgebraStein := fun _ => Algebra.id ℤ
    hStein_inj := fun _ => Function.injective_id
    YTop := PUnit
    PTop := PUnit
    instTopY := inferInstance
    instTopP := inferInstance
    openImm := id
    hopenImm_open := IsOpenMap.id
    hopenImm_closed := IsClosedMap.id
    hQin_prop_2_2 := fun _ _ => inferInstance
    qinBeta := 0
    hQin_exact_subquotient := fun _ _ =>
      ⟨⊥, ⊥, PUnit, inferInstance, 0, 0, le_rfl, bot_le, inferInstance,
        ⟨{PUnit.unit}, fun y _ => ⟨PUnit.unit, Finset.mem_singleton_self _, by simp⟩⟩,
        fun _ => ⟨PUnit.unit, rfl⟩,
        fun x y _ => by simp⟩
    hSha_finite := inferInstance
  }, rfl, rfl, fun _ => rfl, fun _ => rfl⟩

private noncomputable def witness_marked_radius_c97 :
    MarkedTorsorRadiusInputC97 1 3 3 1 1 ⊥ where
  ha := zero_lt_one
  he := Or.inl rfl
  D := fun _ => 0
  Dslope := fun _ => 0
  compDeg := fun _ => 1
  u_join := 0
  hu_join_le := by simp
  hcompDeg_below := fun _ _ => rfl
  hcompDeg_above := fun u hu1 hu2 => by simp at hu2; linarith
  hD_init := by simp
  hCTT_genus := fun u hu1 hu2 => by simp at hu2; linarith
  hCTT_annulus := fun u₁ u₂ h1 h12 h2 => by simp at h2; linarith
  hcofinal_cuts := fun hlt => by simp at hlt
  hHilbert_tame := fun h => (h rfl).elim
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
  MarkingExtends := fun _ => True
  hMarking_of_compatible_sections := fun _ _ _ => trivial

private def dyadicWitA (m : ℕ) : ℕ := 2 * (m + 1)
private def dyadicWitB (m : ℕ) : ℕ := 2 * (m + 1)
private def dyadicWitU (m : ℕ) : ℕ := m + 1
private def dyadicWitQ (m : ℕ) : ℕ := 2 ^ (dyadicWitB m)
private def dyadicWitL (m : ℕ) : ℕ := 2 ^ (dyadicWitA m)
private def dyadicWitK (m : ℕ) : ℝ := ((2 ^ (2 * (m + 1)) : ℕ) : ℝ)
private abbrev dyadicWitN (m : ℕ) : ℕ := 2 ^ (dyadicWitA m + dyadicWitB m) * 1

private lemma dyadicWitN_eq_mul (m : ℕ) : dyadicWitN m = dyadicWitQ m * dyadicWitL m := by
  dsimp [dyadicWitN, dyadicWitQ, dyadicWitL, dyadicWitA, dyadicWitB]
  rw [mul_one, pow_add]

private lemma dyadicWitK_ge_4 (m : ℕ) : (4 : ℝ) ≤ dyadicWitK m := by
  have hnat : 4 ≤ 2 ^ (2 * (m + 1)) := by
    have h1 : 2 ≤ 2 * (m + 1) := by omega
    calc 4 = 2 ^ 2 := by norm_num
      _ ≤ 2 ^ (2 * (m + 1)) := Nat.pow_le_pow_right (by norm_num) h1
  dsimp [dyadicWitK]
  exact_mod_cast hnat

private lemma log_dyadicWitK (m : ℕ) :
    Real.log (dyadicWitK m) = (2 * ((m : ℝ) + 1)) * Real.log 2 := by
  dsimp [dyadicWitK]
  rw [Nat.cast_pow, Nat.cast_ofNat, Real.log_pow]
  push_cast; ring

private noncomputable def dyadicWitBoxData : BoxWireScaleData where
  U := Ultrafilter.of Filter.atTop
  hU_atTop := Ultrafilter.of_le Filter.atTop
  kSeq := dyadicWitK
  NSeq := dyadicWitN
  hN_pos := fun m => by
    dsimp [dyadicWitN]
    exact Nat.mul_pos (Nat.pow_pos Nat.zero_lt_two) Nat.zero_lt_one
  hr_tendsto := by
    have hlin : Filter.Tendsto (fun m : ℕ => (2 * ((m : ℝ) + 1)) * Real.log 2)
        Filter.atTop Filter.atTop := by
      have h1 : Filter.Tendsto (fun m : ℕ => (m : ℝ) + 1) Filter.atTop Filter.atTop :=
        Filter.tendsto_atTop_add_const_right _ 1 tendsto_natCast_atTop_atTop
      have h2 : Filter.Tendsto (fun m : ℕ => (2 : ℝ) * ((m : ℝ) + 1)) Filter.atTop Filter.atTop :=
        Filter.Tendsto.const_mul_atTop (by norm_num : (0 : ℝ) < 2) h1
      exact Filter.Tendsto.atTop_mul_const (Real.log_pos one_lt_two) h2
    have hlog : Filter.Tendsto (fun m : ℕ => Real.log (dyadicWitK m)) Filter.atTop Filter.atTop :=
      hlin.congr (fun m => (log_dyadicWitK m).symm)
    exact hlog.mono_left (Ultrafilter.of_le Filter.atTop)
  C_mod := 2
  hC_mod := by norm_num
  hN_log_le := Filter.Eventually.of_forall fun m => by
    have hN_cast : (dyadicWitN m : ℝ) = (dyadicWitK m) ^ 2 := by
      rw [dyadicWitN_eq_mul]
      dsimp [dyadicWitQ, dyadicWitL, dyadicWitA, dyadicWitB, dyadicWitK]
      push_cast; ring
    rw [hN_cast, Real.log_pow]; norm_num

private noncomputable def dyadicWitRaw :
    dyadicWitBoxData.ApproxRaw (MixedSubquotSeq.fullSeq 2 dyadicWitN) :=
  periodicBoxRaw dyadicWitBoxData 2 dyadicWitQ

private lemma dyadicWitRaw_sets_card (m : ℕ) :
    haveI : NeZero (dyadicWitN m) := ⟨(dyadicWitBoxData.hN_pos m).ne'⟩
    (dyadicWitRaw.sets m).card = (periodicBox (p := 2) (N := dyadicWitN m) (dyadicWitQ m)).card := by
  classical
  have : NeZero (dyadicWitN m) := ⟨(dyadicWitBoxData.hN_pos m).ne'⟩
  change ((periodicBox (p := 2) (N := dyadicWitN m) (dyadicWitQ m)).image
    (MixedSubquotSeq.fullSeqEquiv 2 dyadicWitN m)).card = _
  exact Finset.card_image_of_injective _ (MixedSubquotSeq.fullSeqEquiv 2 dyadicWitN m).injective

private noncomputable def dyadicWitReal :
    FiniteWireSeqRealization dyadicWitBoxData.toWireOrderSystem dyadicWitK dyadicWitN :=
  dyadicWitBoxData.toFiniteWireSeqRealization

private noncomputable def dyadicWitS :
    dyadicWitBoxData.toWireOrderSystem.State
      (dyadicWitReal.realObj (MixedSubquotSeq.fullSeq 2 dyadicWitN)) :=
  dyadicWitBoxData.transportState (MixedSubquotSeq.fullSeq 2 dyadicWitN)
    (Quotient.out (Quotient.mk dyadicWitBoxData.objSetoid (MixedSubquotSeq.fullSeq 2 dyadicWitN)))
    (Quotient.mk (dyadicWitBoxData.stateSetoid (MixedSubquotSeq.fullSeq 2 dyadicWitN)) dyadicWitRaw)

private lemma dyadicWit_logG0 :
    dyadicWitBoxData.toWireOrderSystem.logCard
      (dyadicWitReal.realObj (MixedSubquotSeq.fullSeq 0 dyadicWitN)) = 0 := by
  apply dyadicWitReal.realObj_logCard
  have hcard1 : ∀ m, Nat.card ((MixedSubquotSeq.fullSeq 0 dyadicWitN).carrier m) = 1 := fun m => by
    have hsub : Subsingleton ((MixedSubquotSeq.fullSeq 0 dyadicWitN).carrier m) := by
      refine ⟨fun a b => ?_⟩
      induction a using QuotientAddGroup.induction_on with | H x =>
      induction b using QuotientAddGroup.induction_on with | H y =>
      have hxy : x = y := Subtype.ext (funext fun i => Fin.elim0 i)
      rw [hxy]
    exact @Nat.card_unique _ ⟨0⟩ hsub
  convert (tendsto_const_nhds (x := (0 : ℝ)) (f := Filter.atTop)) using 1
  funext m; rw [hcard1 m]; simp

private lemma periodicBox_card_congr {p N₁ N₂ Q : ℕ} (hN : N₁ = N₂)
    [NeZero N₁] [NeZero N₂] :
    (periodicBox (p := p) (N := N₁) Q).card = (periodicBox (p := p) (N := N₂) Q).card := by
  subst hN; rfl

private lemma dyadicWit_size_S : dyadicWitBoxData.toWireOrderSystem.size dyadicWitS = 2 := by
  classical
  let G2 := MixedSubquotSeq.fullSeq 2 dyadicWitN
  let G2_out := Quotient.out (Quotient.mk dyadicWitBoxData.objSetoid G2)
  have hG2_rel : dyadicWitBoxData.ObjRel G2 G2_out :=
    dyadicWitBoxData.objSetoid.iseqv.symm (@Quotient.exact _ dyadicWitBoxData.objSetoid _ _ (Quotient.out_eq _))
  have hQ_pos : ∀ m, 0 < dyadicWitQ m := fun _ => Nat.pow_pos Nat.zero_lt_two
  have hL_pos : ∀ m, 0 < dyadicWitL m := fun _ => Nat.pow_pos Nat.zero_lt_two
  change dyadicWitBoxData.setSize G2_out
    (dyadicWitRaw.imageHom (dyadicWitBoxData.castHomAt G2 G2_out)).sets = 2
  rw [dyadicWitBoxData.transportState_setSize hG2_rel dyadicWitRaw]
  have hlog_bd : Filter.Tendsto (dyadicWitBoxData.setRatio G2 dyadicWitRaw.sets)
      (dyadicWitBoxData.U : Filter ℕ) (nhds 2) := by
    have hhi : Filter.Tendsto
        (fun m => 2 + 2 * Real.log 3 / Real.log (dyadicWitK m))
        (dyadicWitBoxData.U : Filter ℕ) (nhds 2) := by
      have h0 : Filter.Tendsto (fun m => (2 * Real.log 3) * (Real.log (dyadicWitK m))⁻¹)
          (dyadicWitBoxData.U : Filter ℕ) (nhds 0) := by
        have hinv : Filter.Tendsto (fun m => (Real.log (dyadicWitK m))⁻¹)
            (dyadicWitBoxData.U : Filter ℕ) (nhds 0) :=
          tendsto_inv_atTop_zero.comp dyadicWitBoxData.hr_tendsto
        simpa using tendsto_const_nhds.mul hinv
      simpa [div_eq_mul_inv] using tendsto_const_nhds.add h0
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hhi ?_ ?_
    · filter_upwards [dyadicWitBoxData.hr_pos] with m hm
      have : NeZero (dyadicWitN m) := ⟨(dyadicWitBoxData.hN_pos m).ne'⟩
      have hcard : (dyadicWitRaw.sets m).card =
          (periodicBox (p := 2) (N := dyadicWitN m) (dyadicWitQ m)).card :=
        dyadicWitRaw_sets_card m
      have hlo := (periodicBox_card_bounds (p := 2) (Q := dyadicWitQ m) (L := dyadicWitL m)
        (hQ_pos m) (hL_pos m)).1
      have hlo_cast : (dyadicWitQ m) ^ 2 ≤
          (periodicBox (p := 2) (N := dyadicWitN m) (dyadicWitQ m)).card := by
        have : NeZero (dyadicWitQ m * dyadicWitL m) := ⟨(Nat.mul_pos (hQ_pos m) (hL_pos m)).ne'⟩
        have h1 := periodicBox_card_congr (p := 2) (Q := dyadicWitQ m) (dyadicWitN_eq_mul m)
        linarith
      have hloR : (dyadicWitK m) ^ 2 ≤ ((dyadicWitRaw.sets m).card : ℝ) := by
        rw [hcard]
        have h1 : ((dyadicWitQ m : ℝ) ^ 2) ≤
            ((periodicBox (p := 2) (N := dyadicWitN m) (dyadicWitQ m)).card : ℝ) := by
          exact_mod_cast hlo_cast
        simpa [dyadicWitQ, dyadicWitB, dyadicWitK] using h1
      have hk_pos : 0 < dyadicWitK m := lt_of_lt_of_le (by norm_num) (dyadicWitK_ge_4 m)
      have hlog : 2 * Real.log (dyadicWitK m) ≤ Real.log ((dyadicWitRaw.sets m).card : ℝ) := by
        have h2log : (2 : ℝ) * Real.log (dyadicWitK m) = Real.log ((dyadicWitK m) ^ 2) := by
          rw [Real.log_pow]; norm_num
        rw [h2log]
        exact Real.log_le_log (pow_pos hk_pos 2) hloR
      have hm' : 0 < Real.log (dyadicWitK m) := hm
      change (2 : ℝ) ≤ Real.log ((dyadicWitRaw.sets m).card : ℝ) / Real.log (dyadicWitK m)
      rw [le_div_iff₀ hm']
      exact hlog
    · filter_upwards [dyadicWitBoxData.hr_pos] with m hm
      have : NeZero (dyadicWitN m) := ⟨(dyadicWitBoxData.hN_pos m).ne'⟩
      have hcard : (dyadicWitRaw.sets m).card =
          (periodicBox (p := 2) (N := dyadicWitN m) (dyadicWitQ m)).card :=
        dyadicWitRaw_sets_card m
      have hhi_b := (periodicBox_card_bounds (p := 2) (Q := dyadicWitQ m) (L := dyadicWitL m)
        (hQ_pos m) (hL_pos m)).2
      have hhi_cast : (periodicBox (p := 2) (N := dyadicWitN m) (dyadicWitQ m)).card ≤
          (2 * dyadicWitQ m + 1) ^ 2 := by
        have : NeZero (dyadicWitQ m * dyadicWitL m) := ⟨(Nat.mul_pos (hQ_pos m) (hL_pos m)).ne'⟩
        have h1 := periodicBox_card_congr (p := 2) (Q := dyadicWitQ m) (dyadicWitN_eq_mul m)
        linarith
      have h3k : ((2 * dyadicWitQ m + 1 : ℕ) : ℝ) ≤ 3 * dyadicWitK m := by
        have h4 := dyadicWitK_ge_4 m
        have hq : (dyadicWitQ m : ℝ) = dyadicWitK m := rfl
        push_cast; linarith
      have hhiR : ((dyadicWitRaw.sets m).card : ℝ) ≤ (3 * dyadicWitK m) ^ 2 := by
        rw [hcard]
        have h1 : ((periodicBox (p := 2) (N := dyadicWitN m) (dyadicWitQ m)).card : ℝ) ≤
            ((2 * dyadicWitQ m + 1 : ℕ) : ℝ) ^ 2 := by exact_mod_cast hhi_cast
        exact h1.trans (pow_le_pow_left₀ (by positivity) h3k 2)
      have hcard_pos : (0 : ℝ) < ((dyadicWitRaw.sets m).card : ℝ) :=
        Nat.cast_pos.mpr (Finset.card_pos.mpr ⟨0, dyadicWitRaw.zero_mem m⟩)
      have hk_pos : 0 < dyadicWitK m := lt_of_lt_of_le (by norm_num) (dyadicWitK_ge_4 m)
      have hlog : Real.log ((dyadicWitRaw.sets m).card : ℝ) ≤
          2 * Real.log (dyadicWitK m) + 2 * Real.log 3 := by
        calc Real.log ((dyadicWitRaw.sets m).card : ℝ)
            ≤ Real.log ((3 * dyadicWitK m) ^ 2) := Real.log_le_log hcard_pos hhiR
          _ = 2 * Real.log (3 * dyadicWitK m) := by rw [Real.log_pow]; push_cast; rfl
          _ = 2 * (Real.log 3 + Real.log (dyadicWitK m)) := by rw [Real.log_mul (by norm_num) hk_pos.ne']
          _ = 2 * Real.log (dyadicWitK m) + 2 * Real.log 3 := by ring
      have hm' : 0 < Real.log (dyadicWitK m) := hm
      change Real.log ((dyadicWitRaw.sets m).card : ℝ) / Real.log (dyadicWitK m) ≤
        2 + 2 * Real.log 3 / Real.log (dyadicWitK m)
      rw [div_le_iff₀ hm']
      have hrhs : (2 + 2 * Real.log 3 / Real.log (dyadicWitK m)) * Real.log (dyadicWitK m) =
          2 * Real.log (dyadicWitK m) + 2 * Real.log 3 := by
        field_simp [hm'.ne']
      linarith
  exact tendsto_nhds_unique
    (dyadicWitBoxData.setSize_tendsto G2 dyadicWitRaw.sets dyadicWitRaw.nonempty) hlog_bd

private lemma opposed_periodicBox_card_le_of_eq {p N Q L : ℕ}
    (hQ : 0 < Q) (hL : 0 < L) (hN : N = Q * L) [NeZero N]
    {D : AddSubgroup (Fin p → ZMod N)}
    (hD : ∀ x : Fin p → ZMod N, x ∈ D → L • x = 0)
    [DecidablePred (fun x : Fin p → ZMod N => x ∈ D)] :
    ((finsetAdd (periodicBox (p := p) (N := N) Q) (periodicBox Q)).filter
      (fun x => x ∈ D)).card ≤ 5 ^ p := by
  classical
  subst hN
  have h1 := (opposed_periodicBox_digit_tests (p := p) (Q := Q) (L := L) hQ hL).1
  refine (Finset.card_le_card ?_).trans h1
  intro x hx
  rcases Finset.mem_filter.mp hx with ⟨hsum, hmem⟩
  exact Finset.mem_filter.mpr ⟨hsum, hD x hmem⟩

private lemma dyadicWit_opposed_card_le (m : ℕ) :
    haveI : NeZero (dyadicWitN m) := ⟨(dyadicWitBoxData.hN_pos m).ne'⟩
    letI := Classical.decPred
      (fun v : Fin 2 → ZMod (dyadicWitN m) =>
        v ∈ mixedLowBinSub (dyadicWitA m) (dyadicWitB m) (dyadicWitA m) 1)
    ((finsetAdd (periodicBox (p := 2) (N := dyadicWitN m) (dyadicWitQ m))
      (periodicBox (dyadicWitQ m))).filter
        (fun v => v ∈ mixedLowBinSub (dyadicWitA m) (dyadicWitB m) (dyadicWitA m) 1)).card ≤ 5 ^ 2 := by
  have : NeZero (dyadicWitN m) := ⟨(dyadicWitBoxData.hN_pos m).ne'⟩
  let _ := Classical.decPred
    (fun v : Fin 2 → ZMod (dyadicWitN m) =>
      v ∈ mixedLowBinSub (dyadicWitA m) (dyadicWitB m) (dyadicWitA m) 1)
  exact opposed_periodicBox_card_le_of_eq (p := 2) (N := dyadicWitN m)
    (Q := dyadicWitQ m) (L := dyadicWitL m)
    (Nat.pow_pos Nat.zero_lt_two) (Nat.pow_pos Nat.zero_lt_two) (dyadicWitN_eq_mul m)
    (fun x hx => by
      change (2 ^ min (dyadicWitA m) (dyadicWitA m) : ℕ) • x = 0 at hx
      simpa [min_self, dyadicWitL] using hx)

private lemma dyadicWit_cold_a :
    let W := dyadicWitBoxData.toWireOrderSystem
    let real := dyadicWitReal
    let G2 := MixedSubquotSeq.fullSeq 2 dyadicWitN
    let D_a := fun m => mixedLowBinSub (dyadicWitA m) (dyadicWitB m) (dyadicWitA m) 1
    W.size (W.restrict (real.realHom (G2.subIncl D_a (fun _ => bot_le) (fun _ => le_top))) dyadicWitS) = 0 := by
  classical
  intro W real G2 D_a
  let G2_out := Quotient.out (Quotient.mk dyadicWitBoxData.objSetoid G2)
  have hG2_rel : dyadicWitBoxData.ObjRel G2 G2_out :=
    dyadicWitBoxData.objSetoid.iseqv.symm (@Quotient.exact _ dyadicWitBoxData.objSetoid _ _ (Quotient.out_eq _))
  let D_seq := G2.subSeq D_a (fun _ => bot_le) (fun _ => le_top)
  let i_D := real.realHom (G2.subIncl D_a (fun _ => bot_le) (fun _ => le_top))
  have hle0 : W.size (W.restrict i_D dyadicWitS) ≤ 0 := by
    let D_out := Quotient.out (Quotient.mk dyadicWitBoxData.objSetoid D_seq)
    rcases @Quotient.exact _ dyadicWitBoxData.objSetoid _ _
      (Quotient.out_eq (Quotient.mk dyadicWitBoxData.objSetoid D_seq)) with ⟨mD, hmD⟩
    rcases hG2_rel with ⟨mG, hmG⟩
    let resRaw : dyadicWitBoxData.ApproxRaw D_out :=
      (dyadicWitRaw.imageHom (dyadicWitBoxData.castHomAt G2 G2_out)).restrictHom
        (fun m => (dyadicWitBoxData.castHomAt G2 G2_out m).comp
          ((G2.subIncl D_a (fun _ => bot_le) (fun _ => le_top) m).comp
            (dyadicWitBoxData.castHomAt D_out D_seq m)))
    change dyadicWitBoxData.setSize D_out resRaw.sets ≤ 0
    have hconst : Filter.Tendsto (fun m => Real.log (5 ^ 2 : ℝ) / Real.log (dyadicWitK m))
        (dyadicWitBoxData.U : Filter ℕ) (nhds 0) := by
      have hinv : Filter.Tendsto (fun m => (Real.log (dyadicWitK m))⁻¹)
          (dyadicWitBoxData.U : Filter ℕ) (nhds 0) :=
        tendsto_inv_atTop_zero.comp dyadicWitBoxData.hr_tendsto
      simpa [div_eq_mul_inv] using tendsto_const_nhds.mul hinv
    have hle_c : ∀ᶠ m in (dyadicWitBoxData.U : Filter ℕ),
        dyadicWitBoxData.setRatio D_out resRaw.sets m ≤
        Real.log (5 ^ 2 : ℝ) / Real.log (dyadicWitK m) := by
      filter_upwards [dyadicWitBoxData.hr_pos,
        dyadicWitBoxData.hU_atTop (Filter.Ici_mem_atTop (max mD mG))] with m hrpos hm
      have : NeZero (dyadicWitN m) := ⟨(dyadicWitBoxData.hN_pos m).ne'⟩
      have hmD' : mD ≤ m := (le_max_left _ _).trans hm
      have hmG' : mG ≤ m := (le_max_right _ _).trans hm
      have hG_inj := (dyadicWitBoxData.castHomAt_bijective_of_eq (hmG m hmG')).1
      have hD_inj := (dyadicWitBoxData.castHomAt_bijective_of_eq (hmD m hmD')).1
      have hsub_inj : Function.Injective (G2.subIncl D_a (fun _ => bot_le) (fun _ => le_top) m) :=
        G2.subIncl_injective D_a (fun _ => bot_le) (fun _ => le_top) m
      let ψ : D_out.carrier m → Fin 2 → ZMod (dyadicWitN m) := fun x =>
        (MixedSubquotSeq.fullSeqEquiv 2 dyadicWitN m).symm
          (G2.subIncl D_a (fun _ => bot_le) (fun _ => le_top) m
            (dyadicWitBoxData.castHomAt D_out D_seq m x))
      have hψ_inj : Function.Injective ψ :=
        (MixedSubquotSeq.fullSeqEquiv 2 dyadicWitN m).symm.injective.comp (hsub_inj.comp hD_inj)
      have hmaps : (resRaw.sets m).image ψ ⊆
          (finsetAdd (periodicBox (p := 2) (N := dyadicWitN m) (dyadicWitQ m))
            (periodicBox (dyadicWitQ m))).filter (fun v => v ∈ D_a m) := by
        intro v hv
        rcases Finset.mem_image.mp hv with ⟨x, hx, rfl⟩
        have hx' : (dyadicWitBoxData.castHomAt G2 G2_out m)
            (G2.subIncl D_a (fun _ => bot_le) (fun _ => le_top) m
              (dyadicWitBoxData.castHomAt D_out D_seq m x)) ∈
            finsetAdd ((dyadicWitRaw.sets m).image (dyadicWitBoxData.castHomAt G2 G2_out m))
              ((dyadicWitRaw.sets m).image (dyadicWitBoxData.castHomAt G2 G2_out m)) :=
          (Finset.mem_filter.mp hx).2
        rw [Finset.mem_filter]
        constructor
        · rcases mem_finsetAdd.mp hx' with ⟨a₁, ha₁, a₂, ha₂, hab⟩
          rcases Finset.mem_image.mp ha₁ with ⟨g₁, hg₁, rfl⟩
          rcases Finset.mem_image.mp ha₂ with ⟨g₂, hg₂, rfl⟩
          rcases Finset.mem_image.mp hg₁ with ⟨w₁, hw₁, rfl⟩
          rcases Finset.mem_image.mp hg₂ with ⟨w₂, hw₂, rfl⟩
          have hEq : MixedSubquotSeq.fullSeqEquiv 2 dyadicWitN m w₁ +
              MixedSubquotSeq.fullSeqEquiv 2 dyadicWitN m w₂ =
              G2.subIncl D_a (fun _ => bot_le) (fun _ => le_top) m
                (dyadicWitBoxData.castHomAt D_out D_seq m x) :=
            hG_inj ((map_add (dyadicWitBoxData.castHomAt G2 G2_out m) _ _).trans hab)
          have hψ_eq : ψ x = w₁ + w₂ :=
            (MixedSubquotSeq.fullSeqEquiv 2 dyadicWitN m).symm_apply_eq.mpr
              (hEq.symm.trans (map_add (MixedSubquotSeq.fullSeqEquiv 2 dyadicWitN m) w₁ w₂).symm)
          rw [hψ_eq]
          exact mem_finsetAdd.mpr ⟨w₁, hw₁, w₂, hw₂, rfl⟩
        · dsimp only [ψ]
          set z := dyadicWitBoxData.castHomAt D_out D_seq m x
          induction z using QuotientAddGroup.induction_on with | H u =>
          change (MixedSubquotSeq.fullSeqEquiv 2 dyadicWitN m).symm
            (QuotientAddGroup.mk' ((⊥ : AddSubgroup _).addSubgroupOf ⊤) ⟨u.1, trivial⟩) ∈ D_a m
          have heq : (MixedSubquotSeq.fullSeqEquiv 2 dyadicWitN m).symm
              (QuotientAddGroup.mk' ((⊥ : AddSubgroup _).addSubgroupOf ⊤) ⟨u.1, trivial⟩) = u.1 :=
            (MixedSubquotSeq.fullSeqEquiv 2 dyadicWitN m).symm_apply_apply u.1
          rw [heq]; exact u.2
      have hcard_le : (resRaw.sets m).card ≤ 5 ^ 2 := by
        calc (resRaw.sets m).card = ((resRaw.sets m).image ψ).card :=
              (Finset.card_image_of_injective _ hψ_inj).symm
          _ ≤ ((finsetAdd (periodicBox (p := 2) (N := dyadicWitN m) (dyadicWitQ m))
                (periodicBox (dyadicWitQ m))).filter (fun v => v ∈ D_a m)).card :=
              Finset.card_le_card hmaps
          _ ≤ 5 ^ 2 := dyadicWit_opposed_card_le m
      have hpos : (0 : ℝ) < ((resRaw.sets m).card : ℝ) :=
        Nat.cast_pos.mpr (Finset.card_pos.mpr ⟨0, resRaw.zero_mem m⟩)
      have hrpos' : 0 < Real.log (dyadicWitK m) := hrpos
      exact div_le_div_of_nonneg_right
        (Real.log_le_log hpos (by exact_mod_cast hcard_le)) hrpos'.le
    exact le_of_tendsto_of_tendsto
      (dyadicWitBoxData.setSize_tendsto D_out resRaw.sets resRaw.nonempty) hconst hle_c
  have hge0 : 0 ≤ W.size (W.restrict i_D dyadicWitS) := by
    rw [← W.size_cold (real.realObj D_seq)]
    exact W.size_mono (W.cold_le _)
  exact le_antisymm hle0 hge0

private lemma dyadicWit_K_size :
    let W := dyadicWitBoxData.toWireOrderSystem
    let real := dyadicWitReal
    let G2 := MixedSubquotSeq.fullSeq 2 dyadicWitN
    W.size (W.restrict (real.realHom (G2.subIncl
      (fun m => mixedFullBinSub (dyadicWitA m) (dyadicWitB m) 1)
      (fun _ => bot_le) (fun _ => le_top))) dyadicWitS) = 2 := by
  intro W real G2
  let G0 := MixedSubquotSeq.fullSeq 0 dyadicWitN
  let K_bin := fun m => mixedFullBinSub (dyadicWitA m) (dyadicWitB m) 1
  have hK_top : ∀ m, K_bin m = ⊤ := fun m => by
    rw [eq_top_iff]; intro x _
    change (2 ^ (dyadicWitA m + dyadicWitB m) : ℕ) • x = 0
    funext i
    simp only [Pi.smul_apply, Pi.zero_apply, nsmul_eq_mul]
    have hcast : ((2 ^ (dyadicWitA m + dyadicWitB m) : ℕ) :
        ZMod (2 ^ (dyadicWitA m + dyadicWitB m) * 1)) = 0 := by
      simpa [mul_one] using ZMod.natCast_self (2 ^ (dyadicWitA m + dyadicWitB m) * 1)
    rw [hcast, zero_mul]
  let f0 : ∀ m, G2.carrier m →+ G0.carrier m := fun _ => 0
  have hf0_surj : ∃ m₀ : ℕ, ∀ m, m₀ ≤ m → Function.Surjective (f0 m) := ⟨0, fun m _ y => by
    refine ⟨0, ?_⟩
    induction y using QuotientAddGroup.induction_on with | H x =>
    have hx : x = 0 := Subtype.ext (funext fun i => Fin.elim0 i)
    rw [hx]; rfl⟩
  have hker_eq : ∃ m₁ : ℕ, ∀ m, m₁ ≤ m → G2.kerSub f0 m = K_bin m := ⟨0, fun m _ => by
    ext x
    rw [hK_top m]
    exact ⟨fun _ => trivial, fun _ => ⟨⟨x, trivial⟩, rfl, rfl⟩⟩⟩
  have hres := real_restrict_size_eq_of_eventual_eq_sub real f0 hf0_surj K_bin
    (fun _ => bot_le) (fun _ => le_top) hker_eq dyadicWitS
  have hsurj : W.IsSurj (real.realHom f0) := real.realHom_surj f0 hf0_surj
  have hcons := W.size_conservation (real.realHom f0) hsurj dyadicWitS
  have hpf0 : W.size (W.pushforward (real.realHom f0) dyadicWitS) = 0 := by
    have hle : W.size (W.pushforward (real.realHom f0) dyadicWitS) ≤ 0 := by
      calc W.size (W.pushforward (real.realHom f0) dyadicWitS)
          ≤ W.size (W.hot (real.realObj G0)) := W.size_mono (W.le_hot _)
        _ = W.logCard (real.realObj G0) := W.size_hot _
        _ = 0 := dyadicWit_logG0
    have hge : 0 ≤ W.size (W.pushforward (real.realHom f0) dyadicWitS) := by
      rw [← W.size_cold]; exact W.size_mono (W.cold_le _)
    exact le_antisymm hle hge
  have hres' : W.size (W.restrict (real.realHom (G2.subIncl
      (fun m => mixedFullBinSub (dyadicWitA m) (dyadicWitB m) 1)
      (fun _ => bot_le) (fun _ => le_top))) dyadicWitS) =
      W.size (W.kerState (real.realHom f0) dyadicWitS) := hres
  have hS2 : W.size dyadicWitS = 2 := dyadicWit_size_S
  linarith [hres', hcons, hpf0, hS2]

private lemma dyadicWit_band_size (vSeq : ℕ → ℕ) (hv_le : ∀ m, vSeq m ≤ dyadicWitA m) :
    let W := dyadicWitBoxData.toWireOrderSystem
    let real := dyadicWitReal
    let G2 := MixedSubquotSeq.fullSeq 2 dyadicWitN
    let Δ := fun m => mixedLowBinSub (dyadicWitA m) (dyadicWitB m) (vSeq m) 1
    let K := fun m => mixedFullBinSub (dyadicWitA m) (dyadicWitB m) 1
    W.size (W.restrict (real.realHom ((G2.quotSeq Δ (fun _ => bot_le) (fun _ => le_top)).subIncl K
      (fun _ => mixedLowBinSub_le_fullBinSub _ _ _ _) (fun _ => le_top)))
      (W.pushforward (real.realHom (G2.quotMk Δ (fun _ => bot_le) (fun _ => le_top))) dyadicWitS)) =
      2 * 1 + 2 * ((0 : ℤ) : ℝ) := by
  intro W real G2 Δ K
  have hsub := (real_quotient_flag_size_sub real G2 Δ K
    (fun _ => bot_le) (fun _ => mixedLowBinSub_le_fullBinSub _ _ _ _) (fun _ => le_top) dyadicWitS).2.2
  have hsub' : W.size (W.restrict (real.realHom ((G2.quotSeq Δ (fun _ => bot_le) (fun _ => le_top)).subIncl K
      (fun _ => mixedLowBinSub_le_fullBinSub _ _ _ _) (fun _ => le_top)))
      (W.pushforward (real.realHom (G2.quotMk Δ (fun _ => bot_le) (fun _ => le_top))) dyadicWitS)) =
      W.size (W.restrict (real.realHom (G2.subIncl K (fun _ => bot_le) (fun _ => le_top))) dyadicWitS) -
      W.size (W.restrict (real.realHom (G2.subIncl Δ (fun _ => bot_le) (fun _ => le_top))) dyadicWitS) :=
    hsub.symm
  have hFv_le : W.size (W.restrict (real.realHom (G2.subIncl Δ (fun _ => bot_le) (fun _ => le_top))) dyadicWitS) ≤ 0 := by
    have hmono := lowBinSub_size_mono dyadicWitA dyadicWitB vSeq dyadicWitA (fun _ => 1) hv_le real dyadicWitS
    have hca : W.size (W.restrict (real.realHom (G2.subIncl
      (fun m => mixedLowBinSub (dyadicWitA m) (dyadicWitB m) (dyadicWitA m) 1)
      (fun _ => bot_le) (fun _ => le_top))) dyadicWitS) = 0 := dyadicWit_cold_a
    linarith [hmono, hca]
  have hFv_ge : 0 ≤ W.size (W.restrict (real.realHom (G2.subIncl Δ (fun _ => bot_le) (fun _ => le_top))) dyadicWitS) := by
    rw [← W.size_cold]
    exact W.size_mono (W.cold_le _)
  have hFv0 : W.size (W.restrict (real.realHom (G2.subIncl Δ (fun _ => bot_le) (fun _ => le_top))) dyadicWitS) = 0 :=
    le_antisymm hFv_le hFv_ge
  have hK2 : W.size (W.restrict (real.realHom (G2.subIncl K (fun _ => bot_le) (fun _ => le_top))) dyadicWitS) = 2 :=
    dyadicWit_K_size
  rw [hsub', hK2, hFv0]
  norm_num

private lemma dyadicWit_proj_id :
    dyadicWitReal.realHom
        (rowProjSeqHom (n := 0) (NSeq := dyadicWitN)) =
      dyadicWitBoxData.toWireOrderSystem.idHom
        (dyadicWitReal.realObj (MixedSubquotSeq.fullSeq 2 dyadicWitN)) := by
  let real := dyadicWitReal
  rw [← real.realHom_id]
  refine real.realHom_eventual_eq _ _ ⟨0, fun m _ => ?_⟩
  apply AddMonoidHom.ext; intro z
  dsimp only [rowProjSeqHom, AddMonoidHom.comp_apply, AddMonoidHom.coe_mk, ZeroHom.coe_mk,
    AddMonoidHom.id_apply]
  simp only [AddEquiv.coe_toAddMonoidHom]
  conv_rhs => rw [← (MixedSubquotSeq.fullSeqEquiv 2 dyadicWitN m).apply_symm_apply z]
  exact congrArg (MixedSubquotSeq.fullSeqEquiv 2 dyadicWitN m) (funext fun j => by simp)

private lemma dyadicWit_colFst_id :
    dyadicWitReal.realHom
        (colFstSeqHom' (n := 0) (NSeq := dyadicWitN)) =
      dyadicWitBoxData.toWireOrderSystem.idHom
        (dyadicWitReal.realObj (MixedSubquotSeq.fullSeq 2 dyadicWitN)) := by
  let real := dyadicWitReal
  rw [← real.realHom_id]
  refine real.realHom_eventual_eq _ _ ⟨0, fun m _ => ?_⟩
  apply AddMonoidHom.ext; intro z
  dsimp only [colFstSeqHom', AddMonoidHom.comp_apply, AddMonoidHom.coe_mk, ZeroHom.coe_mk,
    AddMonoidHom.id_apply]
  simp only [AddEquiv.coe_toAddMonoidHom]
  exact (MixedSubquotSeq.fullSeqEquiv 2 dyadicWitN m).apply_symm_apply z

private lemma dyadicWit_colInl_id :
    dyadicWitReal.realHom
        (colInlSeqHom' (n := 0) (NSeq := dyadicWitN)) =
      dyadicWitBoxData.toWireOrderSystem.idHom
        (dyadicWitReal.realObj (MixedSubquotSeq.fullSeq 2 dyadicWitN)) := by
  let real := dyadicWitReal
  rw [← real.realHom_id]
  refine real.realHom_eventual_eq _ _ ⟨0, fun m _ => ?_⟩
  apply AddMonoidHom.ext; intro z
  dsimp only [colInlSeqHom', AddMonoidHom.comp_apply, AddMonoidHom.coe_mk, ZeroHom.coe_mk,
    AddMonoidHom.id_apply]
  simp only [AddEquiv.coe_toAddMonoidHom]
  conv_rhs => rw [← (MixedSubquotSeq.fullSeqEquiv 2 dyadicWitN m).apply_symm_apply z]
  exact congrArg (MixedSubquotSeq.fullSeqEquiv 2 dyadicWitN m) (funext fun k => by
    have hk : k.1 < 2 := k.isLt
    simp only [hk, ↓reduceDIte])

private lemma dyadicWit_colGraphShear_id (c : ℕ → Fin 0 → ℤ) :
    dyadicWitReal.realHom
        (colGraphShearSeqHom' (n := 0) (NSeq := dyadicWitN) c) =
      dyadicWitBoxData.toWireOrderSystem.idHom
        (dyadicWitReal.realObj (MixedSubquotSeq.fullSeq 2 dyadicWitN)) := by
  let real := dyadicWitReal
  rw [← real.realHom_id]
  refine real.realHom_eventual_eq _ _ ⟨0, fun m _ => ?_⟩
  apply AddMonoidHom.ext; intro z
  dsimp only [colGraphShearSeqHom', AddMonoidHom.comp_apply, AddMonoidHom.coe_mk, ZeroHom.coe_mk,
    AddMonoidHom.id_apply]
  simp only [AddEquiv.coe_toAddMonoidHom]
  conv_rhs => rw [← (MixedSubquotSeq.fullSeqEquiv 2 dyadicWitN m).apply_symm_apply z]
  exact congrArg (MixedSubquotSeq.fullSeqEquiv 2 dyadicWitN m) (funext fun k => by
    have hk : k.1 < 2 := k.isLt
    simp only [hk, ↓reduceDIte])

private lemma castMod_col_witness_pack {W : WireOrderSystem} {kSeq : ℕ → ℝ} {N₁ N₂ : ℕ → ℕ}
    (real : FiniteWireSeqRealization W kSeq N₁) (hN : N₁ = N₂)
    (X : W.State (real.realObj (MixedSubquotSeq.fullSeq 2 N₁)))
    (hfst : W.Arrow (real.realHom (colFstSeqHom' (n := 0) (NSeq := N₁))) X X)
    (hhot_cold : W.hot (real.realObj (MixedSubquotSeq.fullSeq 0 N₁)) =
      W.cold (real.realObj (MixedSubquotSeq.fullSeq 0 N₁)))
    (hinl_inj : W.IsInj (real.realHom (colInlSeqHom' (n := 0) (NSeq := N₁))))
    (hinl : W.size (W.restrict (real.realHom (colInlSeqHom' (n := 0) (NSeq := N₁))) X) = 2)
    (hshear : ∀ v : ℕ → Fin 0 → ℤ,
      W.pushforward (real.realHom (colGraphShearSeqHom' (n := 0) (NSeq := N₁) v)) X = X) :
    ∃ (colReal : FiniteWireSeqRealization W kSeq N₂)
      (hG0 : real.realObj (MixedSubquotSeq.fullSeq 0 N₁) = colReal.realObj (MixedSubquotSeq.fullSeq 0 N₂))
      (hG2 : real.realObj (MixedSubquotSeq.fullSeq 2 N₁) = colReal.realObj (MixedSubquotSeq.fullSeq 2 N₂))
      (P : W.State (colReal.realObj (MixedSubquotSeq.fullSeq (2 + 2 * 0) N₂))),
      W.castHom hG2 hG0 (real.realHom (singleColSeqHom (n := 0) (NSeq := N₁) (fun _ i => Fin.elim0 i))) =
        colReal.realHom (singleColSeqHom (n := 0) (NSeq := N₂) (fun _ i => Fin.elim0 i)) ∧
      W.Arrow (W.castHom rfl hG2.symm
        (colReal.realHom (colFstSeqHom' (n := 0) (NSeq := N₂)))) P X ∧
      W.Arrow (W.castHom rfl hG0.symm
        (colReal.realHom (colSndSeqHom' (n := 0) (NSeq := N₂)))) P (W.cold (real.realObj (MixedSubquotSeq.fullSeq 0 N₁))) ∧
      W.size X + W.size (W.cold (real.realObj (MixedSubquotSeq.fullSeq 0 N₁))) ≤ W.size P ∧
      W.size (W.restrict (colReal.realHom (colInlSeqHom' (n := 0) (NSeq := N₂))) P) = 2 ∧
      W.Arrow (colReal.realHom (colInlSeqHom' (n := 0) (NSeq := N₂)))
        (W.restrict (colReal.realHom (colInlSeqHom' (n := 0) (NSeq := N₂))) P) P ∧
      (∀ v : ℕ → Fin 0 → ℤ,
        W.pushforward (colReal.realHom (colGraphShearSeqHom' (n := 0) (NSeq := N₂) v)) P = P) := by
  subst hN
  exact ⟨real, rfl, rfl, X, rfl, hfst,
    by rw [← hhot_cold]; exact W.arrow_to_hot _ X,
    by rw [W.size_cold, add_zero],
    hinl, W.arrow_restrict_incl _ hinl_inj X, hshear⟩

private lemma dyadicWit_boxShear_busemann (m : ℕ) (a : Fin 0 → ℤ) :
    haveI : NeZero (dyadicWitQ m) := ⟨(Nat.pow_pos Nat.zero_lt_two).ne'⟩
    haveI : NeZero (dyadicWitQ m * dyadicWitL m) :=
      ⟨(Nat.mul_pos (Nat.pow_pos Nat.zero_lt_two) (Nat.pow_pos Nat.zero_lt_two)).ne'⟩
    ∃ (inp₁ inp₂ : BusemannCloudInput),
      inp₁.t = 0 / Real.sqrt (Real.log (dyadicWitK m)) ∧
      inp₂.t = 0 / Real.sqrt (Real.log (dyadicWitK m)) ∧
      inp₁.L_P = shannonH (fun p => (colBoxProdTwo (n := 0) (dyadicWitL m) (dyadicWitQ m) p,
        colBoxProdTwo (n := 0) (dyadicWitL m) (dyadicWitQ m) (colShearTwo a p))) ∧
      inp₂.L_P = shannonH (fun p => (colBoxProdTwo (n := 0) (dyadicWitL m) (dyadicWitQ m) p,
        colBoxProdTwo (n := 0) (dyadicWitL m) (dyadicWitQ m) (colShearTwo a p))) ∧
      inp₁.L_Q = shannonH (colBoxProdTwo (n := 0) (dyadicWitL m) (dyadicWitQ m)) ∧
      inp₂.L_Q = shannonH (fun p => colBoxProdTwo (n := 0) (dyadicWitL m) (dyadicWitQ m) (colShearTwo a p)) ∧
      (0 : ℝ) ≤ inp₁.dist + inp₂.dist := by
  have : NeZero (dyadicWitQ m) := ⟨(Nat.pow_pos Nat.zero_lt_two).ne'⟩
  have : NeZero (dyadicWitQ m * dyadicWitL m) :=
    ⟨(Nat.mul_pos (Nat.pow_pos Nat.zero_lt_two) (Nat.pow_pos Nat.zero_lt_two)).ne'⟩
  let b0 : BusemannCloudInput := {
    L_P := shannonH (fun p => (colBoxProdTwo (n := 0) (dyadicWitL m) (dyadicWitQ m) p,
      colBoxProdTwo (n := 0) (dyadicWitL m) (dyadicWitQ m) (colShearTwo a p)))
    L_Q := shannonH (colBoxProdTwo (n := 0) (dyadicWitL m) (dyadicWitQ m))
    hL_P := shannonH_nonneg' _
    hL_Q := shannonH_nonneg' _
    t := 0 / Real.sqrt (Real.log (dyadicWitK m))
    ht := by simp
    dist := 0
    hdist_nonneg := le_rfl
    h_U := 0
    h_UQ_sum := 0
    h_joint := 0
    h_P_Q := 0
    hh_U := by simp
    hh_UQ_sum := by simp
    h_subadd := by simp
    h_prod := by simp
    h_prop_D6 := by simp }
  let b1 : BusemannCloudInput := {
    L_P := shannonH (fun p => (colBoxProdTwo (n := 0) (dyadicWitL m) (dyadicWitQ m) p,
      colBoxProdTwo (n := 0) (dyadicWitL m) (dyadicWitQ m) (colShearTwo a p)))
    L_Q := shannonH (fun p => colBoxProdTwo (n := 0) (dyadicWitL m) (dyadicWitQ m) (colShearTwo a p))
    hL_P := shannonH_nonneg' _
    hL_Q := shannonH_nonneg' _
    t := 0 / Real.sqrt (Real.log (dyadicWitK m))
    ht := by simp
    dist := 0
    hdist_nonneg := le_rfl
    h_U := 0
    h_UQ_sum := 0
    h_joint := 0
    h_P_Q := 0
    hh_U := by simp
    hh_UQ_sum := by simp
    h_subadd := by simp
    h_prod := by simp
    h_prop_D6 := by simp }
  exact ⟨b0, b1, rfl, rfl, rfl, rfl, rfl, rfl, by simp [b0, b1]⟩

private lemma dyadicWit_shear_id (v : ℕ → Fin 0 → ℤ) :
    dyadicWitReal.realHom
        (rowShearSeqHom (n := 0) (NSeq := dyadicWitN) v) =
      dyadicWitBoxData.toWireOrderSystem.idHom
        (dyadicWitReal.realObj (MixedSubquotSeq.fullSeq 2 dyadicWitN)) := by
  let real := dyadicWitReal
  rw [← real.realHom_id]
  refine real.realHom_eventual_eq _ _ ⟨0, fun m _ => ?_⟩
  apply AddMonoidHom.ext; intro z
  dsimp only [rowShearSeqHom, AddMonoidHom.comp_apply, AddMonoidHom.coe_mk, ZeroHom.coe_mk,
    AddMonoidHom.id_apply]
  simp only [AddEquiv.coe_toAddMonoidHom]
  conv_rhs => rw [← (MixedSubquotSeq.fullSeqEquiv 2 dyadicWitN m).apply_symm_apply z]
  exact congrArg (MixedSubquotSeq.fullSeqEquiv 2 dyadicWitN m) (funext fun k => by
    by_cases h1 : k.1 = 0 <;> by_cases h2 : k.1 = 1 <;> simp [h1, h2])

private lemma dyadicWit_row_a_tendsto :
    Filter.Tendsto (fun m : ℕ => (dyadicWitA m : ℝ) * Real.log 2 / Real.log (dyadicWitK m))
      Filter.atTop (nhds 1) := by
  have hconst : (fun m : ℕ => (dyadicWitA m : ℝ) * Real.log 2 / Real.log (dyadicWitK m)) =
      fun _ => (1 : ℝ) := by
    funext m
    rw [log_dyadicWitK]
    have hlog2 : Real.log 2 ≠ 0 := (Real.log_pos one_lt_two).ne'
    have hm1 : (m : ℝ) + 1 ≠ 0 := by positivity
    dsimp [dyadicWitA]; push_cast
    field_simp [hlog2, hm1]
  rw [hconst]; exact tendsto_const_nhds

private lemma dyadicWit_row_u_bound :
    ∃ m₀ : ℕ, ∀ m : ℕ, m₀ ≤ m →
      (dyadicWitU m : ℝ) * Real.log 2 / Real.log (dyadicWitK m) ≤ 1 / 2 :=
  ⟨0, fun m _ => by
    rw [log_dyadicWitK]
    have hlog2 : Real.log 2 ≠ 0 := (Real.log_pos one_lt_two).ne'
    have hm1 : (m : ℝ) + 1 ≠ 0 := by positivity
    dsimp [dyadicWitU]; push_cast
    have heq : ((m : ℝ) + 1) * Real.log 2 / (2 * ((m : ℝ) + 1) * Real.log 2) = 1 / 2 := by
      field_simp [hlog2, hm1]
    rw [heq]⟩

private lemma dyadicWit_colInl_size :
    let W := dyadicWitBoxData.toWireOrderSystem
    let real := dyadicWitReal
    W.size (W.restrict (real.realHom (colInlSeqHom' (n := 0) (NSeq := dyadicWitN))) dyadicWitS) = 2 := by
  intro W real
  let G2 := MixedSubquotSeq.fullSeq 2 dyadicWitN
  have hinc : real.realHom (colInlSeqHom' (n := 0) (NSeq := dyadicWitN)) = W.idHom (real.realObj G2) :=
    dyadicWit_colInl_id
  have hid_inj : W.IsInj (W.idHom (real.realObj G2)) := by
    rw [← real.realHom_id]
    exact real.realHom_inj _ ⟨0, fun _ _ => Function.injective_id⟩
  have hres_eq : W.restrict (W.idHom (real.realObj G2)) dyadicWitS = dyadicWitS := by
    apply W.le_antisymm
    · exact W.le_of_arrow_id (W.arrow_restrict_incl (W.idHom (real.realObj G2)) hid_inj dyadicWitS)
    · exact W.le_of_arrow_id ((W.arrow_restrict_iff (W.idHom (real.realObj G2)) hid_inj
        (W.idHom (real.realObj G2)) dyadicWitS dyadicWitS).mpr
        (by rw [W.compHom_id]; exact W.arrow_of_le (W.le_refl dyadicWitS)))
  rw [hinc, hres_eq]
  exact dyadicWit_size_S

private lemma exists_dyadicWit_colReal :
    let W := dyadicWitBoxData.toWireOrderSystem
    let real := dyadicWitReal
    let G0 := MixedSubquotSeq.fullSeq 0 dyadicWitN
    let G2 := MixedSubquotSeq.fullSeq 2 dyadicWitN
    let S := dyadicWitS
    ∃ (colReal : FiniteWireSeqRealization W dyadicWitK (fun m => dyadicWitQ m * dyadicWitL m))
      (hG0 : real.realObj G0 = colReal.realObj (MixedSubquotSeq.fullSeq 0 (fun m => dyadicWitQ m * dyadicWitL m)))
      (hG2 : real.realObj G2 = colReal.realObj (MixedSubquotSeq.fullSeq 2 (fun m => dyadicWitQ m * dyadicWitL m)))
      (P : W.State (colReal.realObj (MixedSubquotSeq.fullSeq (2 + 2 * 0) (fun m => dyadicWitQ m * dyadicWitL m)))),
      W.castHom hG2 hG0 (real.realHom (singleColSeqHom (n := 0) (NSeq := dyadicWitN) (fun _ i => Fin.elim0 i))) =
        colReal.realHom (singleColSeqHom (n := 0) (NSeq := fun m => dyadicWitQ m * dyadicWitL m) (fun _ i => Fin.elim0 i)) ∧
      W.Arrow (W.castHom rfl hG2.symm
        (colReal.realHom (colFstSeqHom' (n := 0) (NSeq := fun m => dyadicWitQ m * dyadicWitL m)))) P S ∧
      W.Arrow (W.castHom rfl hG0.symm
        (colReal.realHom (colSndSeqHom' (n := 0) (NSeq := fun m => dyadicWitQ m * dyadicWitL m)))) P (W.cold (real.realObj G0)) ∧
      W.size S + W.size (W.cold (real.realObj G0)) ≤ W.size P ∧
      W.size (W.restrict
        (colReal.realHom (colInlSeqHom' (n := 0) (NSeq := fun m => dyadicWitQ m * dyadicWitL m))) P) = 2 ∧
      W.Arrow (colReal.realHom (colInlSeqHom' (n := 0) (NSeq := fun m => dyadicWitQ m * dyadicWitL m)))
        (W.restrict (colReal.realHom (colInlSeqHom' (n := 0) (NSeq := fun m => dyadicWitQ m * dyadicWitL m))) P) P ∧
      (∀ v : ℕ → Fin 0 → ℤ,
        W.pushforward
          (colReal.realHom (colGraphShearSeqHom' (n := 0) (NSeq := fun m => dyadicWitQ m * dyadicWitL m) v)) P = P) := by
  intro W real G0 G2 S
  have hhot_cold : W.hot (real.realObj G0) = W.cold (real.realObj G0) :=
    (W.eq_of_le_of_size_eq (W.cold_le _) (by rw [W.size_cold, W.size_hot, dyadicWit_logG0])).symm
  have hid_G2_surj : W.IsSurj (W.idHom (real.realObj G2)) := by
    rw [← real.realHom_id]; exact real.realHom_surj _ ⟨0, fun _ _ => Function.surjective_id⟩
  have hinl_inj : W.IsInj (real.realHom (colInlSeqHom' (n := 0) (NSeq := dyadicWitN))) := by
    rw [dyadicWit_colInl_id, ← real.realHom_id]
    exact real.realHom_inj _ ⟨0, fun _ _ => Function.injective_id⟩
  exact castMod_col_witness_pack real (funext dyadicWitN_eq_mul) S
    (by
      change W.Arrow (real.realHom (colFstSeqHom' (n := 0) (NSeq := dyadicWitN))) S S
      rw [dyadicWit_colFst_id]
      exact W.arrow_of_le (W.le_refl S))
    hhot_cold hinl_inj dyadicWit_colInl_size
    (fun v => by
      change W.pushforward (real.realHom (colGraphShearSeqHom' (n := 0) (NSeq := dyadicWitN) v)) S = S
      rw [dyadicWit_colGraphShear_id v]
      exact wire_pushforward_id W hid_G2_surj S)

private lemma witness_mixed_transport_c97 : Nonempty MixedTransportInputC97 := by
  classical
  let W := dyadicWitBoxData.toWireOrderSystem
  let real := dyadicWitReal
  let G0 := MixedSubquotSeq.fullSeq 0 dyadicWitN
  let G2 := MixedSubquotSeq.fullSeq 2 dyadicWitN
  let S := dyadicWitS
  have hG0_all_cold : ∀ X : W.State (real.realObj G0), X = W.cold (real.realObj G0) := fun X => by
    have hhot_cold : W.hot (real.realObj G0) = W.cold (real.realObj G0) :=
      (W.eq_of_le_of_size_eq (W.cold_le _) (by rw [W.size_cold, W.size_hot, dyadicWit_logG0])).symm
    exact W.le_antisymm (hhot_cold ▸ W.le_hot X) (W.cold_le X)
  have hid_G2_surj : W.IsSurj (W.idHom (real.realObj G2)) := by
    rw [← real.realHom_id]; exact real.realHom_surj _ ⟨0, fun _ _ => Function.surjective_id⟩
  have hproj_id := dyadicWit_proj_id
  have hshear_id := dyadicWit_shear_id
  obtain ⟨colReal, hColG0', hColG2', colP, hColHomCast, hColFst, hColSnd,
      hColPSzGe, hColInl2, hColInlArrow, hColShearId⟩ :=
    exists_dyadicWit_colReal
  refine ⟨{
    ν := 1
    ε_mass := 1 / 4
    β_minus := 7 / 8
    hν := zero_lt_one
    hε_mass := by norm_num
    hβ_gt := by norm_num
    hβ_lt := by norm_num
    kSeq := dyadicWitK
    hkSeq_tendsto := fun M => by
      obtain ⟨m₀, hm₀⟩ := exists_nat_gt M
      refine ⟨m₀, fun m hm => ?_⟩
      have hpow : m + 1 ≤ 2 ^ (2 * (m + 1)) := by
        have hlt := Nat.lt_two_pow_self (n := 2 * (m + 1))
        omega
      have hcast : (m : ℝ) + 1 ≤ dyadicWitK m := by dsimp [dyadicWitK]; exact_mod_cast hpow
      have hm0 : (m₀ : ℝ) ≤ (m : ℝ) := Nat.cast_le.mpr hm
      linarith
    δ := fun _ => 1
    hδ_pos := fun _ => zero_lt_one
    hδ_lower := ⟨0, fun m _ => by
      have hge1 : (1 : ℝ) ≤ dyadicWitK m := le_trans (by norm_num) (dyadicWitK_ge_4 m)
      exact Real.rpow_le_one_of_one_le_of_nonpos hge1 (by norm_num)⟩
    C_F := fun _ => 1
    hC_F := fun _ _ _ => zero_lt_one
    W := W
    A := real.realObj G0
    Packet₁ := fun _ => PUnit
    Packet₂ := fun _ => PUnit
    hPacket₁_nonempty := fun _ => ⟨PUnit.unit⟩
    hPacket₂_nonempty := fun _ => ⟨PUnit.unit⟩
    limState₁ := fun _ => W.cold (real.realObj G0)
    limState₂ := fun _ => W.cold (real.realObj G0)
    H₁ := real.realObj G0
    H₂ := real.realObj G0
    H₁' := real.realObj G0
    H₂' := real.realObj G0
    incl₁ := W.idHom (real.realObj G0)
    incl₂ := W.idHom (real.realObj G0)
    incl₁' := W.idHom (real.realObj G0)
    incl₂' := W.idHom (real.realObj G0)
    hincl₁ := by rw [← real.realHom_id]; exact real.realHom_inj _ ⟨0, fun _ _ => Function.injective_id⟩
    hincl₂ := by rw [← real.realHom_id]; exact real.realHom_inj _ ⟨0, fun _ _ => Function.injective_id⟩
    hincl₁' := by rw [← real.realHom_id]; exact real.realHom_inj _ ⟨0, fun _ _ => Function.injective_id⟩
    hincl₂' := by rw [← real.realHom_id]; exact real.realHom_inj _ ⟨0, fun _ _ => Function.injective_id⟩
    len₁ := fun _ _ => 0
    len₁' := fun _ _ => 0
    len₂ := fun _ _ => 0
    len₂' := fun _ _ => 0
    hLim_cluster := fun _ _ ε M hε => by
      have hsz : W.size (W.restrict (W.idHom (real.realObj G0)) (W.cold (real.realObj G0))) = 0 := by
        rw [hG0_all_cold (W.restrict (W.idHom (real.realObj G0)) (W.cold (real.realObj G0))), W.size_cold]
      exact ⟨M, le_rfl, by simp [hsz, hε.le], by simp [hsz, hε.le],
        by simp [hsz, hε.le], by simp [hsz, hε.le]⟩
    h_cap := 1
    K_scale := 1
    J_order := 0
    M_len := 0
    A_err := 0
    hh_cap := zero_lt_one
    hK_scale := le_rfl
    hJ_order := le_rfl
    hM_len := le_rfl
    hA_err := le_rfl
    L_sup := fun _ => 0
    q_star := fun _ => 1
    stageSlack := fun _ => 1
    hL_sup := fun _ _ => le_rfl
    hq_star := fun _ _ => zero_le_one
    hstageSlack := fun _ _ => ⟨zero_lt_one, le_rfl⟩
    SampleSpace := fun _ => PUnit
    instMeas := fun _ => ⊤
    probMeasure := fun _ => MeasureTheory.Measure.dirac PUnit.unit
    instProb := fun _ => inferInstance
    emb₁ := fun _ _ => PUnit.unit
    emb₂ := fun _ _ => PUnit.unit
    PhaseSpace := fun _ _ _ => PUnit
    instFinPhase := fun _ _ _ => inferInstance
    TestIdx := fun _ _ _ => PUnit
    instFinTest := fun _ _ _ => inferInstance
    wPhase := fun _ _ _ _ _ => 1
    hwPhase_nonneg := fun _ _ _ _ _ => zero_le_one
    hwPhase_sum := fun _ _ _ _ => by simp
    hwPhase_meas := fun _ _ _ _ => measurable_const
    disc := fun _ _ _ _ _ _ _ => 0
    testEval := fun _ _ _ _ _ _ _ => 0
    testTarget := fun _ _ _ _ _ => 0
    P_f := fun _ _ _ _ => 1
    R_f := fun _ _ _ _ => 1
    P_max := fun _ _ _ => 1
    hP_f_pos := fun _ _ _ _ => zero_lt_one
    hR_f_pos := fun _ _ _ _ => zero_lt_one
    hP_max_ge := fun _ _ _ => le_rfl
    hP_f_le := fun _ _ _ _ => le_rfl
    hdisc_nonneg := fun _ _ _ _ _ _ _ => le_rfl
    hdisc_meas := fun _ _ _ _ _ _ => measurable_const
    htestEval_meas := fun _ _ _ _ _ _ => measurable_const
    singleBound := fun _ _ _ => 0
    hSingle_expect := fun _ _ _ _ _ _ _ _ => by simp
    hSingle_bound_le := fun m _ τ hk hτ_pos _ => by
      simp only [mul_zero]
      have hk_pos : 0 < dyadicWitK m := lt_of_lt_of_le (by norm_num) (dyadicWitK_ge_4 m)
      have hlog_nn : 0 ≤ Real.log (dyadicWitK m) := Real.log_nonneg hk
      positivity
    hStage_outer_measure := fun j hj => by
      refine ⟨0, fun m _ => ?_⟩
      have hj_pos : (0 : ℝ) < (j : ℝ) := Nat.cast_pos.mpr (lt_of_lt_of_le Nat.zero_lt_one hj)
      have hx_pos : 0 < stageXiIn 1 j := by unfold stageXiIn; positivity
      have hρ_nn : 0 ≤ stageMeshCap 1 0 j := by unfold stageMeshCap; positivity
      have hη_nn : 0 ≤ stageRemCap 1 j := by unfold stageRemCap; positivity
      have hgood : ∀ ω : PUnit,
          let τ_j := stageTau 1 1 0 0 0 1 j
          let x_j := stageXiIn 1 j
          let ρ_cap := stageMeshCap 1 0 j
          let η_cap := stageRemCap 1 j
          let componentLaw : ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → Prop := fun U L_z z₁ z₂ ρ η =>
            ∃ (N₀ : ℕ) (ε_win : ℝ),
              0 < ε_win ∧ ε_win ≤ x_j ∧
              ∀ n : ℕ, N₀ ≤ n →
                (ω ∈ windowSucc (fun _ (_ : PUnit) => (1 : ℝ))
                  (fun _ _ _ (_ : PUnit) => (0 : ℝ)) (fun _ _ _ (_ : PUnit) => (0 : ℝ))
                  (fun (_ : PUnit) (_ : PUnit) => (0 : ℝ)) (fun _ => (1 : ℝ)) (fun _ => (1 : ℝ)) τ_j) →
                ∃ (winErr₁ winErr₂ : PUnit → ℝ),
                  (∀ φ, 0 ≤ winErr₁ φ) ∧ (∀ φ, 0 ≤ winErr₂ φ) ∧
                  (∑ φ : PUnit, (1 : ℝ) * (winErr₁ φ) ^ 2 ≤ (3 : ℝ) / 2 * ε_win ^ 2) ∧
                  (∑ φ : PUnit, (1 : ℝ) * (winErr₂ φ) ^ 2 ≤ (3 : ℝ) / 2 * ε_win ^ 2) ∧
                  ∀ φ : PUnit, (0 : ℝ) < 1 →
                    winErr₁ φ ≤ 2 * ε_win → winErr₂ φ ≤ 2 * ε_win →
                    (∀ (_ : Fin 2) (_ : PUnit), (0 : ℝ) < 1 ∧ |(0 : ℝ) - 0| ≤ 1 * (τ_j / 1)) →
                    ∃ (Ω₁ Ω₂ : Type) (_ : Fintype Ω₁) (_ : Fintype Ω₂)
                      (w₁ Z₁ : Ω₁ → ℝ) (w₂ Z₂ : Ω₂ → ℝ) (d₁ d₂ e₁ e₂ : ℝ),
                      (∀ x, 0 ≤ w₁ x) ∧ (∑ x : Ω₁, w₁ x = 1) ∧
                      (∀ x, 0 ≤ w₂ x) ∧ (∑ x : Ω₂, w₂ x = 1) ∧
                      (∀ x, -(0 : ℝ) ≤ Z₁ x ∧ Z₁ x ≤ 0) ∧
                      (∀ x, -(0 : ℝ) ≤ Z₂ x ∧ Z₂ x ≤ 0) ∧
                      (∀ t : ℝ, -(0 : ℝ) ≤ t → t ≤ 0 →
                        ∃ (t₀ : ℝ) (f : Fin 4 → PUnit) (c : Fin 4 → ℝ),
                          |t - t₀| ≤ ρ ∧
                          (∀ r : Fin 4, |c r| ≤ 1 * 1 / 1) ∧
                          |(∑ x : Ω₁, w₁ x * max (Z₁ x - t₀) 0) -
                            (∑ x : Ω₂, w₂ x * max (Z₂ x - t₀) 0)| ≤
                            ∑ r : Fin 4, |c r| * |(0 : ℝ) - 0|) ∧
                      |d₁ - Real.sqrt (2 * ∑ x : Ω₁, w₁ x * (Z₁ x) ^ 2)| ≤
                        ((5 * Real.sqrt 2 + 2) / 2) * winErr₁ φ + η / 2 ∧
                      |d₂ - Real.sqrt (2 * ∑ x : Ω₂, w₂ x * (Z₂ x) ^ 2)| ≤
                        ((5 * Real.sqrt 2 + 2) / 2) * winErr₂ φ + η / 2 ∧
                      0 ≤ d₁ ∧ 0 ≤ d₂ ∧
                      0 ≤ e₁ ∧ e₁ ≤ (0 : ℝ) ^ 2 ∧
                      0 ≤ e₂ ∧ e₂ ≤ (0 : ℝ) ^ 2 ∧
                      d₁ ^ 2 = U ^ 2 * L_z - 2 * U * z₁ + e₁ ∧
                      d₂ ^ 2 = U ^ 2 * L_z - 2 * U * z₂ + e₂
          (∃ (U L_a L_b a₁ a₂ b₁ b₂ ρ η : ℝ),
            (j : ℝ) ≤ U ∧ U / (j : ℝ) ≤ 1 ∧
            0 ≤ L_a ∧ L_a ≤ 0 ∧ 0 ≤ L_b ∧ L_b ≤ 0 ∧
            |a₁| ≤ 0 ∧ |a₂| ≤ 0 ∧ |b₁| ≤ 0 ∧ |b₂| ≤ 0 ∧
            0 ≤ ρ ∧ ρ ≤ ρ_cap ∧ 0 ≤ η ∧ η ≤ η_cap ∧
            (0 : ℝ) = (a₁ - b₁) / 1 ∧ (0 : ℝ) = (a₂ - b₂) / 1 ∧
            componentLaw U L_a a₁ a₂ ρ η ∧ componentLaw U L_b b₁ b₂ ρ η) ∧
          (∃ (U L_a L_b a₁ a₂ b₁ b₂ ρ η : ℝ),
            (j : ℝ) ≤ U ∧ U / (j : ℝ) ≤ 1 ∧
            0 ≤ L_a ∧ L_a ≤ 0 ∧ 0 ≤ L_b ∧ L_b ≤ 0 ∧
            |a₁| ≤ 0 ∧ |a₂| ≤ 0 ∧ |b₁| ≤ 0 ∧ |b₂| ≤ 0 ∧
            0 ≤ ρ ∧ ρ ≤ ρ_cap ∧ 0 ≤ η ∧ η ≤ η_cap ∧
            (0 : ℝ) = (a₁ - b₁) / 1 ∧ (0 : ℝ) = (a₂ - b₂) / 1 ∧
            componentLaw U L_a a₁ a₂ ρ η ∧ componentLaw U L_b b₁ b₂ ρ η) := by
        intro ω
        have hcomp :
            ∃ (N₀ : ℕ) (ε_win : ℝ),
              0 < ε_win ∧ ε_win ≤ stageXiIn 1 j ∧
              ∀ n : ℕ, N₀ ≤ n →
                (ω ∈ windowSucc (fun _ (_ : PUnit) => (1 : ℝ))
                  (fun _ _ _ (_ : PUnit) => (0 : ℝ)) (fun _ _ _ (_ : PUnit) => (0 : ℝ))
                  (fun (_ : PUnit) (_ : PUnit) => (0 : ℝ)) (fun _ => (1 : ℝ)) (fun _ => (1 : ℝ))
                  (stageTau 1 1 0 0 0 1 j)) →
                ∃ (winErr₁ winErr₂ : PUnit → ℝ),
                  (∀ φ, 0 ≤ winErr₁ φ) ∧ (∀ φ, 0 ≤ winErr₂ φ) ∧
                  (∑ φ : PUnit, (1 : ℝ) * (winErr₁ φ) ^ 2 ≤ (3 : ℝ) / 2 * ε_win ^ 2) ∧
                  (∑ φ : PUnit, (1 : ℝ) * (winErr₂ φ) ^ 2 ≤ (3 : ℝ) / 2 * ε_win ^ 2) ∧
                  ∀ φ : PUnit, (0 : ℝ) < 1 →
                    winErr₁ φ ≤ 2 * ε_win → winErr₂ φ ≤ 2 * ε_win →
                    (∀ (_ : Fin 2) (_ : PUnit), (0 : ℝ) < 1 ∧ |(0 : ℝ) - 0| ≤ 1 * (stageTau 1 1 0 0 0 1 j / 1)) →
                    ∃ (Ω₁ Ω₂ : Type) (_ : Fintype Ω₁) (_ : Fintype Ω₂)
                      (w₁ Z₁ : Ω₁ → ℝ) (w₂ Z₂ : Ω₂ → ℝ) (d₁ d₂ e₁ e₂ : ℝ),
                      (∀ x, 0 ≤ w₁ x) ∧ (∑ x : Ω₁, w₁ x = 1) ∧
                      (∀ x, 0 ≤ w₂ x) ∧ (∑ x : Ω₂, w₂ x = 1) ∧
                      (∀ x, -(0 : ℝ) ≤ Z₁ x ∧ Z₁ x ≤ 0) ∧
                      (∀ x, -(0 : ℝ) ≤ Z₂ x ∧ Z₂ x ≤ 0) ∧
                      (∀ t : ℝ, -(0 : ℝ) ≤ t → t ≤ 0 →
                        ∃ (t₀ : ℝ) (f : Fin 4 → PUnit) (c : Fin 4 → ℝ),
                          |t - t₀| ≤ 0 ∧
                          (∀ r : Fin 4, |c r| ≤ 1 * 1 / 1) ∧
                          |(∑ x : Ω₁, w₁ x * max (Z₁ x - t₀) 0) -
                            (∑ x : Ω₂, w₂ x * max (Z₂ x - t₀) 0)| ≤
                            ∑ r : Fin 4, |c r| * |(0 : ℝ) - 0|) ∧
                      |d₁ - Real.sqrt (2 * ∑ x : Ω₁, w₁ x * (Z₁ x) ^ 2)| ≤
                        ((5 * Real.sqrt 2 + 2) / 2) * winErr₁ φ + 0 / 2 ∧
                      |d₂ - Real.sqrt (2 * ∑ x : Ω₂, w₂ x * (Z₂ x) ^ 2)| ≤
                        ((5 * Real.sqrt 2 + 2) / 2) * winErr₂ φ + 0 / 2 ∧
                      0 ≤ d₁ ∧ 0 ≤ d₂ ∧
                      0 ≤ e₁ ∧ e₁ ≤ (0 : ℝ) ^ 2 ∧
                      0 ≤ e₂ ∧ e₂ ≤ (0 : ℝ) ^ 2 ∧
                      d₁ ^ 2 = (j : ℝ) ^ 2 * 0 - 2 * (j : ℝ) * 0 + e₁ ∧
                      d₂ ^ 2 = (j : ℝ) ^ 2 * 0 - 2 * (j : ℝ) * 0 + e₂ :=
          ⟨0, stageXiIn 1 j, hx_pos, le_rfl, fun _ _ _ =>
            ⟨fun _ => 0, fun _ => 0, fun _ => le_rfl, fun _ => le_rfl,
              by simp; positivity, by simp; positivity,
              fun _ _ _ _ _ =>
              ⟨PUnit, PUnit, inferInstance, inferInstance,
                fun _ => 1, fun _ => 0, fun _ => 1, fun _ => 0, 0, 0, 0, 0,
                fun _ => zero_le_one, by simp, fun _ => zero_le_one, by simp,
                fun _ => ⟨by norm_num, le_rfl⟩, fun _ => ⟨by norm_num, le_rfl⟩,
                fun t _ _ => ⟨t, fun _ => PUnit.unit, fun _ => 0, by simp, fun _ => by norm_num, by simp⟩,
                by simp, by simp,
                le_rfl, le_rfl, le_rfl, by simp, le_rfl, by simp, by simp, by simp⟩⟩⟩
        exact ⟨⟨(j : ℝ), 0, 0, 0, 0, 0, 0, 0, 0,
            le_rfl, by rw [div_self hj_pos.ne'],
            le_rfl, le_rfl, le_rfl, le_rfl,
            by simp, by simp, by simp, by simp,
            le_rfl, hρ_nn, le_rfl, hη_nn,
            by simp, by simp, hcomp, hcomp⟩,
          ⟨(j : ℝ), 0, 0, 0, 0, 0, 0, 0, 0,
            le_rfl, by rw [div_self hj_pos.ne'],
            le_rfl, le_rfl, le_rfl, le_rfl,
            by simp, by simp, by simp, by simp,
            le_rfl, hρ_nn, le_rfl, hη_nn,
            by simp, by simp, hcomp, hcomp⟩⟩
      have hsub_empty :
          ∀ S : Set PUnit, (∀ ω : PUnit, ω ∉ S) →
            MeasureTheory.Measure.dirac PUnit.unit S < ENNReal.ofReal (1 - (1 : ℝ) / 2) := by
        intro S hS
        have hSe : S = ∅ := Set.eq_empty_of_forall_notMem hS
        rw [hSe, MeasureTheory.measure_empty, ENNReal.ofReal_pos]
        norm_num
      exact hsub_empty _ (fun ω ⟨_, hnot⟩ => hnot (hgood ω))
    ColIdx := PUnit
    hColIdx_nonempty := ⟨PUnit.unit⟩
    ColSrc := fun _ => real.realObj G2
    colHom := fun _ => real.realHom (singleColSeqHom (n := 0) (NSeq := dyadicWitN) (fun _ i => Fin.elim0 i))
    markerState := fun _ => S
    markerStepDist := fun _ => 0
    markerSeqDist := fun _ _ => 0
    hmarkerSeqDist_nonneg := fun _ _ => le_rfl
    hmarkerSeqDist_cluster := fun _ _ M hε => ⟨M, le_rfl, by simp [hε.le]⟩
    markerUnnormErr := fun _ => 0
    hmarkerUnnormErr_nonneg := fun _ => le_rfl
    markerShiftSeq := fun _ _ => 0
    hmarkerShiftSeq_tendsto := fun _ _ hε => ⟨0, fun _ _ => hε.le⟩
    hmarkerSeqDist_bound := fun _ => ⟨0, fun _ _ _ => by simp⟩
    ambDim := 0
    L_box := dyadicWitL
    Q_box := dyadicWitQ
    hL_box_pos := fun _ => Nat.pow_pos Nat.zero_lt_two
    hQ_box_pos := fun _ => Nat.pow_pos Nat.zero_lt_two
    C_read_col := 0
    hC_read_col := le_rfl
    ProdState := fun _ => Unit
    prodDist := fun _ _ _ => 0
    hprodDist_nonneg := fun _ _ _ => le_rfl
    hprodDist_symm := fun _ _ _ => rfl
    hprodDist_tri := fun _ _ _ _ => by simp
    prodShear := fun _ _ _ => ()
    hprodShear_isom := fun _ _ _ _ => rfl
    actualProd := fun _ => ()
    boxProdState := fun _ => ()
    prodStepUnnormErr := 0
    hprodStepUnnormErr_nonneg := le_rfl
    prodShiftSeq := fun _ => 0
    hprodShiftSeq_tendsto := fun _ hε => ⟨0, fun _ _ => hε.le⟩
    hprodStep_bound := ⟨0, fun _ _ _ => by simp⟩
    hBoxShear_busemann := fun m _ a => dyadicWit_boxShear_busemann m a
    colVec := fun _ _ i => Fin.elim0 i
    hcolVec_subpower := fun _ δ _ => ⟨0, fun m _ => by
      have hm_nn : (0 : ℝ) ≤ dyadicWitK m := le_trans (by norm_num) (dyadicWitK_ge_4 m)
      simpa using Real.rpow_nonneg hm_nn δ⟩
    FullState := Unit
    BinState := Unit
    fullSize := fun _ => 0
    ρ_mix := fun _ => W.cold (real.realObj G0)
    π_bin := fun _ => ()
    ρ_bin := fun _ => ()
    binSize := fun _ => 0
    fullDef := fun _ _ => 0
    mixDef := fun _ _ => 0
    binDef := fun _ _ => 0
    hfullDef_nonneg := fun _ _ => le_rfl
    hmixDef_nonneg := fun _ _ => le_rfl
    hbinDef_nonneg := fun _ _ => le_rfl
    hfull_len_diff := fun _ _ => by simp
    hmix_len_diff := fun X Y => by rw [hG0_all_cold X, hG0_all_cold Y]; ring
    hbin_len_diff := fun _ _ => by simp
    hmix_D4 := fun _ _ => le_rfl
    hbin_D4 := fun _ _ => le_rfl
    hW_le_of_mixDef_zero := fun X Y _ => by rw [hG0_all_cold X, hG0_all_cold Y]; exact W.le_refl _
    flagMin := ()
    flagMax := ()
    Y₀_full := ()
    fullState₁ := fun _ => ()
    fullState₂ := fun _ => ()
    hρ_mix_lim₁ := fun _ => rfl
    hρ_mix_lim₂ := fun _ => rfl
    hY₀_min := rfl
    hY₀_le₁ := fun _ => rfl
    hY₀_le₂ := fun _ => rfl
    hdir_bin_endpoint_res := le_rfl
    colReal := colReal
    hA_colReal := hColG0'
    hColSrc_real := fun _ => hColG2'
    hcolHom_real := fun _ => hColHomCast
    colProdState := colP
    hcolProd_fst := fun _ => hColFst
    hcolProd_snd := hColSnd
    hcolProd_size_ge := fun _ => hColPSzGe
    U_col := Ultrafilter.of Filter.atTop
    hU_col_atTop := Ultrafilter.of_le Filter.atTop
    padMacro := macro_family_fixed_scale_discrepancy_witness.choose
    fullRep := fun x _ => x = macro_family_fixed_scale_discrepancy_witness.choose_spec.choose
    hfullRep_binDef_tendsto := fun x _ hfx => by
      subst hfx
      have h42 := (lem_4_2_macro_family_proof macro_family_fixed_scale_discrepancy_witness.choose).2
        macro_family_fixed_scale_discrepancy_witness.choose_spec.choose
        macro_family_fixed_scale_discrepancy_witness.choose_spec.choose_spec.1
      exact ⟨h42.1.mono_left (Ultrafilter.of_le Filter.atTop),
        h42.2.1.mono_left (Ultrafilter.of_le Filter.atTop)⟩
    hflagMin_rep := ⟨macro_family_fixed_scale_discrepancy_witness.choose_spec.choose,
      macro_family_fixed_scale_discrepancy_witness.choose_spec.choose_spec.1, rfl⟩
    hflagMax_rep := ⟨macro_family_fixed_scale_discrepancy_witness.choose_spec.choose,
      macro_family_fixed_scale_discrepancy_witness.choose_spec.choose_spec.1, rfl⟩
    hfullState₁_rep := fun _ => ⟨macro_family_fixed_scale_discrepancy_witness.choose_spec.choose,
      macro_family_fixed_scale_discrepancy_witness.choose_spec.choose_spec.1, rfl⟩
    hfullState₂_rep := fun _ => ⟨macro_family_fixed_scale_discrepancy_witness.choose_spec.choose,
      macro_family_fixed_scale_discrepancy_witness.choose_spec.choose_spec.1, rfl⟩
    FstState := fun _ => Unit
    fstDist := fun _ _ _ => 0
    fstLen := fun _ _ => 2
    C_fstLen := 0
    hC_fstLen := le_rfl
    hfstLen_lip := fun _ _ _ => by simp
    gradeFst := fun _ _ => ()
    hgradeFst_nonexp := fun _ _ _ => le_rfl
    colRep := fun _ Z => Z = colP
    hcolRep_actualProd := rfl
    hcolRep_shear := fun v _ Z hZ => by subst hZ; exact hColShearId v
    fstRep := fun _ X =>
      X = W.restrict
        (colReal.realHom (colInlSeqHom' (n := 0) (NSeq := fun m => dyadicWitQ m * dyadicWitL m)))
        colP
    hfstRep_size_tendsto := fun _ X hX => by
      subst hX; rw [hColInl2]; exact tendsto_const_nhds
    hgradeFst_actualProd_rep := rfl
    hgradeFst_rep_incl := fun _ Z hZ => by
      subst hZ; exact ⟨_, rfl, hColInlArrow⟩
    RowIdx := PUnit
    hRowIdx_nonempty := ⟨PUnit.unit⟩
    RowTgt := fun _ => real.realObj G2
    rowHom := fun _ => real.realHom (rowVecSeqHom (n := 0) (NSeq := dyadicWitN) (fun _ i => Fin.elim0 i))
    rowState := fun _ => S
    LowSub := fun _ => real.realObj (G2.subSeq
      (fun m => mixedLowBinSub (dyadicWitA m) (dyadicWitB m) (dyadicWitU m) 1)
      (fun _ => bot_le) (fun _ => le_top))
    lowIncl := fun _ => real.realHom (G2.subIncl
      (fun m => mixedLowBinSub (dyadicWitA m) (dyadicWitB m) (dyadicWitU m) 1)
      (fun _ => bot_le) (fun _ => le_top))
    hlowIncl := fun _ => real.realHom_inj _ ⟨0, fun m _ => G2.subIncl_injective _ _ _ m⟩
    Y_h_full := fun _ => ()
    hfullState₁_le_Yh := fun _ _ => rfl
    hfullState₂_le_Yh := fun _ _ => rfl
    hYh_max := fun _ => rfl
    rowVec := fun _ _ i => Fin.elim0 i
    hrowVec_subpower := fun _ δ _ => ⟨0, fun m _ => by
      have hm_nn : (0 : ℝ) ≤ dyadicWitK m := le_trans (by norm_num) (dyadicWitK_ge_4 m)
      simpa using Real.rpow_nonneg hm_nn δ⟩
    rowWeight := fun _ => 0
    rowFlagIdx := fun _ => 0
    hrowFlagIdx_ge := fun _ => le_rfl
    rowResRad := fun _ => 0
    hrowResRad_nonneg := fun _ => le_rfl
    rowB := fun _ => 1
    rowC := fun _ => 1
    rowLowRate := fun _ => 1 / 2
    hrowLowRate_nonneg := fun _ => by norm_num
    hrowB_resolved := fun _ => by norm_num
    hrowB_unit_margin := fun _ => by norm_num
    hrowC_resolved := fun _ => by norm_num
    row_aSeq := fun _ => dyadicWitA
    row_bSeq := fun _ => dyadicWitB
    row_uSeq := fun _ => dyadicWitU
    row_ℓSeq := fun _ _ => 1
    hrow_ℓ_pos := fun _ _ => Nat.zero_lt_one
    hrow_a_tendsto := fun _ => dyadicWit_row_a_tendsto
    hrow_b_tendsto := fun _ => dyadicWit_row_a_tendsto
    hrow_u_le_a := fun _ m => by dsimp [dyadicWitU, dyadicWitA]; omega
    hrow_u_bound := fun _ => dyadicWit_row_u_bound
    rowReal := fun _ => real
    hA_rowReal := fun _ => rfl
    hRowTgt_real := fun _ => rfl
    hrowHom_real := fun _ => rfl
    rowSumState := fun _ => S
    hrowSum_proj₁ := fun _ => by
      convert W.le_refl (W.cold (real.realObj G0))
      exact hG0_all_cold _
    hrowSum_proj₂ := fun _ => by
      change W.le (W.pushforward (real.realHom (rowProjSeqHom (n := 0) (NSeq := dyadicWitN))) S) S
      rw [hproj_id, wire_pushforward_id W hid_G2_surj S]
      exact W.le_refl S
    hrowSum_size_ge := fun _ => by
      rw [W.size_cold, zero_add]
    FullSum := fun _ => Unit
    ρ_sum := fun _ _ => S
    fullSumState := fun _ => ()
    hρ_sum_eq := fun _ => rfl
    fullSumAct := fun _ _ _ => ()
    hFullSum_const_inv := fun _ _ _ _ _ _ => rfl
    hRowShear_equiv := fun _ v => by
      rw [hshear_id v]
      exact wire_pushforward_id W hid_G2_surj S
    hLowSub_real := fun _ => rfl
    hlowIncl_real := fun _ => rfl
    hRow_resolved_band_size := fun _ vSeq _ _ _ hv_le _ => dyadicWit_band_size vSeq hv_le
  }⟩

private lemma witness_fg_shared_geo_brauer_0 :
    ∃ (fg : FinitelyGeneratedSpecializationInputFromSharedModel 0)
      (br : GeometricBrauerInputC97 0 fg.specialRes.model.M_complex fg.GammaGeneric),
      let _ := br.instAddCommGroup
      let _ := br.instGroupGalK
      let _ := br.instDistribMulActionK
      ∃ b : br.BrGeom, b ≠ 0 ∧ ∀ g : br.GalK, g • b = b := by
  let fgShared0 : FinitelyGeneratedSpecializationInputFromSharedModel 0 := {
    specialRes := residualSharedModelWitness0
    GammaGeneric := residualSharedModelWitness0.Gamma
    hSpecial_le_Generic := fun _ _ => le_rfl
    hGeneric_le_M := residualSharedModelWitness0.hGamma_le_M
  }
  let br0 : GeometricBrauerInputC97 0 fgShared0.specialRes.model.M_complex fgShared0.GammaGeneric := {
    BrGeom := ZMod 2
    instAddCommGroup := inferInstance
    GalK := PUnit
    instGroupGalK := inferInstance
    instDistribMulActionK := {
      smul := fun _ x => x
      one_smul := fun _ => rfl
      mul_smul := fun _ _ _ => rfl
      smul_zero := fun _ => rfl
      smul_add := fun _ _ _ => rfl }
    GalK' := PUnit
    instGroupGalK' := inferInstance
    instDistribMulActionK' := {
      smul := fun _ x => x
      one_smul := fun _ => rfl
      mul_smul := fun _ _ _ => rfl
      smul_zero := fun _ => rfl
      smul_add := fun _ _ _ => rfl }
    resGal := 1
    hresGal_compat := fun _ _ => rfl
    hTorsion := fun b => ⟨2, by norm_num, by
      rw [nsmul_eq_mul, Nat.cast_ofNat]
      have h2 : (2 : ZMod 2) = 0 := rfl
      rw [h2, zero_mul]⟩
    transcRank := 0
    L_Br := 3
    P_quot := fun i => Fin.elim0 i
    S_sec := fun i => Fin.elim0 i
    hPS := by ext i; exact Fin.elim0 i
    t_tate := fun i => Fin.elim0 i
    τ_tate := fun i => Fin.elim0 i
    hTate_dot := fun h => (Nat.lt_irrefl 0 h).elim
    hTate_eig := fun _ _ => ⟨1, funext fun i => Fin.elim0 i⟩
    W_transc := ⊥
    hCompl := by
      have hker : LinearMap.ker (Matrix.toLin'
          (Matrix.map (fun i : Fin 0 => (Fin.elim0 i : Fin 0 → ℤ)) (Int.castRingHom ℂ))) = ⊤ :=
        Submodule.eq_top_iff'.mpr (fun _ => funext fun i => Fin.elim0 i)
      rw [hker]
      exact isCompl_top_bot
    hW_stable := fun _ _ _ _ => by
      rw [Submodule.mem_bot]
      exact funext fun i => Fin.elim0 i
    hLefschetz := fun _ => ⟨fun _ _ _ => funext fun i => Fin.elim0 i,
      fun _ => funext fun i => Fin.elim0 i⟩
    hKummer_system := fun ℓ hℓp => by
      rcases hℓp.eq_two_or_odd with rfl | hodd
      · refine ⟨fun _ => PUnit, fun _ => ZMod 2, fun _ => inferInstance, fun _ => inferInstance,
          fun _ => inferInstance,
          fun _ => {
            smul := fun _ x => x
            one_smul := fun _ => rfl
            mul_smul := fun _ _ _ => rfl
            smul_zero := fun _ => rfl
            smul_add := fun _ _ _ => rfl },
          fun _ => 0,
          fun k => {
            toFun := fun x => ⟨x, by
              change (2 ^ (k + 1)) • x = 0
              rw [pow_succ, mul_nsmul, nsmul_eq_mul, Nat.cast_ofNat]
              have h2 : (2 : ZMod 2) = 0 := rfl
              simp [h2]⟩
            map_zero' := Subtype.ext rfl
            map_add' := fun _ _ => Subtype.ext rfl },
          fun _ => 0,
          fun _ => 0,
          fun _ => 1,
          fun _ => Fin.elim0,
          fun _ _ _ _ => rfl,
          fun k ⟨b, _⟩ => ⟨b, Subtype.ext rfl⟩,
          fun _ x => ⟨fun hx => ⟨PUnit.unit, (congrArg Subtype.val hx).symm⟩,
            fun ⟨_, hy⟩ => Subtype.ext hy.symm⟩,
          fun _ _ => ⟨PUnit.unit, rfl⟩,
          fun _ _ => rfl,
          fun _ x => by
            change (0 : ZMod 2) = (2 : ℕ) • x
            rw [nsmul_eq_mul, Nat.cast_ofNat]
            have h2 : (2 : ZMod 2) = 0 := rfl
            simp [h2],
          fun _ _ _ => rfl,
          fun _ _ _ => rfl,
          fun _ _ => funext fun i => Fin.elim0 i,
          fun h hh _ => ⟨1, fun _ => PUnit.unit, Nat.zero_lt_one, fun _ => rfl, fun k => by
            have h0 : h k = 0 := (hh k).symm
            simp [h0]⟩,
          fun _ => rfl,
          fun _ _ _ => funext fun i => Fin.elim0 i,
          fun _ i => Fin.elim0 i,
          fun h3 => by omega⟩
      · have hkill_odd : ∀ k (b : ZMod 2), (ℓ ^ (k + 1)) • b = 0 → b = 0 := by
          intro k b hb
          rw [nsmul_eq_mul, Nat.cast_pow] at hb
          have hℓ1 : (ℓ : ZMod 2) = 1 := by
            rw [← Nat.mod_add_div ℓ 2, hodd]
            push_cast
            have h2 : (2 : ZMod 2) = 0 := rfl
            simp [h2]
          rw [hℓ1, one_pow, one_mul] at hb
          exact hb
        refine ⟨fun _ => PUnit, fun _ => PUnit, fun _ => inferInstance, fun _ => inferInstance,
          fun _ => inferInstance,
          fun _ => {
            smul := fun _ x => x
            one_smul := fun _ => rfl
            mul_smul := fun _ _ _ => rfl
            smul_zero := fun _ => rfl
            smul_add := fun _ _ _ => rfl },
          fun _ => 0,
          fun _ => 0,
          fun _ => 0,
          fun _ => 0,
          fun _ => 1,
          fun _ => Fin.elim0,
          fun _ _ _ _ => rfl,
          fun k ⟨b, hb⟩ => ⟨PUnit.unit, Subtype.ext (hkill_odd k b hb).symm⟩,
          fun _ _ => ⟨fun _ => ⟨PUnit.unit, rfl⟩, fun _ => rfl⟩,
          fun _ _ => ⟨PUnit.unit, rfl⟩,
          fun _ _ => rfl,
          fun _ _ => by simp,
          fun _ _ _ => rfl,
          fun _ _ _ => rfl,
          fun _ _ => funext fun i => Fin.elim0 i,
          fun _ _ _ => ⟨1, fun _ => PUnit.unit, Nat.zero_lt_one, fun _ => rfl, fun _ => rfl⟩,
          fun _ => rfl,
          fun _ _ _ => funext fun i => Fin.elim0 i,
          fun _ i => Fin.elim0 i,
          fun _ => ⟨0, fun _ => ⟨fun _ => ⟨PUnit.unit, rfl⟩, fun _ => funext fun i => Fin.elim0 i⟩,
            fun _ _ => ⟨PUnit.unit, fun _ => funext fun i => Fin.elim0 i⟩⟩⟩
  }
  exact ⟨fgShared0, br0,
    show ∃ b : ZMod 2, b ≠ 0 ∧ ∀ g : PUnit,
      @HSMul.hSMul PUnit (ZMod 2) (ZMod 2)
        (@instHSMul PUnit (ZMod 2) br0.instDistribMulActionK.toSMul) g b = b from
      ⟨(1 : ZMod 2), one_ne_zero, fun _ => rfl⟩⟩

/-- Strong subadditivity difference inequality for finite Shannon entropy on a uniform space `Ω`:
`H(Z, R₁) - H(Z, R₂) ≤ H(R₁, R₂) - H(R₂)`. -/
private lemma shannonH_strong_subadd_diff {Ω γ α β : Type*}
    [Fintype Ω] [Nonempty Ω] [Fintype γ] [Fintype α] [Fintype β]
    [DecidableEq γ] [DecidableEq α] [DecidableEq β]
    (Z : Ω → γ) (R₁ : Ω → α) (R₂ : Ω → β) :
    shannonH (fun ω => (Z ω, R₁ ω)) - shannonH (fun ω => (Z ω, R₂ ω)) ≤
      shannonH (fun ω => (R₁ ω, R₂ ω)) - shannonH R₂ := by
  classical
  -- Step 1: `H(Z, R₁) ≤ H((Z, R₁), R₂)`
  have hmono : shannonH (fun ω => (Z ω, R₁ ω)) ≤ shannonH (fun ω => ((Z ω, R₁ ω), R₂ ω)) := by
    have hc := condH_nonneg R₂ (fun ω => (Z ω, R₁ ω))
    unfold condH at hc
    rw [shannonH_prod_comm R₂ (fun ω => (Z ω, R₁ ω))] at hc
    linarith
  -- Step 2: `H((Z, R₁), R₂) - H(Z, R₂) ≤ H(R₁, R₂) - H(R₂)` via Gibbs (`log x ≤ x - 1`)
  suffices hssa :
      0 ≤ (shannonH (fun ω => (R₁ ω, R₂ ω)) - shannonH R₂) -
          (shannonH (fun ω => ((Z ω, R₁ ω), R₂ ω)) - shannonH (fun ω => (Z ω, R₂ ω))) by
    linarith
  let X3 : Ω → (γ × α) × β := fun ω => ((Z ω, R₁ ω), R₂ ω)
  let X12 : Ω → α × β := fun ω => (R₁ ω, R₂ ω)
  let Xz2 : Ω → γ × β := fun ω => (Z ω, R₂ ω)
  have hΩ_pos : (0 : ℝ) < (Fintype.card Ω : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  -- Marginal identities
  have hmarg_z2 : ∀ (z : γ) (r₂ : β),
      Finset.univ.sum (fun r₁ : α => readingProb X3 ((z, r₁), r₂)) = readingProb Xz2 (z, r₂) := by
    intro z r₂
    unfold readingProb
    rw [← Finset.sum_div]
    congr 1
    have hcard : Finset.univ.sum (fun r₁ : α => (readingFiber X3 ((z, r₁), r₂)).card) =
        (readingFiber Xz2 (z, r₂)).card := by
      rw [← Finset.card_biUnion]
      · congr 1; ext ω; simp [readingFiber, X3, Xz2, Prod.ext_iff]
      · intro a _ b _ hab
        exact Finset.disjoint_left.mpr fun ω h1 h2 => by
          simp only [readingFiber, Finset.mem_filter, X3, Prod.ext_iff] at h1 h2
          exact hab (h1.2.1.2.symm.trans h2.2.1.2)
    exact_mod_cast hcard
  have hmarg_12 : ∀ (r₁ : α) (r₂ : β),
      Finset.univ.sum (fun z : γ => readingProb X3 ((z, r₁), r₂)) = readingProb X12 (r₁, r₂) := by
    intro r₁ r₂
    unfold readingProb
    rw [← Finset.sum_div]
    congr 1
    have hcard : Finset.univ.sum (fun z : γ => (readingFiber X3 ((z, r₁), r₂)).card) =
        (readingFiber X12 (r₁, r₂)).card := by
      rw [← Finset.card_biUnion]
      · congr 1; ext ω; simp [readingFiber, X3, X12, Prod.ext_iff]
      · intro a _ b _ hab
        exact Finset.disjoint_left.mpr fun ω h1 h2 => by
          simp only [readingFiber, Finset.mem_filter, X3, Prod.ext_iff] at h1 h2
          exact hab (h1.2.1.1.symm.trans h2.2.1.1)
    exact_mod_cast hcard
  have hmarg_2_from_z2 : ∀ r₂ : β,
      Finset.univ.sum (fun z : γ => readingProb Xz2 (z, r₂)) = readingProb R₂ r₂ := by
    intro r₂
    unfold readingProb
    rw [← Finset.sum_div]
    congr 1
    exact_mod_cast sum_jointFiber_card_left Z R₂ r₂
  have hmarg_2_from_12 : ∀ r₂ : β,
      Finset.univ.sum (fun r₁ : α => readingProb X12 (r₁, r₂)) = readingProb R₂ r₂ := by
    intro r₂
    unfold readingProb
    rw [← Finset.sum_div]
    congr 1
    exact_mod_cast sum_jointFiber_card_left R₁ R₂ r₂
  -- Rewrite all four entropies as triple sums over `((z, r₁), r₂)`
  have hH3 : shannonH X3 =
      - Finset.univ.sum fun r₂ : β => Finset.univ.sum fun z : γ => Finset.univ.sum fun r₁ : α =>
          readingProb X3 ((z, r₁), r₂) * Real.log (readingProb X3 ((z, r₁), r₂)) := by
    unfold shannonH
    congr 1
    rw [Fintype.sum_prod_type_right]
    refine Finset.sum_congr rfl fun r₂ _ => ?_
    rw [Fintype.sum_prod_type]
  have hH12 : shannonH X12 =
      - Finset.univ.sum fun r₂ : β => Finset.univ.sum fun z : γ => Finset.univ.sum fun r₁ : α =>
          readingProb X3 ((z, r₁), r₂) * Real.log (readingProb X12 (r₁, r₂)) := by
    unfold shannonH
    congr 1
    rw [Fintype.sum_prod_type_right]
    refine Finset.sum_congr rfl fun r₂ _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun r₁ _ => ?_
    rw [← Finset.sum_mul, hmarg_12]
  have hHz2 : shannonH Xz2 =
      - Finset.univ.sum fun r₂ : β => Finset.univ.sum fun z : γ => Finset.univ.sum fun r₁ : α =>
          readingProb X3 ((z, r₁), r₂) * Real.log (readingProb Xz2 (z, r₂)) := by
    unfold shannonH
    congr 1
    rw [Fintype.sum_prod_type_right]
    refine Finset.sum_congr rfl fun r₂ _ => ?_
    refine Finset.sum_congr rfl fun z _ => ?_
    rw [← Finset.sum_mul, hmarg_z2]
  have hH2 : shannonH R₂ =
      - Finset.univ.sum fun r₂ : β => Finset.univ.sum fun z : γ => Finset.univ.sum fun r₁ : α =>
          readingProb X3 ((z, r₁), r₂) * Real.log (readingProb R₂ r₂) := by
    unfold shannonH
    congr 1
    refine Finset.sum_congr rfl fun r₂ _ => ?_
    have hsum : Finset.univ.sum (fun z : γ => Finset.univ.sum fun r₁ : α =>
        readingProb X3 ((z, r₁), r₂)) = readingProb R₂ r₂ := by
      simp_rw [hmarg_z2, hmarg_2_from_z2]
    rw [← hsum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun z _ => by rw [Finset.sum_mul]
  -- Pointwise Gibbs lower bound
  have hpt : ∀ (r₂ : β) (z : γ) (r₁ : α),
      (if readingProb R₂ r₂ = 0 then 0
        else readingProb Xz2 (z, r₂) * readingProb X12 (r₁, r₂) / readingProb R₂ r₂) -
        readingProb X3 ((z, r₁), r₂) ≥
      -(readingProb X3 ((z, r₁), r₂) *
        (Real.log (readingProb X3 ((z, r₁), r₂)) + Real.log (readingProb R₂ r₂) -
         Real.log (readingProb Xz2 (z, r₂)) - Real.log (readingProb X12 (r₁, r₂)))) := by
    intro r₂ z r₁
    set p3 := readingProb X3 ((z, r₁), r₂)
    set pz2 := readingProb Xz2 (z, r₂)
    set p12 := readingProb X12 (r₁, r₂)
    set p2 := readingProb R₂ r₂
    by_cases hp3 : p3 = 0
    · rw [hp3]
      simp only [zero_mul, neg_zero, sub_zero, ge_iff_le]
      split_ifs with hp2
      · exact le_rfl
      · exact div_nonneg (mul_nonneg (readingProb_nonneg _ _) (readingProb_nonneg _ _))
          (readingProb_nonneg _ _)
    · have hp3_pos : 0 < p3 := lt_of_le_of_ne (readingProb_nonneg _ _) (Ne.symm hp3)
      have hpz2_ge : p3 ≤ pz2 := by
        dsimp [p3, pz2]; rw [← hmarg_z2 z r₂]
        exact Finset.single_le_sum (f := fun r₁' : α => readingProb X3 ((z, r₁'), r₂))
          (fun _ _ => readingProb_nonneg _ _) (Finset.mem_univ r₁)
      have hp12_ge : p3 ≤ p12 := by
        dsimp [p3, p12]; rw [← hmarg_12 r₁ r₂]
        exact Finset.single_le_sum (f := fun z' : γ => readingProb X3 ((z', r₁), r₂))
          (fun _ _ => readingProb_nonneg _ _) (Finset.mem_univ z)
      have hp2_ge : pz2 ≤ p2 := by
        dsimp [pz2, p2]; rw [← hmarg_2_from_z2 r₂]
        exact Finset.single_le_sum (f := fun z' : γ => readingProb Xz2 (z', r₂))
          (fun _ _ => readingProb_nonneg _ _) (Finset.mem_univ z)
      have hpz2_pos : 0 < pz2 := lt_of_lt_of_le hp3_pos hpz2_ge
      have hp12_pos : 0 < p12 := lt_of_lt_of_le hp3_pos hp12_ge
      have hp2_pos : 0 < p2 := lt_of_lt_of_le hpz2_pos hp2_ge
      simp only [hp2_pos.ne', ↓reduceIte]
      have hratio_pos : 0 < pz2 * p12 / (p2 * p3) := by positivity
      have hgibbs := Real.log_le_sub_one_of_pos hratio_pos
      have hlog_eq : Real.log (pz2 * p12 / (p2 * p3)) =
          Real.log pz2 + Real.log p12 - Real.log p2 - Real.log p3 := by
        rw [Real.log_div (mul_pos hpz2_pos hp12_pos).ne' (mul_pos hp2_pos hp3_pos).ne',
          Real.log_mul hpz2_pos.ne' hp12_pos.ne', Real.log_mul hp2_pos.ne' hp3_pos.ne']
        ring
      rw [hlog_eq] at hgibbs
      have hmul := mul_le_mul_of_nonneg_left hgibbs hp3_pos.le
      have hcancel : p3 * (pz2 * p12 / (p2 * p3) - 1) = pz2 * p12 / p2 - p3 := by
        field_simp [hp2_pos.ne', hp3_pos.ne']
      linarith
  have hsum_ineq :
      Finset.univ.sum (fun r₂ : β => Finset.univ.sum fun z : γ => Finset.univ.sum fun r₁ : α =>
        -(readingProb X3 ((z, r₁), r₂) *
          (Real.log (readingProb X3 ((z, r₁), r₂)) + Real.log (readingProb R₂ r₂) -
           Real.log (readingProb Xz2 (z, r₂)) - Real.log (readingProb X12 (r₁, r₂))))) ≤
      Finset.univ.sum (fun r₂ : β => Finset.univ.sum fun z : γ => Finset.univ.sum fun r₁ : α =>
        ((if readingProb R₂ r₂ = 0 then 0
          else readingProb Xz2 (z, r₂) * readingProb X12 (r₁, r₂) / readingProb R₂ r₂) -
          readingProb X3 ((z, r₁), r₂))) :=
    Finset.sum_le_sum fun r₂ _ => Finset.sum_le_sum fun z _ => Finset.sum_le_sum fun r₁ _ => hpt r₂ z r₁
  -- The RHS sums to `1 - 1 = 0`
  have hrhs_zero :
      Finset.univ.sum (fun r₂ : β => Finset.univ.sum fun z : γ => Finset.univ.sum fun r₁ : α =>
        ((if readingProb R₂ r₂ = 0 then 0
          else readingProb Xz2 (z, r₂) * readingProb X12 (r₁, r₂) / readingProb R₂ r₂) -
          readingProb X3 ((z, r₁), r₂))) = 0 := by
    simp_rw [Finset.sum_sub_distrib]
    have h1 : Finset.univ.sum (fun r₂ : β => Finset.univ.sum fun z : γ => Finset.univ.sum fun r₁ : α =>
        if readingProb R₂ r₂ = 0 then (0 : ℝ)
        else readingProb Xz2 (z, r₂) * readingProb X12 (r₁, r₂) / readingProb R₂ r₂) = 1 := by
      have hinner : ∀ r₂ : β,
          Finset.univ.sum (fun z : γ => Finset.univ.sum fun r₁ : α =>
            if readingProb R₂ r₂ = 0 then (0 : ℝ)
            else readingProb Xz2 (z, r₂) * readingProb X12 (r₁, r₂) / readingProb R₂ r₂) =
          readingProb R₂ r₂ := by
        intro r₂
        by_cases hp2 : readingProb R₂ r₂ = 0
        · simp [hp2]
        · simp only [hp2, ↓reduceIte]
          simp_rw [mul_div_assoc, ← Finset.mul_sum, ← Finset.sum_div,
            hmarg_2_from_12, ← Finset.sum_mul, hmarg_2_from_z2]
          field_simp [hp2]
      simp_rw [hinner]
      exact sum_readingProb R₂
    have h2 : Finset.univ.sum (fun r₂ : β => Finset.univ.sum fun z : γ => Finset.univ.sum fun r₁ : α =>
        readingProb X3 ((z, r₁), r₂)) = 1 := by
      have := sum_readingProb X3
      rw [Fintype.sum_prod_type_right] at this
      simpa only [Fintype.sum_prod_type] using this
    linarith
  -- The LHS equals `- ((H12 - H2) - (H3 - Hz2))`
  have hlhs_eq :
      Finset.univ.sum (fun r₂ : β => Finset.univ.sum fun z : γ => Finset.univ.sum fun r₁ : α =>
        -(readingProb X3 ((z, r₁), r₂) *
          (Real.log (readingProb X3 ((z, r₁), r₂)) + Real.log (readingProb R₂ r₂) -
           Real.log (readingProb Xz2 (z, r₂)) - Real.log (readingProb X12 (r₁, r₂))))) =
      -((shannonH X12 - shannonH R₂) - (shannonH X3 - shannonH Xz2)) := by
    rw [hH12, hH2, hH3, hHz2]
    simp only [Finset.sum_neg_distrib, neg_neg, sub_eq_add_neg, mul_add, mul_neg,
      Finset.sum_add_distrib]
    ring
  linarith

/-- **Genuine non-trivial `PreQuotientSourceMarkerGrading` witness on the 4-element 2D torus
`Fin 2 → ZMod 2`** (`d = 1`, `L₀ m = 1`, `Q m = 2`, `rScale m = m + 1`, `C_conv = 2`, `C_read = 1`),
defined by exact conditional Shannon entropy `H(R | L_m / H) / rScale m` and verified for EVERY
subgroup `H ≤ (Fin 2 → ZMod 2)` (orders `1, 2, 4`) and EVERY pair of finite readings `(R₁, R₂)`! -/
private lemma witness_prequotient_source_grading :
    Nonempty (PreQuotientSourceMarkerGrading witnessWireSystem () 1
      (fun _ => 1) (fun _ => 2) (fun _ => Nat.zero_lt_one) (fun _ => Nat.succ_pos 1)
      (fun m => (m : ℝ) + 1)) := by
  classical
  have : NeZero (2 * 1) := ⟨by norm_num⟩
  let L := Fin (2 * 1) → ZMod (2 * 1)
  have hL_card : Fintype.card L = 4 := by
    dsimp [L]; rw [Fintype.card_fun, ZMod.card, Fintype.card_fin]; norm_num
  have hlogL_le4 : Real.log (Fintype.card L : ℝ) ≤ 4 := by
    rw [hL_card]
    have h := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 4)
    push_cast; linarith
  have hH_le_logL : ∀ {α : Type} [Fintype α] [DecidableEq α] (R : L → α),
      shannonH R ≤ Real.log (Fintype.card L : ℝ) := by
    intro α _ _ R
    have hb := shannonH_bounds_of_fiber_card R (A_lo := 1) (A_hi := (Fintype.card L : ℝ))
      zero_lt_one (by rw [hL_card]; norm_num)
      (fun a ha => ⟨by exact_mod_cast Finset.card_pos.mpr ha,
        by exact_mod_cast (Finset.card_filter_le _ _).trans (by simp)⟩)
    have h1 : Real.log ((Fintype.card L : ℝ) / 1) = Real.log (Fintype.card L : ℝ) := by simp
    rw [h1] at hb
    exact hb.2
  refine ⟨{
    quotGrade := fun m H _ _ _ _ R =>
      (shannonH (fun x : L => (QuotientAddGroup.mk (s := H) x, R x)) -
        shannonH (fun x : L => QuotientAddGroup.mk (s := H) x)) / ((m : ℝ) + 1)
    C_conv := 2
    hC_conv := by norm_num
    C_read := 1
    hC_read_pos := zero_lt_one
    hRuleB0_quotient_zero := fun m H _ _ _ _ _ qRead => by
      have heq : shannonH (fun x : L => (QuotientAddGroup.mk (s := H) x, qRead (QuotientAddGroup.mk x))) =
          shannonH (fun x : L => QuotientAddGroup.mk (s := H) x) := by
        unfold shannonH
        congr 1
        rw [Fintype.sum_prod_type]
        refine Finset.sum_congr rfl fun z _ => ?_
        rw [Finset.sum_eq_single (qRead z)]
        · have hfib_eq :
              readingFiber (fun x : L => (QuotientAddGroup.mk (s := H) x, qRead (QuotientAddGroup.mk x)))
                (z, qRead z) =
              readingFiber (fun x : L => QuotientAddGroup.mk (s := H) x) z := by
            ext x
            simp only [readingFiber, Finset.mem_filter, Finset.mem_univ, true_and, Prod.ext_iff]
            exact ⟨fun h => h.1, fun h => ⟨h, congrArg qRead h⟩⟩
          simp only [readingProb, hfib_eq]
        · intro y _ hy
          have hemp : readingFiber (fun x : L => (QuotientAddGroup.mk (s := H) x, qRead (QuotientAddGroup.mk x))) (z, y) = ∅ := by
            unfold readingFiber
            rw [Finset.filter_eq_empty_iff]
            intro x _ hx
            simp only [Prod.ext_iff] at hx
            exact hy (hx.1 ▸ hx.2).symm
          simp [readingProb, hemp]
        · intro h; exact (h (Finset.mem_univ _)).elim
      rw [heq, sub_self, zero_div]
    hRuleA_grading_contraction := fun m H _ _ _ _ _ _ _ _ R₁ R₂ => by
      have hr_ge1 : (1 : ℝ) ≤ (m : ℝ) + 1 := by linarith [Nat.cast_nonneg (α := ℝ) m]
      have hr_pos : (0 : ℝ) < (m : ℝ) + 1 := by linarith
      set r := (m : ℝ) + 1
      let t : ℝ := 1 / Real.sqrt r
      have ht : 0 ≤ t := by positivity
      have hLP : 0 ≤ shannonH (fun x : L => (R₁ x, R₂ x)) := shannonH_nonneg' _
      have hLQ1 : 0 ≤ shannonH R₂ := shannonH_nonneg' _
      have hLQ2 : 0 ≤ shannonH R₁ := shannonH_nonneg' _
      have hΔ1_nn : 0 ≤ shannonH (fun x : L => (R₁ x, R₂ x)) - shannonH R₂ := by
        have hc := condH_nonneg R₁ R₂; unfold condH at hc; linarith
      have hΔ2_nn : 0 ≤ shannonH (fun x : L => (R₁ x, R₂ x)) - shannonH R₁ := by
        have hc := condH_nonneg R₂ R₁; unfold condH at hc
        rw [shannonH_prod_comm R₂ R₁] at hc; linarith
      let mkB : ∀ (LP LQ : ℝ), 0 ≤ LP → 0 ≤ LQ → 0 ≤ LP - LQ → BusemannCloudInput :=
        fun LP LQ hP hQ hdiff => {
        L_P := LP
        L_Q := LQ
        hL_P := hP
        hL_Q := hQ
        t := t
        ht := ht
        dist := t * Real.sqrt (LP - LQ)
        hdist_nonneg := mul_nonneg ht (Real.sqrt_nonneg _)
        h_U := -t * LQ
        h_UQ_sum := -t * LQ
        h_joint := -t * LQ + (-t * LQ)
        h_P_Q := -t * LQ
        hh_U := rfl
        hh_UQ_sum := rfl
        h_subadd := le_rfl
        h_prod := rfl
        h_prop_D6 := by
          rw [mul_pow, Real.sq_sqrt hdiff]
          linarith
      }
      let inp₁ := mkB (shannonH (fun x : L => (R₁ x, R₂ x))) (shannonH R₂) hLP hLQ1 hΔ1_nn
      let inp₂ := mkB (shannonH (fun x : L => (R₁ x, R₂ x))) (shannonH R₁) hLP hLQ2 hΔ2_nn
      refine ⟨inp₁, inp₂, inp₁.dist + inp₂.dist, rfl, rfl, rfl, rfl, rfl, rfl, le_rfl, ?_⟩
      have hssa1 := shannonH_strong_subadd_diff (fun x : L => QuotientAddGroup.mk (s := H) x) R₁ R₂
      have hssa2 := shannonH_strong_subadd_diff (fun x : L => QuotientAddGroup.mk (s := H) x) R₂ R₁
      rw [shannonH_prod_comm R₂ R₁] at hssa2
      have hΔ1_le4 : shannonH (fun x : L => (R₁ x, R₂ x)) - shannonH R₂ ≤ 4 := by
        linarith [hH_le_logL (fun x : L => (R₁ x, R₂ x)), hLQ1, hlogL_le4]
      have hΔ2_le4 : shannonH (fun x : L => (R₁ x, R₂ x)) - shannonH R₁ ≤ 4 := by
        linarith [hH_le_logL (fun x : L => (R₁ x, R₂ x)), hLQ2, hlogL_le4]
      have hstep : ∀ Δ : ℝ, 0 ≤ Δ → Δ ≤ 4 → Δ / r ≤ 2 * (t * Real.sqrt Δ) := by
        intro Δ hΔ0 hΔ4
        have hsqrt_le : Real.sqrt Δ ≤ 2 := by
          calc Real.sqrt Δ ≤ Real.sqrt 4 := Real.sqrt_le_sqrt hΔ4
            _ = 2 := by rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
        have hsr_ge1 : 1 ≤ Real.sqrt r := by
          calc (1 : ℝ) = Real.sqrt 1 := Real.sqrt_one.symm
            _ ≤ Real.sqrt r := Real.sqrt_le_sqrt hr_ge1
        have hsr_pos : 0 < Real.sqrt r := Real.sqrt_pos.mpr hr_pos
        have h1 : Δ / r = (Real.sqrt Δ / Real.sqrt r) * (t * Real.sqrt Δ) := by
          dsimp [t]
          have : Real.sqrt Δ * Real.sqrt Δ = Δ := Real.mul_self_sqrt hΔ0
          have : Real.sqrt r * Real.sqrt r = r := Real.mul_self_sqrt hr_pos.le
          field_simp [hr_pos.ne', hsr_pos.ne']
          nlinarith
        have h2 : Real.sqrt Δ / Real.sqrt r ≤ 2 := by
          rw [div_le_iff₀ hsr_pos]; nlinarith
        rw [h1]
        exact mul_le_mul_of_nonneg_right h2 (mul_nonneg ht (Real.sqrt_nonneg _))
      have h1 := hstep _ hΔ1_nn hΔ1_le4
      have h2 := hstep _ hΔ2_nn hΔ2_le4
      have hdiff_eq :
          (shannonH (fun x : L => (QuotientAddGroup.mk (s := H) x, R₁ x)) -
            shannonH (fun x : L => QuotientAddGroup.mk (s := H) x)) / r -
          (shannonH (fun x : L => (QuotientAddGroup.mk (s := H) x, R₂ x)) -
            shannonH (fun x : L => QuotientAddGroup.mk (s := H) x)) / r =
          (shannonH (fun x : L => (QuotientAddGroup.mk (s := H) x, R₁ x)) -
            shannonH (fun x : L => (QuotientAddGroup.mk (s := H) x, R₂ x))) / r := by ring
      rw [hdiff_eq, abs_le]
      have ht1_nn : 0 ≤ inp₁.dist := inp₁.hdist_nonneg
      have ht2_nn : 0 ≤ inp₂.dist := inp₂.hdist_nonneg
      have hbd1 : (shannonH (fun x : L => (QuotientAddGroup.mk (s := H) x, R₁ x)) -
          shannonH (fun x : L => (QuotientAddGroup.mk (s := H) x, R₂ x))) / r ≤
          (shannonH (fun x : L => (R₁ x, R₂ x)) - shannonH R₂) / r :=
        div_le_div_of_nonneg_right hssa1 hr_pos.le
      have hbd2 : (shannonH (fun x : L => (QuotientAddGroup.mk (s := H) x, R₂ x)) -
          shannonH (fun x : L => (QuotientAddGroup.mk (s := H) x, R₁ x))) / r ≤
          (shannonH (fun x : L => (R₁ x, R₂ x)) - shannonH R₁) / r :=
        div_le_div_of_nonneg_right hssa2 hr_pos.le
      have hneg :
          ((shannonH (fun x : L => (QuotientAddGroup.mk (s := H) x, R₂ x)) -
            shannonH (fun x : L => (QuotientAddGroup.mk (s := H) x, R₁ x))) / r) =
          -((shannonH (fun x : L => (QuotientAddGroup.mk (s := H) x, R₁ x)) -
            shannonH (fun x : L => (QuotientAddGroup.mk (s := H) x, R₂ x))) / r) := by ring
      constructor <;> dsimp [inp₁, inp₂, mkB] at h1 h2 ht1_nn ht2_nn ⊢ <;> linarith
    hRuleB_split_product := fun m H σ hσ γ _ _ qRead _ _ => by
      -- Joint reading `X x = (mk x, (qRead (mk x), x - σ (mk x)))` is injective on `L`, so `shannonH X = log |L|`
      let X : L → (L ⧸ H) × (γ × H) := fun x =>
        (QuotientAddGroup.mk (s := H) x,
          (qRead (QuotientAddGroup.mk x),
            ⟨x - σ (QuotientAddGroup.mk x), by
              have hq : QuotientAddGroup.mk (s := H) (σ (QuotientAddGroup.mk x)) =
                  QuotientAddGroup.mk (s := H) x := hσ _
              rw [QuotientAddGroup.eq] at hq
              have : -(σ (QuotientAddGroup.mk x)) + x = x - σ (QuotientAddGroup.mk x) := by abel
              rwa [← this]⟩))
      have hX_inj : Function.Injective X := by
        intro x₁ x₂ hx
        have hq : QuotientAddGroup.mk (s := H) x₁ = QuotientAddGroup.mk (s := H) x₂ :=
          congrArg Prod.fst hx
        have hd : x₁ - σ (QuotientAddGroup.mk x₁) = x₂ - σ (QuotientAddGroup.mk x₂) :=
          congrArg (fun p => p.2.2.1) hx
        rw [hq] at hd
        exact sub_left_inj.mp hd
      have hHX : shannonH X = Real.log (Fintype.card L : ℝ) := by
        have hb := shannonH_bounds_of_fiber_card X (A_lo := 1) (A_hi := 1) zero_lt_one zero_lt_one
          (fun a ha => by
            obtain ⟨x, hx⟩ := ha
            have hfib : readingFiber X a = {x} := by
              ext y
              simp only [readingFiber, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
              simp only [readingFiber, Finset.mem_filter, Finset.mem_univ, true_and] at hx
              exact ⟨fun hy => hX_inj (hy.trans hx.symm), fun hy => hy ▸ hx⟩
            rw [hfib, Finset.card_singleton]; simp)
        have h1 : Real.log ((Fintype.card L : ℝ) / 1) = Real.log (Fintype.card L : ℝ) := by simp
        rw [h1] at hb
        linarith
      -- Quotient reading `mk : L → L ⧸ H` has every fiber of exact cardinality `|H|`
      have hH_card_pos : 0 < Fintype.card H := Fintype.card_pos_iff.mpr ⟨⟨0, H.zero_mem⟩⟩
      have hH_pos : (0 : ℝ) < (Fintype.card H : ℝ) := Nat.cast_pos.mpr hH_card_pos
      have hHmk : shannonH (fun x : L => QuotientAddGroup.mk (s := H) x) =
          Real.log ((Fintype.card L : ℝ) / (Fintype.card H : ℝ)) := by
        have hfib_card : ∀ z : L ⧸ H,
            (readingFiber (fun x : L => QuotientAddGroup.mk (s := H) x) z).card = Fintype.card H := by
          intro z
          let e : { x : L // QuotientAddGroup.mk (s := H) x = z } ≃ H :=
            { toFun := fun x => ⟨x.1 - σ z, by
                have hq : QuotientAddGroup.mk (s := H) (σ z) = QuotientAddGroup.mk (s := H) x.1 := by
                  rw [hσ z, x.2]
                rw [QuotientAddGroup.eq] at hq
                have : -(σ z) + x.1 = x.1 - σ z := by abel
                rwa [← this]⟩
              invFun := fun h => ⟨σ z + h.1, by
                rw [QuotientAddGroup.mk_add, hσ z, (QuotientAddGroup.eq_zero_iff h.1).mpr h.2, add_zero]⟩
              left_inv := fun x => Subtype.ext (add_sub_cancel (σ z) x.1)
              right_inv := fun h => Subtype.ext (add_sub_cancel_left (σ z) h.1) }
          have h1 : (readingFiber (fun x : L => QuotientAddGroup.mk (s := H) x) z).card =
              Fintype.card { x : L // QuotientAddGroup.mk (s := H) x = z } := by
            rw [Fintype.card_subtype]; rfl
          rw [h1, Fintype.card_congr e]
        have hb := shannonH_bounds_of_fiber_card (fun x : L => QuotientAddGroup.mk (s := H) x)
          (A_lo := (Fintype.card H : ℝ)) (A_hi := (Fintype.card H : ℝ)) hH_pos hH_pos
          (fun z _ => by rw [hfib_card z]; exact ⟨le_rfl, le_rfl⟩)
        linarith
      have hL_pos : (0 : ℝ) < (Fintype.card L : ℝ) := by rw [hL_card]; norm_num
      have hsub : shannonH X - shannonH (fun x : L => QuotientAddGroup.mk (s := H) x) =
          Real.log (Fintype.card H : ℝ) := by
        rw [hHX, hHmk, Real.log_div hL_pos.ne' hH_pos.ne']
        ring
      change (shannonH X - shannonH (fun x : L => QuotientAddGroup.mk (s := H) x)) / ((m : ℝ) + 1) =
        subgroupLogCardRatio (Nat.mul_pos (Nat.succ_pos 1) Nat.zero_lt_one) H ((m : ℝ) + 1)
      rw [hsub]
      unfold subgroupLogCardRatio
      congr 2
    SourceAlpha := fun _ _ => PUnit
    instFinAlpha := fun _ _ => inferInstance
    instDecAlpha := fun _ _ => inferInstance
    sourceRead := fun _ _ _ => PUnit.unit
  }⟩

/-- **Full Upgraded Non-Vacuity Theorem (backing `Paper/Statements.lean`):**
Constructively inhabits every promoted external-input structure used by the 18 mapped statements:
`GaussFieldRationalSpecInput 2 3 1` (nontrivial wild `U_2(𝔽_3) ≠ ⊥`, `D = 1`, nontrivial quadratic
étale sheet `H(T, U) = U^2 - (1 + T)` with `denomPoly = 1 + T` and `P_sheet = Y^3 - (U - 1)/(1 + T)`
over `K₀ = ℚ_[3][T]/(T^2 + 3) ↪ K e₀ = ℚ_[3][T]/(T^(2(e₀+1)) + 3)`, forcing the `z = 1` perturbation
`t_1 = π`, `u_1 = √(1 + π)`; universal cubic `hUpperBreak_and_Abrashkin` via existential scalar
`u_max` with ramification-filtration identification external to the two-inequality record),
upgraded `MarkedTorsorRadiusInputC97` (two active-interval interface consistency witnesses with
`u_join = 0 < 1 = log a / log p`: wild `p = ℓ = 3, a = 3, e = 1, G = U_2(𝔽_3) ≠ ⊥, compDeg = 3 ∣ |G|,
Dslope = 2/3` firing `hcofinal_cuts` via the characteristic-zero depressed cyclic-cubic étale-sheet
family `witness_gauss_rational_depressed_cubic`, and `p = 2 ≠ 3 = ℓ, a = 2, e = 1, G = {±I} ≤ GL_2(𝔽_3)`
nontrivial 2-group with `compDeg = 2 ∣ |G|, Dslope = 1/2`; active-interval interface consistency
witnesses only, not constructions of an actual geometric torsor), `WholeWordFactorizedBusemannInput` (nondivisible balanced
finite-word witness `|USeq k| = 2 ∤ |PValSeq k| = 2k + 1` with abstract consistency scalars
`L_P = L_Q = 1` and constant `evalControl`), `MixedPadMacroFamilyInput` &
`V1MixedPadMacroFamilyInput` (nested-core collar witness `v1_macro_family_nested_collar_witness`
with positive fixed-scale binary discrepancy and monotone nested core/tail decomposition),
`WireOrderSystem`, `MixedTransportInputC97`,
`PrescribedTorusSeparationData`, `PreQuotientSourceMarkerGrading` (`(ZMod 2)^2`),
`StableKernelInputFromTorusSeparation 1`, `ResidualEquationsInputFromSharedModel 0`,
`SemisimpleReductionInputFromTangentAndBezout`, `SemisimpleAlgebraInputFromSmithProj`,
`Theorem11GaloisFieldExtensionInput 2` (`ℚ ⊂ ℚ(√2) ⊂ AlgebraicClosure ℚ`), paired positive-rank
`FinitelyGeneratedSpecializationInputFromSharedModel 2` + `GeometricBrauerInputC97 2`
(`transcRank = 1`, `BrGeom = ZMod 2 × ZMod 3`, nonzero `GalK`-invariant `(1, 0)`),
and full-record `ArithmeticBrauerSchemeInput` on `Y = P = Spec ℤ[i]` with `BrX = ZMod 2`,
`BrY = Sha = ZMod 4`, `BrGeomInvY = PUnit`, `alterationDeg = 2`, `finrank ℚ F = 2` (consistency of
abstract group fields on the `Spec ℤ[i]` scheme; not a calculation of `Br(Spec ℤ[i])`). -/
theorem c97_full_nonvacuity_proof :
    (∃ (inp : GaussFieldRationalSpecInput 2 3 1), inp.wildGroup ≠ ⊥) ∧
    ((∃ (G : Subgroup (Matrix.GeneralLinearGroup (Fin 2) (ZMod 3)))
        (inp : MarkedTorsorRadiusInputC97 2 3 3 3 1 G),
        G ≠ ⊥ ∧ inp.u_join < Real.log (3 : ℝ) / Real.log ((3 : ℕ) : ℝ)) ∧
     (∃ (G : Subgroup (Matrix.GeneralLinearGroup (Fin 2) (ZMod 3)))
        (inp : MarkedTorsorRadiusInputC97 2 3 2 2 1 G),
        G ≠ ⊥ ∧ inp.u_join < Real.log (2 : ℝ) / Real.log ((2 : ℕ) : ℝ))) ∧
    Nonempty WholeWordFactorizedBusemannInput ∧
    (Nonempty MixedPadMacroFamilyInput ∧ Nonempty V1MixedPadMacroFamilyInput) ∧
    Nonempty WireOrderSystem ∧
    Nonempty MixedTransportInputC97 ∧
    (∃ (W : WireOrderSystem) (AU : W.Obj) (J : W.State AU),
      Nonempty (PrescribedTorusSeparationData W AU J 1
        (fun _ => 1) (fun _ => 2) (fun _ => Nat.zero_lt_one) (fun _ => Nat.succ_pos 1)
        (fun _ => ⊥) (fun m => (m : ℝ) + 1))) ∧
    (∃ (W : WireOrderSystem) (AU : W.Obj),
      Nonempty (PreQuotientSourceMarkerGrading W AU 1
        (fun _ => 1) (fun _ => 2) (fun _ => Nat.zero_lt_one) (fun _ => Nat.succ_pos 1)
        (fun m => (m : ℝ) + 1))) ∧
    Nonempty (StableKernelInputFromTorusSeparation 1) ∧
    Nonempty (ResidualEquationsInputFromSharedModel 0) ∧
    Nonempty (SemisimpleReductionInputFromTangentAndBezout 1 {1}
      (fun _ _ => ⊥) (fun _ _ => ⊥) (fun _ _ => ⊥)) ∧
    Nonempty (SemisimpleAlgebraInputFromSmithProj 1 {1} (fun _ _ => ⊥)) ∧
    ((∃ (_ : Theorem11GaloisFieldExtensionInput 2), True) ∧
     (∃ (fg : FinitelyGeneratedSpecializationInputFromSharedModel 2)
        (br : GeometricBrauerInputC97 2 fg.specialRes.model.M_complex fg.GammaGeneric),
        br.transcRank = 1 ∧
        let _ := br.instAddCommGroup
        let _ := br.instGroupGalK
        let _ := br.instDistribMulActionK
        ∃ b : br.BrGeom, b ≠ 0 ∧ ∀ g : br.GalK, g • b = b)) ∧
    (∃ (ar : ArithmeticBrauerSchemeInput),
      ar.Y = Spec (CommRingCat.of GaussianInt) ∧
      ar.BrX = ZMod 2 ∧
      ar.BrY = ZMod 4 ∧
      ar.Sha = ZMod 4 ∧
      ar.BrGeomInvY = PUnit ∧
      ar.alterationDeg = 2 ∧
      (letI := ar.instIntegralY
       letI := ar.instCharZeroY
       Module.finrank ℚ (algebraicConstantsField ar.Y) = 2)) :=
  ⟨⟨witness_gauss_rational_nontrivial_sheet, u2F3WildSubgroup_ne_bot⟩,
   ⟨⟨u2F3WildSubgroup, wildPosIntervalMarkedRadiusInput,
     wildPosIntervalMarkedRadiusInput_fires_prop_3_2.1,
     wildPosIntervalMarkedRadiusInput_fires_prop_3_2.2.1⟩,
    ⟨negIdZMod3Subgroup, nonEllPosIntervalMarkedRadiusInput,
     nonEllPosIntervalMarkedRadiusInput_fires_prop_3_2.1,
     nonEllPosIntervalMarkedRadiusInput_fires_prop_3_2.2.1⟩⟩,
   ⟨wholeWordFactorizedBusemann_balanced_witness.choose⟩,
   ⟨⟨macro_family_fixed_scale_discrepancy_witness.choose⟩,
    ⟨v1_macro_family_nested_collar_witness.choose⟩⟩,
   Proofs.nonvacuity_witnesses_proof.2.2.2.2.1,
   witness_mixed_transport_c97,
   ⟨witnessWireSystem, (), (), witness_prescribed_torus⟩,
   ⟨witnessWireSystem, (), witness_prequotient_source_grading⟩,
   ⟨stableKernelTorusWitness 1⟩,
   witness_residual_shared_model,
   witness_semisimple_tangent,
   witness_semisimple_alg_smith,
   ⟨⟨actual_galois_field_quad_tate_witness.choose, trivial⟩, positiveRankGeometricBrauer_paired_witness⟩,
   gaussianInt_full_arithmetic_scheme_input_witness⟩

/-- **C97 Strengthened Application Non-Vacuity Theorem:** -/
theorem c97_application_nonvacuity :
    (∃ (_ : GaussFieldUltrametricSpecInput 1 3 0), True) ∧
    Nonempty (PrescribedTorusSeparationData witnessWireSystem () () 1
      (fun _ => 1) (fun _ => 2) (fun _ => Nat.zero_lt_one) (fun _ => Nat.succ_pos 1)
      (fun _ => ⊥) (fun m => (m : ℝ) + 1)) ∧
    Nonempty (StableKernelInputFromTorusSeparation 1) ∧
    Nonempty (ResidualEquationsInputFromBlockProj 0) ∧
    Nonempty (SemisimpleReductionInputFromTangentAndBezout 1 {1}
      (fun _ _ => ⊥) (fun _ _ => ⊥) (fun _ _ => ⊥)) ∧
    Nonempty (SemisimpleAlgebraInputFromSmithProj 1 {1} (fun _ _ => ⊥)) ∧
    (∃ (ar : ArithmeticBrauerFromAlterationInput),
      ar.BrX = ZMod 2 ∧ ar.StalkIdx = PUnit ∧
      (∀ y, ar.SteinBase y = ℤ) ∧ (∀ y, ar.StalkDom y = ℤ)) :=
  ⟨witness_gauss_ultrametric,
   witness_prescribed_torus,
   ⟨stableKernelTorusWitness 1⟩,
   witness_residual_block_proj,
   witness_semisimple_tangent,
   witness_semisimple_alg_smith,
   witness_arithmetic_brauer_alt⟩

end IntegralMTBrauer
