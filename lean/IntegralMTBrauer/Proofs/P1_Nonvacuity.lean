-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import IntegralMTBrauer.Defs.GroupTheory
public import IntegralMTBrauer.Defs.RadiusAndDifferent
public import IntegralMTBrauer.Defs.MixedTransport
public import IntegralMTBrauer.Defs.ResidualEquations
public import IntegralMTBrauer.Defs.IntegralMTAndBrauer
public import Mathlib.MeasureTheory.Measure.Dirac.Basic

@[expose] public section

namespace IntegralMTBrauer.Proofs

open IntegralMTBrauer

/-! ## Constructive Non-Vacuity Witnesses for Every External-Input Structure -/

private def gaussWitness : GaussFieldSpecializationInput 1 3 0 where
  wildGroup := ⊥
  wildGroup_isPGroup := IsPGroup.of_bot
  hTrivial_zero := fun _ => rfl
  specIndex := fun e₀ => e₀
  specDiff := fun _ => 0
  specUpperBreak := fun _ => 0
  hspecIndex_ge := fun _ _ => le_rfl
  hspec_lower := fun _ _ => le_rfl
  hspec_upper_integral := fun e₀ he₀ => by positivity
  hAbrashkin_thm_4_5 := fun s _ _ _ e₀ he₀ => by
    have hp : (0 : ℝ) < (3 : ℝ) - 1 := by norm_num
    have hs : (0 : ℝ) ≤ (s : ℝ) := Nat.cast_nonneg s
    have hfrac : (0 : ℝ) ≤ (s : ℝ) / ((3 : ℝ) - 1) := div_nonneg hs hp.le
    have he : (0 : ℝ) ≤ (e₀ : ℝ) := Nat.cast_nonneg e₀
    nlinarith

private noncomputable def markedRadiusWitness : MarkedTorsorRadiusInput 1 3 3 1 1 ⊥ where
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
  hD_upper := 0
  hD_integral := fun _ _ _ => by simp
  hCTT_genus := fun u hu1 hu2 => by simp at hu2; linarith
  hCTT_annulus := fun u₁ u₂ h1 h12 h2 => by simp at h2; linarith
  hUpper_eq := fun _ => gaussWitness
  hUpper_ne := fun h => (h rfl).elim
  hHilbert_tame := fun h => (h rfl).elim
  MarkingExtends := fun _ => True
  hKummer_extend := fun _ _ _ _ _ _ => trivial

private def busemannWitness : BusemannCloudInput where
  L_P := 0
  L_Q := 0
  hL_P := le_rfl
  hL_Q := le_rfl
  t := 0
  ht := le_rfl
  dist := 0
  hdist_nonneg := le_rfl
  h_U := 0
  h_UQ_sum := 0
  h_joint := 0
  h_P_Q := 0
  hh_U := by norm_num
  hh_UQ_sum := by norm_num
  h_subadd := by norm_num
  h_prod := by norm_num
  h_prop_D6 := by norm_num

private def mixedPadWitness : MixedPadInput where
  ℓ := 3
  m := 1
  T := 1
  hℓ := le_rfl
  hm := zero_lt_one
  hT := zero_lt_one
  PadPt := Unit
  CappedPt := Unit
  BinPt := Unit
  padDist := fun _ _ => 0
  cappedDist := fun _ _ => 0
  binDist := fun _ _ => 0
  hcappedDist_eq_zero := fun _ _ _ => Subsingleton.elim _ _
  hcappedDist_nonneg := fun _ _ => le_rfl
  hcappedDist_symm := fun _ _ => rfl
  hcappedDist_tri := fun _ _ _ => by norm_num
  hbinDist_eq_zero := fun _ _ _ => Subsingleton.elim _ _
  hbinDist_nonneg := fun _ _ => le_rfl
  hbinDist_symm := fun _ _ => rfl
  hbinDist_tri := fun _ _ _ => by norm_num
  Unimod := Unit
  padTensor := fun _ _ => ()
  cappedTensor := fun _ _ => ()
  padAct := fun _ _ => ()
  cappedAct := fun _ _ => ()
  binProj := fun _ => ()
  binRes := fun _ => ()
  hbinProj_nonexp := fun _ _ => le_rfl
  rho := fun _ => ()
  approx := fun _ _ => ()
  hApprox_tendsto := fun _ ε hε => ⟨0, fun _ _ => hε.le⟩
  hApprox_nonexp := fun _ _ _ => le_rfl
  hApprox_tensor := fun _ _ ε hε => ⟨0, fun _ _ => hε.le⟩
  hApprox_equiv := fun _ _ ε hε => ⟨0, fun _ _ => hε.le⟩
  hApprox_bin := fun _ ε hε => ⟨0, fun _ _ => hε.le⟩
  Lip_f := 0
  J_f := 0
  hLip_f := le_rfl
  hJ_f := le_rfl
  Lip_res := 0
  J_res := 0
  J_F := fun _ => 0
  J_PF := fun _ => 0
  J_sep := fun _ => 0
  sigma := fun _ => 0
  hsigma_tendsto := fun ε hε => ⟨0, fun _ _ => hε.le⟩
  hLip_from_nonexp := fun _ => by norm_num
  hJ_sep_tendsto := fun ε hε => ⟨0, fun _ _ => by simpa using hε.le⟩
  C_tail := 0
  hC_tail := le_rfl
  hJ_diff_trunc := fun _ _ ε hε => ⟨0, fun _ _ => by simpa using hε.le⟩
  hGrading_noninc := fun _ => le_rfl
  hLSC := fun L h => by
    apply le_of_forall_pos_le_add
    intro ε hε
    obtain ⟨J₀, hJ₀⟩ := h ε hε
    linarith [hJ₀ J₀ le_rfl]

private def wireOrderWitness : WireOrderSystem where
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
  le_antisymm := fun _ _ => Subsingleton.elim _ _
  cold := fun _ => ()
  hot := fun _ => ()
  cold_le := fun _ => trivial
  le_hot := fun _ => trivial
  size := fun _ => 0
  size_cold := fun _ => rfl
  size_hot := fun _ => rfl
  size_mono := fun _ => le_rfl
  eq_of_le_of_size_eq := fun _ _ => Subsingleton.elim _ _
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
  logCard_surj := fun _ _ => by norm_num
  size_conservation := fun _ _ _ => by norm_num
  arrow_pushforward_proj := fun _ _ _ => trivial
  arrow_iff_pushforward_le := fun _ _ _ _ => Iff.rfl
  arrow_quot_descend := fun _ _ _ _ _ _ => trivial
  prodObj := fun _ => ()
  prodState := fun _ => ()
  prodHom := fun _ => ()
  arrow_prod := fun _ _ _ _ => trivial

private noncomputable def mixedTransportWitness : MixedTransportInput where
  ν := 1
  ε_mass := (1 : ℝ) / 4
  β_minus := (7 : ℝ) / 8
  hν := zero_lt_one
  hε_mass := by norm_num
  hβ_gt := by norm_num
  hβ_lt := by norm_num
  kSeq := fun m => (m : ℝ) + 1
  hkSeq_tendsto := fun M => ⟨Nat.ceil (max 0 M), fun m hm => by
    have h1 : max 0 M ≤ (Nat.ceil (max 0 M) : ℝ) := Nat.le_ceil _
    have h2 : (Nat.ceil (max 0 M) : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
    linarith [le_max_right (0 : ℝ) M]⟩
  δ := fun _ => 1
  hδ_pos := fun _ => zero_lt_one
  hδ_lower := ⟨0, fun m _ => by
    have hk : (1 : ℝ) ≤ (m : ℝ) + 1 := by linarith [Nat.cast_nonneg (α := ℝ) m]
    exact Real.rpow_le_one_of_one_le_of_nonpos hk (by norm_num)⟩
  pFail := fun _ _ => 0
  hpFail_nonneg := fun _ _ => le_rfl
  C_F := fun _ => 1
  hC_F := fun _ _ _ => zero_lt_one
  hpFail_bound := fun m hm τ hτ _ => by
    have hk : 0 < (m : ℝ) + 1 := by linarith
    have hlog : 0 ≤ Real.log ((m : ℝ) + 1) := Real.log_nonneg hm
    have hrp1 : 0 ≤ ((m : ℝ) + 1) ^ (1 - (7 : ℝ) / 8) := (Real.rpow_pos_of_pos hk _).le
    have hrp2 : 0 ≤ ((m : ℝ) + 1) ^ ((7 : ℝ) / 8) := (Real.rpow_pos_of_pos hk _).le
    have h1 : 0 ≤ 1 * ((m : ℝ) + 1) ^ (1 - (7 : ℝ) / 8) / (τ ^ 2 * 1) := by positivity
    have h2 : 0 ≤ 1 / ((m : ℝ) + 1) + (1 + Real.log ((m : ℝ) + 1)) / ((m : ℝ) + 1) ^ ((7 : ℝ) / 8) :=
      add_nonneg (by positivity) (div_nonneg (by linarith) hrp2)
    exact mul_nonneg h1 h2
  W := wireOrderWitness
  A := ()
  Packet₁ := fun _ => Unit
  Packet₂ := fun _ => Unit
  hPacket₁_nonempty := fun _ => ⟨()⟩
  hPacket₂_nonempty := fun _ => ⟨()⟩
  limState₁ := fun _ => ()
  limState₂ := fun _ => ()
  H₁ := ()
  H₂ := ()
  H₁' := ()
  H₂' := ()
  incl₁ := ()
  incl₂ := ()
  incl₁' := ()
  incl₂' := ()
  hincl₁ := trivial
  hincl₂ := trivial
  hincl₁' := trivial
  hincl₂' := trivial
  len₁ := fun _ _ => 0
  len₁' := fun _ _ => 0
  len₂ := fun _ _ => 0
  len₂' := fun _ _ => 0
  hLim_cluster := fun _ _ ε M hε => ⟨M, le_rfl, by simpa [wireOrderWitness] using hε.le,
    by simpa [wireOrderWitness] using hε.le, by simpa [wireOrderWitness] using hε.le,
    by simpa [wireOrderWitness] using hε.le⟩
  C₃ := 0
  L_Q1 := 0
  L_Q2 := 0
  L_sup := fun _ _ => 0
  q_star := fun _ _ => 0
  hC₃ := le_rfl
  hL_Q1 := le_rfl
  hL_Q2 := le_rfl
  hL_sup := fun _ _ _ _ => le_rfl
  hq_star := fun _ _ _ _ => le_rfl
  rhoMesh := fun _ => 0
  hrhoMesh_nonneg := fun _ => le_rfl
  hrhoMesh_tendsto := fun ε hε => ⟨0, fun _ _ => hε.le⟩
  rem := fun _ _ _ => 0
  hrem_tendsto := fun _ _ _ _ ε hε => ⟨0, fun _ _ => hε.le⟩
  SampleSpace := fun _ => Unit
  instMeas := fun _ => ⊤
  probMeasure := fun _ => MeasureTheory.Measure.dirac ()
  instProb := fun _ => inferInstance
  emb₁ := fun _ _ => ()
  emb₂ := fun _ _ => ()
  Succ := fun _ _ _ => Set.univ
  hSucc_meas := fun _ _ _ => MeasurableSet.univ
  hSucc_prob := fun _ _ _ _ _ => by simp
  hSample_length_error := fun _ _ _ _ _ _ u ξ _ _ => by
    simp [wireOrderWitness]
  ColIdx := Unit
  hColIdx_nonempty := ⟨()⟩
  ColSrc := fun _ => ()
  colHom := fun _ => ()
  markerState := fun _ => ()
  markerStepDist := fun _ => 0
  hmarkerStepDist_nonneg := fun _ => le_rfl
  hmarkerStepDist_vanish := fun _ _ hε => hε.le
  hCol_flag_all := fun _ _ _ => ⟨trivial, trivial⟩
  RowIdx := Unit
  hRowIdx_nonempty := ⟨()⟩
  RowTgt := fun _ => ()
  rowHom := fun _ => ()
  rowState := fun _ => ()
  LowSub := fun _ => ()
  lowIncl := fun _ => ()
  hlowIncl := fun _ => trivial
  hRow_flag_all := fun _ _ _ => ⟨trivial, trivial, le_rfl⟩

private def stableKernelWitness (r : ℕ) : StableKernelInput r where
  lam := 0
  rowSpace := ⊥
  numBasis := 0
  pBasis := fun i => Fin.elim0 i
  hpBasis_mem := fun i => Fin.elim0 i
  hpBasis_sep := fun v hv => (hv (by simp [saturatedLattice, rowSpaceAnnihilator])).elim
  dyadicDenomExp := 0
  numGamma := 0
  gammaRow := fun j => Fin.elim0 j
  hSpan_dyadic := fun i => Fin.elim0 i
  GalIdx := fun _ => PUnit
  galOp := fun _ _ => LinearMap.id
  degE := 1
  hdegE := zero_lt_one
  weight := 0
  B_res := 1
  C_res := 1
  hB_res := zero_lt_one
  hC_res := by norm_num
  hContainer_and_transport := fun ℓSeq ΔSeq hprime _ _ _ hfail => by
    exfalso
    haveI : NeZero (ℓSeq 0) := ⟨(hprime 0).ne_zero⟩
    apply hfail 0
    intro w _
    refine ⟨fun i => (w i).val, ?_, ?_⟩
    · simp [saturatedLattice, rowSpaceAnnihilator]
    · ext i; simp [intVecToZMod, ZMod.natCast_zmod_val]

private def xVar1 : MatInvVar 1 := Sum.inl (0, 0)
private def yVar1 : MatInvVar 1 := Sum.inr (0, 0)

private noncomputable def monomPoly1 (D : ℕ) (p : Fin (D + 1) × Fin (D + 1)) :
    MvPolynomial (MatInvVar 1) ℤ :=
  if p.1.1 + p.2.1 ≤ D then MvPolynomial.X xVar1 ^ p.1.1 * MvPolynomial.X yVar1 ^ p.2.1 else 0

private def eFin1 (D : ℕ) : Fin ((D + 1) * (D + 1)) ≃ Fin (D + 1) × Fin (D + 1) :=
  finProdFinEquiv.symm

private def rOf1 (D : ℕ) : ℕ := (D + 1) * (D + 1)

private noncomputable def psiFn1 (D : ℕ) : (Fin (rOf1 D) → ℤ) →ₗ[ℤ] MvPolynomial (MatInvVar 1) ℤ where
  toFun v := Finset.univ.sum (fun i => (v i) • monomPoly1 D (eFin1 D i))
  map_add' a b := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl (fun i _ => add_zsmul _ _ _)
  map_smul' c a := by
    simp only [RingHom.id_apply, Pi.smul_apply, smul_eq_mul, Finset.smul_sum]
    refine Finset.sum_congr rfl (fun i _ => mul_zsmul _ _ _)

private noncomputable def lamFn1 (D : ℕ) : (Fin (rOf1 D) → ℤ) →ₗ[ℤ] ℤ where
  toFun v := evalMatInv (psiFn1 D v) 1 1
  map_add' a b := by simp [evalMatInv, map_add]
  map_smul' c a := by
    simp only [RingHom.id_apply, evalMatInv]
    rw [LinearMap.map_smul, zsmul_eq_mul, map_mul, map_intCast]
    rfl

private noncomputable def lamRat1 (D : ℕ) : (Fin (rOf1 D) → ℚ) →ₗ[ℚ] ℚ where
  toFun v := Finset.univ.sum (fun i => v i * (lamFn1 D (Pi.single i 1) : ℚ))
  map_add' a b := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl (fun i _ => by simp [add_mul])
  map_smul' c a := by
    simp only [RingHom.id_apply, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl (fun i _ => by ring)

private noncomputable def rowSp1 (D : ℕ) : Submodule ℚ ((Fin (rOf1 D) → ℚ) →ₗ[ℚ] ℚ) :=
  Submodule.span ℚ {lamRat1 D}

private theorem evalMatInv_map_one {R : Type*} [CommRing R] (F : MvPolynomial (MatInvVar 1) ℤ) :
    evalMatInv (MvPolynomial.map (Int.castRingHom R) F) 1 1 =
      (Int.castRingHom R) (evalMatInv F 1 1) := by
  unfold evalMatInv
  rw [MvPolynomial.eval_map]
  unfold MvPolynomial.eval
  rw [MvPolynomial.coe_eval₂Hom, MvPolynomial.hom_eval₂]
  congr 1
  funext v
  rcases v with ⟨a, b⟩ | ⟨a, b⟩ <;> simp [Matrix.one_apply]

private theorem hlam1_eq (D : ℕ) (v : Fin (rOf1 D) → ℤ) :
    lamRat1 D (intVecToRat v) = (lamFn1 D v : ℚ) := by
  have hv : v = Finset.univ.sum (fun i => (v i) • Pi.single i (1 : ℤ)) := by
    ext k; simp [Finset.sum_apply, Pi.single_apply]
  conv_rhs => rw [hv]
  rw [map_sum, Int.cast_sum]
  simp only [lamRat1, LinearMap.coe_mk, AddHom.coe_mk, intVecToRat]
  refine Finset.sum_congr rfl (fun i _ => ?_)
  rw [LinearMap.map_smul, smul_eq_mul, Int.cast_mul]

private theorem hsat1_all (D ℓ : ℕ) [NeZero ℓ] (w : Fin (rOf1 D) → ZMod ℓ)
    (hw : evalLinearMod ℓ (lamFn1 D) w = 0) :
    w ∈ saturatedReduction (rowSpaceAnnihilator (rowSp1 D)) ℓ := by
  classical
  let i₀ : Fin (rOf1 D) := (eFin1 D).symm (0, 0)
  have hi₀_psi : psiFn1 D (Pi.single i₀ 1) = 1 := by
    simp only [psiFn1, LinearMap.coe_mk, AddHom.coe_mk]
    rw [Finset.sum_eq_single i₀]
    · rw [Pi.single_eq_same, one_zsmul]
      simp [i₀, monomPoly1]
    · intro i _ hne; simp [Pi.single_eq_of_ne hne]
    · intro h; exact (h (Finset.mem_univ _)).elim
  have hi₀_lam : lamFn1 D (Pi.single i₀ 1) = 1 := by
    simp only [lamFn1, LinearMap.coe_mk, AddHom.coe_mk, hi₀_psi, evalMatInv, map_one]
  let lift_raw : Fin (rOf1 D) → ℤ := fun i => (w i).val
  let total : ℤ := lamFn1 D lift_raw
  let v : Fin (rOf1 D) → ℤ := fun i => if i = i₀ then lift_raw i - total else lift_raw i
  have hv_eq : v = lift_raw - total • Pi.single i₀ (1 : ℤ) := by
    ext i; by_cases h : i = i₀ <;> simp [v, h, Pi.single_apply]
  have hv_lam : lamFn1 D v = 0 := by
    rw [hv_eq, map_sub, map_zsmul, hi₀_lam, zsmul_eq_mul, mul_one]
    exact sub_self _
  have htotal_mod : (total : ZMod ℓ) = 0 := by
    have h1 : total = Finset.univ.sum (fun i => lift_raw i * lamFn1 D (Pi.single i 1)) := by
      have hraw : lift_raw = Finset.univ.sum (fun i => (lift_raw i) • Pi.single i (1 : ℤ)) := by
        ext k; simp [Finset.sum_apply, Pi.single_apply]
      dsimp only [total]
      conv_lhs => rw [hraw]
      rw [map_sum]
      refine Finset.sum_congr rfl (fun i _ => by rw [LinearMap.map_smul, smul_eq_mul])
    rw [h1, Int.cast_sum]
    have h2 : Finset.univ.sum (fun i => ((lift_raw i * lamFn1 D (Pi.single i 1) : ℤ) : ZMod ℓ)) =
        evalLinearMod ℓ (lamFn1 D) w := by
      unfold evalLinearMod
      refine Finset.sum_congr rfl (fun i _ => ?_)
      rw [Int.cast_mul, mul_comm]
      simp [lift_raw, Int.cast_natCast, ZMod.natCast_zmod_val]
    rw [h2, hw]
  refine ⟨v, ?_, ?_⟩
  · intro p hp
    unfold rowSp1 at hp
    rw [Submodule.mem_span_singleton] at hp
    obtain ⟨c, rfl⟩ := hp
    simp [hlam1_eq, hv_lam]
  · ext i
    simp only [intVecToZMod, v]
    by_cases hi : i = i₀
    · rw [if_pos hi, Int.cast_sub, htotal_mod, sub_zero]
      simp [lift_raw, Int.cast_natCast, ZMod.natCast_zmod_val]
    · rw [if_neg hi]
      simp [lift_raw, Int.cast_natCast, ZMod.natCast_zmod_val]

private noncomputable def skOf1 (D : ℕ) : StableKernelInput (rOf1 D) where
  lam := lamFn1 D
  rowSpace := rowSp1 D
  numBasis := 1
  pBasis := fun _ => lamFn1 D
  hpBasis_mem := fun _ v hv => by
    have h := hv (lamRat1 D) (Submodule.subset_span rfl)
    rw [hlam1_eq] at h
    exact Int.cast_eq_zero.mp h
  hpBasis_sep := fun v hv => ⟨0, fun h0 => hv (by
    intro p hp
    unfold rowSp1 at hp
    rw [Submodule.mem_span_singleton] at hp
    obtain ⟨c, rfl⟩ := hp
    simp [hlam1_eq, h0])⟩
  dyadicDenomExp := 0
  numGamma := 1
  gammaRow := fun _ v => (lamFn1 D v : ℤ_[2])
  hSpan_dyadic := fun _ v => ⟨fun _ => 1, by simp⟩
  GalIdx := fun _ => PUnit
  galOp := fun _ _ => LinearMap.id
  degE := 1
  hdegE := zero_lt_one
  weight := 0
  B_res := 1
  C_res := 1
  hB_res := zero_lt_one
  hC_res := by norm_num
  hContainer_and_transport := fun ℓSeq ΔSeq hprime _ _ hlam hfail => by
    exfalso
    haveI : NeZero (ℓSeq 0) := ⟨(hprime 0).ne_zero⟩
    exact hfail 0 (fun w hw => hsat1_all D (ℓSeq 0) w (hlam 0 w hw))

/-- Concrete witness for `ResidualEquationsInput 1` on the trivial group `M = {1}` (`Γ_ℓ = ⊥`). -/
private noncomputable def residualWitness : ResidualEquationsInput 1 where
  M_complex := {1}
  M_padic := fun _ => ⊥
  Gamma := fun _ => ⊥
  hGamma_le_M := fun _ _ => le_rfl
  hIntegral_vanishes_on_red := fun ℓ _ D F hF => by
    refine ⟨?_, fun g hg => ?_⟩
    · refine (Finset.sup_mono (fun m hm => ?_)).trans hF.1
      rw [MvPolynomial.mem_support_iff] at hm ⊢
      unfold redMatInvPoly at hm
      rw [MvPolynomial.coeff_map] at hm
      exact fun h0 => hm (by simp [h0])
    · obtain ⟨x, hx, rfl⟩ := hg
      have hx1 : x = 1 := Subgroup.mem_bot.mp hx
      subst hx1
      rw [map_one]
      have h1 : evalMatInv (MvPolynomial.map (Int.castRingHom ℂ) F) 1 1 = 0 := hF.2 1 rfl
      rw [evalMatInv_map_one] at h1
      have hint0 : evalMatInv F 1 1 = 0 := Int.cast_eq_zero (α := ℂ).mp h1
      change evalMatInv (MvPolynomial.map (Int.castRingHom (ZMod ℓ)) F) 1 1 = 0
      rw [evalMatInv_map_one, hint0, map_zero]
  weights := fun _ => {0}
  badFrobFactor := fun _ => 1
  hbadFrobFactor_pos := fun _ => zero_lt_one
  frobCharPoly := fun _ _ => Polynomial.X - 1
  hfrob_coprime := fun _ i j hi hj hne => by
    simp only [Finset.mem_singleton] at hi hj; exact (hne (hi.trans hj.symm)).elim
  frobOp := fun _ _ _ _ => LinearMap.id
  hfrobOp_preserves := fun _ _ _ _ _ hf => hf
  hfrobOp_annihil := fun _ _ _ _ _ _ => by simp
  auxRank := fun D _ => rOf1 D
  auxInput := fun D _ => skOf1 D
  auxMinor := fun _ _ => 1
  hauxMinor_ne := fun _ _ _ => one_ne_zero
  psi := fun D _ => psiFn1 D
  hpsi_lam := fun _ _ _ => rfl
  hpsi_annihilator := fun D j _ v hv => by
    have h0 : lamFn1 D v = 0 := by
      have h := hv (lamRat1 D) (Submodule.subset_span rfl)
      rw [hlam1_eq] at h
      exact Int.cast_eq_zero.mp h
    refine ⟨?_, ?_⟩
    · simp only [psiFn1, LinearMap.coe_mk, AddHom.coe_mk]
      refine (MvPolynomial.totalDegree_finsetSum _ _).trans (Finset.sup_le fun i _ => ?_)
      have hsm : ((v i) • monomPoly1 D (eFin1 D i)).totalDegree ≤ (monomPoly1 D (eFin1 D i)).totalDegree := by
        rw [zsmul_eq_mul]
        calc ((v i : MvPolynomial (MatInvVar 1) ℤ) * monomPoly1 D (eFin1 D i)).totalDegree
            ≤ (v i : MvPolynomial (MatInvVar 1) ℤ).totalDegree + (monomPoly1 D (eFin1 D i)).totalDegree :=
              MvPolynomial.totalDegree_mul _ _
          _ ≤ 0 + (monomPoly1 D (eFin1 D i)).totalDegree := by
              have : (v i : MvPolynomial (MatInvVar 1) ℤ) = MvPolynomial.C (v i) := by simp
              rw [this, MvPolynomial.totalDegree_C]
          _ = _ := zero_add _
      refine hsm.trans ?_
      simp only [monomPoly1]
      split_ifs with hle
      · calc (MvPolynomial.X xVar1 ^ (eFin1 D i).1.1 * MvPolynomial.X yVar1 ^ (eFin1 D i).2.1).totalDegree
            ≤ (MvPolynomial.X (R := ℤ) xVar1 ^ (eFin1 D i).1.1).totalDegree +
                (MvPolynomial.X (R := ℤ) yVar1 ^ (eFin1 D i).2.1).totalDegree := MvPolynomial.totalDegree_mul _ _
          _ ≤ (eFin1 D i).1.1 * (MvPolynomial.X (R := ℤ) xVar1).totalDegree +
                (eFin1 D i).2.1 * (MvPolynomial.X (R := ℤ) yVar1).totalDegree :=
              add_le_add (MvPolynomial.totalDegree_pow _ _) (MvPolynomial.totalDegree_pow _ _)
          _ ≤ (eFin1 D i).1.1 * 1 + (eFin1 D i).2.1 * 1 := by simp [MvPolynomial.totalDegree_X]
          _ ≤ D := by omega
      · simp
    · intro g hg
      rw [Set.mem_singleton_iff] at hg
      subst hg
      change evalMatInv (MvPolynomial.map (Int.castRingHom ℂ) (psiFn1 D v)) 1 1 = 0
      rw [evalMatInv_map_one]
      have h0' : evalMatInv (psiFn1 D v) 1 1 = 0 := h0
      rw [h0', map_zero]
  blockId := fun _ => 0
  hOffBlock_vanish := fun _ _ h => (h rfl).elim
  hpsi_deg := fun D _ _ i => by
    have hpsi_s : psiFn1 D (Pi.single i 1) = monomPoly1 D (eFin1 D i) := by
      simp only [psiFn1, LinearMap.coe_mk, AddHom.coe_mk]
      rw [Finset.sum_eq_single i]
      · simp
      · intro k _ hne; simp [Pi.single_eq_of_ne hne]
      · intro h; exact (h (Finset.mem_univ _)).elim
    rw [hpsi_s]
    simp only [monomPoly1]
    split_ifs with hle
    · calc (MvPolynomial.X xVar1 ^ (eFin1 D i).1.1 * MvPolynomial.X yVar1 ^ (eFin1 D i).2.1).totalDegree
          ≤ (MvPolynomial.X (R := ℤ) xVar1 ^ (eFin1 D i).1.1).totalDegree +
              (MvPolynomial.X (R := ℤ) yVar1 ^ (eFin1 D i).2.1).totalDegree := MvPolynomial.totalDegree_mul _ _
        _ ≤ (eFin1 D i).1.1 * (MvPolynomial.X (R := ℤ) xVar1).totalDegree +
              (eFin1 D i).2.1 * (MvPolynomial.X (R := ℤ) yVar1).totalDegree :=
            add_le_add (MvPolynomial.totalDegree_pow _ _) (MvPolynomial.totalDegree_pow _ _)
        _ ≤ (eFin1 D i).1.1 * 1 + (eFin1 D i).2.1 * 1 := by simp [MvPolynomial.totalDegree_X]
        _ ≤ D := by omega
    · simp
  hpsi_mod_surj := fun D _ _ ℓ _ _ _ _ f hf _ => by
    classical
    have hf_deg : f.totalDegree ≤ D := hf.1
    let mOf (a b : ℕ) : MatInvVar 1 →₀ ℕ := Finsupp.single xVar1 a + Finsupp.single yVar1 b
    let w : Fin (rOf1 D) → ZMod ℓ := fun i =>
      let p := eFin1 D i
      if p.1.1 + p.2.1 ≤ D then f.coeff (mOf p.1.1 p.2.1) else 0
    refine ⟨0, w, by simp, by simp [IsOffBlockPoly], ?_⟩
    rw [map_zero, zero_add]
    symm
    have hterm : ∀ i : Fin (rOf1 D),
        MvPolynomial.C (w i) * redMatInvPoly ℓ (psiFn1 D (Pi.single i 1)) =
          if (eFin1 D i).1.1 + (eFin1 D i).2.1 ≤ D then
            MvPolynomial.monomial (mOf (eFin1 D i).1.1 (eFin1 D i).2.1)
              (f.coeff (mOf (eFin1 D i).1.1 (eFin1 D i).2.1))
          else 0 := by
      intro i
      have hpsi_s : psiFn1 D (Pi.single i 1) = monomPoly1 D (eFin1 D i) := by
        simp only [psiFn1, LinearMap.coe_mk, AddHom.coe_mk]
        rw [Finset.sum_eq_single i]
        · simp
        · intro k _ hne; simp [Pi.single_eq_of_ne hne]
        · intro h; exact (h (Finset.mem_univ _)).elim
      rw [hpsi_s]
      simp only [w, monomPoly1]
      split_ifs with hle
      · simp only [redMatInvPoly, map_mul, map_pow, MvPolynomial.map_X]
        rw [MvPolynomial.X_pow_eq_monomial, MvPolynomial.X_pow_eq_monomial,
            MvPolynomial.monomial_mul_monomial, MvPolynomial.C_mul_monomial, mul_one, mul_one]
      · simp
    simp_rw [hterm]
    ext m
    rw [MvPolynomial.coeff_sum]
    have hvar_eq : ∀ v : MatInvVar 1, v = xVar1 ∨ v = yVar1 := by
      rintro (⟨a, b⟩ | ⟨a, b⟩)
      · left; exact congrArg Sum.inl (Prod.ext (Subsingleton.elim _ _) (Subsingleton.elim _ _))
      · right; exact congrArg Sum.inr (Prod.ext (Subsingleton.elim _ _) (Subsingleton.elim _ _))
    have hm_eq : m = mOf (m xVar1) (m yVar1) := by
      ext v
      rcases hvar_eq v with rfl | rfl <;>
        simp [mOf, xVar1, yVar1, Finsupp.single_apply]
    by_cases hdeg : m xVar1 + m yVar1 ≤ D
    · let i_m : Fin (rOf1 D) := (eFin1 D).symm (⟨m xVar1, by omega⟩, ⟨m yVar1, by omega⟩)
      rw [Finset.sum_eq_single i_m]
      · have he : eFin1 D i_m = (⟨m xVar1, by omega⟩, ⟨m yVar1, by omega⟩) := (eFin1 D).apply_symm_apply _
        rw [he, if_pos hdeg, MvPolynomial.coeff_monomial, if_pos hm_eq.symm]
        rw [← hm_eq]
      · intro i _ hne
        split_ifs with hle
        · rw [MvPolynomial.coeff_monomial, if_neg]
          intro heq
          apply hne
          apply (eFin1 D).injective
          rw [(eFin1 D).apply_symm_apply]
          have hx : (mOf (eFin1 D i).1.1 (eFin1 D i).2.1) xVar1 = m xVar1 :=
            congrFun (congrArg DFunLike.coe heq) xVar1
          have hy : (mOf (eFin1 D i).1.1 (eFin1 D i).2.1) yVar1 = m yVar1 :=
            congrFun (congrArg DFunLike.coe heq) yVar1
          simp [mOf, xVar1, yVar1] at hx hy
          exact Prod.ext (Fin.ext hx) (Fin.ext hy)
        · simp
      · intro h; exact (h (Finset.mem_univ _)).elim
    · have hfc0 : f.coeff m = 0 := by
        by_contra hne
        have hm_mem : m ∈ f.support := MvPolynomial.mem_support_iff.mpr hne
        have hle_tot : m.sum (fun _ k => k) ≤ D :=
          (MvPolynomial.le_totalDegree hm_mem).trans hf_deg
        have hsum_m : m.sum (fun _ k => k) = m xVar1 + m yVar1 := by
          have hsub : m.support ⊆ {xVar1, yVar1} := fun v _ => by
            rcases hvar_eq v with rfl | rfl <;> simp
          rw [Finsupp.sum, Finset.sum_subset hsub (fun v _ hv => Finsupp.notMem_support_iff.mp hv)]
          rw [Finset.sum_pair (by simp [xVar1, yVar1])]
        omega
      rw [hfc0]
      refine Finset.sum_eq_zero (fun i _ => ?_)
      split_ifs with hle
      · rw [MvPolynomial.coeff_monomial, if_neg]
        intro heq
        have hx : (mOf (eFin1 D i).1.1 (eFin1 D i).2.1) xVar1 = m xVar1 :=
          congrFun (congrArg DFunLike.coe heq) xVar1
        have hy : (mOf (eFin1 D i).1.1 (eFin1 D i).2.1) yVar1 = m yVar1 :=
          congrFun (congrArg DFunLike.coe heq) yVar1
        simp [mOf, xVar1, yVar1] at hx hy
        dsimp only [xVar1, yVar1] at hdeg
        omega
      · simp
  hpsi_equivariant := fun _ _ _ _ _ _ => ⟨1, 1, Subgroup.one_mem _, fun _ _ => by simp [skOf1]⟩

private noncomputable def torusWitness :
    TorusQuotientInput 1 residualWitness.M_padic residualWitness.Gamma where
  dimT := 0
  S_padic := fun _ => ⊥
  hS_le_M := fun _ _ => le_rfl
  T_padic := fun _ => PUnit
  instGroupT := fun _ => inferInstance
  quotHom := fun _ => 1
  hquotHom_ker := fun ℓ _ => by
    ext x
    simp only [MonoidHom.mem_ker, MonoidHom.one_apply, Subgroup.mem_subgroupOf, Subgroup.mem_bot,
      true_iff]
    exact Subgroup.mem_bot.mp x.2
  b_split := 1
  hb_split := zero_lt_one
  L_T := 0
  C_CM := 1
  hC_CM := zero_lt_one
  hTorus_good := fun _ _ _ _ =>
    ⟨PUnit, inferInstance, ⊤, 1, PUnit, inferInstance, inferInstance, 1,
      inferInstance, by simp, fun x _ => ⟨1, Subgroup.one_mem _, rfl⟩,
      fun _ => ⟨PUnit.unit, rfl⟩,
      fun _ _ => ⟨PUnit.unit, rfl⟩, fun _ _ => ⟨PUnit.unit, ⟨PUnit.unit, rfl⟩, rfl⟩,
      by simp⟩
  hTorus_bad := fun _ _ _ => Subgroup.finiteIndex_of_finite_quotient

private noncomputable def semisimpleWitness :
    SemisimpleReductionInput 1 residualWitness.M_complex residualWitness.M_padic
      torusWitness.S_padic residualWitness.Gamma where
  dimS := 0
  L_S := 0
  C_S := 1
  hC_S := zero_lt_one
  D_ss := 0
  hComm_in_S := fun _ _ _ g h hg hh => by
    have hg1 : g = 1 := Subgroup.mem_bot.mp hg
    have hh1 : h = 1 := Subgroup.mem_bot.mp hh
    subst hg1; subst hh1; simp [torusWitness]
  hNoether_card := fun ℓ _ _ => by
    have hsub : reducedImage (torusWitness.S_padic ℓ) = ⊥ := by
      simp [reducedImage, torusWitness]
    rw [hsub]
    simp
  hLie_and_filtration := fun _ _ _ _ _ =>
    ⟨⊥, finrank_bot _ _, fun _ h => (not_lt_bot h).elim,
      fun _ _ hx => ⟨Subgroup.mem_bot.mpr (Subgroup.mem_bot.mp hx.2), hx.2⟩,
      fun h => (Nat.lt_irrefl 0 h).elim⟩
  hExceptional_semisimple := fun ℓ _ _ => by
    have hbot : (residualWitness.Gamma ℓ ⊓ torusWitness.S_padic ℓ).subgroupOf (torusWitness.S_padic ℓ) = ⊤ := by
      ext x
      simp only [Subgroup.mem_subgroupOf, Subgroup.mem_inf, Subgroup.mem_top, iff_true]
      exact ⟨Subgroup.mem_bot.mpr (Subgroup.mem_bot.mp x.2), x.2⟩
    rw [hbot]; infer_instance

private noncomputable def fgWitness : FinitelyGeneratedSpecializationInput 1 where
  specialRes := residualWitness
  GammaGeneric := residualWitness.Gamma
  hSpecial_le_Generic := fun _ _ => le_rfl
  hGeneric_le_M := residualWitness.hGamma_le_M
  hGeneric_integral_vanish := residualWitness.hIntegral_vanishes_on_red

private noncomputable def semisimpleAlgWitness :
    SemisimpleAlgebraInput 1 fgWitness.specialRes.M_complex fgWitness.GammaGeneric where
  algRank := 1
  basis := fun _ => 1
  structConst := fun _ _ _ => 1
  hbasis_mul := fun _ _ => by simp
  oneCoeff := fun _ => 1
  hbasis_one := by simp
  hTraceGram_det_ne_zero := by
    change Matrix.det (Matrix.of (fun _ _ : Fin 1 => Finset.univ.sum (fun _ : Fin 1 =>
      Finset.univ.sum (fun _ : Fin 1 => (1 : ℤ) * 1)))) ≠ 0
    rw [Matrix.det_fin_one]
    simp
  L_alg := 0
  hBasis_linIndep := fun ℓ _ _ => by
    rw [Fintype.linearIndependent_iff]
    intro g hg i
    have h00 := congrFun (congrFun hg 0) 0
    have hi : i = 0 := Subsingleton.elim i 0
    subst hi
    simpa [Matrix.map_apply, Matrix.one_apply] using h00
  hH_subset_red := fun ℓ _ _ g hg => by
    obtain ⟨x, hx, rfl⟩ := hg
    have hx1 : x = 1 := Subgroup.mem_bot.mp hx
    subst hx1
    rw [map_one]
    exact Submodule.subset_span ⟨0, by ext a b; simp [Matrix.map_apply, Matrix.one_apply]⟩
  hSmith_linear_relation := fun ℓ _ _ C F hF_int hF_red _ => by
    have h1 := fgWitness.hGeneric_integral_vanish ℓ 1 F hF_int
    have hvan := h1.2 1 (Subgroup.one_mem _)
    rw [hF_red] at hvan
    have hinv1 : (1 : Matrix.GeneralLinearGroup (Fin 1) (ZMod ℓ)).inv = 1 := rfl
    simp only [evalGL, evalMatInv, linearMatrixPoly, Units.val_one, hinv1, map_sum, map_mul,
      MvPolynomial.eval_C, MvPolynomial.eval_X] at hvan
    simpa [Matrix.one_apply] using hvan

/-- Concrete **NONZERO** finite-invariant witness (`BrGeom = ZMod 2`, fixed element `1 ≠ 0`)
for `GeometricBrauerInput 1`, directly verifying compatibility with nonzero finite Brauer
invariants (resolving the `ZMod 2` at `ℓ = 3` counterexample). -/
private noncomputable def geomBrauerWitness :
    GeometricBrauerInput 1 fgWitness.specialRes.M_complex fgWitness.GammaGeneric where
  BrGeom := ZMod 2
  instAddCommGroup := inferInstance
  GalK := PUnit
  instGroupGalK := inferInstance
  instDistribMulActionK :=
    { smul := fun _ b => b
      one_smul := fun _ => rfl
      mul_smul := fun _ _ _ => rfl
      smul_zero := fun _ => rfl
      smul_add := fun _ _ _ => rfl }
  GalK' := PUnit
  instGroupGalK' := inferInstance
  instDistribMulActionK' :=
    { smul := fun _ b => b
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
  hFinite_torsion := fun _ _ _ _ => inferInstance
  transcRank := 0
  D_Br := 0
  L_Br := 3
  actPoly := fun i => Fin.elim0 i
  hactPoly_deg := fun i => Fin.elim0 i
  evalPt := fun k => Fin.elim0 k
  rowIdx := fun k => Fin.elim0 k
  hevalPt_vanish := fun k => Fin.elim0 k
  hinvTestMat_det_ne := by
    erw [Matrix.det_isEmpty]
    exact one_ne_zero
  hKummer_inject := fun ℓ hfact hℓ3 => by
    refine ⟨fun _ => Fin.elim0, ?_, fun _ i => Fin.elim0 i⟩
    intro ⟨b₁, hb₁, _⟩ ⟨b₂, hb₂, _⟩ _
    have hodd : ℓ % 2 = 1 := by
      have hne2 : ℓ ≠ 2 := by omega
      rcases hfact.out.eq_two_or_odd with h2 | hodd
      · exact (hne2 h2).elim
      · exact hodd
    have hkill0 : ∀ b : ZMod 2, ℓ • b = 0 → b = 0 := by
      intro b hb
      rw [nsmul_eq_mul] at hb
      have hℓ1 : (ℓ : ZMod 2) = 1 := by
        rw [← Nat.mod_add_div ℓ 2, hodd]
        push_cast
        have h2 : (2 : ZMod 2) = 0 := rfl
        simp [h2]
      rwa [hℓ1, one_mul] at hb
    exact Subtype.ext ((hkill0 b₁ hb₁).trans (hkill0 b₂ hb₂).symm)
  hNo_tate_inv := fun ℓ hℓp ⟨c, hc1, htor, _, hstep⟩ => by
    rcases hℓp.eq_two_or_odd with rfl | hodd
    · have hc1_eq : c 1 = 2 • c 2 := (hstep 1 le_rfl).symm
      rw [hc1_eq, nsmul_eq_mul] at hc1
      have h2 : (2 : ZMod 2) = 0 := rfl
      simp [h2] at hc1
    · have h1 := htor 1 le_rfl
      rw [pow_one, nsmul_eq_mul] at h1
      have hℓ1 : (ℓ : ZMod 2) = 1 := by
        rw [← Nat.mod_add_div ℓ 2, hodd]
        push_cast
        have h2 : (2 : ZMod 2) = 0 := rfl
        simp [h2]
      rw [hℓ1, one_mul] at h1
      exact hc1 h1

private def arithBrauerWitness : ArithmeticBrauerInput where
  BrX := PUnit
  instAddCommGroupX := inferInstance
  BrY := PUnit
  instAddCommGroupY := inferInstance
  Sha := PUnit
  instAddCommGroupSha := inferInstance
  BrGeomInvY := PUnit
  instAddCommGroupGeomY := inferInstance
  pullback := 0
  alterationDeg := 1
  halterationDeg_pos := zero_lt_one
  hKer_killed_by_deg := fun _ _ => rfl
  hQin_prop_2_2 := fun _ _ => inferInstance
  qinBeta := 0
  hQin_exact_subquotient :=
    ⟨⊥, ⊤, PUnit, inferInstance, 0, 0, bot_le, fun _ _ => rfl, inferInstance,
      ⟨{PUnit.unit}, fun _ _ => ⟨PUnit.unit, Finset.mem_singleton_self _, trivial⟩⟩,
      fun _ => ⟨PUnit.unit, rfl⟩, fun _ _ _ => rfl⟩
  hSha_finite := inferInstance

/-- **Non-vacuity witnesses** (full constructive proof including `ZMod 2` nonzero invariant). -/
theorem nonvacuity_witnesses_proof :
    (∃ (_ : GaussFieldSpecializationInput 1 3 0), True) ∧
    (∃ (_ : MarkedTorsorRadiusInput 1 3 3 1 1 ⊥), True) ∧
    Nonempty BusemannCloudInput ∧
    Nonempty MixedPadInput ∧
    Nonempty WireOrderSystem ∧
    Nonempty MixedTransportInput ∧
    Nonempty (StableKernelInput 1) ∧
    Nonempty (ResidualEquationsInput 1) ∧
    (∃ (res : ResidualEquationsInput 1)
       (tor : TorusQuotientInput 1 res.M_padic res.Gamma)
       (_ : SemisimpleReductionInput 1 res.M_complex res.M_padic tor.S_padic res.Gamma),
       True) ∧
    (∃ (fg : FinitelyGeneratedSpecializationInput 1)
       (_ : SemisimpleAlgebraInput 1 fg.specialRes.M_complex fg.GammaGeneric)
       (br : GeometricBrauerInput 1 fg.specialRes.M_complex fg.GammaGeneric),
       letI := br.instAddCommGroup
       letI := br.instGroupGalK
       letI := br.instDistribMulActionK
       ∃ b : br.BrGeom, b ≠ 0 ∧ ∀ g : br.GalK, g • b = b) ∧
    Nonempty ArithmeticBrauerInput :=
  ⟨⟨gaussWitness, trivial⟩,
   ⟨markedRadiusWitness, trivial⟩,
   ⟨busemannWitness⟩,
   ⟨mixedPadWitness⟩,
   ⟨wireOrderWitness⟩,
   ⟨mixedTransportWitness⟩,
   ⟨stableKernelWitness 1⟩,
   ⟨residualWitness⟩,
   ⟨residualWitness, torusWitness, semisimpleWitness, trivial⟩,
   ⟨fgWitness, semisimpleAlgWitness, geomBrauerWitness,
     show ∃ b : ZMod 2, b ≠ 0 ∧ ∀ g : PUnit,
       @HSMul.hSMul PUnit (ZMod 2) (ZMod 2)
         (@instHSMul PUnit (ZMod 2) geomBrauerWitness.instDistribMulActionK.toSMul) g b = b from
       ⟨(1 : ZMod 2), one_ne_zero, fun _ => rfl⟩⟩,
   ⟨arithBrauerWitness⟩⟩

end IntegralMTBrauer.Proofs
