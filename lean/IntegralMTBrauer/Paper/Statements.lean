-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import IntegralMTBrauer.Defs.GroupTheory
public import IntegralMTBrauer.Defs.RadiusAndDifferent
public import IntegralMTBrauer.Defs.InitialDisks
public import IntegralMTBrauer.Defs.PolySpec
public import IntegralMTBrauer.Defs.MixedTransport
public import IntegralMTBrauer.Defs.ResidualEquations
public import IntegralMTBrauer.Defs.IntegralMTAndBrauer
public import IntegralMTBrauer.Defs.C97Interfaces
public import IntegralMTBrauer.Defs.CommonFieldAndModel
public import IntegralMTBrauer.Defs.ArithmeticSteinBase
import IntegralMTBrauer.Proofs.P1_RadiusAndMixed
import IntegralMTBrauer.Proofs.P2_TameAction
import IntegralMTBrauer.C97.C97_ApplicationWiring
import IntegralMTBrauer.C97.C97_InitialDisksAndHeights
import IntegralMTBrauer.C97.C97_Lemma31PolySpecialization
import IntegralMTBrauer.C97.C97_GaussNormAndSheetSpec
import IntegralMTBrauer.C97.C97_CommonFieldAndModelBridge
import IntegralMTBrauer.C97.C97_SimultaneousSpecializationBridge
import IntegralMTBrauer.C97.C97_ArithmeticSteinBaseBridge
import IntegralMTBrauer.C97.C97_WholeWordRankBridge
import IntegralMTBrauer.C97.C97_MixedExtensionCore
import IntegralMTBrauer.C97.C97_MixedPadBridge
import IntegralMTBrauer.C97.C97_Nonvacuity

@[expose] public section

namespace IntegralMTBrauer

open AlgebraicGeometry

/-! ## Paper Statements (A0 Promoted C97 Interfaces): Main Theorems, Propositions, Lemmas, and Witnesses -/

/-- **Lemma 3.1** (Different bound over the Gauss field via localized étale-sheet specialization,
Mathlib `Polynomial.gaussNorm`, Hensel sheet lift, two-lift shifted-Eisenstein perturbation, and
complete Galois-invariant `AdjoinRoot` valuation extension; `n ≥ 1`, `p > max(2, n)`):
Takes a single fixed-`K₀` localized étale-sheet input `GaussFieldRationalSpecInput n p D`
(`denomPoly` with `Polynomial.gaussNorm = 1`, uniform sheet-ring precision modulo `H`, scaled
residue minima, Hensel étale sheet `H(t, u) = 0`, and Galois-restricted shared upper-break +
Abrashkin Theorem 4.5 for `1 ≤ s < p` with no mention of `D`), proves exponent dividing `p`,
nilpotency class `≤ n - 1`, `D ≤ 1 + (n - 1) / (p - 1)`, AND for every `e₀ > 0` constructs an
integral Hensel lift `(t_z, u_z)` (`z : Fin 2`, close to `u_ref`, unit denominator `v(denom(t_z)) = 0`)
such that `P := P_sheet.map (evalSheetHom t_z u_z)` is irreducible shifted-Eisenstein and satisfies
`wildGroup ≃* (AdjoinRoot P ≃ₐ[K e₀] AdjoinRoot P)`. -/
theorem lem_3_1_gauss_different_bound
    {n p : ℕ} [Fact p.Prime] (hn : 1 ≤ n) (hp : max 2 n < p)
    (D : ℝ) (inp : GaussFieldRationalSpecInput n p D) :
    letI := inp.instFieldK₀
    (∀ g : inp.wildGroup, g ^ p = 1) ∧
    inp.wildGroup.lowerCentralSeries (n - 1) = ⊥ ∧
    D ≤ 1 + ((n : ℝ) - 1) / ((p : ℝ) - 1) ∧
    (∀ e₀ : ℕ, 0 < e₀ →
      letI := inp.instFieldK e₀
      letI := inp.instAlgK₀ e₀
      ∃ (z : Fin 2) (u_z : inp.K e₀),
        let t_z : inp.K e₀ := algebraMap inp.K₀ (inp.K e₀) inp.t_ref + (z.1 : inp.K e₀) * inp.pi e₀
        (inp.val_K e₀).IsIntegral u_z ∧
        (u_z ≠ algebraMap inp.K₀ (inp.K e₀) inp.u_ref →
          1 / (inp.specIndex e₀ : ℝ) ≤ (inp.val_K e₀).v (u_z - algebraMap inp.K₀ (inp.K e₀) inp.u_ref)) ∧
        evalBivar inp.H t_z u_z = 0 ∧
        ∃ (hden : Polynomial.eval₂ (algebraMap inp.K₀ (inp.K e₀)) t_z inp.denomPoly ≠ 0),
          (inp.val_K e₀).v (Polynomial.eval₂ (algebraMap inp.K₀ (inp.K e₀)) t_z inp.denomPoly) = 0 ∧
          let P : Polynomial (inp.K e₀) := inp.P_sheet.map (evalSheetHom inp.denomPoly t_z u_z hden)
          ∃ (hP_irred : Irreducible P),
            letI : Fact (Irreducible P) := ⟨hP_irred⟩
            IsEisensteinShifted (inp.val_K e₀) P (algebraMap inp.K₀ (inp.K e₀) inp.c₀)
              (Nat.card inp.wildGroup) (inp.specIndex e₀ : ℝ) ∧
            Nonempty (inp.wildGroup ≃* (AdjoinRoot P ≃ₐ[inp.K e₀] AdjoinRoot P))) :=
  lem_3_1_of_rational_spec hn hp D inp

/-- **Lemma 8.1** (version 2; prime-to-`p` normalizer automorphism bound on `p`-subgroups of `GL_n(F_ℓ)`):
Unconditional pure-Mathlib result (zero external inputs). -/
theorem lem_8_1_tame_action
    {n p ℓ : ℕ} [Fact p.Prime] [Fact ℓ.Prime] (hpℓ : p ≠ ℓ)
    (P : Subgroup (Matrix.GeneralLinearGroup (Fin n) (ZMod ℓ)))
    (hP : IsPGroup p P) :
    primeToPPart p (Nat.card (normalizerAutImage P)) ≤ tameBound n :=
  lem_3_3_tame_action_proof hpℓ P hP

/-- **Proposition 3.2** (Uniform marking radius at a puncture, Section 3.2 initial disks,
absolute weights, Weil logarithmic height bound, Puiseux power-substitution radius `w = t^{m₀}`,
full-fiber weighted radius-loss sum, common-chart minimum, and data-field extension invariance,
chaining `GaussFieldRationalSpecInput` via `lem_3_1_of_rational_spec` directly at `p = ℓ` on cofinal cuts,
retaining both trivial and nontrivial wild-group branches, grouping the original AA local-marking
and prime-sum pair as `.1`, and using Mathlib's actual `NumberField.FinitePlace`,
`NumberField.InfinitePlace`, and `NumberField.absLogHeight₁` for `v1` lines 672--712 (with the
combined all-places height bound strengthening `v1` lines 683--687; complex covering theory at
infinity remains outside Lean). -/
theorem prop_3_2_marked_radius
    {n ℓ : ℕ} [Fact ℓ.Prime] (hn : 1 ≤ n) (hℓ : max 2 n < ℓ)
    (G : Subgroup (Matrix.GeneralLinearGroup (Fin n) (ZMod ℓ))) :
    ((∀ (p : ℕ) [Fact p.Prime] (a : ℝ) (e : ℕ)
        (inp : MarkedTorsorRadiusInputC97 n ℓ p a e G),
      inp.MarkingExtends (a * (p : ℝ) ^ (-(radiusLossExponent n ℓ p (Nat.card G))))) ∧
     (∀ (S : Finset ℕ) (m₀ : ℝ),
      0 ≤ m₀ → (∀ p ∈ S, Nat.Prime p) → ℓ ∈ S →
      m₀ * (S.sum (fun p => radiusLossExponent n ℓ p (Nat.card G) * Real.log (p : ℝ))) ≤
        m₀ * (((2 * n + 2 + 2 * tameBound n * n ^ 2 : ℕ) : ℝ) * Real.log (ℓ : ℝ)))) ∧
    ((∀ (F : Type) [Field F] [NumberField F]
        (D : Finset F), (∀ d ∈ D, d ≠ 0) →
      (∀ v : NumberField.FinitePlace F,
        (placePrime v).Prime ∧
        paperAbsVal v (placePrime v : F) = ((placePrime v : ℝ))⁻¹ ∧
        0 < initialDiskRadius D v ∧
        initialDiskRadius D v ≤ 1 ∧
        ∀ d ∈ D, initialDiskRadius D v ≤ paperAbsVal v d) ∧
      (∀ p : ℕ, p.Prime →
        (∑ᶠ v : NumberField.FinitePlace F,
          if placePrime v = p then placeWeight v else 0) = 1) ∧
      { v : NumberField.FinitePlace F | initialDiskRadius D v ≠ 1 }.Finite ∧
      (∑ᶠ v : NumberField.FinitePlace F,
        placeWeight v * Real.log (initialDiskRadius D v)⁻¹) ≤
        ∑ d ∈ D, NumberField.absLogHeight₁ d⁻¹ ∧
      ((∑ v : NumberField.InfinitePlace F, archPlaceWeight v) = 1 ∧
       (∀ v : NumberField.InfinitePlace F,
         0 < archInitialDiskRadius D v ∧
         archInitialDiskRadius D v ≤ 1 ∧
         ∀ d ∈ D, archInitialDiskRadius D v ≤ v d) ∧
       (∑ v : NumberField.InfinitePlace F,
         archPlaceWeight v * Real.log (archInitialDiskRadius D v)⁻¹) +
         (∑ᶠ v : NumberField.FinitePlace F,
           placeWeight v * Real.log (initialDiskRadius D v)⁻¹) ≤
         ∑ d ∈ D, NumberField.absLogHeight₁ d⁻¹) ∧
      (∀ (m₀ : ℕ), 0 < m₀ →
        ∀ (v : NumberField.FinitePlace F) (p : ℕ) [Fact p.Prime],
          p = placePrime v →
          ∀ (e : ℕ)
            (inp : MarkedTorsorRadiusInputC97 n ℓ p
              ((initialDiskRadius D v) ^ ((1 : ℝ) / (m₀ : ℝ))) e G),
          let r_t := (initialDiskRadius D v) ^ ((1 : ℝ) / (m₀ : ℝ)) *
            ((p : ℝ) ^ (-(radiusLossExponent n ℓ p (Nat.card G))))
          inp.MarkingExtends r_t ∧
            r_t ^ m₀ = puiseuxRadius n ℓ (Nat.card G) m₀ D v) ∧
      (∀ (m₀ : ℕ) (S : Finset ℕ),
        (∀ p ∈ S, p.Prime) → ℓ ∈ S → (∀ p : ℕ, p.Prime → p ∣ Nat.card G → p ∈ S) →
        (∑ᶠ v : NumberField.FinitePlace F,
          placeWeight v * Real.log (initialDiskRadius D v /
            puiseuxRadius n ℓ (Nat.card G) m₀ D v)) =
          (m₀ : ℝ) * (S.sum fun p => radiusLossExponent n ℓ p (Nat.card G) * Real.log (p : ℝ)) ∧
        (∑ᶠ v : NumberField.FinitePlace F,
          placeWeight v * Real.log (initialDiskRadius D v /
            puiseuxRadius n ℓ (Nat.card G) m₀ D v)) ≤
          (m₀ : ℝ) * (((2 * n + 2 + 2 * tameBound n * n ^ 2 : ℕ) : ℝ) * Real.log (ℓ : ℝ))) ∧
      (∀ (L : Type) [Field L] [NumberField L] [Algebra F L] [DecidableEq L] (m₀ : ℕ),
        (∑ᶠ w : NumberField.FinitePlace L,
          placeWeight w * Real.log (initialDiskRadius (D.image (algebraMap F L)) w)⁻¹) =
          (∑ᶠ v : NumberField.FinitePlace F,
            placeWeight v * Real.log (initialDiskRadius D v)⁻¹) ∧
        (∑ᶠ w : NumberField.FinitePlace L,
          placeWeight w * Real.log (initialDiskRadius (D.image (algebraMap F L)) w /
            puiseuxRadius n ℓ (Nat.card G) m₀ (D.image (algebraMap F L)) w)) =
          (∑ᶠ v : NumberField.FinitePlace F,
            placeWeight v * Real.log (initialDiskRadius D v /
              puiseuxRadius n ℓ (Nat.card G) m₀ D v)) ∧
        (∑ w : NumberField.InfinitePlace L,
          archPlaceWeight w * Real.log (archInitialDiskRadius (D.image (algebraMap F L)) w)⁻¹) =
          (∑ v : NumberField.InfinitePlace F,
            archPlaceWeight v * Real.log (archInitialDiskRadius D v)⁻¹))) ∧
     (∀ (F : Type) [Field F] [NumberField F] (ι : Type) [Fintype ι] [Nonempty ι]
        (D : ι → Finset F), (∀ c, ∀ d ∈ D c, d ≠ 0) →
        ∀ (m₀ : ι → ℕ)
          (G_c : ι → Subgroup (Matrix.GeneralLinearGroup (Fin n) (ZMod ℓ))),
      let a_common : NumberField.FinitePlace F → ℝ := fun v =>
        Finset.univ.inf' Finset.univ_nonempty (fun c => initialDiskRadius (D c) v)
      let R_common : NumberField.FinitePlace F → ℝ := fun v =>
        Finset.univ.inf' Finset.univ_nonempty
          (fun c => puiseuxRadius n ℓ (Nat.card (G_c c)) (m₀ c) (D c) v)
      (∑ᶠ v : NumberField.FinitePlace F, placeWeight v * Real.log (a_common v / R_common v)) ≤
        ∑ c : ι, ∑ᶠ v : NumberField.FinitePlace F,
          placeWeight v * Real.log
            (initialDiskRadius (D c) v / puiseuxRadius n ℓ (Nat.card (G_c c)) (m₀ c) (D c) v))) :=
  let hbase := prop_3_2_from_ultrametric_gauss hn hℓ G
  ⟨hbase,
   ⟨fun F _ _ D hD =>
      ⟨fun v => ⟨placePrime_prime v, paperAbsVal_placePrime v,
          initialDiskRadius_pos hD v, initialDiskRadius_le_one D v,
          fun d hd => initialDiskRadius_le_paperAbsVal hd v⟩,
       fun p hp => sum_placeWeight_over_prime (F := F) hp,
       initialDiskRadius_ne_one_finite hD,
       sum_initial_disk_log_inv_le_absLogHeight hD,
       ⟨sum_archPlaceWeight (F := F),
        fun v => ⟨archInitialDiskRadius_pos hD v, archInitialDiskRadius_le_one D v,
          fun d hd => archInitialDiskRadius_le_apply hd v⟩,
        sum_all_places_initial_disk_log_inv_le_absLogHeight hD⟩,
       fun m₀ hm₀ v p _ hp e inp => by
         subst hp
         exact puiseux_t_marking_of_prop_3_2 hm₀ G hD v e inp hbase.1,
       fun m₀ S hSp hℓS hGd =>
         sum_placeWeight_puiseux_loss_eq_and_le hn hℓ G hD S hSp hℓS hGd,
       fun L _ _ _ _ m₀ =>
         let hext := extension_invariance_initial_and_puiseux (K := F) (L := L) hD
         ⟨hext.1, hext.2, extension_invariance_archimedean (K := F) (L := L) D⟩⟩,
    fun F _ _ ι _ _ D hD m₀ G_c =>
      sum_placeWeight_common_chart_loss_le (F := F) D hD m₀ G_c⟩⟩

/-- **Lemma 9.1** (version 2; refinement inequality on mixed alphabets, whole-word controlled-translation
permutation rank control with factorized predictor `predFromP ∘ P`, conditional-entropy reading
bound, and single-letter-error obstruction). -/
theorem lem_9_1_mixed_refine :
    (∀ inp : WholeWordFactorizedBusemannInput,
      inp.dist ^ 2 ≤ inp.t ^ 2 * (inp.L_P - inp.L_Q) ∧
      (∀ k : ℕ,
        let _ := inp.instDecW k; let _ := inp.instDecU k; let _ := inp.instAddU k
        let _ := inp.instFinW k; let _ := inp.instFinU k
        ((controlledTransMatrix ℚ (inp.QSeq k) -
          controlledTransMatrix ℚ (fun w => inp.predFromP k (inp.PSeq k w))).rank : ℝ) /
          (Fintype.card (inp.WSeq k × inp.USeq k) : ℝ) ≤
          ((inp.ESeq k).card : ℝ) / (Fintype.card (inp.WSeq k) : ℝ)) ∧
      Filter.Tendsto
        (fun k =>
          let _ := inp.instDecW k; let _ := inp.instDecU k; let _ := inp.instAddU k
          let _ := inp.instFinW k; let _ := inp.instFinU k
          ((controlledTransMatrix ℚ (inp.QSeq k) -
            controlledTransMatrix ℚ (fun w => inp.predFromP k (inp.PSeq k w))).rank : ℝ) /
            (Fintype.card (inp.WSeq k × inp.USeq k) : ℝ))
        Filter.atTop (nhds 0) ∧
      (∀ k : ℕ,
        let _ := inp.instDecW k; let _ := inp.instDecU k; let _ := inp.instAddU k
        let _ := inp.instFinW k; let _ := inp.instFinU k
        ((controlledTransMatrix ℚ (inp.QSeq k) *
          controlledTransMatrix ℚ (fun w => -inp.predFromP k (inp.PSeq k w)) - 1).rank : ℝ) /
          (Fintype.card (inp.WSeq k × inp.USeq k) : ℝ) ≤
          ((inp.ESeq k).card : ℝ) / (Fintype.card (inp.WSeq k) : ℝ)) ∧
      Filter.Tendsto
        (fun k =>
          let _ := inp.instDecW k; let _ := inp.instDecU k; let _ := inp.instAddU k
          let _ := inp.instFinW k; let _ := inp.instFinU k
          ((controlledTransMatrix ℚ (inp.QSeq k) *
            controlledTransMatrix ℚ (fun w => -inp.predFromP k (inp.PSeq k w)) - 1).rank : ℝ) /
            (Fintype.card (inp.WSeq k × inp.USeq k) : ℝ))
        Filter.atTop (nhds 0)) ∧
    (∀ (inp₁ inp₂ : WholeWordFactorizedBusemannInput) (d_ST : ℝ),
      inp₁.t = inp₂.t → inp₁.L_P = inp₂.L_P →
      0 ≤ inp₁.L_P - inp₁.L_Q → 0 ≤ inp₂.L_P - inp₂.L_Q →
      d_ST ≤ inp₁.dist + inp₂.dist →
      d_ST ≤ inp₁.t * (Real.sqrt (inp₁.L_P - inp₁.L_Q) + Real.sqrt (inp₂.L_P - inp₂.L_Q))) ∧
    (∀ (A : Type) [Fintype A] [DecidableEq A] (S : Finset A),
      0 < S.card → S.card < Fintype.card A →
      let badWords : ∀ L : ℕ, Finset (Fin L → A) := fun L =>
        Finset.univ.filter (fun w : Fin L → A => ∃ i : Fin L, w i ∈ S)
      let p : ℝ := (S.card : ℝ) / (Fintype.card A : ℝ)
      (∀ L : ℕ,
        ((badWords L).card : ℝ) / (Fintype.card (Fin L → A) : ℝ) = 1 - (1 - p) ^ L) ∧
      Filter.Tendsto
        (fun L : ℕ => ((badWords L).card : ℝ) / (Fintype.card (Fin L → A) : ℝ))
        Filter.atTop (nhds 1)) :=
  lem_4_1_whole_word_factorized_proof

/-- **Lemma 9.2** (version 2; macroscopic-order restriction to a cyclic group with an extra prime factor):
1. Preserves verbatim the coupled fixed-scale and macroscopic-limit conclusions on every
   `inp : MixedPadMacroFamilyInput` (leaving `MixedTransportInputC97.padMacro` untouched);
2. On every refined `v1inp : V1MixedPadMacroFamilyInput` (projecting to `MixedPadMacroFamilyInput`
   with identical `rho`, `binProj`, `binRes`, `binDef`, `binLen`, and `Admissible`), derives at
   every fixed scale `s : ℕ` (BEFORE the macroscopic limit): nonexpansiveness, tensor & unimodular
   equivariance from finite-cutoff compatibility, `sigma → 0` from `v1:1206` polynomial-carry,
   `Lip_res ≤ Lip_f`, fixed-height `Y` truncation `|J_F j - J_sep j| ≤ C_tail * Lip_f ^ 2 / Y + ε`,
   `|J_F j - J_sep j| → 0`, moving-height compact-core convergence along ANY diverging `YSeq j → ∞`
   (from nested cores `hE_mono`), explicit `Y`-independent derived scalar remainder `δ_derived j → 0`,
   and `J_res ≤ J_f`, together with all three macroscopic binary limits as `s → ∞`;
3. Separately and unconditionally proves the paper's finite `L_j`-grid matrix carry-truncation,
   rare-error Shannon entropy, mixed-pad relabeling stability `j ↦ j + 1`, and dense-localized
   completion convergence bounds (`v1:1002--1120`; separate finite/metric outputs, distinct from
   proving the analytic carry or localization bounds for `v1inp`'s restriction). -/
theorem lem_9_2_extra_prime_restriction
    (inp : MixedPadMacroFamilyInput) :
    ((∀ s : ℕ,
      (∀ u v : (inp.scale s).PadPt,
        (inp.scale s).cappedDist ((inp.scale s).rho u) ((inp.scale s).rho v) ≤
          (inp.scale s).padDist u v) ∧
      (∀ u v : (inp.scale s).PadPt,
        (inp.scale s).rho ((inp.scale s).padTensor u v) =
          (inp.scale s).cappedTensor ((inp.scale s).rho u) ((inp.scale s).rho v)) ∧
      (∀ (g : (inp.scale s).Unimod) (v : (inp.scale s).PadPt),
        (inp.scale s).rho ((inp.scale s).padAct g v) =
          (inp.scale s).cappedAct g ((inp.scale s).rho v)) ∧
      (inp.scale s).Lip_res ≤ (inp.scale s).Lip_f ∧
      (inp.scale s).J_res ≤ (inp.scale s).J_f) ∧
     (∀ (x : ∀ s : ℕ, (inp.scale s).PadPt), inp.Admissible x →
      Filter.Tendsto
        (fun s : ℕ => (inp.scale s).binDef
          ((inp.scale s).binProj ((inp.scale s).rho (x s))) ((inp.scale s).binRes (x s)))
        Filter.atTop (nhds 0) ∧
      Filter.Tendsto
        (fun s : ℕ => (inp.scale s).binDef
          ((inp.scale s).binRes (x s)) ((inp.scale s).binProj ((inp.scale s).rho (x s))))
        Filter.atTop (nhds 0) ∧
      Filter.Tendsto
        (fun s : ℕ => |(inp.scale s).binLen ((inp.scale s).binProj ((inp.scale s).rho (x s))) -
          (inp.scale s).binLen ((inp.scale s).binRes (x s))|)
        Filter.atTop (nhds 0))) ∧
    (∀ v1inp : V1MixedPadMacroFamilyInput,
      (∀ s : ℕ,
        (∀ u v : (v1inp.scale s).PadPt,
          (v1inp.scale s).cappedDist ((v1inp.scale s).rho u) ((v1inp.scale s).rho v) ≤
            (v1inp.scale s).padDist u v) ∧
        (∀ u v : (v1inp.scale s).PadPt,
          (v1inp.scale s).rho ((v1inp.scale s).padTensor u v) =
            (v1inp.scale s).cappedTensor ((v1inp.scale s).rho u) ((v1inp.scale s).rho v)) ∧
        (∀ (g : (v1inp.scale s).Unimod) (v : (v1inp.scale s).PadPt),
          (v1inp.scale s).rho ((v1inp.scale s).padAct g v) =
            (v1inp.scale s).cappedAct g ((v1inp.scale s).rho v)) ∧
        Filter.Tendsto (v1inp.scale s).sigma Filter.atTop (nhds 0) ∧
        (v1inp.scale s).Lip_res ≤ (v1inp.scale s).Lip_f ∧
        (∀ Y : ℝ, 0 < Y → ∀ ε : ℝ, 0 < ε →
          ∃ J₀ : ℕ, ∀ j : ℕ, J₀ ≤ j →
            |(v1inp.scale s).J_F j - (v1inp.scale s).J_sep j| ≤
              (v1inp.scale s).C_tail * (v1inp.scale s).Lip_f ^ 2 / Y + ε) ∧
        Filter.Tendsto (fun j : ℕ => |(v1inp.scale s).J_F j - (v1inp.scale s).J_sep j|)
          Filter.atTop (nhds 0) ∧
        ((∀ A Y : ℝ, 0 < A → A ≤ Y → ∀ j : ℕ,
            (v1inp.scale s).E_F A j ≤ (v1inp.scale s).E_F Y j ∧
            (v1inp.scale s).E_sep A j ≤ (v1inp.scale s).E_sep Y j) →
          ∀ YSeq : ℕ → ℝ, Filter.Tendsto YSeq Filter.atTop Filter.atTop →
            Filter.Tendsto (fun j : ℕ => |(v1inp.scale s).E_F (YSeq j) j - (v1inp.scale s).E_sep (YSeq j) j|)
              Filter.atTop (nhds 0)) ∧
        (∃ δ_derived : ℕ → ℝ,
          (∀ j : ℕ, 0 ≤ δ_derived j) ∧
          Filter.Tendsto δ_derived Filter.atTop (nhds 0) ∧
          (∀ j : ℕ, 1 ≤ j →
            |(v1inp.scale s).J_F j - (v1inp.scale s).J_sep j| ≤
              (v1inp.scale s).collarConst / (j : ℝ) + δ_derived j)) ∧
        (v1inp.scale s).J_res ≤ (v1inp.scale s).J_f) ∧
      (∀ (x : ∀ s : ℕ, (v1inp.scale s).PadPt), v1inp.Admissible x →
        Filter.Tendsto
          (fun s : ℕ => (v1inp.scale s).binDef
            ((v1inp.scale s).binProj ((v1inp.scale s).rho (x s))) ((v1inp.scale s).binRes (x s)))
          Filter.atTop (nhds 0) ∧
        Filter.Tendsto
          (fun s : ℕ => (v1inp.scale s).binDef
            ((v1inp.scale s).binRes (x s)) ((v1inp.scale s).binProj ((v1inp.scale s).rho (x s))))
          Filter.atTop (nhds 0) ∧
        Filter.Tendsto
          (fun s : ℕ => |(v1inp.scale s).binLen ((v1inp.scale s).binProj ((v1inp.scale s).rho (x s))) -
            (v1inp.scale s).binLen ((v1inp.scale s).binRes (x s))|)
          Filter.atTop (nhds 0))) ∧
    ((∀ (m j : ℕ), 1 ≤ j → ∀ (g : Matrix (Fin m) (Fin m) ℤ),
      let h := j + j / 2
      let q := j - j / 2
      let M : ℕ := 2 ^ (2 * j)
      let H : ℕ := 2 ^ h
      let bad := Finset.univ.filter (fun x : Fin m → Fin M =>
        ∃ r : Fin m,
          (∑ c : Fin m, g r c * ((x c).1 : ℤ)) / (M : ℤ) ≠
          (∑ c : Fin m, g r c * ((((x c).1 / H) * H : ℕ) : ℤ)) / (M : ℤ))
      (bad.card : ℝ) / ((M ^ m : ℕ) : ℝ) ≤
        (∑ r : Fin m, ∑ c : Fin m, ((g r c).natAbs : ℝ)) * (2 : ℝ) ^ (-(q : ℤ))) ∧
     (∀ (Ω : Type) [Fintype Ω] [Nonempty Ω] (K : ℕ) (hK : 1 ≤ K) (E : Ω → Fin K),
      let zeroIdx : Fin K := ⟨0, hK⟩
      let p : ℝ :=
        ((Finset.univ.filter (fun ω : Ω => E ω ≠ zeroIdx)).card : ℝ) / (Fintype.card Ω : ℝ)
      (p = 0 → shannonH E = 0) ∧
      (0 < p → p ≤ 1 / 2 →
        shannonH E ≤ p * (1 + Real.log (1 / p)) + p * Real.log (K : ℝ))) ∧
     (∀ (a b ℓ j : ℕ) (ha : a ≤ j) (hb : b ≤ j) (hℓ : 0 < ℓ)
        (d_lo : Fin 2) (i : Fin (2 ^ (2 * j) * ℓ)) (d_hi : Fin 2),
      let dec := mixedPadDecomp a b ℓ j ha hb hℓ i
      let dec' := mixedPadDecomp a b ℓ (j + 1) (Nat.le_succ_of_le ha) (Nat.le_succ_of_le hb) hℓ
        (mixedPadExtend ℓ j (d_lo, i, d_hi))
      dec'.1.1 = d_lo.1 + 2 * dec.1.1 ∧
      dec'.2.1 = dec.2.1 ∧
      dec'.2.2.1 = dec.2.2.1 + 2 ^ (j - b) * d_hi.1) ∧
     (∀ (PadPt CappedPt : Type) [MetricSpace CappedPt] [CompleteSpace CappedPt]
        (padDist : PadPt → PadPt → ℝ),
        (∀ u v, padDist u v = padDist v u) →
        ∀ (IsLocalized : PadPt → Prop),
        (∀ v : PadPt, ∀ ε : ℝ, 0 < ε → ∃ u : PadPt, IsLocalized u ∧ padDist u v ≤ ε) →
        ∀ (approx : ℕ → PadPt → CappedPt),
        (∀ (j : ℕ) (u v : PadPt), dist (approx j u) (approx j v) ≤ padDist u v) →
        (∀ u : PadPt, IsLocalized u →
          ∃ (J_loc : ℕ) (C₂ c₂ : ℝ), 0 ≤ C₂ ∧ 0 < c₂ ∧
            ∀ k : ℕ, J_loc ≤ k → dist (approx (k + 1) u) (approx k u) ≤ C₂ * Real.exp (-c₂ * (k : ℝ))) →
        (∀ u : PadPt, IsLocalized u →
          ∃ (J_loc : ℕ) (C₂ c₂ : ℝ) (x : CappedPt), 0 ≤ C₂ ∧ 0 < c₂ ∧
            Filter.Tendsto (fun j => approx j u) Filter.atTop (nhds x) ∧
            ∀ j : ℕ, J_loc ≤ j →
              dist (approx j u) x ≤ (C₂ / (1 - Real.exp (-c₂))) * Real.exp (-c₂ * (j : ℝ))) ∧
        (∀ v : PadPt, CauchySeq (fun j => approx j v) ∧
          ∃ x : CappedPt, Filter.Tendsto (fun j => approx j v) Filter.atTop (nhds x)))) :=
  ⟨lem_4_2_macro_family_proof inp,
   fun v1inp => lem_4_2_v1_macro_family_proof v1inp,
   ⟨fun _ _ hj g => matrix_carry_trunc_Lj_card_le hj g,
    fun _ _ _ _ hK E => shannonH_rare_error_le hK E,
    fun a b ℓ j ha hb hℓ d_lo i d_hi => mixedPadExtend_preserves_retained a b ℓ j ha hb hℓ d_lo i d_hi,
    fun _ _ _ _ padDist hsymm IsLoc hdense approx hnonexp hgeom =>
      cauchy_limit_on_completion_of_dense_localized_geom padDist hsymm IsLoc hdense approx hnonexp hgeom⟩⟩

/-- **Theorem 3.3 (simultaneous residues)** (version 2; joint per-scale simultaneous selection of ONE shared
sequence of embeddings `(σ₁, σ₂)` and limiting Hodge states at mixed level `N = 2^{a+b} ℓ`:
operates one reading stage `j ≥ 1` at a time on the full original probability law with arbitrary
positive `stageSlack j ∈ (0, 1]` and an exceptional subset with no measurability assumption of outer measure
`< ENNReal.ofReal (1 - stageSlack j / 2)`, eliminates uniform `rem`/`rhoMesh` and all-sample
uniformity, derives `hSucc_meas`, `hSucc_prob`, and `hpFail_bound` directly via
`windowSucc_compl_measure_le`, applies realization cutoffs `N₀` to `hinf N₀` for separate levels
`n_a, n_b` and separate surviving phases `φ_a, φ_b` from mean-square window bounds
`≤ (3/2) ε_win²` [RMS `≤ √(3/2) ε_win`], and chains `one_reading_stage_budget_bounds` +
`paired_quotient_length_diff_le` + `diagonal_stage_selection` directly into `thm_4_3_c97`). -/
theorem thm_3_3_simultaneous_residues
    (inp : MixedTransportInputC97) :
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
        inp.W.restrict (inp.lowIncl r) (inp.rowState r) = inp.W.cold (inp.LowSub r)) :=
  thm_4_3_c97 inp

/-- **Theorem 3.3(1)** (version 2; column wire arrows and top-`ℓ` marker step at the selected embeddings). -/
theorem thm_3_3_1_column_arrows
    (inp : MixedTransportInputC97)
    (σ₁ : ∀ m, inp.Packet₁ m) (σ₂ : ∀ m, inp.Packet₂ m) :
    ∀ c : inp.ColIdx,
      inp.W.Arrow (inp.colHom c) (inp.markerState c) (inp.limState₁ σ₁) ∧
      inp.W.Arrow (inp.colHom c) (inp.markerState c) (inp.limState₂ σ₂) ∧
      inp.markerStepDist c = 0 :=
  thm_4_3_1_c97 inp σ₁ σ₂

/-- **Theorem 3.3(2)** (version 2; row wire arrows and cold low-binary residue at the selected embeddings). -/
theorem thm_3_3_2_row_arrows_cold
    (inp : MixedTransportInputC97)
    (σ₁ : ∀ m, inp.Packet₁ m) (σ₂ : ∀ m, inp.Packet₂ m) :
    ∀ r : inp.RowIdx,
      inp.W.Arrow (inp.rowHom r) (inp.limState₁ σ₁) (inp.rowState r) ∧
      inp.W.Arrow (inp.rowHom r) (inp.limState₂ σ₂) (inp.rowState r) ∧
      inp.W.restrict (inp.lowIncl r) (inp.rowState r) = inp.W.cold (inp.LowSub r) :=
  thm_4_3_2_c97 inp σ₁ σ₂

/-- **Lemma 4.1** (version 2; two-prime rational subspace stability directly consuming
`C97_SmallContainerDescent`, `C97_FiniteWireRealization`, `C97_WireQuotientConservation`,
`C97_Lemma51SequenceBinding`, `C97_AdaptedCoordsAndGap`, `C97_IndependentGrading`, and
`thm_4_3_c97`: derives an integral `ℚ`-spanning family `pBasis` (common kernel + separation),
and uniform `dyadicDenomExp`/`hSpan_dyadic` from `ℚ_[2]`-spanning of `rowSpace`; derives all limiting wire
objects/morphisms/surjectivities/injectivities, all four limiting `logCard` values, both flag
size-difference identities, and both squares from `FiniteWireSeqRealization` and the explicit
product/column links; and uses the common-ultrafilter (`mt.U_col`) representative quotient-grading bundle with zero
ordinary `Filter.atTop` limit assumptions on grade, capacity, or `dist_box` via
`pushforward_hot_of_ultrafilter_quotient_grading` and surjective factorization
`U_seq / ker(q ∘ B) ↠ AUmodΔ`). -/
theorem lem_4_1_stable_kernel
    {n : ℕ} (inp : StableKernelInputFromTorusSeparation n) :
    ∃ L₀ : ℕ, ∀ (ℓ : ℕ) [Fact ℓ.Prime], L₀ ≤ ℓ →
      ∀ (Δ : Submodule (ZMod ℓ) (Fin n → ZMod ℓ)),
        inp.IsGaloisStable ℓ Δ →
        (∀ w ∈ Δ, evalLinearMod ℓ inp.lam w = 0) →
        ∀ w ∈ Δ, w ∈ saturatedReduction (rowSpaceAnnihilator inp.rowSpace) ℓ :=
  lem_5_1_from_torus_separation inp

/-- **Proposition 4.2** (version 2; residual matrix equations over a number field via shared rational model
`SharedRationalModel`, torus separation & block-diagonal polynomial projection). -/
theorem prop_4_2_residual_equations
    {n : ℕ} (inp : ResidualEquationsInputFromSharedModel n) (D : ℕ) :
    ∃ L_D : ℕ, ∀ (ℓ : ℕ) [Fact ℓ.Prime], L_D ≤ ℓ →
      HasResidualEquationsAt inp.model.M_complex (reducedImage (inp.Gamma ℓ)) D :=
  prop_5_2_from_block_projection inp.toBlockProj D

/-- **Section 5** (version 2; uniform individual local indices from residual equations via `SharedRationalModel`,
`C97_TorusSplitting`, `C97_LogMembership`, `C97_LogSpanEquality`, `C97_ResidualLieTransfer`,
`C97_CongruenceClosure`, and `P2_CommutatorJacobian`; individual local indices only — NO assertion
of finite index in the infinite product). -/
theorem sec_5_integral_index_from_residual_equations
    {n : ℕ}
    (res : ResidualEquationsInputFromSharedModel n)
    (tor : TorusQuotientInputC97 n res.model.M_padic res.Gamma)
    (ss : SemisimpleReductionInputFromTangentAndBezout n res.model.M_complex res.model.M_padic
      tor.S_padic res.Gamma) :
    ∃ B : ℕ, ∀ (ℓ : ℕ) [Fact ℓ.Prime],
      res.Gamma ℓ ≤ res.model.M_padic ℓ ∧
      ((res.Gamma ℓ).subgroupOf (res.model.M_padic ℓ)).FiniteIndex ∧
      0 < ((res.Gamma ℓ).subgroupOf (res.model.M_padic ℓ)).index ∧
      ((res.Gamma ℓ).subgroupOf (res.model.M_padic ℓ)).index ≤ B :=
  sec_6_from_tangent_and_jacobian res.toBlockProj tor ss

/-- **Theorem 1.1(1)** (Individual local indices only; full C97 chain from `SharedRationalModel`). -/
theorem thm_1_1_1_integral_mumford_tate_local_index
    {n : ℕ}
    (fg : FinitelyGeneratedSpecializationInputFromSharedModel n)
    (tor : TorusQuotientInputC97 n fg.specialRes.model.M_padic fg.specialRes.Gamma)
    (ss : SemisimpleReductionInputFromTangentAndBezout n fg.specialRes.model.M_complex
      fg.specialRes.model.M_padic tor.S_padic fg.specialRes.Gamma) :
    ∃ B : ℕ, ∀ (ℓ : ℕ) [Fact ℓ.Prime],
      fg.GammaGeneric ℓ ≤ fg.specialRes.model.M_padic ℓ ∧
      ((fg.GammaGeneric ℓ).subgroupOf (fg.specialRes.model.M_padic ℓ)).FiniteIndex ∧
      0 < ((fg.GammaGeneric ℓ).subgroupOf (fg.specialRes.model.M_padic ℓ)).index ∧
      ((fg.GammaGeneric ℓ).subgroupOf (fg.specialRes.model.M_padic ℓ)).index ≤ B :=
  thm_1_1_1_c97 fg.toC97 tor ss

/-- **Theorem 1.1(2)** (Bounded-degree residual equations; full C97 chain from `SharedRationalModel`). -/
theorem thm_1_1_2_residual_equations
    {n : ℕ} (fg : FinitelyGeneratedSpecializationInputFromSharedModel n) (D : ℕ) :
    ∃ L_D : ℕ, ∀ (ℓ : ℕ) [Fact ℓ.Prime], L_D ≤ ℓ →
      HasResidualEquationsAt fg.specialRes.model.M_complex (reducedImage (fg.GammaGeneric ℓ)) D :=
  thm_1_1_2_c97 fg.toC97 D

/-- **Theorem 1.1(3)** (Residual semisimplicity taking ONLY the 3 characteristic-0 fields
`algQ`, `hNatural_semisimple_Q`, `hAnn_iff` in `SemisimpleAlgebraInputFromSmithProj`, deriving
the PID integral lattice basis, `det(Tr(L(b_i b_j))) ≠ 0`, and all three Noetherian mod-`ℓ`
lifts in `C97_SpecAndBrauerBridge`, with generic reduction vanishing derived from
`SharedRationalModel`). -/
theorem thm_1_1_3_residual_semisimplicity
    {n : ℕ}
    (fg : FinitelyGeneratedSpecializationInputFromSharedModel n)
    (alg : SemisimpleAlgebraInputFromSmithProj n fg.specialRes.model.M_complex fg.GammaGeneric) :
    ∃ L_ss : ℕ, ∀ (ℓ : ℕ) [Fact ℓ.Prime], L_ss ≤ ℓ →
      IsSemisimpleRing (matrixSpanSubalgebra (reducedImage (fg.GammaGeneric ℓ))) ∧
      IsSemisimpleModule
        (matrixSpanSubalgebra (reducedImage (fg.GammaGeneric ℓ)))
        (Fin n → ZMod ℓ) :=
  thm_1_1_3_c97 fg.toC97 alg

/-- **Theorem 1.1 (combined)** (ONE actual finite Galois intermediate field
`K' : IntermediateField inp.K inp.Kbar` explicitly identified as
`K' = commonExtField inp.compQuot inp.hcompQuot_cont` via `InfiniteGalois`, with
`FiniteDimensional K K' ∧ IsGalois K K'` BEFORE every degree `D` and every prime `ℓ` OUTSIDE all
three parts `(1) ∧ (2) ∧ (3)` taken together; pre-extension `compMap` derives post-restriction
containment, `π₁(S)` specialization derives `specialRes.Gamma ℓ ≤ restrictedProjImage inp.ρ_aug K' ℓ`,
`SharedRationalModel` derives both reduction laws, Part `(1)` includes fixed further-extension
local-index persistence `≤ B * d_ext` for every finite `L ≥ K'` with exact Galois degree identity
`d_ext := Module.finrank K' (IntermediateField.extendScalars hK'L) =
(L.fixingSubgroup.subgroupOf K'.fixingSubgroup).index` (`v1:2521--2523`), Part `(2)` includes
pointwise same-prime residual-equation transfer from any `L ≥ K'` to `K'` at the exact same
`(D, ℓ)` preserving caller-supplied degree-dependent cutoffs (`v1:2524--2529`), the quantified §2
clause exports augmented `2`-adic Frattini equality at `k` before Tate projection and projected
`2`-adic Zariski closure equality at `k'` whenever the augmented `2`-adic factorization,
closedness, coset coverage, `[IsGalois inp.k inp.kbar]`, `[FiniteDimensional inp.k inp.k']`,
projected containment, generic density, and irreducibility data hold (`v1:177--196`), and the
final §7.1 clause preserves the connected `2`-adic Zariski closure ideal under any further finite
extension `L ≥ K'` (`v1:167--175, 2527--2529`); individual local indices only — NO assertion of
finite index in the infinite product). -/
theorem thm_1_1_integral_mumford_tate_combined
    {n : ℕ} (inp : Theorem11GaloisFieldExtensionInput n) :
    letI := inp.instFieldK
    letI := inp.instFieldKbar
    letI := inp.instAlgebraKKbar
    letI := inp.instGroupCompQ
    letI := inp.instTopCompQ
    letI := inp.instDiscreteCompQ
    letI := inp.instFieldk
    letI := inp.instFieldkbar
    letI := inp.instAlgebrakkbar
    letI := inp.instGroupPi1
    ∃ K' : IntermediateField inp.K inp.Kbar,
      K' = commonExtField inp.compQuot inp.hcompQuot_cont ∧
      FiniteDimensional inp.K K' ∧
      IsGalois inp.K K' ∧
      (∃ B : ℕ,
        (∀ (ℓ : ℕ) [Fact ℓ.Prime],
          restrictedProjImage inp.ρ_aug K' ℓ ≤ inp.specialRes.model.M_padic ℓ ∧
          ((restrictedProjImage inp.ρ_aug K' ℓ).subgroupOf
            (inp.specialRes.model.M_padic ℓ)).FiniteIndex ∧
          0 < ((restrictedProjImage inp.ρ_aug K' ℓ).subgroupOf
            (inp.specialRes.model.M_padic ℓ)).index ∧
          ((restrictedProjImage inp.ρ_aug K' ℓ).subgroupOf
            (inp.specialRes.model.M_padic ℓ)).index ≤ B) ∧
        (∀ (L : IntermediateField inp.K inp.Kbar) [FiniteDimensional inp.K L] (hK'L : K' ≤ L),
          let d_ext : ℕ := Module.finrank K' (IntermediateField.extendScalars hK'L)
          0 < d_ext ∧
          (L.fixingSubgroup.subgroupOf K'.fixingSubgroup).index = d_ext ∧
          ∀ (ℓ : ℕ) [Fact ℓ.Prime],
            restrictedProjImage inp.ρ_aug L ℓ ≤ inp.specialRes.model.M_padic ℓ ∧
            ((restrictedProjImage inp.ρ_aug L ℓ).subgroupOf
              (inp.specialRes.model.M_padic ℓ)).FiniteIndex ∧
            0 < ((restrictedProjImage inp.ρ_aug L ℓ).subgroupOf
              (inp.specialRes.model.M_padic ℓ)).index ∧
            ((restrictedProjImage inp.ρ_aug L ℓ).subgroupOf
              (inp.specialRes.model.M_padic ℓ)).index ≤ B * d_ext)) ∧
      ((∀ D : ℕ, ∃ L_D : ℕ, ∀ (ℓ : ℕ) [Fact ℓ.Prime], L_D ≤ ℓ →
        HasResidualEquationsAt inp.specialRes.model.M_complex
          (reducedImage (restrictedProjImage inp.ρ_aug K' ℓ)) D) ∧
       (∀ (D : ℕ) (L : IntermediateField inp.K inp.Kbar), K' ≤ L →
        ∀ (ℓ : ℕ) [Fact ℓ.Prime],
          HasResidualEquationsAt inp.specialRes.model.M_complex
            (reducedImage (restrictedProjImage inp.ρ_aug L ℓ)) D →
          HasResidualEquationsAt inp.specialRes.model.M_complex
            (reducedImage (restrictedProjImage inp.ρ_aug K' ℓ)) D)) ∧
      (∃ L_ss : ℕ, ∀ (ℓ : ℕ) [Fact ℓ.Prime], L_ss ≤ ℓ →
        IsSemisimpleRing
          (matrixSpanSubalgebra (reducedImage (restrictedProjImage inp.ρ_aug K' ℓ))) ∧
        IsSemisimpleModule
          (matrixSpanSubalgebra (reducedImage (restrictedProjImage inp.ρ_aug K' ℓ)))
          (Fin n → ZMod ℓ)) ∧
      (∀ (ρ_aug_pi1_2 : inp.Pi1 →* (Matrix.GeneralLinearGroup (Fin n) ℤ_[2] × ℤ_[2]ˣ)),
        (∀ σ : (commonExtField inp.compQuot inp.hcompQuot_cont).fixingSubgroup,
          inp.ρ_aug 2 σ.1 = ρ_aug_pi1_2 (inp.η_gen σ)) →
        IsClosed { p : Matrix (Fin n) (Fin n) ℤ_[2] × ℤ_[2] |
          ∃ g ∈ (ρ_aug_pi1_2.comp inp.ι_s).range, (g.1.val, g.2.val) = p } →
        (∀ c ∈ restrictedAugImage inp.ρ_aug K' 2,
          ∃ h ∈ (ρ_aug_pi1_2.comp inp.ι_s).range,
            h⁻¹ * c ∈ dyadicFrattiniSubgroup (restrictedAugImage inp.ρ_aug K' 2)) →
        (ρ_aug_pi1_2.comp inp.ι_s).range = restrictedAugImage inp.ρ_aug K' 2 ∧
        (ρ_aug_pi1_2.comp inp.ι_s).range.map (projOffTate ℤ_[2]) = restrictedProjImage inp.ρ_aug K' 2 ∧
        (∀ [IsGalois inp.k inp.kbar] [FiniteDimensional inp.k inp.k']
          (M : Subgroup (Matrix.GeneralLinearGroup (Fin n) ℤ_[2])),
          restrictedProjImage inp.ρ_aug K' 2 ≤ M →
          (∀ F : MvPolynomial (MatInvVar n) ℤ_[2],
            (∀ γ ∈ restrictedProjImage inp.ρ_aug K' 2, evalGL F γ = 0) →
            ∀ m ∈ M, evalGL F m = 0) →
          (∀ F₁ F₂ : MvPolynomial (MatInvVar n) ℤ_[2],
            (∀ m ∈ M, evalGL (F₁ * F₂) m = 0) →
            (∀ m ∈ M, evalGL F₁ m = 0) ∨ (∀ m ∈ M, evalGL F₂ m = 0)) →
          ∀ F : MvPolynomial (MatInvVar n) ℤ_[2],
            (∀ γ ∈ inp.specialRes.Gamma 2, evalGL F γ = 0) ↔
            (∀ γ ∈ restrictedProjImage inp.ρ_aug K' 2, evalGL F γ = 0))) ∧
      (∀ (L : IntermediateField inp.K inp.Kbar) [FiniteDimensional inp.K L], K' ≤ L →
        ∀ (M : Subgroup (Matrix.GeneralLinearGroup (Fin n) ℤ_[2])),
          restrictedProjImage inp.ρ_aug K' 2 ≤ M →
          (∀ F : MvPolynomial (MatInvVar n) ℤ_[2],
            (∀ γ ∈ restrictedProjImage inp.ρ_aug K' 2, evalGL F γ = 0) →
            ∀ m ∈ M, evalGL F m = 0) →
          (∀ F₁ F₂ : MvPolynomial (MatInvVar n) ℤ_[2],
            (∀ m ∈ M, evalGL (F₁ * F₂) m = 0) →
            (∀ m ∈ M, evalGL F₁ m = 0) ∨ (∀ m ∈ M, evalGL F₂ m = 0)) →
          ∀ F : MvPolynomial (MatInvVar n) ℤ_[2],
            (∀ γ ∈ restrictedProjImage inp.ρ_aug L 2, evalGL F γ = 0) ↔
            (∀ m ∈ M, evalGL F m = 0)) :=
  thm_1_1_combined_with_further_ext_and_dyadic_frattini inp

/-- **Theorem 1.2 (geometric)** (Geometric Brauer finiteness over the original field `K` AND
whole-quotient large-prime vanishing `(L / ℓ L)^{Γ_ℓ} = 0` (`v1:2592--2624`): proves whole-quotient
vanishing via the rectangular `(r * m) × r` integral action matrix and maximal-minor persistence
from `W^M = 0`, feeds the Kummer-injected torsion classes directly into that whole-quotient
vanishing theorem, and finishes via König inverse-limit finiteness, prime-power Bézout splitting,
and descent to the original field `K`). -/
theorem thm_1_2_1_geometric_brauer_finiteness
    {n : ℕ}
    (fg : FinitelyGeneratedSpecializationInputFromSharedModel n)
    (br : GeometricBrauerInputC97 n fg.specialRes.model.M_complex fg.GammaGeneric) :
    let _ := br.instAddCommGroup
    let _ := br.instGroupGalK
    let _ := br.instDistribMulActionK
    Finite { b : br.BrGeom // ∀ g : br.GalK, g • b = b } ∧
    ∃ L_all : ℕ, ∀ (ℓ : ℕ) [Fact ℓ.Prime], L_all ≤ ℓ →
      let P_mod : Matrix (Fin br.transcRank) (Fin n) (ZMod ℓ) :=
        br.P_quot.map (Int.castRingHom (ZMod ℓ))
      let S_mod : Matrix (Fin n) (Fin br.transcRank) (ZMod ℓ) :=
        br.S_sec.map (Int.castRingHom (ZMod ℓ))
      ∀ w : Fin br.transcRank → ZMod ℓ,
        (∀ g ∈ reducedImage (fg.GammaGeneric ℓ),
          P_mod.mulVec (twistedAmbientActionMod br.t_tate br.τ_tate g (S_mod.mulVec w) -
            S_mod.mulVec w) = 0) →
        w = 0 :=
  thm_1_2_1_via_whole_quotient_minor fg br

/-- **Theorem 1.2 (arithmetic)** (Arithmetic Brauer finiteness backed by actual `AlgebraicGeometry.Scheme`
Stein base `ArithmeticBrauerSchemeInput` and aligned with `thm_1_2_1_via_whole_quotient_minor`:
proves `Γ(Y, ⊤) ≃+* 𝒪_F`, `IsProper steinMap`, `Flat steinMap`, `IsClopen (Set.range ι)`, and
pullback-kernel degree annihilation given `cor ∘ gres = alterationDeg • id` in Lean, passing all
three proved scheme prerequisites directly into the Qin Theorem 1.2 subgroup-source premise). -/
theorem thm_1_2_2_arithmetic_brauer_finiteness
    {n : ℕ}
    (fg : FinitelyGeneratedSpecializationInputFromSharedModel n)
    (br : GeometricBrauerInputC97 n fg.specialRes.model.M_complex fg.GammaGeneric)
    (ar : ArithmeticBrauerSchemeInput)
    (hGeom_inj :
      let _ := br.instAddCommGroup
      let _ := br.instGroupGalK
      let _ := br.instDistribMulActionK
      ∃ ι : ar.BrGeomInvY → { b : br.BrGeom // ∀ g : br.GalK, g • b = b },
        Function.Injective ι) :
    Finite ar.BrX :=
  thm_1_2_2_via_whole_quotient_minor fg br ar hGeom_inj

/-- **Non-vacuity witnesses** (14 constructive consistency clauses inhabiting
`GaussFieldRationalSpecInput 2 3 1` [nontrivial wild `U_2(𝔽_3) ≠ ⊥`, `D = 1`, nontrivial quadratic
étale sheet `H(T, U) = U^2 - (1 + T)` with `denomPoly = 1 + T`, `gaussNorm = 1`, and
`P_sheet = Y^3 - (U - 1)/(1 + T)` over `K₀ = ℚ_[3][T]/(T^2 + 3) ↪ K e₀ = ℚ_[3][T]/(T^(2(e₀+1)) + 3)`,
forcing the `z = 1` perturbation `t_1 = π`, `u_1 = √(1 + π)`; universal cubic `hUpperBreak_and_Abrashkin`
via existential scalar `u_max`, ramification-filtration identification external to the formal
two-inequality record; mapped clause asserts existence with nontrivial `wildGroup`],
upgraded `MarkedTorsorRadiusInputC97` [two active-interval interface consistency witnesses with
`u_join = 0 < 1 = log a / log p`: wild `p = ℓ = 3, a = 3, e = 1, G = U_2(𝔽_3) ≠ ⊥, compDeg = 3 ∣ |G|,
Dslope = 2/3` firing `hcofinal_cuts` on cofinal cuts via the characteristic-zero depressed
cyclic-cubic étale-sheet family `witness_gauss_rational_depressed_cubic`, and `p = 2 ≠ 3 = ℓ,
a = 2, e = 1, G = {±I} ≤ GL_2(𝔽_3)` nontrivial 2-group with `compDeg = 2 ∣ |G|, Dslope = 1/2`;
active-interval interface consistency witnesses only, not constructions of an actual geometric
torsor], `WholeWordFactorizedBusemannInput` [nondivisible balanced finite-word
witness `2 ∤ 2k + 1` with abstract consistency scalars `L_P = L_Q = 1` and constant `evalControl`],
`MixedPadMacroFamilyInput` & `V1MixedPadMacroFamilyInput` [nested-core collar witness with positive
fixed-scale binary discrepancy and monotone nested core/tail energies], `WireOrderSystem`,
`MixedTransportInputC97` [singleton zero-length packets],
`PrescribedTorusSeparationData`, `PreQuotientSourceMarkerGrading` [4-element 2D torus `(ZMod 2)^2`
via exact conditional Shannon entropy with constant `sourceRead` and vanishing normalized full log
order], `StableKernelInputFromTorusSeparation` [with `numGamma = 0`],
`ResidualEquationsInputFromSharedModel 0`, `SemisimpleReductionInputFromTangentAndBezout`,
`SemisimpleAlgebraInputFromSmithProj`, `Theorem11GaloisFieldExtensionInput 2` [`ℚ(√2)` tower with
derived `π₁(S)` specialization inclusion] + paired positive-rank
`FinitelyGeneratedSpecializationInputFromSharedModel 2` & `GeometricBrauerInputC97 2`
[`transcRank = 1`, `BrGeom = ZMod 2 × ZMod 3`, nonzero `GalK`-invariant `(1, 0)`], and full-record
`ArithmeticBrauerSchemeInput` on `Spec ℤ[i]` with
`BrX = ZMod 2`, `BrY = Sha = ZMod 4`, `BrGeomInvY = PUnit`, `alterationDeg = 2`, `finrank ℚ F = 2`;
these clauses test interface consistency only and do not construct a positive-rank geometric
cohomology family or compute `Br(Spec ℤ[i])`). -/
theorem nonvacuity_witnesses :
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
  c97_full_nonvacuity_proof

end IntegralMTBrauer
