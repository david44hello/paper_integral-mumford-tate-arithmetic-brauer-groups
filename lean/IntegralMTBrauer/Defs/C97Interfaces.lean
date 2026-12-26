-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import IntegralMTBrauer.Defs.GroupTheory
public import IntegralMTBrauer.Defs.RadiusAndDifferent
public import IntegralMTBrauer.Defs.PolySpec
public import IntegralMTBrauer.Defs.MixedTransport
public import IntegralMTBrauer.Defs.ResidualEquations
public import IntegralMTBrauer.Defs.IntegralMTAndBrauer
public import Mathlib.Algebra.DualNumber
public import Mathlib.Algebra.MvPolynomial.Eval
public import Mathlib.Algebra.MvPolynomial.PDeriv
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Mathlib.Data.Fintype.Card
public import Mathlib.Data.ZMod.Basic
public import Mathlib.GroupTheory.Nilpotent
public import Mathlib.GroupTheory.QuotientGroup.Defs
public import Mathlib.GroupTheory.QuotientGroup.Finite
public import Mathlib.LinearAlgebra.Matrix.Rank
public import Mathlib.MeasureTheory.Integral.Lebesgue.Basic
public import Mathlib.NumberTheory.Padics.PadicNumbers
public import Mathlib.NumberTheory.Padics.RingHoms
public import Mathlib.Order.Filter.Ultrafilter.Basic
public import Mathlib.RingTheory.DedekindDomain.Basic
public import Mathlib.RingTheory.Flat.Basic
public import Mathlib.Topology.Algebra.Constructions
public import Mathlib.Topology.Instances.Matrix
public import Mathlib.Topology.MetricSpace.Basic
public import Mathlib.Topology.Separation.Basic
public import Mathlib.Topology.Algebra.Group.Basic
public import Mathlib.Topology.UniformSpace.Cauchy
import Mathlib.Tactic.Ring

@[expose] public section

namespace IntegralMTBrauer

open scoped MeasureTheory

/-! ## Pure Definitions and Strengthened C97 Application Interfaces

This module holds ONLY pure definitions and typed external-input structures (ZERO imports from
`Proofs/*` or `C97/*`), so `comparator/Challenge.lean` and `Paper/Statements.lean` share exact
definitions without any proof-module leakage into the challenge interface. -/

/-! ### 1. Finite Shannon Entropy and Cyclic Torus Primitives (`v1` lines 2046--2089) -/

/-- Fiber of a finite reading `X : Ω → α` at value `a : α`. -/
def readingFiber {Ω α : Type*} [Fintype Ω] [DecidableEq α] (X : Ω → α) (a : α) : Finset Ω :=
  Finset.univ.filter (fun ω => X ω = a)

/-- Empirical probability `p_X(a) = |X⁻¹(a)| / |Ω|` on a uniform finite space `Ω`. -/
noncomputable def readingProb {Ω α : Type*} [Fintype Ω] [DecidableEq α] (X : Ω → α) (a : α) : ℝ :=
  ((readingFiber X a).card : ℝ) / (Fintype.card Ω : ℝ)

/-- Exact finite Shannon entropy `H(X) = - ∑_a p_X(a) log p_X(a)` (in nats). -/
noncomputable def shannonH {Ω α : Type*} [Fintype Ω] [Fintype α] [DecidableEq α]
    (X : Ω → α) : ℝ :=
  - Finset.univ.sum (fun a : α => readingProb X a * Real.log (readingProb X a))

/-- Cyclic Lee distance `min (a - b).val (b - a).val` on `ZMod N`. -/
def torusCoordDist {N : ℕ} (a b : ZMod N) : ℕ :=
  min (a - b).val (b - a).val

/-- Cyclic `L∞` distance `max_i torusCoordDist (x i) (y i)` on the finite torus `Fin k → ZMod N`. -/
def torusDist {k N : ℕ} (x y : Fin k → ZMod N) : ℕ :=
  Finset.univ.sup (fun i => torusCoordDist (x i) (y i))

/-- Coordinatewise box index `(x i).val / L₀ : ZMod Q` on `Fin k → ZMod (Q * L₀)`. -/
def torusBoxIdx {k : ℕ} (L₀ Q : ℕ) (x : Fin k → ZMod (Q * L₀)) : Fin k → ZMod Q :=
  fun i => ((x i).val / L₀ : ℕ)

/-- Single-copy inverse-transpose column shear on `ZMod N × (Fin n → ZMod N)`:
`(x, y) ↦ (x - ∑ i, (a i : ZMod N) * y i, y)` (`v1` lines 1436--1474, M §9.2d). -/
def colShearOne {n N : ℕ} (a : Fin n → ℤ) :
    ZMod N × (Fin n → ZMod N) → ZMod N × (Fin n → ZMod N) :=
  fun p => (p.1 - ∑ i : Fin n, (a i : ZMod N) * p.2 i, p.2)

/-- Two-copy inverse-transpose column shear on two real copies of `ZMod N × (Fin n → ZMod N)`. -/
def colShearTwo {n N : ℕ} (a : Fin n → ℤ) :
    (ZMod N × (Fin n → ZMod N)) × (ZMod N × (Fin n → ZMod N)) →
      (ZMod N × (Fin n → ZMod N)) × (ZMod N × (Fin n → ZMod N)) :=
  Prod.map (colShearOne a) (colShearOne a)

/-- Coordinatewise box reading `ZMod (Q * L) × (Fin n → ZMod (Q * L)) → ZMod Q × (Fin n → ZMod Q)`. -/
def colBoxProd {n : ℕ} (L Q : ℕ) :
    ZMod (Q * L) × (Fin n → ZMod (Q * L)) → ZMod Q × (Fin n → ZMod Q) :=
  fun p => (((p.1.val / L : ℕ) : ZMod Q), fun i => (((p.2 i).val / L : ℕ) : ZMod Q))

/-- Two-copy coordinatewise box reading on `(ZMod (Q * L) × (Fin n → ZMod (Q * L)))²`. -/
def colBoxProdTwo {n : ℕ} (L Q : ℕ) :
    (ZMod (Q * L) × (Fin n → ZMod (Q * L))) × (ZMod (Q * L) × (Fin n → ZMod (Q * L))) →
      (ZMod Q × (Fin n → ZMod Q)) × (ZMod Q × (Fin n → ZMod Q)) :=
  Prod.map (colBoxProd L Q) (colBoxProd L Q)

/-- Outside arithmetic-tensor-cloud grading interface for a prescribed finite torus
`Fin (2 * d) → ZMod (Q m * L₀ m)` and annihilator subgroup `H m` at scale `rScale m`.
Includes `hRuleB0_quotient_zero` (any pure quotient reading `qRead ∘ mk` carries zero fiber
size, strictly generalizing constant-reading vanishing and ruling out clipped-entropy
statistics `min(log |H|, shannonH R) / rScale`). -/
structure WireTorusGradingData
    (W : WireOrderSystem) (AUmodΔ : W.Obj) (J_mod_Δ : W.State AUmodΔ) (d : ℕ)
    (L₀ Q : ℕ → ℕ) (hL₀ : ∀ m, 0 < L₀ m) (hQ : ∀ m, 0 < Q m)
    (H : ∀ m, AddSubgroup (Fin (2 * d) → ZMod (Q m * L₀ m)))
    (rScale : ℕ → ℝ) where
  hH_logCard_tendsto :
    Filter.Tendsto
      (fun m => Real.log ((@Fintype.card (H m) (by
        have : NeZero (Q m * L₀ m) := ⟨(Nat.mul_pos (hQ m) (hL₀ m)).ne'⟩
        classical exact inferInstance) : ℝ)) / rScale m)
      Filter.atTop (nhds (W.logCard AUmodΔ))
  gradedSize : ∀ (m : ℕ)
    (_σ : ((Fin (2 * d) → ZMod (Q m * L₀ m)) ⧸ H m) → (Fin (2 * d) → ZMod (Q m * L₀ m)))
    {α : Type} [Fintype α] [DecidableEq α]
    (_R : (Fin (2 * d) → ZMod (Q m * L₀ m)) → α), ℝ
  C_conv : ℝ
  hC_conv : 0 ≤ C_conv
  C_read : ℝ
  hC_read_pos : 0 < C_read
  /-- **General Rule B₀ (Pure Quotient / Unread Statistics Grade to Zero):**
  for any section `σ` and any reading `qRead ∘ mk` factoring through the quotient `L_m ⧸ H_m`
  (in particular, the constant reading), the fiber grading is `0`, ruling out both constant
  gradings and quotient-blind clipped entropy `min(log |H|, shannonH R) / rScale`! -/
  hRuleB0_quotient_zero :
    ∀ (m : ℕ)
      (σ : ((Fin (2 * d) → ZMod (Q m * L₀ m)) ⧸ H m) → (Fin (2 * d) → ZMod (Q m * L₀ m))),
      (∀ z, QuotientAddGroup.mk (s := H m) (σ z) = z) →
      ∀ {γ : Type} [Fintype γ] [DecidableEq γ]
        (qRead : ((Fin (2 * d) → ZMod (Q m * L₀ m)) ⧸ H m) → γ),
        gradedSize m σ (fun x => qRead (QuotientAddGroup.mk x)) = 0
  /-- **General Rule A (Nonexpansive Grading Contraction for ANY two finite readings on `L_m`
  using the same section `σ`):** -/
  hRuleA_grading_contraction :
    ∀ (m : ℕ)
      (σ : ((Fin (2 * d) → ZMod (Q m * L₀ m)) ⧸ H m) → (Fin (2 * d) → ZMod (Q m * L₀ m))),
      (∀ z, QuotientAddGroup.mk (s := H m) (σ z) = z) →
      ∀ {α β : Type} [Fintype α] [Fintype β] [DecidableEq α] [DecidableEq β]
        (R₁ : (Fin (2 * d) → ZMod (Q m * L₀ m)) → α)
        (R₂ : (Fin (2 * d) → ZMod (Q m * L₀ m)) → β),
        let _ : NeZero (Q m * L₀ m) := ⟨(Nat.mul_pos (hQ m) (hL₀ m)).ne'⟩
        ∃ (inp₁ inp₂ : BusemannCloudInput) (d₁₂ : ℝ),
          inp₁.t = C_read / Real.sqrt (rScale m) ∧
          inp₂.t = C_read / Real.sqrt (rScale m) ∧
          inp₁.L_P = shannonH (fun x => (R₁ x, R₂ x)) ∧
          inp₂.L_P = shannonH (fun x => (R₁ x, R₂ x)) ∧
          inp₁.L_Q = shannonH R₂ ∧
          inp₂.L_Q = shannonH R₁ ∧
          d₁₂ ≤ inp₁.dist + inp₂.dist ∧
          |gradedSize m σ R₁ - gradedSize m σ R₂| ≤ C_conv * d₁₂
  /-- **General Rule B (Grading ANY Split Product Reading `(qRead, h)` using section `σ`):** -/
  hRuleB_split_product :
    ∀ (m : ℕ)
      (σ : ((Fin (2 * d) → ZMod (Q m * L₀ m)) ⧸ H m) → (Fin (2 * d) → ZMod (Q m * L₀ m)))
      (hσ : ∀ z, QuotientAddGroup.mk (s := H m) (σ z) = z)
      {γ : Type} [Fintype γ] [DecidableEq γ]
      (qRead : ((Fin (2 * d) → ZMod (Q m * L₀ m)) ⧸ H m) → γ)
      [Fintype (γ × H m)] [DecidableEq (γ × H m)],
      gradedSize m σ
        (fun x : Fin (2 * d) → ZMod (Q m * L₀ m) =>
          ((qRead (QuotientAddGroup.mk x),
            ⟨x - σ (QuotientAddGroup.mk x), by
              have hq : QuotientAddGroup.mk (s := H m) (σ (QuotientAddGroup.mk x)) =
                  QuotientAddGroup.mk (s := H m) x := hσ _
              rw [QuotientAddGroup.eq] at hq
              have : -(σ (QuotientAddGroup.mk x)) + x = x - σ (QuotientAddGroup.mk x) := by abel
              rwa [← this]⟩) : γ × H m)) =
      Real.log ((@Fintype.card (H m) (by
        have : NeZero (Q m * L₀ m) := ⟨(Nat.mul_pos (hQ m) (hL₀ m)).ne'⟩
        classical exact inferInstance) : ℝ)) / rScale m
  markerSize_m : ℕ → ℝ
  hmarkerSize_tendsto : Filter.Tendsto markerSize_m Filter.atTop (nhds (W.size J_mod_Δ))
  eps_box : ℕ → ℝ
  heps_box_tendsto : Filter.Tendsto eps_box Filter.atTop (nhds 0)
  hRuleC_marker_box :
    ∀ (m : ℕ)
      (σ : ((Fin (2 * d) → ZMod (Q m * L₀ m)) ⧸ H m) → (Fin (2 * d) → ZMod (Q m * L₀ m))),
      (∀ z, QuotientAddGroup.mk (s := H m) (σ z) = z) →
      let _ : NeZero (Q m) := ⟨(hQ m).ne'⟩
      |markerSize_m m - gradedSize m σ (torusBoxIdx (k := 2 * d) (L₀ m) (Q m))| ≤ eps_box m

/-- Prescribed-Torus Quotient Separation Data extending `WireTorusGradingData` with eventual
separation gap and scale divergence (`quotient_hot_of_prescribed_torus`). -/
structure PrescribedTorusSeparationData
    (W : WireOrderSystem) (AUmodΔ : W.Obj) (J_mod_Δ : W.State AUmodΔ) (d : ℕ)
    (L₀ Q : ℕ → ℕ) (hL₀ : ∀ m, 0 < L₀ m) (hQ : ∀ m, 0 < Q m)
    (H : ∀ m, AddSubgroup (Fin (2 * d) → ZMod (Q m * L₀ m)))
    (rScale : ℕ → ℝ) extends
    WireTorusGradingData W AUmodΔ J_mod_Δ d L₀ Q hL₀ hQ H rScale where
  hH_sep_eventually : ∃ m₁ : ℕ, ∀ m : ℕ, m₁ ≤ m → ∀ h ∈ H m, h ≠ 0 → L₀ m < torusDist h 0
  hrScale_pos_eventually : ∃ m₂ : ℕ, ∀ m : ℕ, m₂ ≤ m → 0 < rScale m
  hrScale_tendsto : ∀ R : ℝ, ∃ m₀ : ℕ, ∀ m, m₀ ≤ m → R ≤ rScale m

/-- Normalized subgroup log-cardinality `Real.log |H| / r`, helper bound once to avoid
repeated typeclass elaboration inside `ε`-arguments. -/
noncomputable def subgroupLogCardRatio
    {k N : ℕ} (hN : 0 < N)
    (H : AddSubgroup (Fin k → ZMod N)) (r : ℝ) : ℝ :=
  haveI : NeZero N := ⟨hN.ne'⟩
  letI : Fintype H := by classical exact inferInstance
  Real.log (Fintype.card H : ℝ) / r

/-- Pre-quotient source-marker reading and universal quotient-grading system on the source object
`AU : W.Obj` over the torus `L_m = Fin (2 * d) → ZMod (Q m * L₀ m)` — defined BEFORE choosing
any quotient `q : W.Hom AU G` or annihilator subgroup `H m ⊆ L_m` (`v1` lines 2046--2089). -/
structure PreQuotientSourceMarkerGrading
    (W : WireOrderSystem) (AU : W.Obj) (d : ℕ)
    (L₀ Q : ℕ → ℕ) (hL₀ : ∀ m, 0 < L₀ m) (hQ : ∀ m, 0 < Q m)
    (rScale : ℕ → ℝ) where
  quotGrade : ∀ (m : ℕ)
    (H : AddSubgroup (Fin (2 * d) → ZMod (Q m * L₀ m)))
    (_σ : ((Fin (2 * d) → ZMod (Q m * L₀ m)) ⧸ H) → (Fin (2 * d) → ZMod (Q m * L₀ m)))
    {α : Type} [Fintype α] [DecidableEq α]
    (_R : (Fin (2 * d) → ZMod (Q m * L₀ m)) → α), ℝ
  C_conv : ℝ
  hC_conv : 0 ≤ C_conv
  C_read : ℝ
  hC_read_pos : 0 < C_read
  hRuleB0_quotient_zero :
    ∀ (m : ℕ)
      (H : AddSubgroup (Fin (2 * d) → ZMod (Q m * L₀ m)))
      (σ : ((Fin (2 * d) → ZMod (Q m * L₀ m)) ⧸ H) → (Fin (2 * d) → ZMod (Q m * L₀ m))),
      (∀ z, QuotientAddGroup.mk (s := H) (σ z) = z) →
      ∀ {γ : Type} [Fintype γ] [DecidableEq γ]
        (qRead : ((Fin (2 * d) → ZMod (Q m * L₀ m)) ⧸ H) → γ),
        quotGrade m H σ (fun x => qRead (QuotientAddGroup.mk x)) = 0
  hRuleA_grading_contraction :
    ∀ (m : ℕ)
      (H : AddSubgroup (Fin (2 * d) → ZMod (Q m * L₀ m)))
      (σ : ((Fin (2 * d) → ZMod (Q m * L₀ m)) ⧸ H) → (Fin (2 * d) → ZMod (Q m * L₀ m))),
      (∀ z, QuotientAddGroup.mk (s := H) (σ z) = z) →
      ∀ {α β : Type} [Fintype α] [Fintype β] [DecidableEq α] [DecidableEq β]
        (R₁ : (Fin (2 * d) → ZMod (Q m * L₀ m)) → α)
        (R₂ : (Fin (2 * d) → ZMod (Q m * L₀ m)) → β),
        let _ : NeZero (Q m * L₀ m) := ⟨(Nat.mul_pos (hQ m) (hL₀ m)).ne'⟩
        ∃ (inp₁ inp₂ : BusemannCloudInput) (d₁₂ : ℝ),
          inp₁.t = C_read / Real.sqrt (rScale m) ∧
          inp₂.t = C_read / Real.sqrt (rScale m) ∧
          inp₁.L_P = shannonH (fun x => (R₁ x, R₂ x)) ∧
          inp₂.L_P = shannonH (fun x => (R₁ x, R₂ x)) ∧
          inp₁.L_Q = shannonH R₂ ∧
          inp₂.L_Q = shannonH R₁ ∧
          d₁₂ ≤ inp₁.dist + inp₂.dist ∧
          |quotGrade m H σ R₁ - quotGrade m H σ R₂| ≤ C_conv * d₁₂
  hRuleB_split_product :
    ∀ (m : ℕ)
      (H : AddSubgroup (Fin (2 * d) → ZMod (Q m * L₀ m)))
      (σ : ((Fin (2 * d) → ZMod (Q m * L₀ m)) ⧸ H) → (Fin (2 * d) → ZMod (Q m * L₀ m)))
      (hσ : ∀ z, QuotientAddGroup.mk (s := H) (σ z) = z)
      {γ : Type} [Fintype γ] [DecidableEq γ]
      (qRead : ((Fin (2 * d) → ZMod (Q m * L₀ m)) ⧸ H) → γ)
      [Fintype (γ × H)] [DecidableEq (γ × H)],
      quotGrade m H σ
        (fun x : Fin (2 * d) → ZMod (Q m * L₀ m) =>
          ((qRead (QuotientAddGroup.mk x),
            ⟨x - σ (QuotientAddGroup.mk x), by
              have hq : QuotientAddGroup.mk (s := H) (σ (QuotientAddGroup.mk x)) =
                  QuotientAddGroup.mk (s := H) x := hσ _
              rw [QuotientAddGroup.eq] at hq
              have : -(σ (QuotientAddGroup.mk x)) + x = x - σ (QuotientAddGroup.mk x) := by abel
              rwa [← this]⟩) : γ × H)) =
      subgroupLogCardRatio (Nat.mul_pos (hQ m) (hL₀ m)) H (rScale m)
  SourceAlpha : W.State AU → ℕ → Type
  instFinAlpha : ∀ X m, Fintype (SourceAlpha X m)
  instDecAlpha : ∀ X m, DecidableEq (SourceAlpha X m)
  sourceRead : ∀ (X : W.State AU) (m : ℕ), (Fin (2 * d) → ZMod (Q m * L₀ m)) → SourceAlpha X m

/-- Bad-phase predicate at sample `ω` and phase `φ`: some packet `ι : Fin 2` and test `f : FIdx`
is discarded (`1 ≤ disc`) or has error strictly exceeding `τ / P`. -/
def coupledBadPhase {Ω Φ FIdx : Type*}
    (disc err : Ω → Φ → Fin 2 → FIdx → ℝ) (τ P : ℝ) (ω : Ω) (φ : Φ) : Prop :=
  ∃ (ι : Fin 2) (f : FIdx), 1 ≤ disc ω φ ι f ∨ τ / P < err ω φ ι f

/-- Total bad-phase weight at sample `ω`, written as an explicit finite sum of indicators so
measurability is immediate on any measurable space `Ω`. -/
noncomputable def coupledBadMass {Ω Φ FIdx : Type*} [Fintype Φ]
    (wΦ : Ω → Φ → ℝ) (disc err : Ω → Φ → Fin 2 → FIdx → ℝ) (τ P : ℝ) (ω : Ω) : ℝ :=
  ∑ φ : Φ, @ite ℝ (coupledBadPhase disc err τ P ω φ) (Classical.propDecidable _) (wΦ ω φ) 0

/-- Coupled success event on the SAME general sample space `Ω`: samples whose bad-phase mass is
strictly below `τ` (so `(coupledSucc)ᶜ = { ω | τ ≤ coupledBadMass ω }`). -/
def coupledSucc {Ω Φ FIdx : Type*} [Fintype Φ]
    (wΦ : Ω → Φ → ℝ) (disc err : Ω → Φ → Fin 2 → FIdx → ℝ) (τ P : ℝ) : Set Ω :=
  { ω : Ω | coupledBadMass wΦ disc err τ P ω < τ }

/-- Total per-phase aggregate cost across both packets (`ι : Fin 2`) and the entire prescribed
finite test list (`f : FIdx`), with per-test window scale `P_f f` and normalization `R_f f`. -/
noncomputable def totalPhaseCost {Ω Φ FIdx : Type*} [Fintype FIdx]
    (disc testEval : Ω → Φ → Fin 2 → FIdx → ℝ)
    (testTarget : Φ → FIdx → ℝ)
    (P_f R_f : FIdx → ℝ) (ω : Ω) (φ : Φ) : ℝ :=
  ∑ ι : Fin 2, ∑ f : FIdx,
    (disc ω φ ι f + P_f f * |testEval ω φ ι f - testTarget φ f| / R_f f)

/-- Phase-averaged total cost `T(ω)` at sample `ω`. -/
noncomputable def avgPhaseCost {Ω Φ FIdx : Type*} [Fintype Φ] [Fintype FIdx]
    (wΦ : Ω → Φ → ℝ)
    (disc testEval : Ω → Φ → Fin 2 → FIdx → ℝ)
    (testTarget : Φ → FIdx → ℝ)
    (P_f R_f : FIdx → ℝ) (ω : Ω) : ℝ :=
  ∑ φ : Φ, wΦ ω φ * totalPhaseCost disc testEval testTarget P_f R_f ω φ

/-- Bounded aggregate cost coordinate `C(ω) := min 1 (4 * T(ω)) ∈ [0, 1]`. -/
noncomputable def boundedPhaseCost {Ω Φ FIdx : Type*} [Fintype Φ] [Fintype FIdx]
    (wΦ : Ω → Φ → ℝ)
    (disc testEval : Ω → Φ → Fin 2 → FIdx → ℝ)
    (testTarget : Φ → FIdx → ℝ)
    (P_f R_f : FIdx → ℝ) (ω : Ω) : ℝ :=
  min 1 (4 * avgPhaseCost wΦ disc testEval testTarget P_f R_f ω)

/-- Window-exclusion-ready success event on the SAME general sample space `Ω`:
`{ ω : Ω | boundedPhaseCost ... ω < τ }` (strict `< τ` so at `τ = 1`, `C < 1` prevents clipping
from turning a discarded test into success). -/
def windowSucc {Ω Φ FIdx : Type*} [Fintype Φ] [Fintype FIdx]
    (wΦ : Ω → Φ → ℝ)
    (disc testEval : Ω → Φ → Fin 2 → FIdx → ℝ)
    (testTarget : Φ → FIdx → ℝ)
    (P_f R_f : FIdx → ℝ) (τ : ℝ) : Set Ω :=
  { ω : Ω | boundedPhaseCost wΦ disc testEval testTarget P_f R_f ω < τ }

/-- Stage-independent paired-quotient centering constant `C₃`. -/
noncomputable def stageC3 (h_cap M_len A_err : ℝ) : ℝ :=
  max (2 * M_len / h_cap) (A_err * Real.sqrt (2 / h_cap))

/-- Stage-independent paired-quotient offset `D ≥ 1`. -/
noncomputable def stageD (h_cap K_scale J_order M_len : ℝ) : ℝ :=
  1 + (2 * K_scale * J_order + 4 * M_len) / h_cap

/-- Stage-`j` two-point support radius `L'_j ≥ 1`. -/
noncomputable def stageL' (h_cap K_scale J_order M_len L_j : ℝ) (j : ℕ) : ℝ :=
  max 1 (Real.sqrt ((4 / h_cap) * L_j ^ 2 +
    (j : ℝ) ^ 2 * stageD h_cap K_scale J_order M_len + 4 * (j : ℝ) * M_len / h_cap))

/-- Stage-`j` two-point row-count multiplier `q'_j`. -/
noncomputable def stageQ' (h_cap L_j q_j : ℝ) : ℝ :=
  12 * L_j * q_j / h_cap

/-- Stage-`j` prescribed test tolerance `τ_j ∈ (0, 1]`, fixed before sampling from `L_sup j, q_star j`. -/
noncomputable def stageTau (h_cap K_scale J_order M_len L_j q_j : ℝ) (j : ℕ) : ℝ :=
  min 1 (1 / (96 * stageL' h_cap K_scale J_order M_len L_j j *
    (1 + stageQ' h_cap L_j q_j) * (j : ℝ) ^ 2))

/-- Stage-`j` internal window accuracy `x_j = (1 / j) / (2 * √(1 / h_cap))`. -/
noncomputable def stageXiIn (h_cap : ℝ) (j : ℕ) : ℝ :=
  (1 / (j : ℝ)) / (2 * Real.sqrt (1 / h_cap))

/-- Stage-`j` mesh spacing budget `h_cap / (192 * (1 + L_sup j) * j^2)`. -/
noncomputable def stageMeshCap (h_cap L_j : ℝ) (j : ℕ) : ℝ :=
  h_cap / (192 * (1 + L_j) * (j : ℝ) ^ 2)

/-- Stage-`j` physical distance-excess budget `√h_cap / (2 * j)`. -/
noncomputable def stageRemCap (h_cap : ℝ) (j : ℕ) : ℝ :=
  Real.sqrt h_cap / (2 * (j : ℝ))

/-- Transport a `WireOrderSystem` morphism along object equalities `hG : G = G'` and `hH : H = H'`. -/
def WireOrderSystem.castHom (W : WireOrderSystem) {G G' H H' : W.Obj}
    (hG : G = G') (hH : H = H') (f : W.Hom G H) : W.Hom G' H' :=
  hG ▸ hH ▸ f

/-- Concrete bounded-rank mixed-level subquotient sequence at modulus `NSeq m`:
a fixed generator rank `rank : ℕ` (independent of `m`) together with subgroups
`botSub m ≤ topSub m ≤ (Fin rank → ZMod (NSeq m))`, representing the abelian group
`carrier m := (topSub m) ⧸ (botSub m).addSubgroupOf (topSub m)` of generator rank `≤ rank`
and exponent dividing `NSeq m` (finite and of logarithm of order `O(log k_m)` whenever
`0 < NSeq m` and `log (NSeq m) = O(log k_m)`, as in M, Section 5.1, p. 25, extended to
mixed level `NSeq m = 2^{a+b} ℓ_m`). Lives in `Type 0`. -/
structure MixedSubquotSeq (NSeq : ℕ → ℕ) where
  rank : ℕ
  topSub : ∀ m, AddSubgroup (Fin rank → ZMod (NSeq m))
  botSub : ∀ m, AddSubgroup (Fin rank → ZMod (NSeq m))
  hbot_le : ∀ m, botSub m ≤ topSub m

/-- The finite abelian group `topSub m ⧸ (botSub m).addSubgroupOf (topSub m)` at scale `m`. -/
abbrev MixedSubquotSeq.carrier {NSeq : ℕ → ℕ} (G : MixedSubquotSeq NSeq) (m : ℕ) : Type :=
  (G.topSub m) ⧸ (G.botSub m).addSubgroupOf (G.topSub m)

/-- Full ambient rank-`r` sequence `⊤ ⧸ ⊥` on `Fin r → ZMod (NSeq m)`. -/
def MixedSubquotSeq.fullSeq (r : ℕ) (NSeq : ℕ → ℕ) : MixedSubquotSeq NSeq where
  rank := r
  topSub _ := ⊤
  botSub _ := ⊥
  hbot_le _ := bot_le

/-- Canonical isomorphism `(Fin r → ZMod (NSeq m)) ≃+ (MixedSubquotSeq.fullSeq r NSeq).carrier m`. -/
noncomputable def MixedSubquotSeq.fullSeqEquiv (r : ℕ) (NSeq : ℕ → ℕ) (m : ℕ) :
    (Fin r → ZMod (NSeq m)) ≃+ (MixedSubquotSeq.fullSeq r NSeq).carrier m :=
  AddEquiv.ofBijective
    ((QuotientAddGroup.mk' ((⊥ : AddSubgroup (Fin r → ZMod (NSeq m))).addSubgroupOf ⊤)).comp
      { toFun := fun x => ⟨x, trivial⟩
        map_zero' := rfl
        map_add' := fun _ _ => rfl })
    ⟨fun x y h => by
      have h0 : (⟨x, trivial⟩ : (⊤ : AddSubgroup (Fin r → ZMod (NSeq m)))) - ⟨y, trivial⟩ ∈
          (⊥ : AddSubgroup (Fin r → ZMod (NSeq m))).addSubgroupOf ⊤ := by
        have hq := (QuotientAddGroup.eq).mp h
        have hsub : -((⟨x, trivial⟩ : (⊤ : AddSubgroup (Fin r → ZMod (NSeq m))))) + ⟨y, trivial⟩ ∈
            (⊥ : AddSubgroup (Fin r → ZMod (NSeq m))).addSubgroupOf ⊤ := hq
        have hneg := AddSubgroup.neg_mem _ hsub
        simpa [sub_eq_add_neg, add_comm] using hneg
      exact sub_eq_zero.mp (AddSubgroup.mem_bot.mp h0),
     fun z => by
      obtain ⟨⟨x, _⟩, rfl⟩ := QuotientAddGroup.mk'_surjective _ z
      exact ⟨x, rfl⟩⟩

/-- Intermediate subquotient sequence `K m ⧸ botSub m` for `G.botSub m ≤ K m ≤ G.topSub m`. -/
def MixedSubquotSeq.subSeq {NSeq : ℕ → ℕ} (G : MixedSubquotSeq NSeq)
    (K : ∀ m, AddSubgroup (Fin G.rank → ZMod (NSeq m)))
    (hbot : ∀ m, G.botSub m ≤ K m) (_htop : ∀ m, K m ≤ G.topSub m) :
    MixedSubquotSeq NSeq where
  rank := G.rank
  topSub := K
  botSub := G.botSub
  hbot_le := hbot

/-- Canonical injective inclusion `(G.subSeq K hbot htop).carrier m ↪ G.carrier m`. -/
def MixedSubquotSeq.subIncl {NSeq : ℕ → ℕ} (G : MixedSubquotSeq NSeq)
    (K : ∀ m, AddSubgroup (Fin G.rank → ZMod (NSeq m)))
    (hbot : ∀ m, G.botSub m ≤ K m) (htop : ∀ m, K m ≤ G.topSub m) (m : ℕ) :
    (G.subSeq K hbot htop).carrier m →+ G.carrier m :=
  QuotientAddGroup.lift ((G.botSub m).addSubgroupOf (K m))
    ((QuotientAddGroup.mk' ((G.botSub m).addSubgroupOf (G.topSub m))).comp
      (AddSubgroup.inclusion (htop m)))
    (fun x hx => by
      change QuotientAddGroup.mk' ((G.botSub m).addSubgroupOf (G.topSub m)) ⟨x.1, htop m x.2⟩ = 0
      exact (QuotientAddGroup.eq_zero_iff _).mpr hx)

/-- Quotient subquotient sequence `topSub m ⧸ K m` for `G.botSub m ≤ K m ≤ G.topSub m`. -/
def MixedSubquotSeq.quotSeq {NSeq : ℕ → ℕ} (G : MixedSubquotSeq NSeq)
    (K : ∀ m, AddSubgroup (Fin G.rank → ZMod (NSeq m)))
    (_hbot : ∀ m, G.botSub m ≤ K m) (htop : ∀ m, K m ≤ G.topSub m) :
    MixedSubquotSeq NSeq where
  rank := G.rank
  topSub := G.topSub
  botSub := K
  hbot_le := htop

/-- Canonical surjective quotient map `G.carrier m ↠ (G.quotSeq K hbot htop).carrier m`. -/
def MixedSubquotSeq.quotMk {NSeq : ℕ → ℕ} (G : MixedSubquotSeq NSeq)
    (K : ∀ m, AddSubgroup (Fin G.rank → ZMod (NSeq m)))
    (hbot : ∀ m, G.botSub m ≤ K m) (htop : ∀ m, K m ≤ G.topSub m) (m : ℕ) :
    G.carrier m →+ (G.quotSeq K hbot htop).carrier m :=
  QuotientAddGroup.lift ((G.botSub m).addSubgroupOf (G.topSub m))
    (QuotientAddGroup.mk' ((K m).addSubgroupOf (G.topSub m)))
    (fun _ hx => (QuotientAddGroup.eq_zero_iff _).mpr (hbot m hx))

/-- Preimage ambient subgroup in `Fin G.rank → ZMod (NSeq m)` corresponding to `(f m).ker`. -/
def MixedSubquotSeq.kerSub {NSeq : ℕ → ℕ} {G H : MixedSubquotSeq NSeq}
    (f : ∀ m, G.carrier m →+ H.carrier m) (m : ℕ) :
    AddSubgroup (Fin G.rank → ZMod (NSeq m)) :=
  ((f m).ker.comap (QuotientAddGroup.mk' ((G.botSub m).addSubgroupOf (G.topSub m)))).map
    (G.topSub m).subtype

theorem MixedSubquotSeq.bot_le_kerSub {NSeq : ℕ → ℕ} {G H : MixedSubquotSeq NSeq}
    (f : ∀ m, G.carrier m →+ H.carrier m) (m : ℕ) :
    G.botSub m ≤ G.kerSub f m := by
  intro y hy
  refine ⟨⟨y, G.hbot_le m hy⟩, ?_, rfl⟩
  change f m (QuotientAddGroup.mk' ((G.botSub m).addSubgroupOf (G.topSub m)) ⟨y, G.hbot_le m hy⟩) = 0
  have h0 : QuotientAddGroup.mk' ((G.botSub m).addSubgroupOf (G.topSub m)) ⟨y, G.hbot_le m hy⟩ = 0 :=
    (QuotientAddGroup.eq_zero_iff (⟨y, G.hbot_le m hy⟩ : G.topSub m)).mpr hy
  rw [h0, map_zero]

theorem MixedSubquotSeq.kerSub_le_top {NSeq : ℕ → ℕ} {G H : MixedSubquotSeq NSeq}
    (f : ∀ m, G.carrier m →+ H.carrier m) (m : ℕ) :
    G.kerSub f m ≤ G.topSub m := by
  rintro _ ⟨x, _, rfl⟩
  exact x.2

/-- Kernel subquotient sequence `(f m).ker` realized directly as a `MixedSubquotSeq NSeq`. -/
def MixedSubquotSeq.kerSeq {NSeq : ℕ → ℕ} {G H : MixedSubquotSeq NSeq}
    (f : ∀ m, G.carrier m →+ H.carrier m) : MixedSubquotSeq NSeq :=
  G.subSeq (G.kerSub f) (G.bot_le_kerSub f) (G.kerSub_le_top f)

/-- Canonical kernel inclusion `(G.kerSeq f).carrier m ↪ G.carrier m`. -/
def MixedSubquotSeq.kerIncl {NSeq : ℕ → ℕ} {G H : MixedSubquotSeq NSeq}
    (f : ∀ m, G.carrier m →+ H.carrier m) (m : ℕ) :
    (G.kerSeq f).carrier m →+ G.carrier m :=
  G.subIncl (G.kerSub f) (G.bot_le_kerSub f) (G.kerSub_le_top f) m

/-- Measurement-independent realization of bounded-rank mixed-level subquotient sequences
(`MixedSubquotSeq NSeq`, generator rank bounded uniformly and logarithm of order `O(log k_m)`)
and homomorphism sequences into a limiting `WireOrderSystem`, formalizing M, Section 5.1
(pp. 25--28) extended to mixed level `NSeq m = 2^{a+b} ℓ_m`. -/
structure FiniteWireSeqRealization (W : WireOrderSystem) (kSeq : ℕ → ℝ) (NSeq : ℕ → ℕ) where
  realObj : MixedSubquotSeq NSeq → W.Obj
  realHom : ∀ {G H : MixedSubquotSeq NSeq}, (∀ m, G.carrier m →+ H.carrier m) →
    W.Hom (realObj G) (realObj H)
  realHom_id : ∀ G : MixedSubquotSeq NSeq,
    realHom (fun m => AddMonoidHom.id (G.carrier m)) = W.idHom (realObj G)
  realHom_comp : ∀ {G H K : MixedSubquotSeq NSeq}
    (f : ∀ m, G.carrier m →+ H.carrier m) (g : ∀ m, H.carrier m →+ K.carrier m),
    realHom (fun m => (g m).comp (f m)) = W.compHom (realHom g) (realHom f)
  realHom_eventual_eq : ∀ {G H : MixedSubquotSeq NSeq}
    (f g : ∀ m, G.carrier m →+ H.carrier m),
    (∃ m₀ : ℕ, ∀ m, m₀ ≤ m → f m = g m) →
    realHom f = realHom g
  realHom_surj : ∀ {G H : MixedSubquotSeq NSeq}
    (f : ∀ m, G.carrier m →+ H.carrier m),
    (∃ m₀ : ℕ, ∀ m, m₀ ≤ m → Function.Surjective (f m)) →
    W.IsSurj (realHom f)
  realHom_inj : ∀ {G H : MixedSubquotSeq NSeq}
    (f : ∀ m, G.carrier m →+ H.carrier m),
    (∃ m₀ : ℕ, ∀ m, m₀ ≤ m → Function.Injective (f m)) →
    W.IsInj (realHom f)
  realObj_logCard : ∀ (G : MixedSubquotSeq NSeq) (L : ℝ),
    Filter.Tendsto
      (fun m => Real.log (Nat.card (G.carrier m) : ℝ) / Real.log (kSeq m))
      Filter.atTop (nhds L) →
    W.logCard (realObj G) = L
  real_kerObj : ∀ {G H : MixedSubquotSeq NSeq}
    (f : ∀ m, G.carrier m →+ H.carrier m),
    (∃ m₀ : ℕ, ∀ m, m₀ ≤ m → Function.Surjective (f m)) →
    W.kerObj (realHom f) = realObj (G.kerSeq f)
  real_kerState_arrow_iff : ∀ {G H : MixedSubquotSeq NSeq}
    (f : ∀ m, G.carrier m →+ H.carrier m)
    (hf : ∃ m₀ : ℕ, ∀ m, m₀ ≤ m → Function.Surjective (f m))
    (X : W.State (realObj G))
    (Y : W.State (realObj (G.kerSeq f))),
    W.le Y (real_kerObj f hf ▸ W.kerState (realHom f) X) ↔
      W.Arrow (realHom (G.kerIncl f)) Y X

/-- Transport a `FiniteWireSeqRealization` along exact scale/modulus equalities `hk` and `hN`. -/
def FiniteWireSeqRealization.castMod {W : WireOrderSystem} {k₁ k₂ : ℕ → ℝ} {N₁ N₂ : ℕ → ℕ}
    (hk : k₁ = k₂) (hN : N₁ = N₂) (real : FiniteWireSeqRealization W k₁ N₁) :
    FiniteWireSeqRealization W k₂ N₂ :=
  hk ▸ hN ▸ real

/-- `castMod` preserves `realObj` on `fullSeq` across exact rank and modulus equalities. -/
theorem FiniteWireSeqRealization.castMod_realObj_fullSeq
    {W : WireOrderSystem} {k₁ k₂ : ℕ → ℝ} {N₁ N₂ : ℕ → ℕ}
    (hk : k₁ = k₂) (hN : N₁ = N₂) (real : FiniteWireSeqRealization W k₁ N₁)
    {r₁ r₂ : ℕ} (hr : r₁ = r₂) :
    (real.castMod hk hN).realObj (MixedSubquotSeq.fullSeq r₂ N₂) =
      real.realObj (MixedSubquotSeq.fullSeq r₁ N₁) := by
  subst hk; subst hN; subst hr; rfl

/-- Full binary subgroup `K_bin = { x : Fin 2 → ZMod (2^(a+b) * ℓ) | (2^(a+b)) • x = 0 }`. -/
def mixedFullBinSub (a b ℓ : ℕ) : AddSubgroup (Fin 2 → ZMod (2 ^ (a + b) * ℓ)) where
  carrier := { x | (2 ^ (a + b) : ℕ) • x = 0 }
  zero_mem' := by simp
  add_mem' := fun {x y} hx hy => by
    change (2 ^ (a + b) : ℕ) • (x + y) = 0
    rw [smul_add, hx, hy, add_zero]
  neg_mem' := fun {x} hx => by
    change (2 ^ (a + b) : ℕ) • (-x) = 0
    rw [smul_neg, hx, neg_zero]

/-- Clipped low-binary subgroup `Δ_low = { x : Fin 2 → ZMod (2^(a+b) * ℓ) | (2^(min u a)) • x = 0 }`. -/
def mixedLowBinSub (a b u ℓ : ℕ) : AddSubgroup (Fin 2 → ZMod (2 ^ (a + b) * ℓ)) where
  carrier := { x | (2 ^ (min u a) : ℕ) • x = 0 }
  zero_mem' := by simp
  add_mem' := fun {x y} hx hy => by
    change (2 ^ (min u a) : ℕ) • (x + y) = 0
    rw [smul_add, hx, hy, add_zero]
  neg_mem' := fun {x} hx => by
    change (2 ^ (min u a) : ℕ) • (-x) = 0
    rw [smul_neg, hx, neg_zero]

theorem mixedLowBinSub_le_fullBinSub (a b u ℓ : ℕ) :
    mixedLowBinSub a b u ℓ ≤ mixedFullBinSub a b ℓ := by
  intro x hx
  change (2 ^ (min u a) : ℕ) • x = 0 at hx
  change (2 ^ (a + b) : ℕ) • x = 0
  have hle : min u a ≤ a + b := le_trans (min_le_right u a) (Nat.le_add_right a b)
  have hpow : 2 ^ (a + b) = 2 ^ (a + b - min u a) * 2 ^ (min u a) := by
    rw [← pow_add, Nat.sub_add_cancel hle]
  rw [congrArg (· • x) hpow, mul_smul, hx, smul_zero]

/-- Concrete two-copy integral row homomorphism `fullSeq (2 * n) NSeq →+ fullSeq 2 NSeq`
evaluating `x ↦ (∑ i, r_i x_i, ∑ i, r_i x_{n + i})`. -/
noncomputable def rowVecSeqHom {n : ℕ} {NSeq : ℕ → ℕ} (rSeq : ℕ → Fin n → ℤ) (m : ℕ) :
    (MixedSubquotSeq.fullSeq (2 * n) NSeq).carrier m →+
      (MixedSubquotSeq.fullSeq 2 NSeq).carrier m :=
  ((MixedSubquotSeq.fullSeqEquiv 2 NSeq m).toAddMonoidHom.comp
    { toFun := fun x j =>
        if j.1 = 0 then
          Finset.univ.sum fun i : Fin n => (rSeq m i : ZMod (NSeq m)) * x ⟨i.1, by omega⟩
        else
          Finset.univ.sum fun i : Fin n => (rSeq m i : ZMod (NSeq m)) * x ⟨n + i.1, by omega⟩
      map_zero' := by funext j; by_cases hj : j = 0 <;> simp [hj]
      map_add' := fun u v => by
        funext j
        by_cases hj : j = 0 <;> simp [hj, mul_add, Finset.sum_add_distrib] }).comp
    (MixedSubquotSeq.fullSeqEquiv (2 * n) NSeq m).symm.toAddMonoidHom

/-- Concrete direct-sum first injection `fullSeq (2 * n) NSeq →+ fullSeq (2 * n + 2) NSeq`
sending `x ↦ (x, 0)`. -/
noncomputable def rowInlSeqHom {n : ℕ} {NSeq : ℕ → ℕ} (m : ℕ) :
    (MixedSubquotSeq.fullSeq (2 * n) NSeq).carrier m →+
      (MixedSubquotSeq.fullSeq (2 * n + 2) NSeq).carrier m :=
  ((MixedSubquotSeq.fullSeqEquiv (2 * n + 2) NSeq m).toAddMonoidHom.comp
    { toFun := fun x k => if h : k.1 < 2 * n then x ⟨k.1, h⟩ else 0
      map_zero' := by funext k; by_cases hk : k.1 < 2 * n <;> simp [hk]
      map_add' := fun u v => by funext k; by_cases hk : k.1 < 2 * n <;> simp [hk] }).comp
    (MixedSubquotSeq.fullSeqEquiv (2 * n) NSeq m).symm.toAddMonoidHom

/-- Concrete integral row-shear automorphism `fullSeq (2 * n + 2) NSeq →+ fullSeq (2 * n + 2) NSeq`
sending `(x, y) ↦ (x, y + r x)` on both real copies simultaneously. -/
noncomputable def rowShearSeqHom {n : ℕ} {NSeq : ℕ → ℕ} (rSeq : ℕ → Fin n → ℤ) (m : ℕ) :
    (MixedSubquotSeq.fullSeq (2 * n + 2) NSeq).carrier m →+
      (MixedSubquotSeq.fullSeq (2 * n + 2) NSeq).carrier m :=
  ((MixedSubquotSeq.fullSeqEquiv (2 * n + 2) NSeq m).toAddMonoidHom.comp
    { toFun := fun z k =>
        if k.1 = 2 * n then
          z k + Finset.univ.sum fun i : Fin n => (rSeq m i : ZMod (NSeq m)) * z ⟨i.1, by omega⟩
        else if k.1 = 2 * n + 1 then
          z k + Finset.univ.sum fun i : Fin n => (rSeq m i : ZMod (NSeq m)) * z ⟨n + i.1, by omega⟩
        else z k
      map_zero' := by
        funext k
        by_cases h1 : k.1 = 2 * n <;> by_cases h2 : k.1 = 2 * n + 1 <;> simp [h1, h2]
      map_add' := fun u v => by
        funext k
        by_cases h1 : k.1 = 2 * n
        · simp [h1, mul_add, Finset.sum_add_distrib]; ring
        · by_cases h2 : k.1 = 2 * n + 1
          · simp [h2, mul_add, Finset.sum_add_distrib]; ring
          · simp [h1, h2] }).comp
    (MixedSubquotSeq.fullSeqEquiv (2 * n + 2) NSeq m).symm.toAddMonoidHom

/-- Concrete direct-sum second projection `fullSeq (2 * n + 2) NSeq →+ fullSeq 2 NSeq`
sending `(x, y) ↦ y`. -/
noncomputable def rowProjSeqHom {n : ℕ} {NSeq : ℕ → ℕ} (m : ℕ) :
    (MixedSubquotSeq.fullSeq (2 * n + 2) NSeq).carrier m →+
      (MixedSubquotSeq.fullSeq 2 NSeq).carrier m :=
  ((MixedSubquotSeq.fullSeqEquiv 2 NSeq m).toAddMonoidHom.comp
    { toFun := fun z j => z ⟨2 * n + j.1, by omega⟩
      map_zero' := by funext j; rfl
      map_add' := fun u v => by funext j; rfl }).comp
    (MixedSubquotSeq.fullSeqEquiv (2 * n + 2) NSeq m).symm.toAddMonoidHom

/-- Concrete direct-sum first projection `fullSeq (2 * n + 2) NSeq →+ fullSeq (2 * n) NSeq`
sending `(x, y) ↦ x` (definitionally identical to `C97_RowFlagShearAndBinary.rowFstSeqHom`). -/
noncomputable def rowFstSeqHom' {n : ℕ} {NSeq : ℕ → ℕ} (m : ℕ) :
    (MixedSubquotSeq.fullSeq (2 * n + 2) NSeq).carrier m →+
      (MixedSubquotSeq.fullSeq (2 * n) NSeq).carrier m :=
  ((MixedSubquotSeq.fullSeqEquiv (2 * n) NSeq m).toAddMonoidHom.comp
    { toFun := fun z i => z ⟨i.1, by omega⟩
      map_zero' := by funext i; rfl
      map_add' := fun u v => by funext i; rfl }).comp
    (MixedSubquotSeq.fullSeqEquiv (2 * n + 2) NSeq m).symm.toAddMonoidHom

/-- Diagonal weight-shift lattice matrix `D_lat = diag(2^{s_w} I_n, 1)` on `Fin n ⊕ Unit`
(definitionally identical to `C97_RowFlagShearAndBinary.weightShiftDiag`). -/
noncomputable def weightShiftDiag' (n s_w : ℕ) : Matrix (Fin n ⊕ Unit) (Fin n ⊕ Unit) ℝ :=
  Matrix.diagonal (Sum.elim (fun _ => (2 : ℝ) ^ s_w) (fun _ => (1 : ℝ)))

/-- Inverse diagonal weight-shift matrix `D_lat⁻¹ = diag(2^{-s_w} I_n, 1)` on `Fin n ⊕ Unit`
(definitionally identical to `C97_RowFlagShearAndBinary.weightShiftDiagInv`). -/
noncomputable def weightShiftDiagInv' (n s_w : ℕ) : Matrix (Fin n ⊕ Unit) (Fin n ⊕ Unit) ℝ :=
  Matrix.diagonal (Sum.elim (fun _ => ((2 : ℝ) ^ s_w)⁻¹) (fun _ => (1 : ℝ)))

/-- Block lower-triangular row-shear matrix `S(f) = [[I_n, 0], [f, 1]]` on `Fin n ⊕ Unit`
(definitionally identical to `C97_RowFlagShearAndBinary.rowShearMat`). -/
def rowShearMat' {n : ℕ} (f : Fin n → ℝ) : Matrix (Fin n ⊕ Unit) (Fin n ⊕ Unit) ℝ :=
  Matrix.of fun p q =>
    match p, q with
    | Sum.inl i, Sum.inl j => if i = j then 1 else 0
    | Sum.inl _, Sum.inr _ => 0
    | Sum.inr _, Sum.inl j => f j
    | Sum.inr _, Sum.inr _ => 1

/-- Concrete single-column homomorphism `fullSeq 2 NSeq →+ fullSeq (2 * n) NSeq` induced by a
single integral column `b_k : Fin n → ℤ` on both real copies. -/
noncomputable def singleColSeqHom {n : ℕ} {NSeq : ℕ → ℕ} (vSeq : ℕ → Fin n → ℤ) (m : ℕ) :
    (MixedSubquotSeq.fullSeq 2 NSeq).carrier m →+
      (MixedSubquotSeq.fullSeq (2 * n) NSeq).carrier m :=
  ((MixedSubquotSeq.fullSeqEquiv (2 * n) NSeq m).toAddMonoidHom.comp
    { toFun := fun c i =>
        if h : i.1 < n then (vSeq m ⟨i.1, h⟩ : ZMod (NSeq m)) * c 0
        else (vSeq m ⟨i.1 - n, by omega⟩ : ZMod (NSeq m)) * c 1
      map_zero' := by funext i; by_cases h : i.1 < n <;> simp [h]
      map_add' := fun u w => by funext i; by_cases h : i.1 < n <;> simp [h, mul_add] }).comp
    (MixedSubquotSeq.fullSeqEquiv 2 NSeq m).symm.toAddMonoidHom

/-- Concrete direct-sum first injection `fullSeq 2 NSeq →+ fullSeq (2 + 2 * n) NSeq`
(definitionally identical to `C97_ColumnGraphArrow.colInlSeqHom`). -/
noncomputable def colInlSeqHom' {n : ℕ} {NSeq : ℕ → ℕ} (m : ℕ) :
    (MixedSubquotSeq.fullSeq 2 NSeq).carrier m →+
      (MixedSubquotSeq.fullSeq (2 + 2 * n) NSeq).carrier m :=
  ((MixedSubquotSeq.fullSeqEquiv (2 + 2 * n) NSeq m).toAddMonoidHom.comp
    { toFun := fun u k => if h : k.1 < 2 then u ⟨k.1, h⟩ else 0
      map_zero' := by funext k; by_cases hk : k.1 < 2 <;> simp only [hk, ↓reduceDIte, Pi.zero_apply]
      map_add' := fun a b => by
        funext k; by_cases hk : k.1 < 2 <;> simp only [hk, ↓reduceDIte, Pi.add_apply, add_zero] }).comp
    (MixedSubquotSeq.fullSeqEquiv 2 NSeq m).symm.toAddMonoidHom

/-- Concrete direct-sum first projection `fullSeq (2 + 2 * n) NSeq →+ fullSeq 2 NSeq`
(definitionally identical to `C97_ColumnGraphArrow.colFstSeqHom`). -/
noncomputable def colFstSeqHom' {n : ℕ} {NSeq : ℕ → ℕ} (m : ℕ) :
    (MixedSubquotSeq.fullSeq (2 + 2 * n) NSeq).carrier m →+
      (MixedSubquotSeq.fullSeq 2 NSeq).carrier m :=
  ((MixedSubquotSeq.fullSeqEquiv 2 NSeq m).toAddMonoidHom.comp
    { toFun := fun z j => z ⟨j.1, by omega⟩
      map_zero' := by funext j; rfl
      map_add' := fun _ _ => by funext j; rfl }).comp
    (MixedSubquotSeq.fullSeqEquiv (2 + 2 * n) NSeq m).symm.toAddMonoidHom

/-- Concrete direct-sum second projection `fullSeq (2 + 2 * n) NSeq →+ fullSeq (2 * n) NSeq`
(definitionally identical to `C97_ColumnGraphArrow.colSndSeqHom`). -/
noncomputable def colSndSeqHom' {n : ℕ} {NSeq : ℕ → ℕ} (m : ℕ) :
    (MixedSubquotSeq.fullSeq (2 + 2 * n) NSeq).carrier m →+
      (MixedSubquotSeq.fullSeq (2 * n) NSeq).carrier m :=
  ((MixedSubquotSeq.fullSeqEquiv (2 * n) NSeq m).toAddMonoidHom.comp
    { toFun := fun z i => z ⟨2 + i.1, by omega⟩
      map_zero' := by funext i; rfl
      map_add' := fun _ _ => by funext i; rfl }).comp
    (MixedSubquotSeq.fullSeqEquiv (2 + 2 * n) NSeq m).symm.toAddMonoidHom

/-- Concrete column graph-shear automorphism `fullSeq (2 + 2 * n) NSeq →+ fullSeq (2 + 2 * n) NSeq`
(definitionally identical to `C97_ColumnGraphArrow.colGraphShearSeqHom`). -/
noncomputable def colGraphShearSeqHom' {n : ℕ} {NSeq : ℕ → ℕ}
    (cSeq : ℕ → Fin n → ℤ) (m : ℕ) :
    (MixedSubquotSeq.fullSeq (2 + 2 * n) NSeq).carrier m →+
      (MixedSubquotSeq.fullSeq (2 + 2 * n) NSeq).carrier m :=
  ((MixedSubquotSeq.fullSeqEquiv (2 + 2 * n) NSeq m).toAddMonoidHom.comp
    { toFun := fun z k =>
        if h : k.1 < 2 then z k
        else if h1 : k.1 - 2 < n then
          z k + (cSeq m ⟨k.1 - 2, h1⟩ : ZMod (NSeq m)) * z ⟨0, by omega⟩
        else
          z k + (cSeq m ⟨k.1 - 2 - n, by omega⟩ : ZMod (NSeq m)) * z ⟨1, by omega⟩
      map_zero' := by
        funext k
        by_cases h : k.1 < 2
        · simp [h]
        · by_cases h1 : k.1 - 2 < n <;> simp [h, h1]
      map_add' := fun a b => by
        funext k
        by_cases h : k.1 < 2
        · simp only [h, ↓reduceDIte, Pi.add_apply]
        · by_cases h1 : k.1 - 2 < n
          · simp only [h, h1, ↓reduceDIte, Pi.add_apply, mul_add]; ring
          · simp only [h, h1, ↓reduceDIte, Pi.add_apply, mul_add]; ring }).comp
    (MixedSubquotSeq.fullSeqEquiv (2 + 2 * n) NSeq m).symm.toAddMonoidHom

/-- Concrete column graph-subgroup inclusion `i_c := colGraphShear c ∘ colInl : G_2 →+ G_{2+2n}`
(definitionally identical to `C97_ColumnGraphArrow.colGraphInclSeqHom`). -/
noncomputable def colGraphInclSeqHom' {n : ℕ} {NSeq : ℕ → ℕ}
    (cSeq : ℕ → Fin n → ℤ) (m : ℕ) :
    (MixedSubquotSeq.fullSeq 2 NSeq).carrier m →+
      (MixedSubquotSeq.fullSeq (2 + 2 * n) NSeq).carrier m :=
  (colGraphShearSeqHom' (NSeq := NSeq) cSeq m).comp (colInlSeqHom' (n := n) (NSeq := NSeq) m)

/-- Two-copy `L`-torsion digit subgroup `D_L = { x : Fin 2 → ZMod (Q * L) | L • x = 0 }`
(definitionally identical to `C97_BoxWireModel.digitTorsionSubgroup 2 Q L`). -/
def colDigitTorsionSub (Q L : ℕ) : AddSubgroup (Fin 2 → ZMod (Q * L)) where
  carrier := { x | L • x = 0 }
  zero_mem' := by simp
  add_mem' := fun {a b} ha hb => by
    change L • (a + b) = 0
    rw [smul_add, ha, hb, add_zero]
  neg_mem' := fun {a} ha => by
    change L • (-a) = 0
    rw [smul_neg, ha, neg_zero]

/-- Dimension identity for mixed-level decomposition (`v1` lines 1034--1048). -/
lemma mixedPad_dim_eq {a b ℓ j : ℕ} (ha : a ≤ j) (hb : b ≤ j) :
    2 ^ (j - a) * (2 ^ (a + b) * ℓ * 2 ^ (j - b)) = 2 ^ (2 * j) * ℓ := by
  have h1 : 2 ^ (j - a) * (2 ^ (a + b) * ℓ * 2 ^ (j - b)) =
      (2 ^ (j - a) * 2 ^ (a + b) * 2 ^ (j - b)) * ℓ := by ring
  rw [h1, ← pow_add, ← pow_add]
  congr 2; omega

/-- **Exact Mixed-Level Decomposition Equivalence (`v1` lines 1034--1048):**
For `a ≤ j`, `b ≤ j`, `0 < ℓ`, and `N = 2^(a+b) * ℓ`, decomposes `Fin (2^(2*j) * ℓ)` into
`(low-pad q, retained mixed coordinate v₀ : Fin N, high-pad t)` via
`(q, v₀, t) ↦ q + 2^(j - a) * (v₀ + N * t)`. -/
def mixedPadDecomp (a b ℓ j : ℕ) (ha : a ≤ j) (hb : b ≤ j) (hℓ : 0 < ℓ) :
    Fin (2 ^ (2 * j) * ℓ) ≃ Fin (2 ^ (j - a)) × Fin (2 ^ (a + b) * ℓ) × Fin (2 ^ (j - b)) where
  toFun i :=
    let L := 2 ^ (j - a)
    let N := 2 ^ (a + b) * ℓ
    let hL : 0 < L := Nat.pow_pos Nat.zero_lt_two
    let hN : 0 < N := Nat.mul_pos (Nat.pow_pos Nat.zero_lt_two) hℓ
    (⟨i.1 % L, Nat.mod_lt _ hL⟩,
     ⟨(i.1 / L) % N, Nat.mod_lt _ hN⟩,
     ⟨(i.1 / L) / N, by
       have hlt : i.1 < L * (N * 2 ^ (j - b)) := by
         rw [mixedPad_dim_eq ha hb]; exact i.2
       have h1 : i.1 / L < N * 2 ^ (j - b) := Nat.div_lt_of_lt_mul hlt
       exact Nat.div_lt_of_lt_mul h1⟩)
  invFun p :=
    let L := 2 ^ (j - a)
    let N := 2 ^ (a + b) * ℓ
    ⟨p.1.1 + L * (p.2.1.1 + N * p.2.2.1), by
      rw [← mixedPad_dim_eq ha hb]
      have h1 : p.2.1.1 + N * p.2.2.1 + 1 ≤ N * 2 ^ (j - b) := by
        have hlt1 := p.2.1.2
        have hlt2 := p.2.2.2
        have : p.2.2.1 + 1 ≤ 2 ^ (j - b) := hlt2
        calc p.2.1.1 + N * p.2.2.1 + 1 ≤ N + N * p.2.2.1 := by omega
          _ = N * (p.2.2.1 + 1) := by ring
          _ ≤ N * 2 ^ (j - b) := Nat.mul_le_mul_left N this
      have h2 := p.1.2
      calc p.1.1 + L * (p.2.1.1 + N * p.2.2.1)
          < L + L * (p.2.1.1 + N * p.2.2.1) := Nat.add_lt_add_right h2 _
        _ = L * (p.2.1.1 + N * p.2.2.1 + 1) := by ring
        _ ≤ L * (N * 2 ^ (j - b)) := Nat.mul_le_mul_left L h1⟩
  left_inv i := by
    apply Fin.ext
    dsimp only
    rw [Nat.mod_add_div, Nat.mod_add_div]
  right_inv p := by
    rcases p with ⟨q, v₀, t⟩
    have hL : 0 < 2 ^ (j - a) := Nat.pow_pos Nat.zero_lt_two
    have hN : 0 < 2 ^ (a + b) * ℓ := Nat.mul_pos (Nat.pow_pos Nat.zero_lt_two) hℓ
    apply Prod.ext
    · apply Fin.ext; dsimp only
      rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt q.2]
    · apply Prod.ext
      · apply Fin.ext; dsimp only
        rw [Nat.add_mul_div_left _ _ hL, Nat.div_eq_of_lt q.2, zero_add,
          Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt v₀.2]
      · apply Fin.ext; dsimp only
        rw [Nat.add_mul_div_left _ _ hL, Nat.div_eq_of_lt q.2, zero_add,
          Nat.add_mul_div_left _ _ hN, Nat.div_eq_of_lt v₀.2, zero_add]

/-- Level-extension map `j ↦ j + 1` on mixed pads (`v1` lines 1034--1048):
`(d₋, i, d₊) ↦ d₋ + 2 * i + 2^(2*j+1) * ℓ * d₊`. -/
def mixedPadExtend (ℓ j : ℕ) (p : Fin 2 × Fin (2 ^ (2 * j) * ℓ) × Fin 2) :
    Fin (2 ^ (2 * (j + 1)) * ℓ) :=
  ⟨p.1.1 + 2 * p.2.1.1 + 2 ^ (2 * j + 1) * ℓ * p.2.2.1, by
    have hd1 : p.1.1 < 2 := p.1.2
    have hi : p.2.1.1 + 1 ≤ 2 ^ (2 * j) * ℓ := p.2.1.2
    have hd2 : p.2.2.1 + 1 ≤ 2 := p.2.2.2
    have hdim1 : 2 * (2 ^ (2 * j) * ℓ) = 2 ^ (2 * j + 1) * ℓ := by
      rw [pow_succ]; ring
    have hdim2 : 2 ^ (2 * j + 1) * ℓ * 2 = 2 ^ (2 * (j + 1)) * ℓ := by
      have : 2 * (j + 1) = (2 * j + 1) + 1 := by omega
      rw [this, pow_succ]; ring
    calc p.1.1 + 2 * p.2.1.1 + 2 ^ (2 * j + 1) * ℓ * p.2.2.1
        < 2 + 2 * p.2.1.1 + 2 ^ (2 * j + 1) * ℓ * p.2.2.1 := by omega
      _ = 2 * (p.2.1.1 + 1) + 2 ^ (2 * j + 1) * ℓ * p.2.2.1 := by ring
      _ ≤ 2 * (2 ^ (2 * j) * ℓ) + 2 ^ (2 * j + 1) * ℓ * p.2.2.1 := by omega
      _ = 2 ^ (2 * j + 1) * ℓ * (p.2.2.1 + 1) := by rw [hdim1]; ring
      _ ≤ 2 ^ (2 * j + 1) * ℓ * 2 := Nat.mul_le_mul_left _ hd2
      _ = 2 ^ (2 * (j + 1)) * ℓ := hdim2⟩

/-- Controlled cyclic translation permutation `(w, u) ↦ (w, u + Q w)` on `W × U`
(`v1` Section 4.1, Lemma 4.1, lines 832--845). -/
def controlledTransEquiv {W U : Type*} [AddCommGroup U] (Q : W → U) : W × U ≃ W × U where
  toFun p := (p.1, p.2 + Q p.1)
  invFun p := (p.1, p.2 - Q p.1)
  left_inv p := by ext <;> simp
  right_inv p := by ext <;> simp

/-- Permutation matrix of the controlled translation `(w, u) ↦ (w, u + Q w)` on `W × U`
(rows indexed by input `(w, u)`, columns indexed by output `(w', u')`). -/
def controlledTransMatrix {W U : Type*} [DecidableEq W] [DecidableEq U] [AddCommGroup U]
    (𝕜 : Type*) [Semiring 𝕜] (Q : W → U) : Matrix (W × U) (W × U) 𝕜 :=
  Matrix.of fun i j => if j = controlledTransEquiv Q i then 1 else 0

/-- Whole-word factorized cloud input for Lemma 4.1 (`lem:mixed-refine`, `v1` lines 827--865):
replaces the bare `hh_UQ_sum : h_UQ_sum = -t * L_Q` premise of `BusemannCloudInput` with a finite
whole-word sequence `(WSeq k, PValSeq k, USeq k)` carrying balanced finite partitions `PSeq k` and
`QSeq k` into a finite abelian register `USeq k` (including the cyclic case), a predictor
`predFromP k : PValSeq k → USeq k` **factoring through `PSeq k`**, and an exceptional whole-word
set `ESeq k` with `|ESeq k| / |WSeq k| → 0`. Lean proves both ordinary and relative-permutation
normalized rank bounds `≤ |ESeq k| / |WSeq k| → 0` (with exact cancellation of `|USeq k|`) and
specializes two separated universal laws on `evalControl : (∀ k, WSeq k → USeq k) → ℝ`:
1. `hTemplate_control`: any predictor factoring through `PSeq` evaluates to `-t * L_Q`;
2. `hA_secB3_rank_inv`: any two control sequences with vanishing normalized permutation difference
   rank have equal `evalControl` value (`A` §B3).
External accounting: identifying `L_P, L_Q` as limiting entropy rates, `evalControl`,
`hTemplate_control`, `hA_secB3_rank_inv`, `hh_U`, `h_subadd`, `h_prod`, and `h_prop_D6` (`A` §B3,
§D3, Prop. D.6) remain external hypotheses. -/
structure WholeWordFactorizedBusemannInput where
  L_P : ℝ
  L_Q : ℝ
  hL_P : 0 ≤ L_P
  hL_Q : 0 ≤ L_Q
  t : ℝ
  ht : 0 ≤ t
  dist : ℝ
  hdist_nonneg : 0 ≤ dist
  h_U : ℝ
  h_UQ_sum : ℝ
  h_joint : ℝ
  h_P_Q : ℝ
  hh_U : h_U = -t * L_Q
  /-- Finite whole-word space `WSeq k`, partition alphabet `PValSeq k`, and finite abelian register
  `USeq k` (`AddCommGroup`, including the cyclic case), all finite and nonempty. -/
  WSeq : ℕ → Type
  PValSeq : ℕ → Type
  USeq : ℕ → Type
  instDecW : ∀ k, DecidableEq (WSeq k)
  instDecPVal : ∀ k, DecidableEq (PValSeq k)
  instDecU : ∀ k, DecidableEq (USeq k)
  instAddU : ∀ k, AddCommGroup (USeq k)
  instFinW : ∀ k, Fintype (WSeq k)
  instFinPVal : ∀ k, Fintype (PValSeq k)
  instFinU : ∀ k, Fintype (USeq k)
  hW_pos : ∀ k, 0 < (instFinW k).card
  hU_pos : ∀ k, 0 < (instFinU k).card
  /-- Whole-word statistics `PSeq k` and `QSeq k`, each balanced (equal fiber sizes on `WSeq k`). -/
  PSeq : ∀ k, WSeq k → PValSeq k
  QSeq : ∀ k, WSeq k → USeq k
  hP_balanced : ∀ k, ∃ cP : ℕ, ∀ y : PValSeq k,
    let _ := instFinW k; let _ := instDecPVal k
    (Finset.univ.filter (fun w : WSeq k => PSeq k w = y)).card = cP
  hQ_balanced : ∀ k, ∃ cQ : ℕ, ∀ u : USeq k,
    let _ := instFinW k; let _ := instDecU k
    (Finset.univ.filter (fun w : WSeq k => QSeq k w = u)).card = cQ
  /-- Predictor factoring explicitly through `PSeq k`: on `WSeq k`, the predicted value is
  `fun w => predFromP k (PSeq k w)`. -/
  predFromP : ∀ k, PValSeq k → USeq k
  /-- Exceptional whole-word set `ESeq k ⊆ WSeq k` off which `QSeq k w = predFromP k (PSeq k w)`,
  with vanishing fraction `|ESeq k| / |WSeq k| → 0`. -/
  ESeq : ∀ k, Finset (WSeq k)
  hagree : ∀ k (w : WSeq k), w ∉ ESeq k → QSeq k w = predFromP k (PSeq k w)
  hfrac_zero : Filter.Tendsto
    (fun k =>
      let _ := instFinW k
      ((ESeq k).card : ℝ) / (Fintype.card (WSeq k) : ℝ))
    Filter.atTop (nhds 0)
  /-- Cloud-limit Busemann evaluation `FSeq ↦ h_x(U + F)` on arbitrary finite-word control
  sequences `FSeq : ∀ k, WSeq k → USeq k`. -/
  evalControl : (∀ k, WSeq k → USeq k) → ℝ
  hh_UQ_eq : h_UQ_sum = evalControl QSeq
  /-- Template control (`v1` line 836): translation by ANY predictor factoring through `PSeq`
  fixes `x = r_P(t) ⊗ r_U(t)`, evaluating to `-t * L_Q`. -/
  hTemplate_control : ∀ (pred : ∀ k, PValSeq k → USeq k),
    evalControl (fun k w => pred k (PSeq k w)) = -t * L_Q
  /-- Paper `A` §B3 rank-invariance (`v1` lines 837--840): ANY two control sequences whose
  normalized permutation difference rank vanishes in the cloud limit yield the same value of
  `evalControl`. -/
  hA_secB3_rank_inv : ∀ (FSeq GSeq : ∀ k, WSeq k → USeq k),
    Filter.Tendsto
      (fun k =>
        let _ := instDecW k; let _ := instDecU k; let _ := instAddU k
        let _ := instFinW k; let _ := instFinU k
        ((controlledTransMatrix ℚ (FSeq k) - controlledTransMatrix ℚ (GSeq k)).rank : ℝ) /
          (Fintype.card (WSeq k × USeq k) : ℝ))
      Filter.atTop (nhds 0) →
    evalControl FSeq = evalControl GSeq
  h_subadd : h_joint ≤ h_U + h_UQ_sum
  h_prod : h_joint = -t * L_Q + h_P_Q
  h_prop_D6 : dist ^ 2 ≤ t ^ 2 * L_P + t ^ 2 * L_Q + 2 * t * h_P_Q

/-- Single fixed-scale Lemma 4.2 pad-restriction data (`v1` Section 4.2, lines 1135--1265):
fixes `PadPt`, `CappedPt`, `BinPt`, the restriction `rho` (uniquely pinned as the limit of
`approx j` via `hApprox_tendsto` + `hcappedDist_eq_zero`), the nested and direct binary readings
`binProj : CappedPt → BinPt` and `binRes : PadPt → BinPt`, asymmetric normalized binary defect
`binDef : BinPt → BinPt → ℝ`, binary length `binLen : BinPt → ℝ`, and fixed-scale Lipschitz/energy
bounds `Lip_f, J_f, Lip_res, J_res` BEFORE any macroscopic limit (replacing fixed-scale
`hApprox_bin`). Preserved verbatim so `MixedTransportInputC97.padMacro` keeps its
exact binary-only domain. -/
structure MixedPadScaleData where
  ℓ : ℕ
  m : ℕ
  hℓ : 3 ≤ ℓ
  hm : 0 < m
  PadPt : Type
  CappedPt : Type
  BinPt : Type
  padDist : PadPt → PadPt → ℝ
  cappedDist : CappedPt → CappedPt → ℝ
  hcappedDist_eq_zero : ∀ x y, cappedDist x y = 0 → x = y
  hcappedDist_nonneg : ∀ x y, 0 ≤ cappedDist x y
  hcappedDist_symm : ∀ x y, cappedDist x y = cappedDist y x
  hcappedDist_tri : ∀ x y z, cappedDist x z ≤ cappedDist x y + cappedDist y z
  Unimod : Type
  padTensor : PadPt → PadPt → PadPt
  cappedTensor : CappedPt → CappedPt → CappedPt
  padAct : Unimod → PadPt → PadPt
  cappedAct : Unimod → CappedPt → CappedPt
  binProj : CappedPt → BinPt
  binRes : PadPt → BinPt
  binDef : BinPt → BinPt → ℝ
  binLen : BinPt → ℝ
  hbinDef_nonneg : ∀ u v, 0 ≤ binDef u v
  hbin_len_diff : ∀ u v, binLen v - binLen u = binDef u v - binDef v u
  rho : PadPt → CappedPt
  approx : ℕ → PadPt → CappedPt
  hApprox_tendsto : ∀ v : PadPt, ∀ ε : ℝ, 0 < ε →
    ∃ J₀ : ℕ, ∀ j : ℕ, J₀ ≤ j → cappedDist (approx j v) (rho v) ≤ ε
  hApprox_nonexp : ∀ (j : ℕ) (u v : PadPt),
    cappedDist (approx j u) (approx j v) ≤ padDist u v
  hApprox_tensor : ∀ (u v : PadPt), ∀ ε : ℝ, 0 < ε →
    ∃ J₀ : ℕ, ∀ j : ℕ, J₀ ≤ j →
      cappedDist (approx j (padTensor u v)) (cappedTensor (rho u) (rho v)) ≤ ε
  hApprox_equiv : ∀ (g : Unimod) (v : PadPt), ∀ ε : ℝ, 0 < ε →
    ∃ J₀ : ℕ, ∀ j : ℕ, J₀ ≤ j →
      cappedDist (approx j (padAct g v)) (cappedAct g (rho v)) ≤ ε
  Lip_f : ℝ
  J_f : ℝ
  hLip_f : 0 ≤ Lip_f
  hJ_f : 0 ≤ J_f
  Lip_res : ℝ
  J_res : ℝ
  J_F : ℕ → ℝ
  J_PF : ℕ → ℝ
  J_sep : ℕ → ℝ
  sigma : ℕ → ℝ
  hsigma_tendsto : ∀ ε : ℝ, 0 < ε → ∃ J₀ : ℕ, ∀ j : ℕ, J₀ ≤ j → sigma j ≤ ε
  hLip_from_nonexp : ∀ j : ℕ, Lip_res ≤ Lip_f + sigma j
  hJ_sep_tendsto : ∀ ε : ℝ, 0 < ε → ∃ J₀ : ℕ, ∀ j : ℕ, J₀ ≤ j → |J_sep j - J_f| ≤ ε
  hJ_diff_trunc : ∀ ε : ℝ, 0 < ε → ∃ J₀ : ℕ, ∀ j : ℕ, J₀ ≤ j → |J_F j - J_sep j| ≤ ε
  hGrading_noninc : ∀ j : ℕ, J_PF j ≤ J_F j
  hLSC : ∀ L : ℝ,
    (∀ ε : ℝ, 0 < ε → ∃ J₀ : ℕ, ∀ j : ℕ, J₀ ≤ j → J_PF j ≤ L + ε) →
    J_res ≤ L

/-- Scale-indexed macroscopic-order Lemma 4.2 family (`v1` lines 987--997, 1141--1145):
binds a family `scale : ℕ → MixedPadScaleData` to a nonempty family `Admissible` of scale
sequences `x : ∀ s, (scale s).PadPt` where BOTH two-sided normalized binary defects between
`(scale s).binProj ((scale s).rho (x s))` and `(scale s).binRes (x s)` — on THAT scale's exact
uniquely-pinned limit `(scale s).rho` — are bounded eventually by a vanishing envelope `δ s → 0`
(while fixed-scale nonexpansiveness, tensor/action equivariance, `Lip_res ≤ Lip_f`, and
`J_res ≤ J_f` hold at every scale `s` BEFORE the macroscopic limit). -/
structure MixedPadMacroFamilyInput where
  scale : ℕ → MixedPadScaleData
  Admissible : (∀ s : ℕ, (scale s).PadPt) → Prop
  hAdmissible_nonempty : ∃ x : ∀ s : ℕ, (scale s).PadPt, Admissible x
  hMacro_bin_defect_bound :
    ∀ x : ∀ s : ℕ, (scale s).PadPt, Admissible x →
      ∃ (δ : ℕ → ℝ),
        Filter.Tendsto δ Filter.atTop (nhds 0) ∧
        ∃ s₀ : ℕ, ∀ s : ℕ, s₀ ≤ s →
          (scale s).binDef ((scale s).binProj ((scale s).rho (x s))) ((scale s).binRes (x s)) ≤ δ s ∧
          (scale s).binDef ((scale s).binRes (x s)) ((scale s).binProj ((scale s).rho (x s))) ≤ δ s

/-- Refined fixed-scale Lemma 4.2 pad-restriction data (`v1` lines 1158, 1206--1265), projecting
to `MixedPadScaleData` with the SAME `rho`, `binProj`, `binRes`, `binDef`, and `binLen` without
changing `MixedTransportInputC97.padMacro`:
1. Replaces `hApprox_tensor` / `hApprox_equiv` (which pre-referenced `rho`) with finite-cutoff
   `hApprox_tensor_fin`, `hApprox_equiv_fin`, `1`-Lipschitz `cappedTensor`, and isometric
   `cappedAct` (`rho` remains supplied with `hApprox_tendsto`, uniquely pinned as the limit of
   `approx j`);
2. Replaces bare `hsigma_tendsto` with `v1:1206` polynomial-carry `hsigma_v1_poly_carry` (deriving
   `sigma j → 0` in Lean; `Lip_res ≤ Lip_f` uses `hLip_from_nonexp` + `sigma → 0`, while `v1:1263`
   notes direct contraction suffices for `Lip` and `sigma` is needed for energy);
3. Replaces bare `hJ_diff_trunc` (and any free scalar `delta_core`) with actual compact-core +
   nonnegative cusp-tail energy decomposition `J_F j = E_F Y j + T_F Y j`,
   `J_sep j = E_sep Y j + T_sep Y j` (`T_F, T_sep ≥ 0`, `v1:1158`), fixed-height core convergence
   `∀ Y > 0, |E_F Y j - E_sep Y j| → 0`, and `Y < j^2` raw `v1:1217--1225` collar + strip-tail
   bounds on `T_F Y j` and `T_sep Y j` (fixing `Y > 0` BEFORE letting `j → ∞` at fixed scale,
   BEFORE any macroscopic limit). -/
structure V1MixedPadScaleData where
  ℓ : ℕ
  m : ℕ
  T : ℝ
  hℓ : 3 ≤ ℓ
  hm : 0 < m
  hT : 0 < T
  PadPt : Type
  CappedPt : Type
  BinPt : Type
  padDist : PadPt → PadPt → ℝ
  cappedDist : CappedPt → CappedPt → ℝ
  hcappedDist_eq_zero : ∀ x y, cappedDist x y = 0 → x = y
  hcappedDist_nonneg : ∀ x y, 0 ≤ cappedDist x y
  hcappedDist_symm : ∀ x y, cappedDist x y = cappedDist y x
  hcappedDist_tri : ∀ x y z, cappedDist x z ≤ cappedDist x y + cappedDist y z
  Unimod : Type
  padTensor : PadPt → PadPt → PadPt
  cappedTensor : CappedPt → CappedPt → CappedPt
  hcappedTensor_lip : ∀ x₁ x₂ y₁ y₂ : CappedPt,
    cappedDist (cappedTensor x₁ y₁) (cappedTensor x₂ y₂) ≤
      cappedDist x₁ x₂ + cappedDist y₁ y₂
  padAct : Unimod → PadPt → PadPt
  cappedAct : Unimod → CappedPt → CappedPt
  hcappedAct_isom : ∀ (g : Unimod) (x y : CappedPt),
    cappedDist (cappedAct g x) (cappedAct g y) = cappedDist x y
  binProj : CappedPt → BinPt
  binRes : PadPt → BinPt
  binDef : BinPt → BinPt → ℝ
  binLen : BinPt → ℝ
  hbinDef_nonneg : ∀ u v, 0 ≤ binDef u v
  hbin_len_diff : ∀ u v, binLen v - binLen u = binDef u v - binDef v u
  rho : PadPt → CappedPt
  approx : ℕ → PadPt → CappedPt
  hApprox_tendsto : ∀ v : PadPt, ∀ ε : ℝ, 0 < ε →
    ∃ J₀ : ℕ, ∀ j : ℕ, J₀ ≤ j → cappedDist (approx j v) (rho v) ≤ ε
  hApprox_nonexp : ∀ (j : ℕ) (u v : PadPt),
    cappedDist (approx j u) (approx j v) ≤ padDist u v
  hApprox_tensor_fin : ∀ (u v : PadPt), ∀ ε : ℝ, 0 < ε →
    ∃ J₀ : ℕ, ∀ j : ℕ, J₀ ≤ j →
      cappedDist (approx j (padTensor u v)) (cappedTensor (approx j u) (approx j v)) ≤ ε
  hApprox_equiv_fin : ∀ (g : Unimod) (v : PadPt), ∀ ε : ℝ, 0 < ε →
    ∃ J₀ : ℕ, ∀ j : ℕ, J₀ ≤ j →
      cappedDist (approx j (padAct g v)) (cappedAct g (approx j v)) ≤ ε
  Lip_f : ℝ
  J_f : ℝ
  hLip_f : 0 ≤ Lip_f
  hJ_f : 0 ≤ J_f
  Lip_res : ℝ
  J_res : ℝ
  J_F : ℕ → ℝ
  J_PF : ℕ → ℝ
  J_sep : ℕ → ℝ
  sigma : ℕ → ℝ
  hsigma_nn : ∀ j : ℕ, 0 ≤ sigma j
  C_sig : ℝ
  C_e : ℝ
  c_e : ℝ
  hC_sig : 0 ≤ C_sig
  hC_e : 0 ≤ C_e
  hc_e : 0 < c_e
  /-- Exact `v1` line 1206 polynomial-carry perturbation bound (deriving `sigma j → 0` in Lean). -/
  hsigma_v1_poly_carry : ∀ j : ℕ,
    sigma j ≤ C_sig * (1 + 2 * (j : ℝ) ^ 2) *
      (C_e * (Real.exp (-c_e * (j : ℝ)) +
        Real.sqrt ((1 + (j : ℝ) + (m : ℝ) * Real.log (ℓ : ℝ)) *
          (2 : ℝ) ^ (-(j : ℝ) / 2))))
  hLip_from_nonexp : ∀ j : ℕ, Lip_res ≤ Lip_f + sigma j
  hJ_sep_tendsto : ∀ ε : ℝ, 0 < ε → ∃ J₀ : ℕ, ∀ j : ℕ, J₀ ≤ j → |J_sep j - J_f| ≤ ε
  C_collar_raw : ℝ
  C_tail : ℝ
  hC_collar_raw : 0 ≤ C_collar_raw
  hC_tail : 0 ≤ C_tail
  /-- Compact-core (`y ≤ Y`) and nonnegative cusp-tail (`y > Y`) oriented energies (`v1` 1158,
  1213--1246). -/
  E_F : ℝ → ℕ → ℝ
  E_sep : ℝ → ℕ → ℝ
  T_F : ℝ → ℕ → ℝ
  T_sep : ℝ → ℕ → ℝ
  hdecomp : ∀ Y : ℝ, 0 < Y → ∀ j : ℕ,
    J_F j = E_F Y j + T_F Y j ∧ J_sep j = E_sep Y j + T_sep Y j
  hT_nn : ∀ Y : ℝ, 0 < Y → ∀ j : ℕ, 0 ≤ T_F Y j ∧ 0 ≤ T_sep Y j
  /-- Fixed-height compact-core convergence (`v1` 1226--1242, fixing `Y > 0` BEFORE `j → ∞`). -/
  hcore_tendsto : ∀ Y : ℝ, 0 < Y →
    Filter.Tendsto (fun j : ℕ => |E_F Y j - E_sep Y j|) Filter.atTop (nhds 0)
  /-- Eventual `Y < j^2` raw `v1` lines 1217--1225 collar + strip-tail bounds on `T_F` and `T_sep`
  at fixed height `Y > 0` (deriving `|J_F j - J_sep j| ≤ C_tail * Lip_f ^ 2 / Y + ε` and
  `|J_F j - J_sep j| → 0` at fixed scale BEFORE the macroscopic limit). -/
  htail_collar : ∀ Y : ℝ, 0 < Y → ∃ J_Y : ℕ, ∀ j : ℕ, J_Y ≤ j → 1 ≤ j → Y < (j : ℝ) ^ 2 →
    T_F Y j ≤
      (C_collar_raw / ((j : ℝ) ^ 2)) *
        ((Lip_f + sigma j) ^ 2 +
          T ^ 2 * (m : ℝ) * (2 * (j : ℝ) * Real.log 2 + Real.log (ℓ : ℝ))) +
      C_tail * (Lip_f + sigma j) ^ 2 / Y ∧
    T_sep Y j ≤ C_tail * Lip_f ^ 2 / Y
  hGrading_noninc : ∀ j : ℕ, J_PF j ≤ J_F j
  hLSC : ∀ L : ℝ,
    (∀ ε : ℝ, 0 < ε → ∃ J₀ : ℕ, ∀ j : ℕ, J₀ ≤ j → J_PF j ≤ L + ε) →
    J_res ≤ L

/-- Reduced collar constant `C_collar_raw * ((Lip_f + 1)^2 + T^2 * m * (2 * log 2 + log ℓ))`
entering `C97_MixedPadBridge.collar_energy_le_const_div_j` once `sigma j ≤ 1`. -/
noncomputable def V1MixedPadScaleData.collarConst (d : V1MixedPadScaleData) : ℝ :=
  d.C_collar_raw *
    ((d.Lip_f + 1) ^ 2 + d.T ^ 2 * (d.m : ℝ) * (2 * Real.log 2 + Real.log (d.ℓ : ℝ)))

/-- Refined scale-indexed macroscopic-order Lemma 4.2 family (`v1` lines 987--997, 1141--1265),
projecting to `MixedPadMacroFamilyInput` with the exact same `rho`, `binProj`, `binRes`, `binDef`,
`binLen`, and `Admissible`. -/
structure V1MixedPadMacroFamilyInput where
  scale : ℕ → V1MixedPadScaleData
  Admissible : (∀ s : ℕ, (scale s).PadPt) → Prop
  hAdmissible_nonempty : ∃ x : ∀ s : ℕ, (scale s).PadPt, Admissible x
  hMacro_bin_defect_bound :
    ∀ x : ∀ s : ℕ, (scale s).PadPt, Admissible x →
      ∃ (δ : ℕ → ℝ),
        Filter.Tendsto δ Filter.atTop (nhds 0) ∧
        ∃ s₀ : ℕ, ∀ s : ℕ, s₀ ≤ s →
          (scale s).binDef ((scale s).binProj ((scale s).rho (x s))) ((scale s).binRes (x s)) ≤ δ s ∧
          (scale s).binDef ((scale s).binRes (x s)) ((scale s).binProj ((scale s).rho (x s))) ≤ δ s

/-- Strengthened Theorem 4.3 input (`v1` Section 4.3, lines 1711–1861) using ONE prescribed
reading stage `j ≥ 1` at a time (`u = j`, `ξ_out = 1 / j`, `τ_j = stageTau ... j`) on the FULL
original probability space `(SampleSpace m, probMeasure m)` with arbitrary positive stage slack
`stageSlack j ∈ (0, 1]`!
Eliminates ALL uniform `rem m u ξ`, uniform `rhoMesh m`, early-scale `hlen_bounded`, and
all-sample / all-`(u, ξ, τ)` uniformity requirements:
1. Retains the exact full-law `pFail m τ ≤ 1/2` proof via `windowSucc_compl_measure_le` and
   `two_packet_failure_prob_seq_eventually_le_half` (scaled by `1 / stageSlack j` at stage `j`);
2. Requires ONLY that at each fixed stage `j ≥ 1`, eventually in `m`, the exceptional subset of
   unboundedly-successful samples lacking the joint paired-quotient data (with separate
   realization cutoffs `N₀`, physical window accuracy `0 < ε_win ≤ stageXiIn h_cap j`, mean-square
   window bound `≤ (3/2) ε_win^2` [equivalently RMS `≤ √(3/2) ε_win`], per-sample mesh
   `ρ ≤ stageMeshCap ... j`, and excess `η ≤ stageRemCap h_cap j`)
   has outer measure strictly below `ENNReal.ofReal (1 - stageSlack j / 2)` (no measurability
   assumption on the exceptional set, and no uniform lower bound on `stageSlack j > 0`!);
3. Lean extracts one shared sample `ω_m` per large scale `m` via continuity from above + outer
   measure, derives separate `n_a, n_b` from `hinf` and separate phases `φ_a, φ_b`, chains
   `paired_quotient_length_diff_le`, and proves BOTH limiting `WireOrderSystem` size equalities
   via diagonal stage selection `j(m) → ∞` + `hLim_cluster`! -/
structure MixedTransportInputC97 where
  ν : ℝ
  ε_mass : ℝ
  β_minus : ℝ
  hν : 0 < ν
  hε_mass : 0 < ε_mass
  hβ_gt : (3 : ℝ) / 4 < β_minus
  hβ_lt : β_minus < 1
  kSeq : ℕ → ℝ
  hkSeq_tendsto : ∀ M : ℝ, ∃ m₀ : ℕ, ∀ m : ℕ, m₀ ≤ m → M ≤ kSeq m
  δ : ℕ → ℝ
  hδ_pos : ∀ m, 0 < δ m
  hδ_lower : ∃ m₀ : ℕ, ∀ m : ℕ, m₀ ≤ m → (kSeq m) ^ (-(1 : ℝ) / 2 + ε_mass) ≤ δ m
  C_F : ℝ → ℝ
  hC_F : ∀ τ : ℝ, 0 < τ → τ ≤ 1 → 0 < C_F τ
  W : WireOrderSystem
  A : W.Obj
  Packet₁ : ℕ → Type
  Packet₂ : ℕ → Type
  hPacket₁_nonempty : ∀ m, Nonempty (Packet₁ m)
  hPacket₂_nonempty : ∀ m, Nonempty (Packet₂ m)
  limState₁ : (∀ m, Packet₁ m) → W.State A
  limState₂ : (∀ m, Packet₂ m) → W.State A
  H₁ : W.Obj
  H₂ : W.Obj
  H₁' : W.Obj
  H₂' : W.Obj
  incl₁ : W.Hom H₁ A
  incl₂ : W.Hom H₂ A
  incl₁' : W.Hom H₁' A
  incl₂' : W.Hom H₂' A
  hincl₁ : W.IsInj incl₁
  hincl₂ : W.IsInj incl₂
  hincl₁' : W.IsInj incl₁'
  hincl₂' : W.IsInj incl₂'
  len₁ : ∀ m, Packet₁ m → ℝ
  len₁' : ∀ m, Packet₂ m → ℝ
  len₂ : ∀ m, Packet₁ m → ℝ
  len₂' : ∀ m, Packet₂ m → ℝ
  hLim_cluster :
    ∀ (σ₁ : ∀ m, Packet₁ m) (σ₂ : ∀ m, Packet₂ m),
      ∀ (ε : ℝ) (M : ℕ), 0 < ε →
        ∃ m : ℕ, M ≤ m ∧
          |len₁ m (σ₁ m) - W.size (W.restrict incl₁ (limState₁ σ₁))| ≤ ε ∧
          |len₁' m (σ₂ m) - W.size (W.restrict incl₁' (limState₂ σ₂))| ≤ ε ∧
          |len₂ m (σ₁ m) - W.size (W.restrict incl₂ (limState₁ σ₁))| ≤ ε ∧
          |len₂' m (σ₂ m) - W.size (W.restrict incl₂' (limState₂ σ₂))| ≤ ε
  /-- Scale-independent paired-quotient parameters (`v1` Section 4.3): common cap width
  `h_cap > 0`, reading-time ratio bound `K_scale ≥ 1`, quotient-order bound `J_order ≥ 0`,
  length bound `M_len ≥ 0`, and centered-error bound `A_err ≥ 0` (eliminating fixed `C₃`,
  `L_Q1`, `L_Q2` in favor of scale-dependent varying orders `L_a, L_b ∈ [0, J_order]`!). -/
  h_cap : ℝ
  K_scale : ℝ
  J_order : ℝ
  M_len : ℝ
  A_err : ℝ
  hh_cap : 0 < h_cap
  hK_scale : 1 ≤ K_scale
  hJ_order : 0 ≤ J_order
  hM_len : 0 ≤ M_len
  hA_err : 0 ≤ A_err
  L_sup : ℕ → ℝ
  q_star : ℕ → ℝ
  stageSlack : ℕ → ℝ
  hL_sup : ∀ j : ℕ, 1 ≤ j → 0 ≤ L_sup j
  hq_star : ∀ j : ℕ, 1 ≤ j → 0 ≤ q_star j
  hstageSlack : ∀ j : ℕ, 1 ≤ j → 0 < stageSlack j ∧ stageSlack j ≤ 1
  SampleSpace : ℕ → Type
  instMeas : ∀ m, MeasurableSpace (SampleSpace m)
  probMeasure : ∀ m,
    letI := instMeas m
    MeasureTheory.Measure (SampleSpace m)
  instProb : ∀ m,
    letI := instMeas m
    MeasureTheory.IsProbabilityMeasure (probMeasure m)
  emb₁ : ∀ m, SampleSpace m → Packet₁ m
  emb₂ : ∀ m, SampleSpace m → Packet₂ m
  PhaseSpace : ℕ → ℕ → ℝ → Type
  instFinPhase : ∀ m n τ, Fintype (PhaseSpace m n τ)
  TestIdx : ℕ → ℕ → ℝ → Type
  instFinTest : ∀ m n τ, Fintype (TestIdx m n τ)
  wPhase : ∀ m n τ, SampleSpace m → PhaseSpace m n τ → ℝ
  hwPhase_nonneg : ∀ m n τ ω φ, 0 ≤ wPhase m n τ ω φ
  hwPhase_sum : ∀ m n τ ω,
    letI := instFinPhase m n τ
    ∑ φ : PhaseSpace m n τ, wPhase m n τ ω φ = 1
  hwPhase_meas : ∀ m n τ φ,
    letI := instMeas m
    Measurable (fun ω => wPhase m n τ ω φ)
  disc : ∀ m n τ, SampleSpace m → PhaseSpace m n τ → Fin 2 → TestIdx m n τ → ℝ
  /-- Prescribed packet test evaluations fixed BEFORE `hStage_outer_measure`. -/
  testEval : ∀ m n τ, SampleSpace m → PhaseSpace m n τ → Fin 2 → TestIdx m n τ → ℝ
  /-- Prescribed phase-level test targets fixed BEFORE sampling `ω : SampleSpace m`. -/
  testTarget : ∀ m n τ, PhaseSpace m n τ → TestIdx m n τ → ℝ
  /-- Per-test window scaling `P_f f > 0` bounded above by `P_max ≥ 1`, and normalization `R_f f > 0`. -/
  P_f : ∀ m n τ, TestIdx m n τ → ℝ
  R_f : ∀ m n τ, TestIdx m n τ → ℝ
  P_max : ℕ → ℕ → ℝ → ℝ
  hP_f_pos : ∀ m n τ f, 0 < P_f m n τ f
  hR_f_pos : ∀ m n τ f, 0 < R_f m n τ f
  hP_max_ge : ∀ m n τ, 1 ≤ P_max m n τ
  hP_f_le : ∀ m n τ f, P_f m n τ f ≤ P_max m n τ
  hdisc_nonneg : ∀ m n τ ω φ ι f, 0 ≤ disc m n τ ω φ ι f
  hdisc_meas : ∀ m n τ φ ι f,
    letI := instMeas m
    Measurable (fun ω => disc m n τ ω φ ι f)
  htestEval_meas : ∀ m n τ φ ι f,
    letI := instMeas m
    Measurable (fun ω => testEval m n τ ω φ ι f)
  singleBound : ℕ → ℕ → ℝ → ℝ
  hSingle_expect :
    ∀ (m n : ℕ) (τ : ℝ), 1 ≤ kSeq m → 0 < τ → τ ≤ 1 →
      letI := instMeas m
      letI := instFinPhase m n τ
      ∀ (ι : Fin 2) (f : TestIdx m n τ),
        (∫⁻ ω, ENNReal.ofReal (∑ φ : PhaseSpace m n τ,
          wPhase m n τ ω φ * (disc m n τ ω φ ι f +
            |testEval m n τ ω φ ι f - testTarget m n τ φ f| / R_f m n τ f)) ∂(probMeasure m)) ≤
          ENNReal.ofReal (singleBound m n τ)
  hSingle_bound_le :
    ∀ (m n : ℕ) (τ : ℝ), 1 ≤ kSeq m → 0 < τ → τ ≤ 1 →
      letI := instFinTest m n τ
      (8 * (Fintype.card (TestIdx m n τ) : ℝ) * P_max m n τ / τ) * singleBound m n τ ≤
        C_F τ * (kSeq m) ^ (1 - β_minus) / (τ ^ 2 * δ m) *
          (1 / kSeq m + (1 + Real.log (kSeq m)) / (kSeq m) ^ β_minus)
  /-- **One-reading-per-stage outer-measure control on the full original probability law:**
  For each fixed integer stage `j ≥ 1`, let `τ_j := stageTau h_cap K_scale J_order M_len (L_sup j) (q_star j) j`,
  `x_j := stageXiIn h_cap j`, `ρ_cap := stageMeshCap h_cap (L_sup j) j`, and `η_cap := stageRemCap h_cap j`.
  Eventually in `m`, the subset of unboundedly-successful samples `ω ∈ S_inf m τ_j` that FAIL to
  satisfy BOTH paired-quotient comparisons at stage `j` (with separate realization cutoffs `N₀`,
  physical window accuracy `0 < ε_win ≤ x_j`, mean-square window bound `≤ (3/2) ε_win^2`
  [equivalently RMS `≤ √(3/2) ε_win`], mesh `ρ ≤ ρ_cap`, and distance excess `η ≤ η_cap`) has
  outer measure strictly below `ENNReal.ofReal (1 - stageSlack j / 2)`. -/
  hStage_outer_measure :
    ∀ j : ℕ, 1 ≤ j →
      let τ_j := stageTau h_cap K_scale J_order M_len (L_sup j) (q_star j) j
      let x_j := stageXiIn h_cap j
      let ρ_cap := stageMeshCap h_cap (L_sup j) j
      let η_cap := stageRemCap h_cap j
      ∃ M_j : ℕ, ∀ m : ℕ, M_j ≤ m →
        letI := instMeas m
        let S_inf : Set (SampleSpace m) :=
          { ω : SampleSpace m | ∀ N : ℕ, ∃ n : ℕ, N ≤ n ∧
              letI := instFinPhase m n τ_j
              letI := instFinTest m n τ_j
              ω ∈ windowSucc (wPhase m n τ_j) (disc m n τ_j) (testEval m n τ_j)
                (testTarget m n τ_j) (P_f m n τ_j) (R_f m n τ_j) τ_j }
        let Good : SampleSpace m → Prop := fun ω =>
          let componentLaw : ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → Prop := fun U L_z z₁ z₂ ρ η =>
            ∃ (N₀ : ℕ) (ε_win : ℝ),
              0 < ε_win ∧ ε_win ≤ x_j ∧
              ∀ n : ℕ, N₀ ≤ n →
                (letI := instFinPhase m n τ_j
                 letI := instFinTest m n τ_j
                 ω ∈ windowSucc (wPhase m n τ_j) (disc m n τ_j) (testEval m n τ_j)
                   (testTarget m n τ_j) (P_f m n τ_j) (R_f m n τ_j) τ_j) →
                ∃ (winErr₁ winErr₂ : PhaseSpace m n τ_j → ℝ),
                  (∀ φ, 0 ≤ winErr₁ φ) ∧
                  (∀ φ, 0 ≤ winErr₂ φ) ∧
                  (letI := instFinPhase m n τ_j
                   ∑ φ : PhaseSpace m n τ_j, wPhase m n τ_j ω φ * (winErr₁ φ) ^ 2 ≤
                     (3 : ℝ) / 2 * ε_win ^ 2) ∧
                  (letI := instFinPhase m n τ_j
                   ∑ φ : PhaseSpace m n τ_j, wPhase m n τ_j ω φ * (winErr₂ φ) ^ 2 ≤
                     (3 : ℝ) / 2 * ε_win ^ 2) ∧
                  ∀ φ : PhaseSpace m n τ_j,
                    0 < wPhase m n τ_j ω φ →
                    winErr₁ φ ≤ 2 * ε_win →
                    winErr₂ φ ≤ 2 * ε_win →
                    (∀ (ι : Fin 2) (f : TestIdx m n τ_j),
                      disc m n τ_j ω φ ι f < 1 ∧
                      |testEval m n τ_j ω φ ι f - testTarget m n τ_j φ f| ≤
                        R_f m n τ_j f * (τ_j / P_f m n τ_j f)) →
                    ∃ (Ω₁ Ω₂ : Type) (_ : Fintype Ω₁) (_ : Fintype Ω₂)
                      (w₁ Z₁ : Ω₁ → ℝ) (w₂ Z₂ : Ω₂ → ℝ) (d₁ d₂ e₁ e₂ : ℝ),
                      (∀ x, 0 ≤ w₁ x) ∧ (∑ x : Ω₁, w₁ x = 1) ∧
                      (∀ x, 0 ≤ w₂ x) ∧ (∑ x : Ω₂, w₂ x = 1) ∧
                      (∀ x, -L_sup j ≤ Z₁ x ∧ Z₁ x ≤ L_sup j) ∧
                      (∀ x, -L_sup j ≤ Z₂ x ∧ Z₂ x ≤ L_sup j) ∧
                      (∀ t : ℝ, -L_sup j ≤ t → t ≤ L_sup j →
                        ∃ (t₀ : ℝ) (f : Fin 4 → TestIdx m n τ_j) (c : Fin 4 → ℝ),
                          |t - t₀| ≤ ρ ∧
                          (∀ r : Fin 4, |c r| ≤ P_f m n τ_j (f r) * q_star j / R_f m n τ_j (f r)) ∧
                          |(∑ x : Ω₁, w₁ x * max (Z₁ x - t₀) 0) -
                            (∑ x : Ω₂, w₂ x * max (Z₂ x - t₀) 0)| ≤
                            ∑ r : Fin 4, |c r| *
                              |testEval m n τ_j ω φ 0 (f r) - testEval m n τ_j ω φ 1 (f r)|) ∧
                      |d₁ - Real.sqrt (2 * ∑ x : Ω₁, w₁ x * (Z₁ x) ^ 2)| ≤
                        ((5 * Real.sqrt 2 + 2) / 2) * winErr₁ φ + η / 2 ∧
                      |d₂ - Real.sqrt (2 * ∑ x : Ω₂, w₂ x * (Z₂ x) ^ 2)| ≤
                        ((5 * Real.sqrt 2 + 2) / 2) * winErr₂ φ + η / 2 ∧
                      0 ≤ d₁ ∧ 0 ≤ d₂ ∧
                      0 ≤ e₁ ∧ e₁ ≤ A_err ^ 2 ∧
                      0 ≤ e₂ ∧ e₂ ≤ A_err ^ 2 ∧
                      d₁ ^ 2 = U ^ 2 * L_z - 2 * U * z₁ + e₁ ∧
                      d₂ ^ 2 = U ^ 2 * L_z - 2 * U * z₂ + e₂
          (∃ (U L_a L_b a₁ a₂ b₁ b₂ ρ η : ℝ),
            (j : ℝ) ≤ U ∧ U / (j : ℝ) ≤ K_scale ∧
            0 ≤ L_a ∧ L_a ≤ J_order ∧ 0 ≤ L_b ∧ L_b ≤ J_order ∧
            |a₁| ≤ M_len ∧ |a₂| ≤ M_len ∧ |b₁| ≤ M_len ∧ |b₂| ≤ M_len ∧
            0 ≤ ρ ∧ ρ ≤ ρ_cap ∧ 0 ≤ η ∧ η ≤ η_cap ∧
            len₁ m (emb₁ m ω) = (a₁ - b₁) / h_cap ∧
            len₁' m (emb₂ m ω) = (a₂ - b₂) / h_cap ∧
            componentLaw U L_a a₁ a₂ ρ η ∧ componentLaw U L_b b₁ b₂ ρ η) ∧
          (∃ (U L_a L_b a₁ a₂ b₁ b₂ ρ η : ℝ),
            (j : ℝ) ≤ U ∧ U / (j : ℝ) ≤ K_scale ∧
            0 ≤ L_a ∧ L_a ≤ J_order ∧ 0 ≤ L_b ∧ L_b ≤ J_order ∧
            |a₁| ≤ M_len ∧ |a₂| ≤ M_len ∧ |b₁| ≤ M_len ∧ |b₂| ≤ M_len ∧
            0 ≤ ρ ∧ ρ ≤ ρ_cap ∧ 0 ≤ η ∧ η ≤ η_cap ∧
            len₂ m (emb₁ m ω) = (a₁ - b₁) / h_cap ∧
            len₂' m (emb₂ m ω) = (a₂ - b₂) / h_cap ∧
            componentLaw U L_a a₁ a₂ ρ η ∧ componentLaw U L_b b₁ b₂ ρ η)
        probMeasure m { ω : SampleSpace m | ω ∈ S_inf ∧ ¬ Good ω } <
          ENNReal.ofReal (1 - stageSlack j / 2)
  ColIdx : Type
  hColIdx_nonempty : Nonempty ColIdx
  ColSrc : ColIdx → W.Obj
  colHom : ∀ c : ColIdx, W.Hom (ColSrc c) A
  markerState : ∀ c : ColIdx, W.State (ColSrc c)
  markerStepDist : ColIdx → ℝ
  /-- Sequence-level actual per-scale marker-to-step distance `markerSeqDist c m ≥ 0` clustering
  around `markerStepDist c` and bounded BEFORE passing to the limit by the first-replacement
  vanishing normalized error `markerShiftSeq c m → 0` (`W₀₀` to two shifted real markers,
  `v1` lines 1456--1460) plus the second-replacement `O(1) / √(log k_m)` binary-step/rounding
  bound (`v1` lines 1460--1467): Lean proves `markerStepDist c = 0` via
  `lim_dist_eq_zero_of_cluster_seq_bound`! -/
  markerSeqDist : ColIdx → ℕ → ℝ
  hmarkerSeqDist_nonneg : ∀ c m, 0 ≤ markerSeqDist c m
  hmarkerSeqDist_cluster : ∀ c (ε : ℝ) (M : ℕ), 0 < ε →
    ∃ m : ℕ, M ≤ m ∧ |markerSeqDist c m - markerStepDist c| ≤ ε
  markerUnnormErr : ColIdx → ℝ
  hmarkerUnnormErr_nonneg : ∀ c, 0 ≤ markerUnnormErr c
  markerShiftSeq : ColIdx → ℕ → ℝ
  hmarkerShiftSeq_tendsto : ∀ c, ∀ ε : ℝ, 0 < ε →
    ∃ m₀ : ℕ, ∀ m : ℕ, m₀ ≤ m → markerShiftSeq c m ≤ ε
  hmarkerSeqDist_bound : ∀ c, ∃ m₀ : ℕ, ∀ m : ℕ, m₀ ≤ m → 1 < kSeq m →
    markerSeqDist c m ≤ markerUnnormErr c / Real.sqrt (Real.log (kSeq m)) + markerShiftSeq c m
  /-- Shared ambient lattice dimension `ambDim`, finite-register box moduli `L_box m, Q_box m > 0`,
  reading constant `C_read_col ≥ 0`, and shared physical `(1 + ambDim)`-factor product metric space
  `(ProdState m, prodDist m)` with general isometric shear action `prodShear m a` for arbitrary
  integral columns `a : Fin ambDim → ℤ`, actual product state `actualProd m` (source + all
  `ambDim` target markers), and exact 2-copy box product state `boxProdState m` (`v1` lines
  1436--1474, M §9.2c--d). -/
  ambDim : ℕ
  L_box : ℕ → ℕ
  Q_box : ℕ → ℕ
  hL_box_pos : ∀ m, 0 < L_box m
  hQ_box_pos : ∀ m, 0 < Q_box m
  C_read_col : ℝ
  hC_read_col : 0 ≤ C_read_col
  ProdState : ℕ → Type
  prodDist : ∀ m, ProdState m → ProdState m → ℝ
  hprodDist_nonneg : ∀ m u v, 0 ≤ prodDist m u v
  hprodDist_symm : ∀ m u v, prodDist m u v = prodDist m v u
  hprodDist_tri : ∀ m u v w, prodDist m u w ≤ prodDist m u v + prodDist m v w
  prodShear : ∀ m, (Fin ambDim → ℤ) → ProdState m → ProdState m
  hprodShear_isom : ∀ m (a : Fin ambDim → ℤ) (u v : ProdState m),
    prodDist m (prodShear m a u) (prodShear m a v) = prodDist m u v
  actualProd : ∀ m, ProdState m
  boxProdState : ∀ m, ProdState m
  /-- Product marker-to-box distance covering BOTH source and all `ambDim` target markers in
  `actualProd m` before passing to the limit: first-replacement vanishing normalized error
  `prodShiftSeq m → 0` (`W₀₀` to shifted real markers) plus second-replacement `O(1) / √(log k_m)`
  binary-step/rounding error (`v1` lines 1456--1467). -/
  prodStepUnnormErr : ℝ
  hprodStepUnnormErr_nonneg : 0 ≤ prodStepUnnormErr
  prodShiftSeq : ℕ → ℝ
  hprodShiftSeq_tendsto : ∀ ε : ℝ, 0 < ε → ∃ m₀ : ℕ, ∀ m : ℕ, m₀ ≤ m → prodShiftSeq m ≤ ε
  hprodStep_bound : ∃ m₀ : ℕ, ∀ m : ℕ, m₀ ≤ m → 1 < kSeq m →
    prodDist m (actualProd m) (boxProdState m) ≤
      prodStepUnnormErr / Real.sqrt (Real.log (kSeq m)) + prodShiftSeq m
  /-- Lemma 4.1 Busemann reading refinement on the ACTUAL finite registers `ZMod (Q_box m * L_box m)`
  for arbitrary integral columns `a : Fin ambDim → ℤ`: Lean executes the joint finite carry count
  `condH_boxProdTwo_shearTwo_le` (`≤ 2 log(1 + ∑ |a_i|)`) and `shear_box_disp_le_of_lem_4_1` to
  derive the normalized box-shear displacement bound! -/
  hBoxShear_busemann :
    ∀ (m : ℕ), 1 < kSeq m → ∀ (a : Fin ambDim → ℤ),
      haveI : NeZero (Q_box m) := ⟨(hQ_box_pos m).ne'⟩
      haveI : NeZero (Q_box m * L_box m) := ⟨(Nat.mul_pos (hQ_box_pos m) (hL_box_pos m)).ne'⟩
      ∃ (inp₁ inp₂ : BusemannCloudInput),
        inp₁.t = C_read_col / Real.sqrt (Real.log (kSeq m)) ∧
        inp₂.t = C_read_col / Real.sqrt (Real.log (kSeq m)) ∧
        inp₁.L_P = shannonH (fun p => (colBoxProdTwo (L_box m) (Q_box m) p,
          colBoxProdTwo (L_box m) (Q_box m) (colShearTwo a p))) ∧
        inp₂.L_P = shannonH (fun p => (colBoxProdTwo (L_box m) (Q_box m) p,
          colBoxProdTwo (L_box m) (Q_box m) (colShearTwo a p))) ∧
        inp₁.L_Q = shannonH (colBoxProdTwo (n := ambDim) (L_box m) (Q_box m)) ∧
        inp₂.L_Q = shannonH (fun p => colBoxProdTwo (L_box m) (Q_box m) (colShearTwo a p)) ∧
        prodDist m (prodShear m a (boxProdState m)) (boxProdState m) ≤ inp₁.dist + inp₂.dist
  /-- Subpower integral column coordinates `colVec c m : Fin ambDim → ℤ` (`‖colVec c m‖₁ ≤ k_m^{o(1)}`). -/
  colVec : ColIdx → ℕ → Fin ambDim → ℤ
  hcolVec_subpower : ∀ c, ∀ δ : ℝ, 0 < δ →
    ∃ m₀ : ℕ, ∀ m : ℕ, m₀ ≤ m → (∑ i : Fin ambDim, (colVec c m i).natAbs : ℝ) ≤ (kSeq m) ^ δ
  /-- **Two-Defect Mixed-`(D4)` Flag Interval & Four-Edge Packet Chain Coupled to Macroscopic
  Lemma 4.2 (`C97_MacroFlagTransportBridge` + `C97_MixedLatticeOps`, `v1` lines 987--997,
  1120--1145, 1421--1474, `A` §§D3/D6/D9/E8, `M` §9.2c):**
  Eliminates ALL SIX auxiliary projection-defect fields (`mixProjDef`, `binProjDef`,
  `hD4_id_mix`, `hD4_id_bin`, `hD4_g_bin`, `hD4_f_bin`) by linking the flag endpoints and packet
  states (`flagMin`, `flagMax`, `fullState₁ σ₁`, `fullState₂ σ₂`) directly along `U_col` to
  admissible scale sequences in `padMacro : MixedPadMacroFamilyInput` (evaluated on each scale's
  uniquely-pinned `(padMacro.scale s).rho`, `(padMacro.scale s).binProj`, `(padMacro.scale s).binRes`,
  and `(padMacro.scale s).binDef`)! Invoking `lem_4_2_extra_prime_restriction padMacro` yields
  vanishing limiting two-sided normalized binary defects, driving exact nested=direct binary size
  equality `binSize (ρ_bin (fullStateᵢ σᵢ)) = binSize (π_bin (ρ_mix (fullStateᵢ σᵢ)))` and exact
  zero-loss binary/mixed length retention along `flagMin → Y₀_full → fullStateᵢ σᵢ → Y_h_full r → flagMax`
  (while wire order `W.le` already follows from each single ordered edge, `hmix_D4`, and
  `hW_le_of_mixDef_zero`). -/
  FullState : Type
  BinState : Type
  fullSize : FullState → ℝ
  ρ_mix : FullState → W.State A
  π_bin : W.State A → BinState
  ρ_bin : FullState → BinState
  binSize : BinState → ℝ
  fullDef : FullState → FullState → ℝ
  mixDef : W.State A → W.State A → ℝ
  binDef : BinState → BinState → ℝ
  hfullDef_nonneg : ∀ X Y : FullState, 0 ≤ fullDef X Y
  hmixDef_nonneg : ∀ X Y : W.State A, 0 ≤ mixDef X Y
  hbinDef_nonneg : ∀ X Y : BinState, 0 ≤ binDef X Y
  hfull_len_diff : ∀ X Y : FullState, fullSize Y - fullSize X = fullDef X Y - fullDef Y X
  hmix_len_diff : ∀ X Y : W.State A, W.size Y - W.size X = mixDef X Y - mixDef Y X
  hbin_len_diff : ∀ X Y : BinState, binSize Y - binSize X = binDef X Y - binDef Y X
  hmix_D4 : ∀ X Y : FullState, mixDef (ρ_mix X) (ρ_mix Y) ≤ fullDef X Y
  hbin_D4 : ∀ X Y : W.State A, binDef (π_bin X) (π_bin Y) ≤ mixDef X Y
  hW_le_of_mixDef_zero : ∀ X Y : W.State A, mixDef Y X = 0 → W.le X Y
  flagMin : FullState
  flagMax : FullState
  Y₀_full : FullState
  fullState₁ : (∀ m, Packet₁ m) → FullState
  fullState₂ : (∀ m, Packet₂ m) → FullState
  hρ_mix_lim₁ : ∀ σ₁, ρ_mix (fullState₁ σ₁) = limState₁ σ₁
  hρ_mix_lim₂ : ∀ σ₂, ρ_mix (fullState₂ σ₂) = limState₂ σ₂
  hY₀_min : fullDef Y₀_full flagMin = 0
  hY₀_le₁ : ∀ σ₁, fullDef (fullState₁ σ₁) Y₀_full = 0
  hY₀_le₂ : ∀ σ₂, fullDef (fullState₂ σ₂) Y₀_full = 0
  hdir_bin_endpoint_res :
    fullSize flagMax - fullSize flagMin ≤ binSize (ρ_bin flagMax) - binSize (ρ_bin flagMin)
  /-- **Theorem 4.3(1) Column Common-Ultrafilter Fixed-Section Grading & Product Derivation
  (`C97_ColumnGraphArrow` + `C97_FixedAxisProduct` + `C97_MixedExtensionCore`):**
  Replaces **7 named column fields** (`colBoxRate`, `hcolBoxRate_tendsto`, `hmarker_cold_L`,
  `colFstGrade`, `hcolFstGrade_lip`, `hcolFstGrade_box_cal`, and `hcolFst_late_upper`) on top of
  eliminating raw `hArrow_of_vanishing_shear`, free `colNSeq`, per-column `colProdState c`, and
  per-column graph-specific `hcolGraph_late_upper`!
  On ONE nonprincipal ultrafilter `U_col ≤ Filter.atTop` (`v1` line 1272), concrete column wire
  realization `colReal` over `fun m => Q_box m * L_box m`, and ONE common product state
  `colProdState` on `G_{2 + 2n}` with coordinate projections (`hcolProd_fst`, `hcolProd_snd`) and
  product size lower bound (`hcolProd_size_ge`):
  1. **Nonexpansive fixed-section grading & Lipschitz first-axis length (`A §D3, §D6`, `v1`
     893–903 & 1448–1467):** `gradeFst : ∀ m, ProdState m → FstState m` is nonexpansive
     (`hgradeFst_nonexp`) and `fstLen` is `C_fstLen`-Lipschitz (`hfstLen_lip`), deriving the
     composed Lipschitz bound automatically without a free `colFstGrade` function!
  2. **Exact `U_col`-ultralimit wire size & split-product fixing (`A §D6–D7`, `v1` 1276–1284):**
     Every represented first-axis sequence `fstRep x S` satisfies `fstLen m (x m) →_{U_col} W.size S`
     (`hfstRep_size_tendsto`), and `gradeFst` fixes the split product `actualProd` at
     `X_mark := W.restrict colInl colProdState` (`hgradeFst_actualProd_rep`).
  3. **Graded-output inclusion arrow (`A §D7` p. 110, `v1` 893–903):** For EVERY shear-equivariantly
     represented product state `colRep u Z`, `gradeFst ∘ u` represents some wire state `U_fst` on
     `G_2` admitting `W.Arrow colInl U_fst Z` (`hgradeFst_rep_incl`). Lean derives `U_fst ≤
     W.restrict colInl Z` via `W.arrow_restrict_iff`, rewrites `W.restrict colInl (pushforward
     T_{-v} P) = W.restrict (colGraphIncl v) P` via `W.arrow_quot_descend`, and proves BOTH
     `thm_4_3_1_all_subpower_columns_c97` AND `thm_4_3_1_quantitative_shear_stability_c97` on
     `U_col` with ZERO free `colFstGrade`, ZERO `hcolFst_late_upper`, ZERO `hcolFstGrade_box_cal`,
     and ZERO `colBoxRate` / `hmarker_cold_L`! -/
  colReal : FiniteWireSeqRealization W kSeq (fun m => Q_box m * L_box m)
  hA_colReal : A = colReal.realObj (MixedSubquotSeq.fullSeq (2 * ambDim) (fun m => Q_box m * L_box m))
  hColSrc_real : ∀ c : ColIdx,
    ColSrc c = colReal.realObj (MixedSubquotSeq.fullSeq 2 (fun m => Q_box m * L_box m))
  hcolHom_real : ∀ c : ColIdx,
    W.castHom (hColSrc_real c) hA_colReal (colHom c) =
      colReal.realHom (singleColSeqHom (NSeq := fun m => Q_box m * L_box m) (colVec c))
  colProdState :
    W.State (colReal.realObj (MixedSubquotSeq.fullSeq (2 + 2 * ambDim) (fun m => Q_box m * L_box m)))
  hcolProd_fst : ∀ c : ColIdx,
    W.Arrow (W.castHom rfl (hColSrc_real c).symm
      (colReal.realHom (colFstSeqHom' (n := ambDim) (NSeq := fun m => Q_box m * L_box m))))
      colProdState (markerState c)
  hcolProd_snd :
    W.Arrow (W.castHom rfl hA_colReal.symm
      (colReal.realHom (colSndSeqHom' (n := ambDim) (NSeq := fun m => Q_box m * L_box m))))
      colProdState (ρ_mix Y₀_full)
  hcolProd_size_ge : ∀ c : ColIdx,
    W.size (markerState c) + W.size (ρ_mix Y₀_full) ≤ W.size colProdState
  U_col : Ultrafilter ℕ
  hU_col_atTop : (U_col : Filter ℕ) ≤ Filter.atTop
  /-- Coupled macroscopic Lemma 4.2 family and `U_col`-representation linking the actual flag
  endpoints (`flagMin`, `flagMax`) and packet states (`fullState₁ σ₁`, `fullState₂ σ₂`) to the
  exact scale-indexed restriction `(padMacro.scale s).rho` on `U_col`. -/
  padMacro : MixedPadMacroFamilyInput
  fullRep : (∀ s : ℕ, (padMacro.scale s).PadPt) → FullState → Prop
  hfullRep_binDef_tendsto : ∀ (x : ∀ s : ℕ, (padMacro.scale s).PadPt) (X : FullState),
    fullRep x X →
    Filter.Tendsto
      (fun s : ℕ => (padMacro.scale s).binDef
        ((padMacro.scale s).binProj ((padMacro.scale s).rho (x s)))
        ((padMacro.scale s).binRes (x s)))
      U_col (nhds (binDef (π_bin (ρ_mix X)) (ρ_bin X))) ∧
    Filter.Tendsto
      (fun s : ℕ => (padMacro.scale s).binDef
        ((padMacro.scale s).binRes (x s))
        ((padMacro.scale s).binProj ((padMacro.scale s).rho (x s))))
      U_col (nhds (binDef (ρ_bin X) (π_bin (ρ_mix X))))
  hflagMin_rep : ∃ x, padMacro.Admissible x ∧ fullRep x flagMin
  hflagMax_rep : ∃ x, padMacro.Admissible x ∧ fullRep x flagMax
  hfullState₁_rep : ∀ σ₁, ∃ x, padMacro.Admissible x ∧ fullRep x (fullState₁ σ₁)
  hfullState₂_rep : ∀ σ₂, ∃ x, padMacro.Admissible x ∧ fullRep x (fullState₂ σ₂)
  FstState : ℕ → Type
  fstDist : ∀ m, FstState m → FstState m → ℝ
  fstLen : ∀ m, FstState m → ℝ
  C_fstLen : ℝ
  hC_fstLen : 0 ≤ C_fstLen
  hfstLen_lip : ∀ (m : ℕ) (x y : FstState m),
    |fstLen m x - fstLen m y| ≤ C_fstLen * fstDist m x y
  gradeFst : ∀ m, ProdState m → FstState m
  hgradeFst_nonexp : ∀ (m : ℕ) (u v : ProdState m),
    fstDist m (gradeFst m u) (gradeFst m v) ≤ prodDist m u v
  colRep : (∀ m, ProdState m) →
    W.State (colReal.realObj (MixedSubquotSeq.fullSeq (2 + 2 * ambDim) (fun m => Q_box m * L_box m))) →
    Prop
  hcolRep_actualProd : colRep actualProd colProdState
  hcolRep_shear : ∀ (v : ℕ → Fin ambDim → ℤ) (u : ∀ m, ProdState m) (Z),
    colRep u Z →
    colRep (fun m => prodShear m (v m) (u m))
      (W.pushforward (colReal.realHom (colGraphShearSeqHom' (NSeq := fun m => Q_box m * L_box m) v)) Z)
  fstRep : (∀ m, FstState m) →
    W.State (colReal.realObj (MixedSubquotSeq.fullSeq 2 (fun m => Q_box m * L_box m))) → Prop
  hfstRep_size_tendsto : ∀ (x : ∀ m, FstState m) (S),
    fstRep x S → Filter.Tendsto (fun m => fstLen m (x m)) U_col (nhds (W.size S))
  hgradeFst_actualProd_rep :
    fstRep (fun m => gradeFst m (actualProd m))
      (W.restrict
        (colReal.realHom (colInlSeqHom' (n := ambDim) (NSeq := fun m => Q_box m * L_box m)))
        colProdState)
  hgradeFst_rep_incl : ∀ (u : ∀ m, ProdState m) (Z), colRep u Z →
    ∃ U_fst, fstRep (fun m => gradeFst m (u m)) U_fst ∧
      W.Arrow
        (colReal.realHom (colInlSeqHom' (n := ambDim) (NSeq := fun m => Q_box m * L_box m)))
        U_fst Z
  RowIdx : Type
  hRowIdx_nonempty : Nonempty RowIdx
  RowTgt : RowIdx → W.Obj
  rowHom : ∀ r : RowIdx, W.Hom A (RowTgt r)
  rowState : ∀ r : RowIdx, W.State (RowTgt r)
  LowSub : RowIdx → W.Obj
  lowIncl : ∀ r : RowIdx, W.Hom (LowSub r) (RowTgt r)
  hlowIncl : ∀ r : RowIdx, W.IsInj (lowIncl r)
  /-- **Theorem 4.3(2) Upper-Target Row Arrows via Weight-Shift Conjugation, General M §9.2a
  Tempered Constant-Assignment Invariance, Mixed Equivariance & Product-State Marginals
  (M §5.1, §9.2a/d pp. 67--69, `v1` lines 1468--1474):**
  Works uniformly for ALL weights `w ≥ 0` (including positive `w > 0` where source and row target
  have distinct box sides!):
  1. **Product-state marginals + size lower bound** (`hrowSum_proj₁`, `hrowSum_proj₂`,
     `hrowSum_size_ge`): Lean derives BOTH `hrowInl_arrow` AND `hrowProj_arrow` via
     `rowInl_and_rowProj_arrows_of_product_state_cast` (`C97_RowFlagShearAndBinary`), eliminating
     both raw arrows from `MixedTransportInputC97`!
  2. **General M §9.2a tempered constant-assignment invariance + mixed equivariance**
     (`hFullSum_const_inv`, `hRowShear_equiv`): Lean proves exact weight-shift conjugation
     `D_lat * S(v) * D_lat⁻¹ = S(2^{-s_w} v)` and subpower temperedness (`≤ 1 + ∑ |v_i| ≤ k_m^δ`)
     via `weightShift_rowShear_tempered`, invokes `hFullSum_const_inv`, and derives
     `W.Arrow (rowShearSeqHom (rowVec r)) (rowSumState r) (rowSumState r)` via
     `arrow_rowShearSeqHom_of_mixed_equivariance`, eliminating raw `hrowShear_inv`!
  3. **Concrete graph factorization + single-edge mixed-defect order** (`castHom_row_graph_eq` +
     `row_arrows_of_macro_binary_equiv` in `C97_MacroFlagTransportBridge`) yields BOTH row arrows
     on `limState₁ σ₁` and `limState₂ σ₂` directly via `hfullStateᵢ_le_Yh` and `hmix_D4` (while
     companion retention theorems separately consume `lem_4_2_macro_family_proof` at the endpoints
     and each packet state for the packet-size theorem, and at the endpoints for the interval
     retention theorem, with the four flag edges supplying order)! -/
  Y_h_full : RowIdx → FullState
  hfullState₁_le_Yh : ∀ σ₁ (r : RowIdx), fullDef (Y_h_full r) (fullState₁ σ₁) = 0
  hfullState₂_le_Yh : ∀ σ₂ (r : RowIdx), fullDef (Y_h_full r) (fullState₂ σ₂) = 0
  hYh_max : ∀ r : RowIdx, fullDef flagMax (Y_h_full r) = 0
  rowVec : RowIdx → ℕ → Fin ambDim → ℤ
  hrowVec_subpower : ∀ (r : RowIdx) (δ : ℝ), 0 < δ →
    ∃ m₀ : ℕ, ∀ m : ℕ, m₀ ≤ m → (∑ i : Fin ambDim, (rowVec r m i).natAbs : ℝ) ≤ (kSeq m) ^ δ
  /-- **Theorem 4.3(2) Cold Low-Binary Tail from Convergent-Cut-Only M Theorem 5.2(1)/(5.3)
  (`v1` lines 1317--1321, M p. 30):**
  Binds genuine binary endpoints (`row_a_tendsto → rowB`, `row_b_tendsto → rowC`), nonnegative
  resolution radius `0 ≤ rowResRad`, margins `rowResRad < rowB - rowLowRate` and `rowResRad < rowC`,
  weight `rowWeight` and integer flag index `rowFlagIdx : ℤ` with `(rowWeight : ℤ) ≤ rowFlagIdx`,
  and supplies M Thm 5.2(1)/(5.3) ONLY for convergent cut sequences `vSeq ≤ row_aSeq r` with
  `0 ≤ vRate < rowB r - rowResRad r`. Lean derives boundary coldness at `B - R₀`, oscillating
  `limsup` coldness `W.restrict (lowIncl r) (rowState r) = W.cold (LowSub r)`, AND the geometric
  consistency bound `(rowFlagIdx r : ℝ) ≤ rowResRad r` via
  `cold_low_binary_tail_of_convergent_band_law_cast` (`C97_RowFlagShearAndBinary`)! -/
  rowWeight : RowIdx → ℕ
  rowFlagIdx : RowIdx → ℤ
  hrowFlagIdx_ge : ∀ r : RowIdx, (rowWeight r : ℤ) ≤ rowFlagIdx r
  rowResRad : RowIdx → ℝ
  hrowResRad_nonneg : ∀ r : RowIdx, 0 ≤ rowResRad r
  rowB : RowIdx → ℝ
  rowC : RowIdx → ℝ
  rowLowRate : RowIdx → ℝ
  hrowLowRate_nonneg : ∀ r : RowIdx, 0 ≤ rowLowRate r
  hrowB_resolved : ∀ r : RowIdx, rowResRad r < rowB r - rowLowRate r
  hrowB_unit_margin : ∀ r : RowIdx, 1 ≤ rowB r - rowResRad r
  hrowC_resolved : ∀ r : RowIdx, rowResRad r < rowC r
  row_aSeq : RowIdx → ℕ → ℕ
  row_bSeq : RowIdx → ℕ → ℕ
  row_uSeq : RowIdx → ℕ → ℕ
  row_ℓSeq : RowIdx → ℕ → ℕ
  hrow_ℓ_pos : ∀ (r : RowIdx) (m : ℕ), 0 < row_ℓSeq r m
  hrow_a_tendsto : ∀ r : RowIdx,
    Filter.Tendsto (fun m => (row_aSeq r m : ℝ) * Real.log 2 / Real.log (kSeq m))
      Filter.atTop (nhds (rowB r))
  hrow_b_tendsto : ∀ r : RowIdx,
    Filter.Tendsto (fun m => (row_bSeq r m : ℝ) * Real.log 2 / Real.log (kSeq m))
      Filter.atTop (nhds (rowC r))
  hrow_u_le_a : ∀ (r : RowIdx) (m : ℕ), row_uSeq r m ≤ row_aSeq r m
  hrow_u_bound : ∀ r : RowIdx,
    ∃ m₀ : ℕ, ∀ m : ℕ, m₀ ≤ m → (row_uSeq r m : ℝ) * Real.log 2 / Real.log (kSeq m) ≤ rowLowRate r
  rowReal : ∀ r : RowIdx,
    FiniteWireSeqRealization W kSeq (fun m => 2 ^ (row_aSeq r m + row_bSeq r m) * row_ℓSeq r m)
  hA_rowReal : ∀ r : RowIdx,
    A = (rowReal r).realObj
      (MixedSubquotSeq.fullSeq (2 * ambDim) (fun m => 2 ^ (row_aSeq r m + row_bSeq r m) * row_ℓSeq r m))
  hRowTgt_real : ∀ r : RowIdx,
    RowTgt r = (rowReal r).realObj
      (MixedSubquotSeq.fullSeq 2 (fun m => 2 ^ (row_aSeq r m + row_bSeq r m) * row_ℓSeq r m))
  hrowHom_real : ∀ r : RowIdx,
    W.castHom (hA_rowReal r) (hRowTgt_real r) (rowHom r) =
      (rowReal r).realHom (rowVecSeqHom (rowVec r))
  rowSumState : ∀ r : RowIdx,
    W.State ((rowReal r).realObj
      (MixedSubquotSeq.fullSeq (2 * ambDim + 2) (fun m => 2 ^ (row_aSeq r m + row_bSeq r m) * row_ℓSeq r m)))
  hrowSum_proj₁ : ∀ r : RowIdx,
    W.le (W.pushforward ((rowReal r).realHom (rowFstSeqHom' (n := ambDim))) (rowSumState r))
      ((hA_rowReal r) ▸ ρ_mix (Y_h_full r))
  hrowSum_proj₂ : ∀ r : RowIdx,
    W.le (W.pushforward ((rowReal r).realHom (rowProjSeqHom (n := ambDim))) (rowSumState r))
      ((hRowTgt_real r) ▸ rowState r)
  hrowSum_size_ge : ∀ r : RowIdx,
    W.size (ρ_mix (Y_h_full r)) + W.size (rowState r) ≤ W.size (rowSumState r)
  FullSum : RowIdx → Type
  ρ_sum : ∀ r : RowIdx, FullSum r →
    W.State ((rowReal r).realObj
      (MixedSubquotSeq.fullSeq (2 * ambDim + 2) (fun m => 2 ^ (row_aSeq r m + row_bSeq r m) * row_ℓSeq r m)))
  fullSumState : ∀ r : RowIdx, FullSum r
  hρ_sum_eq : ∀ r : RowIdx, ρ_sum r (fullSumState r) = rowSumState r
  fullSumAct : ∀ r : RowIdx,
    (ℕ → Matrix (Fin ambDim ⊕ Unit) (Fin ambDim ⊕ Unit) ℝ) → FullSum r → FullSum r
  hFullSum_const_inv : ∀ (r : RowIdx)
    (MSeq MinvSeq : ℕ → Matrix (Fin ambDim ⊕ Unit) (Fin ambDim ⊕ Unit) ℝ),
    (∀ m, MinvSeq m * MSeq m = 1) →
    (∀ m, MSeq m * MinvSeq m = 1) →
    (∀ δ : ℝ, 0 < δ → ∃ m₀ : ℕ, ∀ m : ℕ, m₀ ≤ m →
      (∀ p, ∑ q, |MSeq m p q| ≤ (kSeq m) ^ δ) ∧
      (∀ p, ∑ q, |MinvSeq m p q| ≤ (kSeq m) ^ δ)) →
    fullSumAct r MSeq (fullSumState r) = fullSumState r
  hRowShear_equiv : ∀ (r : RowIdx) (v : ℕ → Fin ambDim → ℤ),
    W.pushforward ((rowReal r).realHom (rowShearSeqHom v)) (ρ_sum r (fullSumState r)) =
      ρ_sum r (fullSumAct r
        (fun m =>
          weightShiftDiag' ambDim (Nat.floor (((rowWeight r : ℝ) / 2) * Real.logb 2 (kSeq m))) *
          rowShearMat' (fun j => (v m j : ℝ)) *
          weightShiftDiagInv' ambDim (Nat.floor (((rowWeight r : ℝ) / 2) * Real.logb 2 (kSeq m))))
        (fullSumState r))
  hLowSub_real : ∀ r : RowIdx,
    LowSub r = (rowReal r).realObj
      ((MixedSubquotSeq.fullSeq 2 (fun m => 2 ^ (row_aSeq r m + row_bSeq r m) * row_ℓSeq r m)).subSeq
        (fun m => mixedLowBinSub (row_aSeq r m) (row_bSeq r m) (row_uSeq r m) (row_ℓSeq r m))
        (fun _ => bot_le) (fun _ => le_top))
  hlowIncl_real : ∀ r : RowIdx,
    W.castHom (hLowSub_real r) (hRowTgt_real r) (lowIncl r) =
      (rowReal r).realHom
        ((MixedSubquotSeq.fullSeq 2 (fun m => 2 ^ (row_aSeq r m + row_bSeq r m) * row_ℓSeq r m)).subIncl
          (fun m => mixedLowBinSub (row_aSeq r m) (row_bSeq r m) (row_uSeq r m) (row_ℓSeq r m))
          (fun _ => bot_le) (fun _ => le_top))
  hRow_resolved_band_size :
    ∀ (r : RowIdx) (vSeq : ℕ → ℕ) (vRate : ℝ),
      0 ≤ vRate →
      vRate < rowB r - rowResRad r →
      (∀ m, vSeq m ≤ row_aSeq r m) →
      Filter.Tendsto (fun m => (vSeq m : ℝ) * Real.log 2 / Real.log (kSeq m))
        Filter.atTop (nhds vRate) →
      let G := MixedSubquotSeq.fullSeq 2 (fun m => 2 ^ (row_aSeq r m + row_bSeq r m) * row_ℓSeq r m)
      let Δ := fun m => mixedLowBinSub (row_aSeq r m) (row_bSeq r m) (vSeq m) (row_ℓSeq r m)
      let K := fun m => mixedFullBinSub (row_aSeq r m) (row_bSeq r m) (row_ℓSeq r m)
      let hΔK : ∀ m, Δ m ≤ K m := fun _ => mixedLowBinSub_le_fullBinSub _ _ _ _
      let GmodΔ := G.quotSeq Δ (fun _ => bot_le) (fun _ => le_top)
      let q : W.Hom (RowTgt r) ((rowReal r).realObj GmodΔ) :=
        W.castHom (hRowTgt_real r).symm rfl
          ((rowReal r).realHom (G.quotMk Δ (fun _ => bot_le) (fun _ => le_top)))
      let incl_Q := (rowReal r).realHom (GmodΔ.subIncl K hΔK (fun _ => le_top))
      W.size (W.restrict incl_Q (W.pushforward q (rowState r))) = 2 * rowC r + 2 * (rowFlagIdx r : ℝ)

/-- Window-exclusion-ready success event on `inp.SampleSpace m`:
samples with bounded aggregate phase cost `min 1 (4 * T(ω)) < τ`. -/
def MixedTransportInputC97.Succ (inp : MixedTransportInputC97)
    (m n : ℕ) (τ : ℝ) : Set (inp.SampleSpace m) :=
  letI := inp.instFinPhase m n τ
  letI := inp.instFinTest m n τ
  windowSucc (inp.wPhase m n τ) (inp.disc m n τ) (inp.testEval m n τ) (inp.testTarget m n τ)
    (inp.P_f m n τ) (inp.R_f m n τ) τ

/-- Exact `n`-supremum failure probability on the original `inp.probMeasure m`. -/
noncomputable def MixedTransportInputC97.pFail (inp : MixedTransportInputC97)
    (m : ℕ) (τ : ℝ) : ℝ :=
  letI := inp.instMeas m
  ⨆ n : ℕ, ((inp.probMeasure m) (inp.Succ m n τ)ᶜ).toReal

/-- Exact `v1` (lines 1993--2006, 2061--2068) mixed-level box side
`L₀(m) = 2 ^ (⌊B_res * log₂ k_m⌋ + ⌊(weight / 2) * log₂ k_m⌋)`. -/
noncomputable def mixedBoxSide (B_res : ℝ) (weight : ℕ) (k : ℝ) : ℕ :=
  2 ^ (Nat.floor (B_res * Real.logb 2 k) + Nat.floor (((weight : ℝ) / 2) * Real.logb 2 k))

/-- Exact `v1` (lines 1993--2006, 2061--2068) mixed-level box count
`Q(m) = 2 ^ (⌊C_res * log₂ k_m⌋ - ⌊(weight / 2) * log₂ k_m⌋) * ℓ_m`. -/
noncomputable def mixedBoxCount (C_res : ℝ) (weight : ℕ) (k : ℝ) (ℓ : ℕ) : ℕ :=
  2 ^ (Nat.floor (C_res * Real.logb 2 k) - Nat.floor (((weight : ℝ) / 2) * Real.logb 2 k)) * ℓ

/-- Exact `v1` (lines 1993--2006) wire modulus `N(m) = Q(m) * L₀(m)`. -/
noncomputable def mixedWireMod (B_res C_res : ℝ) (weight : ℕ) (k : ℝ) (ℓ : ℕ) : ℕ :=
  mixedBoxCount C_res weight k ℓ * mixedBoxSide B_res weight k

/-- Exact modulus factorization `(2^(b - s_w) * ℓ) * 2^(a + s_w) = 2^(a + b) * ℓ` for `s_w ≤ b`. -/
theorem mixedBandMod_eq (a b s_w ℓ : ℕ) (hs : s_w ≤ b) :
    (2 ^ (b - s_w) * ℓ) * 2 ^ (a + s_w) = 2 ^ (a + b) * ℓ := by
  calc (2 ^ (b - s_w) * ℓ) * 2 ^ (a + s_w)
      = (2 ^ (b - s_w) * 2 ^ (a + s_w)) * ℓ := by ring
    _ = 2 ^ ((b - s_w) + (a + s_w)) * ℓ := by rw [← pow_add]
    _ = 2 ^ (a + b) * ℓ := by congr 2; omega

/-- Connects `mixedWireMod B_res C_res weight k ℓ` directly to `2^(a + b) * ℓ`. -/
theorem mixedWireMod_eq_pow2_mul_ell {B_res C_res k : ℝ} {weight ℓ : ℕ}
    (hs : Nat.floor (((weight : ℝ) / 2) * Real.logb 2 k) ≤ Nat.floor (C_res * Real.logb 2 k)) :
    mixedWireMod B_res C_res weight k ℓ =
      2 ^ (Nat.floor (B_res * Real.logb 2 k) + Nat.floor (C_res * Real.logb 2 k)) * ℓ :=
  mixedBandMod_eq _ _ _ ℓ hs

/-- `ℓ` divides `mixedWireMod B_res C_res weight k ℓ`. -/
theorem ell_dvd_mixedWireMod (B_res C_res : ℝ) (weight : ℕ) (k : ℝ) (ℓ : ℕ) :
    ℓ ∣ mixedWireMod B_res C_res weight k ℓ :=
  dvd_mul_of_dvd_left (dvd_mul_left _ _) _

/-- Whenever `0 < τ < B_res` and `1 ≤ k`, `2 ^ ⌊τ log₂ k⌋` divides `mixedWireMod B_res C_res weight k ℓ`. -/
theorem pow2_floor_dvd_mixedWireMod {B_res C_res τ k : ℝ} {weight ℓ : ℕ}
    (hτB : τ < B_res) (hk : 1 ≤ k) :
    2 ^ Nat.floor (τ * Real.logb 2 k) ∣ mixedWireMod B_res C_res weight k ℓ := by
  have hlog_nn : 0 ≤ Real.logb 2 k := Real.logb_nonneg (by norm_num) hk
  have hle : Nat.floor (τ * Real.logb 2 k) ≤
      Nat.floor (B_res * Real.logb 2 k) + Nat.floor (((weight : ℝ) / 2) * Real.logb 2 k) :=
    le_trans (Nat.floor_mono (mul_le_mul_of_nonneg_right hτB.le hlog_nn)) (Nat.le_add_right _ _)
  exact dvd_mul_of_dvd_right (Nat.pow_dvd_pow 2 hle) _

/-- The finite wire ambient group `A = (Fin n → ZMod N) × (Fin n → ZMod N)`. -/
abbrev WireAmbient (n N : ℕ) : Type :=
  (Fin n → ZMod N) × (Fin n → ZMod N)

/-- Scaling embedding `ZMod d →+ ZMod N` sending `x ↦ (N / d) • lift(x)` whenever `d ∣ N`. -/
def scaleEmbed (d N : ℕ) (hdN : d ∣ N) : ZMod d →+ ZMod N where
  toFun x := ((N / d : ℕ) : ZMod N) * (x.val : ZMod N)
  map_zero' := by simp
  map_add' x y := by
    by_cases hd0 : d = 0
    · subst hd0
      have hN0 : N = 0 := zero_dvd_iff.mp hdN
      subst hN0
      simp
    · have : NeZero d := ⟨hd0⟩
      have hdiv : (x + y).val + d * ((x.val + y.val) / d) = x.val + y.val := by
        rw [ZMod.val_add]
        exact Nat.mod_add_div (x.val + y.val) d
      have hmul : (N / d) * (x + y).val + N * ((x.val + y.val) / d) =
          (N / d) * x.val + (N / d) * y.val := by
        calc (N / d) * (x + y).val + N * ((x.val + y.val) / d)
            = (N / d) * (x + y).val + ((N / d) * d) * ((x.val + y.val) / d) := by
              rw [Nat.div_mul_cancel hdN]
          _ = (N / d) * ((x + y).val + d * ((x.val + y.val) / d)) := by ring
          _ = (N / d) * (x.val + y.val) := by rw [hdiv]
          _ = (N / d) * x.val + (N / d) * y.val := Nat.mul_add _ _ _
      have hcast := congrArg (fun k : ℕ => (k : ZMod N)) hmul
      push_cast at hcast
      simpa [ZMod.natCast_self, zero_mul, add_zero] using hcast

/-- Two-copy scaling embedding `((Fin n → ZMod d) × (Fin n → ZMod d)) →+ WireAmbient n N`. -/
def scaleEmbedTwo {n d N : ℕ} (hdN : d ∣ N) :
    ((Fin n → ZMod d) × (Fin n → ZMod d)) →+ WireAmbient n N where
  toFun u := (fun i => scaleEmbed d N hdN (u.1 i), fun i => scaleEmbed d N hdN (u.2 i))
  map_zero' := by ext <;> simp
  map_add' u v := by ext i <;> simp [map_add]

/-- Embedded two-copy dyadic subgroup `R_emb ≤ WireAmbient n N` generated by an adapted integer
basis `b : Fin d → (Fin n → ℤ)` via `(N / 2^s) • ∑ k, u_k b_k`. -/
def dyadicAdaptedEmbed {d n s N : ℕ} (hsN : 2 ^ s ∣ N)
    (b : Fin d → (Fin n → ℤ)) :
    ((Fin d → ZMod (2 ^ s)) × (Fin d → ZMod (2 ^ s))) →+ WireAmbient n N where
  toFun u :=
    (fun i => Finset.univ.sum fun k : Fin d => scaleEmbed (2 ^ s) N hsN (u.1 k) * (b k i : ZMod N),
     fun i => Finset.univ.sum fun k : Fin d => scaleEmbed (2 ^ s) N hsN (u.2 k) * (b k i : ZMod N))
  map_zero' := by ext <;> simp
  map_add' u v := by
    ext i <;> simp only [Prod.fst_add, Prod.snd_add, Pi.add_apply, map_add, add_mul,
      Finset.sum_add_distrib]

/-- Embedded two-copy residual subgroup `Δ_emb ≤ WireAmbient n N` via multiplication by `N / ℓ`. -/
def deltaEmbed {n ℓ N : ℕ} (hℓN : ℓ ∣ N)
    (Δ : Submodule (ZMod ℓ) (Fin n → ZMod ℓ)) :
    AddSubgroup (WireAmbient n N) where
  carrier := { x | ∃ w₁ ∈ Δ, ∃ w₂ ∈ Δ,
    x = (fun i => scaleEmbed ℓ N hℓN (w₁ i), fun i => scaleEmbed ℓ N hℓN (w₂ i)) }
  zero_mem' := ⟨0, Δ.zero_mem, 0, Δ.zero_mem, by ext <;> simp⟩
  add_mem' := by
    rintro _ _ ⟨w₁, hw₁, w₂, hw₂, rfl⟩ ⟨v₁, hv₁, v₂, hv₂, rfl⟩
    exact ⟨w₁ + v₁, Δ.add_mem hw₁ hv₁, w₂ + v₂, Δ.add_mem hw₂ hv₂, by ext i <;> simp [map_add]⟩
  neg_mem' := by
    rintro _ ⟨w₁, hw₁, w₂, hw₂, rfl⟩
    exact ⟨-w₁, Δ.neg_mem hw₁, -w₂, Δ.neg_mem hw₂, by ext i <;> simp [map_neg]⟩

/-- Target low-digit subgroup `B₁_one = ((N / 2^(s - t)) ℤ / N ℤ) ≤ ZMod N` (`v1` line 2115). -/
def lowDigitSubgroupOne (s t N : ℕ) : AddSubgroup (ZMod N) :=
  AddSubgroup.zmultiples ((N / 2 ^ (s - t) : ℕ) : ZMod N)

/-- Two-copy translated dyadic subgroup embedding `u ↦ (γ(u₁), γ(u₂))` using the SAME `2`-adic
matrix `γ : Matrix (Fin n) (Fin n) ℤ_[2]` on both copies of `R`. -/
noncomputable def dyadicTranslatedEmbed {d n s N : ℕ} (hsN : 2 ^ s ∣ N)
    (γ : Matrix (Fin n) (Fin n) ℤ_[2]) (b : Fin d → (Fin n → ℤ)) :
    ((Fin d → ZMod (2 ^ s)) × (Fin d → ZMod (2 ^ s))) →+ WireAmbient n N where
  toFun u :=
    (fun i => scaleEmbed (2 ^ s) N hsN
      (Finset.univ.sum fun k : Fin d =>
        u.1 k * PadicInt.toZModPow s (γ.mulVec (fun r => (b k r : ℤ_[2])) i)),
     fun i => scaleEmbed (2 ^ s) N hsN
      (Finset.univ.sum fun k : Fin d =>
        u.2 k * PadicInt.toZModPow s (γ.mulVec (fun r => (b k r : ℤ_[2])) i)))
  map_zero' := by ext <;> simp
  map_add' u v := by
    ext i <;> simp only [Prod.fst_add, Prod.snd_add, Pi.add_apply, add_mul,
      Finset.sum_add_distrib, map_add]

/-- The `2`-adic linear row `v ↦ (λ ∘ γ)(v) = ∑ i, λ(e_i) * (γ v)_i` attached to a `2`-adic
matrix `γ : Matrix (Fin n) (Fin n) ℤ_[2]` and integral functional `λ : ℤ^n → ℤ`. -/
noncomputable def gammaRowOfMat {n : ℕ} (lam : (Fin n → ℤ) →ₗ[ℤ] ℤ)
    (γ : Matrix (Fin n) (Fin n) ℤ_[2]) (v : Fin n → ℤ) : ℤ_[2] :=
  Finset.univ.sum fun i : Fin n =>
    (lam (Pi.single i 1) : ℤ_[2]) * γ.mulVec (fun r => (v r : ℤ_[2])) i

/-- Diagonal matrix action `u ↦ (M u₁, M u₂)` on the two-copy `2^s`-torsion wire lattice
`(Fin n → ZMod m) × (Fin n → ZMod m)`. -/
def diagModMulVecHom {n m : ℕ} (M : Matrix (Fin n) (Fin n) (ZMod m)) :
    ((Fin n → ZMod m) × (Fin n → ZMod m)) →+ ((Fin n → ZMod m) × (Fin n → ZMod m)) where
  toFun u := (M.mulVec u.1, M.mulVec u.2)
  map_zero' := by simp [Matrix.mulVec_zero]
  map_add' u v := by simp [Matrix.mulVec_add]

/-- Concrete two-copy adapted `2^s`-torsion subgroup `R_mod(b) ≤ (Fin n → ZMod (2^s))^2`
whose image under `scaleEmbedTwo` is `(dyadicAdaptedEmbed hsN b).range`. -/
def adaptedModSubgroup {d n s : ℕ} (b : Fin d → (Fin n → ℤ)) :
    AddSubgroup ((Fin n → ZMod (2 ^ s)) × (Fin n → ZMod (2 ^ s))) :=
  ({ toFun := fun u : (Fin d → ZMod (2 ^ s)) × (Fin d → ZMod (2 ^ s)) =>
        (fun i => Finset.univ.sum fun k : Fin d => u.1 k * (b k i : ZMod (2 ^ s)),
         fun i => Finset.univ.sum fun k : Fin d => u.2 k * (b k i : ZMod (2 ^ s)))
     map_zero' := by ext <;> simp
     map_add' := fun u v => by
       ext i <;> simp [Pi.add_apply, add_mul, Finset.sum_add_distrib] } :
      ((Fin d → ZMod (2 ^ s)) × (Fin d → ZMod (2 ^ s))) →+
        ((Fin n → ZMod (2 ^ s)) × (Fin n → ZMod (2 ^ s)))).range

/-- Reference packet in a finite Galois group `G`: elements `h ∈ H ≤ G` fixing `adaptedModSubgroup b`
under the diagonal mod-`2^s` action `ρ h`. -/
def galRefPacket {d n s : ℕ} {G : Type*} [Group G] (H : Subgroup G)
    (ρ : H →* Matrix.GeneralLinearGroup (Fin n) (ZMod (2 ^ s)))
    (b : Fin d → (Fin n → ℤ)) : Set G :=
  { g : G | ∃ h : H, (h : G) = g ∧
      (adaptedModSubgroup (s := s) b).map (diagModMulVecHom (ρ h).val) =
        adaptedModSubgroup (s := s) b }

/-- Translated packet in a finite Galois group `G`: elements `h ∈ H ≤ G` sending
`adaptedModSubgroup b` to `γ_H • adaptedModSubgroup b` under `ρ`. -/
def galTrPacket {d n s : ℕ} {G : Type*} [Group G] (H : Subgroup G)
    (ρ : H →* Matrix.GeneralLinearGroup (Fin n) (ZMod (2 ^ s)))
    (b : Fin d → (Fin n → ℤ)) (γ_H : H) : Set G :=
  { g : G | ∃ h : H, (h : G) = g ∧
      (adaptedModSubgroup (s := s) b).map (diagModMulVecHom (ρ h).val) =
        (adaptedModSubgroup (s := s) b).map (diagModMulVecHom (ρ γ_H).val) }

/-- Mod-`N` reduction of an integral linear functional `lam : (Fin n → ℤ) →ₗ[ℤ] ℤ` applied to
both copies of `WireAmbient n N`, sending `(x₁, x₂) ↦ (∑ i, lam(e_i) x₁_i, ∑ i, lam(e_i) x₂_i)`. -/
def lamWireHom {n N : ℕ} (lam : (Fin n → ℤ) →ₗ[ℤ] ℤ) :
    WireAmbient n N →+ (ZMod N × ZMod N) where
  toFun x :=
    (Finset.univ.sum fun i : Fin n => (lam (Pi.single i 1) : ZMod N) * x.1 i,
     Finset.univ.sum fun i : Fin n => (lam (Pi.single i 1) : ZMod N) * x.2 i)
  map_zero' := by simp
  map_add' x y := by
    ext <;> simp only [Prod.fst_add, Prod.snd_add, Pi.add_apply, mul_add, Finset.sum_add_distrib]

/-- Two-copy adapted column homomorphism `(Fin (2 * d) → ZMod N) →+ WireAmbient n N`,
sending the first half `0 .. d-1` (`⟨k.val, _⟩`) to `∑ k, x k • b_k` in the first ambient copy
and the second half `d .. 2d-1` (`⟨d + k.val, _⟩`) to `∑ k, x (d + k) • b_k` in the second
ambient copy (matching the two-half coordinate convention of `wireAmbientToFin`,
`PreQuotientSourceMarkerGrading`, and `adaptedAnnihilator`). -/
def adaptedColWireHom {d n N : ℕ} (b : Fin d → (Fin n → ℤ)) :
    (Fin (2 * d) → ZMod N) →+ WireAmbient n N where
  toFun x :=
    (fun i => Finset.univ.sum fun k : Fin d => x ⟨k.val, by omega⟩ * (b k i : ZMod N),
     fun i => Finset.univ.sum fun k : Fin d => x ⟨d + k.val, by omega⟩ * (b k i : ZMod N))
  map_zero' := by ext <;> simp
  map_add' x y := by
    ext i <;> simp only [Prod.fst_add, Prod.snd_add, Pi.add_apply, add_mul, Finset.sum_add_distrib]

/-- Exact finite Pontryagin annihilator `K^⊥ ≤ (Fin k → ZMod N)` with respect to the standard
dot pairing `(h, x) ↦ ∑ r, h r * x r ∈ ZMod N`. -/
def pontryaginAnnihilator {k N : ℕ} (K : AddSubgroup (Fin k → ZMod N)) :
    AddSubgroup (Fin k → ZMod N) where
  carrier := { h | ∀ x ∈ K, Finset.univ.sum (fun r : Fin k => h r * x r) = 0 }
  zero_mem' := by intro x _; simp
  add_mem' := fun {a b} ha hb x hx => by
    simp only [Pi.add_apply, add_mul, Finset.sum_add_distrib, ha x hx, hb x hx, add_zero]
  neg_mem' := fun {a} ha x hx => by
    simp only [Pi.neg_apply, neg_mul, Finset.sum_neg_distrib, ha x hx, neg_zero]

/-- Canonical additive isomorphism `WireAmbient n N ≃+ (Fin (2 * n) → ZMod N)`. -/
def wireAmbientToFin (n N : ℕ) : WireAmbient n N ≃+ (Fin (2 * n) → ZMod N) where
  toFun x k := if h : k.val < n then x.1 ⟨k.val, h⟩ else x.2 ⟨k.val - n, by omega⟩
  invFun v := (fun i => v ⟨i.val, by omega⟩, fun i => v ⟨n + i.val, by omega⟩)
  left_inv x := by
    ext i
    · simp [i.isLt]
    · have hnot : ¬ (n + i.val < n) := by omega
      simp [hnot]
  right_inv v := by
    ext k
    by_cases h : k.val < n
    · simp [h]
    · have hsub : n + (k.val - n) = k.val := by omega
      simp [h, hsub]
  map_add' x y := by
    ext k
    by_cases h : k.val < n <;> simp [h]

/-- Canonical additive isomorphism `(ZMod N × ZMod N) ≃+ (Fin 2 → ZMod N)`. -/
def zmodProdToFin (N : ℕ) : (ZMod N × ZMod N) ≃+ (Fin 2 → ZMod N) where
  toFun x k := if k.val = 0 then x.1 else x.2
  invFun v := (v ⟨0, by omega⟩, v ⟨1, by omega⟩)
  left_inv x := by ext <;> rfl
  right_inv v := by
    ext k
    rcases k with ⟨val, hval⟩
    match val with
    | 0 => rfl
    | 1 => rfl
    | n + 2 => omega
  map_add' x y := by
    ext k
    rcases k with ⟨val, hval⟩
    match val with
    | 0 => rfl
    | 1 => rfl
    | n + 2 => omega

/-- Two-copy adapted column sequence map `fullSeq (2 * d) NSeq → fullSeq (2 * n) NSeq`. -/
noncomputable def adaptedColSeqHom {d n : ℕ} {NSeq : ℕ → ℕ}
    (bSeq : ℕ → Fin d → (Fin n → ℤ)) (m : ℕ) :
    (MixedSubquotSeq.fullSeq (2 * d) NSeq).carrier m →+
      (MixedSubquotSeq.fullSeq (2 * n) NSeq).carrier m :=
  ((MixedSubquotSeq.fullSeqEquiv (2 * n) NSeq m).toAddMonoidHom.comp
    (wireAmbientToFin n (NSeq m)).toAddMonoidHom).comp
    ((adaptedColWireHom (bSeq m)).comp
      (MixedSubquotSeq.fullSeqEquiv (2 * d) NSeq m).symm.toAddMonoidHom)

/-- Concrete mixed-radix upper digit-section reading on `ZMod ((2^(b - s_w) * ℓ) * 2^(a + s_w))`:
reads the upper binary digits `[s_w, b)` (in `Fin (2^(b - s_w))`) together with the entire top
`ℓ`-factor digit `⌊x / 2^(a + b)⌋` (in `Fin ℓ`). -/
def mixedDigitUpperStep (a b s_w ℓ : ℕ) (hℓ : 0 < ℓ)
    (x : ZMod ((2 ^ (b - s_w) * ℓ) * 2 ^ (a + s_w))) :
    Fin (2 ^ (b - s_w)) × Fin ℓ :=
  let L₀ := 2 ^ (a + s_w)
  let Q_bin := 2 ^ (b - s_w)
  let Q := Q_bin * ℓ
  have hN_pos : 0 < Q * L₀ :=
    Nat.mul_pos (Nat.mul_pos (Nat.pow_pos Nat.zero_lt_two) hℓ) (Nat.pow_pos Nat.zero_lt_two)
  haveI : NeZero (Q * L₀) := ⟨hN_pos.ne'⟩
  have hx_lt : x.val < L₀ * (Q_bin * ℓ) :=
    lt_of_lt_of_eq (ZMod.val_lt x) (Nat.mul_comm (Q_bin * ℓ) L₀)
  have hq_lt : x.val / L₀ < Q_bin * ℓ := Nat.div_lt_of_lt_mul hx_lt
  (⟨(x.val / L₀) % Q_bin, Nat.mod_lt _ (Nat.pow_pos Nat.zero_lt_two)⟩,
   ⟨(x.val / L₀) / Q_bin, Nat.div_lt_of_lt_mul hq_lt⟩)

/-- Canonical coordinate permutation `(Fin d → ZMod N × ZMod N) ≃+ (Fin (2 * d) → ZMod N)`
placing the `d` real coordinates in the first half `0 .. d - 1` and the `d` imaginary coordinates
in the second half `d .. 2d - 1` (matching `wireAmbientToFin` and `adaptedColSeqHom`). -/
def colProdToHalfFin (d N : ℕ) : (Fin d → ZMod N × ZMod N) ≃+ (Fin (2 * d) → ZMod N) where
  toFun f i :=
    if h : i.1 < d then (f ⟨i.1, h⟩).1 else (f ⟨i.1 - d, by omega⟩).2
  invFun v k :=
    (v ⟨k.1, by omega⟩, v ⟨d + k.1, by omega⟩)
  left_inv f := by
    funext k
    have h1 : k.1 < d := k.2
    have h2 : ¬ (d + k.1 < d) := by omega
    have h3 : d + k.1 - d = k.1 := by omega
    ext <;> simp [h1, h2, h3]
  right_inv v := by
    funext i
    by_cases h : i.1 < d
    · simp [h]
    · have h2 : d + (i.1 - d) = i.1 := by omega
      simp [h, h2]
  map_add' f g := by
    funext i
    by_cases h : i.1 < d <;> simp [h]

/-- `d`-fold product of the 2-copy mixed-radix upper-step readings on `Fin d → ZMod N × ZMod N`. -/
def prodMixedDigitStep (d a b s_w ℓ : ℕ) (hℓ : 0 < ℓ)
    (f : Fin d → ZMod ((2 ^ (b - s_w) * ℓ) * 2 ^ (a + s_w)) ×
      ZMod ((2 ^ (b - s_w) * ℓ) * 2 ^ (a + s_w))) :
    Fin d → (Fin (2 ^ (b - s_w)) × Fin ℓ) × (Fin (2 ^ (b - s_w)) × Fin ℓ) :=
  fun k => (mixedDigitUpperStep a b s_w ℓ hℓ (f k).1, mixedDigitUpperStep a b s_w ℓ hℓ (f k).2)

/-- Concrete coordinate injection `ι_k : fullSeq 2 NSeq →+ fullSeq (2 * d) NSeq` inserting a
single 2-copy column into slots `(k, d + k)` of the `2d`-wire `U_seq`. -/
noncomputable def colCoordInjSeqHom {d : ℕ} {NSeq : ℕ → ℕ} (k : Fin d) (m : ℕ) :
    (MixedSubquotSeq.fullSeq 2 NSeq).carrier m →+
      (MixedSubquotSeq.fullSeq (2 * d) NSeq).carrier m :=
  ((MixedSubquotSeq.fullSeqEquiv (2 * d) NSeq m).toAddMonoidHom.comp
    { toFun := fun v i =>
        if i.1 = k.1 then v 0 else if i.1 = d + k.1 then v 1 else 0
      map_zero' := by funext i; by_cases h1 : i.1 = k.1 <;> by_cases h2 : i.1 = d + k.1 <;> simp [h1, h2]
      map_add' := fun u v => by
        have hd : d ≠ 0 := by have := k.2; omega
        funext i; by_cases h1 : i.1 = k.1 <;> by_cases h2 : i.1 = d + k.1 <;> simp [h1, h2, hd] }).comp
    (MixedSubquotSeq.fullSeqEquiv 2 NSeq m).symm.toAddMonoidHom

/-- Codomain-restricted quotient column map `(Fin (2 * d) → ZMod N) ↠ (Δ_fin ⊔ im B) ⧸ Δ_fin`. -/
def adaptedColQuotHom {d n N : ℕ} (b : Fin d → (Fin n → ℤ))
    (Δ_fin : AddSubgroup (Fin (2 * n) → ZMod N)) :
    (Fin (2 * d) → ZMod N) →+
      (↥(Δ_fin ⊔ (adaptedColWireHom (N := N) b).range.map (wireAmbientToFin n N).toAddMonoidHom) ⧸
        Δ_fin.addSubgroupOf
          (Δ_fin ⊔ (adaptedColWireHom (N := N) b).range.map (wireAmbientToFin n N).toAddMonoidHom)) :=
  (QuotientAddGroup.mk' (Δ_fin.addSubgroupOf _)).comp
    { toFun := fun x =>
        ⟨wireAmbientToFin n N (adaptedColWireHom b x),
         AddSubgroup.mem_sup_right ⟨adaptedColWireHom b x, ⟨x, rfl⟩, rfl⟩⟩
      map_zero' := by apply Subtype.ext; simp only [map_zero]; rfl
      map_add' := fun x y => by apply Subtype.ext; simp only [map_add]; rfl }

/-- Sequence-level codomain-restricted column quotient map
`fullSeq (2 * d) NSeq ↠ (Δ_fin ⊔ im B_fin) ⧸ Δ_fin`. -/
noncomputable def adaptedColQuotSeqHom {d n : ℕ} {NSeq : ℕ → ℕ}
    (bSeq : ℕ → Fin d → (Fin n → ℤ))
    (Δ_fin : ∀ m, AddSubgroup (Fin (2 * n) → ZMod (NSeq m))) (m : ℕ) :
    (MixedSubquotSeq.fullSeq (2 * d) NSeq).carrier m →+
      (((MixedSubquotSeq.fullSeq (2 * n) NSeq).quotSeq Δ_fin (fun _ => bot_le) (fun _ => le_top)).subSeq
        (fun m => Δ_fin m ⊔ (adaptedColWireHom (N := NSeq m) (bSeq m)).range.map
          (wireAmbientToFin n (NSeq m)).toAddMonoidHom)
        (fun _ => le_sup_left) (fun _ => le_top)).carrier m :=
  (adaptedColQuotHom (bSeq m) (Δ_fin m)).comp
    (MixedSubquotSeq.fullSeqEquiv (2 * d) NSeq m).symm.toAddMonoidHom

/-- Pontryagin annihilator `ker(q ∘ B)^⊥ ≤ (Fin (2 * d) → ZMod (NSeq m))` of the concrete
finite kernel of the adapted column quotient map `q ∘ B`. -/
noncomputable def adaptedColKerAnn {d n : ℕ} {NSeq : ℕ → ℕ}
    (ℓSeq : ℕ → ℕ) (hℓN : ∀ m, ℓSeq m ∣ NSeq m)
    (bSeq : ℕ → Fin d → (Fin n → ℤ))
    (ΔSeq : ∀ m, Submodule (ZMod (ℓSeq m)) (Fin n → ZMod (ℓSeq m))) (m : ℕ) :
    AddSubgroup (Fin (2 * d) → ZMod (NSeq m)) :=
  pontryaginAnnihilator
    ((MixedSubquotSeq.fullSeq (2 * d) NSeq).kerSub (fun k =>
      ((MixedSubquotSeq.fullSeq (2 * n) NSeq).quotMk
        (fun r => (deltaEmbed (hℓN r) (ΔSeq r)).map (wireAmbientToFin n (NSeq r)).toAddMonoidHom)
        (fun _ => bot_le) (fun _ => le_top) k).comp
        (adaptedColSeqHom (NSeq := NSeq) bSeq k)) m)

/-- Pure `O(log k)` upper bound for the logarithm of the mixed wire modulus
`N = mixedWireMod B_res C_res weight k ℓ` when `k = ⌈ℓ^ν⌉`. -/
theorem mixedWireMod_log_le {B_res C_res ν : ℝ} {weight ℓ : ℕ}
    (hB : 0 < B_res) (hC : (weight : ℝ) / 2 < C_res) (hν : 0 < ν) (hℓ : 1 < ℓ) :
    let k : ℝ := (Nat.ceil ((ℓ : ℝ) ^ ν) : ℝ)
    Real.log (mixedWireMod B_res C_res weight k ℓ : ℝ) ≤
      (B_res + C_res + ν⁻¹) * Real.log k := by
  intro k
  have hℓ_pos : (0 : ℝ) < (ℓ : ℝ) := Nat.cast_pos.mpr (Nat.lt_trans Nat.zero_lt_one hℓ)
  have hℓ_ge1 : (1 : ℝ) ≤ (ℓ : ℝ) := Nat.one_le_cast.mpr (Nat.le_of_lt hℓ)
  have hk_ge1 : 1 ≤ k := le_trans (Real.one_le_rpow hℓ_ge1 hν.le) (Nat.le_ceil _)
  have hk_pos : 0 < k := lt_of_lt_of_le zero_lt_one hk_ge1
  have hlogb_nn : 0 ≤ Real.logb 2 k := Real.logb_nonneg (by norm_num) hk_ge1
  set aC : ℕ := Nat.floor (C_res * Real.logb 2 k)
  set aW : ℕ := Nat.floor (((weight : ℝ) / 2) * Real.logb 2 k)
  set aB : ℕ := Nat.floor (B_res * Real.logb 2 k)
  have haW_le : aW ≤ aC :=
    Nat.floor_mono (mul_le_mul_of_nonneg_right hC.le hlogb_nn)
  have hexp_eq : (aC - aW) + (aB + aW) = aC + aB := by omega
  have hN_eq : mixedWireMod B_res C_res weight k ℓ = 2 ^ (aC + aB) * ℓ := by
    unfold mixedWireMod mixedBoxCount mixedBoxSide
    calc 2 ^ (aC - aW) * ℓ * 2 ^ (aB + aW)
        = (2 ^ (aC - aW) * 2 ^ (aB + aW)) * ℓ := by ac_rfl
      _ = 2 ^ ((aC - aW) + (aB + aW)) * ℓ := by rw [← pow_add]
      _ = 2 ^ (aC + aB) * ℓ := by rw [hexp_eq]
  have hN_pos : (0 : ℝ) < (mixedWireMod B_res C_res weight k ℓ : ℝ) := by
    rw [hN_eq]
    exact Nat.cast_pos.mpr (Nat.mul_pos (Nat.pow_pos Nat.zero_lt_two)
      (Nat.lt_trans Nat.zero_lt_one hℓ))
  have haC_le : (aC : ℝ) ≤ C_res * Real.logb 2 k :=
    Nat.floor_le (mul_nonneg (le_trans (by positivity) hC.le) hlogb_nn)
  have haB_le : (aB : ℝ) ≤ B_res * Real.logb 2 k :=
    Nat.floor_le (mul_nonneg hB.le hlogb_nn)
  have hsum_le : ((aC + aB : ℕ) : ℝ) ≤ Real.logb 2 k * (B_res + C_res) := by
    rw [Nat.cast_add, mul_add, mul_comm (Real.logb 2 k) B_res, mul_comm (Real.logb 2 k) C_res,
      add_comm (B_res * Real.logb 2 k)]
    exact add_le_add haC_le haB_le
  have hpow2_le : ((2 ^ (aC + aB) : ℕ) : ℝ) ≤ k ^ (B_res + C_res) := by
    rw [Nat.cast_pow, Nat.cast_ofNat, ← Real.rpow_natCast]
    calc (2 : ℝ) ^ ((aC + aB : ℕ) : ℝ)
        ≤ (2 : ℝ) ^ (Real.logb 2 k * (B_res + C_res)) :=
          Real.rpow_le_rpow_of_exponent_le (by norm_num) hsum_le
      _ = ((2 : ℝ) ^ Real.logb 2 k) ^ (B_res + C_res) := Real.rpow_mul (by norm_num) _ _
      _ = k ^ (B_res + C_res) := by rw [Real.rpow_logb (by norm_num) (by norm_num) hk_pos]
  have hℓ_le : (ℓ : ℝ) ≤ k ^ ν⁻¹ := by
    calc (ℓ : ℝ) = ((ℓ : ℝ) ^ ν) ^ ν⁻¹ := (Real.rpow_rpow_inv hℓ_pos.le hν.ne').symm
      _ ≤ k ^ ν⁻¹ := Real.rpow_le_rpow (Real.rpow_nonneg hℓ_pos.le ν) (Nat.le_ceil _)
          (inv_nonneg.mpr hν.le)
  have hN_le : (mixedWireMod B_res C_res weight k ℓ : ℝ) ≤ k ^ (B_res + C_res + ν⁻¹) := by
    rw [hN_eq, Nat.cast_mul, Real.rpow_add hk_pos]
    exact mul_le_mul hpow2_le hℓ_le hℓ_pos.le (Real.rpow_nonneg hk_pos.le _)
  calc Real.log (mixedWireMod B_res C_res weight k ℓ : ℝ)
      ≤ Real.log (k ^ (B_res + C_res + ν⁻¹)) := Real.log_le_log hN_pos hN_le
    _ = (B_res + C_res + ν⁻¹) * Real.log k := Real.log_rpow hk_pos _

/-- Strengthened Lemma 5.1 input wiring BOTH `C97_SmallContainerDescent` AND
`C97_Lemma51SequenceBinding` DIRECTLY into the application layer (`v1` lines 1928--2135):
1. Replaces abstract `gammaRow` with concrete `2`-adic matrices `γMat j` (`γInv j * γMat j = 1`)
   and `gammaRowOfMat lam (γMat j) v = λ(γ_j v)`;
2. **Eliminates container-existence assumptions:** `C97_SmallContainerDescent` constructively
   proves the constant residual rank `r_const ≤ n`, minimal dimension `1 ≤ d ≤ n`, gap
   `0 < ε_gap < η_gap < 1`, odd `D`-scaled dual coordinates `(D_adapt, bSeq, colVecZ)` with
   `C B = D I`, adapted short-row exclusion at `η_gap`, outside witness `h_witSeq`, and exact
   integral kernel inclusion `lam (bSeq m j) = 0` directly from any failing sequence;
3. Lean derives the subpower witness bound, whole-basis shallow dyadic minimum `(jSeq m, tSeq m)`,
   `ht_sub`, `t_m < s_m < a_m`, `Coprime (2^s_m) ℓ_m`, exact finite orders `2^(2 d s_m)`,
   `2^(2 (s_m - t_m))`, and exact limits `2 d τ`, `2 τ`, `τ < 1`;
4. Binds the concrete finite Galois orbit on `adaptedModSubgroup (bSeq m)` (with `γ_H m` mapping to
   `γMat (jSeq m) mod 2^(s_m)`, whose embedded translate IS `(dyadicTranslatedEmbed ...).range`),
   discharging BOTH lifted packet mass bounds (`ε_mass = 1/8`) BEFORE `mt` is produced, and
   separating packet/transport construction from the exact-valuation surjection `f₁` (which is
   only requested conditionally on the exact dyadic valuation);
5. **Finite-to-limiting wire realization (`C97_FiniteWireRealization`):** replaces the raw
   existential quotient objects/maps (`AmodΔ, qR, D', Q_ref_out, Q_tr_out, AUmodΔ, q, t₁, t₂,
   incl_qR, incl_D', lam_bar, q_AU, i_bar, qR_to_AU, H_ann`), their surjectivity/injectivity
   fields, all four `logCard` limit fields (`qR`, `D'`, `LowSub r_tr`, `AUmodΔ`), all six
   `kerObj`/`kerState` fields, `rowHom = lam_bar ∘ q`, `hH_iff`, `hcomm_ref`, `hcomm_qR`, AND
   the conditional `f₁` hypothesis with ONE measurement-independent `FiniteWireSeqRealization`
   plus concrete identifications of `mt`'s ambient, subgroup, column-product (`Fin (2 * d) → ZMod N`
   in first/second-half coordinates matching `adaptedColSeqHom`, `pontryaginAnnihilator`, and
   `PreQuotientSourceMarkerGrading`), and row objects/homomorphisms. Lean derives ALL limiting
   quotient maps, surjectivities, injectivities, all four `logCard` values (`2 d τ`, `2 d τ`,
   `2 τ`, and `2 d (B_res + C_res) + 2 (d - r_const) / ν`), BOTH flag size-difference identities
   (via `kerSub_quotMk` + `wire_quotient_kernel_size_sub` in `real_quotient_flag_size_sub`),
   the exact finite kernel of `q ∘ B` and Pontryagin annihilator `H_ann_fin = adaptedAnnihilator`,
   the reference packet `AUmodΔ = (Δ + im B) / Δ`, AND the entire limiting translated square
   (`lam_bar`, `f₁`, `IsSurj f₁`, `rowHom = lam_bar ∘ q`, `lam_bar ∘ incl_D' = lowIncl ∘ f₁`)
   directly from the concrete finite constructions;
6. Proves ambient short-row exclusion, annihilator gap, strict box separation, `r_m → ∞`,
   quotient hotness via `PreQuotientSourceMarkerGrading`, and the `WireOrderSystem` contradiction
   directly via `lemma51_wire_two_residue_contradiction`! -/
structure StableKernelInputFromTorusSeparation (n : ℕ) where
  lam : (Fin n → ℤ) →ₗ[ℤ] ℤ
  rowSpace : Submodule ℚ ((Fin n → ℚ) →ₗ[ℚ] ℚ)
  numGamma : ℕ
  γMat : Fin numGamma → Matrix (Fin n) (Fin n) ℤ_[2]
  γInv : Fin numGamma → Matrix (Fin n) (Fin n) ℤ_[2]
  hγ_inv : ∀ j : Fin numGamma, γInv j * γMat j = 1
  /-- Characteristic-0 `ℚ_[2]`-spanning of `rowSpace` by `{gammaRowOfMat lam (γMat j)}`
  (`v1` Section 5.1, lines 1902--1909, 1954--1985): Lean constructs an integral `ℚ`-spanning
  family `pBasis` of `rowSpace` (by clearing rational denominators of a `ℚ`-basis; common kernel
  + separation, not claimed to be a saturated `ℤ`-basis of `P ∩ Λ∨`), clears all `2`-adic
  denominators into one uniform `dyadicDenomExp`, and derives `hSpan_dyadic` in
  `C97_Lemma51SequenceBinding`! -/
  hRowSpace_in_gamma_span_Q2 :
    ∀ f ∈ rowSpace, ∃ c : Fin numGamma → ℚ_[2],
      ∀ r : Fin n,
        ((f (Pi.single r 1) : ℚ) : ℚ_[2]) =
          Finset.univ.sum (fun j =>
            c j * ((gammaRowOfMat lam (γMat j) (Pi.single r 1) : ℤ_[2]) : ℚ_[2]))
  GalIdx : ℕ → Type
  galOp : ∀ (ℓ : ℕ), GalIdx ℓ → (Fin n → ZMod ℓ) →ₗ[ZMod ℓ] (Fin n → ZMod ℓ)
  degE : ℕ
  hdegE : 0 < degE
  weight : ℕ
  B_res : ℝ
  C_res : ℝ
  hB_res : 0 < B_res
  hC_res : (weight : ℝ) / 2 < C_res
  hContainer_and_torus_sep :
    ∀ (ℓSeq : ℕ → ℕ) (ΔSeq : ∀ m, Submodule (ZMod (ℓSeq m)) (Fin n → ZMod (ℓSeq m))),
      (hprime : ∀ m, Nat.Prime (ℓSeq m)) →
      (∀ M : ℕ, ∃ m₀ : ℕ, ∀ m : ℕ, m₀ ≤ m → M ≤ ℓSeq m) →
      (∀ m, ∀ γ : GalIdx (ℓSeq m), ∀ w ∈ ΔSeq m, galOp (ℓSeq m) γ w ∈ ΔSeq m) →
      (∀ m, ∀ w ∈ ΔSeq m, evalLinearMod (ℓSeq m) lam w = 0) →
      -- Container existence is PROVED in Lean (`C97_SmallContainerDescent`); `hContainer_and_torus_sep`
      -- quantifies universally over any constant-rank small container (with no direct `hfail`,
      -- outside-witness, or exact-valuation guard on packet/transport construction):
      ∀ (r_const d : ℕ) (ε_gap η_gap : ℝ) (sub : ℕ → ℕ)
        (D_adapt : ℕ → ℕ)
        (bSeq colVecZ : ℕ → Fin d → (Fin n → ℤ)),
        r_const ≤ n → 1 ≤ d → d ≤ n → 0 < ε_gap → ε_gap < 1 → ε_gap < η_gap → η_gap < 1 →
        (∀ m, 3 ≤ ℓSeq (sub m)) →
        (∀ M : ℕ, ∃ r₀ : ℕ, ∀ r : ℕ, r₀ ≤ r → M ≤ ℓSeq (sub r)) →
        (∀ m,
          let _ : Fact (Nat.Prime (ℓSeq (sub m))) := ⟨hprime (sub m)⟩
          Module.finrank (ZMod (ℓSeq (sub m))) (ΔSeq (sub m)) = r_const) →
        (∀ m, Nat.Coprime (D_adapt m) 2) →
        (∀ m, ¬ (ℓSeq (sub m) ∣ D_adapt m)) →
        (∀ m (k j : Fin d),
          Finset.univ.sum (fun i : Fin n => colVecZ m k i * bSeq m j i) =
            if k = j then (D_adapt m : ℤ) else 0) →
        (∀ δ : ℝ, 0 < δ → ∃ m_b : ℕ, ∀ m, m_b ≤ m →
          ∀ j : Fin d, ∀ i : Fin n, ((bSeq m j i).natAbs : ℝ) ≤ (ℓSeq (sub m) : ℝ) ^ δ) →
        (∀ δ : ℝ, 0 < δ → ∃ m_r : ℕ, ∀ m, m_r ≤ m →
          ∀ k : Fin d, ∀ i : Fin n, ((colVecZ m k i).natAbs : ℝ) ≤ (ℓSeq (sub m) : ℝ) ^ δ) →
        (∀ m, ΔSeq (sub m) ≤ Submodule.span (ZMod (ℓSeq (sub m)))
          (Set.range (fun j : Fin d => fun i : Fin n => (bSeq m j i : ZMod (ℓSeq (sub m)))))) →
        (∀ m (a : Fin d → ℤ),
          (∀ j : Fin d, ((a j).natAbs : ℝ) < (ℓSeq (sub m) : ℝ) ^ η_gap) →
          (∀ w ∈ ΔSeq (sub m),
            Finset.univ.sum (fun j : Fin d =>
              (a j : ZMod (ℓSeq (sub m))) *
                (((D_adapt m : ZMod (ℓSeq (sub m)))⁻¹) *
                  Finset.univ.sum (fun i : Fin n =>
                    (colVecZ m j i : ZMod (ℓSeq (sub m))) * w i))) = 0) →
          ∀ j : Fin d, (a j : ZMod (ℓSeq (sub m))) = 0) →
        (∀ m (j : Fin d), lam (bSeq m j) = 0) →
        ∀ (ν τ : ℝ) (hν0 : 0 < ν) (_hν_ub : ν * (B_res + (weight : ℝ) / 2) < ε_gap / 2)
          (_hτ0 : 0 < τ) (hτB : τ < B_res) (_hτ_ub : τ * (4 * (n : ℝ) ^ 2) < 1)
          (jSeq : ℕ → Fin numGamma) (tSeq : ℕ → ℕ) (m₀ : ℕ),
          let kSeq : ℕ → ℝ := fun m => (Nat.ceil ((ℓSeq (sub m) : ℝ) ^ ν) : ℝ)
          let sSeq : ℕ → ℕ := fun m => Nat.floor (τ * Real.logb 2 (kSeq m))
          let NSeq : ℕ → ℕ := fun m => mixedWireMod B_res C_res weight (kSeq m) (ℓSeq (sub m))
          have hk1 : ∀ m, 1 ≤ kSeq m := fun m => by
            have hℓ1 : (1 : ℝ) ≤ (ℓSeq (sub m) : ℝ) := by exact_mod_cast (hprime (sub m)).one_lt.le
            exact le_trans (Real.one_le_rpow hℓ1 hν0.le) (Nat.le_ceil _)
          let hℓN : ∀ m, ℓSeq (sub m) ∣ NSeq m := fun m => ell_dvd_mixedWireMod _ _ _ _ _
          let hsN : ∀ m, 2 ^ sSeq m ∣ NSeq m := fun m => pow2_floor_dvd_mixedWireMod hτB (hk1 m)
          let A_seq : MixedSubquotSeq NSeq := MixedSubquotSeq.fullSeq (2 * n) NSeq
          let U_seq : MixedSubquotSeq NSeq := MixedSubquotSeq.fullSeq (2 * d) NSeq
          let B0_seq : MixedSubquotSeq NSeq := MixedSubquotSeq.fullSeq 2 NSeq
          let Δ_fin : ∀ m, AddSubgroup (Fin (2 * n) → ZMod (NSeq m)) :=
            fun m => (deltaEmbed (hℓN m) (ΔSeq (sub m))).map (wireAmbientToFin n (NSeq m)).toAddMonoidHom
          let R_ref_fin : ∀ m, AddSubgroup (Fin (2 * n) → ZMod (NSeq m)) :=
            fun m => (dyadicAdaptedEmbed (hsN m) (bSeq m)).range.map
              (wireAmbientToFin n (NSeq m)).toAddMonoidHom
          let R_tr_fin : ∀ m, AddSubgroup (Fin (2 * n) → ZMod (NSeq m)) :=
            fun m => (dyadicTranslatedEmbed (hsN m) (γMat (jSeq m)) (bSeq m)).range.map
              (wireAmbientToFin n (NSeq m)).toAddMonoidHom
          (∀ δ : ℝ, 0 < δ → ∃ m₁ : ℕ, ∀ m, m₁ ≤ m →
            (tSeq m : ℝ) ≤ δ * Real.logb 2 (ℓSeq (sub m) : ℝ)) →
          (∀ m, m₀ ≤ m → tSeq m < sSeq m ∧ Nat.Coprime (2 ^ sSeq m) (ℓSeq (sub m))) →
          ∃ (G G' : ℕ → Type)
            (_ : ∀ m, Group (G m)) (_ : ∀ m, Fintype (G m))
            (_ : ∀ m, Group (G' m)) (_ : ∀ m, Fintype (G' m))
            (H_gal : ∀ m, Subgroup (G m))
            (π : ∀ m, G' m →* G m)
            (ρ : ∀ m, H_gal m →* Matrix.GeneralLinearGroup (Fin n) (ZMod (2 ^ sSeq m)))
            (γ_H : ∀ m, H_gal m),
            -- Concrete finite Galois data extensions on `adaptedModSubgroup (bSeq m)` (produced BEFORE `mt`!):
            (∀ m, (H_gal m).index = degE) ∧
            (∀ m, Function.Surjective (π m)) ∧
            (∀ m, (ρ m (γ_H m)).val = (γMat (jSeq m)).map (PadicInt.toZModPow (sSeq m))) ∧
            -- Only AFTER Lean discharges the lifted-packet mass threshold for `ε_mass = 1/8` from the
            -- concrete Galois orbit + surjective-lift theorem does the transport input `mt` get produced:
            ((∃ m₁ : ℕ, ∀ m, m₁ ≤ m →
                (kSeq m) ^ (-(1 : ℝ) / 2 + 1 / 8) ≤
                  (Nat.card ((π m) ⁻¹' galRefPacket (H_gal m) (ρ m) (bSeq m)) : ℝ) /
                    (Nat.card (G' m) : ℝ) ∧
                (kSeq m) ^ (-(1 : ℝ) / 2 + 1 / 8) ≤
                  (Nat.card ((π m) ⁻¹' galTrPacket (H_gal m) (ρ m) (bSeq m) (γ_H m)) : ℝ) /
                    (Nat.card (G' m) : ℝ)) →
              ∃ (mt : MixedTransportInputC97)
                (c_ref : Fin d → mt.ColIdx)
                (r_tr : mt.RowIdx)
                (hAmbDim : mt.ambDim = n)
                (hmt_kSeq : mt.kSeq = kSeq)
                (hmt_Lbox : ∀ m, mt.L_box m = mixedBoxSide B_res weight (kSeq m))
                (hmt_Qbox : ∀ m, mt.Q_box m = mixedBoxCount C_res weight (kSeq m) (ℓSeq (sub m)))
                (hmt_rowA : mt.row_aSeq r_tr = fun m => Nat.floor (B_res * Real.logb 2 (kSeq m)))
                (hmt_rowBseq : mt.row_bSeq r_tr = fun m => Nat.floor (C_res * Real.logb 2 (kSeq m)))
                (hmt_rowEll : mt.row_ℓSeq r_tr = fun m => ℓSeq (sub m)),
                let hN_col : (fun m => mt.Q_box m * mt.L_box m) = NSeq :=
                  funext fun m => by rw [hmt_Qbox m, hmt_Lbox m]; rfl
                let real : FiniteWireSeqRealization mt.W kSeq NSeq :=
                  mt.colReal.castMod hmt_kSeq hN_col
                have hA : mt.A = real.realObj A_seq :=
                  mt.hA_colReal.trans
                    (FiniteWireSeqRealization.castMod_realObj_fullSeq hmt_kSeq hN_col
                      mt.colReal (congrArg (2 * ·) hAmbDim)).symm
                have hColSrc_k : ∀ k : Fin d, mt.ColSrc (c_ref k) = real.realObj B0_seq := fun k =>
                  (mt.hColSrc_real (c_ref k)).trans
                    (FiniteWireSeqRealization.castMod_realObj_fullSeq hmt_kSeq hN_col
                      mt.colReal rfl).symm
                ∃ (hColSrc : mt.W.prodObj (fun k => mt.ColSrc (c_ref k)) = real.realObj U_seq)
                  (hH1 : mt.H₁ = real.realObj (A_seq.subSeq (fun m => Δ_fin m ⊔ R_ref_fin m)
                    (fun _ => bot_le) (fun _ => le_top)))
                  (hH2 : mt.H₂ = real.realObj (A_seq.subSeq Δ_fin (fun _ => bot_le) (fun _ => le_top)))
                  (hH1' : mt.H₁' = real.realObj (A_seq.subSeq (fun m => Δ_fin m ⊔ R_tr_fin m)
                    (fun _ => bot_le) (fun _ => le_top)))
                  (hH2' : mt.H₂' = real.realObj (A_seq.subSeq Δ_fin (fun _ => bot_le) (fun _ => le_top))),
                  mt.ν = ν ∧
                  mt.ε_mass = (1 : ℝ) / 8 ∧
                  -- Exact functor identity: `mt.rowReal r_tr` IS `real := mt.colReal.castMod ...`
                  -- transported along the exact modulus factorization `2^(a + b) * ℓ = Q * L₀`;
                  -- Lean derives `hA`, `hColSrc_k`, `hRowTgt`, `hLowSub`, `hcol_k`, `hrowHom_eq`,
                  -- and `hlowIncl_eq` directly from `mt`'s own realization fields!
                  mt.rowReal r_tr = real.castMod hmt_kSeq.symm (funext fun m => by
                    rw [hmt_rowA, hmt_rowBseq, hmt_rowEll]
                    exact mixedWireMod_eq_pow2_mul_ell
                      (Nat.floor_mono (mul_le_mul_of_nonneg_right hC_res.le
                        (Real.logb_nonneg (by norm_num) (hk1 m))))) ∧
                  (∀ (k : Fin d) (m : ℕ) (i : Fin n),
                    mt.colVec (c_ref k) m (Fin.cast hAmbDim.symm i) = bSeq m k i) ∧
                  (∀ (m : ℕ) (i : Fin n),
                    mt.rowVec r_tr m (Fin.cast hAmbDim.symm i) = lam (Pi.single i 1)) ∧
                  mt.rowWeight r_tr = weight ∧
                  mt.rowLowRate r_tr = τ ∧
                  (∀ m, mt.row_uSeq r_tr m = sSeq m - tSeq m) ∧
                  (∀ m, mt.Packet₁ m = ↑((π m) ⁻¹' galRefPacket (H_gal m) (ρ m) (bSeq m))) ∧
                  (∀ m, mt.Packet₂ m = ↑((π m) ⁻¹' galTrPacket (H_gal m) (ρ m) (bSeq m) (γ_H m))) ∧
                  (∀ m, mt.δ m = (Nat.card ((π m) ⁻¹' galRefPacket (H_gal m) (ρ m) (bSeq m)) : ℝ) /
                    (Nat.card (G' m) : ℝ)) ∧
                  -- Concrete finite-to-limiting wire realization links (Lean derives `hA`, `hColSrc_k`,
                  -- `hRowTgt`, `hLowSub`, `hcol_k`, `hrowHom_eq`, `hlowIncl_eq`, the composite product map
                  -- `prodHom colHom = realHom (adaptedColSeqHom bSeq)`, `q`, `t₁`, `t₂`, `incl_qR`,
                  -- `incl_D'`, `lam_bar`, `f₁`, `AUmodΔ`, `q_AU`, `i_bar`, `qR_to_AU`,
                  -- `H_ann = adaptedAnnihilator`, ALL surjectivities/injectivities, ALL FOUR `logCard`
                  -- limits, BOTH flag size-difference identities, AND both squares!):
                  mt.W.castHom hH1 hA mt.incl₁ =
                    real.realHom (A_seq.subIncl (fun m => Δ_fin m ⊔ R_ref_fin m) (fun _ => bot_le) (fun _ => le_top)) ∧
                  mt.W.castHom hH2 hA mt.incl₂ =
                    real.realHom (A_seq.subIncl Δ_fin (fun _ => bot_le) (fun _ => le_top)) ∧
                  mt.W.castHom hH1' hA mt.incl₁' =
                    real.realHom (A_seq.subIncl (fun m => Δ_fin m ⊔ R_tr_fin m) (fun _ => bot_le) (fun _ => le_top)) ∧
                  mt.W.castHom hH2' hA mt.incl₂' =
                    real.realHom (A_seq.subIncl Δ_fin (fun _ => bot_le) (fun _ => le_top)) ∧
                  (∀ (Y : mt.W.Obj) (f : ∀ k : Fin d, mt.W.Hom (mt.ColSrc (c_ref k)) Y) (k : Fin d),
                    mt.W.compHom (mt.W.castHom hColSrc rfl (mt.W.prodHom f))
                      (real.realHom (colCoordInjSeqHom (d := d) (NSeq := NSeq) k)) =
                    mt.W.castHom (hColSrc_k k) rfl (f k)) ∧
                  (∀ (Y : mt.W.Obj) (g₁ g₂ : mt.W.Hom (real.realObj U_seq) Y),
                    (∀ k : Fin d,
                      mt.W.compHom g₁ (real.realHom (colCoordInjSeqHom (d := d) (NSeq := NSeq) k)) =
                        mt.W.compHom g₂ (real.realHom (colCoordInjSeqHom (d := d) (NSeq := NSeq) k))) →
                    g₁ = g₂) ∧
                  -- Common-ultrafilter (`mt.U_col`) representative quotient grading on the `d`-fold hybrid
            -- product metric space (`v1` 1270--1284, 2046--2089; eliminates unlinked `physGrade`,
            -- `hPhys_lip`, `hPhys_step_cal`, and one-sided arbitrarily late `hState_grade_le`):
            -- equips `(UProdState m, uProdDist m)` and quotient state spaces `(QuotState m K,
            -- quotDist m K, quotLen m K)` with `C_qLen`-Lipschitz `quotLen`, nonexpansive fixed-section
            -- grading `gradeQuot m K σ : UProdState m → QuotState m K`, product representation
            -- `uProdRep (fun m => uHybrid m 0) (mt.W.prodState ...)`, quotient representation `quotRep`
            -- with exact `mt.U_col`-ultralimit wire size `quotLen →_{mt.U_col} mt.W.size R`,
            -- universal wire domination `∀ Z, mt.W.Arrow q_K J Z → mt.W.le R Z` (evaluated at
            -- `Z = q_! J` via `arrow_pushforward_proj` to give `R ≤ q_! J`), and all-step calibration
            -- of `quotLen (gradeQuot σ (uHybrid (Fin.last d)))` to `pg.quotGrade (prodMixedDigitStep)`.
            -- Lean PROVES:
            -- (1) `uProdDist m (uHybrid m 0) (uHybrid m (Fin.last d)) ≤ ∑ k, mt.markerSeqDist (c_ref k) m`
            --     by `d`-step triangle inequality (`dist_hybrid_zero_last_le_sum`),
            -- (2) `C_qLen * ∑ k, mt.markerSeqDist (c_ref k) m → 0` (`sum_markerSeqDist_mul_eventually_le`),
            -- (3) exact `quotGrade` equality `prodMixedDigitStep = torusBoxIdx (k := 2 * d)`,
            -- (4) `W.logCard (U_seq / K_fin) = W.logCard AUmodΔ` + adapted capacity convergence on `mt.U_col`,
            -- (5) BOTH `R = W.hot` and pushforward hotness `W.pushforward q_K J = W.hot` via
            --     `pushforward_hot_of_ultrafilter_quotient_grading`!
            (∃ (pg : PreQuotientSourceMarkerGrading mt.W
                (mt.W.prodObj (fun k => mt.ColSrc (c_ref k))) d
                (fun m => mixedBoxSide B_res weight (kSeq m))
                (fun m => mixedBoxCount C_res weight (kSeq m) (ℓSeq (sub m)))
                (fun _ => Nat.pow_pos Nat.zero_lt_two)
                (fun m => Nat.mul_pos (Nat.pow_pos Nat.zero_lt_two) (hprime (sub m)).pos)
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
                      (ℓSeq (sub m)) (hprime (sub m)).pos
                      ((colProdToHalfFin d (NSeq m)).symm x)))))

/-- Galois stability predicate for `StableKernelInputFromTorusSeparation`. -/
def StableKernelInputFromTorusSeparation.IsGaloisStable
    {n : ℕ} (inp : StableKernelInputFromTorusSeparation n) (ℓ : ℕ)
    (Δ : Submodule (ZMod ℓ) (Fin n → ZMod ℓ)) : Prop :=
  ∀ γ : inp.GalIdx ℓ, ∀ w ∈ Δ, inp.galOp ℓ γ w ∈ Δ

/-! ### 2. Block-Diagonal Polynomial Projection & Proposition 5.2 Interface (`v1` lines 2160--2273) -/

/-- Variable selector mapping on-block variables to `X v` and off-block variables to `0`. -/
noncomputable def blockVarMap {n : ℕ} {R : Type*} [CommSemiring R]
    (blockId : Fin n → ℕ) (v : MatInvVar n) : MvPolynomial (MatInvVar n) R :=
  match v with
  | Sum.inl (a, b) => if blockId a = blockId b then MvPolynomial.X v else 0
  | Sum.inr (a, b) => if blockId a = blockId b then MvPolynomial.X v else 0

/-- Polynomial projection setting all off-block matrix/inverse variables to `0` over `R`. -/
noncomputable def diagBlockProj {n : ℕ} {R : Type*} [CommSemiring R]
    (blockId : Fin n → ℕ) :
    MvPolynomial (MatInvVar n) R →+* MvPolynomial (MatInvVar n) R :=
  MvPolynomial.eval₂Hom MvPolynomial.C (blockVarMap (R := R) blockId)

/-- Strengthened Proposition 5.2 input chaining `StableKernelInputFromTorusSeparation` AND
replacing `hpsi_mod_surj` with block-diagonal-only surjectivity onto `diagBlockProj blockId f`. -/
structure ResidualEquationsInputFromBlockProj (n : ℕ) where
  M_complex : Set (Matrix.GeneralLinearGroup (Fin n) ℂ)
  M_padic : ∀ (ℓ : ℕ) [Fact ℓ.Prime], Subgroup (Matrix.GeneralLinearGroup (Fin n) ℤ_[ℓ])
  Gamma : ∀ (ℓ : ℕ) [Fact ℓ.Prime], Subgroup (Matrix.GeneralLinearGroup (Fin n) ℤ_[ℓ])
  hGamma_le_M : ∀ (ℓ : ℕ) [Fact ℓ.Prime], Gamma ℓ ≤ M_padic ℓ
  hIntegral_vanishes_on_red :
    ∀ (ℓ : ℕ) [Fact ℓ.Prime] (D : ℕ) (F : MvPolynomial (MatInvVar n) ℤ),
      F ∈ IntegralMatrixRelations M_complex D →
      redMatInvPoly ℓ F ∈ ResidualMatrixRelations (reducedImage (Gamma ℓ)) D
  weights : ℕ → Finset ℤ
  badFrobFactor : ℕ → ℕ
  hbadFrobFactor_pos : ∀ D : ℕ, 0 < badFrobFactor D
  frobCharPoly : ℕ → ℤ → Polynomial ℤ
  hfrob_coprime :
    ∀ (D : ℕ) (i j : ℤ), i ∈ weights D → j ∈ weights D → i ≠ j →
      IsCoprime ((frobCharPoly D i).map (Int.castRingHom ℚ))
        ((frobCharPoly D j).map (Int.castRingHom ℚ))
  frobOp :
    ∀ (D ℓ : ℕ) [Fact ℓ.Prime], ¬ (ℓ ∣ badFrobFactor D) →
      MvPolynomial (MatInvVar n) (ZMod ℓ) →ₗ[ZMod ℓ] MvPolynomial (MatInvVar n) (ZMod ℓ)
  hfrobOp_preserves :
    ∀ (D ℓ : ℕ) [Fact ℓ.Prime] (hndvd : ¬ (ℓ ∣ badFrobFactor D))
      (f : MvPolynomial (MatInvVar n) (ZMod ℓ)),
      f ∈ ResidualMatrixRelations (reducedImage (Gamma ℓ)) D →
      frobOp D ℓ hndvd f ∈ ResidualMatrixRelations (reducedImage (Gamma ℓ)) D
  hfrobOp_annihil :
    ∀ (D ℓ : ℕ) [Fact ℓ.Prime] (hndvd : ¬ (ℓ ∣ badFrobFactor D))
      (f : MvPolynomial (MatInvVar n) (ZMod ℓ)),
      f ∈ ResidualMatrixRelations (reducedImage (Gamma ℓ)) D →
      Polynomial.aeval (frobOp D ℓ hndvd)
        ((weights D).prod (fun j => (frobCharPoly D j).map (Int.castRingHom (ZMod ℓ)))) f = 0
  auxRank : ℕ → ℤ → ℕ
  auxInput : ∀ (D : ℕ) (j : ℤ), StableKernelInputFromTorusSeparation (auxRank D j)
  auxMinor : ℕ → ℤ → ℤ
  hauxMinor_ne : ∀ (D : ℕ) (j : ℤ), j ∈ weights D → auxMinor D j ≠ 0
  psi : ∀ (D : ℕ) (j : ℤ),
    (Fin (auxRank D j) → ℤ) →ₗ[ℤ] MvPolynomial (MatInvVar n) ℤ
  hpsi_lam : ∀ (D : ℕ) (j : ℤ) (v : Fin (auxRank D j) → ℤ),
    (auxInput D j).lam v = evalMatInv (psi D j v) 1 1
  hpsi_annihilator : ∀ (D : ℕ) (j : ℤ), j ∈ weights D →
    ∀ v ∈ saturatedLattice (rowSpaceAnnihilator (auxInput D j).rowSpace),
      psi D j v ∈ IntegralMatrixRelations M_complex D
  blockId : Fin n → ℕ
  hOffBlock_vanish :
    ∀ (a b : Fin n), blockId a ≠ blockId b →
      ∀ g ∈ M_complex, g.val a b = 0 ∧ g.inv a b = 0
  hpsi_deg : ∀ (D : ℕ) (j : ℤ), j ∈ weights D →
    ∀ i : Fin (auxRank D j), (psi D j (Pi.single i 1)).totalDegree ≤ D
  hpsi_block_proj_surj :
    ∀ (D : ℕ) (j : ℤ), j ∈ weights D →
      ∀ (ℓ : ℕ) [Fact ℓ.Prime] (hndvd : ¬ (ℓ ∣ badFrobFactor D)),
        (∀ a ∈ weights D, ∀ b ∈ weights D, a ≠ b →
          IsCoprime ((frobCharPoly D a).map (Int.castRingHom (ZMod ℓ)))
            ((frobCharPoly D b).map (Int.castRingHom (ZMod ℓ)))) →
        ¬ ((ℓ : ℤ) ∣ auxMinor D j) →
        ∀ f : MvPolynomial (MatInvVar n) (ZMod ℓ),
          f ∈ ResidualMatrixRelations (reducedImage (Gamma ℓ)) D →
          Polynomial.aeval (frobOp D ℓ hndvd)
            ((frobCharPoly D j).map (Int.castRingHom (ZMod ℓ))) f = 0 →
          ∃ w : Fin (auxRank D j) → ZMod ℓ,
            diagBlockProj blockId f =
              Finset.univ.sum (fun i =>
                MvPolynomial.C (w i) * redMatInvPoly ℓ (psi D j (Pi.single i 1)))
  hpsi_equivariant :
    ∀ (D : ℕ) (j : ℤ), j ∈ weights D →
      ∀ (ℓ : ℕ) [Fact ℓ.Prime] (γ : (auxInput D j).GalIdx ℓ),
        ∃ (g_γ : Matrix.GeneralLinearGroup (Fin n) (ZMod ℓ)) (c_γ : ZMod ℓ),
          g_γ ∈ reducedImage (Gamma ℓ) ∧
          ∀ (w : Fin (auxRank D j) → ZMod ℓ)
            (x : Matrix.GeneralLinearGroup (Fin n) (ZMod ℓ)),
            evalGL (Finset.univ.sum (fun i =>
              MvPolynomial.C ((auxInput D j).galOp ℓ γ w i) *
                redMatInvPoly ℓ (psi D j (Pi.single i 1)))) x =
            c_γ * evalGL (Finset.univ.sum (fun i =>
              MvPolynomial.C (w i) *
                redMatInvPoly ℓ (psi D j (Pi.single i 1)))) (x * g_γ)

/-! ### 3. Ultrametric Valuation, Lemma 3.1 (`GalSpec`), & Proposition 3.2 Interface (`v1` lines 318--535) -/

/-- Strengthened Lemma 3.1 input with ultrametric derivative minimum, faithful root action
recovering `wildGroup ≃* GalSpec e₀` (without assuming `toGal` is a homomorphism), and
Abrashkin Theorem 4.5 invoked directly on `GalSpec e₀`. -/
structure GaussFieldUltrametricSpecInput (n p : ℕ) [Fact p.Prime] (D : ℝ) where
  hD_nonneg : 0 ≤ D
  wildGroup : Subgroup (Matrix.GeneralLinearGroup (Fin n) (ZMod p))
  wildGroup_isPGroup : IsPGroup p wildGroup
  hTrivial_zero : wildGroup = ⊥ → D = 0
  specIndex : ℕ → ℕ
  specUpperBreak : ℕ → ℝ
  hspecIndex_ge : ∀ e₀ : ℕ, 0 < e₀ → e₀ ≤ specIndex e₀
  K' : ℕ → Type
  instAddCommGroup : ∀ e₀, AddCommGroup (K' e₀)
  val : ∀ e₀, @AdditiveValuation (K' e₀) (instAddCommGroup e₀)
  q : ℕ
  hq_pos : 0 < q
  derivTerm : ∀ e₀, Fin q → K' e₀
  derivCoeffVal : ℕ → Fin q → ℝ
  hderivTerm_val : ∀ e₀ (i : Fin q), 0 < e₀ →
    derivTerm e₀ i ≠ 0 →
    (val e₀).v (derivTerm e₀ i) =
      derivCoeffVal e₀ i + (i.val : ℝ) / ((q : ℝ) * (specIndex e₀ : ℝ))
  hderivCoeff_ge : ∀ e₀ (i : Fin q), 0 < e₀ →
    derivTerm e₀ i ≠ 0 → D ≤ derivCoeffVal e₀ i
  hderiv_min_idx : ∀ e₀, 0 < e₀ →
    ∃ i_b : Fin q, derivTerm e₀ i_b ≠ 0 ∧ derivCoeffVal e₀ i_b = D
  hderiv_distinct : ∀ e₀ (i j : Fin q), 0 < e₀ → i ≠ j →
    derivTerm e₀ i ≠ 0 → derivTerm e₀ j ≠ 0 →
    (val e₀).v (derivTerm e₀ i) ≠ (val e₀).v (derivTerm e₀ j)
  GalSpec : ℕ → Type
  instGroupGalSpec : ∀ e₀, Group (GalSpec e₀)
  galActSpec : ∀ e₀, GalSpec e₀ → K' e₀ → K' e₀
  hgalActSpec_mul : ∀ e₀ (τ₁ τ₂ : GalSpec e₀) (x : K' e₀),
    let _ := instGroupGalSpec e₀
    galActSpec e₀ (τ₁ * τ₂) x = galActSpec e₀ τ₁ (galActSpec e₀ τ₂ x)
  precM : ℕ → ℝ
  hprecM : ∀ e₀, 0 < e₀ → 3 * D + 5 < precM e₀
  approxPoly : ∀ e₀, wildGroup → K' e₀ → K' e₀
  approxRoot : ∀ e₀, wildGroup → K' e₀
  liftedRoot : ∀ e₀, wildGroup → K' e₀
  toGal : ∀ e₀, wildGroup → GalSpec e₀
  htoGal_surj : ∀ e₀, 0 < e₀ → Function.Surjective (toGal e₀)
  hgalActSpec_faith : ∀ e₀ (τ₁ τ₂ : GalSpec e₀), 0 < e₀ →
    (∀ g : wildGroup, galActSpec e₀ τ₁ (liftedRoot e₀ g) = galActSpec e₀ τ₂ (liftedRoot e₀ g)) →
    τ₁ = τ₂
  hhensel : ∀ e₀ (g : wildGroup), 0 < e₀ →
    liftedRoot e₀ g ≠ approxRoot e₀ g →
    let _ := instAddCommGroup e₀
    precM e₀ - D - 1 / (specIndex e₀ : ℝ) < (val e₀).v (liftedRoot e₀ g - approxRoot e₀ g)
  hroot_sep : ∀ e₀ (g h : wildGroup), 0 < e₀ → g ≠ h →
    let _ := instAddCommGroup e₀
    approxRoot e₀ g ≠ approxRoot e₀ h ∧
      (val e₀).v (approxRoot e₀ g - approxRoot e₀ h) < D + 1 / (specIndex e₀ : ℝ)
  hcomp_cong : ∀ e₀ (g h : wildGroup), 0 < e₀ →
    approxPoly e₀ g (approxRoot e₀ h) ≠ approxRoot e₀ (h * g) →
    let _ := instAddCommGroup e₀
    precM e₀ < (val e₀).v (approxPoly e₀ g (approxRoot e₀ h) - approxRoot e₀ (h * g))
  hlip_valring : ∀ e₀ (g h : wildGroup), 0 < e₀ →
    liftedRoot e₀ h ≠ approxRoot e₀ h →
    approxPoly e₀ g (liftedRoot e₀ h) ≠ approxPoly e₀ g (approxRoot e₀ h) →
    let _ := instAddCommGroup e₀
    (val e₀).v (liftedRoot e₀ h - approxRoot e₀ h) ≤
      (val e₀).v (approxPoly e₀ g (liftedRoot e₀ h) - approxPoly e₀ g (approxRoot e₀ h))
  hgal_perm : ∀ e₀ (h g : wildGroup), 0 < e₀ →
    ∃ k : wildGroup, galActSpec e₀ (toGal e₀ h) (liftedRoot e₀ g) = liftedRoot e₀ k
  hgal_val_pres : ∀ e₀ (h : wildGroup) (x y : K' e₀), 0 < e₀ →
    let _ := instAddCommGroup e₀
    (val e₀).v (galActSpec e₀ (toGal e₀ h) x - galActSpec e₀ (toGal e₀ h) y) = (val e₀).v (x - y)
  hgal_approx : ∀ e₀ (h g : wildGroup), 0 < e₀ →
    galActSpec e₀ (toGal e₀ h) (approxRoot e₀ g) = approxPoly e₀ g (liftedRoot e₀ h)
  hspec_upper_integral : ∀ e₀ : ℕ, 0 < e₀ →
    let _ := instAddCommGroup e₀
    (val e₀).v (Finset.univ.sum (derivTerm e₀)) ≤
      (1 + specUpperBreak e₀) / (specIndex e₀ : ℝ)
  hAbrashkin_on_GalSpec :
    ∀ (e₀ s : ℕ), 0 < e₀ → s < p →
      let _ := instGroupGalSpec e₀
      (∀ τ : GalSpec e₀, τ ^ p = 1) →
      (⊤ : Subgroup (GalSpec e₀)).lowerCentralSeries s = ⊥ →
      specUpperBreak e₀ ≤ (specIndex e₀ : ℝ) * (1 + (s : ℝ) / ((p : ℝ) - 1))

/-- Strengthened Proposition 3.2 input (`v1` lines 504 & 554--556) eliminating BOTH raw
`hD_integral` AND unattained `hD_upper` by supplying cofinal smaller piecewise-linear cuts
`b' < Real.log a / Real.log p` on which `GaussFieldRationalSpecInput n p (D b')` (at `p = ℓ`,
retaining both trivial and nontrivial wild-group branches via `lem_3_1_of_rational_spec`) or
`D b' ≤ ((Nat.card G).factorization p : ℝ)` (at `p ≠ ℓ`) holds directly! -/
structure MarkedTorsorRadiusInputC97
    (n ℓ p : ℕ) [Fact ℓ.Prime] [Fact p.Prime]
    (a : ℝ) (e : ℕ)
    (G : Subgroup (Matrix.GeneralLinearGroup (Fin n) (ZMod ℓ))) where
  ha : 0 < a
  he : e = 1 ∨ e = ℓ
  D : ℝ → ℝ
  Dslope : ℝ → ℝ
  compDeg : ℝ → ℕ
  u_join : ℝ
  hu_join_le : u_join ≤ Real.log a / Real.log p
  hcompDeg_below : ∀ u, u < u_join → compDeg u = e
  hcompDeg_above : ∀ u, u_join < u → u < Real.log a / Real.log p → e < compDeg u
  hD_init : (if e = p then (1 : ℝ) else 0) ≤ D u_join
  hCTT_genus :
    ∀ u, u_join < u → u < Real.log a / Real.log p →
      ∃ (g b : ℕ), e ∣ compDeg u ∧ 1 ≤ b ∧
        (2 * (g : ℝ) - 2) =
          -(compDeg u : ℝ) / (e : ℝ) - (b : ℝ) + (compDeg u : ℝ) * Dslope u
  hCTT_annulus :
    ∀ u₁ u₂, u_join ≤ u₁ → u₁ < u₂ → u₂ < Real.log a / Real.log p →
      ∃ (m' g' b' : ℕ), 0 < m' ∧ 2 ≤ b' ∧
        (m' : ℝ) * (Dslope u₂ - Dslope u₁) = 2 * (g' : ℝ) + (b' : ℝ) - 2
  /-- Cofinal smaller cuts `b' < Real.log a / Real.log p` carrying finite piecewise-linear grids
  for `D` with slope `Dslope` AND localized étale-sheet Gauss specialization data at `D b'`
  (`p = ℓ`, retaining both trivial and nontrivial wild-group branches via `lem_3_1_of_rational_spec`)
  or tame bound `D b' ≤ v_p(|G|)` (`p ≠ ℓ`), eliminating both `hD_integral` and `hD_upper`! -/
  hcofinal_cuts :
    u_join < Real.log a / Real.log p →
    ∀ b₀ : ℝ, u_join < b₀ → b₀ < Real.log a / Real.log p →
      ∃ b' : ℝ, b₀ ≤ b' ∧ b' < Real.log a / Real.log p ∧
        (p = ℓ → Nonempty (GaussFieldRationalSpecInput n p (D b'))) ∧
        (p ≠ ℓ → D b' ≤ ((Nat.card G).factorization p : ℝ)) ∧
        ∃ (m : ℕ) (t : Fin (m + 1) → ℝ),
          t 0 = u_join ∧
          t (Fin.last m) = b' ∧
          (∀ i : Fin m, t i.castSucc < t i.succ) ∧
          (∀ i : Fin m,
            ∃ u : ℝ, t i.castSucc < u ∧ u < t i.succ ∧
              D (t i.succ) - D (t i.castSucc) = Dslope u * (t i.succ - t i.castSucc))
  hHilbert_tame :
    p ≠ ℓ → u_join < Real.log a / Real.log p →
      ∃ (P : Subgroup (Matrix.GeneralLinearGroup (Fin n) (ZMod ℓ)))
        (t₀ j : ℕ),
        IsPGroup p P ∧
        2 ≤ Nat.card P ∧
        0 < t₀ ∧
        Nat.Coprime p t₀ ∧
        1 ≤ j ∧
        (t₀ / Nat.gcd t₀ j) ∣ Nat.card (normalizerAutImage P) ∧
        (t₀ : ℝ) * (Nat.card P : ℝ) * Dslope u_join ≥
          (j : ℝ) * ((Nat.card P : ℝ) - 1)
  /-- Complete characteristic-`0` ultrametric field `(K', val)` with `val.v p = 1` (intended
  geometric host for the one-variable Tate algebras `T_ρ` on cuts below `u_join`). -/
  K' : Type
  instFieldK' : Field K'
  instCharZeroK' : CharZero K'
  val : FieldAdditiveValuation K'
  hComp : val.IsComplete
  hv_p : val.v (p : K') = 1
  /-- Cofinal cut predicate below `u_join` (`v1` lines 609--610; intended geometric application:
  value-group radii; active even when `u_join = Real.log a / Real.log p`). -/
  AdmissibleCut : ℝ → Prop
  hAdmissible_cofinal :
    ∀ b₀ : ℝ, b₀ < u_join → ∃ u_cut : ℝ, AdmissibleCut u_cut ∧ b₀ ≤ u_cut ∧ u_cut < u_join
  /-- Local Tate-algebra Kummer presentation `y^e = F₀ u * (1 + w u (t))` on each admissible cut
  `u_cut < u_join` (`Pic(T_ρ) = 0`, `v1` lines 632--636), with marked germ value `s₀ u` at `0`. -/
  F₀ : ℝ → K'
  s₀ : ℝ → K'
  hs₀_ne : ∀ u, AdmissibleCut u → u < u_join → s₀ u ≠ 0
  hs₀_pow : ∀ u, AdmissibleCut u → u < u_join → (s₀ u) ^ e = F₀ u
  w : ℝ → ℕ → K'
  hw0 : ∀ u, AdmissibleCut u → u < u_join → w u 0 = 0
  c_margin : ℝ → ℝ
  hc_pos : ∀ u, AdmissibleCut u → u < u_join → 0 < c_margin u
  hw_gauss : ∀ u, AdmissibleCut u → u < u_join →
    ∀ k : ℕ, 1 ≤ k → w u k ≠ 0 → c_margin u ≤ val.v (w u k) + (k : ℝ) * (-u)
  hw_tail : ∀ u, AdmissibleCut u → u < u_join →
    ∀ B : ℝ, ∃ M : ℕ, ∀ k : ℕ, M ≤ k → w u k ≠ 0 → B ≤ val.v (w u k) + (k : ℝ) * (-u)
  /-- Non-tautological analytic transition-unit series `u_tr(t) = u₀_tr * (1 + v_tr(t))` between
  any two admissible cuts `u₁, u₂ < u_join` on their common unshrunk overlap `D_{p^{min u₁ u₂}}`
  (zero free pointwise `hu_unit` hypothesis!). -/
  u₀_tr : ℝ → ℝ → K'
  hu₀_tr_ne : ∀ u₁ u₂, AdmissibleCut u₁ → u₁ < u_join → AdmissibleCut u₂ → u₂ < u_join →
    u₀_tr u₁ u₂ ≠ 0
  hzero_compat : ∀ u₁ u₂, AdmissibleCut u₁ → u₁ < u_join → AdmissibleCut u₂ → u₂ < u_join →
    s₀ u₂ = u₀_tr u₁ u₂ * s₀ u₁
  v_tr : ℝ → ℝ → ℕ → K'
  hv_tr0 : ∀ u₁ u₂, AdmissibleCut u₁ → u₁ < u_join → AdmissibleCut u₂ → u₂ < u_join →
    v_tr u₁ u₂ 0 = 0
  c_tr : ℝ → ℝ → ℝ
  hc_tr_pos : ∀ u₁ u₂, AdmissibleCut u₁ → u₁ < u_join → AdmissibleCut u₂ → u₂ < u_join →
    0 < c_tr u₁ u₂
  hv_tr_gauss : ∀ u₁ u₂, AdmissibleCut u₁ → u₁ < u_join → AdmissibleCut u₂ → u₂ < u_join →
    ∀ k : ℕ, 1 ≤ k → v_tr u₁ u₂ k ≠ 0 →
      c_tr u₁ u₂ ≤ val.v (v_tr u₁ u₂ k) + (k : ℝ) * (-(min u₁ u₂))
  hv_tr_tail : ∀ u₁ u₂, AdmissibleCut u₁ → u₁ < u_join → AdmissibleCut u₂ → u₂ < u_join →
    ∀ B : ℝ, ∃ M : ℕ, ∀ k : ℕ, M ≤ k → v_tr u₁ u₂ k ≠ 0 →
      B ≤ val.v (v_tr u₁ u₂ k) + (k : ℝ) * (-(min u₁ u₂))
  hcoboundary : ∀ u₁ u₂, AdmissibleCut u₁ → u₁ < u_join → AdmissibleCut u₂ → u₂ < u_join →
    ∀ t wt₁ wt₂ vt : K',
      (t = 0 ∨ -(min u₁ u₂) + (if e = p then (p : ℝ) / ((p : ℝ) - 1) else 0) ≤ val.v t) →
      IsSeriesLim val (w u₁) t wt₁ →
      IsSeriesLim val (w u₂) t wt₂ →
      IsSeriesLim val (v_tr u₁ u₂) t vt →
      F₀ u₂ * (1 + wt₂) = (u₀_tr u₁ u₂ * (1 + vt)) ^ e * (F₀ u₁ * (1 + wt₁))
  /-- Marked-center reference anchor (`v1` lines 619--626, 646--651): pins `s₀ u_ref` to the
  coordinate `idCoord_ref` of the original marked identity at zero in one admissible reference
  trivialization, eliminating the global `μ_e`-shift ambiguity across cuts via `hzero_compat`. -/
  u_ref : ℝ
  hu_ref_adm : AdmissibleCut u_ref
  hu_ref_lt : u_ref < u_join
  idCoord_ref : K'
  hs₀_ref_anchor : s₀ u_ref = idCoord_ref
  /-- Geometric descent from a compatible cut-indexed analytic Tate-algebra Kummer section family
  covering EVERY real log-radius `b < Real.log r / Real.log p` (as well as every `K'`-point)
  with ONE chosen coefficient series `gCoeff u` + evaluation `gSec u` per admissible cut BEFORE
  quantifying over points `t`, anchored at `s₀ u_ref = idCoord_ref` and gluing across all pairs
  of admissible cuts via the transition coboundary, to `MarkingExtends r`. -/
  MarkingExtends : ℝ → Prop
  hMarking_of_compatible_sections :
    ∀ r : ℝ, 0 < r →
      (∃ (gCoeff : ℝ → ℕ → K') (gSec : ℝ → K' → K'),
        (∀ u, AdmissibleCut u → u < u_join →
          gCoeff u 0 = 1 ∧
          gSec u 0 = 1 ∧
          (∀ B : ℝ, ∃ M : ℕ, ∀ k : ℕ, M ≤ k → gCoeff u k ≠ 0 →
            B ≤ val.v (gCoeff u k) +
              (k : ℝ) * (-u + (if e = p then (p : ℝ) / ((p : ℝ) - 1) else 0))) ∧
          ∀ t : K',
            (t = 0 ∨ -u + (if e = p then (p : ℝ) / ((p : ℝ) - 1) else 0) ≤ val.v t) →
            IsSeriesLim val (gCoeff u) t (gSec u t) ∧
            ∃ wt : K', IsSeriesLim val (w u) t wt ∧
              (s₀ u * gSec u t) ^ e = F₀ u * (1 + wt)) ∧
        (∀ b : ℝ, b < Real.log r / Real.log (p : ℝ) →
          ∃ u, AdmissibleCut u ∧ u < u_join ∧
            b ≤ u - (if e = p then (p : ℝ) / ((p : ℝ) - 1) else 0)) ∧
        (∀ t : K',
          (t = 0 ∨ -Real.log r / Real.log (p : ℝ) < val.v t) →
          ∃ u, AdmissibleCut u ∧ u < u_join ∧
            (t = 0 ∨ -u + (if e = p then (p : ℝ) / ((p : ℝ) - 1) else 0) ≤ val.v t)) ∧
        (∀ u, AdmissibleCut u → u < u_join → s₀ u = u₀_tr u_ref u * idCoord_ref) ∧
        (∀ u₁ u₂, AdmissibleCut u₁ → u₁ < u_join → AdmissibleCut u₂ → u₂ < u_join →
          ∀ t : K',
            (t = 0 ∨ -u₁ + (if e = p then (p : ℝ) / ((p : ℝ) - 1) else 0) ≤ val.v t) →
            (t = 0 ∨ -u₂ + (if e = p then (p : ℝ) / ((p : ℝ) - 1) else 0) ≤ val.v t) →
            ∃ vt : K', IsSeriesLim val (v_tr u₁ u₂) t vt ∧
              s₀ u₂ * gSec u₂ t = (u₀_tr u₁ u₂ * (1 + vt)) * (s₀ u₁ * gSec u₁ t))) →
      MarkingExtends r

/-! ### 4. Dual-Number Tangent Evaluation & Section 6 Interface (`v1` lines 2368--2443) -/

/-- Dual-number tangent matrix `1 + ε Y` over `DualNumber R`. -/
def dualTangentMat {n : ℕ} {R : Type*} [CommRing R]
    (Y : Matrix (Fin n) (Fin n) R) : Matrix (Fin n) (Fin n) (DualNumber R) :=
  fun i j => TrivSqZeroExt.inl ((1 : Matrix (Fin n) (Fin n) R) i j) + TrivSqZeroExt.inr (Y i j)

/-- Inverse dual-number tangent matrix `1 - ε Y` over `DualNumber R`. -/
def dualTangentInvMat {n : ℕ} {R : Type*} [CommRing R]
    (Y : Matrix (Fin n) (Fin n) R) : Matrix (Fin n) (Fin n) (DualNumber R) :=
  fun i j => TrivSqZeroExt.inl ((1 : Matrix (Fin n) (Fin n) R) i j) + TrivSqZeroExt.inr (-Y i j)

/-- Verification that `(1 + ε Y)(1 - ε Y) = 1` over `DualNumber R`. -/
theorem dualTangentMat_mul_inv {n : ℕ} {R : Type*} [CommRing R]
    (Y : Matrix (Fin n) (Fin n) R) :
    dualTangentMat Y * dualTangentInvMat Y = 1 := by
  ext i j
  · simp only [Matrix.mul_apply, dualTangentMat, dualTangentInvMat,
      TrivSqZeroExt.fst_sum, TrivSqZeroExt.fst_mul, TrivSqZeroExt.fst_add,
      TrivSqZeroExt.fst_inl, TrivSqZeroExt.fst_inr, add_zero]
    have h1 : (Finset.univ.sum fun k : Fin n =>
        (1 : Matrix (Fin n) (Fin n) R) i k * (1 : Matrix (Fin n) (Fin n) R) k j) =
        (((1 : Matrix (Fin n) (Fin n) R) * 1 : Matrix (Fin n) (Fin n) R) i j) := rfl
    rw [h1, mul_one]
    by_cases hij : i = j
    · subst hij; simp
    · simp [hij]
  · simp only [Matrix.mul_apply, dualTangentMat, dualTangentInvMat,
      TrivSqZeroExt.snd_sum, TrivSqZeroExt.snd_mul, TrivSqZeroExt.snd_add,
      TrivSqZeroExt.fst_add, TrivSqZeroExt.fst_inl, TrivSqZeroExt.fst_inr,
      TrivSqZeroExt.snd_inl, TrivSqZeroExt.snd_inr, add_zero, zero_add,
      smul_eq_mul, MulOpposite.smul_eq_mul_unop, MulOpposite.unop_op]
    have hsum : (Finset.univ.sum fun k : Fin n =>
        (1 : Matrix (Fin n) (Fin n) R) i k * -Y k j +
        (1 : Matrix (Fin n) (Fin n) R) k j * Y i k) =
        -Y i j + Y i j := by
      rw [Finset.sum_add_distrib]
      have hL : (Finset.univ.sum fun k : Fin n =>
          (1 : Matrix (Fin n) (Fin n) R) i k * -Y k j) = -Y i j := by
        rw [Finset.sum_eq_single i]
        · simp
        · intro k _ hki; simp [Ne.symm hki]
        · intro hi; exact absurd (Finset.mem_univ i) hi
      have hR : (Finset.univ.sum fun k : Fin n =>
          (1 : Matrix (Fin n) (Fin n) R) k j * Y i k) = Y i j := by
        rw [Finset.sum_eq_single j]
        · simp
        · intro k _ hkj; simp [hkj]
        · intro hj; exact absurd (Finset.mem_univ j) hj
      rw [hL, hR]
    have hrhs : ((1 : Matrix (Fin n) (Fin n) (DualNumber R)) i j).snd = 0 := by
      by_cases hij : i = j
      · subst hij; simp
      · simp [hij]
    rw [hrhs]
    simpa [mul_comm] using hsum.trans (neg_add_cancel (Y i j))

/-- Verification that `(1 - ε Y)(1 + ε Y) = 1` over `DualNumber R`. -/
theorem dualTangentInvMat_mul {n : ℕ} {R : Type*} [CommRing R]
    (Y : Matrix (Fin n) (Fin n) R) :
    dualTangentInvMat Y * dualTangentMat Y = 1 := by
  have h := dualTangentMat_mul_inv (-Y)
  have h1 : dualTangentMat (-Y) = dualTangentInvMat Y := rfl
  have h2 : dualTangentInvMat (-Y) = dualTangentMat Y := by
    ext i j <;> simp [dualTangentInvMat, dualTangentMat]
  rw [h1, h2] at h
  exact h

/-- `1 + ε Y` as an explicit element of `GL_n(DualNumber R)`. -/
def dualTangentGL {n : ℕ} {R : Type*} [CommRing R]
    (Y : Matrix (Fin n) (Fin n) R) : Matrix.GeneralLinearGroup (Fin n) (DualNumber R) where
  val := dualTangentMat Y
  inv := dualTangentInvMat Y
  val_inv := dualTangentMat_mul_inv Y
  inv_val := dualTangentInvMat_mul Y

/-- Evaluate a polynomial `f : MvPolynomial (MatInvVar n) R` on `1 + ε Y ∈ GL_n(DualNumber R)`. -/
noncomputable def evalDualTangent {n : ℕ} {R : Type*} [CommRing R]
    (f : MvPolynomial (MatInvVar n) R)
    (Y : Matrix (Fin n) (Fin n) R) : DualNumber R :=
  evalGL (MvPolynomial.map (TrivSqZeroExt.inlHom R R) f) (dualTangentGL Y)

/-- Canonical inclusion homomorphism `GL_n(ℤ_[ℓ]) →* GL_n(ℚ_[ℓ])` induced by `ℤ_[ℓ] →+* ℚ_[ℓ]`. -/
noncomputable def padicGLToQℓ (n ℓ : ℕ) [Fact ℓ.Prime] :
    Matrix.GeneralLinearGroup (Fin n) ℤ_[ℓ] →* Matrix.GeneralLinearGroup (Fin n) ℚ_[ℓ] :=
  Units.map (RingHom.mapMatrix
    ({ toFun := ((↑) : ℤ_[ℓ] → ℚ_[ℓ])
       map_one' := by simp
       map_mul' := fun _ _ => by simp
       map_zero' := by simp
       map_add' := fun _ _ => by simp } : ℤ_[ℓ] →+* ℚ_[ℓ])).toMonoidHom

/-- A matrix `X ∈ Mat_n(ℚ_[ℓ])` is tangent at the identity to a subgroup `H ≤ GL_n(ℚ_[ℓ])` if
there exist `t_k ∈ ℚ_[ℓ] \ {0}` with `t_k → 0` and `g_k ∈ H` such that
`t_k⁻¹ • (g_k.val - 1) → X`. -/
def IsPadicTangentTo {n ℓ : ℕ} [Fact ℓ.Prime]
    (H : Subgroup (Matrix.GeneralLinearGroup (Fin n) ℚ_[ℓ]))
    (X : Matrix (Fin n) (Fin n) ℚ_[ℓ]) : Prop :=
  ∃ (tSeq : ℕ → ℚ_[ℓ]) (gSeq : ℕ → Matrix.GeneralLinearGroup (Fin n) ℚ_[ℓ]),
    (∀ k, tSeq k ≠ 0) ∧
    Filter.Tendsto tSeq Filter.atTop (nhds 0) ∧
    (∀ k, gSeq k ∈ H) ∧
    Filter.Tendsto (fun k => (tSeq k)⁻¹ • ((gSeq k).val - 1)) Filter.atTop (nhds X)

/-- Intrinsic `ℚ_[ℓ]` tangent Lie submodule of a subgroup `H ≤ GL_n(ℚ_[ℓ])` (`v1` lines
2507--2517): the `ℚ_[ℓ]`-linear span of all matrices tangent to `H` at the identity. -/
noncomputable def padicTangentLieSubmodule {n ℓ : ℕ} [Fact ℓ.Prime]
    (H : Subgroup (Matrix.GeneralLinearGroup (Fin n) ℚ_[ℓ])) :
    Submodule ℚ_[ℓ] (Matrix (Fin n) (Fin n) ℚ_[ℓ]) :=
  Submodule.span ℚ_[ℓ] { X | IsPadicTangentTo H X }

/-- Strengthened Section 6.2/6.3 input where `hlog_mem`, `hlog_span` (`U = LieS`), `hinv_zero`,
proper-subspace spanning, pre-supplied `J_poly`, generic affine Bézout (`hBezout_generic`, proved
unconditionally in `C97_AffineBezout`), mod-`ℓ` prime-to-`ℓ` Jordan commutativity (`hJordan_comm`,
proved in `C97_WittLiftJordan` via `H²`-averaging lift to `ℤ_[ℓ]` + finitely generated `ℚ`-subfield
embedding into `ℂ` from prime-independent classical complex Jordan `hJordan_complex`),
`hcomplete`, AND the exceptional-prime `FiniteIndex` conclusion `hExceptional_semisimple` (proved
in `C97_ExceptionalPrimeOpenness` from closedness of `S_padic` & `Gamma`, perfectness of the
intrinsic tangent space `padicTangentLieSubmodule`, and degree-2 Zariski density of open subgroups
of `Gamma` in `M_padic`, with BOTH local `p`-adic Lie steps `zeroDiff_openKer` & `cartan_open`
proved in pure Mathlib for every prime including `ℓ = 2`) are ALL derived in Lean! -/
structure SemisimpleReductionInputFromTangentAndBezout (n : ℕ)
    (M_complex : Set (Matrix.GeneralLinearGroup (Fin n) ℂ))
    (M_padic : ∀ (ℓ : ℕ) [Fact ℓ.Prime], Subgroup (Matrix.GeneralLinearGroup (Fin n) ℤ_[ℓ]))
    (S_padic : ∀ (ℓ : ℕ) [Fact ℓ.Prime], Subgroup (Matrix.GeneralLinearGroup (Fin n) ℤ_[ℓ]))
    (Gamma : ∀ (ℓ : ℕ) [Fact ℓ.Prime], Subgroup (Matrix.GeneralLinearGroup (Fin n) ℤ_[ℓ])) where
  dimS : ℕ
  C_S : ℕ
  hC_S : 0 < C_S
  E_def : ℕ
  J_jordan : ℕ
  hJ_jordan_pos : 1 ≤ J_jordan
  L_S : ℕ
  hE_lt_LS : E_def * (n - 1) < L_S
  hJ_lt_LS : J_jordan < L_S
  D_ss : ℕ
  hD_ss : 2 * Nat.factorial J_jordan ≤ D_ss
  hComm_in_S :
    ∀ (ℓ : ℕ) [Fact ℓ.Prime], L_S ≤ ℓ →
      ∀ g h : Matrix.GeneralLinearGroup (Fin n) ℤ_[ℓ],
        g ∈ M_padic ℓ → h ∈ M_padic ℓ → g * h * g⁻¹ * h⁻¹ ∈ S_padic ℓ
  hNoether_card :
    ∀ (ℓ : ℕ) [Fact ℓ.Prime], L_S ≤ ℓ →
      Nat.card (reducedImage (S_padic ℓ)) ≤ C_S * ℓ ^ dimS
  /-- Classical characteristic-0 Jordan's theorem on `GL_m(ℂ)` (Jordan 1878, invoked at `v1`
  lines 2401--2410), completely independent of `ℓ`, `LieS`, `U`, and `Gamma`: Lean lifts any
  finite prime-to-`ℓ` group `K ≤ Aut(LieS ⧸ U)` to `GL_m(ℤ_[ℓ])` via `H²`-averaging and embeds
  into `GL_m(ℂ)` to deduce `a ^ (J_jordan !) * b ^ (J_jordan !) = b ^ (J_jordan !) * a ^ (J_jordan !)`
  in `C97_WittLiftJordan`. -/
  hJordan_complex :
    ∀ (m : ℕ), m ≤ dimS →
      ∀ (G : Subgroup (Matrix.GeneralLinearGroup (Fin m) ℂ)), Finite G →
        ∃ A : Subgroup G, A.Normal ∧ (∀ x y : A, x * y = y * x) ∧ A.index ≤ J_jordan
  hGamma_closed :
    ∀ (ℓ : ℕ) [Fact ℓ.Prime], L_S ≤ ℓ → 2 * n < ℓ →
      IsClosed { A : Matrix (Fin n) (Fin n) ℤ_[ℓ] | ∃ g ∈ Gamma ℓ, g.val = A }
  hLie_tangent :
    ∀ (ℓ : ℕ) [Fact ℓ.Prime], L_S ≤ ℓ → 2 * n < ℓ →
      HasResidualEquationsAt M_complex (reducedImage (Gamma ℓ)) D_ss →
      ∃ (Eq_M : Set (MvPolynomial (MatInvVar n) (ZMod ℓ)))
        (Eq_S : Set (MvPolynomial (MatInvVar n) ℤ))
        (LieM LieS : Submodule (ZMod ℓ) (Matrix (Fin n) (Fin n) (ZMod ℓ))),
        Module.finrank (ZMod ℓ) LieS = dimS ∧
        (∀ f ∈ Eq_M, f.totalDegree ≤ E_def) ∧
        (∀ f ∈ Eq_M, ∀ h ∈ reducedImage (Gamma ℓ), evalGL f h = 0) ∧
        (∀ Y : Matrix (Fin n) (Fin n) (ZMod ℓ),
          (∀ f ∈ Eq_M, (evalDualTangent f Y).snd = 0) → Y ∈ LieM) ∧
        (∀ Y ∈ LieM, Y ^ n = 0 → Y ∈ LieS) ∧
        (∀ h ∈ reducedImage (Gamma ℓ), ∀ X ∈ LieS, h.val * X * h.inv ∈ LieS) ∧
        (∀ F ∈ IntegralMatrixRelations M_complex D_ss, ∀ Y ∈ LieS,
          (evalDualTangent (redMatInvPoly ℓ F) Y).snd = 0) ∧
        Submodule.span (ZMod ℓ)
          { Z : Matrix (Fin n) (Fin n) (ZMod ℓ) | ∃ Y ∈ LieS, ∃ X ∈ LieS, Z = Y * X - X * Y } =
          LieS ∧
        (∀ F ∈ Eq_S, ∀ y ∈ S_padic ℓ,
          evalGL (MvPolynomial.map (Int.castRingHom ℤ_[ℓ]) F) y = 0) ∧
        (∀ Y : Matrix (Fin n) (Fin n) (ZMod ℓ),
          (∀ F ∈ Eq_S, (evalDualTangent (redMatInvPoly ℓ F) Y).snd = 0) → Y ∈ LieS)
  /-- Exceptional-prime hypotheses (`v1` lines 2507--2517): closedness of `S_padic ℓ` and `Gamma ℓ`
  in `GL_n(ℤ_[ℓ])`, perfectness of the intrinsic tangent space of `S_padic ℓ`, and degree-2 Zariski
  density from open subgroups of `Gamma ℓ` to `(M_padic ℓ).map (padicGLToQℓ n ℓ)`. Lean derives
  `((Gamma ℓ ⊓ S_padic ℓ).subgroupOf (S_padic ℓ)).FiniteIndex` in `C97_ExceptionalPrimeOpenness`
  with ZERO Cartan/Bourbaki local-chart or open-kernel hypotheses (valid for every prime including `2`). -/
  hExceptional_semisimple :
    ∀ (ℓ : ℕ) [Fact ℓ.Prime],
      (ℓ < L_S ∨ ℓ ≤ 2 * n ∨ ¬ HasResidualEquationsAt M_complex (reducedImage (Gamma ℓ)) D_ss) →
      IsClosed (S_padic ℓ : Set (Matrix.GeneralLinearGroup (Fin n) ℤ_[ℓ])) ∧
      IsClosed (Gamma ℓ : Set (Matrix.GeneralLinearGroup (Fin n) ℤ_[ℓ])) ∧
      Submodule.span ℚ_[ℓ]
        { Z : Matrix (Fin n) (Fin n) ℚ_[ℓ] |
          ∃ X ∈ padicTangentLieSubmodule ((S_padic ℓ).map (padicGLToQℓ n ℓ)),
          ∃ Y ∈ padicTangentLieSubmodule ((S_padic ℓ).map (padicGLToQℓ n ℓ)),
            Z = X * Y - Y * X } =
        padicTangentLieSubmodule ((S_padic ℓ).map (padicGLToQℓ n ℓ)) ∧
      (∀ (Γ₀ : Subgroup (Gamma ℓ)),
        IsOpen (Γ₀ : Set (Gamma ℓ)) →
        ∀ (B : Matrix (Fin n) (Fin n) ℚ_[ℓ] →ₗ[ℚ_[ℓ]]
               Matrix (Fin n) (Fin n) ℚ_[ℓ] →ₗ[ℚ_[ℓ]] ℚ_[ℓ]) (a : ℚ_[ℓ]),
          (∀ g ∈ Γ₀, B (padicGLToQℓ n ℓ g.1).val (padicGLToQℓ n ℓ g.1).inv = a) →
          ∀ g ∈ (M_padic ℓ).map (padicGLToQℓ n ℓ), B g.val g.inv = a)

/-! ### 5. Theorem 1.1 & Theorem 1.2 Strengthened Interfaces (`v1` Sections 1 & 7) -/

/-- Chained finitely generated specialization input carrying `ResidualEquationsInputFromBlockProj`. -/
structure FinitelyGeneratedSpecializationInputC97 (n : ℕ) where
  specialRes : ResidualEquationsInputFromBlockProj n
  GammaGeneric : ∀ (ℓ : ℕ) [Fact ℓ.Prime], Subgroup (Matrix.GeneralLinearGroup (Fin n) ℤ_[ℓ])
  hSpecial_le_Generic : ∀ (ℓ : ℕ) [Fact ℓ.Prime], specialRes.Gamma ℓ ≤ GammaGeneric ℓ
  hGeneric_le_M : ∀ (ℓ : ℕ) [Fact ℓ.Prime], GammaGeneric ℓ ≤ specialRes.M_padic ℓ
  hGeneric_integral_vanish :
    ∀ (ℓ : ℕ) [Fact ℓ.Prime] (D : ℕ) (F : MvPolynomial (MatInvVar n) ℤ),
      F ∈ IntegralMatrixRelations specialRes.M_complex D →
      redMatInvPoly ℓ F ∈ ResidualMatrixRelations (reducedImage (GammaGeneric ℓ)) D

/-- Additive subgroup of integral degree-1 matrix/inverse relations vanishing on `M_complex`. -/
def integralDeg1RelSubgroup {n : ℕ}
    (M_complex : Set (Matrix.GeneralLinearGroup (Fin n) ℂ)) :
    AddSubgroup (MvPolynomial (MatInvVar n) ℤ) where
  carrier := IntegralMatrixRelations M_complex 1
  zero_mem' := ⟨by simp, fun _ _ => by simp [evalGL, evalMatInv]⟩
  add_mem' := by
    intro F₁ F₂ h₁ h₂
    refine ⟨(MvPolynomial.totalDegree_add _ _).trans (max_le h₁.1 h₂.1), fun g hg => ?_⟩
    have ha := h₁.2 g hg
    have hb := h₂.2 g hg
    simp only [evalGL, evalMatInv, map_add] at ha hb ⊢
    rw [ha, hb, add_zero]
  neg_mem' := by
    intro F hF
    refine ⟨?_, fun g hg => ?_⟩
    · have : -F = MvPolynomial.C (-1 : ℤ) * F := by simp
      rw [this]
      exact (MvPolynomial.totalDegree_mul _ _).trans
        (by rw [MvPolynomial.totalDegree_C, zero_add]; exact hF.1)
    · have h1 := hF.2 g hg
      simp only [map_neg, evalGL, evalMatInv] at h1 ⊢
      rw [h1, neg_zero]

/-- Explicit `ℤ`-linear projection from `integralDeg1RelSubgroup M_complex` to
`(constant coefficient, inverse-entry linear coefficients)`. -/
noncomputable def constInvProj {n : ℕ}
    (M_complex : Set (Matrix.GeneralLinearGroup (Fin n) ℂ)) :
    integralDeg1RelSubgroup M_complex →ₗ[ℤ] (ℤ × (Fin n × Fin n → ℤ)) where
  toFun F := (F.1.coeff 0, fun p => F.1.coeff (Finsupp.single (Sum.inr p) 1))
  map_add' _ _ := by ext <;> simp
  map_smul' c F := by
    ext
    · change ((c • F.1).coeff 0) = c * F.1.coeff 0
      rw [MvPolynomial.coeff_smul, smul_eq_mul]
    · change ((c • F.1).coeff _) = c * F.1.coeff _
      rw [MvPolynomial.coeff_smul, smul_eq_mul]

/-- Strengthened Theorem 1.1(3) algebra input removing ALL per-prime hypotheses (`L_alg`,
`M_smith`, `hM_smith_pos`, `hSmith_tors`, `hBasis_linIndep`, `hH_subset_red`,
`hSmith_linear_relation`) AND ALL basis / structure-constant / trace-determinant fields
(`algRank`, `basis`, `structConst`, `oneCoeff`, `hTraceGram_det_ne_zero`, `hBasis_linIndep_Z`):
takes ONLY the characteristic-0 rational matrix algebra `algQ : Subalgebra ℚ (Matrix (Fin n) (Fin n) ℚ)`,
complete reducibility of its natural module `Fin n → ℚ` (`v1` Section 7.1), and homogeneous
integral annihilator agreement `hAnn_iff` with `M_complex`!
Lean derives the saturated PID `ℤ`-lattice basis, structure constants, `det(Tr(L(b_i b_j))) ≠ 0`,
and all three Noetherian mod-`ℓ` lifts in `C97_SpecAndBrauerBridge` (with reduced-image
containment using `fg.hGeneric_integral_vanish` at degree 1 alongside `algQ` and `hAnn_iff`)! -/
structure SemisimpleAlgebraInputFromSmithProj (n : ℕ)
    (M_complex : Set (Matrix.GeneralLinearGroup (Fin n) ℂ))
    (_Gamma : ∀ (ℓ : ℕ) [Fact ℓ.Prime], Subgroup (Matrix.GeneralLinearGroup (Fin n) ℤ_[ℓ])) where
  algQ : Subalgebra ℚ (Matrix (Fin n) (Fin n) ℚ)
  hNatural_semisimple_Q : IsSemisimpleModule algQ (Fin n → ℚ)
  hAnn_iff :
    ∀ (y : Fin n × Fin n → ℤ),
      (∀ M ∈ algQ, Finset.univ.sum (fun p : Fin n × Fin n => (y p : ℚ) * M p.1 p.2) = 0) ↔
      (∀ g ∈ M_complex, Finset.univ.sum (fun p : Fin n × Fin n => (y p : ℂ) * g.val p.1 p.2) = 0)

/-- Strengthened Section 6.1 torus-quotient input (`v1` 2357--2368) removing ALL THREE derived
good-prime fields (`redT.ker ≤ fA.range`, `(powMonoidHom b_split).range ≤ fA.range.map redT`,
and `Nat.card ((powMonoidHom b_split).ker) ≤ b_split ^ dimT`) and deriving them directly from:
1. A group homomorphism cocharacter splitting `s : T_padic ℓ →* MA` with `fA (s t) = t ^ b_split`;
2. Closedness of `fA.range` in the topological group `T_padic ℓ` and pro-`ℓ` convergence
   `x ^ (ℓ ^ m) → 1` on `redT.ker` (via Euler's theorem, without assuming `b`-th roots);
3. Surjectivity of `redT : T_padic ℓ →* TF`;
4. A split-torus embedding `ι : TF →* (Fin dimT → Kˣ)` into a field `K`.
`b_split` is fixed before all primes `ℓ`. -/
structure TorusQuotientInputC97 (n : ℕ)
    (M_padic : ∀ (ℓ : ℕ) [Fact ℓ.Prime], Subgroup (Matrix.GeneralLinearGroup (Fin n) ℤ_[ℓ]))
    (Gamma : ∀ (ℓ : ℕ) [Fact ℓ.Prime], Subgroup (Matrix.GeneralLinearGroup (Fin n) ℤ_[ℓ])) where
  dimT : ℕ
  S_padic : ∀ (ℓ : ℕ) [Fact ℓ.Prime], Subgroup (Matrix.GeneralLinearGroup (Fin n) ℤ_[ℓ])
  hS_le_M : ∀ (ℓ : ℕ) [Fact ℓ.Prime], S_padic ℓ ≤ M_padic ℓ
  T_padic : ∀ (ℓ : ℕ) [Fact ℓ.Prime], Type
  instGroupT : ∀ (ℓ : ℕ) [Fact ℓ.Prime], Group (T_padic ℓ)
  instTopT : ∀ (ℓ : ℕ) [Fact ℓ.Prime], TopologicalSpace (T_padic ℓ)
  instTopGroupT : ∀ (ℓ : ℕ) [Fact ℓ.Prime],
    letI := instGroupT ℓ
    letI := instTopT ℓ
    IsTopologicalGroup (T_padic ℓ)
  instCompactT : ∀ (ℓ : ℕ) [Fact ℓ.Prime],
    letI := instTopT ℓ
    CompactSpace (T_padic ℓ)
  quotHom : ∀ (ℓ : ℕ) [Fact ℓ.Prime],
    letI := instGroupT ℓ
    M_padic ℓ →* T_padic ℓ
  hquotHom_ker : ∀ (ℓ : ℕ) [Fact ℓ.Prime],
    letI := instGroupT ℓ
    (quotHom ℓ).ker = (S_padic ℓ).subgroupOf (M_padic ℓ)
  b_split : ℕ
  hb_split : 0 < b_split
  L_T : ℕ
  C_CM : ℕ
  hC_CM : 0 < C_CM
  hTorus_good :
    ∀ (ℓ : ℕ) [Fact ℓ.Prime], L_T ≤ ℓ → ¬ (ℓ ∣ b_split) →
      letI := instGroupT ℓ
      letI := instTopT ℓ
      ∃ (MA : Type) (_ : Group MA) (Γ_A : Subgroup MA) (fA : MA →* T_padic ℓ)
        (s : T_padic ℓ →* MA)
        (TF : Type) (_ : CommGroup TF) (_ : Fintype TF) (redT : T_padic ℓ →* TF)
        (K : Type) (_ : Field K) (ι : TF →* (Fin dimT → Kˣ)),
        Γ_A.FiniteIndex ∧
        Γ_A.index ≤ C_CM ∧
        Γ_A.map fA ≤ ((Gamma ℓ).subgroupOf (M_padic ℓ)).map (quotHom ℓ) ∧
        Function.Surjective redT ∧
        (∀ t : T_padic ℓ, fA (s t) = t ^ b_split) ∧
        IsClosed (fA.range : Set (T_padic ℓ)) ∧
        (∀ x ∈ redT.ker, Filter.Tendsto (fun m : ℕ => x ^ (ℓ ^ m)) Filter.atTop (nhds 1)) ∧
        Function.Injective ι
  /-- Exceptional-prime torus source data (`v1` lines 2357--2372): CM integral local group `MA`,
  finite-index subgroup `Γ_A ≤ MA` (Cadoret--Moonen), and torus homomorphism `fA : MA →* T_padic ℓ`
  with open full range `fA.range` in compact `T_padic ℓ` and `Γ_A.map fA ≤ (Gamma ℓ / S).image`.
  Lean derives `(((Gamma ℓ).subgroupOf (M_padic ℓ)).map (quotHom ℓ)).FiniteIndex` via
  `bad_prime_torus_finiteIndex` in `C97_ExceptionalPrimeOpenness`. -/
  hTorus_bad :
    ∀ (ℓ : ℕ) [Fact ℓ.Prime], (ℓ < L_T ∨ ℓ ∣ b_split) →
      letI := instGroupT ℓ
      letI := instTopT ℓ
      ∃ (MA : Type) (_ : Group MA) (Γ_A : Subgroup MA) (fA : MA →* T_padic ℓ),
        Γ_A.FiniteIndex ∧
        IsOpen (fA.range : Set (T_padic ℓ)) ∧
        Γ_A.map fA ≤ ((Gamma ℓ).subgroupOf (M_padic ℓ)).map (quotHom ℓ)

/-- Outer common indexed-family bundle for combined Theorem 1.1: places ONE shared index
`e : ExtIdx` (modeling the single common finite extension `K'/K` before `D` and all primes `ℓ`,
without constructing the field extension inside Mathlib) OUTSIDE parts (1), (2), and (3) taken
together, using the exact same `GammaOfExt e` across all three conclusions. -/
structure Theorem11CommonExtensionInput (n : ℕ) where
  ExtIdx : Type
  GammaOfExt : ExtIdx → ∀ (ℓ : ℕ) [Fact ℓ.Prime],
    Subgroup (Matrix.GeneralLinearGroup (Fin n) ℤ_[ℓ])
  M_complex : Set (Matrix.GeneralLinearGroup (Fin n) ℂ)
  M_padic : ∀ (ℓ : ℕ) [Fact ℓ.Prime], Subgroup (Matrix.GeneralLinearGroup (Fin n) ℤ_[ℓ])
  exists_common_ext :
    ∃ (e : ExtIdx)
      (fg : FinitelyGeneratedSpecializationInputC97 n)
      (tor : TorusQuotientInputC97 n fg.specialRes.M_padic fg.specialRes.Gamma)
      (_ss : SemisimpleReductionInputFromTangentAndBezout n fg.specialRes.M_complex
        fg.specialRes.M_padic tor.S_padic fg.specialRes.Gamma)
      (_alg : SemisimpleAlgebraInputFromSmithProj n fg.specialRes.M_complex fg.GammaGeneric),
      fg.specialRes.M_complex = M_complex ∧
      (∀ (ℓ : ℕ) [Fact ℓ.Prime], fg.specialRes.M_padic ℓ = M_padic ℓ) ∧
      (∀ (ℓ : ℕ) [Fact ℓ.Prime], fg.GammaGeneric ℓ = GammaOfExt e ℓ)

/-- The `m`-torsion subgroup `B[m] = { b : B | m • b = 0 }` of an additive group `B`. -/
def nsmulTorsionSubgroup {B : Type*} [AddCommGroup B] (m : ℕ) : AddSubgroup B where
  carrier := { b : B | m • b = 0 }
  zero_mem' := smul_zero m
  add_mem' := fun {x y} hx hy => by
    change m • (x + y) = 0
    rw [smul_add, hx, hy, add_zero]
  neg_mem' := fun {x} hx => by
    change m • (-x) = 0
    rw [smul_neg, hx, neg_zero]

/-- Scalar inverse-Tate character polynomial `τ · (Y t) = ∑ u v, τ u * t v * Y_{u,v}`
(total degree `≤ 1`) on `MatInvVar n` (`v1` lines 2573--2596). -/
noncomputable def tateInvCharPoly {n : ℕ} (t τ : Fin n → ℤ) : MvPolynomial (MatInvVar n) ℤ :=
  Finset.univ.sum fun u : Fin n =>
    Finset.univ.sum fun v : Fin n =>
      MvPolynomial.C (τ u * t v) * MvPolynomial.X (Sum.inr (u, v))

/-- Concrete degree-2 twisted-quotient invariant-vector polynomial
`A_{i,j}(X, Y) = (P X S)_{i,j} · (τ Y t) - δ_{i,j}` on the actual joint matrix variables of
`M_complex ⊆ GL_n(ℂ)` (`v1` lines 2573--2596), eliminating free `actPoly` and free `D_Br`. -/
noncomputable def twistedQuotActPoly {n transcRank : ℕ}
    (P : Matrix (Fin transcRank) (Fin n) ℤ)
    (S : Matrix (Fin n) (Fin transcRank) ℤ)
    (t τ : Fin n → ℤ)
    (i j : Fin transcRank) : MvPolynomial (MatInvVar n) ℤ :=
  (Finset.univ.sum fun a : Fin n =>
    Finset.univ.sum fun b : Fin n =>
      MvPolynomial.C (P i a * S b j) * MvPolynomial.X (Sum.inl (a, b))) *
  tateInvCharPoly t τ -
  (if i = j then 1 else 0)

/-- Scalar inverse-Tate factor `τ · (g⁻¹ t) ∈ ℂ` evaluated at `g ∈ GL_n(ℂ)`. -/
noncomputable def tateInvCharVal {n : ℕ} (t τ : Fin n → ℤ)
    (g : Matrix.GeneralLinearGroup (Fin n) ℂ) : ℂ :=
  Finset.univ.sum fun u : Fin n =>
    Finset.univ.sum fun v : Fin n =>
      ((τ u * t v : ℤ) : ℂ) * g.inv u v

/-- Concrete twisted action `v ↦ (τ · g⁻¹ t) • (g · v)` of `g ∈ GL_n(ℂ)` on the actual joint
ambient space `ℂ^n = (H²(X) ⊕ T) ⊗ T∨` (`v1` lines 2573--2596). -/
noncomputable def twistedAmbientAction {n : ℕ} (t τ : Fin n → ℤ)
    (g : Matrix.GeneralLinearGroup (Fin n) ℂ) : (Fin n → ℂ) →ₗ[ℂ] (Fin n → ℂ) :=
  tateInvCharVal t τ g • Matrix.toLin' g.val

/-- Mod-`ℓ` scalar inverse-Tate factor `τ · (g⁻¹ t) ∈ ZMod ℓ` evaluated at `g ∈ GL_n(ZMod ℓ)`. -/
def tateInvCharValMod {n ℓ : ℕ} (t τ : Fin n → ℤ)
    (g : Matrix.GeneralLinearGroup (Fin n) (ZMod ℓ)) : ZMod ℓ :=
  Finset.univ.sum fun u : Fin n =>
    Finset.univ.sum fun v : Fin n =>
      ((τ u * t v : ℤ) : ZMod ℓ) * g.inv u v

/-- Mod-`ℓ` concrete twisted ambient action `v ↦ (τ · g⁻¹ t) • (g · v)` on `(ZMod ℓ)^n`. -/
def twistedAmbientActionMod {n ℓ : ℕ} (t τ : Fin n → ℤ)
    (g : Matrix.GeneralLinearGroup (Fin n) (ZMod ℓ)) (v : Fin n → ZMod ℓ) : Fin n → ZMod ℓ :=
  tateInvCharValMod t τ g • g.val.mulVec v

/-- Strengthened Theorem 1.2(1) geometric Brauer input (`v1` Section 7.2) built directly on the
actual joint ambient space `ℂ^n` of `M_complex ⊆ GL_n(ℂ)` (`(H²(X) ⊕ T) ⊗ T∨`), eliminating free
`D_Br` (fixed to `2`), free `actPoly`, `hactPoly_deg`, abstract `V_H2`, `ρV`, `D_NS`, `eW`, `c_W`,
`hact_compat`, `hNo_M_inv`, `evalPt`/`rowIdx`/`hevalPt_vanish`/`hinvTestMat_det_ne`,
`hKummer_inject`, `hFinite_torsion`, `hNo_tate_inv`, `c_denom`, `c_mod`, AND level-`0` `actPoly`
compatibility!
Lean proves `totalDegree ≤ 2`, the representation laws for `twistedAmbientAction`, `eW`,
`hact_compat` (with `c_W = 1`), `W^M = 0`, `exists_evalPt_of_no_M_inv`, `hFinite_torsion`,
`hKummer_inject` (deriving level-`0` `actPoly` compatibility with `c_mod = 1` from ambient
`U : H2_mod 0 →+ (Fin n → ZMod ℓ)` and `fg.hGeneric_integral_vanish ℓ 2` on `B(X,Y) = (τYt)PX(I-SP)`),
and `hNo_tate_inv` (from Mittag-Leffler + `T_V` + `W^M = 0`) in `C97_TwistedQuotientBrauer`,
`C97_BrauerKummerDescent`, and `C97_SpecAndBrauerBridge`! -/
structure GeometricBrauerInputC97 (n : ℕ)
    (M_complex : Set (Matrix.GeneralLinearGroup (Fin n) ℂ))
    (Gamma : ∀ (ℓ : ℕ) [Fact ℓ.Prime], Subgroup (Matrix.GeneralLinearGroup (Fin n) ℤ_[ℓ])) where
  BrGeom : Type
  instAddCommGroup : AddCommGroup BrGeom
  GalK : Type
  instGroupGalK : Group GalK
  instDistribMulActionK :
    letI := instAddCommGroup
    letI := instGroupGalK
    DistribMulAction GalK BrGeom
  GalK' : Type
  instGroupGalK' : Group GalK'
  instDistribMulActionK' :
    letI := instAddCommGroup
    letI := instGroupGalK'
    DistribMulAction GalK' BrGeom
  resGal :
    letI := instGroupGalK
    letI := instGroupGalK'
    GalK' →* GalK
  hresGal_compat :
    letI := instAddCommGroup
    letI := instGroupGalK
    letI := instGroupGalK'
    letI := instDistribMulActionK
    letI := instDistribMulActionK'
    ∀ (g : GalK') (b : BrGeom), g • b = (resGal g) • b
  hTorsion :
    letI := instAddCommGroup
    ∀ b : BrGeom, ∃ m : ℕ, 0 < m ∧ m • b = 0
  transcRank : ℕ
  L_Br : ℕ
  /-- Integral quotient projection `P : ℤ^n ↠ ℤ^transcRank` onto the free transcendental lattice
  `L` (`v1` lines 2581--2596) and an integral right inverse `S` (`P * S = 1`, no invariance needed). -/
  P_quot : Matrix (Fin transcRank) (Fin n) ℤ
  S_sec : Matrix (Fin n) (Fin transcRank) ℤ
  hPS : P_quot * S_sec = 1
  /-- Integral generator `t` of the Tate line `T = H²(ℙ¹) ⊆ ℤ^n` and integral dual functional `τ`
  with `τ · t = 1` (when `0 < n`), with `T` stable under `M_complex`. -/
  t_tate : Fin n → ℤ
  τ_tate : Fin n → ℤ
  hTate_dot : 0 < n → Finset.univ.sum (fun k : Fin n => τ_tate k * t_tate k) = 1
  hTate_eig : ∀ g ∈ M_complex, ∃ χ : ℂ,
    g.val.mulVec (fun k : Fin n => (t_tate k : ℂ)) = χ • (fun k : Fin n => (t_tate k : ℂ))
  /-- Complete reducibility (`M_complex`-stable complement `W_transc` of `ker P_ℂ` in `ℂ^n`) and
  Lefschetz (1,1) (`ker P_ℂ = (ℂ^n)^{ρV}`, `v1` lines 2573--2577). Note: `ker P_ℂ`-stability
  follows automatically from `hLefschetz`; Lean constructs `eW`, `hact_compat` (`c_W = 1`), and
  `W^M = 0` directly on `ℂ^n`! -/
  W_transc : Submodule ℂ (Fin n → ℂ)
  hCompl : IsCompl (LinearMap.ker (Matrix.toLin' (P_quot.map (Int.castRingHom ℂ)))) W_transc
  hW_stable :
    ∀ g ∈ M_complex, ∀ v ∈ W_transc, twistedAmbientAction t_tate τ_tate g v ∈ W_transc
  hLefschetz :
    ∀ v : Fin n → ℂ,
      v ∈ LinearMap.ker (Matrix.toLin' (P_quot.map (Int.castRingHom ℂ))) ↔
        ∀ g ∈ M_complex, twistedAmbientAction t_tate τ_tate g v = v
  /-- Level-`k + 1` Kummer short exact sequence `0 → NS_mod k → H2_mod k → BrGeom[ℓ^(k+1)] → 0`
  (`v1` lines 2581--2624) with finite `H2_mod k`, `GalK'`-equivariance, surjective reduction
  `redNS`, pre-invariance comparison `T_V : lim H² → ℂ^n` landing in the actual joint space `ℂ^n`
  (sending `lim NS` into `ker P_ℂ`, with preimage of `ker P_ℂ` equal to `lim NS` up to torsion),
  complex Galois image `ρ_C : GalK' → GL_n(ℂ)`, pre-invariance `GalK'`-equivariance of `T_V`
  on `ℂ^n`, row-wise vanishing transfer `ρ_C → M_complex`, AND (for `L_Br ≤ ℓ`) ambient level-`0`
  mod-`ℓ` comparison `U : H2_mod 0 →+ (Fin n → ZMod ℓ)` (from which Lean derives `R := P_ℓ ∘ U`
  and level-`0` `actPoly` compatibility with `c_mod = 1` via `fg.hGeneric_integral_vanish ℓ 2`). -/
  hKummer_system :
    letI := instAddCommGroup
    letI := instGroupGalK'
    letI := instDistribMulActionK'
    let P_C : Matrix (Fin transcRank) (Fin n) ℂ := P_quot.map (Int.castRingHom ℂ)
    let actPoly := twistedQuotActPoly P_quot S_sec t_tate τ_tate
    ∀ (ℓ : ℕ) (hℓ : Nat.Prime ℓ),
      ∃ (NS_mod H2_mod : ℕ → Type)
        (instNS : ∀ k, AddCommGroup (NS_mod k))
        (instH2 : ∀ k, AddCommGroup (H2_mod k))
        (_ : ∀ k, Finite (H2_mod k))
        (actH2 : ∀ k, @DistribMulAction GalK' (H2_mod k) _ (instH2 k).toAddMonoid)
        (i_kum : ∀ k, letI := instNS k; letI := instH2 k; NS_mod k →+ H2_mod k)
        (π_kum : ∀ k, letI := instH2 k;
          H2_mod k →+ nsmulTorsionSubgroup (B := BrGeom) (ℓ ^ (k + 1)))
        (redNS : ∀ k, letI := instNS (k + 1); letI := instNS k; NS_mod (k + 1) →+ NS_mod k)
        (redH2 : ∀ k, letI := instH2 (k + 1); letI := instH2 k; H2_mod (k + 1) →+ H2_mod k)
        (ρ_C : GalK' → Matrix.GeneralLinearGroup (Fin n) ℂ)
        (T_V : (∀ k, H2_mod k) → (Fin n → ℂ)),
        (∀ k, Function.Injective (i_kum k)) ∧
        (∀ k, Function.Surjective (π_kum k)) ∧
        (∀ k x, π_kum k x = 0 ↔ ∃ y : NS_mod k, i_kum k y = x) ∧
        (∀ k, Function.Surjective (redNS k)) ∧
        (∀ k y, redH2 k (i_kum (k + 1) y) = i_kum k (redNS k y)) ∧
        (∀ k x, (π_kum k (redH2 k x) : BrGeom) = ℓ • (π_kum (k + 1) x : BrGeom)) ∧
        (∀ k (g : GalK') (x : H2_mod k),
          letI := actH2 k
          (π_kum k (g • x) : BrGeom) = g • (π_kum k x : BrGeom)) ∧
        (∀ k (g : GalK') (x : H2_mod (k + 1)),
          letI := actH2 k
          letI := actH2 (k + 1)
          redH2 k (g • x) = g • redH2 k x) ∧
        (∀ (y : ∀ k, NS_mod k), (∀ k, redNS k (y (k + 1)) = y k) →
          P_C.mulVec (T_V (fun k => i_kum k (y k))) = 0) ∧
        (∀ (h : ∀ k, H2_mod k), (∀ k, redH2 k (h (k + 1)) = h k) →
          P_C.mulVec (T_V h) = 0 →
          ∃ (m : ℕ) (z : ∀ k, NS_mod k),
            0 < m ∧
            (∀ k, redNS k (z (k + 1)) = z k) ∧
            ∀ k,
              letI := instH2 k
              i_kum k (z k) = m • h k) ∧
        -- Pre-invariance `GalK'`-equivariance of `T_V : lim H² → ℂ^n` along `ρ_C : GalK' → M_complex`
        -- (Lean derives `actPoly` compatibility with `c_denom = 1` via `twistedQuotient_proj_act_eq`!):
        (∀ g : GalK', ρ_C g ∈ M_complex) ∧
        (∀ (h : ∀ k, H2_mod k), (∀ k, redH2 k (h (k + 1)) = h k) →
          ∀ g : GalK',
            T_V (fun k => letI := instH2 k; letI := actH2 k; g • h k - h k) =
              twistedAmbientAction t_tate τ_tate (ρ_C g) (T_V h) - T_V h) ∧
        (∀ (w : Fin transcRank → ℂ) (i : Fin transcRank),
          (∀ g : GalK',
            Finset.univ.sum (fun j : Fin transcRank =>
              evalGL (MvPolynomial.map (Int.castRingHom ℂ) (actPoly i j)) (ρ_C g) * w j) = 0) →
          ∀ g ∈ M_complex,
            Finset.univ.sum (fun j : Fin transcRank =>
              evalGL (MvPolynomial.map (Int.castRingHom ℂ) (actPoly i j)) g * w j) = 0) ∧
        (L_Br ≤ ℓ →
          letI : Fact ℓ.Prime := ⟨hℓ⟩
          let P_mod : Matrix (Fin transcRank) (Fin n) (ZMod ℓ) :=
            P_quot.map (Int.castRingHom (ZMod ℓ))
          ∃ (U : letI := instH2 0; H2_mod 0 →+ (Fin n → ZMod ℓ)),
            (∀ x : H2_mod 0, P_mod.mulVec (U x) = 0 ↔ ∃ y : NS_mod 0, i_kum 0 y = x) ∧
            (∀ g ∈ reducedImage (Gamma ℓ), ∃ σ : GalK',
              ∀ x : H2_mod 0,
                letI := instH2 0
                letI := actH2 0
                U (σ • x - x) = twistedAmbientActionMod t_tate τ_tate g (U x) - U x))

/-- Strengthened Theorem 1.2(2) input where `hKer_killed_by_deg` is removed and proved from
restriction-corestriction, AND `hQin_exact_subquotient` explicitly consumes stalkwise
`Module.Flat` over the Stein base plus `IsClopen (Set.range openImm)`. -/
structure ArithmeticBrauerFromAlterationInput where
  BrX : Type
  instAddCommGroupX : AddCommGroup BrX
  BrY : Type
  instAddCommGroupY : AddCommGroup BrY
  BrKX : Type
  instAddCommGroupKX : AddCommGroup BrKX
  BrKY : Type
  instAddCommGroupKY : AddCommGroup BrKY
  Sha : Type
  instAddCommGroupSha : AddCommGroup Sha
  BrGeomInvY : Type
  instAddCommGroupGeomY : AddCommGroup BrGeomInvY
  pullback :
    let _ := instAddCommGroupX
    let _ := instAddCommGroupY
    BrX →+ BrY
  ιX :
    let _ := instAddCommGroupX
    let _ := instAddCommGroupKX
    BrX →+ BrKX
  hιX_inj : Function.Injective ιX
  ιY :
    let _ := instAddCommGroupY
    let _ := instAddCommGroupKY
    BrY →+ BrKY
  gres :
    let _ := instAddCommGroupKX
    let _ := instAddCommGroupKY
    BrKX →+ BrKY
  cor :
    let _ := instAddCommGroupKX
    let _ := instAddCommGroupKY
    BrKY →+ BrKX
  hcomm_generic : ∀ x : BrX, ιY (pullback x) = gres (ιX x)
  alterationDeg : ℕ
  halterationDeg_pos : 0 < alterationDeg
  hcor_gres :
    let _ := instAddCommGroupKX
    ∀ g : BrKX, cor (gres g) = alterationDeg • g
  StalkIdx : Type
  SteinBase : StalkIdx → Type
  instCommRingStein : ∀ y, CommRing (SteinBase y)
  instDedekindStein : ∀ y, @IsDedekindDomain (SteinBase y) (instCommRingStein y)
  StalkDom : StalkIdx → Type
  instCommRingStalk : ∀ y, CommRing (StalkDom y)
  instDomainStalk : ∀ y, @IsDomain (StalkDom y) (instCommRingStalk y).toSemiring
  instAlgebraStein : ∀ y,
    @Algebra (SteinBase y) (StalkDom y) (instCommRingStein y).toCommSemiring
      (instCommRingStalk y).toSemiring
  hStein_inj : ∀ y, Function.Injective
    (@algebraMap (SteinBase y) (StalkDom y) (instCommRingStein y).toCommSemiring
      (instCommRingStalk y).toSemiring (instAlgebraStein y))
  YTop : Type
  PTop : Type
  instTopY : TopologicalSpace YTop
  instTopP : TopologicalSpace PTop
  openImm : YTop → PTop
  hopenImm_open : @IsOpenMap YTop PTop instTopY instTopP openImm
  hopenImm_closed : @IsClosedMap YTop PTop instTopY instTopP openImm
  hQin_prop_2_2 :
    let _ := instAddCommGroupX
    ∀ p : ℕ, Nat.Prime p → Finite { x : BrX // p • x = 0 }
  qinBeta :
    let _ := instAddCommGroupY
    let _ := instAddCommGroupGeomY
    BrY →+ BrGeomInvY
  hQin_exact_subquotient :
    (∀ y : StalkIdx,
      @Module.Flat (SteinBase y) (StalkDom y) (instCommRingStein y).toCommSemiring
        (instCommRingStalk y).toAddCommMonoid (instAlgebraStein y).toModule) →
    @IsClopen PTop instTopP (Set.range openImm) →
    let _ := instAddCommGroupSha
    let _ := instAddCommGroupY
    let _ := instAddCommGroupGeomY
    ∃ (K₁ K₂ : AddSubgroup BrY)
      (Q : Type) (_ : AddCommGroup Q)
      (π : Sha →+ Q) (ψ : K₂ →+ Q),
      K₁ ≤ K₂ ∧
      K₂ ≤ qinBeta.ker ∧
      Finite K₁ ∧
      (∃ S : Finset BrY, ∀ y : BrY, qinBeta y = 0 → ∃ s ∈ S, y - s ∈ K₂) ∧
      Function.Surjective π ∧
      ∀ x y : K₂, ψ x = ψ y → (x : BrY) - (y : BrY) ∈ K₁
  hSha_finite : Finite Sha

end IntegralMTBrauer
