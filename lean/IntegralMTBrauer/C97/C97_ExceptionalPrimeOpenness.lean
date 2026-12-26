-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import Mathlib.GroupTheory.Index
public import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs
public import Mathlib.NumberTheory.Padics.PadicIntegers
public import Mathlib.NumberTheory.Padics.PadicNumbers
public import Mathlib.Topology.Algebra.Constructions
public import Mathlib.Topology.Algebra.Group.Basic
public import Mathlib.Topology.Instances.Matrix

import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.LinearAlgebra.Matrix.Adjugate
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.NumberTheory.Padics.ProperSpace
import Mathlib.NumberTheory.Padics.RingHoms
import Mathlib.Topology.Algebra.Group.Matrix
import Mathlib.Topology.Algebra.Module.FiniteDimension
import Mathlib.Topology.Compactness.Compact
import Mathlib.Tactic

namespace IntegralMTBrauer

@[expose] public section

/-! ### Compactness of `GL_n(ℤ_[ℓ])`, Non-Circular Bad-Prime Torus Index, Intrinsic `ℚ_[ℓ]`
Tangent Lie Submodules, Degree-2 Density Transfer, and Exceptional-Prime Semisimple Finite Index
(`v1` lines 2357–2372 & 2507–2517)

1. **Part 1 (`compactSpace_units_of_compact_t2`, `compactSpace_gl_padicInt`,
   `isClosed_subgroup_of_isClosed_val_image`, `compactSpace_closed_subgroup_gl_padicInt`):**
   Proves that `Matrix.GeneralLinearGroup (Fin n) ℤ_[ℓ]` is compact via the closed embedding
   `Units.embedProduct` into compact Hausdorff `Mat_n(ℤ_[ℓ]) × Mat_n(ℤ_[ℓ])ᵐᵒᵖ`, and hence every
   closed subgroup `S_padic ≤ GL_n(ℤ_[ℓ])` is compact.
2. **Part 2 (`finiteIndex_of_isOpen_of_compactSpace`, `finiteIndex_of_le`,
   `finiteIndex_map_of_finiteIndex_of_isOpen_range`, `bad_prime_torus_finiteIndex`):**
   Proves that any open subgroup of a compact topological group has `FiniteIndex`. For the
   Section 6.1 bad-prime torus (`v1` lines 2357–2372, discharging `hTorus_bad`), takes ONLY
   compactness of the integral torus `T_padic`, finite index of `Γ_A` in the CM group `MA`
   (Cadoret–Moonen), openness of the full range `fA.range` in `T_padic` (submersion theorem),
   and inclusion `Γ_A.map fA ≤ (Gamma.subgroupOf M_padic).map quotHom`, deriving finite index of
   `Γ_A.map fA` in `fA.range` via coset surjection, finite index of `fA.range` in `T_padic` via
   compactness, and finite index of the target subgroup via `Subgroup.relIndex_mul_index`.
3. **Part 3 (Intrinsic `tangentLieSubmodule`, Degree-2 Density Transfer, Zero-Differential Open
   Kernel, Power-Exponent Commutator Route, and `exceptional_prime_semisimple_finiteIndex`):**
   - Defines `iotaQℓ : GL_n(ℤ_[ℓ]) →* GL_n(ℚ_[ℓ])` and the intrinsic `ℚ_[ℓ]` Lie submodule
     `tangentLieSubmodule H := Submodule.span ℚ_[ℓ] { X | IsTangentTo H X }` directly from each
     subgroup `H ≤ GL_n(ℚ_[ℓ])`, proving monotonicity (`H₁ ≤ H₂ → Lie(H₁) ≤ Lie(H₂)`) and
     adjoint stability (`∀ g ∈ H, ∀ Y ∈ Lie(H), g Y g⁻¹ ∈ Lie(H)`) with zero extra hypotheses.
   - Proves the two-stage degree-2 Zariski-density deduction (`v1` lines 2507–2517) WITHOUT
     assuming trivial quotient adjoint action on `M_Qℓ`:
     (a) Applying degree-2 density at `Γ₀ = ⊤` transfers `Gamma`-stability of `Lie(Gamma)` to
         `M_Qℓ`-stability of `Lie(Gamma)`, and differentiating along tangent sequences gives
         `[Lie(M), Lie(Gamma)] ≤ Lie(Gamma)` and hence zero differential `[Lie(Gamma), Lie(M)] ≤ Lie(Gamma)`
         of `Gamma` on `Lie(M) ⧸ Lie(Gamma)`.
     (b) The universal `p`-adic Lie zero-differential open-kernel theorem yields openness of the
         explicit kernel subgroup `Γ₀ := adQuotKer Gamma Lie(M) Lie(Gamma) ≤ Gamma`.
     (c) Re-applying the SAME degree-2 density premise at the open subgroup `Γ₀` transfers
         trivial quotient action `g Y g⁻¹ - Y ∈ Lie(Gamma)` to all `g ∈ M_Qℓ`, and differentiating
         gives `[Lie(M), Lie(M)] ≤ Lie(Gamma)` and hence `Lie(S) ≤ Lie(Gamma)` by perfectness of
         `Lie(S)` and proved monotonicity `Lie(S) ≤ Lie(M)`.
   - Also proves the `m • [X, Y]` power-exponent commutator route (cancelling any nonzero `m : ℕ`
     over `CharZero ℚ_[ℓ]`, including when `ℓ ∣ m`).
   - Chains `Lie(S) ≤ Lie(Gamma)` with the universal Cartan/Bourbaki closed-subgroup openness
     theorem (stated for arbitrary closed `H₁, H₂ ≤ GL_n(ℤ_[ℓ])` using intrinsic
     `tangentLieSubmodule`) and compactness of `S_padic` to prove
     `((Gamma ⊓ S_padic).subgroupOf S_padic).FiniteIndex`.
4. **Part 4 (Elementary Matrix-Limit Proof Eliminating Both Local Chart Premises, Valid for All
   Primes Including `ℓ = 2`):**
   - Defines `padicLogSubmodule J` (`L(J)`) as limits `((ℓ : ℚ_[ℓ]) ^ j)⁻¹ • ((iotaQℓ (u j)).val - 1)`
     for `u_j ∈ J ≤ GL_n(ℤ_[ℓ])` and proves directly that `L(J)` is a `ℚ_[ℓ]`-submodule with
     exact carrier equality (addition via products, negation via inverses, `ℓ`-powers via index
     shifts, `ℤ_[ℓ]`-scaling via uniform binomial estimates and `PadicInt.appr`).
   - Proves convergence of `X_j = (g^(ℓ^j) - 1) / ℓ^j → X(g) ∈ L(J)` with `X(g) ≡ g - 1 mod ℓ^(d+1)`
     for all `g ≡ 1 mod ℓ^d` (`d ≥ 2`), valid including `ℓ = 2`.
   - From ONLY `Gamma`, `S_padic` closed, `Γ₂` normalizing `S_padic`, `[Γ₂, Γ₂] ≤ Gamma ⊓ S_padic`,
     degree-2 transfer from `Γ₂` to `S_padic`, and perfectness `[L(S), L(S)] = L(S)`:
     proves `[L(S), X(g)] ≤ L(H)`, first-term valuation descent `(Ad(g) - I) L(S) ≤ L(H)`,
     `L(S) ≤ L(H)` via second degree-2 transfer + perfectness, finite leading-residue lifting +
     closedness ⇒ `IsOpen ((H.subgroupOf S_padic) : Set S_padic)` (zero Cartan/Bourbaki chart
     hypothesis), and `((Gamma ⊓ S_padic).subgroupOf S_padic).FiniteIndex`.
5. **Part 5 (Direct Elementary Proofs of BOTH Universal Local Hypotheses `hZeroDiff_openKer` and
   `hCartan_open`, and Unconditional Two-Stage Density Theorem):**
   - Proves `adSub_mem_of_comm_padicLogLimit_mem` and `zeroDiff_openKer_of_bracket_le` (proving
     `hZeroDiff_openKer` directly for all subgroups `H ≤ GL_n(ℤ_[ℓ])` via depth-2 valuation
     descent, including `ℓ = 2`).
   - Proves strengthened 1-point (`exists_padicLogLimit_strong`, `mod ℓ^(2d-1)`) and 2-point
     (`padicLogLimit_two_point`, `norm_sub_le_of_padicLogLimit_sub_le`) estimates for `λ(g)`,
     proving `tangentLieSubmodule_eq_padicLogSubmodule` (`T(J) = L(J)`) and
     `cartan_open_of_tangentLieSubmodule_le` (proving `hCartan_open` directly for arbitrary
     `H₁, H₂ ≤ GL_n(ℤ_[ℓ])` with `H₂` closed via logarithm-difference lifting).
   - Chains Parts 3 and 5 into `exceptional_prime_semisimple_finiteIndex_unconditional` (zero
     Cartan/Bourbaki local-chart or open-kernel hypotheses, valid for all primes including `ℓ = 2`). -/

/-! #### Part 1: Compactness of `GL_n(ℤ_[ℓ])` and Its Closed Subgroups -/

section CompactGLPart1

/-- Any compact Hausdorff topological monoid `M` has a compact group of units `Mˣ`, because
`Units.embedProduct M : Mˣ → M × Mᵐᵒᵖ` is a topological embedding with closed image
`{ (a, b) | a * b.unop = 1 ∧ b.unop * a = 1 }`. -/
theorem compactSpace_units_of_compact_t2 {M : Type*} [Monoid M] [TopologicalSpace M]
    [CompactSpace M] [T2Space M] [ContinuousMul M] :
    CompactSpace Mˣ := by
  have hrange : Set.range (Units.embedProduct M) =
      { p : M × Mᵐᵒᵖ | p.1 * p.2.unop = 1 ∧ p.2.unop * p.1 = 1 } := by
    ext ⟨a, b⟩
    simp only [Set.mem_range, Set.mem_ofPred_eq]
    constructor
    · rintro ⟨u, hu⟩
      have h1 : u.val = a := congrArg Prod.fst hu
      have h2 : MulOpposite.op u.inv = b := congrArg Prod.snd hu
      rw [← h1, ← h2, MulOpposite.unop_op]
      exact ⟨u.val_inv, u.inv_val⟩
    · rintro ⟨h1, h2⟩
      refine ⟨⟨a, b.unop, h1, h2⟩, ?_⟩
      exact Prod.ext rfl (MulOpposite.op_unop b)
  have hclosed : IsClosed (Set.range (Units.embedProduct M)) := by
    rw [hrange]
    have hc1 : Continuous (fun p : M × Mᵐᵒᵖ => p.1 * p.2.unop) :=
      continuous_fst.mul (MulOpposite.continuous_unop.comp continuous_snd)
    have hc2 : Continuous (fun p : M × Mᵐᵒᵖ => p.2.unop * p.1) :=
      (MulOpposite.continuous_unop.comp continuous_snd).mul continuous_fst
    exact (isClosed_eq hc1 continuous_const).inter (isClosed_eq hc2 continuous_const)
  have hcomp_range : IsCompact (Set.range (Units.embedProduct M)) := hclosed.isCompact
  refine ⟨?_⟩
  rw [(Units.isInducing_embedProduct (M := M)).isCompact_iff, Set.image_univ]
  exact hcomp_range

/-- **`GL_n(ℤ_[ℓ])` is compact** for every dimension `n` and prime `ℓ`. -/
theorem compactSpace_gl_padicInt (n ℓ : ℕ) [Fact ℓ.Prime] :
    CompactSpace (Matrix.GeneralLinearGroup (Fin n) ℤ_[ℓ]) := by
  have : CompactSpace (Matrix (Fin n) (Fin n) ℤ_[ℓ]) := Pi.compactSpace
  exact compactSpace_units_of_compact_t2 (M := Matrix (Fin n) (Fin n) ℤ_[ℓ])

/-- If the matrix-value image `{ A | ∃ g ∈ S, g.val = A }` of a subgroup `S ≤ GL_n(ℤ_[ℓ])` is
closed in `Mat_n(ℤ_[ℓ])` (as in `hGamma_closed`), then `S` is closed in `GL_n(ℤ_[ℓ])`. -/
theorem isClosed_subgroup_of_isClosed_val_image {n ℓ : ℕ} [Fact ℓ.Prime]
    (S : Subgroup (Matrix.GeneralLinearGroup (Fin n) ℤ_[ℓ]))
    (hclosed : IsClosed { A : Matrix (Fin n) (Fin n) ℤ_[ℓ] | ∃ g ∈ S, g.val = A }) :
    IsClosed (S : Set (Matrix.GeneralLinearGroup (Fin n) ℤ_[ℓ])) := by
  have hpre : (S : Set (Matrix.GeneralLinearGroup (Fin n) ℤ_[ℓ])) =
      Units.val ⁻¹' { A : Matrix (Fin n) (Fin n) ℤ_[ℓ] | ∃ g ∈ S, g.val = A } := by
    ext g
    simp only [SetLike.mem_coe, Set.mem_preimage, Set.mem_ofPred_eq]
    exact ⟨fun hg => ⟨g, hg, rfl⟩, fun ⟨g', hg', hEq⟩ => (Units.ext hEq) ▸ hg'⟩
  rw [hpre]
  exact hclosed.preimage Units.continuous_val

/-- Every closed subgroup `S ≤ GL_n(ℤ_[ℓ])` is a compact topological space. -/
theorem compactSpace_closed_subgroup_gl_padicInt {n ℓ : ℕ} [Fact ℓ.Prime]
    (S : Subgroup (Matrix.GeneralLinearGroup (Fin n) ℤ_[ℓ]))
    (hclosed : IsClosed (S : Set (Matrix.GeneralLinearGroup (Fin n) ℤ_[ℓ]))) :
    CompactSpace S := by
  have : CompactSpace (Matrix.GeneralLinearGroup (Fin n) ℤ_[ℓ]) := compactSpace_gl_padicInt n ℓ
  exact isCompact_iff_compactSpace.mp hclosed.isCompact

end CompactGLPart1

/-! #### Part 2: Open Subgroups of Compact Groups & Non-Circular Bad-Prime Torus (`hTorus_bad`) -/

section OpenCompactPart2

/-- **Open Subgroup of Compact Group ⇒ `FiniteIndex`:**
Every open subgroup `H` of a compact topological group `G` has finite index in `G`. -/
theorem finiteIndex_of_isOpen_of_compactSpace {G : Type*} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [CompactSpace G]
    (H : Subgroup G) (hH : IsOpen (H : Set G)) :
    H.FiniteIndex := by
  have hcoset_open : ∀ g : G, IsOpen ((fun x : G => g * x) '' (H : Set G)) := fun g =>
    (Homeomorph.mulLeft g).isOpenMap _ hH
  have hcover : (Set.univ : Set G) ⊆ ⋃ g : G, (fun x : G => g * x) '' (H : Set G) := by
    intro g _
    exact Set.mem_iUnion.mpr ⟨g, 1, H.one_mem, mul_one g⟩
  rcases isCompact_univ.elim_finite_subcover
      (fun g : G => (fun x : G => g * x) '' (H : Set G)) hcoset_open hcover with
    ⟨F, hFcov⟩
  have hsurj : Function.Surjective (fun g : F => (QuotientGroup.mk g.1 : G ⧸ H)) := by
    intro q
    induction q using QuotientGroup.induction_on with | H x =>
    have hx := hFcov (Set.mem_univ x)
    simp only [Set.mem_iUnion, Set.mem_image] at hx
    rcases hx with ⟨g, hgF, h, hhH, hgx⟩
    refine ⟨⟨g, hgF⟩, ?_⟩
    rw [QuotientGroup.eq]
    have hdiff : g⁻¹ * x = h := by rw [← hgx, inv_mul_cancel_left]
    rwa [hdiff]
  have : Finite (G ⧸ H) := Finite.of_surjective _ hsurj
  exact Subgroup.finiteIndex_of_finite_quotient

/-- Monotonicity of `Subgroup.FiniteIndex`: if `H₁ ≤ H₂` and `H₁.FiniteIndex`, then `H₂.FiniteIndex`. -/
theorem finiteIndex_of_le {G : Type*} [Group G] {H₁ H₂ : Subgroup G}
    (hle : H₁ ≤ H₂) [H₁.FiniteIndex] :
    H₂.FiniteIndex := by
  have : Finite (G ⧸ H₁) := Subgroup.finite_quotient_of_finiteIndex
  let f : (G ⧸ H₁) → (G ⧸ H₂) :=
    Quotient.lift (fun x : G => (QuotientGroup.mk x : G ⧸ H₂))
      (fun _ _ h => (QuotientGroup.eq).mpr (hle ((QuotientGroup.leftRel_apply).mp h)))
  have hf_surj : Function.Surjective f := by
    intro q
    induction q using QuotientGroup.induction_on with | H x =>
    exact ⟨QuotientGroup.mk x, rfl⟩
  have : Finite (G ⧸ H₂) := Finite.of_surjective f hf_surj
  exact Subgroup.finiteIndex_of_finite_quotient

/-- **CM Coset Surjection + Open Range ⇒ `FiniteIndex` in Compact Target:**
If `Γ_A ≤ MA` has finite index, `fA : MA →* T` is a group homomorphism into a compact topological
group `T`, and `fA.range` is open in `T`, then `Γ_A.map fA` has finite index in `T`. -/
theorem finiteIndex_map_of_finiteIndex_of_isOpen_range {MA T : Type*}
    [Group MA] [Group T] [TopologicalSpace T] [IsTopologicalGroup T] [CompactSpace T]
    (Γ_A : Subgroup MA) [Γ_A.FiniteIndex] (fA : MA →* T)
    (hRange_open : IsOpen (fA.range : Set T)) :
    (Γ_A.map fA).FiniteIndex := by
  have hRange_fin : fA.range.FiniteIndex :=
    finiteIndex_of_isOpen_of_compactSpace fA.range hRange_open
  have : Finite (MA ⧸ Γ_A) := Subgroup.finite_quotient_of_finiteIndex
  let K : Subgroup fA.range := (Γ_A.map fA).subgroupOf fA.range
  let qMap : (MA ⧸ Γ_A) → (fA.range ⧸ K) :=
    Quotient.lift (fun a : MA => (QuotientGroup.mk ⟨fA a, ⟨a, rfl⟩⟩ : fA.range ⧸ K))
      (fun a b hab => by
        have hmem : a⁻¹ * b ∈ Γ_A := (QuotientGroup.leftRel_apply).mp hab
        rw [QuotientGroup.eq]
        change (fA a)⁻¹ * fA b ∈ Γ_A.map fA
        rw [← map_inv, ← map_mul]
        exact ⟨a⁻¹ * b, hmem, rfl⟩)
  have hsurj : Function.Surjective qMap := by
    intro q
    induction q using QuotientGroup.induction_on with | H y =>
    rcases y.2 with ⟨a, ha⟩
    refine ⟨QuotientGroup.mk a, ?_⟩
    change QuotientGroup.mk ⟨fA a, ⟨a, rfl⟩⟩ = QuotientGroup.mk y
    congr 1
    exact Subtype.ext ha
  have : Finite (fA.range ⧸ K) := Finite.of_surjective qMap hsurj
  have hK_fin : K.FiniteIndex := Subgroup.finiteIndex_of_finite_quotient
  have hle : Γ_A.map fA ≤ fA.range := by
    rintro _ ⟨a, _, rfl⟩
    exact ⟨a, rfl⟩
  have hmul : (Γ_A.map fA).relIndex fA.range * fA.range.index = (Γ_A.map fA).index :=
    Subgroup.relIndex_mul_index hle
  have hpos1 : 0 < K.index := Subgroup.index_ne_zero_of_finite.bot_lt
  have hpos2 : 0 < fA.range.index := Subgroup.index_ne_zero_of_finite.bot_lt
  have hpos : 0 < (Γ_A.map fA).index := by
    rw [← hmul]
    exact Nat.mul_pos hpos1 hpos2
  exact ⟨hpos.ne'⟩

/-- **Section 6.1 Non-Circular Bad-Prime Torus Deduction (`v1` lines 2357–2372, discharges
`hTorus_bad`):**
Given a compact integral torus `T_padic`, a CM integral local group `MA` with finite-index subgroup
`Γ_A ≤ MA` (Cadoret–Moonen), and a torus homomorphism `fA : MA →* T_padic` whose full range
`fA.range` is open in `T_padic` (submersion theorem) and satisfies
`Γ_A.map fA ≤ (Gamma.subgroupOf M_padic).map quotHom`, proves
`((Gamma.subgroupOf M_padic).map quotHom).FiniteIndex`. -/
theorem bad_prime_torus_finiteIndex {n ℓ : ℕ} [Fact ℓ.Prime]
    {M_padic Gamma : Subgroup (Matrix.GeneralLinearGroup (Fin n) ℤ_[ℓ])}
    {T_padic : Type*} [Group T_padic] [TopologicalSpace T_padic]
    [IsTopologicalGroup T_padic] [CompactSpace T_padic]
    (quotHom : M_padic →* T_padic)
    {MA : Type*} [Group MA] (Γ_A : Subgroup MA) [Γ_A.FiniteIndex] (fA : MA →* T_padic)
    (hRange_open : IsOpen (fA.range : Set T_padic))
    (hSub : Γ_A.map fA ≤ (Gamma.subgroupOf M_padic).map quotHom) :
    ((Gamma.subgroupOf M_padic).map quotHom).FiniteIndex := by
  have : (Γ_A.map fA).FiniteIndex :=
    finiteIndex_map_of_finiteIndex_of_isOpen_range Γ_A fA hRange_open
  exact finiteIndex_of_le hSub

end OpenCompactPart2

/-! #### Part 3: Intrinsic `ℚ_[ℓ]` Tangent Lie Submodule, Degree-2 Density Transfer,
Zero-Differential Open Kernel, Power-Exponent Commutator Route, and Exceptional-Prime Semisimple
Finite Index (`v1` lines 2507–2517) -/

section ExceptionalSemisimplePart3

/-- Canonical inclusion homomorphism `GL_n(ℤ_[ℓ]) →* GL_n(ℚ_[ℓ])` induced by `ℤ_[ℓ] →+* ℚ_[ℓ]`. -/
noncomputable def iotaQℓ (n ℓ : ℕ) [Fact ℓ.Prime] :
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
def IsTangentTo {n ℓ : ℕ} [Fact ℓ.Prime]
    (H : Subgroup (Matrix.GeneralLinearGroup (Fin n) ℚ_[ℓ]))
    (X : Matrix (Fin n) (Fin n) ℚ_[ℓ]) : Prop :=
  ∃ (tSeq : ℕ → ℚ_[ℓ]) (gSeq : ℕ → Matrix.GeneralLinearGroup (Fin n) ℚ_[ℓ]),
    (∀ k, tSeq k ≠ 0) ∧
    Filter.Tendsto tSeq Filter.atTop (nhds 0) ∧
    (∀ k, gSeq k ∈ H) ∧
    Filter.Tendsto (fun k => (tSeq k)⁻¹ • ((gSeq k).val - 1)) Filter.atTop (nhds X)

/-- Intrinsic `ℚ_[ℓ]` tangent Lie submodule of a subgroup `H ≤ GL_n(ℚ_[ℓ])`: the `ℚ_[ℓ]`-linear
span of all matrices tangent to `H` at the identity. Fixed directly by `H` with no free choice. -/
noncomputable def tangentLieSubmodule {n ℓ : ℕ} [Fact ℓ.Prime]
    (H : Subgroup (Matrix.GeneralLinearGroup (Fin n) ℚ_[ℓ])) :
    Submodule ℚ_[ℓ] (Matrix (Fin n) (Fin n) ℚ_[ℓ]) :=
  Submodule.span ℚ_[ℓ] { X | IsTangentTo H X }

/-- Monotonicity of `tangentLieSubmodule`: `H₁ ≤ H₂ → Lie(H₁) ≤ Lie(H₂)`. -/
theorem tangentLieSubmodule_mono {n ℓ : ℕ} [Fact ℓ.Prime]
    {H₁ H₂ : Subgroup (Matrix.GeneralLinearGroup (Fin n) ℚ_[ℓ])} (hle : H₁ ≤ H₂) :
    tangentLieSubmodule H₁ ≤ tangentLieSubmodule H₂ := by
  apply Submodule.span_mono
  rintro X ⟨tSeq, gSeq, ht_ne, ht_zero, hg_mem, hlim⟩
  exact ⟨tSeq, gSeq, ht_ne, ht_zero, fun k => hle (hg_mem k), hlim⟩

/-- Conjugation by any `g ∈ H` preserves tangent vectors of `H` (zero extra hypotheses). -/
theorem isTangentTo_conj {n ℓ : ℕ} [Fact ℓ.Prime]
    (H : Subgroup (Matrix.GeneralLinearGroup (Fin n) ℚ_[ℓ]))
    {g : Matrix.GeneralLinearGroup (Fin n) ℚ_[ℓ]} (hg : g ∈ H)
    {X : Matrix (Fin n) (Fin n) ℚ_[ℓ]} (hX : IsTangentTo H X) :
    IsTangentTo H (g.val * X * g.inv) := by
  rcases hX with ⟨tSeq, gSeq, ht_ne, ht_zero, hg_mem, hlim⟩
  refine ⟨tSeq, fun k => g * gSeq k * g⁻¹, ht_ne, ht_zero,
    fun k => H.mul_mem (H.mul_mem hg (hg_mem k)) (H.inv_mem hg), ?_⟩
  have hconj_lim : Filter.Tendsto
      (fun k => g.val * ((tSeq k)⁻¹ • ((gSeq k).val - 1)) * g.inv)
      Filter.atTop (nhds (g.val * X * g.inv)) :=
    ((tendsto_const_nhds (x := g.val)).mul hlim).mul tendsto_const_nhds
  refine hconj_lim.congr fun k => ?_
  have hval : (g * gSeq k * g⁻¹).val = g.val * (gSeq k).val * g.inv := by
    simp [Units.val_mul]
  calc g.val * ((tSeq k)⁻¹ • ((gSeq k).val - 1)) * g.inv
      = (tSeq k)⁻¹ • (g.val * ((gSeq k).val - 1) * g.inv) := by
          rw [Matrix.mul_smul, Matrix.smul_mul]
    _ = (tSeq k)⁻¹ • (g.val * (gSeq k).val * g.inv - 1) := by
          rw [mul_sub, Matrix.mul_one, sub_mul, g.val_inv]
    _ = (tSeq k)⁻¹ • ((g * gSeq k * g⁻¹).val - 1) := by rw [hval]

/-- Intrinsic adjoint stability: for every subgroup `H ≤ GL_n(ℚ_[ℓ])`, every `g ∈ H` stabilizes
`tangentLieSubmodule H` (zero extra hypotheses). -/
theorem conj_mem_tangentLieSubmodule {n ℓ : ℕ} [Fact ℓ.Prime]
    (H : Subgroup (Matrix.GeneralLinearGroup (Fin n) ℚ_[ℓ]))
    {g : Matrix.GeneralLinearGroup (Fin n) ℚ_[ℓ]} (hg : g ∈ H)
    {Y : Matrix (Fin n) (Fin n) ℚ_[ℓ]} (hY : Y ∈ tangentLieSubmodule H) :
    g.val * Y * g.inv ∈ tangentLieSubmodule H := by
  refine Submodule.span_induction ?_ ?_ ?_ ?_ hY
  · intro X hX
    exact Submodule.subset_span (isTangentTo_conj H hg hX)
  · simp
  · intro X₁ X₂ _ _ h₁ h₂
    rw [mul_add, add_mul]
    exact Submodule.add_mem _ h₁ h₂
  · intro c X _ hX
    rw [Matrix.mul_smul, Matrix.smul_mul]
    exact Submodule.smul_mem _ c hX

/-- Double annihilation over a field (`ℚ_[ℓ]`): if every linear functional vanishing on `L` also
vanishes on `v`, then `v ∈ L`. -/
theorem mem_submodule_of_forall_dual_eq_zero {K V : Type*} [Field K] [AddCommGroup V] [Module K V]
    (L : Submodule K V) (v : V)
    (h : ∀ f : V →ₗ[K] K, (∀ x ∈ L, f x = 0) → f v = 0) :
    v ∈ L := by
  by_contra hv
  have hq_ne : L.mkQ v ≠ 0 := by
    intro hzero
    exact hv ((Submodule.Quotient.mk_eq_zero L).mp hzero)
  let b := Module.Basis.ofVectorSpace K (V ⧸ L)
  have hrepr_ne : b.repr (L.mkQ v) ≠ 0 := by
    intro hzero
    exact hq_ne (b.repr.injective (by simpa using hzero))
  have hex : ∃ i, b.repr (L.mkQ v) i ≠ 0 := by
    by_contra hall
    push Not at hall
    apply hrepr_ne
    ext i
    exact hall i
  rcases hex with ⟨i, hi⟩
  let f : V →ₗ[K] K := (b.coord i).comp L.mkQ
  have hkill : ∀ x ∈ L, f x = 0 := by
    intro x hx
    change b.coord i (L.mkQ x) = 0
    have hxz : L.mkQ x = 0 := (Submodule.Quotient.mk_eq_zero L).mpr hx
    rw [hxz, map_zero]
  have hfv : f v = 0 := h f hkill
  exact hi hfv

/-- Helper: if `g_k ∈ GL_n(ℚ_[ℓ])` satisfies `g_k.val → 1` in `Mat_n(ℚ_[ℓ])`, then
`g_k.inv → 1` in `Mat_n(ℚ_[ℓ])` (by continuity of `Matrix.det` and `Matrix.adjugate`). -/
private lemma tendsto_gl_inv_one_of_tendsto_val_one {n ℓ : ℕ} [Fact ℓ.Prime]
    (gSeq : ℕ → Matrix.GeneralLinearGroup (Fin n) ℚ_[ℓ])
    (hval : Filter.Tendsto (fun k => (gSeq k).val) Filter.atTop (nhds 1)) :
    Filter.Tendsto (fun k => (gSeq k).inv) Filter.atTop (nhds 1) := by
  have hcont_det : Continuous (Matrix.det : Matrix (Fin n) (Fin n) ℚ_[ℓ] → ℚ_[ℓ]) := by
    fun_prop
  have hdet : Filter.Tendsto (fun k => (gSeq k).val.det) Filter.atTop (nhds 1) := by
    have h := (hcont_det.tendsto 1).comp hval
    rw [Matrix.det_one] at h
    exact h
  have hdet_inv : Filter.Tendsto (fun k => ((gSeq k).val.det)⁻¹) Filter.atTop (nhds 1) := by
    simpa [inv_one] using hdet.inv₀ (one_ne_zero : (1 : ℚ_[ℓ]) ≠ 0)
  have hadj : Filter.Tendsto (fun k => (gSeq k).val.adjugate) Filter.atTop (nhds 1) := by
    have hcont : Continuous
        (Matrix.adjugate : Matrix (Fin n) (Fin n) ℚ_[ℓ] → Matrix (Fin n) (Fin n) ℚ_[ℓ]) := by
      apply continuous_matrix
      intro i j
      simp_rw [Matrix.adjugate_apply]
      refine hcont_det.comp ?_
      apply continuous_matrix
      intro r c
      by_cases hr : r = j
      · subst hr; simp [Matrix.updateRow_self]; exact continuous_const
      · simp [Matrix.updateRow_ne hr]
        exact (continuous_apply c).comp (continuous_apply r)
    have h := (hcont.tendsto 1).comp hval
    rw [Matrix.adjugate_one] at h
    exact h
  have hsmul : Filter.Tendsto (fun k => ((gSeq k).val.det)⁻¹ • (gSeq k).val.adjugate)
      Filter.atTop (nhds (1 : Matrix (Fin n) (Fin n) ℚ_[ℓ])) := by
    simpa using hdet_inv.smul hadj
  refine hsmul.congr fun k => ?_
  have hdet_ne : (gSeq k).val.det ≠ 0 := by
    have h1 : (gSeq k).val.det * (gSeq k).inv.det = 1 := by
      rw [← Matrix.det_mul, (gSeq k).val_inv, Matrix.det_one]
    exact left_ne_zero_of_mul_eq_one h1
  have hmul : (gSeq k).val * (((gSeq k).val.det)⁻¹ • (gSeq k).val.adjugate) = 1 := by
    rw [Matrix.mul_smul, Matrix.mul_adjugate, smul_smul, inv_mul_cancel₀ hdet_ne, one_smul]
  calc ((gSeq k).val.det)⁻¹ • (gSeq k).val.adjugate
      = 1 * (((gSeq k).val.det)⁻¹ • (gSeq k).val.adjugate) := (Matrix.one_mul _).symm
    _ = ((gSeq k).inv * (gSeq k).val) * (((gSeq k).val.det)⁻¹ • (gSeq k).val.adjugate) := by
        rw [(gSeq k).inv_val]
    _ = (gSeq k).inv * ((gSeq k).val * (((gSeq k).val.det)⁻¹ • (gSeq k).val.adjugate)) :=
        Matrix.mul_assoc _ _ _
    _ = (gSeq k).inv := by rw [hmul, Matrix.mul_one]

/-- Helper: differentiating a tangent sequence `g_k` along `X` gives `t_k⁻¹ • (g_k Y g_k⁻¹ - Y) → [X, Y]`. -/
private lemma tendsto_adjoint_diff_of_tangent {n ℓ : ℕ} [Fact ℓ.Prime]
    (tSeq : ℕ → ℚ_[ℓ]) (gSeq : ℕ → Matrix.GeneralLinearGroup (Fin n) ℚ_[ℓ])
    (X Y : Matrix (Fin n) (Fin n) ℚ_[ℓ])
    (ht_ne : ∀ k, tSeq k ≠ 0)
    (ht_zero : Filter.Tendsto tSeq Filter.atTop (nhds 0))
    (hdiff_lim : Filter.Tendsto (fun k => (tSeq k)⁻¹ • ((gSeq k).val - 1)) Filter.atTop (nhds X)) :
    Filter.Tendsto
      (fun k => (tSeq k)⁻¹ • ((gSeq k).val * Y * (gSeq k).inv - Y))
      Filter.atTop (nhds (X * Y - Y * X)) := by
  have hval_one : Filter.Tendsto (fun k => (gSeq k).val) Filter.atTop (nhds 1) := by
    have hprod : Filter.Tendsto (fun k => tSeq k • ((tSeq k)⁻¹ • ((gSeq k).val - 1)))
        Filter.atTop (nhds (0 : Matrix (Fin n) (Fin n) ℚ_[ℓ])) := by
      simpa using ht_zero.smul hdiff_lim
    have hadd : Filter.Tendsto (fun k => 1 + tSeq k • ((tSeq k)⁻¹ • ((gSeq k).val - 1)))
        Filter.atTop (nhds (1 : Matrix (Fin n) (Fin n) ℚ_[ℓ])) := by
      simpa using tendsto_const_nhds.add hprod
    refine hadd.congr fun k => ?_
    rw [smul_smul, mul_inv_cancel₀ (ht_ne k), one_smul, add_sub_cancel]
  have hinv_one : Filter.Tendsto (fun k => (gSeq k).inv) Filter.atTop (nhds 1) :=
    tendsto_gl_inv_one_of_tendsto_val_one gSeq hval_one
  have hbrack : Filter.Tendsto
      (fun k => (((tSeq k)⁻¹ • ((gSeq k).val - 1)) * Y -
        Y * ((tSeq k)⁻¹ • ((gSeq k).val - 1))) * (gSeq k).inv)
      Filter.atTop (nhds (X * Y - Y * X)) := by
    have h1 := hdiff_lim.mul tendsto_const_nhds (b := Y)
    have h2 := tendsto_const_nhds (x := Y).mul hdiff_lim
    simpa [Matrix.mul_one] using (h1.sub h2).mul hinv_one
  refine hbrack.congr fun k => ?_
  have hrew : ((gSeq k).val - 1) * Y - Y * ((gSeq k).val - 1) =
      (gSeq k).val * Y - Y * (gSeq k).val := by
    rw [sub_mul, mul_sub, Matrix.one_mul, Matrix.mul_one]
    abel
  calc (((tSeq k)⁻¹ • ((gSeq k).val - 1)) * Y -
        Y * ((tSeq k)⁻¹ • ((gSeq k).val - 1))) * (gSeq k).inv
      = ((tSeq k)⁻¹ • (((gSeq k).val - 1) * Y - Y * ((gSeq k).val - 1))) * (gSeq k).inv := by
          rw [Matrix.smul_mul, Matrix.mul_smul, smul_sub]
    _ = (tSeq k)⁻¹ • (((gSeq k).val * Y - Y * (gSeq k).val) * (gSeq k).inv) := by
          rw [hrew, Matrix.smul_mul]
    _ = (tSeq k)⁻¹ • ((gSeq k).val * Y * (gSeq k).inv - Y) := by
          rw [sub_mul, Matrix.mul_assoc Y, (gSeq k).val_inv, Matrix.mul_one]

/-- **`ℚ_[ℓ]` Differential Lemma on `tangentLieSubmodule H`:**
If `g Y g⁻¹ - Y ∈ L` for all `g ∈ H`, then `X * Y - Y * X ∈ L` for every
`X ∈ tangentLieSubmodule H` (proved by differentiating on generators and extending linearly). -/
theorem lie_commutator_mem_of_tangent_submodule {n ℓ : ℕ} [Fact ℓ.Prime]
    (H : Subgroup (Matrix.GeneralLinearGroup (Fin n) ℚ_[ℓ]))
    (L : Submodule ℚ_[ℓ] (Matrix (Fin n) (Fin n) ℚ_[ℓ]))
    (Y : Matrix (Fin n) (Fin n) ℚ_[ℓ])
    (hAd : ∀ g ∈ H, g.val * Y * g.inv - Y ∈ L) :
    ∀ X ∈ tangentLieSubmodule H, X * Y - Y * X ∈ L := by
  intro X hX
  refine Submodule.span_induction ?_ ?_ ?_ ?_ hX
  · intro X₀ hX₀
    rcases hX₀ with ⟨tSeq, gSeq, ht_ne, ht_zero, hg_mem, hdiff_lim⟩
    have hlim := tendsto_adjoint_diff_of_tangent tSeq gSeq X₀ Y ht_ne ht_zero hdiff_lim
    have hmem_all : ∀ k, (tSeq k)⁻¹ • ((gSeq k).val * Y * (gSeq k).inv - Y) ∈ L :=
      fun k => L.smul_mem (tSeq k)⁻¹ (hAd (gSeq k) (hg_mem k))
    have hclosed : IsClosed (L : Set (Matrix (Fin n) (Fin n) ℚ_[ℓ])) :=
      Submodule.closed_of_finiteDimensional L
    exact hclosed.mem_of_tendsto hlim (Filter.Eventually.of_forall hmem_all)
  · simp
  · intro X₁ X₂ _ _ h₁ h₂
    have heq : (X₁ + X₂) * Y - Y * (X₁ + X₂) = (X₁ * Y - Y * X₁) + (X₂ * Y - Y * X₂) := by
      rw [add_mul, mul_add]
      abel
    rw [heq]
    exact L.add_mem h₁ h₂
  · intro c X₁ _ h₁
    have heq : (c • X₁) * Y - Y * (c • X₁) = c • (X₁ * Y - Y * X₁) := by
      rw [Matrix.smul_mul, Matrix.mul_smul, smul_sub]
    rw [heq]
    exact L.smul_mem c h₁

/-- **Power-Exponent Differential Lemma (`m • [X, Y]` shortcut, works even when `ℓ ∣ m`):**
If `m ≠ 0` and `(g ^ m).val * Y * (g ^ m).inv - Y ∈ L` for all `g ∈ H`, then
`X * Y - Y * X ∈ L` for all `X ∈ tangentLieSubmodule H` (using `CharZero ℚ_[ℓ]`). -/
theorem lie_commutator_mem_of_power_adjoint {n ℓ : ℕ} [Fact ℓ.Prime]
    (H : Subgroup (Matrix.GeneralLinearGroup (Fin n) ℚ_[ℓ]))
    (L : Submodule ℚ_[ℓ] (Matrix (Fin n) (Fin n) ℚ_[ℓ]))
    (m : ℕ) (hm : m ≠ 0)
    (Y : Matrix (Fin n) (Fin n) ℚ_[ℓ])
    (hPowAd : ∀ g ∈ H, (g ^ m).val * Y * (g ^ m).inv - Y ∈ L) :
    ∀ X ∈ tangentLieSubmodule H, X * Y - Y * X ∈ L := by
  have hgen : ∀ X, IsTangentTo H X → X * Y - Y * X ∈ L := by
    intro X hX
    rcases hX with ⟨tSeq, gSeq, ht_ne, ht_zero, hg_mem, hdiff_lim⟩
    have hval_one : Filter.Tendsto (fun k => (gSeq k).val) Filter.atTop (nhds 1) := by
      have hprod : Filter.Tendsto (fun k => tSeq k • ((tSeq k)⁻¹ • ((gSeq k).val - 1)))
          Filter.atTop (nhds (0 : Matrix (Fin n) (Fin n) ℚ_[ℓ])) := by
        simpa using ht_zero.smul hdiff_lim
      have hadd : Filter.Tendsto (fun k => 1 + tSeq k • ((tSeq k)⁻¹ • ((gSeq k).val - 1)))
          Filter.atTop (nhds (1 : Matrix (Fin n) (Fin n) ℚ_[ℓ])) := by
        simpa using tendsto_const_nhds.add hprod
      refine hadd.congr fun k => ?_
      rw [smul_smul, mul_inv_cancel₀ (ht_ne k), one_smul, add_sub_cancel]
    have hpow_lim : ∀ d : ℕ, Filter.Tendsto
        (fun k => (tSeq k)⁻¹ • (((gSeq k) ^ d).val - 1))
        Filter.atTop (nhds ((d : ℚ_[ℓ]) • X)) := by
      intro d
      induction d with
      | zero =>
        simp only [pow_zero, Units.val_one, sub_self, smul_zero, Nat.cast_zero, zero_smul]
        exact tendsto_const_nhds
      | succ d ih =>
        have hsum : Filter.Tendsto
            (fun k => ((tSeq k)⁻¹ • (((gSeq k) ^ d).val - 1)) * (gSeq k).val +
              (tSeq k)⁻¹ • ((gSeq k).val - 1))
            Filter.atTop (nhds (((d : ℚ_[ℓ]) • X) * 1 + X)) :=
          (ih.mul hval_one).add hdiff_lim
        have htgt : ((d : ℚ_[ℓ]) • X) * 1 + X = (((d + 1 : ℕ) : ℚ_[ℓ]) • X) := by
          rw [Matrix.mul_one, Nat.cast_add, Nat.cast_one, add_smul, one_smul]
        rw [htgt] at hsum
        refine hsum.congr fun k => ?_
        have hstep : (((gSeq k) ^ d).val - 1) * (gSeq k).val + ((gSeq k).val - 1) =
            ((gSeq k) ^ (d + 1)).val - 1 := by
          rw [pow_succ, Units.val_mul, sub_mul, Matrix.one_mul]
          abel
        calc ((tSeq k)⁻¹ • (((gSeq k) ^ d).val - 1)) * (gSeq k).val +
              (tSeq k)⁻¹ • ((gSeq k).val - 1)
            = (tSeq k)⁻¹ • ((((gSeq k) ^ d).val - 1) * (gSeq k).val) +
              (tSeq k)⁻¹ • ((gSeq k).val - 1) := by rw [Matrix.smul_mul]
          _ = (tSeq k)⁻¹ • ((((gSeq k) ^ d).val - 1) * (gSeq k).val + ((gSeq k).val - 1)) :=
              (smul_add _ _ _).symm
          _ = (tSeq k)⁻¹ • (((gSeq k) ^ (d + 1)).val - 1) := by rw [hstep]
    have hlim := tendsto_adjoint_diff_of_tangent tSeq (fun k => (gSeq k) ^ m)
      ((m : ℚ_[ℓ]) • X) Y ht_ne ht_zero (hpow_lim m)
    have hmem_all : ∀ k,
        (tSeq k)⁻¹ • (((gSeq k) ^ m).val * Y * ((gSeq k) ^ m).inv - Y) ∈ L :=
      fun k => L.smul_mem (tSeq k)⁻¹ (hPowAd (gSeq k) (hg_mem k))
    have hclosed : IsClosed (L : Set (Matrix (Fin n) (Fin n) ℚ_[ℓ])) :=
      Submodule.closed_of_finiteDimensional L
    have hm_mem : ((m : ℚ_[ℓ]) • X) * Y - Y * ((m : ℚ_[ℓ]) • X) ∈ L :=
      hclosed.mem_of_tendsto hlim (Filter.Eventually.of_forall hmem_all)
    have hm_smul : (m : ℚ_[ℓ]) • (X * Y - Y * X) ∈ L := by
      rwa [Matrix.smul_mul, Matrix.mul_smul, ← smul_sub] at hm_mem
    have hm_ne : (m : ℚ_[ℓ]) ≠ 0 := Nat.cast_ne_zero.mpr hm
    have hcancel := L.smul_mem (m : ℚ_[ℓ])⁻¹ hm_smul
    rwa [smul_smul, inv_mul_cancel₀ hm_ne, one_smul] at hcancel
  intro X hX
  refine Submodule.span_induction ?_ ?_ ?_ ?_ hX
  · exact hgen
  · simp
  · intro X₁ X₂ _ _ h₁ h₂
    have heq : (X₁ + X₂) * Y - Y * (X₁ + X₂) = (X₁ * Y - Y * X₁) + (X₂ * Y - Y * X₂) := by
      rw [add_mul, mul_add]
      abel
    rw [heq]
    exact L.add_mem h₁ h₂
  · intro c X₁ _ h₁
    have heq : (c • X₁) * Y - Y * (c • X₁) = c • (X₁ * Y - Y * X₁) := by
      rw [Matrix.smul_mul, Matrix.mul_smul, smul_sub]
    rw [heq]
    exact L.smul_mem c h₁

/-- Explicit kernel subgroup of the quotient adjoint action of `H ≤ GL_n(ℤ_[ℓ])` on `W ⧸ U`
(for `H`-stable submodules `U ≤ W` of `Mat_n(ℚ_[ℓ])`). -/
def adQuotKer {n ℓ : ℕ} [Fact ℓ.Prime]
    (H : Subgroup (Matrix.GeneralLinearGroup (Fin n) ℤ_[ℓ]))
    (W U : Submodule ℚ_[ℓ] (Matrix (Fin n) (Fin n) ℚ_[ℓ]))
    (hW_stable : ∀ g ∈ H, ∀ Y ∈ W, (iotaQℓ n ℓ g).val * Y * (iotaQℓ n ℓ g).inv ∈ W)
    (hU_stable : ∀ g ∈ H, ∀ Y ∈ U, (iotaQℓ n ℓ g).val * Y * (iotaQℓ n ℓ g).inv ∈ U) :
    Subgroup H where
  carrier := { g : H | ∀ Y ∈ W, (iotaQℓ n ℓ g.1).val * Y * (iotaQℓ n ℓ g.1).inv - Y ∈ U }
  one_mem' := by
    intro Y _
    simp [map_one]
  mul_mem' := by
    intro g₁ g₂ h₁ h₂ Y hY
    have hg1 : g₁.1 ∈ H := g₁.2
    have h2Y : (iotaQℓ n ℓ g₂.1).val * Y * (iotaQℓ n ℓ g₂.1).inv - Y ∈ U := h₂ Y hY
    have h1_conj :
        (iotaQℓ n ℓ g₁.1).val * ((iotaQℓ n ℓ g₂.1).val * Y * (iotaQℓ n ℓ g₂.1).inv - Y) *
          (iotaQℓ n ℓ g₁.1).inv ∈ U :=
      hU_stable g₁.1 hg1 _ h2Y
    have h1Y : (iotaQℓ n ℓ g₁.1).val * Y * (iotaQℓ n ℓ g₁.1).inv - Y ∈ U := h₁ Y hY
    have hsum := U.add_mem h1_conj h1Y
    have hid :
        (iotaQℓ n ℓ (g₁ * g₂).1).val * Y * (iotaQℓ n ℓ (g₁ * g₂).1).inv - Y =
        (iotaQℓ n ℓ g₁.1).val * ((iotaQℓ n ℓ g₂.1).val * Y * (iotaQℓ n ℓ g₂.1).inv - Y) *
          (iotaQℓ n ℓ g₁.1).inv +
        ((iotaQℓ n ℓ g₁.1).val * Y * (iotaQℓ n ℓ g₁.1).inv - Y) := by
      have hmul_val : (iotaQℓ n ℓ (g₁ * g₂).1).val =
          (iotaQℓ n ℓ g₁.1).val * (iotaQℓ n ℓ g₂.1).val := by
        change (iotaQℓ n ℓ (g₁.1 * g₂.1)).val = _
        rw [map_mul, Units.val_mul]
      have hmul_inv : (iotaQℓ n ℓ (g₁ * g₂).1).inv =
          (iotaQℓ n ℓ g₂.1).inv * (iotaQℓ n ℓ g₁.1).inv := by
        change (iotaQℓ n ℓ (g₁.1 * g₂.1)).inv = _
        rw [map_mul]
        rfl
      rw [hmul_val, hmul_inv, mul_sub, sub_mul]
      simp only [Matrix.mul_assoc]
      abel
    rw [hid]
    exact hsum
  inv_mem' := by
    intro g hg Y hY
    have hY' : (iotaQℓ n ℓ g⁻¹.1).val * Y * (iotaQℓ n ℓ g⁻¹.1).inv ∈ W :=
      hW_stable g⁻¹.1 g⁻¹.2 Y hY
    have hstep := hg _ hY'
    have hinv_val : (iotaQℓ n ℓ g⁻¹.1).val = (iotaQℓ n ℓ g.1).inv := by
      change (iotaQℓ n ℓ g.1⁻¹).val = _
      rw [map_inv]
      rfl
    have hinv_inv : (iotaQℓ n ℓ g⁻¹.1).inv = (iotaQℓ n ℓ g.1).val := by
      change (iotaQℓ n ℓ g.1⁻¹).inv = _
      rw [map_inv]
      rfl
    have hcancel :
        (iotaQℓ n ℓ g.1).val * ((iotaQℓ n ℓ g⁻¹.1).val * Y * (iotaQℓ n ℓ g⁻¹.1).inv) *
          (iotaQℓ n ℓ g.1).inv = Y := by
      rw [hinv_val, hinv_inv]
      calc (iotaQℓ n ℓ g.1).val * ((iotaQℓ n ℓ g.1).inv * Y * (iotaQℓ n ℓ g.1).val) *
            (iotaQℓ n ℓ g.1).inv
          = ((iotaQℓ n ℓ g.1).val * (iotaQℓ n ℓ g.1).inv) * Y *
            ((iotaQℓ n ℓ g.1).val * (iotaQℓ n ℓ g.1).inv) := by
              simp only [Matrix.mul_assoc]
        _ = Y := by rw [(iotaQℓ n ℓ g.1).val_inv, Matrix.one_mul, Matrix.mul_one]
    rw [hcancel] at hstep
    have hneg := U.neg_mem hstep
    simpa [neg_sub] using hneg

/-- Helper: bilinear map `(A₁, A₂) ↦ f (A₁ * Y * A₂)` for degree-2 density transfer. -/
private noncomputable def conjBilinearForm {n ℓ : ℕ} [Fact ℓ.Prime]
    (f : Matrix (Fin n) (Fin n) ℚ_[ℓ] →ₗ[ℚ_[ℓ]] ℚ_[ℓ])
    (Y : Matrix (Fin n) (Fin n) ℚ_[ℓ]) :
    Matrix (Fin n) (Fin n) ℚ_[ℓ] →ₗ[ℚ_[ℓ]]
      Matrix (Fin n) (Fin n) ℚ_[ℓ] →ₗ[ℚ_[ℓ]] ℚ_[ℓ] :=
  LinearMap.mk₂ ℚ_[ℓ] (fun A₁ A₂ => f (A₁ * Y * A₂))
    (fun A₁ A₁' A₂ => by rw [add_mul, add_mul, map_add])
    (fun c A₁ A₂ => by rw [Matrix.smul_mul, Matrix.smul_mul, map_smul, smul_eq_mul])
    (fun A₁ A₂ A₂' => by rw [mul_add, map_add])
    (fun c A₁ A₂ => by rw [Matrix.mul_smul, map_smul, smul_eq_mul])

/-- **Stage 1 of the Section 6.3 Deduction (`v1` lines 2507–2517):**
Using ONLY degree-2 density of `Gamma` in `M_Qℓ` (at `Γ₀ = ⊤`), proves:
1. `M_Qℓ` stabilizes `Lie(Gamma) := tangentLieSubmodule (Gamma.map (iotaQℓ n ℓ))`,
2. `[Lie(M), Lie(Gamma)] ≤ Lie(Gamma)`, and
3. `[Lie(Gamma), Lie(M)] ≤ Lie(Gamma)` (zero differential of the adjoint action of `Gamma` on
   `Lie(M) ⧸ Lie(Gamma)`). -/
theorem lieGamma_ideal_and_zeroDiff_of_density {n ℓ : ℕ} [Fact ℓ.Prime]
    (Gamma : Subgroup (Matrix.GeneralLinearGroup (Fin n) ℤ_[ℓ]))
    (M_Qℓ : Subgroup (Matrix.GeneralLinearGroup (Fin n) ℚ_[ℓ]))
    (hDense : ∀ (Γ₀ : Subgroup Gamma),
      IsOpen (Γ₀ : Set Gamma) →
      ∀ (B : Matrix (Fin n) (Fin n) ℚ_[ℓ] →ₗ[ℚ_[ℓ]]
             Matrix (Fin n) (Fin n) ℚ_[ℓ] →ₗ[ℚ_[ℓ]] ℚ_[ℓ]) (a : ℚ_[ℓ]),
        (∀ g ∈ Γ₀, B (iotaQℓ n ℓ g.1).val (iotaQℓ n ℓ g.1).inv = a) →
        ∀ g ∈ M_Qℓ, B g.val g.inv = a) :
    (∀ g ∈ M_Qℓ, ∀ Y ∈ tangentLieSubmodule (Gamma.map (iotaQℓ n ℓ)),
      g.val * Y * g.inv ∈ tangentLieSubmodule (Gamma.map (iotaQℓ n ℓ))) ∧
    (∀ X ∈ tangentLieSubmodule M_Qℓ, ∀ Y ∈ tangentLieSubmodule (Gamma.map (iotaQℓ n ℓ)),
      X * Y - Y * X ∈ tangentLieSubmodule (Gamma.map (iotaQℓ n ℓ))) ∧
    (∀ X ∈ tangentLieSubmodule (Gamma.map (iotaQℓ n ℓ)), ∀ Y ∈ tangentLieSubmodule M_Qℓ,
      X * Y - Y * X ∈ tangentLieSubmodule (Gamma.map (iotaQℓ n ℓ))) := by
  let LieGamma := tangentLieSubmodule (Gamma.map (iotaQℓ n ℓ))
  let LieM := tangentLieSubmodule M_Qℓ
  have hM_stab : ∀ g ∈ M_Qℓ, ∀ Y ∈ LieGamma, g.val * Y * g.inv ∈ LieGamma := by
    intro g hg Y hY
    apply mem_submodule_of_forall_dual_eq_zero LieGamma
    intro f hf
    have hvan : ∀ x ∈ (⊤ : Subgroup Gamma),
        conjBilinearForm f Y (iotaQℓ n ℓ x.1).val (iotaQℓ n ℓ x.1).inv = 0 := by
      intro x _
      change f ((iotaQℓ n ℓ x.1).val * Y * (iotaQℓ n ℓ x.1).inv) = 0
      exact hf _ (conj_mem_tangentLieSubmodule (Gamma.map (iotaQℓ n ℓ)) ⟨x.1, x.2, rfl⟩ hY)
    exact hDense ⊤ isOpen_univ (conjBilinearForm f Y) 0 hvan g hg
  have hIdeal : ∀ X ∈ LieM, ∀ Y ∈ LieGamma, X * Y - Y * X ∈ LieGamma := by
    intro X hX Y hY
    exact lie_commutator_mem_of_tangent_submodule M_Qℓ LieGamma Y
      (fun g hg => LieGamma.sub_mem (hM_stab g hg Y hY) hY) X hX
  have hZeroDiff : ∀ X ∈ LieGamma, ∀ Y ∈ LieM, X * Y - Y * X ∈ LieGamma := by
    intro X hX Y hY
    have hYX := hIdeal Y hY X hX
    have hneg := LieGamma.neg_mem hYX
    simpa [neg_sub] using hneg
  exact ⟨hM_stab, hIdeal, hZeroDiff⟩

/-- **Stage 2 of the Section 6.3 Deduction (`v1` lines 2507–2517, NO `hTrivQuot` on `M` assumed):**
From:
1. `Gamma` closed in `GL_n(ℤ_[ℓ])`, `Gamma.map (iotaQℓ n ℓ) ≤ M_Qℓ`, `S_padic.map (iotaQℓ n ℓ) ≤ M_Qℓ`,
2. Degree-2 Zariski density `hDense` of open subgroups of `Gamma` in `M_Qℓ`,
3. Universal `p`-adic Lie zero-differential open-kernel theorem `hZeroDiff_openKer` (for arbitrary
   closed `H ≤ GL_n(ℤ_[ℓ])` and `H`-stable `U ≤ W`),
4. Perfectness `[Lie(S), Lie(S)] = Lie(S)` of the intrinsic `Lie(S) := tangentLieSubmodule (S_padic.map (iotaQℓ n ℓ))`,
proves **`tangentLieSubmodule (S_padic.map (iotaQℓ n ℓ)) ≤ tangentLieSubmodule (Gamma.map (iotaQℓ n ℓ))`**. -/
theorem lieS_le_lieGamma_of_density_and_zeroDiff {n ℓ : ℕ} [Fact ℓ.Prime]
    (S_padic Gamma : Subgroup (Matrix.GeneralLinearGroup (Fin n) ℤ_[ℓ]))
    (hGamma_closed : IsClosed (Gamma : Set (Matrix.GeneralLinearGroup (Fin n) ℤ_[ℓ])))
    (M_Qℓ : Subgroup (Matrix.GeneralLinearGroup (Fin n) ℚ_[ℓ]))
    (hGamma_le_M : Gamma.map (iotaQℓ n ℓ) ≤ M_Qℓ)
    (hS_le_M : S_padic.map (iotaQℓ n ℓ) ≤ M_Qℓ)
    (hLieS_perfect :
      Submodule.span ℚ_[ℓ]
        { Z : Matrix (Fin n) (Fin n) ℚ_[ℓ] |
          ∃ X ∈ tangentLieSubmodule (S_padic.map (iotaQℓ n ℓ)),
          ∃ Y ∈ tangentLieSubmodule (S_padic.map (iotaQℓ n ℓ)), Z = X * Y - Y * X } =
        tangentLieSubmodule (S_padic.map (iotaQℓ n ℓ)))
    (hDense : ∀ (Γ₀ : Subgroup Gamma),
      IsOpen (Γ₀ : Set Gamma) →
      ∀ (B : Matrix (Fin n) (Fin n) ℚ_[ℓ] →ₗ[ℚ_[ℓ]]
             Matrix (Fin n) (Fin n) ℚ_[ℓ] →ₗ[ℚ_[ℓ]] ℚ_[ℓ]) (a : ℚ_[ℓ]),
        (∀ g ∈ Γ₀, B (iotaQℓ n ℓ g.1).val (iotaQℓ n ℓ g.1).inv = a) →
        ∀ g ∈ M_Qℓ, B g.val g.inv = a)
    (hZeroDiff_openKer :
      ∀ (H : Subgroup (Matrix.GeneralLinearGroup (Fin n) ℤ_[ℓ]))
        (W U : Submodule ℚ_[ℓ] (Matrix (Fin n) (Fin n) ℚ_[ℓ]))
        (hW_stab : ∀ g ∈ H, ∀ Y ∈ W, (iotaQℓ n ℓ g).val * Y * (iotaQℓ n ℓ g).inv ∈ W)
        (hU_stab : ∀ g ∈ H, ∀ Y ∈ U, (iotaQℓ n ℓ g).val * Y * (iotaQℓ n ℓ g).inv ∈ U),
        IsClosed (H : Set (Matrix.GeneralLinearGroup (Fin n) ℤ_[ℓ])) →
        U ≤ W →
        (∀ X ∈ tangentLieSubmodule (H.map (iotaQℓ n ℓ)), ∀ Y ∈ W, X * Y - Y * X ∈ U) →
        IsOpen (adQuotKer H W U hW_stab hU_stab : Set H)) :
    tangentLieSubmodule (S_padic.map (iotaQℓ n ℓ)) ≤
      tangentLieSubmodule (Gamma.map (iotaQℓ n ℓ)) := by
  let LieM := tangentLieSubmodule M_Qℓ
  let LieS := tangentLieSubmodule (S_padic.map (iotaQℓ n ℓ))
  let LieGamma := tangentLieSubmodule (Gamma.map (iotaQℓ n ℓ))
  have hLieGamma_le_M : LieGamma ≤ LieM := tangentLieSubmodule_mono hGamma_le_M
  have hLieS_le_M : LieS ≤ LieM := tangentLieSubmodule_mono hS_le_M
  rcases lieGamma_ideal_and_zeroDiff_of_density Gamma M_Qℓ hDense with
    ⟨_, _, hZeroDiff⟩
  have hW_stab : ∀ g ∈ Gamma, ∀ Y ∈ LieM, (iotaQℓ n ℓ g).val * Y * (iotaQℓ n ℓ g).inv ∈ LieM :=
    fun g hg Y hY => conj_mem_tangentLieSubmodule M_Qℓ (hGamma_le_M ⟨g, hg, rfl⟩) hY
  have hU_stab : ∀ g ∈ Gamma, ∀ Y ∈ LieGamma,
      (iotaQℓ n ℓ g).val * Y * (iotaQℓ n ℓ g).inv ∈ LieGamma :=
    fun g hg Y hY => conj_mem_tangentLieSubmodule (Gamma.map (iotaQℓ n ℓ)) ⟨g, hg, rfl⟩ hY
  let Γ₀ : Subgroup Gamma := adQuotKer Gamma LieM LieGamma hW_stab hU_stab
  have hΓ₀_open : IsOpen (Γ₀ : Set Gamma) :=
    hZeroDiff_openKer Gamma LieM LieGamma hW_stab hU_stab hGamma_closed hLieGamma_le_M hZeroDiff
  -- Second degree-2 density transfer on open kernel `Γ₀`: `g Y g⁻¹ - Y ∈ LieGamma` for all `g ∈ M_Qℓ`, `Y ∈ LieM`
  have hTrivQuot_M : ∀ g ∈ M_Qℓ, ∀ Y ∈ LieM, g.val * Y * g.inv - Y ∈ LieGamma := by
    intro g hg Y hY
    apply mem_submodule_of_forall_dual_eq_zero LieGamma
    intro f hf
    have hvan : ∀ x ∈ Γ₀,
        conjBilinearForm f Y (iotaQℓ n ℓ x.1).val (iotaQℓ n ℓ x.1).inv = f Y := by
      intro x hx
      have hdiff : (iotaQℓ n ℓ x.1).val * Y * (iotaQℓ n ℓ x.1).inv - Y ∈ LieGamma := hx Y hY
      have h0 : f ((iotaQℓ n ℓ x.1).val * Y * (iotaQℓ n ℓ x.1).inv - Y) = 0 := hf _ hdiff
      rw [map_sub, sub_eq_zero] at h0
      exact h0
    have hM := hDense Γ₀ hΓ₀_open (conjBilinearForm f Y) (f Y) hvan g hg
    change f (g.val * Y * g.inv) = f Y at hM
    rw [map_sub, hM, sub_self]
  -- Differentiate along `M_Qℓ` tangent sequences to obtain `[LieM, LieM] ≤ LieGamma`
  have hComm_le : ∀ X ∈ LieM, ∀ Y ∈ LieM, X * Y - Y * X ∈ LieGamma :=
    fun X hX Y hY => lie_commutator_mem_of_tangent_submodule M_Qℓ LieGamma Y
      (fun g hg => hTrivQuot_M g hg Y hY) X hX
  -- Perfectness of `LieS` + `LieS ≤ LieM` yields `LieS ≤ LieGamma`
  rw [← hLieS_perfect, Submodule.span_le]
  rintro Z ⟨X, hX, Y, hY, rfl⟩
  exact hComm_le X (hLieS_le_M hX) Y (hLieS_le_M hY)

/-- **Section 6.3 Non-Circular Exceptional-Prime Semisimple Finite-Index Theorem (`v1` lines
2507–2517, discharges `hExceptional_semisimple`):**
Uses intrinsic `tangentLieSubmodule`, two-stage degree-2 Zariski density `hDense`, universal
`p`-adic Lie zero-differential open-kernel `hZeroDiff_openKer`, universal Cartan/Bourbaki
closed-subgroup openness `hCartan_open`, perfectness of `Lie(S)`, and proved compactness of
`S_padic ≤ GL_n(ℤ_[ℓ])` to prove `((Gamma ⊓ S_padic).subgroupOf S_padic).FiniteIndex`. -/
theorem exceptional_prime_semisimple_finiteIndex {n ℓ : ℕ} [Fact ℓ.Prime]
    (S_padic Gamma : Subgroup (Matrix.GeneralLinearGroup (Fin n) ℤ_[ℓ]))
    (hS_closed : IsClosed (S_padic : Set (Matrix.GeneralLinearGroup (Fin n) ℤ_[ℓ])))
    (hGamma_closed : IsClosed (Gamma : Set (Matrix.GeneralLinearGroup (Fin n) ℤ_[ℓ])))
    (M_Qℓ : Subgroup (Matrix.GeneralLinearGroup (Fin n) ℚ_[ℓ]))
    (hGamma_le_M : Gamma.map (iotaQℓ n ℓ) ≤ M_Qℓ)
    (hS_le_M : S_padic.map (iotaQℓ n ℓ) ≤ M_Qℓ)
    (hLieS_perfect :
      Submodule.span ℚ_[ℓ]
        { Z : Matrix (Fin n) (Fin n) ℚ_[ℓ] |
          ∃ X ∈ tangentLieSubmodule (S_padic.map (iotaQℓ n ℓ)),
          ∃ Y ∈ tangentLieSubmodule (S_padic.map (iotaQℓ n ℓ)), Z = X * Y - Y * X } =
        tangentLieSubmodule (S_padic.map (iotaQℓ n ℓ)))
    (hDense : ∀ (Γ₀ : Subgroup Gamma),
      IsOpen (Γ₀ : Set Gamma) →
      ∀ (B : Matrix (Fin n) (Fin n) ℚ_[ℓ] →ₗ[ℚ_[ℓ]]
             Matrix (Fin n) (Fin n) ℚ_[ℓ] →ₗ[ℚ_[ℓ]] ℚ_[ℓ]) (a : ℚ_[ℓ]),
        (∀ g ∈ Γ₀, B (iotaQℓ n ℓ g.1).val (iotaQℓ n ℓ g.1).inv = a) →
        ∀ g ∈ M_Qℓ, B g.val g.inv = a)
    (hZeroDiff_openKer :
      ∀ (H : Subgroup (Matrix.GeneralLinearGroup (Fin n) ℤ_[ℓ]))
        (W U : Submodule ℚ_[ℓ] (Matrix (Fin n) (Fin n) ℚ_[ℓ]))
        (hW_stab : ∀ g ∈ H, ∀ Y ∈ W, (iotaQℓ n ℓ g).val * Y * (iotaQℓ n ℓ g).inv ∈ W)
        (hU_stab : ∀ g ∈ H, ∀ Y ∈ U, (iotaQℓ n ℓ g).val * Y * (iotaQℓ n ℓ g).inv ∈ U),
        IsClosed (H : Set (Matrix.GeneralLinearGroup (Fin n) ℤ_[ℓ])) →
        U ≤ W →
        (∀ X ∈ tangentLieSubmodule (H.map (iotaQℓ n ℓ)), ∀ Y ∈ W, X * Y - Y * X ∈ U) →
        IsOpen (adQuotKer H W U hW_stab hU_stab : Set H))
    (hCartan_open :
      ∀ (H₁ H₂ : Subgroup (Matrix.GeneralLinearGroup (Fin n) ℤ_[ℓ])),
        IsClosed (H₁ : Set (Matrix.GeneralLinearGroup (Fin n) ℤ_[ℓ])) →
        IsClosed (H₂ : Set (Matrix.GeneralLinearGroup (Fin n) ℤ_[ℓ])) →
        tangentLieSubmodule (H₁.map (iotaQℓ n ℓ)) ≤ tangentLieSubmodule (H₂.map (iotaQℓ n ℓ)) →
        IsOpen (((H₂ ⊓ H₁).subgroupOf H₁) : Set H₁)) :
    ((Gamma ⊓ S_padic).subgroupOf S_padic).FiniteIndex := by
  have : CompactSpace S_padic := compactSpace_closed_subgroup_gl_padicInt S_padic hS_closed
  have hLieS_le_Gamma :
      tangentLieSubmodule (S_padic.map (iotaQℓ n ℓ)) ≤
        tangentLieSubmodule (Gamma.map (iotaQℓ n ℓ)) :=
    lieS_le_lieGamma_of_density_and_zeroDiff S_padic Gamma hGamma_closed M_Qℓ
      hGamma_le_M hS_le_M hLieS_perfect hDense hZeroDiff_openKer
  have hOpen : IsOpen (((Gamma ⊓ S_padic).subgroupOf S_padic) : Set S_padic) :=
    hCartan_open S_padic Gamma hS_closed hGamma_closed hLieS_le_Gamma
  exact finiteIndex_of_isOpen_of_compactSpace _ hOpen

/-- **Companion Power-Exponent Exceptional-Prime Theorem (`m • [X, Y]` shortcut):**
Alternative route when a positive exponent `m ≠ 0` kills the quotient adjoint action on `M_Qℓ`
(e.g., obtained by Zariski density of `g ↦ g^m Y g^(-m) - Y` from a finite quotient image of
`Gamma`): differentiates `g^m` along tangent sequences, cancels `(m : ℚ_[ℓ]) ≠ 0` (even if
`ℓ ∣ m`), deduces `Lie(S) ≤ Lie(Gamma)` via perfectness, and concludes
`((Gamma ⊓ S_padic).subgroupOf S_padic).FiniteIndex`. -/
theorem exceptional_prime_semisimple_finiteIndex_of_power_exponent {n ℓ : ℕ} [Fact ℓ.Prime]
    (S_padic Gamma : Subgroup (Matrix.GeneralLinearGroup (Fin n) ℤ_[ℓ]))
    (hS_closed : IsClosed (S_padic : Set (Matrix.GeneralLinearGroup (Fin n) ℤ_[ℓ])))
    (hGamma_closed : IsClosed (Gamma : Set (Matrix.GeneralLinearGroup (Fin n) ℤ_[ℓ])))
    (M_Qℓ : Subgroup (Matrix.GeneralLinearGroup (Fin n) ℚ_[ℓ]))
    (hS_le_M : S_padic.map (iotaQℓ n ℓ) ≤ M_Qℓ)
    (hLieS_perfect :
      Submodule.span ℚ_[ℓ]
        { Z : Matrix (Fin n) (Fin n) ℚ_[ℓ] |
          ∃ X ∈ tangentLieSubmodule (S_padic.map (iotaQℓ n ℓ)),
          ∃ Y ∈ tangentLieSubmodule (S_padic.map (iotaQℓ n ℓ)), Z = X * Y - Y * X } =
        tangentLieSubmodule (S_padic.map (iotaQℓ n ℓ)))
    (m : ℕ) (hm : m ≠ 0)
    (hPowTrivQuot : ∀ g ∈ M_Qℓ, ∀ Y ∈ tangentLieSubmodule M_Qℓ,
      (g ^ m).val * Y * (g ^ m).inv - Y ∈ tangentLieSubmodule (Gamma.map (iotaQℓ n ℓ)))
    (hCartan_open :
      ∀ (H₁ H₂ : Subgroup (Matrix.GeneralLinearGroup (Fin n) ℤ_[ℓ])),
        IsClosed (H₁ : Set (Matrix.GeneralLinearGroup (Fin n) ℤ_[ℓ])) →
        IsClosed (H₂ : Set (Matrix.GeneralLinearGroup (Fin n) ℤ_[ℓ])) →
        tangentLieSubmodule (H₁.map (iotaQℓ n ℓ)) ≤ tangentLieSubmodule (H₂.map (iotaQℓ n ℓ)) →
        IsOpen (((H₂ ⊓ H₁).subgroupOf H₁) : Set H₁)) :
    ((Gamma ⊓ S_padic).subgroupOf S_padic).FiniteIndex := by
  have : CompactSpace S_padic := compactSpace_closed_subgroup_gl_padicInt S_padic hS_closed
  have hLieS_le_M : tangentLieSubmodule (S_padic.map (iotaQℓ n ℓ)) ≤ tangentLieSubmodule M_Qℓ :=
    tangentLieSubmodule_mono hS_le_M
  have hLieS_le_Gamma :
      tangentLieSubmodule (S_padic.map (iotaQℓ n ℓ)) ≤
        tangentLieSubmodule (Gamma.map (iotaQℓ n ℓ)) := by
    rw [← hLieS_perfect, Submodule.span_le]
    rintro Z ⟨X, hX, Y, hY, rfl⟩
    exact lie_commutator_mem_of_power_adjoint M_Qℓ (tangentLieSubmodule (Gamma.map (iotaQℓ n ℓ)))
      m hm Y (fun g hg => hPowTrivQuot g hg Y (hLieS_le_M hY)) X (hLieS_le_M hX)
  have hOpen : IsOpen (((Gamma ⊓ S_padic).subgroupOf S_padic) : Set S_padic) :=
    hCartan_open S_padic Gamma hS_closed hGamma_closed hLieS_le_Gamma
  exact finiteIndex_of_isOpen_of_compactSpace _ hOpen

end ExceptionalSemisimplePart3

/-! #### Part 4: Elementary `ℓ`-adic Matrix-Limit Proof Eliminating Local Chart Hypotheses
(Valid for ALL Primes Including `ℓ = 2`) -/

section ExceptionalElementaryPart4

/-! ##### 4.1 Ultrametric Entrywise Matrix Norm Helpers -/

/-- Entrywise `ℓ`-adic norm bound `∀ i j, ‖A i j‖ ≤ r`. -/
def MatNormLe {n ℓ : ℕ} [Fact ℓ.Prime]
    (A : Matrix (Fin n) (Fin n) ℚ_[ℓ]) (r : ℝ) : Prop :=
  ∀ i j, ‖A i j‖ ≤ r

private lemma padic_norm_sum_le {ι : Type*} {ℓ : ℕ} [Fact ℓ.Prime]
    (s : Finset ι) (f : ι → ℚ_[ℓ]) (r : ℝ) (hr : 0 ≤ r)
    (hf : ∀ i ∈ s, ‖f i‖ ≤ r) :
    ‖∑ i ∈ s, f i‖ ≤ r := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using hr
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha]
    have h1 : ‖f a‖ ≤ r := hf a (Finset.mem_insert_self a s)
    have h2 : ‖∑ i ∈ s, f i‖ ≤ r := ih (fun i hi => hf i (Finset.mem_insert_of_mem hi))
    exact (Padic.nonarchimedean _ _).trans (max_le h1 h2)

private lemma padic_norm_natCast_le_one {ℓ : ℕ} [Fact ℓ.Prime] (k : ℕ) :
    ‖(k : ℚ_[ℓ])‖ ≤ 1 := by
  simpa using (Padic.norm_int_le_one (p := ℓ) (k : ℤ))

private lemma matNormLe_zero {n ℓ : ℕ} [Fact ℓ.Prime] {r : ℝ} (hr : 0 ≤ r) :
    MatNormLe (0 : Matrix (Fin n) (Fin n) ℚ_[ℓ]) r := by
  intro i j; simpa using hr

private lemma matNormLe_mono {n ℓ : ℕ} [Fact ℓ.Prime]
    {A : Matrix (Fin n) (Fin n) ℚ_[ℓ]} {r₁ r₂ : ℝ} (h : MatNormLe A r₁) (hle : r₁ ≤ r₂) :
    MatNormLe A r₂ :=
  fun i j => (h i j).trans hle

private lemma matNormLe_add {n ℓ : ℕ} [Fact ℓ.Prime]
    {A B : Matrix (Fin n) (Fin n) ℚ_[ℓ]} {r : ℝ}
    (hA : MatNormLe A r) (hB : MatNormLe B r) :
    MatNormLe (A + B) r := by
  intro i j
  exact (Padic.nonarchimedean _ _).trans (max_le (hA i j) (hB i j))

private lemma matNormLe_neg {n ℓ : ℕ} [Fact ℓ.Prime]
    {A : Matrix (Fin n) (Fin n) ℚ_[ℓ]} {r : ℝ} (hA : MatNormLe A r) :
    MatNormLe (-A) r := by
  intro i j
  simpa using hA i j

private lemma matNormLe_sub {n ℓ : ℕ} [Fact ℓ.Prime]
    {A B : Matrix (Fin n) (Fin n) ℚ_[ℓ]} {r : ℝ}
    (hA : MatNormLe A r) (hB : MatNormLe B r) :
    MatNormLe (A - B) r := by
  rw [sub_eq_add_neg]
  exact matNormLe_add hA (matNormLe_neg hB)

private lemma matNormLe_smul {n ℓ : ℕ} [Fact ℓ.Prime]
    (c : ℚ_[ℓ]) {A : Matrix (Fin n) (Fin n) ℚ_[ℓ]} {r : ℝ} (hA : MatNormLe A r) :
    MatNormLe (c • A) (‖c‖ * r) := by
  intro i j
  simpa [norm_mul] using mul_le_mul_of_nonneg_left (hA i j) (norm_nonneg c)

private lemma matNormLe_mul {n ℓ : ℕ} [Fact ℓ.Prime]
    {A B : Matrix (Fin n) (Fin n) ℚ_[ℓ]} {r₁ r₂ : ℝ}
    (hA : MatNormLe A r₁) (hB : MatNormLe B r₂) (hr₁ : 0 ≤ r₁) (hr₂ : 0 ≤ r₂) :
    MatNormLe (A * B) (r₁ * r₂) := by
  intro i j
  change ‖∑ k : Fin n, A i k * B k j‖ ≤ r₁ * r₂
  refine padic_norm_sum_le Finset.univ _ (r₁ * r₂) (mul_nonneg hr₁ hr₂) ?_
  intro k _
  rw [norm_mul]
  exact mul_le_mul (hA i k) (hB k j) (norm_nonneg _) hr₁

private lemma matNormLe_pow {n ℓ : ℕ} [Fact ℓ.Prime]
    {A : Matrix (Fin n) (Fin n) ℚ_[ℓ]} {r : ℝ}
    (hA : MatNormLe A r) (hr : 0 ≤ r) :
    ∀ k : ℕ, 1 ≤ k → MatNormLe (A ^ k) (r ^ k) := by
  intro k hk
  induction k with
  | zero => omega
  | succ m ih =>
    cases m with
    | zero => simpa using hA
    | succ m' =>
      rw [pow_succ, pow_succ]
      exact matNormLe_mul (ih (Nat.succ_le_succ (Nat.zero_le _))) hA
        (pow_nonneg hr _) hr

private lemma matNormLe_sum {ι : Type*} {n ℓ : ℕ} [Fact ℓ.Prime]
    (s : Finset ι) (f : ι → Matrix (Fin n) (Fin n) ℚ_[ℓ]) (r : ℝ) (hr : 0 ≤ r)
    (hf : ∀ i ∈ s, MatNormLe (f i) r) :
    MatNormLe (∑ i ∈ s, f i) r := by
  intro a b
  rw [Matrix.sum_apply]
  exact padic_norm_sum_le s (fun i => f i a b) r hr (fun i hi => hf i hi a b)

private lemma matNormLe_iotaQℓ_val {n ℓ : ℕ} [Fact ℓ.Prime]
    (g : Matrix.GeneralLinearGroup (Fin n) ℤ_[ℓ]) :
    MatNormLe (iotaQℓ n ℓ g).val 1 := by
  intro i j
  change ‖(g.val i j : ℚ_[ℓ])‖ ≤ 1
  rw [PadicInt.norm_coe]
  exact PadicInt.norm_le_one _

private lemma matNormLe_iotaQℓ_inv {n ℓ : ℕ} [Fact ℓ.Prime]
    (g : Matrix.GeneralLinearGroup (Fin n) ℤ_[ℓ]) :
    MatNormLe (iotaQℓ n ℓ g).inv 1 := by
  intro i j
  change ‖(g.inv i j : ℚ_[ℓ])‖ ≤ 1
  rw [PadicInt.norm_coe]
  exact PadicInt.norm_le_one _

private lemma prime_cast_gt_one {ℓ : ℕ} [Fact ℓ.Prime] : (1 : ℝ) < (ℓ : ℝ) := by
  exact_mod_cast (Fact.out : ℓ.Prime).one_lt

private lemma prime_cast_pos {ℓ : ℕ} [Fact ℓ.Prime] : (0 : ℝ) < (ℓ : ℝ) :=
  zero_lt_one.trans prime_cast_gt_one

private lemma padic_p_ne_zero {ℓ : ℕ} [Fact ℓ.Prime] : (ℓ : ℚ_[ℓ]) ≠ 0 :=
  Nat.cast_ne_zero.mpr (Fact.out : ℓ.Prime).ne_zero

private lemma tendsto_prime_zpow_neg {ℓ : ℕ} [Fact ℓ.Prime] (c : ℤ) :
    Filter.Tendsto (fun j : ℕ => (ℓ : ℝ) ^ (c - (j : ℤ))) Filter.atTop (nhds 0) := by
  have h1 : (ℓ : ℝ)⁻¹ < 1 := inv_lt_one_of_one_lt₀ prime_cast_gt_one
  have h0 : 0 ≤ (ℓ : ℝ)⁻¹ := inv_nonneg.mpr prime_cast_pos.le
  have hpow : Filter.Tendsto (fun j : ℕ => ((ℓ : ℝ)⁻¹) ^ j) Filter.atTop (nhds 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one h0 h1
  have hmul : Filter.Tendsto (fun j : ℕ => (ℓ : ℝ) ^ c * ((ℓ : ℝ)⁻¹) ^ j)
      Filter.atTop (nhds ((ℓ : ℝ) ^ c * 0)) :=
    tendsto_const_nhds.mul hpow
  rw [mul_zero] at hmul
  refine hmul.congr fun j => ?_
  rw [zpow_sub₀ prime_cast_pos.ne', zpow_natCast, div_eq_mul_inv, inv_pow]

private lemma tendsto_matrix_iff {n : ℕ} {α : Type*} [TopologicalSpace α]
    {X : ℕ → Matrix (Fin n) (Fin n) α} {L : Matrix (Fin n) (Fin n) α} :
    Filter.Tendsto X Filter.atTop (nhds L) ↔
      ∀ i j : Fin n, Filter.Tendsto (fun k => X k i j) Filter.atTop (nhds (L i j)) := by
  constructor
  · intro h i j
    have h1 : Filter.Tendsto (fun k => (X k : Fin n → Fin n → α)) Filter.atTop
        (nhds (L : Fin n → Fin n → α)) := h
    exact (tendsto_pi_nhds.mp ((tendsto_pi_nhds.mp h1) i)) j
  · intro h
    show Filter.Tendsto (fun k => (X k : Fin n → Fin n → α)) Filter.atTop
      (nhds (L : Fin n → Fin n → α))
    exact tendsto_pi_nhds.mpr fun i => tendsto_pi_nhds.mpr fun j => h i j

private lemma tendsto_mat_of_matNormLe {n ℓ : ℕ} [Fact ℓ.Prime]
    {X : ℕ → Matrix (Fin n) (Fin n) ℚ_[ℓ]} {L : Matrix (Fin n) (Fin n) ℚ_[ℓ]}
    {r : ℕ → ℝ} (hr : Filter.Tendsto r Filter.atTop (nhds 0))
    (hbound : ∀ᶠ j in Filter.atTop, MatNormLe (X j - L) (r j)) :
    Filter.Tendsto X Filter.atTop (nhds L) := by
  rw [tendsto_matrix_iff]
  intro i j
  rw [tendsto_iff_norm_sub_tendsto_zero]
  refine squeeze_zero_norm' ?_ hr
  filter_upwards [hbound] with k hk
  simpa using hk i j

private lemma padic_one_add_pow {n ℓ : ℕ} [Fact ℓ.Prime]
    (U : Matrix (Fin n) (Fin n) ℚ_[ℓ]) (m : ℕ) :
    (1 + U) ^ m = ∑ k ∈ Finset.range (m + 1), (Nat.choose m k : ℚ_[ℓ]) • (U ^ k) := by
  have hcomm : Commute U (1 : Matrix (Fin n) (Fin n) ℚ_[ℓ]) := Commute.one_right U
  rw [add_comm, hcomm.add_pow]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [one_pow, mul_one, ← nsmul_eq_mul', ← Nat.cast_smul_eq_nsmul ℚ_[ℓ]]

private lemma sum_range_split_two {M : Type*} [AddCommGroup M]
    (f : ℕ → M) (N : ℕ) (hN : 2 ≤ N) :
    ∑ k ∈ Finset.range (N + 1), f k =
      f 0 + f 1 + ∑ k ∈ (Finset.range (N + 1)).filter (2 ≤ ·), f k := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hN
  let emb : ℕ ↪ ℕ := ⟨fun k => k + 2, fun _ _ h => Nat.add_right_cancel h⟩
  have hfilt : (Finset.range (2 + m + 1)).filter (2 ≤ ·) =
      (Finset.range (m + 1)).map emb := by
    ext k
    simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_map]
    constructor
    · intro ⟨hk1, hk2⟩; exact ⟨k - 2, by omega, by show k - 2 + 2 = k; omega⟩
    · rintro ⟨t, ht, rfl⟩; show t + 2 < 2 + m + 1 ∧ 2 ≤ t + 2; omega
  rw [hfilt, Finset.sum_map]
  have hrew : 2 + m + 1 = m + 1 + 1 + 1 := by omega
  rw [hrew, Finset.sum_range_succ', Finset.sum_range_succ']
  have hsum_eq : ∑ k ∈ Finset.range (m + 1), f (k + 1 + 1) =
      ∑ k ∈ Finset.range (m + 1), f (emb k) :=
    Finset.sum_congr rfl fun _ _ => rfl
  rw [hsum_eq]
  abel

private lemma norm_padic_p_pow_inv {ℓ : ℕ} [Fact ℓ.Prime] (j : ℕ) :
    ‖((ℓ : ℚ_[ℓ]) ^ j)⁻¹‖ = (ℓ : ℝ) ^ (j : ℤ) := by
  rw [norm_inv, Padic.norm_p_pow, ← zpow_neg, neg_neg]

/-! ##### 4.2 Intrinsic `padicLogSubmodule J` (`L(J)`) and Its Exact Linearity -/

/-- Carrier of the intrinsic `ℓ`-adic tangent space `L(J)` for `J ≤ GL_n(ℤ_[ℓ])`: all limits of
`((ℓ : ℚ_[ℓ]) ^ j)⁻¹ • ((iotaQℓ n ℓ (u j)).val - 1)` with `u j ∈ J` for all `j : ℕ`. -/
def padicLogCarrier {n ℓ : ℕ} [Fact ℓ.Prime]
    (J : Subgroup (Matrix.GeneralLinearGroup (Fin n) ℤ_[ℓ])) :
    Set (Matrix (Fin n) (Fin n) ℚ_[ℓ]) :=
  { X | ∃ u : ℕ → Matrix.GeneralLinearGroup (Fin n) ℤ_[ℓ],
    (∀ j, u j ∈ J) ∧
    Filter.Tendsto (fun j : ℕ => ((ℓ : ℚ_[ℓ]) ^ j)⁻¹ • ((iotaQℓ n ℓ (u j)).val - 1))
      Filter.atTop (nhds X) }

private lemma padicLogCarrier_zero {n ℓ : ℕ} [Fact ℓ.Prime]
    (J : Subgroup (Matrix.GeneralLinearGroup (Fin n) ℤ_[ℓ])) :
    (0 : Matrix (Fin n) (Fin n) ℚ_[ℓ]) ∈ padicLogCarrier J := by
  refine ⟨fun _ => 1, fun _ => J.one_mem, ?_⟩
  simp [map_one]

private lemma padicLogCarrier_add {n ℓ : ℕ} [Fact ℓ.Prime]
    (J : Subgroup (Matrix.GeneralLinearGroup (Fin n) ℤ_[ℓ]))
    {X Y : Matrix (Fin n) (Fin n) ℚ_[ℓ]}
    (hX : X ∈ padicLogCarrier J) (hY : Y ∈ padicLogCarrier J) :
    X + Y ∈ padicLogCarrier J := by
  rcases hX with ⟨u, hu, hu_lim⟩
  rcases hY with ⟨v, hv, hv_lim⟩
  refine ⟨fun j => u j * v j, fun j => J.mul_mem (hu j) (hv j), ?_⟩
  have hp_zero : Filter.Tendsto (fun j : ℕ => (ℓ : ℚ_[ℓ]) ^ j) Filter.atTop (nhds 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    have h := tendsto_prime_zpow_neg (ℓ := ℓ) 0
    refine h.congr fun j => ?_
    rw [zero_sub, Padic.norm_p_pow]
  have hsum : Filter.Tendsto
      (fun j : ℕ =>
        ((ℓ : ℚ_[ℓ]) ^ j)⁻¹ • ((iotaQℓ n ℓ (u j)).val - 1) +
        ((ℓ : ℚ_[ℓ]) ^ j)⁻¹ • ((iotaQℓ n ℓ (v j)).val - 1) +
        ((ℓ : ℚ_[ℓ]) ^ j) •
          ((((ℓ : ℚ_[ℓ]) ^ j)⁻¹ • ((iotaQℓ n ℓ (u j)).val - 1)) *
           (((ℓ : ℚ_[ℓ]) ^ j)⁻¹ • ((iotaQℓ n ℓ (v j)).val - 1))))
      Filter.atTop (nhds (X + Y)) := by
    simpa using (hu_lim.add hv_lim).add (hp_zero.smul (hu_lim.mul hv_lim))
  refine hsum.congr fun j => ?_
  have hp_ne : (ℓ : ℚ_[ℓ]) ^ j ≠ 0 := pow_ne_zero j padic_p_ne_zero
  have hmul_val : (iotaQℓ n ℓ (u j * v j)).val = (iotaQℓ n ℓ (u j)).val * (iotaQℓ n ℓ (v j)).val := by
    rw [map_mul, Units.val_mul]
  have halg : (iotaQℓ n ℓ (u j * v j)).val - 1 =
      ((iotaQℓ n ℓ (u j)).val - 1) + ((iotaQℓ n ℓ (v j)).val - 1) +
      ((iotaQℓ n ℓ (u j)).val - 1) * ((iotaQℓ n ℓ (v j)).val - 1) := by
    rw [hmul_val, sub_mul, mul_sub, Matrix.one_mul, Matrix.mul_one]
    abel
  rw [halg, smul_add, smul_add]
  congr 1
  rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, smul_smul,
    mul_inv_cancel₀ hp_ne, one_mul]

private lemma padicLogCarrier_smul_p_inv {n ℓ : ℕ} [Fact ℓ.Prime]
    (J : Subgroup (Matrix.GeneralLinearGroup (Fin n) ℤ_[ℓ]))
    {X : Matrix (Fin n) (Fin n) ℚ_[ℓ]} (hX : X ∈ padicLogCarrier J) :
    (ℓ : ℚ_[ℓ])⁻¹ • X ∈ padicLogCarrier J := by
  rcases hX with ⟨u, hu, hu_lim⟩
  refine ⟨fun j => match j with | 0 => 1 | k + 1 => u k,
    fun j => by cases j with | zero => exact J.one_mem | succ k => exact hu k, ?_⟩
  rw [← Filter.tendsto_add_atTop_iff_nat 1]
  have hlim : Filter.Tendsto
      (fun j : ℕ => (ℓ : ℚ_[ℓ])⁻¹ • (((ℓ : ℚ_[ℓ]) ^ j)⁻¹ • ((iotaQℓ n ℓ (u j)).val - 1)))
      Filter.atTop (nhds ((ℓ : ℚ_[ℓ])⁻¹ • X)) :=
    tendsto_const_nhds.smul hu_lim
  refine hlim.congr fun j => ?_
  change (ℓ : ℚ_[ℓ])⁻¹ • (((ℓ : ℚ_[ℓ]) ^ j)⁻¹ • ((iotaQℓ n ℓ (u j)).val - 1)) =
    ((ℓ : ℚ_[ℓ]) ^ (j + 1))⁻¹ • ((iotaQℓ n ℓ (u j)).val - 1)
  rw [smul_smul, pow_succ, mul_inv, mul_comm]

private lemma padicLogCarrier_smul_padicInt_clean {n ℓ : ℕ} [Fact ℓ.Prime]
    (J : Subgroup (Matrix.GeneralLinearGroup (Fin n) ℤ_[ℓ]))
    (a : ℤ_[ℓ]) {X : Matrix (Fin n) (Fin n) ℚ_[ℓ]} (hX : X ∈ padicLogCarrier J) :
    (a : ℚ_[ℓ]) • X ∈ padicLogCarrier J := by
  by_cases hn : n = 0
  · subst hn
    refine ⟨fun _ => 1, fun _ => J.one_mem, ?_⟩
    have heq : (a : ℚ_[ℓ]) • X = 0 := by ext i; exact i.elim0
    rw [heq]; simp [map_one]
  have : Nonempty (Fin n) := ⟨⟨0, Nat.pos_of_ne_zero hn⟩⟩
  rcases hX with ⟨u, hu, hu_lim⟩
  have hbounded : ∃ c : ℕ, ∀ j : ℕ,
      MatNormLe (((ℓ : ℚ_[ℓ]) ^ j)⁻¹ • ((iotaQℓ n ℓ (u j)).val - 1)) ((ℓ : ℝ) ^ (c : ℤ)) := by
    have hev : ∀ᶠ j in Filter.atTop,
        MatNormLe (((ℓ : ℚ_[ℓ]) ^ j)⁻¹ • ((iotaQℓ n ℓ (u j)).val - 1) - X) 1 := by
      have hball : ∀ i k, ∀ᶠ j in Filter.atTop,
          ‖((((ℓ : ℚ_[ℓ]) ^ j)⁻¹ • ((iotaQℓ n ℓ (u j)).val - 1) - X) i k)‖ < 1 := by
        intro i k
        have hcomp := (tendsto_matrix_iff.mp hu_lim) i k
        rw [tendsto_iff_norm_sub_tendsto_zero] at hcomp
        exact hcomp.eventually (gt_mem_nhds zero_lt_one)
      have hall : ∀ᶠ j in Filter.atTop, ∀ p : Fin n × Fin n,
          ‖((((ℓ : ℚ_[ℓ]) ^ j)⁻¹ • ((iotaQℓ n ℓ (u j)).val - 1) - X) p.1 p.2)‖ < 1 :=
        Filter.eventually_all.mpr fun p => hball p.1 p.2
      filter_upwards [hall] with j hj i k
      exact (hj (i, k)).le
    rw [Filter.eventually_atTop] at hev
    rcases hev with ⟨N, hN⟩
    let i0 : Fin n := Classical.arbitrary (Fin n)
    let B_X : ℝ := Finset.univ.sup' ⟨(i0, i0), Finset.mem_univ _⟩
      (fun p : Fin n × Fin n => ‖X p.1 p.2‖)
    let B_init : ℝ := (Finset.range (N + 1)).sup' ⟨0, Finset.mem_range.mpr (Nat.zero_lt_succ N)⟩
      (fun j => Finset.univ.sup' ⟨(i0, i0), Finset.mem_univ _⟩
        (fun p : Fin n × Fin n =>
          ‖((((ℓ : ℚ_[ℓ]) ^ j)⁻¹ • ((iotaQℓ n ℓ (u j)).val - 1)) p.1 p.2)‖))
    let R : ℝ := max 1 (max B_X B_init)
    rcases exists_nat_gt R with ⟨M, hM⟩
    have hpow_ge : R ≤ (ℓ : ℝ) ^ (M : ℤ) := by
      have h1 : (M : ℝ) ≤ (ℓ : ℝ) ^ M := by
        have h2 : M ≤ 2 ^ M := Nat.le_of_lt Nat.lt_two_pow_self
        have h3 : 2 ^ M ≤ ℓ ^ M := Nat.pow_le_pow_left (Fact.out : ℓ.Prime).two_le M
        exact_mod_cast h2.trans h3
      rw [zpow_natCast]
      exact hM.le.trans h1
    refine ⟨M, fun j i k => ?_⟩
    by_cases hj : N ≤ j
    · have hsub := hN j hj i k
      have hXik : ‖X i k‖ ≤ B_X :=
        Finset.le_sup' (f := fun p : Fin n × Fin n => ‖X p.1 p.2‖) (Finset.mem_univ (i, k))
      have hrew : ((((ℓ : ℚ_[ℓ]) ^ j)⁻¹ • ((iotaQℓ n ℓ (u j)).val - 1)) i k) =
          ((((ℓ : ℚ_[ℓ]) ^ j)⁻¹ • ((iotaQℓ n ℓ (u j)).val - 1) - X) i k) + X i k := by
        simp only [Matrix.sub_apply]; ring
      rw [hrew]
      exact (Padic.nonarchimedean _ _).trans
        (max_le (hsub.trans ((le_max_left _ _).trans hpow_ge))
          (hXik.trans ((le_max_left _ _).trans ((le_max_right _ _).trans hpow_ge))))
    · have hjlt : j < N + 1 := Nat.lt_succ_of_lt (Nat.lt_of_not_ge hj)
      have hle1 : ‖((((ℓ : ℚ_[ℓ]) ^ j)⁻¹ • ((iotaQℓ n ℓ (u j)).val - 1)) i k)‖ ≤ B_init := by
        have hinner : ‖((((ℓ : ℚ_[ℓ]) ^ j)⁻¹ • ((iotaQℓ n ℓ (u j)).val - 1)) i k)‖ ≤
            Finset.univ.sup' ⟨(i0, i0), Finset.mem_univ _⟩
              (fun p : Fin n × Fin n =>
                ‖((((ℓ : ℚ_[ℓ]) ^ j)⁻¹ • ((iotaQℓ n ℓ (u j)).val - 1)) p.1 p.2)‖) :=
          Finset.le_sup'
            (f := fun p : Fin n × Fin n =>
              ‖((((ℓ : ℚ_[ℓ]) ^ j)⁻¹ • ((iotaQℓ n ℓ (u j)).val - 1)) p.1 p.2)‖)
            (Finset.mem_univ (i, k))
        exact hinner.trans (Finset.le_sup'
          (f := fun j => Finset.univ.sup' ⟨(i0, i0), Finset.mem_univ _⟩
            (fun p : Fin n × Fin n =>
              ‖((((ℓ : ℚ_[ℓ]) ^ j)⁻¹ • ((iotaQℓ n ℓ (u j)).val - 1)) p.1 p.2)‖))
          (Finset.mem_range.mpr hjlt))
      exact hle1.trans ((le_max_right _ _).trans ((le_max_right _ _).trans hpow_ge))
  rcases hbounded with ⟨c, hc⟩
  let aSeq : ℕ → ℕ := fun j => PadicInt.appr a j
  have ha_lim : Filter.Tendsto (fun j : ℕ => (aSeq j : ℚ_[ℓ])) Filter.atTop (nhds (a : ℚ_[ℓ])) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    refine squeeze_zero (fun _ => norm_nonneg _) ?_ (tendsto_prime_zpow_neg (ℓ := ℓ) 0)
    intro j
    have hspec := PadicInt.appr_spec j a
    rw [Ideal.mem_span_singleton] at hspec
    rcases hspec with ⟨r, hr⟩
    have hcoe : (a : ℚ_[ℓ]) - (aSeq j : ℚ_[ℓ]) = (ℓ : ℚ_[ℓ]) ^ j * (r : ℚ_[ℓ]) := by
      have h := congrArg ((↑) : ℤ_[ℓ] → ℚ_[ℓ]) hr
      simpa [aSeq] using h
    rw [norm_sub_rev, hcoe, norm_mul, Padic.norm_p_pow, PadicInt.norm_coe, zero_sub]
    have hle := mul_le_mul_of_nonneg_left (PadicInt.norm_le_one r)
      (zpow_nonneg (prime_cast_pos (ℓ := ℓ)).le (-(j : ℤ)))
    rwa [mul_one] at hle
  refine ⟨fun j => (u j) ^ (aSeq j), fun j => J.pow_mem (hu j) (aSeq j), ?_⟩
  -- Split into `(aSeq j : ℚ_[ℓ]) • X_j + err_j` where `err_j → 0` uniformly in `aSeq j`
  have hmain : Filter.Tendsto
      (fun j : ℕ => (aSeq j : ℚ_[ℓ]) • (((ℓ : ℚ_[ℓ]) ^ j)⁻¹ • ((iotaQℓ n ℓ (u j)).val - 1)))
      Filter.atTop (nhds ((a : ℚ_[ℓ]) • X)) :=
    ha_lim.smul hu_lim
  have herr : Filter.Tendsto
      (fun j : ℕ =>
        ((ℓ : ℚ_[ℓ]) ^ j)⁻¹ • ((iotaQℓ n ℓ ((u j) ^ (aSeq j))).val - 1) -
        (aSeq j : ℚ_[ℓ]) • (((ℓ : ℚ_[ℓ]) ^ j)⁻¹ • ((iotaQℓ n ℓ (u j)).val - 1)))
      Filter.atTop (nhds 0) := by
    refine tendsto_mat_of_matNormLe (tendsto_prime_zpow_neg (ℓ := ℓ) (2 * (c : ℤ))) ?_
    rw [Filter.eventually_atTop]
    refine ⟨c, fun j hj => ?_⟩
    rw [sub_zero]
    set U : Matrix (Fin n) (Fin n) ℚ_[ℓ] := (iotaQℓ n ℓ (u j)).val - 1
    have hU_norm : MatNormLe U ((ℓ : ℝ) ^ ((c : ℤ) - (j : ℤ))) := by
      have hrew : U = ((ℓ : ℚ_[ℓ]) ^ j) • (((ℓ : ℚ_[ℓ]) ^ j)⁻¹ • U) := by
        rw [smul_smul, mul_inv_cancel₀ (pow_ne_zero j padic_p_ne_zero), one_smul]
      rw [hrew]
      have h1 := matNormLe_smul ((ℓ : ℚ_[ℓ]) ^ j) (hc j)
      rw [Padic.norm_p_pow, ← zpow_add₀ prime_cast_pos.ne'] at h1
      refine matNormLe_mono h1 (le_of_eq ?_)
      congr 1; ring
    have hpow_val : (iotaQℓ n ℓ ((u j) ^ (aSeq j))).val = (1 + U) ^ (aSeq j) := by
      rw [map_pow, Units.val_pow_eq_pow_val]
      simp [U]
    have hdiff_eq :
        ((ℓ : ℚ_[ℓ]) ^ j)⁻¹ • ((iotaQℓ n ℓ ((u j) ^ (aSeq j))).val - 1) -
        (aSeq j : ℚ_[ℓ]) • (((ℓ : ℚ_[ℓ]) ^ j)⁻¹ • U) =
        ∑ k ∈ (Finset.range (aSeq j + 1)).filter (2 ≤ ·),
          (((ℓ : ℚ_[ℓ]) ^ j)⁻¹ * (Nat.choose (aSeq j) k : ℚ_[ℓ])) • (U ^ k) := by
      rw [hpow_val, padic_one_add_pow]
      by_cases ha2 : 2 ≤ aSeq j
      · rw [sum_range_split_two _ (aSeq j) ha2]
        simp only [Nat.choose_zero_right, Nat.cast_one, pow_zero, one_smul,
          Nat.choose_one_right, pow_one]
        rw [add_assoc, add_sub_cancel_left, smul_add, smul_comm ((ℓ : ℚ_[ℓ]) ^ j)⁻¹,
          add_sub_cancel_left, Finset.smul_sum]
        refine Finset.sum_congr rfl fun k _ => ?_
        rw [smul_smul]
      · have hemp : (Finset.range (aSeq j + 1)).filter (2 ≤ ·) = ∅ := by
          rw [Finset.filter_eq_empty_iff]
          intro k hk; rw [Finset.mem_range] at hk; omega
        rw [hemp, Finset.sum_empty]
        have ha01 : aSeq j = 0 ∨ aSeq j = 1 := by omega
        rcases ha01 with h0 | h1
        · rw [h0]; simp
        · rw [h1]; simp [Finset.sum_range_succ]
    rw [hdiff_eq]
    refine matNormLe_sum _ _ ((ℓ : ℝ) ^ (2 * (c : ℤ) - (j : ℤ)))
      (zpow_nonneg prime_cast_pos.le _) ?_
    intro k hk
    have hk2 : 2 ≤ k := (Finset.mem_filter.mp hk).2
    have hUk : MatNormLe (U ^ k) (((ℓ : ℝ) ^ ((c : ℤ) - (j : ℤ))) ^ k) :=
      matNormLe_pow hU_norm (zpow_nonneg prime_cast_pos.le _) k (by omega)
    have hterm := matNormLe_smul (((ℓ : ℚ_[ℓ]) ^ j)⁻¹ * (Nat.choose (aSeq j) k : ℚ_[ℓ])) hUk
    refine matNormLe_mono hterm ?_
    have hcoeff : ‖((ℓ : ℚ_[ℓ]) ^ j)⁻¹ * (Nat.choose (aSeq j) k : ℚ_[ℓ])‖ ≤ (ℓ : ℝ) ^ (j : ℤ) := by
      rw [norm_mul, norm_padic_p_pow_inv]
      have hle := mul_le_mul_of_nonneg_left (padic_norm_natCast_le_one (ℓ := ℓ) (Nat.choose (aSeq j) k))
        (zpow_nonneg (prime_cast_pos (ℓ := ℓ)).le (j : ℤ))
      rwa [mul_one] at hle
    have h1 : ‖((ℓ : ℚ_[ℓ]) ^ j)⁻¹ * (Nat.choose (aSeq j) k : ℚ_[ℓ])‖ *
        ((ℓ : ℝ) ^ ((c : ℤ) - (j : ℤ))) ^ k ≤
        (ℓ : ℝ) ^ (j : ℤ) * (ℓ : ℝ) ^ (((c : ℤ) - (j : ℤ)) * (k : ℤ)) := by
      rw [← zpow_natCast ((ℓ : ℝ) ^ _), ← zpow_mul]
      exact mul_le_mul_of_nonneg_right hcoeff (zpow_nonneg prime_cast_pos.le _)
    refine h1.trans ?_
    rw [← zpow_add₀ prime_cast_pos.ne']
    refine zpow_le_zpow_right₀ prime_cast_gt_one.le ?_
    have hcj : (c : ℤ) - (j : ℤ) ≤ 0 := by omega
    have hk2' : (2 : ℤ) ≤ (k : ℤ) := by omega
    nlinarith
  have hcomb := hmain.add herr
  rw [add_zero] at hcomb
  refine hcomb.congr fun j => ?_
  abel

/-- **Intrinsic `ℓ`-adic Lie submodule `L(J)` (`padicLogSubmodule J`):**
For any subgroup `J ≤ GL_n(ℤ_[ℓ])`, the set of limits `((ℓ : ℚ_[ℓ]) ^ j)⁻¹ • ((iotaQℓ (u j)).val - 1)`
(`u j ∈ J`) is a `ℚ_[ℓ]`-submodule of `Mat_n(ℚ_[ℓ])` (proved directly from products, index shifts,
and uniform binomial `ℤ_[ℓ]`-scaling — zero external Lie-group assumptions!). -/
noncomputable def padicLogSubmodule {n ℓ : ℕ} [Fact ℓ.Prime]
    (J : Subgroup (Matrix.GeneralLinearGroup (Fin n) ℤ_[ℓ])) :
    Submodule ℚ_[ℓ] (Matrix (Fin n) (Fin n) ℚ_[ℓ]) where
  carrier := padicLogCarrier J
  zero_mem' := by exact padicLogCarrier_zero J
  add_mem' := by intro _ _ h1 h2; exact padicLogCarrier_add J h1 h2
  smul_mem' := by
    intro q X hX
    by_cases hq : q = 0
    · subst hq; simpa using padicLogCarrier_zero J
    rcases exists_nat_gt ‖q‖ with ⟨k, hk⟩
    have hpow_ge : ‖q‖ ≤ (ℓ : ℝ) ^ (k : ℤ) := by
      have h1 : (k : ℝ) ≤ (ℓ : ℝ) ^ k := by
        have h2 : k ≤ 2 ^ k := Nat.le_of_lt Nat.lt_two_pow_self
        have h3 : 2 ^ k ≤ ℓ ^ k := Nat.pow_le_pow_left (Fact.out : ℓ.Prime).two_le k
        exact_mod_cast h2.trans h3
      rw [zpow_natCast]
      exact hk.le.trans h1
    have hscaled_le : ‖(ℓ : ℚ_[ℓ]) ^ k * q‖ ≤ 1 := by
      rw [norm_mul, Padic.norm_p_pow]
      have hpos : 0 ≤ (ℓ : ℝ) ^ (-(k : ℤ)) := zpow_nonneg prime_cast_pos.le _
      have hmul := mul_le_mul_of_nonneg_left hpow_ge hpos
      rw [← zpow_add₀ prime_cast_pos.ne', neg_add_cancel, zpow_zero] at hmul
      exact hmul
    let a : ℤ_[ℓ] := ⟨(ℓ : ℚ_[ℓ]) ^ k * q, hscaled_le⟩
    have ha_mem : (a : ℚ_[ℓ]) • X ∈ padicLogCarrier J :=
      padicLogCarrier_smul_padicInt_clean J a hX
    have hshift : ∀ m : ℕ, ∀ Y ∈ padicLogCarrier J,
        ((ℓ : ℚ_[ℓ])⁻¹ ^ m) • Y ∈ padicLogCarrier J := by
      intro m
      induction m with
      | zero => intro Y hY; simpa using hY
      | succ m ih =>
        intro Y hY
        rw [pow_succ', mul_smul]
        exact padicLogCarrier_smul_p_inv J (ih Y hY)
    have hfinal := hshift k ((a : ℚ_[ℓ]) • X) ha_mem
    have hq_eq : ((ℓ : ℚ_[ℓ])⁻¹ ^ k) * (a : ℚ_[ℓ]) = q := by
      change ((ℓ : ℚ_[ℓ])⁻¹ ^ k) * ((ℓ : ℚ_[ℓ]) ^ k * q) = q
      rw [← mul_assoc, ← mul_pow, inv_mul_cancel₀ padic_p_ne_zero, one_pow, one_mul]
    rwa [smul_smul, hq_eq] at hfinal

/-- Exact carrier characterization of `padicLogSubmodule J`. -/
theorem mem_padicLogSubmodule_iff {n ℓ : ℕ} [Fact ℓ.Prime]
    (J : Subgroup (Matrix.GeneralLinearGroup (Fin n) ℤ_[ℓ]))
    (X : Matrix (Fin n) (Fin n) ℚ_[ℓ]) :
    X ∈ padicLogSubmodule J ↔ X ∈ padicLogCarrier J := Iff.rfl

/-- Monotonicity of `padicLogSubmodule`: `J₁ ≤ J₂ → L(J₁) ≤ L(J₂)`. -/
theorem padicLogSubmodule_mono {n ℓ : ℕ} [Fact ℓ.Prime]
    {J₁ J₂ : Subgroup (Matrix.GeneralLinearGroup (Fin n) ℤ_[ℓ])} (hle : J₁ ≤ J₂) :
    padicLogSubmodule J₁ ≤ padicLogSubmodule J₂ := by
  rintro X ⟨u, hu, hlim⟩
  exact ⟨u, fun j => hle (hu j), hlim⟩

/-- Conjugation by any element normalizing `J` preserves `padicLogSubmodule J`. -/
theorem conj_mem_padicLogSubmodule {n ℓ : ℕ} [Fact ℓ.Prime]
    (J : Subgroup (Matrix.GeneralLinearGroup (Fin n) ℤ_[ℓ]))
    {g : Matrix.GeneralLinearGroup (Fin n) ℤ_[ℓ]}
    (hnorm : ∀ x ∈ J, g * x * g⁻¹ ∈ J)
    {Y : Matrix (Fin n) (Fin n) ℚ_[ℓ]} (hY : Y ∈ padicLogSubmodule J) :
    (iotaQℓ n ℓ g).val * Y * (iotaQℓ n ℓ g).inv ∈ padicLogSubmodule J := by
  rcases hY with ⟨u, hu, hu_lim⟩
  refine ⟨fun j => g * u j * g⁻¹, fun j => hnorm (u j) (hu j), ?_⟩
  have hconj_lim : Filter.Tendsto
      (fun j : ℕ =>
        (iotaQℓ n ℓ g).val * (((ℓ : ℚ_[ℓ]) ^ j)⁻¹ • ((iotaQℓ n ℓ (u j)).val - 1)) *
          (iotaQℓ n ℓ g).inv)
      Filter.atTop (nhds ((iotaQℓ n ℓ g).val * Y * (iotaQℓ n ℓ g).inv)) :=
    ((tendsto_const_nhds (x := (iotaQℓ n ℓ g).val)).mul hu_lim).mul tendsto_const_nhds
  refine hconj_lim.congr fun j => ?_
  have hval : (iotaQℓ n ℓ (g * u j * g⁻¹)).val =
      (iotaQℓ n ℓ g).val * (iotaQℓ n ℓ (u j)).val * (iotaQℓ n ℓ g).inv := by
    rw [map_mul, map_mul, map_inv, Units.val_mul, Units.val_mul]
    rfl
  calc (iotaQℓ n ℓ g).val * (((ℓ : ℚ_[ℓ]) ^ j)⁻¹ • ((iotaQℓ n ℓ (u j)).val - 1)) *
        (iotaQℓ n ℓ g).inv
      = ((ℓ : ℚ_[ℓ]) ^ j)⁻¹ • ((iotaQℓ n ℓ g).val * ((iotaQℓ n ℓ (u j)).val - 1) *
          (iotaQℓ n ℓ g).inv) := by rw [Matrix.mul_smul, Matrix.smul_mul]
    _ = ((ℓ : ℚ_[ℓ]) ^ j)⁻¹ • ((iotaQℓ n ℓ g).val * (iotaQℓ n ℓ (u j)).val *
          (iotaQℓ n ℓ g).inv - 1) := by
        rw [mul_sub, Matrix.mul_one, sub_mul, (iotaQℓ n ℓ g).val_inv]
    _ = ((ℓ : ℚ_[ℓ]) ^ j)⁻¹ • ((iotaQℓ n ℓ (g * u j * g⁻¹)).val - 1) := by rw [hval]

/-- Every element of `padicLogSubmodule J` is a tangent vector of `J.map (iotaQℓ n ℓ)`. -/
private lemma isTangentTo_of_mem_padicLogSubmodule {n ℓ : ℕ} [Fact ℓ.Prime]
    {J : Subgroup (Matrix.GeneralLinearGroup (Fin n) ℤ_[ℓ])}
    {X : Matrix (Fin n) (Fin n) ℚ_[ℓ]} (hX : X ∈ padicLogSubmodule J) :
    IsTangentTo (J.map (iotaQℓ n ℓ)) X := by
  rcases hX with ⟨u, hu, hu_lim⟩
  refine ⟨fun j => (ℓ : ℚ_[ℓ]) ^ j, fun j => iotaQℓ n ℓ (u j),
    fun j => pow_ne_zero j padic_p_ne_zero, ?_, fun j => ⟨u j, hu j, rfl⟩, hu_lim⟩
  rw [tendsto_zero_iff_norm_tendsto_zero]
  refine (tendsto_prime_zpow_neg (ℓ := ℓ) 0).congr fun j => ?_
  rw [zero_sub, Padic.norm_p_pow]

/-- Depth-2 principal congruence subgroup `Γ₂ = { g ∈ Gamma | g ≡ 1 mod ℓ² }`. -/
def congrSubgroup2 {n ℓ : ℕ} [Fact ℓ.Prime]
    (Gamma : Subgroup (Matrix.GeneralLinearGroup (Fin n) ℤ_[ℓ])) :
    Subgroup (Matrix.GeneralLinearGroup (Fin n) ℤ_[ℓ]) where
  carrier := { g | g ∈ Gamma ∧ MatNormLe ((iotaQℓ n ℓ g).val - 1) ((ℓ : ℝ) ^ (-(2 : ℤ))) }
  one_mem' := ⟨Gamma.one_mem, by
    rw [map_one, Units.val_one, sub_self]
    exact matNormLe_zero (zpow_nonneg prime_cast_pos.le _)⟩
  mul_mem' := by
    rintro g₁ g₂ ⟨hg₁, h₁⟩ ⟨hg₂, h₂⟩
    refine ⟨Gamma.mul_mem hg₁ hg₂, ?_⟩
    have halg : (iotaQℓ n ℓ (g₁ * g₂)).val - 1 =
        ((iotaQℓ n ℓ g₁).val - 1) + ((iotaQℓ n ℓ g₂).val - 1) +
        ((iotaQℓ n ℓ g₁).val - 1) * ((iotaQℓ n ℓ g₂).val - 1) := by
      rw [map_mul, Units.val_mul, sub_mul, mul_sub, Matrix.one_mul, Matrix.mul_one]
      abel
    rw [halg]
    have hprod := matNormLe_mul h₁ h₂ (zpow_nonneg prime_cast_pos.le _)
      (zpow_nonneg prime_cast_pos.le _)
    have hprod' : MatNormLe (((iotaQℓ n ℓ g₁).val - 1) * ((iotaQℓ n ℓ g₂).val - 1))
        ((ℓ : ℝ) ^ (-(2 : ℤ))) := by
      refine matNormLe_mono hprod ?_
      rw [← zpow_add₀ prime_cast_pos.ne']
      exact zpow_le_zpow_right₀ prime_cast_gt_one.le (by omega)
    exact matNormLe_add (matNormLe_add h₁ h₂) hprod'
  inv_mem' := by
    rintro g ⟨hg, hnorm⟩
    refine ⟨Gamma.inv_mem hg, ?_⟩
    have hinv_alg : (iotaQℓ n ℓ g⁻¹).val - 1 = -(((iotaQℓ n ℓ g).val - 1) * (iotaQℓ n ℓ g).inv) := by
      have h1 : (iotaQℓ n ℓ g⁻¹).val = (iotaQℓ n ℓ g).inv := by rw [map_inv]; rfl
      rw [h1, sub_mul, (iotaQℓ n ℓ g).val_inv, Matrix.one_mul, neg_sub]
    rw [hinv_alg]
    have hmul := matNormLe_mul hnorm (matNormLe_iotaQℓ_inv g)
      (zpow_nonneg prime_cast_pos.le _) zero_le_one
    rw [mul_one] at hmul
    exact matNormLe_neg hmul

/-! ##### 4.3 Convergence of `X_j = (g^(ℓ^j) - 1) / ℓ^j` for `g ≡ 1 mod ℓ^d` (`d ≥ 2`, All Primes Including `ℓ = 2`) -/

/-- **Elementary `ℓ`-Power Logarithm Limit (Works for ALL Primes Including `ℓ = 2`):**
For any `d ≥ 2` and `g ∈ GL_n(ℤ_[ℓ])` with `g ≡ 1 mod ℓ^d`, the sequence
`X_j = ((ℓ : ℚ_[ℓ]) ^ j)⁻¹ • ((iotaQℓ (g ^ (ℓ ^ j))).val - 1)` converges to a matrix
`X ∈ Mat_n(ℚ_[ℓ])` satisfying `X ≡ g - 1 mod ℓ^(d + 1)`. -/
theorem exists_padicLogLimit {n ℓ : ℕ} [Fact ℓ.Prime]
    (d : ℕ) (hd : 2 ≤ d)
    (g : Matrix.GeneralLinearGroup (Fin n) ℤ_[ℓ])
    (hg : MatNormLe ((iotaQℓ n ℓ g).val - 1) ((ℓ : ℝ) ^ (-(d : ℤ)))) :
    ∃ X : Matrix (Fin n) (Fin n) ℚ_[ℓ],
      Filter.Tendsto
        (fun j : ℕ => ((ℓ : ℚ_[ℓ]) ^ j)⁻¹ • ((iotaQℓ n ℓ (g ^ (ℓ ^ j))).val - 1))
        Filter.atTop (nhds X) ∧
      MatNormLe (X - ((iotaQℓ n ℓ g).val - 1)) ((ℓ : ℝ) ^ (-((d + 1 : ℕ) : ℤ))) := by
  let XSeq : ℕ → Matrix (Fin n) (Fin n) ℚ_[ℓ] :=
    fun j => ((ℓ : ℚ_[ℓ]) ^ j)⁻¹ • ((iotaQℓ n ℓ (g ^ (ℓ ^ j))).val - 1)
  have hstep : ∀ j : ℕ,
      MatNormLe (XSeq j) ((ℓ : ℝ) ^ (-(d : ℤ))) ∧
      MatNormLe (XSeq (j + 1) - XSeq j) ((ℓ : ℝ) ^ (-((j + d + 1 : ℕ) : ℤ))) := by
    have hmain : ∀ j : ℕ, MatNormLe (XSeq j) ((ℓ : ℝ) ^ (-(d : ℤ))) →
        MatNormLe (XSeq (j + 1) - XSeq j) ((ℓ : ℝ) ^ (-((j + d + 1 : ℕ) : ℤ))) := by
      intro j hj
      set U : Matrix (Fin n) (Fin n) ℚ_[ℓ] := (iotaQℓ n ℓ (g ^ (ℓ ^ j))).val - 1
      have hU_norm : MatNormLe U ((ℓ : ℝ) ^ (-((j + d : ℕ) : ℤ))) := by
        have hrew : U = ((ℓ : ℚ_[ℓ]) ^ j) • XSeq j := by
          simp only [XSeq, U]
          rw [smul_smul, mul_inv_cancel₀ (pow_ne_zero j padic_p_ne_zero), one_smul]
        rw [hrew]
        have h1 := matNormLe_smul ((ℓ : ℚ_[ℓ]) ^ j) hj
        rw [Padic.norm_p_pow, ← zpow_add₀ prime_cast_pos.ne'] at h1
        refine matNormLe_mono h1 ?_
        apply le_of_eq; congr 1; omega
      have hnext_val : (iotaQℓ n ℓ (g ^ (ℓ ^ (j + 1)))).val = (1 + U) ^ ℓ := by
        rw [pow_succ, pow_mul, map_pow, Units.val_pow_eq_pow_val]
        simp [U]
      have hdiff_eq : XSeq (j + 1) - XSeq j =
          ∑ k ∈ (Finset.range (ℓ + 1)).filter (2 ≤ ·),
            (((ℓ : ℚ_[ℓ]) ^ (j + 1))⁻¹ * (Nat.choose ℓ k : ℚ_[ℓ])) • (U ^ k) := by
        have hp2 : 2 ≤ ℓ := (Fact.out : ℓ.Prime).two_le
        simp only [XSeq]
        rw [hnext_val, padic_one_add_pow, sum_range_split_two _ ℓ hp2]
        simp only [Nat.choose_zero_right, Nat.cast_one, pow_zero, one_smul,
          Nat.choose_one_right, pow_one]
        rw [add_assoc, add_sub_cancel_left, smul_add, smul_smul]
        have hlin : ((ℓ : ℚ_[ℓ]) ^ (j + 1))⁻¹ * (ℓ : ℚ_[ℓ]) = ((ℓ : ℚ_[ℓ]) ^ j)⁻¹ := by
          rw [pow_succ, mul_inv, mul_assoc, inv_mul_cancel₀ padic_p_ne_zero, mul_one]
        rw [hlin, add_sub_cancel_left, Finset.smul_sum]
        refine Finset.sum_congr rfl fun k _ => ?_
        rw [smul_smul]
      rw [hdiff_eq]
      refine matNormLe_sum _ _ ((ℓ : ℝ) ^ (-((j + d + 1 : ℕ) : ℤ)))
        (zpow_nonneg prime_cast_pos.le _) ?_
      intro k hk
      have hk2 : 2 ≤ k := (Finset.mem_filter.mp hk).2
      have hUk := matNormLe_pow hU_norm (zpow_nonneg prime_cast_pos.le _) k (by omega)
      have hterm := matNormLe_smul (((ℓ : ℚ_[ℓ]) ^ (j + 1))⁻¹ * (Nat.choose ℓ k : ℚ_[ℓ])) hUk
      refine matNormLe_mono hterm ?_
      have hcoeff : ‖((ℓ : ℚ_[ℓ]) ^ (j + 1))⁻¹ * (Nat.choose ℓ k : ℚ_[ℓ])‖ ≤
          (ℓ : ℝ) ^ ((j + 1 : ℕ) : ℤ) := by
        rw [norm_mul, norm_padic_p_pow_inv]
        simpa using mul_le_mul_of_nonneg_left (padic_norm_natCast_le_one (ℓ := ℓ) _)
          (zpow_nonneg prime_cast_pos.le _)
      have h1 : ‖((ℓ : ℚ_[ℓ]) ^ (j + 1))⁻¹ * (Nat.choose ℓ k : ℚ_[ℓ])‖ *
          ((ℓ : ℝ) ^ (-((j + d : ℕ) : ℤ))) ^ k ≤
          (ℓ : ℝ) ^ ((j + 1 : ℕ) : ℤ) * (ℓ : ℝ) ^ ((-((j + d : ℕ) : ℤ)) * (k : ℤ)) := by
        rw [← zpow_natCast ((ℓ : ℝ) ^ _), ← zpow_mul]
        exact mul_le_mul_of_nonneg_right hcoeff (zpow_nonneg prime_cast_pos.le _)
      refine h1.trans ?_
      rw [← zpow_add₀ prime_cast_pos.ne']
      refine zpow_le_zpow_right₀ prime_cast_gt_one.le ?_
      have hk2' : (2 : ℤ) ≤ (k : ℤ) := by omega
      have hd' : (2 : ℤ) ≤ (d : ℤ) := by omega
      push_cast
      nlinarith
    have hind : ∀ j : ℕ, MatNormLe (XSeq j) ((ℓ : ℝ) ^ (-(d : ℤ))) := by
      intro j
      induction j with
      | zero => simpa [XSeq] using hg
      | succ j ih =>
        have hdiff := hmain j ih
        have hdiff' : MatNormLe (XSeq (j + 1) - XSeq j) ((ℓ : ℝ) ^ (-(d : ℤ))) :=
          matNormLe_mono hdiff (zpow_le_zpow_right₀ prime_cast_gt_one.le (by omega))
        have hrew : XSeq (j + 1) = XSeq j + (XSeq (j + 1) - XSeq j) := by abel
        rw [hrew]
        exact matNormLe_add ih hdiff'
    exact fun j => ⟨hind j, hmain j (hind j)⟩
  -- Ultrametric telescoping: for `j ≤ k`, `MatNormLe (XSeq k - XSeq j) (ℓ^(-(j + d + 1)))`
  have hdiff_le : ∀ j k : ℕ, j ≤ k →
      MatNormLe (XSeq k - XSeq j) ((ℓ : ℝ) ^ (-((j + d + 1 : ℕ) : ℤ))) := by
    intro j k hjk
    obtain ⟨t, rfl⟩ := Nat.exists_eq_add_of_le hjk
    clear hjk
    induction t with
    | zero =>
      rw [add_zero, sub_self]
      exact matNormLe_zero (zpow_nonneg prime_cast_pos.le _)
    | succ t ih =>
      have hrew : XSeq (j + (t + 1)) - XSeq j =
          (XSeq (j + t + 1) - XSeq (j + t)) + (XSeq (j + t) - XSeq j) := by
        rw [← Nat.add_assoc]; abel
      rw [hrew]
      have h1 := (hstep (j + t)).2
      have h1' : MatNormLe (XSeq (j + t + 1) - XSeq (j + t))
          ((ℓ : ℝ) ^ (-((j + d + 1 : ℕ) : ℤ))) :=
        matNormLe_mono h1 (zpow_le_zpow_right₀ prime_cast_gt_one.le (by omega))
      exact matNormLe_add h1' ih
  -- Entrywise Cauchy in complete `ℚ_[ℓ]` ⇒ convergence
  have hEntryLim : ∀ i k : Fin n, ∃ L : ℚ_[ℓ],
      Filter.Tendsto (fun j : ℕ => XSeq j i k) Filter.atTop (nhds L) := by
    intro i k
    have hcauchy : CauchySeq (fun j : ℕ => XSeq j i k) := by
      rw [Metric.cauchySeq_iff]
      intro ε hε
      have htz := tendsto_prime_zpow_neg (ℓ := ℓ) (-((d + 1 : ℕ) : ℤ))
      rw [Metric.tendsto_atTop] at htz
      rcases htz ε hε with ⟨N, hN⟩
      refine ⟨N, fun a ha b hb => ?_⟩
      rw [dist_eq_norm]
      have hbound_N : (ℓ : ℝ) ^ (-((N + d + 1 : ℕ) : ℤ)) < ε := by
        have h := hN N le_rfl
        rw [Real.dist_eq, sub_zero, abs_of_nonneg (zpow_nonneg prime_cast_pos.le _)] at h
        convert h using 2; push_cast; ring
      rcases le_total a b with hab | hba
      · have h1 := hdiff_le a b hab i k
        rw [Matrix.sub_apply, norm_sub_rev] at h1
        exact (h1.trans (zpow_le_zpow_right₀ prime_cast_gt_one.le (by omega))).trans_lt hbound_N
      · have h1 := hdiff_le b a hba i k
        rw [Matrix.sub_apply] at h1
        exact (h1.trans (zpow_le_zpow_right₀ prime_cast_gt_one.le (by omega))).trans_lt hbound_N
    exact cauchySeq_tendsto_of_complete hcauchy
  let X : Matrix (Fin n) (Fin n) ℚ_[ℓ] := fun i k => Classical.choose (hEntryLim i k)
  have hX_lim : Filter.Tendsto XSeq Filter.atTop (nhds X) := by
    rw [tendsto_matrix_iff]; intro i k
    exact Classical.choose_spec (hEntryLim i k)
  refine ⟨X, hX_lim, ?_⟩
  intro i k
  have hcomp : Filter.Tendsto (fun j : ℕ => XSeq j i k - XSeq 0 i k)
      Filter.atTop (nhds (X i k - ((iotaQℓ n ℓ g).val - 1) i k)) := by
    have h0 : XSeq 0 i k = ((iotaQℓ n ℓ g).val - 1) i k := by simp [XSeq]
    rw [← h0]
    exact ((tendsto_matrix_iff.mp hX_lim) i k).sub tendsto_const_nhds
  have hnorm_lim : Filter.Tendsto (fun j : ℕ => ‖XSeq j i k - XSeq 0 i k‖)
      Filter.atTop (nhds ‖X i k - ((iotaQℓ n ℓ g).val - 1) i k‖) :=
    hcomp.norm
  exact le_of_tendsto hnorm_lim (Filter.Eventually.of_forall fun j => by
    simpa [Matrix.sub_apply] using hdiff_le 0 j (Nat.zero_le j) i k)

/-! ##### 4.4 Two-Stage Degree-2 Density + First-Term Valuation Descent (`L(S) ≤ L(Γ ∩ S)`) -/

/-- Helper: `2 ^ (2 * (i - 1)) > i` for all `i ≥ 2`. -/
private lemma lt_two_pow_two_mul_pred (i : ℕ) (hi : 2 ≤ i) : i < 2 ^ (2 * (i - 1)) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hi
  induction m with
  | zero => decide
  | succ m ih =>
    have hstep : 2 * (2 + (m + 1) - 1) = 2 * (2 + m - 1) + 2 := by omega
    rw [hstep, pow_add]
    have h4 : (2 ^ 2 : ℕ) = 4 := by decide
    rw [h4]
    omega

/-- Key binomial-divided-by-`ℓ^j` bound for `2 ≤ i ≤ ℓ^j` (valid for ALL primes including `ℓ = 2`):
`‖((ℓ : ℚ_[ℓ]) ^ j)⁻¹ * (Nat.choose (ℓ ^ j) i : ℚ_[ℓ])‖ ≤ (ℓ : ℝ) ^ (2 * (i - 1) - 1 : ℤ)`. -/
private lemma norm_inv_pow_mul_choose_le {ℓ : ℕ} [Fact ℓ.Prime]
    (j i : ℕ) (hi : 2 ≤ i) :
    ‖((ℓ : ℚ_[ℓ]) ^ j)⁻¹ * (Nat.choose (ℓ ^ j) i : ℚ_[ℓ])‖ ≤
      (ℓ : ℝ) ^ ((2 * (i - 1) - 1 : ℕ) : ℤ) := by
  have hj_pos : 1 ≤ ℓ ^ j := Nat.one_le_pow j ℓ (Fact.out : ℓ.Prime).pos
  have hchoose_nat : i * Nat.choose (ℓ ^ j) i = (ℓ ^ j) * Nat.choose (ℓ ^ j - 1) (i - 1) := by
    have h1 := Nat.add_one_mul_choose_eq (ℓ ^ j - 1) (i - 1)
    have h2 : ℓ ^ j - 1 + 1 = ℓ ^ j := Nat.sub_add_cancel hj_pos
    have h3 : i - 1 + 1 = i := Nat.sub_add_cancel (by omega)
    rw [h2, h3] at h1
    linarith
  have hi_ne : (i : ℚ_[ℓ]) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hpj_ne : (ℓ : ℚ_[ℓ]) ^ j ≠ 0 := pow_ne_zero j padic_p_ne_zero
  have hchoose_q : ((ℓ : ℚ_[ℓ]) ^ j)⁻¹ * (Nat.choose (ℓ ^ j) i : ℚ_[ℓ]) =
      (i : ℚ_[ℓ])⁻¹ * (Nat.choose (ℓ ^ j - 1) (i - 1) : ℚ_[ℓ]) := by
    have hq : (i : ℚ_[ℓ]) * (Nat.choose (ℓ ^ j) i : ℚ_[ℓ]) =
        ((ℓ : ℚ_[ℓ]) ^ j) * (Nat.choose (ℓ ^ j - 1) (i - 1) : ℚ_[ℓ]) := by
      exact_mod_cast hchoose_nat
    apply mul_left_cancel₀ hi_ne
    apply mul_left_cancel₀ hpj_ne
    calc (ℓ : ℚ_[ℓ]) ^ j * ((i : ℚ_[ℓ]) * (((ℓ : ℚ_[ℓ]) ^ j)⁻¹ * (Nat.choose (ℓ ^ j) i : ℚ_[ℓ])))
        = ((ℓ : ℚ_[ℓ]) ^ j * ((ℓ : ℚ_[ℓ]) ^ j)⁻¹) * ((i : ℚ_[ℓ]) * (Nat.choose (ℓ ^ j) i : ℚ_[ℓ])) := by
            ring
      _ = (i : ℚ_[ℓ]) * (Nat.choose (ℓ ^ j) i : ℚ_[ℓ]) := by
            rw [mul_inv_cancel₀ hpj_ne, one_mul]
      _ = (ℓ : ℚ_[ℓ]) ^ j * (Nat.choose (ℓ ^ j - 1) (i - 1) : ℚ_[ℓ]) := hq
      _ = (ℓ : ℚ_[ℓ]) ^ j * ((i : ℚ_[ℓ]) * ((i : ℚ_[ℓ])⁻¹ * (Nat.choose (ℓ ^ j - 1) (i - 1) : ℚ_[ℓ]))) := by
            rw [← mul_assoc (i : ℚ_[ℓ]), mul_inv_cancel₀ hi_ne, one_mul]
  rw [hchoose_q, norm_mul, norm_inv]
  have hval_nonneg : 0 ≤ (i : ℚ_[ℓ]).valuation :=
    (Padic.norm_le_one_iff_val_nonneg (i : ℚ_[ℓ])).mp (padic_norm_natCast_le_one i)
  let k : ℕ := (i : ℚ_[ℓ]).valuation.toNat
  have hk_eq : (k : ℤ) = (i : ℚ_[ℓ]).valuation := Int.toNat_of_nonneg hval_nonneg
  have hnorm_i : ‖(i : ℚ_[ℓ])‖ = (ℓ : ℝ) ^ (-(k : ℤ)) := by
    rw [Padic.norm_eq_zpow_neg_valuation hi_ne, ← hk_eq]
  have hdvd : (ℓ ^ k : ℕ) ∣ i := by
    have hle_z : ‖((i : ℤ) : ℚ_[ℓ])‖ ≤ (ℓ : ℝ) ^ (-(k : ℤ)) := by
      simpa using hnorm_i.le
    have hdvd_z : ((ℓ : ℤ) ^ k) ∣ (i : ℤ) := (Padic.norm_int_le_pow_iff_dvd (i : ℤ) k).mp hle_z
    exact_mod_cast hdvd_z
  have h2pow_le : 2 ^ k ≤ i :=
    (Nat.pow_le_pow_left (Fact.out : ℓ.Prime).two_le k).trans (Nat.le_of_dvd (by omega) hdvd)
  have hk_lt : k < 2 * (i - 1) := by
    by_contra hge
    push Not at hge
    have h1 := Nat.pow_le_pow_right (by omega : 1 ≤ 2) hge
    have h2 := lt_two_pow_two_mul_pred i hi
    omega
  have hk_le : k ≤ 2 * (i - 1) - 1 := by omega
  have hinv_le : ‖(i : ℚ_[ℓ])‖⁻¹ ≤ (ℓ : ℝ) ^ ((2 * (i - 1) - 1 : ℕ) : ℤ) := by
    rw [hnorm_i, ← zpow_neg, neg_neg]
    exact zpow_le_zpow_right₀ prime_cast_gt_one.le (by omega)
  calc ‖(i : ℚ_[ℓ])‖⁻¹ * ‖(Nat.choose (ℓ ^ j - 1) (i - 1) : ℚ_[ℓ])‖
      ≤ ‖(i : ℚ_[ℓ])‖⁻¹ * 1 :=
        mul_le_mul_of_nonneg_left (padic_norm_natCast_le_one _) (inv_nonneg.mpr (norm_nonneg _))
    _ = ‖(i : ℚ_[ℓ])‖⁻¹ := mul_one _
    _ ≤ (ℓ : ℝ) ^ ((2 * (i - 1) - 1 : ℕ) : ℤ) := hinv_le

/-- Helper: `ℚ_[ℓ]`-linear operator `D_g(Y) = g Y g⁻¹ - Y` iterated `k` times scales norms by `ℓ^(-2k)`
for `g ∈ congrSubgroup2 Gamma`. -/
private lemma matNormLe_adSub_iter {n ℓ : ℕ} [Fact ℓ.Prime]
    {g : Matrix.GeneralLinearGroup (Fin n) ℤ_[ℓ]}
    (hg2 : MatNormLe ((iotaQℓ n ℓ g).val - 1) ((ℓ : ℝ) ^ (-(2 : ℤ))))
    (D : Matrix (Fin n) (Fin n) ℚ_[ℓ] →ₗ[ℚ_[ℓ]] Matrix (Fin n) (Fin n) ℚ_[ℓ])
    (hD : ∀ M, D M = (iotaQℓ n ℓ g).val * M * (iotaQℓ n ℓ g).inv - M) :
    ∀ (k : ℕ) (M : Matrix (Fin n) (Fin n) ℚ_[ℓ]) (r : ℝ), 0 ≤ r → MatNormLe M r →
      MatNormLe ((D ^ k) M) ((ℓ : ℝ) ^ (-(2 * (k : ℤ))) * r) := by
  have hstep : ∀ (M : Matrix (Fin n) (Fin n) ℚ_[ℓ]) (r : ℝ), 0 ≤ r → MatNormLe M r →
      MatNormLe (D M) ((ℓ : ℝ) ^ (-(2 : ℤ)) * r) := by
    intro M r hr hM
    rw [hD M]
    have hrew : (iotaQℓ n ℓ g).val * M * (iotaQℓ n ℓ g).inv - M =
        (((iotaQℓ n ℓ g).val - 1) * M - M * ((iotaQℓ n ℓ g).val - 1)) * (iotaQℓ n ℓ g).inv := by
      have h1 : (((iotaQℓ n ℓ g).val - 1) * M - M * ((iotaQℓ n ℓ g).val - 1)) =
          (iotaQℓ n ℓ g).val * M - M * (iotaQℓ n ℓ g).val := by
        rw [sub_mul, mul_sub, Matrix.one_mul, Matrix.mul_one]; abel
      rw [h1, sub_mul, Matrix.mul_assoc M, (iotaQℓ n ℓ g).val_inv, Matrix.mul_one]
    rw [hrew]
    have h1 := matNormLe_mul hg2 hM (zpow_nonneg prime_cast_pos.le _) hr
    have h2 := matNormLe_mul hM hg2 hr (zpow_nonneg prime_cast_pos.le _)
    rw [mul_comm r] at h2
    have hsub := matNormLe_sub h1 h2
    have hmul := matNormLe_mul hsub (matNormLe_iotaQℓ_inv g)
      (mul_nonneg (zpow_nonneg prime_cast_pos.le _) hr) zero_le_one
    simpa [mul_one] using hmul
  intro k
  induction k with
  | zero =>
    intro M r _ hM
    simpa using hM
  | succ k ih =>
    intro M r hr hM
    have hpow : (D ^ (k + 1)) M = D ((D ^ k) M) := by
      rw [pow_succ']
      rfl
    rw [hpow]
    have h1 := hstep ((D ^ k) M) ((ℓ : ℝ) ^ (-(2 * (k : ℤ))) * r)
      (mul_nonneg (zpow_nonneg prime_cast_pos.le _) hr) (ih M r hr hM)
    refine matNormLe_mono h1 ?_
    rw [← mul_assoc, ← zpow_add₀ prime_cast_pos.ne']
    apply le_of_eq; congr 2; push_cast; ring

/-- **Two-Stage Degree-2 Density + First-Term Valuation Descent (`L(S) ≤ L(Γ ∩ S)`):**
From ONLY:
1. `Γ₂` (`congrSubgroup2 Gamma`) normalizes `S_padic` and `[Γ₂, Γ₂] ≤ Gamma ⊓ S_padic`,
2. Degree-2 transfer `hDense2` from `Γ₂` to `S_padic`,
3. Perfectness `[L(S), L(S)] = L(S)` of `padicLogSubmodule S_padic`,
proves `padicLogSubmodule S_padic ≤ padicLogSubmodule (Gamma ⊓ S_padic)` (works for ALL primes
including `ℓ = 2`, with ZERO Cartan/Bourbaki open-kernel hypothesis!). -/
theorem padicLogSubmodule_le_of_elementary_density {n ℓ : ℕ} [Fact ℓ.Prime]
    (S_padic Gamma : Subgroup (Matrix.GeneralLinearGroup (Fin n) ℤ_[ℓ]))
    (hNorm : ∀ g ∈ congrSubgroup2 Gamma, ∀ x ∈ S_padic, g * x * g⁻¹ ∈ S_padic)
    (hComm_in_H : ∀ g ∈ congrSubgroup2 Gamma, ∀ h ∈ congrSubgroup2 Gamma,
      g * h * g⁻¹ * h⁻¹ ∈ Gamma ⊓ S_padic)
    (hDense2 : ∀ (B : Matrix (Fin n) (Fin n) ℚ_[ℓ] →ₗ[ℚ_[ℓ]]
                    Matrix (Fin n) (Fin n) ℚ_[ℓ] →ₗ[ℚ_[ℓ]] ℚ_[ℓ]) (a : ℚ_[ℓ]),
      (∀ g ∈ congrSubgroup2 Gamma, B (iotaQℓ n ℓ g).val (iotaQℓ n ℓ g).inv = a) →
      ∀ g ∈ S_padic, B (iotaQℓ n ℓ g).val (iotaQℓ n ℓ g).inv = a)
    (hPerfect :
      Submodule.span ℚ_[ℓ]
        { Z : Matrix (Fin n) (Fin n) ℚ_[ℓ] |
          ∃ X ∈ padicLogSubmodule S_padic,
          ∃ Y ∈ padicLogSubmodule S_padic, Z = X * Y - Y * X } =
        padicLogSubmodule S_padic) :
    padicLogSubmodule S_padic ≤ padicLogSubmodule (Gamma ⊓ S_padic) := by
  let H := Gamma ⊓ S_padic
  let s := padicLogSubmodule S_padic
  let L := padicLogSubmodule H
  -- Step 1: For every `g ∈ Γ₂`, `(Ad(g) - I) s ≤ L`
  have hAd_gamma2 : ∀ g ∈ congrSubgroup2 Gamma, ∀ Y ∈ s,
      (iotaQℓ n ℓ g).val * Y * (iotaQℓ n ℓ g).inv - Y ∈ L := by
    intro g hg
    rcases exists_padicLogLimit 2 le_rfl g hg.2 with ⟨X, hX_lim, _⟩
    -- 1a. Commutators `[h, g^(ℓ^j)] ∈ H` yield `Ad(h) X - X ∈ L` for all `h ∈ Γ₂`
    have hAd_X_gamma2 : ∀ h ∈ congrSubgroup2 Gamma,
        (iotaQℓ n ℓ h).val * X * (iotaQℓ n ℓ h).inv - X ∈ L := by
      intro h hh
      refine ⟨fun j => h * (g ^ (ℓ ^ j)) * h⁻¹ * (g ^ (ℓ ^ j))⁻¹,
        fun j => hComm_in_H h hh (g ^ (ℓ ^ j)) ((congrSubgroup2 Gamma).pow_mem hg (ℓ ^ j)), ?_⟩
      have hu_val_one : Filter.Tendsto (fun j : ℕ => (iotaQℓ n ℓ (g ^ (ℓ ^ j))).val)
          Filter.atTop (nhds 1) := by
        have hp_zero : Filter.Tendsto (fun j : ℕ => (ℓ : ℚ_[ℓ]) ^ j) Filter.atTop (nhds 0) := by
          rw [tendsto_zero_iff_norm_tendsto_zero]
          refine (tendsto_prime_zpow_neg (ℓ := ℓ) 0).congr fun j => ?_
          rw [zero_sub, Padic.norm_p_pow]
        have hadd : Filter.Tendsto
            (fun j : ℕ => 1 + ((ℓ : ℚ_[ℓ]) ^ j) •
              (((ℓ : ℚ_[ℓ]) ^ j)⁻¹ • ((iotaQℓ n ℓ (g ^ (ℓ ^ j))).val - 1)))
            Filter.atTop (nhds 1) := by
          simpa using tendsto_const_nhds.add (hp_zero.smul hX_lim)
        refine hadd.congr fun j => ?_
        rw [smul_smul, mul_inv_cancel₀ (pow_ne_zero j padic_p_ne_zero), one_smul, add_sub_cancel]
      have hu_inv_one : Filter.Tendsto (fun j : ℕ => (iotaQℓ n ℓ (g ^ (ℓ ^ j))).inv)
          Filter.atTop (nhds 1) :=
        tendsto_gl_inv_one_of_tendsto_val_one (fun j => iotaQℓ n ℓ (g ^ (ℓ ^ j))) hu_val_one
      have hlim : Filter.Tendsto
          (fun j : ℕ =>
            ((iotaQℓ n ℓ h).val * (((ℓ : ℚ_[ℓ]) ^ j)⁻¹ • ((iotaQℓ n ℓ (g ^ (ℓ ^ j))).val - 1)) *
              (iotaQℓ n ℓ h).inv -
              (((ℓ : ℚ_[ℓ]) ^ j)⁻¹ • ((iotaQℓ n ℓ (g ^ (ℓ ^ j))).val - 1))) *
              (iotaQℓ n ℓ (g ^ (ℓ ^ j))).inv)
          Filter.atTop (nhds ((iotaQℓ n ℓ h).val * X * (iotaQℓ n ℓ h).inv - X)) := by
        have h1 := (((tendsto_const_nhds (x := (iotaQℓ n ℓ h).val)).mul hX_lim).mul
          (tendsto_const_nhds (x := (iotaQℓ n ℓ h).inv))).sub hX_lim
        simpa [Matrix.mul_one] using h1.mul hu_inv_one
      refine hlim.congr fun j => ?_
      have hcomm_val :
          (iotaQℓ n ℓ (h * g ^ (ℓ ^ j) * h⁻¹ * (g ^ (ℓ ^ j))⁻¹)).val =
          (iotaQℓ n ℓ h).val * (iotaQℓ n ℓ (g ^ (ℓ ^ j))).val * (iotaQℓ n ℓ h).inv *
            (iotaQℓ n ℓ (g ^ (ℓ ^ j))).inv := by
        rw [map_mul, map_mul, map_mul, map_inv, map_inv,
          Units.val_mul, Units.val_mul, Units.val_mul]
        rfl
      calc ((iotaQℓ n ℓ h).val * (((ℓ : ℚ_[ℓ]) ^ j)⁻¹ • ((iotaQℓ n ℓ (g ^ (ℓ ^ j))).val - 1)) *
              (iotaQℓ n ℓ h).inv -
              (((ℓ : ℚ_[ℓ]) ^ j)⁻¹ • ((iotaQℓ n ℓ (g ^ (ℓ ^ j))).val - 1))) *
            (iotaQℓ n ℓ (g ^ (ℓ ^ j))).inv
          = ((ℓ : ℚ_[ℓ]) ^ j)⁻¹ •
              (((iotaQℓ n ℓ h).val * ((iotaQℓ n ℓ (g ^ (ℓ ^ j))).val - 1) * (iotaQℓ n ℓ h).inv -
                ((iotaQℓ n ℓ (g ^ (ℓ ^ j))).val - 1)) * (iotaQℓ n ℓ (g ^ (ℓ ^ j))).inv) := by
              rw [Matrix.mul_smul, Matrix.smul_mul, ← smul_sub, Matrix.smul_mul]
        _ = ((ℓ : ℚ_[ℓ]) ^ j)⁻¹ •
              ((iotaQℓ n ℓ (h * g ^ (ℓ ^ j) * h⁻¹ * (g ^ (ℓ ^ j))⁻¹)).val - 1) := by
              congr 1
              have hstep1 : (iotaQℓ n ℓ h).val * ((iotaQℓ n ℓ (g ^ (ℓ ^ j))).val - 1) *
                  (iotaQℓ n ℓ h).inv =
                  (iotaQℓ n ℓ h).val * (iotaQℓ n ℓ (g ^ (ℓ ^ j))).val * (iotaQℓ n ℓ h).inv - 1 := by
                rw [mul_sub, Matrix.mul_one, sub_mul, (iotaQℓ n ℓ h).val_inv]
              rw [hstep1, sub_sub_sub_cancel_right, sub_mul, hcomm_val,
                (iotaQℓ n ℓ (g ^ (ℓ ^ j))).val_inv]
    -- 1b. Degree-2 transfer from `Γ₂` to `S_padic`: `Ad(h) X - X ∈ L` for all `h ∈ S_padic`
    have hAd_X_S : ∀ h ∈ S_padic, (iotaQℓ n ℓ h).val * X * (iotaQℓ n ℓ h).inv - X ∈ L := by
      intro h hh
      apply mem_submodule_of_forall_dual_eq_zero L
      intro f hf
      have hvan : ∀ x ∈ congrSubgroup2 Gamma,
          conjBilinearForm f X (iotaQℓ n ℓ x).val (iotaQℓ n ℓ x).inv = f X := by
        intro x hx
        have h0 := hf _ (hAd_X_gamma2 x hx)
        rw [map_sub, sub_eq_zero] at h0
        exact h0
      have hS := hDense2 (conjBilinearForm f X) (f X) hvan h hh
      change f ((iotaQℓ n ℓ h).val * X * (iotaQℓ n ℓ h).inv) = f X at hS
      rw [map_sub, hS, sub_self]
    -- 1c. Differentiate along defining sequences in `S_padic`: `[X, Y] ∈ L` for all `Y ∈ s`
    have hComm_X : ∀ Y ∈ s, X * Y - Y * X ∈ L := by
      intro Y hY
      have hYX : Y * X - X * Y ∈ L := by
        have htan := isTangentTo_of_mem_padicLogSubmodule hY
        rcases htan with ⟨tSeq, gSeq, ht_ne, ht_zero, hg_mem, hdiff_lim⟩
        have hlim := tendsto_adjoint_diff_of_tangent tSeq gSeq Y X ht_ne ht_zero hdiff_lim
        have hmem_all : ∀ k, (tSeq k)⁻¹ • ((gSeq k).val * X * (gSeq k).inv - X) ∈ L := by
          intro k
          rcases hg_mem k with ⟨h, hh, hEq⟩
          rw [← hEq]
          exact L.smul_mem (tSeq k)⁻¹ (hAd_X_S h hh)
        exact (Submodule.closed_of_finiteDimensional L).mem_of_tendsto hlim
          (Filter.Eventually.of_forall hmem_all)
      have hneg := L.neg_mem hYX
      simpa [neg_sub] using hneg
    -- 1d. First-term valuation descent: prove `D(s) ≤ L` where `D(Y) = Ad(g) Y - Y`
    let D : Module.End ℚ_[ℓ] (Matrix (Fin n) (Fin n) ℚ_[ℓ]) :=
      { toFun := fun M => (iotaQℓ n ℓ g).val * M * (iotaQℓ n ℓ g).inv - M
        map_add' := fun M₁ M₂ => by rw [mul_add, add_mul]; abel
        map_smul' := fun c M => by simp [smul_sub] }
    have hD_pres_s : ∀ Y ∈ s, D Y ∈ s := fun Y hY =>
      s.sub_mem (conj_mem_padicLogSubmodule S_padic (hNorm g hg) hY) hY
    have hD_pow_pres_s : ∀ k : ℕ, ∀ Y ∈ s, (D ^ k) Y ∈ s := by
      intro k
      induction k with
      | zero => intro Y hY; simpa using hY
      | succ k ih =>
        intro Y hY
        rw [pow_succ']
        exact hD_pres_s _ (ih Y hY)
    -- Operator power identity: `(1 + D) ^ m M = (g ^ m) M (g ^ m)⁻¹`
    have hAd_pow : ∀ (m : ℕ) (M : Matrix (Fin n) (Fin n) ℚ_[ℓ]),
        (((1 : Module.End ℚ_[ℓ] (Matrix (Fin n) (Fin n) ℚ_[ℓ])) + D) ^ m) M =
          (iotaQℓ n ℓ (g ^ m)).val * M * (iotaQℓ n ℓ (g ^ m)).inv := by
      intro m
      induction m with
      | zero => intro M; simp [map_one]
      | succ m ih =>
        intro M
        have hstep : (((1 : Module.End ℚ_[ℓ] (Matrix (Fin n) (Fin n) ℚ_[ℓ])) + D) ^ (m + 1)) M =
            ((1 : Module.End ℚ_[ℓ] (Matrix (Fin n) (Fin n) ℚ_[ℓ])) + D)
              ((((1 : Module.End ℚ_[ℓ] (Matrix (Fin n) (Fin n) ℚ_[ℓ])) + D) ^ m) M) := by
          rw [pow_succ']; rfl
        rw [hstep, ih M]
        change ((iotaQℓ n ℓ (g ^ m)).val * M * (iotaQℓ n ℓ (g ^ m)).inv) +
          ((iotaQℓ n ℓ g).val * ((iotaQℓ n ℓ (g ^ m)).val * M * (iotaQℓ n ℓ (g ^ m)).inv) *
            (iotaQℓ n ℓ g).inv -
            ((iotaQℓ n ℓ (g ^ m)).val * M * (iotaQℓ n ℓ (g ^ m)).inv)) = _
        rw [add_sub_cancel, pow_succ', map_mul, Units.val_mul]
        have hinv : (iotaQℓ n ℓ g * iotaQℓ n ℓ (g ^ m)).inv =
            (iotaQℓ n ℓ (g ^ m)).inv * (iotaQℓ n ℓ g).inv := rfl
        rw [hinv]
        simp only [Matrix.mul_assoc]
    -- Binomial expansion of `(1 + D) ^ m`
    have hAd_binom : ∀ (m : ℕ) (M : Matrix (Fin n) (Fin n) ℚ_[ℓ]),
        (((1 : Module.End ℚ_[ℓ] (Matrix (Fin n) (Fin n) ℚ_[ℓ])) + D) ^ m) M =
          ∑ i ∈ Finset.range (m + 1), (Nat.choose m i : ℚ_[ℓ]) • ((D ^ i) M) := by
      intro m M
      have hcomm : Commute D (1 : Module.End ℚ_[ℓ] (Matrix (Fin n) (Fin n) ℚ_[ℓ])) :=
        Commute.one_right D
      have hpow : ((1 : Module.End ℚ_[ℓ] (Matrix (Fin n) (Fin n) ℚ_[ℓ])) + D) ^ m =
          ∑ i ∈ Finset.range (m + 1), (Nat.choose m i : ℚ_[ℓ]) • (D ^ i) := by
        rw [add_comm, hcomm.add_pow]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [one_pow, mul_one, ← nsmul_eq_mul', ← Nat.cast_smul_eq_nsmul ℚ_[ℓ]]
      rw [hpow]
      simp [LinearMap.sum_apply, LinearMap.smul_apply]
    intro Y₀ hY₀
    by_contra hnot
    -- Choose `f` killing `L` with `f (D Y₀) ≠ 0`
    have hex_f : ∃ f : Matrix (Fin n) (Fin n) ℚ_[ℓ] →ₗ[ℚ_[ℓ]] ℚ_[ℓ],
        (∀ Z ∈ L, f Z = 0) ∧ f (D Y₀) ≠ 0 := by
      by_contra hall
      push Not at hall
      exact hnot (mem_submodule_of_forall_dual_eq_zero L (D Y₀) hall)
    rcases hex_f with ⟨f, hf_L, hf_Y₀⟩
    -- Nonempty integer set `K_set := { k : ℤ | ∃ Y ∈ s, MatNormLe Y 1 ∧ ‖f (D Y)‖ = ℓ^k }`
    let K_set : Set ℤ := { k : ℤ | ∃ Y ∈ s, MatNormLe Y 1 ∧ ‖f (D Y)‖ = (ℓ : ℝ) ^ k }
    have hK_nonempty : K_set.Nonempty := by
      -- Scale `Y₀` by `ℓ^r` so `MatNormLe (ℓ^r • Y₀) 1`
      by_cases hn : n = 0
      · subst hn
        have h0 : D Y₀ = 0 := by ext i; exact i.elim0
        rw [h0, map_zero] at hf_Y₀
        exact (hf_Y₀ rfl).elim
      have : Nonempty (Fin n) := ⟨⟨0, Nat.pos_of_ne_zero hn⟩⟩
      let i0 : Fin n := Classical.arbitrary (Fin n)
      let B0 : ℝ := Finset.univ.sup' ⟨(i0, i0), Finset.mem_univ _⟩
        (fun p : Fin n × Fin n => ‖Y₀ p.1 p.2‖)
      rcases exists_nat_gt B0 with ⟨r, hr⟩
      have hB0_le : B0 ≤ (ℓ : ℝ) ^ (r : ℤ) := by
        have h1 : (r : ℝ) ≤ (ℓ : ℝ) ^ r := by
          have h2 : r ≤ 2 ^ r := Nat.le_of_lt Nat.lt_two_pow_self
          have h3 : 2 ^ r ≤ ℓ ^ r := Nat.pow_le_pow_left (Fact.out : ℓ.Prime).two_le r
          exact_mod_cast h2.trans h3
        rw [zpow_natCast]
        exact hr.le.trans h1
      let Y₁ := ((ℓ : ℚ_[ℓ]) ^ r) • Y₀
      have hY₁_s : Y₁ ∈ s := s.smul_mem _ hY₀
      have hY₁_norm : MatNormLe Y₁ 1 := by
        intro a b
        change ‖((ℓ : ℚ_[ℓ]) ^ r) * Y₀ a b‖ ≤ 1
        rw [norm_mul, Padic.norm_p_pow]
        have hab : ‖Y₀ a b‖ ≤ (ℓ : ℝ) ^ (r : ℤ) :=
          (Finset.le_sup' (fun p : Fin n × Fin n => ‖Y₀ p.1 p.2‖)
            (Finset.mem_univ (a, b))).trans hB0_le
        have hmul := mul_le_mul_of_nonneg_left hab
          (zpow_nonneg (prime_cast_pos (ℓ := ℓ)).le (-(r : ℤ)))
        rw [← zpow_add₀ prime_cast_pos.ne', neg_add_cancel, zpow_zero] at hmul
        exact hmul
      have hfY₁_ne : f (D Y₁) ≠ 0 := by
        have hrew : f (D Y₁) = ((ℓ : ℚ_[ℓ]) ^ r) * f (D Y₀) := by
          simp [Y₁, map_smul, smul_eq_mul]
        rw [hrew]
        exact mul_ne_zero (pow_ne_zero r padic_p_ne_zero) hf_Y₀
      refine ⟨-(f (D Y₁)).valuation, Y₁, hY₁_s, hY₁_norm,
        Padic.norm_eq_zpow_neg_valuation hfY₁_ne⟩
    have hK_bdd : BddAbove K_set := by
      -- Bound `‖f (D Y)‖` uniformly over all `Y` with `MatNormLe Y 1` by basis expansion
      let C_sum : ℝ := ∑ p : Fin n × Fin n, ‖f (D (Matrix.single p.1 p.2 (1 : ℚ_[ℓ])))‖
      rcases exists_nat_gt C_sum with ⟨M, hM⟩
      have hC_le : C_sum ≤ (ℓ : ℝ) ^ (M : ℤ) := by
        have h1 : (M : ℝ) ≤ (ℓ : ℝ) ^ M := by
          have h2 : M ≤ 2 ^ M := Nat.le_of_lt Nat.lt_two_pow_self
          have h3 : 2 ^ M ≤ ℓ ^ M := Nat.pow_le_pow_left (Fact.out : ℓ.Prime).two_le M
          exact_mod_cast h2.trans h3
        rw [zpow_natCast]
        exact hM.le.trans h1
      refine ⟨(M : ℤ), ?_⟩
      rintro k ⟨Y, _, hY_norm, hk_eq⟩
      have hY_expand : Y = ∑ p : Fin n × Fin n, Y p.1 p.2 • Matrix.single p.1 p.2 (1 : ℚ_[ℓ]) := by
        ext a b
        rw [Matrix.sum_apply]
        rw [Finset.sum_eq_single (a, b)]
        · simp [Matrix.single]
        · intro p _ hp
          simp only [Matrix.smul_apply, smul_eq_mul, Matrix.single, Matrix.of_apply]
          split_ifs with h
          · exact (hp (Prod.ext h.1 h.2)).elim
          · simp
        · intro h; exact (h (Finset.mem_univ _)).elim
      have hnorm_le : ‖f (D Y)‖ ≤ C_sum := by
        conv_lhs => rw [hY_expand, map_sum, map_sum]
        refine (norm_sum_le _ _).trans ?_
        refine Finset.sum_le_sum fun p _ => ?_
        rw [map_smul, map_smul, norm_smul]
        simpa using mul_le_mul_of_nonneg_right (hY_norm p.1 p.2) (norm_nonneg _)
      rw [hk_eq] at hnorm_le
      have hpow_le : (ℓ : ℝ) ^ k ≤ (ℓ : ℝ) ^ (M : ℤ) := hnorm_le.trans hC_le
      exact (zpow_le_zpow_iff_right₀ prime_cast_gt_one).mp hpow_le
    -- Obtain maximum exponent `k_max` and `Y ∈ Λ` achieving `‖f (D Y)‖ = ℓ^k_max`
    rcases Int.exists_greatest_of_bdd (by
      rcases hK_bdd with ⟨M, hM⟩
      exact ⟨M, fun k hk => hM hk⟩) hK_nonempty with
      ⟨k_max, ⟨Y, hY_s, hY_norm, hY_max⟩, hmax_prop⟩
    -- For every `i ≥ 2`, `‖f (D ^ i Y)‖ ≤ ℓ ^ (k_max - 2 * (i - 1))`
    have hf_Di_le : ∀ i : ℕ, 2 ≤ i →
        ‖f ((D ^ i) Y)‖ ≤ (ℓ : ℝ) ^ (k_max - 2 * ((i - 1 : ℕ) : ℤ)) := by
      intro i hi
      let Z := ((ℓ : ℚ_[ℓ]) ^ (2 * (i - 1)))⁻¹ • ((D ^ (i - 1)) Y)
      have hZ_s : Z ∈ s := s.smul_mem _ (hD_pow_pres_s (i - 1) Y hY_s)
      have hZ_norm : MatNormLe Z 1 := by
        have h1 := matNormLe_adSub_iter hg.2 D (fun _ => rfl) (i - 1) Y 1 zero_le_one hY_norm
        rw [mul_one] at h1
        have h2 := matNormLe_smul ((ℓ : ℚ_[ℓ]) ^ (2 * (i - 1)))⁻¹ h1
        rw [norm_padic_p_pow_inv, ← zpow_add₀ prime_cast_pos.ne'] at h2
        refine matNormLe_mono h2 ?_
        apply le_of_eq
        have hexp : ((2 * (i - 1) : ℕ) : ℤ) + -(2 * ((i - 1 : ℕ) : ℤ)) = 0 := by push_cast; ring
        rw [hexp, zpow_zero]
      have hDZ_eq : D Z = ((ℓ : ℚ_[ℓ]) ^ (2 * (i - 1)))⁻¹ • ((D ^ i) Y) := by
        simp only [Z, map_smul]
        congr 1
        have hi_eq : i = (i - 1) + 1 := (Nat.sub_add_cancel (by omega)).symm
        conv_rhs => rw [hi_eq, pow_succ']
        rfl
      have hnorm_DZ : ‖f (D Z)‖ ≤ (ℓ : ℝ) ^ k_max := by
        by_cases hz : f (D Z) = 0
        · rw [hz, norm_zero]; exact zpow_nonneg prime_cast_pos.le _
        · have hk_mem : -(f (D Z)).valuation ∈ K_set :=
            ⟨Z, hZ_s, hZ_norm, Padic.norm_eq_zpow_neg_valuation hz⟩
          rw [Padic.norm_eq_zpow_neg_valuation hz]
          exact zpow_le_zpow_right₀ prime_cast_gt_one.le (hmax_prop _ hk_mem)
      rw [hDZ_eq, map_smul, norm_smul, norm_padic_p_pow_inv] at hnorm_DZ
      have hmul := mul_le_mul_of_nonneg_left hnorm_DZ
        (zpow_nonneg (prime_cast_pos (ℓ := ℓ)).le (-(2 * ((i - 1 : ℕ) : ℤ))))
      rw [← mul_assoc, ← zpow_add₀ prime_cast_pos.ne'] at hmul
      have hzero : -(2 * ((i - 1 : ℕ) : ℤ)) + ((2 * (i - 1) : ℕ) : ℤ) = 0 := by push_cast; ring
      rw [hzero, zpow_zero, one_mul, ← zpow_add₀ prime_cast_pos.ne'] at hmul
      convert hmul using 2; ring
    -- For every `j ≥ 1`, `‖f (((ℓ^j)⁻¹ • ((Ad(g)^(ℓ^j)) Y - Y)))‖ = ℓ ^ k_max`
    have hnorm_const : ∀ j : ℕ, 1 ≤ j →
        ‖f (((ℓ : ℚ_[ℓ]) ^ j)⁻¹ •
          ((iotaQℓ n ℓ (g ^ (ℓ ^ j))).val * Y * (iotaQℓ n ℓ (g ^ (ℓ ^ j))).inv - Y))‖ =
        (ℓ : ℝ) ^ k_max := by
      intro j hj
      have hm2 : 2 ≤ ℓ ^ j :=
        (Fact.out : ℓ.Prime).two_le.trans (Nat.le_self_pow (by omega) ℓ)
      have hsplit :
          ((ℓ : ℚ_[ℓ]) ^ j)⁻¹ •
            ((iotaQℓ n ℓ (g ^ (ℓ ^ j))).val * Y * (iotaQℓ n ℓ (g ^ (ℓ ^ j))).inv - Y) =
          D Y + ∑ i ∈ (Finset.range (ℓ ^ j + 1)).filter (2 ≤ ·),
            (((ℓ : ℚ_[ℓ]) ^ j)⁻¹ * (Nat.choose (ℓ ^ j) i : ℚ_[ℓ])) • ((D ^ i) Y) := by
        rw [← hAd_pow (ℓ ^ j) Y, hAd_binom (ℓ ^ j) Y, sum_range_split_two _ (ℓ ^ j) hm2]
        simp only [Nat.choose_zero_right, Nat.cast_one, pow_zero, one_smul,
          Nat.choose_one_right, pow_one, Nat.cast_pow]
        change ((ℓ : ℚ_[ℓ]) ^ j)⁻¹ • (Y + ((ℓ : ℚ_[ℓ]) ^ j) • D Y +
          ∑ i ∈ (Finset.range (ℓ ^ j + 1)).filter (2 ≤ ·),
            (Nat.choose (ℓ ^ j) i : ℚ_[ℓ]) • (D ^ i) Y - Y) = _
        rw [add_assoc Y, add_sub_cancel_left, smul_add, smul_smul,
          inv_mul_cancel₀ (pow_ne_zero j padic_p_ne_zero), one_smul, Finset.smul_sum]
        congr 1
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [smul_smul]
      rw [hsplit, map_add, map_sum]
      set R_j : ℚ_[ℓ] := ∑ i ∈ (Finset.range (ℓ ^ j + 1)).filter (2 ≤ ·),
        f ((((ℓ : ℚ_[ℓ]) ^ j)⁻¹ * (Nat.choose (ℓ ^ j) i : ℚ_[ℓ])) • (D ^ i) Y)
      have hR_lt : ‖R_j‖ < (ℓ : ℝ) ^ k_max := by
        have hR_le : ‖R_j‖ ≤ (ℓ : ℝ) ^ (k_max - 1) := by
          refine padic_norm_sum_le _ _ _ (zpow_nonneg prime_cast_pos.le _) ?_
          intro i hi
          have hi2 : 2 ≤ i := (Finset.mem_filter.mp hi).2
          rw [map_smul, norm_smul]
          have h1 := norm_inv_pow_mul_choose_le (ℓ := ℓ) j i hi2
          have h2 := hf_Di_le i hi2
          refine (mul_le_mul h1 h2 (norm_nonneg _) (zpow_nonneg prime_cast_pos.le _)).trans ?_
          rw [← zpow_add₀ prime_cast_pos.ne']
          refine zpow_le_zpow_right₀ prime_cast_gt_one.le ?_
          have hsub1 : (2 * (i - 1) - 1 : ℕ) + 1 = 2 * (i - 1) := by omega
          omega
        exact hR_le.trans_lt (zpow_lt_zpow_right₀ prime_cast_gt_one (by omega))
      have hne : ‖f (D Y)‖ ≠ ‖R_j‖ := by rw [hY_max]; exact hR_lt.ne'
      have hge : ‖f (D Y)‖ ≤ ‖f (D Y) + R_j‖ := by
        have htri : ‖f (D Y)‖ ≤ max ‖f (D Y) + R_j‖ ‖-R_j‖ := by
          have hrew : f (D Y) = (f (D Y) + R_j) + (-R_j) := by ring
          conv_lhs => rw [hrew]
          exact Padic.nonarchimedean _ _
        rw [norm_neg] at htri
        rcases le_max_iff.mp htri with h1 | h2
        · exact h1
        · rw [hY_max] at h2; exact (not_lt.mpr h2 hR_lt).elim
      have hle : ‖f (D Y) + R_j‖ ≤ ‖f (D Y)‖ := by
        exact (Padic.nonarchimedean _ _).trans (max_le le_rfl (by rw [hY_max]; exact hR_lt.le))
      rw [le_antisymm hle hge, hY_max]
    -- On the other hand, the same sequence tends to `f (X * Y - Y * X) = 0`, contradiction!
    have hu_val_one : Filter.Tendsto (fun j : ℕ => (iotaQℓ n ℓ (g ^ (ℓ ^ j))).val)
        Filter.atTop (nhds 1) := by
      have hp_zero : Filter.Tendsto (fun j : ℕ => (ℓ : ℚ_[ℓ]) ^ j) Filter.atTop (nhds 0) := by
        rw [tendsto_zero_iff_norm_tendsto_zero]
        refine (tendsto_prime_zpow_neg (ℓ := ℓ) 0).congr fun j => ?_
        rw [zero_sub, Padic.norm_p_pow]
      have hadd : Filter.Tendsto
          (fun j : ℕ => 1 + ((ℓ : ℚ_[ℓ]) ^ j) •
            (((ℓ : ℚ_[ℓ]) ^ j)⁻¹ • ((iotaQℓ n ℓ (g ^ (ℓ ^ j))).val - 1)))
          Filter.atTop (nhds 1) := by
        simpa using tendsto_const_nhds.add (hp_zero.smul hX_lim)
      refine hadd.congr fun j => ?_
      rw [smul_smul, mul_inv_cancel₀ (pow_ne_zero j padic_p_ne_zero), one_smul, add_sub_cancel]
    have hdiff_lim := tendsto_adjoint_diff_of_tangent (fun j => (ℓ : ℚ_[ℓ]) ^ j)
      (fun j => iotaQℓ n ℓ (g ^ (ℓ ^ j))) X Y
      (fun j => pow_ne_zero j padic_p_ne_zero)
      (by
        rw [tendsto_zero_iff_norm_tendsto_zero]
        refine (tendsto_prime_zpow_neg (ℓ := ℓ) 0).congr fun j => ?_
        rw [zero_sub, Padic.norm_p_pow])
      hX_lim
    have hf_cont : Continuous f := f.continuous_of_finiteDimensional
    have hf_lim : Filter.Tendsto
        (fun j : ℕ => ‖f (((ℓ : ℚ_[ℓ]) ^ j)⁻¹ •
          ((iotaQℓ n ℓ (g ^ (ℓ ^ j))).val * Y * (iotaQℓ n ℓ (g ^ (ℓ ^ j))).inv - Y))‖)
        Filter.atTop (nhds 0) := by
      have h1 := ((hf_cont.tendsto _).comp hdiff_lim).norm
      rwa [hf_L _ (hComm_X Y hY_s), norm_zero] at h1
    have hpos : (0 : ℝ) < (ℓ : ℝ) ^ k_max := zpow_pos prime_cast_pos k_max
    have hev_lt : ∀ᶠ j in Filter.atTop,
        ‖f (((ℓ : ℚ_[ℓ]) ^ j)⁻¹ •
          ((iotaQℓ n ℓ (g ^ (ℓ ^ j))).val * Y * (iotaQℓ n ℓ (g ^ (ℓ ^ j))).inv - Y))‖ <
        (ℓ : ℝ) ^ k_max :=
      hf_lim.eventually (gt_mem_nhds hpos)
    rw [Filter.eventually_atTop] at hev_lt
    rcases hev_lt with ⟨N, hN⟩
    have hlt := hN (max N 1) (le_max_left N 1)
    rw [hnorm_const (max N 1) (le_max_right N 1)] at hlt
    exact lt_irrefl _ hlt
  -- Step 2: Second degree-2 transfer from `Γ₂` to `S_padic` for every `Y ∈ s`
  have hAd_S : ∀ g ∈ S_padic, ∀ Y ∈ s, (iotaQℓ n ℓ g).val * Y * (iotaQℓ n ℓ g).inv - Y ∈ L := by
    intro g hg Y hY
    apply mem_submodule_of_forall_dual_eq_zero L
    intro f hf
    have hvan : ∀ x ∈ congrSubgroup2 Gamma,
        conjBilinearForm f Y (iotaQℓ n ℓ x).val (iotaQℓ n ℓ x).inv = f Y := by
      intro x hx
      have h0 := hf _ (hAd_gamma2 x hx Y hY)
      rw [map_sub, sub_eq_zero] at h0
      exact h0
    have hS := hDense2 (conjBilinearForm f Y) (f Y) hvan g hg
    change f ((iotaQℓ n ℓ g).val * Y * (iotaQℓ n ℓ g).inv) = f Y at hS
    rw [map_sub, hS, sub_self]
  -- Step 3: Differentiate along `S_padic` ⇒ `[s, s] ≤ L`, then perfectness ⇒ `s ≤ L`
  have hComm_s : ∀ X ∈ s, ∀ Y ∈ s, X * Y - Y * X ∈ L := by
    intro X hX Y hY
    rcases isTangentTo_of_mem_padicLogSubmodule hX with ⟨tSeq, gSeq, ht_ne, ht_zero, hg_mem, hdiff_lim⟩
    have hlim := tendsto_adjoint_diff_of_tangent tSeq gSeq X Y ht_ne ht_zero hdiff_lim
    have hmem_all : ∀ k, (tSeq k)⁻¹ • ((gSeq k).val * Y * (gSeq k).inv - Y) ∈ L := by
      intro k
      rcases hg_mem k with ⟨g, hg, hEq⟩
      rw [← hEq]
      exact L.smul_mem (tSeq k)⁻¹ (hAd_S g hg Y hY)
    exact (Submodule.closed_of_finiteDimensional L).mem_of_tendsto hlim
      (Filter.Eventually.of_forall hmem_all)
  rw [← hPerfect, Submodule.span_le]
  rintro Z ⟨X, hX, Y, hY, rfl⟩
  exact hComm_s X hX Y hY

/-! ##### 4.5 Finite Leading-Residue Lift + Closedness ⇒ Openness (Zero Cartan/Bourbaki Chart Premise!) -/

private lemma padicInt_norm_sub_le_inv_p_of_toZMod_eq {ℓ : ℕ} [Fact ℓ.Prime]
    {x y : ℤ_[ℓ]} (hxy : PadicInt.toZMod x = PadicInt.toZMod y) :
    ‖(x : ℚ_[ℓ]) - (y : ℚ_[ℓ])‖ ≤ (ℓ : ℝ) ^ (-(1 : ℤ)) := by
  have hmem : x - y ∈ RingHom.ker (PadicInt.toZMod (p := ℓ)) := by
    rw [RingHom.mem_ker, map_sub, hxy, sub_self]
  rw [PadicInt.ker_toZMod, PadicInt.maximalIdeal_eq_span_p, Ideal.mem_span_singleton] at hmem
  rcases hmem with ⟨r, hr⟩
  have hcoe : (x : ℚ_[ℓ]) - (y : ℚ_[ℓ]) = (ℓ : ℚ_[ℓ]) * (r : ℚ_[ℓ]) := by
    have h := congrArg ((↑) : ℤ_[ℓ] → ℚ_[ℓ]) hr
    simpa using h
  rw [hcoe, norm_mul, Padic.norm_p, PadicInt.norm_coe, zpow_neg_one]
  simpa using mul_le_mul_of_nonneg_left (PadicInt.norm_le_one r) (inv_nonneg.mpr prime_cast_pos.le)

/-- **Elementary Openness from `L(S) ≤ L(H)` and Closedness of `H` (Zero Cartan/Bourbaki Chart Premise!):**
If `H ≤ S_padic` are subgroups of `GL_n(ℤ_[ℓ])`, `H` is closed in `GL_n(ℤ_[ℓ])`, and
`padicLogSubmodule S_padic ≤ padicLogSubmodule H`, then `H.subgroupOf S_padic` is OPEN in
`S_padic` (proved directly by lifting the finitely many mod-`ℓ` leading residues of `S_padic`
above a uniform depth `r ≥ 2` and iterating to a convergent sequence in closed `H`). -/
theorem isOpen_subgroupOf_of_padicLogSubmodule_le {n ℓ : ℕ} [Fact ℓ.Prime]
    (S_padic H : Subgroup (Matrix.GeneralLinearGroup (Fin n) ℤ_[ℓ]))
    (hH_le_S : H ≤ S_padic)
    (hH_closed : IsClosed (H : Set (Matrix.GeneralLinearGroup (Fin n) ℤ_[ℓ])))
    (hLie_le : padicLogSubmodule S_padic ≤ padicLogSubmodule H) :
    IsOpen ((H.subgroupOf S_padic) : Set S_padic) := by
  -- Set of realizable leading mod-`ℓ` residues of `S_padic` at depth `d ≥ 2`
  let Realizable : Matrix (Fin n) (Fin n) (ZMod ℓ) → Prop := fun M =>
    ∃ (d : ℕ) (_ : 2 ≤ d) (x : Matrix.GeneralLinearGroup (Fin n) ℤ_[ℓ]) (_ : x ∈ S_padic)
      (B : Matrix (Fin n) (Fin n) ℤ_[ℓ]),
      (iotaQℓ n ℓ x).val - 1 = ((ℓ : ℚ_[ℓ]) ^ d) • (B.map ((↑) : ℤ_[ℓ] → ℚ_[ℓ])) ∧
      B.map PadicInt.toZMod = M
  -- Every realizable residue `M` can be matched in `H` at every depth `j ≥ r_M`
  have hmatch_one : ∀ M : Matrix (Fin n) (Fin n) (ZMod ℓ), Realizable M →
      ∃ rM : ℕ, ∀ (j : ℕ), rM ≤ j →
        ∀ (B : Matrix (Fin n) (Fin n) ℤ_[ℓ]), B.map PadicInt.toZMod = M →
          ∃ h ∈ H, MatNormLe
            ((iotaQℓ n ℓ h).val - 1 - ((ℓ : ℚ_[ℓ]) ^ j) • (B.map ((↑) : ℤ_[ℓ] → ℚ_[ℓ])))
            ((ℓ : ℝ) ^ (-((j + 1 : ℕ) : ℤ))) := by
    intro M ⟨d, hd, x, hxS, B₀, hB₀_eq, hB₀_mod⟩
    have hx_norm : MatNormLe ((iotaQℓ n ℓ x).val - 1) ((ℓ : ℝ) ^ (-(d : ℤ))) := by
      rw [hB₀_eq]
      have hB0_le1 : MatNormLe (B₀.map ((↑) : ℤ_[ℓ] → ℚ_[ℓ])) 1 := by
        intro a b
        change ‖(B₀ a b : ℚ_[ℓ])‖ ≤ 1
        rw [PadicInt.norm_coe]
        exact PadicInt.norm_le_one _
      have h1 := matNormLe_smul ((ℓ : ℚ_[ℓ]) ^ d) hB0_le1
      simpa [Padic.norm_p_pow] using h1
    rcases exists_padicLogLimit d hd x hx_norm with ⟨X, hX_lim, hX_close⟩
    have hX_s : X ∈ padicLogSubmodule S_padic :=
      ⟨fun j => x ^ (ℓ ^ j), fun j => S_padic.pow_mem hxS (ℓ ^ j), hX_lim⟩
    let Y := ((ℓ : ℚ_[ℓ]) ^ d)⁻¹ • X
    have hY_H : Y ∈ padicLogSubmodule H := hLie_le ((padicLogSubmodule S_padic).smul_mem _ hX_s)
    have hY_close_B₀ : MatNormLe (Y - B₀.map ((↑) : ℤ_[ℓ] → ℚ_[ℓ])) ((ℓ : ℝ) ^ (-(1 : ℤ))) := by
      have hrew : Y - B₀.map ((↑) : ℤ_[ℓ] → ℚ_[ℓ]) =
          ((ℓ : ℚ_[ℓ]) ^ d)⁻¹ • (X - ((iotaQℓ n ℓ x).val - 1)) := by
        simp only [Y, hB₀_eq, smul_sub, smul_smul,
          inv_mul_cancel₀ (pow_ne_zero d padic_p_ne_zero), one_smul]
      rw [hrew]
      have h1 := matNormLe_smul ((ℓ : ℚ_[ℓ]) ^ d)⁻¹ hX_close
      rw [norm_padic_p_pow_inv, ← zpow_add₀ prime_cast_pos.ne'] at h1
      refine matNormLe_mono h1 ?_
      apply le_of_eq; congr 1; push_cast; ring
    rcases hY_H with ⟨u, hu, hu_lim⟩
    have hev : ∀ᶠ j in Filter.atTop,
        MatNormLe (((ℓ : ℚ_[ℓ]) ^ j)⁻¹ • ((iotaQℓ n ℓ (u j)).val - 1) - Y)
          ((ℓ : ℝ) ^ (-(1 : ℤ))) := by
      have hball : ∀ a b, ∀ᶠ j in Filter.atTop,
          ‖((((ℓ : ℚ_[ℓ]) ^ j)⁻¹ • ((iotaQℓ n ℓ (u j)).val - 1) - Y) a b)‖ <
            (ℓ : ℝ) ^ (-(1 : ℤ)) := by
        intro a b
        have hcomp := (tendsto_matrix_iff.mp hu_lim) a b
        rw [tendsto_iff_norm_sub_tendsto_zero] at hcomp
        exact hcomp.eventually (gt_mem_nhds (zpow_pos prime_cast_pos _))
      have hall : ∀ᶠ j in Filter.atTop, ∀ p : Fin n × Fin n,
          ‖((((ℓ : ℚ_[ℓ]) ^ j)⁻¹ • ((iotaQℓ n ℓ (u j)).val - 1) - Y) p.1 p.2)‖ <
            (ℓ : ℝ) ^ (-(1 : ℤ)) :=
        Filter.eventually_all.mpr fun p => hball p.1 p.2
      filter_upwards [hall] with j hj a b
      exact (hj (a, b)).le
    rw [Filter.eventually_atTop] at hev
    rcases hev with ⟨rM, hrM⟩
    refine ⟨rM, fun j hj B hB_mod => ?_⟩
    refine ⟨u j, hu j, ?_⟩
    have hB_diff : MatNormLe (B₀.map ((↑) : ℤ_[ℓ] → ℚ_[ℓ]) - B.map ((↑) : ℤ_[ℓ] → ℚ_[ℓ]))
        ((ℓ : ℝ) ^ (-(1 : ℤ))) := by
      intro a b
      have heq : PadicInt.toZMod (B₀ a b) = PadicInt.toZMod (B a b) := by
        have h := congrFun (congrFun (hB₀_mod.trans hB_mod.symm) a) b
        simpa using h
      change ‖(B₀ a b : ℚ_[ℓ]) - (B a b : ℚ_[ℓ])‖ ≤ (ℓ : ℝ) ^ (-(1 : ℤ))
      exact padicInt_norm_sub_le_inv_p_of_toZMod_eq heq
    have htri1 : MatNormLe (((ℓ : ℚ_[ℓ]) ^ j)⁻¹ • ((iotaQℓ n ℓ (u j)).val - 1) -
        B₀.map ((↑) : ℤ_[ℓ] → ℚ_[ℓ])) ((ℓ : ℝ) ^ (-(1 : ℤ))) := by
      have hrew : ((ℓ : ℚ_[ℓ]) ^ j)⁻¹ • ((iotaQℓ n ℓ (u j)).val - 1) -
          B₀.map ((↑) : ℤ_[ℓ] → ℚ_[ℓ]) =
          (((ℓ : ℚ_[ℓ]) ^ j)⁻¹ • ((iotaQℓ n ℓ (u j)).val - 1) - Y) +
          (Y - B₀.map ((↑) : ℤ_[ℓ] → ℚ_[ℓ])) := by abel
      rw [hrew]
      exact matNormLe_add (hrM j hj) hY_close_B₀
    have htri2 : MatNormLe (((ℓ : ℚ_[ℓ]) ^ j)⁻¹ • ((iotaQℓ n ℓ (u j)).val - 1) -
        B.map ((↑) : ℤ_[ℓ] → ℚ_[ℓ])) ((ℓ : ℝ) ^ (-(1 : ℤ))) := by
      have hrew : ((ℓ : ℚ_[ℓ]) ^ j)⁻¹ • ((iotaQℓ n ℓ (u j)).val - 1) -
          B.map ((↑) : ℤ_[ℓ] → ℚ_[ℓ]) =
          (((ℓ : ℚ_[ℓ]) ^ j)⁻¹ • ((iotaQℓ n ℓ (u j)).val - 1) - B₀.map ((↑) : ℤ_[ℓ] → ℚ_[ℓ])) +
          (B₀.map ((↑) : ℤ_[ℓ] → ℚ_[ℓ]) - B.map ((↑) : ℤ_[ℓ] → ℚ_[ℓ])) := by abel
      rw [hrew]
      exact matNormLe_add htri1 hB_diff
    have hscale := matNormLe_smul ((ℓ : ℚ_[ℓ]) ^ j) htri2
    rw [smul_sub, smul_smul, mul_inv_cancel₀ (pow_ne_zero j padic_p_ne_zero), one_smul,
      Padic.norm_p_pow, ← zpow_add₀ prime_cast_pos.ne'] at hscale
    refine matNormLe_mono hscale ?_
    apply le_of_eq; congr 1; push_cast; ring
  -- Take uniform finite max `r ≥ 2` over all `M : Matrix (Fin n) (Fin n) (ZMod ℓ)`
  classical
  let rOf : Matrix (Fin n) (Fin n) (ZMod ℓ) → ℕ :=
    fun M => if hM : Realizable M then Classical.choose (hmatch_one M hM) else 0
  let r : ℕ := max 2 (Finset.univ.sup rOf)
  have hr2 : 2 ≤ r := le_max_left _ _
  -- One-step lifting lemma at any depth `j ≥ r`
  have hstep_lift : ∀ (j : ℕ), r ≤ j →
      ∀ (x : Matrix.GeneralLinearGroup (Fin n) ℤ_[ℓ]), x ∈ S_padic →
        MatNormLe ((iotaQℓ n ℓ x).val - 1) ((ℓ : ℝ) ^ (-(j : ℤ))) →
        ∃ u ∈ H, MatNormLe ((iotaQℓ n ℓ (u⁻¹ * x)).val - 1) ((ℓ : ℝ) ^ (-((j + 1 : ℕ) : ℤ))) := by
    intro j hj x hxS hx_norm
    -- Extract integral quotient `B : Mat_n(ℤ_[ℓ])` with `x - 1 = ℓ^j • B`
    have hscaled_le1 : ∀ a b, ‖(((ℓ : ℚ_[ℓ]) ^ j)⁻¹ • ((iotaQℓ n ℓ x).val - 1)) a b‖ ≤ 1 := by
      intro a b
      have h1 := matNormLe_smul ((ℓ : ℚ_[ℓ]) ^ j)⁻¹ hx_norm a b
      rw [norm_padic_p_pow_inv, ← zpow_add₀ prime_cast_pos.ne', add_neg_cancel, zpow_zero] at h1
      exact h1
    let B : Matrix (Fin n) (Fin n) ℤ_[ℓ] :=
      fun a b => ⟨((((ℓ : ℚ_[ℓ]) ^ j)⁻¹ • ((iotaQℓ n ℓ x).val - 1)) a b), hscaled_le1 a b⟩
    have hB_eq : (iotaQℓ n ℓ x).val - 1 = ((ℓ : ℚ_[ℓ]) ^ j) • (B.map ((↑) : ℤ_[ℓ] → ℚ_[ℓ])) := by
      ext a b
      change ((iotaQℓ n ℓ x).val - 1) a b =
        (ℓ : ℚ_[ℓ]) ^ j * ((((ℓ : ℚ_[ℓ]) ^ j)⁻¹ • ((iotaQℓ n ℓ x).val - 1)) a b)
      simp only [Matrix.smul_apply, smul_eq_mul, ← mul_assoc,
        mul_inv_cancel₀ (pow_ne_zero j padic_p_ne_zero), one_mul]
    let M : Matrix (Fin n) (Fin n) (ZMod ℓ) := B.map PadicInt.toZMod
    have hM_real : Realizable M := ⟨j, hr2.trans hj, x, hxS, B, hB_eq, rfl⟩
    have hrM_le : Classical.choose (hmatch_one M hM_real) ≤ j := by
      have h1 : rOf M ≤ Finset.univ.sup rOf := Finset.le_sup (Finset.mem_univ M)
      have h2 : rOf M = Classical.choose (hmatch_one M hM_real) := by
        simp [rOf, hM_real]
      rw [← h2]
      exact (h1.trans (le_max_right _ _)).trans hj
    rcases Classical.choose_spec (hmatch_one M hM_real) j hrM_le B rfl with ⟨u, huH, hu_close⟩
    refine ⟨u, huH, ?_⟩
    have hdiff_ux : MatNormLe ((iotaQℓ n ℓ x).val - (iotaQℓ n ℓ u).val)
        ((ℓ : ℝ) ^ (-((j + 1 : ℕ) : ℤ))) := by
      have hrew : (iotaQℓ n ℓ x).val - (iotaQℓ n ℓ u).val =
          -((iotaQℓ n ℓ u).val - 1 - ((ℓ : ℚ_[ℓ]) ^ j) • (B.map ((↑) : ℤ_[ℓ] → ℚ_[ℓ]))) := by
        rw [← hB_eq]; abel
      rw [hrew]
      exact matNormLe_neg hu_close
    have hinv_alg : (iotaQℓ n ℓ (u⁻¹ * x)).val - 1 =
        (iotaQℓ n ℓ u).inv * ((iotaQℓ n ℓ x).val - (iotaQℓ n ℓ u).val) := by
      have h1 : (iotaQℓ n ℓ (u⁻¹ * x)).val = (iotaQℓ n ℓ u).inv * (iotaQℓ n ℓ x).val := by
        rw [map_mul, map_inv, Units.val_mul]; rfl
      rw [h1, mul_sub, (iotaQℓ n ℓ u).inv_val]
    rw [hinv_alg]
    have hmul := matNormLe_mul (matNormLe_iotaQℓ_inv u) hdiff_ux zero_le_one
      (zpow_nonneg prime_cast_pos.le _)
    simpa [one_mul] using hmul
  -- Every `x ∈ S_padic` with `x ≡ 1 mod ℓ^r` lies in closed `H`
  have hmem_H_of_congr : ∀ x : Matrix.GeneralLinearGroup (Fin n) ℤ_[ℓ], x ∈ S_padic →
      MatNormLe ((iotaQℓ n ℓ x).val - 1) ((ℓ : ℝ) ^ (-(r : ℤ))) → x ∈ H := by
    intro x hxS hx_norm
    -- Build recursive sequence `(h_k, y_k)` with `h_k ∈ H`, `y_k ∈ S_padic`, `h_k * y_k = x`, `y_k ≡ 1 mod ℓ^(r+k)`
    let State (k : ℕ) :=
      { p : Matrix.GeneralLinearGroup (Fin n) ℤ_[ℓ] × Matrix.GeneralLinearGroup (Fin n) ℤ_[ℓ] //
        p.1 ∈ H ∧ p.2 ∈ S_padic ∧ p.1 * p.2 = x ∧
        MatNormLe ((iotaQℓ n ℓ p.2).val - 1) ((ℓ : ℝ) ^ (-((r + k : ℕ) : ℤ))) }
    let seq : ∀ k : ℕ, State k := Nat.rec
      ⟨(1, x), H.one_mem, hxS, one_mul x, by simpa using hx_norm⟩
      (fun k st =>
        let hnext := hstep_lift (r + k) (Nat.le_add_right r k) st.1.2 st.2.2.1 st.2.2.2.2
        ⟨(st.1.1 * Classical.choose hnext, (Classical.choose hnext)⁻¹ * st.1.2),
          H.mul_mem st.2.1 (Classical.choose_spec hnext).1,
          S_padic.mul_mem (S_padic.inv_mem (hH_le_S (Classical.choose_spec hnext).1)) st.2.2.1,
          by rw [mul_assoc, ← mul_assoc (Classical.choose hnext), mul_inv_cancel, one_mul,
               st.2.2.2.1],
          by
            refine matNormLe_mono (Classical.choose_spec hnext).2 (le_of_eq ?_)
            congr 1⟩)
    let hSeq : ℕ → Matrix.GeneralLinearGroup (Fin n) ℤ_[ℓ] := fun k => (seq k).1.1
    let ySeq : ℕ → Matrix.GeneralLinearGroup (Fin n) ℤ_[ℓ] := fun k => (seq k).1.2
    have hh_mem : ∀ k, hSeq k ∈ H := fun k => (seq k).2.1
    have hprod_eq : ∀ k, hSeq k * ySeq k = x := fun k => (seq k).2.2.2.1
    have hy_norm : ∀ k, MatNormLe ((iotaQℓ n ℓ (ySeq k)).val - 1)
        ((ℓ : ℝ) ^ (-((r + k : ℕ) : ℤ))) := fun k => (seq k).2.2.2.2
    -- Show `hSeq k → x` in `GL_n(ℤ_[ℓ])` via `Units.isInducing_embedProduct`
    have hh_tendsto : Filter.Tendsto hSeq Filter.atTop (nhds x) := by
      rw [(Units.isInducing_embedProduct (M := Matrix (Fin n) (Fin n) ℤ_[ℓ])).tendsto_nhds_iff]
      rw [Prod.tendsto_iff]
      constructor
      · -- `hSeq k.val → x.val` because `hSeq k.val - x.val = -hSeq k.val * (ySeq k.val - 1)`
        change Filter.Tendsto (fun k => (hSeq k).val) Filter.atTop (nhds x.val)
        rw [tendsto_matrix_iff]; intro a b
        rw [tendsto_iff_norm_sub_tendsto_zero]
        refine squeeze_zero (fun _ => norm_nonneg _) ?_
          (tendsto_prime_zpow_neg (ℓ := ℓ) (-(r : ℤ)))
        intro k
        have heq_q : ((hSeq k).val a b : ℚ_[ℓ]) - (x.val a b : ℚ_[ℓ]) =
            ((iotaQℓ n ℓ (hSeq k)).val - (iotaQℓ n ℓ x).val) a b := rfl
        have halg : (iotaQℓ n ℓ (hSeq k)).val - (iotaQℓ n ℓ x).val =
            -((iotaQℓ n ℓ (hSeq k)).val * ((iotaQℓ n ℓ (ySeq k)).val - 1)) := by
          have hx_eq : (iotaQℓ n ℓ x).val =
              (iotaQℓ n ℓ (hSeq k)).val * (iotaQℓ n ℓ (ySeq k)).val := by
            rw [← hprod_eq k, map_mul, Units.val_mul]
          rw [hx_eq, mul_sub, Matrix.mul_one, neg_sub]
        have hbound := matNormLe_neg (matNormLe_mul (matNormLe_iotaQℓ_val (hSeq k)) (hy_norm k)
          zero_le_one (zpow_nonneg prime_cast_pos.le _))
        rw [one_mul, ← halg] at hbound
        have hnorm_eq : ‖(hSeq k).val a b - x.val a b‖ =
            ‖((iotaQℓ n ℓ (hSeq k)).val - (iotaQℓ n ℓ x).val) a b‖ := by
          rw [← PadicInt.norm_coe, PadicInt.coe_sub, heq_q]
        rw [hnorm_eq]
        refine (hbound a b).trans ?_
        apply le_of_eq; congr 1; push_cast; ring
      · -- `MulOpposite.op (hSeq k).inv → MulOpposite.op x.inv`
        change Filter.Tendsto (fun k => MulOpposite.op (hSeq k).inv) Filter.atTop
          (nhds (MulOpposite.op x.inv))
        refine MulOpposite.continuous_op.continuousAt.tendsto.comp ?_
        rw [tendsto_matrix_iff]; intro a b
        rw [tendsto_iff_norm_sub_tendsto_zero]
        refine squeeze_zero (fun _ => norm_nonneg _) ?_
          (tendsto_prime_zpow_neg (ℓ := ℓ) (-(r : ℤ)))
        intro k
        have halg : (iotaQℓ n ℓ (hSeq k)).inv - (iotaQℓ n ℓ x).inv =
            ((iotaQℓ n ℓ (ySeq k)).val - 1) * (iotaQℓ n ℓ x).inv := by
          have hx_inv : (iotaQℓ n ℓ (hSeq k)).inv =
              (iotaQℓ n ℓ (ySeq k)).val * (iotaQℓ n ℓ x).inv := by
            have h1 : (hSeq k)⁻¹ = ySeq k * x⁻¹ := by
              rw [← hprod_eq k, mul_inv_rev, ← mul_assoc, mul_inv_cancel, one_mul]
            have h2 := congrArg (fun u => (iotaQℓ n ℓ u).val) h1
            simpa [map_mul, map_inv, Units.val_mul] using h2
          rw [hx_inv, sub_mul, Matrix.one_mul]
        have hbound := matNormLe_mul (hy_norm k) (matNormLe_iotaQℓ_inv x)
          (zpow_nonneg prime_cast_pos.le _) zero_le_one
        rw [mul_one, ← halg] at hbound
        have hnorm_eq : ‖(hSeq k).inv a b - x.inv a b‖ =
            ‖((iotaQℓ n ℓ (hSeq k)).inv - (iotaQℓ n ℓ x).inv) a b‖ := by
          rw [← PadicInt.norm_coe, PadicInt.coe_sub]; rfl
        rw [hnorm_eq]
        refine (hbound a b).trans ?_
        apply le_of_eq; congr 1; push_cast; ring
    exact hH_closed.mem_of_tendsto hh_tendsto (Filter.Eventually.of_forall hh_mem)
  -- Define open neighborhood `U_r` of `1` inside `H.subgroupOf S_padic`
  let U_r : Set S_padic :=
    { g : S_padic | ∀ p : Fin n × Fin n, ‖(g.1.val - 1) p.1 p.2‖ < (ℓ : ℝ) ^ (-(r : ℤ)) }
  have hU_open : IsOpen U_r := by
    have hrew : U_r = ⋂ p : Fin n × Fin n,
        { g : S_padic | ‖(g.1.val - 1) p.1 p.2‖ < (ℓ : ℝ) ^ (-(r : ℤ)) } := by
      ext g; simp [U_r]
    rw [hrew]
    refine isOpen_iInter_of_finite fun p => ?_
    have hcont : Continuous (fun g : S_padic => ‖(g.1.val - 1) p.1 p.2‖) := by
      have h1 : Continuous (fun g : S_padic => g.1.val - 1) :=
        (Units.continuous_val.comp continuous_subtype_val).sub continuous_const
      exact continuous_norm.comp (((continuous_apply p.2).comp ((continuous_apply p.1).comp h1)))
    exact isOpen_lt hcont continuous_const
  have h1_mem_U : (1 : S_padic) ∈ U_r := by
    intro p
    show ‖((1 : Matrix (Fin n) (Fin n) ℤ_[ℓ]) - 1) p.1 p.2‖ < (ℓ : ℝ) ^ (-(r : ℤ))
    rw [sub_self, Matrix.zero_apply, norm_zero]
    exact zpow_pos prime_cast_pos _
  have hU_sub : U_r ⊆ ((H.subgroupOf S_padic) : Set S_padic) := by
    intro g hg
    refine hmem_H_of_congr g.1 g.2 ?_
    intro a b
    have hlt := hg (a, b)
    have hcoe : ((iotaQℓ n ℓ g.1).val - 1) a b = (((g.1.val - 1) a b : ℤ_[ℓ]) : ℚ_[ℓ]) := by
      change (g.1.val a b : ℚ_[ℓ]) - (1 : Matrix (Fin n) (Fin n) ℚ_[ℓ]) a b =
        ((g.1.val a b - (1 : Matrix (Fin n) (Fin n) ℤ_[ℓ]) a b : ℤ_[ℓ]) : ℚ_[ℓ])
      rw [PadicInt.coe_sub]
      by_cases h : a = b <;> simp [Matrix.one_apply, h]
    rw [hcoe, PadicInt.norm_coe]
    exact hlt.le
  -- Any subgroup containing an open neighborhood of `1` is open
  have hUnion : ((H.subgroupOf S_padic) : Set S_padic) =
      ⋃ k : H.subgroupOf S_padic, (fun x : S_padic => k.1 * x) '' U_r := by
    ext g
    simp only [Set.mem_iUnion, Set.mem_image]
    constructor
    · intro hg
      exact ⟨⟨g, hg⟩, 1, h1_mem_U, mul_one g⟩
    · rintro ⟨⟨k, hk⟩, u, hu, rfl⟩
      exact (H.subgroupOf S_padic).mul_mem hk (hU_sub hu)
  rw [hUnion]
  exact isOpen_iUnion fun k => (Homeomorph.mulLeft k.1).isOpenMap _ hU_open

/-- **Section 6.3 Elementary Exceptional-Prime Semisimple Finite-Index Theorem
(ZERO Cartan/Bourbaki Local-Chart or Open-Kernel Hypotheses — Works for ALL Primes Including `ℓ = 2`!):**
Given closed subgroups `S_padic, Gamma ≤ GL_n(ℤ_[ℓ])` such that:
1. `Γ₂` (`congrSubgroup2 Gamma`) normalizes `S_padic` and `[Γ₂, Γ₂] ≤ Gamma ⊓ S_padic`,
2. Every degree-2 bilinear matrix/inverse equation vanishing on `Γ₂` vanishes on `S_padic`,
3. The intrinsic `ℓ`-adic tangent space `padicLogSubmodule S_padic` is perfect (`[s, s] = s`),
proves **`((Gamma ⊓ S_padic).subgroupOf S_padic).FiniteIndex`**. -/
theorem exceptional_prime_semisimple_finiteIndex_elementary {n ℓ : ℕ} [Fact ℓ.Prime]
    (S_padic Gamma : Subgroup (Matrix.GeneralLinearGroup (Fin n) ℤ_[ℓ]))
    (hS_closed : IsClosed (S_padic : Set (Matrix.GeneralLinearGroup (Fin n) ℤ_[ℓ])))
    (hGamma_closed : IsClosed (Gamma : Set (Matrix.GeneralLinearGroup (Fin n) ℤ_[ℓ])))
    (hNorm : ∀ g ∈ congrSubgroup2 Gamma, ∀ x ∈ S_padic, g * x * g⁻¹ ∈ S_padic)
    (hComm_in_H : ∀ g ∈ congrSubgroup2 Gamma, ∀ h ∈ congrSubgroup2 Gamma,
      g * h * g⁻¹ * h⁻¹ ∈ Gamma ⊓ S_padic)
    (hDense2 : ∀ (B : Matrix (Fin n) (Fin n) ℚ_[ℓ] →ₗ[ℚ_[ℓ]]
                    Matrix (Fin n) (Fin n) ℚ_[ℓ] →ₗ[ℚ_[ℓ]] ℚ_[ℓ]) (a : ℚ_[ℓ]),
      (∀ g ∈ congrSubgroup2 Gamma, B (iotaQℓ n ℓ g).val (iotaQℓ n ℓ g).inv = a) →
      ∀ g ∈ S_padic, B (iotaQℓ n ℓ g).val (iotaQℓ n ℓ g).inv = a)
    (hPerfect :
      Submodule.span ℚ_[ℓ]
        { Z : Matrix (Fin n) (Fin n) ℚ_[ℓ] |
          ∃ X ∈ padicLogSubmodule S_padic,
          ∃ Y ∈ padicLogSubmodule S_padic, Z = X * Y - Y * X } =
        padicLogSubmodule S_padic) :
    ((Gamma ⊓ S_padic).subgroupOf S_padic).FiniteIndex := by
  have : CompactSpace S_padic := compactSpace_closed_subgroup_gl_padicInt S_padic hS_closed
  have hH_closed : IsClosed ((Gamma ⊓ S_padic : Subgroup _) :
      Set (Matrix.GeneralLinearGroup (Fin n) ℤ_[ℓ])) :=
    hGamma_closed.inter hS_closed
  have hLie_le : padicLogSubmodule S_padic ≤ padicLogSubmodule (Gamma ⊓ S_padic) :=
    padicLogSubmodule_le_of_elementary_density S_padic Gamma hNorm hComm_in_H hDense2 hPerfect
  have hOpen : IsOpen (((Gamma ⊓ S_padic).subgroupOf S_padic) : Set S_padic) :=
    isOpen_subgroupOf_of_padicLogSubmodule_le S_padic (Gamma ⊓ S_padic) inf_le_right hH_closed hLie_le
  exact finiteIndex_of_isOpen_of_compactSpace _ hOpen

end ExceptionalElementaryPart4

/-! #### Part 5: Direct Elementary Proofs of Both Universal Local Hypotheses (`hZeroDiff_openKer`
and `hCartan_open`) and Unconditional Two-Stage Density Theorem (Valid for ALL Primes Including `ℓ = 2`) -/

section UnconditionalLocalLiePart5

/-- Reusable first-term valuation descent for any `g ∈ K_2` stabilizing `W` whose `ℓ`-power limit
`X = lim_j (g^(ℓ^j) - 1) / ℓ^j` satisfies `[X, W] ≤ U`: proves `(Ad(g) - I) W ≤ U`
(works for ALL primes including `ℓ = 2`, with no lattice basis required). -/
theorem adSub_mem_of_comm_padicLogLimit_mem {n ℓ : ℕ} [Fact ℓ.Prime]
    (W U : Submodule ℚ_[ℓ] (Matrix (Fin n) (Fin n) ℚ_[ℓ]))
    {g : Matrix.GeneralLinearGroup (Fin n) ℤ_[ℓ]}
    (hg2 : MatNormLe ((iotaQℓ n ℓ g).val - 1) ((ℓ : ℝ) ^ (-(2 : ℤ))))
    (hW_stab : ∀ Y ∈ W, (iotaQℓ n ℓ g).val * Y * (iotaQℓ n ℓ g).inv ∈ W)
    {X : Matrix (Fin n) (Fin n) ℚ_[ℓ]}
    (hX_lim : Filter.Tendsto
      (fun j : ℕ => ((ℓ : ℚ_[ℓ]) ^ j)⁻¹ • ((iotaQℓ n ℓ (g ^ (ℓ ^ j))).val - 1))
      Filter.atTop (nhds X))
    (hComm : ∀ Y ∈ W, X * Y - Y * X ∈ U) :
    ∀ Y ∈ W, (iotaQℓ n ℓ g).val * Y * (iotaQℓ n ℓ g).inv - Y ∈ U := by
  let D : Module.End ℚ_[ℓ] (Matrix (Fin n) (Fin n) ℚ_[ℓ]) :=
    { toFun := fun M => (iotaQℓ n ℓ g).val * M * (iotaQℓ n ℓ g).inv - M
      map_add' := fun M₁ M₂ => by rw [mul_add, add_mul]; abel
      map_smul' := fun c M => by simp [smul_sub] }
  have hD_pres_W : ∀ Y ∈ W, D Y ∈ W := fun Y hY => W.sub_mem (hW_stab Y hY) hY
  have hD_pow_pres_W : ∀ k : ℕ, ∀ Y ∈ W, (D ^ k) Y ∈ W := by
    intro k
    induction k with
    | zero => intro Y hY; simpa using hY
    | succ k ih =>
      intro Y hY
      rw [pow_succ']
      exact hD_pres_W _ (ih Y hY)
  have hAd_pow : ∀ (m : ℕ) (M : Matrix (Fin n) (Fin n) ℚ_[ℓ]),
      (((1 : Module.End ℚ_[ℓ] (Matrix (Fin n) (Fin n) ℚ_[ℓ])) + D) ^ m) M =
        (iotaQℓ n ℓ (g ^ m)).val * M * (iotaQℓ n ℓ (g ^ m)).inv := by
    intro m
    induction m with
    | zero => intro M; simp [map_one]
    | succ m ih =>
      intro M
      have hstep : (((1 : Module.End ℚ_[ℓ] (Matrix (Fin n) (Fin n) ℚ_[ℓ])) + D) ^ (m + 1)) M =
          ((1 : Module.End ℚ_[ℓ] (Matrix (Fin n) (Fin n) ℚ_[ℓ])) + D)
            ((((1 : Module.End ℚ_[ℓ] (Matrix (Fin n) (Fin n) ℚ_[ℓ])) + D) ^ m) M) := by
        rw [pow_succ']; rfl
      rw [hstep, ih M]
      change ((iotaQℓ n ℓ (g ^ m)).val * M * (iotaQℓ n ℓ (g ^ m)).inv) +
        ((iotaQℓ n ℓ g).val * ((iotaQℓ n ℓ (g ^ m)).val * M * (iotaQℓ n ℓ (g ^ m)).inv) *
          (iotaQℓ n ℓ g).inv -
          ((iotaQℓ n ℓ (g ^ m)).val * M * (iotaQℓ n ℓ (g ^ m)).inv)) = _
      rw [add_sub_cancel, pow_succ', map_mul, Units.val_mul]
      have hinv : (iotaQℓ n ℓ g * iotaQℓ n ℓ (g ^ m)).inv =
          (iotaQℓ n ℓ (g ^ m)).inv * (iotaQℓ n ℓ g).inv := rfl
      rw [hinv]
      simp only [Matrix.mul_assoc]
  have hAd_binom : ∀ (m : ℕ) (M : Matrix (Fin n) (Fin n) ℚ_[ℓ]),
      (((1 : Module.End ℚ_[ℓ] (Matrix (Fin n) (Fin n) ℚ_[ℓ])) + D) ^ m) M =
        ∑ i ∈ Finset.range (m + 1), (Nat.choose m i : ℚ_[ℓ]) • ((D ^ i) M) := by
    intro m M
    have hcomm : Commute D (1 : Module.End ℚ_[ℓ] (Matrix (Fin n) (Fin n) ℚ_[ℓ])) :=
      Commute.one_right D
    have hpow : ((1 : Module.End ℚ_[ℓ] (Matrix (Fin n) (Fin n) ℚ_[ℓ])) + D) ^ m =
        ∑ i ∈ Finset.range (m + 1), (Nat.choose m i : ℚ_[ℓ]) • (D ^ i) := by
      rw [add_comm, hcomm.add_pow]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [one_pow, mul_one, ← nsmul_eq_mul', ← Nat.cast_smul_eq_nsmul ℚ_[ℓ]]
    rw [hpow]
    simp [LinearMap.sum_apply, LinearMap.smul_apply]
  intro Y₀ hY₀
  by_contra hnot
  have hex_f : ∃ f : Matrix (Fin n) (Fin n) ℚ_[ℓ] →ₗ[ℚ_[ℓ]] ℚ_[ℓ],
      (∀ Z ∈ U, f Z = 0) ∧ f (D Y₀) ≠ 0 := by
    by_contra hall
    push Not at hall
    exact hnot (mem_submodule_of_forall_dual_eq_zero U (D Y₀) hall)
  rcases hex_f with ⟨f, hf_U, hf_Y₀⟩
  let K_set : Set ℤ := { k : ℤ | ∃ Y ∈ W, MatNormLe Y 1 ∧ ‖f (D Y)‖ = (ℓ : ℝ) ^ k }
  have hK_nonempty : K_set.Nonempty := by
    by_cases hn : n = 0
    · subst hn
      have h0 : D Y₀ = 0 := by ext i; exact i.elim0
      rw [h0, map_zero] at hf_Y₀
      exact (hf_Y₀ rfl).elim
    have : Nonempty (Fin n) := ⟨⟨0, Nat.pos_of_ne_zero hn⟩⟩
    let i0 : Fin n := Classical.arbitrary (Fin n)
    let B0 : ℝ := Finset.univ.sup' ⟨(i0, i0), Finset.mem_univ _⟩
      (fun p : Fin n × Fin n => ‖Y₀ p.1 p.2‖)
    rcases exists_nat_gt B0 with ⟨r, hr⟩
    have hB0_le : B0 ≤ (ℓ : ℝ) ^ (r : ℤ) := by
      have h1 : (r : ℝ) ≤ (ℓ : ℝ) ^ r := by
        have h2 : r ≤ 2 ^ r := Nat.le_of_lt Nat.lt_two_pow_self
        have h3 : 2 ^ r ≤ ℓ ^ r := Nat.pow_le_pow_left (Fact.out : ℓ.Prime).two_le r
        exact_mod_cast h2.trans h3
      rw [zpow_natCast]
      exact hr.le.trans h1
    let Y₁ := ((ℓ : ℚ_[ℓ]) ^ r) • Y₀
    have hY₁_W : Y₁ ∈ W := W.smul_mem _ hY₀
    have hY₁_norm : MatNormLe Y₁ 1 := by
      intro a b
      change ‖((ℓ : ℚ_[ℓ]) ^ r) * Y₀ a b‖ ≤ 1
      rw [norm_mul, Padic.norm_p_pow]
      have hab : ‖Y₀ a b‖ ≤ (ℓ : ℝ) ^ (r : ℤ) :=
        (Finset.le_sup' (f := fun p : Fin n × Fin n => ‖Y₀ p.1 p.2‖)
          (Finset.mem_univ (a, b))).trans hB0_le
      have hmul := mul_le_mul_of_nonneg_left hab
        (zpow_nonneg (prime_cast_pos (ℓ := ℓ)).le (-(r : ℤ)))
      rw [← zpow_add₀ prime_cast_pos.ne', neg_add_cancel, zpow_zero] at hmul
      exact hmul
    have hfY₁_ne : f (D Y₁) ≠ 0 := by
      have hrew : f (D Y₁) = ((ℓ : ℚ_[ℓ]) ^ r) * f (D Y₀) := by
        simp [Y₁, map_smul, smul_eq_mul]
      rw [hrew]
      exact mul_ne_zero (pow_ne_zero r padic_p_ne_zero) hf_Y₀
    refine ⟨-(f (D Y₁)).valuation, Y₁, hY₁_W, hY₁_norm,
      Padic.norm_eq_zpow_neg_valuation hfY₁_ne⟩
  have hK_bdd : BddAbove K_set := by
    let C_sum : ℝ := ∑ p : Fin n × Fin n, ‖f (D (Matrix.single p.1 p.2 (1 : ℚ_[ℓ])))‖
    rcases exists_nat_gt C_sum with ⟨M, hM⟩
    have hC_le : C_sum ≤ (ℓ : ℝ) ^ (M : ℤ) := by
      have h1 : (M : ℝ) ≤ (ℓ : ℝ) ^ M := by
        have h2 : M ≤ 2 ^ M := Nat.le_of_lt Nat.lt_two_pow_self
        have h3 : 2 ^ M ≤ ℓ ^ M := Nat.pow_le_pow_left (Fact.out : ℓ.Prime).two_le M
        exact_mod_cast h2.trans h3
      rw [zpow_natCast]
      exact hM.le.trans h1
    refine ⟨(M : ℤ), ?_⟩
    rintro k ⟨Y, _, hY_norm, hk_eq⟩
    have hY_expand : Y = ∑ p : Fin n × Fin n, Y p.1 p.2 • Matrix.single p.1 p.2 (1 : ℚ_[ℓ]) := by
      ext a b
      rw [Matrix.sum_apply]
      rw [Finset.sum_eq_single (a, b)]
      · simp [Matrix.single]
      · intro p _ hp
        simp only [Matrix.smul_apply, smul_eq_mul, Matrix.single, Matrix.of_apply]
        split_ifs with h
        · exact (hp (Prod.ext h.1 h.2)).elim
        · simp
      · intro h; exact (h (Finset.mem_univ _)).elim
    have hnorm_le : ‖f (D Y)‖ ≤ C_sum := by
      conv_lhs => rw [hY_expand, map_sum, map_sum]
      refine (norm_sum_le _ _).trans ?_
      refine Finset.sum_le_sum fun p _ => ?_
      rw [map_smul, map_smul, norm_smul]
      simpa using mul_le_mul_of_nonneg_right (hY_norm p.1 p.2) (norm_nonneg _)
    rw [hk_eq] at hnorm_le
    exact (zpow_le_zpow_iff_right₀ prime_cast_gt_one).mp (hnorm_le.trans hC_le)
  rcases Int.exists_greatest_of_bdd (by
    rcases hK_bdd with ⟨M, hM⟩
    exact ⟨M, fun k hk => hM hk⟩) hK_nonempty with
    ⟨k_max, ⟨Y, hY_W, hY_norm, hY_max⟩, hmax_prop⟩
  have hf_Di_le : ∀ i : ℕ, 2 ≤ i →
      ‖f ((D ^ i) Y)‖ ≤ (ℓ : ℝ) ^ (k_max - 2 * ((i - 1 : ℕ) : ℤ)) := by
    intro i hi
    let Z := ((ℓ : ℚ_[ℓ]) ^ (2 * (i - 1)))⁻¹ • ((D ^ (i - 1)) Y)
    have hZ_W : Z ∈ W := W.smul_mem _ (hD_pow_pres_W (i - 1) Y hY_W)
    have hZ_norm : MatNormLe Z 1 := by
      have h1 := matNormLe_adSub_iter hg2 D (fun _ => rfl) (i - 1) Y 1 zero_le_one hY_norm
      rw [mul_one] at h1
      have h2 := matNormLe_smul ((ℓ : ℚ_[ℓ]) ^ (2 * (i - 1)))⁻¹ h1
      rw [norm_padic_p_pow_inv, ← zpow_add₀ prime_cast_pos.ne'] at h2
      refine matNormLe_mono h2 ?_
      apply le_of_eq
      have hexp : ((2 * (i - 1) : ℕ) : ℤ) + -(2 * ((i - 1 : ℕ) : ℤ)) = 0 := by push_cast; ring
      rw [hexp, zpow_zero]
    have hDZ_eq : D Z = ((ℓ : ℚ_[ℓ]) ^ (2 * (i - 1)))⁻¹ • ((D ^ i) Y) := by
      simp only [Z, map_smul]
      congr 1
      have hi_eq : i = (i - 1) + 1 := (Nat.sub_add_cancel (by omega)).symm
      conv_rhs => rw [hi_eq, pow_succ']
      rfl
    have hnorm_DZ : ‖f (D Z)‖ ≤ (ℓ : ℝ) ^ k_max := by
      by_cases hz : f (D Z) = 0
      · rw [hz, norm_zero]; exact zpow_nonneg prime_cast_pos.le _
      · have hk_mem : -(f (D Z)).valuation ∈ K_set :=
          ⟨Z, hZ_W, hZ_norm, Padic.norm_eq_zpow_neg_valuation hz⟩
        rw [Padic.norm_eq_zpow_neg_valuation hz]
        exact zpow_le_zpow_right₀ prime_cast_gt_one.le (hmax_prop _ hk_mem)
    rw [hDZ_eq, map_smul, norm_smul, norm_padic_p_pow_inv] at hnorm_DZ
    have hmul := mul_le_mul_of_nonneg_left hnorm_DZ
      (zpow_nonneg (prime_cast_pos (ℓ := ℓ)).le (-(2 * ((i - 1 : ℕ) : ℤ))))
    rw [← mul_assoc, ← zpow_add₀ prime_cast_pos.ne'] at hmul
    have hzero : -(2 * ((i - 1 : ℕ) : ℤ)) + ((2 * (i - 1) : ℕ) : ℤ) = 0 := by push_cast; ring
    rw [hzero, zpow_zero, one_mul, ← zpow_add₀ prime_cast_pos.ne'] at hmul
    convert hmul using 2; ring
  have hnorm_const : ∀ j : ℕ, 1 ≤ j →
      ‖f (((ℓ : ℚ_[ℓ]) ^ j)⁻¹ •
        ((iotaQℓ n ℓ (g ^ (ℓ ^ j))).val * Y * (iotaQℓ n ℓ (g ^ (ℓ ^ j))).inv - Y))‖ =
      (ℓ : ℝ) ^ k_max := by
    intro j hj
    have hm2 : 2 ≤ ℓ ^ j :=
      (Fact.out : ℓ.Prime).two_le.trans (Nat.le_self_pow (by omega) ℓ)
    have hsplit :
        ((ℓ : ℚ_[ℓ]) ^ j)⁻¹ •
          ((iotaQℓ n ℓ (g ^ (ℓ ^ j))).val * Y * (iotaQℓ n ℓ (g ^ (ℓ ^ j))).inv - Y) =
        D Y + ∑ i ∈ (Finset.range (ℓ ^ j + 1)).filter (2 ≤ ·),
          (((ℓ : ℚ_[ℓ]) ^ j)⁻¹ * (Nat.choose (ℓ ^ j) i : ℚ_[ℓ])) • ((D ^ i) Y) := by
      rw [← hAd_pow (ℓ ^ j) Y, hAd_binom (ℓ ^ j) Y, sum_range_split_two _ (ℓ ^ j) hm2]
      simp only [Nat.choose_zero_right, Nat.cast_one, pow_zero, one_smul,
        Nat.choose_one_right, pow_one, Nat.cast_pow]
      change ((ℓ : ℚ_[ℓ]) ^ j)⁻¹ • (Y + ((ℓ : ℚ_[ℓ]) ^ j) • D Y +
        ∑ i ∈ (Finset.range (ℓ ^ j + 1)).filter (2 ≤ ·),
          (Nat.choose (ℓ ^ j) i : ℚ_[ℓ]) • (D ^ i) Y - Y) = _
      rw [add_assoc Y, add_sub_cancel_left, smul_add, smul_smul,
        inv_mul_cancel₀ (pow_ne_zero j padic_p_ne_zero), one_smul, Finset.smul_sum]
      congr 1
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [smul_smul]
    rw [hsplit, map_add, map_sum]
    set R_j : ℚ_[ℓ] := ∑ i ∈ (Finset.range (ℓ ^ j + 1)).filter (2 ≤ ·),
      f ((((ℓ : ℚ_[ℓ]) ^ j)⁻¹ * (Nat.choose (ℓ ^ j) i : ℚ_[ℓ])) • (D ^ i) Y)
    have hR_lt : ‖R_j‖ < (ℓ : ℝ) ^ k_max := by
      have hR_le : ‖R_j‖ ≤ (ℓ : ℝ) ^ (k_max - 1) := by
        refine padic_norm_sum_le _ _ _ (zpow_nonneg prime_cast_pos.le _) ?_
        intro i hi
        have hi2 : 2 ≤ i := (Finset.mem_filter.mp hi).2
        rw [map_smul, norm_smul]
        have h1 := norm_inv_pow_mul_choose_le (ℓ := ℓ) j i hi2
        have h2 := hf_Di_le i hi2
        refine (mul_le_mul h1 h2 (norm_nonneg _) (zpow_nonneg prime_cast_pos.le _)).trans ?_
        rw [← zpow_add₀ prime_cast_pos.ne']
        refine zpow_le_zpow_right₀ prime_cast_gt_one.le ?_
        have hsub1 : (2 * (i - 1) - 1 : ℕ) + 1 = 2 * (i - 1) := by omega
        omega
      exact hR_le.trans_lt (zpow_lt_zpow_right₀ prime_cast_gt_one (by omega))
    have hge : ‖f (D Y)‖ ≤ ‖f (D Y) + R_j‖ := by
      have htri : ‖f (D Y)‖ ≤ max ‖f (D Y) + R_j‖ ‖-R_j‖ := by
        have hrew : f (D Y) = (f (D Y) + R_j) + (-R_j) := by ring
        conv_lhs => rw [hrew]
        exact Padic.nonarchimedean _ _
      rw [norm_neg] at htri
      rcases le_max_iff.mp htri with h1 | h2
      · exact h1
      · rw [hY_max] at h2; exact (not_lt.mpr h2 hR_lt).elim
    have hle : ‖f (D Y) + R_j‖ ≤ ‖f (D Y)‖ :=
      (Padic.nonarchimedean _ _).trans (max_le le_rfl (by rw [hY_max]; exact hR_lt.le))
    rw [le_antisymm hle hge, hY_max]
  have hdiff_lim := tendsto_adjoint_diff_of_tangent (fun j => (ℓ : ℚ_[ℓ]) ^ j)
    (fun j => iotaQℓ n ℓ (g ^ (ℓ ^ j))) X Y
    (fun j => pow_ne_zero j padic_p_ne_zero)
    (by
      rw [tendsto_zero_iff_norm_tendsto_zero]
      refine (tendsto_prime_zpow_neg (ℓ := ℓ) 0).congr fun j => ?_
      rw [zero_sub, Padic.norm_p_pow])
    hX_lim
  have hf_cont : Continuous f := f.continuous_of_finiteDimensional
  have hf_lim : Filter.Tendsto
      (fun j : ℕ => ‖f (((ℓ : ℚ_[ℓ]) ^ j)⁻¹ •
        ((iotaQℓ n ℓ (g ^ (ℓ ^ j))).val * Y * (iotaQℓ n ℓ (g ^ (ℓ ^ j))).inv - Y))‖)
      Filter.atTop (nhds 0) := by
    have h1 := ((hf_cont.tendsto _).comp hdiff_lim).norm
    rwa [hf_U _ (hComm Y hY_W), norm_zero] at h1
  have hev_lt := hf_lim.eventually (gt_mem_nhds (zpow_pos (prime_cast_pos (ℓ := ℓ)) k_max))
  rw [Filter.eventually_atTop] at hev_lt
  rcases hev_lt with ⟨N, hN⟩
  have hlt := hN (max N 1) (le_max_left N 1)
  rw [hnorm_const (max N 1) (le_max_right N 1)] at hlt
  exact lt_irrefl _ hlt

/-- **Proves Universal `hZeroDiff_openKer` Directly (Zero Local-Chart Hypothesis, All Primes Including `ℓ = 2`):**
For ANY subgroup `H ≤ GL_n(ℤ_[ℓ])` (closedness not even needed!) and ANY `H`-stable submodules
`W, U ≤ Mat_n(ℚ_[ℓ])`, if `[tangentLieSubmodule (H.map iotaQℓ), W] ≤ U`, then
`adQuotKer H W U` contains the depth-2 congruence neighborhood `H ∩ K_2` and is therefore OPEN in `H`. -/
theorem zeroDiff_openKer_of_bracket_le {n ℓ : ℕ} [Fact ℓ.Prime]
    (H : Subgroup (Matrix.GeneralLinearGroup (Fin n) ℤ_[ℓ]))
    (W U : Submodule ℚ_[ℓ] (Matrix (Fin n) (Fin n) ℚ_[ℓ]))
    (hW_stab : ∀ g ∈ H, ∀ Y ∈ W, (iotaQℓ n ℓ g).val * Y * (iotaQℓ n ℓ g).inv ∈ W)
    (hU_stab : ∀ g ∈ H, ∀ Y ∈ U, (iotaQℓ n ℓ g).val * Y * (iotaQℓ n ℓ g).inv ∈ U)
    (hBracket : ∀ X ∈ tangentLieSubmodule (H.map (iotaQℓ n ℓ)), ∀ Y ∈ W, X * Y - Y * X ∈ U) :
    IsOpen (adQuotKer H W U hW_stab hU_stab : Set H) := by
  let U₂ : Set H :=
    { g : H | ∀ p : Fin n × Fin n, ‖(g.1.val - 1) p.1 p.2‖ < (ℓ : ℝ) ^ (-(2 : ℤ)) }
  have hU_open : IsOpen U₂ := by
    have hrew : U₂ = ⋂ p : Fin n × Fin n,
        { g : H | ‖(g.1.val - 1) p.1 p.2‖ < (ℓ : ℝ) ^ (-(2 : ℤ)) } := by
      ext g; simp [U₂]
    rw [hrew]
    refine isOpen_iInter_of_finite fun p => ?_
    have hcont : Continuous (fun g : H => ‖(g.1.val - 1) p.1 p.2‖) := by
      have h1 : Continuous (fun g : H => g.1.val - 1) :=
        (Units.continuous_val.comp continuous_subtype_val).sub continuous_const
      exact continuous_norm.comp (((continuous_apply p.2).comp ((continuous_apply p.1).comp h1)))
    exact isOpen_lt hcont continuous_const
  have h1_mem_U : (1 : H) ∈ U₂ := by
    intro p
    show ‖((1 : Matrix (Fin n) (Fin n) ℤ_[ℓ]) - 1) p.1 p.2‖ < (ℓ : ℝ) ^ (-(2 : ℤ))
    rw [sub_self, Matrix.zero_apply, norm_zero]
    exact zpow_pos prime_cast_pos _
  have hU_sub : U₂ ⊆ (adQuotKer H W U hW_stab hU_stab : Set H) := by
    intro g hg
    have hg2 : MatNormLe ((iotaQℓ n ℓ g.1).val - 1) ((ℓ : ℝ) ^ (-(2 : ℤ))) := by
      intro a b
      have hlt := hg (a, b)
      have hcoe : ((iotaQℓ n ℓ g.1).val - 1) a b = (((g.1.val - 1) a b : ℤ_[ℓ]) : ℚ_[ℓ]) := by
        change (g.1.val a b : ℚ_[ℓ]) - (1 : Matrix (Fin n) (Fin n) ℚ_[ℓ]) a b =
          ((g.1.val a b - (1 : Matrix (Fin n) (Fin n) ℤ_[ℓ]) a b : ℤ_[ℓ]) : ℚ_[ℓ])
        rw [PadicInt.coe_sub]
        by_cases h : a = b <;> simp [Matrix.one_apply, h]
      rw [hcoe, PadicInt.norm_coe]
      exact hlt.le
    rcases exists_padicLogLimit 2 le_rfl g.1 hg2 with ⟨X, hX_lim, _⟩
    have hX_log : X ∈ padicLogSubmodule H :=
      ⟨fun j => g.1 ^ (ℓ ^ j), fun j => H.pow_mem g.2 (ℓ ^ j), hX_lim⟩
    have hX_tan : X ∈ tangentLieSubmodule (H.map (iotaQℓ n ℓ)) :=
      Submodule.subset_span (isTangentTo_of_mem_padicLogSubmodule hX_log)
    exact adSub_mem_of_comm_padicLogLimit_mem W U hg2 (hW_stab g.1 g.2) hX_lim (hBracket X hX_tan)
  have hUnion : (adQuotKer H W U hW_stab hU_stab : Set H) =
      ⋃ k : adQuotKer H W U hW_stab hU_stab, (fun x : H => k.1 * x) '' U₂ := by
    ext g
    simp only [Set.mem_iUnion, Set.mem_image]
    constructor
    · intro hg
      exact ⟨⟨g, hg⟩, 1, h1_mem_U, mul_one g⟩
    · rintro ⟨⟨k, hk⟩, u, hu, rfl⟩
      exact (adQuotKer H W U hW_stab hU_stab).mul_mem hk (hU_sub hu)
  rw [hUnion]
  exact isOpen_iUnion fun k => (Homeomorph.mulLeft k.1).isOpenMap _ hU_open

/-- Strengthened 1-point `ℓ`-power logarithm bound (`λ(g) ≡ g - 1 mod ℓ^(2d - 1)` for `d ≥ 2`). -/
theorem exists_padicLogLimit_strong {n ℓ : ℕ} [Fact ℓ.Prime]
    (d : ℕ) (hd : 2 ≤ d)
    (g : Matrix.GeneralLinearGroup (Fin n) ℤ_[ℓ])
    (hg : MatNormLe ((iotaQℓ n ℓ g).val - 1) ((ℓ : ℝ) ^ (-(d : ℤ)))) :
    ∃ X : Matrix (Fin n) (Fin n) ℚ_[ℓ],
      Filter.Tendsto
        (fun j : ℕ => ((ℓ : ℚ_[ℓ]) ^ j)⁻¹ • ((iotaQℓ n ℓ (g ^ (ℓ ^ j))).val - 1))
        Filter.atTop (nhds X) ∧
      MatNormLe (X - ((iotaQℓ n ℓ g).val - 1)) ((ℓ : ℝ) ^ (-((2 * d - 1 : ℕ) : ℤ))) := by
  let XSeq : ℕ → Matrix (Fin n) (Fin n) ℚ_[ℓ] :=
    fun j => ((ℓ : ℚ_[ℓ]) ^ j)⁻¹ • ((iotaQℓ n ℓ (g ^ (ℓ ^ j))).val - 1)
  have hstep : ∀ j : ℕ,
      MatNormLe (XSeq j) ((ℓ : ℝ) ^ (-(d : ℤ))) ∧
      MatNormLe (XSeq (j + 1) - XSeq j) ((ℓ : ℝ) ^ (-((j + (2 * d - 1) : ℕ) : ℤ))) := by
    have hmain : ∀ j : ℕ, MatNormLe (XSeq j) ((ℓ : ℝ) ^ (-(d : ℤ))) →
        MatNormLe (XSeq (j + 1) - XSeq j) ((ℓ : ℝ) ^ (-((j + (2 * d - 1) : ℕ) : ℤ))) := by
      intro j hj
      set U : Matrix (Fin n) (Fin n) ℚ_[ℓ] := (iotaQℓ n ℓ (g ^ (ℓ ^ j))).val - 1
      have hU_norm : MatNormLe U ((ℓ : ℝ) ^ (-((j + d : ℕ) : ℤ))) := by
        have hrew : U = ((ℓ : ℚ_[ℓ]) ^ j) • XSeq j := by
          simp only [XSeq, U]
          rw [smul_smul, mul_inv_cancel₀ (pow_ne_zero j padic_p_ne_zero), one_smul]
        rw [hrew]
        have h1 := matNormLe_smul ((ℓ : ℚ_[ℓ]) ^ j) hj
        rw [Padic.norm_p_pow, ← zpow_add₀ prime_cast_pos.ne'] at h1
        refine matNormLe_mono h1 (le_of_eq ?_)
        congr 1; omega
      have hnext_val : (iotaQℓ n ℓ (g ^ (ℓ ^ (j + 1)))).val = (1 + U) ^ ℓ := by
        rw [pow_succ, pow_mul, map_pow, Units.val_pow_eq_pow_val]
        simp [U]
      have hdiff_eq : XSeq (j + 1) - XSeq j =
          ∑ k ∈ (Finset.range (ℓ + 1)).filter (2 ≤ ·),
            (((ℓ : ℚ_[ℓ]) ^ (j + 1))⁻¹ * (Nat.choose ℓ k : ℚ_[ℓ])) • (U ^ k) := by
        have hp2 : 2 ≤ ℓ := (Fact.out : ℓ.Prime).two_le
        simp only [XSeq]
        rw [hnext_val, padic_one_add_pow, sum_range_split_two _ ℓ hp2]
        simp only [Nat.choose_zero_right, Nat.cast_one, pow_zero, one_smul,
          Nat.choose_one_right, pow_one]
        rw [add_assoc, add_sub_cancel_left, smul_add, smul_smul]
        have hlin : ((ℓ : ℚ_[ℓ]) ^ (j + 1))⁻¹ * (ℓ : ℚ_[ℓ]) = ((ℓ : ℚ_[ℓ]) ^ j)⁻¹ := by
          rw [pow_succ, mul_inv, mul_assoc, inv_mul_cancel₀ padic_p_ne_zero, mul_one]
        rw [hlin, add_sub_cancel_left, Finset.smul_sum]
        refine Finset.sum_congr rfl fun k _ => ?_
        rw [smul_smul]
      rw [hdiff_eq]
      refine matNormLe_sum _ _ ((ℓ : ℝ) ^ (-((j + (2 * d - 1) : ℕ) : ℤ)))
        (zpow_nonneg prime_cast_pos.le _) ?_
      intro k hk
      have hk2 : 2 ≤ k := (Finset.mem_filter.mp hk).2
      have hUk := matNormLe_pow hU_norm (zpow_nonneg prime_cast_pos.le _) k (by omega)
      have hterm := matNormLe_smul (((ℓ : ℚ_[ℓ]) ^ (j + 1))⁻¹ * (Nat.choose ℓ k : ℚ_[ℓ])) hUk
      refine matNormLe_mono hterm ?_
      have hcoeff : ‖((ℓ : ℚ_[ℓ]) ^ (j + 1))⁻¹ * (Nat.choose ℓ k : ℚ_[ℓ])‖ ≤
          (ℓ : ℝ) ^ ((j + 1 : ℕ) : ℤ) := by
        rw [norm_mul, norm_padic_p_pow_inv]
        have hle := mul_le_mul_of_nonneg_left (padic_norm_natCast_le_one (ℓ := ℓ) (Nat.choose ℓ k))
          (zpow_nonneg (prime_cast_pos (ℓ := ℓ)).le ((j + 1 : ℕ) : ℤ))
        rwa [mul_one] at hle
      have h1 : ‖((ℓ : ℚ_[ℓ]) ^ (j + 1))⁻¹ * (Nat.choose ℓ k : ℚ_[ℓ])‖ *
          ((ℓ : ℝ) ^ (-((j + d : ℕ) : ℤ))) ^ k ≤
          (ℓ : ℝ) ^ ((j + 1 : ℕ) : ℤ) * (ℓ : ℝ) ^ ((-((j + d : ℕ) : ℤ)) * (k : ℤ)) := by
        rw [← zpow_natCast ((ℓ : ℝ) ^ _), ← zpow_mul]
        exact mul_le_mul_of_nonneg_right hcoeff (zpow_nonneg prime_cast_pos.le _)
      refine h1.trans ?_
      rw [← zpow_add₀ prime_cast_pos.ne']
      refine zpow_le_zpow_right₀ prime_cast_gt_one.le ?_
      have hk2' : (2 : ℤ) ≤ (k : ℤ) := by omega
      have h2d : ((2 * d - 1 : ℕ) : ℤ) = 2 * (d : ℤ) - 1 := by omega
      push_cast
      rw [h2d]
      nlinarith
    have hind : ∀ j : ℕ, MatNormLe (XSeq j) ((ℓ : ℝ) ^ (-(d : ℤ))) := by
      intro j
      induction j with
      | zero => simpa [XSeq] using hg
      | succ j ih =>
        have hdiff := hmain j ih
        have hdiff' : MatNormLe (XSeq (j + 1) - XSeq j) ((ℓ : ℝ) ^ (-(d : ℤ))) :=
          matNormLe_mono hdiff (zpow_le_zpow_right₀ prime_cast_gt_one.le (by omega))
        have hrew : XSeq (j + 1) = XSeq j + (XSeq (j + 1) - XSeq j) := by abel
        rw [hrew]
        exact matNormLe_add ih hdiff'
    exact fun j => ⟨hind j, hmain j (hind j)⟩
  rcases exists_padicLogLimit d hd g hg with ⟨X, hX_lim, _⟩
  have hdiff_le : ∀ j : ℕ, MatNormLe (XSeq j - XSeq 0) ((ℓ : ℝ) ^ (-((2 * d - 1 : ℕ) : ℤ))) := by
    intro j
    induction j with
    | zero => rw [sub_self]; exact matNormLe_zero (zpow_nonneg prime_cast_pos.le _)
    | succ j ih =>
      have hrew : XSeq (j + 1) - XSeq 0 = (XSeq (j + 1) - XSeq j) + (XSeq j - XSeq 0) := by abel
      rw [hrew]
      have h1 : MatNormLe (XSeq (j + 1) - XSeq j) ((ℓ : ℝ) ^ (-((2 * d - 1 : ℕ) : ℤ))) :=
        matNormLe_mono (hstep j).2 (zpow_le_zpow_right₀ prime_cast_gt_one.le (by omega))
      exact matNormLe_add h1 ih
  refine ⟨X, hX_lim, ?_⟩
  intro i k
  have h0 : XSeq 0 i k = ((iotaQℓ n ℓ g).val - 1) i k := by simp [XSeq]
  have hcomp : Filter.Tendsto (fun j : ℕ => XSeq j i k - XSeq 0 i k)
      Filter.atTop (nhds (X i k - ((iotaQℓ n ℓ g).val - 1) i k)) := by
    rw [← h0]
    exact ((tendsto_matrix_iff.mp hX_lim) i k).sub tendsto_const_nhds
  exact le_of_tendsto hcomp.norm (Filter.Eventually.of_forall fun j => by
    simpa [Matrix.sub_apply] using hdiff_le j i k)

/-- Ultrametric difference of matrix powers: `‖A^k - B^k‖ ≤ ‖A - B‖ * r^(k - 1)` when `‖A‖, ‖B‖ ≤ r`. -/
private lemma matNormLe_pow_sub_pow {n ℓ : ℕ} [Fact ℓ.Prime]
    {A B : Matrix (Fin n) (Fin n) ℚ_[ℓ]} {r s : ℝ}
    (hA : MatNormLe A r) (hB : MatNormLe B r) (hAB : MatNormLe (A - B) s)
    (hr : 0 ≤ r) (hs : 0 ≤ s) :
    ∀ k : ℕ, 1 ≤ k → MatNormLe (A ^ k - B ^ k) (s * r ^ (k - 1)) := by
  intro k hk
  induction k with
  | zero => omega
  | succ m ih =>
    cases m with
    | zero => simpa using hAB
    | succ m' =>
      have hm1 : 1 ≤ m' + 1 := Nat.succ_le_succ (Nat.zero_le _)
      have hrew : A ^ (m' + 2) - B ^ (m' + 2) =
          (A ^ (m' + 1) - B ^ (m' + 1)) * A + (B ^ (m' + 1)) * (A - B) := by
        rw [pow_succ, pow_succ, sub_mul, mul_sub]; abel
      rw [hrew]
      have h1 := matNormLe_mul (ih hm1) hA (mul_nonneg hs (pow_nonneg hr _)) hr
      have h1' : MatNormLe ((A ^ (m' + 1) - B ^ (m' + 1)) * A) (s * r ^ (m' + 1)) := by
        refine matNormLe_mono h1 (le_of_eq ?_)
        rw [Nat.add_sub_cancel, mul_assoc, ← pow_succ]
      have h2 := matNormLe_mul (matNormLe_pow hB hr (m' + 1) hm1) hAB (pow_nonneg hr _) hs
      have h2' : MatNormLe (B ^ (m' + 1) * (A - B)) (s * r ^ (m' + 1)) := by
        refine matNormLe_mono h2 (le_of_eq (mul_comm _ _))
      exact matNormLe_add h1' h2'

/-- **Two-Point Estimate for `λ(g) = lim_j (g^(ℓ^j) - 1) / ℓ^j` (Works for ALL Primes Including `ℓ = 2`):**
For `g, h ∈ K_2` with `g - h ≡ 0 mod ℓ^d` (`d ≥ 2`), `λ(g) - λ(h) ≡ g - h mod ℓ^(d + 1)`. -/
theorem padicLogLimit_two_point {n ℓ : ℕ} [Fact ℓ.Prime]
    (d : ℕ) (_hd : 2 ≤ d)
    (g h : Matrix.GeneralLinearGroup (Fin n) ℤ_[ℓ])
    (hg2 : MatNormLe ((iotaQℓ n ℓ g).val - 1) ((ℓ : ℝ) ^ (-(2 : ℤ))))
    (hh2 : MatNormLe ((iotaQℓ n ℓ h).val - 1) ((ℓ : ℝ) ^ (-(2 : ℤ))))
    (hgh : MatNormLe ((iotaQℓ n ℓ g).val - (iotaQℓ n ℓ h).val) ((ℓ : ℝ) ^ (-(d : ℤ))))
    {Xg Xh : Matrix (Fin n) (Fin n) ℚ_[ℓ]}
    (hXg : Filter.Tendsto
      (fun j : ℕ => ((ℓ : ℚ_[ℓ]) ^ j)⁻¹ • ((iotaQℓ n ℓ (g ^ (ℓ ^ j))).val - 1))
      Filter.atTop (nhds Xg))
    (hXh : Filter.Tendsto
      (fun j : ℕ => ((ℓ : ℚ_[ℓ]) ^ j)⁻¹ • ((iotaQℓ n ℓ (h ^ (ℓ ^ j))).val - 1))
      Filter.atTop (nhds Xh)) :
    MatNormLe ((Xg - Xh) - ((iotaQℓ n ℓ g).val - (iotaQℓ n ℓ h).val))
      ((ℓ : ℝ) ^ (-((d + 1 : ℕ) : ℤ))) := by
  let XgSeq : ℕ → Matrix (Fin n) (Fin n) ℚ_[ℓ] :=
    fun j => ((ℓ : ℚ_[ℓ]) ^ j)⁻¹ • ((iotaQℓ n ℓ (g ^ (ℓ ^ j))).val - 1)
  let XhSeq : ℕ → Matrix (Fin n) (Fin n) ℚ_[ℓ] :=
    fun j => ((ℓ : ℚ_[ℓ]) ^ j)⁻¹ • ((iotaQℓ n ℓ (h ^ (ℓ ^ j))).val - 1)
  have h1pt : ∀ (u : Matrix.GeneralLinearGroup (Fin n) ℤ_[ℓ]),
      MatNormLe ((iotaQℓ n ℓ u).val - 1) ((ℓ : ℝ) ^ (-(2 : ℤ))) →
      ∀ j : ℕ, MatNormLe ((iotaQℓ n ℓ (u ^ (ℓ ^ j))).val - 1) ((ℓ : ℝ) ^ (-((j + 2 : ℕ) : ℤ))) := by
    intro u hu2 j
    have hind : ∀ t : ℕ, MatNormLe (((ℓ : ℚ_[ℓ]) ^ t)⁻¹ • ((iotaQℓ n ℓ (u ^ (ℓ ^ t))).val - 1))
        ((ℓ : ℝ) ^ (-(2 : ℤ))) := by
      intro t
      induction t with
      | zero => simpa using hu2
      | succ t ih =>
        set U := (iotaQℓ n ℓ (u ^ (ℓ ^ t))).val - 1
        have hU : MatNormLe U ((ℓ : ℝ) ^ (-((t + 2 : ℕ) : ℤ))) := by
          have hrew : U = ((ℓ : ℚ_[ℓ]) ^ t) • (((ℓ : ℚ_[ℓ]) ^ t)⁻¹ • U) := by
            rw [smul_smul, mul_inv_cancel₀ (pow_ne_zero t padic_p_ne_zero), one_smul]
          rw [hrew]
          have h1 := matNormLe_smul ((ℓ : ℚ_[ℓ]) ^ t) ih
          rw [Padic.norm_p_pow, ← zpow_add₀ prime_cast_pos.ne'] at h1
          exact matNormLe_mono h1 (le_of_eq (by congr 1; omega))
        have hnext : (iotaQℓ n ℓ (u ^ (ℓ ^ (t + 1)))).val = (1 + U) ^ ℓ := by
          rw [pow_succ, pow_mul, map_pow, Units.val_pow_eq_pow_val]; simp [U]
        have hdiff : ((ℓ : ℚ_[ℓ]) ^ (t + 1))⁻¹ • ((iotaQℓ n ℓ (u ^ (ℓ ^ (t + 1)))).val - 1) -
            ((ℓ : ℚ_[ℓ]) ^ t)⁻¹ • U =
            ∑ k ∈ (Finset.range (ℓ + 1)).filter (2 ≤ ·),
              (((ℓ : ℚ_[ℓ]) ^ (t + 1))⁻¹ * (Nat.choose ℓ k : ℚ_[ℓ])) • (U ^ k) := by
          rw [hnext, padic_one_add_pow, sum_range_split_two _ ℓ (Fact.out : ℓ.Prime).two_le]
          simp only [Nat.choose_zero_right, Nat.cast_one, pow_zero, one_smul,
            Nat.choose_one_right, pow_one]
          rw [add_assoc, add_sub_cancel_left, smul_add, smul_smul]
          have hlin : ((ℓ : ℚ_[ℓ]) ^ (t + 1))⁻¹ * (ℓ : ℚ_[ℓ]) = ((ℓ : ℚ_[ℓ]) ^ t)⁻¹ := by
            rw [pow_succ, mul_inv, mul_assoc, inv_mul_cancel₀ padic_p_ne_zero, mul_one]
          rw [hlin, add_sub_cancel_left, Finset.smul_sum]
          refine Finset.sum_congr rfl fun k _ => by rw [smul_smul]
        have hdiff_le : MatNormLe
            (((ℓ : ℚ_[ℓ]) ^ (t + 1))⁻¹ • ((iotaQℓ n ℓ (u ^ (ℓ ^ (t + 1)))).val - 1) -
              ((ℓ : ℚ_[ℓ]) ^ t)⁻¹ • U) ((ℓ : ℝ) ^ (-(2 : ℤ))) := by
          rw [hdiff]
          refine matNormLe_sum _ _ _ (zpow_nonneg prime_cast_pos.le _) ?_
          intro k hk
          have hk2 : 2 ≤ k := (Finset.mem_filter.mp hk).2
          have hUk := matNormLe_pow hU (zpow_nonneg prime_cast_pos.le _) k (by omega)
          refine matNormLe_mono (matNormLe_smul _ hUk) ?_
          have hcoeff : ‖((ℓ : ℚ_[ℓ]) ^ (t + 1))⁻¹ * (Nat.choose ℓ k : ℚ_[ℓ])‖ ≤
              (ℓ : ℝ) ^ ((t + 1 : ℕ) : ℤ) := by
            rw [norm_mul, norm_padic_p_pow_inv]
            have hle := mul_le_mul_of_nonneg_left (padic_norm_natCast_le_one (ℓ := ℓ) (Nat.choose ℓ k))
              (zpow_nonneg (prime_cast_pos (ℓ := ℓ)).le ((t + 1 : ℕ) : ℤ))
            rwa [mul_one] at hle
          have h1 : ‖((ℓ : ℚ_[ℓ]) ^ (t + 1))⁻¹ * (Nat.choose ℓ k : ℚ_[ℓ])‖ *
              ((ℓ : ℝ) ^ (-((t + 2 : ℕ) : ℤ))) ^ k ≤
              (ℓ : ℝ) ^ ((t + 1 : ℕ) : ℤ) * (ℓ : ℝ) ^ ((-((t + 2 : ℕ) : ℤ)) * (k : ℤ)) := by
            rw [← zpow_natCast ((ℓ : ℝ) ^ _), ← zpow_mul]
            exact mul_le_mul_of_nonneg_right hcoeff (zpow_nonneg prime_cast_pos.le _)
          refine h1.trans ?_
          rw [← zpow_add₀ prime_cast_pos.ne']
          refine zpow_le_zpow_right₀ prime_cast_gt_one.le ?_
          have hk2' : (2 : ℤ) ≤ (k : ℤ) := by omega
          push_cast; nlinarith
        have hrew : ((ℓ : ℚ_[ℓ]) ^ (t + 1))⁻¹ • ((iotaQℓ n ℓ (u ^ (ℓ ^ (t + 1)))).val - 1) =
            ((ℓ : ℚ_[ℓ]) ^ t)⁻¹ • U +
            (((ℓ : ℚ_[ℓ]) ^ (t + 1))⁻¹ • ((iotaQℓ n ℓ (u ^ (ℓ ^ (t + 1)))).val - 1) -
              ((ℓ : ℚ_[ℓ]) ^ t)⁻¹ • U) := by abel
        rw [hrew]
        exact matNormLe_add ih hdiff_le
    have hrew : (iotaQℓ n ℓ (u ^ (ℓ ^ j))).val - 1 =
        ((ℓ : ℚ_[ℓ]) ^ j) • (((ℓ : ℚ_[ℓ]) ^ j)⁻¹ • ((iotaQℓ n ℓ (u ^ (ℓ ^ j))).val - 1)) := by
      rw [smul_smul, mul_inv_cancel₀ (pow_ne_zero j padic_p_ne_zero), one_smul]
    rw [hrew]
    have h1 := matNormLe_smul ((ℓ : ℚ_[ℓ]) ^ j) (hind j)
    rw [Padic.norm_p_pow, ← zpow_add₀ prime_cast_pos.ne'] at h1
    exact matNormLe_mono h1 (le_of_eq (by congr 1; omega))
  have hmain : ∀ j : ℕ, MatNormLe (XgSeq j - XhSeq j) ((ℓ : ℝ) ^ (-(d : ℤ))) →
      MatNormLe ((XgSeq (j + 1) - XhSeq (j + 1)) - (XgSeq j - XhSeq j))
        ((ℓ : ℝ) ^ (-((j + d + 1 : ℕ) : ℤ))) := by
    intro j hj
    set U := (iotaQℓ n ℓ (g ^ (ℓ ^ j))).val - 1
    set V := (iotaQℓ n ℓ (h ^ (ℓ ^ j))).val - 1
    have hU := h1pt g hg2 j
    have hV := h1pt h hh2 j
    have hUV : MatNormLe (U - V) ((ℓ : ℝ) ^ (-((j + d : ℕ) : ℤ))) := by
      have hrew : U - V = ((ℓ : ℚ_[ℓ]) ^ j) • (XgSeq j - XhSeq j) := by
        simp only [XgSeq, XhSeq, U, V]
        rw [← smul_sub, smul_smul, mul_inv_cancel₀ (pow_ne_zero j padic_p_ne_zero), one_smul]
      rw [hrew]
      have h1 := matNormLe_smul ((ℓ : ℚ_[ℓ]) ^ j) hj
      rw [Padic.norm_p_pow, ← zpow_add₀ prime_cast_pos.ne'] at h1
      exact matNormLe_mono h1 (le_of_eq (by congr 1; omega))
    have hstep_of : ∀ (u : Matrix.GeneralLinearGroup (Fin n) ℤ_[ℓ]),
        ((ℓ : ℚ_[ℓ]) ^ (j + 1))⁻¹ • ((iotaQℓ n ℓ (u ^ (ℓ ^ (j + 1)))).val - 1) -
        ((ℓ : ℚ_[ℓ]) ^ j)⁻¹ • ((iotaQℓ n ℓ (u ^ (ℓ ^ j))).val - 1) =
        ∑ k ∈ (Finset.range (ℓ + 1)).filter (2 ≤ ·),
          (((ℓ : ℚ_[ℓ]) ^ (j + 1))⁻¹ * (Nat.choose ℓ k : ℚ_[ℓ])) •
            (((iotaQℓ n ℓ (u ^ (ℓ ^ j))).val - 1) ^ k) := by
      intro u
      have hnext : (iotaQℓ n ℓ (u ^ (ℓ ^ (j + 1)))).val =
          (1 + ((iotaQℓ n ℓ (u ^ (ℓ ^ j))).val - 1)) ^ ℓ := by
        rw [pow_succ, pow_mul, map_pow, Units.val_pow_eq_pow_val]; simp
      rw [hnext, padic_one_add_pow, sum_range_split_two _ ℓ (Fact.out : ℓ.Prime).two_le]
      simp only [Nat.choose_zero_right, Nat.cast_one, pow_zero, one_smul,
        Nat.choose_one_right, pow_one]
      rw [add_assoc, add_sub_cancel_left, smul_add, smul_smul]
      have hlin : ((ℓ : ℚ_[ℓ]) ^ (j + 1))⁻¹ * (ℓ : ℚ_[ℓ]) = ((ℓ : ℚ_[ℓ]) ^ j)⁻¹ := by
        rw [pow_succ, mul_inv, mul_assoc, inv_mul_cancel₀ padic_p_ne_zero, mul_one]
      rw [hlin, add_sub_cancel_left, Finset.smul_sum]
      refine Finset.sum_congr rfl fun k _ => by rw [smul_smul]
    have hdiff_eq : (XgSeq (j + 1) - XhSeq (j + 1)) - (XgSeq j - XhSeq j) =
        ∑ k ∈ (Finset.range (ℓ + 1)).filter (2 ≤ ·),
          (((ℓ : ℚ_[ℓ]) ^ (j + 1))⁻¹ * (Nat.choose ℓ k : ℚ_[ℓ])) • (U ^ k - V ^ k) := by
      have hrew : (XgSeq (j + 1) - XhSeq (j + 1)) - (XgSeq j - XhSeq j) =
          (XgSeq (j + 1) - XgSeq j) - (XhSeq (j + 1) - XhSeq j) := by abel
      rw [hrew, hstep_of g, hstep_of h, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun k _ => by rw [← smul_sub]
    rw [hdiff_eq]
    refine matNormLe_sum _ _ _ (zpow_nonneg prime_cast_pos.le _) ?_
    intro k hk
    have hk2 : 2 ≤ k := (Finset.mem_filter.mp hk).2
    have hpow_diff := matNormLe_pow_sub_pow hU hV hUV
      (zpow_nonneg prime_cast_pos.le _) (zpow_nonneg prime_cast_pos.le _) k (by omega)
    refine matNormLe_mono (matNormLe_smul _ hpow_diff) ?_
    have hcoeff : ‖((ℓ : ℚ_[ℓ]) ^ (j + 1))⁻¹ * (Nat.choose ℓ k : ℚ_[ℓ])‖ ≤
        (ℓ : ℝ) ^ ((j + 1 : ℕ) : ℤ) := by
      rw [norm_mul, norm_padic_p_pow_inv]
      have hle := mul_le_mul_of_nonneg_left (padic_norm_natCast_le_one (ℓ := ℓ) (Nat.choose ℓ k))
        (zpow_nonneg (prime_cast_pos (ℓ := ℓ)).le ((j + 1 : ℕ) : ℤ))
      rwa [mul_one] at hle
    have h1 : ‖((ℓ : ℚ_[ℓ]) ^ (j + 1))⁻¹ * (Nat.choose ℓ k : ℚ_[ℓ])‖ *
        ((ℓ : ℝ) ^ (-((j + d : ℕ) : ℤ)) * ((ℓ : ℝ) ^ (-((j + 2 : ℕ) : ℤ))) ^ (k - 1)) ≤
        (ℓ : ℝ) ^ ((j + 1 : ℕ) : ℤ) *
          ((ℓ : ℝ) ^ (-((j + d : ℕ) : ℤ)) * (ℓ : ℝ) ^ ((-((j + 2 : ℕ) : ℤ)) * ((k - 1 : ℕ) : ℤ))) := by
      rw [← zpow_natCast ((ℓ : ℝ) ^ _), ← zpow_mul]
      exact mul_le_mul_of_nonneg_right hcoeff
        (mul_nonneg (zpow_nonneg prime_cast_pos.le _) (zpow_nonneg prime_cast_pos.le _))
    refine h1.trans ?_
    rw [← zpow_add₀ prime_cast_pos.ne', ← zpow_add₀ prime_cast_pos.ne']
    refine zpow_le_zpow_right₀ prime_cast_gt_one.le ?_
    have hk1 : (1 : ℤ) ≤ ((k - 1 : ℕ) : ℤ) := by omega
    push_cast
    nlinarith
  have hind : ∀ j : ℕ, MatNormLe (XgSeq j - XhSeq j) ((ℓ : ℝ) ^ (-(d : ℤ))) := by
    intro j
    induction j with
    | zero =>
      have h0 : XgSeq 0 - XhSeq 0 = (iotaQℓ n ℓ g).val - (iotaQℓ n ℓ h).val := by
        simp only [XgSeq, XhSeq, pow_zero, pow_one, inv_one, one_smul]; abel
      rwa [h0]
    | succ j ih =>
      have hdiff : MatNormLe ((XgSeq (j + 1) - XhSeq (j + 1)) - (XgSeq j - XhSeq j))
          ((ℓ : ℝ) ^ (-(d : ℤ))) :=
        matNormLe_mono (hmain j ih)
          (zpow_le_zpow_right₀ prime_cast_gt_one.le (by omega))
      have hrew : XgSeq (j + 1) - XhSeq (j + 1) =
          (XgSeq j - XhSeq j) + ((XgSeq (j + 1) - XhSeq (j + 1)) - (XgSeq j - XhSeq j)) := by abel
      rw [hrew]
      exact matNormLe_add ih hdiff
  have htele : ∀ j : ℕ, MatNormLe ((XgSeq j - XhSeq j) - (XgSeq 0 - XhSeq 0))
      ((ℓ : ℝ) ^ (-((d + 1 : ℕ) : ℤ))) := by
    intro j
    induction j with
    | zero => rw [sub_self]; exact matNormLe_zero (zpow_nonneg prime_cast_pos.le _)
    | succ j ih =>
      have hrew : (XgSeq (j + 1) - XhSeq (j + 1)) - (XgSeq 0 - XhSeq 0) =
          ((XgSeq (j + 1) - XhSeq (j + 1)) - (XgSeq j - XhSeq j)) +
          ((XgSeq j - XhSeq j) - (XgSeq 0 - XhSeq 0)) := by abel
      rw [hrew]
      have h1 : MatNormLe ((XgSeq (j + 1) - XhSeq (j + 1)) - (XgSeq j - XhSeq j))
          ((ℓ : ℝ) ^ (-((d + 1 : ℕ) : ℤ))) :=
        matNormLe_mono (hmain j (hind j))
          (zpow_le_zpow_right₀ prime_cast_gt_one.le (by omega))
      exact matNormLe_add h1 ih
  intro a b
  have h0 : (XgSeq 0 - XhSeq 0) a b = ((iotaQℓ n ℓ g).val - (iotaQℓ n ℓ h).val) a b := by
    have hEq : XgSeq 0 - XhSeq 0 = (iotaQℓ n ℓ g).val - (iotaQℓ n ℓ h).val := by
      simp only [XgSeq, XhSeq, pow_zero, pow_one, inv_one, one_smul]; abel
    rw [hEq]
  have hcomp : Filter.Tendsto
      (fun j : ℕ => (XgSeq j - XhSeq j) a b - (XgSeq 0 - XhSeq 0) a b)
      Filter.atTop (nhds ((Xg - Xh) a b - ((iotaQℓ n ℓ g).val - (iotaQℓ n ℓ h).val) a b)) := by
    rw [← h0]
    exact ((tendsto_matrix_iff.mp (hXg.sub hXh)) a b).sub tendsto_const_nhds
  exact le_of_tendsto hcomp.norm (Filter.Eventually.of_forall fun j => by
    simpa [Matrix.sub_apply] using htele j a b)

/-- Converse of two-point estimate: `λ(g) - λ(h) ≡ 0 mod ℓ^d` (`d ≥ 2`) implies `g - h ≡ 0 mod ℓ^d`. -/
theorem norm_sub_le_of_padicLogLimit_sub_le {n ℓ : ℕ} [Fact ℓ.Prime]
    (g h : Matrix.GeneralLinearGroup (Fin n) ℤ_[ℓ])
    (hg2 : MatNormLe ((iotaQℓ n ℓ g).val - 1) ((ℓ : ℝ) ^ (-(2 : ℤ))))
    (hh2 : MatNormLe ((iotaQℓ n ℓ h).val - 1) ((ℓ : ℝ) ^ (-(2 : ℤ))))
    {Xg Xh : Matrix (Fin n) (Fin n) ℚ_[ℓ]}
    (hXg : Filter.Tendsto
      (fun j : ℕ => ((ℓ : ℚ_[ℓ]) ^ j)⁻¹ • ((iotaQℓ n ℓ (g ^ (ℓ ^ j))).val - 1))
      Filter.atTop (nhds Xg))
    (hXh : Filter.Tendsto
      (fun j : ℕ => ((ℓ : ℚ_[ℓ]) ^ j)⁻¹ • ((iotaQℓ n ℓ (h ^ (ℓ ^ j))).val - 1))
      Filter.atTop (nhds Xh)) :
    ∀ d : ℕ, 2 ≤ d →
      MatNormLe (Xg - Xh) ((ℓ : ℝ) ^ (-(d : ℤ))) →
      MatNormLe ((iotaQℓ n ℓ g).val - (iotaQℓ n ℓ h).val) ((ℓ : ℝ) ^ (-(d : ℤ))) := by
  intro d hd
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hd
  clear hd
  induction m with
  | zero =>
    intro _
    have hrew : (iotaQℓ n ℓ g).val - (iotaQℓ n ℓ h).val =
        ((iotaQℓ n ℓ g).val - 1) - ((iotaQℓ n ℓ h).val - 1) := by abel
    rw [hrew]
    simpa using matNormLe_sub hg2 hh2
  | succ m ih =>
    intro hX
    have hX_prev : MatNormLe (Xg - Xh) ((ℓ : ℝ) ^ (-((2 + m : ℕ) : ℤ))) :=
      matNormLe_mono hX (zpow_le_zpow_right₀ prime_cast_gt_one.le (by omega))
    have hgh_prev := ih hX_prev
    have h2pt := padicLogLimit_two_point (2 + m) (by omega) g h hg2 hh2 hgh_prev hXg hXh
    have hrew : (iotaQℓ n ℓ g).val - (iotaQℓ n ℓ h).val =
        (Xg - Xh) - ((Xg - Xh) - ((iotaQℓ n ℓ g).val - (iotaQℓ n ℓ h).val)) := by abel
    rw [hrew]
    exact matNormLe_sub hX h2pt

/-- **Identification of Arbitrary Tangent Span with `ℓ`-Power Limits (`T(J) = L(J)`):**
For every subgroup `J ≤ GL_n(ℤ_[ℓ])`, `tangentLieSubmodule (J.map (iotaQℓ n ℓ)) = padicLogSubmodule J`. -/
theorem tangentLieSubmodule_eq_padicLogSubmodule {n ℓ : ℕ} [Fact ℓ.Prime]
    (J : Subgroup (Matrix.GeneralLinearGroup (Fin n) ℤ_[ℓ])) :
    tangentLieSubmodule (J.map (iotaQℓ n ℓ)) = padicLogSubmodule J := by
  have hge : padicLogSubmodule J ≤ tangentLieSubmodule (J.map (iotaQℓ n ℓ)) := by
    intro X hX
    exact Submodule.subset_span (s := { Y | IsTangentTo (J.map (iotaQℓ n ℓ)) Y })
      (isTangentTo_of_mem_padicLogSubmodule hX)
  refine le_antisymm ?_ hge
  rw [tangentLieSubmodule, Submodule.span_le]
  intro X hX
  rcases hX with ⟨tSeq, gSeq, ht_ne, ht_zero, hg_mem, hdiff_lim⟩
  by_cases hn : n = 0
  · subst hn
    have h0 : X = 0 := by ext i; exact i.elim0
    rw [h0]; exact (padicLogSubmodule J).zero_mem
  have : Nonempty (Fin n) := ⟨⟨0, Nat.pos_of_ne_zero hn⟩⟩
  let u : ℕ → Matrix.GeneralLinearGroup (Fin n) ℤ_[ℓ] := fun k => Classical.choose (hg_mem k)
  have hu_mem : ∀ k, u k ∈ J := fun k => (Classical.choose_spec (hg_mem k)).1
  have hu_eq : ∀ k, iotaQℓ n ℓ (u k) = gSeq k := fun k => (Classical.choose_spec (hg_mem k)).2
  -- Uniform bound `MatNormLe ((tSeq k)⁻¹ • (u k - 1)) (ℓ ^ c)`
  have hbounded : ∃ c : ℕ, ∀ k : ℕ,
      MatNormLe ((tSeq k)⁻¹ • ((gSeq k).val - 1)) ((ℓ : ℝ) ^ (c : ℤ)) := by
    have hev : ∀ᶠ k in Filter.atTop, MatNormLe ((tSeq k)⁻¹ • ((gSeq k).val - 1) - X) 1 := by
      have hball : ∀ a b, ∀ᶠ k in Filter.atTop,
          ‖(((tSeq k)⁻¹ • ((gSeq k).val - 1) - X) a b)‖ < 1 := by
        intro a b
        have hcomp := (tendsto_matrix_iff.mp hdiff_lim) a b
        rw [tendsto_iff_norm_sub_tendsto_zero] at hcomp
        exact hcomp.eventually (gt_mem_nhds zero_lt_one)
      have hall := Filter.eventually_all.mpr fun p : Fin n × Fin n => hball p.1 p.2
      filter_upwards [hall] with k hk a b
      exact (hk (a, b)).le
    rw [Filter.eventually_atTop] at hev
    rcases hev with ⟨N, hN⟩
    let i0 : Fin n := Classical.arbitrary (Fin n)
    let B_X : ℝ := Finset.univ.sup' ⟨(i0, i0), Finset.mem_univ _⟩
      (fun p : Fin n × Fin n => ‖X p.1 p.2‖)
    let B_init : ℝ := (Finset.range (N + 1)).sup' ⟨0, Finset.mem_range.mpr (Nat.zero_lt_succ N)⟩
      (fun k => Finset.univ.sup' ⟨(i0, i0), Finset.mem_univ _⟩
        (fun p : Fin n × Fin n => ‖(((tSeq k)⁻¹ • ((gSeq k).val - 1)) p.1 p.2)‖))
    let R : ℝ := max 1 (max B_X B_init)
    rcases exists_nat_gt R with ⟨M, hM⟩
    have hpow_ge : R ≤ (ℓ : ℝ) ^ (M : ℤ) := by
      have h1 : (M : ℝ) ≤ (ℓ : ℝ) ^ M := by
        have h2 : M ≤ 2 ^ M := Nat.le_of_lt Nat.lt_two_pow_self
        have h3 : 2 ^ M ≤ ℓ ^ M := Nat.pow_le_pow_left (Fact.out : ℓ.Prime).two_le M
        exact_mod_cast h2.trans h3
      rw [zpow_natCast]; exact hM.le.trans h1
    refine ⟨M, fun k a b => ?_⟩
    by_cases hk : N ≤ k
    · have hsub := hN k hk a b
      have hXab : ‖X a b‖ ≤ B_X :=
        Finset.le_sup' (f := fun p : Fin n × Fin n => ‖X p.1 p.2‖) (Finset.mem_univ (a, b))
      have hrew : (((tSeq k)⁻¹ • ((gSeq k).val - 1)) a b) =
          (((tSeq k)⁻¹ • ((gSeq k).val - 1) - X) a b) + X a b := by
        simp only [Matrix.sub_apply]; ring
      rw [hrew]
      exact (Padic.nonarchimedean _ _).trans
        (max_le (hsub.trans ((le_max_left _ _).trans hpow_ge))
          (hXab.trans ((le_max_left _ _).trans ((le_max_right _ _).trans hpow_ge))))
    · have hklt : k < N + 1 := Nat.lt_succ_of_lt (Nat.lt_of_not_ge hk)
      have hinner : ‖(((tSeq k)⁻¹ • ((gSeq k).val - 1)) a b)‖ ≤
          Finset.univ.sup' ⟨(i0, i0), Finset.mem_univ _⟩
            (fun p : Fin n × Fin n => ‖(((tSeq k)⁻¹ • ((gSeq k).val - 1)) p.1 p.2)‖) :=
        Finset.le_sup'
          (f := fun p : Fin n × Fin n => ‖(((tSeq k)⁻¹ • ((gSeq k).val - 1)) p.1 p.2)‖)
          (Finset.mem_univ (a, b))
      have hle1 : ‖(((tSeq k)⁻¹ • ((gSeq k).val - 1)) a b)‖ ≤ B_init :=
        hinner.trans (Finset.le_sup'
          (f := fun k => Finset.univ.sup' ⟨(i0, i0), Finset.mem_univ _⟩
            (fun p : Fin n × Fin n => ‖(((tSeq k)⁻¹ • ((gSeq k).val - 1)) p.1 p.2)‖))
          (Finset.mem_range.mpr hklt))
      exact hle1.trans ((le_max_right _ _).trans ((le_max_right _ _).trans hpow_ge))
  rcases hbounded with ⟨c, hc⟩
  -- For `k` where `‖tSeq k‖ ≤ ℓ^(-(2*c + 2))`, pick `Y_k = λ(u k) ∈ padicLogSubmodule J`
  have happrox : ∀ k : ℕ, ‖tSeq k‖ ≤ (ℓ : ℝ) ^ (-((2 * c + 2 : ℕ) : ℤ)) →
      ∃ Z ∈ padicLogSubmodule J,
        MatNormLe (Z - (tSeq k)⁻¹ • ((gSeq k).val - 1))
          ((ℓ : ℝ) ^ ((2 * c + 1 : ℕ) : ℤ) * ‖tSeq k‖) := by
    intro k htk
    have hnorm_eq : ‖tSeq k‖ = (ℓ : ℝ) ^ (-(tSeq k).valuation) :=
      Padic.norm_eq_zpow_neg_valuation (ht_ne k)
    have hval_ge : ((2 * c + 2 : ℕ) : ℤ) ≤ (tSeq k).valuation := by
      rw [hnorm_eq] at htk
      have hle := (zpow_le_zpow_iff_right₀ (prime_cast_gt_one (ℓ := ℓ))).mp htk
      omega
    let e : ℕ := ((tSeq k).valuation - (c : ℤ)).toNat
    have he_eq : (e : ℤ) = (tSeq k).valuation - (c : ℤ) := Int.toNat_of_nonneg (by omega)
    have he2 : 2 ≤ e := by omega
    have hu_norm : MatNormLe ((iotaQℓ n ℓ (u k)).val - 1) ((ℓ : ℝ) ^ (-(e : ℤ))) := by
      have hrew : (iotaQℓ n ℓ (u k)).val - 1 = tSeq k • ((tSeq k)⁻¹ • ((gSeq k).val - 1)) := by
        rw [hu_eq k, smul_smul, mul_inv_cancel₀ (ht_ne k), one_smul]
      rw [hrew]
      have h1 := matNormLe_smul (tSeq k) (hc k)
      rw [hnorm_eq, ← zpow_add₀ prime_cast_pos.ne'] at h1
      exact matNormLe_mono h1 (le_of_eq (by congr 1; omega))
    rcases exists_padicLogLimit_strong e he2 (u k) hu_norm with ⟨Yk, hYk_lim, hYk_close⟩
    have hYk_mem : Yk ∈ padicLogSubmodule J :=
      ⟨fun j => (u k) ^ (ℓ ^ j), fun j => J.pow_mem (hu_mem k) (ℓ ^ j), hYk_lim⟩
    refine ⟨(tSeq k)⁻¹ • Yk, (padicLogSubmodule J).smul_mem _ hYk_mem, ?_⟩
    rw [← hu_eq k, ← smul_sub]
    have h1 := matNormLe_smul (tSeq k)⁻¹ hYk_close
    rw [norm_inv, hnorm_eq, ← zpow_neg, neg_neg, ← zpow_add₀ prime_cast_pos.ne'] at h1
    refine matNormLe_mono h1 ?_
    rw [hnorm_eq, ← zpow_add₀ prime_cast_pos.ne']
    refine zpow_le_zpow_right₀ prime_cast_gt_one.le ?_
    have h2e : ((2 * e - 1 : ℕ) : ℤ) = 2 * (e : ℤ) - 1 := by omega
    rw [h2e]
    omega
  classical
  let ZSeq : ℕ → Matrix (Fin n) (Fin n) ℚ_[ℓ] := fun k =>
    if h : ‖tSeq k‖ ≤ (ℓ : ℝ) ^ (-((2 * c + 2 : ℕ) : ℤ)) then
      Classical.choose (happrox k h)
    else 0
  have hZ_mem : ∀ k, ZSeq k ∈ padicLogSubmodule J := by
    intro k
    by_cases h : ‖tSeq k‖ ≤ (ℓ : ℝ) ^ (-((2 * c + 2 : ℕ) : ℤ))
    · simp only [ZSeq, h, dite_true]
      exact (Classical.choose_spec (happrox k h)).1
    · simp only [ZSeq, h, dite_false]
      exact (padicLogSubmodule J).zero_mem
  have hnorm_zero : Filter.Tendsto (fun k => ‖tSeq k‖) Filter.atTop (nhds 0) :=
    tendsto_zero_iff_norm_tendsto_zero.mp ht_zero
  have hev_small : ∀ᶠ k in Filter.atTop, ‖tSeq k‖ ≤ (ℓ : ℝ) ^ (-((2 * c + 2 : ℕ) : ℤ)) :=
    (hnorm_zero.eventually (gt_mem_nhds (zpow_pos prime_cast_pos _))).mono fun _ h => h.le
  have hZ_diff_zero : Filter.Tendsto (fun k => ZSeq k - (tSeq k)⁻¹ • ((gSeq k).val - 1))
      Filter.atTop (nhds 0) := by
    have hr_zero : Filter.Tendsto (fun k => (ℓ : ℝ) ^ ((2 * c + 1 : ℕ) : ℤ) * ‖tSeq k‖)
        Filter.atTop (nhds 0) := by
      simpa using tendsto_const_nhds.mul hnorm_zero
    refine tendsto_mat_of_matNormLe hr_zero ?_
    filter_upwards [hev_small] with k hk
    rw [sub_zero]
    simp only [ZSeq, hk, dite_true]
    exact (Classical.choose_spec (happrox k hk)).2
  have hZ_lim : Filter.Tendsto ZSeq Filter.atTop (nhds X) := by
    have hsum := hZ_diff_zero.add hdiff_lim
    rw [zero_add] at hsum
    exact hsum.congr fun k => by abel
  exact (Submodule.closed_of_finiteDimensional (padicLogSubmodule J)).mem_of_tendsto
    hZ_lim (Filter.Eventually.of_forall hZ_mem)

/-- **Proves Universal `hCartan_open` Directly (Zero Local-Chart Hypothesis, All Primes Including `ℓ = 2`):**
For ANY two subgroups `H₁, H₂ ≤ GL_n(ℤ_[ℓ])` with `H₂` closed (`H₁` need not even be closed!),
`tangentLieSubmodule (H₁.map (iotaQℓ n ℓ)) ≤ tangentLieSubmodule (H₂.map (iotaQℓ n ℓ))` implies
`((H₂ ⊓ H₁).subgroupOf H₁)` is OPEN in `H₁`. -/
theorem cartan_open_of_tangentLieSubmodule_le {n ℓ : ℕ} [Fact ℓ.Prime]
    (H₁ H₂ : Subgroup (Matrix.GeneralLinearGroup (Fin n) ℤ_[ℓ]))
    (hH₂_closed : IsClosed (H₂ : Set (Matrix.GeneralLinearGroup (Fin n) ℤ_[ℓ])))
    (hLie_le : tangentLieSubmodule (H₁.map (iotaQℓ n ℓ)) ≤
      tangentLieSubmodule (H₂.map (iotaQℓ n ℓ))) :
    IsOpen (((H₂ ⊓ H₁).subgroupOf H₁) : Set H₁) := by
  rw [tangentLieSubmodule_eq_padicLogSubmodule, tangentLieSubmodule_eq_padicLogSubmodule] at hLie_le
  let V := padicLogSubmodule H₂
  let Realizable₂ : Matrix (Fin n) (Fin n) (ZMod ℓ) → Prop := fun M =>
    ∃ B : Matrix (Fin n) (Fin n) ℤ_[ℓ],
      B.map ((↑) : ℤ_[ℓ] → ℚ_[ℓ]) ∈ V ∧ B.map PadicInt.toZMod = M
  have hmatch_one : ∀ M : Matrix (Fin n) (Fin n) (ZMod ℓ), Realizable₂ M →
      ∃ rM : ℕ, ∀ (j : ℕ), rM ≤ j →
        ∀ (B : Matrix (Fin n) (Fin n) ℤ_[ℓ]), B.map PadicInt.toZMod = M →
          ∃ h ∈ H₂, MatNormLe
            ((iotaQℓ n ℓ h).val - 1 - ((ℓ : ℚ_[ℓ]) ^ j) • (B.map ((↑) : ℤ_[ℓ] → ℚ_[ℓ])))
            ((ℓ : ℝ) ^ (-((j + 1 : ℕ) : ℤ))) := by
    intro M ⟨B₀, hB₀_V, hB₀_mod⟩
    rcases hB₀_V with ⟨u, hu, hu_lim⟩
    have hev : ∀ᶠ j in Filter.atTop,
        MatNormLe (((ℓ : ℚ_[ℓ]) ^ j)⁻¹ • ((iotaQℓ n ℓ (u j)).val - 1) -
          B₀.map ((↑) : ℤ_[ℓ] → ℚ_[ℓ])) ((ℓ : ℝ) ^ (-(1 : ℤ))) := by
      have hball : ∀ a b, ∀ᶠ j in Filter.atTop,
          ‖((((ℓ : ℚ_[ℓ]) ^ j)⁻¹ • ((iotaQℓ n ℓ (u j)).val - 1) -
            B₀.map ((↑) : ℤ_[ℓ] → ℚ_[ℓ])) a b)‖ < (ℓ : ℝ) ^ (-(1 : ℤ)) := by
        intro a b
        have hcomp := (tendsto_matrix_iff.mp hu_lim) a b
        rw [tendsto_iff_norm_sub_tendsto_zero] at hcomp
        exact hcomp.eventually (gt_mem_nhds (zpow_pos prime_cast_pos _))
      have hall := Filter.eventually_all.mpr fun p : Fin n × Fin n => hball p.1 p.2
      filter_upwards [hall] with j hj a b
      exact (hj (a, b)).le
    rw [Filter.eventually_atTop] at hev
    rcases hev with ⟨rM, hrM⟩
    refine ⟨rM, fun j hj B hB_mod => ⟨u j, hu j, ?_⟩⟩
    have hB_diff : MatNormLe (B₀.map ((↑) : ℤ_[ℓ] → ℚ_[ℓ]) - B.map ((↑) : ℤ_[ℓ] → ℚ_[ℓ]))
        ((ℓ : ℝ) ^ (-(1 : ℤ))) := by
      intro a b
      have heq : PadicInt.toZMod (B₀ a b) = PadicInt.toZMod (B a b) := by
        have h := congrFun (congrFun (hB₀_mod.trans hB_mod.symm) a) b
        simpa using h
      change ‖(B₀ a b : ℚ_[ℓ]) - (B a b : ℚ_[ℓ])‖ ≤ (ℓ : ℝ) ^ (-(1 : ℤ))
      exact padicInt_norm_sub_le_inv_p_of_toZMod_eq heq
    have htri : MatNormLe (((ℓ : ℚ_[ℓ]) ^ j)⁻¹ • ((iotaQℓ n ℓ (u j)).val - 1) -
        B.map ((↑) : ℤ_[ℓ] → ℚ_[ℓ])) ((ℓ : ℝ) ^ (-(1 : ℤ))) := by
      have hrew : ((ℓ : ℚ_[ℓ]) ^ j)⁻¹ • ((iotaQℓ n ℓ (u j)).val - 1) -
          B.map ((↑) : ℤ_[ℓ] → ℚ_[ℓ]) =
          (((ℓ : ℚ_[ℓ]) ^ j)⁻¹ • ((iotaQℓ n ℓ (u j)).val - 1) - B₀.map ((↑) : ℤ_[ℓ] → ℚ_[ℓ])) +
          (B₀.map ((↑) : ℤ_[ℓ] → ℚ_[ℓ]) - B.map ((↑) : ℤ_[ℓ] → ℚ_[ℓ])) := by abel
      rw [hrew]
      exact matNormLe_add (hrM j hj) hB_diff
    have hscale := matNormLe_smul ((ℓ : ℚ_[ℓ]) ^ j) htri
    rw [smul_sub, smul_smul, mul_inv_cancel₀ (pow_ne_zero j padic_p_ne_zero), one_smul,
      Padic.norm_p_pow, ← zpow_add₀ prime_cast_pos.ne'] at hscale
    exact matNormLe_mono hscale (le_of_eq (by congr 1; push_cast; ring))
  classical
  let rOf : Matrix (Fin n) (Fin n) (ZMod ℓ) → ℕ :=
    fun M => if hM : Realizable₂ M then Classical.choose (hmatch_one M hM) else 0
  let r : ℕ := max 2 (Finset.univ.sup rOf)
  have hr2 : 2 ≤ r := le_max_left _ _
  -- Every `x ∈ H₁` with `x ≡ 1 mod ℓ^r` lies in closed `H₂`
  have hmem_H₂ : ∀ x : Matrix.GeneralLinearGroup (Fin n) ℤ_[ℓ], x ∈ H₁ →
      MatNormLe ((iotaQℓ n ℓ x).val - 1) ((ℓ : ℝ) ^ (-(r : ℤ))) → x ∈ H₂ := by
    intro x hx1 hx_norm
    have hx2 : MatNormLe ((iotaQℓ n ℓ x).val - 1) ((ℓ : ℝ) ^ (-(2 : ℤ))) :=
      matNormLe_mono hx_norm (zpow_le_zpow_right₀ prime_cast_gt_one.le (by omega))
    rcases exists_padicLogLimit r hr2 x hx_norm with ⟨Xx, hXx_lim, hXx_close⟩
    have hXx_V : Xx ∈ V := hLie_le ⟨fun j => x ^ (ℓ ^ j), fun j => H₁.pow_mem hx1 (ℓ ^ j), hXx_lim⟩
    have hXx_norm_r : MatNormLe Xx ((ℓ : ℝ) ^ (-(r : ℤ))) := by
      have hrew : Xx = (Xx - ((iotaQℓ n ℓ x).val - 1)) + ((iotaQℓ n ℓ x).val - 1) := by abel
      rw [hrew]
      exact matNormLe_add (matNormLe_mono hXx_close (zpow_le_zpow_right₀ prime_cast_gt_one.le (by omega)))
        hx_norm
    -- One-step logarithm-difference approximation inside `H₂ ∩ K_2`
    have hstep_approx : ∀ (d : ℕ), r ≤ d →
        ∀ (y : Matrix.GeneralLinearGroup (Fin n) ℤ_[ℓ]), y ∈ H₂ →
          MatNormLe ((iotaQℓ n ℓ y).val - 1) ((ℓ : ℝ) ^ (-(2 : ℤ))) →
          ∀ (Xy : Matrix (Fin n) (Fin n) ℚ_[ℓ]),
            Filter.Tendsto
              (fun j : ℕ => ((ℓ : ℚ_[ℓ]) ^ j)⁻¹ • ((iotaQℓ n ℓ (y ^ (ℓ ^ j))).val - 1))
              Filter.atTop (nhds Xy) →
            MatNormLe (Xx - Xy) ((ℓ : ℝ) ^ (-(d : ℤ))) →
            ∃ (y' : Matrix.GeneralLinearGroup (Fin n) ℤ_[ℓ]) (Xy' : Matrix (Fin n) (Fin n) ℚ_[ℓ]),
              y' ∈ H₂ ∧
              MatNormLe ((iotaQℓ n ℓ y').val - 1) ((ℓ : ℝ) ^ (-(2 : ℤ))) ∧
              Filter.Tendsto
                (fun j : ℕ => ((ℓ : ℚ_[ℓ]) ^ j)⁻¹ • ((iotaQℓ n ℓ (y' ^ (ℓ ^ j))).val - 1))
                Filter.atTop (nhds Xy') ∧
              MatNormLe (Xx - Xy') ((ℓ : ℝ) ^ (-((d + 1 : ℕ) : ℤ))) := by
      intro d hd y hy2 hy_k2 Xy hXy_lim hdiff_d
      have hXy_V : Xy ∈ V := ⟨fun j => y ^ (ℓ ^ j), fun j => H₂.pow_mem hy2 (ℓ ^ j), hXy_lim⟩
      have hscaled_le1 : ∀ a b, ‖(((ℓ : ℚ_[ℓ]) ^ d)⁻¹ • (Xx - Xy)) a b‖ ≤ 1 := by
        intro a b
        have h1 := matNormLe_smul ((ℓ : ℚ_[ℓ]) ^ d)⁻¹ hdiff_d a b
        rw [norm_padic_p_pow_inv, ← zpow_add₀ prime_cast_pos.ne', add_neg_cancel, zpow_zero] at h1
        exact h1
      let B : Matrix (Fin n) (Fin n) ℤ_[ℓ] :=
        fun a b => ⟨(((ℓ : ℚ_[ℓ]) ^ d)⁻¹ • (Xx - Xy)) a b, hscaled_le1 a b⟩
      have hB_eq : Xx - Xy = ((ℓ : ℚ_[ℓ]) ^ d) • (B.map ((↑) : ℤ_[ℓ] → ℚ_[ℓ])) := by
        ext a b
        change (Xx - Xy) a b = (ℓ : ℚ_[ℓ]) ^ d * ((((ℓ : ℚ_[ℓ]) ^ d)⁻¹ • (Xx - Xy)) a b)
        simp only [Matrix.smul_apply, smul_eq_mul, ← mul_assoc,
          mul_inv_cancel₀ (pow_ne_zero d padic_p_ne_zero), one_mul]
      have hB_V : B.map ((↑) : ℤ_[ℓ] → ℚ_[ℓ]) ∈ V := by
        have hrew : B.map ((↑) : ℤ_[ℓ] → ℚ_[ℓ]) = ((ℓ : ℚ_[ℓ]) ^ d)⁻¹ • (Xx - Xy) := by
          rw [hB_eq, smul_smul, inv_mul_cancel₀ (pow_ne_zero d padic_p_ne_zero), one_smul]
        rw [hrew]
        exact V.smul_mem _ (V.sub_mem hXx_V hXy_V)
      let M := B.map PadicInt.toZMod
      have hM_real : Realizable₂ M := ⟨B, hB_V, rfl⟩
      have hrM_le : Classical.choose (hmatch_one M hM_real) ≤ d := by
        have h1 : rOf M ≤ Finset.univ.sup rOf := Finset.le_sup (Finset.mem_univ M)
        have h2 : rOf M = Classical.choose (hmatch_one M hM_real) := by simp [rOf, hM_real]
        rw [← h2]
        exact (h1.trans (le_max_right _ _)).trans hd
      rcases Classical.choose_spec (hmatch_one M hM_real) d hrM_le B rfl with ⟨h, hh2, hh_close⟩
      rw [← hB_eq] at hh_close
      have hh_norm_d : MatNormLe ((iotaQℓ n ℓ h).val - 1) ((ℓ : ℝ) ^ (-(d : ℤ))) := by
        have hrew : (iotaQℓ n ℓ h).val - 1 = ((iotaQℓ n ℓ h).val - 1 - (Xx - Xy)) + (Xx - Xy) := by abel
        rw [hrew]
        exact matNormLe_add
          (matNormLe_mono hh_close (zpow_le_zpow_right₀ prime_cast_gt_one.le (by omega))) hdiff_d
      have hh_k2 : MatNormLe ((iotaQℓ n ℓ h).val - 1) ((ℓ : ℝ) ^ (-(2 : ℤ))) :=
        matNormLe_mono hh_norm_d (zpow_le_zpow_right₀ prime_cast_gt_one.le (by omega))
      have hyh_k2 : MatNormLe ((iotaQℓ n ℓ (y * h)).val - 1) ((ℓ : ℝ) ^ (-(2 : ℤ))) := by
        have halg : (iotaQℓ n ℓ (y * h)).val - 1 =
            ((iotaQℓ n ℓ y).val - 1) + ((iotaQℓ n ℓ h).val - 1) +
            ((iotaQℓ n ℓ y).val - 1) * ((iotaQℓ n ℓ h).val - 1) := by
          rw [map_mul, Units.val_mul, sub_mul, mul_sub, Matrix.one_mul, Matrix.mul_one]; abel
        rw [halg]
        have hprod := matNormLe_mul hy_k2 hh_k2 (zpow_nonneg prime_cast_pos.le _)
          (zpow_nonneg prime_cast_pos.le _)
        have hprod' : MatNormLe (((iotaQℓ n ℓ y).val - 1) * ((iotaQℓ n ℓ h).val - 1))
            ((ℓ : ℝ) ^ (-(2 : ℤ))) := by
          refine matNormLe_mono hprod ?_
          rw [← zpow_add₀ prime_cast_pos.ne']
          exact zpow_le_zpow_right₀ prime_cast_gt_one.le (by omega)
        exact matNormLe_add (matNormLe_add hy_k2 hh_k2) hprod'
      rcases exists_padicLogLimit 2 le_rfl (y * h) hyh_k2 with ⟨Xyh, hXyh_lim, _⟩
      have hyh_sub_y : MatNormLe ((iotaQℓ n ℓ (y * h)).val - (iotaQℓ n ℓ y).val)
          ((ℓ : ℝ) ^ (-(d : ℤ))) := by
        have hrew : (iotaQℓ n ℓ (y * h)).val - (iotaQℓ n ℓ y).val =
            (iotaQℓ n ℓ y).val * ((iotaQℓ n ℓ h).val - 1) := by
          rw [map_mul, Units.val_mul, mul_sub, Matrix.mul_one]
        rw [hrew]
        have h1 := matNormLe_mul (matNormLe_iotaQℓ_val y) hh_norm_d zero_le_one
          (zpow_nonneg prime_cast_pos.le _)
        simpa [one_mul] using h1
      have h2pt := padicLogLimit_two_point d (hr2.trans hd) (y * h) y hyh_k2 hy_k2 hyh_sub_y
        hXyh_lim hXy_lim
      have hyh_close_h : MatNormLe (((iotaQℓ n ℓ (y * h)).val - (iotaQℓ n ℓ y).val) -
          ((iotaQℓ n ℓ h).val - 1)) ((ℓ : ℝ) ^ (-((d + 1 : ℕ) : ℤ))) := by
        have hrew : ((iotaQℓ n ℓ (y * h)).val - (iotaQℓ n ℓ y).val) - ((iotaQℓ n ℓ h).val - 1) =
            ((iotaQℓ n ℓ y).val - 1) * ((iotaQℓ n ℓ h).val - 1) := by
          rw [map_mul, Units.val_mul, sub_mul, mul_sub, Matrix.one_mul, Matrix.mul_one]
        rw [hrew]
        have h1 := matNormLe_mul hy_k2 hh_norm_d (zpow_nonneg prime_cast_pos.le _)
          (zpow_nonneg prime_cast_pos.le _)
        refine matNormLe_mono h1 ?_
        rw [← zpow_add₀ prime_cast_pos.ne']
        exact zpow_le_zpow_right₀ prime_cast_gt_one.le (by omega)
      refine ⟨y * h, Xyh, H₂.mul_mem hy2 hh2, hyh_k2, hXyh_lim, ?_⟩
      have hrew : Xx - Xyh =
          -(((Xyh - Xy) - ((iotaQℓ n ℓ (y * h)).val - (iotaQℓ n ℓ y).val)) +
            (((iotaQℓ n ℓ (y * h)).val - (iotaQℓ n ℓ y).val) - ((iotaQℓ n ℓ h).val - 1)) +
            (((iotaQℓ n ℓ h).val - 1) - (Xx - Xy))) := by abel
      rw [hrew]
      exact matNormLe_neg (matNormLe_add (matNormLe_add h2pt hyh_close_h) hh_close)
    -- Iterate starting at `y_0 = 1`, `Xy_0 = 0`
    let State (k : ℕ) :=
      { p : Matrix.GeneralLinearGroup (Fin n) ℤ_[ℓ] × Matrix (Fin n) (Fin n) ℚ_[ℓ] //
        p.1 ∈ H₂ ∧
        MatNormLe ((iotaQℓ n ℓ p.1).val - 1) ((ℓ : ℝ) ^ (-(2 : ℤ))) ∧
        Filter.Tendsto
          (fun j : ℕ => ((ℓ : ℚ_[ℓ]) ^ j)⁻¹ • ((iotaQℓ n ℓ (p.1 ^ (ℓ ^ j))).val - 1))
          Filter.atTop (nhds p.2) ∧
        MatNormLe (Xx - p.2) ((ℓ : ℝ) ^ (-((r + k : ℕ) : ℤ))) }
    let seq : ∀ k : ℕ, State k := Nat.rec
      ⟨(1, 0), H₂.one_mem,
        by rw [map_one, Units.val_one, sub_self]; exact matNormLe_zero (zpow_nonneg prime_cast_pos.le _),
        by simp [one_pow, map_one],
        by simpa [sub_zero] using hXx_norm_r⟩
      (fun k st =>
        let hnext := hstep_approx (r + k) (Nat.le_add_right r k)
          st.1.1 st.2.1 st.2.2.1 st.1.2 st.2.2.2.1 st.2.2.2.2
        let y' := Classical.choose hnext
        let hy' := Classical.choose_spec hnext
        let Xy' := Classical.choose hy'
        let hXy' := Classical.choose_spec hy'
        ⟨(y', Xy'), hXy'.1, hXy'.2.1, hXy'.2.2.1,
          matNormLe_mono hXy'.2.2.2 (le_of_eq (by congr 1))⟩)
    let ySeq : ℕ → Matrix.GeneralLinearGroup (Fin n) ℤ_[ℓ] := fun k => (seq k).1.1
    have hy_mem : ∀ k, ySeq k ∈ H₂ := fun k => (seq k).2.1
    have hy_close_x : ∀ k, MatNormLe ((iotaQℓ n ℓ x).val - (iotaQℓ n ℓ (ySeq k)).val)
        ((ℓ : ℝ) ^ (-((r + k : ℕ) : ℤ))) := fun k =>
      norm_sub_le_of_padicLogLimit_sub_le x (ySeq k) hx2 (seq k).2.2.1 hXx_lim (seq k).2.2.2.1
        (r + k) (by omega) (seq k).2.2.2.2
    have hy_tendsto : Filter.Tendsto ySeq Filter.atTop (nhds x) := by
      rw [(Units.isInducing_embedProduct (M := Matrix (Fin n) (Fin n) ℤ_[ℓ])).tendsto_nhds_iff]
      rw [Prod.tendsto_iff]
      constructor
      · change Filter.Tendsto (fun k => (ySeq k).val) Filter.atTop (nhds x.val)
        rw [tendsto_matrix_iff]; intro a b
        rw [tendsto_iff_norm_sub_tendsto_zero]
        refine squeeze_zero (fun _ => norm_nonneg _) ?_
          (tendsto_prime_zpow_neg (ℓ := ℓ) (-(r : ℤ)))
        intro k
        have hnorm_eq : ‖(ySeq k).val a b - x.val a b‖ =
            ‖((iotaQℓ n ℓ x).val - (iotaQℓ n ℓ (ySeq k)).val) a b‖ := by
          rw [← PadicInt.norm_coe, PadicInt.coe_sub, norm_sub_rev]; rfl
        rw [hnorm_eq]
        exact (hy_close_x k a b).trans (le_of_eq (by congr 1; push_cast; ring))
      · change Filter.Tendsto (fun k => MulOpposite.op (ySeq k).inv) Filter.atTop
          (nhds (MulOpposite.op x.inv))
        refine MulOpposite.continuous_op.continuousAt.tendsto.comp ?_
        rw [tendsto_matrix_iff]; intro a b
        rw [tendsto_iff_norm_sub_tendsto_zero]
        refine squeeze_zero (fun _ => norm_nonneg _) ?_
          (tendsto_prime_zpow_neg (ℓ := ℓ) (-(r : ℤ)))
        intro k
        have halg : (iotaQℓ n ℓ (ySeq k)).inv - (iotaQℓ n ℓ x).inv =
            (iotaQℓ n ℓ (ySeq k)).inv * ((iotaQℓ n ℓ x).val - (iotaQℓ n ℓ (ySeq k)).val) *
              (iotaQℓ n ℓ x).inv := by
          rw [mul_sub, sub_mul, Matrix.mul_assoc, (iotaQℓ n ℓ x).val_inv, Matrix.mul_one,
            (iotaQℓ n ℓ (ySeq k)).inv_val, Matrix.one_mul]
        have hbound := matNormLe_mul
          (matNormLe_mul (matNormLe_iotaQℓ_inv (ySeq k)) (hy_close_x k)
            zero_le_one (zpow_nonneg prime_cast_pos.le _))
          (matNormLe_iotaQℓ_inv x)
          (mul_nonneg zero_le_one (zpow_nonneg prime_cast_pos.le _)) zero_le_one
        rw [one_mul, mul_one, ← halg] at hbound
        have hnorm_eq : ‖(ySeq k).inv a b - x.inv a b‖ =
            ‖((iotaQℓ n ℓ (ySeq k)).inv - (iotaQℓ n ℓ x).inv) a b‖ := by
          rw [← PadicInt.norm_coe, PadicInt.coe_sub]; rfl
        rw [hnorm_eq]
        exact (hbound a b).trans (le_of_eq (by congr 1; push_cast; ring))
    exact hH₂_closed.mem_of_tendsto hy_tendsto (Filter.Eventually.of_forall hy_mem)
  -- Open neighborhood `U_r` of `1` in `H₁` contained in `(H₂ ⊓ H₁).subgroupOf H₁`
  let U_r : Set H₁ :=
    { g : H₁ | ∀ p : Fin n × Fin n, ‖(g.1.val - 1) p.1 p.2‖ < (ℓ : ℝ) ^ (-(r : ℤ)) }
  have hU_open : IsOpen U_r := by
    have hrew : U_r = ⋂ p : Fin n × Fin n,
        { g : H₁ | ‖(g.1.val - 1) p.1 p.2‖ < (ℓ : ℝ) ^ (-(r : ℤ)) } := by
      ext g; simp [U_r]
    rw [hrew]
    refine isOpen_iInter_of_finite fun p => ?_
    have hcont : Continuous (fun g : H₁ => ‖(g.1.val - 1) p.1 p.2‖) := by
      have h1 : Continuous (fun g : H₁ => g.1.val - 1) :=
        (Units.continuous_val.comp continuous_subtype_val).sub continuous_const
      exact continuous_norm.comp (((continuous_apply p.2).comp ((continuous_apply p.1).comp h1)))
    exact isOpen_lt hcont continuous_const
  have h1_mem_U : (1 : H₁) ∈ U_r := by
    intro p
    show ‖((1 : Matrix (Fin n) (Fin n) ℤ_[ℓ]) - 1) p.1 p.2‖ < (ℓ : ℝ) ^ (-(r : ℤ))
    rw [sub_self, Matrix.zero_apply, norm_zero]
    exact zpow_pos prime_cast_pos _
  have hU_sub : U_r ⊆ (((H₂ ⊓ H₁).subgroupOf H₁) : Set H₁) := by
    intro g hg
    refine ⟨hmem_H₂ g.1 g.2 ?_, g.2⟩
    intro a b
    have hlt := hg (a, b)
    have hcoe : ((iotaQℓ n ℓ g.1).val - 1) a b = (((g.1.val - 1) a b : ℤ_[ℓ]) : ℚ_[ℓ]) := by
      change (g.1.val a b : ℚ_[ℓ]) - (1 : Matrix (Fin n) (Fin n) ℚ_[ℓ]) a b =
        ((g.1.val a b - (1 : Matrix (Fin n) (Fin n) ℤ_[ℓ]) a b : ℤ_[ℓ]) : ℚ_[ℓ])
      rw [PadicInt.coe_sub]
      by_cases h : a = b <;> simp [Matrix.one_apply, h]
    rw [hcoe, PadicInt.norm_coe]
    exact hlt.le
  have hUnion : (((H₂ ⊓ H₁).subgroupOf H₁) : Set H₁) =
      ⋃ k : (H₂ ⊓ H₁).subgroupOf H₁, (fun x : H₁ => k.1 * x) '' U_r := by
    ext g
    simp only [Set.mem_iUnion, Set.mem_image]
    constructor
    · intro hg
      exact ⟨⟨g, hg⟩, 1, h1_mem_U, mul_one g⟩
    · rintro ⟨⟨k, hk⟩, u, hu, rfl⟩
      exact ((H₂ ⊓ H₁).subgroupOf H₁).mul_mem hk (hU_sub hu)
  rw [hUnion]
  exact isOpen_iUnion fun k => (Homeomorph.mulLeft k.1).isOpenMap _ hU_open

/-- **Unconditional Section 6.3 Exceptional-Prime Semisimple Finite-Index Theorem
(ZERO Cartan/Bourbaki Local-Chart or Open-Kernel Hypotheses — Works for ALL Primes Including `ℓ = 2`!):**
Directly discharges `hExceptional_semisimple` using ONLY:
1. `S_padic, Gamma ≤ GL_n(ℤ_[ℓ])` closed,
2. `Gamma.map (iotaQℓ n ℓ) ≤ M_Qℓ` and `S_padic.map (iotaQℓ n ℓ) ≤ M_Qℓ`,
3. Perfectness of the intrinsic Lie algebra `tangentLieSubmodule (S_padic.map (iotaQℓ n ℓ))`,
4. Degree-2 Zariski density `hDense` of open subgroups of `Gamma` in `M_Qℓ`.
Both `hZeroDiff_openKer` and `hCartan_open` are proved internally in pure Mathlib via
`zeroDiff_openKer_of_bracket_le` and `cartan_open_of_tangentLieSubmodule_le`. -/
theorem exceptional_prime_semisimple_finiteIndex_unconditional {n ℓ : ℕ} [Fact ℓ.Prime]
    (S_padic Gamma : Subgroup (Matrix.GeneralLinearGroup (Fin n) ℤ_[ℓ]))
    (hS_closed : IsClosed (S_padic : Set (Matrix.GeneralLinearGroup (Fin n) ℤ_[ℓ])))
    (hGamma_closed : IsClosed (Gamma : Set (Matrix.GeneralLinearGroup (Fin n) ℤ_[ℓ])))
    (M_Qℓ : Subgroup (Matrix.GeneralLinearGroup (Fin n) ℚ_[ℓ]))
    (hGamma_le_M : Gamma.map (iotaQℓ n ℓ) ≤ M_Qℓ)
    (hS_le_M : S_padic.map (iotaQℓ n ℓ) ≤ M_Qℓ)
    (hLieS_perfect :
      Submodule.span ℚ_[ℓ]
        { Z : Matrix (Fin n) (Fin n) ℚ_[ℓ] |
          ∃ X ∈ tangentLieSubmodule (S_padic.map (iotaQℓ n ℓ)),
          ∃ Y ∈ tangentLieSubmodule (S_padic.map (iotaQℓ n ℓ)), Z = X * Y - Y * X } =
        tangentLieSubmodule (S_padic.map (iotaQℓ n ℓ)))
    (hDense : ∀ (Γ₀ : Subgroup Gamma),
      IsOpen (Γ₀ : Set Gamma) →
      ∀ (B : Matrix (Fin n) (Fin n) ℚ_[ℓ] →ₗ[ℚ_[ℓ]]
             Matrix (Fin n) (Fin n) ℚ_[ℓ] →ₗ[ℚ_[ℓ]] ℚ_[ℓ]) (a : ℚ_[ℓ]),
        (∀ g ∈ Γ₀, B (iotaQℓ n ℓ g.1).val (iotaQℓ n ℓ g.1).inv = a) →
        ∀ g ∈ M_Qℓ, B g.val g.inv = a) :
    ((Gamma ⊓ S_padic).subgroupOf S_padic).FiniteIndex :=
  exceptional_prime_semisimple_finiteIndex S_padic Gamma hS_closed hGamma_closed M_Qℓ
    hGamma_le_M hS_le_M hLieS_perfect hDense
    (fun H W U hW hU _ _ hBr => zeroDiff_openKer_of_bracket_le H W U hW hU hBr)
    (fun H₁ H₂ _ hH₂ hLe => cartan_open_of_tangentLieSubmodule_le H₁ H₂ hH₂ hLe)

end UnconditionalLocalLiePart5

end

end IntegralMTBrauer
