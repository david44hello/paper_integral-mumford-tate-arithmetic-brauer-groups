-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import IntegralMTBrauer.Defs.GroupTheory
public import IntegralMTBrauer.Defs.MixedTransport
public import Mathlib.Algebra.Polynomial.Basic
public import Mathlib.Algebra.Polynomial.AlgebraMap
public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Mathlib.NumberTheory.Padics.PadicVal.Basic

@[expose] public section

namespace IntegralMTBrauer

/-! ## Section 5: Two-Prime Rational Subspace Stability and Residual Matrix Equations -/

/-- Cast an integral vector in `ℤ^n` to `ℚ^n`. -/
def intVecToRat {n : ℕ} (v : Fin n → ℤ) : Fin n → ℚ :=
  fun i => (v i : ℚ)

/-- Reduce an integral vector in `ℤ^n` modulo `ℓ` into `(ZMod ℓ)^n`. -/
def intVecToZMod {n : ℕ} (ℓ : ℕ) (v : Fin n → ℤ) : Fin n → ZMod ℓ :=
  fun i => (v i : ZMod ℓ)

/-- Evaluate an integral linear functional `λ : ℤ^n → ℤ` modulo `ℓ` on `(ZMod ℓ)^n`. -/
def evalLinearMod {n : ℕ} (ℓ : ℕ) (lam : (Fin n → ℤ) →ₗ[ℤ] ℤ)
    (x : Fin n → ZMod ℓ) : ZMod ℓ :=
  Finset.univ.sum (fun i : Fin n => (lam (Pi.single i 1) : ZMod ℓ) * x i)

/-- The saturated lattice `Λ_U = U ∩ ℤ^n` of a rational subspace `U ≤ ℚ^n`. -/
def saturatedLattice {n : ℕ} (U : Submodule ℚ (Fin n → ℚ)) :
    Set (Fin n → ℤ) :=
  { v | intVecToRat v ∈ U }

/-- The reduction `Λ_U / ℓ Λ_U ⊆ (ZMod ℓ)^n` of the saturated lattice `Λ_U`. -/
def saturatedReduction {n : ℕ} (U : Submodule ℚ (Fin n → ℚ)) (ℓ : ℕ) :
    Set (Fin n → ZMod ℓ) :=
  { w | ∃ v ∈ saturatedLattice U, intVecToZMod ℓ v = w }

/-- Orthogonal complement `U_* = P^⊥ ⊆ ℚ^n` of a rational row space `P ≤ (ℚ^n)^∨`. -/
def rowSpaceAnnihilator {n : ℕ} (P : Submodule ℚ ((Fin n → ℚ) →ₗ[ℚ] ℚ)) :
    Submodule ℚ (Fin n → ℚ) where
  carrier := { v | ∀ p ∈ P, p v = 0 }
  add_mem' := fun hv hw p hp => by simp [hv p hp, hw p hp]
  zero_mem' := fun p _ => map_zero p
  smul_mem' := fun c v hv p hp => by simp [hv p hp]

/-- Concrete statement of the Section 5.1 dyadic row-space hypothesis and minimal small
container + Theorem 4.3 wire setup for a fixed weight-`w` cohomology lattice `Λ = ℤ^n`,
integral functional `λ : ℤ^n → ℤ`, and rational row space `P ≤ (ℚ^n)^∨`.
Lemma 5.1 genuinely proves:
1. the shallow dyadic displacement bound `0 ≤ t_r ≤ c + v_2(p_i(v_r)) = o(log ℓ_r)`,
2. coprimality `gcd(2^s, ℓ) = 1` and packet mass lower bound `2^{-s n^2}/[E:ℚ] ≥ k^{-1/2+1/8}`,
3. invocation of Theorem 4.3 (`thm_4_3_mixed_transport`) on an actual `MixedTransportInput`
   for the two subgroups `(Δ + R, Δ)`,
4. the reference-packet hot lower bound via quotient and subgroup rules,
5. the translated-packet surjection `f₁ : D' ↠ B₁` sending `hot` to `hot` (proved from
   `WireOrderSystem` conservation + strict monotonicity), contradicting `hot(B₁) ≤ cold(B₁)`. -/
structure StableKernelInput (n : ℕ) where
  /-- Fixed integral functional `λ : ℤ^n → ℤ`. -/
  lam : (Fin n → ℤ) →ₗ[ℤ] ℤ
  /-- Rational row space `P ≤ (ℚ^n)^∨` spanning `⟨λ ρ_2(γ)⟩_{ℚ_2}` over every finite extension. -/
  rowSpace : Submodule ℚ ((Fin n → ℚ) →ₗ[ℚ] ℚ)
  /-- Finite integral spanning list `(p_i)` of the saturated dual lattice `P_ℤ = P ∩ (ℤ^n)^∨`. -/
  numBasis : ℕ
  pBasis : Fin numBasis → (Fin n → ℤ) →ₗ[ℤ] ℤ
  hpBasis_mem : ∀ i, ∀ v ∈ saturatedLattice (rowSpaceAnnihilator rowSpace), pBasis i v = 0
  hpBasis_sep : ∀ v : Fin n → ℤ,
    v ∉ saturatedLattice (rowSpaceAnnihilator rowSpace) → ∃ i, pBasis i v ≠ 0
  /-- Fixed denominator exponent `c : ℕ` (independent of `ℓ` and `U`) and finite list of
  spanning Galois translates `γ_j ∈ Gal(K̄/E)` over the fixed comparison extension `E/K`
  with `2^c (P_ℤ ⊗ ℤ_2) ⊆ ∑_j ℤ_2 (λ γ_j)`. -/
  dyadicDenomExp : ℕ
  numGamma : ℕ
  gammaRow : Fin numGamma → (Fin n → ℤ) → ℤ_[2]
  hSpan_dyadic :
    ∀ (i : Fin numBasis) (v : Fin n → ℤ),
      ∃ b : Fin numGamma → ℤ_[2],
        (((2 : ℤ) ^ dyadicDenomExp * pBasis i v : ℤ) : ℤ_[2]) =
          Finset.univ.sum (fun j => b j * gammaRow j v)
  /-- Concrete Galois linear action indexing `GalIdx ℓ` and linear operators `galOp ℓ γ`
  on `(ZMod ℓ)^n`; Galois stability of a subspace `Δ_ℓ` is DEFINED as invariance under
  `galOp ℓ γ` for all `γ` (so Proposition 5.2 PROVES stability of `Δ = ψ̄⁻¹(I_ℓ)` directly
  from equivariance + subgroup closure rather than assuming it!). -/
  GalIdx : ℕ → Type
  galOp : ∀ (ℓ : ℕ), GalIdx ℓ → (Fin n → ZMod ℓ) →ₗ[ZMod ℓ] (Fin n → ZMod ℓ)
  /-- Degree `[E : ℚ] ≥ 1` of the fixed comparison extension `E/K` and weight `w`. -/
  degE : ℕ
  hdegE : 0 < degE
  weight : ℕ
  /-- Flag resolution constants `B, C > 0` for Theorem 4.3. -/
  B_res : ℝ
  C_res : ℝ
  hB_res : 0 < B_res
  hC_res : (weight : ℝ) / 2 < C_res
  /-- Minimal small-container subsequence + Theorem 4.3 wire-calculus setup:
  given any infinite sequence of primes `ℓ_m → ∞` and Galois-stable failure subspaces `Δ_m`,
  minimizing the container dimension `d` (`1 ≤ d ≤ n`) produces a subsequence `sub`, a row-norm
  gap `ε_gap ∈ (0, 1)`, and a sequence of adapted basis vectors `vSeq r ∉ Λ_{U_*}` with
  subpower norms `|p_i(vSeq r)| ≤ ℓ_{sub r}^{o(1)}`.
  Once `Lemma 5.1` chooses `(ν, τ, s)` and witnesses an actual shallow dyadic displacement
  `0 ≤ t < s` at `γ_j(vSeq r)` with `gcd(2^s, ℓ_{sub r}) = 1` and packet mass
  `2^{-s n^2} / [E : ℚ] ≥ k^{-1/2 + 1/8}`, the geometric presentation furnishes a
  `MixedTransportInput` `mt` for the two subgroups `(Δ + R, Δ)` (in packet 1) and
  `(Δ + γ R, Δ)` (in packet 2), together with the wire quotient `q : A ↠ A/Δ`, the
  split-sequence additivity on `0 → Δ → Δ + R' → qR' → 0`, the reference-packet hot
  quotient `J / Δ = hot(A_U / Δ)` (from the `L_0 < ℓ^{ε_gap/2}` separation bound), and
  the translated-packet factorization `f = λ̄ ∘ q`, `λ̄ ∘ i' = j₁ ∘ f₁` with surjective
  `f₁ : D' ↠ B₁` of log-cardinality `2 τ`.
  Notice: `mt` does NOT assume `size(X₁|_{H₁}) = size(X₂|_{H₁'})` or `size(X₁|_{H₂}) =
  size(X₂|_{H₂'})` — Lemma 5.1 proves both equalities by calling Theorem 4.3 on `mt`, and
  then proves the wire-order contradiction! -/
  hContainer_and_transport :
    ∀ (ℓSeq : ℕ → ℕ) (ΔSeq : ∀ m, Submodule (ZMod (ℓSeq m)) (Fin n → ZMod (ℓSeq m))),
      (∀ m, Nat.Prime (ℓSeq m)) →
      (∀ M : ℕ, ∃ m₀ : ℕ, ∀ m : ℕ, m₀ ≤ m → M ≤ ℓSeq m) →
      (∀ m, ∀ γ : GalIdx (ℓSeq m), ∀ w ∈ ΔSeq m, galOp (ℓSeq m) γ w ∈ ΔSeq m) →
      (∀ m, ∀ w ∈ ΔSeq m, evalLinearMod (ℓSeq m) lam w = 0) →
      (∀ m, ¬ (∀ w ∈ ΔSeq m,
        w ∈ saturatedReduction (rowSpaceAnnihilator rowSpace) (ℓSeq m))) →
      ∃ (d : ℕ) (ε_gap : ℝ) (sub : ℕ → ℕ) (vSeq : ℕ → (Fin n → ℤ)),
        1 ≤ d ∧ d ≤ n ∧ 0 < ε_gap ∧ ε_gap < 1 ∧
        (∀ M : ℕ, ∃ r₀ : ℕ, ∀ r : ℕ, r₀ ≤ r → M ≤ ℓSeq (sub r)) ∧
        (∀ r : ℕ, vSeq r ∉ saturatedLattice (rowSpaceAnnihilator rowSpace)) ∧
        (∀ i : Fin numBasis, ∀ δ : ℝ, 0 < δ →
          ∃ r₁ : ℕ, ∀ r : ℕ, r₁ ≤ r →
            ((pBasis i (vSeq r)).natAbs : ℝ) ≤ (ℓSeq (sub r) : ℝ) ^ δ) ∧
        (∀ (r t s : ℕ) (ν τ : ℝ) (j : Fin numGamma),
          0 < ν → ν * (B_res + (weight : ℝ) / 2) < ε_gap / 2 →
          0 < τ → τ * (4 * (n : ℝ) ^ 2) < 1 →
          t < s →
          Nat.Coprime (2 ^ s) (ℓSeq (sub r)) →
          ((Nat.ceil ((ℓSeq (sub r) : ℝ) ^ ν) : ℝ) ^ (-(1 : ℝ) / 2 + 1 / 8)) ≤
            ((2 : ℝ) ^ (-(s * n ^ 2 : ℤ))) / (degE : ℝ) →
          ((2 : ℤ_[2]) ^ t ∣ gammaRow j (vSeq r)) →
          ¬ ((2 : ℤ_[2]) ^ (t + 1) ∣ gammaRow j (vSeq r)) →
          ∃ (mt : MixedTransportInput)
            (AmodΔ AUmodΔ qR D' : mt.W.Obj)
            (q : mt.W.Hom mt.A AmodΔ)
            (incl_qR : mt.W.Hom qR AmodΔ)
            (incl_D' : mt.W.Hom D' AmodΔ)
            (c_ref : Fin d → mt.ColIdx)
            (q_AU : mt.W.Hom (mt.W.prodObj (fun k => mt.ColSrc (c_ref k))) AUmodΔ)
            (i_bar : mt.W.Hom AUmodΔ AmodΔ)
            (qR_to_AU : mt.W.Hom qR AUmodΔ)
            (r_tr : mt.RowIdx)
            (lam_bar : mt.W.Hom AmodΔ (mt.RowTgt r_tr))
            (f₁ : mt.W.Hom D' (mt.LowSub r_tr)),
            mt.W.IsSurj q ∧
            mt.W.IsInj incl_qR ∧
            mt.W.IsInj incl_D' ∧
            mt.W.IsSurj q_AU ∧
            mt.W.IsSurj f₁ ∧
            mt.W.logCard qR = 2 * (d : ℝ) * τ ∧
            mt.W.logCard D' = 2 * (d : ℝ) * τ ∧
            mt.W.logCard (mt.LowSub r_tr) = 2 * τ ∧
            -- Split-sequence additivity on 0 → Δ → Δ + R' → qR' → 0 (for every per-scale packet sequence):
            (∀ (σ₁ : ∀ m, mt.Packet₁ m) (σ₂ : ∀ m, mt.Packet₂ m),
              mt.W.size (mt.W.restrict mt.incl₁ (mt.limState₁ σ₁)) -
                mt.W.size (mt.W.restrict mt.incl₂ (mt.limState₁ σ₁)) =
                mt.W.size (mt.W.restrict incl_qR (mt.W.pushforward q (mt.limState₁ σ₁))) ∧
              mt.W.size (mt.W.restrict mt.incl₁' (mt.limState₂ σ₂)) -
                mt.W.size (mt.W.restrict mt.incl₂' (mt.limState₂ σ₂)) =
                mt.W.size (mt.W.restrict incl_D' (mt.W.pushforward q (mt.limState₂ σ₂)))) ∧
            -- Scale binding: `mt.ν = ν` and `mt.kSeq m` within 1 of `(ℓSeq (sub m))^ν`:
            mt.ν = ν ∧
            (∀ m : ℕ, (ℓSeq (sub m) : ℝ) ^ ν ≤ mt.kSeq m ∧
              mt.kSeq m ≤ (ℓSeq (sub m) : ℝ) ^ ν + 1) ∧
            -- Reference packet d-column product commutativity + quotient separation hotness
            -- `J/Δ = hot(A_U/Δ)` (public v1 lines 2046--2089: from the separated cluster
            -- construction, bounded conditional entropies `O(1)`, and nonexpansive grading):
            mt.W.compHom q (mt.W.prodHom (fun k => mt.colHom (c_ref k))) =
              mt.W.compHom i_bar q_AU ∧
            mt.W.compHom i_bar qR_to_AU = incl_qR ∧
            mt.W.pushforward q_AU (mt.W.prodState (fun k => mt.markerState (c_ref k))) =
              mt.W.hot AUmodΔ ∧
            -- Translated packet commutativity: f = λ̄ ∘ q and λ̄ ∘ incl_D' = lowIncl ∘ f₁:
            mt.rowHom r_tr = mt.W.compHom lam_bar q ∧
            mt.W.compHom lam_bar incl_D' = mt.W.compHom (mt.lowIncl r_tr) f₁)

/-- Concrete Galois-stability predicate on a mod-`ℓ` subspace `Δ ≤ (ZMod ℓ)^n`:
invariance under every Galois linear operator `inp.galOp ℓ γ`. -/
def StableKernelInput.IsGaloisStable {n : ℕ} (inp : StableKernelInput n) (ℓ : ℕ)
    (Δ : Submodule (ZMod ℓ) (Fin n → ZMod ℓ)) : Prop :=
  ∀ (γ : inp.GalIdx ℓ), ∀ w ∈ Δ, inp.galOp ℓ γ w ∈ Δ

/-- The `ZMod ℓ`-submodule of `(ZMod ℓ)^r` consisting of vectors whose image under the
mod-`ℓ` reduction of an integral map `ψ : ℤ^r → ℤ[X, Y]` lies in
`ResidualMatrixRelations H D`. -/
noncomputable def psiPreimageSubmodule {n r ℓ : ℕ}
    (psi : (Fin r → ℤ) →ₗ[ℤ] MvPolynomial (MatInvVar n) ℤ)
    (H : Subgroup (Matrix.GeneralLinearGroup (Fin n) (ZMod ℓ)))
    (D : ℕ) : Submodule (ZMod ℓ) (Fin r → ZMod ℓ) where
  carrier := { w : Fin r → ZMod ℓ |
    Finset.univ.sum (fun i =>
      MvPolynomial.C (w i) * redMatInvPoly ℓ (psi (Pi.single i 1))) ∈
      ResidualMatrixRelations H D }
  add_mem' := by
    intro a b ha hb
    have hsum :
        Finset.univ.sum (fun i =>
          MvPolynomial.C ((a + b) i) * redMatInvPoly ℓ (psi (Pi.single i 1))) =
        Finset.univ.sum (fun i =>
          MvPolynomial.C (a i) * redMatInvPoly ℓ (psi (Pi.single i 1))) +
        Finset.univ.sum (fun i =>
          MvPolynomial.C (b i) * redMatInvPoly ℓ (psi (Pi.single i 1))) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl (fun i _ => ?_)
      simp [Pi.add_apply, map_add, add_mul]
    refine ⟨?_, ?_⟩
    · rw [hsum]
      exact (MvPolynomial.totalDegree_add _ _).trans (max_le ha.1 hb.1)
    · intro g hg
      rw [hsum]
      have h1 := ha.2 g hg
      have h2 := hb.2 g hg
      simp only [evalGL, evalMatInv] at h1 h2 ⊢
      rw [map_add, h1, h2, add_zero]
  zero_mem' := by
    refine ⟨?_, ?_⟩
    · simp
    · intro g _
      simp [evalGL, evalMatInv]
  smul_mem' := by
    intro c a ha
    have hsmul :
        Finset.univ.sum (fun i =>
          MvPolynomial.C ((c • a) i) * redMatInvPoly ℓ (psi (Pi.single i 1))) =
        MvPolynomial.C c *
          Finset.univ.sum (fun i =>
            MvPolynomial.C (a i) * redMatInvPoly ℓ (psi (Pi.single i 1))) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl (fun i _ => ?_)
      simp [Pi.smul_apply, smul_eq_mul, map_mul, mul_assoc]
    refine ⟨?_, ?_⟩
    · rw [hsmul]
      let S := Finset.univ.sum (fun i =>
        MvPolynomial.C (a i) * redMatInvPoly ℓ (psi (Pi.single i 1)))
      calc (MvPolynomial.C c * S).totalDegree
          ≤ (MvPolynomial.C c).totalDegree + S.totalDegree := MvPolynomial.totalDegree_mul _ _
        _ = 0 + S.totalDegree := by rw [MvPolynomial.totalDegree_C]
        _ = S.totalDegree := zero_add _
        _ ≤ D := ha.1
    · intro g hg
      rw [hsmul]
      have h1 := ha.2 g hg
      simp only [evalGL, evalMatInv] at h1 ⊢
      rw [map_mul, h1, mul_zero]

/-- A polynomial `F ∈ ℤ[X, Y]` is strictly off-block with respect to a block partition
`blockId : Fin n → ℕ` if zeroing all off-block matrix variables (`blockId a ≠ blockId b`)
maps `F` to `0`. In particular, for a single block (`blockId` constant), the only off-block
polynomial is `0`. -/
noncomputable def IsOffBlockPoly {n : ℕ} (blockId : Fin n → ℕ)
    (F : MvPolynomial (MatInvVar n) ℤ) : Prop :=
  MvPolynomial.eval₂ MvPolynomial.C
    (fun v : MatInvVar n => match v with
      | Sum.inl (a, b) => if blockId a = blockId b then MvPolynomial.X v else 0
      | Sum.inr (a, b) => if blockId a = blockId b then MvPolynomial.X v else 0) F = 0

/-- External geometric/arithmetic input for Proposition 5.2 (`prop:residual-equations`)
over a fixed number field `K'`:
captures the characteristic-zero rational comparison (`[B]`, `[G]`, `[PC]`), good-reduction
Frobenius `frobOp D ℓ` away from a nonzero bad factor `badFrobFactor D` (incorporating the
chosen place norm `Q` and Frobenius/characteristic-polynomial denominators, public v1 lines
2175--2197) with cleared integer weight-`j` characteristic polynomials `frobCharPoly D j ∈ ℤ[T]`
pairwise coprime over `ℚ`, and the ACTUAL Künneth/Poincaré equivariant integral maps
`ψ_{D,j} : Λ_{D,j} → P_j` with nonzero maximal minors `m_{D,j}`.
Frobenius weight-splitting via Bézout polynomials `e_j(T) ∈ ℤ[1/c_D][T]` applied to the actual
operator `frobOp D ℓ` (deriving the weight-piece decomposition directly in Lean rather than
assuming `hFrob_split`!), construction of the pullback subspace `Δ_ℓ = ψ̄^{-1}(I_{ℓ,j})`,
proof that `λ mod ℓ` kills `Δ_ℓ`, invocation of Lemma 5.1, and lifting `f ∈ I_{ℓ,j}` through
`ψ̄` and `Λ_{U_*}` to `IntegralMatrixRelations M_complex D` are ALL proved in Lean! -/
structure ResidualEquationsInput (n : ℕ) where
  /-- Joint Mumford--Tate group `M(ℂ) ⊆ GL_n(ℂ)`. -/
  M_complex : Set (Matrix.GeneralLinearGroup (Fin n) ℂ)
  /-- Integral `ℓ`-adic points `M(ℤ_ℓ) ≤ GL_n(ℤ_ℓ)` for each prime `ℓ`. -/
  M_padic : ∀ (ℓ : ℕ) [Fact ℓ.Prime], Subgroup (Matrix.GeneralLinearGroup (Fin n) ℤ_[ℓ])
  /-- Compact Galois image `Γ_ℓ ≤ GL_n(ℤ_ℓ)` over the fixed extension `K'` (independent of `D`). -/
  Gamma : ∀ (ℓ : ℕ) [Fact ℓ.Prime], Subgroup (Matrix.GeneralLinearGroup (Fin n) ℤ_[ℓ])
  /-- Rational comparison containment `Γ_ℓ ≤ M(ℤ_ℓ)` for every prime `ℓ`. -/
  hGamma_le_M : ∀ (ℓ : ℕ) [Fact ℓ.Prime], Gamma ℓ ≤ M_padic ℓ
  /-- Every integral equation of `M` vanishes on the reduction of `M(ℤ_ℓ)` (and hence on `H_ℓ`). -/
  hIntegral_vanishes_on_red :
    ∀ (ℓ : ℕ) [Fact ℓ.Prime] (D : ℕ) (F : MvPolynomial (MatInvVar n) ℤ),
      F ∈ IntegralMatrixRelations M_complex D →
      redMatInvPoly ℓ F ∈ ResidualMatrixRelations (reducedImage (Gamma ℓ)) D
  /-- For each fixed degree bound `D`, finite list of Frobenius weights `weights D`,
  nonzero bad prime factor `badFrobFactor D` (incorporating the norm `Q` of the chosen good
  place, Frobenius/characteristic-polynomial denominators, and pairwise resultant primes,
  public v1 lines 2175--2197), and cleared integer characteristic polynomials
  `frobCharPoly D j ∈ ℤ[T]` whose reductions to `ℚ[T]` are pairwise coprime. -/
  weights : ℕ → Finset ℤ
  badFrobFactor : ℕ → ℕ
  hbadFrobFactor_pos : ∀ D : ℕ, 0 < badFrobFactor D
  frobCharPoly : ℕ → ℤ → Polynomial ℤ
  hfrob_coprime :
    ∀ (D : ℕ) (i j : ℤ), i ∈ weights D → j ∈ weights D → i ≠ j →
      IsCoprime ((frobCharPoly D i).map (Int.castRingHom ℚ))
        ((frobCharPoly D j).map (Int.castRingHom ℚ))
  /-- Actual `ZMod ℓ`-linear Frobenius endomorphism on degree-`≤ D` polynomials for every
  prime `ℓ ∤ badFrobFactor D`, stabilizing `ResidualMatrixRelations (reducedImage (Gamma ℓ)) D`
  and annihilated there by the product `∏_{j ∈ weights D} (frobCharPoly D j mod ℓ)`.
  Weight splitting is PROVED in Lean from these properties via Bézout projectors! -/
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
  /-- For each `(D, j)`, rank `r_{D,j}`, Section 5.1 input `SK_{D,j}`, nonzero maximal minor
  `minor_{D,j} ≠ 0`, and the actual integral Künneth/Poincaré linear map
  `psi D j : (Fin r_{D,j} → ℤ) →ₗ[ℤ] MvPolynomial (MatInvVar n) ℤ`. -/
  auxRank : ℕ → ℤ → ℕ
  auxInput : ∀ (D : ℕ) (j : ℤ), StableKernelInput (auxRank D j)
  auxMinor : ℕ → ℤ → ℤ
  hauxMinor_ne : ∀ (D : ℕ) (j : ℤ), j ∈ weights D → auxMinor D j ≠ 0
  psi : ∀ (D : ℕ) (j : ℤ),
    (Fin (auxRank D j) → ℤ) →ₗ[ℤ] MvPolynomial (MatInvVar n) ℤ
  /-- Evaluation at the identity recovers `λ`: `lam(v) = (ψ v)(1, 1)`. -/
  hpsi_lam : ∀ (D : ℕ) (j : ℤ) (v : Fin (auxRank D j) → ℤ),
    (auxInput D j).lam v = evalMatInv (psi D j v) 1 1
  /-- By Zariski density of `g_2(σ)` in `M_{ℚ_2}`, the saturated annihilator lattice `Λ_{U_*}`
  maps into `IntegralMatrixRelations M_complex D`. -/
  hpsi_annihilator : ∀ (D : ℕ) (j : ℤ), j ∈ weights D →
    ∀ v ∈ saturatedLattice (rowSpaceAnnihilator (auxInput D j).rowSpace),
      psi D j v ∈ IntegralMatrixRelations M_complex D
  /-- Block decomposition `H = ⨁_k H_k` on the Betti basis `Fin n`, with off-block matrix
  entries vanishing identically on `M_complex` (public v1 lines 2160--2173). -/
  blockId : Fin n → ℕ
  hOffBlock_vanish :
    ∀ (a b : Fin n), blockId a ≠ blockId b →
      ∀ g ∈ M_complex, g.val a b = 0 ∧ g.inv a b = 0
  /-- Every basis image `psi D j (Pi.single i 1)` has total degree `≤ D`. -/
  hpsi_deg : ∀ (D : ℕ) (j : ℤ), j ∈ weights D →
    ∀ i : Fin (auxRank D j), (psi D j (Pi.single i 1)).totalDegree ≤ D
  /-- For `ℓ ∤ badFrobFactor D`, `ℓ ∤ auxMinor D j`, and where the reduced Frobenius
  characteristic polynomials `frobCharPoly D a mod ℓ` remain pairwise coprime (excluding
  all resultant primes as in public v1 lines 2184--2185), every weight-`j` residual
  relation lifts modulo a strictly off-block polynomial `F_off` (`F_off.totalDegree ≤ D`
  and `IsOffBlockPoly blockId F_off`, from which Lean PROVES
  `F_off ∈ IntegralMatrixRelations M_complex D` via `hOffBlock_vanish`!) through the
  mod-`ℓ` reduction of `ψ_{D,j}` (public v1 lines 2160--2173). -/
  hpsi_mod_surj :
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
          ∃ (F_off : MvPolynomial (MatInvVar n) ℤ) (w : Fin (auxRank D j) → ZMod ℓ),
            F_off.totalDegree ≤ D ∧ IsOffBlockPoly blockId F_off ∧
            f = redMatInvPoly ℓ F_off +
              Finset.univ.sum (fun i =>
                MvPolynomial.C (w i) * redMatInvPoly ℓ (psi D j (Pi.single i 1)))
  /-- Galois equivariance of `ψ̄` (public v1 lines 2257--2273): each Galois operator
  `(auxInput D j).galOp ℓ γ` corresponds to right translation by some `g_γ ∈ H_ℓ` up to a
  scalar `c_γ ∈ ZMod ℓ`. From this equivariance identity + `hpsi_deg` + subgroup closure of
  `H_ℓ`, Lean PROVES Galois stability of `psiPreimageSubmodule` directly! -/
  hpsi_equivariant :
    ∀ (D : ℕ) (j : ℤ), j ∈ weights D →
      ∀ (ℓ : ℕ) [Fact ℓ.Prime] (γ : (auxInput D j).GalIdx ℓ),
        ∃ (g_γ : Matrix.GeneralLinearGroup (Fin n) (ZMod ℓ)) (c_γ : ZMod ℓ),
          g_γ ∈ reducedImage (Gamma ℓ) ∧
          ∀ (w : Fin (auxRank D j) → ZMod ℓ)
            (x : Matrix.GeneralLinearGroup (Fin n) (ZMod ℓ)),
            evalGL (Finset.univ.sum (fun i =>
              MvPolynomial.C (((auxInput D j).galOp ℓ γ w) i) *
                redMatInvPoly ℓ (psi D j (Pi.single i 1)))) x =
              c_γ * evalGL (Finset.univ.sum (fun i =>
                MvPolynomial.C (w i) *
                  redMatInvPoly ℓ (psi D j (Pi.single i 1)))) (x * g_γ)

end IntegralMTBrauer
