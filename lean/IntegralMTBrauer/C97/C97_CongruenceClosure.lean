-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import IntegralMTBrauer.Defs.C97Interfaces
public import Mathlib.Topology.Instances.Matrix
import Mathlib.NumberTheory.Padics.RingHoms
import Mathlib.NumberTheory.Padics.PadicIntegers
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic

@[expose] public section

namespace IntegralMTBrauer

/-! ## C97 Bridge (Section 6.3, `v1` lines 2472–2501 — Congruence-Kernel Tangent Reduction & `ℓ`-Adic Closure)

Eliminates the congruence-kernel implication `K_1 ⊆ Γ_ℓ` from Section 6.3 by proving BOTH halves
directly over `ℤ_[ℓ]`:
1. **`padic_congruence_inv_expansion` & `padic_congruence_tangent_vanish`** (`v1` line 2477):
   For `r ≥ 1` and `y ∈ GL_n(ℤ_[ℓ])` with `y.val = 1 + ℓ^r • Zhat`, we have
   `y.inv = 1 - ℓ^r • Zhat + ℓ^(2r) • (Zhat * Zhat * y.inv)`, and because `2r ≥ r + 1`, EVERY
   integral matrix/inverse polynomial `F` vanishing on `y` and `1` satisfies
   `(evalDualTangent (redMatInvPoly ℓ F) (Zhat.map PadicInt.toZMod)).snd = 0`.
2. **`congruence_kernel_le_closed_subgroup`** (`v1` lines 2491–2501):
   If `Gamma ℓ` is closed in `Matrix (Fin n) (Fin n) ℤ_[ℓ]`, `K_r / K_{r+1}` maps into `LieS`,
   and `Gamma ℓ ⊓ S_padic ℓ` surjects onto `LieS` at every congruence level `r ≥ 1` (already
   proved in `P2_CongruenceAndCounting.lean`), then successive congruence lifts `p_r ∈ Gamma ℓ`
   converge `ℓ`-adically to `x`, proving `(padicReductionHom).ker ⊓ S_padic ℓ ≤ Gamma ℓ ⊓ S_padic ℓ`! -/

/-- Exact inverse expansion for a congruence-kernel matrix `y.val = 1 + ℓ^r • Zhat`:
`y.inv = 1 - ℓ^r • Zhat + ℓ^(2*r) • (Zhat * Zhat * y.inv)`. -/
theorem padic_congruence_inv_expansion
    {n ℓ r : ℕ} [Fact ℓ.Prime]
    (y : Matrix.GeneralLinearGroup (Fin n) ℤ_[ℓ])
    (Zhat : Matrix (Fin n) (Fin n) ℤ_[ℓ])
    (hy : y.val = 1 + ((ℓ : ℤ_[ℓ]) ^ r) • Zhat) :
    y.inv = 1 - ((ℓ : ℤ_[ℓ]) ^ r) • Zhat +
      ((ℓ : ℤ_[ℓ]) ^ (2 * r)) • (Zhat * Zhat * y.inv) := by
  have hmul : y.val * y.inv = 1 := y.val_inv
  rw [hy, add_mul, one_mul, Matrix.smul_mul] at hmul
  have h1 : y.inv = 1 - ((ℓ : ℤ_[ℓ]) ^ r) • (Zhat * y.inv) :=
    eq_sub_of_add_eq hmul
  have h2 : Zhat * y.inv = Zhat - ((ℓ : ℤ_[ℓ]) ^ r) • (Zhat * Zhat * y.inv) := by
    conv_lhs => rw [h1]
    rw [mul_sub, mul_one, Matrix.mul_smul, Matrix.mul_assoc]
  rw [h2, smul_sub, smul_smul, ← pow_add, ← two_mul] at h1
  calc y.inv
      = 1 - (((ℓ : ℤ_[ℓ]) ^ r) • Zhat - ((ℓ : ℤ_[ℓ]) ^ (2 * r)) • (Zhat * Zhat * y.inv)) := h1
    _ = 1 - ((ℓ : ℤ_[ℓ]) ^ r) • Zhat + ((ℓ : ℤ_[ℓ]) ^ (2 * r)) • (Zhat * Zhat * y.inv) := by abel

/-- First-order `ℓ^r`-expansion of `evalGL F y` matching `evalDualTangent (redMatInvPoly ℓ F) Z`
whenever `y.val = 1 + ℓ^r • Zhat` (`r ≥ 1`), because `2r ≥ r + 1`. -/
theorem padic_congruence_poly_first_order
    {n ℓ r : ℕ} [Fact ℓ.Prime] (hr : 1 ≤ r)
    (y : Matrix.GeneralLinearGroup (Fin n) ℤ_[ℓ])
    (Zhat : Matrix (Fin n) (Fin n) ℤ_[ℓ])
    (hy : y.val = 1 + ((ℓ : ℤ_[ℓ]) ^ r) • Zhat)
    (F : MvPolynomial (MatInvVar n) ℤ) :
    ∃ (b c : ℤ_[ℓ]),
      evalGL (MvPolynomial.map (Int.castRingHom ℤ_[ℓ]) F) y =
        evalGL (MvPolynomial.map (Int.castRingHom ℤ_[ℓ]) F) 1 +
          (ℓ : ℤ_[ℓ]) ^ r * b + (ℓ : ℤ_[ℓ]) ^ (r + 1) * c ∧
      PadicInt.toZMod (evalGL (MvPolynomial.map (Int.castRingHom ℤ_[ℓ]) F) 1) =
        (evalDualTangent (redMatInvPoly ℓ F) (Zhat.map PadicInt.toZMod)).fst ∧
      PadicInt.toZMod b =
        (evalDualTangent (redMatInvPoly ℓ F) (Zhat.map PadicInt.toZMod)).snd := by
  set Z : Matrix (Fin n) (Fin n) (ZMod ℓ) := Zhat.map PadicInt.toZMod
  have hinv := padic_congruence_inv_expansion y Zhat hy
  have h2r : 2 * r = (r + 1) + (r - 1) := by omega
  induction F using MvPolynomial.induction_on with
  | C k =>
    refine ⟨0, 0, ?_, ?_, ?_⟩
    · simp [evalGL, evalMatInv]
    · simp [evalGL, evalMatInv, evalDualTangent, redMatInvPoly]
    · simp [evalDualTangent, redMatInvPoly, evalGL, evalMatInv]
  | add F G ihF ihG =>
    rcases ihF with ⟨b₁, c₁, hexp₁, hfst₁, hsnd₁⟩
    rcases ihG with ⟨b₂, c₂, hexp₂, hfst₂, hsnd₂⟩
    refine ⟨b₁ + b₂, c₁ + c₂, ?_, ?_, ?_⟩
    · simp only [map_add, evalGL, evalMatInv] at hexp₁ hexp₂ ⊢
      linear_combination hexp₁ + hexp₂
    · simp only [map_add, evalGL, evalMatInv, evalDualTangent, redMatInvPoly,
        TrivSqZeroExt.fst_add] at hfst₁ hfst₂ ⊢
      rw [hfst₁, hfst₂]
    · simp only [map_add, evalGL, evalMatInv, evalDualTangent, redMatInvPoly,
        TrivSqZeroExt.snd_add] at hsnd₁ hsnd₂ ⊢
      rw [hsnd₁, hsnd₂]
  | mul_X F v ihF =>
    rcases ihF with ⟨b₁, c₁, hexp₁, hfst₁, hsnd₁⟩
    -- Obtain the expansion for `X v` directly from `hy` or `hinv`.
    have hXv : ∃ (b₂ c₂ : ℤ_[ℓ]),
        evalGL (MvPolynomial.map (Int.castRingHom ℤ_[ℓ]) (MvPolynomial.X v)) y =
          evalGL (MvPolynomial.map (Int.castRingHom ℤ_[ℓ]) (MvPolynomial.X v)) 1 +
            (ℓ : ℤ_[ℓ]) ^ r * b₂ + (ℓ : ℤ_[ℓ]) ^ (r + 1) * c₂ ∧
        PadicInt.toZMod (evalGL (MvPolynomial.map (Int.castRingHom ℤ_[ℓ]) (MvPolynomial.X v)) 1) =
          (evalDualTangent (redMatInvPoly ℓ (MvPolynomial.X v)) Z).fst ∧
        PadicInt.toZMod b₂ =
          (evalDualTangent (redMatInvPoly ℓ (MvPolynomial.X v)) Z).snd := by
      cases v with
      | inl p =>
        rcases p with ⟨i, j⟩
        refine ⟨Zhat i j, 0, ?_, ?_, ?_⟩
        · simp only [evalGL, evalMatInv, MvPolynomial.map_X, MvPolynomial.eval_X, mul_zero,
            add_zero]
          rw [hy]
          simp [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
        · simp only [evalGL, evalMatInv, evalDualTangent, redMatInvPoly, MvPolynomial.map_X,
            MvPolynomial.eval_X, dualTangentGL, dualTangentMat, TrivSqZeroExt.fst_add,
            TrivSqZeroExt.fst_inl, TrivSqZeroExt.fst_inr, add_zero]
          change PadicInt.toZMod ((1 : Matrix (Fin n) (Fin n) ℤ_[ℓ]) i j) =
            (1 : Matrix (Fin n) (Fin n) (ZMod ℓ)) i j
          by_cases hp : i = j
          · subst hp; simp [Matrix.one_apply_eq]
          · simp [Matrix.one_apply_ne hp]
        · simp [evalDualTangent, redMatInvPoly, evalGL, evalMatInv, dualTangentGL, dualTangentMat, Z]
      | inr p =>
        rcases p with ⟨i, j⟩
        refine ⟨-(Zhat i j), (ℓ : ℤ_[ℓ]) ^ (r - 1) * (Zhat * Zhat * y.inv) i j, ?_, ?_, ?_⟩
        · simp only [evalGL, evalMatInv, MvPolynomial.map_X, MvPolynomial.eval_X]
          conv_lhs => rw [hinv]
          simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]
          have hpow : (ℓ : ℤ_[ℓ]) ^ (2 * r) = (ℓ : ℤ_[ℓ]) ^ (r + 1) * (ℓ : ℤ_[ℓ]) ^ (r - 1) := by
            rw [← pow_add, ← h2r]
          rw [hpow]
          have h1inv : (Units.inv (1 : Matrix.GeneralLinearGroup (Fin n) ℤ_[ℓ])) =
              (1 : Matrix (Fin n) (Fin n) ℤ_[ℓ]) := rfl
          rw [h1inv]
          ring
        · simp only [evalGL, evalMatInv, evalDualTangent, redMatInvPoly, MvPolynomial.map_X,
            MvPolynomial.eval_X, dualTangentGL, dualTangentInvMat, TrivSqZeroExt.fst_add,
            TrivSqZeroExt.fst_inl, TrivSqZeroExt.fst_inr, add_zero]
          have h1inv : (Units.inv (1 : Matrix.GeneralLinearGroup (Fin n) ℤ_[ℓ])) =
              (1 : Matrix (Fin n) (Fin n) ℤ_[ℓ]) := rfl
          rw [h1inv]
          by_cases hp : i = j
          · subst hp; simp [Matrix.one_apply_eq]
          · simp [Matrix.one_apply_ne hp]
        · simp [evalDualTangent, redMatInvPoly, evalGL, evalMatInv, dualTangentGL,
            dualTangentInvMat, Z]
    rcases hXv with ⟨b₂, c₂, hexp₂, hfst₂, hsnd₂⟩
    let a₁ : ℤ_[ℓ] := evalGL (MvPolynomial.map (Int.castRingHom ℤ_[ℓ]) F) 1
    let a₂ : ℤ_[ℓ] := evalGL (MvPolynomial.map (Int.castRingHom ℤ_[ℓ]) (MvPolynomial.X v)) 1
    refine ⟨a₁ * b₂ + b₁ * a₂,
      a₁ * c₂ + c₁ * a₂ + (ℓ : ℤ_[ℓ]) ^ (r - 1) * (b₁ * b₂) +
        (ℓ : ℤ_[ℓ]) ^ r * (b₁ * c₂ + c₁ * b₂) + (ℓ : ℤ_[ℓ]) ^ (r + 1) * (c₁ * c₂), ?_, ?_, ?_⟩
    · have hmul_y :
          evalGL (MvPolynomial.map (Int.castRingHom ℤ_[ℓ]) (F * MvPolynomial.X v)) y =
          evalGL (MvPolynomial.map (Int.castRingHom ℤ_[ℓ]) F) y *
          evalGL (MvPolynomial.map (Int.castRingHom ℤ_[ℓ]) (MvPolynomial.X v)) y := by
        simp [evalGL, evalMatInv]
      have hmul_1 :
          evalGL (MvPolynomial.map (Int.castRingHom ℤ_[ℓ]) (F * MvPolynomial.X v)) 1 = a₁ * a₂ := by
        simp [a₁, a₂, evalGL, evalMatInv]
      rw [hmul_y, hmul_1, hexp₁, hexp₂]
      have hpow1 : (ℓ : ℤ_[ℓ]) ^ r * (ℓ : ℤ_[ℓ]) ^ r = (ℓ : ℤ_[ℓ]) ^ (r + 1) * (ℓ : ℤ_[ℓ]) ^ (r - 1) := by
        rw [← pow_add, ← pow_add, ← two_mul, h2r]
      have hpow2 : (ℓ : ℤ_[ℓ]) ^ r * (ℓ : ℤ_[ℓ]) ^ (r + 1) = (ℓ : ℤ_[ℓ]) ^ (r + 1) * (ℓ : ℤ_[ℓ]) ^ r :=
        mul_comm _ _
      calc (a₁ + (ℓ : ℤ_[ℓ]) ^ r * b₁ + (ℓ : ℤ_[ℓ]) ^ (r + 1) * c₁) *
            (a₂ + (ℓ : ℤ_[ℓ]) ^ r * b₂ + (ℓ : ℤ_[ℓ]) ^ (r + 1) * c₂)
          = a₁ * a₂ + (ℓ : ℤ_[ℓ]) ^ r * (a₁ * b₂ + b₁ * a₂) +
            (ℓ : ℤ_[ℓ]) ^ (r + 1) * (a₁ * c₂ + c₁ * a₂) +
            ((ℓ : ℤ_[ℓ]) ^ r * (ℓ : ℤ_[ℓ]) ^ r) * (b₁ * b₂) +
            ((ℓ : ℤ_[ℓ]) ^ r * (ℓ : ℤ_[ℓ]) ^ (r + 1)) * (b₁ * c₂ + c₁ * b₂) +
            ((ℓ : ℤ_[ℓ]) ^ (r + 1) * (ℓ : ℤ_[ℓ]) ^ (r + 1)) * (c₁ * c₂) := by ring
        _ = _ := by rw [hpow1, hpow2]; ring
    · have h1 : evalGL (MvPolynomial.map (Int.castRingHom ℤ_[ℓ]) (F * MvPolynomial.X v)) 1 = a₁ * a₂ := by
        simp [a₁, a₂, evalGL, evalMatInv]
      have h2 : evalDualTangent (redMatInvPoly ℓ (F * MvPolynomial.X v)) Z =
          evalDualTangent (redMatInvPoly ℓ F) Z *
          evalDualTangent (redMatInvPoly ℓ (MvPolynomial.X v)) Z := by
        simp [evalDualTangent, redMatInvPoly, evalGL, evalMatInv]
      rw [h1, h2, map_mul, TrivSqZeroExt.fst_mul, hfst₁, hfst₂]
    · have h2 : evalDualTangent (redMatInvPoly ℓ (F * MvPolynomial.X v)) Z =
          evalDualTangent (redMatInvPoly ℓ F) Z *
          evalDualTangent (redMatInvPoly ℓ (MvPolynomial.X v)) Z := by
        simp [evalDualTangent, redMatInvPoly, evalGL, evalMatInv]
      rw [h2, map_add, map_mul, map_mul, TrivSqZeroExt.snd_mul, smul_eq_mul,
        MulOpposite.smul_eq_mul_unop, MulOpposite.unop_op]
      dsimp only [a₁, a₂]
      rw [hfst₁, hfst₂, hsnd₁, hsnd₂]

/-- **Tangent Reduction for `K_r / K_{r+1}` (`v1` Section 6.3, line 2477):**
If `r ≥ 1`, `y.val = 1 + ℓ^r • Zhat`, and `F : MvPolynomial (MatInvVar n) ℤ` vanishes on both
`y` and `1` in `ℤ_[ℓ]`, then `(evalDualTangent (redMatInvPoly ℓ F) (Zhat.map PadicInt.toZMod)).snd = 0`! -/
theorem padic_congruence_tangent_vanish
    {n ℓ r : ℕ} [Fact ℓ.Prime] (hr : 1 ≤ r)
    (y : Matrix.GeneralLinearGroup (Fin n) ℤ_[ℓ])
    (Zhat : Matrix (Fin n) (Fin n) ℤ_[ℓ])
    (hy : y.val = 1 + ((ℓ : ℤ_[ℓ]) ^ r) • Zhat)
    (F : MvPolynomial (MatInvVar n) ℤ)
    (hFy : evalGL (MvPolynomial.map (Int.castRingHom ℤ_[ℓ]) F) y = 0)
    (hF1 : evalGL (MvPolynomial.map (Int.castRingHom ℤ_[ℓ]) F) 1 = 0) :
    (evalDualTangent (redMatInvPoly ℓ F) (Zhat.map PadicInt.toZMod)).snd = 0 := by
  have hℓPrime : Nat.Prime ℓ := Fact.out
  rcases padic_congruence_poly_first_order hr y Zhat hy F with ⟨b, c, hexp, _, hsnd⟩
  rw [hFy, hF1, zero_add] at hexp
  have hfac : (ℓ : ℤ_[ℓ]) ^ r * (b + (ℓ : ℤ_[ℓ]) * c) = 0 := by
    calc (ℓ : ℤ_[ℓ]) ^ r * (b + (ℓ : ℤ_[ℓ]) * c)
        = (ℓ : ℤ_[ℓ]) ^ r * b + (ℓ : ℤ_[ℓ]) ^ (r + 1) * c := by rw [pow_succ]; ring
      _ = 0 := hexp.symm
  have hℓ_ne : (ℓ : ℤ_[ℓ]) ≠ 0 := by
    exact_mod_cast hℓPrime.ne_zero
  have hbc : b + (ℓ : ℤ_[ℓ]) * c = 0 :=
    (mul_eq_zero.mp hfac).resolve_left (pow_ne_zero r hℓ_ne)
  have hb_eq : b = -((ℓ : ℤ_[ℓ]) * c) := eq_neg_of_add_eq_zero_left hbc
  rw [← hsnd, hb_eq, map_neg, map_mul, map_natCast, CharP.cast_eq_zero, zero_mul, neg_zero]

/-- Helper: if `M.map PadicInt.toZMod = 0`, then `M = ℓ • W` for some `W : Mat_n(ℤ_[ℓ])`. -/
private lemma exists_padic_smul_of_map_toZMod_eq_zero
    {n ℓ : ℕ} [Fact ℓ.Prime] (M : Matrix (Fin n) (Fin n) ℤ_[ℓ])
    (hM : M.map PadicInt.toZMod = 0) :
    ∃ W : Matrix (Fin n) (Fin n) ℤ_[ℓ], M = (ℓ : ℤ_[ℓ]) • W := by
  have hdvd : ∀ i j : Fin n, (ℓ : ℤ_[ℓ]) ∣ M i j := by
    intro i j
    have h0 : PadicInt.toZMod (M i j) = 0 :=
      congrArg (fun A : Matrix (Fin n) (Fin n) (ZMod ℓ) => A i j) hM
    have hker : M i j ∈ RingHom.ker (PadicInt.toZMod : ℤ_[ℓ] →+* ZMod ℓ) := h0
    rw [PadicInt.ker_toZMod, PadicInt.maximalIdeal_eq_span_p, Ideal.mem_span_singleton] at hker
    exact hker
  choose Wentry hWentry using hdvd
  exact ⟨Matrix.of Wentry, Matrix.ext fun i j => hWentry i j⟩

/-- **Congruence-Kernel `ℓ`-Adic Closure Theorem (`v1` Section 6.3, lines 2491–2501):**
If `Gamma` is closed in `Matrix (Fin n) (Fin n) ℤ_[ℓ]`, every element of `K_r ∩ S` (`r ≥ 1`)
has its `ℓ^r`-tangent in `LieS`, and `Gamma ⊓ S` surjects onto `LieS` at every level `r ≥ 1`,
then the entire first congruence kernel `K_1 ∩ S` is contained in `Gamma ⊓ S`! -/
theorem congruence_kernel_le_closed_subgroup
    {n ℓ : ℕ} [Fact ℓ.Prime]
    (Gamma S : Subgroup (Matrix.GeneralLinearGroup (Fin n) ℤ_[ℓ]))
    (LieS : Submodule (ZMod ℓ) (Matrix (Fin n) (Fin n) (ZMod ℓ)))
    (hGamma_closed :
      IsClosed { A : Matrix (Fin n) (Fin n) ℤ_[ℓ] | ∃ g ∈ Gamma, g.val = A })
    (hK_tangent :
      ∀ (r : ℕ), 1 ≤ r →
        ∀ (y : Matrix.GeneralLinearGroup (Fin n) ℤ_[ℓ]) (Zhat : Matrix (Fin n) (Fin n) ℤ_[ℓ]),
          y ∈ S → y.val = 1 + ((ℓ : ℤ_[ℓ]) ^ r) • Zhat → Zhat.map PadicInt.toZMod ∈ LieS)
    (hsurj :
      ∀ (r : ℕ), 1 ≤ r → ∀ Z ∈ LieS,
        ∃ (g : Matrix.GeneralLinearGroup (Fin n) ℤ_[ℓ]) (Zhat : Matrix (Fin n) (Fin n) ℤ_[ℓ]),
          g ∈ Gamma ⊓ S ∧
          g.val = 1 + ((ℓ : ℤ_[ℓ]) ^ r) • Zhat ∧
          Zhat.map PadicInt.toZMod = Z) :
    (padicReductionHom (n := n) (ℓ := ℓ)).ker ⊓ S ≤ Gamma ⊓ S := by
  have hℓPrime : Nat.Prime ℓ := Fact.out
  intro x hx
  rcases hx with ⟨hx_ker, hx_S⟩
  refine ⟨?_, hx_S⟩
  -- Step 0: `x.val - 1` reduces to `0 mod ℓ`, so `x.val = 1 + ℓ^1 • W₀`.
  have hx_sub_map : (x.val - 1).map PadicInt.toZMod = 0 := by
    have hval1 : x.val.map PadicInt.toZMod = 1 := congrArg Units.val hx_ker
    ext i j
    simp only [Matrix.map_apply, Matrix.sub_apply, map_sub, Matrix.zero_apply]
    have h1 : PadicInt.toZMod (x.val i j) = (1 : Matrix (Fin n) (Fin n) (ZMod ℓ)) i j :=
      congrArg (fun A : Matrix (Fin n) (Fin n) (ZMod ℓ) => A i j) hval1
    rw [h1]
    by_cases hij : i = j
    · subst hij; simp [Matrix.one_apply_eq]
    · simp [Matrix.one_apply_ne hij]
  rcases exists_padic_smul_of_map_toZMod_eq_zero (x.val - 1) hx_sub_map with ⟨W₀, hW₀⟩
  -- Step 1: Inductive lifting `p_r ∈ Gamma ⊓ S` with `(p_r⁻¹ * x).val = 1 + ℓ^(r+1) • W_r`.
  let StepState (r : ℕ) :=
    { p : Matrix.GeneralLinearGroup (Fin n) ℤ_[ℓ] × Matrix (Fin n) (Fin n) ℤ_[ℓ] //
      p.1 ∈ Gamma ⊓ S ∧ (p.1⁻¹ * x).val = 1 + ((ℓ : ℤ_[ℓ]) ^ (r + 1)) • p.2 }
  have hbase : StepState 0 := by
    refine ⟨(1, W₀), ⟨⟨Gamma.one_mem, S.one_mem⟩, ?_⟩⟩
    simp only [inv_one, one_mul, zero_add, pow_one]
    exact eq_add_of_sub_eq' hW₀
  have hstep : ∀ (r : ℕ), StepState r → StepState (r + 1) := by
    intro r ⟨⟨p, W⟩, hp_mem, hp_eq⟩
    have hy_S : p⁻¹ * x ∈ S := S.mul_mem (S.inv_mem hp_mem.2) hx_S
    have hZ_mem : W.map PadicInt.toZMod ∈ LieS :=
      hK_tangent (r + 1) (Nat.succ_pos r) (p⁻¹ * x) W hy_S hp_eq
    have hlift := hsurj (r + 1) (Nat.succ_pos r) (W.map PadicInt.toZMod) hZ_mem
    let g := Classical.choose hlift
    have hg_spec := Classical.choose_spec hlift
    let Zhat := Classical.choose hg_spec
    have hZhat_spec := Classical.choose_spec hg_spec
    rcases hZhat_spec with ⟨hg_mem, hg_val, hZhat_map⟩
    -- `W - Zhat` maps to `0 mod ℓ`, hence `W - Zhat = ℓ • U`.
    have hdiff_map : (W - Zhat).map PadicInt.toZMod = 0 := by
      ext i j
      simp only [Matrix.map_apply, Matrix.sub_apply, map_sub, Matrix.zero_apply]
      have h1 := congrArg (fun A : Matrix (Fin n) (Fin n) (ZMod ℓ) => A i j) hZhat_map
      simp only [Matrix.map_apply] at h1
      rw [h1, sub_self]
    have hU_ex := exists_padic_smul_of_map_toZMod_eq_zero (W - Zhat) hdiff_map
    let U := Classical.choose hU_ex
    have hU_eq : W - Zhat = (ℓ : ℤ_[ℓ]) • U := Classical.choose_spec hU_ex
    refine ⟨(p * g, g.inv * U), ⟨⟨Gamma.mul_mem hp_mem.1 hg_mem.1, S.mul_mem hp_mem.2 hg_mem.2⟩, ?_⟩⟩
    have hsub : (p⁻¹ * x).val - g.val = ((ℓ : ℤ_[ℓ]) ^ (r + 2)) • U := by
      rw [hp_eq, hg_val]
      have h1 : (1 + ((ℓ : ℤ_[ℓ]) ^ (r + 1)) • W) - (1 + ((ℓ : ℤ_[ℓ]) ^ (r + 1)) • Zhat) =
          ((ℓ : ℤ_[ℓ]) ^ (r + 1)) • (W - Zhat) := by
        rw [smul_sub]; abel
      rw [h1, hU_eq, smul_smul, ← pow_succ]
    have hmul_val : ((p * g)⁻¹ * x).val = g.inv * (p⁻¹ * x).val := by
      rw [mul_inv_rev, mul_assoc]
      rfl
    rw [hmul_val]
    have hident : g.inv * (p⁻¹ * x).val = 1 + g.inv * ((p⁻¹ * x).val - g.val) := by
      rw [mul_sub, g.inv_val]; abel
    rw [hident, hsub, Matrix.mul_smul]
  let seq : ∀ r : ℕ, StepState r := Nat.rec hbase hstep
  -- Step 2: `seq r` satisfies `(seq r).1.1.val → x.val` entrywise in `ℤ_[ℓ]`.
  have htendsto : Filter.Tendsto (fun r => (seq r).1.1.val) Filter.atTop (nhds x.val) := by
    change Filter.Tendsto (fun r (i : Fin n) (j : Fin n) => (seq r).1.1.val i j)
      Filter.atTop (nhds (fun i j => x.val i j))
    rw [tendsto_pi_nhds]
    intro i
    rw [tendsto_pi_nhds]
    intro j
    rw [Metric.tendsto_atTop]
    intro ε hε
    have hinv_lt : ((ℓ : ℝ)⁻¹) < 1 := by
      have hℓ_gt : (1 : ℝ) < (ℓ : ℝ) := by exact_mod_cast hℓPrime.one_lt
      exact inv_lt_one_of_one_lt₀ hℓ_gt
    have hinv_nn : (0 : ℝ) ≤ (ℓ : ℝ)⁻¹ := inv_nonneg.mpr (Nat.cast_nonneg ℓ)
    have hpow0 := tendsto_pow_atTop_nhds_zero_of_lt_one hinv_nn hinv_lt
    rcases (Metric.tendsto_atTop.mp hpow0 ε hε) with ⟨R, hR⟩
    refine ⟨R, fun r hr => ?_⟩
    have hp_eq : ((seq r).1.1⁻¹ * x).val = 1 + ((ℓ : ℤ_[ℓ]) ^ (r + 1)) • (seq r).1.2 :=
      (seq r).2.2
    have hdiff_mat : (seq r).1.1.val - x.val =
        ((ℓ : ℤ_[ℓ]) ^ (r + 1)) • (-((seq r).1.1.val * (seq r).1.2)) := by
      have hx_eq : x.val = (seq r).1.1.val * ((seq r).1.1⁻¹ * x).val := by
        have h1 : x = (seq r).1.1 * ((seq r).1.1⁻¹ * x) := by group
        exact congrArg Units.val h1
      rw [hx_eq, hp_eq, mul_add, mul_one, Matrix.mul_smul, smul_neg]
      abel
    have hdist_le : dist ((seq r).1.1.val i j) (x.val i j) ≤ ((ℓ : ℝ)⁻¹) ^ (r + 1) := by
      rw [dist_eq_norm]
      have hentry : (seq r).1.1.val i j - x.val i j =
          (ℓ : ℤ_[ℓ]) ^ (r + 1) * (-((seq r).1.1.val * (seq r).1.2)) i j := by
        have := congrArg (fun A : Matrix (Fin n) (Fin n) ℤ_[ℓ] => A i j) hdiff_mat
        simpa [Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul] using this
      rw [hentry, norm_mul, norm_pow, PadicInt.norm_p]
      have hle1 : ‖(-((seq r).1.1.val * (seq r).1.2)) i j‖ ≤ 1 := PadicInt.norm_le_one _
      calc ((ℓ : ℝ)⁻¹) ^ (r + 1) * ‖(-((seq r).1.1.val * (seq r).1.2)) i j‖
          ≤ ((ℓ : ℝ)⁻¹) ^ (r + 1) * 1 := mul_le_mul_of_nonneg_left hle1 (pow_nonneg hinv_nn _)
        _ = ((ℓ : ℝ)⁻¹) ^ (r + 1) := mul_one _
    have hR' := hR (r + 1) (Nat.le_succ_of_le hr)
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (pow_nonneg hinv_nn _)] at hR'
    exact lt_of_le_of_lt hdist_le hR'
  -- Step 3: Closedness of `Gamma` gives `∃ g ∈ Gamma, g.val = x.val`, hence `x ∈ Gamma`!
  have hmem_set : x.val ∈ { A : Matrix (Fin n) (Fin n) ℤ_[ℓ] | ∃ g ∈ Gamma, g.val = A } :=
    hGamma_closed.mem_of_tendsto htendsto
      (Filter.Eventually.of_forall fun r => ⟨(seq r).1.1, (seq r).2.1.1, rfl⟩)
  rcases hmem_set with ⟨g, hg_mem, hg_val⟩
  have hgx : g = x := Units.ext hg_val
  rwa [← hgx]

end IntegralMTBrauer
