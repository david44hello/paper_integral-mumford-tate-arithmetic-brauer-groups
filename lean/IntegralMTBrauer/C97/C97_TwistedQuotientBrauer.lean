-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import IntegralMTBrauer.Defs.C97Interfaces
public import IntegralMTBrauer.C97.C97_BrauerKummerDescent

import Mathlib.Algebra.MvPolynomial.Degrees
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.Tactic

@[expose] public section

namespace IntegralMTBrauer

/-! ## Concrete Degree-2 Twisted-Quotient Brauer Action on `ℂ^n` (`v1` lines 2573--2596)

Constructs and verifies the concrete degree-2 invariant-vector polynomials
`twistedQuotActPoly P S t τ i j = (P X S)_{i,j} · (τ Y t) - δ_{i,j}` on the actual joint
ambient space `ℂ^n = (H²(X) ⊕ T) ⊗ T∨` of `M_complex ⊆ GL_n(ℂ)`, eliminating free `D_Br`,
free `actPoly`, `hactPoly_deg`, abstract `V_H2`, `ρV`, `D_NS`, `eW`, `c_W`, `hact_compat`, and
`hNo_M_inv` from `GeometricBrauerInputC97`! -/

section TwistedQuotientBrauer

/-- `tateInvCharPoly t τ` has total degree at most `1`. -/
theorem tateInvCharPoly_totalDegree_le_one {n : ℕ} (t τ : Fin n → ℤ) :
    (tateInvCharPoly t τ).totalDegree ≤ 1 := by
  unfold tateInvCharPoly
  refine (MvPolynomial.totalDegree_finsetSum Finset.univ _).trans ?_
  rw [Finset.sup_le_iff]
  intro u _
  refine (MvPolynomial.totalDegree_finsetSum Finset.univ _).trans ?_
  rw [Finset.sup_le_iff]
  intro v _
  refine (MvPolynomial.totalDegree_mul _ _).trans ?_
  rw [MvPolynomial.totalDegree_C, zero_add]
  exact (MvPolynomial.totalDegree_X _).le

/-- Every entry `twistedQuotActPoly P S t τ i j` has total degree at most `2` (`D_Br = 2`). -/
theorem twistedQuotActPoly_totalDegree_le_two {n transcRank : ℕ}
    (P : Matrix (Fin transcRank) (Fin n) ℤ)
    (S : Matrix (Fin n) (Fin transcRank) ℤ)
    (t τ : Fin n → ℤ) (i j : Fin transcRank) :
    (twistedQuotActPoly P S t τ i j).totalDegree ≤ 2 := by
  unfold twistedQuotActPoly
  have hL : (Finset.univ.sum fun a : Fin n =>
      Finset.univ.sum fun b : Fin n =>
        (MvPolynomial.C (P i a * S b j) * MvPolynomial.X (Sum.inl (a, b)) :
          MvPolynomial (MatInvVar n) ℤ)).totalDegree ≤ 1 := by
    refine (MvPolynomial.totalDegree_finsetSum Finset.univ _).trans ?_
    rw [Finset.sup_le_iff]
    intro a _
    refine (MvPolynomial.totalDegree_finsetSum Finset.univ _).trans ?_
    rw [Finset.sup_le_iff]
    intro b _
    refine (MvPolynomial.totalDegree_mul _ _).trans ?_
    rw [MvPolynomial.totalDegree_C, zero_add]
    exact (MvPolynomial.totalDegree_X _).le
  have hprod : ((Finset.univ.sum fun a : Fin n =>
      Finset.univ.sum fun b : Fin n =>
        MvPolynomial.C (P i a * S b j) * MvPolynomial.X (Sum.inl (a, b))) *
      tateInvCharPoly t τ).totalDegree ≤ 2 := by
    refine (MvPolynomial.totalDegree_mul _ _).trans ?_
    have hR := tateInvCharPoly_totalDegree_le_one t τ
    omega
  have hdelta : ((if i = j then (1 : MvPolynomial (MatInvVar n) ℤ) else 0)).totalDegree ≤ 2 := by
    by_cases hij : i = j
    · rw [ite_eq_left_iff.mpr (fun h => (h hij).elim), MvPolynomial.totalDegree_one]
      exact Nat.zero_le 2
    · rw [ite_eq_right_iff.mpr (fun h => (hij h).elim), MvPolynomial.totalDegree_zero]
      exact Nat.zero_le 2
  exact (MvPolynomial.totalDegree_sub _ _).trans (max_le hprod hdelta)

/-- At `g = 1`, `tateInvCharVal t τ 1 = 1` whenever `τ · t = 1`. -/
theorem tateInvCharVal_one {n : ℕ} {t τ : Fin n → ℤ}
    (hdot : Finset.univ.sum (fun k : Fin n => τ k * t k) = 1) :
    tateInvCharVal t τ 1 = 1 := by
  unfold tateInvCharVal
  have h1 : ∀ u : Fin n,
      (Finset.univ.sum fun v : Fin n => ((τ u * t v : ℤ) : ℂ) * (1 : Matrix (Fin n) (Fin n) ℂ) u v) =
      ((τ u * t u : ℤ) : ℂ) := fun u => by
    rw [Finset.sum_eq_single u]
    · simp
    · intro v _ hvu; simp [Matrix.one_apply_ne (Ne.symm hvu)]
    · intro hu; exact (hu (Finset.mem_univ u)).elim
  change Finset.univ.sum (fun u : Fin n =>
      Finset.univ.sum fun v : Fin n =>
        ((τ u * t v : ℤ) : ℂ) * (1 : Matrix (Fin n) (Fin n) ℂ) u v) = 1
  simp_rw [h1]
  have hcast : (Finset.univ.sum fun u : Fin n => ((τ u * t u : ℤ) : ℂ)) =
      ((Finset.univ.sum fun u : Fin n => τ u * t u : ℤ) : ℂ) := by
    rw [Int.cast_sum]
  rw [hcast, hdot, Int.cast_one]

/-- When `τ · t = 1` and `g, h` stabilize the Tate line `ℂ · t`, `tateInvCharVal t τ` is
multiplicative (`tateInvCharVal t τ (g * h) = tateInvCharVal t τ g * tateInvCharVal t τ h`). -/
theorem tateInvCharVal_mul {n : ℕ} {t τ : Fin n → ℤ}
    (hdot : Finset.univ.sum (fun k : Fin n => τ k * t k) = 1)
    {g h : Matrix.GeneralLinearGroup (Fin n) ℂ}
    (hg : ∃ χ : ℂ, g.val.mulVec (fun k => (t k : ℂ)) = χ • (fun k => (t k : ℂ)))
    (hh : ∃ χ : ℂ, h.val.mulVec (fun k => (t k : ℂ)) = χ • (fun k => (t k : ℂ))) :
    tateInvCharVal t τ (g * h) = tateInvCharVal t τ g * tateInvCharVal t τ h := by
  let tC : Fin n → ℂ := fun k => (t k : ℂ)
  let τC : Fin n → ℂ := fun k => (τ k : ℂ)
  have hdotC : Finset.univ.sum (fun k : Fin n => τC k * tC k) = 1 := by
    have h1 : (Finset.univ.sum fun k : Fin n => τC k * tC k) =
        ((Finset.univ.sum fun k : Fin n => τ k * t k : ℤ) : ℂ) := by
      simp [τC, tC, Int.cast_sum]
    rw [h1, hdot, Int.cast_one]
  have htC_ne : tC ≠ 0 := by
    intro h0
    have hz : Finset.univ.sum (fun k : Fin n => τC k * tC k) = 0 := by
      refine Finset.sum_eq_zero fun k _ => ?_
      have hk : tC k = 0 := congrFun h0 k
      rw [hk, mul_zero]
    rw [hdotC] at hz
    exact one_ne_zero hz
  have heig_val : ∀ (u : Matrix.GeneralLinearGroup (Fin n) ℂ) (χ : ℂ),
      u.val.mulVec tC = χ • tC → tateInvCharVal t τ u = χ⁻¹ := by
    intro u χ hu
    have hχ_ne : χ ≠ 0 := by
      intro h0
      rw [h0, zero_smul] at hu
      have h1 : tC = 0 := by
        calc tC = (1 : Matrix (Fin n) (Fin n) ℂ).mulVec tC := (Matrix.one_mulVec tC).symm
          _ = (u.inv * u.val).mulVec tC := by rw [u.inv_val]
          _ = u.inv.mulVec (u.val.mulVec tC) := (Matrix.mulVec_mulVec tC u.inv u.val).symm
          _ = u.inv.mulVec 0 := by rw [hu]
          _ = 0 := Matrix.mulVec_zero _
      exact htC_ne h1
    have hinv_t : u.inv.mulVec tC = χ⁻¹ • tC := by
      have h1 : χ • (u.inv.mulVec tC) = tC := by
        calc χ • (u.inv.mulVec tC) = u.inv.mulVec (χ • tC) := (Matrix.mulVec_smul _ _ _).symm
          _ = u.inv.mulVec (u.val.mulVec tC) := by rw [hu]
          _ = (u.inv * u.val).mulVec tC := Matrix.mulVec_mulVec tC u.inv u.val
          _ = (1 : Matrix (Fin n) (Fin n) ℂ).mulVec tC := by rw [u.inv_val]
          _ = tC := Matrix.one_mulVec tC
      calc u.inv.mulVec tC = χ⁻¹ • (χ • u.inv.mulVec tC) := by
            rw [smul_smul, inv_mul_cancel₀ hχ_ne, one_smul]
        _ = χ⁻¹ • tC := by rw [h1]
    unfold tateInvCharVal
    calc Finset.univ.sum (fun a : Fin n =>
            Finset.univ.sum fun b : Fin n => ((τ a * t b : ℤ) : ℂ) * u.inv a b)
        = Finset.univ.sum (fun a : Fin n => τC a * (u.inv.mulVec tC a)) := by
            refine Finset.sum_congr rfl fun a _ => ?_
            simp only [Matrix.mulVec, dotProduct, τC, tC, Finset.mul_sum]
            refine Finset.sum_congr rfl fun b _ => ?_
            push_cast; ring
      _ = Finset.univ.sum (fun a : Fin n => τC a * (χ⁻¹ * tC a)) := by
            refine Finset.sum_congr rfl fun a _ => by rw [hinv_t]; rfl
      _ = χ⁻¹ * Finset.univ.sum (fun a : Fin n => τC a * tC a) := by
            rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun a _ => by ring
      _ = χ⁻¹ := by rw [hdotC, mul_one]
  rcases hg with ⟨χg, hχg⟩
  rcases hh with ⟨χh, hχh⟩
  have hgh : (g * h).val.mulVec tC = (χg * χh) • tC := by
    change (g.val * h.val).mulVec tC = (χg * χh) • tC
    rw [← Matrix.mulVec_mulVec, hχh, Matrix.mulVec_smul, hχg, smul_smul, mul_comm χh χg]
  rw [heig_val (g * h) (χg * χh) hgh, heig_val g χg hχg, heig_val h χh hχh, mul_inv]

/-- Concrete twisted action `twistedAmbientAction t τ` sends `1` to `LinearMap.id`. -/
theorem twistedAmbientAction_one {n : ℕ} {t τ : Fin n → ℤ}
    (hdot : Finset.univ.sum (fun k : Fin n => τ k * t k) = 1) :
    twistedAmbientAction t τ 1 = LinearMap.id := by
  unfold twistedAmbientAction
  rw [tateInvCharVal_one hdot, one_smul]
  exact Matrix.toLin'_one

/-- Concrete twisted action `twistedAmbientAction t τ` is multiplicative on `M_complex`. -/
theorem twistedAmbientAction_mul {n : ℕ} {t τ : Fin n → ℤ}
    (hdot : Finset.univ.sum (fun k : Fin n => τ k * t k) = 1)
    {g h : Matrix.GeneralLinearGroup (Fin n) ℂ}
    (hg : ∃ χ : ℂ, g.val.mulVec (fun k => (t k : ℂ)) = χ • (fun k => (t k : ℂ)))
    (hh : ∃ χ : ℂ, h.val.mulVec (fun k => (t k : ℂ)) = χ • (fun k => (t k : ℂ))) :
    twistedAmbientAction t τ (g * h) =
      (twistedAmbientAction t τ g).comp (twistedAmbientAction t τ h) := by
  ext v
  simp only [twistedAmbientAction, LinearMap.comp_apply, LinearMap.smul_apply,
    Matrix.toLin'_apply, Units.val_mul, ← Matrix.mulVec_mulVec, Matrix.mulVec_smul,
    smul_smul, tateInvCharVal_mul hdot hg hh]

/-- Exact evaluation of `twistedQuotActPoly P S t τ` at `g ∈ GL_n(ℂ)` against `w : ℂ^transcRank`:
`∑ j, evalGL(A_{i,j}, g) * w j = (P_ℂ *ᵥ twistedAmbientAction t τ g (S_ℂ *ᵥ w) - w) i`. -/
theorem evalGL_twistedQuotActPoly {n transcRank : ℕ}
    (P : Matrix (Fin transcRank) (Fin n) ℤ)
    (S : Matrix (Fin n) (Fin transcRank) ℤ)
    (t τ : Fin n → ℤ)
    (g : Matrix.GeneralLinearGroup (Fin n) ℂ)
    (w : Fin transcRank → ℂ) (i : Fin transcRank) :
    Finset.univ.sum (fun j : Fin transcRank =>
      evalGL (MvPolynomial.map (Int.castRingHom ℂ) (twistedQuotActPoly P S t τ i j)) g * w j) =
    ((P.map (Int.castRingHom ℂ)).mulVec
      (twistedAmbientAction t τ g ((S.map (Int.castRingHom ℂ)).mulVec w))) i - w i := by
  have heval_char : evalGL (MvPolynomial.map (Int.castRingHom ℂ) (tateInvCharPoly t τ)) g =
      tateInvCharVal t τ g := by
    unfold tateInvCharPoly tateInvCharVal evalGL evalMatInv
    simp only [map_sum, map_mul, MvPolynomial.map_C, MvPolynomial.map_X, MvPolynomial.eval_C,
      MvPolynomial.eval_X, Int.coe_castRingHom, Int.cast_mul]
  have heval_ij : ∀ j : Fin transcRank,
      evalGL (MvPolynomial.map (Int.castRingHom ℂ) (twistedQuotActPoly P S t τ i j)) g =
      (Finset.univ.sum fun a : Fin n =>
        Finset.univ.sum fun b : Fin n =>
          ((P i a : ℂ) * g.val a b * (S b j : ℂ))) * tateInvCharVal t τ g -
      (if i = j then (1 : ℂ) else 0) := by
    intro j
    unfold twistedQuotActPoly evalGL evalMatInv
    rw [map_sub, map_sub, map_mul, map_mul]
    congr 1
    · congr 1
      simp only [map_sum, map_mul, MvPolynomial.map_C, MvPolynomial.map_X, MvPolynomial.eval_C,
        MvPolynomial.eval_X, Int.coe_castRingHom]
      refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => by ring
    · by_cases hij : i = j
      · simp [hij]
      · simp [hij]
  simp_rw [heval_ij, sub_mul]
  rw [Finset.sum_sub_distrib]
  have hdelta : (Finset.univ.sum fun j : Fin transcRank =>
      (if i = j then (1 : ℂ) else 0) * w j) = w i := by
    rw [Finset.sum_eq_single i]
    · simp
    · intro j _ hji; simp [Ne.symm hji]
    · intro hi; exact (hi (Finset.mem_univ i)).elim
  rw [hdelta]
  congr 1
  simp only [twistedAmbientAction, LinearMap.smul_apply, Matrix.toLin'_apply,
    Pi.smul_apply, smul_eq_mul, Matrix.mulVec, dotProduct,
    Matrix.map_apply, Int.coe_castRingHom]
  calc Finset.univ.sum (fun j : Fin transcRank =>
          (Finset.univ.sum fun a : Fin n =>
            Finset.univ.sum fun b : Fin n =>
              (P i a : ℂ) * g.val a b * (S b j : ℂ)) * tateInvCharVal t τ g * w j)
      = tateInvCharVal t τ g *
        Finset.univ.sum (fun j : Fin transcRank =>
          Finset.univ.sum fun a : Fin n =>
            Finset.univ.sum fun b : Fin n =>
              (P i a : ℂ) * g.val a b * (S b j : ℂ) * w j) := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun j _ => ?_
          rw [Finset.sum_mul, Finset.sum_mul, Finset.mul_sum]
          refine Finset.sum_congr rfl fun a _ => ?_
          rw [Finset.sum_mul, Finset.sum_mul, Finset.mul_sum]
          refine Finset.sum_congr rfl fun b _ => by ring
    _ = tateInvCharVal t τ g *
        Finset.univ.sum (fun a : Fin n =>
          (P i a : ℂ) * Finset.univ.sum fun b : Fin n =>
            g.val a b * Finset.univ.sum fun j : Fin transcRank =>
              (S b j : ℂ) * w j) := by
          congr 1
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun a _ => ?_
          rw [Finset.sum_comm, Finset.mul_sum]
          refine Finset.sum_congr rfl fun b _ => ?_
          rw [Finset.mul_sum, Finset.mul_sum]
          refine Finset.sum_congr rfl fun j _ => by ring
    _ = Finset.univ.sum (fun a : Fin n =>
          (P i a : ℂ) * (tateInvCharVal t τ g * Finset.univ.sum fun b : Fin n =>
            g.val a b * Finset.univ.sum fun j : Fin transcRank =>
              (S b j : ℂ) * w j)) := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun a _ => by ring

/-- **Concrete Quotient-Complement Equivalence, `c_W = 1` Action Compatibility, and `W^M = 0`
on `ℂ^n` (`v1` lines 2573--2596):**
Given `P * S = 1`, `M_complex`-stability of `ker P_ℂ`, an `M_complex`-stable complement
`W_transc` (`IsCompl (ker P_ℂ) W_transc`), and Lefschetz (1,1) (`ker P_ℂ = (ℂ^n)^{ρV}`),
constructs `eW : (Fin transcRank → ℂ) ≃ₗ[ℂ] W_transc` directly by inverting `P_ℂ|_{W_transc}`,
proves `hact_compat` with `c_W = 1`, and proves `W^M = 0` (`hNo_M_inv`) for `twistedQuotActPoly`! -/
theorem twistedQuotient_no_M_inv {n transcRank : ℕ}
    (M_complex : Set (Matrix.GeneralLinearGroup (Fin n) ℂ))
    (P : Matrix (Fin transcRank) (Fin n) ℤ)
    (S : Matrix (Fin n) (Fin transcRank) ℤ)
    (hPS : P * S = 1)
    (t τ : Fin n → ℤ)
    (hKerP_stable :
      ∀ g ∈ M_complex, ∀ v ∈ LinearMap.ker (Matrix.toLin' (P.map (Int.castRingHom ℂ))),
        twistedAmbientAction t τ g v ∈
          LinearMap.ker (Matrix.toLin' (P.map (Int.castRingHom ℂ))))
    (W_transc : Submodule ℂ (Fin n → ℂ))
    (hCompl : IsCompl (LinearMap.ker (Matrix.toLin' (P.map (Int.castRingHom ℂ)))) W_transc)
    (hW_stable :
      ∀ g ∈ M_complex, ∀ v ∈ W_transc, twistedAmbientAction t τ g v ∈ W_transc)
    (hLefschetz :
      ∀ v : Fin n → ℂ,
        v ∈ LinearMap.ker (Matrix.toLin' (P.map (Int.castRingHom ℂ))) ↔
          ∀ g ∈ M_complex, twistedAmbientAction t τ g v = v) :
    ∀ w : Fin transcRank → ℂ,
      (∀ g ∈ M_complex, ∀ i : Fin transcRank,
        Finset.univ.sum (fun j : Fin transcRank =>
          evalGL (MvPolynomial.map (Int.castRingHom ℂ) (twistedQuotActPoly P S t τ i j)) g * w j) = 0) →
      w = 0 := by
  let P_C : Matrix (Fin transcRank) (Fin n) ℂ := P.map (Int.castRingHom ℂ)
  let S_C : Matrix (Fin n) (Fin transcRank) ℂ := S.map (Int.castRingHom ℂ)
  have hPS_C : P_C * S_C = 1 := by
    change (P.map (Int.castRingHom ℂ)) * (S.map (Int.castRingHom ℂ)) = 1
    rw [← Matrix.map_mul, hPS, Matrix.map_one (Int.castRingHom ℂ) (map_zero _) (map_one _)]
  -- Invert `P_C` restricted to `W_transc`
  let eW_inv : W_transc →ₗ[ℂ] (Fin transcRank → ℂ) :=
    (Matrix.toLin' P_C).comp W_transc.subtype
  have heW_inj : Function.Injective eW_inv := by
    rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
    intro v hv
    have hv_ker : v.1 ∈ LinearMap.ker (Matrix.toLin' P_C) := hv
    have hv_inf : v.1 ∈ LinearMap.ker (Matrix.toLin' P_C) ⊓ W_transc := ⟨hv_ker, v.2⟩
    rw [hCompl.inf_eq_bot, Submodule.mem_bot] at hv_inf
    exact Subtype.ext hv_inf
  have heW_surj : Function.Surjective eW_inv := by
    intro w
    have hmem : S_C.mulVec w ∈ LinearMap.ker (Matrix.toLin' P_C) ⊔ W_transc := by
      rw [hCompl.codisjoint.eq_top]; exact Submodule.mem_top
    rcases Submodule.mem_sup.mp hmem with ⟨d, hd, u, hu, hdu⟩
    refine ⟨⟨u, hu⟩, ?_⟩
    change P_C.mulVec u = w
    have hd0 : P_C.mulVec d = 0 := hd
    calc P_C.mulVec u = P_C.mulVec d + P_C.mulVec u := by rw [hd0, zero_add]
      _ = P_C.mulVec (d + u) := (Matrix.mulVec_add P_C d u).symm
      _ = P_C.mulVec (S_C.mulVec w) := by rw [hdu]
      _ = (P_C * S_C).mulVec w := Matrix.mulVec_mulVec w P_C S_C
      _ = w := by rw [hPS_C, Matrix.one_mulVec]
  let eW : (Fin transcRank → ℂ) ≃ₗ[ℂ] W_transc :=
    (LinearEquiv.ofBijective eW_inv ⟨heW_inj, heW_surj⟩).symm
  have heW_P : ∀ w : Fin transcRank → ℂ, P_C.mulVec (eW w).1 = w := fun w =>
    (LinearEquiv.ofBijective eW_inv ⟨heW_inj, heW_surj⟩).apply_symm_apply w
  -- Apply `hNo_M_inv_of_lefschetz_compl` with `c_W = 1`!
  refine hNo_M_inv_of_lefschetz_compl (V := Fin n → ℂ)
    (fun g => twistedAmbientAction t τ g.1)
    (LinearMap.ker (Matrix.toLin' P_C)) W_transc
    (fun v => hLefschetz v) hCompl (fun g hg v hv => hW_stable g hg v hv)
    eW 1 one_ne_zero ?_
  intro g hg w i
  rw [evalGL_twistedQuotActPoly, one_mul]
  have hdiff_ker : S_C.mulVec w - (eW w).1 ∈ LinearMap.ker (Matrix.toLin' P_C) := by
    change P_C.mulVec (S_C.mulVec w - (eW w).1) = 0
    rw [Matrix.mulVec_sub, Matrix.mulVec_mulVec, hPS_C, Matrix.one_mulVec, heW_P w, sub_self]
  have hact_ker : twistedAmbientAction t τ g (S_C.mulVec w - (eW w).1) ∈
      LinearMap.ker (Matrix.toLin' P_C) := hKerP_stable g hg _ hdiff_ker
  have hP_eq : P_C.mulVec (twistedAmbientAction t τ g (S_C.mulVec w)) =
      P_C.mulVec (twistedAmbientAction t τ g (eW w).1) := by
    have h0 : P_C.mulVec (twistedAmbientAction t τ g (S_C.mulVec w - (eW w).1)) = 0 := hact_ker
    rw [map_sub, Matrix.mulVec_sub] at h0
    exact sub_eq_zero.mp h0
  rw [hP_eq]
  change (P_C.mulVec (twistedAmbientAction t τ g (eW w).1)) i - w i =
    (P_C.mulVec (twistedAmbientAction t τ g (eW w).1 - (eW w).1)) i
  rw [Matrix.mulVec_sub, Pi.sub_apply, heW_P w]

/-- **Quotient Action Compatibility for `T_V : lim H² → ℂ^n` with `c_denom = 1`:**
Whenever `g ∈ M_complex` stabilizes `ker P_ℂ` and `P * S = 1`, `twistedQuotActPoly` on `P_ℂ *ᵥ v`
equals `P_ℂ *ᵥ (twistedAmbientAction t τ g v - v)` for EVERY `v ∈ ℂ^n`, eliminating both `c_denom`
and explicit `actPoly` compatibility in `hKummer_system` in favor of pure `GalK'`-equivariance! -/
theorem twistedQuotient_proj_act_eq {n transcRank : ℕ}
    (M_complex : Set (Matrix.GeneralLinearGroup (Fin n) ℂ))
    (P : Matrix (Fin transcRank) (Fin n) ℤ)
    (S : Matrix (Fin n) (Fin transcRank) ℤ)
    (hPS : P * S = 1)
    (t τ : Fin n → ℤ)
    (hKerP_stable :
      ∀ g ∈ M_complex, ∀ v ∈ LinearMap.ker (Matrix.toLin' (P.map (Int.castRingHom ℂ))),
        twistedAmbientAction t τ g v ∈
          LinearMap.ker (Matrix.toLin' (P.map (Int.castRingHom ℂ))))
    {g : Matrix.GeneralLinearGroup (Fin n) ℂ} (hg : g ∈ M_complex)
    (v : Fin n → ℂ) (i : Fin transcRank) :
    let P_C : Matrix (Fin transcRank) (Fin n) ℂ := P.map (Int.castRingHom ℂ)
    Finset.univ.sum (fun j : Fin transcRank =>
      evalGL (MvPolynomial.map (Int.castRingHom ℂ) (twistedQuotActPoly P S t τ i j)) g *
        P_C.mulVec v j) =
    (P_C.mulVec (twistedAmbientAction t τ g v - v)) i := by
  intro P_C
  let S_C : Matrix (Fin n) (Fin transcRank) ℂ := S.map (Int.castRingHom ℂ)
  have hPS_C : P_C * S_C = 1 := by
    change (P.map (Int.castRingHom ℂ)) * (S.map (Int.castRingHom ℂ)) = 1
    rw [← Matrix.map_mul, hPS, Matrix.map_one (Int.castRingHom ℂ) (map_zero _) (map_one _)]
  rw [evalGL_twistedQuotActPoly]
  have hdiff_ker : S_C.mulVec (P_C.mulVec v) - v ∈ LinearMap.ker (Matrix.toLin' P_C) := by
    change P_C.mulVec (S_C.mulVec (P_C.mulVec v) - v) = 0
    rw [Matrix.mulVec_sub, Matrix.mulVec_mulVec, hPS_C, Matrix.one_mulVec, sub_self]
  have hact_ker : twistedAmbientAction t τ g (S_C.mulVec (P_C.mulVec v) - v) ∈
      LinearMap.ker (Matrix.toLin' P_C) := hKerP_stable g hg _ hdiff_ker
  have hP_eq : P_C.mulVec (twistedAmbientAction t τ g (S_C.mulVec (P_C.mulVec v))) =
      P_C.mulVec (twistedAmbientAction t τ g v) := by
    have h0 : P_C.mulVec (twistedAmbientAction t τ g (S_C.mulVec (P_C.mulVec v) - v)) = 0 := hact_ker
    rw [map_sub, Matrix.mulVec_sub] at h0
    exact sub_eq_zero.mp h0
  rw [hP_eq, Matrix.mulVec_sub, Pi.sub_apply]

/-- Concrete degree-2 integral matrix polynomial `B_{i,k}(X, Y) = (τ · Y t) · (P X (I - S P))_{i,k}`
measuring the failure of `P X` to factor through `P` (`v1` lines 2573--2596). Since `I - S P`
lands in `ker P_ℂ`, `B_{i,k}` vanishes identically on `M_complex` and hence its mod-`ℓ`
reduction vanishes on `reducedImage (Gamma ℓ)` via `hGeneric_integral_vanish ℓ 2`! -/
noncomputable def twistedQuotKernelPoly {n transcRank : ℕ}
    (P : Matrix (Fin transcRank) (Fin n) ℤ)
    (S : Matrix (Fin n) (Fin transcRank) ℤ)
    (t τ : Fin n → ℤ) (i : Fin transcRank) (k : Fin n) : MvPolynomial (MatInvVar n) ℤ :=
  let Q : Matrix (Fin n) (Fin n) ℤ := 1 - S * P
  (Finset.univ.sum fun a : Fin n =>
    Finset.univ.sum fun b : Fin n =>
      MvPolynomial.C (P i a * Q b k) * MvPolynomial.X (Sum.inl (a, b))) *
  tateInvCharPoly t τ

/-- Every entry `twistedQuotKernelPoly P S t τ i k` has total degree at most `2`. -/
theorem twistedQuotKernelPoly_totalDegree_le_two {n transcRank : ℕ}
    (P : Matrix (Fin transcRank) (Fin n) ℤ)
    (S : Matrix (Fin n) (Fin transcRank) ℤ)
    (t τ : Fin n → ℤ) (i : Fin transcRank) (k : Fin n) :
    (twistedQuotKernelPoly P S t τ i k).totalDegree ≤ 2 := by
  unfold twistedQuotKernelPoly
  have hL : (Finset.univ.sum fun a : Fin n =>
      Finset.univ.sum fun b : Fin n =>
        (MvPolynomial.C (P i a * ((1 : Matrix (Fin n) (Fin n) ℤ) - S * P) b k) *
          MvPolynomial.X (Sum.inl (a, b)) :
          MvPolynomial (MatInvVar n) ℤ)).totalDegree ≤ 1 := by
    refine (MvPolynomial.totalDegree_finsetSum Finset.univ _).trans ?_
    rw [Finset.sup_le_iff]
    intro a _
    refine (MvPolynomial.totalDegree_finsetSum Finset.univ _).trans ?_
    rw [Finset.sup_le_iff]
    intro b _
    refine (MvPolynomial.totalDegree_mul _ _).trans ?_
    rw [MvPolynomial.totalDegree_C, zero_add]
    exact (MvPolynomial.totalDegree_X _).le
  refine (MvPolynomial.totalDegree_mul _ _).trans ?_
  have hR := tateInvCharPoly_totalDegree_le_one t τ
  omega

/-- Whenever `P * S = 1` and `M_complex` stabilizes `ker P_ℂ`, every polynomial
`twistedQuotKernelPoly P S t τ i k` lies in `IntegralMatrixRelations M_complex 2`. -/
theorem twistedQuotKernelPoly_mem_integralRelations {n transcRank : ℕ}
    (M_complex : Set (Matrix.GeneralLinearGroup (Fin n) ℂ))
    (P : Matrix (Fin transcRank) (Fin n) ℤ)
    (S : Matrix (Fin n) (Fin transcRank) ℤ)
    (hPS : P * S = 1)
    (t τ : Fin n → ℤ)
    (hKerP_stable :
      ∀ g ∈ M_complex, ∀ v ∈ LinearMap.ker (Matrix.toLin' (P.map (Int.castRingHom ℂ))),
        twistedAmbientAction t τ g v ∈
          LinearMap.ker (Matrix.toLin' (P.map (Int.castRingHom ℂ))))
    (i : Fin transcRank) (k : Fin n) :
    twistedQuotKernelPoly P S t τ i k ∈ IntegralMatrixRelations M_complex 2 := by
  refine ⟨twistedQuotKernelPoly_totalDegree_le_two P S t τ i k, fun g hg => ?_⟩
  let Q : Matrix (Fin n) (Fin n) ℤ := 1 - S * P
  let P_C : Matrix (Fin transcRank) (Fin n) ℂ := P.map (Int.castRingHom ℂ)
  let S_C : Matrix (Fin n) (Fin transcRank) ℂ := S.map (Int.castRingHom ℂ)
  let Q_C : Matrix (Fin n) (Fin n) ℂ := Q.map (Int.castRingHom ℂ)
  have hPS_C : P_C * S_C = 1 := by
    change (P.map (Int.castRingHom ℂ)) * (S.map (Int.castRingHom ℂ)) = 1
    rw [← Matrix.map_mul, hPS, Matrix.map_one (Int.castRingHom ℂ) (map_zero _) (map_one _)]
  have hPQ : P * Q = 0 := by
    change P * (1 - S * P) = 0
    rw [Matrix.mul_sub, Matrix.mul_one, ← Matrix.mul_assoc, hPS, Matrix.one_mul, sub_self]
  have hPQ_C : P_C * Q_C = 0 := by
    change (P.map (Int.castRingHom ℂ)) * (Q.map (Int.castRingHom ℂ)) = 0
    rw [← Matrix.map_mul, hPQ, Matrix.map_zero (Int.castRingHom ℂ) (map_zero _)]
  let ek : Fin n → ℂ := fun b => if b = k then 1 else 0
  let v : Fin n → ℂ := Q_C.mulVec ek
  have hv_col : ∀ b : Fin n, v b = (Q b k : ℂ) := by
    intro b
    simp only [v, Matrix.mulVec, dotProduct, ek, Q_C, Matrix.map_apply, Int.coe_castRingHom]
    rw [Finset.sum_eq_single k]
    · simp
    · intro c _ hck; simp [hck]
    · intro hk; exact (hk (Finset.mem_univ k)).elim
  have hv_ker : v ∈ LinearMap.ker (Matrix.toLin' P_C) := by
    change P_C.mulVec (Q_C.mulVec ek) = 0
    rw [Matrix.mulVec_mulVec, hPQ_C, Matrix.zero_mulVec]
  have hact_ker : (P_C.mulVec (twistedAmbientAction t τ g v)) i = 0 := by
    have h0 : P_C.mulVec (twistedAmbientAction t τ g v) = 0 := hKerP_stable g hg v hv_ker
    exact congrFun h0 i
  have heval_eq :
      evalGL (MvPolynomial.map (Int.castRingHom ℂ) (twistedQuotKernelPoly P S t τ i k)) g =
      (P_C.mulVec (twistedAmbientAction t τ g v)) i := by
    have hR : evalGL (MvPolynomial.map (Int.castRingHom ℂ) (tateInvCharPoly t τ)) g =
        tateInvCharVal t τ g := by
      unfold tateInvCharPoly tateInvCharVal evalGL evalMatInv
      simp only [map_sum, map_mul, MvPolynomial.map_C, MvPolynomial.map_X, MvPolynomial.eval_C,
        MvPolynomial.eval_X, Int.coe_castRingHom, Int.cast_mul]
    have hsplit_mul :
        evalGL (MvPolynomial.map (Int.castRingHom ℂ) (twistedQuotKernelPoly P S t τ i k)) g =
        evalGL (MvPolynomial.map (Int.castRingHom ℂ)
          (Finset.univ.sum fun a : Fin n =>
            Finset.univ.sum fun b : Fin n =>
              MvPolynomial.C (P i a * Q b k) * MvPolynomial.X (Sum.inl (a, b)))) g *
        evalGL (MvPolynomial.map (Int.castRingHom ℂ) (tateInvCharPoly t τ)) g := by
      change evalGL (MvPolynomial.map (Int.castRingHom ℂ)
        ((Finset.univ.sum fun a : Fin n =>
          Finset.univ.sum fun b : Fin n =>
            MvPolynomial.C (P i a * Q b k) * MvPolynomial.X (Sum.inl (a, b))) *
          tateInvCharPoly t τ)) g = _
      rw [map_mul]
      exact map_mul _ _ _
    rw [hsplit_mul, hR]
    unfold evalGL evalMatInv
    simp only [map_sum, map_mul, MvPolynomial.map_C, MvPolynomial.map_X, MvPolynomial.eval_C,
      MvPolynomial.eval_X, Int.coe_castRingHom,
      twistedAmbientAction, LinearMap.smul_apply, Matrix.toLin'_apply, Pi.smul_apply, smul_eq_mul,
      Matrix.mulVec, dotProduct, P_C, Matrix.map_apply, hv_col]
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [Finset.sum_mul, Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun b _ => ?_
    ring
  rw [heval_eq, hact_ker]

/-- **Level-`0` Mod-`ℓ` Quotient Action Identity (`v1` lines 2573--2596, Track F2):**
At ANY prime `ℓ` and ANY `g ∈ GL_n(ZMod ℓ)` on which `redMatInvPoly ℓ (twistedQuotKernelPoly P S t τ i k)`
vanishes for all `k` (supplied directly by `fg.hGeneric_integral_vanish ℓ 2`), evaluating the
mod-`ℓ` reduction of `twistedQuotActPoly` on `P_ℓ *ᵥ v` equals `P_ℓ *ᵥ (twistedAmbientActionMod t τ g v - v)`
with scalar `c_mod = 1`! -/
theorem evalGL_red_twistedQuotActPoly_eq_mod {n transcRank ℓ : ℕ}
    (P : Matrix (Fin transcRank) (Fin n) ℤ)
    (S : Matrix (Fin n) (Fin transcRank) ℤ)
    (t τ : Fin n → ℤ)
    (g : Matrix.GeneralLinearGroup (Fin n) (ZMod ℓ))
    (i : Fin transcRank)
    (hB_zero : ∀ k : Fin n,
      evalGL (redMatInvPoly ℓ (twistedQuotKernelPoly P S t τ i k)) g = 0)
    (v : Fin n → ZMod ℓ) :
    let P_mod : Matrix (Fin transcRank) (Fin n) (ZMod ℓ) := P.map (Int.castRingHom (ZMod ℓ))
    evalGL (Finset.univ.sum fun j : Fin transcRank =>
      MvPolynomial.C (P_mod.mulVec v j) * redMatInvPoly ℓ (twistedQuotActPoly P S t τ i j)) g =
    (P_mod.mulVec (twistedAmbientActionMod t τ g v - v)) i := by
  intro P_mod
  let Q : Matrix (Fin n) (Fin n) ℤ := 1 - S * P
  have hchar : evalGL (redMatInvPoly ℓ (tateInvCharPoly t τ)) g = tateInvCharValMod t τ g := by
    unfold redMatInvPoly tateInvCharPoly tateInvCharValMod evalGL evalMatInv
    simp only [map_sum, map_mul, MvPolynomial.map_C, MvPolynomial.map_X, MvPolynomial.eval_C,
      MvPolynomial.eval_X, Int.coe_castRingHom, Int.cast_mul]
  have heval_B : ∀ k : Fin n,
      (Finset.univ.sum fun a : Fin n =>
        Finset.univ.sum fun b : Fin n =>
          (P i a : ZMod ℓ) * (Q b k : ZMod ℓ) * g.val a b) * tateInvCharValMod t τ g = 0 := by
    intro k
    have hk := hB_zero k
    have hsplit_mul :
        evalGL (redMatInvPoly ℓ (twistedQuotKernelPoly P S t τ i k)) g =
        evalGL (redMatInvPoly ℓ
          (Finset.univ.sum fun a : Fin n =>
            Finset.univ.sum fun b : Fin n =>
              MvPolynomial.C (P i a * Q b k) * MvPolynomial.X (Sum.inl (a, b)))) g *
        evalGL (redMatInvPoly ℓ (tateInvCharPoly t τ)) g := by
      change evalGL (MvPolynomial.map (Int.castRingHom (ZMod ℓ))
        ((Finset.univ.sum fun a : Fin n =>
          Finset.univ.sum fun b : Fin n =>
            MvPolynomial.C (P i a * Q b k) * MvPolynomial.X (Sum.inl (a, b))) *
          tateInvCharPoly t τ)) g = _
      rw [map_mul]
      exact map_mul _ _ _
    rw [hsplit_mul, hchar] at hk
    unfold redMatInvPoly evalGL evalMatInv at hk
    simpa only [map_sum, map_mul, MvPolynomial.map_C, MvPolynomial.map_X, MvPolynomial.eval_C,
      MvPolynomial.eval_X, Int.coe_castRingHom, Int.cast_mul] using hk
  have hB_sum_zero :
      tateInvCharValMod t τ g *
        Finset.univ.sum (fun a : Fin n =>
          Finset.univ.sum fun b : Fin n =>
            (P i a : ZMod ℓ) * g.val a b *
              (Finset.univ.sum fun k : Fin n => (Q b k : ZMod ℓ) * v k)) = 0 := by
    have h0 : Finset.univ.sum (fun k : Fin n =>
        ((Finset.univ.sum fun a : Fin n =>
          Finset.univ.sum fun b : Fin n =>
            (P i a : ZMod ℓ) * (Q b k : ZMod ℓ) * g.val a b) * tateInvCharValMod t τ g) * v k) = 0 :=
      Finset.sum_eq_zero fun k _ => by rw [heval_B k, zero_mul]
    rw [← h0]
    rw [Finset.mul_sum]
    calc Finset.univ.sum (fun a : Fin n =>
            tateInvCharValMod t τ g *
              Finset.univ.sum fun b : Fin n =>
                (P i a : ZMod ℓ) * g.val a b *
                  (Finset.univ.sum fun k : Fin n => (Q b k : ZMod ℓ) * v k))
        = Finset.univ.sum (fun a : Fin n =>
            Finset.univ.sum fun b : Fin n =>
              Finset.univ.sum fun k : Fin n =>
                (P i a : ZMod ℓ) * (Q b k : ZMod ℓ) * g.val a b * tateInvCharValMod t τ g * v k) := by
            refine Finset.sum_congr rfl fun a _ => ?_
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun b _ => ?_
            rw [Finset.mul_sum, Finset.mul_sum]
            refine Finset.sum_congr rfl fun k _ => by ring
      _ = Finset.univ.sum (fun k : Fin n =>
            Finset.univ.sum fun a : Fin n =>
              Finset.univ.sum fun b : Fin n =>
                (P i a : ZMod ℓ) * (Q b k : ZMod ℓ) * g.val a b * tateInvCharValMod t τ g * v k) := by
            conv_lhs =>
              arg 2; ext a; rw [Finset.sum_comm]
            rw [Finset.sum_comm]
      _ = Finset.univ.sum (fun k : Fin n =>
            ((Finset.univ.sum fun a : Fin n =>
              Finset.univ.sum fun b : Fin n =>
                (P i a : ZMod ℓ) * (Q b k : ZMod ℓ) * g.val a b) * tateInvCharValMod t τ g) * v k) := by
            refine Finset.sum_congr rfl fun k _ => ?_
            rw [Finset.sum_mul, Finset.sum_mul]
            refine Finset.sum_congr rfl fun a _ => ?_
            rw [Finset.sum_mul, Finset.sum_mul]
  have hQ_vec : ∀ b : Fin n,
      (Finset.univ.sum fun k : Fin n => (Q b k : ZMod ℓ) * v k) =
      v b - Finset.univ.sum fun j : Fin transcRank => (S b j : ZMod ℓ) * P_mod.mulVec v j := by
    intro b
    have hQ_entry : ∀ k : Fin n,
        (Q b k : ZMod ℓ) =
        (if b = k then (1 : ZMod ℓ) else 0) -
          Finset.univ.sum fun j : Fin transcRank => (S b j : ZMod ℓ) * (P j k : ZMod ℓ) := by
      intro k
      have h1 : Q b k = (if b = k then (1 : ℤ) else 0) -
          Finset.univ.sum fun j : Fin transcRank => S b j * P j k := by
        simp [Q, Matrix.sub_apply, Matrix.one_apply, Matrix.mul_apply]
      rw [h1]
      push_cast
      by_cases hbk : b = k <;> simp [hbk]
    simp_rw [hQ_entry, sub_mul, Finset.sum_sub_distrib]
    congr 1
    · rw [Finset.sum_eq_single b]
      · simp
      · intro k _ hkb; simp [Ne.symm hkb]
      · intro hb; exact (hb (Finset.mem_univ b)).elim
    · simp only [P_mod, Matrix.mulVec, dotProduct, Matrix.map_apply, Int.coe_castRingHom]
      calc Finset.univ.sum (fun k : Fin n =>
              (Finset.univ.sum fun j : Fin transcRank => (S b j : ZMod ℓ) * (P j k : ZMod ℓ)) * v k)
          = Finset.univ.sum (fun k : Fin n =>
              Finset.univ.sum fun j : Fin transcRank => (S b j : ZMod ℓ) * ((P j k : ZMod ℓ) * v k)) := by
              refine Finset.sum_congr rfl fun k _ => ?_
              rw [Finset.sum_mul]
              refine Finset.sum_congr rfl fun j _ => by ring
        _ = Finset.univ.sum (fun j : Fin transcRank =>
              (S b j : ZMod ℓ) * Finset.univ.sum fun k : Fin n => (P j k : ZMod ℓ) * v k) := by
              rw [Finset.sum_comm]
              refine Finset.sum_congr rfl fun j _ => (Finset.mul_sum _ _ _).symm
  simp_rw [hQ_vec, mul_sub, Finset.sum_sub_distrib, mul_sub] at hB_sum_zero
  have hsplit := sub_eq_zero.mp hB_sum_zero
  -- Now evaluate LHS directly
  have heval_A : ∀ j : Fin transcRank,
      evalGL (redMatInvPoly ℓ (twistedQuotActPoly P S t τ i j)) g =
      (Finset.univ.sum fun a : Fin n =>
        Finset.univ.sum fun b : Fin n =>
          (P i a : ZMod ℓ) * g.val a b * (S b j : ZMod ℓ)) * tateInvCharValMod t τ g -
      (if i = j then (1 : ZMod ℓ) else 0) := by
    intro j
    have hsplit_sub :
        evalGL (redMatInvPoly ℓ (twistedQuotActPoly P S t τ i j)) g =
        evalGL (redMatInvPoly ℓ
          (Finset.univ.sum fun a : Fin n =>
            Finset.univ.sum fun b : Fin n =>
              MvPolynomial.C (P i a * S b j) * MvPolynomial.X (Sum.inl (a, b)))) g *
        evalGL (redMatInvPoly ℓ (tateInvCharPoly t τ)) g -
        evalGL (redMatInvPoly ℓ (if i = j then (1 : MvPolynomial (MatInvVar n) ℤ) else 0)) g := by
      unfold redMatInvPoly twistedQuotActPoly evalGL evalMatInv
      rw [map_sub, map_mul, map_sub, map_mul]
    rw [hsplit_sub, hchar]
    congr 1
    · congr 1
      unfold redMatInvPoly evalGL evalMatInv
      simp only [map_sum, map_mul, MvPolynomial.map_C, MvPolynomial.map_X, MvPolynomial.eval_C,
        MvPolynomial.eval_X, Int.coe_castRingHom]
      refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => by ring
    · by_cases hij : i = j <;> simp [hij, redMatInvPoly, evalGL, evalMatInv]
  have hlhs_eval :
      evalGL (Finset.univ.sum fun j : Fin transcRank =>
        MvPolynomial.C (P_mod.mulVec v j) * redMatInvPoly ℓ (twistedQuotActPoly P S t τ i j)) g =
      Finset.univ.sum fun j : Fin transcRank =>
        P_mod.mulVec v j * evalGL (redMatInvPoly ℓ (twistedQuotActPoly P S t τ i j)) g := by
    unfold evalGL evalMatInv
    rw [map_sum]
    refine Finset.sum_congr rfl fun j _ => by
      rw [map_mul, MvPolynomial.eval_C]
  rw [hlhs_eval]
  simp_rw [heval_A, mul_sub, Finset.sum_sub_distrib]
  have hdelta : (Finset.univ.sum fun j : Fin transcRank =>
      P_mod.mulVec v j * (if i = j then (1 : ZMod ℓ) else 0)) = P_mod.mulVec v i := by
    rw [Finset.sum_eq_single i]
    · simp
    · intro j _ hji; simp [Ne.symm hji]
    · intro hi; exact (hi (Finset.mem_univ i)).elim
  rw [hdelta, Matrix.mulVec_sub, Pi.sub_apply]
  congr 1
  have hterm1 :
      Finset.univ.sum (fun j : Fin transcRank =>
        P_mod.mulVec v j *
          ((Finset.univ.sum fun a : Fin n =>
            Finset.univ.sum fun b : Fin n =>
              (P i a : ZMod ℓ) * g.val a b * (S b j : ZMod ℓ)) * tateInvCharValMod t τ g)) =
      tateInvCharValMod t τ g *
        Finset.univ.sum (fun a : Fin n =>
          Finset.univ.sum fun b : Fin n =>
            (P i a : ZMod ℓ) * g.val a b *
              Finset.univ.sum fun j : Fin transcRank => (S b j : ZMod ℓ) * P_mod.mulVec v j) := by
    rw [Finset.mul_sum]
    calc Finset.univ.sum (fun j : Fin transcRank =>
            P_mod.mulVec v j *
              ((Finset.univ.sum fun a : Fin n =>
                Finset.univ.sum fun b : Fin n =>
                  (P i a : ZMod ℓ) * g.val a b * (S b j : ZMod ℓ)) * tateInvCharValMod t τ g))
        = Finset.univ.sum (fun j : Fin transcRank =>
            Finset.univ.sum fun a : Fin n =>
              Finset.univ.sum fun b : Fin n =>
                tateInvCharValMod t τ g * ((P i a : ZMod ℓ) * g.val a b *
                  ((S b j : ZMod ℓ) * P_mod.mulVec v j))) := by
            refine Finset.sum_congr rfl fun j _ => ?_
            rw [Finset.sum_mul, Finset.mul_sum]
            refine Finset.sum_congr rfl fun a _ => ?_
            rw [Finset.sum_mul, Finset.mul_sum]
            refine Finset.sum_congr rfl fun b _ => by ring
      _ = Finset.univ.sum (fun a : Fin n =>
            tateInvCharValMod t τ g *
              Finset.univ.sum fun b : Fin n =>
                (P i a : ZMod ℓ) * g.val a b *
                  Finset.univ.sum fun j : Fin transcRank => (S b j : ZMod ℓ) * P_mod.mulVec v j) := by
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun a _ => ?_
            rw [Finset.sum_comm, Finset.mul_sum]
            refine Finset.sum_congr rfl fun b _ => ?_
            rw [Finset.mul_sum, Finset.mul_sum]
  rw [hterm1, ← hsplit]
  simp only [P_mod, twistedAmbientActionMod, Matrix.mulVec, dotProduct, Pi.smul_apply, smul_eq_mul,
    Matrix.map_apply, Int.coe_castRingHom]
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun b _ => by ring

/-- **Positive-Rank Matrix Example (`n = 2, transcRank = 1`):**
On `ℂ² = H²(X) ⊕ T` with `t = τ = (0, 1)`, `P = [[1, 0]]`, `S = [[1], [0]]`, and diagonal
`M_complex = { diag(a, b) | a, b ∈ ℂˣ }`, verifies `P * S = 1`, `τ · t = 1`, `T`-eigenline
stability, `twistedQuotActPoly.totalDegree ≤ 2`, AND `twistedQuotKernelPoly ∈ IntegralMatrixRelations M_complex 2`
(matrix example only). -/
theorem exists_twistedQuotient_positive_rank_witness :
    let P : Matrix (Fin 1) (Fin 2) ℤ := fun _ j => if j = 0 then 1 else 0
    let S : Matrix (Fin 2) (Fin 1) ℤ := fun i _ => if i = 0 then 1 else 0
    let t : Fin 2 → ℤ := fun i => if i = 1 then 1 else 0
    let M_complex : Set (Matrix.GeneralLinearGroup (Fin 2) ℂ) :=
      { g | g.val 0 1 = 0 ∧ g.val 1 0 = 0 }
    P * S = 1 ∧
    Finset.univ.sum (fun k : Fin 2 => t k * t k) = 1 ∧
    (∀ g ∈ M_complex, ∃ χ : ℂ, g.val.mulVec (fun k => (t k : ℂ)) = χ • (fun k => (t k : ℂ))) ∧
    (∀ i j, (twistedQuotActPoly P S t t i j).totalDegree ≤ 2) ∧
    (∀ i k, twistedQuotKernelPoly P S t t i k ∈ IntegralMatrixRelations M_complex 2) := by
  intro P S t M_complex
  have hPS : P * S = 1 := by
    ext i j; fin_cases i; fin_cases j
    change (P * S) 0 0 = 1
    rw [Matrix.mul_apply]
    simp [P, S]
  have hKerP_stable :
      ∀ g ∈ M_complex, ∀ v ∈ LinearMap.ker (Matrix.toLin' (P.map (Int.castRingHom ℂ))),
        twistedAmbientAction t t g v ∈
          LinearMap.ker (Matrix.toLin' (P.map (Int.castRingHom ℂ))) := by
    intro g hg v hv
    have hv0 : v 0 = 0 := by
      have h0 : (Matrix.map P (Int.castRingHom ℂ)).mulVec v 0 = 0 := congrFun hv 0
      change (Finset.univ.sum fun j : Fin 2 => ((P 0 j : ℤ) : ℂ) * v j) = 0 at h0
      simpa [P, Fin.sum_univ_two] using h0
    ext i; fin_cases i
    change (Finset.univ.sum fun j : Fin 2 =>
      ((P 0 j : ℤ) : ℂ) * (tateInvCharVal t t g * (Finset.univ.sum fun k : Fin 2 => g.val j k * v k))) = 0
    simp [P, Fin.sum_univ_two, hv0, hg.1]
  refine ⟨hPS, ?_, ?_, fun i j => twistedQuotActPoly_totalDegree_le_two P S t t i j,
    fun i k => twistedQuotKernelPoly_mem_integralRelations M_complex P S hPS t t hKerP_stable i k⟩
  · simp [t]
  · intro g hg
    refine ⟨g.val 1 1, ?_⟩
    ext k; fin_cases k
    · simp [t, Matrix.mulVec, dotProduct, hg.1]
    · simp [t, Matrix.mulVec, dotProduct]

end TwistedQuotientBrauer

end IntegralMTBrauer
