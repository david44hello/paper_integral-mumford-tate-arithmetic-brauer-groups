-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import IntegralMTBrauer.Defs.GroupTheory
public import IntegralMTBrauer.Defs.ResidualEquations
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Data.ZMod.Basic
public import Mathlib.NumberTheory.Padics.PadicIntegers
public import Mathlib.NumberTheory.Padics.PadicNumbers

import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs
import Mathlib.RingTheory.MvPolynomial.Basic
import Mathlib.Tactic

namespace IntegralMTBrauer

@[expose] public section

/-! ### Brauer Level-One Kummer Descent, Lefschetz (1,1) + Complete Reducibility Invariant
Vanishing, and Dyadic-Orbit Annihilator Transfer (`v1` lines 2574–2607 & Section 5.2)

1. **Deduction D1 (`hKummer_inject_of_level_one_comparison`, `hKummer_inject_all_large_primes`):**
   Derives the `GeometricBrauerInputC97.hKummer_inject` injection and residual action-polynomial
   vanishing on `BrGeom[ℓ]^{GalK'}` directly from the level-one (`a = 1`) Kummer short exact
   sequence `0 → NS₀ --i₀--> H2₀ --π₀--> BrGeom[ℓ] → 0` and pre-invariance Galois-action
   compatibility on ALL of `H2₀`.
2. **Deduction D2 (`hNo_M_inv_of_lefschetz_compl`, `exists_lefschetz_compl_witness`):**
   Derives characteristic-0 Mumford–Tate invariant vanishing `W^M = 0`
   (`GeometricBrauerInputC97.hNo_M_inv`) from Lefschetz (1,1) (`D = V^M`) plus complete
   reducibility (`IsCompl D W`, `W` stable under `M_complex`), with a non-trivial positive-rank
   witness (`n = 1, transcRank = 1`).
3. **Deduction D3 (`psi_totalDegree_le`, `psi_annihilator_of_dyadic_orbit`):**
   Derives `Proposition 5.2`'s `hpsi_annihilator` (`psi v ∈ IntegralMatrixRelations M_complex D`
   for `v ∈ saturatedLattice (rowSpaceAnnihilator rowSpace)`) from dyadic-orbit containment in
   `rowSpace ⊗_ℚ ℚ_[2]` and Zariski density of the dyadic orbit in `M_complex`. -/

/-! #### Part 1 (Deduction D1): Eliminating `hKummer_inject` from Level-One Kummer + Comparison -/

section BrauerKummerD1

/-- **Deduction D1 (Fixed-Prime Level-One Kummer Descent):**
Given the level-one Kummer short exact sequence `0 → NS₀ --i₀--> H2₀ --π₀--> BrGeom[ℓ] → 0`
with equivariant surjection `π₀` and pre-invariance level-one comparison map
`R : H2₀ →+ (Fin transcRank → ZMod ℓ)` having `ker R = im i₀` and Galois-action compatibility
on ALL of `H2₀`, constructs an injection `φ : BrGeom[ℓ]^{GalK'} ↪ (Fin transcRank → ZMod ℓ)`
whose image is killed by `actPoly` on every `g ∈ reducedImage (Gamma ℓ)`. -/
theorem hKummer_inject_of_level_one_comparison
    {n transcRank : ℕ}
    {BrGeom : Type*} [AddCommGroup BrGeom]
    {GalK' : Type*} [Group GalK'] [DistribMulAction GalK' BrGeom]
    {Gamma : ∀ (ℓ : ℕ) [Fact ℓ.Prime], Subgroup (Matrix.GeneralLinearGroup (Fin n) ℤ_[ℓ])}
    {actPoly : Fin transcRank → Fin transcRank → MvPolynomial (MatInvVar n) ℤ}
    (ℓ : ℕ) [Fact ℓ.Prime]
    {NS₀ H2₀ : Type*} [AddCommGroup NS₀] [AddCommGroup H2₀]
    [DistribMulAction GalK' H2₀]
    (i₀ : NS₀ →+ H2₀)
    (π₀ : H2₀ →+ BrGeom)
    (hπ₀_surj : ∀ b : BrGeom, ℓ • b = 0 → ∃ x : H2₀, π₀ x = b)
    (hπ₀_equiv : ∀ (σ : GalK') (x : H2₀), π₀ (σ • x) = σ • π₀ x)
    (hexact : ∀ x : H2₀, π₀ x = 0 ↔ ∃ y : NS₀, i₀ y = x)
    (R : H2₀ →+ (Fin transcRank → ZMod ℓ))
    (hR_ker : ∀ x : H2₀, R x = 0 ↔ ∃ y : NS₀, i₀ y = x)
    (c_mod : ZMod ℓ)
    (hR_compat :
      ∀ g ∈ reducedImage (Gamma ℓ), ∃ σ : GalK',
        ∀ (x : H2₀) (i : Fin transcRank),
          evalGL (Finset.univ.sum fun j =>
            MvPolynomial.C (R x j) * redMatInvPoly ℓ (actPoly i j)) g =
          c_mod * R (σ • x - x) i) :
    ∃ φ : { b : BrGeom // ℓ • b = 0 ∧ ∀ g : GalK', g • b = b } → (Fin transcRank → ZMod ℓ),
      Function.Injective φ ∧
      ∀ (b : { b : BrGeom // ℓ • b = 0 ∧ ∀ g : GalK', g • b = b }) (i : Fin transcRank),
        ∀ g ∈ reducedImage (Gamma ℓ),
          evalGL (Finset.univ.sum (fun j =>
            MvPolynomial.C (φ b j) * redMatInvPoly ℓ (actPoly i j))) g = 0 := by
  -- Choose a lift `liftB b : H2₀` with `π₀ (liftB b) = b.1`
  let liftB : { b : BrGeom // ℓ • b = 0 ∧ ∀ g : GalK', g • b = b } → H2₀ :=
    fun b => Classical.choose (hπ₀_surj b.1 b.2.1)
  have hliftB_spec : ∀ b, π₀ (liftB b) = b.1 :=
    fun b => Classical.choose_spec (hπ₀_surj b.1 b.2.1)
  refine ⟨fun b => R (liftB b), ?_, ?_⟩
  · -- Injectivity: `R (x₁ - x₂) = 0 ⇒ x₁ - x₂ ∈ im i₀ = ker π₀ ⇒ b₁ = b₂`
    intro b₁ b₂ hEq
    dsimp only at hEq
    have hR0 : R (liftB b₁ - liftB b₂) = 0 := by
      rw [map_sub, hEq, sub_self]
    have hπ0 : π₀ (liftB b₁ - liftB b₂) = 0 := (hexact _).mpr ((hR_ker _).mp hR0)
    rw [map_sub, sub_eq_zero, hliftB_spec b₁, hliftB_spec b₂] at hπ0
    exact Subtype.ext hπ0
  · -- Vanishing of `actPoly` on `φ b` for every `g ∈ reducedImage (Gamma ℓ)`
    intro b i g hg
    rcases hR_compat g hg with ⟨σ, hσ⟩
    rw [hσ (liftB b) i]
    have hπ_diff : π₀ (σ • liftB b - liftB b) = 0 := by
      rw [map_sub, hπ₀_equiv σ (liftB b), hliftB_spec b, b.2.2 σ, sub_self]
    have hR_diff : R (σ • liftB b - liftB b) = 0 :=
      (hR_ker _).mpr ((hexact _).mp hπ_diff)
    rw [hR_diff, Pi.zero_apply, mul_zero]

/-- **All-Large-Primes Wrapper for `GeometricBrauerInputC97.hKummer_inject`:**
Packages `hKummer_inject_of_level_one_comparison` uniformly over all primes `L_Br ≤ ℓ`. -/
theorem hKummer_inject_all_large_primes
    {n transcRank L_Br : ℕ}
    {BrGeom : Type*} [AddCommGroup BrGeom]
    {GalK' : Type*} [Group GalK'] [DistribMulAction GalK' BrGeom]
    {Gamma : ∀ (ℓ : ℕ) [Fact ℓ.Prime], Subgroup (Matrix.GeneralLinearGroup (Fin n) ℤ_[ℓ])}
    {actPoly : Fin transcRank → Fin transcRank → MvPolynomial (MatInvVar n) ℤ}
    (hLevel1 :
      ∀ (ℓ : ℕ) [Fact ℓ.Prime], L_Br ≤ ℓ →
        ∃ (NS₀ H2₀ : Type) (_ : AddCommGroup NS₀) (_ : AddCommGroup H2₀)
          (_ : DistribMulAction GalK' H2₀)
          (i₀ : NS₀ →+ H2₀)
          (π₀ : H2₀ →+ BrGeom)
          (R : H2₀ →+ (Fin transcRank → ZMod ℓ))
          (c_mod : ZMod ℓ),
          (∀ b : BrGeom, ℓ • b = 0 → ∃ x : H2₀, π₀ x = b) ∧
          (∀ (σ : GalK') (x : H2₀), π₀ (σ • x) = σ • π₀ x) ∧
          (∀ x : H2₀, π₀ x = 0 ↔ ∃ y : NS₀, i₀ y = x) ∧
          (∀ x : H2₀, R x = 0 ↔ ∃ y : NS₀, i₀ y = x) ∧
          (∀ g ∈ reducedImage (Gamma ℓ), ∃ σ : GalK',
            ∀ (x : H2₀) (i : Fin transcRank),
              evalGL (Finset.univ.sum fun j =>
                MvPolynomial.C (R x j) * redMatInvPoly ℓ (actPoly i j)) g =
              c_mod * R (σ • x - x) i)) :
    ∀ (ℓ : ℕ) [Fact ℓ.Prime], L_Br ≤ ℓ →
      ∃ φ : { b : BrGeom // ℓ • b = 0 ∧ ∀ g : GalK', g • b = b } → (Fin transcRank → ZMod ℓ),
        Function.Injective φ ∧
        ∀ (b : { b : BrGeom // ℓ • b = 0 ∧ ∀ g : GalK', g • b = b }) (i : Fin transcRank),
          ∀ g ∈ reducedImage (Gamma ℓ),
            evalGL (Finset.univ.sum (fun j =>
              MvPolynomial.C (φ b j) * redMatInvPoly ℓ (actPoly i j))) g = 0 := by
  intro ℓ _ hL
  rcases hLevel1 ℓ hL with
    ⟨NS₀, H2₀, _, _, _, i₀, π₀, R, c_mod, hsurj, hequiv, hexact, hRker, hcompat⟩
  exact hKummer_inject_of_level_one_comparison ℓ i₀ π₀ hsurj hequiv hexact R hRker c_mod hcompat

end BrauerKummerD1

/-! #### Part 2 (Deduction D2): Eliminating `hNo_M_inv` from Lefschetz (1,1) + Complete Reducibility -/

section LefschetzComplD2

/-- **Deduction D2 (Lefschetz (1,1) + Complete Reducibility ⇒ `W^M = 0`, `v1` lines 2574–2577):**
Given a `ℂ`-vector space `V` with an `M_complex`-action `ρV`, the divisor subspace `D ≤ V`
characterized by Lefschetz (1,1) (`v ∈ D ↔ ∀ g ∈ M_complex, ρV g v = v`), an `M_complex`-stable
complement `W ≤ V` (`IsCompl D W`), a basis equivalence `eW : (Fin transcRank → ℂ) ≃ₗ[ℂ] W`,
and a nonzero scalar `c_W ≠ 0` such that `actPoly` encodes `c_W · (g|_W - 1)`, proves
`GeometricBrauerInputC97.hNo_M_inv`: every `w ∈ ℂ^transcRank` annihilated by `actPoly` on
`M_complex` is `0`. -/
theorem hNo_M_inv_of_lefschetz_compl
    {n transcRank : ℕ}
    {M_complex : Set (Matrix.GeneralLinearGroup (Fin n) ℂ)}
    {actPoly : Fin transcRank → Fin transcRank → MvPolynomial (MatInvVar n) ℤ}
    {V : Type*} [AddCommGroup V] [Module ℂ V]
    (ρV : M_complex → (V →ₗ[ℂ] V))
    (D W : Submodule ℂ V)
    (hLefschetz : ∀ v : V, v ∈ D ↔ ∀ (g : Matrix.GeneralLinearGroup (Fin n) ℂ) (hg : g ∈ M_complex),
      ρV ⟨g, hg⟩ v = v)
    (hCompl : IsCompl D W)
    (hW_stable : ∀ (g : Matrix.GeneralLinearGroup (Fin n) ℂ) (hg : g ∈ M_complex),
      ∀ v ∈ W, ρV ⟨g, hg⟩ v ∈ W)
    (eW : (Fin transcRank → ℂ) ≃ₗ[ℂ] W)
    (c_W : ℂ) (hc_W : c_W ≠ 0)
    (hact_compat :
      ∀ (g : Matrix.GeneralLinearGroup (Fin n) ℂ) (hg : g ∈ M_complex)
        (w : Fin transcRank → ℂ) (i : Fin transcRank),
        Finset.univ.sum (fun j : Fin transcRank =>
          evalGL (MvPolynomial.map (Int.castRingHom ℂ) (actPoly i j)) g * w j) =
        c_W *
          (eW.symm ⟨ρV ⟨g, hg⟩ (eW w).1 - (eW w).1,
            W.sub_mem (hW_stable g hg (eW w).1 (eW w).2) (eW w).2⟩) i) :
    ∀ w : Fin transcRank → ℂ,
      (∀ g ∈ M_complex, ∀ i : Fin transcRank,
        Finset.univ.sum (fun j : Fin transcRank =>
          evalGL (MvPolynomial.map (Int.castRingHom ℂ) (actPoly i j)) g * w j) = 0) →
      w = 0 := by
  intro w hw
  have hfixed : ∀ (g : Matrix.GeneralLinearGroup (Fin n) ℂ) (hg : g ∈ M_complex),
      ρV ⟨g, hg⟩ (eW w).1 = (eW w).1 := by
    intro g hg
    have hvec0 :
        eW.symm ⟨ρV ⟨g, hg⟩ (eW w).1 - (eW w).1,
          W.sub_mem (hW_stable g hg (eW w).1 (eW w).2) (eW w).2⟩ = 0 := by
      ext i
      have hi := hw g hg i
      rw [hact_compat g hg w i] at hi
      exact (mul_eq_zero.mp hi).resolve_left hc_W
    have hsub0 : (⟨ρV ⟨g, hg⟩ (eW w).1 - (eW w).1,
        W.sub_mem (hW_stable g hg (eW w).1 (eW w).2) (eW w).2⟩ : W) = 0 :=
      eW.symm.injective (hvec0.trans (map_zero eW.symm).symm)
    exact sub_eq_zero.mp (congrArg Subtype.val hsub0)
  have hmemD : (eW w).1 ∈ D := (hLefschetz (eW w).1).mpr hfixed
  have hmemInf : (eW w).1 ∈ D ⊓ W := ⟨hmemD, (eW w).2⟩
  rw [hCompl.inf_eq_bot, Submodule.mem_bot] at hmemInf
  have heW0 : eW w = 0 := Subtype.ext hmemInf
  exact eW.injective (heW0.trans (map_zero eW).symm)

/-- **Positive-Rank Consistency Witness for Deduction D2 (`n = 1, transcRank = 1`):**
Exhibits `V = ℂ × ℂ`, `D = ℂ × {0}`, `W = {0} × ℂ`, `M_complex = GL_1(ℂ)` acting as `(1, g_{00})`
on `D × W`, `actPoly 0 0 = X (inl (0, 0)) - 1`, and `c_W = 1`, satisfying every hypothesis of
`hNo_M_inv_of_lefschetz_compl` at positive rank `transcRank = 1`. -/
theorem exists_lefschetz_compl_witness :
    let M_complex : Set (Matrix.GeneralLinearGroup (Fin 1) ℂ) := Set.univ
    let actPoly : Fin 1 → Fin 1 → MvPolynomial (MatInvVar 1) ℤ :=
      fun _ _ => MvPolynomial.X (Sum.inl (0, 0)) - 1
    ∃ (ρV : M_complex → ((ℂ × ℂ) →ₗ[ℂ] (ℂ × ℂ)))
      (D W : Submodule ℂ (ℂ × ℂ))
      (eW : (Fin 1 → ℂ) ≃ₗ[ℂ] W)
      (c_W : ℂ)
      (hW_stable : ∀ (g : Matrix.GeneralLinearGroup (Fin 1) ℂ) (hg : g ∈ M_complex),
        ∀ v ∈ W, ρV ⟨g, hg⟩ v ∈ W),
      (∀ v : ℂ × ℂ, v ∈ D ↔ ∀ (g : Matrix.GeneralLinearGroup (Fin 1) ℂ) (hg : g ∈ M_complex),
        ρV ⟨g, hg⟩ v = v) ∧
      IsCompl D W ∧
      c_W ≠ 0 ∧
      (∀ (g : Matrix.GeneralLinearGroup (Fin 1) ℂ) (hg : g ∈ M_complex)
        (w : Fin 1 → ℂ) (i : Fin 1),
        Finset.univ.sum (fun j : Fin 1 =>
          evalGL (MvPolynomial.map (Int.castRingHom ℂ) (actPoly i j)) g * w j) =
        c_W *
          (eW.symm ⟨ρV ⟨g, hg⟩ (eW w).1 - (eW w).1,
            W.sub_mem (hW_stable g hg (eW w).1 (eW w).2) (eW w).2⟩) i) := by
  intro M_complex actPoly
  let ρV : M_complex → ((ℂ × ℂ) →ₗ[ℂ] (ℂ × ℂ)) := fun g =>
    { toFun := fun v => (v.1, g.1.val 0 0 * v.2)
      map_add' := fun u v => by ext <;> simp [mul_add]
      map_smul' := fun c v => by ext <;> simp; ring }
  let D : Submodule ℂ (ℂ × ℂ) :=
    { carrier := { v | v.2 = 0 }
      add_mem' := fun {u v} hu hv => by change u.2 + v.2 = 0; rw [hu, hv, add_zero]
      zero_mem' := rfl
      smul_mem' := fun c v hv => by change c * v.2 = 0; rw [hv, mul_zero] }
  let W : Submodule ℂ (ℂ × ℂ) :=
    { carrier := { v | v.1 = 0 }
      add_mem' := fun {u v} hu hv => by change u.1 + v.1 = 0; rw [hu, hv, add_zero]
      zero_mem' := rfl
      smul_mem' := fun c v hv => by change c * v.1 = 0; rw [hv, mul_zero] }
  let eW : (Fin 1 → ℂ) ≃ₗ[ℂ] W :=
    { toFun := fun w => ⟨(0, w 0), rfl⟩
      invFun := fun v _ => v.1.2
      left_inv := fun w => by ext i; fin_cases i; rfl
      right_inv := fun ⟨⟨x, y⟩, hx⟩ => by
        apply Subtype.ext
        change (0, y) = (x, y)
        exact Prod.ext hx.symm rfl
      map_add' := fun u v => by apply Subtype.ext; simp
      map_smul' := fun c u => by apply Subtype.ext; simp }
  refine ⟨ρV, D, W, eW, 1, fun g _ v hv => hv, ?_, ?_, one_ne_zero, ?_⟩
  · intro ⟨x, y⟩
    constructor
    · intro hy g _
      change (x, g.val 0 0 * y) = (x, y)
      rw [show y = 0 from hy, mul_zero]
    · intro hfix
      -- Test at `g = 2 · I₁ ∈ GL_1(ℂ)`
      let g2 : Matrix.GeneralLinearGroup (Fin 1) ℂ :=
        { val := (2 : ℂ) • (1 : Matrix (Fin 1) (Fin 1) ℂ)
          inv := (2 : ℂ)⁻¹ • (1 : Matrix (Fin 1) (Fin 1) ℂ)
          val_inv := by rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul]; norm_num
          inv_val := by rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul]; norm_num }
      have h2 := congrArg Prod.snd (hfix g2 trivial)
      change ((2 : ℂ) • (1 : Matrix (Fin 1) (Fin 1) ℂ)) 0 0 * y = y at h2
      simp only [Matrix.smul_apply, Matrix.one_apply_eq, smul_eq_mul, mul_one] at h2
      change y = 0
      linear_combination h2
  · constructor
    · rw [disjoint_iff, eq_bot_iff]
      intro ⟨x, y⟩ ⟨hy, hx⟩
      change y = 0 at hy
      change x = 0 at hx
      rw [Submodule.mem_bot]
      exact Prod.ext hx hy
    · rw [codisjoint_iff, eq_top_iff]
      intro ⟨x, y⟩ _
      rw [Submodule.mem_sup]
      exact ⟨(x, 0), rfl, (0, y), rfl, by ext <;> simp⟩
  · intro g _ w i
    fin_cases i
    simp only [Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton, actPoly,
      map_sub, map_one, MvPolynomial.map_X, evalGL, evalMatInv, MvPolynomial.eval_X,
      one_mul, ρV, eW, LinearEquiv.coe_symm_mk, LinearEquiv.coe_mk,
      LinearMap.coe_mk, AddHom.coe_mk, Prod.snd_sub]
    ring

end LefschetzComplD2

/-! #### Part 3 (Deduction D3): Deriving `hpsi_annihilator` from Dyadic-Orbit Containment & Zariski Density -/

section DyadicOrbitAnnihilatorD3

/-- **Linear Degree Bound for `psi`:**
If every standard basis image `psi (Pi.single i 1)` has total degree `≤ D`, then `psi v` has
total degree `≤ D` for EVERY `v : Fin r → ℤ`. -/
theorem psi_totalDegree_le {n r D : ℕ}
    (psi : (Fin r → ℤ) →ₗ[ℤ] MvPolynomial (MatInvVar n) ℤ)
    (hpsi_deg : ∀ i : Fin r, (psi (Pi.single i 1)).totalDegree ≤ D)
    (v : Fin r → ℤ) :
    (psi v).totalDegree ≤ D := by
  have hexp : v = Finset.univ.sum fun i : Fin r => v i • Pi.single i (1 : ℤ) := by
    ext j
    simp [Finset.sum_apply, Pi.single_apply]
  rw [hexp, map_sum]
  refine (MvPolynomial.totalDegree_finsetSum Finset.univ _).trans ?_
  rw [Finset.sup_le_iff]
  intro i _
  rw [map_smul]
  exact (MvPolynomial.totalDegree_smul_le (v i) (psi (Pi.single i 1))).trans (hpsi_deg i)

/-- **Deduction D3 (`Proposition 5.2` `hpsi_annihilator` via Dyadic-Orbit Containment):**
Given:
1. Basis degree bound `hpsi_deg : ∀ i, (psi (Pi.single i 1)).totalDegree ≤ D`;
2. Dyadic-orbit containment in `rowSpace ⊗_ℚ ℚ_[2]`: for every `γ ∈ gammaOrbit`, the `ℚ_[2]`-valued
   evaluation `v ↦ ((evalGL (map (Int.castRingHom ℤ_[2]) (psi v)) γ : ℤ_[2]) : ℚ_[2])` is a finite
   `ℚ_[2]`-linear combination of rational rows `p_t ∈ rowSpace`;
3. Zariski density of `gammaOrbit` in `M_complex` for integral polynomials of total degree `≤ D`:
   any `f : MvPolynomial (MatInvVar n) ℤ` with `f.totalDegree ≤ D` vanishing on `gammaOrbit`
   vanishes on `M_complex`;
proves `hpsi_annihilator`:
  `∀ v ∈ saturatedLattice (rowSpaceAnnihilator rowSpace), psi v ∈ IntegralMatrixRelations M_complex D`. -/
theorem psi_annihilator_of_dyadic_orbit {n r D : ℕ}
    {M_complex : Set (Matrix.GeneralLinearGroup (Fin n) ℂ)}
    {rowSpace : Submodule ℚ ((Fin r → ℚ) →ₗ[ℚ] ℚ)}
    (psi : (Fin r → ℤ) →ₗ[ℤ] MvPolynomial (MatInvVar n) ℤ)
    (hpsi_deg : ∀ i : Fin r, (psi (Pi.single i 1)).totalDegree ≤ D)
    (gammaOrbit : Set (Matrix.GeneralLinearGroup (Fin n) ℤ_[2]))
    (hOrbit_in_rowSpace :
      ∀ γ ∈ gammaOrbit,
        ∃ (k : ℕ) (c : Fin k → ℚ_[2]) (p : Fin k → ((Fin r → ℚ) →ₗ[ℚ] ℚ)),
          (∀ t, p t ∈ rowSpace) ∧
          ∀ v : Fin r → ℤ,
            ((evalGL (MvPolynomial.map (Int.castRingHom ℤ_[2]) (psi v)) γ : ℤ_[2]) : ℚ_[2]) =
              Finset.univ.sum fun t : Fin k => c t * (p t (intVecToRat v) : ℚ_[2]))
    (hZariski_dense :
      ∀ f : MvPolynomial (MatInvVar n) ℤ, f.totalDegree ≤ D →
        (∀ γ ∈ gammaOrbit, evalGL (MvPolynomial.map (Int.castRingHom ℤ_[2]) f) γ = 0) →
        ∀ g ∈ M_complex, evalGL (MvPolynomial.map (Int.castRingHom ℂ) f) g = 0) :
    ∀ v ∈ saturatedLattice (rowSpaceAnnihilator rowSpace),
      psi v ∈ IntegralMatrixRelations M_complex D := by
  intro v hv
  have hdeg : (psi v).totalDegree ≤ D := psi_totalDegree_le psi hpsi_deg v
  refine ⟨hdeg, hZariski_dense (psi v) hdeg ?_⟩
  intro γ hγ
  rcases hOrbit_in_rowSpace γ hγ with ⟨k, c, p, hp_mem, hcomb⟩
  have hQ2_zero :
      ((evalGL (MvPolynomial.map (Int.castRingHom ℤ_[2]) (psi v)) γ : ℤ_[2]) : ℚ_[2]) = 0 := by
    rw [hcomb]
    refine Finset.sum_eq_zero fun t _ => ?_
    have hpt0 : p t (intVecToRat v) = 0 := hv (p t) (hp_mem t)
    rw [hpt0, Rat.cast_zero, mul_zero]
  exact PadicInt.coe_inj.mp (hQ2_zero.trans PadicInt.coe_zero.symm)

/-- **Shared Characteristic-0 Model Integral Vanishing:**
If both generic `GammaGeneric ℓ` and specialized `GammaSpecial ℓ` lie inside a common `ℓ`-adic
model `M_padic ℓ` on which `IntegralMatrixRelations M_complex D` vanishes, then every
`F ∈ IntegralMatrixRelations M_complex D` reduces to a residual relation on BOTH
`reducedImage (GammaGeneric ℓ)` and `reducedImage (GammaSpecial ℓ)`. -/
theorem generic_and_special_residual_of_model_subset {n D ℓ : ℕ} [Fact ℓ.Prime]
    {M_complex : Set (Matrix.GeneralLinearGroup (Fin n) ℂ)}
    {M_padic GammaGeneric GammaSpecial : Subgroup (Matrix.GeneralLinearGroup (Fin n) ℤ_[ℓ])}
    (hGen_le : GammaGeneric ≤ M_padic)
    (hSpec_le : GammaSpecial ≤ M_padic)
    (hModel_vanish :
      ∀ F ∈ IntegralMatrixRelations M_complex D, ∀ g ∈ M_padic,
        evalGL (MvPolynomial.map (Int.castRingHom ℤ_[ℓ]) F) g = 0) :
    ∀ F ∈ IntegralMatrixRelations M_complex D,
      redMatInvPoly ℓ F ∈ ResidualMatrixRelations (reducedImage GammaGeneric) D ∧
      redMatInvPoly ℓ F ∈ ResidualMatrixRelations (reducedImage GammaSpecial) D := by
  intro F hF
  have hdeg : (redMatInvPoly ℓ F).totalDegree ≤ D := by
    refine le_trans ?_ hF.1
    unfold redMatInvPoly MvPolynomial.totalDegree
    exact Finset.sup_le fun s hs =>
      Finset.le_sup (f := fun t : MatInvVar n →₀ ℕ => t.sum fun _ e => e)
        (MvPolynomial.support_map_subset _ F hs)
  have hred_vanish : ∀ (H : Subgroup (Matrix.GeneralLinearGroup (Fin n) ℤ_[ℓ])),
      H ≤ M_padic → ∀ g ∈ reducedImage H, evalGL (redMatInvPoly ℓ F) g = 0 := by
    intro H hH g hg
    rcases hg with ⟨gHat, hgHat, rfl⟩
    have h0 := congrArg PadicInt.toZMod (hModel_vanish F hF gHat (hH hgHat))
    rw [map_zero] at h0
    have hcomm : PadicInt.toZMod (evalGL (MvPolynomial.map (Int.castRingHom ℤ_[ℓ]) F) gHat) =
        evalGL (redMatInvPoly ℓ F) (padicReductionHom gHat) := by
      unfold evalGL evalMatInv redMatInvPoly
      rw [MvPolynomial.eval_map, MvPolynomial.eval_map, MvPolynomial.hom_eval₂]
      congr 1
      · ext; simp
      · funext v
        cases v <;> rfl
    rwa [← hcomm]
  exact ⟨⟨hdeg, hred_vanish GammaGeneric hGen_le⟩, ⟨hdeg, hred_vanish GammaSpecial hSpec_le⟩⟩

end DyadicOrbitAnnihilatorD3

end

end IntegralMTBrauer
