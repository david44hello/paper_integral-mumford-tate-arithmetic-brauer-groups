-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import Mathlib.GroupTheory.Index
public import Mathlib.RingTheory.Flat.TorsionFree
public import Mathlib.RingTheory.Noetherian.Basic
public import Mathlib.Topology.Clopen
public import Mathlib.Algebra.Module.LinearMap.Defs
public import Mathlib.Data.ZMod.Basic
public import IntegralMTBrauer.Defs.ResidualEquations
public import IntegralMTBrauer.Defs.C97Interfaces

import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Data.Nat.GCD.Basic
import Mathlib.RingTheory.Noetherian.Defs
import Mathlib.LinearAlgebra.Quotient.Basic
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.LinearAlgebra.FreeModule.PID
import Mathlib.LinearAlgebra.Trace
import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv
import Mathlib.RingTheory.SimpleModule.Basic
import Mathlib.Data.Matrix.Basis

@[expose] public section

namespace IntegralMTBrauer

/-! ## C97 Bridge (Theorems 1.1 & 1.2, v1 lines 2501--2660):
1. Common finite-index subgroup intersection (`⋂_{i ∈ s} U_i` has finite index, realizing a
   common finite extension `K'/K` over finitely many conditions);
2. Matrix-only degree-1 linear-form projection kernel commutes with reduction mod `ℓ` away
   from the Smith-factor exponent `M_smith` (`v1` lines 2531--2537);
3. Saturated sublattice reduction `A_ℤ / ℓ A_ℤ ↪ E_ℤ / ℓ E_ℤ` injectivity (`v1` lines 2537--2540);
4. Proper + open immersion image is clopen (`v1` lines 2612--2617);
5. Stein-base flatness over every DVR / PID `A ↪ R` into an integral domain (`Module.Flat A R`,
   including at ramified primes, `v1` lines 2623--2628);
6. Restriction–corestriction degree annihilation of pullback kernel `ker(Br(X) → Br(Y))`
   (`v1` lines 2652--2657, directly supplying `ArithmeticBrauerInput.hpullback_ker_torsion`). -/

/-- **C97 Bridge Theorem 6a (Theorem 1.1, v1 lines 2501--2515):**
Any finite intersection of finite-index subgroups `U i ≤ G` (`i ∈ s`) has finite index in `G`
(and is contained in every `U i`). -/
theorem finite_iInf_finiteIndex
    {G : Type*} [Group G] {ι : Type*} (s : Finset ι)
    (U : ι → Subgroup G) (hU : ∀ i ∈ s, (U i).FiniteIndex) :
    (s.inf U).FiniteIndex := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simpa using (inferInstance : (⊤ : Subgroup G).FiniteIndex)
  | @insert a s ha ih =>
    have : (U a).FiniteIndex := hU a (Finset.mem_insert_self a s)
    have : (s.inf U).FiniteIndex := ih (fun i hi => hU i (Finset.mem_insert_of_mem hi))
    rw [Finset.inf_insert]
    infer_instance

/-- **C97 Bridge Theorem 6b₀ (Theorem 1.1(3), unconditional Smith-torsion exponent):**
For ANY `ℤ`-linear map `π : R →ₗ[ℤ] C` into a Noetherian (e.g. finitely generated) `ℤ`-module
`C` (such as `ℤ × (Fin n × Fin n → ℤ)`), there exists a positive integer `M_smith > 0`
annihilating the entire torsion submodule of `C ⧸ range π`:
whenever `(ℓ : ℤ) • c ∈ range π` (`ℓ > 0`), we have `(M_smith : ℤ) • c ∈ range π`!
Eliminates `M_smith`, `hM_smith_pos`, and `hSmith_tors` completely from
`SemisimpleAlgebraInputFromSmithProj`. -/
theorem exists_int_torsion_exponent_of_noetherian_codomain
    {R C : Type*} [AddCommGroup R] [AddCommGroup C] [IsNoetherian ℤ C]
    (π : R →ₗ[ℤ] C) :
    ∃ M_smith : ℕ, 0 < M_smith ∧
      ∀ (ℓ : ℕ), 0 < ℓ → ∀ (c : C), ((ℓ : ℤ) • c) ∈ LinearMap.range π →
        ((M_smith : ℤ) • c) ∈ LinearMap.range π := by
  classical
  let Q := C ⧸ LinearMap.range π
  have hQ_noeth : IsNoetherian ℤ Q :=
    isNoetherian_of_surjective (LinearMap.range π).mkQ (Submodule.range_mkQ _)
  let T : Submodule ℤ Q :=
    { carrier := { q : Q | ∃ m : ℕ, 0 < m ∧ (m : ℤ) • q = 0 }
      zero_mem' := ⟨1, Nat.zero_lt_one, by simp⟩
      add_mem' := by
        rintro a b ⟨m₁, hm₁, ha⟩ ⟨m₂, hm₂, hb⟩
        refine ⟨m₁ * m₂, Nat.mul_pos hm₁ hm₂, ?_⟩
        rw [smul_add, Nat.cast_mul]
        have h1 : ((m₁ : ℤ) * (m₂ : ℤ)) • a = 0 := by
          rw [mul_comm, mul_smul, ha, smul_zero]
        have h2 : ((m₁ : ℤ) * (m₂ : ℤ)) • b = 0 := by
          rw [mul_smul, hb, smul_zero]
        rw [h1, h2, add_zero]
      smul_mem' := by
        rintro r a ⟨m, hm, ha⟩
        refine ⟨m, hm, ?_⟩
        rw [smul_comm, ha, smul_zero] }
  obtain ⟨S, hS⟩ := hQ_noeth.noetherian T
  have hmem_T : ∀ q : S, ∃ m : ℕ, 0 < m ∧ (m : ℤ) • q.1 = 0 := fun q => by
    have : q.1 ∈ T := by
      rw [← hS]
      exact Submodule.subset_span q.2
    exact this
  let mOf : S → ℕ := fun q => Classical.choose (hmem_T q)
  have hmOf_pos : ∀ q : S, 0 < mOf q := fun q => (Classical.choose_spec (hmem_T q)).1
  have hmOf_kill : ∀ q : S, (mOf q : ℤ) • q.1 = 0 := fun q => (Classical.choose_spec (hmem_T q)).2
  let M_smith : ℕ := Finset.univ.prod mOf
  have hM_pos : 0 < M_smith := Finset.prod_pos (fun q _ => hmOf_pos q)
  have hM_kill_T : ∀ x ∈ T, (M_smith : ℤ) • x = 0 := by
    intro x hx
    rw [← hS] at hx
    refine Submodule.span_induction (p := fun y _ => (M_smith : ℤ) • y = 0) ?_ ?_ ?_ ?_ hx
    · intro y hy
      have hdvd : mOf ⟨y, hy⟩ ∣ M_smith :=
        Finset.dvd_prod_of_mem mOf (Finset.mem_univ (⟨y, hy⟩ : S))
      rcases hdvd with ⟨k, hk⟩
      rw [hk, Nat.cast_mul, mul_comm, mul_smul, hmOf_kill ⟨y, hy⟩, smul_zero]
    · simp
    · intro a b _ _ ha hb
      rw [smul_add, ha, hb, add_zero]
    · intro r a _ ha
      rw [smul_comm, ha, smul_zero]
  refine ⟨M_smith, hM_pos, fun ℓ hℓ c hc => ?_⟩
  have hmk_in_T : Submodule.Quotient.mk (p := LinearMap.range π) c ∈ T := by
    refine ⟨ℓ, hℓ, ?_⟩
    rw [← Submodule.Quotient.mk_smul, Submodule.Quotient.mk_eq_zero]
    exact hc
  have hkill := hM_kill_T _ hmk_in_T
  rw [← Submodule.Quotient.mk_smul, Submodule.Quotient.mk_eq_zero] at hkill
  exact hkill

/-- **C97 Bridge Theorem 6b (Theorem 1.1(3), v1 lines 2531--2537):**
Kernel of projection to constant and inverse-entry coefficients commutes with reduction mod `ℓ`
away from the finitely many primes dividing the Smith-factor exponent `M_smith`:
let `π : R →ₗ[ℤ] C` be a `ℤ`-linear map (projection of degree-1 relation lattice `R` to
constant + inverse coefficients `C`). Suppose `M_smith > 0` annihilates the torsion of
`C / im(π)`, i.e. whenever `ℓ * c ∈ im(π)` for `c ∈ C`, we have `M_smith • c ∈ im(π)`.
Then for every prime `ℓ` not dividing `M_smith`, every `x ∈ R` with `π x ∈ ℓ • C` lifts modulo
`ℓ • R` to an element of `ker π`: `∃ y ∈ LinearMap.ker π, ∃ z : R, x = y + (ℓ : ℤ) • z`. -/
theorem proj_ker_commutes_with_mod_prime
    {R C : Type*} [AddCommGroup R] [AddCommGroup C]
    (π : R →ₗ[ℤ] C)
    {M_smith : ℕ}
    (htors : ∀ (ℓ : ℕ), 0 < ℓ → ∀ (c : C), ((ℓ : ℤ) • c) ∈ LinearMap.range π →
      ((M_smith : ℤ) • c) ∈ LinearMap.range π)
    {ℓ : ℕ} (hℓ : Nat.Prime ℓ) (hndvd : ¬ ℓ ∣ M_smith)
    {x : R} {c : C} (hx : π x = (ℓ : ℤ) • c) :
    ∃ y ∈ LinearMap.ker π, ∃ z : R, x = y + (ℓ : ℤ) • z := by
  have hcop : Nat.Coprime ℓ M_smith := hℓ.coprime_iff_not_dvd.mpr hndvd
  -- By Bézout, `u * ℓ + v * M_smith = 1` in `ℤ`.
  set u : ℤ := Nat.gcdA ℓ M_smith
  set v : ℤ := Nat.gcdB ℓ M_smith
  have hbez : (ℓ : ℤ) * u + (M_smith : ℤ) * v = 1 := by
    have h := Nat.gcd_eq_gcd_ab ℓ M_smith
    rw [hcop.gcd_eq_one] at h
    exact_mod_cast h.symm
  -- Since `ℓ • c = π x ∈ range π`, `M_smith • c ∈ range π`, so `M_smith • c = π w`.
  have hMc : ((M_smith : ℤ) • c) ∈ LinearMap.range π := htors ℓ hℓ.pos c ⟨x, hx⟩
  rcases hMc with ⟨w, hw⟩
  -- Then `c = 1 • c = (ℓ * u + M_smith * v) • c = π(u • x + v • w)`!
  set z : R := u • x + v • w
  have hπz : π z = c := by
    calc π z = u • π x + v • π w := by simp [z]
      _ = u • ((ℓ : ℤ) • c) + v • ((M_smith : ℤ) • c) := by rw [hx, hw]
      _ = ((ℓ : ℤ) * u + (M_smith : ℤ) * v) • c := by
          rw [smul_smul, smul_smul, ← add_smul]
          congr 1; ring
      _ = (1 : ℤ) • c := by rw [hbez]
      _ = c := one_smul ℤ c
  refine ⟨x - (ℓ : ℤ) • z, ?_, z, by abel⟩
  rw [LinearMap.mem_ker, map_sub, map_zsmul, hπz, hx, sub_self]

/-- **C97 Bridge Theorem 6b₁ (Theorem 1.1(3), unconditional mod-`ℓ` linear independence):**
Given any `ℤ`-linearly independent family `basis : Fin r → Matrix (Fin n) (Fin n) ℤ`,
there exists a positive bound `M_B` such that for EVERY prime `ℓ > M_B`, the reductions
`(basis i).map (Int.castRingHom (ZMod ℓ))` are `ZMod ℓ`-linearly independent! -/
theorem basis_mod_prime_linIndep_of_int
    {n r : ℕ} (basis : Fin r → Matrix (Fin n) (Fin n) ℤ)
    (hlin : LinearIndependent ℤ basis) :
    ∃ M_B : ℕ, 0 < M_B ∧
      ∀ (ℓ : ℕ) [Fact ℓ.Prime], M_B < ℓ →
        LinearIndependent (ZMod ℓ) (fun i => (basis i).map (Int.castRingHom (ZMod ℓ))) := by
  let B : (Fin r → ℤ) →ₗ[ℤ] Matrix (Fin n) (Fin n) ℤ :=
    { toFun := fun c => Finset.univ.sum (fun i => c i • basis i)
      map_add' := fun c₁ c₂ => by
        simp only [Pi.add_apply, add_smul, Finset.sum_add_distrib]
      map_smul' := fun a c => by
        simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.smul_sum, mul_smul] }
  obtain ⟨M_B, hMB_pos, hMB_tors⟩ := exists_int_torsion_exponent_of_noetherian_codomain B
  refine ⟨M_B, hMB_pos, fun ℓ _ hℓ => ?_⟩
  have hprime : Nat.Prime ℓ := Fact.out
  have hndvd : ¬ ℓ ∣ M_B := Nat.not_dvd_of_pos_of_lt hMB_pos hℓ
  rw [Fintype.linearIndependent_iff]
  intro g hg
  let c : Fin r → ℤ := fun i => (g i).val
  have hBc_dvd : ∀ a b : Fin n, (ℓ : ℤ) ∣ B c a b := by
    intro a b
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
    have hab := congrFun (congrFun hg a) b
    simp only [Matrix.sum_apply, Matrix.smul_apply, Matrix.map_apply, Int.coe_castRingHom,
      smul_eq_mul, Matrix.zero_apply] at hab
    have hrew : ((B c a b : ℤ) : ZMod ℓ) =
        Finset.univ.sum (fun i : Fin r => g i * (basis i a b : ZMod ℓ)) := by
      simp only [B, LinearMap.coe_mk, AddHom.coe_mk, Matrix.sum_apply, Matrix.smul_apply,
        smul_eq_mul, Int.cast_sum, Int.cast_mul, c, Int.cast_natCast, ZMod.natCast_zmod_val]
    rw [hrew]
    exact hab
  let D : Matrix (Fin n) (Fin n) ℤ := fun a b => Classical.choose (hBc_dvd a b)
  have hBc_eq : B c = (ℓ : ℤ) • D := by
    ext a b
    exact Classical.choose_spec (hBc_dvd a b)
  obtain ⟨y, hy_ker, z, hc_eq⟩ := proj_ker_commutes_with_mod_prime B hMB_tors hprime hndvd hBc_eq
  have hy0 : y = 0 := by
    have hsum : Finset.univ.sum (fun i : Fin r => y i • basis i) = 0 := LinearMap.mem_ker.mp hy_ker
    ext i
    exact Fintype.linearIndependent_iff.mp hlin y hsum i
  intro i
  have hci : c i = (ℓ : ℤ) * z i := by
    have h := congrFun hc_eq i
    simp [hy0] at h
    exact h
  have hgi : g i = ((c i : ℤ) : ZMod ℓ) := by simp [c]
  rw [hgi, hci]
  simp

/-- **C97 Bridge Theorem 6b₂ (Theorem 1.1(3), unconditional mod-`ℓ` span inclusion `v1` 2548–2558):**
If every integral linear form `y : Fin n × Fin n → ℤ` annihilating all `basis i` also vanishes on
`M_complex`, and integral degree-1 matrix relations vanish on `reducedImage (Gamma ℓ)`, then
there exists `M_Bt > 0` such that for EVERY prime `ℓ > M_Bt` and EVERY `g ∈ reducedImage (Gamma ℓ)`,
`g.val ∈ Submodule.span (ZMod ℓ) (Set.range (fun i => (basis i).map (Int.castRingHom (ZMod ℓ))))`! -/
theorem reducedImage_subset_basis_span_of_ann
    {n r : ℕ}
    (M_complex : Set (Matrix.GeneralLinearGroup (Fin n) ℂ))
    (Gamma : ∀ (ℓ : ℕ) [Fact ℓ.Prime], Subgroup (Matrix.GeneralLinearGroup (Fin n) ℤ_[ℓ]))
    (basis : Fin r → Matrix (Fin n) (Fin n) ℤ)
    (hBasis_ann : ∀ (y : Fin n × Fin n → ℤ),
      (∀ i : Fin r, Finset.univ.sum (fun p : Fin n × Fin n => y p * basis i p.1 p.2) = 0) →
      ∀ g ∈ M_complex, Finset.univ.sum (fun p : Fin n × Fin n => (y p : ℂ) * g.val p.1 p.2) = 0)
    (hGeneric_vanish : ∀ (ℓ : ℕ) [Fact ℓ.Prime] (D : ℕ) (F : MvPolynomial (MatInvVar n) ℤ),
      F ∈ IntegralMatrixRelations M_complex D →
      redMatInvPoly ℓ F ∈ ResidualMatrixRelations (reducedImage (Gamma ℓ)) D) :
    ∃ M_Bt : ℕ, 0 < M_Bt ∧
      ∀ (ℓ : ℕ) [Fact ℓ.Prime], M_Bt < ℓ →
        ∀ g ∈ reducedImage (Gamma ℓ),
          g.val ∈ Submodule.span (ZMod ℓ)
            (Set.range (fun i => (basis i).map (Int.castRingHom (ZMod ℓ)))) := by
  let Bt : (Fin n × Fin n → ℤ) →ₗ[ℤ] (Fin r → ℤ) :=
    { toFun := fun y i => Finset.univ.sum (fun p : Fin n × Fin n => y p * basis i p.1 p.2)
      map_add' := fun y₁ y₂ => by
        ext i; simp only [Pi.add_apply, add_mul, Finset.sum_add_distrib]
      map_smul' := fun a y => by
        ext i; simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum, mul_assoc] }
  obtain ⟨M_Bt, hMBt_pos, hMBt_tors⟩ := exists_int_torsion_exponent_of_noetherian_codomain Bt
  refine ⟨M_Bt, hMBt_pos, fun ℓ _ hℓ g hg => ?_⟩
  have hprime : Nat.Prime ℓ := Fact.out
  have hndvd : ¬ ℓ ∣ M_Bt := Nat.not_dvd_of_pos_of_lt hMBt_pos hℓ
  let W : Submodule (ZMod ℓ) (Matrix (Fin n) (Fin n) (ZMod ℓ)) :=
    Submodule.span (ZMod ℓ) (Set.range (fun i => (basis i).map (Int.castRingHom (ZMod ℓ))))
  by_contra hnotmem
  obtain ⟨φ, hφ_ne, hφ_W⟩ :=
    Submodule.exists_dual_map_eq_bot_of_notMem hnotmem (inferInstance : Module.Projective (ZMod ℓ) _)
  have hφ_eval : ∀ M : Matrix (Fin n) (Fin n) (ZMod ℓ),
      φ M = Finset.univ.sum (fun p : Fin n × Fin n =>
        φ (Matrix.single p.1 p.2 1) * M p.1 p.2) := by
    intro M
    have hM_eq : M = Finset.univ.sum (fun p : Fin n × Fin n =>
        M p.1 p.2 • Matrix.single p.1 p.2 (1 : ZMod ℓ)) := by
      ext a b
      rw [Matrix.sum_apply, Finset.sum_eq_single (a, b)]
      · simp [Matrix.single_apply_same]
      · intro p _ hne
        have hne' : ¬ (p.1 = a ∧ p.2 = b) := fun ⟨h1, h2⟩ => hne (Prod.ext h1 h2)
        simp [Matrix.single, hne']
      · intro hm; exact absurd (Finset.mem_univ _) hm
    conv_lhs => rw [hM_eq]
    rw [map_sum]
    refine Finset.sum_congr rfl fun p _ => ?_
    rw [map_smul, smul_eq_mul, mul_comm]
  let y : Fin n × Fin n → ℤ := fun p => (φ (Matrix.single p.1 p.2 1)).val
  have hBt_dvd : ∀ i : Fin r, (ℓ : ℤ) ∣ Bt y i := by
    intro i
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
    have hmem : (basis i).map (Int.castRingHom (ZMod ℓ)) ∈ W :=
      Submodule.subset_span ⟨i, rfl⟩
    have hφ0 : φ ((basis i).map (Int.castRingHom (ZMod ℓ))) = 0 := by
      have : φ ((basis i).map (Int.castRingHom (ZMod ℓ))) ∈ W.map φ := ⟨_, hmem, rfl⟩
      rw [hφ_W] at this
      simpa using this
    have hrew : ((Bt y i : ℤ) : ZMod ℓ) = φ ((basis i).map (Int.castRingHom (ZMod ℓ))) := by
      rw [hφ_eval]
      simp only [Bt, LinearMap.coe_mk, AddHom.coe_mk, Int.cast_sum, Int.cast_mul, y,
        Int.cast_natCast, ZMod.natCast_zmod_val, Matrix.map_apply, Int.coe_castRingHom]
    rw [hrew, hφ0]
  let d : Fin r → ℤ := fun i => Classical.choose (hBt_dvd i)
  have hBt_eq : Bt y = (ℓ : ℤ) • d := by
    ext i
    exact Classical.choose_spec (hBt_dvd i)
  obtain ⟨y₀, hy₀_ker, z, hy_eq⟩ := proj_ker_commutes_with_mod_prime Bt hMBt_tors hprime hndvd hBt_eq
  let F : MvPolynomial (MatInvVar n) ℤ :=
    Finset.univ.sum (fun p : Fin n × Fin n => MvPolynomial.C (y₀ p) * MvPolynomial.X (Sum.inl p))
  have hF_deg : F.totalDegree ≤ 1 := by
    refine (MvPolynomial.totalDegree_finsetSum _ _).trans (Finset.sup_le fun p _ => ?_)
    exact (MvPolynomial.totalDegree_mul _ _).trans
      (by rw [MvPolynomial.totalDegree_C, MvPolynomial.totalDegree_X])
  have hF_mem : F ∈ IntegralMatrixRelations M_complex 1 := by
    refine ⟨hF_deg, fun h hh => ?_⟩
    have hker_i : ∀ i : Fin r, Finset.univ.sum (fun p : Fin n × Fin n => y₀ p * basis i p.1 p.2) = 0 :=
      fun i => congrFun (LinearMap.mem_ker.mp hy₀_ker) i
    have hev : evalGL (MvPolynomial.map (Int.castRingHom ℂ) F) h =
        Finset.univ.sum (fun p : Fin n × Fin n => (y₀ p : ℂ) * h.val p.1 p.2) := by
      simp [F, evalGL, evalMatInv, map_sum, map_mul, MvPolynomial.map_X, MvPolynomial.eval_X]
    rw [hev]
    exact hBasis_ann y₀ hker_i h hh
  have hred_vanish := (hGeneric_vanish ℓ 1 F hF_mem).2 g hg
  have hred_eq : evalGL (redMatInvPoly ℓ F) g = φ g.val := by
    rw [hφ_eval]
    have hval_eq : ∀ p : Fin n × Fin n, ((y₀ p : ℤ) : ZMod ℓ) = φ (Matrix.single p.1 p.2 1) := by
      intro p
      have hp := congrFun hy_eq p
      have hcast : ((y p : ℤ) : ZMod ℓ) = ((y₀ p : ℤ) : ZMod ℓ) := by
        rw [hp]; simp
      have hy_cast : ((y p : ℤ) : ZMod ℓ) = φ (Matrix.single p.1 p.2 1) := by simp [y]
      exact hcast.symm.trans hy_cast
    simp only [F, redMatInvPoly, evalGL, evalMatInv, map_sum, map_mul, MvPolynomial.map_C,
      MvPolynomial.map_X, MvPolynomial.eval_C, MvPolynomial.eval_X, Int.coe_castRingHom]
    exact Finset.sum_congr rfl fun p _ => by rw [hval_eq p]
  rw [hred_eq] at hred_vanish
  exact hφ_ne hred_vanish

/-- **C97 Bridge Theorem 6b₃ (Theorem 1.1(3), rational lattice basis & nondegenerate regular trace
from characteristic-0 complete reducibility, `v1` Section 7.1 lines 2548–2566):**
Given a rational matrix subalgebra `algQ : Subalgebra ℚ (Matrix (Fin n) (Fin n) ℚ)` whose
natural module `Fin n → ℚ` is semisimple (`IsSemisimpleModule algQ (Fin n → ℚ)`):
1. Proves `IsSemisimpleRing algQ` via the faithful left `algQ`-module column embedding
   `algQ ↪ (Fin n → (Fin n → ℚ))`;
2. Extracts an explicit `ℤ`-basis `basis : Fin algRank → Matrix (Fin n) (Fin n) ℤ` of the
   saturated integral lattice `L := algQ ∩ Mat_n(ℤ)` via `Submodule.basisOfPid`, together with
   integral structure constants `structConst` (`basis i * basis j = ∑ k, structConst i j k • basis k`)
   and unit coordinates `oneCoeff` (`1 = ∑ i, oneCoeff i • basis i`);
3. Proves `basis` is `ℤ`-linearly independent AND its rational image is a `ℚ`-basis of `algQ`;
4. Proves the integral regular trace Gram matrix `T_{ij} = ∑ k l, structConst i j k * structConst k l l`
   has **nonzero determinant** (`T.det ≠ 0`) via `IsSemisimpleRing.ideal_eq_span_idempotent` and
   `LinearMap.IsIdempotentElem.trace_eq_zero_iff`! -/
theorem rational_semisimple_algebra_lattice_and_trace_det
    {n : ℕ} (algQ : Subalgebra ℚ (Matrix (Fin n) (Fin n) ℚ))
    (hNatural : IsSemisimpleModule algQ (Fin n → ℚ)) :
    ∃ (algRank : ℕ)
      (basis : Fin algRank → Matrix (Fin n) (Fin n) ℤ)
      (structConst : Fin algRank → Fin algRank → Fin algRank → ℤ)
      (oneCoeff : Fin algRank → ℤ),
      (∀ i, (basis i).map (Int.castRingHom ℚ) ∈ algQ) ∧
      (∀ M ∈ algQ, ∃ (d : ℕ) (c : Fin algRank → ℤ), 0 < d ∧
        (d : ℚ) • M = (Finset.univ.sum fun i => c i • basis i).map (Int.castRingHom ℚ)) ∧
      (∀ i j : Fin algRank,
        basis i * basis j = Finset.univ.sum (fun k => (structConst i j k) • basis k)) ∧
      ((1 : Matrix (Fin n) (Fin n) ℤ) =
        Finset.univ.sum (fun i => (oneCoeff i) • basis i)) ∧
      LinearIndependent ℤ basis ∧
      Matrix.det (fun i j : Fin algRank =>
        Finset.univ.sum (fun k : Fin algRank =>
          Finset.univ.sum (fun l : Fin algRank =>
            structConst i j k * structConst k l l))) ≠ 0 := by
  classical
  -- Step 1: Faithful column embedding `algQ →ₗ[algQ] (Fin n → (Fin n → ℚ))` ⇒ `IsSemisimpleRing algQ`
  let colMap : algQ →ₗ[algQ] (Fin n → (Fin n → ℚ)) :=
    { toFun := fun A j => A.1.mulVec (Pi.single j 1)
      map_add' := fun A B => by
        ext j i
        change ((A.1 + B.1).mulVec (Pi.single j 1)) i =
          (A.1.mulVec (Pi.single j 1)) i + (B.1.mulVec (Pi.single j 1)) i
        rw [Matrix.add_mulVec, Pi.add_apply]
      map_smul' := fun A B => by
        ext j i
        change ((A.1 * B.1).mulVec (Pi.single j 1)) i =
          (A.1.mulVec (B.1.mulVec (Pi.single j 1))) i
        rw [Matrix.mulVec_mulVec] }
  have hcol_inj : Function.Injective colMap := by
    intro A B hAB
    apply Subtype.ext
    ext i j
    have hij := congrFun (congrFun hAB j) i
    simpa [colMap, Matrix.mulVec_single] using hij
  have : IsSemisimpleModule algQ (Fin n → ℚ) := hNatural
  have hSS_ring : IsSemisimpleRing algQ := IsSemisimpleModule.of_injective colMap hcol_inj
  -- Step 2: Saturated integral lattice `L = algQ ∩ Mat_n(ℤ)` & PID `ℤ`-basis
  let castMat : Matrix (Fin n) (Fin n) ℤ →ₗ[ℤ] Matrix (Fin n) (Fin n) ℚ :=
    { toFun := fun M => M.map (Int.castRingHom ℚ)
      map_add' := fun A B => by ext i j; simp
      map_smul' := fun r A => by
        ext i j
        change (((r • A) i j : ℤ) : ℚ) = (r : ℚ) * (A i j : ℚ)
        simp [Matrix.smul_apply] }
  have hcast_inj : Function.Injective castMat := by
    intro A B hAB
    ext i j
    have hij := congrFun (congrFun hAB i) j
    simpa [castMat] using hij
  let L : Submodule ℤ (Matrix (Fin n) (Fin n) ℤ) :=
    (algQ.toSubmodule.restrictScalars ℤ).comap castMat
  let pidB := Submodule.basisOfPid (Matrix.stdBasis ℤ (Fin n) (Fin n)) L
  let algRank : ℕ := pidB.1
  let bL : Module.Basis (Fin algRank) ℤ L := pidB.2
  let basis : Fin algRank → Matrix (Fin n) (Fin n) ℤ := fun i => (bL i).1
  have hbasis_in : ∀ i : Fin algRank, (basis i).map (Int.castRingHom ℚ) ∈ algQ :=
    fun i => (bL i).2
  have hmul_in : ∀ i j : Fin algRank, basis i * basis j ∈ L := by
    intro i j
    change castMat (basis i * basis j) ∈ algQ
    have hmap : castMat (basis i * basis j) = castMat (basis i) * castMat (basis j) := by
      ext a b
      simp [castMat, Matrix.mul_apply]
    rw [hmap]
    exact algQ.mul_mem (hbasis_in i) (hbasis_in j)
  have hone_in : (1 : Matrix (Fin n) (Fin n) ℤ) ∈ L := by
    change castMat 1 ∈ algQ
    have hmap : castMat (1 : Matrix (Fin n) (Fin n) ℤ) = 1 := by
      ext a b; by_cases h : a = b <;> simp [castMat, Matrix.one_apply, h]
    rw [hmap]
    exact algQ.one_mem
  let structConst : Fin algRank → Fin algRank → Fin algRank → ℤ :=
    fun i j k => bL.repr ⟨basis i * basis j, hmul_in i j⟩ k
  let oneCoeff : Fin algRank → ℤ :=
    fun i => bL.repr ⟨1, hone_in⟩ i
  have hbasis_mul : ∀ i j : Fin algRank,
      basis i * basis j = Finset.univ.sum (fun k => (structConst i j k) • basis k) := by
    intro i j
    have hval := congrArg Subtype.val (bL.sum_repr ⟨basis i * basis j, hmul_in i j⟩)
    simp only [AddSubmonoidClass.coe_finsetSum, SetLike.val_smul] at hval
    exact hval.symm
  have hbasis_one : (1 : Matrix (Fin n) (Fin n) ℤ) =
      Finset.univ.sum (fun i => (oneCoeff i) • basis i) := by
    have hval := congrArg Subtype.val (bL.sum_repr ⟨1, hone_in⟩)
    simp only [AddSubmonoidClass.coe_finsetSum, SetLike.val_smul] at hval
    exact hval.symm
  have hlinZ : LinearIndependent ℤ basis := by
    rw [Fintype.linearIndependent_iff]
    intro g hg
    have hL0 : Finset.univ.sum (fun i : Fin algRank => g i • bL i) = 0 := by
      apply Subtype.ext
      simpa [basis] using hg
    exact Fintype.linearIndependent_iff.mp bL.linearIndependent g hL0
  -- Step 3: Clear denominators to get `d • M ∈ L` for every `M ∈ algQ` and a `ℚ`-basis `bQ` of `algQ`
  have hclear : ∀ M ∈ algQ, ∃ (d : ℕ) (c : Fin algRank → ℤ), 0 < d ∧
      (d : ℚ) • M = (Finset.univ.sum fun i => c i • basis i).map (Int.castRingHom ℚ) := by
    intro M hM
    let d : ℕ := Finset.univ.prod (fun p : Fin n × Fin n => (M p.1 p.2).den)
    have hd_pos : 0 < d := Finset.prod_pos (fun p _ => (M p.1 p.2).pos)
    let N : Matrix (Fin n) (Fin n) ℤ :=
      fun a b => (M a b).num * ((d / (M a b).den : ℕ) : ℤ)
    have hN_eq : castMat N = (d : ℚ) • M := by
      ext a b
      have hdvd : (M a b).den ∣ d :=
        Finset.dvd_prod_of_mem (fun p : Fin n × Fin n => (M p.1 p.2).den) (Finset.mem_univ (a, b))
      have hmul_div : ((M a b).den : ℚ) * ((d / (M a b).den : ℕ) : ℚ) = (d : ℚ) := by
        exact_mod_cast Nat.mul_div_cancel' hdvd
      have hnum : M a b * ((M a b).den : ℚ) = ((M a b).num : ℚ) := Rat.mul_den_eq_num (M a b)
      change (((M a b).num * ((d / (M a b).den : ℕ) : ℤ) : ℤ) : ℚ) = (d : ℚ) * M a b
      rw [Int.cast_mul, Int.cast_natCast, ← hnum, mul_assoc, hmul_div, mul_comm]
    have hN_mem : N ∈ L := by
      change castMat N ∈ algQ
      rw [hN_eq]
      exact algQ.smul_mem hM (d : ℚ)
    let c : Fin algRank → ℤ := fun i => bL.repr ⟨N, hN_mem⟩ i
    have hN_sum : Finset.univ.sum (fun i => c i • basis i) = N := by
      have hval := congrArg Subtype.val (bL.sum_repr ⟨N, hN_mem⟩)
      simp only [AddSubmonoidClass.coe_finsetSum, SetLike.val_smul] at hval
      exact hval
    refine ⟨d, c, hd_pos, ?_⟩
    rw [hN_sum]
    exact hN_eq.symm
  let basisQ : Fin algRank → algQ := fun i => ⟨castMat (basis i), hbasis_in i⟩
  have hlinQ : LinearIndependent ℚ basisQ := by
    rw [Fintype.linearIndependent_iff]
    intro q hq
    let d : ℕ := Finset.univ.prod (fun i : Fin algRank => (q i).den)
    have hd_pos : 0 < d := Finset.prod_pos (fun i _ => (q i).pos)
    have hd_ne : (d : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hd_pos.ne'
    let z : Fin algRank → ℤ := fun i => (q i).num * ((d / (q i).den : ℕ) : ℤ)
    have hz_eq : ∀ i, (z i : ℚ) = (d : ℚ) * q i := by
      intro i
      have hdvd : (q i).den ∣ d :=
        Finset.dvd_prod_of_mem (fun j : Fin algRank => (q j).den) (Finset.mem_univ i)
      have hmul_div : ((q i).den : ℚ) * ((d / (q i).den : ℕ) : ℚ) = (d : ℚ) := by
        exact_mod_cast Nat.mul_div_cancel' hdvd
      have hnum : q i * ((q i).den : ℚ) = ((q i).num : ℚ) := Rat.mul_den_eq_num (q i)
      change (((q i).num * ((d / (q i).den : ℕ) : ℤ) : ℤ) : ℚ) = (d : ℚ) * q i
      rw [Int.cast_mul, Int.cast_natCast, ← hnum, mul_assoc, hmul_div, mul_comm]
    have hsumZ : Finset.univ.sum (fun i : Fin algRank => z i • basis i) = 0 := by
      apply hcast_inj
      have hval : (Finset.univ.sum (fun i : Fin algRank => q i • basisQ i)).1 = 0 := by
        rw [hq]; rfl
      have hd_val : (d : ℚ) • (Finset.univ.sum (fun i : Fin algRank => q i • basisQ i)).1 = 0 := by
        rw [hval, smul_zero]
      rw [map_zero]
      have hrew : castMat (Finset.univ.sum (fun i : Fin algRank => z i • basis i)) =
          (d : ℚ) • (Finset.univ.sum (fun i : Fin algRank => q i • basisQ i)).1 := by
        ext a b
        simp only [castMat, LinearMap.coe_mk, AddHom.coe_mk, Matrix.map_apply, Int.coe_castRingHom,
          Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, Int.cast_sum, Int.cast_mul,
          AddSubmonoidClass.coe_finsetSum, SetLike.val_smul, basisQ, Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [hz_eq i]; ring
      rw [hrew, hd_val]
    intro i
    have hzi0 : z i = 0 := Fintype.linearIndependent_iff.mp hlinZ z hsumZ i
    have hdq0 : (d : ℚ) * q i = 0 := by rw [← hz_eq i, hzi0, Int.cast_zero]
    exact (mul_eq_zero.mp hdq0).resolve_left hd_ne
  have hspanQ : ⊤ ≤ Submodule.span ℚ (Set.range basisQ) := by
    intro M _
    obtain ⟨d, c, hd_pos, hdM⟩ := hclear M.1 M.2
    have hd_ne : (d : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hd_pos.ne'
    have hM_eq : M = Finset.univ.sum (fun i : Fin algRank => ((c i : ℚ) / (d : ℚ)) • basisQ i) := by
      apply Subtype.ext
      ext a b
      have h1 := congrFun (congrFun hdM a) b
      simp only [Matrix.smul_apply, smul_eq_mul, Matrix.map_apply, Int.coe_castRingHom,
        Matrix.sum_apply, Int.cast_sum, Int.cast_mul] at h1
      simp only [AddSubmonoidClass.coe_finsetSum, SetLike.val_smul, basisQ, castMat,
        LinearMap.coe_mk, AddHom.coe_mk, Matrix.sum_apply, Matrix.smul_apply, Matrix.map_apply,
        Int.coe_castRingHom, smul_eq_mul]
      have h2 : (d : ℚ) * (Finset.univ.sum fun i : Fin algRank =>
          (c i : ℚ) / (d : ℚ) * (basis i a b : ℚ)) =
          Finset.univ.sum fun i : Fin algRank => (c i : ℚ) * (basis i a b : ℚ) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ => ?_
        field_simp [hd_ne]
      exact mul_left_cancel₀ hd_ne (h1.trans h2.symm)
    rw [hM_eq]
    exact Submodule.sum_mem _ fun i _ =>
      Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)
  let bQ : Module.Basis (Fin algRank) ℚ algQ := Module.Basis.mk hlinQ hspanQ
  have hbQ_apply : ∀ i, bQ i = basisQ i := fun i => by simp [bQ]
  -- Step 4: Regular trace Gram matrix `T_Z.det ≠ 0` via `ideal_eq_span_idempotent` + `trace_eq_zero_iff`
  let T_Z : Matrix (Fin algRank) (Fin algRank) ℤ := fun i j =>
    Finset.univ.sum (fun k : Fin algRank =>
      Finset.univ.sum (fun l : Fin algRank => structConst i j k * structConst k l l))
  let T_Q : Matrix (Fin algRank) (Fin algRank) ℚ := T_Z.map (Int.castRingHom ℚ)
  have hbasisQ_mul : ∀ i j : Fin algRank,
      basisQ i * basisQ j = Finset.univ.sum (fun k => (structConst i j k : ℚ) • basisQ k) := by
    intro i j
    apply Subtype.ext
    ext a b
    have hmul := congrFun (congrFun (hbasis_mul i j) a) b
    have hcast := congrArg (Int.castRingHom ℚ) hmul
    simp only [basisQ, castMat, LinearMap.coe_mk, AddHom.coe_mk, Subalgebra.coe_mul,
      Matrix.mul_apply, Matrix.map_apply, Int.coe_castRingHom, AddSubmonoidClass.coe_finsetSum,
      SetLike.val_smul, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]
    simpa only [Matrix.mul_apply, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul,
      Int.coe_castRingHom, Int.cast_sum, Int.cast_mul] using hcast
  have htr_basis : ∀ k : Fin algRank,
      LinearMap.trace ℚ algQ (LinearMap.mul ℚ algQ (basisQ k)) =
        Finset.univ.sum (fun l : Fin algRank => (structConst k l l : ℚ)) := by
    intro k
    rw [LinearMap.trace_eq_matrix_trace ℚ bQ]
    simp only [Matrix.trace, Matrix.diag]
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [LinearMap.toMatrix_apply, hbQ_apply, LinearMap.mul_apply', hbasisQ_mul k l, map_sum]
    simp only [map_smul, Finsupp.coe_finsetSum, Finset.sum_apply, Finsupp.coe_smul,
      Pi.smul_apply, smul_eq_mul]
    rw [Finset.sum_eq_single l]
    · have : bQ.repr (basisQ l) l = 1 := by rw [← hbQ_apply, bQ.repr_self, Finsupp.single_eq_same]
      rw [this, mul_one]
    · intro r _ hrl
      have : bQ.repr (basisQ r) l = 0 := by
        rw [← hbQ_apply, bQ.repr_self]
        exact Finsupp.single_eq_of_ne hrl.symm
      rw [this, mul_zero]
    · intro h; exact absurd (Finset.mem_univ l) h
  have htr_prod : ∀ i j : Fin algRank,
      LinearMap.trace ℚ algQ (LinearMap.mul ℚ algQ (basisQ i * basisQ j)) = T_Q i j := by
    intro i j
    rw [hbasisQ_mul i j, map_sum, map_sum]
    simp only [map_smul, smul_eq_mul, htr_basis, Finset.mul_sum]
    change _ = ((T_Z i j : ℤ) : ℚ)
    simp [T_Z]
  have hdet_ne : T_Z.det ≠ 0 := by
    intro hdet0
    have hdetQ : T_Q.det = 0 := by
      have hmap : T_Q.det = (T_Z.det : ℚ) := by
        simpa [T_Q] using (RingHom.map_det (Int.castRingHom ℚ) T_Z).symm
      rw [hmap, hdet0, Int.cast_zero]
    obtain ⟨v, hv_ne, hv_mul⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hdetQ
    let x : algQ := Finset.univ.sum (fun j : Fin algRank => v j • basisQ j)
    have hx_ne : x ≠ 0 := by
      intro hx0
      apply hv_ne
      ext j
      exact Fintype.linearIndependent_iff.mp hlinQ v hx0 j
    have htr_basis_x : ∀ i : Fin algRank,
        LinearMap.trace ℚ algQ (LinearMap.mul ℚ algQ (basisQ i * x)) = 0 := by
      intro i
      have hrew : basisQ i * x = Finset.univ.sum (fun j => v j • (basisQ i * basisQ j)) := by
        simp only [x, Finset.mul_sum, Algebra.mul_smul_comm]
      rw [hrew, map_sum, map_sum]
      simp only [map_smul, smul_eq_mul, htr_prod]
      have hi := congrFun hv_mul i
      simpa [Matrix.mulVec, dotProduct, mul_comm] using hi
    have htr_all_x : ∀ y : algQ,
        LinearMap.trace ℚ algQ (LinearMap.mul ℚ algQ (y * x)) = 0 := by
      intro y
      have hy : y = Finset.univ.sum (fun i => bQ.repr y i • basisQ i) := by
        simpa [hbQ_apply] using (bQ.sum_repr y).symm
      conv_lhs => rw [hy]
      have hrew : (Finset.univ.sum (fun i => bQ.repr y i • basisQ i)) * x =
          Finset.univ.sum (fun i => bQ.repr y i • (basisQ i * x)) := by
        simp only [Finset.sum_mul, Algebra.smul_mul_assoc]
      rw [hrew, map_sum, map_sum]
      refine Finset.sum_eq_zero fun i _ => ?_
      rw [map_smul, map_smul, htr_basis_x i, smul_zero]
    let I : Ideal algQ := Ideal.span {x}
    obtain ⟨e, he_idem, hI_eq⟩ := IsSemisimpleRing.ideal_eq_span_idempotent I
    have he_mem : e ∈ Ideal.span {x} := by
      change e ∈ I
      rw [hI_eq]
      exact Ideal.subset_span rfl
    obtain ⟨y, hy_eq⟩ := Ideal.mem_span_singleton'.mp he_mem
    have he_ne : e ≠ 0 := by
      intro he0
      have hx_mem : x ∈ Ideal.span {e} := by
        rw [← hI_eq]
        exact Ideal.subset_span rfl
      rw [he0, Ideal.span_singleton_zero] at hx_mem
      exact hx_ne (Ideal.mem_bot.mp hx_mem)
    let Le : algQ →ₗ[ℚ] algQ := LinearMap.mul ℚ algQ e
    have hLe_idem : IsIdempotentElem Le := by
      apply LinearMap.ext
      intro z
      change e * (e * z) = e * z
      rw [← mul_assoc, he_idem.eq]
    have : Module.Finite ℚ algQ := Module.Finite.of_basis bQ
    have : Module.Free ℚ (LinearMap.range Le) := Module.Free.of_divisionRing ℚ (LinearMap.range Le)
    have : Module.Free ℚ (LinearMap.ker Le) := Module.Free.of_divisionRing ℚ (LinearMap.ker Le)
    have hLe_tr : LinearMap.trace ℚ algQ Le = 0 := by
      show LinearMap.trace ℚ algQ (LinearMap.mul ℚ algQ e) = 0
      rw [← hy_eq]
      exact htr_all_x y
    have hLe0 : Le = 0 := (LinearMap.IsIdempotentElem.trace_eq_zero_iff hLe_idem).mp hLe_tr
    have he0 : e = 0 := by
      have h1 := LinearMap.congr_fun hLe0 1
      simpa [Le] using h1
    exact he_ne he0
  exact ⟨algRank, basis, structConst, oneCoeff, hbasis_in, hclear, hbasis_mul, hbasis_one,
    hlinZ, hdet_ne⟩

/-- **C97 Bridge Theorem 6c (Theorem 1.1(3), v1 lines 2537--2540):**
A saturated sublattice `A ≤ E` of an abelian group (meaning `E / A` is torsion-free:
`∀ (m : ℕ), 0 < m → ∀ e : E, m • e ∈ A → e ∈ A`) has `A ∩ (ℓ • E) = ℓ • A` for EVERY
positive integer `ℓ`, so the natural reduction `A / ℓ A → E / ℓ E` is injective at EVERY prime! -/
theorem saturated_sublattice_inter_smul
    {E : Type*} [AddCommGroup E] (A : AddSubgroup E)
    (hsat : ∀ (m : ℕ), 0 < m → ∀ e : E, (m : ℤ) • e ∈ A → e ∈ A)
    {ℓ : ℕ} (hℓ : 0 < ℓ) {a e : E} (ha : a ∈ A) (heq : a = (ℓ : ℤ) • e) :
    e ∈ A :=
  hsat ℓ hℓ e (heq ▸ ha)

/-- **C97 Bridge Theorem 7a (Theorem 1.2, v1 lines 2612--2617):**
An open map with closed image has clopen image (applied in `v1` lines 2612--2617 to the
de Jong 8.2 open immersion `𝒴 ↪ P` of a proper `ℤ`-scheme `𝒴` into a projective
compactification `P`, showing `𝒴` is open and closed in `P`, hence projective over `ℤ`). -/
theorem open_closed_range_isClopen
    {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    {f : X → Y} (hopen : IsOpenMap f) (hclosed : IsClosedMap f) :
    IsClopen (Set.range f) :=
  ⟨by simpa [Set.image_univ] using hclosed Set.univ isClosed_univ,
   by simpa [Set.image_univ] using hopen Set.univ isOpen_univ⟩

/-- **C97 Bridge Theorem 7b (Theorem 1.2, v1 lines 2623--2628 — Stein-base DVR/Dedekind flatness):**
For ANY Dedekind domain `A` (in particular the ring of integers `𝒪_F` of the Stein base
`Spec 𝒪_F` AND every local DVR `𝒪_{F, 𝔭}` at a closed point `𝔭`, including ramified primes!)
and ANY integral domain `R` (in particular every stalk `𝒪_{𝒴, y}`) with an injective algebra
map `A ↪ R` (inclusion of subrings of the function field `K(𝒴)`), `R` is torsion-free over `A`
and therefore **flat** over `A`: `Module.Flat A R`! -/
theorem stein_base_dvr_flat_of_injective
    {A R : Type*} [CommRing A] [IsDedekindDomain A]
    [CommRing R] [IsDomain R] [Algebra A R]
    (hinj : Function.Injective (algebraMap A R)) :
    Module.Flat A R := by
  have : Module.IsTorsionFree A R := by
    rw [Module.isTorsionFree_iff_smul_eq_zero]
    intro a r har
    rw [Algebra.smul_def] at har
    rcases mul_eq_zero.mp har with ha0 | hr0
    · left
      exact hinj (by simpa using ha0)
    · exact Or.inr hr0
  infer_instance

/-- **C97 Bridge Theorem 7c (Theorem 1.2, v1 lines 2652--2657):**
Restriction–corestriction degree annihilation of the pullback kernel on Brauer groups:
if `res : BrX →+ BrY` factors through injective generic-fiber embeddings `ιX : BrX ↪ BrKX`
and `ιY : BrY ↪ BrKY` (`ιY ∘ res = gres ∘ ιX`) and corestriction satisfies `cor ∘ gres = d • id`,
then every element `x ∈ res.ker` is killed by the function-field extension degree `d`
(`d • x = 0`). This directly supplies `ArithmeticBrauerInput.hpullback_ker_torsion`! -/
theorem brauer_pullback_ker_killed_by_deg
    {BrX BrY BrKX BrKY : Type*}
    [AddCommGroup BrX] [AddCommGroup BrY] [AddCommGroup BrKX] [AddCommGroup BrKY]
    (res : BrX →+ BrY)
    (ιX : BrX →+ BrKX) (hιX : Function.Injective ιX)
    (ιY : BrY →+ BrKY)
    (gres : BrKX →+ BrKY) (cor : BrKY →+ BrKX)
    (hcomm : ∀ x : BrX, ιY (res x) = gres (ιX x))
    (d : ℕ) (hcor_res : ∀ g : BrKX, cor (gres g) = d • g) :
    ∀ x : BrX, res x = 0 → d • x = 0 := by
  intro x hx
  apply hιX
  rw [map_nsmul, map_zero, ← hcor_res (ιX x), ← hcomm x, hx, map_zero, map_zero]

/-- **C97 Bridge Theorem 6g (Theorem 1.2(1), `v1` Section 7.2 — Integral Evaluation Matrix from
`W^M = 0`):**
Given degree-`≤ D_Br` integral action polynomials `actPoly i j` with vanishing characteristic-0
`M`-invariants `W^M = 0` (`hNo_M_inv`), derives BOTH:
1. `r` explicit `ℤ`-linear functionals `evalPt : Fin r → MvPolynomial (MatInvVar n) ℤ →ₗ[ℤ] ℤ`
   vanishing on EVERY `F ∈ IntegralMatrixRelations M_complex D_Br`, AND
2. row selectors `rowIdx : Fin r → Fin r` whose `r × r` integral evaluation matrix
   `fun k j => evalPt k (actPoly (rowIdx k) j)` has NONZERO determinant (`≠ 0`)! -/
theorem exists_evalPt_of_no_M_inv
    {n r D_Br : ℕ}
    (M_complex : Set (Matrix.GeneralLinearGroup (Fin n) ℂ))
    (actPoly : Fin r → Fin r → MvPolynomial (MatInvVar n) ℤ)
    (hactPoly_deg : ∀ i j, (actPoly i j).totalDegree ≤ D_Br)
    (hNo_M_inv :
      ∀ w : Fin r → ℂ,
        (∀ g ∈ M_complex, ∀ i : Fin r,
          Finset.univ.sum (fun j : Fin r =>
            evalGL (MvPolynomial.map (Int.castRingHom ℂ) (actPoly i j)) g * w j) = 0) →
        w = 0) :
    ∃ (evalPt : Fin r → MvPolynomial (MatInvVar n) ℤ →ₗ[ℤ] ℤ)
      (rowIdx : Fin r → Fin r),
      (∀ (k : Fin r) (F : MvPolynomial (MatInvVar n) ℤ),
        F ∈ IntegralMatrixRelations M_complex D_Br → evalPt k F = 0) ∧
      Matrix.det (fun k j : Fin r => evalPt k (actPoly (rowIdx k) j)) ≠ 0 := by
  classical
  -- Step 1: Finite `Finset` of all monomials of total degree `≤ D_Br`
  let S_mon : Finset (MatInvVar n →₀ ℕ) :=
    (Finset.univ.image (fun f : MatInvVar n → Fin (D_Br + 1) =>
      Finsupp.equivFunOnFinite.symm (fun v => (f v).val))).filter
      (fun μ => μ.sum (fun _ k => k) ≤ D_Br)
  have hS_mem : ∀ (F : MvPolynomial (MatInvVar n) ℤ), F.totalDegree ≤ D_Br →
      ∀ μ ∈ F.support, μ ∈ S_mon := by
    intro F hFdeg μ hμ
    have hsum : μ.sum (fun _ k => k) ≤ D_Br :=
      (Finset.le_sup (f := fun s : MatInvVar n →₀ ℕ => s.sum fun _ k => k) hμ).trans hFdeg
    refine Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨fun v => ⟨μ v, ?_⟩, Finset.mem_univ _, ?_⟩, hsum⟩
    · have hle : μ v ≤ μ.sum (fun _ k => k) := by
        by_cases hv : v ∈ μ.support
        · exact Finset.single_le_sum (f := fun x => μ x) (fun _ _ => Nat.zero_le _) hv
        · have h0 : μ v = 0 := Finsupp.notMem_support_iff.mp hv
          omega
      omega
    · ext v; simp [Finsupp.equivFunOnFinite]
  -- Step 2: Coefficient-to-polynomial `ℚ`-linear map on `S_mon → ℚ` and its vanishing subspace `E_Q`
  let polyOfCoeffQ : (S_mon → ℚ) →ₗ[ℚ] MvPolynomial (MatInvVar n) ℚ :=
    { toFun := fun c => Finset.univ.sum (fun μ : S_mon => MvPolynomial.monomial μ.1 (c μ))
      map_add' := fun c₁ c₂ => by
        simp only [Pi.add_apply, map_add, Finset.sum_add_distrib]
      map_smul' := fun a c => by
        simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply]
        rw [Finset.smul_sum]
        refine Finset.sum_congr rfl fun μ _ => ?_
        rw [MvPolynomial.smul_monomial, smul_eq_mul] }
  have hrecon : ∀ (F : MvPolynomial (MatInvVar n) ℤ), F.totalDegree ≤ D_Br →
      MvPolynomial.map (Rat.castHom ℂ) (polyOfCoeffQ (fun μ => (F.coeff μ.1 : ℚ))) =
        MvPolynomial.map (Int.castRingHom ℂ) F := by
    intro F hFdeg
    apply MvPolynomial.ext
    intro s
    rw [MvPolynomial.coeff_map, MvPolynomial.coeff_map]
    simp only [polyOfCoeffQ, LinearMap.coe_mk, AddHom.coe_mk, MvPolynomial.coeff_sum,
      MvPolynomial.coeff_monomial, map_sum]
    by_cases hs : s ∈ S_mon
    · rw [Finset.sum_eq_single (⟨s, hs⟩ : S_mon)]
      · simp
      · intro μ _ hμne
        have hne : μ.1 ≠ s := fun h => hμne (Subtype.ext h)
        simp [hne]
      · intro hmem; exact absurd (Finset.mem_univ _) hmem
    · have hnot : s ∉ F.support := fun h => hs (hS_mem F hFdeg s h)
      have h0 : F.coeff s = 0 := MvPolynomial.notMem_support_iff.mp hnot
      rw [h0, map_zero]
      apply Finset.sum_eq_zero
      intro μ _
      have hne : μ.1 ≠ s := fun h => hs (h ▸ μ.2)
      simp [hne]
  let E_Q : Submodule ℚ (S_mon → ℚ) :=
    { carrier := { c | ∀ g ∈ M_complex,
        evalGL (MvPolynomial.map (Rat.castHom ℂ) (polyOfCoeffQ c)) g = 0 }
      zero_mem' := fun g _ => by simp [evalGL, evalMatInv]
      add_mem' := fun {c₁ c₂} h₁ h₂ g hg => by
        have ha := h₁ g hg
        have hb := h₂ g hg
        rw [map_add, map_add]
        simp only [evalGL, evalMatInv, map_add] at ha hb ⊢
        rw [ha, hb, add_zero]
      smul_mem' := fun a {c} hc g hg => by
        have h1 := hc g hg
        rw [map_smul, MvPolynomial.smul_eq_C_mul, map_mul, MvPolynomial.map_C]
        simp only [evalGL, evalMatInv, map_mul, MvPolynomial.eval_C] at h1 ⊢
        rw [h1, mul_zero] }
  -- Step 3: Finite `ℚ`-basis of `Q_ℚ := (S_mon → ℚ) ⧸ E_Q` and denominator-cleared integer functionals
  let Q_ℚ := (S_mon → ℚ) ⧸ E_Q
  let bQ := Module.finBasis ℚ Q_ℚ
  let m : ℕ := Module.finrank ℚ Q_ℚ
  let φ : Fin m → (S_mon → ℚ) →ₗ[ℚ] ℚ := fun t =>
    (Finsupp.lapply t).comp (bQ.repr.toLinearMap.comp E_Q.mkQ)
  let D_den : Fin m → ℕ := fun t =>
    Finset.univ.prod (fun μ : S_mon => (φ t (Pi.single μ 1)).den)
  have hD_pos : ∀ t : Fin m, 0 < D_den t := fun t =>
    Finset.prod_pos (fun μ _ => (φ t (Pi.single μ 1)).den_pos)
  let α : Fin m → S_mon → ℤ := fun t μ =>
    (φ t (Pi.single μ 1)).num * ((D_den t / (φ t (Pi.single μ 1)).den : ℕ) : ℤ)
  have hα_cast : ∀ (t : Fin m) (μ : S_mon),
      (α t μ : ℚ) = (D_den t : ℚ) * φ t (Pi.single μ 1) := by
    intro t μ
    set q : ℚ := φ t (Pi.single μ 1)
    have hdvd : q.den ∣ D_den t := Finset.dvd_prod_of_mem _ (Finset.mem_univ μ)
    have hmul : q * (q.den : ℚ) = (q.num : ℚ) := Rat.mul_den_eq_num q
    have hdiv_cast : ((D_den t / q.den : ℕ) : ℚ) * (q.den : ℚ) = (D_den t : ℚ) := by
      exact_mod_cast Nat.div_mul_cancel hdvd
    change ((q.num * ((D_den t / q.den : ℕ) : ℤ) : ℤ) : ℚ) = (D_den t : ℚ) * q
    push_cast
    calc (q.num : ℚ) * ((D_den t / q.den : ℕ) : ℚ)
        = (q * (q.den : ℚ)) * ((D_den t / q.den : ℕ) : ℚ) := by rw [hmul]
      _ = (((D_den t / q.den : ℕ) : ℚ) * (q.den : ℚ)) * q := by ring
      _ = (D_den t : ℚ) * q := by rw [hdiv_cast]
  let coordProj : Fin m → MvPolynomial (MatInvVar n) ℤ →ₗ[ℤ] ℤ := fun t =>
    { toFun := fun F => Finset.univ.sum (fun μ : S_mon => α t μ * F.coeff μ.1)
      map_add' := fun F₁ F₂ => by
        have hadd : ∀ μ : S_mon, (F₁ + F₂).coeff μ.1 = F₁.coeff μ.1 + F₂.coeff μ.1 := fun μ => by
          rw [AddMonoidAlgebra.coeff_add]; rfl
        simp only [hadd, mul_add, Finset.sum_add_distrib]
      map_smul' := fun a F => by
        simp only [MvPolynomial.coeff_smul, smul_eq_mul, RingHom.id_apply, Finset.mul_sum]
        refine Finset.sum_congr rfl fun μ _ => by ring }
  have hcoordProj_cast : ∀ (t : Fin m) (F : MvPolynomial (MatInvVar n) ℤ),
      (coordProj t F : ℚ) = (D_den t : ℚ) * φ t (fun μ : S_mon => (F.coeff μ.1 : ℚ)) := by
    intro t F
    have hc_decomp : (fun μ : S_mon => (F.coeff μ.1 : ℚ)) =
        Finset.univ.sum (fun μ : S_mon => (F.coeff μ.1 : ℚ) • Pi.single μ (1 : ℚ)) := by
      ext ν
      simp [Finset.sum_apply, Pi.single_apply]
    conv_rhs => rw [hc_decomp, map_sum]
    simp only [coordProj, LinearMap.coe_mk, AddHom.coe_mk, map_smul, smul_eq_mul]
    push_cast
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun μ _ => ?_
    rw [hα_cast t μ]; ring
  have hcoordProj_vanish : ∀ (t : Fin m) (F : MvPolynomial (MatInvVar n) ℤ),
      F ∈ IntegralMatrixRelations M_complex D_Br → coordProj t F = 0 := by
    intro t F hF
    have hcE : (fun μ : S_mon => (F.coeff μ.1 : ℚ)) ∈ E_Q := by
      intro g hg
      rw [hrecon F hF.1]
      exact hF.2 g hg
    have hφ0 : φ t (fun μ : S_mon => (F.coeff μ.1 : ℚ)) = 0 := by
      have hmk0 : E_Q.mkQ (fun μ : S_mon => (F.coeff μ.1 : ℚ)) = 0 :=
        (Submodule.Quotient.mk_eq_zero E_Q).mpr hcE
      change (bQ.repr (E_Q.mkQ (fun μ : S_mon => (F.coeff μ.1 : ℚ)))) t = 0
      rw [hmk0, map_zero, Finsupp.zero_apply]
    have hq0 : (coordProj t F : ℚ) = 0 := by
      rw [hcoordProj_cast t F, hφ0, mul_zero]
    exact Int.cast_eq_zero.mp hq0
  -- Step 4: Rows `rowVec (i, t) j := (coordProj t (actPoly i j) : ℚ)` span `Fin r → ℚ`
  let rowVec : (Fin r × Fin m) → (Fin r → ℚ) := fun p j =>
    (coordProj p.2 (actPoly p.1 j) : ℚ)
  have hcol_inj : ∀ w : Fin r → ℚ,
      (∀ p : Fin r × Fin m, Finset.univ.sum (fun j : Fin r => rowVec p j * w j) = 0) →
      w = 0 := by
    intro w hw
    have hlinE : ∀ i : Fin r,
        (Finset.univ.sum (fun j : Fin r => w j • (fun μ : S_mon => ((actPoly i j).coeff μ.1 : ℚ)))) ∈ E_Q := by
      intro i
      rw [← Submodule.Quotient.mk_eq_zero E_Q]
      apply bQ.repr.injective
      rw [map_zero]
      ext t
      rw [Finsupp.zero_apply]
      have hDt_ne : (D_den t : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (hD_pos t).ne'
      have hsum0 := hw (i, t)
      have h1 : (D_den t : ℚ) *
          φ t (Finset.univ.sum (fun j : Fin r => w j • (fun μ : S_mon => ((actPoly i j).coeff μ.1 : ℚ)))) = 0 := by
        rw [map_sum, Finset.mul_sum]
        convert hsum0 using 2 with j _
        dsimp only [rowVec]
        rw [map_smul, smul_eq_mul, hcoordProj_cast t (actPoly i j)]
        ring
      exact (mul_eq_zero.mp h1).resolve_left hDt_ne
    have hM0 : ∀ g ∈ M_complex, ∀ i : Fin r,
        Finset.univ.sum (fun j : Fin r =>
          evalGL (MvPolynomial.map (Int.castRingHom ℂ) (actPoly i j)) g * (w j : ℂ)) = 0 := by
      intro g hg i
      have h1 := hlinE i g hg
      rw [map_sum, map_sum] at h1
      simp only [evalGL, evalMatInv, map_sum] at h1 ⊢
      convert h1 using 2 with j _
      rw [map_smul, MvPolynomial.smul_eq_C_mul, map_mul, MvPolynomial.map_C, map_mul,
        MvPolynomial.eval_C]
      have hr := hrecon (actPoly i j) (hactPoly_deg i j)
      rw [hr, mul_comm]
      rfl
    have hwC : (fun j : Fin r => (w j : ℂ)) = 0 := hNo_M_inv (fun j => (w j : ℂ)) hM0
    funext j
    exact Rat.cast_eq_zero.mp (congrFun hwC j)
  have hspan_top : Submodule.span ℚ (Set.range rowVec) = ⊤ := by
    by_contra hne
    let R := Submodule.span ℚ (Set.range rowVec)
    have hfin_lt : Module.finrank ℚ R < Module.finrank ℚ (Fin r → ℚ) :=
      Submodule.finrank_lt hne
    let ev : (Fin r → ℚ) →ₗ[ℚ] (R →ₗ[ℚ] ℚ) :=
      { toFun := fun u =>
          { toFun := fun v => Finset.univ.sum (fun j : Fin r => v.1 j * u j)
            map_add' := fun v₁ v₂ => by simp [add_mul, Finset.sum_add_distrib]
            map_smul' := fun a v => by
              simp only [SetLike.val_smul, Pi.smul_apply, smul_eq_mul, RingHom.id_apply,
                Finset.mul_sum]
              refine Finset.sum_congr rfl fun j _ => by ring }
        map_add' := fun u₁ u₂ => by
          ext v; simp [mul_add, Finset.sum_add_distrib]
        map_smul' := fun a u => by
          ext v
          simp only [LinearMap.coe_mk, AddHom.coe_mk, Pi.smul_apply, smul_eq_mul,
            LinearMap.smul_apply, RingHom.id_apply, Finset.mul_sum]
          refine Finset.sum_congr rfl fun j _ => by ring }
    have hev_inj : Function.Injective ev := by
      rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
      intro u hu
      apply hcol_inj u
      intro p
      have hp : rowVec p ∈ R := Submodule.subset_span ⟨p, rfl⟩
      have h0 := LinearMap.congr_fun (LinearMap.mem_ker.mp hu) ⟨rowVec p, hp⟩
      exact h0
    have hle := LinearMap.finrank_le_finrank_of_injective hev_inj
    rw [Subspace.dual_finrank_eq] at hle
    omega
  -- Step 5: Extract `r` linearly independent rows ⇒ `r × r` submatrix with `det ≠ 0`
  obtain ⟨s, hs_sub, hs_span, hs_li⟩ := exists_linearIndependent ℚ (Set.range rowVec)
  have hs_top : Submodule.span ℚ (Set.range (Subtype.val : s → Fin r → ℚ)) = ⊤ := by
    rw [Subtype.range_coe_subtype, Set.ofPred_mem_eq, hs_span, hspan_top]
  let bR : Module.Basis s ℚ (Fin r → ℚ) := Module.Basis.mk hs_li (le_of_eq hs_top.symm)
  have : Finite s := (Set.finite_range rowVec).subset hs_sub
  have : Fintype s := Fintype.ofFinite s
  have hcard : Fintype.card s = r := by
    have h1 := Module.finrank_eq_card_basis bR
    rw [Module.finrank_fin_fun] at h1
    exact h1.symm
  let e : Fin r ≃ s := (Fintype.equivFinOfCardEq hcard).symm
  choose pick hpick using fun k : Fin r => hs_sub (e k).2
  refine ⟨fun k => coordProj (pick k).2, fun k => (pick k).1,
    fun k F hF => hcoordProj_vanish (pick k).2 F hF, ?_⟩
  have hrows_li : LinearIndependent ℚ (fun k : Fin r => fun j : Fin r =>
      (coordProj (pick k).2 (actPoly (pick k).1 j) : ℚ)) := by
    have heq : (fun k : Fin r => fun j : Fin r =>
        (coordProj (pick k).2 (actPoly (pick k).1 j) : ℚ)) = fun k => (e k).1 := by
      funext k
      exact hpick k
    rw [heq]
    exact hs_li.comp e e.injective
  let MZ : Matrix (Fin r) (Fin r) ℤ := fun k j => coordProj (pick k).2 (actPoly (pick k).1 j)
  have hdetQ : (MZ.map (Int.castRingHom ℚ)).det ≠ 0 :=
    (Matrix.isUnit_iff_isUnit_det _ |>.mp (Matrix.linearIndependent_row_iff_isUnit.mp hrows_li)).ne_zero
  intro hdetZ
  apply hdetQ
  have hmap : (MZ.map (Int.castRingHom ℚ)).det = (Int.castRingHom ℚ) MZ.det :=
    (RingHom.map_det (Int.castRingHom ℚ) MZ).symm
  rw [hmap, hdetZ, map_zero]

/-- **Positive-rank consistency witness for `exists_evalPt_of_no_M_inv` (`n = 1, r = 1`):**
On `M_complex = Set.univ ⊆ GL_1(ℂ)` with `actPoly 0 0 = X (Sum.inl (0, 0)) - 1` (the
invariant-vector equation `(g - 1) w = 0` for the standard `1`-dimensional representation `g ↦ g`,
with `W^M = 0`; tests the linear-algebraic evaluation lemma only), verifies directly that
`exists_evalPt_of_no_M_inv` produces a nontrivial `ℤ`-linear coefficient functional with `det ≠ 0`. -/
theorem exists_evalPt_positive_rank_witness :
    let actPoly : Fin 1 → Fin 1 → MvPolynomial (MatInvVar 1) ℤ :=
      fun _ _ => MvPolynomial.X (Sum.inl (0, 0)) - 1
    ∃ (evalPt : Fin 1 → MvPolynomial (MatInvVar 1) ℤ →ₗ[ℤ] ℤ)
      (rowIdx : Fin 1 → Fin 1),
      (∀ (k : Fin 1) (F : MvPolynomial (MatInvVar 1) ℤ),
        F ∈ IntegralMatrixRelations (Set.univ : Set (Matrix.GeneralLinearGroup (Fin 1) ℂ)) 1 →
        evalPt k F = 0) ∧
      Matrix.det (fun k j : Fin 1 => evalPt k (actPoly (rowIdx k) j)) ≠ 0 := by
  intro actPoly
  refine exists_evalPt_of_no_M_inv (D_Br := 1) Set.univ actPoly ?_ ?_
  · intro _ _
    dsimp only [actPoly]
    have hX : (MvPolynomial.X (Sum.inl (0, 0) : MatInvVar 1) : MvPolynomial (MatInvVar 1) ℤ).totalDegree ≤ 1 :=
      (MvPolynomial.totalDegree_X _).le
    have h1 : (-1 : MvPolynomial (MatInvVar 1) ℤ).totalDegree ≤ 1 := by
      have : (-1 : MvPolynomial (MatInvVar 1) ℤ) = MvPolynomial.C (-1 : ℤ) := by simp
      rw [this, MvPolynomial.totalDegree_C]; exact Nat.zero_le 1
    rw [sub_eq_add_neg]
    exact (MvPolynomial.totalDegree_add _ _).trans (max_le hX h1)
  · intro w hw
    let g2 : Matrix.GeneralLinearGroup (Fin 1) ℂ :=
      { val := Matrix.scalar (Fin 1) (2 : ℂ)
        inv := Matrix.scalar (Fin 1) ((2 : ℂ)⁻¹)
        val_inv := by rw [← map_mul, mul_inv_cancel₀ (by norm_num), map_one]
        inv_val := by rw [← map_mul, inv_mul_cancel₀ (by norm_num), map_one] }
    have h0 := hw g2 (Set.mem_univ g2) 0
    simp only [Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton, actPoly,
      map_sub, MvPolynomial.map_X, map_one, evalGL, evalMatInv, MvPolynomial.eval_X, g2,
      Matrix.scalar_apply, Matrix.diagonal_apply_eq] at h0
    have h21 : (2 : ℂ) - 1 = 1 := by norm_num
    rw [h21, one_mul] at h0
    funext j
    fin_cases j
    exact h0

/-! ### Part 7: Theorem 1.2(1) Kummer Mittag-Leffler Exactness & Rational Tate-Module Vanishing (`v1` lines 2608--2624) -/

/-- **Kummer Level-`a` Torsion Finiteness (`v1` lines 2612--2615):**
For every prime `ℓ` and exponent `a ≥ 1`, finiteness of `H^2_{ét}(X_{\bar K}, μ_{ℓ^a})` and
surjectivity of the Kummer map `H^2 → B[ℓ^a]` directly imply finiteness of `{ b : B // (ℓ ^ a) • b = 0 }`. -/
theorem finite_torsion_of_kummer_system
    {BrGeom : Type*} [AddCommGroup BrGeom]
    {ℓ a : ℕ} (ha : 1 ≤ a)
    {H2 : Type*} [AddCommGroup H2] [Finite H2]
    (π : H2 →+ nsmulTorsionSubgroup (B := BrGeom) (ℓ ^ a))
    (hπ_surj : Function.Surjective π) :
    Finite { b : BrGeom // (ℓ ^ a) • b = 0 } := by
  have _ := ha
  exact Finite.of_surjective π hπ_surj

/-- **Kummer Mittag-Leffler Lift, Comparison Projection, and `hNo_tate_inv` from `hNo_M_inv` (`v1` lines 2612--2624):**
Given the level-`k + 1` Kummer short exact sequence `0 → NS_mod k → H2_mod k → BrGeom[ℓ^(k+1)] → 0`
with surjective left transition `redNS : NS_mod (k+1) ↠ NS_mod k`, `GalK'`-equivariant `π_kum` and
`redH2`, pre-invariance comparison map `T : lim H2_mod → ℂ^transcRank`, complex Galois action `ρ_C`
compatible with `actPoly`, Zariski density of `ρ_C(GalK')` in `M_complex`, and the existing
characteristic-0 Mumford--Tate invariant vanishing `hNo_M_inv` (`W^M = 0`), proves that `BrGeom`
has no nonzero compatible `ℓ`-divisible `GalK'`-invariant sequence `c : ℕ → BrGeom`. -/
theorem no_tate_inv_of_kummer_system
    {n transcRank : ℕ}
    {M_complex : Set (Matrix.GeneralLinearGroup (Fin n) ℂ)}
    {actPoly : Fin transcRank → Fin transcRank → MvPolynomial (MatInvVar n) ℤ}
    {BrGeom GalK' : Type*} [AddCommGroup BrGeom] [Group GalK'] [DistribMulAction GalK' BrGeom]
    {ℓ : ℕ} (hℓ : Nat.Prime ℓ)
    (NS_mod H2_mod : ℕ → Type*)
    [instNS : ∀ k, AddCommGroup (NS_mod k)]
    [instH2 : ∀ k, AddCommGroup (H2_mod k)]
    [actH2 : ∀ k, DistribMulAction GalK' (H2_mod k)]
    (i_kum : ∀ k, NS_mod k →+ H2_mod k)
    (π_kum : ∀ k, H2_mod k →+ nsmulTorsionSubgroup (B := BrGeom) (ℓ ^ (k + 1)))
    (redNS : ∀ k, NS_mod (k + 1) →+ NS_mod k)
    (redH2 : ∀ k, H2_mod (k + 1) →+ H2_mod k)
    (ρ_C : GalK' → Matrix.GeneralLinearGroup (Fin n) ℂ)
    (T : (∀ k, H2_mod k) → (Fin transcRank → ℂ))
    (c_denom : ℂ)
    (hi_inj : ∀ k, Function.Injective (i_kum k))
    (hπ_surj : ∀ k, Function.Surjective (π_kum k))
    (hexact : ∀ k x, π_kum k x = 0 ↔ ∃ y : NS_mod k, i_kum k y = x)
    (hredNS_surj : ∀ k, Function.Surjective (redNS k))
    (hcomm_i : ∀ k y, redH2 k (i_kum (k + 1) y) = i_kum k (redNS k y))
    (hcomm_π : ∀ k x, (π_kum k (redH2 k x) : BrGeom) = ℓ • (π_kum (k + 1) x : BrGeom))
    (hequiv_π : ∀ k (g : GalK') (x : H2_mod k), (π_kum k (g • x) : BrGeom) = g • (π_kum k x : BrGeom))
    (hequiv_redH2 : ∀ k (g : GalK') (x : H2_mod (k + 1)), redH2 k (g • x) = g • redH2 k x)
    (hT_vanish_NS : ∀ (y : ∀ k, NS_mod k), (∀ k, redNS k (y (k + 1)) = y k) →
      T (fun k => i_kum k (y k)) = 0)
    (hT_ker_tors : ∀ (h : ∀ k, H2_mod k), (∀ k, redH2 k (h (k + 1)) = h k) →
      T h = 0 →
      ∃ (m : ℕ) (z : ∀ k, NS_mod k),
        0 < m ∧
        (∀ k, redNS k (z (k + 1)) = z k) ∧
        ∀ k, i_kum k (z k) = m • h k)
    (hT_act_compat : ∀ (h : ∀ k, H2_mod k), (∀ k, redH2 k (h (k + 1)) = h k) →
      ∀ (g : GalK') (i : Fin transcRank),
        Finset.univ.sum (fun j : Fin transcRank =>
          evalGL (MvPolynomial.map (Int.castRingHom ℂ) (actPoly i j)) (ρ_C g) * T h j) =
        c_denom * T (fun k => g • h k - h k) i)
    (hρ_dense : ∀ (w : Fin transcRank → ℂ) (i : Fin transcRank),
      (∀ g : GalK',
        Finset.univ.sum (fun j : Fin transcRank =>
          evalGL (MvPolynomial.map (Int.castRingHom ℂ) (actPoly i j)) (ρ_C g) * w j) = 0) →
      ∀ g ∈ M_complex,
        Finset.univ.sum (fun j : Fin transcRank =>
          evalGL (MvPolynomial.map (Int.castRingHom ℂ) (actPoly i j)) g * w j) = 0)
    (hNo_M_inv :
      ∀ w : Fin transcRank → ℂ,
        (∀ g ∈ M_complex, ∀ i : Fin transcRank,
          Finset.univ.sum (fun j : Fin transcRank =>
            evalGL (MvPolynomial.map (Int.castRingHom ℂ) (actPoly i j)) g * w j) = 0) →
        w = 0) :
    ¬ ∃ c : ℕ → BrGeom,
      c 1 ≠ 0 ∧
      (∀ j : ℕ, 1 ≤ j → (ℓ ^ j) • c j = 0) ∧
      (∀ j : ℕ, 1 ≤ j → ∀ g : GalK', g • c j = c j) ∧
      (∀ j : ℕ, 1 ≤ j → ℓ • c (j + 1) = c j) := by
  rintro ⟨c, hc1, htor, hinv, hstep⟩
  -- Step 1: Mittag-Leffler inductive lift of `(c (k + 1))` to a compatible sequence `h ∈ lim H2_mod`.
  have hstep_lift : ∀ (k : ℕ) (prev : { x : H2_mod k // (π_kum k x : BrGeom) = c (k + 1) }),
      ∃ x : H2_mod (k + 1), (π_kum (k + 1) x : BrGeom) = c (k + 2) ∧ redH2 k x = prev.1 := by
    intro k prev
    obtain ⟨x, hx_eq⟩ := hπ_surj (k + 1) ⟨c (k + 2), htor (k + 2) (by omega)⟩
    have hx_proj : (π_kum (k + 1) x : BrGeom) = c (k + 2) := congrArg Subtype.val hx_eq
    have hdiff_zero : π_kum k (redH2 k x - prev.1) = 0 := by
      apply Subtype.ext
      change (π_kum k (redH2 k x - prev.1) : BrGeom) = 0
      rw [map_sub]
      change (π_kum k (redH2 k x) : BrGeom) - (π_kum k prev.1 : BrGeom) = 0
      rw [hcomm_π k x, hx_proj, prev.2, hstep (k + 1) (by omega), sub_self]
    obtain ⟨yk, hyk_eq⟩ := (hexact k (redH2 k x - prev.1)).mp hdiff_zero
    obtain ⟨yk1, hyk1_eq⟩ := hredNS_surj k yk
    refine ⟨x - i_kum (k + 1) yk1, ?_, ?_⟩
    · rw [map_sub]
      have hi0 : π_kum (k + 1) (i_kum (k + 1) yk1) = 0 := (hexact (k + 1) _).mpr ⟨yk1, rfl⟩
      change (π_kum (k + 1) x : BrGeom) - (π_kum (k + 1) (i_kum (k + 1) yk1) : BrGeom) = c (k + 2)
      rw [hi0]
      change (π_kum (k + 1) x : BrGeom) - 0 = c (k + 2)
      rw [sub_zero]
      exact hx_proj
    · rw [map_sub, hcomm_i k yk1, hyk1_eq, hyk_eq, sub_sub_cancel]
  let liftRec : ∀ k : ℕ, { x : H2_mod k // (π_kum k x : BrGeom) = c (k + 1) } :=
    Nat.rec
      (let h0 := hπ_surj 0 ⟨c 1, htor 1 le_rfl⟩
       ⟨Classical.choose h0, congrArg Subtype.val (Classical.choose_spec h0)⟩)
      (fun k prev =>
        ⟨Classical.choose (hstep_lift k prev), (Classical.choose_spec (hstep_lift k prev)).1⟩)
  let h : ∀ k, H2_mod k := fun k => (liftRec k).1
  have hh_proj : ∀ k, (π_kum k (h k) : BrGeom) = c (k + 1) := fun k => (liftRec k).2
  have hh_compat : ∀ k, redH2 k (h (k + 1)) = h k := fun k =>
    (Classical.choose_spec (hstep_lift k (liftRec k))).2
  -- Step 2: Galois coboundary `g • h k - h k` lifts uniquely and compatibly to `lim NS_mod`,
  -- hence `T (g • h - h) = 0`, transferring through `ρ_C` and `hρ_dense` to `hNo_M_inv` (`W^M = 0`)!
  have hTh_zero : T h = 0 := by
    apply hNo_M_inv (T h)
    intro g hg i
    refine hρ_dense (T h) i (fun g' => ?_) g hg
    have hex_k : ∀ k, ∃ yk : NS_mod k, i_kum k yk = g' • h k - h k := by
      intro k
      apply (hexact k (g' • h k - h k)).mp
      apply Subtype.ext
      change (π_kum k (g' • h k - h k) : BrGeom) = 0
      rw [map_sub]
      change (π_kum k (g' • h k) : BrGeom) - (π_kum k (h k) : BrGeom) = 0
      rw [hequiv_π k g' (h k), hh_proj k, hinv (k + 1) (by omega) g', sub_self]
    let y : ∀ k, NS_mod k := fun k => Classical.choose (hex_k k)
    have hy_eq : ∀ k, i_kum k (y k) = g' • h k - h k := fun k => Classical.choose_spec (hex_k k)
    have hy_compat : ∀ k, redNS k (y (k + 1)) = y k := fun k => hi_inj k (by
      rw [← hcomm_i k (y (k + 1)), hy_eq (k + 1), map_sub, hequiv_redH2 k g' (h (k + 1)),
        hh_compat k, ← hy_eq k])
    have hT_cob : T (fun k => g' • h k - h k) = 0 := by
      have hfun : (fun k => g' • h k - h k) = (fun k => i_kum k (y k)) :=
        funext fun k => (hy_eq k).symm
      rw [hfun]
      exact hT_vanish_NS y hy_compat
    rw [hT_act_compat h hh_compat g' i, hT_cob, Pi.zero_apply, mul_zero]
  -- Step 3: Kernel-up-to-torsion of `T` + prime-power Bézout contradiction!
  obtain ⟨m, z, hm_pos, _, hz_eq⟩ := hT_ker_tors h hh_compat hTh_zero
  have hpow_step : ∀ k : ℕ, (ℓ ^ k) • c (k + 1) = c 1 := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      rw [pow_succ, mul_nsmul', hstep (k + 1) (by omega), ih]
  let e : ℕ := m.factorization ℓ
  let u : ℕ := m / (ℓ ^ e)
  have hm_eq : ℓ ^ e * u = m := Nat.mul_div_cancel' (Nat.ordProj_dvd m ℓ)
  have hnot_dvd : ¬ ℓ ∣ u := Nat.not_dvd_ordCompl hℓ hm_pos.ne'
  have hcop : Nat.Coprime ℓ u := hℓ.coprime_iff_not_dvd.mpr hnot_dvd
  have hu_kill : u • c 1 = 0 := by
    have hpi_z : π_kum e (i_kum e (z e)) = 0 := (hexact e _).mpr ⟨z e, rfl⟩
    rw [hz_eq e, map_nsmul] at hpi_z
    have hval : (m • π_kum e (h e) : nsmulTorsionSubgroup (B := BrGeom) (ℓ ^ (e + 1))).val = 0 :=
      congrArg Subtype.val hpi_z
    change m • (π_kum e (h e) : BrGeom) = 0 at hval
    rw [hh_proj e, ← hm_eq, mul_comm (ℓ ^ e) u, mul_nsmul', hpow_step e] at hval
    exact hval
  have hℓ_kill : ℓ • c 1 = 0 := by simpa [pow_one] using htor 1 le_rfl
  have hbez : (1 : ℤ) = (ℓ : ℤ) * Nat.gcdA ℓ u + (u : ℤ) * Nat.gcdB ℓ u := by
    have h1 := Nat.gcd_eq_gcd_ab ℓ u
    rw [hcop.gcd_eq_one] at h1
    simpa using h1
  have hc1_zero : c 1 = 0 := by
    calc c 1 = (1 : ℤ) • c 1 := (one_zsmul (c 1)).symm
      _ = ((ℓ : ℤ) * Nat.gcdA ℓ u + (u : ℤ) * Nat.gcdB ℓ u) • c 1 := by rw [← hbez]
      _ = ((ℓ : ℤ) * Nat.gcdA ℓ u) • c 1 + ((u : ℤ) * Nat.gcdB ℓ u) • c 1 := add_zsmul _ _ _
      _ = Nat.gcdA ℓ u • ((ℓ : ℤ) • c 1) + Nat.gcdB ℓ u • ((u : ℤ) • c 1) := by
          rw [mul_comm (ℓ : ℤ), mul_comm (u : ℤ), mul_zsmul, mul_zsmul]
      _ = Nat.gcdA ℓ u • (ℓ • c 1) + Nat.gcdB ℓ u • (u • c 1) := by
          rw [natCast_zsmul, natCast_zsmul]
      _ = 0 := by rw [hℓ_kill, hu_kill, smul_zero, smul_zero, add_zero]
  exact hc1 hc1_zero

end IntegralMTBrauer
