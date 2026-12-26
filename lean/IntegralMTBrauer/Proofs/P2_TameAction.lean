-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import IntegralMTBrauer.Defs.GroupTheory

import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
import Mathlib.LinearAlgebra.Eigenspace.Basic
import Mathlib.LinearAlgebra.Eigenspace.Triangularizable
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.LinearAlgebra.DirectSum.Basis
import Mathlib.GroupTheory.QuotientGroup.Finite
import Mathlib.GroupTheory.Subgroup.Center
import Mathlib.GroupTheory.Subgroup.Centralizer
import Mathlib.GroupTheory.Perm.Fin
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic

namespace IntegralMTBrauer

section TameActionHelpers

/-! ### Part 1: Maschke's complement and simultaneous eigenvectors over an algebraically closed field -/

/-- Direct Maschke complement for a finite group `G` acting on a `K`-vector space
when `(|G| : K) ≠ 0`. -/
private lemma exists_invariant_compl
    {K V G : Type*} [Field K] [AddCommGroup V] [Module K V] [Group G] [Fintype G]
    (hG : (Fintype.card G : K) ≠ 0)
    (ρ : G →* (V ≃ₗ[K] V))
    (W : Submodule K V) (hW : ∀ g : G, ∀ v ∈ W, ρ g v ∈ W) :
    ∃ W' : Submodule K V, IsCompl W W' ∧ ∀ g : G, ∀ v ∈ W', ρ g v ∈ W' := by
  classical
  obtain ⟨W₀, hW₀⟩ := Submodule.exists_isCompl W
  let π₀ : V →ₗ[K] V := W.subtype.comp (W.projectionOnto W₀ hW₀)
  have hπ₀_mem : ∀ v, π₀ v ∈ W := fun v => by simp [π₀]
  have hπ₀_fix : ∀ v ∈ W, π₀ v = v := fun v hv => by
    change ((W.projectionOnto W₀ hW₀) v : V) = v
    exact congrArg Subtype.val (Submodule.projectionOnto_apply_left hW₀ ⟨v, hv⟩)
  let π : V →ₗ[K] V :=
    (Fintype.card G : K)⁻¹ •
      ∑ g : G, (ρ g).toLinearMap.comp (π₀.comp (ρ g⁻¹).toLinearMap)
  have hπ_mem : ∀ v, π v ∈ W := fun v => by
    dsimp [π]
    rw [LinearMap.sum_apply]
    refine W.smul_mem _ (W.sum_mem fun g _ => ?_)
    exact hW g _ (hπ₀_mem _)
  have hπ_fix : ∀ v ∈ W, π v = v := fun v hv => by
    dsimp [π]
    rw [LinearMap.sum_apply]
    have hsum : ∑ g : G, ((ρ g).toLinearMap.comp (π₀.comp (ρ g⁻¹).toLinearMap)) v =
        (Fintype.card G : K) • v := by
      have hterm : ∀ g : G, ((ρ g).toLinearMap.comp (π₀.comp (ρ g⁻¹).toLinearMap)) v = v := fun g => by
        simp only [LinearMap.comp_apply, LinearEquiv.coe_coe]
        rw [hπ₀_fix _ (hW g⁻¹ v hv)]
        have : ρ g (ρ g⁻¹ v) = (ρ g * ρ g⁻¹) v := rfl
        rw [this, ← map_mul, mul_inv_cancel, map_one]
        rfl
      calc ∑ g : G, ((ρ g).toLinearMap.comp (π₀.comp (ρ g⁻¹).toLinearMap)) v
          = ∑ _g : G, v := Finset.sum_congr rfl fun g _ => hterm g
        _ = Fintype.card G • v := by rw [Finset.sum_const, Finset.card_univ]
        _ = (Fintype.card G : K) • v := by rw [Nat.cast_smul_eq_nsmul]
    rw [hsum, inv_smul_smul₀ hG]
  have hπ_comm : ∀ h : G, ∀ v : V, π (ρ h v) = ρ h (π v) := fun h v => by
    dsimp [π]
    simp only [LinearMap.sum_apply, LinearMap.comp_apply, LinearEquiv.coe_coe, map_smul, map_sum]
    congr 1
    refine Fintype.sum_equiv (Equiv.mulLeft h⁻¹) _ _ fun g => ?_
    change ρ g (π₀ (ρ g⁻¹ (ρ h v))) = ρ h (ρ (h⁻¹ * g) (π₀ (ρ (h⁻¹ * g)⁻¹ v)))
    have h1 : ρ g⁻¹ (ρ h v) = ρ (h⁻¹ * g)⁻¹ v := by
      change (ρ g⁻¹ * ρ h) v = ρ (h⁻¹ * g)⁻¹ v
      rw [← map_mul]
      congr 2
      group
    have h2 : ρ h (ρ (h⁻¹ * g) (π₀ (ρ (h⁻¹ * g)⁻¹ v))) = ρ g (π₀ (ρ (h⁻¹ * g)⁻¹ v)) := by
      change (ρ h * ρ (h⁻¹ * g)) _ = _
      rw [← map_mul]
      congr 2
      group
    rw [h1, h2]
  refine ⟨LinearMap.ker π, ?_, ?_⟩
  · constructor
    · rw [disjoint_iff]
      ext v
      simp only [Submodule.mem_inf, LinearMap.mem_ker, Submodule.mem_bot]
      constructor
      · rintro ⟨hvW, hvker⟩
        rw [← hπ_fix v hvW, hvker]
      · rintro rfl
        exact ⟨W.zero_mem, map_zero π⟩
    · rw [codisjoint_iff, eq_top_iff]
      intro v _
      have hv : v = π v + (v - π v) := by abel
      rw [hv]
      refine Submodule.add_mem_sup (hπ_mem v) ?_
      rw [LinearMap.mem_ker, map_sub, hπ_fix _ (hπ_mem v), sub_self]
  · intro g v hv
    rw [LinearMap.mem_ker] at hv ⊢
    rw [hπ_comm, hv, map_zero]

/-- A finite abelian group acting on a nonzero finite-dimensional vector space over an algebraically
closed field admits a simultaneous eigenvector and character. -/
private lemma exists_common_eigenvector_of_abelian
    {K V A : Type*} [Field K] [IsAlgClosed K] [AddCommGroup V] [Module K V] [Module.Finite K V]
    [CommGroup A] [Fintype A]
    (hV : Nontrivial V)
    (ρ : A →* (V ≃ₗ[K] V)) :
    ∃ (χ : A →* Kˣ) (v : V), v ≠ 0 ∧ ∀ a : A, ρ a v = (χ a : K) • v := by
  classical
  have haux : ∀ s : Finset A, ∀ W : Submodule K V, W ≠ ⊥ →
      (∀ a : A, ∀ v ∈ W, ρ a v ∈ W) →
      ∃ W' : Submodule K V, W' ≤ W ∧ W' ≠ ⊥ ∧ (∀ a : A, ∀ v ∈ W', ρ a v ∈ W') ∧
        ∀ a ∈ s, ∃ c : K, ∀ v ∈ W', ρ a v = c • v := by
    intro s
    induction s using Finset.induction_on with
    | empty =>
      intro W hWne hWinv
      exact ⟨W, le_rfl, hWne, hWinv, by simp⟩
    | @insert a s ha ih =>
      intro W hWne hWinv
      obtain ⟨W₁, hW₁le, hW₁ne, hW₁inv, hW₁scal⟩ := ih W hWne hWinv
      have : Nontrivial W₁ := Submodule.nontrivial_iff_ne_bot.mpr hW₁ne
      let f : Module.End K W₁ :=
        { toFun := fun x => ⟨ρ a x.1, hW₁inv a x.1 x.2⟩
          map_add' := fun x y => by ext; simp
          map_smul' := fun c x => by ext; simp }
      obtain ⟨μ, hμ⟩ := Module.End.exists_eigenvalue f
      let W₂ : Submodule K V := (f.eigenspace μ).map W₁.subtype
      have hW₂le : W₂ ≤ W₁ := by
        intro v hv
        rcases hv with ⟨x, _, rfl⟩
        exact x.2
      have hW₂ne : W₂ ≠ ⊥ := by
        intro hbot
        apply hμ
        rw [Submodule.eq_bot_iff]
        intro x hx
        have : (W₁.subtype x : V) ∈ W₂ := ⟨x, hx, rfl⟩
        rw [hbot, Submodule.mem_bot] at this
        exact Subtype.ext this
      have hW₂eig : ∀ v ∈ W₂, ρ a v = μ • v := by
        rintro v ⟨x, hx, rfl⟩
        have hx' : f x = μ • x := Module.End.mem_eigenspace_iff.mp hx
        exact congrArg Subtype.val hx'
      have hW₂inv : ∀ b : A, ∀ v ∈ W₂, ρ b v ∈ W₂ := by
        intro b v hv
        have hv₁ : v ∈ W₁ := hW₂le hv
        refine ⟨⟨ρ b v, hW₁inv b v hv₁⟩, ?_, rfl⟩
        rw [SetLike.mem_coe, Module.End.mem_eigenspace_iff]
        ext
        show ρ a (ρ b v) = μ • ρ b v
        have hcomm : ρ a (ρ b v) = ρ b (ρ a v) := by
          change (ρ a * ρ b) v = (ρ b * ρ a) v
          rw [← map_mul, ← map_mul, mul_comm]
        rw [hcomm, hW₂eig v hv, map_smul]
      refine ⟨W₂, hW₂le.trans hW₁le, hW₂ne, hW₂inv, ?_⟩
      intro b hb
      rcases Finset.mem_insert.mp hb with rfl | hbs
      · exact ⟨μ, hW₂eig⟩
      · obtain ⟨c, hc⟩ := hW₁scal b hbs
        exact ⟨c, fun v hv => hc v (hW₂le hv)⟩
  obtain ⟨W', _, hW'ne, _, hscal⟩ := haux Finset.univ ⊤ (by
    rw [ne_eq, Submodule.eq_bot_iff]
    intro h
    obtain ⟨v, hv⟩ := exists_ne (0 : V)
    exact hv (h v trivial)) (fun _ _ _ => trivial)
  have hne : ∃ v ∈ W', v ≠ 0 := by
    by_contra h
    push Not at h
    exact hW'ne ((Submodule.eq_bot_iff W').mpr h)
  obtain ⟨v, hvW, hv0⟩ := hne
  choose χ₀ hχ₀ using fun a => hscal a (Finset.mem_univ a)
  have hv_act : ∀ a : A, ρ a v = χ₀ a • v := fun a => hχ₀ a v hvW
  have hχ₀_one : χ₀ 1 = 1 := by
    have h1 : χ₀ 1 • v = (1 : K) • v := by
      rw [← hv_act 1, map_one, one_smul]
      rfl
    exact smul_left_injective K hv0 h1
  have hχ₀_mul : ∀ a b : A, χ₀ (a * b) = χ₀ a * χ₀ b := fun a b => by
    have h1 : χ₀ (a * b) • v = (χ₀ a * χ₀ b) • v := by
      rw [← hv_act (a * b), map_mul, LinearEquiv.mul_apply, hv_act b, map_smul, hv_act a,
        smul_smul, mul_comm]
    exact smul_left_injective K hv0 h1
  have hχ₀_ne : ∀ a : A, χ₀ a ≠ 0 := fun a h0 => by
    have h1 := hχ₀_mul a a⁻¹
    rw [mul_inv_cancel, hχ₀_one, h0, zero_mul] at h1
    exact one_ne_zero h1
  let χ : A →* Kˣ :=
    { toFun := fun a => Units.mk0 (χ₀ a) (hχ₀_ne a)
      map_one' := by ext; exact hχ₀_one
      map_mul' := fun a b => by ext; exact hχ₀_mul a b }
  exact ⟨χ, v, hv0, fun a => hv_act a⟩

/-- A finite abelian `p`-group acting on a finite-dimensional vector space over an algebraically
closed field with `(p : K) ≠ 0` admits a basis of simultaneous eigenvectors. -/
private lemma exists_simultaneous_eigenbasis_of_abelian
    {p : ℕ} [Fact p.Prime]
    {K V A : Type*} [Field K] [IsAlgClosed K] (hpK : (p : K) ≠ 0)
    [AddCommGroup V] [Module K V] [Module.Finite K V]
    [CommGroup A] [Fintype A] (hA : IsPGroup p A) :
    ∀ (ρ : A →* (V ≃ₗ[K] V)),
      ∃ (b : Module.Basis (Fin (Module.finrank K V)) K V) (χ : Fin (Module.finrank K V) → (A →* Kˣ)),
        ∀ (a : A) (i : Fin (Module.finrank K V)), ρ a (b i) = (χ i a : K) • b i := by
  classical
  have hAcard : (Fintype.card A : K) ≠ 0 := by
    obtain ⟨k, hk⟩ := hA.exists_card_eq
    rw [Nat.card_eq_fintype_card] at hk
    rw [hk, Nat.cast_pow]
    exact pow_ne_zero k hpK
  suffices h : ∀ d : ℕ, ∀ (W : Submodule K V), Module.finrank K W = d →
      ∀ (ρ : A →* (V ≃ₗ[K] V)), (∀ a : A, ∀ v ∈ W, ρ a v ∈ W) →
      ∃ (b : Module.Basis (Fin d) K W) (χ : Fin d → (A →* Kˣ)),
        ∀ (a : A) (i : Fin d), ρ a (b i).1 = (χ i a : K) • (b i).1 by
    intro ρ
    obtain ⟨b, χ, hb⟩ := h (Module.finrank K V) ⊤ (finrank_top K V) ρ (fun _ _ _ => trivial)
    let e : (⊤ : Submodule K V) ≃ₗ[K] V := Submodule.topEquiv
    exact ⟨b.map e, χ, fun a i => hb a i⟩
  intro d
  induction d with
  | zero =>
    intro W hd ρ _
    have : Subsingleton W := Module.finrank_zero_iff.mp hd
    refine ⟨(Module.Basis.empty (ι := Empty) W).reindex (Equiv.equivOfIsEmpty Empty (Fin 0)),
      Fin.elim0, fun _ i => Fin.elim0 i⟩
  | succ d ih =>
    intro W hd ρ hWinv
    have hWpos : 0 < Module.finrank K W := by omega
    have : Nontrivial W := Module.nontrivial_of_finrank_pos hWpos
    let ρW : A →* (W ≃ₗ[K] W) :=
      { toFun := fun a =>
          { toFun := fun x => ⟨ρ a x.1, hWinv a x.1 x.2⟩
            invFun := fun x => ⟨ρ a⁻¹ x.1, hWinv a⁻¹ x.1 x.2⟩
            left_inv := fun x => by
              ext; change (ρ a⁻¹ * ρ a) x.1 = x.1; rw [← map_mul, inv_mul_cancel, map_one]; rfl
            right_inv := fun x => by
              ext; change (ρ a * ρ a⁻¹) x.1 = x.1; rw [← map_mul, mul_inv_cancel, map_one]; rfl
            map_add' := fun x y => by ext; simp
            map_smul' := fun c x => by ext; simp }
        map_one' := by ext x; simp
        map_mul' := fun a b => by ext x; simp }
    obtain ⟨χ₀, v₀, hv₀, hv₀_act⟩ := exists_common_eigenvector_of_abelian (inferInstance : Nontrivial W) ρW
    let L : Submodule K W := K ∙ v₀
    have hLinv : ∀ a : A, ∀ x ∈ L, ρW a x ∈ L := by
      intro a x hx
      rw [Submodule.mem_span_singleton] at hx ⊢
      rcases hx with ⟨c, rfl⟩
      exact ⟨c * (χ₀ a : K), by rw [map_smul, hv₀_act, smul_smul]⟩
    obtain ⟨W', hW'compl, hW'inv⟩ := exists_invariant_compl hAcard ρW L hLinv
    let W'V : Submodule K V := W'.map W.subtype
    let eW'to : W' ≃ₗ[K] W'V :=
      { toFun := fun x => ⟨x.1.1, ⟨x.1, x.2, rfl⟩⟩
        invFun := fun y => ⟨⟨y.1, by rcases y.2 with ⟨x, _, hxy⟩; rw [← hxy]; exact x.2⟩,
          by
            rcases y.2 with ⟨x, hx, hxy⟩
            have hx_eq : x = ⟨y.1, by rw [← hxy]; exact x.2⟩ := Subtype.ext hxy
            rwa [← hx_eq]⟩
        left_inv := fun x => by ext; rfl
        right_inv := fun y => by ext; rfl
        map_add' := fun x y => by ext; rfl
        map_smul' := fun c x => by ext; rfl }
    have hLrank : Module.finrank K L = 1 := finrank_span_singleton hv₀
    have hsum : Module.finrank K L + Module.finrank K W' = Module.finrank K W :=
      Submodule.finrank_add_eq_of_isCompl hW'compl
    have hW'rank : Module.finrank K W' = d := by omega
    have hW'Vrank : Module.finrank K W'V = d := by
      rw [← hW'rank]
      exact eW'to.finrank_eq.symm
    have hW'Vinv : ∀ a : A, ∀ v ∈ W'V, ρ a v ∈ W'V := by
      rintro a _ ⟨x, hx, rfl⟩
      exact ⟨ρW a x, hW'inv a x hx, rfl⟩
    obtain ⟨b', χ', hb'⟩ := ih W'V hW'Vrank ρ hW'Vinv
    let eL : K ≃ₗ[K] L := LinearEquiv.toSpanNonzeroSingleton K W v₀ hv₀
    let bL : Module.Basis (Fin 1) K L := (Module.Basis.singleton (Fin 1) K).map eL
    let bW' : Module.Basis (Fin d) K W' := b'.map eW'to.symm
    let eSum : (L × W') ≃ₗ[K] W := Submodule.prodEquivOfIsCompl L W' hW'compl
    let bSum : Module.Basis (Fin 1 ⊕ Fin d) K W := (bL.prod bW').map eSum
    let idxEquiv : (Fin 1 ⊕ Fin d) ≃ Fin (d + 1) :=
      (Equiv.sumComm (Fin 1) (Fin d)).trans finSumFinEquiv
    refine ⟨bSum.reindex idxEquiv, fun i =>
      match idxEquiv.symm i with
      | Sum.inl _ => χ₀
      | Sum.inr j => χ' j, ?_⟩
    intro a i
    rw [Module.Basis.reindex_apply]
    cases hidx : idxEquiv.symm i with
    | inl k =>
      have hk : k = 0 := Subsingleton.elim k 0
      subst hk
      have hval : (bSum (Sum.inl 0)).1 = v₀.1 := by
        rw [Module.Basis.map_apply, Module.Basis.prod_apply]
        change ((bL 0 : L).1 + (0 : W').1).1 = v₀.1
        have hbL0 : (bL 0 : L).1 = v₀ := by
          dsimp [bL]
          rw [Module.Basis.singleton_apply]
          change (1 : K) • v₀ = v₀
          exact one_smul K v₀
        rw [hbL0]
        simp
      rw [hval]
      simp only [hidx]
      exact congrArg (fun x : W => x.1) (hv₀_act a)
    | inr j =>
      have hval : (bSum (Sum.inr j)).1 = (b' j).1 := by
        rw [Module.Basis.map_apply, Module.Basis.prod_apply]
        change ((0 : L).1 + (bW' j : W').1).1 = (b' j).1
        simp [bW', eW'to]
      rw [hval]
      simp only [hidx]
      exact hb' a j

/-! ### Part 2: Weight spaces and monomial basis for a finite `p`-group -/

/-- The weight space of a representation `ρ : A →* GL(V)` for a character `χ : A →* Kˣ`. -/
private def weightSpace {K V A : Type*} [Field K] [AddCommGroup V] [Module K V] [Group A]
    (ρ : A →* (V ≃ₗ[K] V)) (χ : A →* Kˣ) : Submodule K V where
  carrier := { v : V | ∀ a : A, ρ a v = (χ a : K) • v }
  add_mem' := fun {x y} hx hy a => by rw [map_add, hx a, hy a, smul_add]
  zero_mem' := fun a => by simp
  smul_mem' := fun c x hx a => by rw [map_smul, hx a, smul_comm]

/-- Weight spaces for distinct characters are independent. -/
private lemma weightSpace_sum_eq_zero
    {K V A : Type*} [Field K] [AddCommGroup V] [Module K V] [Group A]
    (ρ : A →* (V ≃ₗ[K] V))
    (s : Finset (A →* Kˣ)) (f : (A →* Kˣ) → V)
    (hf : ∀ χ ∈ s, f χ ∈ weightSpace ρ χ)
    (hsum : ∑ χ ∈ s, f χ = 0) :
    ∀ χ ∈ s, f χ = 0 := by
  classical
  induction s using Finset.induction_on generalizing f with
  | empty =>
    intro χ hχ
    exact (Finset.notMem_empty χ hχ).elim
  | @insert χ₀ s hχ₀ ih =>
    rw [Finset.sum_insert hχ₀] at hsum
    have hrest : ∀ χ ∈ s, f χ = 0 := by
      intro χ hχ
      have hne : χ ≠ χ₀ := fun h => hχ₀ (h ▸ hχ)
      have hex : ∃ a : A, χ a ≠ χ₀ a := by
        by_contra h
        push Not at h
        exact hne (MonoidHom.ext h)
      obtain ⟨a, ha⟩ := hex
      let g : (A →* Kˣ) → V := fun ψ => ((ψ a : K) - (χ₀ a : K)) • f ψ
      have hg_mem : ∀ ψ ∈ s, g ψ ∈ weightSpace ρ ψ := fun ψ hψ =>
        (weightSpace ρ ψ).smul_mem _ (hf ψ (Finset.mem_insert_of_mem hψ))
      have hg_sum : ∑ ψ ∈ s, g ψ = 0 := by
        have h1 : ρ a (f χ₀ + ∑ ψ ∈ s, f ψ) - (χ₀ a : K) • (f χ₀ + ∑ ψ ∈ s, f ψ) = 0 := by
          rw [hsum, map_zero, smul_zero, sub_zero]
        rw [map_add, map_sum, smul_add, Finset.smul_sum] at h1
        have h0 : ρ a (f χ₀) = (χ₀ a : K) • f χ₀ := hf χ₀ (Finset.mem_insert_self _ _) a
        have h2 : ∑ ψ ∈ s, ρ a (f ψ) = ∑ ψ ∈ s, (ψ a : K) • f ψ :=
          Finset.sum_congr rfl fun ψ hψ => hf ψ (Finset.mem_insert_of_mem hψ) a
        rw [h0, h2] at h1
        have h3 : ∑ ψ ∈ s, ((ψ a : K) • f ψ - (χ₀ a : K) • f ψ) = 0 := by
          rw [Finset.sum_sub_distrib]
          have : (χ₀ a : K) • f χ₀ + ∑ ψ ∈ s, (ψ a : K) • f ψ -
              ((χ₀ a : K) • f χ₀ + ∑ ψ ∈ s, (χ₀ a : K) • f ψ) =
              ∑ ψ ∈ s, (ψ a : K) • f ψ - ∑ ψ ∈ s, (χ₀ a : K) • f ψ := by abel
          rw [← this]
          exact h1
        refine Eq.trans (Finset.sum_congr rfl fun ψ _ => ?_) h3
        dsimp [g]
        rw [sub_smul]
      have hzero : g χ = 0 := ih g hg_mem hg_sum χ hχ
      have hcoeff : (χ a : K) - (χ₀ a : K) ≠ 0 :=
        sub_ne_zero.mpr (fun h => ha (Units.ext h))
      exact (smul_eq_zero.mp hzero).resolve_left hcoeff
    intro χ hχ
    rcases Finset.mem_insert.mp hχ with rfl | hχs
    · have hs0 : ∑ ψ ∈ s, f ψ = 0 := Finset.sum_eq_zero hrest
      rw [hs0, add_zero] at hsum
      exact hsum
    · exact hrest χ hχs

/-- Subgroup-closure induction for elements of a join `H ⊔ K`. -/
private lemma mem_sup_induction {G : Type*} [Group G] {H K : Subgroup G}
    {p : G → Prop} (hH : ∀ x ∈ H, p x) (hK : ∀ x ∈ K, p x)
    (hmul : ∀ x y, p x → p y → p (x * y))
    (hinv : ∀ x, p x → p x⁻¹)
    {x : G} (hx : x ∈ H ⊔ K) : p x := by
  let S : Subgroup G :=
    { carrier := { y | p y }
      mul_mem' := fun {a b} ha hb => hmul a b ha hb
      one_mem' := hH 1 H.one_mem
      inv_mem' := fun {a} ha => hinv a ha }
  have hle : H ⊔ K ≤ S := sup_le hH hK
  exact hle hx

/-- Every finite `p`-group representation on a finite-dimensional vector space over an algebraically
closed field with `(p : K) ≠ 0` admits a monomial basis. -/
private lemma exists_monomial_basis
    {p : ℕ} [Fact p.Prime]
    {K : Type*} [Field K] [IsAlgClosed K] (hpK : (p : K) ≠ 0) :
    ∀ d : ℕ, ∀ {V : Type*} [AddCommGroup V] [Module K V] [Module.Finite K V]
      (_ : Module.finrank K V = d)
      {G : Type*} [Group G] [Fintype G] (_ : IsPGroup p G)
      (ρ : G →* (V ≃ₗ[K] V)),
      ∃ b : Module.Basis (Fin d) K V,
        ∀ (g : G) (i : Fin d), ∃ (j : Fin d) (c : Kˣ), ρ g (b i) = (c : K) • b j := by
  classical
  intro d
  induction d using Nat.strong_induction_on with
  | _ d ih =>
    intro V _ _ _ hd G _ _ hG ρ
    by_cases hd0 : d = 0
    · subst hd0
      have : Subsingleton V := Module.finrank_zero_iff.mp hd
      exact ⟨(Module.Basis.empty (ι := Empty) V).reindex (Equiv.equivOfIsEmpty Empty (Fin 0)),
        fun _ i => Fin.elim0 i⟩
    have hGcard : (Fintype.card G : K) ≠ 0 := by
      obtain ⟨k, hk⟩ := hG.exists_card_eq
      rw [Nat.card_eq_fintype_card] at hk
      rw [hk, Nat.cast_pow]
      exact pow_ne_zero k hpK
    by_cases hred : ∃ W : Submodule K V, W ≠ ⊥ ∧ W ≠ ⊤ ∧ ∀ g : G, ∀ v ∈ W, ρ g v ∈ W
    · -- Reducible case: split via Maschke and apply IH to both invariant summands
      obtain ⟨W, hWne, hWtop, hWinv⟩ := hred
      obtain ⟨W', hcompl, hW'inv⟩ := exists_invariant_compl hGcard ρ W hWinv
      have hsum : Module.finrank K W + Module.finrank K W' = d := by
        rw [← hd]
        exact Submodule.finrank_add_eq_of_isCompl hcompl
      have hWpos : 0 < Module.finrank K W := by
        rw [Nat.pos_iff_ne_zero]
        intro h0
        have : Subsingleton W := Module.finrank_zero_iff.mp h0
        apply hWne
        rw [Submodule.eq_bot_iff]
        intro v hv
        exact congrArg Subtype.val (Subsingleton.elim (⟨v, hv⟩ : W) 0)
      have hW'pos : 0 < Module.finrank K W' := by
        rw [Nat.pos_iff_ne_zero]
        intro h0
        have : Subsingleton W' := Module.finrank_zero_iff.mp h0
        apply hWtop
        rw [eq_top_iff]
        intro v _
        have hv : v ∈ W ⊔ W' := by rw [hcompl.sup_eq_top]; trivial
        rcases Submodule.mem_sup.mp hv with ⟨w, hw, w', hw', rfl⟩
        have hw'0 : w' = 0 := congrArg Subtype.val (Subsingleton.elim (⟨w', hw'⟩ : W') 0)
        rw [hw'0, add_zero]
        exact hw
      have hWlt : Module.finrank K W < d := by omega
      have hW'lt : Module.finrank K W' < d := by omega
      let ρW : G →* (W ≃ₗ[K] W) :=
        { toFun := fun g =>
            { toFun := fun x => ⟨ρ g x.1, hWinv g x.1 x.2⟩
              invFun := fun x => ⟨ρ g⁻¹ x.1, hWinv g⁻¹ x.1 x.2⟩
              left_inv := fun x => by
                ext; change (ρ g⁻¹ * ρ g) x.1 = x.1; rw [← map_mul, inv_mul_cancel, map_one]; rfl
              right_inv := fun x => by
                ext; change (ρ g * ρ g⁻¹) x.1 = x.1; rw [← map_mul, mul_inv_cancel, map_one]; rfl
              map_add' := fun x y => by ext; simp
              map_smul' := fun c x => by ext; simp }
          map_one' := by ext x; simp
          map_mul' := fun g h => by ext x; simp }
      let ρW' : G →* (W' ≃ₗ[K] W') :=
        { toFun := fun g =>
            { toFun := fun x => ⟨ρ g x.1, hW'inv g x.1 x.2⟩
              invFun := fun x => ⟨ρ g⁻¹ x.1, hW'inv g⁻¹ x.1 x.2⟩
              left_inv := fun x => by
                ext; change (ρ g⁻¹ * ρ g) x.1 = x.1; rw [← map_mul, inv_mul_cancel, map_one]; rfl
              right_inv := fun x => by
                ext; change (ρ g * ρ g⁻¹) x.1 = x.1; rw [← map_mul, mul_inv_cancel, map_one]; rfl
              map_add' := fun x y => by ext; simp
              map_smul' := fun c x => by ext; simp }
          map_one' := by ext x; simp
          map_mul' := fun g h => by ext x; simp }
      obtain ⟨b₁, hb₁⟩ := ih (Module.finrank K W) hWlt rfl hG ρW
      obtain ⟨b₂, hb₂⟩ := ih (Module.finrank K W') hW'lt rfl hG ρW'
      let eSum : (W × W') ≃ₗ[K] V := Submodule.prodEquivOfIsCompl W W' hcompl
      let idxEquiv : (Fin (Module.finrank K W) ⊕ Fin (Module.finrank K W')) ≃ Fin d :=
        finSumFinEquiv.trans (finCongr hsum)
      let b : Module.Basis (Fin d) K V := ((b₁.prod b₂).map eSum).reindex idxEquiv
      have hb_inl : ∀ i₁, b (idxEquiv (Sum.inl i₁)) = (b₁ i₁).1 := fun i₁ => by
        rw [Module.Basis.reindex_apply, Equiv.symm_apply_apply, Module.Basis.map_apply,
          Module.Basis.prod_apply]
        change (b₁ i₁).1 + (0 : W').1 = (b₁ i₁).1
        simp
      have hb_inr : ∀ i₂, b (idxEquiv (Sum.inr i₂)) = (b₂ i₂).1 := fun i₂ => by
        rw [Module.Basis.reindex_apply, Equiv.symm_apply_apply, Module.Basis.map_apply,
          Module.Basis.prod_apply]
        change (0 : W).1 + (b₂ i₂).1 = (b₂ i₂).1
        simp
      refine ⟨b, fun g i => ?_⟩
      cases hidx : idxEquiv.symm i with
      | inl i₁ =>
        have hi : i = idxEquiv (Sum.inl i₁) := by rw [← hidx, Equiv.apply_symm_apply]
        obtain ⟨j₁, c, hj₁⟩ := hb₁ g i₁
        refine ⟨idxEquiv (Sum.inl j₁), c, ?_⟩
        rw [hi, hb_inl, hb_inl]
        exact congrArg Subtype.val hj₁
      | inr i₂ =>
        have hi : i = idxEquiv (Sum.inr i₂) := by rw [← hidx, Equiv.apply_symm_apply]
        obtain ⟨j₂, c, hj₂⟩ := hb₂ g i₂
        refine ⟨idxEquiv (Sum.inr j₂), c, ?_⟩
        rw [hi, hb_inr, hb_inr]
        exact congrArg Subtype.val hj₂
    · -- Irreducible case
      push Not at hred
      have hirr : ∀ W : Submodule K V, (∀ g : G, ∀ v ∈ W, ρ g v ∈ W) → W = ⊥ ∨ W = ⊤ := fun W hW => by
        by_contra h
        push Not at h
        obtain ⟨g, v, hv, hgv⟩ := hred W h.1 h.2
        exact hgv (hW g v hv)
      -- Pass to the faithful quotient `G' = G ⧸ ρ.ker`
      let G' := G ⧸ ρ.ker
      have : Fintype G' := QuotientGroup.fintype ρ.ker
      have hG' : IsPGroup p G' := hG.to_quotient ρ.ker
      let ρ' : G' →* (V ≃ₗ[K] V) := QuotientGroup.lift ρ.ker ρ (fun _ hx => hx)
      have hρ'_inj : Function.Injective ρ' := by
        rw [injective_iff_map_eq_one]
        intro q hq
        obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective q
        exact (QuotientGroup.eq_one_iff g).mpr hq
      have hρ'_mk : ∀ g : G, ρ' (QuotientGroup.mk g) = ρ g := fun _ => rfl
      have hVpos : 0 < Module.finrank K V := by omega
      have : Nontrivial V := Module.nontrivial_of_finrank_pos hVpos
      by_cases hab : ∀ x y : G', x * y = y * x
      · -- Abelian irreducible case: `dim V = 1`
        let _ : CommGroup G' := { (inferInstance : Group G') with mul_comm := hab }
        obtain ⟨χ, v₀, hv₀, hv₀_act⟩ := exists_common_eigenvector_of_abelian (inferInstance : Nontrivial V) ρ'
        let L : Submodule K V := K ∙ v₀
        have hLinv : ∀ g : G, ∀ v ∈ L, ρ g v ∈ L := by
          intro g v hv
          rw [Submodule.mem_span_singleton] at hv ⊢
          rcases hv with ⟨c, rfl⟩
          refine ⟨c * (χ (QuotientGroup.mk g) : K), ?_⟩
          rw [map_smul, ← hρ'_mk, hv₀_act, smul_smul]
        have hLtop : L = ⊤ := (hirr L hLinv).resolve_left fun hbot => by
          have : v₀ ∈ (⊥ : Submodule K V) := hbot ▸ Submodule.mem_span_singleton_self v₀
          exact hv₀ ((Submodule.mem_bot K).mp this)
        have hd1 : d = 1 := by
          rw [← hd, ← finrank_top K V, ← hLtop]
          exact finrank_span_singleton hv₀
        subst hd1
        let eL : K ≃ₗ[K] V :=
          (LinearEquiv.toSpanNonzeroSingleton K V v₀ hv₀).trans (LinearEquiv.ofTop L hLtop)
        let b : Module.Basis (Fin 1) K V := (Module.Basis.singleton (Fin 1) K).map eL
        have hb0 : b 0 = v₀ := by
          simp [b, eL, Module.Basis.map_apply]
        refine ⟨b, fun g i => ⟨0, χ (QuotientGroup.mk g), ?_⟩⟩
        have hi : i = 0 := Subsingleton.elim i 0
        subst hi
        rw [hb0, ← hρ'_mk, hv₀_act]
      · -- Nonabelian irreducible case: build a non-central abelian normal subgroup `A ⊴ G'`
        push Not at hab
        let Z : Subgroup G' := Subgroup.center G'
        have : Nontrivial (G' ⧸ Z) := by
          obtain ⟨x, y, hxy⟩ := hab
          refine ⟨⟨QuotientGroup.mk x, 1, ?_⟩⟩
          intro h1
          have hxZ : x ∈ Z := (QuotientGroup.eq_one_iff x).mp h1
          exact hxy (Subgroup.mem_center_iff.mp hxZ y).symm
        have hQZ : IsPGroup p (G' ⧸ Z) := hG'.to_quotient Z
        have hcenter_nt : Nontrivial (Subgroup.center (G' ⧸ Z)) := hQZ.center_nontrivial
        obtain ⟨⟨zBar, hzBar⟩, hzBar1⟩ := exists_ne (1 : Subgroup.center (G' ⧸ Z))
        have hzBar_ne : zBar ≠ 1 := fun h => hzBar1 (Subtype.ext h)
        obtain ⟨a, rfl⟩ := QuotientGroup.mk_surjective zBar
        have haZ : a ∉ Z := fun h => hzBar_ne ((QuotientGroup.eq_one_iff a).mpr h)
        let A : Subgroup G' := Z ⊔ Subgroup.zpowers a
        have haA : a ∈ A := Subgroup.mem_sup_right (Subgroup.mem_zpowers a)
        have hA_comm : ∀ x y : A, x * y = y * x := by
          have hmem : ∀ x ∈ A, ∃ z ∈ Z, ∃ k : ℤ, x = z * a ^ k := fun x hx =>
            mem_sup_induction (p := fun y => ∃ z ∈ Z, ∃ k : ℤ, y = z * a ^ k)
              (fun z hz => ⟨z, hz, 0, by simp⟩)
              (fun y hy => by
                rcases Subgroup.mem_zpowers_iff.mp hy with ⟨k, rfl⟩
                exact ⟨1, Z.one_mem, k, by simp⟩)
              (fun y₁ y₂ h₁ h₂ => by
                rcases h₁ with ⟨z₁, hz₁, k₁, rfl⟩
                rcases h₂ with ⟨z₂, hz₂, k₂, rfl⟩
                refine ⟨z₁ * z₂, Z.mul_mem hz₁ hz₂, k₁ + k₂, ?_⟩
                rw [zpow_add]
                have hcz : a ^ k₁ * z₂ = z₂ * a ^ k₁ := Subgroup.mem_center_iff.mp hz₂ (a ^ k₁)
                calc z₁ * a ^ k₁ * (z₂ * a ^ k₂) = z₁ * (a ^ k₁ * z₂) * a ^ k₂ := by group
                  _ = z₁ * (z₂ * a ^ k₁) * a ^ k₂ := by rw [hcz]
                  _ = z₁ * z₂ * (a ^ k₁ * a ^ k₂) := by group)
              (fun y hy => by
                rcases hy with ⟨z, hz, k, rfl⟩
                refine ⟨z⁻¹, Z.inv_mem hz, -k, ?_⟩
                have hcz : a ^ (-k) * z⁻¹ = z⁻¹ * a ^ (-k) :=
                  Subgroup.mem_center_iff.mp (Z.inv_mem hz) (a ^ (-k))
                rw [mul_inv_rev, ← zpow_neg, hcz])
              hx
          intro x y
          ext
          obtain ⟨z₁, hz₁, k₁, hx⟩ := hmem x.1 x.2
          obtain ⟨z₂, hz₂, k₂, hy⟩ := hmem y.1 y.2
          rw [Subgroup.coe_mul, Subgroup.coe_mul, hx, hy]
          have hc1 : a ^ k₁ * z₂ = z₂ * a ^ k₁ := Subgroup.mem_center_iff.mp hz₂ (a ^ k₁)
          have hc2 : z₁ * z₂ = z₂ * z₁ := (Subgroup.mem_center_iff.mp hz₁ z₂).symm
          have hc3 : a ^ k₁ * a ^ k₂ = a ^ k₂ * a ^ k₁ := by rw [← zpow_add, add_comm, zpow_add]
          have hc4 : z₁ * a ^ k₂ = a ^ k₂ * z₁ := (Subgroup.mem_center_iff.mp hz₁ (a ^ k₂)).symm
          calc z₁ * a ^ k₁ * (z₂ * a ^ k₂)
              = z₁ * (a ^ k₁ * z₂) * a ^ k₂ := by group
            _ = (z₁ * z₂) * (a ^ k₁ * a ^ k₂) := by rw [hc1]; group
            _ = (z₂ * z₁) * (a ^ k₂ * a ^ k₁) := by rw [hc2, hc3]
            _ = z₂ * (z₁ * a ^ k₂) * a ^ k₁ := by group
            _ = z₂ * a ^ k₂ * (z₁ * a ^ k₁) := by rw [hc4]; group
        have hA_norm : A.Normal := by
          constructor
          intro x hx g
          refine mem_sup_induction (p := fun y => g * y * g⁻¹ ∈ A)
            (fun z hz => by
              have hgz : g * z * g⁻¹ = z := by
                rw [Subgroup.mem_center_iff.mp hz g, mul_inv_cancel_right]
              rw [hgz]
              exact Subgroup.mem_sup_left hz)
            (fun y hy => by
              rcases Subgroup.mem_zpowers_iff.mp hy with ⟨k, rfl⟩
              have hcomm_q : QuotientGroup.mk (g * a * g⁻¹ * a⁻¹) = (1 : G' ⧸ Z) := by
                have h1 : (QuotientGroup.mk g : G' ⧸ Z) * QuotientGroup.mk a =
                    QuotientGroup.mk a * QuotientGroup.mk g :=
                  Subgroup.mem_center_iff.mp hzBar (QuotientGroup.mk g)
                simp only [QuotientGroup.mk_mul, QuotientGroup.mk_inv]
                rw [h1]
                group
              have hcommZ : g * a * g⁻¹ * a⁻¹ ∈ Z := (QuotientGroup.eq_one_iff _).mp hcomm_q
              have hga : g * a * g⁻¹ ∈ A := by
                have : g * a * g⁻¹ = (g * a * g⁻¹ * a⁻¹) * a := by group
                rw [this]
                exact A.mul_mem (Subgroup.mem_sup_left hcommZ) haA
              have hconj : g * a ^ k * g⁻¹ = (g * a * g⁻¹) ^ k :=
                map_zpow (MulAut.conj g) a k
              rw [hconj]
              exact A.zpow_mem hga k)
            (fun y₁ y₂ hy₁ hy₂ => by
              have : g * (y₁ * y₂) * g⁻¹ = (g * y₁ * g⁻¹) * (g * y₂ * g⁻¹) := by group
              rw [this]
              exact A.mul_mem hy₁ hy₂)
            (fun y hy => by
              have : g * y⁻¹ * g⁻¹ = (g * y * g⁻¹)⁻¹ := by group
              rw [this]
              exact A.inv_mem hy)
            hx
        have hA_conj_inv : ∀ (g : G') (x : G'), x ∈ A → g⁻¹ * x * g ∈ A := fun g x hx => by
          have h := hA_norm.conj_mem x hx g⁻¹
          rwa [inv_inv] at h
        let _ : CommGroup A := { (inferInstance : Group A) with mul_comm := hA_comm }
        let ρA : A →* (V ≃ₗ[K] V) := ρ'.comp A.subtype
        obtain ⟨χ, v₀, hv₀, hv₀_act⟩ := exists_common_eigenvector_of_abelian (inferInstance : Nontrivial V) ρA
        -- Conjugation action of `G'` on characters of `A`
        let actChar : G' → (A →* Kˣ) → (A →* Kˣ) := fun g ψ =>
          { toFun := fun x => ψ ⟨g⁻¹ * x.1 * g, hA_conj_inv g x.1 x.2⟩
            map_one' := by
              change ψ ⟨g⁻¹ * (1 : G') * g, hA_conj_inv g 1 A.one_mem⟩ = 1
              have h1 : (⟨g⁻¹ * (1 : G') * g, hA_conj_inv g 1 A.one_mem⟩ : A) = 1 := by
                ext; simp
              rw [h1, map_one]
            map_mul' := fun x y => by
              change ψ ⟨g⁻¹ * (x.1 * y.1) * g, hA_conj_inv g (x.1 * y.1) (A.mul_mem x.2 y.2)⟩ =
                ψ ⟨g⁻¹ * x.1 * g, hA_conj_inv g x.1 x.2⟩ *
                ψ ⟨g⁻¹ * y.1 * g, hA_conj_inv g y.1 y.2⟩
              have h1 : (⟨g⁻¹ * (x.1 * y.1) * g, hA_conj_inv g (x.1 * y.1) (A.mul_mem x.2 y.2)⟩ : A) =
                  ⟨g⁻¹ * x.1 * g, hA_conj_inv g x.1 x.2⟩ *
                  ⟨g⁻¹ * y.1 * g, hA_conj_inv g y.1 y.2⟩ := by
                ext; simp [mul_assoc]
              rw [h1, map_mul] }
        have hact_mul : ∀ g₁ g₂ : G', ∀ ψ, actChar (g₁ * g₂) ψ = actChar g₁ (actChar g₂ ψ) := by
          intro g₁ g₂ ψ
          ext x
          change (ψ ⟨(g₁ * g₂)⁻¹ * x.1 * (g₁ * g₂), _⟩ : K) =
            (ψ ⟨g₂⁻¹ * (g₁⁻¹ * x.1 * g₁) * g₂, _⟩ : K)
          congr 2
          apply Subtype.ext
          show (g₁ * g₂)⁻¹ * x.1 * (g₁ * g₂) = g₂⁻¹ * (g₁⁻¹ * x.1 * g₁) * g₂
          rw [mul_inv_rev g₁ g₂]
          simp only [mul_assoc]
        have hact_one : ∀ ψ, actChar 1 ψ = ψ := by
          intro ψ
          ext x
          change (ψ ⟨1⁻¹ * x.1 * 1, _⟩ : K) = (ψ x : K)
          congr 2
          ext
          simp
        have hρ'_weight : ∀ g : G', ∀ ψ : A →* Kˣ, ∀ v ∈ weightSpace ρA ψ,
            ρ' g v ∈ weightSpace ρA (actChar g ψ) := by
          intro g ψ v hv x
          show ρ' x.1 (ρ' g v) = ((actChar g ψ) x : K) • ρ' g v
          have h1 : ρ' x.1 (ρ' g v) = ρ' g (ρ' (g⁻¹ * x.1 * g) v) := by
            change (ρ' x.1 * ρ' g) v = (ρ' g * ρ' (g⁻¹ * x.1 * g)) v
            rw [← map_mul, ← map_mul]
            congr 2
            group
          rw [h1]
          have h2 : ρ' (g⁻¹ * x.1 * g) v = ((actChar g ψ) x : K) • v :=
            hv ⟨g⁻¹ * x.1 * g, hA_conj_inv g x.1 x.2⟩
          rw [h2, map_smul]
        -- Stabilizer `H ≤ G'` of `χ`
        let H : Subgroup G' :=
          { carrier := { g : G' | actChar g χ = χ }
            mul_mem' := fun {g₁ g₂} h₁ h₂ => by
              change actChar (g₁ * g₂) χ = χ
              rw [hact_mul, h₂, h₁]
            one_mem' := hact_one χ
            inv_mem' := fun {g} hg => by
              change actChar g⁻¹ χ = χ
              calc actChar g⁻¹ χ = actChar g⁻¹ (actChar g χ) := by rw [hg]
                _ = actChar (g⁻¹ * g) χ := (hact_mul g⁻¹ g χ).symm
                _ = χ := by rw [inv_mul_cancel, hact_one] }
        have hWχ_ne_top : weightSpace ρA χ ≠ ⊤ := by
          intro htop
          apply haZ
          rw [Subgroup.mem_center_iff]
          intro g
          apply hρ'_inj
          ext v
          have hv : v ∈ weightSpace ρA χ := htop ▸ trivial
          have hgv : ρ' g v ∈ weightSpace ρA χ := htop ▸ trivial
          show ρ' (g * a) v = ρ' (a * g) v
          rw [map_mul, map_mul, LinearEquiv.mul_apply, LinearEquiv.mul_apply]
          have h1 : ρ' a v = (χ ⟨a, haA⟩ : K) • v := hv ⟨a, haA⟩
          have h2 : ρ' a (ρ' g v) = (χ ⟨a, haA⟩ : K) • ρ' g v := hgv ⟨a, haA⟩
          rw [h1, h2, map_smul]
        let orbChar : (G' ⧸ H) → (A →* Kˣ) := fun q => actChar (Quotient.out q) χ
        have horb_eq : ∀ g : G', actChar g χ = orbChar (QuotientGroup.mk g) := fun g => by
          have hmk : QuotientGroup.mk (Quotient.out (QuotientGroup.mk g : G' ⧸ H)) =
              (QuotientGroup.mk g : G' ⧸ H) := Quotient.out_eq _
          have hmem : (Quotient.out (QuotientGroup.mk g : G' ⧸ H))⁻¹ * g ∈ H := by
            rw [← QuotientGroup.eq]
            exact hmk
          calc actChar g χ
              = actChar (Quotient.out (QuotientGroup.mk g : G' ⧸ H) *
                  ((Quotient.out (QuotientGroup.mk g : G' ⧸ H))⁻¹ * g)) χ := by
                  congr 1; group
            _ = actChar (Quotient.out (QuotientGroup.mk g : G' ⧸ H))
                  (actChar ((Quotient.out (QuotientGroup.mk g : G' ⧸ H))⁻¹ * g) χ) :=
                  hact_mul _ _ _
            _ = orbChar (QuotientGroup.mk g) := by rw [hmem]
        have horb_inj : Function.Injective orbChar := by
          intro q₁ q₂ hq
          obtain ⟨g₁, rfl⟩ := QuotientGroup.mk_surjective q₁
          obtain ⟨g₂, rfl⟩ := QuotientGroup.mk_surjective q₂
          rw [← horb_eq g₁, ← horb_eq g₂] at hq
          rw [QuotientGroup.eq]
          show actChar (g₁⁻¹ * g₂) χ = χ
          rw [hact_mul, ← hq, ← hact_mul, inv_mul_cancel, hact_one]
        let S : Submodule K V := ⨆ q : G' ⧸ H, weightSpace ρA (orbChar q)
        have hS_ne_bot : S ≠ ⊥ := by
          intro hbot
          have hv_mem : v₀ ∈ weightSpace ρA (orbChar (QuotientGroup.mk 1)) := by
            rw [← horb_eq 1, hact_one]
            exact hv₀_act
          have : v₀ ∈ S := Submodule.mem_iSup_of_mem (QuotientGroup.mk 1) hv_mem
          rw [hbot, Submodule.mem_bot] at this
          exact hv₀ this
        have hS_inv : ∀ g : G, ∀ v ∈ S, ρ g v ∈ S := by
          intro g v hv
          rw [← hρ'_mk]
          have hle : S ≤ S.comap (ρ' (QuotientGroup.mk g)).toLinearMap := by
            refine iSup_le fun q => ?_
            intro x hx
            obtain ⟨r, rfl⟩ := QuotientGroup.mk_surjective q
            change ρ' (QuotientGroup.mk g) x ∈ S
            have hx' : x ∈ weightSpace ρA (actChar r χ) := by rwa [horb_eq]
            have hgx := hρ'_weight (QuotientGroup.mk g) (actChar r χ) x hx'
            rw [← hact_mul, horb_eq] at hgx
            exact Submodule.mem_iSup_of_mem _ hgx
          exact hle hv
        have hS_top : S = ⊤ := (hirr S hS_inv).resolve_left hS_ne_bot
        have : Fintype (G' ⧸ H) := QuotientGroup.fintype H
        have hcard_ge : 2 ≤ Fintype.card (G' ⧸ H) := by
          by_contra hlt
          have hle1 : Fintype.card (G' ⧸ H) ≤ 1 := by omega
          have : Subsingleton (G' ⧸ H) := Fintype.card_le_one_iff_subsingleton.mp hle1
          have hSeq : S = weightSpace ρA (orbChar (QuotientGroup.mk 1)) := by
            let _ : Unique (G' ⧸ H) := ⟨⟨QuotientGroup.mk 1⟩, fun x => Subsingleton.elim x _⟩
            exact iSup_unique (fun q : G' ⧸ H => weightSpace ρA (orbChar q))
          rw [← horb_eq 1, hact_one] at hSeq
          exact hWχ_ne_top (hSeq.symm.trans hS_top)
        let Wχ : Submodule K V := weightSpace ρA χ
        have hWχ_inv : ∀ h : H, ∀ v ∈ Wχ, ρ' h.1 v ∈ Wχ := fun h v hv => by
          have := hρ'_weight h.1 χ v hv
          have hh : actChar h.1 χ = χ := h.2
          rwa [hh] at this
        have hWχ_pos : 0 < Module.finrank K Wχ := by
          rw [Nat.pos_iff_ne_zero]
          intro h0
          have : Subsingleton Wχ := Module.finrank_zero_iff.mp h0
          exact hv₀ (congrArg Subtype.val (Subsingleton.elim (⟨v₀, hv₀_act⟩ : Wχ) 0))
        let Φ : ((G' ⧸ H) → Wχ) →ₗ[K] V :=
          { toFun := fun f => ∑ q : G' ⧸ H, ρ' (Quotient.out q) (f q).1
            map_add' := fun f₁ f₂ => by
              simp only [Pi.add_apply, Submodule.coe_add, map_add, Finset.sum_add_distrib]
            map_smul' := fun c f => by
              simp only [Pi.smul_apply, SetLike.val_smul, map_smul, Finset.smul_sum, RingHom.id_apply] }
        have hΦ_inj : Function.Injective Φ := by
          rw [injective_iff_map_eq_zero]
          intro f hf
          let s : Finset (A →* Kˣ) := Finset.univ.image orbChar
          let g : (A →* Kˣ) → V := fun ψ =>
            if h : ∃ q : G' ⧸ H, orbChar q = ψ then
              ρ' (Quotient.out h.choose) (f h.choose).1
            else 0
          have hg_mem : ∀ ψ ∈ s, g ψ ∈ weightSpace ρA ψ := by
            intro ψ _
            dsimp [g]
            split_ifs with h
            · have h1 : ρ' (Quotient.out h.choose) (f h.choose).1 ∈ weightSpace ρA (orbChar h.choose) :=
                hρ'_weight (Quotient.out h.choose) χ (f h.choose).1 (f h.choose).2
              rwa [h.choose_spec] at h1
            · exact (weightSpace ρA ψ).zero_mem
          have hg_sum : ∑ ψ ∈ s, g ψ = 0 := by
            rw [Finset.sum_image (fun q₁ _ q₂ _ h => horb_inj h)]
            have heq : ∀ q : G' ⧸ H, g (orbChar q) = ρ' (Quotient.out q) (f q).1 := fun q => by
              dsimp [g]
              split_ifs with hex
              · have hq : hex.choose = q := horb_inj hex.choose_spec
                rw [hq]
              · exact (hex ⟨q, rfl⟩).elim
            simp_rw [heq]
            exact hf
          have hzero := weightSpace_sum_eq_zero ρA s g hg_mem hg_sum
          ext q
          have hzq := hzero (orbChar q) (Finset.mem_image_of_mem _ (Finset.mem_univ q))
          dsimp [g] at hzq
          split_ifs at hzq with hex
          · have hq : hex.choose = q := horb_inj hex.choose_spec
            rw [hq] at hzq
            exact (ρ' (Quotient.out q)).injective (by simpa using hzq)
          · exact (hex ⟨q, rfl⟩).elim
        have hWχ_lt : Module.finrank K Wχ < d := by
          have hle : Module.finrank K ((G' ⧸ H) → Wχ) ≤ Module.finrank K V :=
            LinearMap.finrank_le_finrank_of_injective hΦ_inj
          rw [Module.finrank_pi_fintype, Finset.sum_const, Finset.card_univ, smul_eq_mul, hd] at hle
          nlinarith
        let ρH : H →* (Wχ ≃ₗ[K] Wχ) :=
          { toFun := fun h =>
              { toFun := fun x => ⟨ρ' h.1 x.1, hWχ_inv h x.1 x.2⟩
                invFun := fun x => ⟨ρ' h⁻¹.1 x.1, hWχ_inv h⁻¹ x.1 x.2⟩
                left_inv := fun x => by
                  ext; change (ρ' h.1⁻¹ * ρ' h.1) x.1 = x.1
                  rw [← map_mul, inv_mul_cancel, map_one]; rfl
                right_inv := fun x => by
                  ext; change (ρ' h.1 * ρ' h.1⁻¹) x.1 = x.1
                  rw [← map_mul, mul_inv_cancel, map_one]; rfl
                map_add' := fun x y => by ext; simp
                map_smul' := fun c x => by ext; simp }
            map_one' := by ext x; simp
            map_mul' := fun h₁ h₂ => by ext x; simp }
        have hH_pg : IsPGroup p H := hG'.to_subgroup H
        obtain ⟨b₀, hb₀⟩ := ih (Module.finrank K Wχ) hWχ_lt rfl hH_pg ρH
        have hΦ_surj : Function.Surjective Φ := by
          rw [← LinearMap.range_eq_top, ← hS_top]
          refine le_antisymm ?_ (iSup_le fun q => ?_)
          · rw [hS_top]; exact le_top
          · intro v hv
            have hv' : ρ' (Quotient.out q)⁻¹ v ∈ Wχ := by
              have h1 := hρ'_weight (Quotient.out q)⁻¹ (orbChar q) v hv
              dsimp [orbChar] at h1
              rwa [← hact_mul, inv_mul_cancel, hact_one] at h1
            refine ⟨Pi.single q ⟨ρ' (Quotient.out q)⁻¹ v, hv'⟩, ?_⟩
            dsimp [Φ]
            rw [Finset.sum_eq_single q]
            · simp only [Pi.single_eq_same]
              change (ρ' (Quotient.out q) * ρ' (Quotient.out q)⁻¹) v = v
              rw [← map_mul, mul_inv_cancel, map_one]; rfl
            · intro q' _ hq'
              simp [Pi.single_eq_of_ne hq']
            · intro h; exact (h (Finset.mem_univ q)).elim
        let eΦ : ((G' ⧸ H) → Wχ) ≃ₗ[K] V := LinearEquiv.ofBijective Φ ⟨hΦ_inj, hΦ_surj⟩
        have hd_eq : Fintype.card (G' ⧸ H) * Module.finrank K Wχ = d := by
          rw [← hd, ← eΦ.finrank_eq, Module.finrank_pi_fintype, Finset.sum_const,
            Finset.card_univ, smul_eq_mul]
        let bPi : Module.Basis ((G' ⧸ H) × Fin (Module.finrank K Wχ)) K ((G' ⧸ H) → Wχ) :=
          (Pi.basis (fun _ : G' ⧸ H => b₀)).reindex (Equiv.sigmaEquivProd _ _)
        let eIdx : ((G' ⧸ H) × Fin (Module.finrank K Wχ)) ≃ Fin d :=
          ((Fintype.equivFin (G' ⧸ H)).prodCongr (Equiv.refl _)).trans
            (finProdFinEquiv.trans (finCongr hd_eq))
        let b : Module.Basis (Fin d) K V := (bPi.map eΦ).reindex eIdx
        have hb_val : ∀ (q : G' ⧸ H) (i₀ : Fin (Module.finrank K Wχ)),
            b (eIdx (q, i₀)) = ρ' (Quotient.out q) (b₀ i₀).1 := fun q i₀ => by
          rw [Module.Basis.reindex_apply, Equiv.symm_apply_apply, Module.Basis.map_apply]
          change Φ (bPi (q, i₀)) = ρ' (Quotient.out q) (b₀ i₀).1
          have hbPi : bPi (q, i₀) = Pi.single (M := fun _ : G' ⧸ H => Wχ) q (b₀ i₀) := by
            simp [bPi, Pi.basis_apply]
          rw [hbPi]
          change ∑ q' : G' ⧸ H,
            ρ' (Quotient.out q') ((Pi.single (M := fun _ : G' ⧸ H => Wχ) q (b₀ i₀) q') : Wχ).1 =
            ρ' (Quotient.out q) (b₀ i₀).1
          rw [Finset.sum_eq_single q]
          · simp
          · intro q' _ hq'
            simp [Pi.single_eq_of_ne hq']
          · intro h; exact (h (Finset.mem_univ q)).elim
        refine ⟨b, fun g i => ?_⟩
        rcases hpair : eIdx.symm i with ⟨q, i₀⟩
        have hi : i = eIdx (q, i₀) := by rw [← hpair, Equiv.apply_symm_apply]
        rw [hi, hb_val, ← hρ'_mk]
        let g' : G' := QuotientGroup.mk g
        let q' : G' ⧸ H := QuotientGroup.mk (g' * Quotient.out q)
        let h_el : G' := (Quotient.out q')⁻¹ * (g' * Quotient.out q)
        have hh_mem : h_el ∈ H := by
          rw [← QuotientGroup.eq]
          exact Quotient.out_eq q'
        obtain ⟨j₀, c, hj₀⟩ := hb₀ ⟨h_el, hh_mem⟩ i₀
        have hj₀' : ρ' h_el (b₀ i₀).1 = (c : K) • (b₀ j₀).1 := congrArg Subtype.val hj₀
        refine ⟨eIdx (q', j₀), c, ?_⟩
        rw [hb_val]
        have hdecomp : g' * Quotient.out q = Quotient.out q' * h_el := by
          dsimp [h_el]; group
        calc ρ' g' (ρ' (Quotient.out q) (b₀ i₀).1)
            = ρ' (g' * Quotient.out q) (b₀ i₀).1 := by rw [map_mul]; rfl
          _ = ρ' (Quotient.out q' * h_el) (b₀ i₀).1 := by rw [hdecomp]
          _ = ρ' (Quotient.out q') (ρ' h_el (b₀ i₀).1) := by rw [map_mul]; rfl
          _ = ρ' (Quotient.out q') ((c : K) • (b₀ j₀).1) := by rw [hj₀']
          _ = (c : K) • ρ' (Quotient.out q') (b₀ j₀).1 := map_smul _ _ _

/-- A faithful representation of a finite `p`-group on an `n`-dimensional vector space over an
algebraically closed field with `(p : K) ≠ 0` gives an abelian subgroup of index at most `n!`. -/
private lemma exists_abelian_subgroup_index_le_factorial
    {p n : ℕ} [Fact p.Prime]
    {K V G : Type*} [Field K] [IsAlgClosed K] (hpK : (p : K) ≠ 0)
    [AddCommGroup V] [Module K V] [Module.Finite K V] (hn : Module.finrank K V = n)
    [Group G] [Fintype G] (hG : IsPGroup p G)
    (ρ : G →* (V ≃ₗ[K] V)) (hρ : Function.Injective ρ) :
    ∃ B : Subgroup G, (∀ x y : B, x * y = y * x) ∧ B.index ≤ n.factorial := by
  classical
  obtain ⟨b, hb⟩ := exists_monomial_basis hpK n hn hG ρ
  have huniq : ∀ (g : G) (i j₁ j₂ : Fin n) (c₁ c₂ : Kˣ),
      ρ g (b i) = (c₁ : K) • b j₁ → ρ g (b i) = (c₂ : K) • b j₂ → j₁ = j₂ := by
    intro g i j₁ j₂ c₁ c₂ h₁ h₂
    by_contra hne
    have h0 : (c₁ : K) • b j₁ - (c₂ : K) • b j₂ = 0 := by rw [← h₁, ← h₂, sub_self]
    have hc := congrArg (b.repr · j₁) h0
    simp only [map_sub, map_smul, Module.Basis.repr_self, Finsupp.sub_apply, Finsupp.smul_apply,
      Finsupp.single_eq_same, Finsupp.single_eq_of_ne hne, smul_eq_mul, mul_one,
      mul_zero, sub_zero, map_zero, Finsupp.zero_apply] at hc
    exact c₁.ne_zero hc
  choose σfun cfun hσc using hb
  have hσ_one : ∀ i, σfun 1 i = i := fun i =>
    huniq 1 i (σfun 1 i) i (cfun 1 i) 1 (hσc 1 i) (by simp)
  have hσ_mul : ∀ g₁ g₂ i, σfun (g₁ * g₂) i = σfun g₁ (σfun g₂ i) := fun g₁ g₂ i => by
    refine huniq (g₁ * g₂) i (σfun (g₁ * g₂) i) (σfun g₁ (σfun g₂ i))
      (cfun (g₁ * g₂) i) (cfun g₂ i * cfun g₁ (σfun g₂ i)) (hσc (g₁ * g₂) i) ?_
    rw [map_mul, LinearEquiv.mul_apply, hσc g₂ i, map_smul, hσc g₁ (σfun g₂ i), smul_smul]
    simp [Units.val_mul]
  let σ : G →* Equiv.Perm (Fin n) :=
    { toFun := fun g =>
        { toFun := σfun g
          invFun := σfun g⁻¹
          left_inv := fun i => by rw [← hσ_mul, inv_mul_cancel, hσ_one]
          right_inv := fun i => by rw [← hσ_mul, mul_inv_cancel, hσ_one] }
      map_one' := Equiv.ext fun i => hσ_one i
      map_mul' := fun g₁ g₂ => Equiv.ext fun i => hσ_mul g₁ g₂ i }
  refine ⟨σ.ker, ?_, ?_⟩
  · intro x y
    ext
    apply hρ
    apply LinearEquiv.toLinearMap_injective
    apply b.ext
    intro i
    have hx : σfun x.1 i = i := by
      have := congrArg (fun e : Equiv.Perm (Fin n) => e i) (MonoidHom.mem_ker.mp x.2)
      exact this
    have hy : σfun y.1 i = i := by
      have := congrArg (fun e : Equiv.Perm (Fin n) => e i) (MonoidHom.mem_ker.mp y.2)
      exact this
    have hxi : ρ x.1 (b i) = (cfun x.1 i : K) • b i := by simpa [hx] using hσc x.1 i
    have hyi : ρ y.1 (b i) = (cfun y.1 i : K) • b i := by simpa [hy] using hσc y.1 i
    show ρ (x.1 * y.1) (b i) = ρ (y.1 * x.1) (b i)
    rw [map_mul, map_mul, LinearEquiv.mul_apply, LinearEquiv.mul_apply, hyi, map_smul, hxi,
      map_smul, hyi, smul_smul, smul_smul, mul_comm]
  · have hidx : σ.ker.index = Nat.card σ.range := by
      have e := QuotientGroup.quotientKerEquivRange σ
      rw [Subgroup.index, Nat.card_congr e.toEquiv]
    rw [hidx]
    calc Nat.card σ.range ≤ Nat.card (Equiv.Perm (Fin n)) := Subgroup.card_le_card_group σ.range
      _ = n.factorial := by rw [Nat.card_eq_fintype_card, Fintype.card_perm, Fintype.card_fin]

/-! ### Part 3: Characteristic abelian subgroup of bounded index via the maximizer argument -/

/-- For subgroups `H, K` of a finite group `G`, `|H| * |K| ≤ |H ⊓ K| * |H ⊔ K|`. -/
private lemma card_mul_card_le_inf_mul_sup {G : Type*} [Group G] [Fintype G]
    (H K : Subgroup G) :
    Nat.card H * Nat.card K ≤ Nat.card ↥(H ⊓ K) * Nat.card ↥(H ⊔ K) := by
  classical
  let f : H × K → ↥(H ⊔ K) := fun hk =>
    ⟨hk.1.1 * hk.2.1, Subgroup.mul_mem _ (Subgroup.mem_sup_left hk.1.2) (Subgroup.mem_sup_right hk.2.2)⟩
  have hfiber : ∀ z : ↥(H ⊔ K), (Finset.univ.filter (fun p : H × K => f p = z)).card ≤
      Fintype.card ↥(H ⊓ K) := by
    intro z
    by_cases hne : (Finset.univ.filter (fun p : H × K => f p = z)).Nonempty
    · obtain ⟨p₀, hp₀⟩ := hne
      have hp₀eq : f p₀ = z := (Finset.mem_filter.mp hp₀).2
      let ι : { p : H × K // f p = z } → ↥(H ⊓ K) := fun p =>
        ⟨p₀.1.1⁻¹ * p.1.1.1,
          H.mul_mem (H.inv_mem p₀.1.2) p.1.1.2,
          by
            have hmul : p.1.1.1 * p.1.2.1 = p₀.1.1 * p₀.2.1 := by
              have h1 := congrArg Subtype.val p.2
              have h2 := congrArg Subtype.val hp₀eq
              exact h1.trans h2.symm
            have heq : p₀.1.1⁻¹ * p.1.1.1 = p₀.2.1 * p.1.2.1⁻¹ := by
              calc p₀.1.1⁻¹ * p.1.1.1
                  = p₀.1.1⁻¹ * (p.1.1.1 * p.1.2.1) * p.1.2.1⁻¹ := by group
                _ = p₀.1.1⁻¹ * (p₀.1.1 * p₀.2.1) * p.1.2.1⁻¹ := by rw [hmul]
                _ = p₀.2.1 * p.1.2.1⁻¹ := by group
            rw [heq]
            exact K.mul_mem p₀.2.2 (K.inv_mem p.1.2.2)⟩
      have hι_inj : Function.Injective ι := by
        intro p₁ p₂ h
        have h1 : p₀.1.1⁻¹ * p₁.1.1.1 = p₀.1.1⁻¹ * p₂.1.1.1 := congrArg Subtype.val h
        have hfst : p₁.1.1 = p₂.1.1 := Subtype.ext (mul_left_cancel h1)
        have hmul : p₁.1.1.1 * p₁.1.2.1 = p₂.1.1.1 * p₂.1.2.1 :=
          (congrArg Subtype.val p₁.2).trans (congrArg Subtype.val p₂.2).symm
        rw [hfst] at hmul
        have hsnd : p₁.1.2 = p₂.1.2 := Subtype.ext (mul_left_cancel hmul)
        exact Subtype.ext (Prod.ext hfst hsnd)
      calc (Finset.univ.filter (fun p : H × K => f p = z)).card
          = Fintype.card { p : H × K // f p = z } := by
            rw [Fintype.card_subtype]
        _ ≤ Fintype.card ↥(H ⊓ K) := Fintype.card_le_of_injective ι hι_inj
    · rw [Finset.not_nonempty_iff_eq_empty.mp hne, Finset.card_empty]
      exact Nat.zero_le _
  have hsum : Fintype.card (H × K) =
      ∑ z : ↥(H ⊔ K), (Finset.univ.filter (fun p : H × K => f p = z)).card := by
    rw [← Finset.card_univ]
    exact Finset.card_eq_sum_card_fiberwise (fun p _ => Finset.mem_univ (f p))
  have hle : Fintype.card (H × K) ≤ Fintype.card ↥(H ⊔ K) * Fintype.card ↥(H ⊓ K) := by
    calc Fintype.card (H × K)
        = ∑ z : ↥(H ⊔ K), (Finset.univ.filter (fun p : H × K => f p = z)).card := hsum
      _ ≤ ∑ _z : ↥(H ⊔ K), Fintype.card ↥(H ⊓ K) := Finset.sum_le_sum fun z _ => hfiber z
      _ = Fintype.card ↥(H ⊔ K) * Fintype.card ↥(H ⊓ K) := by simp
  simpa only [Nat.card_eq_fintype_card, Fintype.card_prod, mul_comm] using hle

/-- If a finite group `P` has an abelian subgroup of index `≤ m`, then `P` has a characteristic
abelian subgroup `A` of index `≤ m ^ 2`. -/
private lemma exists_char_abelian_subgroup {P : Type*} [Group P] [Fintype P]
    {m : ℕ} (hB : ∃ B : Subgroup P, (∀ x y : B, x * y = y * x) ∧ B.index ≤ m) :
    ∃ A : Subgroup P, A.Characteristic ∧ (∀ x y : A, x * y = y * x) ∧ A.index ≤ m ^ 2 := by
  classical
  let score : Subgroup P → ℕ := fun H =>
    Nat.card H * Nat.card (Subgroup.centralizer (H : Set P))
  let M : ℕ := Finset.univ.sup score
  have hscore_le : ∀ H : Subgroup P, score H ≤ M := fun H =>
    Finset.le_sup (f := score) (Finset.mem_univ H)
  have hM_pos : 0 < M := by
    have h1 : 0 < score ⊥ := Nat.mul_pos Nat.card_pos Nat.card_pos
    exact lt_of_lt_of_le h1 (hscore_le ⊥)
  let Smax : Finset (Subgroup P) := Finset.univ.filter (fun H => score H = M)
  have hSmax_ne : Smax.Nonempty := by
    obtain ⟨H, _, hHM⟩ := Finset.exists_mem_eq_sup Finset.univ Finset.univ_nonempty score
    exact ⟨H, Finset.mem_filter.mpr ⟨Finset.mem_univ H, hHM.symm⟩⟩
  have hcent_sup : ∀ H K : Subgroup P,
      Subgroup.centralizer ((H ⊔ K : Subgroup P) : Set P) =
      Subgroup.centralizer (H : Set P) ⊓ Subgroup.centralizer (K : Set P) := by
    intro H K
    ext x
    simp only [Subgroup.mem_inf, Subgroup.mem_centralizer_iff, SetLike.mem_coe]
    constructor
    · intro hx
      exact ⟨fun h hh => hx h (Subgroup.mem_sup_left hh),
             fun k hk => hx k (Subgroup.mem_sup_right hk)⟩
    · rintro ⟨hH, hK⟩ y hy
      exact mem_sup_induction (p := fun z => z * x = x * z)
        (fun h hh => hH h hh)
        (fun k hk => hK k hk)
        (fun a b ha hb => by rw [mul_assoc, hb, ← mul_assoc, ha, mul_assoc])
        (fun a ha => by
          calc a⁻¹ * x = a⁻¹ * (x * a) * a⁻¹ := by group
            _ = a⁻¹ * (a * x) * a⁻¹ := by rw [ha]
            _ = x * a⁻¹ := by group)
        hy
  have hcent_inf : ∀ H K : Subgroup P,
      Subgroup.centralizer (H : Set P) ⊔ Subgroup.centralizer (K : Set P) ≤
      Subgroup.centralizer ((H ⊓ K : Subgroup P) : Set P) := by
    intro H K
    refine sup_le ?_ ?_
    · exact Subgroup.centralizer_le (show ((H ⊓ K : Subgroup P) : Set P) ⊆ H from inf_le_left)
    · exact Subgroup.centralizer_le (show ((H ⊓ K : Subgroup P) : Set P) ⊆ K from inf_le_right)
  have hmax_inf : ∀ H K : Subgroup P, score H = M → score K = M → score (H ⊓ K) = M := by
    intro H K hH hK
    have h1 := card_mul_card_le_inf_mul_sup H K
    have h2 := card_mul_card_le_inf_mul_sup
      (Subgroup.centralizer (H : Set P)) (Subgroup.centralizer (K : Set P))
    have h3 : Nat.card ↥(Subgroup.centralizer (H : Set P) ⊔ Subgroup.centralizer (K : Set P)) ≤
        Nat.card ↥(Subgroup.centralizer ((H ⊓ K : Subgroup P) : Set P)) :=
      Subgroup.card_le_of_le (hcent_inf H K)
    have h4 : Nat.card ↥(Subgroup.centralizer (H : Set P) ⊓ Subgroup.centralizer (K : Set P)) =
        Nat.card ↥(Subgroup.centralizer ((H ⊔ K : Subgroup P) : Set P)) := by
      rw [hcent_sup]
    have hprod : M * M ≤ score (H ⊓ K) * score (H ⊔ K) := by
      calc M * M = score H * score K := by rw [hH, hK]
        _ = (Nat.card H * Nat.card K) *
            (Nat.card (Subgroup.centralizer (H : Set P)) *
             Nat.card (Subgroup.centralizer (K : Set P))) := by dsimp [score]; ring
        _ ≤ (Nat.card ↥(H ⊓ K) * Nat.card ↥(H ⊔ K)) *
            (Nat.card ↥(Subgroup.centralizer (H : Set P) ⊓ Subgroup.centralizer (K : Set P)) *
             Nat.card ↥(Subgroup.centralizer (H : Set P) ⊔ Subgroup.centralizer (K : Set P))) :=
            Nat.mul_le_mul h1 h2
        _ ≤ (Nat.card ↥(H ⊓ K) * Nat.card ↥(H ⊔ K)) *
            (Nat.card ↥(Subgroup.centralizer ((H ⊔ K : Subgroup P) : Set P)) *
             Nat.card ↥(Subgroup.centralizer ((H ⊓ K : Subgroup P) : Set P))) := by
            rw [h4]
            exact Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ h3)
        _ = score (H ⊓ K) * score (H ⊔ K) := by dsimp [score]; ring
    have hle1 : score (H ⊓ K) ≤ M := hscore_le (H ⊓ K)
    have hle2 : score (H ⊔ K) ≤ M := hscore_le (H ⊔ K)
    nlinarith
  have hmax_cent : ∀ H : Subgroup P, score H = M →
      score (Subgroup.centralizer (H : Set P)) = M := by
    intro H hH
    have hdouble : H ≤ Subgroup.centralizer (Subgroup.centralizer (H : Set P) : Set P) := by
      intro h hh x hx
      exact (hx h hh).symm
    have hge : M ≤ score (Subgroup.centralizer (H : Set P)) := by
      rw [← hH]
      dsimp [score]
      rw [mul_comm (Nat.card H)]
      exact Nat.mul_le_mul_left _ (Subgroup.card_le_of_le hdouble)
    exact le_antisymm (hscore_le _) hge
  -- Smallest maximizer `A = Smax.inf' hSmax_ne id`
  let A : Subgroup P := Smax.inf' hSmax_ne id
  have hA_max : score A = M := by
    have hfold : ∀ (s : Finset (Subgroup P)) (hs : s.Nonempty),
        (∀ H ∈ s, score H = M) → score (s.inf' hs id) = M := by
      intro s
      induction s using Finset.induction_on with
      | empty => intro hs; exact (Finset.not_nonempty_empty hs).elim
      | @insert H s hHs ih =>
        intro _ hall
        by_cases hs : s.Nonempty
        · rw [Finset.inf'_insert hs]
          exact hmax_inf H (s.inf' hs id)
            (hall H (Finset.mem_insert_self _ _))
            (ih hs (fun K hK => hall K (Finset.mem_insert_of_mem hK)))
        · have hs' : s = ∅ := Finset.not_nonempty_iff_eq_empty.mp hs
          subst hs'
          change score (({H} : Finset (Subgroup P)).inf' _ id) = M
          rw [Finset.inf'_singleton]
          exact hall H (Finset.mem_insert_self _ _)
    exact hfold Smax hSmax_ne (fun H hH => (Finset.mem_filter.mp hH).2)
  have hA_le : ∀ H : Subgroup P, score H = M → A ≤ H := fun H hH =>
    Finset.inf'_le (f := id) (Finset.mem_filter.mpr ⟨Finset.mem_univ H, hH⟩)
  have hA_abelian : ∀ x y : A, x * y = y * x := by
    have hle : A ≤ Subgroup.centralizer (A : Set P) := hA_le _ (hmax_cent A hA_max)
    intro x y
    ext
    exact hle y.2 x.1 x.2
  have hA_char : A.Characteristic := by
    rw [Subgroup.characteristic_iff_le_comap]
    intro φ
    have hmap_card : ∀ H : Subgroup P, Nat.card ↥(H.comap φ.toMonoidHom) = Nat.card H := fun H => by
      refine Nat.card_congr
        { toFun := fun x => ⟨φ x.1, x.2⟩
          invFun := fun y => ⟨φ.symm y.1, by simp [y.2]⟩
          left_inv := fun x => by ext; simp
          right_inv := fun y => by ext; simp }
    have hcent_comap : Subgroup.centralizer ((A.comap φ.toMonoidHom : Subgroup P) : Set P) =
        (Subgroup.centralizer (A : Set P)).comap φ.toMonoidHom := by
      ext x
      simp only [Subgroup.mem_comap, MulEquiv.coe_toMonoidHom, Subgroup.mem_centralizer_iff,
        SetLike.mem_coe]
      constructor
      · intro hx a ha
        have := hx (φ.symm a) (by simpa using ha)
        have h1 := congrArg φ this
        simpa [map_mul] using h1
      · intro hx a ha
        have := hx (φ a) ha
        exact φ.injective (by simpa [map_mul] using this)
    have hcomap_max : score (A.comap φ.toMonoidHom) = M := by
      change Nat.card ↥(A.comap φ.toMonoidHom) *
        Nat.card ↥(Subgroup.centralizer ((A.comap φ.toMonoidHom : Subgroup P) : Set P)) = M
      rw [hcent_comap, hmap_card A, hmap_card (Subgroup.centralizer (A : Set P))]
      exact hA_max
    exact hA_le _ hcomap_max
  -- Index bound `[P : A] ≤ m ^ 2`
  obtain ⟨B, hB_comm, hB_idx⟩ := hB
  have hB_le_cent : B ≤ Subgroup.centralizer (B : Set P) := fun b hb x hx =>
    congrArg Subtype.val (hB_comm ⟨x, hx⟩ ⟨b, hb⟩)
  have hB_card_idx : B.index * Nat.card B = Nat.card P := Subgroup.index_mul_card B
  have hA_card_idx : A.index * Nat.card A = Nat.card P := Subgroup.index_mul_card A
  have hP_sq : Nat.card P ^ 2 ≤ m ^ 2 * score B := by
    calc Nat.card P ^ 2 = (B.index * Nat.card B) ^ 2 := by rw [hB_card_idx]
      _ = B.index ^ 2 * (Nat.card B * Nat.card B) := by ring
      _ ≤ m ^ 2 * (Nat.card B * Nat.card (Subgroup.centralizer (B : Set P))) :=
          Nat.mul_le_mul (Nat.pow_le_pow_left hB_idx 2)
            (Nat.mul_le_mul_left _ (Subgroup.card_le_of_le hB_le_cent))
      _ = m ^ 2 * score B := rfl
  have hA_score_le : score A ≤ Nat.card A * Nat.card P :=
    Nat.mul_le_mul_left _ (Subgroup.card_le_card_group _)
  have hbound : Nat.card P ^ 2 ≤ m ^ 2 * (Nat.card A * Nat.card P) :=
    calc Nat.card P ^ 2 ≤ m ^ 2 * score B := hP_sq
      _ ≤ m ^ 2 * M := Nat.mul_le_mul_left _ (hscore_le B)
      _ = m ^ 2 * score A := by rw [hA_max]
      _ ≤ m ^ 2 * (Nat.card A * Nat.card P) := Nat.mul_le_mul_left _ hA_score_le
  have hP_pos : 0 < Nat.card P := Nat.card_pos
  have hA_pos : 0 < Nat.card A := Nat.card_pos
  have hA_idx : A.index ≤ m ^ 2 := by
    have h1 : Nat.card P ≤ m ^ 2 * Nat.card A := by
      have : Nat.card P * Nat.card P ≤ (m ^ 2 * Nat.card A) * Nat.card P := by
        linarith [show Nat.card P ^ 2 = Nat.card P * Nat.card P by ring,
                  show m ^ 2 * (Nat.card A * Nat.card P) = (m ^ 2 * Nat.card A) * Nat.card P by ring]
      exact Nat.le_of_mul_le_mul_right this hP_pos
    rw [← hA_card_idx] at h1
    exact Nat.le_of_mul_le_mul_right h1 hA_pos
  exact ⟨A, hA_char, hA_abelian, hA_idx⟩

/-! ### Part 4: Main proof of Lemma 3.3 (`lem_3_3_tame_action`) -/

/-- Prime-to-`p` part drops a factor that is a power of `p`. -/
private lemma primeToPPart_mul_pow {p k m : ℕ} [Fact p.Prime] (hm : m ≠ 0) :
    primeToPPart p (p ^ k * m) = primeToPPart p m := by
  have hp : p.Prime := Fact.out
  have hpk : p ^ k ≠ 0 := pow_ne_zero k hp.ne_zero
  dsimp [primeToPPart]
  rw [Nat.factorization_mul hpk hm, Finsupp.add_apply, Nat.Prime.factorization_pow hp,
    Finsupp.single_eq_same, pow_add, Nat.mul_div_mul_left _ _ (Nat.pos_of_ne_zero hpk)]

private lemma primeToPPart_le (p m : ℕ) : primeToPPart p m ≤ m :=
  Nat.div_le_self m _

end TameActionHelpers

@[expose] public section

/-- **Lemma 3.3** (Prime-to-`p` normalizer automorphism bound on `p`-subgroups of `GL_n(F_ℓ)`):
Unconditional pure-Mathlib proof (zero external inputs). -/
theorem lem_3_3_tame_action_proof
    {n p ℓ : ℕ} [Fact p.Prime] [Fact ℓ.Prime] (hpℓ : p ≠ ℓ)
    (P : Subgroup (Matrix.GeneralLinearGroup (Fin n) (ZMod ℓ)))
    (hP : IsPGroup p P) :
    primeToPPart p (Nat.card (normalizerAutImage P)) ≤ tameBound n := by
  classical
  have hp : p.Prime := Fact.out
  have hℓ : ℓ.Prime := Fact.out
  let K := AlgebraicClosure (ZMod ℓ)
  let ιK : ZMod ℓ →+* K := algebraMap (ZMod ℓ) K
  have hpK : (p : K) ≠ 0 := by
    intro h0
    have h1 : ιK (p : ZMod ℓ) = 0 := by simpa using h0
    have h2 : (p : ZMod ℓ) = 0 := ιK.injective (by simpa using h1)
    have hdvd : ℓ ∣ p := (ZMod.natCast_eq_zero_iff p ℓ).mp h2
    exact hpℓ ((hp.eq_one_or_self_of_dvd ℓ hdvd).resolve_left hℓ.ne_one).symm
  -- Faithful linear representation of `GL_n(ZMod ℓ)` on `V = Fin n → K`
  let V := Fin n → K
  let glToLin : Matrix.GeneralLinearGroup (Fin n) (ZMod ℓ) →* (V ≃ₗ[K] V) :=
    { toFun := fun g =>
        LinearEquiv.ofLinearMap
          (Matrix.toLin' (g.val.map ιK))
          (Matrix.toLin' (g.inv.map ιK))
          (LinearMap.ext fun v => by
            change (g.val.map ιK).mulVec ((g.inv.map ιK).mulVec v) = v
            rw [Matrix.mulVec_mulVec, ← Matrix.map_mul, g.val_inv,
              Matrix.map_one ιK (map_zero _) (map_one _), Matrix.one_mulVec])
          (LinearMap.ext fun v => by
            change (g.inv.map ιK).mulVec ((g.val.map ιK).mulVec v) = v
            rw [Matrix.mulVec_mulVec, ← Matrix.map_mul, g.inv_val,
              Matrix.map_one ιK (map_zero _) (map_one _), Matrix.one_mulVec])
      map_one' := by
        ext v i
        show (Matrix.map (1 : Matrix (Fin n) (Fin n) (ZMod ℓ)) ιK).mulVec v i = v i
        rw [Matrix.map_one ιK (map_zero _) (map_one _), Matrix.one_mulVec]
      map_mul' := fun g₁ g₂ => by
        ext v i
        show (Matrix.map (g₁.val * g₂.val) ιK).mulVec v i =
          (Matrix.map g₁.val ιK).mulVec ((Matrix.map g₂.val ιK).mulVec v) i
        rw [Matrix.map_mul, Matrix.mulVec_mulVec] }
  have hgl_inj : Function.Injective glToLin := by
    intro g₁ g₂ h
    ext i j
    apply ιK.injective
    have h1 := congrArg (fun e : V ≃ₗ[K] V => e (Pi.single j 1) i) h
    change (Matrix.map g₁.val ιK).mulVec (Pi.single j 1) i =
      (Matrix.map g₂.val ιK).mulVec (Pi.single j 1) i at h1
    simpa [Matrix.mulVec_single] using h1
  let ρP : P →* (V ≃ₗ[K] V) := glToLin.comp P.subtype
  have hρP_inj : Function.Injective ρP := hgl_inj.comp Subtype.val_injective
  have hn : Module.finrank K V = n := Module.finrank_fin_fun K
  -- Step 1: Abelian subgroup `B ≤ P` of index `≤ n!`
  have hB := exists_abelian_subgroup_index_le_factorial hpK hn hP ρP hρP_inj
  -- Step 2: Characteristic abelian subgroup `A ≤ P` of index `≤ (n!)^2`
  obtain ⟨A, hA_char, hA_abelian, hA_idx⟩ := exists_char_abelian_subgroup hB
  let _ : CommGroup A := { (inferInstance : Group A) with mul_comm := hA_abelian }
  have hA_pg : IsPGroup p A := hP.to_subgroup A
  let ρA : A →* (V ≃ₗ[K] V) := ρP.comp A.subtype
  -- Step 3: Simultaneous eigenbasis for `A` on `V`, giving `Schar` of size `≤ n`
  obtain ⟨eA, χA, heA⟩ := exists_simultaneous_eigenbasis_of_abelian hpK hA_pg ρA
  let Schar : Finset (A →* Kˣ) := Finset.univ.image χA
  have hSchar_card : Schar.card ≤ n := by
    calc Schar.card ≤ Finset.univ.card := Finset.card_image_le
      _ = Module.finrank K V := Fintype.card_fin _
      _ = n := hn
  have hSchar_sep : ∀ a : A, (∀ ψ ∈ Schar, ψ a = 1) → a = 1 := by
    intro a ha
    apply Subtype.ext
    apply hρP_inj
    apply LinearEquiv.toLinearMap_injective
    apply eA.ext
    intro i
    have hχi : χA i a = 1 := ha (χA i) (Finset.mem_image_of_mem χA (Finset.mem_univ i))
    show ρA a (eA i) = ρA 1 (eA i)
    rw [heA a i, hχi, Units.val_one, one_smul, map_one]
    rfl
  have hSchar_iff : ∀ ψ : A →* Kˣ, ψ ∈ Schar ↔ weightSpace ρA ψ ≠ ⊥ := by
    intro ψ
    constructor
    · intro hψ hbot
      rcases Finset.mem_image.mp hψ with ⟨i, _, rfl⟩
      have hmem : eA i ∈ weightSpace ρA (χA i) := fun a => heA a i
      rw [hbot, Submodule.mem_bot] at hmem
      exact eA.ne_zero i hmem
    · intro hne
      by_contra hnot
      have hex : ∃ v ∈ weightSpace ρA ψ, v ≠ 0 := by
        by_contra h
        push Not at h
        exact hne ((Submodule.eq_bot_iff _).mpr h)
      obtain ⟨v, hvW, hv0⟩ := hex
      let f : (A →* Kˣ) → V := fun φ =>
        if φ = ψ then -v
        else ∑ i : Fin (Module.finrank K V), if χA i = φ then eA.repr v i • eA i else 0
      let s : Finset (A →* Kˣ) := insert ψ Schar
      have hf_mem : ∀ φ ∈ s, f φ ∈ weightSpace ρA φ := by
        intro φ _
        dsimp [f]
        split_ifs with h
        · subst h; exact (weightSpace ρA φ).neg_mem hvW
        · refine (weightSpace ρA φ).sum_mem fun i _ => ?_
          split_ifs with hi
          · subst hi
            exact (weightSpace ρA (χA i)).smul_mem _ (fun a => heA a i)
          · exact (weightSpace ρA φ).zero_mem
      have hf_sum : ∑ φ ∈ s, f φ = 0 := by
        rw [Finset.sum_insert hnot]
        have h1 : f ψ = -v := by simp [f]
        have h2 : ∑ φ ∈ Schar, f φ = v := by
          have hne_s : ∀ φ ∈ Schar, f φ =
              ∑ i : Fin (Module.finrank K V), if χA i = φ then eA.repr v i • eA i else 0 :=
            fun φ hφ => by
              dsimp [f]
              split_ifs with h
              · exact (hnot (h ▸ hφ)).elim
              · rfl
          rw [Finset.sum_congr rfl hne_s, Finset.sum_comm]
          have hinner : ∀ i : Fin (Module.finrank K V),
              (∑ φ ∈ Schar, if χA i = φ then eA.repr v i • eA i else 0) = eA.repr v i • eA i := by
            intro i
            rw [Finset.sum_ite_eq]
            split_ifs with h
            · rfl
            · exact (h (Finset.mem_image_of_mem χA (Finset.mem_univ i))).elim
          simp_rw [hinner]
          exact eA.sum_repr v
        rw [h1, h2, neg_add_cancel]
      have hzero := weightSpace_sum_eq_zero ρA s f hf_mem hf_sum ψ (Finset.mem_insert_self _ _)
      simp only [f, ↓reduceIte, neg_eq_zero] at hzero
      exact hv0 hzero
  -- Action of `Gaut = normalizerAutImage P` on `Schar` and on `P ⧸ A`
  let Gaut := normalizerAutImage P
  have hA_aut : ∀ α : MulAut P, ∀ a : A, (α a.1 : P) ∈ A := fun α a => by
    have h := hA_char.fixed α.symm
    have hmem : α a.1 ∈ A.comap α.symm.toMonoidHom := by
      change α.symm (α a.1) ∈ A
      simp [a.2]
    rwa [h] at hmem
  let restrictA : MulAut P →* MulAut A :=
    { toFun := fun α =>
        { toFun := fun a => ⟨α a.1, hA_aut α a⟩
          invFun := fun a => ⟨α.symm a.1, hA_aut α.symm a⟩
          left_inv := fun a => by ext; simp
          right_inv := fun a => by ext; simp
          map_mul' := fun a b => by ext; simp }
      map_one' := by ext a; simp
      map_mul' := fun α β => by ext a; simp }
  have hGaut_Schar : ∀ α : Gaut, ∀ ψ ∈ Schar, ψ.comp (restrictA α.1).symm.toMonoidHom ∈ Schar := by
    intro α ψ hψ
    rcases α.2 with ⟨g, hg⟩
    rw [hSchar_iff] at hψ ⊢
    intro hbot
    apply hψ
    rw [Submodule.eq_bot_iff]
    intro v hv
    have hgv : glToLin g.1 v ∈ weightSpace ρA (ψ.comp (restrictA α.1).symm.toMonoidHom) := by
      intro a
      show glToLin a.1.1 (glToLin g.1 v) =
        (ψ ((restrictA α.1).symm a) : K) • glToLin g.1 v
      have hconj : ((restrictA α.1).symm a).1.1 = g.1⁻¹ * a.1.1 * g.1 := by
        have h1 : α.1.symm a.1 = (normalizerAutHom P g).symm a.1 := by rw [← hg]
        exact congrArg Subtype.val h1
      have hact : glToLin a.1.1 (glToLin g.1 v) =
          glToLin g.1 (glToLin (g.1⁻¹ * a.1.1 * g.1) v) := by
        change (glToLin a.1.1 * glToLin g.1) v = (glToLin g.1 * glToLin (g.1⁻¹ * a.1.1 * g.1)) v
        rw [← map_mul, ← map_mul]
        congr 2
        group
      rw [hact, ← hconj]
      have hv_eq : ρA ((restrictA α.1).symm a) v = (ψ ((restrictA α.1).symm a) : K) • v :=
        hv ((restrictA α.1).symm a)
      change glToLin g.1 (ρA ((restrictA α.1).symm a) v) = _
      rw [hv_eq, map_smul]
    rw [hbot, Submodule.mem_bot] at hgv
    exact (glToLin g.1).injective (by simpa using hgv)
  let actSchar : Gaut →* Equiv.Perm Schar :=
    { toFun := fun α =>
        { toFun := fun ψ => ⟨ψ.1.comp (restrictA α.1).symm.toMonoidHom, hGaut_Schar α ψ.1 ψ.2⟩
          invFun := fun ψ => ⟨ψ.1.comp (restrictA α.1).toMonoidHom, by
            have := hGaut_Schar α⁻¹ ψ.1 ψ.2
            have hinv : (restrictA (α⁻¹ : Gaut).1).symm = restrictA α.1 := by
              change (restrictA α.1⁻¹).symm = restrictA α.1
              rw [map_inv]
              rfl
            simpa [hinv] using this⟩
          left_inv := fun ψ => by ext a; simp
          right_inv := fun ψ => by ext a; simp }
      map_one' := by
        ext ψ a
        change (ψ.1 ((restrictA (1 : MulAut P)).symm a) : K) = (ψ.1 a : K)
        have h1 : (restrictA (1 : MulAut P)).symm a = a := by ext; rfl
        rw [h1]
      map_mul' := fun α β => by
        ext ψ a
        change (ψ.1 ((restrictA (α.1 * β.1)).symm a) : K) =
          (ψ.1 ((restrictA β.1).symm ((restrictA α.1).symm a)) : K)
        congr 2 }
  -- `A.Normal` from `A.Characteristic`
  have hA_norm : A.Normal := by
    constructor
    intro a ha g
    exact hA_aut (MulAut.conj g) ⟨a, ha⟩
  have : Fintype (P ⧸ A) := QuotientGroup.fintype A
  let actQuot : Gaut →* Equiv.Perm (P ⧸ A) :=
    { toFun := fun α =>
        { toFun := QuotientGroup.map A A α.1.toMonoidHom (fun x hx => by
            change α.1 x ∈ A; exact hA_aut α.1 ⟨x, hx⟩)
          invFun := QuotientGroup.map A A α.1.symm.toMonoidHom (fun x hx => by
            change α.1.symm x ∈ A; exact hA_aut α.1.symm ⟨x, hx⟩)
          left_inv := fun q => by
            obtain ⟨x, rfl⟩ := QuotientGroup.mk_surjective q
            change QuotientGroup.mk (α.1.symm (α.1 x)) = QuotientGroup.mk x
            simp
          right_inv := fun q => by
            obtain ⟨x, rfl⟩ := QuotientGroup.mk_surjective q
            change QuotientGroup.mk (α.1 (α.1.symm x)) = QuotientGroup.mk x
            simp }
      map_one' := by
        ext q
        obtain ⟨x, rfl⟩ := QuotientGroup.mk_surjective q
        rfl
      map_mul' := fun α β => by
        ext q
        obtain ⟨x, rfl⟩ := QuotientGroup.mk_surjective q
        rfl }
  let Φ : Gaut →* Equiv.Perm Schar × Equiv.Perm (P ⧸ A) := actSchar.prod actQuot
  -- Kernel `Φ.ker` embeds as a group homomorphism into `P → A`
  have hker_fixA : ∀ α : Φ.ker, ∀ a : A, α.1.1 a.1 = a.1 := by
    intro α a
    have hS : actSchar α.1 = 1 := (Prod.ext_iff.mp (MonoidHom.mem_ker.mp α.2)).1
    have hsep : ∀ ψ ∈ Schar, ψ ((restrictA α.1.1).symm a * a⁻¹) = 1 := by
      intro ψ hψ
      have hψeq := congrArg (fun e : Equiv.Perm Schar => (e ⟨ψ, hψ⟩).1 a) hS
      change ψ ((restrictA α.1.1).symm a) = ψ a at hψeq
      rw [map_mul, map_inv, hψeq, mul_inv_cancel]
    have h1 : (restrictA α.1.1).symm a * a⁻¹ = 1 := hSchar_sep _ hsep
    have h2 : (restrictA α.1.1).symm a = a := mul_inv_eq_one.mp h1
    have h3 := congrArg (restrictA α.1.1) h2
    simpa [restrictA] using (congrArg Subtype.val h3).symm
  have hker_quot : ∀ α : Φ.ker, ∀ x : P, α.1.1 x * x⁻¹ ∈ A := by
    intro α x
    have hQ : actQuot α.1 = 1 := (Prod.ext_iff.mp (MonoidHom.mem_ker.mp α.2)).2
    have hqx := congrArg (fun e : Equiv.Perm (P ⧸ A) => e (QuotientGroup.mk x)) hQ
    have hmk : (QuotientGroup.mk (α.1.1 x) : P ⧸ A) = QuotientGroup.mk x := hqx
    have hmem : x⁻¹ * α.1.1 x ∈ A := QuotientGroup.eq.mp hmk.symm
    have hnorm := hA_norm.conj_mem (x⁻¹ * α.1.1 x) hmem x
    simpa [mul_assoc] using hnorm
  let θ : Φ.ker →* (P → A) :=
    { toFun := fun α x => ⟨α.1.1 x * x⁻¹, hker_quot α x⟩
      map_one' := by
        funext x
        apply Subtype.ext
        show (1 : MulAut P) x * x⁻¹ = 1
        simp
      map_mul' := fun α β => by
        funext x
        apply Subtype.ext
        show α.1.1 (β.1.1 x) * x⁻¹ = (α.1.1 x * x⁻¹) * (β.1.1 x * x⁻¹)
        have hβx : β.1.1 x * x⁻¹ ∈ A := hker_quot β x
        have hfix := hker_fixA α ⟨β.1.1 x * x⁻¹, hβx⟩
        have hcomm : (β.1.1 x * x⁻¹) * (α.1.1 x * x⁻¹) = (α.1.1 x * x⁻¹) * (β.1.1 x * x⁻¹) :=
          congrArg Subtype.val (hA_abelian ⟨β.1.1 x * x⁻¹, hβx⟩ ⟨α.1.1 x * x⁻¹, hker_quot α x⟩)
        calc α.1.1 (β.1.1 x) * x⁻¹
            = α.1.1 ((β.1.1 x * x⁻¹) * x) * x⁻¹ := by congr 2; group
          _ = α.1.1 (β.1.1 x * x⁻¹) * α.1.1 x * x⁻¹ := by rw [map_mul]
          _ = (β.1.1 x * x⁻¹) * (α.1.1 x * x⁻¹) := by rw [hfix, mul_assoc]
          _ = (α.1.1 x * x⁻¹) * (β.1.1 x * x⁻¹) := hcomm }
  have hθ_inj : Function.Injective θ := by
    intro α β h
    apply Subtype.ext
    apply Subtype.ext
    exact MulEquiv.ext fun x => mul_right_cancel (congrArg (fun f : P → A => (f x).1) h)
  have hPA_pg : IsPGroup p (P → A) := by
    intro f
    obtain ⟨k, hk⟩ := hA_pg.exists_card_eq
    refine ⟨k, ?_⟩
    funext x
    have hdvd : orderOf (f x) ∣ Nat.card A := orderOf_dvd_natCard (f x)
    rw [hk] at hdvd
    exact orderOf_dvd_iff_pow_eq_one.mp hdvd
  have hker_pg : IsPGroup p Φ.ker := hPA_pg.of_injective θ hθ_inj
  -- Conclude: `|Gaut| = |Φ.ker| * |Φ.range|`, and `|Φ.ker| = p^k`
  obtain ⟨k, hk⟩ := hker_pg.exists_card_eq
  have hcard_mul : Nat.card Gaut = p ^ k * Nat.card Φ.range := by
    have h1 := Subgroup.index_mul_card Φ.ker
    have hidx : Φ.ker.index = Nat.card Φ.range := by
      rw [Subgroup.index, Nat.card_congr (QuotientGroup.quotientKerEquivRange Φ).toEquiv]
    rw [hidx, hk, mul_comm] at h1
    exact h1.symm
  rw [hcard_mul, primeToPPart_mul_pow (Nat.ne_of_gt Nat.card_pos)]
  calc primeToPPart p (Nat.card Φ.range)
      ≤ Nat.card Φ.range := primeToPPart_le _ _
    _ ≤ Nat.card (Equiv.Perm Schar × Equiv.Perm (P ⧸ A)) := Subgroup.card_le_card_group Φ.range
    _ = Schar.card.factorial * A.index.factorial := by
        rw [Nat.card_eq_fintype_card, Fintype.card_prod, Fintype.card_perm, Fintype.card_perm,
          Fintype.card_coe]
        have hq : Fintype.card (P ⧸ A) = A.index := by
          rw [← Nat.card_eq_fintype_card]; rfl
        rw [hq]
    _ ≤ n.factorial * (n.factorial ^ 2).factorial :=
        Nat.mul_le_mul (Nat.factorial_le hSchar_card) (Nat.factorial_le hA_idx)
    _ = tameBound n := rfl

end

end IntegralMTBrauer
