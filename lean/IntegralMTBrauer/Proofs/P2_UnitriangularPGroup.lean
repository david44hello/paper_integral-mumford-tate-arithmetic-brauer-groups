-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import IntegralMTBrauer.Defs.GroupTheory

import Mathlib.GroupTheory.PGroup
import Mathlib.GroupTheory.Nilpotent
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.LinearAlgebra.Quotient.Basic
import Mathlib.Algebra.CharP.Lemmas
import Mathlib.Data.Nat.Choose.Dvd
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic

namespace IntegralMTBrauer

section UnitriangularPGroupHelpers

/-! ### Part 1: Strictly upper triangular filtration of matrices -/

/-- A matrix `N` has strict upper depth `k` if `N i j = 0` whenever `j.val < i.val + k`.
For `k = 0`, this means upper triangular; for `k = 1`, strictly upper triangular;
for `k ≥ n`, `N = 0`. -/
private def IsStrictUpper {n : ℕ} {R : Type*} [Zero R] (k : ℕ)
    (N : Matrix (Fin n) (Fin n) R) : Prop :=
  ∀ i j : Fin n, j.val < i.val + k → N i j = 0

private lemma isStrictUpper_zero_mat {n : ℕ} {R : Type*} [Zero R] (k : ℕ) :
    IsStrictUpper k (0 : Matrix (Fin n) (Fin n) R) :=
  fun _ _ _ => rfl

private lemma isStrictUpper_add {n : ℕ} {R : Type*} [AddZeroClass R] {k : ℕ}
    {A B : Matrix (Fin n) (Fin n) R} (hA : IsStrictUpper k A) (hB : IsStrictUpper k B) :
    IsStrictUpper k (A + B) := fun i j hij => by
  simp [hA i j hij, hB i j hij]

private lemma isStrictUpper_neg {n : ℕ} {R : Type*} [AddGroup R] {k : ℕ}
    {A : Matrix (Fin n) (Fin n) R} (hA : IsStrictUpper k A) :
    IsStrictUpper k (-A) := fun i j hij => by
  simp [hA i j hij]

private lemma isStrictUpper_sub {n : ℕ} {R : Type*} [AddGroup R] {k : ℕ}
    {A B : Matrix (Fin n) (Fin n) R} (hA : IsStrictUpper k A) (hB : IsStrictUpper k B) :
    IsStrictUpper k (A - B) := fun i j hij => by
  simp [hA i j hij, hB i j hij]

private lemma isStrictUpper_mono {n : ℕ} {R : Type*} [Zero R] {a b : ℕ} (hab : a ≤ b)
    {A : Matrix (Fin n) (Fin n) R} (hA : IsStrictUpper b A) :
    IsStrictUpper a A := fun i j hij =>
  hA i j (by omega)

private lemma isStrictUpper_mul {n : ℕ} {R : Type*} [Semiring R] {a b : ℕ}
    {A B : Matrix (Fin n) (Fin n) R} (hA : IsStrictUpper a A) (hB : IsStrictUpper b B) :
    IsStrictUpper (a + b) (A * B) := by
  intro i j hij
  rw [Matrix.mul_apply]
  refine Finset.sum_eq_zero fun m _ => ?_
  by_cases hm : m.val < i.val + a
  · rw [hA i m hm, zero_mul]
  · have hmj : j.val < m.val + b := by omega
    rw [hB m j hmj, mul_zero]

private lemma isStrictUpper_pow {n : ℕ} {R : Type*} [Semiring R] {a : ℕ}
    {A : Matrix (Fin n) (Fin n) R} (hA : IsStrictUpper a A) :
    ∀ k : ℕ, IsStrictUpper (k * a) (A ^ k)
  | 0 => by
    intro i j hij
    simp only [Nat.zero_mul, add_zero] at hij
    have hne : i ≠ j := fun h => by subst h; omega
    simp [hne]
  | k + 1 => by
    rw [pow_succ, Nat.succ_mul]
    exact isStrictUpper_mul (isStrictUpper_pow hA k) hA

private lemma isStrictUpper_eq_zero {n : ℕ} {R : Type*} [Zero R] {k : ℕ}
    (hk : n ≤ k) {A : Matrix (Fin n) (Fin n) R} (hA : IsStrictUpper k A) :
    A = 0 := by
  ext i j
  exact hA i j (by omega)

private lemma isStrictUpper_one_sub_iff {n : ℕ} {R : Type*} [CommRing R]
    (M : Matrix (Fin n) (Fin n) R) :
    IsUpperUnitriangular M ↔ IsStrictUpper 1 (M - 1) := by
  constructor
  · rintro ⟨hdiag, hlow⟩ i j hij
    rw [Matrix.sub_apply]
    by_cases h : i = j
    · subst h; simp [hdiag i]
    · have hlt : j < i := by
        change j.val < i.val
        have hne : i.val ≠ j.val := fun heq => h (Fin.ext heq)
        omega
      rw [hlow i j hlt, Matrix.one_apply_ne h, sub_zero]
  · intro h
    constructor
    · intro i
      have h0 := h i i (by omega)
      rw [Matrix.sub_apply, Matrix.one_apply_eq, sub_eq_zero] at h0
      exact h0
    · intro i j hij
      have h0 := h i j (by
        have : j.val < i.val := hij
        omega)
      have hne : i ≠ j := ne_of_gt hij
      rw [Matrix.sub_apply, Matrix.one_apply_ne hne, sub_zero] at h0
      exact h0

/-- The inverse of `1 + N` (when `N` is strictly upper triangular of depth `k ≥ 1`) is given by
the finite Neumann series `∑_{r < n} (-N)^r`, which is also `1` plus a depth-`k` matrix. -/
private lemma isStrictUpper_inv_sub_one {n : ℕ} {R : Type*} [CommRing R] {k : ℕ} (hk : 1 ≤ k)
    (g : Matrix.GeneralLinearGroup (Fin n) R) (hg : IsStrictUpper k (g.val - 1)) :
    IsStrictUpper k (g.inv - 1) := by
  let N : Matrix (Fin n) (Fin n) R := g.val - 1
  have hN1 : IsStrictUpper 1 N := isStrictUpper_mono hk hg
  have hNn : (-N) ^ n = 0 := by
    refine isStrictUpper_eq_zero (k := n * 1) (by omega) ?_
    exact isStrictUpper_pow (isStrictUpper_neg hN1) n
  let S : Matrix (Fin n) (Fin n) R := ∑ r ∈ Finset.range n, (-N) ^ r
  have hmul : g.val * S = 1 := by
    have hg_eq : g.val = 1 - (-N) := by dsimp [N]; abel
    rw [hg_eq]
    dsimp [S]
    have hgeom : (1 - (-N)) * ∑ r ∈ Finset.range n, (-N) ^ r = 1 - (-N) ^ n := by
      suffices h : ∀ m : ℕ, (1 - (-N)) * ∑ r ∈ Finset.range m, (-N) ^ r = 1 - (-N) ^ m from h n
      intro m
      induction m with
      | zero => simp
      | succ m ih =>
        rw [Finset.sum_range_succ, mul_add, ih, sub_mul, one_mul, ← pow_succ']
        abel
    rw [hgeom, hNn, sub_zero]
  have hinv_eq : g.inv = S := by
    calc g.inv = g.inv * 1 := (Matrix.mul_one _).symm
      _ = g.inv * (g.val * S) := by rw [hmul]
      _ = (g.inv * g.val) * S := (Matrix.mul_assoc _ _ _).symm
      _ = 1 * S := by rw [g.inv_val]
      _ = S := Matrix.one_mul _
  rw [hinv_eq]
  -- `S - 1 = (-N) * ∑_{r < n - 1} (-N)^r`, or directly by `Finset.sum_range_succ'`
  by_cases hn0 : n = 0
  · subst hn0; intro i; exact Fin.elim0 i
  · obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn0
    dsimp [S]
    rw [Finset.sum_range_succ', pow_zero, add_sub_cancel_right]
    refine fun i j hij => ?_
    rw [Matrix.sum_apply]
    refine Finset.sum_eq_zero fun r _ => ?_
    have hpow : IsStrictUpper ((r + 1) * k) ((-N) ^ (r + 1)) :=
      isStrictUpper_pow (isStrictUpper_neg hg) (r + 1)
    have hle : k ≤ (r + 1) * k := Nat.le_mul_of_pos_left k (Nat.succ_pos r)
    exact isStrictUpper_mono hle hpow i j hij

/-- The subgroup `U_k(R) ≤ GL_n(R)` of matrices `M` with `IsStrictUpper k (M - 1)` for `k ≥ 1`. -/
private def unitriangDepthSubgroup {n : ℕ} {R : Type*} [CommRing R] (k : ℕ) (hk : 1 ≤ k) :
    Subgroup (Matrix.GeneralLinearGroup (Fin n) R) where
  carrier := { g | IsStrictUpper k (g.val - 1) }
  one_mem' := by
    change IsStrictUpper k ((1 : Matrix (Fin n) (Fin n) R) - 1)
    rw [sub_self]
    exact isStrictUpper_zero_mat k
  mul_mem' := fun {a b} ha hb => by
    change IsStrictUpper k (a.val * b.val - 1)
    have hdecomp : a.val * b.val - 1 = (a.val - 1) + (b.val - 1) + (a.val - 1) * (b.val - 1) := by
      noncomm_ring
    rw [hdecomp]
    refine isStrictUpper_add (isStrictUpper_add ha hb) ?_
    exact isStrictUpper_mono (by omega : k ≤ k + k) (isStrictUpper_mul ha hb)
  inv_mem' := fun {a} ha => by
    change IsStrictUpper k (a.inv - 1)
    exact isStrictUpper_inv_sub_one hk a ha

/-- Commutator of a depth-`a` matrix and a depth-`b` matrix has depth `a + b`. -/
private lemma commutator_mem_unitriangDepth {n : ℕ} {R : Type*} [CommRing R]
    {a b : ℕ} (ha1 : 1 ≤ a) (hb1 : 1 ≤ b)
    {g h : Matrix.GeneralLinearGroup (Fin n) R}
    (hg : g ∈ unitriangDepthSubgroup a ha1) (hh : h ∈ unitriangDepthSubgroup b hb1) :
    g * h * g⁻¹ * h⁻¹ ∈ unitriangDepthSubgroup (a + b) (by omega) := by
  change IsStrictUpper (a + b) ((g * h * g⁻¹ * h⁻¹).val - 1)
  let X : Matrix (Fin n) (Fin n) R := g.val - 1
  let Y : Matrix (Fin n) (Fin n) R := h.val - 1
  have hX : IsStrictUpper a X := hg
  have hY : IsStrictUpper b Y := hh
  have hg_inv : IsStrictUpper 0 g.inv := by
    have h1 : IsStrictUpper a (g.inv - 1) := isStrictUpper_inv_sub_one ha1 g hg
    have h1' : IsStrictUpper 0 (g.inv - 1) := isStrictUpper_mono (Nat.zero_le a) h1
    have hone : IsStrictUpper 0 (1 : Matrix (Fin n) (Fin n) R) := by
      intro i j hij
      simp only [add_zero] at hij
      exact Matrix.one_apply_ne (ne_of_gt hij)
    have heq : g.inv = (g.inv - 1) + 1 := by abel
    rw [heq]
    exact isStrictUpper_add h1' hone
  have hh_inv : IsStrictUpper 0 h.inv := by
    have h1 : IsStrictUpper b (h.inv - 1) := isStrictUpper_inv_sub_one hb1 h hh
    have h1' : IsStrictUpper 0 (h.inv - 1) := isStrictUpper_mono (Nat.zero_le b) h1
    have hone : IsStrictUpper 0 (1 : Matrix (Fin n) (Fin n) R) := by
      intro i j hij
      simp only [add_zero] at hij
      exact Matrix.one_apply_ne (ne_of_gt hij)
    have heq : h.inv = (h.inv - 1) + 1 := by abel
    rw [heq]
    exact isStrictUpper_add h1' hone
  have hcomm_eq : (g * h * g⁻¹ * h⁻¹).val - 1 = (X * Y - Y * X) * g.inv * h.inv := by
    have hval : (g * h * g⁻¹ * h⁻¹).val = g.val * h.val * g.inv * h.inv := rfl
    rw [hval]
    have hgh : g.val * h.val - h.val * g.val = X * Y - Y * X := by
      dsimp [X, Y]; noncomm_ring
    calc g.val * h.val * g.inv * h.inv - 1
        = g.val * h.val * g.inv * h.inv - h.val * g.val * g.inv * h.inv := by
          have hid : h.val * g.val * g.inv * h.inv = 1 := by
            calc h.val * g.val * g.inv * h.inv
                = h.val * (g.val * g.inv) * h.inv := by rw [Matrix.mul_assoc h.val g.val g.inv]
              _ = h.val * 1 * h.inv := by rw [g.val_inv]
              _ = h.val * h.inv := by rw [Matrix.mul_one]
              _ = 1 := h.val_inv
          rw [hid]
      _ = (g.val * h.val - h.val * g.val) * g.inv * h.inv := by noncomm_ring
      _ = (X * Y - Y * X) * g.inv * h.inv := by rw [hgh]
  rw [hcomm_eq]
  have hXY : IsStrictUpper (a + b) (X * Y - Y * X) :=
    isStrictUpper_sub (isStrictUpper_mul hX hY) (by rw [add_comm]; exact isStrictUpper_mul hY hX)
  have h1 : IsStrictUpper ((a + b) + 0) ((X * Y - Y * X) * g.inv) := isStrictUpper_mul hXY hg_inv
  have h2 : IsStrictUpper (((a + b) + 0) + 0) ((X * Y - Y * X) * g.inv * h.inv) :=
    isStrictUpper_mul h1 hh_inv
  simpa using h2

/-! ### Part 2: Every `p`-subgroup of `GL_n(F_p)` is conjugate into upper unitriangular matrices -/

/-- A finite `p`-group acting linearly on a nontrivial finite-dimensional `F_p`-vector space has a
nonzero fixed vector. -/
private lemma exists_nonzero_fixed_vector
    {p : ℕ} [Fact p.Prime] {V G : Type*}
    [AddCommGroup V] [Module (ZMod p) V] [Module.Finite (ZMod p) V] [Nontrivial V]
    [Group G] [Fintype G] (hG : IsPGroup p G)
    (ρ : G →* (V ≃ₗ[ZMod p] V)) :
    ∃ v : V, v ≠ 0 ∧ ∀ g : G, ρ g v = v := by
  classical
  have hp : Nat.Prime p := Fact.out
  have : Finite V := Module.finite_of_finite (ZMod p)
  have : Fintype V := Fintype.ofFinite V
  let _ : MulAction G V :=
    { smul := fun g v => ρ g v
      one_smul := fun v => by show ρ 1 v = v; rw [map_one]; rfl
      mul_smul := fun g₁ g₂ v => by show ρ (g₁ * g₂) v = ρ g₁ (ρ g₂ v); rw [map_mul]; rfl }
  have hmod : Fintype.card V ≡ Fintype.card (MulAction.fixedPoints G V) [MOD p] := by
    simpa [Nat.card_eq_fintype_card] using IsPGroup.card_modEq_card_fixedPoints hG V
  have hcardV : p ∣ Fintype.card V := by
    have hpos : 0 < Module.finrank (ZMod p) V := Module.finrank_pos
    have hcard : Fintype.card V = (Fintype.card (ZMod p)) ^ Module.finrank (ZMod p) V := by
      have e := Module.finBasis (ZMod p) V
      rw [Fintype.card_congr e.equivFun.toEquiv, Fintype.card_pi, Finset.prod_const, Finset.card_univ,
        Fintype.card_fin]
    rw [hcard, ZMod.card]
    exact dvd_pow_self p (Nat.ne_of_gt hpos)
  have hcardFix_dvd : p ∣ Fintype.card (MulAction.fixedPoints G V) :=
    (Nat.ModEq.dvd_iff hmod dvd_rfl).mp hcardV
  have h0_mem : (0 : V) ∈ MulAction.fixedPoints G V := fun g => map_zero (ρ g)
  have hcardFix_pos : 0 < Fintype.card (MulAction.fixedPoints G V) :=
    Fintype.card_pos_iff.mpr ⟨⟨0, h0_mem⟩⟩
  have hcardFix_ge : 2 ≤ Fintype.card (MulAction.fixedPoints G V) := by
    have hle : p ≤ Fintype.card (MulAction.fixedPoints G V) :=
      Nat.le_of_dvd hcardFix_pos hcardFix_dvd
    have hp2 : 2 ≤ p := hp.two_le
    omega
  have hnt : Nontrivial (MulAction.fixedPoints G V) :=
    Fintype.one_lt_card_iff_nontrivial.mp (by omega)
  obtain ⟨⟨v, hv⟩, hne⟩ := exists_ne (⟨0, h0_mem⟩ : MulAction.fixedPoints G V)
  exact ⟨v, fun h0 => hne (Subtype.ext h0), fun g => hv g⟩

/-- Every linear representation of a finite `p`-group on a `d`-dimensional `F_p`-vector space
admits a basis in which every element acts by an upper unitriangular matrix. -/
private lemma exists_unitriangular_basis
    {p : ℕ} [Fact p.Prime] :
    ∀ d : ℕ, ∀ {V : Type*} [AddCommGroup V] [Module (ZMod p) V] [Module.Finite (ZMod p) V]
      (_ : Module.finrank (ZMod p) V = d)
      {G : Type*} [Group G] [Fintype G] (_ : IsPGroup p G)
      (ρ : G →* (V ≃ₗ[ZMod p] V)),
      ∃ b : Module.Basis (Fin d) (ZMod p) V,
        ∀ g : G, IsUpperUnitriangular (LinearMap.toMatrix b b (ρ g).toLinearMap) := by
  classical
  intro d
  induction d with
  | zero =>
    intro V _ _ _ hd G _ _ _ _
    have : Subsingleton V := Module.finrank_zero_iff.mp hd
    refine ⟨(Module.Basis.empty (ι := Empty) V).reindex (Equiv.equivOfIsEmpty Empty (Fin 0)),
      fun _ => ⟨fun i => Fin.elim0 i, fun i => Fin.elim0 i⟩⟩
  | succ d ih =>
    intro V _ _ _ hd G _ _ hG ρ
    have hVpos : 0 < Module.finrank (ZMod p) V := by omega
    have : Nontrivial V := Module.nontrivial_of_finrank_pos hVpos
    obtain ⟨v₀, hv₀, hv₀_fix⟩ := exists_nonzero_fixed_vector hG ρ
    let L : Submodule (ZMod p) V := (ZMod p) ∙ v₀
    have hLinv : ∀ g : G, ∀ v ∈ L, ρ g v ∈ L := by
      intro g v hv
      rw [Submodule.mem_span_singleton] at hv ⊢
      rcases hv with ⟨c, rfl⟩
      exact ⟨c, by rw [map_smul, hv₀_fix g]⟩
    let Q := V ⧸ L
    have hQrank : Module.finrank (ZMod p) Q = d := by
      have h1 := Submodule.finrank_quotient_add_finrank L
      have hL : Module.finrank (ZMod p) L = 1 := finrank_span_singleton hv₀
      dsimp [Q]
      omega
    let ρQ : G →* (Q ≃ₗ[ZMod p] Q) :=
      { toFun := fun g =>
          LinearEquiv.ofLinearMap
            (Submodule.mapQ L L (ρ g).toLinearMap (fun v hv => hLinv g v hv))
            (Submodule.mapQ L L (ρ g⁻¹).toLinearMap (fun v hv => hLinv g⁻¹ v hv))
            (by
              ext v
              change Submodule.Quotient.mk (ρ g (ρ g⁻¹ v)) = Submodule.Quotient.mk v
              have : ρ g (ρ g⁻¹ v) = (ρ g * ρ g⁻¹) v := rfl
              rw [this, ← map_mul, mul_inv_cancel, map_one]; rfl)
            (by
              ext v
              change Submodule.Quotient.mk (ρ g⁻¹ (ρ g v)) = Submodule.Quotient.mk v
              have : ρ g⁻¹ (ρ g v) = (ρ g⁻¹ * ρ g) v := rfl
              rw [this, ← map_mul, inv_mul_cancel, map_one]; rfl)
        map_one' := by
          ext q
          obtain ⟨v, rfl⟩ := Submodule.Quotient.mk_surjective L q
          change Submodule.Quotient.mk (ρ 1 v) = Submodule.Quotient.mk v
          rw [map_one]; rfl
        map_mul' := fun g₁ g₂ => by
          ext q
          obtain ⟨v, rfl⟩ := Submodule.Quotient.mk_surjective L q
          change Submodule.Quotient.mk (ρ (g₁ * g₂) v) = Submodule.Quotient.mk (ρ g₁ (ρ g₂ v))
          rw [map_mul]; rfl }
    obtain ⟨bQ, hbQ⟩ := ih hQrank hG ρQ
    -- Lift `bQ` to vectors `u : Fin d → V`
    choose u hu using fun k : Fin d => Submodule.Quotient.mk_surjective L (bQ k)
    let vVec : Fin (d + 1) → V := Fin.cons v₀ u
    have hvVec_li : LinearIndependent (ZMod p) vVec := by
      rw [Fintype.linearIndependent_iff]
      intro c hc
      have hq : ∑ k : Fin d, c k.succ • bQ k = 0 := by
        have hmk := congrArg L.mkQ hc
        rw [map_zero, map_sum, Fin.sum_univ_succ] at hmk
        have h0 : L.mkQ (c 0 • vVec 0) = 0 := by
          rw [map_smul, show vVec 0 = v₀ from rfl,
            Submodule.mkQ_apply, (Submodule.Quotient.mk_eq_zero L).mpr (Submodule.mem_span_singleton_self v₀),
            smul_zero]
        rw [h0, zero_add] at hmk
        simpa [vVec, hu] using hmk
      have hsucc : ∀ k : Fin d, c k.succ = 0 := fun k =>
        Fintype.linearIndependent_iff.mp bQ.linearIndependent (fun k => c k.succ) hq k
      intro i
      refine Fin.cases ?_ hsucc i
      rw [Fin.sum_univ_succ] at hc
      have hrest : ∑ k : Fin d, c k.succ • vVec k.succ = 0 :=
        Finset.sum_eq_zero fun k _ => by rw [hsucc k, zero_smul]
      rw [hrest, add_zero] at hc
      exact (smul_eq_zero.mp hc).resolve_right hv₀
    let b : Module.Basis (Fin (d + 1)) (ZMod p) V :=
      basisOfLinearIndependentOfCardEqFinrank hvVec_li (by simp [hd])
    have hb_eq : ∀ i, b i = vVec i := fun i => by simp [b]
    refine ⟨b, fun g => ?_⟩
    -- Check `toMatrix b b (ρ g)` is upper unitriangular
    have hcol0 : ∀ i : Fin (d + 1),
        LinearMap.toMatrix b b (ρ g).toLinearMap i 0 = if i = 0 then 1 else 0 := by
      intro i
      rw [LinearMap.toMatrix_apply, LinearEquiv.coe_coe, hb_eq 0]
      change b.repr (ρ g v₀) i = _
      rw [hv₀_fix g, ← show b 0 = v₀ from hb_eq 0, Module.Basis.repr_self, Finsupp.single_apply]
      by_cases h : i = 0
      · simp [h]
      · simp [h, Ne.symm h]
    have hcol_succ : ∀ (k : Fin d) (l : Fin d),
        LinearMap.toMatrix b b (ρ g).toLinearMap l.succ k.succ =
          LinearMap.toMatrix bQ bQ (ρQ g).toLinearMap l k := by
      intro k l
      rw [LinearMap.toMatrix_apply, LinearMap.toMatrix_apply, LinearEquiv.coe_coe,
        LinearEquiv.coe_coe]
      have hrepr : ρ g (b k.succ) = ∑ i : Fin (d + 1), b.repr (ρ g (b k.succ)) i • b i :=
        (b.sum_repr (ρ g (b k.succ))).symm
      have hmk := congrArg L.mkQ hrepr
      rw [map_sum, Fin.sum_univ_succ] at hmk
      have h0 : L.mkQ (b.repr (ρ g (b k.succ)) 0 • b 0) = 0 := by
        rw [map_smul, hb_eq 0, show vVec 0 = v₀ from rfl, Submodule.mkQ_apply,
          (Submodule.Quotient.mk_eq_zero L).mpr (Submodule.mem_span_singleton_self v₀), smul_zero]
      rw [h0, zero_add] at hmk
      have hlhs : L.mkQ (ρ g (b k.succ)) = ρQ g (bQ k) := by
        rw [hb_eq k.succ]
        change Submodule.Quotient.mk (ρ g (u k)) = ρQ g (bQ k)
        rw [← hu k]
        rfl
      have hrhs : ∑ m : Fin d, L.mkQ (b.repr (ρ g (b k.succ)) m.succ • b m.succ) =
          ∑ m : Fin d, b.repr (ρ g (b k.succ)) m.succ • bQ m := by
        refine Finset.sum_congr rfl fun m _ => ?_
        rw [map_smul, hb_eq m.succ]
        change _ • Submodule.Quotient.mk (u m) = _
        rw [hu m]
      rw [hlhs, hrhs] at hmk
      have hcoeff := congrArg (fun q => bQ.repr q l) hmk
      rw [map_sum] at hcoeff
      simp only [map_smul, Module.Basis.repr_self, Finsupp.finsetSum_apply, Finsupp.smul_apply,
        Finsupp.single_apply, smul_eq_mul, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq',
        Finset.mem_univ, ↓reduceIte] at hcoeff
      exact hcoeff.symm
    constructor
    · intro i
      refine Fin.cases ?_ (fun k => ?_) i
      · simp [hcol0 0]
      · rw [hcol_succ k k]
        exact (hbQ g).1 k
    · intro i j
      refine Fin.cases ?_ (fun l => ?_) i
      · intro hij; exact (Fin.not_lt_zero j hij).elim
      · refine Fin.cases ?_ (fun k => ?_) j
        · intro _; simp [hcol0 l.succ]
        · intro hij
          rw [hcol_succ k l]
          exact (hbQ g).2 l k (Fin.succ_lt_succ_iff.mp hij)

end UnitriangularPGroupHelpers

@[expose] public section

/-- **Lemma 3.1 (Pure finite-group core)**:
Every `p`-subgroup `J ≤ GL_n(F_p)` for `1 ≤ n` and `p > max 2 n` has exponent dividing `p`
and nilpotency class at most `n - 1` (`J.lowerCentralSeries (n - 1) = ⊥`). -/
theorem p_subgroup_exponent_nilpotency
    {n p : ℕ} [Fact p.Prime] (hn : 1 ≤ n) (hp : max 2 n < p)
    (J : Subgroup (Matrix.GeneralLinearGroup (Fin n) (ZMod p)))
    (hJ : IsPGroup p J) :
    (∀ g : J, g ^ p = 1) ∧ J.lowerCentralSeries (n - 1) = ⊥ := by
  classical
  have hpPrime : Nat.Prime p := Fact.out
  have hnp : n < p := lt_of_le_of_lt (le_max_right 2 n) hp
  -- Faithful action of `J` on `V = Fin n → ZMod p`
  let V := Fin n → ZMod p
  let glToLin : Matrix.GeneralLinearGroup (Fin n) (ZMod p) →* (V ≃ₗ[ZMod p] V) :=
    { toFun := fun g =>
        LinearEquiv.ofLinearMap
          (Matrix.toLin' g.val) (Matrix.toLin' g.inv)
          (LinearMap.ext fun v => by
            change g.val.mulVec (g.inv.mulVec v) = v
            rw [Matrix.mulVec_mulVec, g.val_inv, Matrix.one_mulVec])
          (LinearMap.ext fun v => by
            change g.inv.mulVec (g.val.mulVec v) = v
            rw [Matrix.mulVec_mulVec, g.inv_val, Matrix.one_mulVec])
      map_one' := by
        ext v i
        change (1 : Matrix (Fin n) (Fin n) (ZMod p)).mulVec v i = v i
        rw [Matrix.one_mulVec]
      map_mul' := fun g₁ g₂ => by
        ext v i
        change (g₁.val * g₂.val).mulVec v i = g₁.val.mulVec (g₂.val.mulVec v) i
        rw [Matrix.mulVec_mulVec] }
  let ρJ : J →* (V ≃ₗ[ZMod p] V) := glToLin.comp J.subtype
  have hVrank : Module.finrank (ZMod p) V = n := Module.finrank_fin_fun (ZMod p)
  obtain ⟨b, hb⟩ := exists_unitriangular_basis n hVrank hJ ρJ
  -- Group hom `φ : J →* GL_n(ZMod p)` sending `g` to its matrix in basis `b`
  let matOf : (V ≃ₗ[ZMod p] V) → Matrix (Fin n) (Fin n) (ZMod p) :=
    fun f => LinearMap.toMatrix b b f.toLinearMap
  have hmat_one : matOf 1 = 1 := by
    dsimp [matOf]
    exact LinearMap.toMatrix_id (v₁ := b)
  have hmat_mul : ∀ f₁ f₂ : V ≃ₗ[ZMod p] V, matOf (f₁ * f₂) = matOf f₁ * matOf f₂ := fun f₁ f₂ => by
    dsimp [matOf]
    exact LinearMap.toMatrix_comp b b b f₁.toLinearMap f₂.toLinearMap
  let φ : J →* Matrix.GeneralLinearGroup (Fin n) (ZMod p) :=
    { toFun := fun g =>
        { val := matOf (ρJ g)
          inv := matOf (ρJ g⁻¹)
          val_inv := by rw [← hmat_mul, ← map_mul, mul_inv_cancel, map_one, hmat_one]
          inv_val := by rw [← hmat_mul, ← map_mul, inv_mul_cancel, map_one, hmat_one] }
      map_one' := by
        apply Units.ext
        change matOf (ρJ 1) = 1
        rw [map_one, hmat_one]
      map_mul' := fun g₁ g₂ => by
        apply Units.ext
        change matOf (ρJ (g₁ * g₂)) = matOf (ρJ g₁) * matOf (ρJ g₂)
        rw [map_mul, hmat_mul] }
  have hφ_inj : Function.Injective φ := by
    intro g₁ g₂ h
    have hmat : LinearMap.toMatrix b b (ρJ g₁).toLinearMap =
        LinearMap.toMatrix b b (ρJ g₂).toLinearMap := congrArg Units.val h
    have hlin : (ρJ g₁).toLinearMap = (ρJ g₂).toLinearMap :=
      (LinearMap.toMatrix b b).injective hmat
    apply Subtype.ext
    ext i j
    have hv := congrArg (fun f : V →ₗ[ZMod p] V => f (Pi.single j 1) i) hlin
    change g₁.1.val.mulVec (Pi.single j 1) i = g₂.1.val.mulVec (Pi.single j 1) i at hv
    simpa [Matrix.mulVec_single] using hv
  have hφ_unit : ∀ g : J, IsStrictUpper 1 ((φ g).val - 1) := fun g =>
    (isStrictUpper_one_sub_iff (φ g).val).mp (hb g)
  constructor
  · -- Part (a): `g ^ p = 1`
    intro g
    apply hφ_inj
    rw [map_pow, map_one]
    apply Units.ext
    change (φ g).val ^ p = 1
    let N : Matrix (Fin n) (Fin n) (ZMod p) := (φ g).val - 1
    have hN : IsStrictUpper 1 N := hφ_unit g
    have hNp : N ^ p = 0 := by
      refine isStrictUpper_eq_zero (k := p * 1) (by omega) ?_
      exact isStrictUpper_pow hN p
    have hdecomp : (φ g).val = 1 + N := by dsimp [N]; abel
    rw [hdecomp]
    have hcomm : Commute (1 : Matrix (Fin n) (Fin n) (ZMod p)) N := Commute.one_left N
    rw [hcomm.add_pow, Finset.sum_range_succ]
    have htop : (1 : Matrix (Fin n) (Fin n) (ZMod p)) ^ p * N ^ (p - p) *
        (p.choose p : Matrix (Fin n) (Fin n) (ZMod p)) = 1 := by
      simp [Nat.choose_self]
    rw [htop]
    have hbot : ∑ m ∈ Finset.range p,
        (1 : Matrix (Fin n) (Fin n) (ZMod p)) ^ m * N ^ (p - m) *
          (p.choose m : Matrix (Fin n) (Fin n) (ZMod p)) = 0 := by
      refine Finset.sum_eq_zero fun m hm => ?_
      rw [Finset.mem_range] at hm
      by_cases hm0 : m = 0
      · subst hm0
        simp [hNp]
      · have hdvd : p ∣ p.choose m := Nat.Prime.dvd_choose_self hpPrime hm0 hm
        have hzero_zmod : (p.choose m : ZMod p) = 0 :=
          (ZMod.natCast_eq_zero_iff _ p).mpr hdvd
        have hzero_mat : (p.choose m : Matrix (Fin n) (Fin n) (ZMod p)) = 0 := by
          ext i j
          rw [Matrix.natCast_apply]
          by_cases hij : i = j
          · subst hij; simp [hzero_zmod]
          · simp [hij]
        rw [hzero_mat, mul_zero]
    rw [hbot, zero_add]
  · -- Part (b): `J.lowerCentralSeries (n - 1) = ⊥`
    let filtSub (m : ℕ) : Subgroup (Matrix.GeneralLinearGroup (Fin n) (ZMod p)) :=
      { carrier := { g | ∃ hg : g ∈ J, φ ⟨g, hg⟩ ∈ unitriangDepthSubgroup (m + 1) (Nat.succ_pos m) }
        one_mem' := ⟨J.one_mem, by
          show φ 1 ∈ unitriangDepthSubgroup (m + 1) (Nat.succ_pos m)
          rw [map_one]
          exact (unitriangDepthSubgroup (m + 1) (Nat.succ_pos m)).one_mem⟩
        mul_mem' := fun {a b} ⟨haJ, ha⟩ ⟨hbJ, hb⟩ => ⟨J.mul_mem haJ hbJ, by
          have : (⟨a * b, J.mul_mem haJ hbJ⟩ : J) = ⟨a, haJ⟩ * ⟨b, hbJ⟩ := rfl
          rw [this, map_mul]
          exact (unitriangDepthSubgroup (m + 1) (Nat.succ_pos m)).mul_mem ha hb⟩
        inv_mem' := fun {a} ⟨haJ, ha⟩ => ⟨J.inv_mem haJ, by
          have : (⟨a⁻¹, J.inv_mem haJ⟩ : J) = (⟨a, haJ⟩ : J)⁻¹ := rfl
          rw [this, map_inv]
          exact (unitriangDepthSubgroup (m + 1) (Nat.succ_pos m)).inv_mem ha⟩ }
    have hdepth : ∀ m : ℕ, J.lowerCentralSeries m ≤ filtSub m := by
      intro m
      induction m with
      | zero =>
        intro g hg
        rw [Subgroup.lowerCentralSeries_zero] at hg
        exact ⟨hg, hφ_unit ⟨g, hg⟩⟩
      | succ m ih =>
        rw [Subgroup.lowerCentralSeries_succ, Subgroup.commutator_le]
        intro x hx y hy
        obtain ⟨hxJ, hxm⟩ := ih hx
        have hxyJ : x * y * x⁻¹ * y⁻¹ ∈ J :=
          J.mul_mem (J.mul_mem (J.mul_mem hxJ hy) (J.inv_mem hxJ)) (J.inv_mem hy)
        refine ⟨hxyJ, ?_⟩
        have hsub : (⟨x * y * x⁻¹ * y⁻¹, hxyJ⟩ : J) =
            (⟨x, hxJ⟩ : J) * ⟨y, hy⟩ * (⟨x, hxJ⟩ : J)⁻¹ * (⟨y, hy⟩ : J)⁻¹ := rfl
        change φ ⟨x * y * x⁻¹ * y⁻¹, hxyJ⟩ ∈ unitriangDepthSubgroup (m + 1 + 1) _
        rw [hsub, map_mul, map_mul, map_mul, map_inv, map_inv]
        exact commutator_mem_unitriangDepth (Nat.succ_pos m) (le_refl 1) hxm (hφ_unit ⟨y, hy⟩)
    rw [eq_bot_iff]
    intro g hg
    obtain ⟨hgJ, hmem⟩ := hdepth (n - 1) hg
    have hsub0 : (φ ⟨g, hgJ⟩).val - 1 = 0 := isStrictUpper_eq_zero (by omega) hmem
    have hval1 : (φ ⟨g, hgJ⟩).val = 1 := sub_eq_zero.mp hsub0
    have hφ1 : φ ⟨g, hgJ⟩ = 1 := Units.ext hval1
    have hg1 : (⟨g, hgJ⟩ : J) = 1 := hφ_inj (by rw [hφ1, map_one])
    exact Subgroup.mem_bot.mpr (congrArg Subtype.val hg1)

end

end IntegralMTBrauer
