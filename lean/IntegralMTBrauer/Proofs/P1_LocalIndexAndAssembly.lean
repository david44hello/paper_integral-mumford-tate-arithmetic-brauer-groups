-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import IntegralMTBrauer.Defs.GroupTheory
public import IntegralMTBrauer.Defs.ResidualEquations
public import IntegralMTBrauer.Defs.IntegralMTAndBrauer
public import IntegralMTBrauer.Proofs.P1_TwoPrimeAndEquations
public import Mathlib.GroupTheory.Index
public import Mathlib.LinearAlgebra.Dual.Defs
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Mathlib.RingTheory.SimpleModule.Basic

@[expose] public section

namespace IntegralMTBrauer.Proofs

open IntegralMTBrauer

/-! ## Section 6 Helpers: Finite Group Cokernel, Homomorphism Index, and Congruence Lifting -/

/-- In a finite group `G`, for any endomorphism `φ : G →* G`,
`φ.range.index = Nat.card φ.ker`. -/
theorem range_index_eq_card_ker {G : Type*} [Group G] [Finite G] (φ : G →* G) :
    φ.range.index = Nat.card φ.ker := by
  have hlag := Subgroup.card_mul_index φ.range
  have hiso : Nat.card (G ⧸ φ.ker) = Nat.card φ.range :=
    Nat.card_congr (QuotientGroup.quotientKerEquivRange φ).toEquiv
  have hker := Subgroup.card_mul_index φ.ker
  have hidx_ker : φ.ker.index = Nat.card (G ⧸ φ.ker) := rfl
  rw [hidx_ker, hiso] at hker
  have hr_pos : 0 < Nat.card φ.range := Nat.card_pos
  have heq : Nat.card φ.range * φ.range.index = Nat.card φ.range * Nat.card φ.ker := by
    calc Nat.card φ.range * φ.range.index = Nat.card G := hlag
      _ = Nat.card φ.ker * Nat.card φ.range := hker.symm
      _ = Nat.card φ.range * Nat.card φ.ker := Nat.mul_comm _ _
  exact Nat.eq_of_mul_eq_mul_left hr_pos heq

/-- Index monotonicity: if `H₁ ≤ H₂` and `H₁.FiniteIndex`, then `H₂.FiniteIndex` and
`H₂.index ≤ H₁.index`. -/
theorem finiteIndex_and_index_le_of_le {G : Type*} [Group G] {H₁ H₂ : Subgroup G}
    (hle : H₁ ≤ H₂) (hfin : H₁.FiniteIndex) :
    H₂.FiniteIndex ∧ H₂.index ≤ H₁.index := by
  let qmap : G ⧸ H₁ → G ⧸ H₂ := fun q =>
    Quotient.liftOn' q (fun g => QuotientGroup.mk g) (fun a b hab => by
      rw [QuotientGroup.leftRel_apply] at hab
      rw [QuotientGroup.eq]
      exact hle hab)
  have hsurj : Function.Surjective qmap := by
    intro q
    refine Quotient.inductionOn' q (fun g => ⟨QuotientGroup.mk g, rfl⟩)
  haveI : Finite (G ⧸ H₁) := Subgroup.finite_quotient_of_finiteIndex
  haveI : Finite (G ⧸ H₂) := Finite.of_surjective qmap hsurj
  have hfin2 : H₂.FiniteIndex := Subgroup.finiteIndex_of_finite_quotient
  have hcard : Nat.card (G ⧸ H₂) ≤ Nat.card (G ⧸ H₁) :=
    Nat.card_le_card_of_surjective qmap hsurj
  exact ⟨hfin2, hcard⟩

/-- Comap index bound: for `π : G →* T` and `K ≤ T` with `K.FiniteIndex`,
`(K.comap π).FiniteIndex` and `(K.comap π).index ≤ K.index`. -/
theorem finiteIndex_comap_and_le {G T : Type*} [Group G] [Group T]
    (π : G →* T) (K : Subgroup T) (hfin : K.FiniteIndex) :
    (K.comap π).FiniteIndex ∧ (K.comap π).index ≤ K.index := by
  let f : G ⧸ K.comap π → T ⧸ K := fun q =>
    Quotient.liftOn' q (fun g => QuotientGroup.mk (π g)) (fun a b hab => by
      rw [QuotientGroup.leftRel_apply] at hab
      rw [QuotientGroup.eq]
      show (π a)⁻¹ * π b ∈ K
      rw [← map_inv, ← map_mul]
      exact hab)
  have hinj : Function.Injective f := by
    intro q₁ q₂ h
    refine Quotient.inductionOn₂' q₁ q₂ (fun a b h => ?_) h
    change QuotientGroup.mk (π a) = QuotientGroup.mk (π b) at h
    rw [QuotientGroup.eq] at h ⊢
    change π (a⁻¹ * b) ∈ K
    simpa [map_mul, map_inv] using h
  haveI : Finite (T ⧸ K) := Subgroup.finite_quotient_of_finiteIndex
  haveI : Finite (G ⧸ K.comap π) := Finite.of_injective f hinj
  have hfin' : (K.comap π).FiniteIndex := Subgroup.finiteIndex_of_finite_quotient
  have hcard : Nat.card (G ⧸ K.comap π) ≤ Nat.card (T ⧸ K) :=
    Nat.card_le_card_of_injective f hinj
  exact ⟨hfin', hcard⟩

/-- Homomorphism image index bound (torus route):
for `f : A →* B` and `Γ ≤ A` with `Γ.FiniteIndex`, `((Γ.map f).subgroupOf f.range).FiniteIndex`
and `((Γ.map f).subgroupOf f.range).index ≤ Γ.index`. -/
theorem map_subgroupOf_range_index_le {A B : Type*} [Group A] [Group B]
    (f : A →* B) (Γ : Subgroup A) (hfin : Γ.FiniteIndex) :
    ((Γ.map f).subgroupOf f.range).FiniteIndex ∧
      ((Γ.map f).subgroupOf f.range).index ≤ Γ.index := by
  let mapQ : A ⧸ Γ → f.range ⧸ ((Γ.map f).subgroupOf f.range) := fun q =>
    Quotient.liftOn' q (fun a => QuotientGroup.mk ⟨f a, ⟨a, rfl⟩⟩) (fun x y hxy => by
      rw [QuotientGroup.leftRel_apply] at hxy
      rw [QuotientGroup.eq]
      show (f x)⁻¹ * f y ∈ Γ.map f
      rw [← map_inv, ← map_mul]
      exact ⟨x⁻¹ * y, hxy, rfl⟩)
  have hsurj : Function.Surjective mapQ := by
    intro q
    refine Quotient.inductionOn' q (fun b => ?_)
    obtain ⟨a, ha⟩ := b.2
    refine ⟨QuotientGroup.mk a, ?_⟩
    change QuotientGroup.mk ⟨f a, ⟨a, rfl⟩⟩ = QuotientGroup.mk b
    congr 1
    exact Subtype.ext ha
  haveI : Finite (A ⧸ Γ) := Subgroup.finite_quotient_of_finiteIndex
  haveI : Finite (f.range ⧸ ((Γ.map f).subgroupOf f.range)) := Finite.of_surjective mapQ hsurj
  have hfin' : ((Γ.map f).subgroupOf f.range).FiniteIndex := Subgroup.finiteIndex_of_finite_quotient
  have hcard : Nat.card (f.range ⧸ ((Γ.map f).subgroupOf f.range)) ≤ Nat.card (A ⧸ Γ) :=
    Nat.card_le_card_of_surjective mapQ hsurj
  exact ⟨hfin', hcard⟩

/-- Index multiplicativity for a subgroup chain `H ≤ K ≤ G`:
if `K.FiniteIndex` and `(H.subgroupOf K).FiniteIndex`, then `H.FiniteIndex` and
`H.index = (H.subgroupOf K).index * K.index`. -/
theorem finiteIndex_mul_of_le {G : Type*} [Group G] {H K : Subgroup G}
    (hle : H ≤ K) (hK : K.FiniteIndex) (hHK : (H.subgroupOf K).FiniteIndex) :
    H.FiniteIndex ∧ H.index = (H.subgroupOf K).index * K.index := by
  have hmul : H.relIndex K * K.index = H.index := Subgroup.relIndex_mul_index hle
  have hpos1 : 0 < (H.subgroupOf K).index := Subgroup.index_ne_zero_of_finite.bot_lt
  have hpos2 : 0 < K.index := Subgroup.index_ne_zero_of_finite.bot_lt
  have hpos : 0 < H.index := by
    rw [← hmul]
    exact Nat.mul_pos hpos1 hpos2
  exact ⟨⟨hpos.ne'⟩, hmul.symm⟩

/-- If `π : G →* T` is a group homomorphism and `H ≤ G`, then
`H.FiniteIndex` holds whenever `(H.map π).FiniteIndex` and `(H.subgroupOf π.ker).FiniteIndex`,
and `H.index ≤ (H.map π).index * (H.subgroupOf π.ker).index`. -/
theorem index_le_map_mul_ker {G T : Type*} [Group G] [Group T]
    (π : G →* T) (H : Subgroup G)
    (hmap : (H.map π).FiniteIndex)
    (hker : (H.subgroupOf π.ker).FiniteIndex) :
    H.FiniteIndex ∧ H.index ≤ (H.map π).index * (H.subgroupOf π.ker).index := by
  have hcomap : H ≤ (H.map π).comap π := Subgroup.le_comap_map π H
  obtain ⟨hfin_comap, hidx_comap⟩ := finiteIndex_comap_and_le π (H.map π) hmap
  let surjMap : π.ker ⧸ (H.subgroupOf π.ker) →
      ((H.map π).comap π) ⧸ (H.subgroupOf ((H.map π).comap π)) := fun q =>
    Quotient.liftOn' q
      (fun k : π.ker =>
        QuotientGroup.mk (⟨k.1, by
          show π k.1 ∈ H.map π
          rw [MonoidHom.mem_ker.mp k.2]
          exact Subgroup.one_mem _⟩ : (H.map π).comap π))
      (fun a b hab => by
        rw [QuotientGroup.leftRel_apply] at hab
        rw [QuotientGroup.eq]
        exact hab)
  have hsurj : Function.Surjective surjMap := by
    intro q
    refine Quotient.inductionOn' q (fun x => ?_)
    obtain ⟨h, hh, hπh⟩ := x.2
    have hk : x.1 * h⁻¹ ∈ π.ker := by
      rw [MonoidHom.mem_ker, map_mul, map_inv, hπh, mul_inv_cancel]
    refine ⟨QuotientGroup.mk ⟨x.1 * h⁻¹, hk⟩, ?_⟩
    change QuotientGroup.mk _ = QuotientGroup.mk x
    rw [QuotientGroup.eq]
    show (x.1 * h⁻¹)⁻¹ * x.1 ∈ H
    simpa [mul_assoc] using hh
  haveI : Finite (π.ker ⧸ (H.subgroupOf π.ker)) := Subgroup.finite_quotient_of_finiteIndex
  haveI : Finite (((H.map π).comap π) ⧸ (H.subgroupOf ((H.map π).comap π))) :=
    Finite.of_surjective surjMap hsurj
  have hfin_rel : (H.subgroupOf ((H.map π).comap π)).FiniteIndex :=
    Subgroup.finiteIndex_of_finite_quotient
  have hrel_le : (H.subgroupOf ((H.map π).comap π)).index ≤ (H.subgroupOf π.ker).index :=
    Nat.card_le_card_of_surjective surjMap hsurj
  obtain ⟨hH_fin, hH_eq⟩ := finiteIndex_mul_of_le hcomap hfin_comap hfin_rel
  refine ⟨hH_fin, ?_⟩
  rw [hH_eq, Nat.mul_comm]
  exact Nat.mul_le_mul hidx_comap hrel_le

/-- If `redT : T →* TF` is surjective and `redT.ker ≤ K`, then `K.index = (K.map redT).index`. -/
theorem index_eq_map_of_ker_le {T TF : Type*} [Group T] [Group TF]
    (redT : T →* TF) (hsurj : Function.Surjective redT)
    (K : Subgroup T) (hker : redT.ker ≤ K) :
    K.index = (K.map redT).index := by
  have hcomap : (K.map redT).comap redT = K := by
    ext x
    simp only [Subgroup.mem_comap, Subgroup.mem_map]
    constructor
    · rintro ⟨y, hy, hyx⟩
      have hdiv : y⁻¹ * x ∈ redT.ker := by
        rw [MonoidHom.mem_ker, map_mul, map_inv, hyx, inv_mul_cancel]
      have hmem : y * (y⁻¹ * x) ∈ K := K.mul_mem hy (hker hdiv)
      simpa [mul_assoc] using hmem
    · intro hx
      exact ⟨x, hx, rfl⟩
  rw [← Subgroup.index_comap_of_surjective (K.map redT) hsurj, hcomap]

/-- Product of `1 + ℓ • Z_i` in `Mat_n(ℤ_ℓ)` has first-order term `∑ Z_i mod ℓ`. -/
private theorem padic_first_order_mul {n ℓ : ℕ} [Fact ℓ.Prime]
    (Z₁ Z₂ : Matrix (Fin n) (Fin n) ℤ_[ℓ]) :
    (1 + (ℓ : ℤ_[ℓ]) • Z₁) * (1 + (ℓ : ℤ_[ℓ]) • Z₂) =
      1 + (ℓ : ℤ_[ℓ]) • (Z₁ + Z₂ + (ℓ : ℤ_[ℓ]) • (Z₁ * Z₂)) := by
  simp only [mul_add, add_mul, one_mul, mul_one, Matrix.smul_mul, Matrix.mul_smul,
    smul_add, smul_smul, add_assoc]

/-- Raising `1 + ℓ • Z` to an `a`-th power has first-order term `a • Z mod ℓ`. -/
private theorem padic_first_order_pow {n ℓ : ℕ} [Fact ℓ.Prime]
    (Z : Matrix (Fin n) (Fin n) ℤ_[ℓ]) (a : ℕ) :
    ∃ Zhat : Matrix (Fin n) (Fin n) ℤ_[ℓ],
      (1 + (ℓ : ℤ_[ℓ]) • Z) ^ a = 1 + (ℓ : ℤ_[ℓ]) • Zhat ∧
      Zhat.map PadicInt.toZMod = (a : ZMod ℓ) • (Z.map PadicInt.toZMod) := by
  induction a with
  | zero =>
    refine ⟨0, by simp, by simp⟩
  | succ k ih =>
    obtain ⟨Zhat, hpow, hred⟩ := ih
    refine ⟨Zhat + Z + (ℓ : ℤ_[ℓ]) • (Zhat * Z), ?_, ?_⟩
    · rw [pow_succ, hpow, padic_first_order_mul]
    · ext i j
      have hℓ0 : PadicInt.toZMod (ℓ : ℤ_[ℓ]) = 0 := by
        rw [map_natCast, ZMod.natCast_self]
      have h1 : (Zhat.map PadicInt.toZMod) i j = ((k : ZMod ℓ) • (Z.map PadicInt.toZMod)) i j :=
        congrFun (congrFun hred i) j
      simp only [Matrix.map_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul,
        map_add, map_mul, hℓ0, zero_mul, add_zero, Nat.cast_add, Nat.cast_one] at h1 ⊢
      rw [h1]
      ring

/-- Modular helper for Section 6.3: given first-layer commutators `g_j = [H_j, G_j^ℓ] = 1 + ℓ Z_j`
in `Γ_ℓ ∩ S(ℤ_ℓ)` spanning `LieS` and the `p`-adic powering congruence, prove surjectivity
onto `K_r / K_{r+1}` for EVERY `r ≥ 1`. -/
private theorem congruence_lift_all_levels {n ℓ dimS : ℕ} [Fact ℓ.Prime]
    (hℓ_gt2 : 2 < ℓ)
    (GSub : Subgroup (Matrix.GeneralLinearGroup (Fin n) ℤ_[ℓ]))
    (LieS : Submodule (ZMod ℓ) (Matrix (Fin n) (Fin n) (ZMod ℓ)))
    (g_gen : Fin dimS → Matrix.GeneralLinearGroup (Fin n) ℤ_[ℓ])
    (Z_first : Fin dimS → Matrix (Fin n) (Fin n) ℤ_[ℓ])
    (hg_mem : ∀ j, g_gen j ∈ GSub)
    (hg_val : ∀ j, (g_gen j).val = 1 + (ℓ : ℤ_[ℓ]) • Z_first j)
    (hspan : Submodule.span (ZMod ℓ)
      (Set.range (fun j : Fin dimS => (Z_first j).map PadicInt.toZMod)) = LieS)
    (hPadicPow : ∀ (r : ℕ), 1 ≤ r → ∀ Z : Matrix (Fin n) (Fin n) ℤ_[ℓ],
      ∃ W : Matrix (Fin n) (Fin n) ℤ_[ℓ],
        (1 + ((ℓ : ℤ_[ℓ]) ^ r) • Z) ^ ℓ =
          1 + ((ℓ : ℤ_[ℓ]) ^ (r + 1)) • Z + ((ℓ : ℤ_[ℓ]) ^ (r + 2)) • W) :
    ∀ r : ℕ, 1 ≤ r → ∀ Z ∈ LieS,
      ∃ (g : Matrix.GeneralLinearGroup (Fin n) ℤ_[ℓ])
        (Zhat : Matrix (Fin n) (Fin n) ℤ_[ℓ]),
        g ∈ GSub ∧
        g.val = 1 + ((ℓ : ℤ_[ℓ]) ^ r) • Zhat ∧
        Zhat.map PadicInt.toZMod = Z := by
  have hbase : ∀ Z ∈ LieS,
      ∃ (g : Matrix.GeneralLinearGroup (Fin n) ℤ_[ℓ])
        (Zhat : Matrix (Fin n) (Fin n) ℤ_[ℓ]),
        g ∈ GSub ∧
        g.val = 1 + ((ℓ : ℤ_[ℓ]) ^ 1) • Zhat ∧
        Zhat.map PadicInt.toZMod = Z := by
    intro Z hZ
    rw [← hspan] at hZ
    refine Submodule.span_induction ?_ ?_ ?_ ?_ hZ
    · rintro _ ⟨j, rfl⟩
      exact ⟨g_gen j, Z_first j, hg_mem j, by simpa using hg_val j, rfl⟩
    · exact ⟨1, 0, Subgroup.one_mem _, by simp, by simp⟩
    · rintro A B _ _ ⟨g1, Z1, hg1, hval1, hred1⟩ ⟨g2, Z2, hg2, hval2, hred2⟩
      refine ⟨g1 * g2, Z1 + Z2 + (ℓ : ℤ_[ℓ]) • (Z1 * Z2), Subgroup.mul_mem _ hg1 hg2, ?_, ?_⟩
      · simp only [pow_one] at hval1 hval2 ⊢
        change g1.val * g2.val = _
        rw [hval1, hval2, padic_first_order_mul]
      · ext i j
        have hℓ0 : PadicInt.toZMod (ℓ : ℤ_[ℓ]) = 0 := by rw [map_natCast, ZMod.natCast_self]
        have h1 := congrFun (congrFun hred1 i) j
        have h2 := congrFun (congrFun hred2 i) j
        simp only [Matrix.map_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul,
          map_add, map_mul, hℓ0, zero_mul, add_zero] at h1 h2 ⊢
        rw [h1, h2]
    · rintro c A _ ⟨g, Z1, hg, hval, hred⟩
      obtain ⟨Zhat, hpow, hred_pow⟩ := padic_first_order_pow Z1 c.val
      refine ⟨g ^ c.val, Zhat, Subgroup.pow_mem _ hg c.val, ?_, ?_⟩
      · simp only [pow_one] at hval ⊢
        change g.val ^ c.val = _
        rw [hval, hpow]
      · rw [hred_pow, hred, ZMod.natCast_zmod_val]
  intro r hr
  induction r with
  | zero => omega
  | succ k ih =>
    cases k with
    | zero => exact hbase
    | succ m =>
      intro Z hZ
      obtain ⟨g, Zhat, hg, hval, hred⟩ := ih (by omega) Z hZ
      obtain ⟨W, hW⟩ := hPadicPow (m + 1) (by omega) Zhat
      refine ⟨g ^ ℓ, Zhat + (ℓ : ℤ_[ℓ]) • W, Subgroup.pow_mem _ hg ℓ, ?_, ?_⟩
      · change g.val ^ ℓ = _
        rw [hval, hW, smul_add, smul_smul, ← pow_succ, add_assoc]
      · ext i j
        have hℓ0 : PadicInt.toZMod (ℓ : ℤ_[ℓ]) = 0 := by rw [map_natCast, ZMod.natCast_self]
        have h1 := congrFun (congrFun hred i) j
        simp only [Matrix.map_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul,
          map_add, map_mul, hℓ0, zero_mul, add_zero] at h1 ⊢
        exact h1

/-- Modular helper for Section 6.1: uniform torus quotient index bound via homomorphism-index
inequality and `[b]` cokernel count. -/
private theorem torus_uniform_index {n : ℕ}
    (res : ResidualEquationsInput n)
    (tor : TorusQuotientInput n res.M_padic res.Gamma) :
    ∃ B_tor : ℕ, ∀ (ℓ : ℕ) [Fact ℓ.Prime],
      letI := tor.instGroupT ℓ
      (((res.Gamma ℓ).subgroupOf (res.M_padic ℓ)).map (tor.quotHom ℓ)).FiniteIndex ∧
      (((res.Gamma ℓ).subgroupOf (res.M_padic ℓ)).map (tor.quotHom ℓ)).index ≤ B_tor := by
  classical
  let L_tor_max := max tor.L_T (tor.b_split + 1)
  have hgood :
      ∀ (ℓ : ℕ) [Fact ℓ.Prime], tor.L_T ≤ ℓ → ¬ (ℓ ∣ tor.b_split) →
        letI := tor.instGroupT ℓ
        (((res.Gamma ℓ).subgroupOf (res.M_padic ℓ)).map (tor.quotHom ℓ)).FiniteIndex ∧
        (((res.Gamma ℓ).subgroupOf (res.M_padic ℓ)).map (tor.quotHom ℓ)).index ≤
          tor.C_CM * tor.b_split ^ tor.dimT := by
    intro ℓ _ hℓT hndvd
    letI := tor.instGroupT ℓ
    obtain ⟨MA, hMA_grp, Γ_A, fA, TF, hCG, hFin, redT,
        hΓA_fin, hΓA_idx, hΓA_le, hsurj, hker_le, hpow_le, hker_b⟩ :=
      tor.hTorus_good ℓ hℓT hndvd
    let _ : Group MA := hMA_grp
    let _ : CommGroup TF := hCG
    let _ : Fintype TF := hFin
    set imΓ := ((res.Gamma ℓ).subgroupOf (res.M_padic ℓ)).map (tor.quotHom ℓ)
    -- Step 1: `[T : fA.range] ≤ b^{dimT}` via `redT`.
    have hidx_fA : fA.range.index = (fA.range.map redT).index :=
      index_eq_map_of_ker_le redT hsurj fA.range hker_le
    let powB : TF →* TF := powMonoidHom tor.b_split
    have hpow_fin : powB.range.FiniteIndex :=
      @Subgroup.finiteIndex_of_finite_quotient TF _ powB.range inferInstance
    obtain ⟨hfA_red_fin, hfA_red_le⟩ := finiteIndex_and_index_le_of_le hpow_le hpow_fin
    have hpow_idx : powB.range.index = Nat.card powB.ker :=
      range_index_eq_card_ker powB
    have hfA_fin : fA.range.FiniteIndex := by
      refine ⟨?_⟩
      rw [hidx_fA]
      exact Subgroup.index_ne_zero_of_finite
    have hfA_le : fA.range.index ≤ tor.b_split ^ tor.dimT := by
      rw [hidx_fA]
      exact hfA_red_le.trans (hpow_idx.le.trans hker_b)
    -- Step 2: `[fA.range : Γ_A.map fA] ≤ [MA : Γ_A] ≤ C_CM`.
    obtain ⟨hrel_fin, hrel_le⟩ := map_subgroupOf_range_index_le fA Γ_A hΓA_fin
    -- Step 3: `[T : Γ_A.map fA] = [fA.range : Γ_A.map fA] * [T : fA.range] ≤ C_CM * b^{dimT}`.
    have hmap_le_range : Γ_A.map fA ≤ fA.range := Subgroup.map_le_range fA Γ_A
    obtain ⟨hΓmap_fin, hΓmap_eq⟩ := finiteIndex_mul_of_le hmap_le_range hfA_fin hrel_fin
    -- Step 4: Since `Γ_A.map fA ≤ imΓ`, `[T : imΓ] ≤ [T : Γ_A.map fA] ≤ C_CM * b^{dimT}`.
    obtain ⟨himΓ_fin, himΓ_le⟩ := finiteIndex_and_index_le_of_le hΓA_le hΓmap_fin
    refine ⟨himΓ_fin, ?_⟩
    calc imΓ.index ≤ (Γ_A.map fA).index := himΓ_le
      _ = ((Γ_A.map fA).subgroupOf fA.range).index * fA.range.index := hΓmap_eq
      _ ≤ tor.C_CM * tor.b_split ^ tor.dimT :=
          Nat.mul_le_mul (hrel_le.trans hΓA_idx) hfA_le
  let torBadSup : ℕ := (Finset.range L_tor_max).sup (fun ℓ =>
    if h : ℓ.Prime then
      letI : Fact ℓ.Prime := ⟨h⟩
      letI := tor.instGroupT ℓ
      (((res.Gamma ℓ).subgroupOf (res.M_padic ℓ)).map (tor.quotHom ℓ)).index
    else 0)
  refine ⟨max (tor.C_CM * tor.b_split ^ tor.dimT) torBadSup, fun ℓ hfact => ?_⟩
  letI := tor.instGroupT ℓ
  by_cases hg : tor.L_T ≤ ℓ ∧ ¬ (ℓ ∣ tor.b_split)
  · obtain ⟨hf, hi⟩ := hgood ℓ hg.1 hg.2
    exact ⟨hf, hi.trans (le_max_left _ _)⟩
  · have hbad : ℓ < tor.L_T ∨ ℓ ∣ tor.b_split := by
      by_contra hc; push_neg at hc; exact hg ⟨hc.1, hc.2⟩
    have hlt : ℓ < L_tor_max := by
      rcases hbad with h1 | h2
      · exact lt_of_lt_of_le h1 (le_max_left _ _)
      · have hle : ℓ ≤ tor.b_split := Nat.le_of_dvd tor.hb_split h2
        exact lt_of_le_of_lt hle (lt_of_lt_of_le (Nat.lt_succ_self _) (le_max_right _ _))
    refine ⟨tor.hTorus_bad ℓ hbad, le_trans ?_ (le_max_right _ _)⟩
    have hmem : ℓ ∈ Finset.range L_tor_max := Finset.mem_range.mpr hlt
    have hle := Finset.le_sup (f := fun ℓ =>
      if h : ℓ.Prime then
        letI : Fact ℓ.Prime := ⟨h⟩
        letI := tor.instGroupT ℓ
        (((res.Gamma ℓ).subgroupOf (res.M_padic ℓ)).map (tor.quotHom ℓ)).index
      else 0) hmem
    have hp : ℓ.Prime := hfact.out
    simpa [hp] using hle

/-- Pure-Mathlib Section 6.2 basis extraction: from a `dimS`-dimensional subspace
`LieS ≤ Mat_n(ZMod ℓ)` satisfying the proper-subspace / invariant-functional criterion
(every proper subspace `W < LieS` misses an Ad-commutator of some pair `(H, G)`),
construct `dimS` pairs `(H_lift, G_lift)` whose Ad-commutators span `LieS`! -/
private theorem extract_spanning_pairs {n ℓ dimS : ℕ} [Fact ℓ.Prime]
    (Gamma : Subgroup (Matrix.GeneralLinearGroup (Fin n) ℤ_[ℓ]))
    (LieS : Submodule (ZMod ℓ) (Matrix (Fin n) (Fin n) (ZMod ℓ)))
    (hdim : Module.finrank (ZMod ℓ) LieS = dimS)
    (hcrit : ∀ W : Submodule (ZMod ℓ) (Matrix (Fin n) (Fin n) (ZMod ℓ)),
      W < LieS →
      ∃ H G : Matrix.GeneralLinearGroup (Fin n) ℤ_[ℓ],
        H ∈ Gamma ∧ G ∈ Gamma ∧ (padicReductionHom G) ^ ℓ = 1 ∧
        (padicReductionHom H).val * truncLog (padicReductionHom G).val *
          (padicReductionHom H)⁻¹.val - truncLog (padicReductionHom G).val ∈ LieS ∧
        (padicReductionHom H).val * truncLog (padicReductionHom G).val *
          (padicReductionHom H)⁻¹.val - truncLog (padicReductionHom G).val ∉ W) :
    ∃ (H_lift G_lift : Fin dimS → Matrix.GeneralLinearGroup (Fin n) ℤ_[ℓ]),
      (∀ j, H_lift j ∈ Gamma ∧ G_lift j ∈ Gamma ∧ (padicReductionHom (G_lift j)) ^ ℓ = 1) ∧
      Submodule.span (ZMod ℓ)
        (Set.range (fun j : Fin dimS =>
          (padicReductionHom (H_lift j)).val * truncLog (padicReductionHom (G_lift j)).val *
            (padicReductionHom (H_lift j))⁻¹.val -
            truncLog (padicReductionHom (G_lift j)).val)) = LieS := by
  classical
  let adVec (H G : Matrix.GeneralLinearGroup (Fin n) ℤ_[ℓ]) :
      Matrix (Fin n) (Fin n) (ZMod ℓ) :=
    (padicReductionHom H).val * truncLog (padicReductionHom G).val *
      (padicReductionHom H)⁻¹.val - truncLog (padicReductionHom G).val
  have hind : ∀ k : ℕ, k ≤ dimS →
      ∃ (Hs Gs : Fin k → Matrix.GeneralLinearGroup (Fin n) ℤ_[ℓ]),
        (∀ j, Hs j ∈ Gamma ∧ Gs j ∈ Gamma ∧ (padicReductionHom (Gs j)) ^ ℓ = 1) ∧
        (∀ j, adVec (Hs j) (Gs j) ∈ LieS) ∧
        LinearIndependent (ZMod ℓ) (fun j => adVec (Hs j) (Gs j)) := by
    intro k
    induction k with
    | zero =>
      intro _
      exact ⟨Fin.elim0, Fin.elim0, fun j => Fin.elim0 j, fun j => Fin.elim0 j,
        linearIndependent_empty_type⟩
    | succ m ih =>
      intro hm_le
      obtain ⟨Hs, Gs, hmem, hin, hli⟩ := ih (Nat.le_of_succ_le hm_le)
      let W : Submodule (ZMod ℓ) (Matrix (Fin n) (Fin n) (ZMod ℓ)) :=
        Submodule.span (ZMod ℓ) (Set.range (fun j : Fin m => adVec (Hs j) (Gs j)))
      have hW_le : W ≤ LieS := Submodule.span_le.mpr (by rintro _ ⟨j, rfl⟩; exact hin j)
      have hW_rank : Module.finrank (ZMod ℓ) W = m := by
        rw [finrank_span_eq_card hli, Fintype.card_fin]
      have hW_lt : W < LieS := by
        refine lt_of_le_of_ne hW_le ?_
        intro heq
        rw [heq, hdim] at hW_rank
        omega
      obtain ⟨Hnew, Gnew, hH, hG, hGpow, hv_in, hv_notW⟩ := hcrit W hW_lt
      let Hs' : Fin (m + 1) → Matrix.GeneralLinearGroup (Fin n) ℤ_[ℓ] := Fin.snoc Hs Hnew
      let Gs' : Fin (m + 1) → Matrix.GeneralLinearGroup (Fin n) ℤ_[ℓ] := Fin.snoc Gs Gnew
      have hmem' : ∀ j, Hs' j ∈ Gamma ∧ Gs' j ∈ Gamma ∧ (padicReductionHom (Gs' j)) ^ ℓ = 1 := by
        intro j
        refine Fin.lastCases ?_ (fun i => ?_) j
        · simp [Hs', Gs', hH, hG, hGpow]
        · simpa [Hs', Gs'] using hmem i
      have hin' : ∀ j, adVec (Hs' j) (Gs' j) ∈ LieS := by
        intro j
        refine Fin.lastCases ?_ (fun i => ?_) j
        · simp only [Hs', Gs', Fin.snoc_last]; exact hv_in
        · simp only [Hs', Gs', Fin.snoc_castSucc]; exact hin i
      have hli' : LinearIndependent (ZMod ℓ) (fun j => adVec (Hs' j) (Gs' j)) := by
        rw [Fintype.linearIndependent_iff]
        intro c hc
        have hsplit : Finset.univ.sum (fun j : Fin (m + 1) => c j • adVec (Hs' j) (Gs' j)) =
            Finset.univ.sum (fun i : Fin m => c i.castSucc • adVec (Hs i) (Gs i)) +
              c (Fin.last m) • adVec Hnew Gnew := by
          rw [Fin.sum_univ_castSucc]
          simp [Hs', Gs']
        rw [hsplit] at hc
        have hlast0 : c (Fin.last m) = 0 := by
          by_contra hne
          have hsum_inW : Finset.univ.sum (fun i : Fin m => c i.castSucc • adVec (Hs i) (Gs i)) ∈ W :=
            Submodule.sum_mem W (fun i _ => Submodule.smul_mem W _ (Submodule.subset_span ⟨i, rfl⟩))
          have hv_eq : adVec Hnew Gnew =
              (-(c (Fin.last m))⁻¹) •
                Finset.univ.sum (fun i : Fin m => c i.castSucc • adVec (Hs i) (Gs i)) := by
            have h1 : c (Fin.last m) • adVec Hnew Gnew =
                -(Finset.univ.sum (fun i : Fin m => c i.castSucc • adVec (Hs i) (Gs i))) :=
              eq_neg_of_add_eq_zero_right hc
            rw [neg_smul, ← smul_neg, ← h1, inv_smul_smul₀ hne]
          have hv_notW' : adVec Hnew Gnew ∉ W := hv_notW
          rw [hv_eq] at hv_notW'
          exact hv_notW' (Submodule.smul_mem W _ hsum_inW)
        rw [hlast0, zero_smul, add_zero] at hc
        have hinit0 : ∀ i : Fin m, c i.castSucc = 0 :=
          Fintype.linearIndependent_iff.mp hli (fun i => c i.castSucc) hc
        intro j
        refine Fin.lastCases hlast0 hinit0 j
      exact ⟨Hs', Gs', hmem', hin', hli'⟩
  obtain ⟨H_lift, G_lift, hmem, hin, hli⟩ := hind dimS le_rfl
  refine ⟨H_lift, G_lift, hmem, ?_⟩
  let W := Submodule.span (ZMod ℓ) (Set.range (fun j : Fin dimS => adVec (H_lift j) (G_lift j)))
  have hW_le : W ≤ LieS := Submodule.span_le.mpr (by rintro _ ⟨j, rfl⟩; exact hin j)
  have hW_rank : Module.finrank (ZMod ℓ) W = Module.finrank (ZMod ℓ) LieS := by
    rw [finrank_span_eq_card hli, Fintype.card_fin, hdim]
  exact Submodule.eq_of_le_of_finrank_eq hW_le hW_rank

/-- **Section 6** (Uniform bound on individual local indices over a number field),
hypothesis-parametrized on `P2_CongruenceAndCounting`'s `schwartz_zippel_zmod` &
`padic_power_congruence`, and `P2_FrobSplitAndComm`'s `frob_weight_splitting_of_bezout` &
`padic_commutator_unipotent_pow_log`. -/
theorem sec_6_integral_index_proof
    {n : ℕ}
    (res : ResidualEquationsInput n)
    (tor : TorusQuotientInput n res.M_padic res.Gamma)
    (ss : SemisimpleReductionInput n res.M_complex res.M_padic tor.S_padic res.Gamma)
    (hProp52 : ∃ L_res : ℕ, ∀ (ℓ : ℕ) [Fact ℓ.Prime], L_res ≤ ℓ →
      HasResidualEquationsAt res.M_complex (reducedImage (res.Gamma ℓ)) ss.D_ss)
    (hSZ : ∀ (d ℓ D : ℕ) [Fact ℓ.Prime], 1 ≤ d →
      ∀ f : MvPolynomial (Fin d) (ZMod ℓ), f ≠ 0 → f.totalDegree ≤ D →
        ℓ ^ d - D * ℓ ^ (d - 1) ≤
          Nat.card { x : Fin d → ZMod ℓ // MvPolynomial.eval x f ≠ 0 })
    (hPadicPow : ∀ (ℓ r : ℕ) [Fact ℓ.Prime], 2 < ℓ → 1 ≤ r →
      ∀ Z : Matrix (Fin n) (Fin n) ℤ_[ℓ],
        ∃ W : Matrix (Fin n) (Fin n) ℤ_[ℓ],
          (1 + ((ℓ : ℤ_[ℓ]) ^ r) • Z) ^ ℓ =
            1 + ((ℓ : ℤ_[ℓ]) ^ (r + 1)) • Z + ((ℓ : ℤ_[ℓ]) ^ (r + 2)) • W)
    (hCommLog : ∀ (ℓ : ℕ) [Fact ℓ.Prime], 2 * n < ℓ →
      ∀ (H G : Matrix.GeneralLinearGroup (Fin n) ℤ_[ℓ]),
        (padicReductionHom G) ^ ℓ = 1 →
        ∃ Z_first : Matrix (Fin n) (Fin n) ℤ_[ℓ],
          (H * G ^ ℓ * H⁻¹ * (G ^ ℓ)⁻¹).val = 1 + (ℓ : ℤ_[ℓ]) • Z_first ∧
          Z_first.map PadicInt.toZMod =
            (padicReductionHom H).val * truncLog (padicReductionHom G).val *
              (padicReductionHom H)⁻¹.val - truncLog (padicReductionHom G).val) :
    ∃ B : ℕ, ∀ (ℓ : ℕ) [Fact ℓ.Prime],
      res.Gamma ℓ ≤ res.M_padic ℓ ∧
      ((res.Gamma ℓ).subgroupOf (res.M_padic ℓ)).FiniteIndex ∧
      0 < ((res.Gamma ℓ).subgroupOf (res.M_padic ℓ)).index ∧
      ((res.Gamma ℓ).subgroupOf (res.M_padic ℓ)).index ≤ B := by
  classical
  obtain ⟨B_tor, htor_all⟩ := torus_uniform_index res tor
  obtain ⟨L_res, hL_res⟩ := hProp52
  let D_deg : ℕ := ss.dimS * (2 * ss.dimS * (n - 1))
  let D_0 : ℕ := max 1 (2 * ss.dimS * (n - 1))
  let L_ss_good : ℕ := max ss.L_S (max (2 * n + 1) (max L_res (max 3 (2 * D_deg + 1))))
  let B_ss_good : ℕ := max ss.C_S (2 * ss.C_S * D_0 ^ ss.dimS)
  -- Helper: at any odd prime `ℓ ≥ L_S`, `2n < ℓ`, with `HasResidualEquationsAt ... D_ss`,
  -- extract spanning pairs via `extract_spanning_pairs` and prove `K_1 ≤ Γ_ℓ ∩ S(ℤ_ℓ)`!
  have hK1_of_good : ∀ (ℓ : ℕ) [Fact ℓ.Prime],
      ss.L_S ≤ ℓ → 2 * n < ℓ → 2 < ℓ →
      HasResidualEquationsAt res.M_complex (reducedImage (res.Gamma ℓ)) ss.D_ss →
      (padicReductionHom (n := n) (ℓ := ℓ)).ker ⊓ tor.S_padic ℓ ≤
        res.Gamma ℓ ⊓ tor.S_padic ℓ := by
    intro ℓ _ hℓS hℓ2n hℓ2 hres_eq
    obtain ⟨LieS, hdim, hcrit, hcomplete, _⟩ := ss.hLie_and_filtration ℓ hℓS hℓ2n hres_eq
    obtain ⟨H_lift, G_lift, hHG_all, hspan_ad⟩ :=
      extract_spanning_pairs (res.Gamma ℓ) LieS hdim hcrit
    have hHG_mem : ∀ j, H_lift j ∈ res.Gamma ℓ ∧ G_lift j ∈ res.Gamma ℓ :=
      fun j => ⟨(hHG_all j).1, (hHG_all j).2.1⟩
    have hG_pow : ∀ j, (padicReductionHom (G_lift j)) ^ ℓ = 1 :=
      fun j => (hHG_all j).2.2
    let g_gen : Fin ss.dimS → Matrix.GeneralLinearGroup (Fin n) ℤ_[ℓ] := fun j =>
      H_lift j * (G_lift j) ^ ℓ * (H_lift j)⁻¹ * ((G_lift j) ^ ℓ)⁻¹
    let Z_first : Fin ss.dimS → Matrix (Fin n) (Fin n) ℤ_[ℓ] := fun j =>
      Classical.choose (hCommLog ℓ hℓ2n (H_lift j) (G_lift j) (hG_pow j))
    have hcomm_val : ∀ j, (g_gen j).val = 1 + (ℓ : ℤ_[ℓ]) • Z_first j := fun j =>
      (Classical.choose_spec (hCommLog ℓ hℓ2n (H_lift j) (G_lift j) (hG_pow j))).1
    have hspan : Submodule.span (ZMod ℓ)
        (Set.range (fun j : Fin ss.dimS => (Z_first j).map PadicInt.toZMod)) = LieS := by
      have hfun : (fun j : Fin ss.dimS => (Z_first j).map PadicInt.toZMod) =
          (fun j : Fin ss.dimS =>
            (padicReductionHom (H_lift j)).val * truncLog (padicReductionHom (G_lift j)).val *
              (padicReductionHom (H_lift j))⁻¹.val -
              truncLog (padicReductionHom (G_lift j)).val) :=
        funext (fun j => (Classical.choose_spec (hCommLog ℓ hℓ2n (H_lift j) (G_lift j) (hG_pow j))).2)
      rw [hfun]
      exact hspan_ad
    have hg_mem : ∀ j, g_gen j ∈ res.Gamma ℓ ⊓ tor.S_padic ℓ := by
      intro j
      refine ⟨?_, ?_⟩
      · exact Subgroup.mul_mem _ (Subgroup.mul_mem _ (Subgroup.mul_mem _ (hHG_mem j).1
          (Subgroup.pow_mem _ (hHG_mem j).2 ℓ)) (Subgroup.inv_mem _ (hHG_mem j).1))
          (Subgroup.inv_mem _ (Subgroup.pow_mem _ (hHG_mem j).2 ℓ))
      · exact ss.hComm_in_S ℓ hℓS (H_lift j) ((G_lift j) ^ ℓ)
          (res.hGamma_le_M ℓ (hHG_mem j).1)
          (Subgroup.pow_mem _ (res.hGamma_le_M ℓ (hHG_mem j).2) ℓ)
    exact hcomplete (congruence_lift_all_levels hℓ2 (res.Gamma ℓ ⊓ tor.S_padic ℓ) LieS
      g_gen Z_first hg_mem hcomm_val hspan (fun r hr Z => hPadicPow ℓ r hℓ2 hr Z))
  have hss_good : ∀ (ℓ : ℕ) [Fact ℓ.Prime], L_ss_good ≤ ℓ →
      ((res.Gamma ℓ ⊓ tor.S_padic ℓ).subgroupOf (tor.S_padic ℓ)).FiniteIndex ∧
      ((res.Gamma ℓ ⊓ tor.S_padic ℓ).subgroupOf (tor.S_padic ℓ)).index ≤ B_ss_good := by
    intro ℓ hfact hℓ_ge
    have hℓ_S : ss.L_S ≤ ℓ := le_trans (le_max_left _ _) hℓ_ge
    have hℓ_2n : 2 * n < ℓ := by
      have : 2 * n + 1 ≤ ℓ := le_trans (le_max_left _ _) (le_trans (le_max_right _ _) hℓ_ge)
      omega
    have hℓ_res : L_res ≤ ℓ :=
      le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) hℓ_ge))
    have hℓ_gt2 : 2 < ℓ := by
      have : 3 ≤ ℓ :=
        le_trans (le_max_left _ _)
          (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) hℓ_ge)))
      omega
    have hℓ_deg : 2 * D_deg < ℓ := by
      have : 2 * D_deg + 1 ≤ ℓ :=
        le_trans (le_max_right _ _)
          (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) hℓ_ge)))
      omega
    have hres_eq := hL_res ℓ hℓ_res
    have hK1_le := hK1_of_good ℓ hℓ_S hℓ_2n hℓ_gt2 hres_eq
    let redS : tor.S_padic ℓ →* reducedImage (tor.S_padic ℓ) :=
      { toFun := fun g => ⟨padicReductionHom g.1, ⟨g.1, g.2, rfl⟩⟩
        map_one' := by ext; simp
        map_mul' := fun _ _ => by ext; simp }
    have hredS_surj : Function.Surjective redS := by
      rintro ⟨_, g, hg, rfl⟩; exact ⟨⟨g, hg⟩, rfl⟩
    set H_S := (res.Gamma ℓ ⊓ tor.S_padic ℓ).subgroupOf (tor.S_padic ℓ)
    have hredS_ker : redS.ker ≤ H_S := by
      intro g hg
      have hker : g.1 ∈ (padicReductionHom (n := n) (ℓ := ℓ)).ker := by
        rw [MonoidHom.mem_ker] at hg ⊢
        exact congrArg Subtype.val hg
      exact hK1_le ⟨hker, g.2⟩
    have hidx_redS : H_S.index = (H_S.map redS).index :=
      index_eq_map_of_ker_le redS hredS_surj H_S hredS_ker
    haveI : Finite (reducedImage (tor.S_padic ℓ)) := inferInstance
    haveI : (H_S.map redS).FiniteIndex := Subgroup.finiteIndex_of_finite_quotient
    have hfin_HS : H_S.FiniteIndex := ⟨by rw [hidx_redS]; exact Subgroup.index_ne_zero_of_finite⟩
    refine ⟨hfin_HS, ?_⟩
    rw [hidx_redS]
    have hnoether := ss.hNoether_card ℓ hℓ_S
    by_cases hdim0 : ss.dimS = 0
    · have hcard_le : Nat.card (reducedImage (tor.S_padic ℓ)) ≤ ss.C_S := by simpa [hdim0] using hnoether
      have hlag := Subgroup.card_mul_index (H_S.map redS)
      have hpos : 0 < Nat.card (H_S.map redS) := Nat.card_pos
      have hidx_le : (H_S.map redS).index ≤ Nat.card (reducedImage (tor.S_padic ℓ)) := by nlinarith
      exact hidx_le.trans (hcard_le.trans (le_max_left _ _))
    · have hdim_pos : 0 < ss.dimS := Nat.pos_of_ne_zero hdim0
      obtain ⟨LieS, hdim, hcrit, _, hbez_fn⟩ :=
        ss.hLie_and_filtration ℓ hℓ_S hℓ_2n hres_eq
      obtain ⟨H_lift, G_lift, hHG_all, hspan_ad⟩ :=
        extract_spanning_pairs (res.Gamma ℓ) LieS hdim hcrit
      have hHG_mem : ∀ j, H_lift j ∈ res.Gamma ℓ ∧ G_lift j ∈ res.Gamma ℓ :=
        fun j => ⟨(hHG_all j).1, (hHG_all j).2.1⟩
      obtain ⟨J_poly, hJ_ne, hJ_deg, hbez⟩ := hbez_fn hdim_pos H_lift G_lift hHG_all hspan_ad
      let Φ : (Fin ss.dimS → ZMod ℓ) → Matrix.GeneralLinearGroup (Fin n) (ZMod ℓ) := fun x =>
        (List.ofFn (fun j : Fin ss.dimS =>
          let h := padicReductionHom (H_lift j)
          let u := padicReductionHom (G_lift j)
          h * u ^ (x j).val * h⁻¹ * (u ^ (x j).val)⁻¹)).prod
      have hΦ_mem : ∀ x : Fin ss.dimS → ZMod ℓ,
          ∃ y : reducedImage (tor.S_padic ℓ), y.1 = Φ x ∧ y ∈ H_S.map redS := by
        intro x
        let lift : Matrix.GeneralLinearGroup (Fin n) ℤ_[ℓ] :=
          (List.ofFn (fun j : Fin ss.dimS =>
            H_lift j * (G_lift j) ^ (x j).val * (H_lift j)⁻¹ * ((G_lift j) ^ (x j).val)⁻¹)).prod
        have hlift_Gamma : lift ∈ res.Gamma ℓ := by
          refine Subgroup.list_prod_mem _ (fun g hg => ?_)
          rw [List.mem_ofFn] at hg; obtain ⟨j, rfl⟩ := hg
          exact Subgroup.mul_mem _ (Subgroup.mul_mem _ (Subgroup.mul_mem _ (hHG_mem j).1
            (Subgroup.pow_mem _ (hHG_mem j).2 (x j).val)) (Subgroup.inv_mem _ (hHG_mem j).1))
            (Subgroup.inv_mem _ (Subgroup.pow_mem _ (hHG_mem j).2 (x j).val))
        have hlift_S : lift ∈ tor.S_padic ℓ := by
          refine Subgroup.list_prod_mem _ (fun g hg => ?_)
          rw [List.mem_ofFn] at hg; obtain ⟨j, rfl⟩ := hg
          exact ss.hComm_in_S ℓ hℓ_S (H_lift j) ((G_lift j) ^ (x j).val)
            (res.hGamma_le_M ℓ (hHG_mem j).1)
            (Subgroup.pow_mem _ (res.hGamma_le_M ℓ (hHG_mem j).2) (x j).val)
        have hlift_red : padicReductionHom lift = Φ x := by
          simp only [lift, Φ, map_list_prod, List.map_ofFn]
          congr 1; refine congrArg List.ofFn ?_; funext j; simp [map_mul, map_inv, map_pow]
        exact ⟨⟨Φ x, ⟨lift, hlift_S, hlift_red⟩⟩, rfl,
          ⟨⟨lift, hlift_S⟩, ⟨hlift_Gamma, hlift_S⟩, Subtype.ext hlift_red⟩⟩
      let nzType := { x : Fin ss.dimS → ZMod ℓ // MvPolynomial.eval x J_poly ≠ 0 }
      have hSZ_lb := hSZ ss.dimS ℓ D_deg hdim_pos J_poly hJ_ne hJ_deg
      have hcard_nz_le : Nat.card nzType ≤ Nat.card (H_S.map redS) * D_0 ^ ss.dimS := by
        letI : Fintype (H_S.map redS) := Fintype.ofFinite _
        letI : Fintype nzType := Fintype.ofFinite _
        let mapToImg : nzType → H_S.map redS := fun x =>
          ⟨Classical.choose (hΦ_mem x.1), (Classical.choose_spec (hΦ_mem x.1)).2⟩
        have hsum_eq : Fintype.card nzType =
            Finset.univ.sum (fun y : H_S.map redS => Fintype.card { x : nzType // mapToImg x = y }) := by
          rw [← Fintype.card_sigma]
          exact Fintype.card_congr (Equiv.sigmaFiberEquiv mapToImg).symm
        rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card, hsum_eq]
        have hfiber_le : ∀ y : H_S.map redS,
            Fintype.card { x : nzType // mapToImg x = y } ≤ D_0 ^ ss.dimS := by
          intro y
          have hinj : Function.Injective (fun z : { x : nzType // mapToImg x = y } =>
              (⟨z.1.1, ⟨z.1.2, by
                have hy := congrArg (fun t : H_S.map redS => t.1.1) z.2
                exact (Classical.choose_spec (hΦ_mem z.1.1)).1.symm.trans hy⟩⟩ :
                { x : Fin ss.dimS → ZMod ℓ // MvPolynomial.eval x J_poly ≠ 0 ∧ Φ x = y.1.1 })) := by
            intro a b hab; exact Subtype.ext (Subtype.ext (congrArg (fun t => t.1) hab))
          have h1 := Nat.card_le_card_of_injective _ hinj
          rw [Nat.card_eq_fintype_card] at h1
          exact h1.trans (hbez y.1.1)
        calc Finset.univ.sum (fun y : H_S.map redS => Fintype.card { x : nzType // mapToImg x = y })
            ≤ Finset.univ.sum (fun _ : H_S.map redS => D_0 ^ ss.dimS) :=
              Finset.sum_le_sum (fun y _ => hfiber_le y)
          _ = Fintype.card (H_S.map redS) * D_0 ^ ss.dimS := by simp
      have hhalf : ℓ ^ ss.dimS ≤ 2 * (ℓ ^ ss.dimS - D_deg * ℓ ^ (ss.dimS - 1)) := by
        have hpow_split : ℓ ^ ss.dimS = ℓ * ℓ ^ (ss.dimS - 1) := by
          cases hd : ss.dimS with
          | zero => omega
          | succ k => simp [pow_succ']
        let p := ℓ ^ (ss.dimS - 1)
        have hle_half : 2 * (D_deg * p) ≤ ℓ * p := by
          have := Nat.mul_le_mul_right p hℓ_deg.le
          linarith
        change ℓ ^ ss.dimS ≤ 2 * (ℓ ^ ss.dimS - D_deg * p)
        rw [hpow_split]
        change ℓ * p ≤ 2 * (ℓ * p - D_deg * p)
        omega
      have hlag := Subgroup.card_mul_index (H_S.map redS)
      have hℓ_pow_pos : 0 < ℓ ^ ss.dimS := pow_pos hfact.out.pos _
      have hmul_idx :
          ℓ ^ ss.dimS * (H_S.map redS).index ≤ (2 * ss.C_S * D_0 ^ ss.dimS) * ℓ ^ ss.dimS := by
        calc ℓ ^ ss.dimS * (H_S.map redS).index
            ≤ (2 * Nat.card nzType) * (H_S.map redS).index :=
              Nat.mul_le_mul_right _ (hhalf.trans (Nat.mul_le_mul_left 2 hSZ_lb))
          _ ≤ (2 * (Nat.card (H_S.map redS) * D_0 ^ ss.dimS)) * (H_S.map redS).index :=
              Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 2 hcard_nz_le)
          _ = 2 * D_0 ^ ss.dimS * (Nat.card (H_S.map redS) * (H_S.map redS).index) := by ring
          _ = 2 * D_0 ^ ss.dimS * Nat.card (reducedImage (tor.S_padic ℓ)) := by rw [hlag]
          _ ≤ 2 * D_0 ^ ss.dimS * (ss.C_S * ℓ ^ ss.dimS) := Nat.mul_le_mul_left _ hnoether
          _ = (2 * ss.C_S * D_0 ^ ss.dimS) * ℓ ^ ss.dimS := by ring
      rw [Nat.mul_comm (ℓ ^ ss.dimS)] at hmul_idx
      exact (Nat.le_of_mul_le_mul_right hmul_idx hℓ_pow_pos).trans (le_max_right _ _)
  let ssExcSup : ℕ := (Finset.range L_ss_good).sup (fun ℓ =>
    if h : ℓ.Prime then
      letI : Fact ℓ.Prime := ⟨h⟩
      ((res.Gamma ℓ ⊓ tor.S_padic ℓ).subgroupOf (tor.S_padic ℓ)).index
    else 0)
  let B_ss : ℕ := max B_ss_good ssExcSup
  have hss_all : ∀ (ℓ : ℕ) [Fact ℓ.Prime],
      ((res.Gamma ℓ ⊓ tor.S_padic ℓ).subgroupOf (tor.S_padic ℓ)).FiniteIndex ∧
      ((res.Gamma ℓ ⊓ tor.S_padic ℓ).subgroupOf (tor.S_padic ℓ)).index ≤ B_ss := by
    intro ℓ hfact
    by_cases hgood : L_ss_good ≤ ℓ
    · obtain ⟨hf, hi⟩ := hss_good ℓ hgood
      exact ⟨hf, hi.trans (le_max_left _ _)⟩
    · have hlt : ℓ < L_ss_good := Nat.lt_of_not_le hgood
      have hfin : ((res.Gamma ℓ ⊓ tor.S_padic ℓ).subgroupOf (tor.S_padic ℓ)).FiniteIndex := by
        by_cases hcond : ℓ < ss.L_S ∨ ℓ ≤ 2 * n ∨
            ¬ HasResidualEquationsAt res.M_complex (reducedImage (res.Gamma ℓ)) ss.D_ss
        · exact ss.hExceptional_semisimple ℓ hcond
        · push_neg at hcond
          by_cases hℓ2 : ℓ = 2
          · subst hℓ2
            have hn0 : n = 0 := by omega
            subst hn0
            haveI : Finite (tor.S_padic 2) := inferInstance
            exact Subgroup.finiteIndex_of_finite_quotient
          · have hℓ_gt2 : 2 < ℓ := by have := hfact.out.two_le; omega
            have hK1_le := hK1_of_good ℓ hcond.1 hcond.2.1 hℓ_gt2 hcond.2.2
            let redS : tor.S_padic ℓ →* reducedImage (tor.S_padic ℓ) :=
              { toFun := fun g => ⟨padicReductionHom g.1, ⟨g.1, g.2, rfl⟩⟩
                map_one' := by ext; simp
                map_mul' := fun _ _ => by ext; simp }
            have hredS_surj : Function.Surjective redS := by
              rintro ⟨_, g, hg, rfl⟩; exact ⟨⟨g, hg⟩, rfl⟩
            have hredS_ker : redS.ker ≤ (res.Gamma ℓ ⊓ tor.S_padic ℓ).subgroupOf (tor.S_padic ℓ) := by
              intro g hg
              have hker : g.1 ∈ (padicReductionHom (n := n) (ℓ := ℓ)).ker := by
                rw [MonoidHom.mem_ker] at hg ⊢; exact congrArg Subtype.val hg
              exact hK1_le ⟨hker, g.2⟩
            have hidx := index_eq_map_of_ker_le redS hredS_surj _ hredS_ker
            haveI : Finite (reducedImage (tor.S_padic ℓ)) := inferInstance
            haveI : (((res.Gamma ℓ ⊓ tor.S_padic ℓ).subgroupOf (tor.S_padic ℓ)).map redS).FiniteIndex :=
              Subgroup.finiteIndex_of_finite_quotient
            exact ⟨by rw [hidx]; exact Subgroup.index_ne_zero_of_finite⟩
      refine ⟨hfin, le_trans ?_ (le_max_right _ _)⟩
      have hmem : ℓ ∈ Finset.range L_ss_good := Finset.mem_range.mpr hlt
      have hle := Finset.le_sup (f := fun ℓ =>
        if h : ℓ.Prime then
          letI : Fact ℓ.Prime := ⟨h⟩
          ((res.Gamma ℓ ⊓ tor.S_padic ℓ).subgroupOf (tor.S_padic ℓ)).index
        else 0) hmem
      have hp : ℓ.Prime := hfact.out
      rw [dif_pos hp] at hle
      exact hle
  -- Combine torus + semisimple indices via `index_le_map_mul_ker`.
  refine ⟨B_tor * B_ss, fun ℓ _ => ?_⟩
  let _ := tor.instGroupT ℓ
  obtain ⟨htor_fin, htor_le⟩ := htor_all ℓ
  obtain ⟨hss_fin, hss_le⟩ := hss_all ℓ
  have hker_eq : (tor.quotHom ℓ).ker = (tor.S_padic ℓ).subgroupOf (res.M_padic ℓ) :=
    tor.hquotHom_ker ℓ
  have hker_mem_iff : ∀ g : res.M_padic ℓ, g ∈ (tor.quotHom ℓ).ker ↔ g.1 ∈ tor.S_padic ℓ := by
    intro g
    rw [hker_eq]
    rfl
  have hker_fin :
      (((res.Gamma ℓ).subgroupOf (res.M_padic ℓ)).subgroupOf (tor.quotHom ℓ).ker).FiniteIndex ∧
      (((res.Gamma ℓ).subgroupOf (res.M_padic ℓ)).subgroupOf (tor.quotHom ℓ).ker).index =
        ((res.Gamma ℓ ⊓ tor.S_padic ℓ).subgroupOf (tor.S_padic ℓ)).index := by
    let e : (tor.quotHom ℓ).ker ≃* tor.S_padic ℓ :=
      { toFun := fun x => ⟨x.1.1, (hker_mem_iff x.1).mp x.2⟩
        invFun := fun y => ⟨⟨y.1, tor.hS_le_M ℓ y.2⟩, (hker_mem_iff _).mpr y.2⟩
        left_inv := fun _ => by ext; rfl
        right_inv := fun _ => by ext; rfl
        map_mul' := fun _ _ => by ext; rfl }
    let K₁ := ((res.Gamma ℓ).subgroupOf (res.M_padic ℓ)).subgroupOf (tor.quotHom ℓ).ker
    let K₂ := (res.Gamma ℓ ⊓ tor.S_padic ℓ).subgroupOf (tor.S_padic ℓ)
    let qEquiv : ((tor.quotHom ℓ).ker ⧸ K₁) ≃ (tor.S_padic ℓ ⧸ K₂) :=
      { toFun := fun q => Quotient.liftOn' q (fun x => QuotientGroup.mk (e x)) (fun a b hab => by
          rw [QuotientGroup.leftRel_apply] at hab
          rw [QuotientGroup.eq]
          show (e a)⁻¹ * e b ∈ K₂
          have hmem : a⁻¹ * b ∈ K₁ := hab
          exact ⟨hmem, ((e a)⁻¹ * e b).2⟩)
        invFun := fun q => Quotient.liftOn' q (fun y => QuotientGroup.mk (e.symm y)) (fun a b hab => by
          rw [QuotientGroup.leftRel_apply] at hab
          rw [QuotientGroup.eq]
          show (e.symm a)⁻¹ * e.symm b ∈ K₁
          have hmem : a⁻¹ * b ∈ K₂ := hab
          exact hmem.1)
        left_inv := fun q => Quotient.inductionOn' q (fun x => by
          change QuotientGroup.mk (e.symm (e x)) = QuotientGroup.mk x
          rw [e.symm_apply_apply])
        right_inv := fun q => Quotient.inductionOn' q (fun y => by
          change QuotientGroup.mk (e (e.symm y)) = QuotientGroup.mk y
          rw [e.apply_symm_apply]) }
    have hidx_eq : K₁.index = K₂.index := Nat.card_congr qEquiv
    exact ⟨⟨by rw [hidx_eq]; exact Subgroup.index_ne_zero_of_finite⟩, hidx_eq⟩
  obtain ⟨hM_fin, hM_le⟩ := index_le_map_mul_ker (tor.quotHom ℓ)
    ((res.Gamma ℓ).subgroupOf (res.M_padic ℓ)) htor_fin hker_fin.1
  have hM_pos : 0 < ((res.Gamma ℓ).subgroupOf (res.M_padic ℓ)).index :=
    Subgroup.index_ne_zero_of_finite.bot_lt
  refine ⟨res.hGamma_le_M ℓ, hM_fin, hM_pos, ?_⟩
  rw [hker_fin.2] at hM_le
  exact hM_le.trans (Nat.mul_le_mul htor_le hss_le)

/-! ## Section 7.1: Theorem 1.1(1), (2), and (3) -/

theorem thm_1_1_1_proof
    {n : ℕ}
    (fg : FinitelyGeneratedSpecializationInput n)
    (tor : TorusQuotientInput n fg.specialRes.M_padic fg.specialRes.Gamma)
    (ss : SemisimpleReductionInput n fg.specialRes.M_complex fg.specialRes.M_padic
      tor.S_padic fg.specialRes.Gamma)
    (hsec6 : ∃ B : ℕ, ∀ (ℓ : ℕ) [Fact ℓ.Prime],
      fg.specialRes.Gamma ℓ ≤ fg.specialRes.M_padic ℓ ∧
      ((fg.specialRes.Gamma ℓ).subgroupOf (fg.specialRes.M_padic ℓ)).FiniteIndex ∧
      0 < ((fg.specialRes.Gamma ℓ).subgroupOf (fg.specialRes.M_padic ℓ)).index ∧
      ((fg.specialRes.Gamma ℓ).subgroupOf (fg.specialRes.M_padic ℓ)).index ≤ B) :
    ∃ B : ℕ, ∀ (ℓ : ℕ) [Fact ℓ.Prime],
      fg.GammaGeneric ℓ ≤ fg.specialRes.M_padic ℓ ∧
      ((fg.GammaGeneric ℓ).subgroupOf (fg.specialRes.M_padic ℓ)).FiniteIndex ∧
      0 < ((fg.GammaGeneric ℓ).subgroupOf (fg.specialRes.M_padic ℓ)).index ∧
      ((fg.GammaGeneric ℓ).subgroupOf (fg.specialRes.M_padic ℓ)).index ≤ B := by
  obtain ⟨B, hB⟩ := hsec6
  refine ⟨B, fun ℓ _ => ?_⟩
  obtain ⟨_, hfin_sp, _, hle_sp⟩ := hB ℓ
  have hsub : (fg.specialRes.Gamma ℓ).subgroupOf (fg.specialRes.M_padic ℓ) ≤
      (fg.GammaGeneric ℓ).subgroupOf (fg.specialRes.M_padic ℓ) :=
    Subgroup.subgroupOf_mono _ (fg.hSpecial_le_Generic ℓ)
  obtain ⟨hfin_gen, hidx_le⟩ := finiteIndex_and_index_le_of_le hsub hfin_sp
  have hpos_gen : 0 < ((fg.GammaGeneric ℓ).subgroupOf (fg.specialRes.M_padic ℓ)).index :=
    Subgroup.index_ne_zero_of_finite.bot_lt
  exact ⟨fg.hGeneric_le_M ℓ, hfin_gen, hpos_gen, hidx_le.trans hle_sp⟩

theorem thm_1_1_2_proof
    {n : ℕ} (fg : FinitelyGeneratedSpecializationInput n) (D : ℕ)
    (hProp52 : ∃ L_D : ℕ, ∀ (ℓ : ℕ) [Fact ℓ.Prime], L_D ≤ ℓ →
      HasResidualEquationsAt fg.specialRes.M_complex (reducedImage (fg.specialRes.Gamma ℓ)) D) :
    ∃ L_D : ℕ, ∀ (ℓ : ℕ) [Fact ℓ.Prime], L_D ≤ ℓ →
      HasResidualEquationsAt fg.specialRes.M_complex (reducedImage (fg.GammaGeneric ℓ)) D := by
  obtain ⟨L_D, hL_D⟩ := hProp52
  refine ⟨L_D, fun ℓ _ hℓ f => ?_⟩
  constructor
  · intro hf
    have hsp : f ∈ ResidualMatrixRelations (reducedImage (fg.specialRes.Gamma ℓ)) D := by
      refine ⟨hf.1, fun g hg => ?_⟩
      obtain ⟨x, hx, rfl⟩ := hg
      exact hf.2 (padicReductionHom x) ⟨x, fg.hSpecial_le_Generic ℓ hx, rfl⟩
    exact (hL_D ℓ hℓ f).mp hsp
  · rintro ⟨F, hF, rfl⟩
    exact fg.hGeneric_integral_vanish ℓ D F hF

theorem thm_1_1_3_proof
    {n : ℕ}
    (fg : FinitelyGeneratedSpecializationInput n)
    (alg : SemisimpleAlgebraInput n fg.specialRes.M_complex fg.GammaGeneric)
    (hThm112_1 : ∃ L_1 : ℕ, ∀ (ℓ : ℕ) [Fact ℓ.Prime], L_1 ≤ ℓ →
      HasResidualEquationsAt fg.specialRes.M_complex (reducedImage (fg.GammaGeneric ℓ)) 1)
    (hTraceSS : ∀ (ℓ r : ℕ) [Fact ℓ.Prime]
      (A : Subalgebra (ZMod ℓ) (Matrix (Fin n) (Fin n) (ZMod ℓ)))
      (e : Module.Basis (Fin r) (ZMod ℓ) A)
      (c : Fin r → Fin r → Fin r → ZMod ℓ),
      (∀ i j, e i * e j = Finset.univ.sum (fun k => c i j k • e k)) →
      Matrix.det (fun i j : Fin r =>
        Finset.univ.sum (fun k : Fin r =>
          Finset.univ.sum (fun l : Fin r => c i j k * c k l l))) ≠ 0 →
      IsSemisimpleRing A) :
    ∃ L_ss : ℕ, ∀ (ℓ : ℕ) [Fact ℓ.Prime], L_ss ≤ ℓ →
      IsSemisimpleRing (matrixSpanSubalgebra (reducedImage (fg.GammaGeneric ℓ))) ∧
      IsSemisimpleModule
        (matrixSpanSubalgebra (reducedImage (fg.GammaGeneric ℓ)))
        (Fin n → ZMod ℓ) := by
  classical
  obtain ⟨L_1, hL_1⟩ := hThm112_1
  let gramInt : Matrix (Fin alg.algRank) (Fin alg.algRank) ℤ :=
    fun i j => Finset.univ.sum (fun k => Finset.univ.sum (fun l =>
      alg.structConst i j k * alg.structConst k l l))
  have hdet_ne : gramInt.det ≠ 0 := alg.hTraceGram_det_ne_zero
  refine ⟨max alg.L_alg (max L_1 (gramInt.det.natAbs + 1)), fun ℓ _ hℓ => ?_⟩
  have hℓ_alg : alg.L_alg ≤ ℓ := le_trans (le_max_left _ _) hℓ
  have hℓ_1 : L_1 ≤ ℓ := le_trans (le_max_left _ _) (le_trans (le_max_right _ _) hℓ)
  have hℓ_det : gramInt.det.natAbs + 1 ≤ ℓ :=
    le_trans (le_max_right _ _) (le_trans (le_max_right _ _) hℓ)
  have hres1 : HasResidualEquationsAt fg.specialRes.M_complex
      (reducedImage (fg.GammaGeneric ℓ)) 1 := hL_1 ℓ hℓ_1
  let H := reducedImage (fg.GammaGeneric ℓ)
  let A := matrixSpanSubalgebra H
  let bRed : Fin alg.algRank → Matrix (Fin n) (Fin n) (ZMod ℓ) :=
    fun i => (alg.basis i).map (Int.castRingHom (ZMod ℓ))
  let S_red : Submodule (ZMod ℓ) (Matrix (Fin n) (Fin n) (ZMod ℓ)) :=
    Submodule.span (ZMod ℓ) (Set.range bRed)
  have hA_le_S : A.toSubmodule ≤ S_red := by
    have hone_mem : (1 : Matrix (Fin n) (Fin n) (ZMod ℓ)) ∈ S_red := by
      have h1 : (1 : Matrix (Fin n) (Fin n) (ZMod ℓ)) =
          Finset.univ.sum (fun i => ((alg.oneCoeff i : ℤ) : ZMod ℓ) • bRed i) := by
        ext a b
        have h' := congrFun (congrFun alg.hbasis_one a) b
        simp only [Matrix.one_apply, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul] at h'
        have hcast := congrArg (Int.castRingHom (ZMod ℓ)) h'
        simpa [bRed, Matrix.map_apply, Matrix.one_apply, Matrix.sum_apply, Matrix.smul_apply,
          smul_eq_mul, map_sum, map_mul] using hcast
      rw [h1]
      exact Submodule.sum_mem _ (fun i _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩))
    have hmul_mem : ∀ X ∈ S_red, ∀ Y ∈ S_red, X * Y ∈ S_red := by
      intro X hX Y hY
      refine Submodule.span_induction ?_ ?_ ?_ ?_ hX
      · rintro _ ⟨i, rfl⟩
        refine Submodule.span_induction ?_ ?_ ?_ ?_ hY
        · rintro _ ⟨j, rfl⟩
          have hprod : bRed i * bRed j =
              Finset.univ.sum (fun k => ((alg.structConst i j k : ℤ) : ZMod ℓ) • bRed k) := by
            ext a b
            have h' := congrFun (congrFun (alg.hbasis_mul i j) a) b
            simp only [Matrix.mul_apply, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul] at h'
            have hcast := congrArg (Int.castRingHom (ZMod ℓ)) h'
            simpa [bRed, Matrix.mul_apply, Matrix.map_apply, Matrix.sum_apply, Matrix.smul_apply,
              smul_eq_mul, map_sum, map_mul] using hcast
          rw [hprod]
          exact Submodule.sum_mem _ (fun k _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨k, rfl⟩))
        · simp [Submodule.zero_mem]
        · intro U V _ _ hU hV; rw [mul_add]; exact Submodule.add_mem _ hU hV
        · intro c U _ hU; rw [Matrix.mul_smul]; exact Submodule.smul_mem _ _ hU
      · simp [Submodule.zero_mem]
      · intro U V _ _ hU hV; rw [add_mul]; exact Submodule.add_mem _ hU hV
      · intro c U _ hU; rw [Matrix.smul_mul]; exact Submodule.smul_mem _ _ hU
    let S_alg : Subalgebra (ZMod ℓ) (Matrix (Fin n) (Fin n) (ZMod ℓ)) :=
      { S_red with
        one_mem' := hone_mem
        mul_mem' := fun hx hy => hmul_mem _ hx _ hy
        algebraMap_mem' := fun c => by
          rw [Algebra.algebraMap_eq_smul_one]
          exact Submodule.smul_mem _ c hone_mem }
    have hle_alg : A ≤ S_alg := Algebra.adjoin_le (by
      rintro M ⟨g, hg, rfl⟩
      exact alg.hH_subset_red ℓ hℓ_alg g hg)
    exact fun x hx => hle_alg hx
  have hS_le_A : S_red ≤ A.toSubmodule := by
    refine Submodule.span_le.mpr ?_
    rintro _ ⟨i, rfl⟩
    by_contra hnot
    obtain ⟨φ, hφi, hφA⟩ := Submodule.exists_le_ker_of_notMem hnot
    let C : Matrix (Fin n) (Fin n) (ZMod ℓ) := fun a b => φ (Matrix.single a b 1)
    have hφ_eq : ∀ M : Matrix (Fin n) (Fin n) (ZMod ℓ),
        φ M = Finset.univ.sum (fun p : Fin n × Fin n => C p.1 p.2 * M p.1 p.2) := by
      intro M
      have hM : M = Finset.univ.sum (fun p : Fin n × Fin n => M p.1 p.2 • Matrix.single p.1 p.2 1) := by
        ext a b
        rw [Matrix.sum_apply, Finset.sum_eq_single (a, b)]
        · simp [Matrix.single_apply]
        · rintro ⟨a', b'⟩ _ hne
          simp [Matrix.single_apply]
          intro ha hb
          exact (hne (Prod.ext ha hb)).elim
        · intro h; exact (h (Finset.mem_univ _)).elim
      conv_lhs => rw [hM]
      rw [map_sum]
      refine Finset.sum_congr rfl (fun p _ => ?_)
      rw [map_smul, smul_eq_mul, mul_comm]
    have hlin_rel : linearMatrixPoly C ∈ ResidualMatrixRelations H 1 := by
      refine ⟨?_, ?_⟩
      · unfold linearMatrixPoly
        exact (MvPolynomial.totalDegree_finsetSum _ _).trans
          (Finset.sup_le fun p _ => by
            calc (MvPolynomial.C (C p.1 p.2) * MvPolynomial.X (Sum.inl p)).totalDegree
                ≤ (MvPolynomial.C (C p.1 p.2)).totalDegree +
                    (MvPolynomial.X (R := ZMod ℓ) (Sum.inl p : MatInvVar n)).totalDegree :=
                  MvPolynomial.totalDegree_mul _ _
              _ ≤ 0 + 1 := by simp [MvPolynomial.totalDegree_C, MvPolynomial.totalDegree_X]
              _ = 1 := by norm_num)
      · intro g hg
        have hg_mem : g.val ∈ A.toSubmodule := Algebra.subset_adjoin ⟨g, hg, rfl⟩
        have hzero : φ g.val = 0 := LinearMap.mem_ker.mp (hφA hg_mem)
        rw [hφ_eq g.val] at hzero
        simpa [evalGL, evalMatInv, linearMatrixPoly, map_sum, map_mul, MvPolynomial.eval_C,
          MvPolynomial.eval_X] using hzero
    obtain ⟨F, hF_int, hF_red⟩ := (hres1 (linearMatrixPoly C)).mp hlin_rel
    have hkill := alg.hSmith_linear_relation ℓ hℓ_alg C F hF_int hF_red i
    have hφi0 : φ (bRed i) = 0 := by
      rw [hφ_eq (bRed i)]
      simpa [bRed, Matrix.map_apply] using hkill
    exact hφi hφi0
  have hbRed_mem : ∀ i : Fin alg.algRank, bRed i ∈ A := fun i =>
    hS_le_A (Submodule.subset_span ⟨i, rfl⟩)
  let bA : Fin alg.algRank → A := fun i => ⟨bRed i, hbRed_mem i⟩
  have hbA_li : LinearIndependent (ZMod ℓ) bA := by
    have hli := alg.hBasis_linIndep ℓ hℓ_alg
    exact LinearIndependent.of_comp A.toSubmodule.subtype hli
  have hbA_span : ⊤ ≤ Submodule.span (ZMod ℓ) (Set.range bA) := by
    intro x _
    have hxS : x.1 ∈ S_red := hA_le_S x.2
    rw [Submodule.mem_span_range_iff_exists_fun] at hxS ⊢
    obtain ⟨c, hc⟩ := hxS
    refine ⟨c, Subtype.ext ?_⟩
    simpa [bA] using hc
  let eBasis : Module.Basis (Fin alg.algRank) (ZMod ℓ) A :=
    Module.Basis.mk hbA_li hbA_span
  have heBasis_mul : ∀ i j : Fin alg.algRank,
      eBasis i * eBasis j =
        Finset.univ.sum (fun k => ((alg.structConst i j k : ℤ) : ZMod ℓ) • eBasis k) := by
    intro i j
    apply Subtype.ext
    ext a b
    have h' := congrFun (congrFun (alg.hbasis_mul i j) a) b
    simp only [Matrix.mul_apply, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul] at h'
    have hcast := congrArg (Int.castRingHom (ZMod ℓ)) h'
    simpa [eBasis, bA, bRed, Matrix.mul_apply, Matrix.map_apply, Matrix.sum_apply,
      Matrix.smul_apply, smul_eq_mul, map_sum, map_mul] using hcast
  have hdet_mod_ne :
      Matrix.det (fun i j : Fin alg.algRank =>
        Finset.univ.sum (fun k : Fin alg.algRank =>
          Finset.univ.sum (fun l : Fin alg.algRank =>
            ((alg.structConst i j k : ℤ) : ZMod ℓ) * ((alg.structConst k l l : ℤ) : ZMod ℓ)))) ≠ 0 := by
    have hmap_det :
        Matrix.det (fun i j : Fin alg.algRank =>
          Finset.univ.sum (fun k : Fin alg.algRank =>
            Finset.univ.sum (fun l : Fin alg.algRank =>
              ((alg.structConst i j k : ℤ) : ZMod ℓ) * ((alg.structConst k l l : ℤ) : ZMod ℓ)))) =
          ((gramInt.det : ℤ) : ZMod ℓ) := by
      have h := RingHom.map_det (Int.castRingHom (ZMod ℓ)) gramInt
      show Matrix.det _ = (Int.castRingHom (ZMod ℓ)) gramInt.det
      rw [h]
      congr 1
      ext i j
      change Finset.univ.sum (fun k => Finset.univ.sum (fun l =>
          ((alg.structConst i j k : ℤ) : ZMod ℓ) * ((alg.structConst k l l : ℤ) : ZMod ℓ))) =
        (Int.castRingHom (ZMod ℓ)) (gramInt i j)
      simp [gramInt, map_sum, map_mul]
    rw [hmap_det]
    intro h0
    rw [ZMod.intCast_zmod_eq_zero_iff_dvd] at h0
    have hnat : ℓ ∣ gramInt.det.natAbs := Int.natCast_dvd.mp h0
    have hle : ℓ ≤ gramInt.det.natAbs := Nat.le_of_dvd (Int.natAbs_pos.mpr hdet_ne) hnat
    omega
  have hSS_ring : IsSemisimpleRing A :=
    hTraceSS ℓ alg.algRank A eBasis (fun i j k => (alg.structConst i j k : ZMod ℓ))
      heBasis_mul hdet_mod_ne
  exact ⟨hSS_ring, inferInstance⟩

/-! ## Section 7.2: Canonical Reduction `reducePolyLin` and Theorem 1.2 (Geometric & Arithmetic Brauer) -/

/-- Pure Mathlib identity: `reducePolyLin ℓ L` is additive, commutes with scalar multiplication
by `MvPolynomial.C c`, and satisfies `reducePolyLin ℓ L (redMatInvPoly ℓ F) = (L F : ZMod ℓ)`. -/
theorem reducePolyLin_add {n : ℕ} (ℓ : ℕ)
    (L : MvPolynomial (MatInvVar n) ℤ →ₗ[ℤ] ℤ)
    (f g : MvPolynomial (MatInvVar n) (ZMod ℓ)) :
    reducePolyLin ℓ L (f + g) = reducePolyLin ℓ L f + reducePolyLin ℓ L g := by
  classical
  unfold reducePolyLin
  have hsub1 : (f + g).support ⊆ f.support ∪ g.support := MvPolynomial.support_add
  have h1 : (f + g).support.sum (fun m => (f + g).coeff m * ((L (MvPolynomial.monomial m 1) : ℤ) : ZMod ℓ)) =
      (f.support ∪ g.support).sum (fun m => (f + g).coeff m * ((L (MvPolynomial.monomial m 1) : ℤ) : ZMod ℓ)) := by
    refine Finset.sum_subset hsub1 (fun m _ hm => ?_)
    have hc : (f + g).coeff m = 0 := MvPolynomial.notMem_support_iff.mp hm
    rw [hc, zero_mul]
  have h2 : f.support.sum (fun m => f.coeff m * ((L (MvPolynomial.monomial m 1) : ℤ) : ZMod ℓ)) =
      (f.support ∪ g.support).sum (fun m => f.coeff m * ((L (MvPolynomial.monomial m 1) : ℤ) : ZMod ℓ)) := by
    refine Finset.sum_subset Finset.subset_union_left (fun m _ hm => ?_)
    have hc : f.coeff m = 0 := MvPolynomial.notMem_support_iff.mp hm
    rw [hc, zero_mul]
  have h3 : g.support.sum (fun m => g.coeff m * ((L (MvPolynomial.monomial m 1) : ℤ) : ZMod ℓ)) =
      (f.support ∪ g.support).sum (fun m => g.coeff m * ((L (MvPolynomial.monomial m 1) : ℤ) : ZMod ℓ)) := by
    refine Finset.sum_subset Finset.subset_union_right (fun m _ hm => ?_)
    have hc : g.coeff m = 0 := MvPolynomial.notMem_support_iff.mp hm
    rw [hc, zero_mul]
  rw [h1, h2, h3, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl (fun m _ => ?_)
  have hc : (f + g).coeff m = f.coeff m + g.coeff m := by
    simpa using congrFun (AddMonoidAlgebra.coeff_add f g) m
  rw [hc, add_mul]

theorem reducePolyLin_C_mul {n : ℕ} (ℓ : ℕ)
    (L : MvPolynomial (MatInvVar n) ℤ →ₗ[ℤ] ℤ)
    (c : ZMod ℓ) (f : MvPolynomial (MatInvVar n) (ZMod ℓ)) :
    reducePolyLin ℓ L (MvPolynomial.C c * f) = c * reducePolyLin ℓ L f := by
  classical
  unfold reducePolyLin
  rw [Finset.mul_sum]
  have hsub : (MvPolynomial.C c * f).support ⊆ f.support := by
    intro m hm
    rw [MvPolynomial.mem_support_iff] at hm ⊢
    rw [MvPolynomial.coeff_C_mul] at hm
    exact fun hf0 => hm (by simp [hf0])
  rw [Finset.sum_subset hsub (fun m _ hm => by
    have : (MvPolynomial.C c * f).coeff m = 0 := MvPolynomial.notMem_support_iff.mp hm
    simp [this])]
  refine Finset.sum_congr rfl (fun m _ => ?_)
  rw [MvPolynomial.coeff_C_mul, mul_assoc]

theorem reducePolyLin_sum {n : ℕ} {ι : Type*} (ℓ : ℕ)
    (L : MvPolynomial (MatInvVar n) ℤ →ₗ[ℤ] ℤ)
    (s : Finset ι) (f : ι → MvPolynomial (MatInvVar n) (ZMod ℓ)) :
    reducePolyLin ℓ L (s.sum f) = s.sum (fun i => reducePolyLin ℓ L (f i)) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [reducePolyLin]
  | insert a t ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha, reducePolyLin_add, ih]

theorem reducePolyLin_red {n : ℕ} (ℓ : ℕ)
    (L : MvPolynomial (MatInvVar n) ℤ →ₗ[ℤ] ℤ)
    (F : MvPolynomial (MatInvVar n) ℤ) :
    reducePolyLin ℓ L (redMatInvPoly ℓ F) = ((L F : ℤ) : ZMod ℓ) := by
  classical
  unfold reducePolyLin redMatInvPoly
  have hF_eq : F = F.support.sum (fun m => (F.coeff m) • MvPolynomial.monomial m (1 : ℤ)) := by
    conv_lhs => rw [F.as_sum]
    refine Finset.sum_congr rfl (fun m _ => ?_)
    rw [MvPolynomial.smul_monomial, smul_eq_mul, mul_one]
  have hLF : ((L F : ℤ) : ZMod ℓ) =
      F.support.sum (fun m => ((F.coeff m : ℤ) : ZMod ℓ) * ((L (MvPolynomial.monomial m 1) : ℤ) : ZMod ℓ)) := by
    conv_lhs => rw [hF_eq]
    rw [map_sum, Int.cast_sum]
    refine Finset.sum_congr rfl (fun m _ => ?_)
    rw [LinearMap.map_smul, smul_eq_mul, Int.cast_mul]
  rw [hLF]
  have hsub : (MvPolynomial.map (Int.castRingHom (ZMod ℓ)) F).support ⊆ F.support := by
    intro m hm
    rw [MvPolynomial.mem_support_iff] at hm ⊢
    rw [MvPolynomial.coeff_map] at hm
    exact fun h0 => hm (by simp [h0])
  rw [Finset.sum_subset hsub (fun m _ hm => by
    have : (MvPolynomial.map (Int.castRingHom (ZMod ℓ)) F).coeff m = 0 :=
      MvPolynomial.notMem_support_iff.mp hm
    simp [this])]
  refine Finset.sum_congr rfl (fun m _ => ?_)
  rw [MvPolynomial.coeff_map]
  rfl

/-- Helper: if `φ : A →+ B` is a group homomorphism with finite codomain `B` and finite
kernel `φ.ker`, then `A` is finite. -/
theorem finite_of_finite_ker_and_codomain {A B : Type*} [AddCommGroup A] [AddCommGroup B]
    (φ : A →+ B) (hker : Finite φ.ker) (hB : Finite B) : Finite A := by
  classical
  let hrep : ∀ b : B, (∃ a : A, φ a = b) → { a : A // φ a = b } := fun b h =>
    ⟨Classical.choose h, Classical.choose_spec h⟩
  let embed : A → B × φ.ker := fun a =>
    ⟨φ a, ⟨a - (hrep (φ a) ⟨a, rfl⟩).1, by
      rw [AddMonoidHom.mem_ker, map_sub, (hrep (φ a) ⟨a, rfl⟩).2, sub_self]⟩⟩
  have hinj : Function.Injective embed := by
    intro a₁ a₂ h
    have hb : φ a₁ = φ a₂ := congrArg Prod.fst h
    have hk : a₁ - (hrep (φ a₁) ⟨a₁, rfl⟩).1 = a₂ - (hrep (φ a₂) ⟨a₂, rfl⟩).1 :=
      congrArg (fun p => p.2.1) h
    have hrep_eq : (hrep (φ a₁) ⟨a₁, rfl⟩).1 = (hrep (φ a₂) ⟨a₂, rfl⟩).1 := by
      simp only [hrep, hb]
    rw [hrep_eq] at hk
    exact sub_left_inj.mp hk
  exact Finite.of_injective embed hinj

/-- **Theorem 1.2 (geometric)** (Geometric Brauer finiteness over the original field `K`),
proving the fixed-vector transfer directly from `HasResidualEquationsAt ... D_Br` and
`reducePolyLin` (zero `hMinor_eval` black box!). -/
theorem thm_1_2_1_proof
    {n : ℕ}
    (fg : FinitelyGeneratedSpecializationInput n)
    (br : GeometricBrauerInput n fg.specialRes.M_complex fg.GammaGeneric)
    (hThm112_D : ∃ L_D : ℕ, ∀ (ℓ : ℕ) [Fact ℓ.Prime], L_D ≤ ℓ →
      HasResidualEquationsAt fg.specialRes.M_complex (reducedImage (fg.GammaGeneric ℓ)) br.D_Br)
    (hKonig :
      letI := br.instAddCommGroup
      letI := br.instGroupGalK'
      letI := br.instDistribMulActionK'
      ∀ ℓ : ℕ, Nat.Prime ℓ →
        Finite { b : br.BrGeom // (∃ a : ℕ, (ℓ ^ a) • b = 0) ∧ ∀ g : br.GalK', g • b = b }) :
    letI := br.instAddCommGroup
    letI := br.instGroupGalK
    letI := br.instDistribMulActionK
    Finite { b : br.BrGeom // ∀ g : br.GalK, g • b = b } := by
  classical
  letI := br.instAddCommGroup
  letI := br.instGroupGalK
  letI := br.instDistribMulActionK
  letI := br.instGroupGalK'
  letI := br.instDistribMulActionK'
  obtain ⟨L_D, hL_D⟩ := hThm112_D
  let invTestMat : Matrix (Fin br.transcRank) (Fin br.transcRank) ℤ :=
    fun k j => br.evalPt k (br.actPoly (br.rowIdx k) j)
  have hdet_ne : invTestMat.det ≠ 0 := br.hinvTestMat_det_ne
  let L_all : ℕ := max br.L_Br (max L_D (invTestMat.det.natAbs + 1))
  -- Step 1: Large-prime vanishing via `HasResidualEquationsAt` + `reducePolyLin` + `invTestMat.det ≠ 0`!
  have hlarge_ell : ∀ (ℓ : ℕ), Nat.Prime ℓ → L_all ≤ ℓ →
      ∀ b : br.BrGeom, ℓ • b = 0 → (∀ g : br.GalK', g • b = b) → b = 0 := by
    intro ℓ hℓp hℓ b hb_tor hb_inv
    haveI : Fact ℓ.Prime := ⟨hℓp⟩
    have hℓ_Br : br.L_Br ≤ ℓ := le_trans (le_max_left _ _) hℓ
    have hℓ_D : L_D ≤ ℓ := le_trans (le_max_left _ _) (le_trans (le_max_right _ _) hℓ)
    have hℓ_det : invTestMat.det.natAbs + 1 ≤ ℓ :=
      le_trans (le_max_right _ _) (le_trans (le_max_right _ _) hℓ)
    have hresD := hL_D ℓ hℓ_D
    obtain ⟨φ, hφ_inj, hφ_van⟩ := br.hKummer_inject ℓ hℓ_Br
    let bSub : { x : br.BrGeom // ℓ • x = 0 ∧ ∀ g : br.GalK', g • x = x } := ⟨b, hb_tor, hb_inv⟩
    let bZero : { x : br.BrGeom // ℓ • x = 0 ∧ ∀ g : br.GalK', g • x = x } :=
      ⟨0, smul_zero _, fun g => smul_zero g⟩
    have hφ_eq_zero : ∀ x : { x : br.BrGeom // ℓ • x = 0 ∧ ∀ g : br.GalK', g • x = x }, φ x = 0 := by
      intro x
      -- Deduce `(invTestMat mod ℓ) *ᵥ (φ x) = 0` directly via `reducePolyLin`!
      have hmul0 : (invTestMat.map (Int.castRingHom (ZMod ℓ))).mulVec (φ x) = 0 := by
        ext k
        have hmem :
            Finset.univ.sum (fun j =>
              MvPolynomial.C (φ x j) * redMatInvPoly ℓ (br.actPoly (br.rowIdx k) j)) ∈
              ResidualMatrixRelations (reducedImage (fg.GammaGeneric ℓ)) br.D_Br := by
          refine ⟨?_, fun g hg => hφ_van x (br.rowIdx k) g hg⟩
          exact (MvPolynomial.totalDegree_finsetSum _ _).trans
            (Finset.sup_le fun j _ => by
              calc (MvPolynomial.C (φ x j) * redMatInvPoly ℓ (br.actPoly (br.rowIdx k) j)).totalDegree
                  ≤ (MvPolynomial.C (φ x j)).totalDegree +
                      (redMatInvPoly ℓ (br.actPoly (br.rowIdx k) j)).totalDegree :=
                    MvPolynomial.totalDegree_mul _ _
                _ = 0 + (redMatInvPoly ℓ (br.actPoly (br.rowIdx k) j)).totalDegree := by
                      rw [MvPolynomial.totalDegree_C]
                _ = (redMatInvPoly ℓ (br.actPoly (br.rowIdx k) j)).totalDegree := zero_add _
                _ ≤ (br.actPoly (br.rowIdx k) j).totalDegree := by
                      unfold redMatInvPoly MvPolynomial.totalDegree
                      refine Finset.sup_mono (fun m hm => ?_)
                      rw [MvPolynomial.mem_support_iff] at hm ⊢
                      rw [MvPolynomial.coeff_map] at hm
                      exact fun h0 => hm (by simp [h0])
                _ ≤ br.D_Br := br.hactPoly_deg (br.rowIdx k) j)
        obtain ⟨F, hF_int, hF_red⟩ := (hresD _).mp hmem
        have hzero_F : reducePolyLin ℓ (br.evalPt k) (redMatInvPoly ℓ F) = 0 := by
          rw [reducePolyLin_red, br.hevalPt_vanish k F hF_int, Int.cast_zero]
        rw [hF_red, reducePolyLin_sum] at hzero_F
        have hrew : Finset.univ.sum (fun j =>
            reducePolyLin ℓ (br.evalPt k)
              (MvPolynomial.C (φ x j) * redMatInvPoly ℓ (br.actPoly (br.rowIdx k) j))) =
            (invTestMat.map (Int.castRingHom (ZMod ℓ))).mulVec (φ x) k := by
          simp only [Matrix.mulVec, dotProduct, invTestMat]
          refine Finset.sum_congr rfl (fun j _ => ?_)
          rw [reducePolyLin_C_mul, reducePolyLin_red, mul_comm]
          rfl
        rw [← hrew]
        exact hzero_F
      have hdet_mod_ne : (invTestMat.map (Int.castRingHom (ZMod ℓ))).det ≠ 0 := by
        have hmdet : (invTestMat.map (Int.castRingHom (ZMod ℓ))).det =
            (Int.castRingHom (ZMod ℓ)) invTestMat.det := by
          rw [RingHom.map_det]; rfl
        rw [hmdet]
        intro h0
        change ((invTestMat.det : ℤ) : ZMod ℓ) = 0 at h0
        rw [ZMod.intCast_zmod_eq_zero_iff_dvd] at h0
        have hnat : ℓ ∣ invTestMat.det.natAbs := Int.natCast_dvd.mp h0
        have hle : ℓ ≤ invTestMat.det.natAbs := Nat.le_of_dvd (Int.natAbs_pos.mpr hdet_ne) hnat
        omega
      have hunit : IsUnit (invTestMat.map (Int.castRingHom (ZMod ℓ))).det :=
        isUnit_iff_ne_zero.mpr hdet_mod_ne
      -- Multiply `hmul0` on the left by `M⁻¹` using `Matrix.mulVec_mulVec` & `Matrix.nonsing_inv_mul`!
      have hinv := congrArg (fun v => (invTestMat.map (Int.castRingHom (ZMod ℓ)))⁻¹.mulVec v) hmul0
      rw [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ hunit, Matrix.one_mulVec, Matrix.mulVec_zero] at hinv
      exact hinv
    have hEqSub : bSub = bZero := hφ_inj ((hφ_eq_zero bSub).trans (hφ_eq_zero bZero).symm)
    exact congrArg Subtype.val hEqSub
  -- Step 2: Any element killed by a number whose prime factors are all `≥ L_all` vanishes!
  have hsmall_kill : ∀ (m : ℕ) (b : br.BrGeom), 0 < m → m • b = 0 →
      (∀ g : br.GalK', g • b = b) →
      (∀ p ∈ m.primeFactors, L_all ≤ p) → b = 0 := by
    intro m
    induction m using Nat.strong_induction_on with
    | h m ih =>
      intro b hm_pos hb hinv hbig
      by_cases hm1 : m = 1
      · subst hm1; simpa using hb
      · obtain ⟨p, hp_prime, hp_dvd⟩ := Nat.exists_prime_and_dvd hm1
        have hp_mem : p ∈ m.primeFactors := Nat.mem_primeFactors.mpr ⟨hp_prime, hp_dvd, hm_pos.ne'⟩
        have hp_big : L_all ≤ p := hbig p hp_mem
        obtain ⟨q, hq⟩ := hp_dvd
        have hq_pos : 0 < q := by
          by_contra h0; have : q = 0 := Nat.eq_zero_of_not_pos h0; subst this; simp at hq; omega
        have hq_lt : q < m := by rw [hq]; exact lt_mul_of_one_lt_left hq_pos hp_prime.one_lt
        have hqb_tor : p • (q • b) = 0 := by rw [← mul_nsmul', ← hq]; exact hb
        have hqb_inv : ∀ g : br.GalK', g • (q • b) = q • b := fun g => by rw [smul_comm, hinv g]
        have hqb_zero : q • b = 0 := hlarge_ell p hp_prime hp_big _ hqb_tor hqb_inv
        refine ih q hq_lt b hq_pos hqb_zero hinv (fun r hr => hbig r ?_)
        have hr' := Nat.mem_primeFactors.mp hr
        exact Nat.mem_primeFactors.mpr ⟨hr'.1, hr'.2.1.trans (hq ▸ dvd_mul_left q p), hm_pos.ne'⟩
  -- Step 3: Surjection from finite product of small-prime primary parts onto `Br^{GalK'}`!
  let SmallPrime := { p : Fin L_all // Nat.Prime p.1 }
  let PrimGrp : SmallPrime → Type := fun p =>
    { b : br.BrGeom // (∃ a : ℕ, (p.1.1 ^ a) • b = 0) ∧ ∀ g : br.GalK', g • b = b }
  haveI : ∀ p : SmallPrime, Finite (PrimGrp p) := fun p => hKonig p.1.1 p.2
  haveI : Finite (∀ p : SmallPrime, PrimGrp p) := inferInstance
  let sumMap : (∀ p : SmallPrime, PrimGrp p) → { b : br.BrGeom // ∀ g : br.GalK', g • b = b } :=
    fun f => ⟨Finset.univ.sum (fun p : SmallPrime => (f p).1), fun g => by
      rw [Finset.smul_sum]
      refine Finset.sum_congr rfl (fun p _ => (f p).2.2 g)⟩
  have hsum_surj : Function.Surjective sumMap := by
    rintro ⟨b, hb_inv⟩
    obtain ⟨m, hm_pos, hm_kill⟩ := br.hTorsion b
    have hsplit_aux : ∀ (S : Finset SmallPrime) (e : SmallPrime → ℕ) (m_big : ℕ) (x : br.BrGeom),
        0 < m_big → (∀ r ∈ m_big.primeFactors, L_all ≤ r) →
        (∀ g : br.GalK', g • x = x) →
        ((S.prod (fun p => p.1.1 ^ e p) * m_big) • x = 0) →
        ∃ f : SmallPrime → br.BrGeom,
          (∀ p, p ∉ S → f p = 0) ∧
          (∀ p ∈ S, (p.1.1 ^ e p) • f p = 0 ∧ ∀ g : br.GalK', g • f p = f p) ∧
          x = S.sum f := by
      intro S
      induction S using Finset.induction_on with
      | empty =>
        intro e m_big x hm_big_pos hbig hx_inv hx_kill
        simp only [Finset.prod_empty, one_mul] at hx_kill
        have hx0 : x = 0 := hsmall_kill m_big x hm_big_pos hx_kill hx_inv hbig
        exact ⟨fun _ => 0, fun _ _ => rfl, fun _ h => (Finset.notMem_empty _ h).elim, by simp [hx0]⟩
      | insert a s ha ih =>
        intro e m_big x hm_big_pos hbig hx_inv hx_kill
        rw [Finset.prod_insert ha, mul_assoc] at hx_kill
        let A := a.1.1 ^ e a
        let B := s.prod (fun p => p.1.1 ^ e p) * m_big
        have hcop : Nat.Coprime A B := by
          refine Nat.Coprime.mul_right ?_ ?_
          · refine Nat.Coprime.prod_right (fun p hp => ?_)
            have hne : a.1.1 ≠ p.1.1 := fun heq => ha (by
              have : a = p := Subtype.ext (Fin.ext heq); rwa [this])
            exact ((Nat.coprime_primes a.2 p.2).mpr hne).pow _ _
          · refine Nat.Coprime.pow_left _ ?_
            rw [Nat.Prime.coprime_iff_not_dvd a.2]
            intro hdvd
            have := hbig a.1.1 (Nat.mem_primeFactors.mpr ⟨a.2, hdvd, hm_big_pos.ne'⟩)
            omega
        have hbez := Nat.gcd_eq_gcd_ab A B
        rw [hcop.gcd_eq_one] at hbez
        let u : ℤ := Nat.gcdA A B
        let v : ℤ := Nat.gcdB A B
        let x_a : br.BrGeom := (v * (B : ℤ)) • x
        let x_s : br.BrGeom := (u * (A : ℤ)) • x
        have hx_sum : x = x_a + x_s := by
          have h1 : (1 : ℤ) = v * (B : ℤ) + u * (A : ℤ) := by
            have hbez' : (1 : ℤ) = (A : ℤ) * u + (B : ℤ) * v := by simpa using hbez
            linarith
          calc x = (1 : ℤ) • x := (one_zsmul x).symm
            _ = (v * (B : ℤ) + u * (A : ℤ)) • x := by rw [h1]
            _ = x_a + x_s := add_zsmul x _ _
        have hxa_kill : A • x_a = 0 := by
          have h1 : A • x_a = (v * ((A * B : ℕ) : ℤ)) • x := by
            rw [← natCast_zsmul, ← mul_zsmul]
            congr 1; push_cast; ring
          rw [h1, mul_zsmul, natCast_zsmul, hx_kill, zsmul_zero]
        have hxs_kill : B • x_s = 0 := by
          have h1 : B • x_s = (u * ((A * B : ℕ) : ℤ)) • x := by
            rw [← natCast_zsmul, ← mul_zsmul]
            congr 1; push_cast; ring
          rw [h1, mul_zsmul, natCast_zsmul, hx_kill, zsmul_zero]
        have hxa_inv : ∀ g : br.GalK', g • x_a = x_a := fun g => by simp only [x_a, smul_comm, hx_inv g]
        have hxs_inv : ∀ g : br.GalK', g • x_s = x_s := fun g => by simp only [x_s, smul_comm, hx_inv g]
        obtain ⟨f, hf_out, hf_in, hxs_eq⟩ := ih e m_big x_s hm_big_pos hbig hxs_inv hxs_kill
        refine ⟨Function.update f a x_a, ?_, ?_, ?_⟩
        · intro p hp
          have hpa : p ≠ a := fun h => hp (h ▸ Finset.mem_insert_self a s)
          have hps : p ∉ s := fun h => hp (Finset.mem_insert_of_mem h)
          rw [Function.update_of_ne hpa]; exact hf_out p hps
        · intro p hp
          rcases Finset.mem_insert.mp hp with rfl | hps
          · rw [Function.update_self]; exact ⟨hxa_kill, hxa_inv⟩
          · have hpa : p ≠ a := fun h => ha (h ▸ hps)
            rw [Function.update_of_ne hpa]; exact hf_in p hps
        · rw [Finset.sum_insert ha, Function.update_self, hx_sum]
          congr 1; rw [hxs_eq]
          refine Finset.sum_congr rfl (fun p hp => ?_)
          have hpa : p ≠ a := fun h => ha (h ▸ hp)
          rw [Function.update_of_ne hpa]
    let P_small := Finset.univ.prod (fun p : SmallPrime => p.1.1 ^ m.factorization p.1.1)
    have hP_dvd : P_small ∣ m := by
      have hgen : ∀ T : Finset SmallPrime, (T.prod (fun p => p.1.1 ^ m.factorization p.1.1)) ∣ m := by
        intro T
        induction T using Finset.induction_on with
        | empty => simp
        | insert a s ha ih =>
          rw [Finset.prod_insert ha]
          have hcop : Nat.Coprime (a.1.1 ^ m.factorization a.1.1)
              (s.prod (fun p => p.1.1 ^ m.factorization p.1.1)) := by
            refine Nat.Coprime.prod_right (fun p hp => ?_)
            have hne : a.1.1 ≠ p.1.1 := fun heq => ha (by
              have : a = p := Subtype.ext (Fin.ext heq); rwa [this])
            exact ((Nat.coprime_primes a.2 p.2).mpr hne).pow _ _
          exact hcop.mul_dvd_of_dvd_of_dvd (Nat.ordProj_dvd m a.1.1) ih
      exact hgen Finset.univ
    let m_big := m / P_small
    have hm_eq : P_small * m_big = m := Nat.mul_div_cancel' hP_dvd
    have hm_big_pos : 0 < m_big := by
      by_contra h0; have : m_big = 0 := Nat.eq_zero_of_not_pos h0; rw [this, mul_zero] at hm_eq; omega
    have hm_big_primes : ∀ r ∈ m_big.primeFactors, L_all ≤ r := by
      intro r hr
      have hr' := Nat.mem_primeFactors.mp hr
      by_contra hlt
      have hr_lt : r < L_all := Nat.lt_of_not_le hlt
      let rp : SmallPrime := ⟨⟨r, hr_lt⟩, hr'.1⟩
      have hdvd_P : r ^ m.factorization r ∣ P_small :=
        Finset.dvd_prod_of_mem (fun p : SmallPrime => p.1.1 ^ m.factorization p.1.1) (Finset.mem_univ rp)
      have hdvd_mul : r ^ (m.factorization r + 1) ∣ m := by
        have h1 : r ^ (m.factorization r + 1) ∣ P_small * m_big := by
          rw [pow_succ]; exact mul_dvd_mul hdvd_P hr'.2.1
        rwa [hm_eq] at h1
      have hle := (hr'.1.pow_dvd_iff_le_factorization hm_pos.ne').mp hdvd_mul
      omega
    obtain ⟨f, _, hf_in, hb_eq⟩ := hsplit_aux Finset.univ (fun p => m.factorization p.1.1)
      m_big b hm_big_pos hm_big_primes hb_inv (by rw [hm_eq]; exact hm_kill)
    refine ⟨fun p => ⟨f p, ⟨m.factorization p.1.1, (hf_in p (Finset.mem_univ p)).1⟩,
      (hf_in p (Finset.mem_univ p)).2⟩, Subtype.ext hb_eq.symm⟩
  haveI : Finite { b : br.BrGeom // ∀ g : br.GalK', g • b = b } :=
    Finite.of_surjective sumMap hsum_surj
  -- Step 4: Descent to original `GalK`.
  let descMap : { b : br.BrGeom // ∀ g : br.GalK, g • b = b } →
      { b : br.BrGeom // ∀ g : br.GalK', g • b = b } :=
    fun x => ⟨x.1, fun g => by rw [br.hresGal_compat g x.1]; exact x.2 (br.resGal g)⟩
  have hdesc_inj : Function.Injective descMap := fun _ _ h => Subtype.ext (congrArg (fun t => t.1) h)
  exact Finite.of_injective descMap hdesc_inj

/-- **Theorem 1.2 (arithmetic)** (Arithmetic Brauer finiteness for regular integral proper flat
`ℤ`-schemes). -/
theorem thm_1_2_2_proof
    {n : ℕ}
    (fg : FinitelyGeneratedSpecializationInput n)
    (br : GeometricBrauerInput n fg.specialRes.M_complex fg.GammaGeneric)
    (ar : ArithmeticBrauerInput)
    (hGeom_fin :
      letI := br.instAddCommGroup
      letI := br.instGroupGalK
      letI := br.instDistribMulActionK
      Finite { b : br.BrGeom // ∀ g : br.GalK, g • b = b })
    (hGeom_inj :
      letI := br.instAddCommGroup
      letI := br.instGroupGalK
      letI := br.instDistribMulActionK
      ∃ ι : ar.BrGeomInvY → { b : br.BrGeom // ∀ g : br.GalK, g • b = b },
        Function.Injective ι)
    (hDTorsion :
      letI := ar.instAddCommGroupX
      Finite { x : ar.BrX // ar.alterationDeg • x = 0 }) :
    Finite ar.BrX := by
  classical
  letI := ar.instAddCommGroupX
  letI := ar.instAddCommGroupY
  letI := ar.instAddCommGroupSha
  letI := ar.instAddCommGroupGeomY
  letI := br.instAddCommGroup
  letI := br.instGroupGalK
  letI := br.instDistribMulActionK
  obtain ⟨ι, hι_inj⟩ := hGeom_inj
  haveI : Finite ar.BrGeomInvY := Finite.of_injective ι hι_inj
  obtain ⟨K₁, K₂, Q, hQgrp, π, ψ, _, _, _, ⟨S, hS_cov⟩, hπ_surj, hψ_ker⟩ :=
    ar.hQin_exact_subquotient
  letI := hQgrp
  haveI : Finite ar.Sha := ar.hSha_finite
  haveI : Finite Q := Finite.of_surjective π hπ_surj
  haveI : Finite ψ.ker := by
    let incl : ψ.ker → K₁ := fun x => ⟨x.1.1, by
      have h := hψ_ker x.1 0 (by rw [map_zero]; exact x.2)
      simpa using h⟩
    have hinj : Function.Injective incl := fun a b h =>
      Subtype.ext (Subtype.ext (congrArg (fun t => t.1) h))
    exact Finite.of_injective incl hinj
  haveI : Finite K₂ := finite_of_finite_ker_and_codomain ψ inferInstance inferInstance
  haveI : Finite ar.qinBeta.ker := by
    let cov : S × K₂ → ar.qinBeta.ker := fun p =>
      if h : (p.1 : ar.BrY) + (p.2 : ar.BrY) ∈ ar.qinBeta.ker then
        ⟨(p.1 : ar.BrY) + (p.2 : ar.BrY), h⟩
      else 0
    have hsurj : Function.Surjective cov := by
      rintro ⟨y, hy⟩
      obtain ⟨s, hs, hys⟩ := hS_cov y hy
      refine ⟨⟨⟨s, hs⟩, ⟨y - s, hys⟩⟩, ?_⟩
      have heq : s + (y - s) = y := by abel
      have hmem : s + (y - s) ∈ ar.qinBeta.ker := by rwa [heq]
      simp only [cov, hmem, ↓reduceDIte]
      exact Subtype.ext heq
    exact Finite.of_surjective cov hsurj
  haveI : Finite ar.BrY := finite_of_finite_ker_and_codomain ar.qinBeta inferInstance inferInstance
  haveI : Finite ar.pullback.ker := by
    let incl : ar.pullback.ker → { x : ar.BrX // ar.alterationDeg • x = 0 } :=
      fun x => ⟨x.1, ar.hKer_killed_by_deg x.1 x.2⟩
    have hinj : Function.Injective incl := fun a b h => Subtype.ext (congrArg (fun t => t.1) h)
    exact Finite.of_injective incl hinj
  exact finite_of_finite_ker_and_codomain ar.pullback inferInstance inferInstance

end IntegralMTBrauer.Proofs
