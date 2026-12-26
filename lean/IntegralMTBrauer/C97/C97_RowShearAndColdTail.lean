-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import IntegralMTBrauer.Defs.C97Interfaces
public import IntegralMTBrauer.C97.C97_QuotientSeparation
public import IntegralMTBrauer.C97.C97_FiniteWireRealization
public import IntegralMTBrauer.C97.C97_ColumnShearCarry
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Data.ZMod.Basic
public import Mathlib.GroupTheory.Index

import IntegralMTBrauer.Proofs.P1_RadiusAndMixed
import Mathlib.Tactic

namespace IntegralMTBrauer

@[expose] public section

/-! ### Theorem 4.3(2): Cold Low-Binary Tail via Quotient Flag-Size Subtraction &
Row-Shear Carry Bound / Upper-Target Row Arrows (`v1` lines 1317–1321, 1468–1477, M §5.1, §9.2c–d)

1. **Part 1 (Cold Low-Binary Tail Without Any Cold-Restriction Premise):**
   - For `N = 2^(a+b) * ℓ` (`ℓ > 0`) and clipped low-digit count `u_eff = min u a`:
     - Defines the full binary subgroup `fullBinSub a b ℓ := { x : Fin 2 → ZMod N | (2^(a+b)) • x = 0 }`
       (proved equal to `range (ℓ • ·)`, i.e. `K = ℓ B₀`) and the low-binary subgroup
       `lowBinSub a b u ℓ := { x : Fin 2 → ZMod N | (2^(min u a)) • x = 0 }`
       (proved equal to `range ((2^(a+b - min u a) * ℓ) • ·)`, i.e. `Δ = B₁`).
     - Proves `lowBinSub_le_fullBinSub` (`Δ ≤ K`), eventual unclipped equality `min u a = u`
       whenever `u ≤ a`, exact `AddEquiv`s `fullBinSub a b ℓ ≃+ (Fin 2 → ZMod (2^(a+b)))` and
       `lowBinSub a b u ℓ ≃+ (Fin 2 → ZMod (2^(min u a)))`, and exact finite cardinalities:
       `Nat.card (fullBinSub a b ℓ) = (2^(a+b))^2`,
       `Nat.card (lowBinSub a b u ℓ) = (2^(min u a))^2`,
       `Nat.card (fullBinSub a b ℓ ⧸ (lowBinSub a b u ℓ).addSubgroupOf (fullBinSub a b ℓ)) = (2^(a + b - min u a))^2`.
     - Invokes `real_quotient_flag_size_sub_cast` (`C97_FiniteWireRealization`) on
       `G = fullSeq 2 NSeq`, `Δ = lowBinSub`, `K = fullBinSub` to prove
       `cold_low_binary_tail_of_equal_band_size`: equal full-resolution binary-band sizes on
       `[-a, b)` and `[-a + u, b)` force `W.size (W.restrict incl_low Z) = 0` and hence
       `W.restrict incl_low Z = W.cold H_low` with ZERO cold-restriction premise!
     - Also proves the restriction-composition law `restrict_comp_eq`:
       `W.restrict i (W.restrict j Z) = W.restrict (W.compHom j i) Z` from existing `WireOrderSystem` laws.
2. **Part 2 (Row-Shear Natural-Division Carry Bound & Upper-Target Row Arrows):**
   - Defines `rowShearOne r` (`(x, y) ↦ (x, y + ∑ i, r_i x_i)`), `rowShearOneEquiv r` (inverse `-r`),
     two-copy `rowShearTwo r`, `rowShearTwoEquiv r`, and coordinatewise box readings `rowBoxProd L Q`
     and `rowBoxProdTwo L Q`.
   - Proves `rowShearOne_box_carry_exists` & `rowShearOne_box_carry_card_le` via the sign-free
     natural-division carry `H = s + ∑ (rᵢ⁺ aᵢ + rᵢ⁻ (L - aᵢ)) < L * (1 + ∑ |rᵢ|)`, yielding
     `rowShearTwo_box_carry_card_le` (`≤ (1 + ∑ |rᵢ|)^2`), two-way
     `condH_rowBoxProdTwo_rowShearTwo_le` (`≤ 2 * Real.log (1 + ∑ |rᵢ|)`), and scalar `n = 1`
     specialization `condH_rowBoxProdTwo_rowShearTwo_scalar_le`.
   - Chains `condH_rowBoxProdTwo_rowShearTwo_le` with `Proofs.lem_4_1_mixed_refine_proof`
     (`row_shear_box_disp_le_of_lem_4_1`), `subpower_shear_disp_tendsto_zero`,
     `shear_actual_disp_tendsto_zero`, and two-stage interval length retention on `[flagMin, flagMax]`
     for the dual weight-`0` index-`h` upper target `Y_h_full` (`flagMin ≤ fullState₁, fullState₂ ≤ Y_h_full ≤ flagMax`)
     to prove `row_arrow_from_upperTarget_of_vanishing_shear` and the combined
     `row_flag_all_of_rowShear_and_coldTail` (discharging all three clauses of `hRow_flag_all`). -/

/-! #### Part 1: Cold Low-Binary Tail via `real_quotient_flag_size_sub_cast` -/

section ColdLowBinaryTailPart1

/-- Full binary subgroup `K_bin = { x : Fin 2 → ZMod (2^(a+b) * ℓ) | (2^(a+b)) • x = 0 }`. -/
def fullBinSub (a b ℓ : ℕ) : AddSubgroup (Fin 2 → ZMod (2 ^ (a + b) * ℓ)) where
  carrier := { x | (2 ^ (a + b) : ℕ) • x = 0 }
  zero_mem' := by simp
  add_mem' := fun {x y} hx hy => by
    change (2 ^ (a + b) : ℕ) • (x + y) = 0
    rw [smul_add, hx, hy, add_zero]
  neg_mem' := fun {x} hx => by
    change (2 ^ (a + b) : ℕ) • (-x) = 0
    rw [smul_neg, hx, neg_zero]

/-- Clipped low-binary subgroup `Δ_low = { x : Fin 2 → ZMod (2^(a+b) * ℓ) | (2^(min u a)) • x = 0 }`.
For early indices where `u > a`, `min u a` clips safely to `a`; once `u ≤ a`, `min u a = u`. -/
def lowBinSub (a b u ℓ : ℕ) : AddSubgroup (Fin 2 → ZMod (2 ^ (a + b) * ℓ)) where
  carrier := { x | (2 ^ (min u a) : ℕ) • x = 0 }
  zero_mem' := by simp
  add_mem' := fun {x y} hx hy => by
    change (2 ^ (min u a) : ℕ) • (x + y) = 0
    rw [smul_add, hx, hy, add_zero]
  neg_mem' := fun {x} hx => by
    change (2 ^ (min u a) : ℕ) • (-x) = 0
    rw [smul_neg, hx, neg_zero]

/-- Eventual unclipped equality: when `u ≤ a`, `lowBinSub a b u ℓ` is the exact `2^u`-torsion subgroup. -/
theorem lowBinSub_eq_of_le {a b u ℓ : ℕ} (hu : u ≤ a) :
    (lowBinSub a b u ℓ : Set (Fin 2 → ZMod (2 ^ (a + b) * ℓ))) =
      { x | (2 ^ u : ℕ) • x = 0 } := by
  ext x
  simp [lowBinSub, min_eq_left hu]

/-- **Core Subgroup Inclusion (`Δ_low ≤ K_bin`):**
Since `min u a ≤ a ≤ a + b`, `2 ^ (min u a) ∣ 2 ^ (a + b)`, so `lowBinSub a b u ℓ ≤ fullBinSub a b ℓ`. -/
theorem lowBinSub_le_fullBinSub (a b u ℓ : ℕ) :
    lowBinSub a b u ℓ ≤ fullBinSub a b ℓ := by
  intro x hx
  change (2 ^ (min u a) : ℕ) • x = 0 at hx
  change (2 ^ (a + b) : ℕ) • x = 0
  have hle : min u a ≤ a + b := le_trans (min_le_right u a) (Nat.le_add_right a b)
  have hpow : 2 ^ (a + b) = 2 ^ (a + b - min u a) * 2 ^ (min u a) := by
    rw [← pow_add, Nat.sub_add_cancel hle]
  rw [congrArg (· • x) hpow, mul_smul, hx, smul_zero]

/-- Helper: general torsion-subgroup `AddEquiv` `{ x : Fin 2 → ZMod (d * m) | d • x = 0 } ≃+ (Fin 2 → ZMod d)`
for positive `d, m : ℕ` (with `x ∈ ker(d • ·) ↔ ∃ y, m • y = x`). -/
private def torsionSubEquiv (d m : ℕ) (hd : 0 < d) (hm : 0 < m) :
    ({ x : Fin 2 → ZMod (d * m) | d • x = 0 } : Set (Fin 2 → ZMod (d * m))) ≃
      (Fin 2 → ZMod d) := by
  haveI : NeZero d := ⟨hd.ne'⟩
  haveI : NeZero (d * m) := ⟨(Nat.mul_pos hd hm).ne'⟩
  refine
    { toFun := fun x j => (((x.1 j).val / m : ℕ) : ZMod d)
      invFun := fun v =>
        ⟨fun j => ((m * (v j).val : ℕ) : ZMod (d * m)), by
          change d • (fun j => ((m * (v j).val : ℕ) : ZMod (d * m))) = 0
          funext j
          simp only [Pi.smul_apply, Pi.zero_apply, nsmul_eq_mul]
          have hrew : (d : ZMod (d * m)) * ((m * (v j).val : ℕ) : ZMod (d * m)) =
              (((d * m : ℕ) : ZMod (d * m)) * ((v j).val : ZMod (d * m))) := by
            push_cast; ring
          rw [hrew, ZMod.natCast_self, zero_mul]⟩
      left_inv := fun x => by
        apply Subtype.ext
        funext j
        have hx0 : d • (x.1 j) = 0 := congrFun x.2 j
        rw [nsmul_eq_mul] at hx0
        have hdvd_dm : d * m ∣ d * (x.1 j).val := by
          rw [← ZMod.natCast_eq_zero_iff]
          simpa [Nat.cast_mul, ZMod.natCast_zmod_val] using hx0
        have hm_dvd : m ∣ (x.1 j).val := (Nat.mul_dvd_mul_iff_left hd).mp hdvd_dm
        have hlt_d : (x.1 j).val / m < d :=
          Nat.div_lt_of_lt_mul (lt_of_lt_of_eq (ZMod.val_lt (x.1 j)) (mul_comm d m))
        have hval_eq : (((x.1 j).val / m : ℕ) : ZMod d).val = (x.1 j).val / m := by
          rw [ZMod.val_natCast, Nat.mod_eq_of_lt hlt_d]
        dsimp only
        rw [hval_eq, Nat.mul_div_cancel' hm_dvd, ZMod.natCast_zmod_val]
      right_inv := fun v => by
        funext j
        have hv_lt : (v j).val < d := ZMod.val_lt (v j)
        have hprod_lt : m * (v j).val < d * m := by
          rw [mul_comm d m]
          exact Nat.mul_lt_mul_of_pos_left hv_lt hm
        have hval_prod : ((m * (v j).val : ℕ) : ZMod (d * m)).val = m * (v j).val := by
          rw [ZMod.val_natCast, Nat.mod_eq_of_lt hprod_lt]
        dsimp only
        rw [hval_prod, Nat.mul_div_right _ hm, ZMod.natCast_zmod_val] }

/-- Characterization of `fullBinSub a b ℓ` as `range (ℓ • ·)` (i.e. `K = ℓ B₀`). -/
theorem mem_fullBinSub_iff_exists_mul {a b ℓ : ℕ} (hℓ : 0 < ℓ)
    (x : Fin 2 → ZMod (2 ^ (a + b) * ℓ)) :
    x ∈ fullBinSub a b ℓ ↔ ∃ y : Fin 2 → ZMod (2 ^ (a + b) * ℓ), ℓ • y = x := by
  have : NeZero (2 ^ (a + b) * ℓ) := ⟨(Nat.mul_pos (Nat.pow_pos Nat.zero_lt_two) hℓ).ne'⟩
  constructor
  · intro hx
    refine ⟨fun j => (((x j).val / ℓ : ℕ) : ZMod (2 ^ (a + b) * ℓ)), ?_⟩
    funext j
    have hx0 : (2 ^ (a + b) : ℕ) • (x j) = 0 := congrFun hx j
    rw [nsmul_eq_mul] at hx0
    have hdvd : 2 ^ (a + b) * ℓ ∣ 2 ^ (a + b) * (x j).val := by
      rw [← ZMod.natCast_eq_zero_iff]
      simpa [Nat.cast_mul, ZMod.natCast_zmod_val] using hx0
    have hℓ_dvd : ℓ ∣ (x j).val := (Nat.mul_dvd_mul_iff_left (Nat.pow_pos Nat.zero_lt_two)).mp hdvd
    simp only [Pi.smul_apply, nsmul_eq_mul]
    rw [← Nat.cast_mul, Nat.mul_div_cancel' hℓ_dvd, ZMod.natCast_zmod_val]
  · rintro ⟨y, rfl⟩
    change (2 ^ (a + b) : ℕ) • (ℓ • y) = 0
    rw [← mul_smul]
    funext j
    simp only [Pi.smul_apply, Pi.zero_apply, nsmul_eq_mul, ZMod.natCast_self, zero_mul]

/-- Characterization of `lowBinSub a b u ℓ` as `range ((2^(a+b - min u a) * ℓ) • ·)` (i.e. `Δ = B₁`). -/
theorem mem_lowBinSub_iff_exists_mul {a b u ℓ : ℕ} (hℓ : 0 < ℓ)
    (x : Fin 2 → ZMod (2 ^ (a + b) * ℓ)) :
    x ∈ lowBinSub a b u ℓ ↔
      ∃ y : Fin 2 → ZMod (2 ^ (a + b) * ℓ), (2 ^ (a + b - min u a) * ℓ) • y = x := by
  have hle : min u a ≤ a + b := le_trans (min_le_right u a) (Nat.le_add_right a b)
  have hN_eq : 2 ^ (a + b) * ℓ = 2 ^ (min u a) * (2 ^ (a + b - min u a) * ℓ) := by
    rw [← mul_assoc, ← pow_add, Nat.add_sub_cancel' hle]
  have : NeZero (2 ^ (a + b) * ℓ) := ⟨(Nat.mul_pos (Nat.pow_pos Nat.zero_lt_two) hℓ).ne'⟩
  let m : ℕ := 2 ^ (a + b - min u a) * ℓ
  constructor
  · intro hx
    refine ⟨fun j => (((x j).val / m : ℕ) : ZMod (2 ^ (a + b) * ℓ)), ?_⟩
    funext j
    have hx0 : (2 ^ (min u a) : ℕ) • (x j) = 0 := congrFun hx j
    rw [nsmul_eq_mul] at hx0
    have hdvd : 2 ^ (min u a) * m ∣ 2 ^ (min u a) * (x j).val := by
      rw [← hN_eq, ← ZMod.natCast_eq_zero_iff]
      simpa [Nat.cast_mul, ZMod.natCast_zmod_val] using hx0
    have hm_dvd : m ∣ (x j).val := (Nat.mul_dvd_mul_iff_left (Nat.pow_pos Nat.zero_lt_two)).mp hdvd
    simp only [Pi.smul_apply, nsmul_eq_mul]
    change (m : ZMod (2 ^ (a + b) * ℓ)) * (((x j).val / m : ℕ) : ZMod (2 ^ (a + b) * ℓ)) = x j
    rw [← Nat.cast_mul, Nat.mul_div_cancel' hm_dvd, ZMod.natCast_zmod_val]
  · rintro ⟨y, rfl⟩
    change (2 ^ (min u a) : ℕ) • (m • y) = 0
    rw [← mul_smul]
    have hmul : 2 ^ (min u a) * m = 2 ^ (a + b) * ℓ := hN_eq.symm
    rw [congrArg (· • y) hmul]
    funext j
    simp only [Pi.smul_apply, Pi.zero_apply, nsmul_eq_mul, ZMod.natCast_self, zero_mul]

/-- Exact cardinality of `fullBinSub a b ℓ`: `(2 ^ (a + b)) ^ 2`. -/
theorem card_fullBinSub {a b ℓ : ℕ} (hℓ : 0 < ℓ) :
    Nat.card (fullBinSub a b ℓ) = (2 ^ (a + b)) ^ 2 := by
  have hd : 0 < 2 ^ (a + b) := Nat.pow_pos Nat.zero_lt_two
  have : NeZero (2 ^ (a + b)) := ⟨hd.ne'⟩
  have heq : Nat.card (fullBinSub a b ℓ) = Nat.card (Fin 2 → ZMod (2 ^ (a + b))) :=
    Nat.card_congr (torsionSubEquiv (2 ^ (a + b)) ℓ hd hℓ)
  rw [heq, Nat.card_eq_fintype_card, Fintype.card_pi, ZMod.card]
  simp [sq]

/-- Exact cardinality of `lowBinSub a b u ℓ`: `(2 ^ (min u a)) ^ 2`. -/
theorem card_lowBinSub {a b u ℓ : ℕ} (hℓ : 0 < ℓ) :
    Nat.card (lowBinSub a b u ℓ) = (2 ^ (min u a)) ^ 2 := by
  have hle : min u a ≤ a + b := le_trans (min_le_right u a) (Nat.le_add_right a b)
  have hN_eq : 2 ^ (a + b) * ℓ = 2 ^ (min u a) * (2 ^ (a + b - min u a) * ℓ) := by
    rw [← mul_assoc, ← pow_add, Nat.add_sub_cancel' hle]
  have hd : 0 < 2 ^ (min u a) := Nat.pow_pos Nat.zero_lt_two
  have hm : 0 < 2 ^ (a + b - min u a) * ℓ := Nat.mul_pos (Nat.pow_pos Nat.zero_lt_two) hℓ
  have : NeZero (2 ^ (min u a)) := ⟨hd.ne'⟩
  let e_cast : (Fin 2 → ZMod (2 ^ (a + b) * ℓ)) ≃+
      (Fin 2 → ZMod (2 ^ (min u a) * (2 ^ (a + b - min u a) * ℓ))) :=
    AddEquiv.piCongrRight fun _ => ZMod.ringEquivCongr hN_eq |>.toAddEquiv
  have heq1 : Nat.card (lowBinSub a b u ℓ) =
      Nat.card ({ x : Fin 2 → ZMod (2 ^ (min u a) * (2 ^ (a + b - min u a) * ℓ)) |
        (2 ^ (min u a) : ℕ) • x = 0 } : Set _) := by
    refine Nat.card_congr
      { toFun := fun x => ⟨e_cast x.1, by
          have hx : (2 ^ (min u a) : ℕ) • x.1 = 0 := x.2
          change (2 ^ (min u a) : ℕ) • e_cast x.1 = 0
          rw [← map_nsmul, hx, map_zero]⟩
        invFun := fun y => ⟨e_cast.symm y.1, by
          have hy : (2 ^ (min u a) : ℕ) • y.1 = 0 := y.2
          change (2 ^ (min u a) : ℕ) • e_cast.symm y.1 = 0
          rw [← map_nsmul, hy, map_zero]⟩
        left_inv := fun x => Subtype.ext (e_cast.symm_apply_apply x.1)
        right_inv := fun y => Subtype.ext (e_cast.apply_symm_apply y.1) }
  rw [heq1, Nat.card_congr (torsionSubEquiv (2 ^ (min u a)) (2 ^ (a + b - min u a) * ℓ) hd hm),
    Nat.card_eq_fintype_card, Fintype.card_pi, ZMod.card]
  simp [sq]

/-- **Exact Quotient Binary-Band Cardinality (`|(K_bin) ⧸ (Δ_low)| = (2 ^ (a + b - min u a)) ^ 2`):**
Models the shifted binary band `[-a + min u a, b)` of exact width `a + b - min u a`. -/
theorem card_fullBinSub_quot_lowBinSub {a b u ℓ : ℕ} (hℓ : 0 < ℓ) :
    Nat.card (fullBinSub a b ℓ ⧸ (lowBinSub a b u ℓ).addSubgroupOf (fullBinSub a b ℓ)) =
      (2 ^ (a + b - min u a)) ^ 2 := by
  have hle_sub : lowBinSub a b u ℓ ≤ fullBinSub a b ℓ := lowBinSub_le_fullBinSub a b u ℓ
  have hle_nat : min u a ≤ a + b := le_trans (min_le_right u a) (Nat.le_add_right a b)
  let H := (lowBinSub a b u ℓ).addSubgroupOf (fullBinSub a b ℓ)
  have hcard_H : Nat.card H = Nat.card (lowBinSub a b u ℓ) := by
    refine Nat.card_congr
      { toFun := fun x => ⟨x.1.1, x.2⟩
        invFun := fun y => ⟨⟨y.1, hle_sub y.2⟩, y.2⟩
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl }
  have hlag : Nat.card H * H.index = Nat.card (fullBinSub a b ℓ) :=
    AddSubgroup.card_mul_index H
  have hidx_eq : H.index = Nat.card (fullBinSub a b ℓ ⧸ H) := rfl
  rw [hidx_eq, hcard_H, card_lowBinSub hℓ, card_fullBinSub hℓ] at hlag
  have hsplit : (2 ^ (a + b)) ^ 2 = (2 ^ (min u a)) ^ 2 * (2 ^ (a + b - min u a)) ^ 2 := by
    rw [← mul_pow, ← pow_add, Nat.add_sub_cancel' hle_nat]
  rw [hsplit] at hlag
  exact Nat.eq_of_mul_eq_mul_left (Nat.pow_pos (Nat.pow_pos Nat.zero_lt_two)) hlag

/-- **Cold Low-Binary Tail via `real_quotient_flag_size_sub_cast` (ZERO Cold-Restriction Premise!):**
Applies `real_quotient_flag_size_sub_cast` to `G = fullSeq 2 NSeq`, `Δ = lowBinSub`, `K = fullBinSub`
(with `Δ ≤ K` proved above). When both ordinary binary bands `[-a, b)` (on `K`) and `[-a + u, b)`
(on `K / Δ`) contain the full resolution interval and hence share the same binary-band size `S_band`
(e.g. `2 * C_res + 2 * h_idx` by M (5.3)), proves BOTH:
1. `W.size (W.restrict incl_low Z) = 0` (hence `≤ 0`), AND
2. `W.restrict incl_low Z = W.cold H_low`! -/
theorem cold_low_binary_tail_of_equal_band_size
    {W : WireOrderSystem} {kSeq : ℕ → ℝ}
    (aSeq bSeq uSeq ℓSeq : ℕ → ℕ)
    (real : FiniteWireSeqRealization W kSeq (fun m => 2 ^ (aSeq m + bSeq m) * ℓSeq m))
    {A H_bin H_low : W.Obj}
    (incl_bin : W.Hom H_bin A) (incl_low : W.Hom H_low A)
    (hA : A = real.realObj (MixedSubquotSeq.fullSeq 2 (fun m => 2 ^ (aSeq m + bSeq m) * ℓSeq m)))
    (hHbin : H_bin = real.realObj
      ((MixedSubquotSeq.fullSeq 2 (fun m => 2 ^ (aSeq m + bSeq m) * ℓSeq m)).subSeq
        (fun m => fullBinSub (aSeq m) (bSeq m) (ℓSeq m))
        (fun _ => bot_le) (fun _ => le_top)))
    (hHlow : H_low = real.realObj
      ((MixedSubquotSeq.fullSeq 2 (fun m => 2 ^ (aSeq m + bSeq m) * ℓSeq m)).subSeq
        (fun m => lowBinSub (aSeq m) (bSeq m) (uSeq m) (ℓSeq m))
        (fun _ => bot_le) (fun _ => le_top)))
    (hincl_bin : W.castHom hHbin hA incl_bin =
      real.realHom ((MixedSubquotSeq.fullSeq 2 (fun m => 2 ^ (aSeq m + bSeq m) * ℓSeq m)).subIncl
        (fun m => fullBinSub (aSeq m) (bSeq m) (ℓSeq m))
        (fun _ => bot_le) (fun _ => le_top)))
    (hincl_low : W.castHom hHlow hA incl_low =
      real.realHom ((MixedSubquotSeq.fullSeq 2 (fun m => 2 ^ (aSeq m + bSeq m) * ℓSeq m)).subIncl
        (fun m => lowBinSub (aSeq m) (bSeq m) (uSeq m) (ℓSeq m))
        (fun _ => bot_le) (fun _ => le_top)))
    (Z : W.State A) (S_band : ℝ)
    (hsize_bin : W.size (W.restrict incl_bin Z) = S_band)
    (hsize_quot :
      let G := MixedSubquotSeq.fullSeq 2 (fun m => 2 ^ (aSeq m + bSeq m) * ℓSeq m)
      let Δ := fun m => lowBinSub (aSeq m) (bSeq m) (uSeq m) (ℓSeq m)
      let K := fun m => fullBinSub (aSeq m) (bSeq m) (ℓSeq m)
      let hΔK : ∀ m, Δ m ≤ K m := fun m => lowBinSub_le_fullBinSub (aSeq m) (bSeq m) (uSeq m) (ℓSeq m)
      let GmodΔ := G.quotSeq Δ (fun _ => bot_le) (fun _ => le_top)
      let q : W.Hom A (real.realObj GmodΔ) :=
        W.castHom hA.symm rfl (real.realHom (G.quotMk Δ (fun _ => bot_le) (fun _ => le_top)))
      let incl_Q := real.realHom (GmodΔ.subIncl K hΔK (fun _ => le_top))
      W.size (W.restrict incl_Q (W.pushforward q Z)) = S_band) :
    W.size (W.restrict incl_low Z) = 0 ∧
    W.restrict incl_low Z = W.cold H_low := by
  let G := MixedSubquotSeq.fullSeq 2 (fun m => 2 ^ (aSeq m + bSeq m) * ℓSeq m)
  let Δ := fun m => lowBinSub (aSeq m) (bSeq m) (uSeq m) (ℓSeq m)
  let K := fun m => fullBinSub (aSeq m) (bSeq m) (ℓSeq m)
  have hsub := real_quotient_flag_size_sub_cast real G Δ K
    (fun _ => bot_le) (fun m => lowBinSub_le_fullBinSub (aSeq m) (bSeq m) (uSeq m) (ℓSeq m))
    (fun _ => le_top) incl_bin incl_low hA hHbin hHlow hincl_bin hincl_low Z
  have hdiff : W.size (W.restrict incl_bin Z) - W.size (W.restrict incl_low Z) = S_band := by
    rw [hsub.2.2]
    exact hsize_quot
  have hzero : W.size (W.restrict incl_low Z) = 0 := by linarith
  have hcold : W.restrict incl_low Z = W.cold H_low :=
    (W.eq_of_le_of_size_eq (W.cold_le (W.restrict incl_low Z))
      (by rw [W.size_cold, hzero])).symm
  exact ⟨hzero, hcold⟩

/-- **Restriction-Composition Law from Existing `WireOrderSystem` Rules:**
For composable injections `i : K ↪ H` and `j : H ↪ G` with `j ∘ i` injective,
`W.restrict i (W.restrict j Z) = W.restrict (W.compHom j i) Z`. -/
theorem restrict_comp_eq {W : WireOrderSystem} {K H G : W.Obj}
    (i : W.Hom K H) (j : W.Hom H G)
    (hi : W.IsInj i) (hj : W.IsInj j) (hji : W.IsInj (W.compHom j i))
    (hassoc : W.compHom j (W.compHom i (W.idHom K)) = W.compHom (W.compHom j i) (W.idHom K))
    (Z : W.State G) :
    W.restrict i (W.restrict j Z) = W.restrict (W.compHom j i) Z := by
  have hiff : ∀ T : W.State K,
      W.le T (W.restrict i (W.restrict j Z)) ↔ W.le T (W.restrict (W.compHom j i) Z) := by
    intro T
    constructor
    · intro hle
      have h1 : W.Arrow (W.idHom K) T (W.restrict i (W.restrict j Z)) := W.arrow_of_le hle
      have h2 : W.Arrow (W.compHom i (W.idHom K)) T (W.restrict j Z) :=
        (W.arrow_restrict_iff i hi (W.idHom K) T (W.restrict j Z)).mp h1
      have h3 : W.Arrow (W.compHom j (W.compHom i (W.idHom K))) T Z :=
        (W.arrow_restrict_iff j hj (W.compHom i (W.idHom K)) T Z).mp h2
      rw [hassoc] at h3
      have h4 : W.Arrow (W.idHom K) T (W.restrict (W.compHom j i) Z) :=
        (W.arrow_restrict_iff (W.compHom j i) hji (W.idHom K) T Z).mpr h3
      exact W.le_of_arrow_id h4
    · intro hle
      have h1 : W.Arrow (W.idHom K) T (W.restrict (W.compHom j i) Z) := W.arrow_of_le hle
      have h2 : W.Arrow (W.compHom (W.compHom j i) (W.idHom K)) T Z :=
        (W.arrow_restrict_iff (W.compHom j i) hji (W.idHom K) T Z).mp h1
      rw [← hassoc] at h2
      have h3 : W.Arrow (W.compHom i (W.idHom K)) T (W.restrict j Z) :=
        (W.arrow_restrict_iff j hj (W.compHom i (W.idHom K)) T Z).mpr h2
      have h4 : W.Arrow (W.idHom K) T (W.restrict i (W.restrict j Z)) :=
        (W.arrow_restrict_iff i hi (W.idHom K) T (W.restrict j Z)).mpr h3
      exact W.le_of_arrow_id h4
  exact W.le_antisymm
    ((hiff (W.restrict i (W.restrict j Z))).mp (W.le_refl _))
    ((hiff (W.restrict (W.compHom j i) Z)).mpr (W.le_refl _))

end ColdLowBinaryTailPart1

/-! #### Part 2: Row-Shear Natural-Division Carry Bound & Upper-Target Row Arrows -/

section RowShearCarryAndArrowsPart2

/-- Single-copy direct-sum row shear on `(Fin n → ZMod N) × ZMod N`:
`(x, y) ↦ (x, y + ∑ i, (r i : ZMod N) * x i)`. -/
def rowShearOne {n N : ℕ} (r : Fin n → ℤ) :
    (Fin n → ZMod N) × ZMod N → (Fin n → ZMod N) × ZMod N :=
  fun p => (p.1, p.2 + ∑ i : Fin n, (r i : ZMod N) * p.1 i)

/-- `rowShearOne (-r)` is the exact left/right inverse of `rowShearOne r`. -/
theorem rowShearOne_neg_comp {n N : ℕ} (r : Fin n → ℤ) (p : (Fin n → ZMod N) × ZMod N) :
    rowShearOne (-r) (rowShearOne r p) = p := by
  rcases p with ⟨x, y⟩
  simp only [rowShearOne, Pi.neg_apply, Int.cast_neg, neg_mul, Finset.sum_neg_distrib,
    add_neg_cancel_right]

/-- `rowShearOne r` as an explicit bijection on `(Fin n → ZMod N) × ZMod N`. -/
def rowShearOneEquiv {n N : ℕ} (r : Fin n → ℤ) :
    ((Fin n → ZMod N) × ZMod N) ≃ ((Fin n → ZMod N) × ZMod N) where
  toFun := rowShearOne r
  invFun := rowShearOne (-r)
  left_inv := rowShearOne_neg_comp r
  right_inv p := by simpa using rowShearOne_neg_comp (-r) p

/-- Two-copy row shear on `((Fin n → ZMod N) × ZMod N) × ((Fin n → ZMod N) × ZMod N)`. -/
def rowShearTwo {n N : ℕ} (r : Fin n → ℤ) :
    ((Fin n → ZMod N) × ZMod N) × ((Fin n → ZMod N) × ZMod N) →
      ((Fin n → ZMod N) × ZMod N) × ((Fin n → ZMod N) × ZMod N) :=
  Prod.map (rowShearOne r) (rowShearOne r)

/-- `rowShearTwo (-r)` is the exact inverse of `rowShearTwo r`. -/
theorem rowShearTwo_neg_comp {n N : ℕ} (r : Fin n → ℤ)
    (p : ((Fin n → ZMod N) × ZMod N) × ((Fin n → ZMod N) × ZMod N)) :
    rowShearTwo (-r) (rowShearTwo r p) = p := by
  rcases p with ⟨p₁, p₂⟩
  exact Prod.ext (rowShearOne_neg_comp r p₁) (rowShearOne_neg_comp r p₂)

/-- `rowShearTwo r` as an explicit bijection on two real copies. -/
def rowShearTwoEquiv {n N : ℕ} (r : Fin n → ℤ) :
    (((Fin n → ZMod N) × ZMod N) × ((Fin n → ZMod N) × ZMod N)) ≃
      (((Fin n → ZMod N) × ZMod N) × ((Fin n → ZMod N) × ZMod N)) :=
  (rowShearOneEquiv r).prodCongr (rowShearOneEquiv r)

/-- Coordinatewise box reading `(Fin n → ZMod (Q * L)) × ZMod (Q * L) → (Fin n → ZMod Q) × ZMod Q`. -/
def rowBoxProd {n : ℕ} (L Q : ℕ) :
    (Fin n → ZMod (Q * L)) × ZMod (Q * L) → (Fin n → ZMod Q) × ZMod Q :=
  fun p => (fun i => (((p.1 i).val / L : ℕ) : ZMod Q), ((p.2.val / L : ℕ) : ZMod Q))

/-- Two-copy coordinatewise row box reading. -/
def rowBoxProdTwo {n : ℕ} (L Q : ℕ) :
    ((Fin n → ZMod (Q * L)) × ZMod (Q * L)) × ((Fin n → ZMod (Q * L)) × ZMod (Q * L)) →
      ((Fin n → ZMod Q) × ZMod Q) × ((Fin n → ZMod Q) × ZMod Q) :=
  Prod.map (rowBoxProd L Q) (rowBoxProd L Q)

private lemma zmod_row_box_div_val {L Q : ℕ} (hL : 0 < L) (hQ : 0 < Q) (x : ZMod (Q * L)) :
    haveI : NeZero Q := ⟨hQ.ne'⟩
    (((x.val / L : ℕ) : ZMod Q)).val = x.val / L := by
  have : NeZero Q := ⟨hQ.ne'⟩
  have : NeZero (Q * L) := ⟨(Nat.mul_pos hQ hL).ne'⟩
  have hlt : x.val / L < Q := Nat.div_lt_of_lt_mul (lt_of_lt_of_eq (ZMod.val_lt x) (mul_comm Q L))
  rw [ZMod.val_natCast, Nat.mod_eq_of_lt hlt]

/-- **Exact Single-Copy Row-Shear Carry Formula (Sign-Free Natural-Division Form):**
Setting `H = s + ∑ (rᵢ⁺ aᵢ + rᵢ⁻ (L - aᵢ)) < L * (1 + ∑ |rᵢ|)`, proves `c := H / L < 1 + ∑ |rᵢ|`
and `(rowShearOne r (x, y)).2.val / L = Y + ∑ (rᵢ : ZMod Q) * Xᵢ - (colNegSum r : ZMod Q) + (c : ZMod Q)`. -/
theorem rowShearOne_box_carry_exists {n L Q : ℕ} (hL : 0 < L) (hQ : 0 < Q) (r : Fin n → ℤ)
    (p : (Fin n → ZMod (Q * L)) × ZMod (Q * L)) :
    ∃ c : ℕ, c < 1 + ∑ i : Fin n, (r i).natAbs ∧
      rowBoxProd L Q (rowShearOne r p) =
        ((rowBoxProd L Q p).1,
         (rowBoxProd L Q p).2 + ∑ i : Fin n, (r i : ZMod Q) * (rowBoxProd L Q p).1 i -
           (colNegSum r : ZMod Q) + (c : ZMod Q)) := by
  have : NeZero Q := ⟨hQ.ne'⟩
  have : NeZero (Q * L) := ⟨(Nat.mul_pos hQ hL).ne'⟩
  rcases p with ⟨x, y⟩
  set X : Fin n → ZMod Q := fun i => (((x i).val / L : ℕ) : ZMod Q)
  set Y : ZMod Q := ((y.val / L : ℕ) : ZMod Q)
  set z : ZMod (Q * L) := y + ∑ i : Fin n, (r i : ZMod (Q * L)) * x i
  have hX_val : ∀ i : Fin n, (X i).val = (x i).val / L := fun i => zmod_row_box_div_val hL hQ (x i)
  have hY_val : Y.val = y.val / L := zmod_row_box_div_val hL hQ y
  let a : Fin n → ℕ := fun i => (x i).val % L
  let s : ℕ := y.val % L
  have ha_lt : ∀ i : Fin n, a i < L := fun i => Nat.mod_lt (x i).val hL
  have hs_lt : s < L := Nat.mod_lt y.val hL
  let rPos : Fin n → ℕ := fun i => if 0 ≤ r i then (r i).natAbs else 0
  let rNeg : Fin n → ℕ := fun i => if r i < 0 then (r i).natAbs else 0
  have hr_split : ∀ i : Fin n, r i = (rPos i : ℤ) - (rNeg i : ℤ) := by
    intro i
    by_cases h : 0 ≤ r i
    · have hlt : ¬ r i < 0 := not_lt.mpr h
      simp only [rPos, rNeg, h, hlt, ↓reduceIte, Nat.cast_zero, sub_zero]
      exact (Int.natAbs_of_nonneg h).symm
    · have hlt : r i < 0 := lt_of_not_ge h
      simp only [rPos, rNeg, h, hlt, ↓reduceIte, Nat.cast_zero, zero_sub]
      omega
  have hr_abs : ∀ i : Fin n, rPos i + rNeg i = (r i).natAbs := by
    intro i
    by_cases h : 0 ≤ r i
    · have hlt : ¬ r i < 0 := not_lt.mpr h
      simp [rPos, rNeg, h, hlt]
    · have hlt : r i < 0 := lt_of_not_ge h
      simp [rPos, rNeg, h, hlt]
  let H : ℕ := s + ∑ i : Fin n, (rPos i * a i + rNeg i * (L - a i))
  have hH_lt : H < L * (1 + ∑ i : Fin n, (r i).natAbs) := by
    have hsum_le : ∑ i : Fin n, (rPos i * a i + rNeg i * (L - a i)) ≤
        L * ∑ i : Fin n, (r i).natAbs := by
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun i _ => ?_
      have h1 : rPos i * a i ≤ rPos i * L := Nat.mul_le_mul_left _ (ha_lt i).le
      have h2 : rNeg i * (L - a i) ≤ rNeg i * L := Nat.mul_le_mul_left _ (Nat.sub_le L (a i))
      calc rPos i * a i + rNeg i * (L - a i)
          ≤ rPos i * L + rNeg i * L := Nat.add_le_add h1 h2
        _ = (rPos i + rNeg i) * L := (Nat.add_mul _ _ _).symm
        _ = L * (r i).natAbs := by rw [hr_abs i, mul_comm]
    dsimp only [H]
    rw [Nat.mul_add, mul_one]
    exact Nat.add_lt_add_of_lt_of_le hs_lt hsum_le
  let c : ℕ := H / L
  have hc_lt : c < 1 + ∑ i : Fin n, (r i).natAbs :=
    Nat.div_lt_of_lt_mul hH_lt
  have hx_decomp : ∀ i : Fin n, ((x i).val : ℤ) = (L : ℤ) * ((X i).val : ℤ) + (a i : ℤ) := by
    intro i
    have h := (Nat.div_add_mod (x i).val L).symm
    have h' : (x i).val = L * (X i).val + a i := by rwa [hX_val i]
    exact_mod_cast h'
  have hy_decomp : (y.val : ℤ) = (L : ℤ) * (Y.val : ℤ) + (s : ℤ) := by
    have h := (Nat.div_add_mod y.val L).symm
    have h' : y.val = L * Y.val + s := by rwa [hY_val]
    exact_mod_cast h'
  let Z_int : ℤ := (y.val : ℤ) + ∑ i : Fin n, r i * ((x i).val : ℤ)
  have hZ_cast : (Z_int : ZMod (Q * L)) = z := by
    simp only [Z_int, z, Int.cast_add, Int.cast_natCast, Int.cast_sum, Int.cast_mul,
      ZMod.natCast_zmod_val]
  have hdvd : ((Q * L : ℕ) : ℤ) ∣ ((z.val : ℤ) - Z_int) := by
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
    simp only [Int.cast_sub, Int.cast_natCast, ZMod.natCast_zmod_val, hZ_cast, sub_self]
  rcases hdvd with ⟨m, hm⟩
  have hH_decomp : (H : ℤ) = (L : ℤ) * (c : ℤ) + ((H % L : ℕ) : ℤ) := by
    have h := (Nat.div_add_mod H L).symm
    exact_mod_cast h
  have hrem_nn : (0 : ℤ) ≤ ((H % L : ℕ) : ℤ) := Int.natCast_nonneg _
  have hrem_lt : ((H % L : ℕ) : ℤ) < (L : ℤ) := Nat.cast_lt.mpr (Nat.mod_lt H hL)
  have hL_pos_z : (0 : ℤ) < (L : ℤ) := Int.natCast_pos.mpr hL
  have hZ_split : Z_int =
      (L : ℤ) * ((Y.val : ℤ) + (∑ i : Fin n, r i * ((X i).val : ℤ)) - (colNegSum r : ℤ)) + (H : ℤ) := by
    have hterm_eq : ∀ i : Fin n,
        r i * (a i : ℤ) =
          -((rNeg i : ℤ) * (L : ℤ)) +
            (((rPos i * a i + rNeg i * (L - a i) : ℕ) : ℤ)) := by
      intro i
      rw [hr_split i, Nat.cast_add, Nat.cast_mul, Nat.cast_mul,
        Nat.cast_sub (ha_lt i).le]
      ring
    have hsum_x : ∑ i : Fin n, r i * ((x i).val : ℤ) =
        (L : ℤ) * (∑ i : Fin n, r i * ((X i).val : ℤ)) - (L : ℤ) * (colNegSum r : ℤ) +
          ∑ i : Fin n, (((rPos i * a i + rNeg i * (L - a i) : ℕ) : ℤ)) := by
      have h1 : ∑ i : Fin n, r i * ((x i).val : ℤ) =
          ∑ i : Fin n, ((L : ℤ) * (r i * ((X i).val : ℤ)) - (L : ℤ) * (rNeg i : ℤ) +
            (((rPos i * a i + rNeg i * (L - a i) : ℕ) : ℤ))) := by
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [hx_decomp i, mul_add, hterm_eq i]
        ring
      rw [h1, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
      have hneg_eq : (∑ i : Fin n, (rNeg i : ℤ)) = (colNegSum r : ℤ) := by
        unfold colNegSum
        rw [Nat.cast_sum]
      rw [hneg_eq]
    dsimp only [Z_int, H]
    rw [hy_decomp, hsum_x, Nat.cast_add, Nat.cast_sum]
    ring
  have hz_eq : (z.val : ℤ) =
      (L : ℤ) * ((Y.val : ℤ) + (∑ i : Fin n, r i * ((X i).val : ℤ)) - (colNegSum r : ℤ) +
        (c : ℤ) + (Q : ℤ) * m) + ((H % L : ℕ) : ℤ) := by
    have hz_m : (z.val : ℤ) = Z_int + ((Q * L : ℕ) : ℤ) * m := eq_add_of_sub_eq' hm
    rw [hz_m, hZ_split, hH_decomp, Nat.cast_mul]
    ring
  have hdiv_eq : ((z.val / L : ℕ) : ℤ) =
      (Y.val : ℤ) + (∑ i : Fin n, r i * ((X i).val : ℤ)) - (colNegSum r : ℤ) +
        (c : ℤ) + (Q : ℤ) * m := by
    rw [Int.natCast_ediv, hz_eq, Int.mul_add_ediv_left _ _ hL_pos_z.ne',
      Int.ediv_eq_zero_of_lt hrem_nn hrem_lt, add_zero]
  have hmodQ : (((z.val / L : ℕ) : ZMod Q)) =
      Y + (∑ i : Fin n, (r i : ZMod Q) * X i) - (colNegSum r : ZMod Q) + (c : ZMod Q) := by
    have hcast := congrArg (Int.cast : ℤ → ZMod Q) hdiv_eq
    simp only [Int.cast_natCast, Int.cast_add, Int.cast_sub, Int.cast_sum, Int.cast_mul,
      ZMod.natCast_zmod_val, ZMod.natCast_self, zero_mul, add_zero] at hcast
    exact hcast
  refine ⟨c, hc_lt, ?_⟩
  exact Prod.ext rfl hmodQ

/-- **Single-Copy Row-Shear Carry Cardinality Bound (`≤ 1 + ∑ i, |r_i|`):** -/
theorem rowShearOne_box_carry_card_le {n L Q : ℕ} (hL : 0 < L) (hQ : 0 < Q) (r : Fin n → ℤ)
    (b : (Fin n → ZMod Q) × ZMod Q) :
    haveI : NeZero Q := ⟨hQ.ne'⟩
    haveI : NeZero (Q * L) := ⟨(Nat.mul_pos hQ hL).ne'⟩
    ((readingFiber (rowBoxProd L Q) b).image (fun p => rowBoxProd L Q (rowShearOne r p))).card ≤
      1 + ∑ i : Fin n, (r i).natAbs := by
  have : NeZero Q := ⟨hQ.ne'⟩
  have : NeZero (Q * L) := ⟨(Nat.mul_pos hQ hL).ne'⟩
  let M : ℕ := 1 + ∑ i : Fin n, (r i).natAbs
  let cand : Fin M → (Fin n → ZMod Q) × ZMod Q := fun t =>
    (b.1, b.2 + ∑ i : Fin n, (r i : ZMod Q) * b.1 i - (colNegSum r : ZMod Q) + (t.1 : ZMod Q))
  have hsub :
      (readingFiber (rowBoxProd L Q) b).image (fun p => rowBoxProd L Q (rowShearOne r p)) ⊆
        Finset.univ.image cand := by
    intro q hq
    rcases Finset.mem_image.mp hq with ⟨p, hp, rfl⟩
    have hpb : rowBoxProd L Q p = b := (Finset.mem_filter.mp hp).2
    rcases rowShearOne_box_carry_exists hL hQ r p with ⟨c, hc_lt, heq⟩
    rw [hpb] at heq
    refine Finset.mem_image.mpr ⟨⟨c, hc_lt⟩, Finset.mem_univ _, ?_⟩
    exact heq.symm
  calc ((readingFiber (rowBoxProd L Q) b).image (fun p => rowBoxProd L Q (rowShearOne r p))).card
      ≤ (Finset.univ.image cand).card := Finset.card_le_card hsub
    _ ≤ (Finset.univ : Finset (Fin M)).card := Finset.card_image_le
    _ = M := by simp

/-- **Two-Copy Row-Shear Carry Cardinality Bound (`≤ (1 + ∑ i, |r_i|)^2`):** -/
theorem rowShearTwo_box_carry_card_le {n L Q : ℕ} (hL : 0 < L) (hQ : 0 < Q) (r : Fin n → ℤ)
    (b : ((Fin n → ZMod Q) × ZMod Q) × ((Fin n → ZMod Q) × ZMod Q)) :
    haveI : NeZero Q := ⟨hQ.ne'⟩
    haveI : NeZero (Q * L) := ⟨(Nat.mul_pos hQ hL).ne'⟩
    ((readingFiber (rowBoxProdTwo L Q) b).image (fun p => rowBoxProdTwo L Q (rowShearTwo r p))).card ≤
      (1 + ∑ i : Fin n, (r i).natAbs) ^ 2 := by
  have : NeZero Q := ⟨hQ.ne'⟩
  have : NeZero (Q * L) := ⟨(Nat.mul_pos hQ hL).ne'⟩
  let S₁ := (readingFiber (rowBoxProd L Q) b.1).image (fun p => rowBoxProd L Q (rowShearOne r p))
  let S₂ := (readingFiber (rowBoxProd L Q) b.2).image (fun p => rowBoxProd L Q (rowShearOne r p))
  have hsub :
      (readingFiber (rowBoxProdTwo L Q) b).image (fun p => rowBoxProdTwo L Q (rowShearTwo r p)) ⊆
        S₁ ×ˢ S₂ := by
    intro q hq
    rcases Finset.mem_image.mp hq with ⟨⟨p₁, p₂⟩, hp, rfl⟩
    have hpb : rowBoxProdTwo L Q (p₁, p₂) = b := (Finset.mem_filter.mp hp).2
    have h1 : rowBoxProd L Q p₁ = b.1 := congrArg Prod.fst hpb
    have h2 : rowBoxProd L Q p₂ = b.2 := congrArg Prod.snd hpb
    refine Finset.mem_product.mpr ⟨?_, ?_⟩
    · exact Finset.mem_image.mpr ⟨p₁, Finset.mem_filter.mpr ⟨Finset.mem_univ _, h1⟩, rfl⟩
    · exact Finset.mem_image.mpr ⟨p₂, Finset.mem_filter.mpr ⟨Finset.mem_univ _, h2⟩, rfl⟩
  calc ((readingFiber (rowBoxProdTwo L Q) b).image (fun p => rowBoxProdTwo L Q (rowShearTwo r p))).card
      ≤ (S₁ ×ˢ S₂).card := Finset.card_le_card hsub
    _ = S₁.card * S₂.card := Finset.card_product S₁ S₂
    _ ≤ (1 + ∑ i : Fin n, (r i).natAbs) * (1 + ∑ i : Fin n, (r i).natAbs) :=
        Nat.mul_le_mul (rowShearOne_box_carry_card_le hL hQ r b.1)
          (rowShearOne_box_carry_card_le hL hQ r b.2)
    _ = (1 + ∑ i : Fin n, (r i).natAbs) ^ 2 := (sq _).symm

/-- **Two-Way Conditional Entropy Bound for Direct-Sum Row Shear (`≤ 2 * log (1 + ∑ i, |r_i|)`):** -/
theorem condH_rowBoxProdTwo_rowShearTwo_le {n L Q : ℕ} (hL : 0 < L) (hQ : 0 < Q) (r : Fin n → ℤ) :
    haveI : NeZero Q := ⟨hQ.ne'⟩
    haveI : NeZero (Q * L) := ⟨(Nat.mul_pos hQ hL).ne'⟩
    condH (fun p => rowBoxProdTwo L Q (rowShearTwo r p)) (rowBoxProdTwo L Q) ≤
      2 * Real.log (1 + (∑ i : Fin n, (r i).natAbs : ℝ)) ∧
    condH (rowBoxProdTwo L Q) (fun p => rowBoxProdTwo L Q (rowShearTwo r p)) ≤
      2 * Real.log (1 + (∑ i : Fin n, (r i).natAbs : ℝ)) := by
  have : NeZero Q := ⟨hQ.ne'⟩
  have : NeZero (Q * L) := ⟨(Nat.mul_pos hQ hL).ne'⟩
  let M : ℕ := 1 + ∑ i : Fin n, (r i).natAbs
  have hM_pos : 0 < M ^ 2 := Nat.pow_pos (by dsimp [M]; omega)
  have hlog_eq : Real.log ((M ^ 2 : ℕ) : ℝ) =
      2 * Real.log (1 + (∑ i : Fin n, (r i).natAbs : ℝ)) := by
    rw [Nat.cast_pow, Real.log_pow]
    simp [M]
  have h1 : condH (fun p => rowBoxProdTwo L Q (rowShearTwo r p)) (rowBoxProdTwo L Q) ≤
      2 * Real.log (1 + (∑ i : Fin n, (r i).natAbs : ℝ)) := by
    have h := condH_le_log_of_bounded_overlap
      (fun p => rowBoxProdTwo L Q (rowShearTwo r p)) (rowBoxProdTwo L Q) hM_pos
      (rowShearTwo_box_carry_card_le hL hQ r)
    rwa [hlog_eq] at h
  have h2 : condH (rowBoxProdTwo L Q) (fun p => rowBoxProdTwo L Q (rowShearTwo r p)) ≤
      2 * Real.log (1 + (∑ i : Fin n, (r i).natAbs : ℝ)) := by
    have hrev : ∀ b : ((Fin n → ZMod Q) × ZMod Q) × ((Fin n → ZMod Q) × ZMod Q),
        ((readingFiber (fun p => rowBoxProdTwo L Q (rowShearTwo r p)) b).image (rowBoxProdTwo L Q)).card ≤
          M ^ 2 := by
      intro b
      have hcard_eq :
          ((readingFiber (fun p => rowBoxProdTwo L Q (rowShearTwo r p)) b).image (rowBoxProdTwo L Q)).card =
          ((readingFiber (rowBoxProdTwo L Q) b).image (fun p => rowBoxProdTwo L Q (rowShearTwo (-r) p))).card := by
        refine Finset.card_bij (fun y _ => y) ?_ ?_ ?_
        · intro y hy
          rcases Finset.mem_image.mp hy with ⟨p, hp, rfl⟩
          have hpb : rowBoxProdTwo L Q (rowShearTwo r p) = b := (Finset.mem_filter.mp hp).2
          refine Finset.mem_image.mpr ⟨rowShearTwo r p, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hpb⟩, ?_⟩
          rw [rowShearTwo_neg_comp]
        · intro _ _ _ _ h; exact h
        · intro y hy
          rcases Finset.mem_image.mp hy with ⟨p, hp, rfl⟩
          have hpb : rowBoxProdTwo L Q p = b := (Finset.mem_filter.mp hp).2
          refine ⟨rowBoxProdTwo L Q (rowShearTwo (-r) p), ?_, rfl⟩
          refine Finset.mem_image.mpr ⟨rowShearTwo (-r) p, ?_, rfl⟩
          refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
          have hinv : rowShearTwo r (rowShearTwo (-r) p) = p := by
            simpa using rowShearTwo_neg_comp (-r) p
          dsimp only
          rw [hinv, hpb]
      rw [hcard_eq]
      have hsum_neg : ∑ i : Fin n, ((-r) i).natAbs = ∑ i : Fin n, (r i).natAbs := by
        refine Finset.sum_congr rfl fun i _ => by simp
      have hle := rowShearTwo_box_carry_card_le hL hQ (-r) b
      simpa [M, hsum_neg] using hle
    have h := condH_le_log_of_bounded_overlap
      (rowBoxProdTwo L Q) (fun p => rowBoxProdTwo L Q (rowShearTwo r p)) hM_pos hrev
    rwa [hlog_eq] at h
  exact ⟨h1, h2⟩

/-- **Scalar (`n = 1`) Row-Shear Specialization (`≤ 2 * log (1 + |r|)`):** -/
theorem condH_rowBoxProdTwo_rowShearTwo_scalar_le {L Q : ℕ} (hL : 0 < L) (hQ : 0 < Q) (r : ℤ) :
    haveI : NeZero Q := ⟨hQ.ne'⟩
    haveI : NeZero (Q * L) := ⟨(Nat.mul_pos hQ hL).ne'⟩
    condH (fun p => rowBoxProdTwo L Q (rowShearTwo (fun _ : Fin 1 => r) p)) (rowBoxProdTwo L Q) ≤
      2 * Real.log (1 + (r.natAbs : ℝ)) ∧
    condH (rowBoxProdTwo L Q) (fun p => rowBoxProdTwo L Q (rowShearTwo (fun _ : Fin 1 => r) p)) ≤
      2 * Real.log (1 + (r.natAbs : ℝ)) := by
  have : NeZero Q := ⟨hQ.ne'⟩
  have : NeZero (Q * L) := ⟨(Nat.mul_pos hQ hL).ne'⟩
  simpa using condH_rowBoxProdTwo_rowShearTwo_le (n := 1) hL hQ (fun _ : Fin 1 => r)

/-- **Lemma 4.1 Normalized Row-Shear Displacement Bound:**
Chains `condH_rowBoxProdTwo_rowShearTwo_le` with `Proofs.lem_4_1_mixed_refine_proof` to bound
the normalized reading distance between `rowBoxProdTwo L Q` and `rowBoxProdTwo L Q ∘ rowShearTwo r`
by `2 * C_read * √(2 * log (1 + ∑ i, |r_i|) / log k)`. -/
theorem row_shear_box_disp_le_of_lem_4_1 {n L Q : ℕ} (hL : 0 < L) (hQ : 0 < Q) (r : Fin n → ℤ)
    {C_read k d_shear : ℝ} (hC : 0 ≤ C_read) (hk : 1 < k)
    (inp₁ inp₂ : BusemannCloudInput)
    (ht₁ : inp₁.t = C_read / Real.sqrt (Real.log k))
    (ht₂ : inp₂.t = C_read / Real.sqrt (Real.log k))
    (hLP₁ :
      haveI : NeZero Q := ⟨hQ.ne'⟩
      haveI : NeZero (Q * L) := ⟨(Nat.mul_pos hQ hL).ne'⟩
      inp₁.L_P = shannonH (fun p => (rowBoxProdTwo L Q p, rowBoxProdTwo L Q (rowShearTwo r p))))
    (hLP₂ :
      haveI : NeZero Q := ⟨hQ.ne'⟩
      haveI : NeZero (Q * L) := ⟨(Nat.mul_pos hQ hL).ne'⟩
      inp₂.L_P = shannonH (fun p => (rowBoxProdTwo L Q p, rowBoxProdTwo L Q (rowShearTwo r p))))
    (hLQ₁ :
      haveI : NeZero Q := ⟨hQ.ne'⟩
      haveI : NeZero (Q * L) := ⟨(Nat.mul_pos hQ hL).ne'⟩
      inp₁.L_Q = shannonH (rowBoxProdTwo (n := n) L Q))
    (hLQ₂ :
      haveI : NeZero Q := ⟨hQ.ne'⟩
      haveI : NeZero (Q * L) := ⟨(Nat.mul_pos hQ hL).ne'⟩
      inp₂.L_Q = shannonH (fun p => rowBoxProdTwo L Q (rowShearTwo r p)))
    (htri : d_shear ≤ inp₁.dist + inp₂.dist) :
    d_shear ≤
      2 * C_read * Real.sqrt (2 * Real.log (1 + (∑ i : Fin n, (r i).natAbs : ℝ)) / Real.log k) := by
  have : NeZero Q := ⟨hQ.ne'⟩
  have : NeZero (Q * L) := ⟨(Nat.mul_pos hQ hL).ne'⟩
  have hcond := condH_rowBoxProdTwo_rowShearTwo_le hL hQ r
  have hdiff₁ : inp₁.L_P - inp₁.L_Q =
      condH (fun p => rowBoxProdTwo L Q (rowShearTwo r p)) (rowBoxProdTwo L Q) := by
    rw [hLP₁, hLQ₁, shannonH_prod_comm]; rfl
  have hdiff₂ : inp₂.L_P - inp₂.L_Q =
      condH (rowBoxProdTwo L Q) (fun p => rowBoxProdTwo L Q (rowShearTwo r p)) := by
    rw [hLP₂, hLQ₂]; rfl
  have hmr := Proofs.lem_4_1_mixed_refine_proof.2 inp₁ inp₂ d_shear
    (by rw [ht₁, ht₂]) (by rw [hLP₁, hLP₂])
    (by rw [hdiff₁]; exact condH_nonneg _ _) (by rw [hdiff₂]; exact condH_nonneg _ _) htri
  rw [ht₁, hdiff₁, hdiff₂] at hmr
  have hlog_pos : 0 < Real.log k := Real.log_pos hk
  have hsqrt_pos : 0 < Real.sqrt (Real.log k) := Real.sqrt_pos.mpr hlog_pos
  have h1 : Real.sqrt (condH (fun p => rowBoxProdTwo L Q (rowShearTwo r p)) (rowBoxProdTwo L Q)) ≤
      Real.sqrt (2 * Real.log (1 + (∑ i : Fin n, (r i).natAbs : ℝ))) :=
    Real.sqrt_le_sqrt hcond.1
  have h2 : Real.sqrt (condH (rowBoxProdTwo L Q) (fun p => rowBoxProdTwo L Q (rowShearTwo r p))) ≤
      Real.sqrt (2 * Real.log (1 + (∑ i : Fin n, (r i).natAbs : ℝ))) :=
    Real.sqrt_le_sqrt hcond.2
  have harg_nn : 0 ≤ 2 * Real.log (1 + (∑ i : Fin n, (r i).natAbs : ℝ)) := by
    have hge1 : (1 : ℝ) ≤ 1 + (∑ i : Fin n, (r i).natAbs : ℝ) := by
      have : (0 : ℝ) ≤ ∑ i : Fin n, ((r i).natAbs : ℝ) :=
        Finset.sum_nonneg fun i _ => Nat.cast_nonneg _
      linarith
    exact mul_nonneg (by norm_num) (Real.log_nonneg hge1)
  have hdiv_sq :
      Real.sqrt (2 * Real.log (1 + (∑ i : Fin n, (r i).natAbs : ℝ))) / Real.sqrt (Real.log k) =
      Real.sqrt (2 * Real.log (1 + (∑ i : Fin n, (r i).natAbs : ℝ)) / Real.log k) :=
    (Real.sqrt_div harg_nn (Real.log k)).symm
  calc d_shear
      ≤ C_read / Real.sqrt (Real.log k) *
          (Real.sqrt (2 * Real.log (1 + (∑ i : Fin n, (r i).natAbs : ℝ))) +
           Real.sqrt (2 * Real.log (1 + (∑ i : Fin n, (r i).natAbs : ℝ)))) :=
        hmr.trans (mul_le_mul_of_nonneg_left (add_le_add h1 h2)
          (div_nonneg hC hsqrt_pos.le))
    _ = 2 * C_read * (Real.sqrt (2 * Real.log (1 + (∑ i : Fin n, (r i).natAbs : ℝ))) /
          Real.sqrt (Real.log k)) := by ring
    _ = 2 * C_read * Real.sqrt (2 * Real.log (1 + (∑ i : Fin n, (r i).natAbs : ℝ)) /
          Real.log k) := by rw [hdiv_sq]

/-- **Dual Upper-Target Row Arrows Derived from Actual Row-Shear Carry, Lemma 4.1, Isometric
Transfer, and Two-Stage Interval Retention (Eliminates `hRow_flag_all`'s Arrow Clauses!):**
Directly invokes `row_shear_box_disp_le_of_lem_4_1` on actual `BusemannCloudInput` refinements of
`rowBoxProdTwo` & `rowShearTwo` and `shear_actual_disp_tendsto_zero` on the shared product metric
space `(ProdState m, prodDist m)` with general row-shear isometry `prodShear m r`, then composes
through the weight-`0` flag-index-`h` upper target `Y_h_full` (`flagMin ≤ fullState₁, fullState₂ ≤ Y_h_full ≤ flagMax`)
to prove `W.Arrow rowHom (ρ_mix fullState₁) rowState ∧ W.Arrow rowHom (ρ_mix fullState₂) rowState`. -/
theorem row_arrow_from_upperTarget_of_vanishing_shear
    {n : ℕ} {W : WireOrderSystem} {A RowTgt : W.Obj}
    {FullState BinState : Type*}
    (fullLe : FullState → FullState → Prop)
    (fullSize : FullState → ℝ)
    (ρ_mix : FullState → W.State A)
    (π_bin : W.State A → BinState) (binSize : BinState → ℝ)
    (flagMin flagMax : FullState)
    (hstep_mix : ∀ U V : FullState, fullLe U V →
      0 ≤ W.size (ρ_mix V) - W.size (ρ_mix U) ∧
      W.size (ρ_mix V) - W.size (ρ_mix U) ≤ fullSize V - fullSize U)
    (hstep_bin : ∀ U V : FullState, fullLe U V →
      0 ≤ binSize (π_bin (ρ_mix V)) - binSize (π_bin (ρ_mix U)) ∧
      binSize (π_bin (ρ_mix V)) - binSize (π_bin (ρ_mix U)) ≤
        W.size (ρ_mix V) - W.size (ρ_mix U))
    (hbin_full :
      binSize (π_bin (ρ_mix flagMax)) - binSize (π_bin (ρ_mix flagMin)) =
        fullSize flagMax - fullSize flagMin)
    (hinterval_order :
      (∀ U V : FullState, fullLe flagMin U → fullLe U V → fullLe V flagMax →
        W.size (ρ_mix V) - W.size (ρ_mix U) = fullSize V - fullSize U) →
      ∀ U V : FullState, fullLe flagMin U → fullLe U V → fullLe V flagMax →
        W.le (ρ_mix U) (ρ_mix V))
    (rowHom : W.Hom A RowTgt) (rowState : W.State RowTgt)
    (Y_h_full fullState₁ fullState₂ : FullState)
    (hmin_1 : fullLe flagMin fullState₁)
    (hmin_2 : fullLe flagMin fullState₂)
    (h1_le_Yh : fullLe fullState₁ Y_h_full)
    (h2_le_Yh : fullLe fullState₂ Y_h_full)
    (hYh_max : fullLe Y_h_full flagMax)
    {L_box Q_box : ℕ → ℕ} (hL_pos : ∀ m, 0 < L_box m) (hQ_pos : ∀ m, 0 < Q_box m)
    {C_read : ℝ} (hC : 0 ≤ C_read)
    {kSeq : ℕ → ℝ} (hkSeq_tendsto : ∀ M : ℝ, ∃ m₀ : ℕ, ∀ m : ℕ, m₀ ≤ m → M ≤ kSeq m)
    {ProdState : ℕ → Type*}
    (prodDist : ∀ m, ProdState m → ProdState m → ℝ)
    (hprodDist_symm : ∀ m u v, prodDist m u v = prodDist m v u)
    (hprodDist_tri : ∀ m u v w, prodDist m u w ≤ prodDist m u v + prodDist m v w)
    (prodShear : ∀ m, (Fin n → ℤ) → ProdState m → ProdState m)
    (hprodShear_isom : ∀ m (r : Fin n → ℤ) (u v : ProdState m),
      prodDist m (prodShear m r u) (prodShear m r v) = prodDist m u v)
    (actualProd boxProdState : ∀ m, ProdState m)
    (hstep_zero : ∀ ε : ℝ, 0 < ε →
      ∃ m₀ : ℕ, ∀ m : ℕ, m₀ ≤ m → prodDist m (actualProd m) (boxProdState m) ≤ ε)
    (hBoxShear_busemann : ∀ m (r : Fin n → ℤ), 1 < kSeq m →
      haveI : NeZero (Q_box m) := ⟨(hQ_pos m).ne'⟩
      haveI : NeZero (Q_box m * L_box m) := ⟨(Nat.mul_pos (hQ_pos m) (hL_pos m)).ne'⟩
      ∃ (inp₁ inp₂ : BusemannCloudInput),
        inp₁.t = C_read / Real.sqrt (Real.log (kSeq m)) ∧
        inp₂.t = C_read / Real.sqrt (Real.log (kSeq m)) ∧
        inp₁.L_P = shannonH (fun p => (rowBoxProdTwo (L_box m) (Q_box m) p,
          rowBoxProdTwo (L_box m) (Q_box m) (rowShearTwo r p))) ∧
        inp₂.L_P = shannonH (fun p => (rowBoxProdTwo (L_box m) (Q_box m) p,
          rowBoxProdTwo (L_box m) (Q_box m) (rowShearTwo r p))) ∧
        inp₁.L_Q = shannonH (rowBoxProdTwo (n := n) (L_box m) (Q_box m)) ∧
        inp₂.L_Q = shannonH (fun p => rowBoxProdTwo (L_box m) (Q_box m) (rowShearTwo r p)) ∧
        prodDist m (prodShear m r (boxProdState m)) (boxProdState m) ≤ inp₁.dist + inp₂.dist)
    {rSeq : ℕ → Fin n → ℤ}
    (hrSeq_subpower : ∀ δ : ℝ, 0 < δ →
      ∃ m₀ : ℕ, ∀ m : ℕ, m₀ ≤ m → (∑ i : Fin n, (rSeq m i).natAbs : ℝ) ≤ (kSeq m) ^ δ)
    (hRowArrow_of_vanishing_shear :
      (∀ ε : ℝ, 0 < ε → ∃ m₀ : ℕ, ∀ m : ℕ, m₀ ≤ m →
        prodDist m (prodShear m (rSeq m) (actualProd m)) (actualProd m) ≤ ε) →
      W.Arrow rowHom (ρ_mix Y_h_full) rowState)
    (hcomp_id : W.compHom rowHom (W.idHom A) = rowHom) :
    W.Arrow rowHom (ρ_mix fullState₁) rowState ∧
    W.Arrow rowHom (ρ_mix fullState₂) rowState := by
  -- Step 1: Derive box-shear displacement bound via `row_shear_box_disp_le_of_lem_4_1`
  have hbox_shear : ∃ m₀ : ℕ, ∀ m : ℕ, m₀ ≤ m → 1 < kSeq m →
      prodDist m (prodShear m (rSeq m) (boxProdState m)) (boxProdState m) ≤
        2 * C_read * Real.sqrt (2 * Real.log (1 + (∑ i : Fin n, (rSeq m i).natAbs : ℝ)) /
          Real.log (kSeq m)) := by
    refine ⟨0, fun m _ hk1 => ?_⟩
    rcases hBoxShear_busemann m (rSeq m) hk1 with
      ⟨inp₁, inp₂, ht₁, ht₂, hLP₁, hLP₂, hLQ₁, hLQ₂, htri⟩
    exact row_shear_box_disp_le_of_lem_4_1 (hL_pos m) (hQ_pos m) (rSeq m) hC hk1
      inp₁ inp₂ ht₁ ht₂ hLP₁ hLP₂ hLQ₁ hLQ₂ htri
  -- Step 2: Isometric triangle transfer to actual product state via `shear_actual_disp_tendsto_zero`
  have hvanish : ∀ ε : ℝ, 0 < ε → ∃ m₀ : ℕ, ∀ m : ℕ, m₀ ≤ m →
      prodDist m (prodShear m (rSeq m) (actualProd m)) (actualProd m) ≤ ε :=
    shear_actual_disp_tendsto_zero prodDist hprodDist_symm hprodDist_tri
      (fun m => prodShear m (rSeq m)) (fun m => hprodShear_isom m (rSeq m))
      actualProd boxProdState hC hkSeq_tendsto hrSeq_subpower hstep_zero hbox_shear
  have harrow_Yh : W.Arrow rowHom (ρ_mix Y_h_full) rowState :=
    hRowArrow_of_vanishing_shear hvanish
  -- Step 3: Two-stage interval length retention on `[flagMin, flagMax]`
  have hret : ∀ U V : FullState, fullLe flagMin U → fullLe U V → fullLe V flagMax →
      W.size (ρ_mix V) - W.size (ρ_mix U) = fullSize V - fullSize U := by
    intro U V hminU hUV hVmax
    have hm1 := (hstep_mix flagMin U hminU).2
    have hm2 := (hstep_mix U V hUV).2
    have hm3 := (hstep_mix V flagMax hVmax).2
    have hb1 := (hstep_bin flagMin U hminU).2
    have hb2 := (hstep_bin U V hUV).2
    have hb3 := (hstep_bin V flagMax hVmax).2
    linarith
  have hord := hinterval_order hret
  have hle1 : W.le (ρ_mix fullState₁) (ρ_mix Y_h_full) :=
    hord fullState₁ Y_h_full hmin_1 h1_le_Yh hYh_max
  have hle2 : W.le (ρ_mix fullState₂) (ρ_mix Y_h_full) :=
    hord fullState₂ Y_h_full hmin_2 h2_le_Yh hYh_max
  refine ⟨?_, ?_⟩
  · have h := W.arrow_comp (W.arrow_of_le hle1) harrow_Yh
    rwa [hcomp_id] at h
  · have h := W.arrow_comp (W.arrow_of_le hle2) harrow_Yh
    rwa [hcomp_id] at h

/-- **Combined Theorem 4.3(2) Deduction (`hRow_flag_all` Discharged Completely):**
Combines `row_arrow_from_upperTarget_of_vanishing_shear` (Part 2) and
`cold_low_binary_tail_of_equal_band_size` (Part 1) to derive ALL THREE clauses of `hRow_flag_all`:
1. `W.Arrow rowHom (ρ_mix fullState₁) rowState`,
2. `W.Arrow rowHom (ρ_mix fullState₂) rowState`,
3. `W.size (W.restrict lowIncl rowState) = 0 ∧ W.restrict lowIncl rowState = W.cold LowSub`
   (and hence `W.size (W.restrict lowIncl rowState) ≤ 0`),
with ZERO `hRow_flag_all` and ZERO cold-restriction premise! -/
theorem row_flag_all_of_rowShear_and_coldTail
    {n : ℕ} {W : WireOrderSystem} {A RowTgt H_bin LowSub : W.Obj}
    {FullState BinState : Type*}
    (fullLe : FullState → FullState → Prop)
    (fullSize : FullState → ℝ)
    (ρ_mix : FullState → W.State A)
    (π_bin : W.State A → BinState) (binSize : BinState → ℝ)
    (flagMin flagMax : FullState)
    (hstep_mix : ∀ U V : FullState, fullLe U V →
      0 ≤ W.size (ρ_mix V) - W.size (ρ_mix U) ∧
      W.size (ρ_mix V) - W.size (ρ_mix U) ≤ fullSize V - fullSize U)
    (hstep_bin : ∀ U V : FullState, fullLe U V →
      0 ≤ binSize (π_bin (ρ_mix V)) - binSize (π_bin (ρ_mix U)) ∧
      binSize (π_bin (ρ_mix V)) - binSize (π_bin (ρ_mix U)) ≤
        W.size (ρ_mix V) - W.size (ρ_mix U))
    (hbin_full :
      binSize (π_bin (ρ_mix flagMax)) - binSize (π_bin (ρ_mix flagMin)) =
        fullSize flagMax - fullSize flagMin)
    (hinterval_order :
      (∀ U V : FullState, fullLe flagMin U → fullLe U V → fullLe V flagMax →
        W.size (ρ_mix V) - W.size (ρ_mix U) = fullSize V - fullSize U) →
      ∀ U V : FullState, fullLe flagMin U → fullLe U V → fullLe V flagMax →
        W.le (ρ_mix U) (ρ_mix V))
    (rowHom : W.Hom A RowTgt) (rowState : W.State RowTgt)
    (Y_h_full fullState₁ fullState₂ : FullState)
    (hmin_1 : fullLe flagMin fullState₁)
    (hmin_2 : fullLe flagMin fullState₂)
    (h1_le_Yh : fullLe fullState₁ Y_h_full)
    (h2_le_Yh : fullLe fullState₂ Y_h_full)
    (hYh_max : fullLe Y_h_full flagMax)
    {L_box Q_box : ℕ → ℕ} (hL_pos : ∀ m, 0 < L_box m) (hQ_pos : ∀ m, 0 < Q_box m)
    {C_read : ℝ} (hC : 0 ≤ C_read)
    {kSeq : ℕ → ℝ} (hkSeq_tendsto : ∀ M : ℝ, ∃ m₀ : ℕ, ∀ m : ℕ, m₀ ≤ m → M ≤ kSeq m)
    {ProdState : ℕ → Type*}
    (prodDist : ∀ m, ProdState m → ProdState m → ℝ)
    (hprodDist_symm : ∀ m u v, prodDist m u v = prodDist m v u)
    (hprodDist_tri : ∀ m u v w, prodDist m u w ≤ prodDist m u v + prodDist m v w)
    (prodShear : ∀ m, (Fin n → ℤ) → ProdState m → ProdState m)
    (hprodShear_isom : ∀ m (r : Fin n → ℤ) (u v : ProdState m),
      prodDist m (prodShear m r u) (prodShear m r v) = prodDist m u v)
    (actualProd boxProdState : ∀ m, ProdState m)
    (hstep_zero : ∀ ε : ℝ, 0 < ε →
      ∃ m₀ : ℕ, ∀ m : ℕ, m₀ ≤ m → prodDist m (actualProd m) (boxProdState m) ≤ ε)
    (hBoxShear_busemann : ∀ m (r : Fin n → ℤ), 1 < kSeq m →
      haveI : NeZero (Q_box m) := ⟨(hQ_pos m).ne'⟩
      haveI : NeZero (Q_box m * L_box m) := ⟨(Nat.mul_pos (hQ_pos m) (hL_pos m)).ne'⟩
      ∃ (inp₁ inp₂ : BusemannCloudInput),
        inp₁.t = C_read / Real.sqrt (Real.log (kSeq m)) ∧
        inp₂.t = C_read / Real.sqrt (Real.log (kSeq m)) ∧
        inp₁.L_P = shannonH (fun p => (rowBoxProdTwo (L_box m) (Q_box m) p,
          rowBoxProdTwo (L_box m) (Q_box m) (rowShearTwo r p))) ∧
        inp₂.L_P = shannonH (fun p => (rowBoxProdTwo (L_box m) (Q_box m) p,
          rowBoxProdTwo (L_box m) (Q_box m) (rowShearTwo r p))) ∧
        inp₁.L_Q = shannonH (rowBoxProdTwo (n := n) (L_box m) (Q_box m)) ∧
        inp₂.L_Q = shannonH (fun p => rowBoxProdTwo (L_box m) (Q_box m) (rowShearTwo r p)) ∧
        prodDist m (prodShear m r (boxProdState m)) (boxProdState m) ≤ inp₁.dist + inp₂.dist)
    {rSeq : ℕ → Fin n → ℤ}
    (hrSeq_subpower : ∀ δ : ℝ, 0 < δ →
      ∃ m₀ : ℕ, ∀ m : ℕ, m₀ ≤ m → (∑ i : Fin n, (rSeq m i).natAbs : ℝ) ≤ (kSeq m) ^ δ)
    (hRowArrow_of_vanishing_shear :
      (∀ ε : ℝ, 0 < ε → ∃ m₀ : ℕ, ∀ m : ℕ, m₀ ≤ m →
        prodDist m (prodShear m (rSeq m) (actualProd m)) (actualProd m) ≤ ε) →
      W.Arrow rowHom (ρ_mix Y_h_full) rowState)
    (hcomp_id : W.compHom rowHom (W.idHom A) = rowHom)
    (aSeq bSeq uSeq ℓSeq : ℕ → ℕ)
    (real : FiniteWireSeqRealization W kSeq (fun m => 2 ^ (aSeq m + bSeq m) * ℓSeq m))
    (incl_bin : W.Hom H_bin RowTgt) (lowIncl : W.Hom LowSub RowTgt)
    (hRowTgt : RowTgt = real.realObj (MixedSubquotSeq.fullSeq 2 (fun m => 2 ^ (aSeq m + bSeq m) * ℓSeq m)))
    (hHbin : H_bin = real.realObj
      ((MixedSubquotSeq.fullSeq 2 (fun m => 2 ^ (aSeq m + bSeq m) * ℓSeq m)).subSeq
        (fun m => fullBinSub (aSeq m) (bSeq m) (ℓSeq m))
        (fun _ => bot_le) (fun _ => le_top)))
    (hLowSub : LowSub = real.realObj
      ((MixedSubquotSeq.fullSeq 2 (fun m => 2 ^ (aSeq m + bSeq m) * ℓSeq m)).subSeq
        (fun m => lowBinSub (aSeq m) (bSeq m) (uSeq m) (ℓSeq m))
        (fun _ => bot_le) (fun _ => le_top)))
    (hincl_bin : W.castHom hHbin hRowTgt incl_bin =
      real.realHom ((MixedSubquotSeq.fullSeq 2 (fun m => 2 ^ (aSeq m + bSeq m) * ℓSeq m)).subIncl
        (fun m => fullBinSub (aSeq m) (bSeq m) (ℓSeq m))
        (fun _ => bot_le) (fun _ => le_top)))
    (hlowIncl_eq : W.castHom hLowSub hRowTgt lowIncl =
      real.realHom ((MixedSubquotSeq.fullSeq 2 (fun m => 2 ^ (aSeq m + bSeq m) * ℓSeq m)).subIncl
        (fun m => lowBinSub (aSeq m) (bSeq m) (uSeq m) (ℓSeq m))
        (fun _ => bot_le) (fun _ => le_top)))
    (S_band : ℝ)
    (hsize_bin : W.size (W.restrict incl_bin rowState) = S_band)
    (hsize_quot :
      let G := MixedSubquotSeq.fullSeq 2 (fun m => 2 ^ (aSeq m + bSeq m) * ℓSeq m)
      let Δ := fun m => lowBinSub (aSeq m) (bSeq m) (uSeq m) (ℓSeq m)
      let K := fun m => fullBinSub (aSeq m) (bSeq m) (ℓSeq m)
      let hΔK : ∀ m, Δ m ≤ K m := fun m => lowBinSub_le_fullBinSub (aSeq m) (bSeq m) (uSeq m) (ℓSeq m)
      let GmodΔ := G.quotSeq Δ (fun _ => bot_le) (fun _ => le_top)
      let q : W.Hom RowTgt (real.realObj GmodΔ) :=
        W.castHom hRowTgt.symm rfl (real.realHom (G.quotMk Δ (fun _ => bot_le) (fun _ => le_top)))
      let incl_Q := real.realHom (GmodΔ.subIncl K hΔK (fun _ => le_top))
      W.size (W.restrict incl_Q (W.pushforward q rowState)) = S_band) :
    W.Arrow rowHom (ρ_mix fullState₁) rowState ∧
    W.Arrow rowHom (ρ_mix fullState₂) rowState ∧
    W.size (W.restrict lowIncl rowState) = 0 ∧
    W.restrict lowIncl rowState = W.cold LowSub := by
  have harrows := row_arrow_from_upperTarget_of_vanishing_shear fullLe fullSize ρ_mix π_bin binSize
    flagMin flagMax hstep_mix hstep_bin hbin_full hinterval_order rowHom rowState
    Y_h_full fullState₁ fullState₂ hmin_1 hmin_2 h1_le_Yh h2_le_Yh hYh_max
    hL_pos hQ_pos hC hkSeq_tendsto prodDist hprodDist_symm hprodDist_tri prodShear hprodShear_isom
    actualProd boxProdState hstep_zero hBoxShear_busemann hrSeq_subpower
    hRowArrow_of_vanishing_shear hcomp_id
  have hcold := cold_low_binary_tail_of_equal_band_size aSeq bSeq uSeq ℓSeq real
    incl_bin lowIncl hRowTgt hHbin hLowSub hincl_bin hlowIncl_eq rowState S_band hsize_bin hsize_quot
  exact ⟨harrows.1, harrows.2, hcold.1, hcold.2⟩

end RowShearCarryAndArrowsPart2

end

end IntegralMTBrauer
