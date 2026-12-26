-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import IntegralMTBrauer.Defs.C97Interfaces
public import IntegralMTBrauer.C97.C97_QuotientSeparation
public import IntegralMTBrauer.C97.C97_TorusQuotient
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Data.ZMod.Basic

import IntegralMTBrauer.Proofs.P1_RadiusAndMixed
import Mathlib.Tactic

namespace IntegralMTBrauer

@[expose] public section

/-! ### Joint-Column Inverse-Transpose Shear Carry Bound, Vanishing Subpower Displacement,
Isometric Triangle Transfer, and Sequence-Level Column Arrow Derivation
(`v1` lines 1421–1474, M §9.2c–d)

1. **Part 1 (Single-Copy & Two-Copy Inverse-Transpose Shear Carry Bound):**
   - Defines `shearOne a`, `shearOneEquiv a` (with inverse `shearOne (-a)`), two-copy
     `shearTwo a`, `shearTwoEquiv a`, and coordinatewise box readings `boxProd L Q` and
     `boxProdTwo L Q` on `ZMod (Q * L) × (Fin n → ZMod (Q * L))`.
   - Proves `shearOne_box_carry_card_le`: in every `boxProd L Q` fiber, the sheared box reading
     takes at most `1 + ∑ i, (a i).natAbs` values (explicit integer carry lying in
     `[-P_pos, P_neg]`, where `P_pos + P_neg = ∑ i, (a i).natAbs`, including cyclic wraparound).
   - Proves `condH_boxProdTwo_shearTwo_le`: via `condH_le_log_of_bounded_overlap` and reversal
     by `-a`, BOTH conditional entropies between `boxProdTwo L Q` and
     `boxProdTwo L Q ∘ shearTwo a` are at most `2 * Real.log (1 + ∑ i, (a i).natAbs : ℝ)`,
     plus the scalar `n = 1` specialization `condH_boxProdTwo_shearTwo_scalar_le`.
2. **Part 2 (Vanishing Normalized Shear Displacement & Isometric Triangle Transfer):**
   - Chains `condH_boxProdTwo_shearTwo_le` with `Proofs.lem_4_1_mixed_refine_proof`
     (`shear_box_disp_le_of_lem_4_1`).
   - Proves `subpower_shear_disp_tendsto_zero`: for any sequence of integral columns `aSeq m`
     with subpower `ℓ¹` norm and `kSeq m → ∞`,
     `2 * C_read * √(2 * log (1 + ∑ i, |a_m i|) / log k_m) → 0`.
   - Proves `shear_actual_disp_le` and `shear_actual_disp_tendsto_zero`: if the shear is an
     isometry on the product state space and per-scale step-to-actual distance vanishes, then
     actual shear displacement vanishes:
     `dist (shear m actual_m) actual_m ≤ 2 * dist actual_m box_m + dist (shear m box_m) box_m → 0`.
3. **Part 3 (Sequence-Level Vanishing Distance & Column Arrows Without `hshear_arrow`):**
   - Proves `lim_dist_eq_zero_of_cluster_seq_bound` and `lim_dist_eq_zero_of_tendsto_seq_bound`:
     bounds the actual per-scale distance sequence `d_m` BEFORE passing to the limit to prove
     `markerStepDist = 0`.
   - Proves `col_arrow_to_allZero_of_vanishing_shear`: derives BOTH limiting column arrows
     `W.Arrow colHom markerState (ρ_mix fullState₁)` and
     `W.Arrow colHom markerState (ρ_mix fullState₂)` via two-stage interval retention and
     vanishing shear displacement into the common all-zero target `Y₀`, without assuming
     `hshear_arrow`. -/

/-! #### Part 1: Single-Copy & Two-Copy Inverse-Transpose Shear Carry Bound -/

section ColumnShearCarryPart1

/-- Single-copy inverse-transpose column shear on `ZMod N × (Fin n → ZMod N)`:
`(x, y) ↦ (x - ∑ i, (a i : ZMod N) * y i, y)`. -/
def shearOne {n N : ℕ} (a : Fin n → ℤ) :
    ZMod N × (Fin n → ZMod N) → ZMod N × (Fin n → ZMod N) :=
  fun p => (p.1 - ∑ i : Fin n, (a i : ZMod N) * p.2 i, p.2)

/-- `shearOne (-a)` is the exact left/right inverse of `shearOne a`. -/
theorem shearOne_neg_comp {n N : ℕ} (a : Fin n → ℤ) (p : ZMod N × (Fin n → ZMod N)) :
    shearOne (-a) (shearOne a p) = p := by
  rcases p with ⟨x, y⟩
  simp only [shearOne, Pi.neg_apply, Int.cast_neg, neg_mul, Finset.sum_neg_distrib,
    sub_neg_eq_add, sub_add_cancel]

/-- `shearOne a` as an explicit bijection on `ZMod N × (Fin n → ZMod N)`. -/
def shearOneEquiv {n N : ℕ} (a : Fin n → ℤ) :
    (ZMod N × (Fin n → ZMod N)) ≃ (ZMod N × (Fin n → ZMod N)) where
  toFun := shearOne a
  invFun := shearOne (-a)
  left_inv := shearOne_neg_comp a
  right_inv p := by simpa using shearOne_neg_comp (-a) p

/-- Two-copy inverse-transpose column shear on `(ZMod N × (Fin n → ZMod N)) × (ZMod N × (Fin n → ZMod N))`. -/
def shearTwo {n N : ℕ} (a : Fin n → ℤ) :
    (ZMod N × (Fin n → ZMod N)) × (ZMod N × (Fin n → ZMod N)) →
      (ZMod N × (Fin n → ZMod N)) × (ZMod N × (Fin n → ZMod N)) :=
  Prod.map (shearOne a) (shearOne a)

/-- `shearTwo (-a)` is the exact inverse of `shearTwo a`. -/
theorem shearTwo_neg_comp {n N : ℕ} (a : Fin n → ℤ)
    (p : (ZMod N × (Fin n → ZMod N)) × (ZMod N × (Fin n → ZMod N))) :
    shearTwo (-a) (shearTwo a p) = p := by
  rcases p with ⟨p₁, p₂⟩
  exact Prod.ext (shearOne_neg_comp a p₁) (shearOne_neg_comp a p₂)

/-- `shearTwo a` as an explicit bijection on two real copies. -/
def shearTwoEquiv {n N : ℕ} (a : Fin n → ℤ) :
    ((ZMod N × (Fin n → ZMod N)) × (ZMod N × (Fin n → ZMod N))) ≃
      ((ZMod N × (Fin n → ZMod N)) × (ZMod N × (Fin n → ZMod N))) :=
  (shearOneEquiv a).prodCongr (shearOneEquiv a)

/-- Coordinatewise box reading `ZMod (Q * L) × (Fin n → ZMod (Q * L)) → ZMod Q × (Fin n → ZMod Q)`. -/
def boxProd {n : ℕ} (L Q : ℕ) :
    ZMod (Q * L) × (Fin n → ZMod (Q * L)) → ZMod Q × (Fin n → ZMod Q) :=
  fun p => (((p.1.val / L : ℕ) : ZMod Q), fun i => (((p.2 i).val / L : ℕ) : ZMod Q))

/-- Two-copy coordinatewise box reading. -/
def boxProdTwo {n : ℕ} (L Q : ℕ) :
    (ZMod (Q * L) × (Fin n → ZMod (Q * L))) × (ZMod (Q * L) × (Fin n → ZMod (Q * L))) →
      (ZMod Q × (Fin n → ZMod Q)) × (ZMod Q × (Fin n → ZMod Q)) :=
  Prod.map (boxProd L Q) (boxProd L Q)

/-- Positive-part `ℓ¹` sum `∑_{a_i ≥ 0} |a_i|`. -/
def colPosSum {n : ℕ} (a : Fin n → ℤ) : ℕ :=
  ∑ i : Fin n, if 0 ≤ a i then (a i).natAbs else 0

/-- Negative-part `ℓ¹` sum `∑_{a_i < 0} |a_i|`. -/
def colNegSum {n : ℕ} (a : Fin n → ℤ) : ℕ :=
  ∑ i : Fin n, if a i < 0 then (a i).natAbs else 0

private lemma colPosSum_add_colNegSum {n : ℕ} (a : Fin n → ℤ) :
    colPosSum a + colNegSum a = ∑ i : Fin n, (a i).natAbs := by
  unfold colPosSum colNegSum
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  by_cases h : 0 ≤ a i
  · have hlt : ¬ a i < 0 := not_lt.mpr h
    simp [h, hlt]
  · have hlt : a i < 0 := lt_of_not_ge h
    simp [h, hlt]

private lemma zmod_box_div_val {L Q : ℕ} (hL : 0 < L) (hQ : 0 < Q) (x : ZMod (Q * L)) :
    haveI : NeZero Q := ⟨hQ.ne'⟩
    (((x.val / L : ℕ) : ZMod Q)).val = x.val / L := by
  have : NeZero Q := ⟨hQ.ne'⟩
  have : NeZero (Q * L) := ⟨(Nat.mul_pos hQ hL).ne'⟩
  have hlt : x.val / L < Q := Nat.div_lt_of_lt_mul (lt_of_lt_of_eq (ZMod.val_lt x) (mul_comm Q L))
  rw [ZMod.val_natCast, Nat.mod_eq_of_lt hlt]

/-- **Exact Single-Copy Joint-Column Carry Formula:**
If `boxProd L Q (x, y) = (X, Y)`, then `(shearOne a (x, y)).1.val / L` in `ZMod Q` equals
`X - ∑ i, (a i : ZMod Q) * Y i + ((c : ℤ) : ZMod Q)` for an integer carry `c` satisfying
`-(colPosSum a : ℤ) ≤ c ∧ c ≤ (colNegSum a : ℤ)`. -/
theorem shearOne_box_carry_exists {n L Q : ℕ} (hL : 0 < L) (hQ : 0 < Q) (a : Fin n → ℤ)
    (p : ZMod (Q * L) × (Fin n → ZMod (Q * L))) :
    ∃ c : ℤ, -(colPosSum a : ℤ) ≤ c ∧ c ≤ (colNegSum a : ℤ) ∧
      boxProd L Q (shearOne a p) =
        ((boxProd L Q p).1 - ∑ i : Fin n, (a i : ZMod Q) * (boxProd L Q p).2 i + (c : ZMod Q),
         (boxProd L Q p).2) := by
  have : NeZero Q := ⟨hQ.ne'⟩
  have : NeZero (Q * L) := ⟨(Nat.mul_pos hQ hL).ne'⟩
  rcases p with ⟨x, y⟩
  set X : ZMod Q := ((x.val / L : ℕ) : ZMod Q)
  set Y : Fin n → ZMod Q := fun i => (((y i).val / L : ℕ) : ZMod Q)
  set z : ZMod (Q * L) := x - ∑ i : Fin n, (a i : ZMod (Q * L)) * y i
  have hX_val : X.val = x.val / L := zmod_box_div_val hL hQ x
  have hY_val : ∀ i : Fin n, (Y i).val = (y i).val / L := fun i => zmod_box_div_val hL hQ (y i)
  let r : ℕ := x.val % L
  let s : Fin n → ℕ := fun i => (y i).val % L
  have hr_lt : r < L := Nat.mod_lt x.val hL
  have hs_lt : ∀ i : Fin n, s i < L := fun i => Nat.mod_lt (y i).val hL
  have hx_decomp : (x.val : ℤ) = (L : ℤ) * (X.val : ℤ) + (r : ℤ) := by
    have h := (Nat.div_add_mod x.val L).symm
    have h' : x.val = L * X.val + r := by rwa [hX_val]
    exact_mod_cast h'
  have hy_decomp : ∀ i : Fin n, ((y i).val : ℤ) = (L : ℤ) * ((Y i).val : ℤ) + (s i : ℤ) := by
    intro i
    have h := (Nat.div_add_mod (y i).val L).symm
    have h' : (y i).val = L * (Y i).val + s i := by rwa [hY_val i]
    exact_mod_cast h'
  let Z_int : ℤ := (x.val : ℤ) - ∑ i : Fin n, a i * ((y i).val : ℤ)
  have hZ_cast : (Z_int : ZMod (Q * L)) = z := by
    simp only [Z_int, z, Int.cast_sub, Int.cast_natCast, Int.cast_sum, Int.cast_mul,
      ZMod.natCast_zmod_val]
  have hdvd : ((Q * L : ℕ) : ℤ) ∣ ((z.val : ℤ) - Z_int) := by
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
    simp only [Int.cast_sub, Int.cast_natCast, ZMod.natCast_zmod_val, hZ_cast, sub_self]
  rcases hdvd with ⟨m, hm⟩
  let R_int : ℤ := (r : ℤ) - ∑ i : Fin n, a i * (s i : ℤ)
  let c : ℤ := R_int / (L : ℤ)
  have hL_pos_z : (0 : ℤ) < (L : ℤ) := Int.natCast_pos.mpr hL
  have hR_decomp : (L : ℤ) * c + R_int % (L : ℤ) = R_int := Int.mul_ediv_add_emod R_int (L : ℤ)
  have hrem_nn : 0 ≤ R_int % (L : ℤ) := Int.emod_nonneg R_int hL_pos_z.ne'
  have hrem_lt : R_int % (L : ℤ) < (L : ℤ) := Int.emod_lt_of_pos R_int hL_pos_z
  -- Express `(z.val : ℤ)` as `(L : ℤ) * q + R_int % L`
  have hz_eq : (z.val : ℤ) =
      (L : ℤ) * ((X.val : ℤ) - (∑ i : Fin n, a i * ((Y i).val : ℤ)) + c + (Q : ℤ) * m) +
        R_int % (L : ℤ) := by
    have hZ_split : Z_int =
        (L : ℤ) * ((X.val : ℤ) - ∑ i : Fin n, a i * ((Y i).val : ℤ)) + R_int := by
      have hsum_split : ∑ i : Fin n, a i * ((y i).val : ℤ) =
          (L : ℤ) * (∑ i : Fin n, a i * ((Y i).val : ℤ)) + ∑ i : Fin n, a i * (s i : ℤ) := by
        rw [Finset.mul_sum, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [hy_decomp i]; ring
      dsimp only [Z_int, R_int]
      rw [hx_decomp, hsum_split]
      ring
    have hz_m : (z.val : ℤ) = Z_int + ((Q * L : ℕ) : ℤ) * m := eq_add_of_sub_eq' hm
    rw [hz_m, hZ_split, Nat.cast_mul]
    linarith [hR_decomp]
  have hdiv_eq : ((z.val / L : ℕ) : ℤ) =
      (X.val : ℤ) - (∑ i : Fin n, a i * ((Y i).val : ℤ)) + c + (Q : ℤ) * m := by
    rw [Int.natCast_ediv, hz_eq, Int.mul_add_ediv_left _ _ hL_pos_z.ne',
      Int.ediv_eq_zero_of_lt hrem_nn hrem_lt, add_zero]
  have hmodQ : (((z.val / L : ℕ) : ZMod Q)) =
      X - (∑ i : Fin n, (a i : ZMod Q) * Y i) + (c : ZMod Q) := by
    have hcast := congrArg (Int.cast : ℤ → ZMod Q) hdiv_eq
    simp only [Int.cast_natCast, Int.cast_add, Int.cast_sub, Int.cast_sum, Int.cast_mul,
      ZMod.natCast_zmod_val, ZMod.natCast_self, zero_mul, add_zero] at hcast
    exact hcast
  -- Bound `R_int` below by `-colPosSum a * L` and above by `(colNegSum a + 1) * L - 1`
  have hR_lower : -((colPosSum a : ℤ) * (L : ℤ)) ≤ R_int := by
    have hterm : ∀ i : Fin n,
        a i * (s i : ℤ) ≤ ((if 0 ≤ a i then (a i).natAbs else 0 : ℕ) : ℤ) * (L : ℤ) := by
      intro i
      by_cases hi : 0 ≤ a i
      · simp only [hi, ↓reduceIte]
        have habs : ((a i).natAbs : ℤ) = a i := Int.natAbs_of_nonneg hi
        rw [habs]
        exact mul_le_mul_of_nonneg_left (by exact_mod_cast (hs_lt i).le) hi
      · simp only [hi, ↓reduceIte, Nat.cast_zero, zero_mul]
        exact mul_nonpos_of_nonpos_of_nonneg (le_of_not_ge hi) (Int.natCast_nonneg _)
    have hsum_le : ∑ i : Fin n, a i * (s i : ℤ) ≤ (colPosSum a : ℤ) * (L : ℤ) := by
      unfold colPosSum
      rw [Nat.cast_sum, Finset.sum_mul]
      exact Finset.sum_le_sum fun i _ => hterm i
    have hr_nn : (0 : ℤ) ≤ (r : ℤ) := Int.natCast_nonneg r
    dsimp only [R_int]
    linarith
  have hR_upper : R_int < ((colNegSum a : ℤ) + 1) * (L : ℤ) := by
    have hterm : ∀ i : Fin n,
        -(a i * (s i : ℤ)) ≤ ((if a i < 0 then (a i).natAbs else 0 : ℕ) : ℤ) * ((L : ℤ) - 1) := by
      intro i
      by_cases hi : a i < 0
      · simp only [hi, ↓reduceIte]
        have habs : ((a i).natAbs : ℤ) = -a i := by omega
        rw [habs, ← neg_mul]
        have hs_le : (s i : ℤ) ≤ (L : ℤ) - 1 := by have := hs_lt i; omega
        exact mul_le_mul_of_nonneg_left hs_le (by omega)
      · simp only [hi, ↓reduceIte, Nat.cast_zero, zero_mul]
        have hnn : 0 ≤ a i := not_lt.mp hi
        have hm := mul_nonneg hnn (Int.natCast_nonneg (s i))
        linarith
    have hsum_le : -(∑ i : Fin n, a i * (s i : ℤ)) ≤ (colNegSum a : ℤ) * ((L : ℤ) - 1) := by
      rw [← Finset.sum_neg_distrib]
      unfold colNegSum
      rw [Nat.cast_sum, Finset.sum_mul]
      exact Finset.sum_le_sum fun i _ => hterm i
    have hr_le : (r : ℤ) ≤ (L : ℤ) - 1 := by omega
    have hneg_nn : (0 : ℤ) ≤ (colNegSum a : ℤ) := Int.natCast_nonneg _
    dsimp only [R_int]
    nlinarith
  have hc_lower : -(colPosSum a : ℤ) ≤ c := by
    have h1 : (-(colPosSum a : ℤ)) * (L : ℤ) ≤ R_int := by linarith
    have h2 := Int.ediv_le_ediv hL_pos_z h1
    rwa [Int.mul_ediv_cancel _ hL_pos_z.ne'] at h2
  have hc_upper : c ≤ (colNegSum a : ℤ) := by
    have h1 : c < (colNegSum a : ℤ) + 1 := Int.ediv_lt_of_lt_mul hL_pos_z (by linarith)
    omega
  refine ⟨c, hc_lower, hc_upper, ?_⟩
  exact Prod.ext hmodQ rfl

/-- **Single-Copy Carry Cardinality Bound (`≤ 1 + ∑ i, |a_i|`):**
In every `boxProd L Q` fiber, the sheared box reading `boxProd L Q ∘ shearOne a` takes at most
`1 + ∑ i, (a i).natAbs` values. -/
theorem shearOne_box_carry_card_le {n L Q : ℕ} (hL : 0 < L) (hQ : 0 < Q) (a : Fin n → ℤ)
    (b : ZMod Q × (Fin n → ZMod Q)) :
    haveI : NeZero Q := ⟨hQ.ne'⟩
    haveI : NeZero (Q * L) := ⟨(Nat.mul_pos hQ hL).ne'⟩
    ((readingFiber (boxProd L Q) b).image (fun p => boxProd L Q (shearOne a p))).card ≤
      1 + ∑ i : Fin n, (a i).natAbs := by
  have : NeZero Q := ⟨hQ.ne'⟩
  have : NeZero (Q * L) := ⟨(Nat.mul_pos hQ hL).ne'⟩
  let M : ℕ := 1 + ∑ i : Fin n, (a i).natAbs
  let cand : Fin M → ZMod Q × (Fin n → ZMod Q) := fun t =>
    (b.1 - ∑ i : Fin n, (a i : ZMod Q) * b.2 i + (((t.1 : ℤ) - (colPosSum a : ℤ)) : ZMod Q), b.2)
  have hsub :
      (readingFiber (boxProd L Q) b).image (fun p => boxProd L Q (shearOne a p)) ⊆
        Finset.univ.image cand := by
    intro q hq
    rcases Finset.mem_image.mp hq with ⟨p, hp, rfl⟩
    have hpb : boxProd L Q p = b := (Finset.mem_filter.mp hp).2
    rcases shearOne_box_carry_exists hL hQ a p with ⟨c, hc_lo, hc_hi, heq⟩
    rw [hpb] at heq
    have hsum := colPosSum_add_colNegSum a
    let tNat : ℕ := (c + (colPosSum a : ℤ)).toNat
    have ht_eq : (tNat : ℤ) = c + (colPosSum a : ℤ) := Int.toNat_of_nonneg (by omega)
    have ht_lt : tNat < M := by dsimp [M]; omega
    refine Finset.mem_image.mpr ⟨⟨tNat, ht_lt⟩, Finset.mem_univ _, ?_⟩
    rw [heq]
    have hc_rew : ((tNat : ℤ) - (colPosSum a : ℤ)) = c := by omega
    have hc_cast : (((tNat : ℤ) - (colPosSum a : ℤ)) : ZMod Q) = (c : ZMod Q) := by
      have h := congrArg (Int.cast : ℤ → ZMod Q) hc_rew
      simpa using h
    simpa [cand] using congrArg (fun u : ZMod Q => (b.1 - ∑ i : Fin n, (a i : ZMod Q) * b.2 i + u, b.2)) hc_cast
  calc ((readingFiber (boxProd L Q) b).image (fun p => boxProd L Q (shearOne a p))).card
      ≤ (Finset.univ.image cand).card := Finset.card_le_card hsub
    _ ≤ (Finset.univ : Finset (Fin M)).card := Finset.card_image_le
    _ = M := by simp

/-- **Two-Copy Carry Cardinality Bound (`≤ (1 + ∑ i, |a_i|) ^ 2`):** -/
theorem shearTwo_box_carry_card_le {n L Q : ℕ} (hL : 0 < L) (hQ : 0 < Q) (a : Fin n → ℤ)
    (b : (ZMod Q × (Fin n → ZMod Q)) × (ZMod Q × (Fin n → ZMod Q))) :
    haveI : NeZero Q := ⟨hQ.ne'⟩
    haveI : NeZero (Q * L) := ⟨(Nat.mul_pos hQ hL).ne'⟩
    ((readingFiber (boxProdTwo L Q) b).image (fun p => boxProdTwo L Q (shearTwo a p))).card ≤
      (1 + ∑ i : Fin n, (a i).natAbs) ^ 2 := by
  have : NeZero Q := ⟨hQ.ne'⟩
  have : NeZero (Q * L) := ⟨(Nat.mul_pos hQ hL).ne'⟩
  let S₁ := (readingFiber (boxProd L Q) b.1).image (fun p => boxProd L Q (shearOne a p))
  let S₂ := (readingFiber (boxProd L Q) b.2).image (fun p => boxProd L Q (shearOne a p))
  have hsub :
      (readingFiber (boxProdTwo L Q) b).image (fun p => boxProdTwo L Q (shearTwo a p)) ⊆
        S₁ ×ˢ S₂ := by
    intro q hq
    rcases Finset.mem_image.mp hq with ⟨⟨p₁, p₂⟩, hp, rfl⟩
    have hpb : boxProdTwo L Q (p₁, p₂) = b := (Finset.mem_filter.mp hp).2
    have h1 : boxProd L Q p₁ = b.1 := congrArg Prod.fst hpb
    have h2 : boxProd L Q p₂ = b.2 := congrArg Prod.snd hpb
    refine Finset.mem_product.mpr ⟨?_, ?_⟩
    · exact Finset.mem_image.mpr ⟨p₁, Finset.mem_filter.mpr ⟨Finset.mem_univ _, h1⟩, rfl⟩
    · exact Finset.mem_image.mpr ⟨p₂, Finset.mem_filter.mpr ⟨Finset.mem_univ _, h2⟩, rfl⟩
  calc ((readingFiber (boxProdTwo L Q) b).image (fun p => boxProdTwo L Q (shearTwo a p))).card
      ≤ (S₁ ×ˢ S₂).card := Finset.card_le_card hsub
    _ = S₁.card * S₂.card := Finset.card_product S₁ S₂
    _ ≤ (1 + ∑ i : Fin n, (a i).natAbs) * (1 + ∑ i : Fin n, (a i).natAbs) :=
        Nat.mul_le_mul (shearOne_box_carry_card_le hL hQ a b.1)
          (shearOne_box_carry_card_le hL hQ a b.2)
    _ = (1 + ∑ i : Fin n, (a i).natAbs) ^ 2 := (sq _).symm

/-- **Two-Way Conditional Entropy Bound for Joint-Column Inverse-Transpose Shear
(`≤ 2 * log (1 + ∑ i, |a_i|)`):**
Proves BOTH conditional entropies between `boxProdTwo L Q` and `boxProdTwo L Q ∘ shearTwo a`
are at most `2 * Real.log (1 + ∑ i, (a i).natAbs : ℝ)` via `condH_le_log_of_bounded_overlap`
and reversal with `-a`. -/
theorem condH_boxProdTwo_shearTwo_le {n L Q : ℕ} (hL : 0 < L) (hQ : 0 < Q) (a : Fin n → ℤ) :
    haveI : NeZero Q := ⟨hQ.ne'⟩
    haveI : NeZero (Q * L) := ⟨(Nat.mul_pos hQ hL).ne'⟩
    condH (fun p => boxProdTwo L Q (shearTwo a p)) (boxProdTwo L Q) ≤
      2 * Real.log (1 + (∑ i : Fin n, (a i).natAbs : ℝ)) ∧
    condH (boxProdTwo L Q) (fun p => boxProdTwo L Q (shearTwo a p)) ≤
      2 * Real.log (1 + (∑ i : Fin n, (a i).natAbs : ℝ)) := by
  have : NeZero Q := ⟨hQ.ne'⟩
  have : NeZero (Q * L) := ⟨(Nat.mul_pos hQ hL).ne'⟩
  let M : ℕ := 1 + ∑ i : Fin n, (a i).natAbs
  have hM_pos : 0 < M ^ 2 := Nat.pow_pos (by dsimp [M]; omega)
  have hlog_eq : Real.log ((M ^ 2 : ℕ) : ℝ) =
      2 * Real.log (1 + (∑ i : Fin n, (a i).natAbs : ℝ)) := by
    rw [Nat.cast_pow, Real.log_pow]
    simp [M]
  have h1 : condH (fun p => boxProdTwo L Q (shearTwo a p)) (boxProdTwo L Q) ≤
      2 * Real.log (1 + (∑ i : Fin n, (a i).natAbs : ℝ)) := by
    have h := condH_le_log_of_bounded_overlap
      (fun p => boxProdTwo L Q (shearTwo a p)) (boxProdTwo L Q) hM_pos
      (shearTwo_box_carry_card_le hL hQ a)
    rwa [hlog_eq] at h
  have h2 : condH (boxProdTwo L Q) (fun p => boxProdTwo L Q (shearTwo a p)) ≤
      2 * Real.log (1 + (∑ i : Fin n, (a i).natAbs : ℝ)) := by
    have hrev : ∀ b : (ZMod Q × (Fin n → ZMod Q)) × (ZMod Q × (Fin n → ZMod Q)),
        ((readingFiber (fun p => boxProdTwo L Q (shearTwo a p)) b).image (boxProdTwo L Q)).card ≤
          M ^ 2 := by
      intro b
      have hcard_eq :
          ((readingFiber (fun p => boxProdTwo L Q (shearTwo a p)) b).image (boxProdTwo L Q)).card =
          ((readingFiber (boxProdTwo L Q) b).image (fun p => boxProdTwo L Q (shearTwo (-a) p))).card := by
        refine Finset.card_bij (fun y _ => y) ?_ ?_ ?_
        · intro y hy
          rcases Finset.mem_image.mp hy with ⟨p, hp, rfl⟩
          have hpb : boxProdTwo L Q (shearTwo a p) = b := (Finset.mem_filter.mp hp).2
          refine Finset.mem_image.mpr ⟨shearTwo a p, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hpb⟩, ?_⟩
          rw [shearTwo_neg_comp]
        · intro _ _ _ _ h; exact h
        · intro y hy
          rcases Finset.mem_image.mp hy with ⟨p, hp, rfl⟩
          have hpb : boxProdTwo L Q p = b := (Finset.mem_filter.mp hp).2
          refine ⟨boxProdTwo L Q (shearTwo (-a) p), ?_, rfl⟩
          refine Finset.mem_image.mpr ⟨shearTwo (-a) p, ?_, rfl⟩
          refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
          have hinv : shearTwo a (shearTwo (-a) p) = p := by
            simpa using shearTwo_neg_comp (-a) p
          dsimp only
          rw [hinv, hpb]
      rw [hcard_eq]
      have hsum_neg : ∑ i : Fin n, ((-a) i).natAbs = ∑ i : Fin n, (a i).natAbs := by
        refine Finset.sum_congr rfl fun i _ => by simp
      have hle := shearTwo_box_carry_card_le hL hQ (-a) b
      simpa [M, hsum_neg] using hle
    have h := condH_le_log_of_bounded_overlap
      (boxProdTwo L Q) (fun p => boxProdTwo L Q (shearTwo a p)) hM_pos hrev
    rwa [hlog_eq] at h
  exact ⟨h1, h2⟩

/-- **Scalar (`n = 1`) Specialization (`≤ 2 * log (1 + |a|)`):** -/
theorem condH_boxProdTwo_shearTwo_scalar_le {L Q : ℕ} (hL : 0 < L) (hQ : 0 < Q) (a : ℤ) :
    haveI : NeZero Q := ⟨hQ.ne'⟩
    haveI : NeZero (Q * L) := ⟨(Nat.mul_pos hQ hL).ne'⟩
    condH (fun p => boxProdTwo L Q (shearTwo (fun _ : Fin 1 => a) p)) (boxProdTwo L Q) ≤
      2 * Real.log (1 + (a.natAbs : ℝ)) ∧
    condH (boxProdTwo L Q) (fun p => boxProdTwo L Q (shearTwo (fun _ : Fin 1 => a) p)) ≤
      2 * Real.log (1 + (a.natAbs : ℝ)) := by
  have : NeZero Q := ⟨hQ.ne'⟩
  have : NeZero (Q * L) := ⟨(Nat.mul_pos hQ hL).ne'⟩
  simpa using condH_boxProdTwo_shearTwo_le (n := 1) hL hQ (fun _ : Fin 1 => a)

end ColumnShearCarryPart1

/-! #### Part 2: Vanishing Normalized Shear Displacement & Isometric Triangle Transfer -/

section VanishingShearPart2

/-- **Lemma 4.1 Normalized Box-Shear Displacement Bound:**
Chains `condH_boxProdTwo_shearTwo_le` with `Proofs.lem_4_1_mixed_refine_proof` to bound the
normalized reading distance between `boxProdTwo L Q` and `boxProdTwo L Q ∘ shearTwo a` by
`2 * C_read * √(2 * log (1 + ∑ i, |a_i|) / log k)`. -/
theorem shear_box_disp_le_of_lem_4_1 {n L Q : ℕ} (hL : 0 < L) (hQ : 0 < Q) (a : Fin n → ℤ)
    {C_read k d_shear : ℝ} (hC : 0 ≤ C_read) (hk : 1 < k)
    (inp₁ inp₂ : BusemannCloudInput)
    (ht₁ : inp₁.t = C_read / Real.sqrt (Real.log k))
    (ht₂ : inp₂.t = C_read / Real.sqrt (Real.log k))
    (hLP₁ :
      haveI : NeZero Q := ⟨hQ.ne'⟩
      haveI : NeZero (Q * L) := ⟨(Nat.mul_pos hQ hL).ne'⟩
      inp₁.L_P = shannonH (fun p => (boxProdTwo L Q p, boxProdTwo L Q (shearTwo a p))))
    (hLP₂ :
      haveI : NeZero Q := ⟨hQ.ne'⟩
      haveI : NeZero (Q * L) := ⟨(Nat.mul_pos hQ hL).ne'⟩
      inp₂.L_P = shannonH (fun p => (boxProdTwo L Q p, boxProdTwo L Q (shearTwo a p))))
    (hLQ₁ :
      haveI : NeZero Q := ⟨hQ.ne'⟩
      haveI : NeZero (Q * L) := ⟨(Nat.mul_pos hQ hL).ne'⟩
      inp₁.L_Q = shannonH (boxProdTwo (n := n) L Q))
    (hLQ₂ :
      haveI : NeZero Q := ⟨hQ.ne'⟩
      haveI : NeZero (Q * L) := ⟨(Nat.mul_pos hQ hL).ne'⟩
      inp₂.L_Q = shannonH (fun p => boxProdTwo L Q (shearTwo a p)))
    (htri : d_shear ≤ inp₁.dist + inp₂.dist) :
    d_shear ≤
      2 * C_read * Real.sqrt (2 * Real.log (1 + (∑ i : Fin n, (a i).natAbs : ℝ)) / Real.log k) := by
  have : NeZero Q := ⟨hQ.ne'⟩
  have : NeZero (Q * L) := ⟨(Nat.mul_pos hQ hL).ne'⟩
  have hcond := condH_boxProdTwo_shearTwo_le hL hQ a
  have hdiff₁ : inp₁.L_P - inp₁.L_Q =
      condH (fun p => boxProdTwo L Q (shearTwo a p)) (boxProdTwo L Q) := by
    rw [hLP₁, hLQ₁, shannonH_prod_comm]; rfl
  have hdiff₂ : inp₂.L_P - inp₂.L_Q =
      condH (boxProdTwo L Q) (fun p => boxProdTwo L Q (shearTwo a p)) := by
    rw [hLP₂, hLQ₂]; rfl
  have hmr := Proofs.lem_4_1_mixed_refine_proof.2 inp₁ inp₂ d_shear
    (by rw [ht₁, ht₂]) (by rw [hLP₁, hLP₂])
    (by rw [hdiff₁]; exact condH_nonneg _ _) (by rw [hdiff₂]; exact condH_nonneg _ _) htri
  rw [ht₁, hdiff₁, hdiff₂] at hmr
  have hlog_pos : 0 < Real.log k := Real.log_pos hk
  have hsqrt_pos : 0 < Real.sqrt (Real.log k) := Real.sqrt_pos.mpr hlog_pos
  have h1 : Real.sqrt (condH (fun p => boxProdTwo L Q (shearTwo a p)) (boxProdTwo L Q)) ≤
      Real.sqrt (2 * Real.log (1 + (∑ i : Fin n, (a i).natAbs : ℝ))) :=
    Real.sqrt_le_sqrt hcond.1
  have h2 : Real.sqrt (condH (boxProdTwo L Q) (fun p => boxProdTwo L Q (shearTwo a p))) ≤
      Real.sqrt (2 * Real.log (1 + (∑ i : Fin n, (a i).natAbs : ℝ))) :=
    Real.sqrt_le_sqrt hcond.2
  have harg_nn : 0 ≤ 2 * Real.log (1 + (∑ i : Fin n, (a i).natAbs : ℝ)) := by
    have hge1 : (1 : ℝ) ≤ 1 + (∑ i : Fin n, (a i).natAbs : ℝ) := by
      have : (0 : ℝ) ≤ ∑ i : Fin n, ((a i).natAbs : ℝ) :=
        Finset.sum_nonneg fun i _ => Nat.cast_nonneg _
      linarith
    exact mul_nonneg (by norm_num) (Real.log_nonneg hge1)
  have hdiv_sq :
      Real.sqrt (2 * Real.log (1 + (∑ i : Fin n, (a i).natAbs : ℝ))) / Real.sqrt (Real.log k) =
      Real.sqrt (2 * Real.log (1 + (∑ i : Fin n, (a i).natAbs : ℝ)) / Real.log k) :=
    (Real.sqrt_div harg_nn (Real.log k)).symm
  calc d_shear
      ≤ C_read / Real.sqrt (Real.log k) *
          (Real.sqrt (2 * Real.log (1 + (∑ i : Fin n, (a i).natAbs : ℝ))) +
           Real.sqrt (2 * Real.log (1 + (∑ i : Fin n, (a i).natAbs : ℝ)))) :=
        hmr.trans (mul_le_mul_of_nonneg_left (add_le_add h1 h2)
          (div_nonneg hC hsqrt_pos.le))
    _ = 2 * C_read * (Real.sqrt (2 * Real.log (1 + (∑ i : Fin n, (a i).natAbs : ℝ))) /
          Real.sqrt (Real.log k)) := by ring
    _ = 2 * C_read * Real.sqrt (2 * Real.log (1 + (∑ i : Fin n, (a i).natAbs : ℝ)) /
          Real.log k) := by rw [hdiv_sq]

/-- **Vanishing Normalized Shear Displacement for Subpower Integral Columns:**
If `kSeq m → ∞` and `aSeq m : Fin n → ℤ` has subpower `ℓ¹` norm
(`∀ δ > 0, eventually (∑ i, |aSeq m i| : ℝ) ≤ (kSeq m) ^ δ`), then
`2 * C_read * √(2 * log (1 + ∑ i, |aSeq m i|) / log (kSeq m)) → 0`. -/
theorem subpower_shear_disp_tendsto_zero {n : ℕ}
    {C_read : ℝ} (hC : 0 ≤ C_read)
    {kSeq : ℕ → ℝ} (hkSeq_tendsto : ∀ M : ℝ, ∃ m₀ : ℕ, ∀ m : ℕ, m₀ ≤ m → M ≤ kSeq m)
    {aSeq : ℕ → Fin n → ℤ}
    (hsubpower : ∀ δ : ℝ, 0 < δ →
      ∃ m₀ : ℕ, ∀ m : ℕ, m₀ ≤ m → (∑ i : Fin n, (aSeq m i).natAbs : ℝ) ≤ (kSeq m) ^ δ) :
    ∀ ε : ℝ, 0 < ε → ∃ m₀ : ℕ, ∀ m : ℕ, m₀ ≤ m → 1 < kSeq m →
      2 * C_read * Real.sqrt (2 * Real.log (1 + (∑ i : Fin n, (aSeq m i).natAbs : ℝ)) /
        Real.log (kSeq m)) ≤ ε := by
  intro ε hε
  rcases hC.eq_or_lt with rfl | hC_pos
  · exact ⟨0, fun _ _ _ => by simpa using hε.le⟩
  let δ : ℝ := (ε / (2 * C_read)) ^ 2 / 4
  have hδ_pos : 0 < δ := by positivity
  rcases hsubpower δ hδ_pos with ⟨m₁, hm₁⟩
  rcases hkSeq_tendsto (max 2 (Real.exp (Real.log 2 / δ))) with ⟨m₂, hm₂⟩
  refine ⟨max m₁ m₂, fun m hm hk1 => ?_⟩
  have hm_1 : m₁ ≤ m := le_trans (le_max_left _ _) hm
  have hm_2 : m₂ ≤ m := le_trans (le_max_right _ _) hm
  have hk_ge_exp : Real.exp (Real.log 2 / δ) ≤ kSeq m :=
    le_trans (le_max_right _ _) (hm₂ m hm_2)
  have hlog_pos : 0 < Real.log (kSeq m) := Real.log_pos hk1
  have hk_pos : 0 < kSeq m := zero_lt_one.trans hk1
  have hpow_ge1 : (1 : ℝ) ≤ (kSeq m) ^ δ := Real.one_le_rpow hk1.le hδ_pos.le
  have hsum_le : 1 + (∑ i : Fin n, (aSeq m i).natAbs : ℝ) ≤ 2 * (kSeq m) ^ δ := by
    have h1 := hm₁ m hm_1
    linarith
  have hlog_le : Real.log (1 + (∑ i : Fin n, (aSeq m i).natAbs : ℝ)) ≤
      2 * δ * Real.log (kSeq m) := by
    have h1 : Real.log (1 + (∑ i : Fin n, (aSeq m i).natAbs : ℝ)) ≤
        Real.log (2 * (kSeq m) ^ δ) :=
      Real.log_le_log (by
        have : (0 : ℝ) ≤ ∑ i : Fin n, ((aSeq m i).natAbs : ℝ) :=
          Finset.sum_nonneg fun i _ => Nat.cast_nonneg _
        linarith) hsum_le
    have h2 : Real.log (2 * (kSeq m) ^ δ) = Real.log 2 + δ * Real.log (kSeq m) := by
      rw [Real.log_mul (by norm_num) (Real.rpow_pos_of_pos hk_pos δ).ne', Real.log_rpow hk_pos]
    have hlog2_le : Real.log 2 ≤ δ * Real.log (kSeq m) := by
      have h3 := Real.log_le_log (Real.exp_pos _) hk_ge_exp
      rw [Real.log_exp] at h3
      have h4 := (div_le_iff₀ hδ_pos).mp h3
      linarith
    linarith
  have hfrac_le :
      2 * Real.log (1 + (∑ i : Fin n, (aSeq m i).natAbs : ℝ)) / Real.log (kSeq m) ≤
        (ε / (2 * C_read)) ^ 2 := by
    rw [div_le_iff₀ hlog_pos]
    have h4δ : 4 * δ = (ε / (2 * C_read)) ^ 2 := by dsimp [δ]; ring
    nlinarith
  have hsqrt_le :
      Real.sqrt (2 * Real.log (1 + (∑ i : Fin n, (aSeq m i).natAbs : ℝ)) / Real.log (kSeq m)) ≤
        ε / (2 * C_read) := by
    have hrhs_nn : 0 ≤ ε / (2 * C_read) := by positivity
    rw [← Real.sqrt_sq hrhs_nn]
    exact Real.sqrt_le_sqrt hfrac_le
  calc 2 * C_read * Real.sqrt (2 * Real.log (1 + (∑ i : Fin n, (aSeq m i).natAbs : ℝ)) /
        Real.log (kSeq m))
      ≤ 2 * C_read * (ε / (2 * C_read)) :=
        mul_le_mul_of_nonneg_left hsqrt_le (by positivity)
    _ = ε := by field_simp [hC_pos.ne']

/-- **Pointwise Isometric Triangle Transfer from Box/Step Reading to Actual Product Marker:**
If `shear` is a `dist`-isometry, then
`dist (shear actual) actual ≤ 2 * dist actual box + dist (shear box) box`. -/
theorem shear_actual_disp_le {State : Type*}
    (dist : State → State → ℝ)
    (hsymm : ∀ u v, dist u v = dist v u)
    (htri : ∀ u v w, dist u w ≤ dist u v + dist v w)
    (shear : State → State)
    (hisom : ∀ u v, dist (shear u) (shear v) = dist u v)
    (actual box : State) :
    dist (shear actual) actual ≤ 2 * dist actual box + dist (shear box) box := by
  have h1 := htri (shear actual) (shear box) actual
  have h2 := htri (shear box) box actual
  have h3 : dist (shear actual) (shear box) = dist actual box := hisom actual box
  have h4 : dist box actual = dist actual box := hsymm box actual
  linarith

/-- **Asymptotic Isometric Transfer (`dist (shear m actual_m) actual_m → 0`):**
Combines `shear_actual_disp_le` with vanishing `dist actual_m box_m → 0` and subpower box-shear
displacement to prove `dist (shear m actual_m) actual_m → 0`. -/
theorem shear_actual_disp_tendsto_zero {n : ℕ} {State : ℕ → Type*}
    (dist : ∀ m, State m → State m → ℝ)
    (hsymm : ∀ m u v, dist m u v = dist m v u)
    (htri : ∀ m u v w, dist m u w ≤ dist m u v + dist m v w)
    (shear : ∀ m, State m → State m)
    (hisom : ∀ m u v, dist m (shear m u) (shear m v) = dist m u v)
    (actual box : ∀ m, State m)
    {C_read : ℝ} (hC : 0 ≤ C_read)
    {kSeq : ℕ → ℝ} (hkSeq_tendsto : ∀ M : ℝ, ∃ m₀ : ℕ, ∀ m : ℕ, m₀ ≤ m → M ≤ kSeq m)
    {aSeq : ℕ → Fin n → ℤ}
    (hsubpower : ∀ δ : ℝ, 0 < δ →
      ∃ m₀ : ℕ, ∀ m : ℕ, m₀ ≤ m → (∑ i : Fin n, (aSeq m i).natAbs : ℝ) ≤ (kSeq m) ^ δ)
    (hstep_zero : ∀ ε : ℝ, 0 < ε → ∃ m₀ : ℕ, ∀ m : ℕ, m₀ ≤ m → dist m (actual m) (box m) ≤ ε)
    (hbox_shear : ∃ m₀ : ℕ, ∀ m : ℕ, m₀ ≤ m → 1 < kSeq m →
      dist m (shear m (box m)) (box m) ≤
        2 * C_read * Real.sqrt (2 * Real.log (1 + (∑ i : Fin n, (aSeq m i).natAbs : ℝ)) /
          Real.log (kSeq m))) :
    ∀ ε : ℝ, 0 < ε → ∃ m₀ : ℕ, ∀ m : ℕ, m₀ ≤ m →
      dist m (shear m (actual m)) (actual m) ≤ ε := by
  intro ε hε
  rcases hstep_zero (ε / 4) (by linarith) with ⟨m₁, hm₁⟩
  rcases subpower_shear_disp_tendsto_zero hC hkSeq_tendsto hsubpower (ε / 2) (by linarith) with
    ⟨m₂, hm₂⟩
  rcases hbox_shear with ⟨m₃, hm₃⟩
  rcases hkSeq_tendsto 2 with ⟨m₄, hm₄⟩
  refine ⟨max m₁ (max m₂ (max m₃ m₄)), fun m hm => ?_⟩
  have h1 : m₁ ≤ m := le_trans (le_max_left _ _) hm
  have h2 : m₂ ≤ m := le_trans (le_max_left _ _) (le_trans (le_max_right _ _) hm)
  have h3 : m₃ ≤ m :=
    le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) hm))
  have h4 : m₄ ≤ m :=
    le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) hm))
  have hk1 : 1 < kSeq m := lt_of_lt_of_le one_lt_two (hm₄ m h4)
  have htri_m := shear_actual_disp_le (dist m) (hsymm m) (htri m) (shear m) (hisom m)
    (actual m) (box m)
  have hstep_m := hm₁ m h1
  have hbox_m := (hm₃ m h3 hk1).trans (hm₂ m h2 hk1)
  linarith

end VanishingShearPart2

/-! #### Part 3: Sequence-Level Vanishing Distance & Column Arrows Without `hshear_arrow` -/

section SequenceDistAndArrowsPart3

/-- **Sequence-Level Vanishing Marker-Step Distance (Cluster-Subsequence Form):**
Bounds the ACTUAL per-scale distance sequence `dSeq m` BEFORE passing to the limit:
if `0 ≤ markerStepDist`, `dSeq` clusters around `markerStepDist`, `kSeq m → ∞`, `shiftSeq m → 0`,
and eventually `dSeq m ≤ C_unnorm / √(log k_m) + shiftSeq m`, then **`markerStepDist = 0`**. -/
theorem lim_dist_eq_zero_of_cluster_seq_bound
    {markerStepDist C_unnorm : ℝ} {kSeq dSeq shiftSeq : ℕ → ℝ}
    (hdist_nn : 0 ≤ markerStepDist) (hC_nn : 0 ≤ C_unnorm)
    (hkSeq_tendsto : ∀ M : ℝ, ∃ m₀ : ℕ, ∀ m : ℕ, m₀ ≤ m → M ≤ kSeq m)
    (hshift_tendsto : ∀ ε : ℝ, 0 < ε → ∃ m₀ : ℕ, ∀ m : ℕ, m₀ ≤ m → shiftSeq m ≤ ε)
    (hcluster : ∀ (ε : ℝ) (M : ℕ), 0 < ε → ∃ m : ℕ, M ≤ m ∧ |dSeq m - markerStepDist| ≤ ε)
    (hseq_bound : ∃ m₀ : ℕ, ∀ m : ℕ, m₀ ≤ m → 1 < kSeq m →
      dSeq m ≤ C_unnorm / Real.sqrt (Real.log (kSeq m)) + shiftSeq m) :
    markerStepDist = 0 := by
  apply le_antisymm _ hdist_nn
  apply le_of_forall_pos_le_add
  intro ε hε
  rw [zero_add]
  rcases hseq_bound with ⟨m₀, hm₀⟩
  rcases hshift_tendsto (ε / 3) (by linarith) with ⟨m₁, hm₁⟩
  let R_log : ℝ := ((3 * (C_unnorm + 1) / ε) ^ 2) + 1
  rcases hkSeq_tendsto (Real.exp R_log) with ⟨m₂, hm₂⟩
  rcases hcluster (ε / 3) (max m₀ (max m₁ m₂)) (by linarith) with ⟨m, hm, hcl⟩
  have hm_0 : m₀ ≤ m := le_trans (le_max_left _ _) hm
  have hm_1 : m₁ ≤ m := le_trans (le_max_left _ _) (le_trans (le_max_right _ _) hm)
  have hm_2 : m₂ ≤ m := le_trans (le_max_right _ _) (le_trans (le_max_right _ _) hm)
  have hk_ge : Real.exp R_log ≤ kSeq m := hm₂ m hm_2
  have hR_pos : 0 < R_log := by positivity
  have hk_gt1 : 1 < kSeq m := lt_of_lt_of_le (Real.one_lt_exp_iff.mpr hR_pos) hk_ge
  have hlog_ge : R_log ≤ Real.log (kSeq m) := by
    have := Real.log_le_log (Real.exp_pos R_log) hk_ge
    rwa [Real.log_exp] at this
  have hsq_pos : 0 < 3 * (C_unnorm + 1) / ε := by positivity
  have hsqrt_gt : 3 * (C_unnorm + 1) / ε < Real.sqrt (Real.log (kSeq m)) := by
    rw [← Real.sqrt_sq hsq_pos.le]
    exact Real.sqrt_lt_sqrt (sq_nonneg _) (by dsimp [R_log] at hlog_ge; linarith)
  have hden_pos : 0 < Real.sqrt (Real.log (kSeq m)) := lt_trans hsq_pos hsqrt_gt
  have hfirst : C_unnorm / Real.sqrt (Real.log (kSeq m)) ≤ ε / 3 := by
    rw [div_le_iff₀ hden_pos]
    have h1 : 3 * (C_unnorm + 1) < Real.sqrt (Real.log (kSeq m)) * ε :=
      (div_lt_iff₀ hε).mp hsqrt_gt
    linarith
  have hsecond : shiftSeq m ≤ ε / 3 := hm₁ m hm_1
  have hdm : dSeq m ≤ C_unnorm / Real.sqrt (Real.log (kSeq m)) + shiftSeq m := hm₀ m hm_0 hk_gt1
  have hclose : markerStepDist ≤ dSeq m + ε / 3 := by
    have := neg_le_of_abs_le hcl
    linarith
  linarith

/-- **Sequence-Level Vanishing Marker-Step Distance (Direct Convergence Form):**
Specialization of `lim_dist_eq_zero_of_cluster_seq_bound` when `dSeq m → markerStepDist`. -/
theorem lim_dist_eq_zero_of_tendsto_seq_bound
    {markerStepDist C_unnorm : ℝ} {kSeq dSeq shiftSeq : ℕ → ℝ}
    (hdist_nn : 0 ≤ markerStepDist) (hC_nn : 0 ≤ C_unnorm)
    (hkSeq_tendsto : ∀ M : ℝ, ∃ m₀ : ℕ, ∀ m : ℕ, m₀ ≤ m → M ≤ kSeq m)
    (hshift_tendsto : ∀ ε : ℝ, 0 < ε → ∃ m₀ : ℕ, ∀ m : ℕ, m₀ ≤ m → shiftSeq m ≤ ε)
    (htendsto : Filter.Tendsto dSeq Filter.atTop (nhds markerStepDist))
    (hseq_bound : ∃ m₀ : ℕ, ∀ m : ℕ, m₀ ≤ m → 1 < kSeq m →
      dSeq m ≤ C_unnorm / Real.sqrt (Real.log (kSeq m)) + shiftSeq m) :
    markerStepDist = 0 := by
  refine lim_dist_eq_zero_of_cluster_seq_bound hdist_nn hC_nn hkSeq_tendsto hshift_tendsto ?_ hseq_bound
  intro ε M hε
  rw [Metric.tendsto_atTop] at htendsto
  rcases htendsto ε hε with ⟨N, hN⟩
  refine ⟨max M N, le_max_left _ _, ?_⟩
  have h := hN (max M N) (le_max_right _ _)
  rw [Real.dist_eq] at h
  exact h.le

/-- **Column Arrows into `limState₁, limState₂` Derived from Vanishing Shear Displacement
(Eliminates `hshear_arrow`!):**
Given:
- two-stage restriction `FullState → W.State A → BinState` with full binary resolution on
  `[flagMin, flagMax]` (yielding interval order preservation on all sub-intervals),
- common all-zero target `Y₀_full ∈ [flagMin, flagMax]` lying below `fullState₁` and `fullState₂`,
- limiting shear-displacement criterion producing `W.Arrow colHom markerState (ρ_mix Y₀_full)`
  whenever actual per-scale shear displacement `dist_shear m → 0`,
- isometric step-to-box triangle bound `dist_shear m ≤ 2 * dist_step m + dist_box_shear m`
  with `dist_step m → 0` and subpower column box-shear bound `dist_box_shear m`,
proves BOTH `W.Arrow colHom markerState (ρ_mix fullState₁)` AND
`W.Arrow colHom markerState (ρ_mix fullState₂)` without assuming `hshear_arrow`. -/
theorem col_arrow_to_allZero_of_vanishing_shear
    {n : ℕ} {W : WireOrderSystem} {A : W.Obj}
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
    {ColSrc : W.Obj} (colHom : W.Hom ColSrc A) (markerState : W.State ColSrc)
    (Y₀_full fullState₁ fullState₂ : FullState)
    (hmin_Y₀ : fullLe flagMin Y₀_full)
    (hY₀_le1 : fullLe Y₀_full fullState₁)
    (hY₀_le2 : fullLe Y₀_full fullState₂)
    (h1_max : fullLe fullState₁ flagMax)
    (h2_max : fullLe fullState₂ flagMax)
    {C_read : ℝ} (hC : 0 ≤ C_read)
    {kSeq dist_shear dist_step dist_box_shear : ℕ → ℝ}
    (hkSeq_tendsto : ∀ M : ℝ, ∃ m₀ : ℕ, ∀ m : ℕ, m₀ ≤ m → M ≤ kSeq m)
    {aSeq : ℕ → Fin n → ℤ}
    (hsubpower : ∀ δ : ℝ, 0 < δ →
      ∃ m₀ : ℕ, ∀ m : ℕ, m₀ ≤ m → (∑ i : Fin n, (aSeq m i).natAbs : ℝ) ≤ (kSeq m) ^ δ)
    (hstep_zero : ∀ ε : ℝ, 0 < ε → ∃ m₀ : ℕ, ∀ m : ℕ, m₀ ≤ m → dist_step m ≤ ε)
    (hisom_tri : ∀ m : ℕ, dist_shear m ≤ 2 * dist_step m + dist_box_shear m)
    (hbox_shear : ∃ m₀ : ℕ, ∀ m : ℕ, m₀ ≤ m → 1 < kSeq m →
      dist_box_shear m ≤
        2 * C_read * Real.sqrt (2 * Real.log (1 + (∑ i : Fin n, (aSeq m i).natAbs : ℝ)) /
          Real.log (kSeq m)))
    (hArrow_of_vanishing_shear :
      (∀ ε : ℝ, 0 < ε → ∃ m₀ : ℕ, ∀ m : ℕ, m₀ ≤ m → dist_shear m ≤ ε) →
      W.Arrow colHom markerState (ρ_mix Y₀_full))
    (hid_comp : W.compHom (W.idHom A) colHom = colHom) :
    W.Arrow colHom markerState (ρ_mix fullState₁) ∧
    W.Arrow colHom markerState (ρ_mix fullState₂) := by
  -- Step 1: Prove actual shear displacement vanishes from `dist_step → 0` and subpower box-shear
  have hvanish : ∀ ε : ℝ, 0 < ε → ∃ m₀ : ℕ, ∀ m : ℕ, m₀ ≤ m → dist_shear m ≤ ε := by
    intro ε hε
    rcases hstep_zero (ε / 4) (by linarith) with ⟨m₁, hm₁⟩
    rcases subpower_shear_disp_tendsto_zero hC hkSeq_tendsto hsubpower (ε / 2) (by linarith) with
      ⟨m₂, hm₂⟩
    rcases hbox_shear with ⟨m₃, hm₃⟩
    rcases hkSeq_tendsto 2 with ⟨m₄, hm₄⟩
    refine ⟨max m₁ (max m₂ (max m₃ m₄)), fun m hm => ?_⟩
    have h1 : m₁ ≤ m := le_trans (le_max_left _ _) hm
    have h2 : m₂ ≤ m := le_trans (le_max_left _ _) (le_trans (le_max_right _ _) hm)
    have h3 : m₃ ≤ m :=
      le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) hm))
    have h4 : m₄ ≤ m :=
      le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) hm))
    have hk1 : 1 < kSeq m := lt_of_lt_of_le one_lt_two (hm₄ m h4)
    have hbox_m := (hm₃ m h3 hk1).trans (hm₂ m h2 hk1)
    linarith [hisom_tri m, hm₁ m h1]
  have harrow_Y₀ : W.Arrow colHom markerState (ρ_mix Y₀_full) :=
    hArrow_of_vanishing_shear hvanish
  -- Step 2: Two-stage interval length retention on `[flagMin, flagMax]`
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
  have hle1 : W.le (ρ_mix Y₀_full) (ρ_mix fullState₁) :=
    hord Y₀_full fullState₁ hmin_Y₀ hY₀_le1 h1_max
  have hle2 : W.le (ρ_mix Y₀_full) (ρ_mix fullState₂) :=
    hord Y₀_full fullState₂ hmin_Y₀ hY₀_le2 h2_max
  refine ⟨?_, ?_⟩
  · have h := W.arrow_comp harrow_Y₀ (W.arrow_of_le hle1)
    rwa [hid_comp] at h
  · have h := W.arrow_comp harrow_Y₀ (W.arrow_of_le hle2)
    rwa [hid_comp] at h

end SequenceDistAndArrowsPart3

end

end IntegralMTBrauer
