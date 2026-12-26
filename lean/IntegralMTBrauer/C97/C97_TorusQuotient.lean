-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import IntegralMTBrauer.Defs.C97Interfaces
public import IntegralMTBrauer.C97.C97_QuotientSeparation
public import IntegralMTBrauer.Defs.MixedTransport
import IntegralMTBrauer.Proofs.P1_RadiusAndMixed
public import Mathlib.Data.ZMod.Basic
public import Mathlib.GroupTheory.QuotientGroup.Defs
public import Mathlib.GroupTheory.QuotientGroup.Finite

@[expose] public section

namespace IntegralMTBrauer

/-! ## C97 Bridge (Lemma 5.1, v1 lines 2046--2089 — Prescribed Finite-Torus Construction):
Constructs the ACTUAL finite-torus cyclic `L∞` metric `torusDist`, actual box reading
`torusBoxIdx L₀ Q` on `Fin k → ZMod (Q * L₀)`, actual maximal `L₀`-separated quotient centers
in `L ⧸ H`, actual section `σ : (L ⧸ H) → L`, and actual product-coordinate reading
`x ↦ (center(x + H), x - σ(x + H)) ∈ Centers × H`.
Proves from pure Mathlib:
1. `torusDist` is a translation-invariant metric on `Fin k → ZMod N`;
2. Separation `L₀ ≤ torusDist x y` implies distinct box indices `torusBoxIdx L₀ Q x ≠ torusBoxIdx L₀ Q y`;
3. Closeness `torusDist x y ≤ L₀` implies `torusBoxIdx L₀ Q x i - torusBoxIdx L₀ Q y i ∈ {-1, 0, 1}`
   for every coordinate `i`, including across cyclic wraparound;
4. From the annihilator separation gap `∀ h ∈ H, h ≠ 0 → L₀ < torusDist h 0`, the constructed
   section+fiber reading has two-way overlap `≤ 3 ^ k` and BOTH conditional entropies
   `condH (torusBoxIdx L₀ Q) clustRead ≤ log (3 ^ k)` and
   `condH clustRead (torusBoxIdx L₀ Q) ≤ log (3 ^ k)`;
5. `quotient_hot_of_prescribed_torus`: applies `lem_4_1_mixed_refine` to the ACTUAL constructed
   torus readings (not an abstract existential space!) and passes to `m → ∞` to prove
   `J_mod_Δ = W.hot AUmodΔ`. -/

section TorusMetric

lemma torusCoordDist_self {N : ℕ} (a : ZMod N) : torusCoordDist a a = 0 := by
  simp [torusCoordDist]

lemma torusCoordDist_comm {N : ℕ} (a b : ZMod N) :
    torusCoordDist a b = torusCoordDist b a := by
  unfold torusCoordDist
  exact min_comm _ _

lemma torusCoordDist_add_right {N : ℕ} (a b c : ZMod N) :
    torusCoordDist (a + c) (b + c) = torusCoordDist a b := by
  unfold torusCoordDist
  simp [add_sub_add_right_eq_sub]

lemma torusCoordDist_eq_zero {N : ℕ} [NeZero N] {a b : ZMod N} :
    torusCoordDist a b = 0 ↔ a = b := by
  unfold torusCoordDist
  constructor
  · intro h
    rcases min_eq_iff.mp h with ⟨h1, _⟩ | ⟨h2, _⟩
    · have : a - b = 0 := (ZMod.val_eq_zero (a - b)).mp h1
      exact sub_eq_zero.mp this
    · have : b - a = 0 := (ZMod.val_eq_zero (b - a)).mp h2
      exact (sub_eq_zero.mp this).symm
  · rintro rfl
    simp

/-- Helper: cyclic `val` norm `min u.val (-u).val` is subadditive on `ZMod N`. -/
lemma zmod_min_val_add_le {N : ℕ} [NeZero N] (u v : ZMod N) :
    min (u + v).val (-(u + v)).val ≤ min u.val (-u).val + min v.val (-v).val := by
  have hN : 0 < N := NeZero.pos N
  have hadd : ∀ x y : ZMod N, (x + y).val ≤ x.val + y.val := fun x y => by
    rw [ZMod.val_add]
    exact Nat.mod_le _ _
  have hsub_min : ∀ x y : ZMod N,
      min (x - y).val (y - x).val ≤ x.val + y.val := by
    intro x y
    have hx : x.val < N := ZMod.val_lt x
    have hy : y.val < N := ZMod.val_lt y
    by_cases hle : y.val ≤ x.val
    · have hval : (x - y).val = x.val - y.val := by
        have heq : x - y = ((x.val - y.val : ℕ) : ZMod N) := by
          rw [Nat.cast_sub hle, ZMod.natCast_zmod_val, ZMod.natCast_zmod_val]
        rw [heq, ZMod.val_natCast, Nat.mod_eq_of_lt (by omega)]
      exact (min_le_left _ _).trans (by omega)
    · have hlt : x.val ≤ y.val := by omega
      have hval : (y - x).val = y.val - x.val := by
        have heq : y - x = ((y.val - x.val : ℕ) : ZMod N) := by
          rw [Nat.cast_sub hlt, ZMod.natCast_zmod_val, ZMod.natCast_zmod_val]
        rw [heq, ZMod.val_natCast, Nat.mod_eq_of_lt (by omega)]
      exact (min_le_right _ _).trans (by omega)
  rcases le_total u.val (-u).val with hu | hu <;>
  rcases le_total v.val (-v).val with hv | hv
  · rw [min_eq_left hu, min_eq_left hv]
    exact (min_le_left _ _).trans (hadd u v)
  · rw [min_eq_left hu, min_eq_right hv]
    have h1 := hsub_min u (-v)
    have hrew1 : u - (-v) = u + v := by ring
    have hrew2 : -v - u = -(u + v) := by ring
    rwa [hrew1, hrew2] at h1
  · rw [min_eq_right hu, min_eq_left hv]
    have h1 := hsub_min v (-u)
    have hrew1 : v - (-u) = u + v := by ring
    have hrew2 : -u - v = -(u + v) := by ring
    rw [hrew1, hrew2] at h1
    omega
  · rw [min_eq_right hu, min_eq_right hv]
    have hneg : -(u + v) = -u + -v := by ring
    rw [hneg]
    exact (min_le_right _ _).trans (hadd (-u) (-v))

lemma torusCoordDist_triangle {N : ℕ} [NeZero N] (a b c : ZMod N) :
    torusCoordDist a c ≤ torusCoordDist a b + torusCoordDist b c := by
  unfold torusCoordDist
  have h := zmod_min_val_add_le (a - b) (b - c)
  have h1 : (a - b) + (b - c) = a - c := by ring
  have h2 : -(a - c) = c - a := by ring
  have h3 : -(a - b) = b - a := by ring
  have h4 : -(b - c) = c - b := by ring
  rw [h1, h2, h3, h4] at h
  exact h

lemma torusDist_self {k N : ℕ} (x : Fin k → ZMod N) : torusDist x x = 0 := by
  unfold torusDist
  simp [torusCoordDist_self]

lemma torusDist_comm {k N : ℕ} (x y : Fin k → ZMod N) : torusDist x y = torusDist y x := by
  unfold torusDist
  congr 1
  funext i
  exact torusCoordDist_comm (x i) (y i)

lemma torusDist_add_right {k N : ℕ} (x y z : Fin k → ZMod N) :
    torusDist (x + z) (y + z) = torusDist x y := by
  unfold torusDist
  congr 1
  funext i
  exact torusCoordDist_add_right (x i) (y i) (z i)

lemma torusDist_sub_eq {k N : ℕ} (x y : Fin k → ZMod N) :
    torusDist (x - y) 0 = torusDist x y := by
  have h := torusDist_add_right (x - y) 0 y
  simpa [sub_add_cancel] using h.symm

lemma torusDist_triangle {k N : ℕ} [NeZero N] (x y z : Fin k → ZMod N) :
    torusDist x z ≤ torusDist x y + torusDist y z := by
  unfold torusDist
  rw [Finset.sup_le_iff]
  intro i hi
  exact (torusCoordDist_triangle (x i) (y i) (z i)).trans
    (Nat.add_le_add (Finset.le_sup (f := fun j => torusCoordDist (x j) (y j)) hi)
      (Finset.le_sup (f := fun j => torusCoordDist (y j) (z j)) hi))

lemma torusCoordDist_le_torusDist {k N : ℕ} (x y : Fin k → ZMod N) (i : Fin k) :
    torusCoordDist (x i) (y i) ≤ torusDist x y :=
  Finset.le_sup (f := fun j => torusCoordDist (x j) (y j)) (Finset.mem_univ i)

end TorusMetric

section TorusBoxProperties

/-- **Geometric Lemma 1 (Separation ⇒ Distinct Boxes):**
If `0 < L₀`, `0 < Q`, and `L₀ ≤ torusDist x y`, then `torusBoxIdx L₀ Q x ≠ torusBoxIdx L₀ Q y`. -/
theorem torusBoxIdx_ne_of_le_torusDist
    {k L₀ Q : ℕ} (hL₀ : 0 < L₀) (hQ : 0 < Q)
    {x y : Fin k → ZMod (Q * L₀)} (hsep : L₀ ≤ torusDist x y) :
    torusBoxIdx L₀ Q x ≠ torusBoxIdx L₀ Q y := by
  have : NeZero Q := ⟨hQ.ne'⟩
  have : NeZero (Q * L₀) := ⟨(Nat.mul_pos hQ hL₀).ne'⟩
  intro heq
  have hlt_all : ∀ i : Fin k, torusCoordDist (x i) (y i) < L₀ := by
    intro i
    have hi : (((x i).val / L₀ : ℕ) : ZMod Q) = (((y i).val / L₀ : ℕ) : ZMod Q) :=
      congrFun heq i
    have hxi_lt : (x i).val / L₀ < Q :=
      Nat.div_lt_of_lt_mul (lt_of_lt_of_eq (ZMod.val_lt (x i)) (mul_comm Q L₀))
    have hyi_lt : (y i).val / L₀ < Q :=
      Nat.div_lt_of_lt_mul (lt_of_lt_of_eq (ZMod.val_lt (y i)) (mul_comm Q L₀))
    have hdiv_eq : (x i).val / L₀ = (y i).val / L₀ := by
      have h1 := congrArg ZMod.val hi
      rw [ZMod.val_natCast, ZMod.val_natCast, Nat.mod_eq_of_lt hxi_lt,
          Nat.mod_eq_of_lt hyi_lt] at h1
      exact h1
    -- Both `(x i).val` and `(y i).val` lie in `[q * L₀, (q + 1) * L₀)`.
    have hmod_x := Nat.div_add_mod (x i).val L₀
    have hmod_y := Nat.div_add_mod (y i).val L₀
    rw [hdiv_eq] at hmod_x
    have hrx : (x i).val % L₀ < L₀ := Nat.mod_lt _ hL₀
    have hry : (y i).val % L₀ < L₀ := Nat.mod_lt _ hL₀
    unfold torusCoordDist
    by_cases hle : (y i).val ≤ (x i).val
    · have hdiff : (x i - y i).val = (x i).val - (y i).val := by
        have hcast : x i - y i = (((x i).val - (y i).val : ℕ) : ZMod (Q * L₀)) := by
          rw [Nat.cast_sub hle, ZMod.natCast_zmod_val, ZMod.natCast_zmod_val]
        have hltN : (x i).val - (y i).val < Q * L₀ := by
          have := ZMod.val_lt (x i); omega
        rw [hcast, ZMod.val_natCast, Nat.mod_eq_of_lt hltN]
      exact lt_of_le_of_lt (min_le_left _ _) (by rw [hdiff]; omega)
    · have hle' : (x i).val ≤ (y i).val := by omega
      have hdiff : (y i - x i).val = (y i).val - (x i).val := by
        have hcast : y i - x i = (((y i).val - (x i).val : ℕ) : ZMod (Q * L₀)) := by
          rw [Nat.cast_sub hle', ZMod.natCast_zmod_val, ZMod.natCast_zmod_val]
        have hltN : (y i).val - (x i).val < Q * L₀ := by
          have := ZMod.val_lt (y i); omega
        rw [hcast, ZMod.val_natCast, Nat.mod_eq_of_lt hltN]
      exact lt_of_le_of_lt (min_le_right _ _) (by rw [hdiff]; omega)
  have hsup_lt : torusDist x y < L₀ := by
    unfold torusDist
    rw [Finset.sup_lt_iff hL₀]
    intro i _
    exact hlt_all i
  omega

/-- Helper: if `(a - b).val ≤ L₀` in `ZMod (Q * L₀)`, then the box index difference
`(a.val / L₀ : ZMod Q) - (b.val / L₀ : ZMod Q)` is `0` or `1` (even across cyclic wraparound!). -/
lemma torusBoxCoord_sub_of_val_sub_le
    {L₀ Q : ℕ} (hL₀ : 0 < L₀) (hQ : 0 < Q)
    {a b : ZMod (Q * L₀)} (hδ : (a - b).val ≤ L₀) :
    (((a.val / L₀ : ℕ) : ZMod Q) - ((b.val / L₀ : ℕ) : ZMod Q)) = 0 ∨
    (((a.val / L₀ : ℕ) : ZMod Q) - ((b.val / L₀ : ℕ) : ZMod Q)) = 1 := by
  have : NeZero Q := ⟨hQ.ne'⟩
  have : NeZero (Q * L₀) := ⟨(Nat.mul_pos hQ hL₀).ne'⟩
  set δ : ℕ := (a - b).val
  have ha_eq : a = b + (δ : ZMod (Q * L₀)) := by
    simp [δ]
  have hb_lt : b.val < Q * L₀ := ZMod.val_lt b
  have ha_val : a.val = (b.val + δ) % (Q * L₀) := by
    rw [ha_eq, ZMod.val_add, ZMod.val_natCast, Nat.add_mod_mod]
  by_cases hwrap : b.val + δ < Q * L₀
  · -- No wraparound: `a.val = b.val + δ`, so `a.val / L₀` is `b.val / L₀` or `b.val / L₀ + 1`.
    rw [Nat.mod_eq_of_lt hwrap] at ha_val
    have hq_le : b.val / L₀ ≤ a.val / L₀ := by
      rw [ha_val]; exact Nat.div_le_div_right (Nat.le_add_right _ _)
    have hq_ub : a.val / L₀ ≤ b.val / L₀ + 1 := by
      rw [ha_val]
      have h1 : b.val + δ ≤ b.val + L₀ := Nat.add_le_add_left hδ _
      calc (b.val + δ) / L₀ ≤ (b.val + L₀) / L₀ := Nat.div_le_div_right h1
        _ = b.val / L₀ + 1 := Nat.add_div_right b.val hL₀
    have hcases : a.val / L₀ = b.val / L₀ ∨ a.val / L₀ = b.val / L₀ + 1 := by omega
    rcases hcases with h0 | h1
    · left; simp [h0]
    · right; rw [h1]; push_cast; ring
  · -- Wraparound across `Q * L₀`: `a.val / L₀ = 0` and `b.val / L₀ = Q - 1`, difference is `1` in `ZMod Q`!
    have hge : Q * L₀ ≤ b.val + δ := by omega
    have hlt2 : b.val + δ < Q * L₀ + L₀ := by omega
    have hL₀_le_QL : L₀ ≤ Q * L₀ := Nat.le_mul_of_pos_left L₀ hQ
    have ha_val' : a.val = b.val + δ - Q * L₀ := by
      rw [ha_val, Nat.mod_eq_sub_mod hge, Nat.mod_eq_of_lt (by omega)]
    have ha_div : a.val / L₀ = 0 := Nat.div_eq_of_lt (by rw [ha_val']; omega)
    have hb_div : b.val / L₀ = Q - 1 := by
      have h1 : (Q - 1) * L₀ ≤ b.val := by
        have hmul : (Q - 1) * L₀ + L₀ = Q * L₀ := by
          rw [Nat.sub_mul, one_mul, Nat.sub_add_cancel (Nat.le_mul_of_pos_left L₀ hQ)]
        omega
      have h2 : b.val < Q * L₀ := hb_lt
      have hlo : Q - 1 ≤ b.val / L₀ :=
        (Nat.le_div_iff_mul_le hL₀).mpr h1
      have hhi : b.val / L₀ < Q :=
        Nat.div_lt_of_lt_mul (lt_of_lt_of_eq h2 (mul_comm Q L₀))
      omega
    right
    rw [ha_div, hb_div]
    simp only [Nat.cast_zero, zero_sub]
    have hcast : ((Q - 1 : ℕ) : ZMod Q) = (Q : ZMod Q) - 1 := by
      rw [Nat.cast_sub hQ]; simp
    rw [hcast, ZMod.natCast_self]
    ring

/-- **Geometric Lemma 2 (Closeness `≤ L₀` ⇒ `{-1, 0, 1}` Box Step Across Wraparound):**
If `0 < L₀`, `0 < Q`, and `torusDist x y ≤ L₀`, then for every coordinate `i : Fin k`,
  `torusBoxIdx L₀ Q x i - torusBoxIdx L₀ Q y i ∈ ({-1, 0, 1} : Finset (ZMod Q))`. -/
theorem torusBoxIdx_sub_mem_step_of_torusDist_le
    {k L₀ Q : ℕ} (hL₀ : 0 < L₀) (hQ : 0 < Q)
    {x y : Fin k → ZMod (Q * L₀)} (hclose : torusDist x y ≤ L₀) (i : Fin k) :
    torusBoxIdx L₀ Q x i - torusBoxIdx L₀ Q y i ∈ ({-1, 0, 1} : Finset (ZMod Q)) := by
  have hc : torusCoordDist (x i) (y i) ≤ L₀ :=
    (torusCoordDist_le_torusDist x y i).trans hclose
  unfold torusCoordDist at hc
  rcases min_le_iff.mp hc with hxy | hyx
  · rcases torusBoxCoord_sub_of_val_sub_le hL₀ hQ hxy with h0 | h1
    · simp [torusBoxIdx, h0]
    · simp [torusBoxIdx, h1]
  · rcases torusBoxCoord_sub_of_val_sub_le hL₀ hQ hyx with h0 | h1
    · have h0' : torusBoxIdx L₀ Q x i - torusBoxIdx L₀ Q y i = 0 := by
        unfold torusBoxIdx
        have : -(((y i).val / L₀ : ℕ) - ((x i).val / L₀ : ℕ) : ZMod Q) = 0 := by rw [h0, neg_zero]
        simpa [neg_sub] using this
      simp [h0']
    · have h1' : torusBoxIdx L₀ Q x i - torusBoxIdx L₀ Q y i = -1 := by
        unfold torusBoxIdx
        have : -(((y i).val / L₀ : ℕ) - ((x i).val / L₀ : ℕ) : ZMod Q) = -1 := by rw [h1]
        simpa [neg_sub] using this
      simp [h1']

end TorusBoxProperties

section ConstructiveQuotientSection

/-- Finite-set maximal `L₀`-separated subset construction on any finite type `α` equipped with
a symmetric `ℕ`-valued distance `d : α → α → ℕ` with `d x x = 0`. -/
lemma exists_maximal_separated_finset {α : Type*} [Fintype α] [DecidableEq α]
    (d : α → α → ℕ) (hd_self : ∀ x, d x x = 0) (hd_comm : ∀ x y, d x y = d y x) (L₀ : ℕ) :
    ∃ S : Finset α,
      (∀ x : α, ∃ c ∈ S, d x c ≤ L₀) ∧
      (∀ c₁ ∈ S, ∀ c₂ ∈ S, c₁ ≠ c₂ → L₀ < d c₁ c₂) := by
  suffices h : ∀ (n : ℕ) (S : Finset α),
      (Finset.univ \ S).card ≤ n →
      (∀ c₁ ∈ S, ∀ c₂ ∈ S, c₁ ≠ c₂ → L₀ < d c₁ c₂) →
      ∃ T : Finset α,
        (∀ x : α, ∃ c ∈ T, d x c ≤ L₀) ∧
        (∀ c₁ ∈ T, ∀ c₂ ∈ T, c₁ ≠ c₂ → L₀ < d c₁ c₂) by
    exact h (Fintype.card α) ∅ (by simp) (fun _ hc => (Finset.notMem_empty _ hc).elim)
  intro n
  induction n with
  | zero =>
    intro S hcard hsep
    have hall : ∀ x : α, x ∈ S := by
      intro x
      by_contra hx
      have hpos : 0 < (Finset.univ \ S).card :=
        Finset.card_pos.mpr ⟨x, Finset.mem_sdiff.mpr ⟨Finset.mem_univ x, hx⟩⟩
      omega
    exact ⟨S, fun x => ⟨x, hall x, by rw [hd_self]; exact Nat.zero_le _⟩, hsep⟩
  | succ n ih =>
    intro S hcard hsep
    by_cases hcov : ∀ x : α, ∃ c ∈ S, d x c ≤ L₀
    · exact ⟨S, hcov, hsep⟩
    · push Not at hcov
      rcases hcov with ⟨x, hx⟩
      have hx_not_mem : x ∉ S := by
        intro hmem
        have hlt := hx x hmem
        rw [hd_self] at hlt
        omega
      have hcard' : (Finset.univ \ insert x S).card ≤ n := by
        have hsub : Finset.univ \ insert x S = (Finset.univ \ S).erase x := by
          ext y; simp
        rw [hsub, Finset.card_erase_of_mem (Finset.mem_sdiff.mpr ⟨Finset.mem_univ x, hx_not_mem⟩)]
        omega
      refine ih (insert x S) hcard' (fun c₁ hc₁ c₂ hc₂ hne => ?_)
      rcases Finset.mem_insert.mp hc₁ with rfl | hc₁' <;>
      rcases Finset.mem_insert.mp hc₂ with rfl | hc₂'
      · exact (hne rfl).elim
      · exact hx c₂ hc₂'
      · rw [hd_comm]; exact hx c₁ hc₁'
      · exact hsep c₁ hc₁' c₂ hc₂' hne

/-- Quotient distance on `(Fin k → ZMod N) ⧸ H`: minimum of `torusDist (x - y) h` over `h ∈ H`.
Defined cleanly via `Finset.min'` on the nonempty finite image of `H`. -/
noncomputable def torusQuotDist {k N : ℕ} [NeZero N]
    (H : AddSubgroup (Fin k → ZMod N))
    (z₁ z₂ : (Fin k → ZMod N) ⧸ H) : ℕ := by
  classical
  let s : Finset ℕ := (Finset.univ : Finset H).image
    (fun h => torusDist (Quotient.out z₁ - Quotient.out z₂) h.1)
  exact s.min' (Finset.image_nonempty.mpr ⟨⟨0, H.zero_mem⟩, Finset.mem_univ _⟩)

/-- Every pair of representatives `x` of `z₁` and `y` of `z₂` has `torusQuotDist H z₁ z₂ ≤ torusDist x y`,
and conversely there exist representatives achieving `torusQuotDist H z₁ z₂`. -/
lemma torusQuotDist_le_of_mk_eq {k N : ℕ} [NeZero N]
    (H : AddSubgroup (Fin k → ZMod N))
    {x y : Fin k → ZMod N} :
    torusQuotDist H (QuotientAddGroup.mk x) (QuotientAddGroup.mk y) ≤ torusDist x y := by
  classical
  unfold torusQuotDist
  -- `Quotient.out (mk x) - x ∈ H` and `Quotient.out (mk y) - y ∈ H`.
  have hx : Quotient.out (QuotientAddGroup.mk (s := H) x) - x ∈ H := by
    have hq : QuotientAddGroup.mk (s := H) (Quotient.out (QuotientAddGroup.mk (s := H) x)) =
        QuotientAddGroup.mk (s := H) x := Quotient.out_eq _
    rw [QuotientAddGroup.eq] at hq
    have : -(Quotient.out (QuotientAddGroup.mk (s := H) x) - x) =
        -Quotient.out (QuotientAddGroup.mk (s := H) x) + x := by abel
    exact H.neg_mem_iff.mp (this ▸ hq)
  have hy : Quotient.out (QuotientAddGroup.mk (s := H) y) - y ∈ H := by
    have hq : QuotientAddGroup.mk (s := H) (Quotient.out (QuotientAddGroup.mk (s := H) y)) =
        QuotientAddGroup.mk (s := H) y := Quotient.out_eq _
    rw [QuotientAddGroup.eq] at hq
    have : -(Quotient.out (QuotientAddGroup.mk (s := H) y) - y) =
        -Quotient.out (QuotientAddGroup.mk (s := H) y) + y := by abel
    exact H.neg_mem_iff.mp (this ▸ hq)
  let h0 : H := ⟨(Quotient.out (QuotientAddGroup.mk (s := H) x) - x) -
      (Quotient.out (QuotientAddGroup.mk (s := H) y) - y), H.sub_mem hx hy⟩
  have hmem : torusDist (Quotient.out (QuotientAddGroup.mk (s := H) x) -
      Quotient.out (QuotientAddGroup.mk (s := H) y)) h0.1 ∈
      (Finset.univ : Finset H).image
        (fun h => torusDist (Quotient.out (QuotientAddGroup.mk (s := H) x) -
          Quotient.out (QuotientAddGroup.mk (s := H) y)) h.1) :=
    Finset.mem_image.mpr ⟨h0, Finset.mem_univ _, rfl⟩
  have hmin := Finset.min'_le _ _ hmem
  have hdist_eq :
      torusDist (Quotient.out (QuotientAddGroup.mk (s := H) x) -
        Quotient.out (QuotientAddGroup.mk (s := H) y)) h0.1 = torusDist x y := by
    rw [← torusDist_sub_eq, ← torusDist_sub_eq x y]
    congr 1
    dsimp only [h0]
    abel
  exact hmin.trans (le_of_eq hdist_eq)

lemma exists_rep_torusDist_eq_torusQuotDist {k N : ℕ} [NeZero N]
    (H : AddSubgroup (Fin k → ZMod N))
    (z₁ z₂ : (Fin k → ZMod N) ⧸ H) (y : Fin k → ZMod N)
    (hy : QuotientAddGroup.mk y = z₂) :
    ∃ x : Fin k → ZMod N,
      QuotientAddGroup.mk x = z₁ ∧ torusDist x y = torusQuotDist H z₁ z₂ := by
  classical
  have hmin_mem : torusQuotDist H z₁ z₂ ∈
      (Finset.univ : Finset H).image
        (fun h => torusDist (Quotient.out z₁ - Quotient.out z₂) h.1) :=
    Finset.min'_mem _ _
  rcases Finset.mem_image.mp hmin_mem with ⟨h, _, hh⟩
  -- `Quotient.out z₂ - y ∈ H`.
  have hyH : Quotient.out z₂ - y ∈ H := by
    have hq : QuotientAddGroup.mk (s := H) (Quotient.out z₂) = QuotientAddGroup.mk (s := H) y := by
      rw [QuotientAddGroup.out_eq', hy]
    rw [QuotientAddGroup.eq] at hq
    have : -(Quotient.out z₂ - y) = -Quotient.out z₂ + y := by abel
    exact H.neg_mem_iff.mp (this ▸ hq)
  let x : Fin k → ZMod N := Quotient.out z₁ - h.1 - (Quotient.out z₂ - y)
  refine ⟨x, ?_, ?_⟩
  · have hq : QuotientAddGroup.mk (s := H) x = QuotientAddGroup.mk (s := H) (Quotient.out z₁) := by
      rw [QuotientAddGroup.eq]
      have : -x + Quotient.out z₁ = h.1 + (Quotient.out z₂ - y) := by dsimp [x]; abel
      rw [this]
      exact H.add_mem h.2 hyH
    rw [hq, QuotientAddGroup.out_eq']
  · rw [← hh, ← torusDist_sub_eq x y, ← torusDist_sub_eq (Quotient.out z₁ - Quotient.out z₂) h.1]
    congr 1
    dsimp [x]
    abel

lemma torusQuotDist_self {k N : ℕ} [NeZero N]
    (H : AddSubgroup (Fin k → ZMod N)) (z : (Fin k → ZMod N) ⧸ H) :
    torusQuotDist H z z = 0 := by
  have h := torusQuotDist_le_of_mk_eq H (x := Quotient.out z) (y := Quotient.out z)
  rw [QuotientAddGroup.out_eq', torusDist_self] at h
  exact Nat.eq_zero_of_le_zero h

lemma torusQuotDist_comm {k N : ℕ} [NeZero N]
    (H : AddSubgroup (Fin k → ZMod N)) (z₁ z₂ : (Fin k → ZMod N) ⧸ H) :
    torusQuotDist H z₁ z₂ = torusQuotDist H z₂ z₁ := by
  have hle : ∀ a b : (Fin k → ZMod N) ⧸ H, torusQuotDist H a b ≤ torusQuotDist H b a := by
    intro a b
    rcases exists_rep_torusDist_eq_torusQuotDist H b a (Quotient.out a)
        (QuotientAddGroup.out_eq' a) with
      ⟨x, hx, hdist⟩
    have h1 := torusQuotDist_le_of_mk_eq H (x := Quotient.out a) (y := x)
    rw [QuotientAddGroup.out_eq', hx, torusDist_comm, hdist] at h1
    exact h1
  exact le_antisymm (hle z₁ z₂) (hle z₂ z₁)

/-- Explicit constructive quotient section and product-coordinate cluster+fiber reading
on the finite torus `L = Fin k → ZMod (Q * L₀)` with annihilator subgroup `H ≤ L`. -/
structure TorusSectionReading (k L₀ Q : ℕ) (H : AddSubgroup (Fin k → ZMod (Q * L₀))) where
  /-- Maximal `L₀`-separated set of centers in the quotient `L ⧸ H`. -/
  centers : Finset ((Fin k → ZMod (Q * L₀)) ⧸ H)
  /-- Fixed representative lift `liftC c ∈ L` of each center `c ∈ centers`. -/
  liftC : ((Fin k → ZMod (Q * L₀)) ⧸ H) → (Fin k → ZMod (Q * L₀))
  hliftC_mk : ∀ c ∈ centers, QuotientAddGroup.mk (s := H) (liftC c) = c
  /-- Center assignment `assign : (L ⧸ H) → centers` choosing a center within `L₀`. -/
  assign : ((Fin k → ZMod (Q * L₀)) ⧸ H) → centers
  /-- Quotient section `σ : (L ⧸ H) → L` lifting each coset `z` within `L₀` of `liftC (assign z)`. -/
  σ : ((Fin k → ZMod (Q * L₀)) ⧸ H) → (Fin k → ZMod (Q * L₀))
  hσ_mk : ∀ z, QuotientAddGroup.mk (s := H) (σ z) = z
  hσ_close : ∀ z, torusDist (σ z) (liftC (assign z).1) ≤ L₀
  hcenters_sep : ∀ c₁ ∈ centers, ∀ c₂ ∈ centers, c₁ ≠ c₂ →
    ∀ x y : Fin k → ZMod (Q * L₀),
      QuotientAddGroup.mk (s := H) x = c₁ →
      QuotientAddGroup.mk (s := H) y = c₂ →
      L₀ < torusDist x y

/-- The explicit section+fiber reading `x ↦ (center(x + H), x - σ(x + H)) ∈ centers × H`
reading the quotient cell AND the entire fiber element `h ∈ H` (`v1` lines 2054--2057). -/
def TorusSectionReading.clustRead {k L₀ Q : ℕ}
    {H : AddSubgroup (Fin k → ZMod (Q * L₀))}
    (sec : TorusSectionReading k L₀ Q H)
    (x : Fin k → ZMod (Q * L₀)) : sec.centers × H :=
  (sec.assign (QuotientAddGroup.mk x),
    ⟨x - sec.σ (QuotientAddGroup.mk x), by
      have hq : QuotientAddGroup.mk (s := H) (sec.σ (QuotientAddGroup.mk x)) =
          QuotientAddGroup.mk (s := H) x := sec.hσ_mk _
      rw [QuotientAddGroup.eq] at hq
      have : -(sec.σ (QuotientAddGroup.mk x)) + x = x - sec.σ (QuotientAddGroup.mk x) := by abel
      rwa [← this]⟩)

/-- Constructively builds a `TorusSectionReading` for ANY finite torus `L = Fin k → ZMod (Q * L₀)`
(`L₀ > 0`, `Q > 0`) and ANY subgroup `H ≤ L` via maximal `L₀`-separated quotient centers. -/
noncomputable def constructTorusSectionReading
    {k L₀ Q : ℕ} (hL₀ : 0 < L₀) (hQ : 0 < Q)
    (H : AddSubgroup (Fin k → ZMod (Q * L₀))) :
    TorusSectionReading k L₀ Q H := by
  classical
  haveI : NeZero (Q * L₀) := ⟨(Nat.mul_pos hQ hL₀).ne'⟩
  have hmax := exists_maximal_separated_finset (torusQuotDist H)
    (torusQuotDist_self H) (torusQuotDist_comm H) L₀
  let centers := Classical.choose hmax
  have hcov : ∀ z, ∃ c ∈ centers, torusQuotDist H z c ≤ L₀ := (Classical.choose_spec hmax).1
  have hsep : ∀ c₁ ∈ centers, ∀ c₂ ∈ centers, c₁ ≠ c₂ → L₀ < torusQuotDist H c₁ c₂ :=
    (Classical.choose_spec hmax).2
  let liftC : ((Fin k → ZMod (Q * L₀)) ⧸ H) → (Fin k → ZMod (Q * L₀)) := fun c => Quotient.out c
  let assign : ((Fin k → ZMod (Q * L₀)) ⧸ H) → centers :=
    fun z => ⟨Classical.choose (hcov z), (Classical.choose_spec (hcov z)).1⟩
  have hassign_dist : ∀ z, torusQuotDist H z (assign z).1 ≤ L₀ :=
    fun z => (Classical.choose_spec (hcov z)).2
  have hrep : ∀ z, ∃ x : Fin k → ZMod (Q * L₀),
      QuotientAddGroup.mk (s := H) x = z ∧
      torusDist x (liftC (assign z).1) = torusQuotDist H z (assign z).1 :=
    fun z => exists_rep_torusDist_eq_torusQuotDist H z (assign z).1 (liftC (assign z).1)
      (Quotient.out_eq _)
  let σ : ((Fin k → ZMod (Q * L₀)) ⧸ H) → (Fin k → ZMod (Q * L₀)) :=
    fun z => Classical.choose (hrep z)
  exact {
    centers := centers
    liftC := liftC
    hliftC_mk := fun c _ => Quotient.out_eq c
    assign := assign
    σ := σ
    hσ_mk := fun z => (Classical.choose_spec (hrep z)).1
    hσ_close := fun z => by
      rw [(Classical.choose_spec (hrep z)).2]
      exact hassign_dist z
    hcenters_sep := fun c₁ hc₁ c₂ hc₂ hne x y hx hy => by
      have h1 := hsep c₁ hc₁ c₂ hc₂ hne
      have h2 := torusQuotDist_le_of_mk_eq H (x := x) (y := y)
      rw [hx, hy] at h2
      exact lt_of_lt_of_le h1 h2
  }

/-- **C97 Constructive Torus Quotient Separation Theorem (`v1` lines 2046--2061):**
For ANY finite torus `L = Fin k → ZMod (Q * L₀)` (`L₀ > 0`, `Q > 0`), ANY subgroup `H ≤ L`
satisfying the annihilator separation gap `∀ h ∈ H, h ≠ 0 → L₀ < torusDist h 0`, and ANY
`sec : TorusSectionReading k L₀ Q H` (in particular `constructTorusSectionReading hL₀ hQ H`):
1. Every cluster `(c, h)` meets at most `3 ^ k` boxes of side `L₀`;
2. Every box of side `L₀` meets at most `3 ^ k` clusters;
3. BOTH exact finite Shannon conditional entropies are bounded by `k * log 3 = log (3 ^ k)`:
   `0 ≤ condH (torusBoxIdx L₀ Q) sec.clustRead ≤ log (3 ^ k)` AND
   `0 ≤ condH sec.clustRead (torusBoxIdx L₀ Q) ≤ log (3 ^ k)`! -/
theorem torus_section_condH_le_log_three_pow
    {k L₀ Q : ℕ} (hL₀ : 0 < L₀) (hQ : 0 < Q)
    [NeZero Q] [NeZero (Q * L₀)]
    (H : AddSubgroup (Fin k → ZMod (Q * L₀)))
    (hH_sep : ∀ h ∈ H, h ≠ 0 → L₀ < torusDist h 0)
    (sec : TorusSectionReading k L₀ Q H)
    [Fintype (sec.centers × H)] [DecidableEq (sec.centers × H)] :
    (∀ b : sec.centers × H,
      ((readingFiber sec.clustRead b).image (torusBoxIdx L₀ Q)).card ≤ 3 ^ k) ∧
    (∀ a : Fin k → ZMod Q,
      ((readingFiber (torusBoxIdx L₀ Q) a).image sec.clustRead).card ≤ 3 ^ k) ∧
    (0 ≤ condH (torusBoxIdx L₀ Q) sec.clustRead ∧
      condH (torusBoxIdx L₀ Q) sec.clustRead ≤ Real.log ((3 ^ k : ℕ) : ℝ)) ∧
    (0 ≤ condH sec.clustRead (torusBoxIdx L₀ Q) ∧
      condH sec.clustRead (torusBoxIdx L₀ Q) ≤ Real.log ((3 ^ k : ℕ) : ℝ)) := by
  -- Label each cluster `(c, h)` by its lifted center plus `h` in the original torus `L`.
  let clustLabel : sec.centers × H → (Fin k → ZMod (Q * L₀)) :=
    fun p => sec.liftC p.1.1 + p.2.1
  let clustBox : sec.centers × H → (Fin k → ZMod Q) :=
    fun p => torusBoxIdx L₀ Q (clustLabel p)
  -- Step 1: Distinct clusters have `torusDist > L₀`, hence distinct box indices!
  have hinj : Function.Injective clustBox := by
    intro p₁ p₂ heq
    by_contra hne
    have hdist_gt : L₀ < torusDist (clustLabel p₁) (clustLabel p₂) := by
      by_cases hc : p₁.1 = p₂.1
      · have hh_ne : p₁.2.1 - p₂.2.1 ≠ 0 := by
          intro h0
          apply hne
          exact Prod.ext hc (Subtype.ext (sub_eq_zero.mp h0))
        have hmem : p₁.2.1 - p₂.2.1 ∈ H := H.sub_mem p₁.2.2 p₂.2.2
        have hsepH := hH_sep (p₁.2.1 - p₂.2.1) hmem hh_ne
        have hrew : torusDist (clustLabel p₁) (clustLabel p₂) = torusDist (p₁.2.1 - p₂.2.1) 0 := by
          dsimp only [clustLabel]
          rw [hc, ← torusDist_sub_eq]
          congr 1; abel
        rwa [hrew]
      · have hc_val : p₁.1.1 ≠ p₂.1.1 := fun h => hc (Subtype.ext h)
        have hmk1 : QuotientAddGroup.mk (s := H) (clustLabel p₁) = p₁.1.1 := by
          dsimp only [clustLabel]
          have hq : QuotientAddGroup.mk (s := H) (sec.liftC p₁.1.1 + p₁.2.1) =
              QuotientAddGroup.mk (s := H) (sec.liftC p₁.1.1) := by
            rw [QuotientAddGroup.eq]
            have : -(sec.liftC p₁.1.1 + p₁.2.1) + sec.liftC p₁.1.1 = -p₁.2.1 := by abel
            rw [this]
            exact H.neg_mem p₁.2.2
          rw [hq, sec.hliftC_mk p₁.1.1 p₁.1.2]
        have hmk2 : QuotientAddGroup.mk (s := H) (clustLabel p₂) = p₂.1.1 := by
          dsimp only [clustLabel]
          have hq : QuotientAddGroup.mk (s := H) (sec.liftC p₂.1.1 + p₂.2.1) =
              QuotientAddGroup.mk (s := H) (sec.liftC p₂.1.1) := by
            rw [QuotientAddGroup.eq]
            have : -(sec.liftC p₂.1.1 + p₂.2.1) + sec.liftC p₂.1.1 = -p₂.2.1 := by abel
            rw [this]
            exact H.neg_mem p₂.2.2
          rw [hq, sec.hliftC_mk p₂.1.1 p₂.1.2]
        exact sec.hcenters_sep p₁.1.1 p₁.1.2 p₂.1.1 p₂.1.2 hc_val
          (clustLabel p₁) (clustLabel p₂) hmk1 hmk2
    exact torusBoxIdx_ne_of_le_torusDist hL₀ hQ hdist_gt.le heq
  -- Step 2: Every point `x` lies within `L₀` of `clustLabel (sec.clustRead x)`,
  -- hence its box index differs by `∈ {-1, 0, 1}` in every coordinate!
  have hstep : ∀ (x : Fin k → ZMod (Q * L₀)) (i : Fin k),
      torusBoxIdx L₀ Q x i - clustBox (sec.clustRead x) i ∈ ({-1, 0, 1} : Finset (ZMod Q)) := by
    intro x i
    have hclose : torusDist x (clustLabel (sec.clustRead x)) ≤ L₀ := by
      have hrew : torusDist x (clustLabel (sec.clustRead x)) =
          torusDist (sec.σ (QuotientAddGroup.mk x))
            (sec.liftC (sec.assign (QuotientAddGroup.mk x)).1) := by
        rw [← torusDist_sub_eq, ← torusDist_sub_eq (sec.σ _)]
        congr 1
        dsimp only [clustLabel, TorusSectionReading.clustRead]
        abel
      rw [hrew]
      exact sec.hσ_close (QuotientAddGroup.mk x)
    exact torusBoxIdx_sub_mem_step_of_torusDist_le hL₀ hQ hclose i
  -- Step 3: Invoke `torus_two_way_overlap_and_condH_le_three_pow`!
  exact torus_two_way_overlap_and_condH_le_three_pow
    (torusBoxIdx L₀ Q) sec.clustRead clustBox hinj hstep

end ConstructiveQuotientSection

section PrescribedTorusToHot

theorem quotient_hot_of_prescribed_torus
    {W : WireOrderSystem} {AUmodΔ : W.Obj} {J_mod_Δ : W.State AUmodΔ} {d : ℕ}
    {L₀ Q : ℕ → ℕ} {hL₀ : ∀ m, 0 < L₀ m} {hQ : ∀ m, 0 < Q m}
    {H : ∀ m, AddSubgroup (Fin (2 * d) → ZMod (Q m * L₀ m))}
    {rScale : ℕ → ℝ}
    (td : PrescribedTorusSeparationData W AUmodΔ J_mod_Δ d L₀ Q hL₀ hQ H rScale) :
    J_mod_Δ = W.hot AUmodΔ := by
  set K : ℝ := td.C_conv * (td.C_read * (2 * Real.sqrt (Real.log ((3 ^ (2 * d) : ℕ) : ℝ))))
  have hK_nonneg : 0 ≤ K := by
    apply mul_nonneg td.hC_conv
    apply mul_nonneg td.hC_read_pos.le
    positivity
  rcases td.hH_sep_eventually with ⟨m₁, hm₁⟩
  rcases td.hrScale_pos_eventually with ⟨m₂, hm₂⟩
  -- Step 1: Derive `|markerSize_m m - log |H m| / r_m| ≤ eps_box m + K / √(r_m)` for all `m ≥ max m₁ m₂`.
  have hscale_bound : ∀ m : ℕ, max m₁ m₂ ≤ m →
      |td.markerSize_m m - Real.log ((@Fintype.card (H m) (by
        have : NeZero (Q m * L₀ m) := ⟨(Nat.mul_pos (hQ m) (hL₀ m)).ne'⟩
        classical exact inferInstance) : ℝ)) / rScale m| ≤
        td.eps_box m + K / Real.sqrt (rScale m) := by
    intro m hm
    classical
    have hm1 : m₁ ≤ m := le_trans (le_max_left _ _) hm
    have hm2 : m₂ ≤ m := le_trans (le_max_right _ _) hm
    have : NeZero (Q m) := ⟨(hQ m).ne'⟩
    have : NeZero (Q m * L₀ m) := ⟨(Nat.mul_pos (hQ m) (hL₀ m)).ne'⟩
    let sec := constructTorusSectionReading (hL₀ m) (hQ m) (H m)
    have hcond := torus_section_condH_le_log_three_pow (hL₀ m) (hQ m)
      (H m) (hm₁ m hm1) sec
    rcases td.hRuleA_grading_contraction m sec.σ sec.hσ_mk
        (torusBoxIdx (k := 2 * d) (L₀ m) (Q m)) sec.clustRead with
      ⟨inp₁, inp₂, d₁₂, ht₁, ht₂, hLP₁, hLP₂, hLQ₁, hLQ₂, htri, hgradA⟩
    have hgradB :
        td.gradedSize m sec.σ sec.clustRead =
          Real.log ((@Fintype.card (H m) (by
            have : NeZero (Q m * L₀ m) := ⟨(Nat.mul_pos (hQ m) (hL₀ m)).ne'⟩
            classical exact inferInstance) : ℝ)) / rScale m :=
      td.hRuleB_split_product m sec.σ sec.hσ_mk sec.assign
    have hgradC := td.hRuleC_marker_box m sec.σ sec.hσ_mk
    have hdiff₁ : inp₁.L_P - inp₁.L_Q =
        condH (torusBoxIdx (L₀ m) (Q m)) sec.clustRead := by
      rw [hLP₁, hLQ₁]; rfl
    have hdiff₂ : inp₂.L_P - inp₂.L_Q =
        condH sec.clustRead (torusBoxIdx (L₀ m) (Q m)) := by
      rw [hLP₂, hLQ₂, shannonH_prod_comm (torusBoxIdx (L₀ m) (Q m)) sec.clustRead]; rfl
    have hdist_le :
        d₁₂ ≤ (td.C_read / Real.sqrt (rScale m)) *
          (Real.sqrt (condH (torusBoxIdx (L₀ m) (Q m)) sec.clustRead) +
           Real.sqrt (condH sec.clustRead (torusBoxIdx (L₀ m) (Q m)))) := by
      have hmr := Proofs.lem_4_1_mixed_refine_proof.2 inp₁ inp₂ d₁₂
        (by rw [ht₁, ht₂]) (by rw [hLP₁, hLP₂])
        (by rw [hdiff₁]; exact hcond.2.2.1.1)
        (by rw [hdiff₂]; exact hcond.2.2.2.1) htri
      rwa [ht₁, hdiff₁, hdiff₂] at hmr
    have hsqrt1 :
        Real.sqrt (condH (torusBoxIdx (L₀ m) (Q m)) sec.clustRead) ≤
          Real.sqrt (Real.log ((3 ^ (2 * d) : ℕ) : ℝ)) :=
      Real.sqrt_le_sqrt hcond.2.2.1.2
    have hsqrt2 :
        Real.sqrt (condH sec.clustRead (torusBoxIdx (L₀ m) (Q m))) ≤
          Real.sqrt (Real.log ((3 ^ (2 * d) : ℕ) : ℝ)) :=
      Real.sqrt_le_sqrt hcond.2.2.2.2
    have hsum_sqrt :
        Real.sqrt (condH (torusBoxIdx (L₀ m) (Q m)) sec.clustRead) +
          Real.sqrt (condH sec.clustRead (torusBoxIdx (L₀ m) (Q m))) ≤
        2 * Real.sqrt (Real.log ((3 ^ (2 * d) : ℕ) : ℝ)) := by linarith
    have hden_pos : 0 < Real.sqrt (rScale m) := Real.sqrt_pos.mpr (hm₂ m hm2)
    have hd_BR_K : td.C_conv * d₁₂ ≤ K / Real.sqrt (rScale m) := by
      calc td.C_conv * d₁₂
          ≤ td.C_conv * ((td.C_read / Real.sqrt (rScale m)) *
              (Real.sqrt (condH (torusBoxIdx (L₀ m) (Q m)) sec.clustRead) +
               Real.sqrt (condH sec.clustRead (torusBoxIdx (L₀ m) (Q m))))) :=
            mul_le_mul_of_nonneg_left hdist_le td.hC_conv
        _ = (td.C_conv * (td.C_read *
              (Real.sqrt (condH (torusBoxIdx (L₀ m) (Q m)) sec.clustRead) +
               Real.sqrt (condH sec.clustRead (torusBoxIdx (L₀ m) (Q m)))))) /
              Real.sqrt (rScale m) := by ring
        _ ≤ K / Real.sqrt (rScale m) := by
            refine div_le_div_of_nonneg_right ?_ hden_pos.le
            exact mul_le_mul_of_nonneg_left
              (mul_le_mul_of_nonneg_left hsum_sqrt td.hC_read_pos.le) td.hC_conv
    have htri_size :
        |td.markerSize_m m - td.gradedSize m sec.σ sec.clustRead| ≤
          |td.markerSize_m m - td.gradedSize m sec.σ (torusBoxIdx (k := 2 * d) (L₀ m) (Q m))| +
          |td.gradedSize m sec.σ (torusBoxIdx (k := 2 * d) (L₀ m) (Q m)) -
            td.gradedSize m sec.σ sec.clustRead| := by
      simpa using abs_sub_le (td.markerSize_m m)
        (td.gradedSize m sec.σ (torusBoxIdx (k := 2 * d) (L₀ m) (Q m)))
        (td.gradedSize m sec.σ sec.clustRead)
    rw [← hgradB]
    linarith
  have hK_tendsto : Filter.Tendsto (fun m => K / Real.sqrt (rScale m)) Filter.atTop (nhds 0) := by
    rw [Metric.tendsto_atTop]
    intro ε hε
    set R0 : ℝ := (K / ε + 1) ^ 2
    rcases td.hrScale_tendsto R0 with ⟨m₀, hm₀⟩
    refine ⟨m₀, fun m hm => ?_⟩
    have hr_ge : R0 ≤ rScale m := hm₀ m hm
    have hbase_pos : 0 < K / ε + 1 := by positivity
    have hsqrt_ge : K / ε + 1 ≤ Real.sqrt (rScale m) := by
      have := Real.sqrt_le_sqrt hr_ge
      rwa [Real.sqrt_sq hbase_pos.le] at this
    have hsqrt_pos : 0 < Real.sqrt (rScale m) := lt_of_lt_of_le hbase_pos hsqrt_ge
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (div_nonneg hK_nonneg hsqrt_pos.le),
        div_lt_iff₀ hsqrt_pos]
    have hmul : K / ε * ε = K := div_mul_cancel₀ K hε.ne'
    have : (K / ε + 1) * ε ≤ Real.sqrt (rScale m) * ε :=
      mul_le_mul_of_nonneg_right hsqrt_ge hε.le
    linarith
  have hlhs_tendsto :
      Filter.Tendsto
        (fun m => |td.markerSize_m m - Real.log ((@Fintype.card (H m) (by
          have : NeZero (Q m * L₀ m) := ⟨(Nat.mul_pos (hQ m) (hL₀ m)).ne'⟩
          classical exact inferInstance) : ℝ)) / rScale m|)
        Filter.atTop (nhds |W.size J_mod_Δ - W.logCard AUmodΔ|) :=
    (td.hmarkerSize_tendsto.sub td.hH_logCard_tendsto).abs
  have hrhs_tendsto :
      Filter.Tendsto (fun m => td.eps_box m + K / Real.sqrt (rScale m)) Filter.atTop (nhds 0) := by
    simpa using td.heps_box_tendsto.add hK_tendsto
  have habs_le : |W.size J_mod_Δ - W.logCard AUmodΔ| ≤ 0 :=
    le_of_tendsto_of_tendsto hlhs_tendsto hrhs_tendsto
      (Filter.eventually_atTop.mpr ⟨max m₁ m₂, hscale_bound⟩)
  have hsize_eq : W.size J_mod_Δ = W.logCard AUmodΔ :=
    sub_eq_zero.mp (abs_nonpos_iff.mp habs_le)
  exact W.eq_of_le_of_size_eq (W.le_hot J_mod_Δ) (hsize_eq.trans (W.size_hot AUmodΔ).symm)

end PrescribedTorusToHot

end IntegralMTBrauer
