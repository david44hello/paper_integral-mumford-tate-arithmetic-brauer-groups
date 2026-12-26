-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import IntegralMTBrauer.Defs.C97Interfaces
public import IntegralMTBrauer.C97.C97_AdaptedCoordsAndGap
public import Mathlib.Data.ZMod.Basic
public import Mathlib.LinearAlgebra.Dimension.Finrank

import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.Set.Finite.Basic
import Mathlib.Tactic

namespace IntegralMTBrauer

@[expose] public section

/-! ### Section 5.1 Constant-Rank Odd-`D` Small-Container Descent (`v1` lines 1928–1955)

Constructively proves the existence of a minimal small container for ANY unbounded failing
sequence `(ℓSeq, ΔSeq)` in Lemma 5.1 — eliminating the container-existence assumption from
`StableKernelInputFromTorusSeparation`:
1. **Constant residual rank subsequence (pigeonhole on `Fin (n + 1)`):**
   Passes first to an unbounded subsequence `sub₀` with `3 ≤ ℓSeq (sub₀ m)` on which
   `Module.finrank (ZMod (ℓSeq (sub₀ m))) (ΔSeq (sub₀ m)) = r_const` is constant (so every
   further subsequence preserves constant residual rank and `H_ann` has a genuine ordinary
   limiting log-cardinality rate).
2. **Dimension minimization with odd `D`-scaled dual rows (`C B = D I`):**
   Minimizes `d ≤ n` over unbounded subsequences carrying integer columns `bSeq`, integer dual
   rows `colVecZ`, and odd `D_adapt` (`Nat.Coprime (D_adapt m) 2`, `¬ (ℓ ∣ D_adapt m)`) with
   `C B = D I`, subpower entries, and `Δ ≤ span(B mod ℓ)`. Initiated at `d = n` via `I_n, I_n, 1`;
   proves `1 ≤ d` from `hfail`.
3. **Adapted short-row exclusion via odd-pivot descent (`B'_j = a_p B_j - a_j B_p`, `C'_j = C_j`,
   `D' = a_p D`):**
   If no exponent gap `1 / (k + 2)` holds on any tail, extracts subpower annihilating rows `a`,
   divides out the common power of `2` to get a positive odd pivot `0 < a_p < ℓ`, and constructs
   a `(d - 1)`-container contradicting minimality of `d`.
4. **Consequences (`v1` lines 1945–1955):**
   - `∀ m, ∃ h_wit : Fin d, bSeq m h_wit ∉ saturatedLattice (rowSpaceAnnihilator rowSpace)`;
   - `∀ m, ∀ j : Fin d, lam (bSeq m j) = 0` on the final tail (exact integral kernel inclusion). -/

private lemma natAbs_cast_real (z : ℤ) : (z.natAbs : ℝ) = |(z : ℝ)| := by
  cases z with
  | ofNat k => simp
  | negSucc k =>
    simp [Int.negSucc_eq]

/-- Extract a strictly increasing sequence `f : ℕ → ℕ` inside an unbounded set `S : Set ℕ`. -/
private lemma exists_strictMono_mem_of_unbounded {S : Set ℕ}
    (hunb : ∀ N : ℕ, ∃ k : ℕ, N ≤ k ∧ k ∈ S) :
    ∃ f : ℕ → ℕ, StrictMono f ∧ ∀ m : ℕ, f m ∈ S := by
  classical
  let next : ℕ → ℕ := fun N => Classical.choose (hunb N)
  have hnext_ge : ∀ N, N ≤ next N := fun N => (Classical.choose_spec (hunb N)).1
  have hnext_mem : ∀ N, next N ∈ S := fun N => (Classical.choose_spec (hunb N)).2
  let f : ℕ → ℕ := Nat.rec (next 0) (fun _ prev => next (prev + 1))
  have hf_step : ∀ m, f m < f (m + 1) := fun m =>
    Nat.lt_of_lt_of_le (Nat.lt_succ_self (f m)) (hnext_ge (f m + 1))
  have hf_mem : ∀ m, f m ∈ S := fun m => by
    cases m with
    | zero => exact hnext_mem 0
    | succ k => exact hnext_mem (f k + 1)
  exact ⟨f, strictMono_nat_of_lt_succ hf_step, hf_mem⟩

/-- Step 0: Pass to a strictly increasing subsequence on which `3 ≤ ℓSeq (sub₀ m)` AND the
residual dimension `Module.finrank (ZMod (ℓSeq (sub₀ m))) (ΔSeq (sub₀ m))` is constant. -/
theorem exists_const_rank_subseq
    {n : ℕ} (ℓSeq : ℕ → ℕ)
    (ΔSeq : ∀ m, Submodule (ZMod (ℓSeq m)) (Fin n → ZMod (ℓSeq m)))
    (hprime : ∀ m, Nat.Prime (ℓSeq m))
    (hgrow : ∀ M : ℕ, ∃ m₀ : ℕ, ∀ m, m₀ ≤ m → M ≤ ℓSeq m) :
    ∃ (r_const : ℕ) (sub₀ : ℕ → ℕ),
      r_const ≤ n ∧
      StrictMono sub₀ ∧
      (∀ m, 3 ≤ ℓSeq (sub₀ m)) ∧
      (∀ M : ℕ, ∃ m₀ : ℕ, ∀ m, m₀ ≤ m → M ≤ ℓSeq (sub₀ m)) ∧
      (∀ m,
        let _ : Fact (Nat.Prime (ℓSeq (sub₀ m))) := ⟨hprime (sub₀ m)⟩
        Module.finrank (ZMod (ℓSeq (sub₀ m))) (ΔSeq (sub₀ m)) = r_const) := by
  classical
  obtain ⟨m₃, hm₃⟩ := hgrow 3
  let rk : ℕ → Fin (n + 1) := fun k =>
    let _ : Fact (Nat.Prime (ℓSeq (k + m₃))) := ⟨hprime (k + m₃)⟩
    have hle : Module.finrank (ZMod (ℓSeq (k + m₃))) (ΔSeq (k + m₃)) ≤ n := by
      have h1 := Submodule.finrank_le (ΔSeq (k + m₃))
      rwa [Module.finrank_fin_fun] at h1
    ⟨Module.finrank (ZMod (ℓSeq (k + m₃))) (ΔSeq (k + m₃)), Nat.lt_succ_of_le hle⟩
  obtain ⟨r₀, hr₀_inf⟩ := Finite.exists_infinite_fiber rk
  have hunb : ∀ N : ℕ, ∃ k : ℕ, N ≤ k ∧ rk k = r₀ := by
    intro N
    obtain ⟨k, hk_mem, hk_gt⟩ := (Set.infinite_coe_iff.mp hr₀_inf).exists_gt N
    exact ⟨k, le_of_lt hk_gt, hk_mem⟩
  obtain ⟨f, hf_mono, hf_mem⟩ := exists_strictMono_mem_of_unbounded hunb
  let sub₀ : ℕ → ℕ := fun m => f m + m₃
  have hsub₀_mono : StrictMono sub₀ := fun a b hab => Nat.add_lt_add_right (hf_mono hab) m₃
  refine ⟨r₀.val, sub₀, Nat.le_of_lt_succ r₀.isLt, hsub₀_mono, ?_, ?_, ?_⟩
  · intro m; exact hm₃ (f m + m₃) (Nat.le_add_left m₃ (f m))
  · intro M
    obtain ⟨m_M, hm_M⟩ := hgrow M
    refine ⟨m_M, fun m hm => ?_⟩
    have hfm : m ≤ f m := hf_mono.id_le m
    exact hm_M (f m + m₃) (by omega)
  · intro m
    have h := congrArg Fin.val (hf_mem m)
    exact h

/-- Small-container predicate of dimension `d` over an unbounded sequence of odd primes `ℓ'`
and subspaces `Δ'`, using odd `D`-scaled dual rows (`C B = D I`, `Nat.Coprime D 2`, `¬ (ℓ' ∣ D)`). -/
def HasOddSmallContainer {n : ℕ}
    (ℓ' : ℕ → ℕ) (Δ' : ∀ m, Submodule (ZMod (ℓ' m)) (Fin n → ZMod (ℓ' m))) (d : ℕ) : Prop :=
  ∃ (sub : ℕ → ℕ) (D_adapt : ℕ → ℕ) (bSeq colVecZ : ℕ → Fin d → (Fin n → ℤ)),
    (∀ M : ℕ, ∃ m₀ : ℕ, ∀ m, m₀ ≤ m → M ≤ ℓ' (sub m)) ∧
    (∀ m, Nat.Coprime (D_adapt m) 2) ∧
    (∀ m, ¬ (ℓ' (sub m) ∣ D_adapt m)) ∧
    (∀ m (k j : Fin d),
      Finset.univ.sum (fun i : Fin n => colVecZ m k i * bSeq m j i) =
        if k = j then (D_adapt m : ℤ) else 0) ∧
    (∀ δ : ℝ, 0 < δ → ∃ m_b : ℕ, ∀ m, m_b ≤ m →
      ∀ j : Fin d, ∀ i : Fin n, ((bSeq m j i).natAbs : ℝ) ≤ (ℓ' (sub m) : ℝ) ^ δ) ∧
    (∀ δ : ℝ, 0 < δ → ∃ m_r : ℕ, ∀ m, m_r ≤ m →
      ∀ k : Fin d, ∀ i : Fin n, ((colVecZ m k i).natAbs : ℝ) ≤ (ℓ' (sub m) : ℝ) ^ δ) ∧
    (∀ m, Δ' (sub m) ≤ Submodule.span (ZMod (ℓ' (sub m)))
      (Set.range (fun j : Fin d => fun i : Fin n => (bSeq m j i : ZMod (ℓ' (sub m))))))

/-- Step 1: The ambient identity columns and rows give an odd small container of dimension `n`. -/
private lemma hasOddSmallContainer_ambient {n : ℕ}
    (ℓ' : ℕ → ℕ) (Δ' : ∀ m, Submodule (ZMod (ℓ' m)) (Fin n → ZMod (ℓ' m)))
    (hprime' : ∀ m, Nat.Prime (ℓ' m))
    (hgrow' : ∀ M : ℕ, ∃ m₀ : ℕ, ∀ m, m₀ ≤ m → M ≤ ℓ' m) :
    HasOddSmallContainer ℓ' Δ' n := by
  let I : Fin n → (Fin n → ℤ) := fun j i => if j = i then 1 else 0
  refine ⟨fun m => m, fun _ => 1, fun _ => I, fun _ => I, hgrow', fun _ => by simp,
    fun m => (hprime' m).not_dvd_one, ?_, ?_, ?_, ?_⟩
  · intro m k j
    rw [Finset.sum_eq_single k]
    · by_cases hkj : k = j <;> simp [I, hkj, eq_comm]
    · intro i _ hik; simp [I, Ne.symm hik]
    · intro hk; exact (hk (Finset.mem_univ k)).elim
  · intro δ hδ
    refine ⟨0, fun m _ j i => ?_⟩
    have hℓ1 : (1 : ℝ) ≤ (ℓ' m : ℝ) := by exact_mod_cast (hprime' m).one_lt.le
    have hpow1 : (1 : ℝ) ≤ (ℓ' m : ℝ) ^ δ := Real.one_le_rpow hℓ1 hδ.le
    by_cases hji : j = i
    · simp [I, hji, hpow1]
    · simp only [I, hji, ↓reduceIte, Int.natAbs_zero, Nat.cast_zero]
      linarith
  · intro δ hδ
    refine ⟨0, fun m _ k i => ?_⟩
    have hℓ1 : (1 : ℝ) ≤ (ℓ' m : ℝ) := by exact_mod_cast (hprime' m).one_lt.le
    have hpow1 : (1 : ℝ) ≤ (ℓ' m : ℝ) ^ δ := Real.one_le_rpow hℓ1 hδ.le
    by_cases hki : k = i
    · simp [I, hki, hpow1]
    · simp only [I, hki, ↓reduceIte, Int.natAbs_zero, Nat.cast_zero]
      linarith
  · intro m w _
    have hdecomp : w = Finset.univ.sum fun j : Fin n =>
        w j • (fun i : Fin n => (I j i : ZMod (ℓ' m))) := by
      ext i
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
      rw [Finset.sum_eq_single i]
      · simp [I]
      · intro j _ hji; simp [I, hji]
      · intro hi; exact (hi (Finset.mem_univ i)).elim
    rw [hdecomp]
    exact Submodule.sum_mem _ fun j _ =>
      Submodule.smul_mem _ (w j) (Submodule.subset_span ⟨j, rfl⟩)

/-- Helper: divide a nonzero integer vector `a : Fin d → ℤ` by the largest power of `2` dividing
all coordinates, and flip the overall sign so the odd pivot coordinate `p` is positive. -/
private lemma divide_out_two_power_odd_pivot {d : ℕ} (a : Fin d → ℤ)
    (hne : ∃ j₀ : Fin d, a j₀ ≠ 0) :
    ∃ (v : ℕ) (p : Fin d) (s : ℤ) (aPos : Fin d → ℤ),
      (s = 1 ∨ s = -1) ∧
      (∀ j : Fin d, s * a j = ((2 ^ v : ℕ) : ℤ) * aPos j) ∧
      (∀ j : Fin d, (aPos j).natAbs ≤ (a j).natAbs) ∧
      0 < aPos p ∧
      Nat.Coprime (aPos p).natAbs 2 := by
  classical
  obtain ⟨j₀, hj₀⟩ := hne
  have hex_v : ∃ v : ℕ, ∃ j : Fin d, ¬ (2 ^ (v + 1) ∣ (a j).natAbs) := by
    refine ⟨(a j₀).natAbs, j₀, fun hdvd => ?_⟩
    have hle : 2 ^ ((a j₀).natAbs + 1) ≤ (a j₀).natAbs :=
      Nat.le_of_dvd (Int.natAbs_pos.mpr hj₀) hdvd
    have hlt : (a j₀).natAbs < 2 ^ (a j₀).natAbs := Nat.lt_two_pow_self
    have hmono : 2 ^ (a j₀).natAbs ≤ 2 ^ ((a j₀).natAbs + 1) :=
      Nat.pow_le_pow_right (by norm_num) (Nat.le_succ _)
    omega
  let v : ℕ := Nat.find hex_v
  obtain ⟨p, hp_ndvd⟩ := Nat.find_spec hex_v
  have hv_dvd_nat : ∀ j : Fin d, 2 ^ v ∣ (a j).natAbs := by
    cases hv : v with
    | zero => intro _; simp
    | succ k =>
      have hmin := Nat.find_min hex_v (by omega : k < v)
      push Not at hmin
      exact hmin
  have hv_dvd_int : ∀ j : Fin d, ((2 ^ v : ℕ) : ℤ) ∣ a j := fun j =>
    Int.natCast_dvd.mpr (hv_dvd_nat j)
  let aDiv : Fin d → ℤ := fun j => a j / ((2 ^ v : ℕ) : ℤ)
  have haDiv_eq : ∀ j : Fin d, ((2 ^ v : ℕ) : ℤ) * aDiv j = a j := fun j =>
    Int.mul_ediv_cancel' (hv_dvd_int j)
  have haDiv_le : ∀ j : Fin d, (aDiv j).natAbs ≤ (a j).natAbs := by
    intro j
    have h1 := congrArg Int.natAbs (haDiv_eq j)
    rw [Int.natAbs_mul, Int.natAbs_natCast] at h1
    have h2pos : 1 ≤ 2 ^ v := Nat.one_le_pow v 2 (by norm_num)
    calc (aDiv j).natAbs = 1 * (aDiv j).natAbs := (one_mul _).symm
      _ ≤ 2 ^ v * (aDiv j).natAbs := Nat.mul_le_mul_right _ h2pos
      _ = (a j).natAbs := h1
  have hp_odd : ¬ (2 ∣ (aDiv p).natAbs) := by
    intro h2
    apply hp_ndvd
    have h1 := congrArg Int.natAbs (haDiv_eq p)
    rw [Int.natAbs_mul, Int.natAbs_natCast] at h1
    rw [← h1, pow_succ]
    exact Nat.mul_dvd_mul_left (2 ^ v) h2
  have hp_ne : aDiv p ≠ 0 := fun h0 => hp_odd (by simp [h0])
  let s : ℤ := if 0 < aDiv p then 1 else -1
  let aPos : Fin d → ℤ := fun j => s * aDiv j
  refine ⟨v, p, s, aPos, ?_, ?_, ?_, ?_, ?_⟩
  · dsimp [s]; split_ifs <;> simp
  · intro j
    dsimp [aPos]
    rw [← haDiv_eq j]
    push_cast; ring
  · intro j
    have hsabs : s.natAbs = 1 := by dsimp [s]; split_ifs <;> simp
    dsimp [aPos]
    rw [Int.natAbs_mul, hsabs, one_mul]
    exact haDiv_le j
  · dsimp [aPos, s]
    split_ifs with hpos
    · simpa using hpos
    · omega
  · have hsabs : s.natAbs = 1 := by dsimp [s]; split_ifs <;> simp
    have hpos_abs : (aPos p).natAbs = (aDiv p).natAbs := by
      dsimp [aPos]; rw [Int.natAbs_mul, hsabs, one_mul]
    rw [hpos_abs, Nat.coprime_comm]
    exact Nat.Prime.coprime_iff_not_dvd Nat.prime_two |>.mpr hp_odd

/-- Explicit coordinate-skipping injection `Fin d' → Fin (d' + 1)` omitting pivot `p`. -/
private def skipPivot {d' : ℕ} (p : Fin (d' + 1)) (j : Fin d') : Fin (d' + 1) :=
  if h : j.val < p.val then ⟨j.val, by omega⟩ else ⟨j.val + 1, by omega⟩

private lemma skipPivot_ne {d' : ℕ} (p : Fin (d' + 1)) (j : Fin d') :
    skipPivot p j ≠ p := by
  intro heq
  have hv := congrArg Fin.val heq
  dsimp [skipPivot] at hv
  split_ifs at hv <;> simp only at hv <;> omega

private lemma skipPivot_injective {d' : ℕ} (p : Fin (d' + 1)) :
    Function.Injective (skipPivot p) := by
  intro j₁ j₂ heq
  have hv := congrArg Fin.val heq
  dsimp [skipPivot] at hv
  apply Fin.ext
  split_ifs at hv <;> simp only at hv <;> omega

private lemma sum_univ_eq_pivot_add_skip {d' : ℕ} {M : Type*} [AddCommMonoid M]
    (p : Fin (d' + 1)) (f : Fin (d' + 1) → M) :
    Finset.univ.sum f = f p + Finset.univ.sum (fun j : Fin d' => f (skipPivot p j)) := by
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ p)]
  congr 1
  symm
  refine Finset.sum_bij (fun j _ => skipPivot p j)
    (fun j _ => Finset.mem_erase.mpr ⟨skipPivot_ne p j, Finset.mem_univ _⟩)
    (fun j₁ _ j₂ _ h => skipPivot_injective p h)
    (fun r hr => ?_)
    (fun _ _ => rfl)
  have hr_ne : r ≠ p := (Finset.mem_erase.mp hr).1
  have hr_vne : r.val ≠ p.val := fun h => hr_ne (Fin.ext h)
  by_cases hlt : r.val < p.val
  · refine ⟨⟨r.val, by omega⟩, Finset.mem_univ _, ?_⟩
    apply Fin.ext; simp [skipPivot, hlt]
  · refine ⟨⟨r.val - 1, by omega⟩, Finset.mem_univ _, ?_⟩
    apply Fin.ext
    have hnot : ¬ (r.val - 1 < p.val) := by omega
    simp [skipPivot, hnot]
    omega

/-- **Main Constant-Rank Odd-`D` Small-Container Descent Theorem (`v1` lines 1928–1955):**
Given ANY unbounded failing sequence `(ℓSeq, ΔSeq)` killed by `lam` and not contained in
`saturatedReduction (rowSpaceAnnihilator rowSpace)`:
CONSTRUCTIVELY PROVES the existence of:
- a constant residual rank `r_const ≤ n`,
- a minimal container dimension `1 ≤ d ≤ n`,
- explicit positive exponents `0 < ε_gap < η_gap < 1` (with `ε_gap = η_gap / 2`),
- an unbounded subsequence `sub : ℕ → ℕ` with `3 ≤ ℓSeq (sub m)` and CONSTANT residual rank
  `Module.finrank (ZMod (ℓSeq (sub m))) (ΔSeq (sub m)) = r_const`,
- odd `D`-scaled dual adapted coordinates `(D_adapt, bSeq, colVecZ)` (`Nat.Coprime (D_adapt m) 2`,
  `¬ (ℓSeq (sub m) ∣ D_adapt m)`, `C B = D I`, subpower entries, `ΔSeq (sub m) ≤ span(B mod ℓ)`),
- adapted short-row exclusion at `η_gap`,
- an outside witness `h_witSeq m` with `bSeq m (h_witSeq m) ∉ saturatedLattice (rowSpaceAnnihilator rowSpace)`,
- AND exact integral kernel inclusion `∀ m j, lam (bSeq m j) = 0`! -/
theorem exists_minimal_const_rank_small_container
    {n : ℕ}
    (lam : (Fin n → ℤ) →ₗ[ℤ] ℤ)
    (rowSpace : Submodule ℚ ((Fin n → ℚ) →ₗ[ℚ] ℚ))
    (ℓSeq : ℕ → ℕ)
    (ΔSeq : ∀ m, Submodule (ZMod (ℓSeq m)) (Fin n → ZMod (ℓSeq m)))
    (hprime : ∀ m, Nat.Prime (ℓSeq m))
    (hgrow : ∀ M : ℕ, ∃ m₀ : ℕ, ∀ m, m₀ ≤ m → M ≤ ℓSeq m)
    (hlam : ∀ m, ∀ w ∈ ΔSeq m, evalLinearMod (ℓSeq m) lam w = 0)
    (hfail : ∀ m, ¬ (∀ w ∈ ΔSeq m,
      w ∈ saturatedReduction (rowSpaceAnnihilator rowSpace) (ℓSeq m))) :
    ∃ (r_const d : ℕ) (ε_gap η_gap : ℝ) (sub : ℕ → ℕ)
      (D_adapt : ℕ → ℕ) (bSeq colVecZ : ℕ → Fin d → (Fin n → ℤ))
      (h_witSeq : ℕ → Fin d),
      r_const ≤ n ∧ 1 ≤ d ∧ d ≤ n ∧ 0 < ε_gap ∧ ε_gap < 1 ∧ ε_gap < η_gap ∧ η_gap < 1 ∧
      (∀ m, 3 ≤ ℓSeq (sub m)) ∧
      (∀ M : ℕ, ∃ r₀ : ℕ, ∀ r : ℕ, r₀ ≤ r → M ≤ ℓSeq (sub r)) ∧
      (∀ m,
        let _ : Fact (Nat.Prime (ℓSeq (sub m))) := ⟨hprime (sub m)⟩
        Module.finrank (ZMod (ℓSeq (sub m))) (ΔSeq (sub m)) = r_const) ∧
      (∀ m, Nat.Coprime (D_adapt m) 2) ∧
      (∀ m, ¬ (ℓSeq (sub m) ∣ D_adapt m)) ∧
      (∀ m (k j : Fin d),
        Finset.univ.sum (fun i : Fin n => colVecZ m k i * bSeq m j i) =
          if k = j then (D_adapt m : ℤ) else 0) ∧
      (∀ δ : ℝ, 0 < δ → ∃ m_b : ℕ, ∀ m, m_b ≤ m →
        ∀ j : Fin d, ∀ i : Fin n, ((bSeq m j i).natAbs : ℝ) ≤ (ℓSeq (sub m) : ℝ) ^ δ) ∧
      (∀ δ : ℝ, 0 < δ → ∃ m_r : ℕ, ∀ m, m_r ≤ m →
        ∀ k : Fin d, ∀ i : Fin n, ((colVecZ m k i).natAbs : ℝ) ≤ (ℓSeq (sub m) : ℝ) ^ δ) ∧
      (∀ m, ΔSeq (sub m) ≤ Submodule.span (ZMod (ℓSeq (sub m)))
        (Set.range (fun j : Fin d => fun i : Fin n => (bSeq m j i : ZMod (ℓSeq (sub m)))))) ∧
      (∀ m (a : Fin d → ℤ),
        (∀ j : Fin d, ((a j).natAbs : ℝ) < (ℓSeq (sub m) : ℝ) ^ η_gap) →
        (∀ w ∈ ΔSeq (sub m),
          Finset.univ.sum (fun j : Fin d =>
            (a j : ZMod (ℓSeq (sub m))) *
              (((D_adapt m : ZMod (ℓSeq (sub m)))⁻¹) *
                Finset.univ.sum (fun i : Fin n =>
                  (colVecZ m j i : ZMod (ℓSeq (sub m))) * w i))) = 0) →
        ∀ j : Fin d, (a j : ZMod (ℓSeq (sub m))) = 0) ∧
      (∀ m, bSeq m (h_witSeq m) ∉ saturatedLattice (rowSpaceAnnihilator rowSpace)) ∧
      (∀ m (j : Fin d), lam (bSeq m j) = 0) := by
  classical
  -- Step 0: Fix constant residual rank `r_const ≤ n` on an unbounded odd-prime subsequence `sub₀`
  obtain ⟨r_const, sub₀, hr_le, _hsub₀_mono, hℓ'_ge3, hgrow', hrank'⟩ :=
    exists_const_rank_subseq ℓSeq ΔSeq hprime hgrow
  let ℓ' : ℕ → ℕ := fun m => ℓSeq (sub₀ m)
  let Δ' : ∀ m, Submodule (ZMod (ℓ' m)) (Fin n → ZMod (ℓ' m)) := fun m => ΔSeq (sub₀ m)
  have hprime' : ∀ m, Nat.Prime (ℓ' m) := fun m => hprime (sub₀ m)
  have hlam' : ∀ m, ∀ w ∈ Δ' m, evalLinearMod (ℓ' m) lam w = 0 := fun m => hlam (sub₀ m)
  have hfail' : ∀ m, ¬ (∀ w ∈ Δ' m, w ∈ saturatedReduction (rowSpaceAnnihilator rowSpace) (ℓ' m)) :=
    fun m => hfail (sub₀ m)
  -- Step 1: Minimize container dimension `d ≤ n`
  have hex_d : ∃ d : ℕ, HasOddSmallContainer ℓ' Δ' d :=
    ⟨n, hasOddSmallContainer_ambient ℓ' Δ' hprime' hgrow'⟩
  let d : ℕ := Nat.find hex_d
  have hd_le : d ≤ n := Nat.find_min' hex_d (hasOddSmallContainer_ambient ℓ' Δ' hprime' hgrow')
  obtain ⟨sub₁, D₁, b₁, col₁, hsub₁_grow, hD₁_cop2, hD₁_ndvd, hdual₁, hb₁_sub, hcol₁_sub, hΔ₁_le⟩ :=
    Nat.find_spec hex_d
  have hd1 : 1 ≤ d := by
    by_contra hd0
    have hd_empty : ∀ j : Fin d, False := fun j => by have := j.isLt; omega
    apply hfail' (sub₁ 0)
    intro w hw
    have hw_span := hΔ₁_le 0 hw
    have hempty : Set.range (fun j : Fin d => fun i : Fin n => (b₁ 0 j i : ZMod (ℓ' (sub₁ 0)))) = ∅ :=
      Set.eq_empty_iff_forall_notMem.mpr fun _ ⟨j, _⟩ => hd_empty j
    rw [hempty, Submodule.span_empty, Submodule.mem_bot] at hw_span
    refine ⟨0, ?_, ?_⟩
    · have hz : intVecToRat (0 : Fin n → ℤ) = 0 := by ext i; simp [intVecToRat]
      simp [saturatedLattice, rowSpaceAnnihilator, hz]
    · rw [hw_span]; ext i; simp [intVecToZMod]
  -- Step 2: Prove adapted short-row exclusion at some exponent `1 / (k₀ + 2)` on a tail!
  have hex_gap :
      ∃ (k₀ m_excl : ℕ), ∀ m, m_excl ≤ m →
        ∀ a : Fin d → ℤ,
          (∀ j : Fin d, ((a j).natAbs : ℝ) < (ℓ' (sub₁ m) : ℝ) ^ (1 / ((k₀ : ℝ) + 2))) →
          (∀ w ∈ Δ' (sub₁ m),
            Finset.univ.sum (fun j : Fin d =>
              (a j : ZMod (ℓ' (sub₁ m))) *
                (((D₁ m : ZMod (ℓ' (sub₁ m)))⁻¹) *
                  Finset.univ.sum (fun i : Fin n =>
                    (col₁ m j i : ZMod (ℓ' (sub₁ m))) * w i))) = 0) →
          ∀ j : Fin d, (a j : ZMod (ℓ' (sub₁ m))) = 0 := by
    by_contra hno
    push Not at hno
    -- Construct a strictly increasing sequence `idx k` with short annihilating rows `aSeq k`
    have hstep_ex : ∀ k M : ℕ, ∃ (m : ℕ) (a : Fin d → ℤ),
        M ≤ m ∧
        (∀ j : Fin d, ((a j).natAbs : ℝ) < (ℓ' (sub₁ m) : ℝ) ^ (1 / ((k : ℝ) + 2))) ∧
        (∀ w ∈ Δ' (sub₁ m),
          Finset.univ.sum (fun j : Fin d =>
            (a j : ZMod (ℓ' (sub₁ m))) *
              (((D₁ m : ZMod (ℓ' (sub₁ m)))⁻¹) *
                Finset.univ.sum (fun i : Fin n =>
                  (col₁ m j i : ZMod (ℓ' (sub₁ m))) * w i))) = 0) ∧
        (∃ j₀ : Fin d, (a j₀ : ZMod (ℓ' (sub₁ m))) ≠ 0) := by
      intro k M
      obtain ⟨m, hm, a, hnorm, hann, j₀, hj₀⟩ := hno k M
      exact ⟨m, a, hm, hnorm, hann, ⟨j₀, hj₀⟩⟩
    let nextIdx : ℕ → ℕ → ℕ := fun k M => Classical.choose (hstep_ex k M)
    let idx : ℕ → ℕ := Nat.rec (nextIdx 0 0) (fun k prev => nextIdx (k + 1) (prev + 1))
    have hidx_mono : StrictMono idx := strictMono_nat_of_lt_succ fun k =>
      Nat.lt_of_lt_of_le (Nat.lt_succ_self (idx k))
        (Classical.choose_spec (Classical.choose_spec (hstep_ex (k + 1) (idx k + 1)))).1
    have hidx_spec : ∀ k : ℕ, ∃ a : Fin d → ℤ,
        (∀ j : Fin d, ((a j).natAbs : ℝ) < (ℓ' (sub₁ (idx k)) : ℝ) ^ (1 / ((k : ℝ) + 2))) ∧
        (∀ w ∈ Δ' (sub₁ (idx k)),
          Finset.univ.sum (fun j : Fin d =>
            (a j : ZMod (ℓ' (sub₁ (idx k)))) *
              (((D₁ (idx k) : ZMod (ℓ' (sub₁ (idx k))))⁻¹) *
                Finset.univ.sum (fun i : Fin n =>
                  (col₁ (idx k) j i : ZMod (ℓ' (sub₁ (idx k)))) * w i))) = 0) ∧
        (∃ j₀ : Fin d, (a j₀ : ZMod (ℓ' (sub₁ (idx k)))) ≠ 0) := by
      intro k
      cases k with
      | zero =>
        refine ⟨Classical.choose (Classical.choose_spec (hstep_ex 0 0)), ?_⟩
        exact (Classical.choose_spec (Classical.choose_spec (hstep_ex 0 0))).2
      | succ k =>
        refine ⟨Classical.choose (Classical.choose_spec (hstep_ex (k + 1) (idx k + 1))), ?_⟩
        exact (Classical.choose_spec (Classical.choose_spec (hstep_ex (k + 1) (idx k + 1)))).2
    let aSeq : ℕ → Fin d → ℤ := fun k => Classical.choose (hidx_spec k)
    have ha_spec : ∀ k : ℕ,
        (∀ j : Fin d, ((aSeq k j).natAbs : ℝ) < (ℓ' (sub₁ (idx k)) : ℝ) ^ (1 / ((k : ℝ) + 2))) ∧
        (∀ w ∈ Δ' (sub₁ (idx k)),
          Finset.univ.sum (fun j : Fin d =>
            (aSeq k j : ZMod (ℓ' (sub₁ (idx k)))) *
              (((D₁ (idx k) : ZMod (ℓ' (sub₁ (idx k))))⁻¹) *
                Finset.univ.sum (fun i : Fin n =>
                  (col₁ (idx k) j i : ZMod (ℓ' (sub₁ (idx k)))) * w i))) = 0) ∧
        (∃ j₀ : Fin d, (aSeq k j₀ : ZMod (ℓ' (sub₁ (idx k)))) ≠ 0) :=
      fun k => Classical.choose_spec (hidx_spec k)
    -- Divide out common power of `2` at each `k` to get positive odd pivot `p_k`
    have hdiv_ex : ∀ k : ℕ,
        ∃ (v : ℕ) (p : Fin d) (s : ℤ) (aPos : Fin d → ℤ),
          (s = 1 ∨ s = -1) ∧
          (∀ j : Fin d, s * aSeq k j = ((2 ^ v : ℕ) : ℤ) * aPos j) ∧
          (∀ j : Fin d, (aPos j).natAbs ≤ (aSeq k j).natAbs) ∧
          0 < aPos p ∧
          Nat.Coprime (aPos p).natAbs 2 := by
      intro k
      obtain ⟨j₀, hj₀⟩ := (ha_spec k).2.2
      exact divide_out_two_power_odd_pivot (aSeq k) ⟨j₀, fun h0 => hj₀ (by simp [h0])⟩
    let vSeq : ℕ → ℕ := fun k => Classical.choose (hdiv_ex k)
    let pSeq : ℕ → Fin d := fun k => Classical.choose (Classical.choose_spec (hdiv_ex k))
    let sSeq : ℕ → ℤ := fun k => Classical.choose (Classical.choose_spec (Classical.choose_spec (hdiv_ex k)))
    let aPos : ℕ → Fin d → ℤ := fun k =>
      Classical.choose (Classical.choose_spec (Classical.choose_spec (Classical.choose_spec (hdiv_ex k))))
    have haPos_spec : ∀ k : ℕ,
        (sSeq k = 1 ∨ sSeq k = -1) ∧
        (∀ j : Fin d, sSeq k * aSeq k j = ((2 ^ vSeq k : ℕ) : ℤ) * aPos k j) ∧
        (∀ j : Fin d, (aPos k j).natAbs ≤ (aSeq k j).natAbs) ∧
        0 < aPos k (pSeq k) ∧
        Nat.Coprime (aPos k (pSeq k)).natAbs 2 :=
      fun k => Classical.choose_spec (Classical.choose_spec (Classical.choose_spec (Classical.choose_spec (hdiv_ex k))))
    -- Construct a `(d - 1)`-container contradicting `Nat.find_min`!
    obtain ⟨d', hd_eq⟩ : ∃ d' : ℕ, d = d' + 1 := ⟨d - 1, by omega⟩
    have hd'_lt : d' < d := by omega
    refine Nat.find_min hex_d hd'_lt ?_
    let pFin : ∀ k, Fin (d' + 1) := fun k => Fin.cast hd_eq (pSeq k)
    let skip : ∀ k, Fin d' → Fin d := fun k j => Fin.cast hd_eq.symm (skipPivot (pFin k) j)
    have hskip_ne : ∀ k j, skip k j ≠ pSeq k := by
      intro k j heq
      apply skipPivot_ne (pFin k) j
      have := congrArg (Fin.cast hd_eq) heq
      simpa [skip, pFin] using this
    have hskip_inj : ∀ k, Function.Injective (skip k) := by
      intro k j₁ j₂ heq
      apply skipPivot_injective (pFin k)
      have := congrArg (Fin.cast hd_eq) heq
      simpa [skip] using this
    let sub' : ℕ → ℕ := fun k => sub₁ (idx k)
    let ap : ℕ → ℕ := fun k => (aPos k (pSeq k)).natAbs
    have hap_cast : ∀ k, (ap k : ℤ) = aPos k (pSeq k) := fun k =>
      Int.natAbs_of_nonneg (haPos_spec k).2.2.2.1.le
    have hap_lt_ℓ : ∀ k, ap k < ℓ' (sub' k) := by
      intro k
      have hℓ_gt1 : (1 : ℝ) < (ℓ' (sub' k) : ℝ) := by exact_mod_cast (hprime' (sub' k)).one_lt
      have hexp_lt1 : (1 : ℝ) / ((k : ℝ) + 2) < 1 := by
        rw [div_lt_one (by positivity)]; linarith [Nat.cast_nonneg (α := ℝ) k]
      have hrpow_lt : (ℓ' (sub' k) : ℝ) ^ (1 / ((k : ℝ) + 2)) < (ℓ' (sub' k) : ℝ) := by
        simpa using Real.rpow_lt_rpow_of_exponent_lt hℓ_gt1 hexp_lt1
      have h1 : (ap k : ℝ) ≤ ((aSeq k (pSeq k)).natAbs : ℝ) :=
        Nat.cast_le.mpr ((haPos_spec k).2.2.1 (pSeq k))
      have h2 : ((aSeq k (pSeq k)).natAbs : ℝ) < (ℓ' (sub' k) : ℝ) ^ (1 / ((k : ℝ) + 2)) :=
        (ha_spec k).1 (pSeq k)
      exact_mod_cast lt_trans (lt_of_le_of_lt h1 h2) hrpow_lt
    have hap_pos : ∀ k, 0 < ap k := fun k => Int.natAbs_pos.mpr (haPos_spec k).2.2.2.1.ne'
    have hap_ndvd : ∀ k, ¬ (ℓ' (sub' k) ∣ ap k) := fun k hdvd =>
      not_lt_of_ge (Nat.le_of_dvd (hap_pos k) hdvd) (hap_lt_ℓ k)
    let D' : ℕ → ℕ := fun k => ap k * D₁ (idx k)
    let b' : ℕ → Fin d' → (Fin n → ℤ) := fun k j i =>
      aPos k (pSeq k) * b₁ (idx k) (skip k j) i - aPos k (skip k j) * b₁ (idx k) (pSeq k) i
    let col' : ℕ → Fin d' → (Fin n → ℤ) := fun k j i => col₁ (idx k) (skip k j) i
    refine ⟨sub', D', b', col', ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · -- Unboundedness of `ℓ' ∘ sub'`
      intro M
      obtain ⟨m₀, hm₀⟩ := hsub₁_grow M
      exact ⟨m₀, fun k hk => hm₀ (idx k) (le_trans hk (hidx_mono.id_le k))⟩
    · -- `D' k` odd
      intro k
      exact ((haPos_spec k).2.2.2.2).mul_left (hD₁_cop2 (idx k))
    · -- `ℓ' (sub' k) ∤ D' k`
      intro k hdvd
      rcases (hprime' (sub' k)).dvd_mul.mp hdvd with h1 | h2
      · exact hap_ndvd k h1
      · exact hD₁_ndvd (idx k) h2
    · -- Exact duality `C' B' = D' I`
      intro k r j
      have hexp : (Finset.univ.sum fun i : Fin n => col' k r i * b' k j i) =
          aPos k (pSeq k) * (Finset.univ.sum fun i : Fin n => col₁ (idx k) (skip k r) i * b₁ (idx k) (skip k j) i) -
          aPos k (skip k j) * (Finset.univ.sum fun i : Fin n => col₁ (idx k) (skip k r) i * b₁ (idx k) (pSeq k) i) := by
        simp only [col', b', mul_sub, Finset.sum_sub_distrib, Finset.mul_sum]
        congr 1 <;> refine Finset.sum_congr rfl fun i _ => by ring
      rw [hexp, hdual₁ (idx k) (skip k r) (skip k j), hdual₁ (idx k) (skip k r) (pSeq k)]
      simp only [hskip_ne k r, ↓reduceIte, mul_zero, sub_zero]
      by_cases hrj : r = j
      · subst hrj
        simp only [↓reduceIte, D', Nat.cast_mul, hap_cast]
      · have hne : skip k r ≠ skip k j := fun h => hrj (hskip_inj k h)
        simp [hrj, hne]
    · -- `b'` subpower
      intro δ hδ
      obtain ⟨m_b, hm_b⟩ := hb₁_sub (δ / 3) (by linarith)
      have h2_pow : ∃ M₂ : ℕ, ∀ L : ℕ, M₂ ≤ L → (2 : ℝ) ≤ (L : ℝ) ^ (δ / 3) := by
        have ht := Filter.tendsto_atTop_atTop.mp (tendsto_rpow_atTop (by linarith : 0 < δ / 3)) (2 : ℝ)
        rcases ht with ⟨B, hB⟩
        refine ⟨Nat.ceil (max B 1), fun L hL => ?_⟩
        have hLB : B ≤ (L : ℝ) :=
          le_trans (le_max_left _ _) (le_trans (Nat.le_ceil _) (by exact_mod_cast hL))
        exact hB (L : ℝ) hLB
      obtain ⟨M₂, hM₂⟩ := h2_pow
      obtain ⟨m₂, hm₂⟩ := hsub₁_grow M₂
      let k_cut : ℕ := max (max m_b m₂) (Nat.ceil (3 / δ))
      refine ⟨k_cut, fun k hk j i => ?_⟩
      have hidx_mb : m_b ≤ idx k := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) (le_trans hk (hidx_mono.id_le k))
      have hidx_m2 : m₂ ≤ idx k := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) (le_trans hk (hidx_mono.id_le k))
      have hk_ceil : 3 / δ ≤ (k : ℝ) := le_trans (Nat.le_ceil _) (by exact_mod_cast le_trans (le_max_right _ _) hk)
      have hexp_le : (1 : ℝ) / ((k : ℝ) + 2) ≤ δ / 3 := by
        rw [div_le_div_iff₀ (by positivity) (by norm_num)]
        have : 3 ≤ (k : ℝ) * δ := (div_le_iff₀ hδ).mp hk_ceil
        linarith
      have hℓ_pos : (0 : ℝ) < (ℓ' (sub' k) : ℝ) := by exact_mod_cast (hprime' (sub' k)).pos
      have hℓ_ge1 : (1 : ℝ) ≤ (ℓ' (sub' k) : ℝ) := by exact_mod_cast (hprime' (sub' k)).one_lt.le
      have ha_le : ∀ r : Fin d, |(aPos k r : ℝ)| ≤ (ℓ' (sub' k) : ℝ) ^ (δ / 3) := by
        intro r
        rw [← natAbs_cast_real]
        calc ((aPos k r).natAbs : ℝ)
            ≤ ((aSeq k r).natAbs : ℝ) := Nat.cast_le.mpr ((haPos_spec k).2.2.1 r)
          _ ≤ (ℓ' (sub' k) : ℝ) ^ (1 / ((k : ℝ) + 2)) := ((ha_spec k).1 r).le
          _ ≤ (ℓ' (sub' k) : ℝ) ^ (δ / 3) := Real.rpow_le_rpow_of_exponent_le hℓ_ge1 hexp_le
      have hb_le : ∀ r : Fin d, |(b₁ (idx k) r i : ℝ)| ≤ (ℓ' (sub' k) : ℝ) ^ (δ / 3) := by
        intro r
        rw [← natAbs_cast_real]
        exact hm_b (idx k) hidx_mb r i
      have h2_le : (2 : ℝ) ≤ (ℓ' (sub' k) : ℝ) ^ (δ / 3) := hM₂ (ℓ' (sub' k)) (hm₂ (idx k) hidx_m2)
      rw [natAbs_cast_real]
      dsimp [b']
      push_cast
      calc |(aPos k (pSeq k) : ℝ) * (b₁ (idx k) (skip k j) i : ℝ) -
              (aPos k (skip k j) : ℝ) * (b₁ (idx k) (pSeq k) i : ℝ)|
          ≤ |(aPos k (pSeq k) : ℝ) * (b₁ (idx k) (skip k j) i : ℝ)| +
            |(aPos k (skip k j) : ℝ) * (b₁ (idx k) (pSeq k) i : ℝ)| := abs_sub _ _
        _ = |(aPos k (pSeq k) : ℝ)| * |(b₁ (idx k) (skip k j) i : ℝ)| +
            |(aPos k (skip k j) : ℝ)| * |(b₁ (idx k) (pSeq k) i : ℝ)| := by rw [abs_mul, abs_mul]
        _ ≤ (ℓ' (sub' k) : ℝ) ^ (δ / 3) * (ℓ' (sub' k) : ℝ) ^ (δ / 3) +
            (ℓ' (sub' k) : ℝ) ^ (δ / 3) * (ℓ' (sub' k) : ℝ) ^ (δ / 3) := by
              have h1 := mul_le_mul (ha_le (pSeq k)) (hb_le (skip k j)) (abs_nonneg _) (Real.rpow_nonneg hℓ_pos.le _)
              have h2 := mul_le_mul (ha_le (skip k j)) (hb_le (pSeq k)) (abs_nonneg _) (Real.rpow_nonneg hℓ_pos.le _)
              linarith
        _ = 2 * ((ℓ' (sub' k) : ℝ) ^ (δ / 3) * (ℓ' (sub' k) : ℝ) ^ (δ / 3)) := by ring
        _ ≤ (ℓ' (sub' k) : ℝ) ^ (δ / 3) * ((ℓ' (sub' k) : ℝ) ^ (δ / 3) * (ℓ' (sub' k) : ℝ) ^ (δ / 3)) :=
            mul_le_mul_of_nonneg_right h2_le (mul_nonneg (Real.rpow_nonneg hℓ_pos.le _) (Real.rpow_nonneg hℓ_pos.le _))
        _ = (ℓ' (sub' k) : ℝ) ^ (δ / 3 + (δ / 3 + δ / 3)) := by
            rw [← Real.rpow_add hℓ_pos, ← Real.rpow_add hℓ_pos]
        _ = (ℓ' (sub' k) : ℝ) ^ δ := by congr 1; ring
    · -- `col'` subpower
      intro δ hδ
      obtain ⟨m_r, hm_r⟩ := hcol₁_sub δ hδ
      exact ⟨m_r, fun k hk j i => hm_r (idx k) (le_trans hk (hidx_mono.id_le k)) (skip k j) i⟩
    · -- `Δ' (sub' k) ≤ span (b' k mod ℓ')`
      intro k w hw
      have : Fact (Nat.Prime (ℓ' (sub' k))) := ⟨hprime' (sub' k)⟩
      let x : Fin d → ZMod (ℓ' (sub' k)) := fun j =>
        (D₁ (idx k) : ZMod (ℓ' (sub' k)))⁻¹ *
          Finset.univ.sum (fun i : Fin n => (col₁ (idx k) j i : ZMod (ℓ' (sub' k))) * w i)
      -- Reconstruct `w = ∑ j, x j • b₁ j mod ℓ'`
      have hw_rec : w = Finset.univ.sum fun j : Fin d =>
          x j • adaptedBasisMod (ℓ' (sub' k)) (b₁ (idx k)) j := by
        have hrec := adaptedCoordMap_reconstruct_container (D₁ (idx k)) (hD₁_ndvd (idx k))
          (b₁ (idx k)) (col₁ (idx k)) (hdual₁ (idx k)) (hΔ₁_le (idx k) hw)
        rw [← hrec]
        refine Finset.sum_congr rfl fun j _ => ?_
        congr 1
        simp only [x, adaptedCoordMap, adaptedRowMod, LinearMap.coe_mk, AddHom.coe_mk,
          Finset.mul_sum, mul_assoc]
      -- `aPos k` kills `x` modulo `ℓ' (sub' k)` (since `2^(vSeq k)` is a unit in `ZMod ℓ'`)
      have haPos_kill : Finset.univ.sum (fun j : Fin d => (aPos k j : ZMod (ℓ' (sub' k))) * x j) = 0 := by
        have h2ne : ((2 ^ vSeq k : ℕ) : ZMod (ℓ' (sub' k))) ≠ 0 := by
          intro h0
          have hdvd2 : ℓ' (sub' k) ∣ 2 ^ vSeq k := (ZMod.natCast_eq_zero_iff _ _).mp h0
          have hdvd_p : ℓ' (sub' k) ∣ 2 := (hprime' (sub' k)).dvd_of_dvd_pow hdvd2
          have hle2 : ℓ' (sub' k) ≤ 2 := Nat.le_of_dvd (by norm_num) hdvd_p
          have hge3 : 3 ≤ ℓ' (sub' k) := hℓ'_ge3 (sub' k)
          omega
        have hmul0 : ((2 ^ vSeq k : ℕ) : ZMod (ℓ' (sub' k))) *
            Finset.univ.sum (fun j : Fin d => (aPos k j : ZMod (ℓ' (sub' k))) * x j) = 0 := by
          rw [Finset.mul_sum]
          have hrew : (Finset.univ.sum fun j : Fin d =>
              ((2 ^ vSeq k : ℕ) : ZMod (ℓ' (sub' k))) * ((aPos k j : ZMod (ℓ' (sub' k))) * x j)) =
              (sSeq k : ZMod (ℓ' (sub' k))) *
                Finset.univ.sum (fun j : Fin d => (aSeq k j : ZMod (ℓ' (sub' k))) * x j) := by
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun j _ => ?_
            have hcast := congrArg (fun z : ℤ => (z : ZMod (ℓ' (sub' k)))) ((haPos_spec k).2.1 j)
            simp only [Int.cast_mul, Int.cast_natCast] at hcast
            calc ((2 ^ vSeq k : ℕ) : ZMod (ℓ' (sub' k))) * ((aPos k j : ZMod (ℓ' (sub' k))) * x j)
                = (((2 ^ vSeq k : ℕ) : ZMod (ℓ' (sub' k))) * (aPos k j : ZMod (ℓ' (sub' k)))) * x j := by ring
              _ = ((sSeq k : ZMod (ℓ' (sub' k))) * (aSeq k j : ZMod (ℓ' (sub' k)))) * x j := by rw [← hcast]
              _ = (sSeq k : ZMod (ℓ' (sub' k))) * ((aSeq k j : ZMod (ℓ' (sub' k))) * x j) := by ring
          rw [hrew, (ha_spec k).2.1 w hw, mul_zero]
        exact (mul_eq_zero.mp hmul0).resolve_left h2ne
      -- Split both `hw_rec` and `haPos_kill` into `pSeq k` plus `skip k j`
      have hsplit_kill : (aPos k (pSeq k) : ZMod (ℓ' (sub' k))) * x (pSeq k) +
          Finset.univ.sum (fun j : Fin d' => (aPos k (skip k j) : ZMod (ℓ' (sub' k))) * x (skip k j)) = 0 := by
        have h1 := sum_univ_eq_pivot_add_skip (pFin k)
          (fun r : Fin (d' + 1) => (aPos k (Fin.cast hd_eq.symm r) : ZMod (ℓ' (sub' k))) *
            x (Fin.cast hd_eq.symm r))
        have hsum_eq : Finset.univ.sum (fun r : Fin (d' + 1) =>
            (aPos k (Fin.cast hd_eq.symm r) : ZMod (ℓ' (sub' k))) * x (Fin.cast hd_eq.symm r)) =
            Finset.univ.sum (fun j : Fin d => (aPos k j : ZMod (ℓ' (sub' k))) * x j) :=
          Fintype.sum_equiv (finCongr hd_eq.symm) _ _ (fun _ => rfl)
        rw [hsum_eq, haPos_kill] at h1
        simpa [pFin, skip] using h1.symm
      have hsplit_w : w = x (pSeq k) • adaptedBasisMod (ℓ' (sub' k)) (b₁ (idx k)) (pSeq k) +
          Finset.univ.sum (fun j : Fin d' =>
            x (skip k j) • adaptedBasisMod (ℓ' (sub' k)) (b₁ (idx k)) (skip k j)) := by
        have h1 := sum_univ_eq_pivot_add_skip (pFin k)
          (fun r : Fin (d' + 1) =>
            x (Fin.cast hd_eq.symm r) • adaptedBasisMod (ℓ' (sub' k)) (b₁ (idx k)) (Fin.cast hd_eq.symm r))
        have hsum_eq : Finset.univ.sum (fun r : Fin (d' + 1) =>
            x (Fin.cast hd_eq.symm r) • adaptedBasisMod (ℓ' (sub' k)) (b₁ (idx k)) (Fin.cast hd_eq.symm r)) =
            Finset.univ.sum (fun j : Fin d => x j • adaptedBasisMod (ℓ' (sub' k)) (b₁ (idx k)) j) :=
          Fintype.sum_equiv (finCongr hd_eq.symm) _ _ (fun _ => rfl)
        rw [hsum_eq, ← hw_rec] at h1
        simpa [pFin, skip] using h1
      have hap_mod_ne : (aPos k (pSeq k) : ZMod (ℓ' (sub' k))) ≠ 0 := by
        rw [← hap_cast k, Int.cast_natCast]
        intro h0
        exact hap_ndvd k ((ZMod.natCast_eq_zero_iff _ _).mp h0)
      have hap_w : (aPos k (pSeq k) : ZMod (ℓ' (sub' k))) • w =
          Finset.univ.sum fun j : Fin d' =>
            x (skip k j) • (fun i : Fin n => (b' k j i : ZMod (ℓ' (sub' k)))) := by
        ext i
        have hwi := congrFun hsplit_w i
        simp only [Pi.smul_apply, smul_eq_mul, Pi.add_apply, Finset.sum_apply,
          adaptedBasisMod, b', Int.cast_sub, Int.cast_mul] at hwi ⊢
        rw [hwi, mul_add, Finset.mul_sum]
        have hmul_p : (aPos k (pSeq k) : ZMod (ℓ' (sub' k))) *
            (x (pSeq k) * (b₁ (idx k) (pSeq k) i : ZMod (ℓ' (sub' k)))) =
            -(Finset.univ.sum fun j : Fin d' =>
              (aPos k (skip k j) : ZMod (ℓ' (sub' k))) * x (skip k j)) *
              (b₁ (idx k) (pSeq k) i : ZMod (ℓ' (sub' k))) := by
          have hxp : (aPos k (pSeq k) : ZMod (ℓ' (sub' k))) * x (pSeq k) =
              -(Finset.univ.sum fun j : Fin d' =>
                (aPos k (skip k j) : ZMod (ℓ' (sub' k))) * x (skip k j)) :=
            eq_neg_of_add_eq_zero_left hsplit_kill
          rw [← mul_assoc, hxp]
        rw [hmul_p, neg_mul, Finset.sum_mul, ← sub_eq_neg_add, ← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun j _ => by ring
      have hw_comb : w = Finset.univ.sum fun j : Fin d' =>
          ((aPos k (pSeq k) : ZMod (ℓ' (sub' k)))⁻¹ * x (skip k j)) •
            (fun i : Fin n => (b' k j i : ZMod (ℓ' (sub' k)))) := by
        have h := congrArg (fun u => (aPos k (pSeq k) : ZMod (ℓ' (sub' k)))⁻¹ • u) hap_w
        rw [inv_smul_smul₀ hap_mod_ne, Finset.smul_sum] at h
        rw [h]
        refine Finset.sum_congr rfl fun j _ => by rw [smul_smul]
      rw [hw_comb]
      exact Submodule.sum_mem _ fun j _ =>
        Submodule.smul_mem _ _ (Submodule.subset_span ⟨j, rfl⟩)
  -- Step 3: Extract `η_gap`, `ε_gap`, and pass to a tail where `lam (bSeq m j) = 0` holds too!
  obtain ⟨k₀, m_excl, hm_excl⟩ := hex_gap
  let η_gap : ℝ := 1 / ((k₀ : ℝ) + 2)
  let ε_gap : ℝ := η_gap / 2
  have hη_pos : 0 < η_gap := by dsimp [η_gap]; positivity
  have hη_lt1 : η_gap < 1 := by
    dsimp [η_gap]; rw [div_lt_one (by positivity)]; linarith [Nat.cast_nonneg (α := ℝ) k₀]
  have hε_pos : 0 < ε_gap := by dsimp [ε_gap]; linarith
  have hε_lt_η : ε_gap < η_gap := by dsimp [ε_gap]; linarith
  have hε_lt1 : ε_gap < 1 := lt_trans hε_lt_η hη_lt1
  -- Prove eventual `lam (b₁ m j) = 0` using adapted short-row exclusion at `η_gap`
  have hlam_ev : ∃ m_lam : ℕ, m_excl ≤ m_lam ∧ ∀ m, m_lam ≤ m → ∀ j : Fin d, lam (b₁ m j) = 0 := by
    let C_lam : ℝ := 1 + Finset.univ.sum fun r : Fin n => ((lam (Pi.single r 1)).natAbs : ℝ)
    have hClam_pos : 0 < C_lam := by
      have : (0 : ℝ) ≤ Finset.univ.sum fun r : Fin n => ((lam (Pi.single r 1)).natAbs : ℝ) :=
        Finset.sum_nonneg fun _ _ => Nat.cast_nonneg _
      linarith
    obtain ⟨m_b, hm_b⟩ := hb₁_sub (η_gap / 2) (by linarith)
    have hC_pow : ∃ M_lam : ℕ, ∀ L : ℕ, M_lam ≤ L → C_lam < (L : ℝ) ^ (η_gap / 2) := by
      have ht := Filter.tendsto_atTop_atTop.mp (tendsto_rpow_atTop (by linarith : 0 < η_gap / 2)) (C_lam + 1)
      rcases ht with ⟨B, hB⟩
      refine ⟨Nat.ceil (max B 1), fun L hL => ?_⟩
      have hLB : B ≤ (L : ℝ) :=
        le_trans (le_max_left _ _) (le_trans (Nat.le_ceil _) (by exact_mod_cast hL))
      linarith [hB (L : ℝ) hLB]
    obtain ⟨M_lam, hM_lam⟩ := hC_pow
    obtain ⟨m_M, hm_M⟩ := hsub₁_grow M_lam
    refine ⟨max m_excl (max m_b m_M), le_max_left _ _, fun m hm => ?_⟩
    have hm1 : m_excl ≤ m := le_trans (le_max_left _ _) hm
    have hm2 : m_b ≤ m := le_trans (le_max_left _ _) (le_trans (le_max_right _ _) hm)
    have hm3 : m_M ≤ m := le_trans (le_max_right _ _) (le_trans (le_max_right _ _) hm)
    let a_lam : Fin d → ℤ := fun j => lam (b₁ m j)
    have hℓ_pos : (0 : ℝ) < (ℓ' (sub₁ m) : ℝ) := by exact_mod_cast (hprime' (sub₁ m)).pos
    have ha_norm : ∀ j : Fin d, ((a_lam j).natAbs : ℝ) < (ℓ' (sub₁ m) : ℝ) ^ η_gap := by
      intro j
      have hv_decomp : b₁ m j = Finset.univ.sum fun r : Fin n => (b₁ m j r) • Pi.single r (1 : ℤ) := by
        ext r; simp [Pi.single_apply]
      have hlin : a_lam j = Finset.univ.sum fun r : Fin n => b₁ m j r * lam (Pi.single r 1) := by
        dsimp [a_lam]; conv_lhs => rw [hv_decomp]
        rw [map_sum]
        refine Finset.sum_congr rfl fun r _ => by rw [map_smul, smul_eq_mul]
      rw [natAbs_cast_real, hlin]
      push_cast
      have htri := Finset.abs_sum_le_sum_abs
        (fun r : Fin n => (b₁ m j r : ℝ) * (lam (Pi.single r 1) : ℝ)) Finset.univ
      have hsum_le : (Finset.univ.sum fun r : Fin n => |(b₁ m j r : ℝ) * (lam (Pi.single r 1) : ℝ)|) ≤
          (Finset.univ.sum fun r : Fin n => ((lam (Pi.single r 1)).natAbs : ℝ)) *
            (ℓ' (sub₁ m) : ℝ) ^ (η_gap / 2) := by
        rw [Finset.sum_mul]
        refine Finset.sum_le_sum fun r _ => ?_
        rw [abs_mul, mul_comm, ← natAbs_cast_real, ← natAbs_cast_real]
        exact mul_le_mul_of_nonneg_left (hm_b m hm2 j r) (Nat.cast_nonneg _)
      have hClam_lt : C_lam < (ℓ' (sub₁ m) : ℝ) ^ (η_gap / 2) := hM_lam (ℓ' (sub₁ m)) (hm_M m hm3)
      have hpow_pos : 0 < (ℓ' (sub₁ m) : ℝ) ^ (η_gap / 2) := Real.rpow_pos_of_pos hℓ_pos _
      calc |(Finset.univ.sum fun r : Fin n => (b₁ m j r : ℝ) * (lam (Pi.single r 1) : ℝ))|
          ≤ (Finset.univ.sum fun r : Fin n => ((lam (Pi.single r 1)).natAbs : ℝ)) *
              (ℓ' (sub₁ m) : ℝ) ^ (η_gap / 2) := htri.trans hsum_le
        _ ≤ C_lam * (ℓ' (sub₁ m) : ℝ) ^ (η_gap / 2) := by
              apply mul_le_mul_of_nonneg_right _ hpow_pos.le
              dsimp [C_lam]; linarith
        _ < (ℓ' (sub₁ m) : ℝ) ^ (η_gap / 2) * (ℓ' (sub₁ m) : ℝ) ^ (η_gap / 2) :=
              mul_lt_mul_of_pos_right hClam_lt hpow_pos
        _ = (ℓ' (sub₁ m) : ℝ) ^ (η_gap / 2 + η_gap / 2) := (Real.rpow_add hℓ_pos _ _).symm
        _ = (ℓ' (sub₁ m) : ℝ) ^ η_gap := by congr 1; ring
    have ha_ann : ∀ w ∈ Δ' (sub₁ m),
        Finset.univ.sum (fun j : Fin d =>
          (a_lam j : ZMod (ℓ' (sub₁ m))) *
            (((D₁ m : ZMod (ℓ' (sub₁ m)))⁻¹) *
              Finset.univ.sum (fun i : Fin n =>
                (col₁ m j i : ZMod (ℓ' (sub₁ m))) * w i))) = 0 := by
      intro w hw
      have : Fact (Nat.Prime (ℓ' (sub₁ m))) := ⟨hprime' (sub₁ m)⟩
      have hrec := adaptedCoordMap_reconstruct_container (D₁ m) (hD₁_ndvd m)
        (b₁ m) (col₁ m) (hdual₁ m) (hΔ₁_le m hw)
      have hlam_w := hlam' (sub₁ m) w hw
      have hrew : Finset.univ.sum (fun j : Fin d =>
            (a_lam j : ZMod (ℓ' (sub₁ m))) *
              (((D₁ m : ZMod (ℓ' (sub₁ m)))⁻¹) *
                Finset.univ.sum (fun i : Fin n =>
                  (col₁ m j i : ZMod (ℓ' (sub₁ m))) * w i))) =
          evalLinearMod (ℓ' (sub₁ m)) lam w := by
        conv_rhs => rw [← hrec]
        unfold evalLinearMod
        simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, adaptedBasisMod,
          adaptedCoordMap, adaptedRowMod, LinearMap.coe_mk, AddHom.coe_mk, Finset.mul_sum]
        conv_rhs => rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun j _ => ?_
        have hlin_j : a_lam j = Finset.univ.sum fun i : Fin n => b₁ m j i * lam (Pi.single i 1) := by
          have hv_decomp : b₁ m j = Finset.univ.sum fun r : Fin n => (b₁ m j r) • Pi.single r (1 : ℤ) := by
            ext r; simp [Pi.single_apply]
          dsimp [a_lam]; conv_lhs => rw [hv_decomp]
          rw [map_sum]
          refine Finset.sum_congr rfl fun r _ => by rw [map_smul, smul_eq_mul]
        rw [hlin_j, Int.cast_sum]
        simp only [Finset.sum_mul, Finset.mul_sum, Int.cast_mul]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun r _ => by ring
      rw [hrew, hlam_w]
    have ha_mod0 := hm_excl m hm1 a_lam ha_norm ha_ann
    intro j
    have hdvd_z : ((ℓ' (sub₁ m) : ℕ) : ℤ) ∣ a_lam j :=
      (ZMod.intCast_zmod_eq_zero_iff_dvd (a_lam j) (ℓ' (sub₁ m))).mp (ha_mod0 j)
    have hdvd_n : ℓ' (sub₁ m) ∣ (a_lam j).natAbs := Int.natCast_dvd.mp hdvd_z
    have hlt_ℓ : (a_lam j).natAbs < ℓ' (sub₁ m) := by
      have hℓ_gt1 : (1 : ℝ) < (ℓ' (sub₁ m) : ℝ) := by exact_mod_cast (hprime' (sub₁ m)).one_lt
      have hrpow_lt : (ℓ' (sub₁ m) : ℝ) ^ η_gap < (ℓ' (sub₁ m) : ℝ) := by
        simpa using Real.rpow_lt_rpow_of_exponent_lt hℓ_gt1 hη_lt1
      exact_mod_cast lt_trans (ha_norm j) hrpow_lt
    exact Int.natAbs_eq_zero.mp (Nat.eq_zero_of_dvd_of_lt hdvd_n hlt_ℓ)
  obtain ⟨m_lam, hm_lam_ge, hm_lam⟩ := hlam_ev
  -- Step 4: Shift to final tail `m ↦ m + m_lam` and extract outside witness `h_witSeq m`!
  let subF : ℕ → ℕ := fun m => sub₀ (sub₁ (m + m_lam))
  let DF : ℕ → ℕ := fun m => D₁ (m + m_lam)
  let bF : ℕ → Fin d → (Fin n → ℤ) := fun m => b₁ (m + m_lam)
  let colF : ℕ → Fin d → (Fin n → ℤ) := fun m => col₁ (m + m_lam)
  have hwit_ex : ∀ m : ℕ, ∃ h : Fin d,
      bF m h ∉ saturatedLattice (rowSpaceAnnihilator rowSpace) := by
    intro m
    by_contra hall
    push Not at hall
    apply hfail (subF m)
    intro w hw
    have hw_span : w ∈ Submodule.span (ZMod (ℓSeq (subF m)))
        (Set.range (fun j : Fin d => fun i : Fin n => (bF m j i : ZMod (ℓSeq (subF m))))) :=
      hΔ₁_le (m + m_lam) hw
    have : Fact (Nat.Prime (ℓSeq (subF m))) := ⟨hprime (subF m)⟩
    have hrec := adaptedCoordMap_reconstruct_container (DF m) (hD₁_ndvd (m + m_lam))
      (bF m) (colF m) (hdual₁ (m + m_lam)) hw_span
    let c : Fin d → ZMod (ℓSeq (subF m)) := fun j =>
      adaptedCoordMap (adaptedRowMod (ℓSeq (subF m)) (DF m) (colF m)) w j
    let v : Fin n → ℤ := fun i => Finset.univ.sum fun j : Fin d => ((c j).val : ℤ) * bF m j i
    refine ⟨v, ?_, ?_⟩
    · change intVecToRat v ∈ rowSpaceAnnihilator rowSpace
      have hv_rat : intVecToRat v =
          Finset.univ.sum fun j : Fin d => ((c j).val : ℚ) • intVecToRat (bF m j) := by
        ext i; simp [v, intVecToRat]
      rw [hv_rat]
      exact Submodule.sum_mem _ fun j _ => Submodule.smul_mem _ _ (hall j)
    · ext i
      have hwi := congrFun hrec i
      simp only [intVecToZMod, v, Int.cast_sum, Int.cast_mul, Int.cast_natCast,
        ZMod.natCast_zmod_val]
      simpa only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, adaptedBasisMod, c] using hwi
  let h_witSeq : ℕ → Fin d := fun m => Classical.choose (hwit_ex m)
  refine ⟨r_const, d, ε_gap, η_gap, subF, DF, bF, colF, h_witSeq,
    hr_le, hd1, hd_le, hε_pos, hε_lt1, hε_lt_η, hη_lt1,
    fun m => hℓ'_ge3 (sub₁ (m + m_lam)), ?_, ?_,
    fun m => hD₁_cop2 (m + m_lam), fun m => hD₁_ndvd (m + m_lam),
    fun m => hdual₁ (m + m_lam), ?_, ?_,
    fun m => hΔ₁_le (m + m_lam),
    fun m => hm_excl (m + m_lam) (by omega),
    fun m => Classical.choose_spec (hwit_ex m),
    fun m => hm_lam (m + m_lam) (Nat.le_add_left _ _)⟩
  · intro M
    obtain ⟨m₀, hm₀⟩ := hsub₁_grow M
    exact ⟨m₀, fun m hm => hm₀ (m + m_lam) (by omega)⟩
  · intro m
    exact hrank' (sub₁ (m + m_lam))
  · intro δ hδ
    obtain ⟨m_b, hm_b⟩ := hb₁_sub δ hδ
    exact ⟨m_b, fun m hm => hm_b (m + m_lam) (by omega)⟩
  · intro δ hδ
    obtain ⟨m_r, hm_r⟩ := hcol₁_sub δ hδ
    exact ⟨m_r, fun m hm => hm_r (m + m_lam) (by omega)⟩

end

end IntegralMTBrauer
