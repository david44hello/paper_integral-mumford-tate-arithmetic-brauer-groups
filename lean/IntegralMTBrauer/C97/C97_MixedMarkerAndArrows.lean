-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import IntegralMTBrauer.Defs.C97Interfaces
public import IntegralMTBrauer.C97.C97_QuotientSeparation
public import IntegralMTBrauer.C97.C97_TorusQuotient
public import IntegralMTBrauer.C97.C97_IndependentGrading
import IntegralMTBrauer.Proofs.P1_RadiusAndMixed
import Mathlib.Tactic

@[expose] public section

namespace IntegralMTBrauer

/-! ## Theorem 4.3(1): Mixed Hodge Marker, Upper Odd-Factor Regrouping, Threshold Rounding,
Two-Copy Product Coordinate Link, and Two-Stage Restriction Column Arrows (`v1` lines 1421--1477,
2046--2089)

Proves the concrete finite-register and two-stage-restriction theorems underlying Theorem 4.3(1)
and its link to Lemma 5.1's reference packet:
1. **Upper odd-factor regrouping (`v1` lines 1462--1466):**
   On `ZMod ((2^(b - s_w) * ℓ) * 2^(a + s_w)) = ZMod (2^(a + b) * ℓ)`, the mixed-radix
   digit-section upper step reading `mixedDigitUpperStep` (reading binary digits `[s_w, b)` and
   the top `ℓ`-digit `⌊x / 2^(a + b)⌋`) is in EXACT bijection with `torusBoxIdx (k := 1) L₀ Q`
   (both conditional entropies `condH = 0`), and on any larger inner register `ZMod (2^(a + j) * ℓ)`
   (`b ≤ j`) the retained quotient projection drops the upper hot binary block `[b, j)` while
   preserving `mixedDigitUpperStep` and `torusBoxIdx`.
2. **Threshold rounding (`v1` lines 1465--1467):**
   Shifting the binary cutoff by 1 digit (`L₀ ↦ 2 * L₀`, `Q = 2 * Q' ↦ Q'`) on `Fin k → ZMod (Q * L₀)`
   gives `condH (coarse) (fine) = 0` and `condH (fine) (coarse) = k * Real.log 2` (`O(1)`
   independent of `k_m`), yielding an explicit `O(1 / √r)` grading perturbation in any
   `PreQuotientSourceMarkerGrading`.
3. **Two-copy & `d`-column product coordinate permutation (`v1` lines 1270--1276, 2048--2068):**
   Constructs `colProdToHalfFin : (Fin d → ZMod N × ZMod N) ≃+ (Fin (2 * d) → ZMod N)` (matching
   `wireAmbientToFin` and `adaptedColSeqHom`), proves that the `d`-fold product of 2-copy
   `mixedDigitUpperStep` readings has BOTH conditional entropies `0` against
   `torusBoxIdx (k := 2 * d) L₀ Q`, and proves **exact equality** of `pg.quotGrade` in any
   `PreQuotientSourceMarkerGrading`!
4. **Two-stage restriction, interval length retention, column arrows, and vanishing marker
   distance (`v1` lines 1421--1477):**
   - `two_stage_restriction_interval_retention`: from nonexpansive monotone two-stage restriction
     `Full → Mix → Bin` and full binary resolution on `[flagMin, flagMax]` (M, Section 9.2c),
     proves ZERO loss for BOTH stages on `[flagMin, flagMax]` AND on every sub-interval
     `flagMin ≤ U ≤ V ≤ flagMax`.
   - `col_arrow_of_two_stage_interval_and_shear`: derives `W.Arrow (colHom c) (markerState c)
     (limState₁ σ₁) ∧ W.Arrow (colHom c) (markerState c) (limState₂ σ₂)` from two-stage interval
     retention, A.D.13 order preservation, an embedding-independent sheared full-band marker
     `colShearedFull c ∈ [flagMin, flagMax]`, and Lemma 4.2 shear intertwining.
   - `marker_step_dist_eq_zero_of_step_and_round_bound`: derives `markerStepDist c = 0` from
     bounded unnormalized step + rounding error divided by `√(log k_m)` plus subpower column shift. -/

section EntropyEquivAndFiber

/-- Any two finite readings differing by a bijection of alphabets have equal Shannon entropy
and BOTH conditional entropies identically zero. -/
theorem shannonH_and_condH_of_equiv {Ω α β : Type*}
    [Fintype Ω] [Fintype α] [Fintype β] [DecidableEq α] [DecidableEq β]
    (R₁ : Ω → α) (R₂ : Ω → β) (e : α ≃ β) (he : ∀ ω, e (R₁ ω) = R₂ ω) :
    shannonH R₁ = shannonH R₂ ∧ condH R₁ R₂ = 0 ∧ condH R₂ R₁ = 0 := by
  have hfib_eq : ∀ a : α, readingFiber R₁ a = readingFiber R₂ (e a) := by
    intro a
    ext ω
    simp only [readingFiber, Finset.mem_filter, Finset.mem_univ, true_and]
    rw [← he ω]
    exact ⟨fun h => congrArg e h, fun h => e.injective h⟩
  have hprob_eq : ∀ a : α, readingProb R₁ a = readingProb R₂ (e a) := fun a => by
    unfold readingProb
    rw [hfib_eq a]
  have hH_eq : shannonH R₁ = shannonH R₂ := by
    unfold shannonH
    congr 1
    refine Fintype.sum_equiv e _ _ fun a => ?_
    rw [hprob_eq a]
  have hH_pair1 : shannonH (fun ω => (R₁ ω, R₂ ω)) = shannonH R₁ := by
    unfold shannonH
    congr 1
    rw [Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [Finset.sum_eq_single (e a)]
    · have hfp : readingFiber (fun ω => (R₁ ω, R₂ ω)) (a, e a) = readingFiber R₁ a := by
        ext ω
        simp only [readingFiber, Finset.mem_filter, Finset.mem_univ, true_and, Prod.ext_iff]
        exact ⟨fun h => h.1, fun h => ⟨h, by rw [← he ω, h]⟩⟩
      simp only [readingProb, hfp]
    · intro b _ hba
      have hemp : readingFiber (fun ω => (R₁ ω, R₂ ω)) (a, b) = ∅ := by
        unfold readingFiber
        rw [Finset.filter_eq_empty_iff]
        intro ω _ hω
        simp only [Prod.ext_iff] at hω
        exact hba (by rw [← hω.2, ← he ω, hω.1])
      simp [readingProb, hemp]
    · intro ha; exact (ha (Finset.mem_univ _)).elim
  have hH_pair2 : shannonH (fun ω => (R₂ ω, R₁ ω)) = shannonH R₂ := by
    rw [shannonH_prod_comm R₂ R₁, hH_pair1, hH_eq]
  refine ⟨hH_eq, ?_, ?_⟩
  · unfold condH; rw [hH_pair1, hH_eq, sub_self]
  · unfold condH; rw [hH_pair2, hH_eq, sub_self]

/-- If `R₂ = f ∘ R₁` (a deterministic coarsening of `R₁`), then `shannonH (R₁, R₂) = shannonH R₁`,
`condH R₂ R₁ = 0`, and `condH R₁ R₂ = shannonH R₁ - shannonH R₂`. -/
theorem condH_of_deterministic_coarsening {Ω α β : Type*}
    [Fintype Ω] [Fintype α] [Fintype β] [DecidableEq α] [DecidableEq β]
    (R₁ : Ω → α) (f : α → β) :
    shannonH (fun ω => (R₁ ω, f (R₁ ω))) = shannonH R₁ ∧
    condH (fun ω => f (R₁ ω)) R₁ = 0 ∧
    condH R₁ (fun ω => f (R₁ ω)) = shannonH R₁ - shannonH (fun ω => f (R₁ ω)) := by
  have hpair : shannonH (fun ω => (R₁ ω, f (R₁ ω))) = shannonH R₁ := by
    unfold shannonH
    congr 1
    rw [Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [Finset.sum_eq_single (f a)]
    · have hfp : readingFiber (fun ω => (R₁ ω, f (R₁ ω))) (a, f a) = readingFiber R₁ a := by
        ext ω
        simp only [readingFiber, Finset.mem_filter, Finset.mem_univ, true_and, Prod.ext_iff]
        exact ⟨fun h => h.1, fun h => ⟨h, congrArg f h⟩⟩
      simp only [readingProb, hfp]
    · intro b _ hba
      have hemp : readingFiber (fun ω => (R₁ ω, f (R₁ ω))) (a, b) = ∅ := by
        unfold readingFiber
        rw [Finset.filter_eq_empty_iff]
        intro ω _ hω
        simp only [Prod.ext_iff] at hω
        exact hba (by rw [← hω.2, hω.1])
      simp [readingProb, hemp]
    · intro ha; exact (ha (Finset.mem_univ _)).elim
  refine ⟨hpair, ?_, ?_⟩
  · unfold condH
    rw [shannonH_prod_comm (fun ω => f (R₁ ω)) R₁, hpair, sub_self]
  · unfold condH
    rw [hpair]

end EntropyEquivAndFiber

/-! ### 1. Exact Mixed-Radix Digit-Section Upper Step & Odd-Factor Regrouping (`v1` 1462--1466) -/

section UpperOddRegrouping

/-- The second coordinate of `mixedDigitUpperStep` is literally `x.val / 2^(a + b)` (the top
`ℓ`-digit above the entire retained binary band `[-a, b)`). -/
theorem mixedDigitUpperStep_snd_eq_div_pow2 (a b s_w ℓ : ℕ) (hs : s_w ≤ b) (hℓ : 0 < ℓ)
    (x : ZMod ((2 ^ (b - s_w) * ℓ) * 2 ^ (a + s_w))) :
    (mixedDigitUpperStep a b s_w ℓ hℓ x).2.1 = x.val / 2 ^ (a + b) := by
  change (x.val / 2 ^ (a + s_w)) / 2 ^ (b - s_w) = x.val / 2 ^ (a + b)
  rw [Nat.div_div_eq_div_mul, ← pow_add]
  congr 2
  omega

/-- Exact mixed-radix bijection `Fin (2^(b - s_w)) × Fin ℓ ≃ ZMod (2^(b - s_w) * ℓ)` regrouping
the upper binary digits `[s_w, b)` and top `ℓ`-digit into a single box index `ZMod Q`. -/
def upperDigitRegroupEquiv (b s_w ℓ : ℕ) (hℓ : 0 < ℓ) :
    Fin (2 ^ (b - s_w)) × Fin ℓ ≃ ZMod (2 ^ (b - s_w) * ℓ) :=
  let Q_bin := 2 ^ (b - s_w)
  let Q := Q_bin * ℓ
  have hQ_bin_pos : 0 < Q_bin := Nat.pow_pos Nat.zero_lt_two
  have hQ_pos : 0 < Q := Nat.mul_pos hQ_bin_pos hℓ
  haveI : NeZero Q := ⟨hQ_pos.ne'⟩
  { toFun := fun p => ((p.1.1 + Q_bin * p.2.1 : ℕ) : ZMod Q)
    invFun := fun z =>
      have hz_lt : z.val < Q_bin * ℓ := ZMod.val_lt z
      (⟨z.val % Q_bin, Nat.mod_lt _ hQ_bin_pos⟩,
       ⟨z.val / Q_bin, Nat.div_lt_of_lt_mul hz_lt⟩)
    left_inv := fun ⟨⟨r, hr⟩, ⟨t, ht⟩⟩ => by
      have hlt : r + Q_bin * t < Q := by
        have h1 : Q_bin * t + Q_bin = Q_bin * (t + 1) := by ring
        have h2 : Q_bin * (t + 1) ≤ Q_bin * ℓ := Nat.mul_le_mul_left Q_bin ht
        omega
      have hval : ((r + Q_bin * t : ℕ) : ZMod Q).val = r + Q_bin * t := by
        rw [ZMod.val_natCast, Nat.mod_eq_of_lt hlt]
      ext
      · change ((r + Q_bin * t : ℕ) : ZMod Q).val % Q_bin = r
        rw [hval, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hr]
      · change ((r + Q_bin * t : ℕ) : ZMod Q).val / Q_bin = t
        rw [hval, Nat.add_mul_div_left r t hQ_bin_pos, Nat.div_eq_of_lt hr, zero_add]
    right_inv := fun z => by
      change (((z.val % Q_bin + Q_bin * (z.val / Q_bin) : ℕ) : ZMod Q)) = z
      rw [Nat.mod_add_div z.val Q_bin, ZMod.natCast_zmod_val] }

/-- **Upper Odd-Factor Regrouping Identity (`v1` lines 1462--1466):**
`upperDigitRegroupEquiv` carries `mixedDigitUpperStep` identically onto `torusBoxIdx (k := 1) L₀ Q`,
so BOTH conditional entropies between the digit-section upper step and `torusBoxIdx` are `0`! -/
theorem upperDigitRegroupEquiv_mixedDigitUpperStep (a b s_w ℓ : ℕ) (hℓ : 0 < ℓ)
    (x : ZMod ((2 ^ (b - s_w) * ℓ) * 2 ^ (a + s_w))) :
    upperDigitRegroupEquiv b s_w ℓ hℓ (mixedDigitUpperStep a b s_w ℓ hℓ x) =
      torusBoxIdx (k := 1) (2 ^ (a + s_w)) (2 ^ (b - s_w) * ℓ) (fun _ => x) 0 := by
  change ((((x.val / 2 ^ (a + s_w)) % 2 ^ (b - s_w) +
      2 ^ (b - s_w) * ((x.val / 2 ^ (a + s_w)) / 2 ^ (b - s_w)) : ℕ) :
        ZMod (2 ^ (b - s_w) * ℓ))) =
    ((x.val / 2 ^ (a + s_w) : ℕ) : ZMod (2 ^ (b - s_w) * ℓ))
  rw [Nat.mod_add_div]

theorem condH_mixedDigitUpperStep_torusBoxIdx_eq_zero (a b s_w ℓ : ℕ) (hℓ : 0 < ℓ) :
    let L₀ := 2 ^ (a + s_w)
    let Q := 2 ^ (b - s_w) * ℓ
    haveI : NeZero Q := ⟨(Nat.mul_pos (Nat.pow_pos Nat.zero_lt_two) hℓ).ne'⟩
    haveI : NeZero (Q * L₀) := ⟨(Nat.mul_pos (Nat.mul_pos (Nat.pow_pos Nat.zero_lt_two) hℓ)
      (Nat.pow_pos Nat.zero_lt_two)).ne'⟩
    condH (mixedDigitUpperStep a b s_w ℓ hℓ) (fun x => torusBoxIdx (k := 1) L₀ Q (fun _ => x) 0) = 0 ∧
    condH (fun x => torusBoxIdx (k := 1) L₀ Q (fun _ => x) 0) (mixedDigitUpperStep a b s_w ℓ hℓ) = 0 := by
  intro L₀ Q
  have : NeZero Q := ⟨(Nat.mul_pos (Nat.pow_pos Nat.zero_lt_two) hℓ).ne'⟩
  have : NeZero (Q * L₀) := ⟨(Nat.mul_pos (Nat.mul_pos (Nat.pow_pos Nat.zero_lt_two) hℓ)
    (Nat.pow_pos Nat.zero_lt_two)).ne'⟩
  have h := shannonH_and_condH_of_equiv
    (mixedDigitUpperStep a b s_w ℓ hℓ)
    (fun x => torusBoxIdx (k := 1) L₀ Q (fun _ => x) 0)
    (upperDigitRegroupEquiv b s_w ℓ hℓ)
    (upperDigitRegroupEquiv_mixedDigitUpperStep a b s_w ℓ hℓ)
  exact ⟨h.2.1, h.2.2⟩

/-- **Inner-Cutoff Hot-Factor Permutation (`v1` lines 1031--1039, 1462--1466):**
Exact bijection `Fin V × Fin ℓ ≃ Fin ℓ × Fin V` regrouping the upper hot binary block
`y ∈ Fin V` (`V = 2^(j - b)`) and top odd digit `z ∈ Fin ℓ` into the retained odd digit
`z' = (y + V * z) % ℓ` and discarded block `t = (y + V * z) / ℓ` (generally a permutation inside
one hot factor, NOT preserving the old top digit `z`!). -/
def innerHotFactorRegroupEquiv (V ℓ : ℕ) (hV : 0 < V) (hℓ : 0 < ℓ) :
    Fin V × Fin ℓ ≃ Fin ℓ × Fin V where
  toFun p :=
    have hlt : p.1.1 + V * p.2.1 < ℓ * V := by
      have h1 : V * p.2.1 + V = V * (p.2.1 + 1) := by ring
      have h2 : V * (p.2.1 + 1) ≤ V * ℓ := Nat.mul_le_mul_left V p.2.2
      have h3 : V * ℓ = ℓ * V := Nat.mul_comm V ℓ
      omega
    (⟨(p.1.1 + V * p.2.1) % ℓ, Nat.mod_lt _ hℓ⟩,
     ⟨(p.1.1 + V * p.2.1) / ℓ, Nat.div_lt_of_lt_mul hlt⟩)
  invFun q :=
    have hlt : q.1.1 + ℓ * q.2.1 < V * ℓ := by
      have h1 : ℓ * q.2.1 + ℓ = ℓ * (q.2.1 + 1) := by ring
      have h2 : ℓ * (q.2.1 + 1) ≤ ℓ * V := Nat.mul_le_mul_left ℓ q.2.2
      have h3 : ℓ * V = V * ℓ := Nat.mul_comm ℓ V
      omega
    (⟨(q.1.1 + ℓ * q.2.1) % V, Nat.mod_lt _ hV⟩,
     ⟨(q.1.1 + ℓ * q.2.1) / V, Nat.div_lt_of_lt_mul hlt⟩)
  left_inv p := by
    ext
    · change ((p.1.1 + V * p.2.1) % ℓ + ℓ * ((p.1.1 + V * p.2.1) / ℓ)) % V = p.1.1
      rw [Nat.mod_add_div, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt p.1.2]
    · change ((p.1.1 + V * p.2.1) % ℓ + ℓ * ((p.1.1 + V * p.2.1) / ℓ)) / V = p.2.1
      rw [Nat.mod_add_div, Nat.add_mul_div_left _ _ hV, Nat.div_eq_of_lt p.1.2, zero_add]
  right_inv q := by
    ext
    · change ((q.1.1 + ℓ * q.2.1) % V + V * ((q.1.1 + ℓ * q.2.1) / V)) % ℓ = q.1.1
      rw [Nat.mod_add_div, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt q.1.2]
    · change ((q.1.1 + ℓ * q.2.1) % V + V * ((q.1.1 + ℓ * q.2.1) / V)) / ℓ = q.2.1
      rw [Nat.mod_add_div, Nat.add_mul_div_left _ _ hℓ, Nat.div_eq_of_lt q.1.2, zero_add]

/-- Concrete witness that `innerHotFactorRegroupEquiv` permutes the hot factor without
necessarily preserving the old top digit: at `V = 2, ℓ = 3`, `(y = 0, z = 1) ↦ (z' = 2, t = 0)`. -/
theorem innerHotFactorRegroupEquiv_nonpreserving_example :
    innerHotFactorRegroupEquiv 2 3 (by norm_num) (by norm_num) (⟨0, by norm_num⟩, ⟨1, by norm_num⟩) =
      (⟨2, by norm_num⟩, ⟨0, by norm_num⟩) := by
  ext <;> rfl

/-- **Exact Inner-Cutoff Splitting Identity (`v1` lines 1031--1039):**
With `c ≤ b`, `max a b ≤ j`, `L = 2^(a + c)`, `D = 2^(b - c)`, `Q = D * ℓ`, `N = L * Q`,
`V = 2^(j - b)`, writing `i = q + 2^(j - a) * (v + N * t)` (`q < 2^(j - a)`, `v < N`, `t < V`)
gives `i / 2^(j + c) = (v / L) + Q * t` (exact split into retained box `v / L < Q` and
independent discarded `t < V`), AND regrouping `u + D * (y + V * z)` via
`innerHotFactorRegroupEquiv V ℓ` matches `(v / L) + Q * t` identically! -/
theorem innerCutoff_div_eq_box_add_discard (a b c j ℓ q v t : ℕ)
    (_hcb : c ≤ b) (haj : a ≤ j) (_hbj : b ≤ j) (_hℓ : 0 < ℓ)
    (hq : q < 2 ^ (j - a)) :
    let L := 2 ^ (a + c)
    let D := 2 ^ (b - c)
    let Q := D * ℓ
    let N := Q * L
    (q + 2 ^ (j - a) * (v + N * t)) / 2 ^ (j + c) = v / L + Q * t := by
  intro L D Q N
  have hpow : 2 ^ (j + c) = 2 ^ (j - a) * L := by
    dsimp [L]
    rw [← pow_add]
    congr 1
    omega
  have hpos_ja : 0 < 2 ^ (j - a) := Nat.pow_pos Nat.zero_lt_two
  have hpos_L : 0 < L := Nat.pow_pos Nat.zero_lt_two
  have hstep1 : (q + 2 ^ (j - a) * (v + N * t)) / 2 ^ (j + c) = (v + N * t) / L := by
    rw [hpow, ← Nat.div_div_eq_div_mul, Nat.add_mul_div_left _ _ hpos_ja,
      Nat.div_eq_of_lt hq, zero_add]
  rw [hstep1]
  have hN_eq : N * t = L * (Q * t) := by dsimp [N]; ring
  rw [hN_eq, Nat.add_mul_div_left _ _ hpos_L]

/-- Matching the two mixed-radix encodings of the full hot reading via `innerHotFactorRegroupEquiv`:
`u + D * (y + V * z) = (u + D * z') + (D * ℓ) * t` where `(z', t) = innerHotFactorRegroupEquiv (y, z)`. -/
theorem innerHotFactorRegroupEquiv_value_eq (D V ℓ u : ℕ) (hV : 0 < V) (hℓ : 0 < ℓ)
    (y : Fin V) (z : Fin ℓ) :
    let p := innerHotFactorRegroupEquiv V ℓ hV hℓ (y, z)
    u + D * (y.1 + V * z.1) = (u + D * p.1.1) + (D * ℓ) * p.2.1 := by
  intro p
  have hmod : p.1.1 + ℓ * p.2.1 = y.1 + V * z.1 := by
    change (y.1 + V * z.1) % ℓ + ℓ * ((y.1 + V * z.1) / ℓ) = y.1 + V * z.1
    exact Nat.mod_add_div (y.1 + V * z.1) ℓ
  calc u + D * (y.1 + V * z.1)
      = u + D * (p.1.1 + ℓ * p.2.1) := by rw [← hmod]
    _ = (u + D * p.1.1) + (D * ℓ) * p.2.1 := by ring

/-- **Inner-Register Upper-Binary Regrouping & Quotient Factorization (`v1` lines 1462--1466):**
On an inner cyclic register of modulus `2^(j - b) * N_ret = 2^(a + j) * ℓ` (`b ≤ j`), dropping
the hot upper binary digits above `b` via the canonical quotient `ZMod.castHom` leaves the
retained digits `x.val % N_ret` and hence `mixedDigitUpperStep` intact! -/
theorem innerRegister_castHom_val (a b j s_w ℓ : ℕ) (hℓ : 0 < ℓ) :
    let N_ret := (2 ^ (b - s_w) * ℓ) * 2 ^ (a + s_w)
    let N_in := 2 ^ (j - b) * N_ret
    let q_ret : ZMod N_in →+* ZMod N_ret :=
      ZMod.castHom (dvd_mul_left N_ret (2 ^ (j - b))) (ZMod N_ret)
    ∀ x : ZMod N_in,
      (q_ret x).val = x.val % N_ret ∧
      mixedDigitUpperStep a b s_w ℓ hℓ (q_ret x) =
        mixedDigitUpperStep a b s_w ℓ hℓ ((x.val % N_ret : ℕ) : ZMod N_ret) := by
  intro N_ret N_in q_ret x
  have hN_ret_pos : 0 < N_ret :=
    Nat.mul_pos (Nat.mul_pos (Nat.pow_pos Nat.zero_lt_two) hℓ) (Nat.pow_pos Nat.zero_lt_two)
  have hN_in_pos : 0 < N_in := Nat.mul_pos (Nat.pow_pos Nat.zero_lt_two) hN_ret_pos
  have : NeZero N_ret := ⟨hN_ret_pos.ne'⟩
  have : NeZero N_in := ⟨hN_in_pos.ne'⟩
  have hq_eq : q_ret x = ((x.val : ℕ) : ZMod N_ret) := by
    have hx : ((x.val : ℕ) : ZMod N_in) = x := ZMod.natCast_zmod_val x
    conv_lhs => rw [← hx]
    exact map_natCast q_ret x.val
  have hval : (q_ret x).val = x.val % N_ret := by
    rw [hq_eq, ZMod.val_natCast]
  refine ⟨hval, ?_⟩
  have hcast : q_ret x = ((x.val % N_ret : ℕ) : ZMod N_ret) := by
    rw [← hval, ZMod.natCast_zmod_val]
  rw [hcast]

end UpperOddRegrouping

/-! ### 2. Exact Threshold Rounding Cost (`v1` lines 1465--1467) -/

section ThresholdRounding

/-- Coarse box reading at doubled box side `2 * L₀` (shifting the binary cutoff up by 1 digit)
on `Fin k → ZMod ((2 * Q') * L₀)`. -/
def torusBoxIdxCoarse (k L₀ Q' : ℕ) (x : Fin k → ZMod ((2 * Q') * L₀)) : Fin k → ZMod Q' :=
  fun i => ((x i).val / (2 * L₀) : ℕ)

/-- Every fiber of `torusBoxIdx L₀ Q` on `Fin k → ZMod (Q * L₀)` has exact cardinality `L₀ ^ k`. -/
theorem card_readingFiber_torusBoxIdx (k L₀ Q : ℕ) (hL₀ : 0 < L₀) (hQ : 0 < Q)
    (q : Fin k → ZMod Q) :
    haveI : NeZero Q := ⟨hQ.ne'⟩
    haveI : NeZero (Q * L₀) := ⟨(Nat.mul_pos hQ hL₀).ne'⟩
    (readingFiber (torusBoxIdx (k := k) L₀ Q) q).card = L₀ ^ k := by
  have : NeZero Q := ⟨hQ.ne'⟩
  have : NeZero (Q * L₀) := ⟨(Nat.mul_pos hQ hL₀).ne'⟩
  let e : { x : Fin k → ZMod (Q * L₀) // torusBoxIdx (k := k) L₀ Q x = q } ≃ (Fin k → Fin L₀) :=
    { toFun := fun x i => ⟨(x.1 i).val % L₀, Nat.mod_lt _ hL₀⟩
      invFun := fun r =>
        ⟨fun i => (((q i).val * L₀ + (r i).1 : ℕ) : ZMod (Q * L₀)), by
          funext i
          have hlt : (q i).val * L₀ + (r i).1 < Q * L₀ := by
            have h1 : (q i).val + 1 ≤ Q := ZMod.val_lt (q i)
            have h2 : ((q i).val + 1) * L₀ ≤ Q * L₀ := Nat.mul_le_mul_right L₀ h1
            have h3 := (r i).2
            nlinarith
          change (((((q i).val * L₀ + (r i).1 : ℕ) : ZMod (Q * L₀)).val / L₀ : ℕ) : ZMod Q) = q i
          rw [ZMod.val_natCast, Nat.mod_eq_of_lt hlt, Nat.mul_comm (q i).val L₀,
            Nat.mul_add_div hL₀, Nat.div_eq_of_lt (r i).2, add_zero, ZMod.natCast_zmod_val]⟩
      left_inv := fun ⟨x, hx⟩ => by
        apply Subtype.ext
        funext i
        have hqi : (((x i).val / L₀ : ℕ) : ZMod Q) = q i := congrFun hx i
        have hxi_lt : (x i).val < L₀ * Q :=
          lt_of_lt_of_eq (ZMod.val_lt (x i)) (Nat.mul_comm Q L₀)
        have hq_lt : (x i).val / L₀ < Q := Nat.div_lt_of_lt_mul hxi_lt
        have hqv : (q i).val = (x i).val / L₀ := by
          rw [← hqi, ZMod.val_natCast, Nat.mod_eq_of_lt hq_lt]
        change (((q i).val * L₀ + (x i).val % L₀ : ℕ) : ZMod (Q * L₀)) = x i
        rw [hqv, Nat.mul_comm ((x i).val / L₀) L₀, Nat.div_add_mod, ZMod.natCast_zmod_val]
      right_inv := fun r => by
        funext i
        have hlt : (q i).val * L₀ + (r i).1 < Q * L₀ := by
          have h1 : (q i).val + 1 ≤ Q := ZMod.val_lt (q i)
          have h2 : ((q i).val + 1) * L₀ ≤ Q * L₀ := Nat.mul_le_mul_right L₀ h1
          have h3 := (r i).2
          nlinarith
        apply Fin.ext
        change (((q i).val * L₀ + (r i).1 : ℕ) : ZMod (Q * L₀)).val % L₀ = (r i).1
        rw [ZMod.val_natCast, Nat.mod_eq_of_lt hlt,
          Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt (r i).2] }
  have h1 : (readingFiber (torusBoxIdx (k := k) L₀ Q) q).card =
      Fintype.card { x : Fin k → ZMod (Q * L₀) // torusBoxIdx (k := k) L₀ Q x = q } := by
    rw [Fintype.card_subtype]; rfl
  rw [h1, Fintype.card_congr e, Fintype.card_fun, Fintype.card_fin, Fintype.card_fin]

/-- Exact Shannon entropy of `torusBoxIdx L₀ Q` on `Fin k → ZMod (Q * L₀)`: `k * Real.log Q`. -/
theorem shannonH_torusBoxIdx (k L₀ Q : ℕ) (hL₀ : 0 < L₀) (hQ : 0 < Q) :
    haveI : NeZero Q := ⟨hQ.ne'⟩
    haveI : NeZero (Q * L₀) := ⟨(Nat.mul_pos hQ hL₀).ne'⟩
    shannonH (torusBoxIdx (k := k) L₀ Q) = (k : ℝ) * Real.log (Q : ℝ) := by
  have : NeZero Q := ⟨hQ.ne'⟩
  have : NeZero (Q * L₀) := ⟨(Nat.mul_pos hQ hL₀).ne'⟩
  have hL₀_pow_pos : (0 : ℝ) < ((L₀ ^ k : ℕ) : ℝ) := by positivity
  have hb := shannonH_bounds_of_fiber_card (torusBoxIdx (k := k) L₀ Q)
    (A_lo := ((L₀ ^ k : ℕ) : ℝ)) (A_hi := ((L₀ ^ k : ℕ) : ℝ)) hL₀_pow_pos hL₀_pow_pos
    (fun q _ => by rw [card_readingFiber_torusBoxIdx k L₀ Q hL₀ hQ q]; exact ⟨le_rfl, le_rfl⟩)
  have hcard : (Fintype.card (Fin k → ZMod (Q * L₀)) : ℝ) = ((Q * L₀ : ℕ) : ℝ) ^ k := by
    rw [Fintype.card_fun, ZMod.card, Fintype.card_fin]
    push_cast; rfl
  have hdiv : (Fintype.card (Fin k → ZMod (Q * L₀)) : ℝ) / ((L₀ ^ k : ℕ) : ℝ) = (Q : ℝ) ^ k := by
    rw [hcard, Nat.cast_pow, Nat.cast_mul, mul_pow]
    have hne : ((L₀ : ℝ) ^ k) ≠ 0 := by positivity
    field_simp [hne]
  rw [hdiv, Real.log_pow] at hb
  linarith

/-- **Exact 1-Digit Threshold Rounding Conditional Entropy (`v1` lines 1465--1467):**
Shifting the binary cutoff by 1 digit (`L₀ ↦ 2 * L₀`, `Q = 2 * Q' ↦ Q'`) on
`Fin k → ZMod ((2 * Q') * L₀)` satisfies:
- `condH (coarse) (fine) = 0`, and
- `condH (fine) (coarse) = k * Real.log 2` (`O(1)` independent of scale `k_m`!). -/
theorem torusBoxIdx_round_one_digit_condH (k L₀ Q' : ℕ) (hL₀ : 0 < L₀) (hQ' : 0 < Q') :
    haveI : NeZero Q' := ⟨hQ'.ne'⟩
    haveI : NeZero (2 * Q') := ⟨(Nat.mul_pos Nat.zero_lt_two hQ').ne'⟩
    haveI : NeZero ((2 * Q') * L₀) := ⟨(Nat.mul_pos (Nat.mul_pos Nat.zero_lt_two hQ') hL₀).ne'⟩
    condH (torusBoxIdxCoarse k L₀ Q') (torusBoxIdx (k := k) L₀ (2 * Q')) = 0 ∧
    condH (torusBoxIdx (k := k) L₀ (2 * Q')) (torusBoxIdxCoarse k L₀ Q') = (k : ℝ) * Real.log 2 := by
  have : NeZero Q' := ⟨hQ'.ne'⟩
  have : NeZero (2 * Q') := ⟨(Nat.mul_pos Nat.zero_lt_two hQ').ne'⟩
  have : NeZero ((2 * Q') * L₀) := ⟨(Nat.mul_pos (Nat.mul_pos Nat.zero_lt_two hQ') hL₀).ne'⟩
  have : NeZero (Q' * (2 * L₀)) := ⟨(Nat.mul_pos hQ' (Nat.mul_pos Nat.zero_lt_two hL₀)).ne'⟩
  let f_half : (Fin k → ZMod (2 * Q')) → (Fin k → ZMod Q') := fun q i => (((q i).val / 2 : ℕ) : ZMod Q')
  have hcomp : torusBoxIdxCoarse k L₀ Q' = fun x => f_half (torusBoxIdx (k := k) L₀ (2 * Q') x) := by
    funext x i
    change (((x i).val / (2 * L₀) : ℕ) : ZMod Q') =
      (((((x i).val / L₀ : ℕ) : ZMod (2 * Q')).val / 2 : ℕ) : ZMod Q')
    have hxi_lt : (x i).val < L₀ * (2 * Q') :=
      lt_of_lt_of_eq (ZMod.val_lt (x i)) (Nat.mul_comm (2 * Q') L₀)
    have hlt : (x i).val / L₀ < 2 * Q' := Nat.div_lt_of_lt_mul hxi_lt
    rw [ZMod.val_natCast, Nat.mod_eq_of_lt hlt, Nat.div_div_eq_div_mul, Nat.mul_comm L₀ 2]
  have hdet := condH_of_deterministic_coarsening (torusBoxIdx (k := k) L₀ (2 * Q')) f_half
  rw [← hcomp] at hdet
  -- Compute `shannonH (torusBoxIdxCoarse k L₀ Q') = k * log Q'` by transporting along exact modulus equality
  have hmod_eq : (2 * Q') * L₀ = Q' * (2 * L₀) := by ring
  let e1 : ZMod ((2 * Q') * L₀) ≃ ZMod (Q' * (2 * L₀)) :=
    { toFun := fun z => ((z.val : ℕ) : ZMod (Q' * (2 * L₀)))
      invFun := fun z => ((z.val : ℕ) : ZMod ((2 * Q') * L₀))
      left_inv := fun z => by
        dsimp only
        have hlt : z.val < Q' * (2 * L₀) := hmod_eq ▸ ZMod.val_lt z
        rw [ZMod.val_natCast, Nat.mod_eq_of_lt hlt, ZMod.natCast_zmod_val]
      right_inv := fun z => by
        dsimp only
        have hlt : z.val < (2 * Q') * L₀ := hmod_eq.symm ▸ ZMod.val_lt z
        rw [ZMod.val_natCast, Nat.mod_eq_of_lt hlt, ZMod.natCast_zmod_val] }
  let eDom : (Fin k → ZMod ((2 * Q') * L₀)) ≃ (Fin k → ZMod (Q' * (2 * L₀))) :=
    Equiv.piCongrRight fun _ => e1
  have hcoarse_eq : ∀ x, torusBoxIdxCoarse k L₀ Q' x = torusBoxIdx (k := k) (2 * L₀) Q' (eDom x) := by
    intro x
    funext i
    change (((x i).val / (2 * L₀) : ℕ) : ZMod Q') =
      ((((((x i).val : ℕ) : ZMod (Q' * (2 * L₀))).val) / (2 * L₀) : ℕ) : ZMod Q')
    have hlt : (x i).val < Q' * (2 * L₀) := hmod_eq ▸ ZMod.val_lt (x i)
    rw [ZMod.val_natCast, Nat.mod_eq_of_lt hlt]
  have hH_coarse : shannonH (torusBoxIdxCoarse k L₀ Q') = (k : ℝ) * Real.log (Q' : ℝ) := by
    have hfib : ∀ q : Fin k → ZMod Q',
        (readingFiber (torusBoxIdxCoarse k L₀ Q') q).card =
        (readingFiber (torusBoxIdx (k := k) (2 * L₀) Q') q).card := by
      intro q
      refine Finset.card_bij (fun x _ => eDom x) ?_ ?_ ?_
      · intro x hx
        simp only [readingFiber, Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢
        rwa [← hcoarse_eq x]
      · intro x₁ _ x₂ _ h; exact eDom.injective h
      · intro y hy
        refine ⟨eDom.symm y, ?_, eDom.apply_symm_apply y⟩
        simp only [readingFiber, Finset.mem_filter, Finset.mem_univ, true_and] at hy ⊢
        rw [hcoarse_eq (eDom.symm y), eDom.apply_symm_apply y]
        exact hy
    have hprob : ∀ q : Fin k → ZMod Q',
        readingProb (torusBoxIdxCoarse k L₀ Q') q =
        readingProb (torusBoxIdx (k := k) (2 * L₀) Q') q := by
      intro q
      unfold readingProb
      rw [hfib q, Fintype.card_congr eDom]
    have heq : shannonH (torusBoxIdxCoarse k L₀ Q') = shannonH (torusBoxIdx (k := k) (2 * L₀) Q') := by
      unfold shannonH
      congr 1
      refine Finset.sum_congr rfl fun q _ => by rw [hprob q]
    rw [heq, shannonH_torusBoxIdx k (2 * L₀) Q' (Nat.mul_pos Nat.zero_lt_two hL₀) hQ']
  refine ⟨hdet.2.1, ?_⟩
  rw [hdet.2.2, shannonH_torusBoxIdx k L₀ (2 * Q') hL₀ (Nat.mul_pos Nat.zero_lt_two hQ'), hH_coarse]
  have hQ'_pos : (0 : ℝ) < (Q' : ℝ) := Nat.cast_pos.mpr hQ'
  rw [Nat.cast_mul, Nat.cast_ofNat, Real.log_mul two_ne_zero hQ'_pos.ne']
  ring

/-- **1-Digit Threshold Rounding Grading Perturbation (`O(1 / √r)`):**
Inside any `PreQuotientSourceMarkerGrading pg`, rounding the box cutoff by 1 binary digit changes
`pg.quotGrade` by at most `pg.C_conv * pg.C_read * Real.sqrt (2 * d * Real.log 2) / Real.sqrt (rScale m)`. -/
theorem preQuotient_quotGrade_round_one_digit_le
    {W : WireOrderSystem} {AU : W.Obj} {d : ℕ}
    {L₀ Q' : ℕ → ℕ} {hL₀ : ∀ m, 0 < L₀ m} {hQ' : ∀ m, 0 < Q' m}
    {rScale : ℕ → ℝ}
    (pg : PreQuotientSourceMarkerGrading W AU d L₀ (fun m => 2 * Q' m) hL₀
      (fun m => Nat.mul_pos Nat.zero_lt_two (hQ' m)) rScale)
    (m : ℕ) (hr : 0 < rScale m)
    (H : AddSubgroup (Fin (2 * d) → ZMod ((2 * Q' m) * L₀ m)))
    (σ : ((Fin (2 * d) → ZMod ((2 * Q' m) * L₀ m)) ⧸ H) → (Fin (2 * d) → ZMod ((2 * Q' m) * L₀ m)))
    (hσ : ∀ z, QuotientAddGroup.mk (s := H) (σ z) = z) :
    haveI : NeZero (Q' m) := ⟨(hQ' m).ne'⟩
    haveI : NeZero (2 * Q' m) := ⟨(Nat.mul_pos Nat.zero_lt_two (hQ' m)).ne'⟩
    haveI : NeZero ((2 * Q' m) * L₀ m) := ⟨(Nat.mul_pos (Nat.mul_pos Nat.zero_lt_two (hQ' m)) (hL₀ m)).ne'⟩
    |pg.quotGrade m H σ (torusBoxIdx (k := 2 * d) (L₀ m) (2 * Q' m)) -
      pg.quotGrade m H σ (torusBoxIdxCoarse (2 * d) (L₀ m) (Q' m))| ≤
      pg.C_conv * pg.C_read * Real.sqrt ((2 * d : ℝ) * Real.log 2) / Real.sqrt (rScale m) := by
  have : NeZero (Q' m) := ⟨(hQ' m).ne'⟩
  have : NeZero (2 * Q' m) := ⟨(Nat.mul_pos Nat.zero_lt_two (hQ' m)).ne'⟩
  have : NeZero ((2 * Q' m) * L₀ m) := ⟨(Nat.mul_pos (Nat.mul_pos Nat.zero_lt_two (hQ' m)) (hL₀ m)).ne'⟩
  rcases pg.hRuleA_grading_contraction m H σ hσ
      (torusBoxIdx (k := 2 * d) (L₀ m) (2 * Q' m))
      (torusBoxIdxCoarse (2 * d) (L₀ m) (Q' m)) with
    ⟨inp₁, inp₂, d₁₂, ht₁, ht₂, hLP₁, hLP₂, hLQ₁, hLQ₂, htri, hgradA⟩
  have hcond := torusBoxIdx_round_one_digit_condH (2 * d) (L₀ m) (Q' m) (hL₀ m) (hQ' m)
  have hdiff₁ : inp₁.L_P - inp₁.L_Q = (2 * d : ℝ) * Real.log 2 := by
    rw [hLP₁, hLQ₁]
    change condH (torusBoxIdx (k := 2 * d) (L₀ m) (2 * Q' m)) (torusBoxIdxCoarse (2 * d) (L₀ m) (Q' m)) = _
    simpa [Nat.cast_mul] using hcond.2
  have hdiff₂ : inp₂.L_P - inp₂.L_Q = 0 := by
    rw [hLP₂, hLQ₂, shannonH_prod_comm]
    exact hcond.1
  have hmr := Proofs.lem_4_1_mixed_refine_proof.2 inp₁ inp₂ d₁₂
    (by rw [ht₁, ht₂]) (by rw [hLP₁, hLP₂])
    (by rw [hdiff₁]; positivity) (by rw [hdiff₂]) htri
  rw [ht₁, hdiff₁, hdiff₂, Real.sqrt_zero, add_zero] at hmr
  refine hgradA.trans ?_
  calc pg.C_conv * d₁₂
      ≤ pg.C_conv * (pg.C_read / Real.sqrt (rScale m) * Real.sqrt ((2 * d : ℝ) * Real.log 2)) :=
        mul_le_mul_of_nonneg_left hmr pg.hC_conv
    _ = pg.C_conv * pg.C_read * Real.sqrt ((2 * d : ℝ) * Real.log 2) / Real.sqrt (rScale m) := by
        have hsr : Real.sqrt (rScale m) ≠ 0 := (Real.sqrt_pos.mpr hr).ne'
        field_simp [hsr]

end ThresholdRounding

/-! ### 3. Two-Copy & `d`-Column Product Coordinate Permutation Link (`v1` 1270--1276, 2048--2068) -/

section ProductCoordinateLink

/-- Exact alphabet bijection between the `d`-fold product of 2-copy digit-section readings and
`Fin (2 * d) → ZMod (2^(b - s_w) * ℓ)`. -/
def prodUpperDigitEquiv (d b s_w ℓ : ℕ) (hℓ : 0 < ℓ) :
    (Fin d → (Fin (2 ^ (b - s_w)) × Fin ℓ) × (Fin (2 ^ (b - s_w)) × Fin ℓ)) ≃
      (Fin (2 * d) → ZMod (2 ^ (b - s_w) * ℓ)) :=
  let e1 := upperDigitRegroupEquiv b s_w ℓ hℓ
  { toFun := fun p i =>
      if h : i.1 < d then e1 (p ⟨i.1, h⟩).1 else e1 (p ⟨i.1 - d, by omega⟩).2
    invFun := fun q k =>
      (e1.symm (q ⟨k.1, by omega⟩), e1.symm (q ⟨d + k.1, by omega⟩))
    left_inv := fun p => by
      funext k
      have h1 : k.1 < d := k.2
      have h2 : ¬ (d + k.1 < d) := by omega
      have h3 : d + k.1 - d = k.1 := by omega
      ext <;> simp [h1, h2, h3]
    right_inv := fun q => by
      funext i
      by_cases h : i.1 < d
      · simp [h]
      · have h2 : d + (i.1 - d) = i.1 := by omega
        simp [h, h2] }

/-- **Exact Coordinate-Permutation Intertwining (`v1` lines 1270--1276, 2048--2068):**
Under `colProdToHalfFin`, the `d`-fold product of 2-copy `mixedDigitUpperStep` readings equals
`torusBoxIdx (k := 2 * d) L₀ Q` up to the exact bijection `prodUpperDigitEquiv`! -/
theorem prodUpperDigitEquiv_prodMixedDigitStep (d a b s_w ℓ : ℕ) (hℓ : 0 < ℓ)
    (x : Fin (2 * d) → ZMod ((2 ^ (b - s_w) * ℓ) * 2 ^ (a + s_w))) :
    prodUpperDigitEquiv d b s_w ℓ hℓ
      (prodMixedDigitStep d a b s_w ℓ hℓ ((colProdToHalfFin d _).symm x)) =
    torusBoxIdx (k := 2 * d) (2 ^ (a + s_w)) (2 ^ (b - s_w) * ℓ) x := by
  funext i
  by_cases h : i.1 < d
  · simp only [prodUpperDigitEquiv, prodMixedDigitStep, Equiv.coe_fn_mk, h, ↓reduceDIte]
    exact upperDigitRegroupEquiv_mixedDigitUpperStep a b s_w ℓ hℓ (x i)
  · have h2 : d + (i.1 - d) = i.1 := by omega
    simp only [prodUpperDigitEquiv, prodMixedDigitStep, Equiv.coe_fn_mk, h, ↓reduceDIte]
    have hsymm : ((colProdToHalfFin d _).symm x ⟨i.1 - d, by omega⟩).2 = x i := by
      change x ⟨d + (i.1 - d), by omega⟩ = x i
      exact congrArg x (Fin.ext h2)
    rw [hsymm]
    exact upperDigitRegroupEquiv_mixedDigitUpperStep a b s_w ℓ hℓ (x i)

/-- Both conditional entropies between the `d`-column two-copy mixed-radix step reading and
`torusBoxIdx (k := 2 * d) L₀ Q` are IDENTICALLY ZERO! -/
theorem condH_prodMixedDigitStep_torusBoxIdx_eq_zero (d a b s_w ℓ : ℕ) (hℓ : 0 < ℓ) :
    let L₀ := 2 ^ (a + s_w)
    let Q := 2 ^ (b - s_w) * ℓ
    haveI : NeZero Q := ⟨(Nat.mul_pos (Nat.pow_pos Nat.zero_lt_two) hℓ).ne'⟩
    haveI : NeZero (Q * L₀) := ⟨(Nat.mul_pos (Nat.mul_pos (Nat.pow_pos Nat.zero_lt_two) hℓ)
      (Nat.pow_pos Nat.zero_lt_two)).ne'⟩
    condH (fun x => prodMixedDigitStep d a b s_w ℓ hℓ ((colProdToHalfFin d (Q * L₀)).symm x))
      (torusBoxIdx (k := 2 * d) L₀ Q) = 0 ∧
    condH (torusBoxIdx (k := 2 * d) L₀ Q)
      (fun x => prodMixedDigitStep d a b s_w ℓ hℓ ((colProdToHalfFin d (Q * L₀)).symm x)) = 0 := by
  intro L₀ Q
  have : NeZero Q := ⟨(Nat.mul_pos (Nat.pow_pos Nat.zero_lt_two) hℓ).ne'⟩
  have : NeZero (Q * L₀) := ⟨(Nat.mul_pos (Nat.mul_pos (Nat.pow_pos Nat.zero_lt_two) hℓ)
    (Nat.pow_pos Nat.zero_lt_two)).ne'⟩
  have h := shannonH_and_condH_of_equiv
    (fun x => prodMixedDigitStep d a b s_w ℓ hℓ ((colProdToHalfFin d (Q * L₀)).symm x))
    (torusBoxIdx (k := 2 * d) L₀ Q)
    (prodUpperDigitEquiv d b s_w ℓ hℓ)
    (prodUpperDigitEquiv_prodMixedDigitStep d a b s_w ℓ hℓ)
  exact ⟨h.2.1, h.2.2⟩

/-- **Exact Pre-Quotient Grading Equality Between Theorem 4.3(1)'s Product Step Reading and
Lemma 5.1's `torusBoxIdx`:**
Inside ANY `PreQuotientSourceMarkerGrading pg` on `L_m = Fin (2 * d) → ZMod (mixedWireMod ...)`,
for every subgroup `H` and section `σ`, the `d`-fold product of Theorem 4.3(1)'s 2-copy
mixed-radix upper-step readings has the EXACT SAME `pg.quotGrade` as `torusBoxIdx (k := 2 * d)`! -/
theorem preQuotient_quotGrade_prodMixedDigitStep_eq_torusBoxIdx
    {W : WireOrderSystem} {AU : W.Obj} {d : ℕ}
    {aSeq bSeq swSeq ℓSeq : ℕ → ℕ} (hℓ : ∀ m, 0 < ℓSeq m)
    {rScale : ℕ → ℝ}
    (pg : PreQuotientSourceMarkerGrading W AU d
      (fun m => 2 ^ (aSeq m + swSeq m))
      (fun m => 2 ^ (bSeq m - swSeq m) * ℓSeq m)
      (fun _ => Nat.pow_pos Nat.zero_lt_two)
      (fun m => Nat.mul_pos (Nat.pow_pos Nat.zero_lt_two) (hℓ m))
      rScale)
    (m : ℕ)
    (H : AddSubgroup (Fin (2 * d) → ZMod ((2 ^ (bSeq m - swSeq m) * ℓSeq m) * 2 ^ (aSeq m + swSeq m))))
    (σ : ((Fin (2 * d) → ZMod ((2 ^ (bSeq m - swSeq m) * ℓSeq m) * 2 ^ (aSeq m + swSeq m))) ⧸ H) →
      (Fin (2 * d) → ZMod ((2 ^ (bSeq m - swSeq m) * ℓSeq m) * 2 ^ (aSeq m + swSeq m))))
    (hσ : ∀ z, QuotientAddGroup.mk (s := H) (σ z) = z) :
    haveI : NeZero (2 ^ (bSeq m - swSeq m) * ℓSeq m) :=
      ⟨(Nat.mul_pos (Nat.pow_pos Nat.zero_lt_two) (hℓ m)).ne'⟩
    haveI : NeZero ((2 ^ (bSeq m - swSeq m) * ℓSeq m) * 2 ^ (aSeq m + swSeq m)) :=
      ⟨(Nat.mul_pos (Nat.mul_pos (Nat.pow_pos Nat.zero_lt_two) (hℓ m))
        (Nat.pow_pos Nat.zero_lt_two)).ne'⟩
    pg.quotGrade m H σ
        (fun x => prodMixedDigitStep d (aSeq m) (bSeq m) (swSeq m) (ℓSeq m) (hℓ m)
          ((colProdToHalfFin d _).symm x)) =
      pg.quotGrade m H σ
        (torusBoxIdx (k := 2 * d) (2 ^ (aSeq m + swSeq m)) (2 ^ (bSeq m - swSeq m) * ℓSeq m)) := by
  have : NeZero (2 ^ (bSeq m - swSeq m) * ℓSeq m) :=
    ⟨(Nat.mul_pos (Nat.pow_pos Nat.zero_lt_two) (hℓ m)).ne'⟩
  have : NeZero ((2 ^ (bSeq m - swSeq m) * ℓSeq m) * 2 ^ (aSeq m + swSeq m)) :=
    ⟨(Nat.mul_pos (Nat.mul_pos (Nat.pow_pos Nat.zero_lt_two) (hℓ m))
      (Nat.pow_pos Nat.zero_lt_two)).ne'⟩
  rcases pg.hRuleA_grading_contraction m H σ hσ
      (fun x => prodMixedDigitStep d (aSeq m) (bSeq m) (swSeq m) (ℓSeq m) (hℓ m)
        ((colProdToHalfFin d _).symm x))
      (torusBoxIdx (k := 2 * d) (2 ^ (aSeq m + swSeq m)) (2 ^ (bSeq m - swSeq m) * ℓSeq m)) with
    ⟨inp₁, inp₂, d₁₂, ht₁, ht₂, hLP₁, hLP₂, hLQ₁, hLQ₂, htri, hgradA⟩
  have hcond := condH_prodMixedDigitStep_torusBoxIdx_eq_zero d (aSeq m) (bSeq m) (swSeq m) (ℓSeq m) (hℓ m)
  have hdiff₁ : inp₁.L_P - inp₁.L_Q = 0 := by rw [hLP₁, hLQ₁]; exact hcond.1
  have hdiff₂ : inp₂.L_P - inp₂.L_Q = 0 := by rw [hLP₂, hLQ₂, shannonH_prod_comm]; exact hcond.2
  have hmr := Proofs.lem_4_1_mixed_refine_proof.2 inp₁ inp₂ d₁₂
    (by rw [ht₁, ht₂]) (by rw [hLP₁, hLP₂])
    (by rw [hdiff₁]) (by rw [hdiff₂]) htri
  rw [hdiff₁, hdiff₂, Real.sqrt_zero, add_zero, mul_zero] at hmr
  have hle0 : |pg.quotGrade m H σ
      (fun x => prodMixedDigitStep d (aSeq m) (bSeq m) (swSeq m) (ℓSeq m) (hℓ m)
        ((colProdToHalfFin d _).symm x)) -
      pg.quotGrade m H σ
        (torusBoxIdx (k := 2 * d) (2 ^ (aSeq m + swSeq m)) (2 ^ (bSeq m - swSeq m) * ℓSeq m))| ≤ 0 := by
    refine hgradA.trans ?_
    have hmul := mul_le_mul_of_nonneg_left hmr pg.hC_conv
    rwa [mul_zero] at hmul
  exact sub_eq_zero.mp (abs_eq_zero.mp (le_antisymm hle0 (abs_nonneg _)))

/-- **Finite Sign-Carry Conversion on the Second Half (`v1` lines 1272--1276):**
Negating the second half of `Fin (2 * d) → ZMod N` (converting between unsigned product
coordinates and the signed imaginary-coordinate pairing) is an involution `AddEquiv`. -/
def negSecondHalf (d N : ℕ) : (Fin (2 * d) → ZMod N) ≃+ (Fin (2 * d) → ZMod N) where
  toFun x i := if i.1 < d then x i else -x i
  invFun x i := if i.1 < d then x i else -x i
  left_inv x := by
    funext i
    by_cases h : i.1 < d <;> simp [h]
  right_inv x := by
    funext i
    by_cases h : i.1 < d <;> simp [h]
  map_add' x y := by
    funext i
    by_cases h : i.1 < d
    · simp [h]
    · simp [h]; ring

/-- Single-coordinate box negation carry identity: on `ZMod (Q * L₀)`, the box index of `-x`
is `-box(x)` when `x.val % L₀ = 0` and `-(box(x) + 1)` otherwise (at most 2 possible outputs!). -/
theorem torusBoxIdx_neg_coord_eq (L₀ Q : ℕ) (hL₀ : 0 < L₀) (hQ : 0 < Q)
    (x : ZMod (Q * L₀)) :
    haveI : NeZero Q := ⟨hQ.ne'⟩
    haveI : NeZero (Q * L₀) := ⟨(Nat.mul_pos hQ hL₀).ne'⟩
    (((-x).val / L₀ : ℕ) : ZMod Q) =
      if x.val % L₀ = 0 then -((x.val / L₀ : ℕ) : ZMod Q)
      else -(((x.val / L₀ : ℕ) : ZMod Q) + 1) := by
  have : NeZero Q := ⟨hQ.ne'⟩
  have : NeZero (Q * L₀) := ⟨(Nat.mul_pos hQ hL₀).ne'⟩
  have hN_pos : 0 < Q * L₀ := Nat.mul_pos hQ hL₀
  by_cases hx0 : x = 0
  · subst hx0; simp
  · have hx_pos : 0 < x.val := Nat.pos_of_ne_zero (fun h => hx0 ((ZMod.val_eq_zero x).mp h))
    have hx_lt : x.val < Q * L₀ := ZMod.val_lt x
    have hneg_val : (-x).val = Q * L₀ - x.val := by
      rw [ZMod.neg_val]
      simp [hx0]
    set q := x.val / L₀
    set r := x.val % L₀
    have hdecomp : x.val = q * L₀ + r := by
      have := (Nat.div_add_mod x.val L₀).symm
      simpa [q, r, Nat.mul_comm] using this
    have hr_lt : r < L₀ := Nat.mod_lt x.val hL₀
    have hx_lt' : x.val < L₀ * Q := lt_of_lt_of_eq hx_lt (Nat.mul_comm Q L₀)
    have hq_lt : q < Q := Nat.div_lt_of_lt_mul hx_lt'
    by_cases hr0 : r = 0
    · simp only [r] at hr0
      rw [ite_eq_left_iff.mpr (fun h => (h hr0).elim)]
      have hx_eq : x.val = q * L₀ := by omega
      have hq_pos : 0 < q := by
        by_contra h0
        have hq0 : q = 0 := Nat.eq_zero_of_not_pos h0
        rw [hq0, zero_mul] at hx_eq
        omega
      have hsub : Q * L₀ - x.val = (Q - q) * L₀ := by
        rw [hx_eq, Nat.sub_mul]
      rw [hneg_val, hsub, Nat.mul_div_cancel _ hL₀]
      have hcast : ((Q - q : ℕ) : ZMod Q) = (Q : ZMod Q) - (q : ZMod Q) :=
        Nat.cast_sub hq_lt.le
      rw [hcast, ZMod.natCast_self, zero_sub]
    · simp only [r] at hr0
      rw [ite_eq_right_iff.mpr (fun h => (hr0 h).elim)]
      have hr_pos : 0 < r := Nat.pos_of_ne_zero hr0
      have hsub : Q * L₀ - x.val = (Q - 1 - q) * L₀ + (L₀ - r) := by
        have h1 : q + 1 ≤ Q := hq_lt
        have h2 : (Q - 1 - q) * L₀ + q * L₀ + L₀ = Q * L₀ := by
          have : (Q - 1 - q) + q + 1 = Q := by omega
          calc (Q - 1 - q) * L₀ + q * L₀ + L₀
              = ((Q - 1 - q) + q + 1) * L₀ := by ring
            _ = Q * L₀ := by rw [this]
        omega
      have hdiv : (Q * L₀ - x.val) / L₀ = Q - 1 - q := by
        rw [hsub, Nat.mul_comm (Q - 1 - q) L₀, Nat.mul_add_div hL₀,
          Nat.div_eq_of_lt (by omega : L₀ - r < L₀), add_zero]
      rw [hneg_val, hdiv]
      have hq1_le : q + 1 ≤ Q := hq_lt
      have heq_nat : Q - 1 - q = Q - (q + 1) := by omega
      rw [heq_nat, Nat.cast_sub hq1_le, ZMod.natCast_self, zero_sub, Nat.cast_add, Nat.cast_one]

/-- **Two-Way Conditional Entropy Bound for Second-Half Sign Conversion (`≤ d * log 2`):**
Converting between unsigned `torusBoxIdx (k := 2 * d) L₀ Q` and its second-half-negated reading
`torusBoxIdx (k := 2 * d) L₀ Q ∘ negSecondHalf d (Q * L₀)` has BOTH conditional entropies bounded
by `d * Real.log 2` (at most 2 possible outputs per signed coordinate, 1 per unsigned coordinate)! -/
theorem condH_torusBoxIdx_negSecondHalf_le (d L₀ Q : ℕ) (hL₀ : 0 < L₀) (hQ : 0 < Q) :
    haveI : NeZero Q := ⟨hQ.ne'⟩
    haveI : NeZero (Q * L₀) := ⟨(Nat.mul_pos hQ hL₀).ne'⟩
    let R_pos := torusBoxIdx (k := 2 * d) L₀ Q
    let R_neg := fun x => torusBoxIdx (k := 2 * d) L₀ Q (negSecondHalf d (Q * L₀) x)
    condH R_neg R_pos ≤ (d : ℝ) * Real.log 2 ∧
    condH R_pos R_neg ≤ (d : ℝ) * Real.log 2 := by
  have : NeZero Q := ⟨hQ.ne'⟩
  have : NeZero (Q * L₀) := ⟨(Nat.mul_pos hQ hL₀).ne'⟩
  intro R_pos R_neg
  have hone_dir : ∀ (q : Fin (2 * d) → ZMod Q),
      ((readingFiber R_pos q).image R_neg).card ≤ 2 ^ d := by
    intro q
    let cand : (Fin d → Bool) → (Fin (2 * d) → ZMod Q) := fun b i =>
      if h : i.1 < d then q i
      else if b ⟨i.1 - d, by omega⟩ then -q i else -(q i + 1)
    have hsub : (readingFiber R_pos q).image R_neg ⊆ Finset.univ.image cand := by
      intro y hy
      rcases Finset.mem_image.mp hy with ⟨x, hx, rfl⟩
      have hxq : R_pos x = q := (Finset.mem_filter.mp hx).2
      refine Finset.mem_image.mpr ⟨fun k => decide ((x ⟨d + k.1, by omega⟩).val % L₀ = 0),
        Finset.mem_univ _, ?_⟩
      funext i
      by_cases h : i.1 < d
      · simp only [cand, h, ↓reduceDIte, R_neg, torusBoxIdx, negSecondHalf, AddEquiv.coe_mk,
          Equiv.coe_fn_mk, ↓reduceIte]
        exact (congrFun hxq i).symm
      · simp only [cand, h, ↓reduceDIte, R_neg, torusBoxIdx, negSecondHalf, AddEquiv.coe_mk,
          Equiv.coe_fn_mk, ↓reduceIte]
        have hidx : (⟨d + (i.1 - d), by have := i.2; omega⟩ : Fin (2 * d)) = i :=
          Fin.ext (by dsimp; omega)
        have hx_eq : x ⟨d + (i.1 - d), by have := i.2; omega⟩ = x i := congrArg x hidx
        rw [torusBoxIdx_neg_coord_eq L₀ Q hL₀ hQ (x i)]
        have hqi : (((x i).val / L₀ : ℕ) : ZMod Q) = q i := congrFun hxq i
        rw [hqi]
        by_cases hm : (x i).val % L₀ = 0 <;> simp [hx_eq, hm]
    calc ((readingFiber R_pos q).image R_neg).card
        ≤ (Finset.univ.image cand).card := Finset.card_le_card hsub
      _ ≤ (Finset.univ : Finset (Fin d → Bool)).card := Finset.card_image_le
      _ = 2 ^ d := by simp [Fintype.card_bool, Fintype.card_fin]
  have h1 : condH R_neg R_pos ≤ (d : ℝ) * Real.log 2 := by
    have h := condH_le_log_of_bounded_overlap R_neg R_pos (Nat.pow_pos Nat.zero_lt_two) hone_dir
    rwa [Nat.cast_pow, Nat.cast_ofNat, Real.log_pow] at h
  have h2 : condH R_pos R_neg ≤ (d : ℝ) * Real.log 2 := by
    have hswap : ∀ q : Fin (2 * d) → ZMod Q,
        ((readingFiber R_neg q).image R_pos).card ≤ 2 ^ d := by
      intro q
      have hcard_eq : ((readingFiber R_neg q).image R_pos).card =
          ((readingFiber R_pos q).image R_neg).card := by
        refine Finset.card_bij (fun y _ => y) ?_ ?_ ?_
        · intro y hy
          rcases Finset.mem_image.mp hy with ⟨x, hx, rfl⟩
          have hxq : R_neg x = q := (Finset.mem_filter.mp hx).2
          refine Finset.mem_image.mpr ⟨negSecondHalf d (Q * L₀) x, ?_, ?_⟩
          · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hxq⟩
          · change torusBoxIdx (k := 2 * d) L₀ Q (negSecondHalf d (Q * L₀) (negSecondHalf d (Q * L₀) x)) =
              torusBoxIdx (k := 2 * d) L₀ Q x
            have hinv : negSecondHalf d (Q * L₀) (negSecondHalf d (Q * L₀) x) = x :=
              (negSecondHalf d (Q * L₀)).left_inv x
            rw [hinv]
        · intro _ _ _ _ h; exact h
        · intro y hy
          rcases Finset.mem_image.mp hy with ⟨x, hx, rfl⟩
          have hxq : R_pos x = q := (Finset.mem_filter.mp hx).2
          refine ⟨R_neg x, ?_, rfl⟩
          refine Finset.mem_image.mpr ⟨negSecondHalf d (Q * L₀) x, ?_, ?_⟩
          · refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
            change torusBoxIdx (k := 2 * d) L₀ Q (negSecondHalf d (Q * L₀) (negSecondHalf d (Q * L₀) x)) = q
            have hinv : negSecondHalf d (Q * L₀) (negSecondHalf d (Q * L₀) x) = x :=
              (negSecondHalf d (Q * L₀)).left_inv x
            rw [hinv]; exact hxq
          · rfl
      rw [hcard_eq]
      exact hone_dir q
    have h := condH_le_log_of_bounded_overlap R_pos R_neg (Nat.pow_pos Nat.zero_lt_two) hswap
    rwa [Nat.cast_pow, Nat.cast_ofNat, Real.log_pow] at h
  exact ⟨h1, h2⟩

/-- **Normalized Grading Bound for Second-Half Sign Conversion (`≤ 2 * C_conv * C_read * √(d log 2 / r)`):** -/
theorem preQuotient_quotGrade_negSecondHalf_le
    {W : WireOrderSystem} {AU : W.Obj} {d : ℕ}
    {L₀ Q : ℕ → ℕ} {hL₀ : ∀ m, 0 < L₀ m} {hQ : ∀ m, 0 < Q m}
    {rScale : ℕ → ℝ}
    (pg : PreQuotientSourceMarkerGrading W AU d L₀ Q hL₀ hQ rScale)
    (m : ℕ) (hr : 0 < rScale m)
    (H : AddSubgroup (Fin (2 * d) → ZMod (Q m * L₀ m)))
    (σ : ((Fin (2 * d) → ZMod (Q m * L₀ m)) ⧸ H) → (Fin (2 * d) → ZMod (Q m * L₀ m)))
    (hσ : ∀ z, QuotientAddGroup.mk (s := H) (σ z) = z) :
    haveI : NeZero (Q m) := ⟨(hQ m).ne'⟩
    haveI : NeZero (Q m * L₀ m) := ⟨(Nat.mul_pos (hQ m) (hL₀ m)).ne'⟩
    |pg.quotGrade m H σ (torusBoxIdx (k := 2 * d) (L₀ m) (Q m)) -
      pg.quotGrade m H σ (fun x => torusBoxIdx (k := 2 * d) (L₀ m) (Q m)
        (negSecondHalf d (Q m * L₀ m) x))| ≤
      pg.C_conv * pg.C_read * (2 * Real.sqrt ((d : ℝ) * Real.log 2 / rScale m)) := by
  have : NeZero (Q m) := ⟨(hQ m).ne'⟩
  have : NeZero (Q m * L₀ m) := ⟨(Nat.mul_pos (hQ m) (hL₀ m)).ne'⟩
  rcases pg.hRuleA_grading_contraction m H σ hσ
      (torusBoxIdx (k := 2 * d) (L₀ m) (Q m))
      (fun x => torusBoxIdx (k := 2 * d) (L₀ m) (Q m) (negSecondHalf d (Q m * L₀ m) x)) with
    ⟨inp₁, inp₂, d₁₂, ht₁, ht₂, hLP₁, hLP₂, hLQ₁, hLQ₂, htri, hgradA⟩
  have hcond := condH_torusBoxIdx_negSecondHalf_le d (L₀ m) (Q m) (hL₀ m) (hQ m)
  have hdiff₁ : inp₁.L_P - inp₁.L_Q =
      condH (torusBoxIdx (k := 2 * d) (L₀ m) (Q m))
        (fun x => torusBoxIdx (k := 2 * d) (L₀ m) (Q m) (negSecondHalf d (Q m * L₀ m) x)) := by
    rw [hLP₁, hLQ₁]; rfl
  have hdiff₂ : inp₂.L_P - inp₂.L_Q =
      condH (fun x => torusBoxIdx (k := 2 * d) (L₀ m) (Q m) (negSecondHalf d (Q m * L₀ m) x))
        (torusBoxIdx (k := 2 * d) (L₀ m) (Q m)) := by
    rw [hLP₂, hLQ₂, shannonH_prod_comm]; rfl
  have hmr := Proofs.lem_4_1_mixed_refine_proof.2 inp₁ inp₂ d₁₂
    (by rw [ht₁, ht₂]) (by rw [hLP₁, hLP₂])
    (by rw [hdiff₁]; exact condH_nonneg _ _) (by rw [hdiff₂]; exact condH_nonneg _ _) htri
  rw [ht₁, hdiff₁, hdiff₂] at hmr
  have hsq1 : Real.sqrt (condH (torusBoxIdx (k := 2 * d) (L₀ m) (Q m))
      (fun x => torusBoxIdx (k := 2 * d) (L₀ m) (Q m) (negSecondHalf d (Q m * L₀ m) x))) ≤
      Real.sqrt ((d : ℝ) * Real.log 2) := Real.sqrt_le_sqrt hcond.2
  have hsq2 : Real.sqrt (condH (fun x => torusBoxIdx (k := 2 * d) (L₀ m) (Q m) (negSecondHalf d (Q m * L₀ m) x))
      (torusBoxIdx (k := 2 * d) (L₀ m) (Q m))) ≤
      Real.sqrt ((d : ℝ) * Real.log 2) := Real.sqrt_le_sqrt hcond.1
  have hsr_pos : 0 < Real.sqrt (rScale m) := Real.sqrt_pos.mpr hr
  have hdiv_sq : Real.sqrt ((d : ℝ) * Real.log 2) / Real.sqrt (rScale m) =
      Real.sqrt ((d : ℝ) * Real.log 2 / rScale m) :=
    (Real.sqrt_div (by positivity) (rScale m)).symm
  refine hgradA.trans ?_
  calc pg.C_conv * d₁₂
      ≤ pg.C_conv * (pg.C_read / Real.sqrt (rScale m) *
          (Real.sqrt ((d : ℝ) * Real.log 2) + Real.sqrt ((d : ℝ) * Real.log 2))) :=
        mul_le_mul_of_nonneg_left
          (hmr.trans (mul_le_mul_of_nonneg_left (add_le_add hsq1 hsq2)
            (div_nonneg pg.hC_read_pos.le hsr_pos.le)))
          pg.hC_conv
    _ = pg.C_conv * pg.C_read * (2 * (Real.sqrt ((d : ℝ) * Real.log 2) / Real.sqrt (rScale m))) := by
        ring
    _ = pg.C_conv * pg.C_read * (2 * Real.sqrt ((d : ℝ) * Real.log 2 / rScale m)) := by
        rw [hdiv_sq]

/-- Finite composition identity: composing `adaptedColSeqHom bSeq` with the `k`-th coordinate
injection `colCoordInjSeqHom k` equals `singleColSeqHom (fun m => bSeq m k)`! -/
theorem adaptedColSeqHom_comp_colCoordInjSeqHom {d n : ℕ} {NSeq : ℕ → ℕ}
    (bSeq : ℕ → Fin d → Fin n → ℤ) (k : Fin d) (m : ℕ) :
    (adaptedColSeqHom (NSeq := NSeq) bSeq m).comp (colCoordInjSeqHom (d := d) (NSeq := NSeq) k m) =
      singleColSeqHom (NSeq := NSeq) (fun r => bSeq r k) m := by
  apply AddMonoidHom.ext
  intro z
  induction z using QuotientAddGroup.induction_on with | H c =>
  change (MixedSubquotSeq.fullSeqEquiv (2 * n) NSeq m) _ =
    (MixedSubquotSeq.fullSeqEquiv (2 * n) NSeq m) _
  congr 1
  funext i
  dsimp only [adaptedColSeqHom, colCoordInjSeqHom, singleColSeqHom, AddMonoidHom.comp_apply,
    AddMonoidHom.coe_mk, ZeroHom.coe_mk]
  simp only [AddEquiv.coe_toAddMonoidHom, AddEquiv.symm_apply_apply]
  by_cases hi : i.1 < n
  · dsimp only [wireAmbientToFin, adaptedColWireHom, AddEquiv.coe_mk, Equiv.coe_fn_mk,
      AddMonoidHom.coe_mk, ZeroHom.coe_mk]
    simp only [hi, ↓reduceDIte]
    rw [Finset.sum_eq_single k]
    · simp [mul_comm]
    · intro j _ hjk
      have hjne : j.1 ≠ k.1 := fun h => hjk (Fin.ext h)
      have hjne2 : j.1 ≠ d + k.1 := by have := j.2; omega
      simp [hjne, hjne2]
    · intro hk; exact (hk (Finset.mem_univ k)).elim
  · dsimp only [wireAmbientToFin, adaptedColWireHom, AddEquiv.coe_mk, Equiv.coe_fn_mk,
      AddMonoidHom.coe_mk, ZeroHom.coe_mk]
    simp only [hi, ↓reduceDIte]
    rw [Finset.sum_eq_single k]
    · have hd : d ≠ 0 := by have := k.2; omega
      simp [hd, mul_comm]
    · intro j _ hjk
      have hjne : d + j.1 ≠ k.1 := by have := k.2; omega
      have hjk_val : j.1 ≠ k.1 := fun h => hjk (Fin.ext h)
      simp [hjne, hjk_val]
    · intro hk; exact (hk (Finset.mem_univ k)).elim

/-- **Coproduct-Law Product-Map Identification (`v1` 2048--2054, I 1299--1300):**
Derives `W.castHom hColSrc hA (W.prodHom colHom) = real.realHom (adaptedColSeqHom bSeq)`
from the weaker universal coproduct property of the coordinate injections `colCoordInjSeqHom k`:
if `f ∘ realHom (colCoordInjSeqHom k) = realHom (singleColSeqHom (bSeq · k))` for every `k`
and the coordinate injections jointly separate morphisms out of `realObj U_seq`, then
`f = real.realHom (adaptedColSeqHom bSeq)`! -/
theorem realHom_adaptedColSeqHom_eq_of_coord_inj
    {W : WireOrderSystem} {kSeq : ℕ → ℝ} {NSeq : ℕ → ℕ} {d n : ℕ}
    (real : FiniteWireSeqRealization W kSeq NSeq)
    (bSeq : ℕ → Fin d → Fin n → ℤ)
    (f : W.Hom (real.realObj (MixedSubquotSeq.fullSeq (2 * d) NSeq))
      (real.realObj (MixedSubquotSeq.fullSeq (2 * n) NSeq)))
    (hcoord : ∀ k : Fin d,
      W.compHom f (real.realHom (colCoordInjSeqHom (d := d) (NSeq := NSeq) k)) =
        real.realHom (singleColSeqHom (NSeq := NSeq) (fun m => bSeq m k)))
    (hcoprod_uniq :
      ∀ (g₁ g₂ : W.Hom (real.realObj (MixedSubquotSeq.fullSeq (2 * d) NSeq))
          (real.realObj (MixedSubquotSeq.fullSeq (2 * n) NSeq))),
        (∀ k : Fin d,
          W.compHom g₁ (real.realHom (colCoordInjSeqHom (d := d) (NSeq := NSeq) k)) =
            W.compHom g₂ (real.realHom (colCoordInjSeqHom (d := d) (NSeq := NSeq) k))) →
        g₁ = g₂) :
    f = real.realHom (adaptedColSeqHom (NSeq := NSeq) bSeq) := by
  refine hcoprod_uniq f (real.realHom (adaptedColSeqHom (NSeq := NSeq) bSeq)) fun k => ?_
  rw [hcoord k, ← real.realHom_comp]
  exact (real.realHom_eventual_eq _ _ ⟨0, fun m _ =>
    adaptedColSeqHom_comp_colCoordInjSeqHom bSeq k m⟩).symm

/-- **Composite Product-Map Derivation from Per-Column Realizations + Universal Coproduct Laws:**
Derives `W.castHom hColSrc hA (W.prodHom colHom) = real.realHom (adaptedColSeqHom bSeq)` from:
1. Per-column realization `W.castHom (hColSrc_k k) hA (colHom k) = real.realHom (singleColSeqHom (bSeq · k))`,
2. General universal coproduct β-law on `W.prodHom` for arbitrary target `Y`, and
3. General universal coproduct η-law (uniqueness) on `real.realObj (fullSeq (2 * d) NSeq)` for arbitrary target `Y`. -/
theorem castHom_prodHom_eq_adaptedColSeqHom
    {W : WireOrderSystem} {kSeq : ℕ → ℝ} {NSeq : ℕ → ℕ} {d n : ℕ}
    (real : FiniteWireSeqRealization W kSeq NSeq)
    (bSeq : ℕ → Fin d → Fin n → ℤ)
    {A : W.Obj} {ColSrc : Fin d → W.Obj}
    (colHom : ∀ k : Fin d, W.Hom (ColSrc k) A)
    (hA : A = real.realObj (MixedSubquotSeq.fullSeq (2 * n) NSeq))
    (hColSrc : W.prodObj ColSrc = real.realObj (MixedSubquotSeq.fullSeq (2 * d) NSeq))
    (hColSrc_k : ∀ k : Fin d, ColSrc k = real.realObj (MixedSubquotSeq.fullSeq 2 NSeq))
    (hcol_k : ∀ k : Fin d,
      W.castHom (hColSrc_k k) hA (colHom k) =
        real.realHom (singleColSeqHom (NSeq := NSeq) (fun m => bSeq m k)))
    (hcoprod_beta : ∀ (Y : W.Obj) (f : ∀ k : Fin d, W.Hom (ColSrc k) Y) (k : Fin d),
      W.compHom (W.castHom hColSrc rfl (W.prodHom f))
        (real.realHom (colCoordInjSeqHom (d := d) (NSeq := NSeq) k)) =
      W.castHom (hColSrc_k k) rfl (f k))
    (hcoprod_eta : ∀ (Y : W.Obj)
      (g₁ g₂ : W.Hom (real.realObj (MixedSubquotSeq.fullSeq (2 * d) NSeq)) Y),
      (∀ k : Fin d,
        W.compHom g₁ (real.realHom (colCoordInjSeqHom (d := d) (NSeq := NSeq) k)) =
          W.compHom g₂ (real.realHom (colCoordInjSeqHom (d := d) (NSeq := NSeq) k))) →
      g₁ = g₂) :
    W.castHom hColSrc hA (W.prodHom colHom) =
      real.realHom (adaptedColSeqHom (NSeq := NSeq) bSeq) := by
  subst hA
  refine realHom_adaptedColSeqHom_eq_of_coord_inj real bSeq
    (W.castHom hColSrc rfl (W.prodHom colHom))
    (fun k => (hcoprod_beta _ colHom k).trans (hcol_k k))
    (hcoprod_eta _)

/-- **Vanishing Product Marker-to-Step Distance from Theorem 4.3(1) (`v1` 1456--1467, 2048--2068):**
For any finite family of columns `c_ref : Fin d → mt.ColIdx`, the sum of Theorem 4.3(1)'s
sequence-level marker-to-step distances `∑ k, mt.markerSeqDist (c_ref k) m` vanishes as `m → ∞`,
so `C_conv * (∑ k, mt.markerSeqDist (c_ref k) m) ≤ ε` holds for all sufficiently large `m`! -/
theorem sum_markerSeqDist_mul_eventually_le
    (mt : MixedTransportInputC97) {d : ℕ} (c_ref : Fin d → mt.ColIdx)
    {C_conv : ℝ} (hC : 0 ≤ C_conv) {ε : ℝ} (hε : 0 < ε) :
    ∃ M₁ : ℕ, ∀ m : ℕ, M₁ ≤ m →
      C_conv * (Finset.univ.sum fun k : Fin d => mt.markerSeqDist (c_ref k) m) ≤ ε := by
  classical
  set η : ℝ := ε / (2 * (C_conv + 1))
  have hη : 0 < η := by positivity
  set δ : ℝ := η / ((d : ℝ) + 1)
  have hδ : 0 < δ := by positivity
  choose m_sh hm_sh using fun k : Fin d => mt.hmarkerShiftSeq_tendsto (c_ref k) δ hδ
  choose m_bd hm_bd using fun k : Fin d => mt.hmarkerSeqDist_bound (c_ref k)
  set U_sum : ℝ := Finset.univ.sum fun k : Fin d => mt.markerUnnormErr (c_ref k)
  have hU_nn : 0 ≤ U_sum := Finset.sum_nonneg fun k _ => mt.hmarkerUnnormErr_nonneg (c_ref k)
  set R : ℝ := max 2 (Real.exp (((U_sum + 1) / η) ^ 2 + 1))
  obtain ⟨m_k, hm_k⟩ := mt.hkSeq_tendsto R
  refine ⟨max m_k (max (Finset.univ.sup m_sh) (Finset.univ.sup m_bd)), fun m hm => ?_⟩
  have hmk : m_k ≤ m := le_trans (le_max_left _ _) hm
  have hm_sh_all : ∀ k : Fin d, m_sh k ≤ m := fun k =>
    le_trans (Finset.le_sup (f := m_sh) (Finset.mem_univ k))
      (le_trans (le_max_left _ _) (le_max_right _ _ |>.trans hm))
  have hm_bd_all : ∀ k : Fin d, m_bd k ≤ m := fun k =>
    le_trans (Finset.le_sup (f := m_bd) (Finset.mem_univ k))
      (le_trans (le_max_right _ _) (le_max_right _ _ |>.trans hm))
  have hk_ge_R : R ≤ mt.kSeq m := hm_k m hmk
  have hk_gt1 : 1 < mt.kSeq m := lt_of_lt_of_le (by norm_num : (1 : ℝ) < 2)
    (le_trans (le_max_left _ _) hk_ge_R)
  have hlog_ge : ((U_sum + 1) / η) ^ 2 + 1 ≤ Real.log (mt.kSeq m) := by
    have hexp_le : Real.exp (((U_sum + 1) / η) ^ 2 + 1) ≤ mt.kSeq m :=
      le_trans (le_max_right _ _) hk_ge_R
    have := Real.log_le_log (Real.exp_pos _) hexp_le
    rwa [Real.log_exp] at this
  have hq_pos : 0 < (U_sum + 1) / η := by positivity
  have hsqrt_gt : (U_sum + 1) / η < Real.sqrt (Real.log (mt.kSeq m)) := by
    rw [← Real.sqrt_sq hq_pos.le]
    exact Real.sqrt_lt_sqrt (sq_nonneg _) (by linarith)
  have hsqrt_pos : 0 < Real.sqrt (Real.log (mt.kSeq m)) := lt_trans hq_pos hsqrt_gt
  have hU_div_le : U_sum / Real.sqrt (Real.log (mt.kSeq m)) ≤ η := by
    rw [div_le_iff₀ hsqrt_pos]
    have h1 : U_sum + 1 < η * Real.sqrt (Real.log (mt.kSeq m)) := by
      rwa [div_lt_iff₀ hη, mul_comm] at hsqrt_gt
    linarith
  have hshift_sum_le : (Finset.univ.sum fun k : Fin d => mt.markerShiftSeq (c_ref k) m) ≤ η := by
    calc (Finset.univ.sum fun k : Fin d => mt.markerShiftSeq (c_ref k) m)
        ≤ Finset.univ.sum fun _ : Fin d => δ := Finset.sum_le_sum fun k _ => hm_sh k m (hm_sh_all k)
      _ = (d : ℝ) * δ := by simp
      _ ≤ ((d : ℝ) + 1) * δ := mul_le_mul_of_nonneg_right (by linarith) hδ.le
      _ = η := by
          have hd1_ne : (d : ℝ) + 1 ≠ 0 := by positivity
          dsimp [δ]; field_simp [hd1_ne]
  have hsum_le : (Finset.univ.sum fun k : Fin d => mt.markerSeqDist (c_ref k) m) ≤ 2 * η := by
    calc (Finset.univ.sum fun k : Fin d => mt.markerSeqDist (c_ref k) m)
        ≤ Finset.univ.sum fun k : Fin d =>
            (mt.markerUnnormErr (c_ref k) / Real.sqrt (Real.log (mt.kSeq m)) +
              mt.markerShiftSeq (c_ref k) m) :=
          Finset.sum_le_sum fun k _ => hm_bd k m (hm_bd_all k) hk_gt1
      _ = (Finset.univ.sum fun k : Fin d =>
            mt.markerUnnormErr (c_ref k) / Real.sqrt (Real.log (mt.kSeq m))) +
          (Finset.univ.sum fun k : Fin d => mt.markerShiftSeq (c_ref k) m) :=
          Finset.sum_add_distrib
      _ = U_sum / Real.sqrt (Real.log (mt.kSeq m)) +
          (Finset.univ.sum fun k : Fin d => mt.markerShiftSeq (c_ref k) m) := by
          rw [← Finset.sum_div]
      _ ≤ η + η := add_le_add hU_div_le hshift_sum_le
      _ = 2 * η := by ring
  calc C_conv * (Finset.univ.sum fun k : Fin d => mt.markerSeqDist (c_ref k) m)
      ≤ C_conv * (2 * η) := mul_le_mul_of_nonneg_left hsum_le hC
    _ ≤ (C_conv + 1) * (2 * η) := mul_le_mul_of_nonneg_right (by linarith) (by positivity)
    _ = ε := by
        have hC1_ne : C_conv + 1 ≠ 0 := by linarith
        dsimp [η]; field_simp [hC1_ne]

/-- **Hybrid-Product `d`-Step Triangle Inequality:**
If a chain of `d + 1` hybrid product states `uHybrid : Fin (d + 1) → S` changes one coordinate
at a time with step distance `dist (uHybrid k.castSucc) (uHybrid k.succ) ≤ stepBound k`, then
`dist (uHybrid 0) (uHybrid (Fin.last d)) ≤ ∑ k : Fin d, stepBound k`! -/
theorem dist_hybrid_zero_last_le_sum {S : Type*} (dist : S → S → ℝ)
    (hdist_self : ∀ s, dist s s = 0)
    (hdist_tri : ∀ s₁ s₂ s₃, dist s₁ s₃ ≤ dist s₁ s₂ + dist s₂ s₃)
    {d : ℕ} (uHybrid : Fin (d + 1) → S) (stepBound : Fin d → ℝ)
    (hstep : ∀ k : Fin d, dist (uHybrid k.castSucc) (uHybrid k.succ) ≤ stepBound k) :
    dist (uHybrid 0) (uHybrid (Fin.last d)) ≤ Finset.univ.sum stepBound := by
  induction d with
  | zero =>
    simp [hdist_self]
  | succ m ih =>
    have hprev := ih (fun i => uHybrid i.castSucc) (fun k => stepBound k.castSucc)
      (fun k => hstep k.castSucc)
    have hlast := hstep (Fin.last m)
    have htri := hdist_tri (uHybrid 0) (uHybrid (Fin.last m).castSucc) (uHybrid (Fin.last (m + 1)))
    have hsum : Finset.univ.sum stepBound =
        (Finset.univ.sum fun k : Fin m => stepBound k.castSucc) + stepBound (Fin.last m) :=
      Fin.sum_univ_castSucc stepBound
    have hzero : (0 : Fin (m + 1)).castSucc = (0 : Fin (m + 2)) := rfl
    have hlast_eq : (Fin.last m).succ = Fin.last (m + 1) := rfl
    rw [hzero] at hprev
    rw [hlast_eq] at hlast
    linarith

end ProductCoordinateLink

/-! ### 4. Two-Stage Restriction, Interval Length Retention, Column Arrows, and Vanishing
Marker Distance (`v1` lines 1421--1477) -/

section TwoStageRestrictionAndArrows

/-- **Two-Stage Restriction Full-Length-Difference Retention (`v1` lines 1421--1435):**
If two successive gradings `FullState → MixState → BinState` have nonnegative nonexpansive
increments on ordered pairs (`0 ≤ Δ_bin ≤ Δ_mix ≤ Δ_full`) and the binary composite retains the
full length difference on the extreme flag interval `[flagMin, flagMax]` (M, Section 9.2c), then:
1. Both grading losses vanish on `[flagMin, flagMax]`, AND
2. **Every** sub-interval `flagMin ≤ U ≤ V ≤ flagMax` retains its FULL length difference under
   BOTH the mixed restriction and the binary restriction! -/
theorem two_stage_restriction_interval_retention
    {FullState MixState BinState : Type*}
    (fullLe : FullState → FullState → Prop)
    (fullSize : FullState → ℝ)
    (ρ_mix : FullState → MixState) (mixSize : MixState → ℝ)
    (π_bin : MixState → BinState) (binSize : BinState → ℝ)
    (flagMin flagMax : FullState)
    (hstep_mix : ∀ U V : FullState, fullLe U V →
      0 ≤ mixSize (ρ_mix V) - mixSize (ρ_mix U) ∧
      mixSize (ρ_mix V) - mixSize (ρ_mix U) ≤ fullSize V - fullSize U)
    (hstep_bin : ∀ U V : FullState, fullLe U V →
      0 ≤ binSize (π_bin (ρ_mix V)) - binSize (π_bin (ρ_mix U)) ∧
      binSize (π_bin (ρ_mix V)) - binSize (π_bin (ρ_mix U)) ≤
        mixSize (ρ_mix V) - mixSize (ρ_mix U))
    (hbin_full :
      binSize (π_bin (ρ_mix flagMax)) - binSize (π_bin (ρ_mix flagMin)) =
        fullSize flagMax - fullSize flagMin) :
    ∀ U V : FullState,
      fullLe flagMin U → fullLe U V → fullLe V flagMax →
      mixSize (ρ_mix V) - mixSize (ρ_mix U) = fullSize V - fullSize U ∧
      binSize (π_bin (ρ_mix V)) - binSize (π_bin (ρ_mix U)) = fullSize V - fullSize U := by
  intro U V hminU hUV hVmax
  have hm1 := (hstep_mix flagMin U hminU).2
  have hm2 := (hstep_mix U V hUV).2
  have hm3 := (hstep_mix V flagMax hVmax).2
  have hb1 := (hstep_bin flagMin U hminU).2
  have hb2 := (hstep_bin U V hUV).2
  have hb3 := (hstep_bin V flagMax hVmax).2
  constructor <;> linarith

/-- **Column Arrows from Two-Stage Interval Retention & Integral Shear (`v1` lines 1421--1454,
1468--1474):**
Derives BOTH column arrows `W.Arrow (colHom c) (markerState c) (limState₁ σ₁)` AND
`W.Arrow (colHom c) (markerState c) (limState₂ σ₂)` from:
- two-stage restriction `FullState → W.State A → BinState` with binary full-resolution equality
  on `[flagMin, flagMax]` (M, Section 9.2c),
- A, Lemma D.13 interval order preservation triggered by our PROVED full-length retention on
  every sub-interval `[U, V] ⊆ [flagMin, flagMax]`,
- an embedding-independent full-band sheared marker `colShearedFull c ∈ [flagMin, flagMax]`
  lying below `fullState₁ σ₁` and `fullState₂ σ₂` (M, Section 9.2d), and
- Lemma 4.2 shear intertwining `W.Arrow (colHom c) (markerState c) (ρ_mix (colShearedFull c))`! -/
theorem col_arrow_of_two_stage_interval_and_shear
    {W : WireOrderSystem} {A : W.Obj}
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
    (colShearedFull fullState₁ fullState₂ : FullState)
    (hmin_col : fullLe flagMin colShearedFull)
    (hcol_le1 : fullLe colShearedFull fullState₁)
    (hcol_le2 : fullLe colShearedFull fullState₂)
    (h1_max : fullLe fullState₁ flagMax)
    (h2_max : fullLe fullState₂ flagMax)
    (hshear_arrow : W.Arrow colHom markerState (ρ_mix colShearedFull))
    (hid_comp : W.compHom (W.idHom A) colHom = colHom) :
    W.Arrow colHom markerState (ρ_mix fullState₁) ∧
    W.Arrow colHom markerState (ρ_mix fullState₂) := by
  have hret : ∀ U V : FullState, fullLe flagMin U → fullLe U V → fullLe V flagMax →
      W.size (ρ_mix V) - W.size (ρ_mix U) = fullSize V - fullSize U := fun U V h1 h2 h3 =>
    (two_stage_restriction_interval_retention fullLe fullSize ρ_mix W.size π_bin binSize
      flagMin flagMax hstep_mix hstep_bin hbin_full U V h1 h2 h3).1
  have hord := hinterval_order hret
  have hle1 : W.le (ρ_mix colShearedFull) (ρ_mix fullState₁) :=
    hord colShearedFull fullState₁ hmin_col hcol_le1 h1_max
  have hle2 : W.le (ρ_mix colShearedFull) (ρ_mix fullState₂) :=
    hord colShearedFull fullState₂ hmin_col hcol_le2 h2_max
  refine ⟨?_, ?_⟩
  · have h := W.arrow_comp hshear_arrow (W.arrow_of_le hle1)
    rwa [hid_comp] at h
  · have h := W.arrow_comp hshear_arrow (W.arrow_of_le hle2)
    rwa [hid_comp] at h

/-- **Row Arrows via M §9.2d Graph Factorization + Two-Stage Interval Retention (`v1` 1468--1474):**
Works uniformly for ALL weights `w ≥ 0` (including positive `w > 0` where source and row target
have distinct box sides!): derives `W.Arrow rowHom (ρ_mix fullState₁) rowState` and
`W.Arrow rowHom (ρ_mix fullState₂) rowState` by combining two-stage full-length retention on
`[flagMin, flagMax]` (into the full-band constant-`h` upper target `Y_h_full`) with the graph
factorization `rowHom = rowProj ∘ rowShearHom ∘ rowInl` on `A ⊕ RowTgt` and full-band shear
invariance transported by mixed equivariance. -/
theorem row_arrows_of_graph_and_two_stage
    {W : WireOrderSystem} {A RowTgt RowSumObj : W.Obj}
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
    (rowInl : W.Hom A RowSumObj) (rowShearHom : W.Hom RowSumObj RowSumObj)
    (rowProj : W.Hom RowSumObj RowTgt) (rowSumState : W.State RowSumObj)
    (hrowHom_graph : W.compHom rowProj (W.compHom rowShearHom rowInl) = rowHom)
    (Y_h_full fullState₁ fullState₂ : FullState)
    (hmin_1 : fullLe flagMin fullState₁)
    (hmin_2 : fullLe flagMin fullState₂)
    (h1_le_Yh : fullLe fullState₁ Y_h_full)
    (h2_le_Yh : fullLe fullState₂ Y_h_full)
    (hYh_max : fullLe Y_h_full flagMax)
    (hinl_arrow : W.Arrow rowInl (ρ_mix Y_h_full) rowSumState)
    (hshear_inv : W.Arrow rowShearHom rowSumState rowSumState)
    (hproj_arrow : W.Arrow rowProj rowSumState rowState)
    (hcomp_id : W.compHom rowHom (W.idHom A) = rowHom) :
    W.Arrow rowHom (ρ_mix fullState₁) rowState ∧
    W.Arrow rowHom (ρ_mix fullState₂) rowState := by
  have harrow_Yh : W.Arrow rowHom (ρ_mix Y_h_full) rowState := by
    have h1 := W.arrow_comp hinl_arrow hshear_inv
    have h2 := W.arrow_comp h1 hproj_arrow
    rwa [hrowHom_graph] at h2
  have hret : ∀ U V : FullState, fullLe flagMin U → fullLe U V → fullLe V flagMax →
      W.size (ρ_mix V) - W.size (ρ_mix U) = fullSize V - fullSize U := fun U V h1 h2 h3 =>
    (two_stage_restriction_interval_retention fullLe fullSize ρ_mix W.size π_bin binSize
      flagMin flagMax hstep_mix hstep_bin hbin_full U V h1 h2 h3).1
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

/-- **Concrete Finite Row Graph Factorization (`rowProj ∘ rowShear r ∘ rowInl = rowVec r`):**
On `fullSeq (2 * n) NSeq →+ fullSeq (2 * n + 2) NSeq →+ fullSeq 2 NSeq`, composing first
injection, integral row shear `(x, y) ↦ (x, y + r x)`, and second projection equals
`rowVecSeqHom rSeq` identically at every scale `m`! -/
theorem rowProjSeqHom_comp_rowShearSeqHom_comp_rowInlSeqHom
    {n : ℕ} {NSeq : ℕ → ℕ} (rSeq : ℕ → Fin n → ℤ) (m : ℕ) :
    (rowProjSeqHom (n := n) (NSeq := NSeq) m).comp
        ((rowShearSeqHom (NSeq := NSeq) rSeq m).comp
          (rowInlSeqHom (n := n) (NSeq := NSeq) m)) =
      rowVecSeqHom (NSeq := NSeq) rSeq m := by
  apply AddMonoidHom.ext
  intro z
  induction z using QuotientAddGroup.induction_on with | H x =>
  change (MixedSubquotSeq.fullSeqEquiv 2 NSeq m) _ = (MixedSubquotSeq.fullSeqEquiv 2 NSeq m) _
  congr 1
  funext j
  dsimp only [rowProjSeqHom, rowShearSeqHom, rowInlSeqHom, rowVecSeqHom,
    AddMonoidHom.comp_apply, AddMonoidHom.coe_mk, ZeroHom.coe_mk]
  simp only [AddEquiv.coe_toAddMonoidHom, AddEquiv.symm_apply_apply]
  fin_cases j
  · simp only [add_zero, ↓reduceIte, lt_self_iff_false, ↓reduceDIte, zero_add]
    refine Finset.sum_congr rfl fun i _ => ?_
    have hi : i.1 < 2 * n := by have := i.2; omega
    simp [hi]
  · have hne : 2 * n + 1 ≠ 2 * n := by omega
    have hnot : ¬ (2 * n + 1 < 2 * n) := by omega
    simp only [hne, ↓reduceIte, hnot, ↓reduceDIte, zero_add]
    have h10 : ¬ ((1 : ℕ) = 0) := by decide
    simp only [h10, ↓reduceIte]
    refine Finset.sum_congr rfl fun i _ => ?_
    have hi : n + i.1 < 2 * n := by have := i.2; omega
    simp [hi]

/-- **Vanishing Marker-Step Distance from Bounded Unnormalized Error & Subpower Shift
(`v1` lines 1455--1467):**
If `0 ≤ dist`, `kSeq m → ∞`, and eventually `dist ≤ C_unnorm / √(log k_m) + colShift m` with
`colShift m → 0`, then **`dist = 0`**! -/
theorem marker_step_dist_eq_zero_of_step_and_round_bound
    {dist C_unnorm : ℝ} {kSeq colShift : ℕ → ℝ}
    (hdist_nn : 0 ≤ dist) (hC_nn : 0 ≤ C_unnorm)
    (hkSeq_tendsto : ∀ M : ℝ, ∃ m₀ : ℕ, ∀ m : ℕ, m₀ ≤ m → M ≤ kSeq m)
    (hcolShift_tendsto : ∀ ε : ℝ, 0 < ε → ∃ m₀ : ℕ, ∀ m : ℕ, m₀ ≤ m → colShift m ≤ ε)
    (hbound : ∃ m₀ : ℕ, ∀ m : ℕ, m₀ ≤ m → 1 < kSeq m →
      dist ≤ C_unnorm / Real.sqrt (Real.log (kSeq m)) + colShift m) :
    dist = 0 := by
  apply le_antisymm _ hdist_nn
  apply le_of_forall_pos_le_add
  intro ε hε
  rw [zero_add]
  rcases hbound with ⟨m₀, hm₀⟩
  rcases hcolShift_tendsto (ε / 2) (by linarith) with ⟨m₁, hm₁⟩
  let R_log : ℝ := ((2 * (C_unnorm + 1) / ε) ^ 2) + 1
  rcases hkSeq_tendsto (Real.exp R_log) with ⟨m₂, hm₂⟩
  let m := max m₀ (max m₁ m₂)
  have hm_0 : m₀ ≤ m := le_max_left _ _
  have hm_1 : m₁ ≤ m := le_trans (le_max_left _ _) (le_max_right _ _)
  have hm_2 : m₂ ≤ m := le_trans (le_max_right _ _) (le_max_right _ _)
  have hk_ge : Real.exp R_log ≤ kSeq m := hm₂ m hm_2
  have hR_pos : 0 < R_log := by positivity
  have hk_gt1 : 1 < kSeq m := lt_of_lt_of_le (Real.one_lt_exp_iff.mpr hR_pos) hk_ge
  have hlog_ge : R_log ≤ Real.log (kSeq m) := by
    have := Real.log_le_log (Real.exp_pos R_log) hk_ge
    rwa [Real.log_exp] at this
  have hsq_pos : 0 < 2 * (C_unnorm + 1) / ε := by positivity
  have hsqrt_gt : 2 * (C_unnorm + 1) / ε < Real.sqrt (Real.log (kSeq m)) := by
    rw [← Real.sqrt_sq hsq_pos.le]
    exact Real.sqrt_lt_sqrt (sq_nonneg _) (by dsimp [R_log] at hlog_ge; linarith)
  have hden_pos : 0 < Real.sqrt (Real.log (kSeq m)) := lt_trans hsq_pos hsqrt_gt
  have hfirst : C_unnorm / Real.sqrt (Real.log (kSeq m)) ≤ ε / 2 := by
    rw [div_le_iff₀ hden_pos]
    have h1 : 2 * (C_unnorm + 1) < Real.sqrt (Real.log (kSeq m)) * ε :=
      (div_lt_iff₀ hε).mp hsqrt_gt
    linarith
  have hsecond : colShift m ≤ ε / 2 := hm₁ m hm_1
  linarith [hm₀ m hm_0 hk_gt1]

end TwoStageRestrictionAndArrows

end IntegralMTBrauer
