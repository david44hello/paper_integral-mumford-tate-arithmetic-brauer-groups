-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import IntegralMTBrauer.Defs.C97Interfaces
public import IntegralMTBrauer.Defs.MixedTransport
public import IntegralMTBrauer.C97.C97_AdaptedCoordsAndGap
public import Mathlib.Data.ZMod.Basic
public import Mathlib.NumberTheory.Padics.PadicIntegers
public import Mathlib.NumberTheory.Padics.RingHoms

import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Data.ZMod.QuotientRing
import Mathlib.GroupTheory.QuotientGroup.Finite
import Mathlib.Tactic

namespace IntegralMTBrauer

@[expose] public section

/-! ### Section 5.1 Full Comparison Sequence, Split Quotient & Translated-Image Size Binding
(`v1` lines 1973–2043 and 2108–2123)

Formalizes all finite-group constructions and full-sequence asymptotic limits for Lemma 5.1:
1. **Concrete wire group & coprime split exact sequence (`v1` lines 1995–2043):**
   On `A = (Fin n → ZMod N) × (Fin n → ZMod N)` (`N = 2^(a+b) * ℓ`, odd prime `ℓ`, `s ≤ a + b`),
   constructs the embedded residual subgroup `Δ_emb` (killed by `ℓ`) and dyadic subgroup `R'`
   (killed by `2^s`), proves `Δ_emb ⊓ R' = ⊥`, proves the quotient `q : A →+ A ⧸ Δ_emb` restricts
   to an isomorphism `R' ≃+ q(R')`, and proves `Nat.card (q R') = Nat.card R' = 2 ^ (2 * d * s)`
   (using saturated unimodular / coprime-to-`2^s` adapted coordinates).
2. **Exact translated-packet image `B₁` and surjection `f₁ : q(γ R) ↠ B₁` (`v1` lines 2108–2123):**
   Proves `λ^{\oplus 2}` vanishes on `Δ_emb` and factors as `lam_bar ∘ q`; proves that a vector
   of `2`-adic coefficients `c : Fin d → ℤ_[2]` with minimum `2`-adic valuation `t < s` maps
   `(Fin d → ZMod (2^s))^{\oplus 2}` onto `B₁ = ((N / 2^(s - t)) ℤ / N ℤ)^{\oplus 2}` of exact
   cardinality `2 ^ (2 * (s - t))`, with kernel cardinality `2 ^ (2 * d * s - 2 * (s - t))` and
   exact factorization `lam_bar ∘ i' = j₁ ∘ f₁`.
3. **Full comparison-sequence limits (`v1` lines 1973–2024, 2116–2120):**
   Along any unbounded prime sequence `ℓ_m → ∞` with `k_m = ⌈ℓ_m^ν⌉`, `r_m = log k_m`,
   `s_m = ⌊τ log₂ k_m⌋`, `a_m = ⌊B log₂ k_m⌋` (`τ < B`), and subpower `t_m = o(log ℓ_m)`, proves
   eventual `t_m < s_m < a_m`, `Nat.Coprime (2 ^ s_m) ℓ_m`, eventual packet mass bound
   `k_m^(-3/8) ≤ 2^(-s_m n^2) / degE`, and exact limits:
   `log |q R_m| / r_m → 2 d τ`, `log |B₁_m| / r_m → 2 τ`, and `(s_m - t_m) log 2 / r_m → τ < 1`. -/

/-! #### Part 1: Concrete Wire Subgroups, Coprime Trivial Intersection, and Split Quotient -/

/-- `scaleEmbed d N hdN` is injective whenever `0 < N` and `d ∣ N`. -/
theorem scaleEmbed_injective {d N : ℕ} (hN : 0 < N) (hdN : d ∣ N) :
    Function.Injective (scaleEmbed d N hdN) := by
  have hd_pos : 0 < d := Nat.pos_of_dvd_of_pos hdN hN
  have : NeZero d := ⟨hd_pos.ne'⟩
  have : NeZero N := ⟨hN.ne'⟩
  have hq_pos : 0 < N / d := Nat.div_pos (Nat.le_of_dvd hN hdN) hd_pos
  rw [injective_iff_map_eq_zero]
  intro x hx
  change ((N / d : ℕ) : ZMod N) * (x.val : ZMod N) = 0 at hx
  have hcast : (((N / d) * x.val : ℕ) : ZMod N) = 0 := by simpa [Nat.cast_mul] using hx
  have hdvd : N ∣ (N / d) * x.val := (ZMod.natCast_eq_zero_iff _ N).mp hcast
  have hmul_dvd : (N / d) * d ∣ (N / d) * x.val := by rwa [Nat.div_mul_cancel hdN]
  have hd_dvd_x : d ∣ x.val := (Nat.mul_dvd_mul_iff_left hq_pos).mp hmul_dvd
  have hx_lt : x.val < d := ZMod.val_lt x
  have hx0 : x.val = 0 := Nat.eq_zero_of_dvd_of_lt hd_dvd_x hx_lt
  rw [← ZMod.natCast_zmod_val x, hx0, Nat.cast_zero]

/-- Every image of `scaleEmbed d N hdN` is annihilated by `d`. -/
theorem scaleEmbed_nsmul_eq_zero {d N : ℕ} (hdN : d ∣ N) (x : ZMod d) :
    d • scaleEmbed d N hdN x = 0 := by
  change d • (((N / d : ℕ) : ZMod N) * (x.val : ZMod N)) = 0
  rw [nsmul_eq_mul, ← mul_assoc, ← Nat.cast_mul, Nat.mul_div_cancel' hdN, ZMod.natCast_self,
    zero_mul]

/-- Coprime torsion trivial intersection and quotient isomorphism (`v1` lines 2026–2036):
If `Δ_emb` is `ℓ`-torsion (`∀ x ∈ Δ_emb, ℓ • x = 0`), `R'` is `m`-torsion (`∀ y ∈ R', m • y = 0`),
and `Nat.Coprime m ℓ`, then `Δ_emb ⊓ R' = ⊥`, the quotient map `q : A →+ A ⧸ Δ_emb` restricts
to an isomorphism `R' ≃+ R'.map q`, and `Nat.card (R'.map q) = Nat.card R'`. -/
theorem coprime_torsion_inf_bot_and_quot_equiv
    {A : Type*} [AddCommGroup A] (Δ_emb R' : AddSubgroup A) {m ℓ : ℕ}
    (hcop : Nat.Coprime m ℓ)
    (hΔ_tor : ∀ x ∈ Δ_emb, ℓ • x = 0)
    (hR_tor : ∀ y ∈ R', m • y = 0) :
    Δ_emb ⊓ R' = ⊥ ∧
    Nonempty (R' ≃+ R'.map (QuotientAddGroup.mk' Δ_emb)) ∧
    Nat.card (R'.map (QuotientAddGroup.mk' Δ_emb)) = Nat.card R' := by
  have hinf : Δ_emb ⊓ R' = ⊥ := by
    rw [eq_bot_iff]
    intro x ⟨hxΔ, hxR⟩
    change x = 0
    have h1 : (m : ℤ) • x = 0 := by
      rw [natCast_zsmul]; exact hR_tor x hxR
    have h2 : (ℓ : ℤ) • x = 0 := by
      rw [natCast_zsmul]; exact hΔ_tor x hxΔ
    have hbez : (m : ℤ) * Nat.gcdA m ℓ + (ℓ : ℤ) * Nat.gcdB m ℓ = 1 := by
      have hg := Nat.gcd_eq_gcd_ab m ℓ
      rw [hcop.gcd_eq_one, Nat.cast_one] at hg
      linarith
    calc x = (1 : ℤ) • x := (one_zsmul x).symm
      _ = ((m : ℤ) * Nat.gcdA m ℓ + (ℓ : ℤ) * Nat.gcdB m ℓ) • x := by rw [hbez]
      _ = (Nat.gcdA m ℓ) • ((m : ℤ) • x) + (Nat.gcdB m ℓ) • ((ℓ : ℤ) • x) := by
          rw [add_zsmul, mul_comm (m : ℤ), mul_comm (ℓ : ℤ), mul_zsmul, mul_zsmul]
      _ = 0 := by rw [h1, h2, smul_zero, smul_zero, add_zero]
  let q : A →+ A ⧸ Δ_emb := QuotientAddGroup.mk' Δ_emb
  let f : R' →+ R'.map q :=
    { toFun := fun y => ⟨q y.1, ⟨y.1, y.2, rfl⟩⟩
      map_zero' := by ext; simp
      map_add' := fun a b => by ext; simp }
  have hf_inj : Function.Injective f := by
    rw [injective_iff_map_eq_zero]
    intro y hy
    have hq0 : q y.1 = 0 := congrArg Subtype.val hy
    have hyΔ : y.1 ∈ Δ_emb := (QuotientAddGroup.eq_zero_iff y.1).mp hq0
    have hy0 : y.1 ∈ (Δ_emb ⊓ R' : AddSubgroup A) := ⟨hyΔ, y.2⟩
    rw [hinf, AddSubgroup.mem_bot] at hy0
    exact Subtype.ext hy0
  have hf_surj : Function.Surjective f := by
    rintro ⟨_, ⟨y, hy, rfl⟩⟩
    exact ⟨⟨y, hy⟩, rfl⟩
  let e : R' ≃+ R'.map q := AddEquiv.ofBijective f ⟨hf_inj, hf_surj⟩
  exact ⟨hinf, ⟨e⟩, (Nat.card_congr e.toEquiv).symm⟩

/-- Whenever `Nat.Coprime D_adapt (2 ^ s)` (in particular for a saturated unimodular completion
`D_adapt = 1`, `v1` lines 1938–1944 & 2001–2005), `dyadicAdaptedEmbed` is injective, its range
`R_emb` is `2^s`-torsion, and `Nat.card R_emb = 2 ^ (2 * d * s)`. -/
theorem dyadicAdaptedEmbed_inj_and_card
    {d n s N : ℕ} (hN : 0 < N) (hsN : 2 ^ s ∣ N)
    (D_adapt : ℕ) (hcop2 : Nat.Coprime D_adapt (2 ^ s))
    (b colVecZ : Fin d → (Fin n → ℤ))
    (hdual : ∀ k j : Fin d,
      Finset.univ.sum (fun i : Fin n => colVecZ k i * b j i) =
        if k = j then (D_adapt : ℤ) else 0) :
    Function.Injective (dyadicAdaptedEmbed hsN b) ∧
    (∀ y ∈ (dyadicAdaptedEmbed hsN b).range, (2 ^ s) • y = 0) ∧
    Nat.card (dyadicAdaptedEmbed hsN b).range = 2 ^ (2 * d * s) := by
  have hs_pos : 0 < 2 ^ s := Nat.pow_pos Nat.zero_lt_two
  have : NeZero (2 ^ s) := ⟨hs_pos.ne'⟩
  have hcoord := adaptedCoordModN_injOn_container hs_pos D_adapt hcop2 b colVecZ hdual
  have hinj_one : ∀ u : Fin d → ZMod (2 ^ s),
      (∀ i : Fin n, Finset.univ.sum (fun k : Fin d => scaleEmbed (2 ^ s) N hsN (u k) * (b k i : ZMod N)) = 0) →
      u = 0 := by
    intro u hu
    have hfactor : ∀ i : Fin n,
        scaleEmbed (2 ^ s) N hsN (Finset.univ.sum fun k : Fin d => u k * (b k i : ZMod (2 ^ s))) = 0 := by
      intro i
      have hcomm : ∀ (z : ℤ) (a : ZMod (2 ^ s)),
          scaleEmbed (2 ^ s) N hsN (a * (z : ZMod (2 ^ s))) = scaleEmbed (2 ^ s) N hsN a * (z : ZMod N) := by
        intro z a
        have h1 : a * (z : ZMod (2 ^ s)) = z • a := by rw [zsmul_eq_mul, mul_comm]
        have h2 : scaleEmbed (2 ^ s) N hsN a * (z : ZMod N) = z • scaleEmbed (2 ^ s) N hsN a := by
          rw [zsmul_eq_mul, mul_comm]
        rw [h1, h2, map_zsmul]
      rw [map_sum]
      simp_rw [hcomm]
      exact hu i
    have hmod : ∀ i : Fin n,
        Finset.univ.sum (fun k : Fin d => u k * (b k i : ZMod (2 ^ s))) = 0 := fun i =>
      scaleEmbed_injective hN hsN ((hfactor i).trans (map_zero _).symm)
    -- Apply `adaptedCoordModN` using `hdual`
    let invD : ZMod (2 ^ s) := (ZMod.unitOfCoprime D_adapt hcop2 : (ZMod (2 ^ s))ˣ)⁻¹
    have hinv_mul : invD * (D_adapt : ZMod (2 ^ s)) = 1 := by
      let uu : (ZMod (2 ^ s))ˣ := ZMod.unitOfCoprime D_adapt hcop2
      have huu : (uu : ZMod (2 ^ s)) = (D_adapt : ZMod (2 ^ s)) := ZMod.coe_unitOfCoprime D_adapt hcop2
      change (uu⁻¹ : (ZMod (2 ^ s))ˣ).val * (D_adapt : ZMod (2 ^ s)) = 1
      rw [← huu]
      exact uu.inv_val
    ext j
    have hsum0 : Finset.univ.sum (fun i : Fin n =>
        invD * (colVecZ j i : ZMod (2 ^ s)) *
          (Finset.univ.sum fun k : Fin d => u k * (b k i : ZMod (2 ^ s)))) = 0 := by
      refine Finset.sum_eq_zero fun i _ => by rw [hmod i, mul_zero]
    have hrearr :
        (Finset.univ.sum fun i : Fin n =>
          invD * (colVecZ j i : ZMod (2 ^ s)) *
            (Finset.univ.sum fun k : Fin d => u k * (b k i : ZMod (2 ^ s)))) = u j := by
      simp_rw [Finset.mul_sum]
      rw [Finset.sum_comm]
      have hinner : ∀ k : Fin d,
          (Finset.univ.sum fun i : Fin n =>
            invD * (colVecZ j i : ZMod (2 ^ s)) * (u k * (b k i : ZMod (2 ^ s)))) =
          u k * (if j = k then 1 else 0) := by
        intro k
        have hpull :
            (Finset.univ.sum fun i : Fin n =>
              invD * (colVecZ j i : ZMod (2 ^ s)) * (u k * (b k i : ZMod (2 ^ s)))) =
            u k * (invD * ((Finset.univ.sum fun i : Fin n => colVecZ j i * b k i : ℤ) : ZMod (2 ^ s))) := by
          rw [Int.cast_sum, Finset.mul_sum, Finset.mul_sum]
          refine Finset.sum_congr rfl fun i _ => by push_cast; ring
        rw [hpull, hdual j k]
        by_cases hjk : j = k
        · simp [hjk, hinv_mul]
        · simp [hjk]
      simp_rw [hinner]
      simp
    rw [hrearr] at hsum0
    exact hsum0
  have hinj : Function.Injective (dyadicAdaptedEmbed hsN b) := by
    rw [injective_iff_map_eq_zero]
    intro ⟨u₁, u₂⟩ hu
    have h1 : ∀ i, Finset.univ.sum (fun k : Fin d => scaleEmbed (2 ^ s) N hsN (u₁ k) * (b k i : ZMod N)) = 0 :=
      fun i => congrFun (congrArg Prod.fst hu) i
    have h2 : ∀ i, Finset.univ.sum (fun k : Fin d => scaleEmbed (2 ^ s) N hsN (u₂ k) * (b k i : ZMod N)) = 0 :=
      fun i => congrFun (congrArg Prod.snd hu) i
    exact Prod.ext (hinj_one u₁ h1) (hinj_one u₂ h2)
  have htor : ∀ y ∈ (dyadicAdaptedEmbed hsN b).range, (2 ^ s) • y = 0 := by
    rintro _ ⟨u, rfl⟩
    ext i
    · change (2 ^ s) • (Finset.univ.sum fun k : Fin d =>
        scaleEmbed (2 ^ s) N hsN (u.1 k) * (b k i : ZMod N)) = 0
      rw [Finset.smul_sum]
      refine Finset.sum_eq_zero fun k _ => ?_
      rw [nsmul_eq_mul, ← mul_assoc, ← nsmul_eq_mul, scaleEmbed_nsmul_eq_zero, zero_mul]
    · change (2 ^ s) • (Finset.univ.sum fun k : Fin d =>
        scaleEmbed (2 ^ s) N hsN (u.2 k) * (b k i : ZMod N)) = 0
      rw [Finset.smul_sum]
      refine Finset.sum_eq_zero fun k _ => ?_
      rw [nsmul_eq_mul, ← mul_assoc, ← nsmul_eq_mul, scaleEmbed_nsmul_eq_zero, zero_mul]
  have hcard : Nat.card (dyadicAdaptedEmbed hsN b).range = 2 ^ (2 * d * s) := by
    let e := AddEquiv.ofBijective ((dyadicAdaptedEmbed hsN b).rangeRestrict)
      ⟨fun a b hab => hinj (congrArg Subtype.val hab), (dyadicAdaptedEmbed hsN b).rangeRestrict_surjective⟩
    rw [← Nat.card_congr e.toEquiv, Nat.card_eq_fintype_card, Fintype.card_prod,
      Fintype.card_fun, ZMod.card, Fintype.card_fin, ← pow_add, ← pow_mul]
    congr 1
    ring
  exact ⟨hinj, htor, hcard⟩

/-! #### Part 2: Translated-Packet Factorization `lam_bar ∘ i' = j₁ ∘ f₁` and Exact `B₁` Order -/

/-- Every element of `deltaEmbed hℓN Δ` is `ℓ`-torsion. -/
theorem deltaEmbed_torsion {n ℓ N : ℕ} (hℓN : ℓ ∣ N)
    (Δ : Submodule (ZMod ℓ) (Fin n → ZMod ℓ)) :
    ∀ x ∈ deltaEmbed hℓN Δ, ℓ • x = 0 := by
  rintro _ ⟨w₁, _, w₂, _, rfl⟩
  ext i
  · exact scaleEmbed_nsmul_eq_zero hℓN (w₁ i)
  · exact scaleEmbed_nsmul_eq_zero hℓN (w₂ i)

/-- **Quotient descent of `λ^{\oplus 2}` (`v1` lines 2108–2111):**
If `evalLinearMod ℓ lam` vanishes on `Δ`, then `lamWireHom lam` vanishes on `deltaEmbed hℓN Δ`
and descends to `lam_bar : (WireAmbient n N ⧸ deltaEmbed hℓN Δ) →+ (ZMod N × ZMod N)` with
`lamWireHom lam = lam_bar.comp (QuotientAddGroup.mk' (deltaEmbed hℓN Δ))`. -/
theorem lamWireHom_descends_delta {n ℓ N : ℕ} (hℓN : ℓ ∣ N)
    (lam : (Fin n → ℤ) →ₗ[ℤ] ℤ)
    (Δ : Submodule (ZMod ℓ) (Fin n → ZMod ℓ))
    (hΔ_kill : ∀ w ∈ Δ, evalLinearMod ℓ lam w = 0) :
    ∃ lam_bar : (WireAmbient n N ⧸ deltaEmbed hℓN Δ) →+ (ZMod N × ZMod N),
      lamWireHom lam = lam_bar.comp (QuotientAddGroup.mk' (deltaEmbed hℓN Δ)) := by
  have hker : deltaEmbed hℓN Δ ≤ (lamWireHom lam).ker := by
    rintro _ ⟨w₁, hw₁, w₂, hw₂, rfl⟩
    rw [AddMonoidHom.mem_ker]
    have hone : ∀ w ∈ Δ,
        Finset.univ.sum (fun i : Fin n =>
          (lam (Pi.single i 1) : ZMod N) * scaleEmbed ℓ N hℓN (w i)) = 0 := by
      intro w hw
      have hcomm : ∀ (z : ℤ) (a : ZMod ℓ),
          (z : ZMod N) * scaleEmbed ℓ N hℓN a = scaleEmbed ℓ N hℓN ((z : ZMod ℓ) * a) := by
        intro z a
        have h1 : (z : ZMod N) * scaleEmbed ℓ N hℓN a = z • scaleEmbed ℓ N hℓN a := by
          rw [zsmul_eq_mul]
        have h2 : (z : ZMod ℓ) * a = z • a := by rw [zsmul_eq_mul]
        rw [h1, h2, map_zsmul]
      simp_rw [hcomm, ← map_sum]
      have hkill := hΔ_kill w hw
      unfold evalLinearMod at hkill
      rw [hkill, map_zero]
    exact Prod.ext (hone w₁ hw₁) (hone w₂ hw₂)
  refine ⟨QuotientAddGroup.lift (deltaEmbed hℓN Δ) (lamWireHom lam) (fun x hx => hker hx), ?_⟩
  ext x <;> rfl

/-- Single-copy translated evaluation map `(Fin d → ZMod (2^s)) →+ ZMod N` sending
`u ↦ scaleEmbed (2^s) N hsN (∑ h', u h' * red_{2^s}(c h'))` (`v1` line 2113). -/
noncomputable def translatedEvalOne {d s N : ℕ} (hsN : 2 ^ s ∣ N)
    (c : Fin d → ℤ_[2]) : (Fin d → ZMod (2 ^ s)) →+ ZMod N where
  toFun u := scaleEmbed (2 ^ s) N hsN
    (Finset.univ.sum fun h' : Fin d => u h' * PadicInt.toZModPow s (c h'))
  map_zero' := by simp
  map_add' u v := by
    simp only [Pi.add_apply, add_mul, Finset.sum_add_distrib, map_add]

/-- **Exact translated-packet image & kernel cardinality (`v1` lines 2112–2123):**
If `0 < N`, `2^s ∣ N`, `t < s`, every `c h'` is divisible by `2^t` in `ℤ_[2]`, and some `c h₀`
is NOT divisible by `2^(t + 1)` in `ℤ_[2]`, then:
1. The exact range of `translatedEvalOne hsN c` is `lowDigitSubgroupOne s t N`, of cardinality `2^(s - t)`.
2. On BOTH copies (`translatedEvalTwo : (Fin d → ZMod (2^s))^2 →+ ZMod N × ZMod N`), the exact
   range is `B₁ = lowDigitSubgroupOne s t N × lowDigitSubgroupOne s t N`, with:
   - `Nat.card B₁ = 2 ^ (2 * (s - t))`,
   - `Nat.card (translatedEvalTwo.ker) = 2 ^ (2 * d * s - 2 * (s - t))`. -/
theorem translatedEval_range_and_cards
    {d s t N : ℕ} (hN : 0 < N) (hsN : 2 ^ s ∣ N) (hts : t < s)
    (c : Fin d → ℤ_[2])
    (hdvd_all : ∀ h' : Fin d, (2 : ℤ_[2]) ^ t ∣ c h')
    (hndvd_ex : ∃ h₀ : Fin d, ¬ ((2 : ℤ_[2]) ^ (t + 1) ∣ c h₀)) :
    (translatedEvalOne hsN c).range = lowDigitSubgroupOne s t N ∧
    Nat.card (lowDigitSubgroupOne s t N) = 2 ^ (s - t) ∧
    (let fTwo : ((Fin d → ZMod (2 ^ s)) × (Fin d → ZMod (2 ^ s))) →+ (ZMod N × ZMod N) :=
      AddMonoidHom.prodMap (translatedEvalOne hsN c) (translatedEvalOne hsN c)
     fTwo.range = (lowDigitSubgroupOne s t N).prod (lowDigitSubgroupOne s t N) ∧
     Nat.card fTwo.range = 2 ^ (2 * (s - t)) ∧
     Nat.card fTwo.ker = 2 ^ (2 * d * s - 2 * (s - t))) := by
  have hs_pos : 0 < 2 ^ s := Nat.pow_pos Nat.zero_lt_two
  have hst_pos : 0 < 2 ^ (s - t) := Nat.pow_pos Nat.zero_lt_two
  have hst_dvd_s : 2 ^ (s - t) ∣ 2 ^ s := Nat.pow_dvd_pow 2 (Nat.sub_le s t)
  have hst_dvd_N : 2 ^ (s - t) ∣ N := hst_dvd_s.trans hsN
  have hdiv_eq : (N / 2 ^ s) * 2 ^ t = N / 2 ^ (s - t) := by
    apply Nat.eq_of_mul_eq_mul_right hst_pos
    calc (N / 2 ^ s) * 2 ^ t * 2 ^ (s - t)
        = (N / 2 ^ s) * (2 ^ t * 2 ^ (s - t)) := by ring
      _ = (N / 2 ^ s) * 2 ^ s := by rw [← pow_add, Nat.add_sub_cancel' (le_of_lt hts)]
      _ = N := Nat.div_mul_cancel hsN
      _ = (N / 2 ^ (s - t)) * 2 ^ (s - t) := (Nat.div_mul_cancel hst_dvd_N).symm
  have hscale_2t : ∀ a : ZMod (2 ^ s),
      scaleEmbed (2 ^ s) N hsN ((2 : ZMod (2 ^ s)) ^ t * a) =
      ((a.val : ℕ) : ZMod N) * ((N / 2 ^ (s - t) : ℕ) : ZMod N) := by
    intro a
    have hmul : (2 : ZMod (2 ^ s)) ^ t * a = ((2 ^ t : ℕ) : ZMod (2 ^ s)) * a := by push_cast; rfl
    have hsmul : ((2 ^ t : ℕ) : ZMod (2 ^ s)) * a = (2 ^ t) • a := by rw [nsmul_eq_mul]
    rw [hmul, hsmul, map_nsmul]
    change (2 ^ t) • (((N / 2 ^ s : ℕ) : ZMod N) * (a.val : ZMod N)) = _
    rw [nsmul_eq_mul, ← mul_assoc, ← Nat.cast_mul, mul_comm (2 ^ t), hdiv_eq, mul_comm]
  -- (1) Range equality `(translatedEvalOne hsN c).range = lowDigitSubgroupOne s t N`
  have hrange_one : (translatedEvalOne hsN c).range = lowDigitSubgroupOne s t N := by
    apply le_antisymm
    · rintro _ ⟨u, rfl⟩
      choose q hq using hdvd_all
      have hsum_eq :
          (Finset.univ.sum fun h' : Fin d => u h' * PadicInt.toZModPow s (c h')) =
          (2 : ZMod (2 ^ s)) ^ t *
            (Finset.univ.sum fun h' : Fin d => u h' * PadicInt.toZModPow s (q h')) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun h' _ => ?_
        rw [hq h', map_mul, map_pow, map_ofNat]
        ring
      change scaleEmbed (2 ^ s) N hsN _ ∈ lowDigitSubgroupOne s t N
      rw [hsum_eq, hscale_2t]
      let a := Finset.univ.sum fun h' : Fin d => u h' * PadicInt.toZModPow s (q h')
      refine ⟨(a.val : ℤ), ?_⟩
      dsimp only
      rw [zsmul_eq_mul, Int.cast_natCast]
    · obtain ⟨h₀, hh₀_ndvd⟩ := hndvd_ex
      obtain ⟨u₀, hu₀⟩ := hdvd_all h₀
      -- `u₀ : ℤ_[2]` is NOT divisible by `2`, hence `PadicInt.toZModPow s u₀` is a unit in `ZMod (2^s)`!
      have hu₀_not2 : ¬ ((2 : ℤ_[2]) ∣ u₀) := by
        intro h2
        obtain ⟨w, rfl⟩ := h2
        apply hh₀_ndvd
        refine ⟨w, ?_⟩
        rw [hu₀, pow_succ, mul_assoc]
      have hu₀_odd : ¬ (2 ∣ (PadicInt.toZModPow s u₀).val) := by
        intro h2v
        apply hu₀_not2
        have hs1 : 1 ≤ s := by omega
        have hcomp := PadicInt.zmod_cast_comp_toZModPow (p := 2) 1 s hs1
        have hpow_eq : PadicInt.toZModPow 1 u₀ = 0 := by
          have h1 := RingHom.congr_fun hcomp u₀
          rw [← h1, RingHom.comp_apply, zmod_castHom_eq_val_cast hs_pos (pow_dvd_pow 2 hs1)]
          exact (ZMod.natCast_eq_zero_iff _ (2 ^ 1)).mpr (by simpa using h2v)
        have hmem : u₀ ∈ Ideal.span {((2 : ℕ) : ℤ_[2]) ^ 1} := by
          rw [← PadicInt.ker_toZModPow 1, RingHom.mem_ker]
          exact hpow_eq
        simpa [Ideal.mem_span_singleton] using hmem
      have hcop_u₀ : Nat.Coprime (PadicInt.toZModPow s u₀).val (2 ^ s) := by
        exact ((Nat.prime_two.coprime_iff_not_dvd.mpr hu₀_odd).symm).pow_right s
      have hunit : IsUnit (PadicInt.toZModPow s u₀) := by
        have : NeZero (2 ^ s) := ⟨hs_pos.ne'⟩
        rw [← ZMod.natCast_zmod_val (PadicInt.toZModPow s u₀)]
        exact (ZMod.isUnit_iff_coprime _ _).mpr hcop_u₀
      obtain ⟨v₀, hv₀⟩ := hunit
      rintro _ ⟨m, rfl⟩
      -- Choose `u = Pi.single h₀ ((m : ZMod (2^s)) * v₀⁻¹)`
      let a : ZMod (2 ^ s) := (m : ZMod (2 ^ s))
      let uVec : Fin d → ZMod (2 ^ s) :=
        Pi.single (M := fun _ : Fin d => ZMod (2 ^ s)) h₀ (a * (v₀⁻¹ : (ZMod (2 ^ s))ˣ).val)
      refine ⟨uVec, ?_⟩
      change scaleEmbed (2 ^ s) N hsN
        (Finset.univ.sum fun h' : Fin d => uVec h' * PadicInt.toZModPow s (c h')) =
        m • ((N / 2 ^ (s - t) : ℕ) : ZMod N)
      have hsingle :
          (Finset.univ.sum fun h' : Fin d => uVec h' * PadicInt.toZModPow s (c h')) =
          (2 : ZMod (2 ^ s)) ^ t * a := by
        rw [Finset.sum_eq_single h₀]
        · simp only [uVec, Pi.single_eq_same, hu₀, map_mul, map_pow, map_ofNat]
          rw [← hv₀]
          calc a * (v₀⁻¹ : (ZMod (2 ^ s))ˣ).val * ((2 : ZMod (2 ^ s)) ^ t * (v₀ : ZMod (2 ^ s)))
              = (2 : ZMod (2 ^ s)) ^ t * a * ((v₀⁻¹ : (ZMod (2 ^ s))ˣ).val * v₀.val) := by ring
            _ = (2 : ZMod (2 ^ s)) ^ t * a * 1 := by rw [Units.inv_mul]
            _ = (2 : ZMod (2 ^ s)) ^ t * a := mul_one _
        · intro h' _ hh'; simp [uVec, Pi.single_eq_of_ne hh']
        · intro hh; exact absurd (Finset.mem_univ h₀) hh
      rw [hsingle, hscale_2t]
      have hcast_a : ((a.val : ℕ) : ZMod N) * ((N / 2 ^ (s - t) : ℕ) : ZMod N) =
          m • ((N / 2 ^ (s - t) : ℕ) : ZMod N) := by
        have : NeZero (2 ^ s) := ⟨hs_pos.ne'⟩
        have hmod : ((a.val : ℤ) : ZMod (2 ^ (s - t))) = (m : ZMod (2 ^ (s - t))) := by
          have h1 : ZMod.castHom hst_dvd_s (ZMod (2 ^ (s - t))) a = (m : ZMod (2 ^ (s - t))) := by
            simp [a]
          rw [zmod_castHom_eq_val_cast hs_pos hst_dvd_s] at h1
          simpa using h1
        have hdvd_diff : ((2 ^ (s - t) : ℕ) : ℤ) ∣ ((a.val : ℤ) - m) := by
          rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
          simpa using sub_eq_zero.mpr hmod
        obtain ⟨q, hq⟩ := hdvd_diff
        have hNmul : ((2 ^ (s - t) : ℕ) : ℤ) * ((N / 2 ^ (s - t) : ℕ) : ℤ) = (N : ℤ) := by
          exact_mod_cast Nat.mul_div_cancel' hst_dvd_N
        have hval_eq : (a.val : ℤ) = m + ((2 ^ (s - t) : ℕ) : ℤ) * q := by
          have : (a.val : ℤ) - m = ((2 ^ (s - t) : ℕ) : ℤ) * q := hq
          linarith
        have heq_int : (a.val : ℤ) * ((N / 2 ^ (s - t) : ℕ) : ℤ) =
            m * ((N / 2 ^ (s - t) : ℕ) : ℤ) + q * (N : ℤ) := by
          rw [hval_eq]
          calc (m + ((2 ^ (s - t) : ℕ) : ℤ) * q) * ((N / 2 ^ (s - t) : ℕ) : ℤ)
              = m * ((N / 2 ^ (s - t) : ℕ) : ℤ) +
                q * (((2 ^ (s - t) : ℕ) : ℤ) * ((N / 2 ^ (s - t) : ℕ) : ℤ)) := by ring
            _ = m * ((N / 2 ^ (s - t) : ℕ) : ℤ) + q * (N : ℤ) := by rw [hNmul]
        have hcastN := congrArg (fun z : ℤ => (z : ZMod N)) heq_int
        simp only [Int.cast_mul, Int.cast_add, Int.cast_natCast, ZMod.natCast_self, mul_zero,
          add_zero] at hcastN
        simpa [zsmul_eq_mul] using hcastN
      exact hcast_a
  -- (2) Exact cardinality `Nat.card (lowDigitSubgroupOne s t N) = 2 ^ (s - t)`
  have hcard_one : Nat.card (lowDigitSubgroupOne s t N) = 2 ^ (s - t) := by
    have : NeZero (2 ^ (s - t)) := ⟨hst_pos.ne'⟩
    have hrange_emb : (scaleEmbed (2 ^ (s - t)) N hst_dvd_N).range = lowDigitSubgroupOne s t N := by
      ext y
      simp only [AddMonoidHom.mem_range, lowDigitSubgroupOne, AddSubgroup.mem_zmultiples_iff]
      constructor
      · rintro ⟨x, rfl⟩
        exact ⟨(x.val : ℤ), by simp [scaleEmbed, zsmul_eq_mul, mul_comm]⟩
      · rintro ⟨m, rfl⟩
        refine ⟨(m : ZMod (2 ^ (s - t))), ?_⟩
        change ((N / 2 ^ (s - t) : ℕ) : ZMod N) * (((m : ZMod (2 ^ (s - t))).val : ℕ) : ZMod N) =
          m • ((N / 2 ^ (s - t) : ℕ) : ZMod N)
        have hdvd_m : ((2 ^ (s - t) : ℕ) : ℤ) ∣ (((m : ZMod (2 ^ (s - t))).val : ℤ) - m) := by
          rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
          push_cast
          rw [ZMod.natCast_zmod_val, sub_self]
        obtain ⟨q, hq⟩ := hdvd_m
        have hNmul : ((2 ^ (s - t) : ℕ) : ℤ) * ((N / 2 ^ (s - t) : ℕ) : ℤ) = (N : ℤ) := by
          exact_mod_cast Nat.mul_div_cancel' hst_dvd_N
        have hval_eq : (((m : ZMod (2 ^ (s - t))).val : ℕ) : ℤ) =
            m + ((2 ^ (s - t) : ℕ) : ℤ) * q := by
          have : (((m : ZMod (2 ^ (s - t))).val : ℤ) - m) = ((2 ^ (s - t) : ℕ) : ℤ) * q := hq
          linarith
        have heq_int : ((N / 2 ^ (s - t) : ℕ) : ℤ) * (((m : ZMod (2 ^ (s - t))).val : ℕ) : ℤ) =
            m * ((N / 2 ^ (s - t) : ℕ) : ℤ) + q * (N : ℤ) := by
          rw [hval_eq]
          calc ((N / 2 ^ (s - t) : ℕ) : ℤ) * (m + ((2 ^ (s - t) : ℕ) : ℤ) * q)
              = m * ((N / 2 ^ (s - t) : ℕ) : ℤ) +
                q * (((2 ^ (s - t) : ℕ) : ℤ) * ((N / 2 ^ (s - t) : ℕ) : ℤ)) := by ring
            _ = m * ((N / 2 ^ (s - t) : ℕ) : ℤ) + q * (N : ℤ) := by rw [hNmul]
        have hcastN := congrArg (fun z : ℤ => (z : ZMod N)) heq_int
        simp only [Int.cast_mul, Int.cast_add, Int.cast_natCast, ZMod.natCast_self, mul_zero,
          add_zero] at hcastN
        simpa [zsmul_eq_mul] using hcastN
    rw [← hrange_emb]
    let e := AddEquiv.ofBijective ((scaleEmbed (2 ^ (s - t)) N hst_dvd_N).rangeRestrict)
      ⟨fun a b hab => scaleEmbed_injective hN hst_dvd_N (congrArg Subtype.val hab),
       (scaleEmbed (2 ^ (s - t)) N hst_dvd_N).rangeRestrict_surjective⟩
    rw [← Nat.card_congr e.toEquiv, Nat.card_eq_fintype_card, ZMod.card]
  -- (3) Two-copy range, image cardinality, and kernel cardinality
  refine ⟨hrange_one, hcard_one, ?_⟩
  intro fTwo
  have hrange_two : fTwo.range = (lowDigitSubgroupOne s t N).prod (lowDigitSubgroupOne s t N) := by
    ext ⟨y₁, y₂⟩
    simp only [AddMonoidHom.mem_range, AddSubgroup.mem_prod, ← hrange_one]
    constructor
    · rintro ⟨⟨u₁, u₂⟩, h⟩
      exact ⟨⟨u₁, congrArg Prod.fst h⟩, ⟨u₂, congrArg Prod.snd h⟩⟩
    · rintro ⟨⟨u₁, h1⟩, ⟨u₂, h2⟩⟩
      exact ⟨(u₁, u₂), Prod.ext h1 h2⟩
  have hcard_two : Nat.card fTwo.range = 2 ^ (2 * (s - t)) := by
    rw [hrange_two]
    let e : ((lowDigitSubgroupOne s t N).prod (lowDigitSubgroupOne s t N)) ≃
        (lowDigitSubgroupOne s t N) × (lowDigitSubgroupOne s t N) :=
      { toFun := fun p => (⟨p.1.1, p.2.1⟩, ⟨p.1.2, p.2.2⟩)
        invFun := fun p => ⟨(p.1.1, p.2.1), ⟨p.1.2, p.2.2⟩⟩
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl }
    rw [Nat.card_congr e, Nat.card_prod, hcard_one, ← pow_add, two_mul]
  have hcard_ker : Nat.card fTwo.ker = 2 ^ (2 * d * s - 2 * (s - t)) := by
    have : NeZero (2 ^ s) := ⟨hs_pos.ne'⟩
    have hmul : Nat.card fTwo.ker * Nat.card fTwo.range =
        Nat.card ((Fin d → ZMod (2 ^ s)) × (Fin d → ZMod (2 ^ s))) := by
      have hq := AddSubgroup.card_mul_index fTwo.ker
      have heq : fTwo.ker.index = Nat.card fTwo.range := by
        rw [AddSubgroup.index_eq_card]
        exact Nat.card_congr (QuotientAddGroup.quotientKerEquivRange fTwo).toEquiv
      rwa [heq] at hq
    have hdom : Nat.card ((Fin d → ZMod (2 ^ s)) × (Fin d → ZMod (2 ^ s))) = 2 ^ (2 * d * s) := by
      rw [Nat.card_eq_fintype_card, Fintype.card_prod, Fintype.card_fun, ZMod.card, Fintype.card_fin,
        ← pow_add, ← pow_mul]
      congr 1; ring
    rw [hdom, hcard_two] at hmul
    have hd_pos : 1 ≤ d := by
      obtain ⟨h₀, _⟩ := hndvd_ex
      exact Nat.pos_of_ne_zero (by have := h₀.isLt; omega)
    have hle : 2 * (s - t) ≤ 2 * d * s := by
      have h1 : s - t ≤ s := Nat.sub_le s t
      have h2 : s ≤ d * s := Nat.le_mul_of_pos_left s hd_pos
      nlinarith
    have hpow_split : 2 ^ (2 * d * s) = 2 ^ (2 * d * s - 2 * (s - t)) * 2 ^ (2 * (s - t)) := by
      rw [← pow_add, Nat.sub_add_cancel hle]
    rw [hpow_split] at hmul
    exact Nat.eq_of_mul_eq_mul_right (Nat.pow_pos Nat.zero_lt_two) hmul
  exact ⟨hrange_two, hcard_two, hcard_ker⟩

/-! #### Part 3: Full Comparison-Sequence Asymptotic Limits (`v1` lines 1973–2024, 2116–2120) -/

/-- **Full Comparison-Sequence Parameter & Size Limits (`v1` lines 1973–2024, 2116–2120):**
Along any unbounded prime sequence `ℓSeq m → ∞` with `k_m = ⌈(ℓSeq m)^ν⌉`, `r_m = log k_m`,
`s_m = ⌊τ log₂ k_m⌋`, `a_m = ⌊B_res log₂ k_m⌋` (`0 < τ < B_res`, `τ * (4 * n^2) < 1`), and
subpower shallow displacement `t_m` (`∀ δ > 0`, eventually `t_m ≤ c + δ log₂ ℓ_m`):
PROVES across the ENTIRE comparison sequence `m → ∞` (not just one isolated index):
1. Eventual `t_m < s_m < a_m` and `Nat.Coprime (2 ^ s_m) (ℓSeq m)`;
2. Eventual packet mass bound `k_m ^ (-1/2 + 1/8) ≤ 2 ^ (-(s_m * n^2)) / degE`;
3. Exact limiting hot size of `q(R_m)`: `(2 * d * s_m : ℝ) * log 2 / log k_m → 2 * d * τ`;
4. Exact limiting hot size of `B₁_m`: `(2 * (s_m - t_m) : ℝ) * log 2 / log k_m → 2 * τ`;
5. Low-digit condition: `((s_m - t_m : ℕ) : ℝ) * log 2 / log k_m → τ` (with `τ < 1` whenever `1 ≤ n`, since `τ * (4 * n^2) < 1`). -/
theorem lemma51_sequence_limits
    {d n degE c : ℕ} {ν τ B_res : ℝ}
    (hdegE : 0 < degE)
    (hν : 0 < ν) (hτ : 0 < τ) (hτB : τ < B_res)
    (hτ_n : τ * (4 * (n : ℝ) ^ 2) < 1)
    (ℓSeq : ℕ → ℕ) (hprime : ∀ m, Nat.Prime (ℓSeq m))
    (hℓ_unb : ∀ M : ℕ, ∃ m₀ : ℕ, ∀ m, m₀ ≤ m → M ≤ ℓSeq m)
    (tSeq : ℕ → ℕ)
    (ht_sub : ∀ δ : ℝ, 0 < δ → ∃ m₁ : ℕ, ∀ m, m₁ ≤ m →
      (tSeq m : ℝ) ≤ (c : ℝ) + δ * Real.logb 2 (ℓSeq m : ℝ)) :
    let kSeq : ℕ → ℝ := fun m => (Nat.ceil ((ℓSeq m : ℝ) ^ ν) : ℝ)
    let sSeq : ℕ → ℕ := fun m => Nat.floor (τ * Real.logb 2 (kSeq m))
    let aSeq : ℕ → ℕ := fun m => Nat.floor (B_res * Real.logb 2 (kSeq m))
    (∃ m₀ : ℕ, ∀ m, m₀ ≤ m →
      tSeq m < sSeq m ∧ sSeq m < aSeq m ∧ Nat.Coprime (2 ^ sSeq m) (ℓSeq m) ∧
      (kSeq m) ^ (-(1 : ℝ) / 2 + 1 / 8) ≤
        ((2 : ℝ) ^ (-((sSeq m * n ^ 2 : ℕ) : ℤ))) / (degE : ℝ)) ∧
    Filter.Tendsto (fun m => (2 * (d : ℝ) * (sSeq m : ℝ)) * Real.log 2 / Real.log (kSeq m))
      Filter.atTop (nhds (2 * (d : ℝ) * τ)) ∧
    Filter.Tendsto (fun m => (2 * ((sSeq m - tSeq m : ℕ) : ℝ)) * Real.log 2 / Real.log (kSeq m))
      Filter.atTop (nhds (2 * τ)) ∧
    Filter.Tendsto (fun m => ((sSeq m - tSeq m : ℕ) : ℝ) * Real.log 2 / Real.log (kSeq m))
      Filter.atTop (nhds τ) := by
  intro kSeq sSeq aSeq
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  -- Helper: `logb 2 (kSeq m) → +∞` as `m → ∞`
  have hlogb_k_unb : ∀ R : ℝ, ∃ m₀ : ℕ, ∀ m, m₀ ≤ m → R ≤ Real.logb 2 (kSeq m) := by
    intro R
    have htend : Filter.Tendsto (fun x : ℝ => x ^ ν) Filter.atTop Filter.atTop :=
      tendsto_rpow_atTop hν
    rw [Filter.tendsto_atTop_atTop] at htend
    obtain ⟨B, hB⟩ := htend (max 2 ((2 : ℝ) ^ R))
    obtain ⟨m₀, hm₀⟩ := hℓ_unb (Nat.ceil (max B 2))
    refine ⟨m₀, fun m hm => ?_⟩
    have hℓ_B : B ≤ (ℓSeq m : ℝ) := by
      have : max B 2 ≤ (ℓSeq m : ℝ) := (Nat.le_ceil _).trans (by exact_mod_cast hm₀ m hm)
      exact le_trans (le_max_left _ _) this
    have hpow_ge : max 2 ((2 : ℝ) ^ R) ≤ (ℓSeq m : ℝ) ^ ν := hB (ℓSeq m : ℝ) hℓ_B
    have hk_ge : (2 : ℝ) ^ R ≤ kSeq m :=
      (le_max_right _ _).trans (hpow_ge.trans (Nat.le_ceil _))
    have hlog := Real.logb_le_logb_of_le (b := 2) (by norm_num)
      (Real.rpow_pos_of_pos (by norm_num) R) hk_ge
    rwa [Real.logb_rpow (by norm_num : (0 : ℝ) < 2) (by norm_num : (2 : ℝ) ≠ 1)] at hlog
  -- Helper: `Real.logb 2 (ℓSeq m) ≤ (1 / ν) * Real.logb 2 (kSeq m)`
  have hlogb_ℓ_le_k : ∀ m, Real.logb 2 (ℓSeq m : ℝ) ≤ (1 / ν) * Real.logb 2 (kSeq m) := by
    intro m
    have hℓ_pos : (0 : ℝ) < (ℓSeq m : ℝ) := by exact_mod_cast (hprime m).pos
    have hpow_pos : 0 < (ℓSeq m : ℝ) ^ ν := Real.rpow_pos_of_pos hℓ_pos ν
    have h1 : Real.logb 2 ((ℓSeq m : ℝ) ^ ν) ≤ Real.logb 2 (kSeq m) :=
      Real.logb_le_logb_of_le (by norm_num) hpow_pos (Nat.le_ceil _)
    have h2 : Real.logb 2 ((ℓSeq m : ℝ) ^ ν) = ν * Real.logb 2 (ℓSeq m : ℝ) := by
      simp only [Real.logb, Real.log_rpow hℓ_pos, mul_div_assoc]
    rw [h2] at h1
    have hmul := mul_le_mul_of_nonneg_left h1 (le_of_lt (one_div_pos.mpr hν))
    have hcancel : (1 / ν) * (ν * Real.logb 2 (ℓSeq m : ℝ)) = Real.logb 2 (ℓSeq m : ℝ) := by
      field_simp [hν.ne']
    linarith
  -- Helper: `sSeq m / logb 2 (kSeq m) → τ`
  have hs_tendsto : Filter.Tendsto (fun m => (sSeq m : ℝ) / Real.logb 2 (kSeq m))
      Filter.atTop (nhds τ) := by
    rw [Metric.tendsto_atTop]
    intro ε hε
    obtain ⟨m₀, hm₀⟩ := hlogb_k_unb (max 2 (2 / ε))
    refine ⟨m₀, fun m hm => ?_⟩
    have hL : max 2 (2 / ε) ≤ Real.logb 2 (kSeq m) := hm₀ m hm
    have hL_pos : 0 < Real.logb 2 (kSeq m) := lt_of_lt_of_le (by norm_num) ((le_max_left _ _).trans hL)
    have hs_le : (sSeq m : ℝ) ≤ τ * Real.logb 2 (kSeq m) :=
      Nat.floor_le (mul_nonneg (le_of_lt hτ) (le_of_lt hL_pos))
    have hs_gt : τ * Real.logb 2 (kSeq m) - 1 < (sSeq m : ℝ) := Nat.sub_one_lt_floor _
    rw [Real.dist_eq, abs_lt]
    have hinv : 1 / Real.logb 2 (kSeq m) < ε := by
      have h2e : 2 / ε ≤ Real.logb 2 (kSeq m) := (le_max_right _ _).trans hL
      rw [div_lt_iff₀ hL_pos]
      have := (div_le_iff₀ hε).mp h2e
      linarith
    have hdiv_le : (sSeq m : ℝ) / Real.logb 2 (kSeq m) ≤ τ := by
      rw [div_le_iff₀ hL_pos]; exact hs_le
    have hdiv_gt : τ - 1 / Real.logb 2 (kSeq m) < (sSeq m : ℝ) / Real.logb 2 (kSeq m) := by
      rw [← mul_div_cancel_right₀ τ hL_pos.ne', ← sub_div]
      exact div_lt_div_of_pos_right hs_gt hL_pos
    constructor <;> linarith
  -- Helper: `tSeq m / logb 2 (kSeq m) → 0`
  have ht_tendsto : Filter.Tendsto (fun m => (tSeq m : ℝ) / Real.logb 2 (kSeq m))
      Filter.atTop (nhds 0) := by
    rw [Metric.tendsto_atTop]
    intro ε hε
    obtain ⟨m₁, hm₁⟩ := ht_sub (ν * (ε / 2)) (by positivity)
    obtain ⟨m₂, hm₂⟩ := hlogb_k_unb (max 2 (((c : ℝ) + 1) * (2 / ε)))
    refine ⟨max m₁ m₂, fun m hm => ?_⟩
    have hL : max 2 (((c : ℝ) + 1) * (2 / ε)) ≤ Real.logb 2 (kSeq m) :=
      hm₂ m ((le_max_right _ _).trans hm)
    have hL_pos : 0 < Real.logb 2 (kSeq m) := lt_of_lt_of_le (by norm_num) ((le_max_left _ _).trans hL)
    have ht_le : (tSeq m : ℝ) ≤ (c : ℝ) + (ν * (ε / 2)) * Real.logb 2 (ℓSeq m : ℝ) :=
      hm₁ m ((le_max_left _ _).trans hm)
    have ht_le2 : (tSeq m : ℝ) ≤ (c : ℝ) + (ε / 2) * Real.logb 2 (kSeq m) := by
      have hmul := mul_le_mul_of_nonneg_left (hlogb_ℓ_le_k m) (by positivity : 0 ≤ ν * (ε / 2))
      have hcancel : (ν * (ε / 2)) * ((1 / ν) * Real.logb 2 (kSeq m)) =
          (ε / 2) * Real.logb 2 (kSeq m) := by field_simp [hν.ne']
      linarith
    have hc_lt : (c : ℝ) / Real.logb 2 (kSeq m) < ε / 2 := by
      have hge : ((c : ℝ) + 1) * (2 / ε) ≤ Real.logb 2 (kSeq m) := (le_max_right _ _).trans hL
      rw [div_lt_iff₀ hL_pos]
      have h1 : (c : ℝ) + 1 ≤ (ε / 2) * Real.logb 2 (kSeq m) := by
        have hmul := mul_le_mul_of_nonneg_left hge (by positivity : 0 ≤ ε / 2)
        have hcancel : (ε / 2) * (((c : ℝ) + 1) * (2 / ε)) = (c : ℝ) + 1 := by field_simp [hε.ne']
        linarith
      linarith
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (div_nonneg (Nat.cast_nonneg _) (le_of_lt hL_pos))]
    have hdiv : (tSeq m : ℝ) / Real.logb 2 (kSeq m) ≤
        (c : ℝ) / Real.logb 2 (kSeq m) + ε / 2 := by
      rw [div_le_iff₀ hL_pos, add_mul, div_mul_cancel₀ _ hL_pos.ne']
      linarith
    linarith
  -- Part 1: Eventual `t_m < s_m < a_m`, `Coprime (2^s_m) ℓ_m`, and packet mass bound
  have hev_ts : ∃ m_ts : ℕ, ∀ m, m_ts ≤ m → tSeq m < sSeq m := by
    have hdiff : Filter.Tendsto (fun m => (sSeq m : ℝ) / Real.logb 2 (kSeq m) -
        (tSeq m : ℝ) / Real.logb 2 (kSeq m)) Filter.atTop (nhds (τ - 0)) :=
      hs_tendsto.sub ht_tendsto
    rw [sub_zero, Metric.tendsto_atTop] at hdiff
    obtain ⟨m₁, hm₁⟩ := hdiff (τ / 2) (by linarith)
    obtain ⟨m₂, hm₂⟩ := hlogb_k_unb 2
    refine ⟨max m₁ m₂, fun m hm => ?_⟩
    have hL_pos : 0 < Real.logb 2 (kSeq m) := lt_of_lt_of_le (by norm_num) (hm₂ m ((le_max_right _ _).trans hm))
    have hd := hm₁ m ((le_max_left _ _).trans hm)
    rw [Real.dist_eq, abs_lt] at hd
    have hpos : 0 < ((sSeq m : ℝ) - (tSeq m : ℝ)) / Real.logb 2 (kSeq m) := by
      rw [sub_div]; linarith
    have hltR : (tSeq m : ℝ) < (sSeq m : ℝ) := by
      have := (div_pos_iff_of_pos_right hL_pos).mp hpos
      linarith
    exact_mod_cast hltR
  have hev_sa : ∃ m_sa : ℕ, ∀ m, m_sa ≤ m → sSeq m < aSeq m := by
    obtain ⟨m₀, hm₀⟩ := hlogb_k_unb (max 2 (2 / (B_res - τ)))
    refine ⟨m₀, fun m hm => ?_⟩
    have hL : max 2 (2 / (B_res - τ)) ≤ Real.logb 2 (kSeq m) := hm₀ m hm
    have hL_pos : 0 < Real.logb 2 (kSeq m) := lt_of_lt_of_le (by norm_num) ((le_max_left _ _).trans hL)
    have hs_le : (sSeq m : ℝ) ≤ τ * Real.logb 2 (kSeq m) :=
      Nat.floor_le (mul_nonneg (le_of_lt hτ) (le_of_lt hL_pos))
    have ha_gt : B_res * Real.logb 2 (kSeq m) - 1 < (aSeq m : ℝ) := Nat.sub_one_lt_floor _
    have hgap : 2 ≤ (B_res - τ) * Real.logb 2 (kSeq m) := by
      have h1 : 2 / (B_res - τ) ≤ Real.logb 2 (kSeq m) := (le_max_right _ _).trans hL
      rw [mul_comm]
      exact (div_le_iff₀ (sub_pos.mpr hτB)).mp h1
    have hltR : (sSeq m : ℝ) < (aSeq m : ℝ) := by linarith
    exact_mod_cast hltR
  have hev_cop : ∃ m_c : ℕ, ∀ m, m_c ≤ m → Nat.Coprime (2 ^ sSeq m) (ℓSeq m) := by
    obtain ⟨m₀, hm₀⟩ := hℓ_unb 3
    refine ⟨m₀, fun m hm => ?_⟩
    have h2ne : 2 ≠ ℓSeq m := by have := hm₀ m hm; omega
    exact ((Nat.coprime_primes Nat.prime_two (hprime m)).mpr h2ne).pow_left (sSeq m)
  have hev_mass : ∃ m_m : ℕ, ∀ m, m_m ≤ m →
      (kSeq m) ^ (-(1 : ℝ) / 2 + 1 / 8) ≤
        ((2 : ℝ) ^ (-((sSeq m * n ^ 2 : ℕ) : ℤ))) / (degE : ℝ) := by
    -- Since `τ * n^2 < 1/4`, `3/8 - τ * n^2 > 1/8`, so `(kSeq m)^(3/8 - τ * n^2) ≥ degE` eventually!
    have hgap : (0 : ℝ) < (3 : ℝ) / 8 - τ * (n : ℝ) ^ 2 := by linarith
    have hR : ∃ R : ℝ, 0 < R ∧ (degE : ℝ) ≤ (2 : ℝ) ^ (R * ((3 : ℝ) / 8 - τ * (n : ℝ) ^ 2)) := by
      refine ⟨max 1 (Real.logb 2 (degE : ℝ) / ((3 : ℝ) / 8 - τ * (n : ℝ) ^ 2) + 1), by positivity, ?_⟩
      have hdeg_pos : (0 : ℝ) < (degE : ℝ) := Nat.cast_pos.mpr hdegE
      have hexp : Real.logb 2 (degE : ℝ) ≤
          max 1 (Real.logb 2 (degE : ℝ) / ((3 : ℝ) / 8 - τ * (n : ℝ) ^ 2) + 1) *
            ((3 : ℝ) / 8 - τ * (n : ℝ) ^ 2) := by
        have h1 : Real.logb 2 (degE : ℝ) / ((3 : ℝ) / 8 - τ * (n : ℝ) ^ 2) ≤
            max 1 (Real.logb 2 (degE : ℝ) / ((3 : ℝ) / 8 - τ * (n : ℝ) ^ 2) + 1) :=
          le_trans (by linarith) (le_max_right _ _)
        have hmul := mul_le_mul_of_nonneg_right h1 (le_of_lt hgap)
        rwa [div_mul_cancel₀ _ hgap.ne'] at hmul
      calc (degE : ℝ) = (2 : ℝ) ^ Real.logb 2 (degE : ℝ) :=
            (Real.rpow_logb (by norm_num) (by norm_num) hdeg_pos).symm
        _ ≤ (2 : ℝ) ^ (max 1 (Real.logb 2 (degE : ℝ) / ((3 : ℝ) / 8 - τ * (n : ℝ) ^ 2) + 1) *
              ((3 : ℝ) / 8 - τ * (n : ℝ) ^ 2)) :=
            Real.rpow_le_rpow_of_exponent_le (by norm_num) hexp
    obtain ⟨R, hR_pos, hR_ge⟩ := hR
    obtain ⟨m₀, hm₀⟩ := hlogb_k_unb R
    refine ⟨m₀, fun m hm => ?_⟩
    have hL : R ≤ Real.logb 2 (kSeq m) := hm₀ m hm
    have hL_pos : 0 < Real.logb 2 (kSeq m) := lt_of_lt_of_le hR_pos hL
    have hk_pos : 0 < kSeq m := by
      have hℓ_pos : (0 : ℝ) < (ℓSeq m : ℝ) := by exact_mod_cast (hprime m).pos
      have : (0 : ℝ) < (ℓSeq m : ℝ) ^ ν := Real.rpow_pos_of_pos hℓ_pos ν
      exact lt_of_lt_of_le this (Nat.le_ceil _)
    have hs_le : (sSeq m : ℝ) ≤ τ * Real.logb 2 (kSeq m) :=
      Nat.floor_le (mul_nonneg (le_of_lt hτ) (le_of_lt hL_pos))
    have hsn2_le : ((sSeq m * n ^ 2 : ℕ) : ℝ) ≤ (τ * (n : ℝ) ^ 2) * Real.logb 2 (kSeq m) := by
      push_cast
      have hmul := mul_le_mul_of_nonneg_right hs_le (by positivity : (0 : ℝ) ≤ (n : ℝ) ^ 2)
      linarith
    have hdeg_le : (degE : ℝ) ≤ (2 : ℝ) ^ (Real.logb 2 (kSeq m) * ((3 : ℝ) / 8 - τ * (n : ℝ) ^ 2)) :=
      hR_ge.trans (Real.rpow_le_rpow_of_exponent_le (by norm_num)
        (mul_le_mul_of_nonneg_right hL (le_of_lt hgap)))
    have hprod_le : (degE : ℝ) * (2 : ℝ) ^ ((sSeq m * n ^ 2 : ℕ) : ℝ) ≤ (kSeq m) ^ ((3 : ℝ) / 8) := by
      have h1 : (2 : ℝ) ^ ((sSeq m * n ^ 2 : ℕ) : ℝ) ≤
          (2 : ℝ) ^ (Real.logb 2 (kSeq m) * (τ * (n : ℝ) ^ 2)) := by
        apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
        linarith
      calc (degE : ℝ) * (2 : ℝ) ^ ((sSeq m * n ^ 2 : ℕ) : ℝ)
          ≤ (2 : ℝ) ^ (Real.logb 2 (kSeq m) * ((3 : ℝ) / 8 - τ * (n : ℝ) ^ 2)) *
              (2 : ℝ) ^ (Real.logb 2 (kSeq m) * (τ * (n : ℝ) ^ 2)) :=
            mul_le_mul hdeg_le h1 (le_of_lt (Real.rpow_pos_of_pos (by norm_num) _))
              (le_of_lt (Real.rpow_pos_of_pos (by norm_num) _))
        _ = (2 : ℝ) ^ (Real.logb 2 (kSeq m) * ((3 : ℝ) / 8 - τ * (n : ℝ) ^ 2) +
              Real.logb 2 (kSeq m) * (τ * (n : ℝ) ^ 2)) := (Real.rpow_add (by norm_num) _ _).symm
        _ = (2 : ℝ) ^ (Real.logb 2 (kSeq m) * ((3 : ℝ) / 8)) := by ring_nf
        _ = ((2 : ℝ) ^ Real.logb 2 (kSeq m)) ^ ((3 : ℝ) / 8) := Real.rpow_mul (by norm_num) _ _
        _ = (kSeq m) ^ ((3 : ℝ) / 8) := by rw [Real.rpow_logb (by norm_num) (by norm_num) hk_pos]
    have hdeg_pos : (0 : ℝ) < (degE : ℝ) := Nat.cast_pos.mpr hdegE
    have hpow2_pos : (0 : ℝ) < (2 : ℝ) ^ ((sSeq m * n ^ 2 : ℕ) : ℝ) :=
      Real.rpow_pos_of_pos (by norm_num) _
    have hpowk_pos : (0 : ℝ) < (kSeq m) ^ ((3 : ℝ) / 8) := Real.rpow_pos_of_pos hk_pos _
    have hrew_l : (kSeq m) ^ (-(1 : ℝ) / 2 + 1 / 8) = ((kSeq m) ^ ((3 : ℝ) / 8))⁻¹ := by
      have : -(1 : ℝ) / 2 + 1 / 8 = -((3 : ℝ) / 8) := by norm_num
      rw [this, Real.rpow_neg hk_pos.le]
    have hrew_r : ((2 : ℝ) ^ (-((sSeq m * n ^ 2 : ℕ) : ℤ))) / (degE : ℝ) =
        ((degE : ℝ) * (2 : ℝ) ^ ((sSeq m * n ^ 2 : ℕ) : ℝ))⁻¹ := by
      rw [zpow_neg, zpow_natCast, ← Real.rpow_natCast, div_eq_mul_inv, mul_comm, ← mul_inv]
    rw [hrew_l, hrew_r]
    exact inv_anti₀ (mul_pos hdeg_pos hpow2_pos) hprod_le
  obtain ⟨m_ts, hm_ts⟩ := hev_ts
  obtain ⟨m_sa, hm_sa⟩ := hev_sa
  obtain ⟨m_c, hm_c⟩ := hev_cop
  obtain ⟨m_m, hm_m⟩ := hev_mass
  have hall_ev : ∃ m₀ : ℕ, ∀ m, m₀ ≤ m →
      tSeq m < sSeq m ∧ sSeq m < aSeq m ∧ Nat.Coprime (2 ^ sSeq m) (ℓSeq m) ∧
      (kSeq m) ^ (-(1 : ℝ) / 2 + 1 / 8) ≤
        ((2 : ℝ) ^ (-((sSeq m * n ^ 2 : ℕ) : ℤ))) / (degE : ℝ) :=
    ⟨max (max m_ts m_sa) (max m_c m_m), fun m hm =>
      ⟨hm_ts m ((le_max_left _ _).trans ((le_max_left _ _).trans hm)),
       hm_sa m ((le_max_right _ _).trans ((le_max_left _ _).trans hm)),
       hm_c m ((le_max_left _ _).trans ((le_max_right _ _).trans hm)),
       hm_m m ((le_max_right _ _).trans ((le_max_right _ _).trans hm))⟩⟩
  -- Rewrite `* log 2 / log (kSeq m)` as `/ logb 2 (kSeq m)`
  have hlog_eq : ∀ (x : ℝ) (m : ℕ), x * Real.log 2 / Real.log (kSeq m) = x / Real.logb 2 (kSeq m) := by
    intro x m
    simp only [Real.logb]
    rw [div_div_eq_mul_div]
  have hlim_qR :
      Filter.Tendsto (fun m => (2 * (d : ℝ) * (sSeq m : ℝ)) * Real.log 2 / Real.log (kSeq m))
        Filter.atTop (nhds (2 * (d : ℝ) * τ)) := by
    have h1 := hs_tendsto.const_mul (2 * (d : ℝ))
    refine h1.congr fun m => ?_
    rw [hlog_eq, mul_div_assoc]
  have hlim_low :
      Filter.Tendsto (fun m => ((sSeq m - tSeq m : ℕ) : ℝ) * Real.log 2 / Real.log (kSeq m))
        Filter.atTop (nhds τ) := by
    have h1 : Filter.Tendsto (fun m => (sSeq m : ℝ) / Real.logb 2 (kSeq m) -
        (tSeq m : ℝ) / Real.logb 2 (kSeq m)) Filter.atTop (nhds (τ - 0)) :=
      hs_tendsto.sub ht_tendsto
    rw [sub_zero] at h1
    refine h1.congr' ?_
    rw [Filter.EventuallyEq, Filter.eventually_atTop]
    refine ⟨m_ts, fun m hm => ?_⟩
    have hle : tSeq m ≤ sSeq m := le_of_lt (hm_ts m hm)
    rw [hlog_eq, Nat.cast_sub hle, sub_div]
  have hlim_B1 :
      Filter.Tendsto (fun m => (2 * ((sSeq m - tSeq m : ℕ) : ℝ)) * Real.log 2 / Real.log (kSeq m))
        Filter.atTop (nhds (2 * τ)) := by
    have h1 := hlim_low.const_mul (2 : ℝ)
    refine h1.congr fun m => by ring
  exact ⟨hall_ev, hlim_qR, hlim_B1, hlim_low⟩

/-! #### Part 4: Whole-Basis Shallow Dyadic Minimum & Actual `γ`-Matrix Factorization
(`v1` lines 1970–1986, 2108–2123) -/

private lemma padic2_not_dvd_mul_pow' (c : ℕ) (m : ℤ) (hm : m ≠ 0) :
    ¬ ((2 : ℤ_[2]) ^ (c + Nat.log 2 m.natAbs + 1) ∣ (((2 : ℤ) ^ c * m : ℤ) : ℤ_[2])) := by
  intro hdvd
  have hpow : (((2 : ℤ) ^ c * m : ℤ) : ℤ_[2]) = (2 : ℤ_[2]) ^ c * (m : ℤ_[2]) := by
    push_cast; rfl
  rw [hpow, Nat.add_assoc, pow_add] at hdvd
  have h2c_ne : (2 : ℤ_[2]) ^ c ≠ 0 := pow_ne_zero c (by norm_num)
  have hdvd_m : (2 : ℤ_[2]) ^ (Nat.log 2 m.natAbs + 1) ∣ (m : ℤ_[2]) :=
    (mul_dvd_mul_iff_left h2c_ne).mp hdvd
  have hmem : (m : ℤ_[2]) ∈ Ideal.span {((2 : ℕ) : ℤ_[2]) ^ (Nat.log 2 m.natAbs + 1)} := by
    rw [Ideal.mem_span_singleton]
    simpa using hdvd_m
  rw [← PadicInt.ker_toZModPow, RingHom.mem_ker, map_intCast] at hmem
  have hdvd_int : ((2 ^ (Nat.log 2 m.natAbs + 1) : ℕ) : ℤ) ∣ m :=
    (ZMod.intCast_zmod_eq_zero_iff_dvd m _).mp hmem
  have hdvd_nat : 2 ^ (Nat.log 2 m.natAbs + 1) ∣ m.natAbs := Int.natCast_dvd.mp hdvd_int
  have hle : 2 ^ (Nat.log 2 m.natAbs + 1) ≤ m.natAbs :=
    Nat.le_of_dvd (Int.natAbs_pos.mpr hm) hdvd_nat
  have hlt : m.natAbs < 2 ^ (Nat.log 2 m.natAbs + 1) :=
    Nat.lt_pow_succ_log_self (by norm_num : 1 < 2) m.natAbs
  omega

/-- **Whole-basis shallow dyadic minimum (`v1` lines 1970–1986):**
Given `hSpan_dyadic` (`2^c * pBasis i v = ∑ j, b j * gammaRow j v`) and an adapted basis
`b : Fin d → (Fin n → ℤ)` with at least one witness `(i₀, h_wit)` satisfying
`pBasis i₀ (b h_wit) ≠ 0`, minimizing the `2`-adic valuation over ALL `(j, h')` produces a
chosen index `j₀ : Fin numGamma` and exact minimum `t : ℕ` such that:
1. `∀ h' : Fin d, (2 : ℤ_[2]) ^ t ∣ gammaRow j₀ (b h')` (divides EVERY adapted basis vector),
2. `∃ h₀ : Fin d, ¬ ((2 : ℤ_[2]) ^ (t + 1) ∣ gammaRow j₀ (b h₀))` (exact minimum attained),
3. `t ≤ c + Nat.log 2 (pBasis i₀ (b h_wit)).natAbs` (upper bounded by the witness column). -/
theorem shallow_dyadic_min_over_basis
    {d n numBasis numGamma : ℕ} (c : ℕ)
    (pBasis : Fin numBasis → (Fin n → ℤ) →ₗ[ℤ] ℤ)
    (gammaRow : Fin numGamma → (Fin n → ℤ) → ℤ_[2])
    (hSpan_dyadic : ∀ (i : Fin numBasis) (v : Fin n → ℤ),
      ∃ coeff : Fin numGamma → ℤ_[2],
        (((2 : ℤ) ^ c * pBasis i v : ℤ) : ℤ_[2]) =
          Finset.univ.sum fun j => coeff j * gammaRow j v)
    (b : Fin d → (Fin n → ℤ))
    (i₀ : Fin numBasis) (h_wit : Fin d) (hwit_ne : pBasis i₀ (b h_wit) ≠ 0) :
    ∃ (j₀ : Fin numGamma) (t : ℕ),
      (∀ h' : Fin d, (2 : ℤ_[2]) ^ t ∣ gammaRow j₀ (b h')) ∧
      (∃ h₀ : Fin d, ¬ ((2 : ℤ_[2]) ^ (t + 1) ∣ gammaRow j₀ (b h₀))) ∧
      t ≤ c + Nat.log 2 (pBasis i₀ (b h_wit)).natAbs := by
  classical
  let M : ℕ := c + Nat.log 2 (pBasis i₀ (b h_wit)).natAbs
  -- At least one pair `(j, h')` is not divisible by `2 ^ (M + 1)` (namely at `h' = h_wit`)
  have hex_k : ∃ k : ℕ, ∃ (j : Fin numGamma) (h' : Fin d),
      ¬ ((2 : ℤ_[2]) ^ (k + 1) ∣ gammaRow j (b h')) := by
    refine ⟨M, ?_⟩
    by_contra hall
    push Not at hall
    obtain ⟨coeff, hcoeff⟩ := hSpan_dyadic i₀ (b h_wit)
    have hsum_dvd : (2 : ℤ_[2]) ^ (M + 1) ∣
        Finset.univ.sum fun j : Fin numGamma => coeff j * gammaRow j (b h_wit) :=
      Finset.dvd_sum fun j _ => dvd_mul_of_dvd_right (hall j h_wit) (coeff j)
    rw [← hcoeff] at hsum_dvd
    exact padic2_not_dvd_mul_pow' c (pBasis i₀ (b h_wit)) hwit_ne hsum_dvd
  let t : ℕ := Nat.find hex_k
  have ht_spec := Nat.find_spec hex_k
  obtain ⟨j₀, h₀, hh₀_ndvd⟩ := ht_spec
  have ht_le : t ≤ M := by
    apply Nat.find_min' hex_k
    by_contra hall
    push Not at hall
    obtain ⟨coeff, hcoeff⟩ := hSpan_dyadic i₀ (b h_wit)
    have hsum_dvd : (2 : ℤ_[2]) ^ (M + 1) ∣
        Finset.univ.sum fun j : Fin numGamma => coeff j * gammaRow j (b h_wit) :=
      Finset.dvd_sum fun j _ => dvd_mul_of_dvd_right (hall j h_wit) (coeff j)
    rw [← hcoeff] at hsum_dvd
    exact padic2_not_dvd_mul_pow' c (pBasis i₀ (b h_wit)) hwit_ne hsum_dvd
  have ht_dvd_all : ∀ h' : Fin d, (2 : ℤ_[2]) ^ t ∣ gammaRow j₀ (b h') := by
    cases ht_eq : t with
    | zero => intro _; simp
    | succ k =>
      have hk_lt : k < t := by omega
      have hmin := Nat.find_min hex_k hk_lt
      push Not at hmin
      intro h'
      exact hmin j₀ h'
  exact ⟨j₀, t, ht_dvd_all, ⟨h₀, hh₀_ndvd⟩, ht_le⟩

/-- **Actual `γ`-matrix factorization `lam_bar ∘ i' = j₁ ∘ f₁` and exact orders (`v1` lines 2108–2123):**
For the SAME `2`-adic matrix `γ` acting on both copies of `R` (invertible modulo `2^s` via
`γ_inv`), setting `c k := ∑ i, lam(e_i) * (γ b_k)_i` in `ℤ_[2]`, if `c` has exact minimum
`2`-adic valuation `t < s` across the adapted basis `b` (as produced by
`shallow_dyadic_min_over_basis`), `lam` kills `Δ mod ℓ`, `Nat.Coprime (2^s) ℓ`, and
`Nat.Coprime D_adapt (2^s)`:
1. On `D' := (dyadicTranslatedEmbed hsN γ b).range.map q` (`q = mk' (deltaEmbed hℓN Δ)`), the
   descended map `lam_bar` (satisfying `lamWireHom lam = lam_bar.comp q`) restricts via
   `i' : D' →+ A ⧸ Δ_emb` to factor as **`lam_bar.comp i' = j₁.comp f₁`** with `f₁ : D' →+ B₁`
   **SURJECTIVE** onto `B₁ = (lowDigitSubgroupOne s t N).prod (lowDigitSubgroupOne s t N)` (via
   the internal evaluation identity `lamWireHom lam ∘ dyadicTranslatedEmbed hsN γ b = fTwo`),
2. Exact cardinalities: `Nat.card D' = 2 ^ (2 * d * s)`, `Nat.card B₁ = 2 ^ (2 * (s - t))`,
   and `Nat.card f₁.ker = 2 ^ (2 * d * s - 2 * (s - t))`! -/
theorem translated_packet_diagram_factorization
    {d n ℓ s t N : ℕ} (hN : 0 < N) (hℓN : ℓ ∣ N) (hsN : 2 ^ s ∣ N)
    (hcop : Nat.Coprime (2 ^ s) ℓ) (hts : t < s)
    (D_adapt : ℕ) (hcop2 : Nat.Coprime D_adapt (2 ^ s))
    (b colVecZ : Fin d → (Fin n → ℤ))
    (hdual : ∀ k j : Fin d,
      Finset.univ.sum (fun i : Fin n => colVecZ k i * b j i) =
        if k = j then (D_adapt : ℤ) else 0)
    (Δ : Submodule (ZMod ℓ) (Fin n → ZMod ℓ))
    (lam : (Fin n → ℤ) →ₗ[ℤ] ℤ)
    (hΔ_kill : ∀ w ∈ Δ, evalLinearMod ℓ lam w = 0)
    (γ γ_inv : Matrix (Fin n) (Fin n) ℤ_[2])
    (hγ_inv : (γ_inv.map (PadicInt.toZModPow s)) * (γ.map (PadicInt.toZModPow s)) = 1)
    (hdvd_all : ∀ k : Fin d, (2 : ℤ_[2]) ^ t ∣
      Finset.univ.sum fun i : Fin n =>
        (lam (Pi.single i 1) : ℤ_[2]) * γ.mulVec (fun r => (b k r : ℤ_[2])) i)
    (hndvd_ex : ∃ k₀ : Fin d, ¬ ((2 : ℤ_[2]) ^ (t + 1) ∣
      Finset.univ.sum fun i : Fin n =>
        (lam (Pi.single i 1) : ℤ_[2]) * γ.mulVec (fun r => (b k₀ r : ℤ_[2])) i)) :
    let Δ_emb := deltaEmbed hℓN Δ
    let q := QuotientAddGroup.mk' Δ_emb
    let R' := (dyadicTranslatedEmbed hsN γ b).range
    let D' := R'.map q
    let B₁ := (lowDigitSubgroupOne s t N).prod (lowDigitSubgroupOne s t N)
    ∃ (lam_bar : (WireAmbient n N ⧸ Δ_emb) →+ (ZMod N × ZMod N))
      (f₁ : D' →+ B₁),
      lamWireHom lam = lam_bar.comp q ∧
      lam_bar.comp D'.subtype = B₁.subtype.comp f₁ ∧
      Function.Surjective f₁ ∧
      Nat.card D' = 2 ^ (2 * d * s) ∧
      Nat.card B₁ = 2 ^ (2 * (s - t)) ∧
      Nat.card f₁.ker = 2 ^ (2 * d * s - 2 * (s - t)) := by
  intro Δ_emb q R' D' B₁
  let c : Fin d → ℤ_[2] := fun k =>
    Finset.univ.sum fun i : Fin n =>
      (lam (Pi.single i 1) : ℤ_[2]) * γ.mulVec (fun r => (b k r : ℤ_[2])) i
  let fTwo : ((Fin d → ZMod (2 ^ s)) × (Fin d → ZMod (2 ^ s))) →+ (ZMod N × ZMod N) :=
    AddMonoidHom.prodMap (translatedEvalOne hsN c) (translatedEvalOne hsN c)
  -- (1) Exact evaluation identity `lamWireHom lam (dyadicTranslatedEmbed hsN γ b u) = fTwo u`
  have hcomp_lam : (lamWireHom lam).comp (dyadicTranslatedEmbed hsN γ b) = fTwo := by
    have hone : ∀ u : Fin d → ZMod (2 ^ s),
        Finset.univ.sum (fun i : Fin n =>
          (lam (Pi.single i 1) : ZMod N) *
            scaleEmbed (2 ^ s) N hsN
              (Finset.univ.sum fun k : Fin d =>
                u k * PadicInt.toZModPow s (γ.mulVec (fun r => (b k r : ℤ_[2])) i))) =
        translatedEvalOne hsN c u := by
      intro u
      have hcomm : ∀ (z : ℤ) (a : ZMod (2 ^ s)),
          (z : ZMod N) * scaleEmbed (2 ^ s) N hsN a =
          scaleEmbed (2 ^ s) N hsN ((z : ZMod (2 ^ s)) * a) := by
        intro z a
        have h1 : (z : ZMod N) * scaleEmbed (2 ^ s) N hsN a = z • scaleEmbed (2 ^ s) N hsN a := by
          rw [zsmul_eq_mul]
        have h2 : (z : ZMod (2 ^ s)) * a = z • a := by rw [zsmul_eq_mul]
        rw [h1, h2, map_zsmul]
      simp_rw [hcomm, ← map_sum]
      change scaleEmbed (2 ^ s) N hsN _ = scaleEmbed (2 ^ s) N hsN _
      congr 1
      simp only [Finset.mul_sum, c, map_sum, map_mul, map_intCast]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun k _ => ?_
      refine Finset.sum_congr rfl fun i _ => by ring
    apply AddMonoidHom.ext
    intro u
    exact Prod.ext (hone u.1) (hone u.2)
  -- (2) `dyadicTranslatedEmbed hsN γ b` is injective (using `γ_inv` + `adaptedCoordModN`) and `2^s`-torsion
  have htr_inj : Function.Injective (dyadicTranslatedEmbed hsN γ b) := by
    have hs_pos : 0 < 2 ^ s := Nat.pow_pos Nat.zero_lt_two
    have : NeZero (2 ^ s) := ⟨hs_pos.ne'⟩
    have hinj_one : ∀ u : Fin d → ZMod (2 ^ s),
        (∀ i : Fin n, scaleEmbed (2 ^ s) N hsN
          (Finset.univ.sum fun k : Fin d =>
            u k * PadicInt.toZModPow s (γ.mulVec (fun r => (b k r : ℤ_[2])) i)) = 0) →
        u = 0 := by
      intro u hu
      have hmod : ∀ i : Fin n,
          (Finset.univ.sum fun k : Fin d =>
            u k * PadicInt.toZModPow s (γ.mulVec (fun r => (b k r : ℤ_[2])) i)) = 0 := fun i =>
        scaleEmbed_injective hN hsN ((hu i).trans (map_zero _).symm)
      -- Rewrite as `(γ mod 2^s).mulVec (∑ k, u k • (b k mod 2^s)) = 0`
      let w : Fin n → ZMod (2 ^ s) := fun r => Finset.univ.sum fun k : Fin d => u k * (b k r : ZMod (2 ^ s))
      have hmulVec0 : (γ.map (PadicInt.toZModPow s)).mulVec w = 0 := by
        ext i
        have hrew : (γ.map (PadicInt.toZModPow s)).mulVec w i =
            Finset.univ.sum fun k : Fin d =>
              u k * PadicInt.toZModPow s (γ.mulVec (fun r => (b k r : ℤ_[2])) i) := by
          simp only [Matrix.mulVec, dotProduct, Matrix.map_apply, w, Finset.mul_sum, map_sum,
            map_mul, map_intCast]
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun k _ => ?_
          refine Finset.sum_congr rfl fun r _ => by ring
        rw [hrew]
        exact hmod i
      have hw0 : w = 0 := by
        calc w = (1 : Matrix (Fin n) (Fin n) (ZMod (2 ^ s))).mulVec w := (Matrix.one_mulVec w).symm
          _ = ((γ_inv.map (PadicInt.toZModPow s)) * (γ.map (PadicInt.toZModPow s))).mulVec w := by
              rw [hγ_inv]
          _ = (γ_inv.map (PadicInt.toZModPow s)).mulVec ((γ.map (PadicInt.toZModPow s)).mulVec w) :=
              (Matrix.mulVec_mulVec _ _ _).symm
          _ = 0 := by rw [hmulVec0, Matrix.mulVec_zero]
      -- Apply `adaptedCoordModN_injOn_container` coefficient recovery
      have hcoeff := (adaptedCoordModN_injOn_container hs_pos D_adapt hcop2 b colVecZ hdual).1
      ext j
      have hw_sum : w = Finset.univ.sum fun k : Fin d => u k • adaptedBasisMod (2 ^ s) b k := by
        ext r; simp [w, adaptedBasisMod]
      have h0 := hcoeff u j
      rw [← hw_sum, hw0, map_zero, Pi.zero_apply] at h0
      exact h0.symm
    rw [injective_iff_map_eq_zero]
    intro ⟨u₁, u₂⟩ hu
    exact Prod.ext (hinj_one u₁ fun i => congrFun (congrArg Prod.fst hu) i)
      (hinj_one u₂ fun i => congrFun (congrArg Prod.snd hu) i)
  have htr_tor : ∀ y ∈ R', (2 ^ s) • y = 0 := by
    rintro _ ⟨u, rfl⟩
    ext i
    · exact scaleEmbed_nsmul_eq_zero hsN _
    · exact scaleEmbed_nsmul_eq_zero hsN _
  -- (3) Quotient isomorphism `e_q : ((Fin d → ZMod (2^s))^2) ≃+ D'`
  have hsplit := coprime_torsion_inf_bot_and_quot_equiv Δ_emb R' hcop (deltaEmbed_torsion hℓN Δ) htr_tor
  have hD'_card : Nat.card D' = 2 ^ (2 * d * s) := by
    have hs_pos : 0 < 2 ^ s := Nat.pow_pos Nat.zero_lt_two
    have : NeZero (2 ^ s) := ⟨hs_pos.ne'⟩
    rw [hsplit.2.2]
    let eR := AddEquiv.ofBijective (dyadicTranslatedEmbed hsN γ b).rangeRestrict
      ⟨fun a b hab => htr_inj (congrArg Subtype.val hab), (dyadicTranslatedEmbed hsN γ b).rangeRestrict_surjective⟩
    rw [← Nat.card_congr eR.toEquiv, Nat.card_eq_fintype_card, Fintype.card_prod,
      Fintype.card_fun, ZMod.card, Fintype.card_fin, ← pow_add, ← pow_mul]
    congr 1; ring
  -- (4) Descend `lamWireHom` and factor `lam_bar ∘ D'.subtype = B₁.subtype ∘ f₁`
  obtain ⟨lam_bar, hlam_bar⟩ := lamWireHom_descends_delta hℓN lam Δ hΔ_kill
  have hrange_res := translatedEval_range_and_cards hN hsN hts c hdvd_all hndvd_ex
  have hfTwo_range : fTwo.range = B₁ := hrange_res.2.2.1
  have hB₁_card : Nat.card B₁ = 2 ^ (2 * (s - t)) := by
    rw [← hfTwo_range]; exact hrange_res.2.2.2.1
  have hlam_D'_mem : ∀ x : D', lam_bar x.1 ∈ B₁ := by
    rintro ⟨_, ⟨_, ⟨u, rfl⟩, rfl⟩⟩
    have heq : lam_bar (q (dyadicTranslatedEmbed hsN γ b u)) = fTwo u := by
      change (lam_bar.comp q) (dyadicTranslatedEmbed hsN γ b u) = _
      rw [← hlam_bar]
      exact DFunLike.congr_fun hcomp_lam u
    rw [heq, ← hfTwo_range]
    exact ⟨u, rfl⟩
  let f₁ : D' →+ B₁ :=
    { toFun := fun x => ⟨lam_bar x.1, hlam_D'_mem x⟩
      map_zero' := by apply Subtype.ext; simp
      map_add' := fun a b => by apply Subtype.ext; simp }
  have hfac : lam_bar.comp D'.subtype = B₁.subtype.comp f₁ := by
    ext x <;> rfl
  have hf₁_surj : Function.Surjective f₁ := by
    rintro ⟨y, hy⟩
    rw [← hfTwo_range] at hy
    obtain ⟨u, rfl⟩ := hy
    let x : D' := ⟨q (dyadicTranslatedEmbed hsN γ b u), ⟨_, ⟨u, rfl⟩, rfl⟩⟩
    refine ⟨x, ?_⟩
    apply Subtype.ext
    change (lam_bar.comp q) (dyadicTranslatedEmbed hsN γ b u) = fTwo u
    rw [← hlam_bar]
    exact DFunLike.congr_fun hcomp_lam u
  have hf₁_ker_card : Nat.card f₁.ker = 2 ^ (2 * d * s - 2 * (s - t)) := by
    have hmul : Nat.card f₁.ker * Nat.card B₁ = Nat.card D' := by
      have hq := AddSubgroup.card_mul_index f₁.ker
      have heq : f₁.ker.index = Nat.card B₁ := by
        rw [AddSubgroup.index_eq_card]
        exact Nat.card_congr (QuotientAddGroup.quotientKerEquivOfSurjective f₁ hf₁_surj).toEquiv
      rwa [heq] at hq
    rw [hB₁_card, hD'_card] at hmul
    have hd_pos : 1 ≤ d := by
      obtain ⟨k₀, _⟩ := hndvd_ex
      exact Nat.pos_of_ne_zero (by have := k₀.isLt; omega)
    have hle : 2 * (s - t) ≤ 2 * d * s := by
      have h1 : s - t ≤ s := Nat.sub_le s t
      have h2 : s ≤ d * s := Nat.le_mul_of_pos_left s hd_pos
      nlinarith
    have hpow_split : 2 ^ (2 * d * s) = 2 ^ (2 * d * s - 2 * (s - t)) * 2 ^ (2 * (s - t)) := by
      rw [← pow_add, Nat.sub_add_cancel hle]
    rw [hpow_split] at hmul
    exact Nat.eq_of_mul_eq_mul_right (Nat.pow_pos Nat.zero_lt_two) hmul
  exact ⟨lam_bar, f₁, hlam_bar, hfac, hf₁_surj, hD'_card, hB₁_card, hf₁_ker_card⟩

/-! #### Part 5: Unified `λ ∘ γ_j` Sequence Binding, Derived Subpower `t_m`, Finite Galois Orbit /
Lifted Packet Mass Bounds, and `WireOrderSystem` Two-Residue Contradiction -/

/-- **Unified Sequence Selection, Derived `ht_sub`, and Same-`(j_m, t_m)` Factorization
(`v1` lines 1970–2043, 2108–2123):**
Identifies `gammaRow j v := gammaRowOfMat lam (γMat j) v = λ(γ_j v)` directly on the fixed
finite list of `2`-adic matrices `γMat : Fin numGamma → Matrix (Fin n) (Fin n) ℤ_[2]`
(with `γInv j * γMat j = 1`), selects `(jSeq m, tSeq m)` at every scale `m` via
`shallow_dyadic_min_over_basis`, **derives** the subpower bound `ht_sub` directly from the
subpower witness bound `|pBasis (i₀ m) (bSeq m (h_wit m))| ≤ (ℓSeq m)^δ`, proves `τ < 1`
(using `1 ≤ n`), derives all asymptotic limits (`2*d*τ`, `2*τ`, `τ`), and instantiates
`translated_packet_diagram_factorization` at every large scale `m ≥ m₀` using that EXACT SAME
selected matrix `γMat (jSeq m)` and valuation `tSeq m`! -/
theorem lemma51_sequence_min_and_factorization
    {d n degE c numBasis numGamma : ℕ} {ν τ B_res : ℝ}
    (hn : 1 ≤ n) (hdegE : 0 < degE)
    (hν : 0 < ν) (hτ : 0 < τ) (hτB : τ < B_res)
    (hτ_n : τ * (4 * (n : ℝ) ^ 2) < 1)
    (lam : (Fin n → ℤ) →ₗ[ℤ] ℤ)
    (pBasis : Fin numBasis → (Fin n → ℤ) →ₗ[ℤ] ℤ)
    (γMat γInv : Fin numGamma → Matrix (Fin n) (Fin n) ℤ_[2])
    (hγ_inv : ∀ j : Fin numGamma, γInv j * γMat j = 1)
    (hSpan_dyadic : ∀ (i : Fin numBasis) (v : Fin n → ℤ),
      ∃ coeff : Fin numGamma → ℤ_[2],
        (((2 : ℤ) ^ c * pBasis i v : ℤ) : ℤ_[2]) =
          Finset.univ.sum fun j => coeff j * gammaRowOfMat lam (γMat j) v)
    (ℓSeq : ℕ → ℕ) (hprime : ∀ m, Nat.Prime (ℓSeq m))
    (hℓ_unb : ∀ M : ℕ, ∃ m₀ : ℕ, ∀ m, m₀ ≤ m → M ≤ ℓSeq m)
    (D_adapt : ℕ → ℕ) (hcop2 : ∀ m, Nat.Coprime (D_adapt m) 2)
    (bSeq colSeq : ℕ → Fin d → (Fin n → ℤ))
    (hdual : ∀ m (k j : Fin d),
      Finset.univ.sum (fun i : Fin n => colSeq m k i * bSeq m j i) =
        if k = j then (D_adapt m : ℤ) else 0)
    (ΔSeq : ∀ m, Submodule (ZMod (ℓSeq m)) (Fin n → ZMod (ℓSeq m)))
    (hΔ_kill : ∀ m, ∀ w ∈ ΔSeq m, evalLinearMod (ℓSeq m) lam w = 0)
    (i₀Seq : ℕ → Fin numBasis) (h_witSeq : ℕ → Fin d)
    (hwit_ne : ∀ m, pBasis (i₀Seq m) (bSeq m (h_witSeq m)) ≠ 0)
    (hwit_subpower : ∀ δ : ℝ, 0 < δ → ∃ m₁ : ℕ, ∀ m, m₁ ≤ m →
      ((pBasis (i₀Seq m) (bSeq m (h_witSeq m))).natAbs : ℝ) ≤ (ℓSeq m : ℝ) ^ δ)
    (NSeq : ℕ → ℕ) (hN_pos : ∀ m, 0 < NSeq m) (hℓN : ∀ m, ℓSeq m ∣ NSeq m)
    (hsN : ∀ m, 2 ^ (Nat.floor (τ * Real.logb 2 (Nat.ceil ((ℓSeq m : ℝ) ^ ν) : ℝ))) ∣ NSeq m) :
    let kSeq : ℕ → ℝ := fun m => (Nat.ceil ((ℓSeq m : ℝ) ^ ν) : ℝ)
    let sSeq : ℕ → ℕ := fun m => Nat.floor (τ * Real.logb 2 (kSeq m))
    let aSeq : ℕ → ℕ := fun m => Nat.floor (B_res * Real.logb 2 (kSeq m))
    ∃ (jSeq : ℕ → Fin numGamma) (tSeq : ℕ → ℕ) (m₀ : ℕ),
      τ < 1 ∧
      (∀ m, (∀ h' : Fin d, (2 : ℤ_[2]) ^ (tSeq m) ∣ gammaRowOfMat lam (γMat (jSeq m)) (bSeq m h')) ∧
        (∃ h₀ : Fin d, ¬ ((2 : ℤ_[2]) ^ (tSeq m + 1) ∣ gammaRowOfMat lam (γMat (jSeq m)) (bSeq m h₀)))) ∧
      (∀ δ : ℝ, 0 < δ → ∃ m₁ : ℕ, ∀ m, m₁ ≤ m →
        (tSeq m : ℝ) ≤ (c : ℝ) + δ * Real.logb 2 (ℓSeq m : ℝ)) ∧
      Filter.Tendsto (fun m => (2 * (d : ℝ) * (sSeq m : ℝ)) * Real.log 2 / Real.log (kSeq m))
        Filter.atTop (nhds (2 * (d : ℝ) * τ)) ∧
      Filter.Tendsto (fun m => (2 * ((sSeq m - tSeq m : ℕ) : ℝ)) * Real.log 2 / Real.log (kSeq m))
        Filter.atTop (nhds (2 * τ)) ∧
      Filter.Tendsto (fun m => ((sSeq m - tSeq m : ℕ) : ℝ) * Real.log 2 / Real.log (kSeq m))
        Filter.atTop (nhds τ) ∧
      (∀ m, m₀ ≤ m →
        tSeq m < sSeq m ∧ sSeq m < aSeq m ∧ Nat.Coprime (2 ^ sSeq m) (ℓSeq m) ∧
        (kSeq m) ^ (-(1 : ℝ) / 2 + 1 / 8) ≤
          ((2 : ℝ) ^ (-((sSeq m * n ^ 2 : ℕ) : ℤ))) / (degE : ℝ) ∧
        (let Δ_emb := deltaEmbed (hℓN m) (ΔSeq m)
         let q := QuotientAddGroup.mk' Δ_emb
         let R' := (dyadicTranslatedEmbed (hsN m) (γMat (jSeq m)) (bSeq m)).range
         let D' := R'.map q
         let B₁ := (lowDigitSubgroupOne (sSeq m) (tSeq m) (NSeq m)).prod
           (lowDigitSubgroupOne (sSeq m) (tSeq m) (NSeq m))
         ∃ (lam_bar : (WireAmbient n (NSeq m) ⧸ Δ_emb) →+ (ZMod (NSeq m) × ZMod (NSeq m)))
           (f₁ : D' →+ B₁),
           lamWireHom lam = lam_bar.comp q ∧
           lam_bar.comp D'.subtype = B₁.subtype.comp f₁ ∧
           Function.Surjective f₁ ∧
           Nat.card D' = 2 ^ (2 * d * sSeq m) ∧
           Nat.card B₁ = 2 ^ (2 * (sSeq m - tSeq m)) ∧
           Nat.card f₁.ker = 2 ^ (2 * d * sSeq m - 2 * (sSeq m - tSeq m)))) := by
  classical
  intro kSeq sSeq aSeq
  -- (1) `τ < 1` follows from `1 ≤ n` and `τ * (4 * n^2) < 1`
  have hτ_lt_one : τ < 1 := by
    have hnR : (1 : ℝ) ≤ (n : ℝ) := Nat.one_le_cast.mpr hn
    have h4n2 : (4 : ℝ) ≤ 4 * (n : ℝ) ^ 2 := by nlinarith
    nlinarith
  -- (2) Select `(jSeq m, tSeq m)` at each scale `m` via `shallow_dyadic_min_over_basis`
  have hsel : ∀ m : ℕ, ∃ (j₀ : Fin numGamma) (t : ℕ),
      (∀ h' : Fin d, (2 : ℤ_[2]) ^ t ∣ gammaRowOfMat lam (γMat j₀) (bSeq m h')) ∧
      (∃ h₀ : Fin d, ¬ ((2 : ℤ_[2]) ^ (t + 1) ∣ gammaRowOfMat lam (γMat j₀) (bSeq m h₀))) ∧
      t ≤ c + Nat.log 2 (pBasis (i₀Seq m) (bSeq m (h_witSeq m))).natAbs := fun m =>
    shallow_dyadic_min_over_basis c pBasis (fun j v => gammaRowOfMat lam (γMat j) v)
      hSpan_dyadic (bSeq m) (i₀Seq m) (h_witSeq m) (hwit_ne m)
  let jSeq : ℕ → Fin numGamma := fun m => Classical.choose (hsel m)
  let tSeq : ℕ → ℕ := fun m => Classical.choose (Classical.choose_spec (hsel m))
  have hjt_spec : ∀ m : ℕ,
      (∀ h' : Fin d, (2 : ℤ_[2]) ^ (tSeq m) ∣ gammaRowOfMat lam (γMat (jSeq m)) (bSeq m h')) ∧
      (∃ h₀ : Fin d, ¬ ((2 : ℤ_[2]) ^ (tSeq m + 1) ∣ gammaRowOfMat lam (γMat (jSeq m)) (bSeq m h₀))) ∧
      tSeq m ≤ c + Nat.log 2 (pBasis (i₀Seq m) (bSeq m (h_witSeq m))).natAbs := fun m =>
    Classical.choose_spec (Classical.choose_spec (hsel m))
  -- (3) Derive `ht_sub` from the subpower witness bound `hwit_subpower`
  have ht_sub : ∀ δ : ℝ, 0 < δ → ∃ m₁ : ℕ, ∀ m, m₁ ≤ m →
      (tSeq m : ℝ) ≤ (c : ℝ) + δ * Real.logb 2 (ℓSeq m : ℝ) := by
    intro δ hδ
    obtain ⟨m₁, hm₁⟩ := hwit_subpower δ hδ
    refine ⟨m₁, fun m hm => ?_⟩
    set M : ℕ := (pBasis (i₀Seq m) (bSeq m (h_witSeq m))).natAbs
    have hM_pos : 0 < M := Int.natAbs_pos.mpr (hwit_ne m)
    have hM_posR : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr hM_pos
    have hℓ_posR : (0 : ℝ) < (ℓSeq m : ℝ) := Nat.cast_pos.mpr (hprime m).pos
    have hpow_le : (2 : ℝ) ^ (Nat.log 2 M : ℝ) ≤ (M : ℝ) := by
      rw [Real.rpow_natCast]
      exact_mod_cast Nat.pow_log_le_self 2 hM_pos.ne'
    have hlog_le_logb : (Nat.log 2 M : ℝ) ≤ Real.logb 2 (M : ℝ) := by
      have h1 := Real.logb_le_logb_of_le (b := 2) (by norm_num)
        (Real.rpow_pos_of_pos (by norm_num) _) hpow_le
      rwa [Real.logb_rpow (by norm_num : (0 : ℝ) < 2) (by norm_num : (2 : ℝ) ≠ 1)] at h1
    have hlogb_le_δ : Real.logb 2 (M : ℝ) ≤ δ * Real.logb 2 (ℓSeq m : ℝ) := by
      have h1 := Real.logb_le_logb_of_le (b := 2) (by norm_num) hM_posR (hm₁ m hm)
      have h2 : Real.logb 2 ((ℓSeq m : ℝ) ^ δ) = δ * Real.logb 2 (ℓSeq m : ℝ) := by
        simp only [Real.logb, Real.log_rpow hℓ_posR, mul_div_assoc]
      linarith
    have ht_nat : (tSeq m : ℝ) ≤ (c : ℝ) + (Nat.log 2 M : ℝ) := by
      exact_mod_cast (hjt_spec m).2.2
    linarith
  -- (4) Invoke `lemma51_sequence_limits` using the derived `ht_sub`
  obtain ⟨⟨m₀, hm₀⟩, hlim_qR, hlim_B1, hlim_low⟩ :=
    lemma51_sequence_limits (d := d) (n := n) hdegE hν hτ hτB hτ_n ℓSeq hprime hℓ_unb tSeq ht_sub
  -- (5) Instantiate `translated_packet_diagram_factorization` at every `m ≥ m₀` with the SAME `(jSeq m, tSeq m)`
  refine ⟨jSeq, tSeq, m₀, hτ_lt_one, fun m => ⟨(hjt_spec m).1, (hjt_spec m).2.1⟩,
    ht_sub, hlim_qR, hlim_B1, hlim_low, fun m hm => ?_⟩
  obtain ⟨hts, hsa, hcop, hmass⟩ := hm₀ m hm
  have hγ_mod :
      ((γInv (jSeq m)).map (PadicInt.toZModPow (sSeq m))) *
        ((γMat (jSeq m)).map (PadicInt.toZModPow (sSeq m))) = 1 := by
    rw [← Matrix.map_mul, hγ_inv (jSeq m), Matrix.map_one (PadicInt.toZModPow (sSeq m))
      (map_zero _) (map_one _)]
  have hfac := translated_packet_diagram_factorization
    (hN_pos m) (hℓN m) (hsN m) hcop hts (D_adapt m) ((hcop2 m).pow_right (sSeq m))
    (bSeq m) (colSeq m) (hdual m) (ΔSeq m) lam (hΔ_kill m)
    (γMat (jSeq m)) (γInv (jSeq m)) hγ_mod (hjt_spec m).1 (hjt_spec m).2.1
  exact ⟨hts, hsa, hcop, hmass, hfac⟩

/-- **Concrete Finite Galois Orbit & Lifted Packet Mass Lower Bound (`v1` lines 2012–2020):**
Let `G` be a finite Galois group (`Gal(F/ℚ)`), `H ≤ G` a subgroup (`Gal(F/E)`) of index `degE`,
acting on a set `X` of wire subgroups with base subgroup `R₀ : X` such that the translate
`h • R₀` depends only on a single mod-`2^s` matrix `ρ h : Matrix (Fin n) (Fin n) (ZMod (2^s))`
(using the same matrix on both copies). For any `γ : H`, define the two packets in `G`:
- `P_ref := { g ∈ G | ∃ h : H, (h : G) = g ∧ h • R₀ = R₀ }` (taking `R₀` to `R₀`),
- `P_tr  := { g ∈ G | ∃ h : H, (h : G) = g ∧ h • R₀ = γ • R₀ }` (taking `R₀` to `γ R₀`).
PROVES:
1. Orbit cardinality bound: `Nat.card (Set.range fun h : H => h • R₀) ≤ 2 ^ (s * n ^ 2)`;
2. Equal packet masses in `G`: `(Nat.card P_ref : ℝ) / Nat.card G = (Nat.card P_tr : ℝ) / Nat.card G`,
   and both are `≥ 2 ^ (-(s * n ^ 2 : ℤ)) / degE`;
3. **Invariance under every lift to any larger finite data field (`π : G' →* G` surjective):**
   `(Nat.card (π ⁻¹' P_ref) : ℝ) / Nat.card G' = (Nat.card P_ref : ℝ) / Nat.card G` and
   `(Nat.card (π ⁻¹' P_tr) : ℝ) / Nat.card G' = (Nat.card P_tr : ℝ) / Nat.card G`, so BOTH
   lifted packets have mass `≥ 2 ^ (-(s * n ^ 2 : ℤ)) / degE`! -/
theorem packet_orbit_and_lifted_mass_bound
    {n s degE : ℕ} {G G' X : Type*}
    [Group G] [Fintype G] [Group G'] [Fintype G']
    (H : Subgroup G) (hidx : H.index = degE)
    [MulAction H X] (R₀ : X) (γ : H)
    (ρ : H → Matrix (Fin n) (Fin n) (ZMod (2 ^ s)))
    (hfactor : ∀ h₁ h₂ : H, ρ h₁ = ρ h₂ → h₁ • R₀ = h₂ • R₀)
    (π : G' →* G) (hπ_surj : Function.Surjective π) :
    let P_ref : Set G := { g : G | ∃ h : H, (h : G) = g ∧ h • R₀ = R₀ }
    let P_tr : Set G := { g : G | ∃ h : H, (h : G) = g ∧ h • R₀ = γ • R₀ }
    Nat.card (Set.range fun h : H => h • R₀) ≤ 2 ^ (s * n ^ 2) ∧
    (Nat.card P_ref : ℝ) / (Nat.card G : ℝ) = (Nat.card P_tr : ℝ) / (Nat.card G : ℝ) ∧
    (Nat.card (π ⁻¹' P_ref) : ℝ) / (Nat.card G' : ℝ) = (Nat.card P_ref : ℝ) / (Nat.card G : ℝ) ∧
    (Nat.card (π ⁻¹' P_tr) : ℝ) / (Nat.card G' : ℝ) = (Nat.card P_tr : ℝ) / (Nat.card G : ℝ) ∧
    ((2 : ℝ) ^ (-((s * n ^ 2 : ℕ) : ℤ))) / (degE : ℝ) ≤
      (Nat.card (π ⁻¹' P_ref) : ℝ) / (Nat.card G' : ℝ) ∧
    ((2 : ℝ) ^ (-((s * n ^ 2 : ℕ) : ℤ))) / (degE : ℝ) ≤
      (Nat.card (π ⁻¹' P_tr) : ℝ) / (Nat.card G' : ℝ) := by
  classical
  intro P_ref P_tr
  have hs_pos : 0 < 2 ^ s := Nat.pow_pos Nat.zero_lt_two
  have : NeZero (2 ^ s) := ⟨hs_pos.ne'⟩
  -- (1) Orbit cardinality ≤ `2 ^ (s * n ^ 2)` via injection into `Matrix (Fin n) (Fin n) (ZMod (2^s))`
  let fOrb : (Set.range fun h : H => h • R₀) → Matrix (Fin n) (Fin n) (ZMod (2 ^ s)) :=
    fun y => ρ (Classical.choose y.2)
  have hfOrb_inj : Function.Injective fOrb := by
    intro y₁ y₂ heq
    apply Subtype.ext
    calc y₁.1 = (Classical.choose y₁.2) • R₀ := (Classical.choose_spec y₁.2).symm
      _ = (Classical.choose y₂.2) • R₀ := hfactor _ _ heq
      _ = y₂.1 := Classical.choose_spec y₂.2
  have hmat_card : Nat.card (Matrix (Fin n) (Fin n) (ZMod (2 ^ s))) = 2 ^ (s * n ^ 2) := by
    change Nat.card (Fin n → Fin n → ZMod (2 ^ s)) = 2 ^ (s * n ^ 2)
    rw [Nat.card_eq_fintype_card, Fintype.card_fun, Fintype.card_fun, ZMod.card,
      Fintype.card_fin, ← pow_mul, ← pow_mul]
    congr 1; ring
  have horb_le : Nat.card (Set.range fun h : H => h • R₀) ≤ 2 ^ (s * n ^ 2) := by
    rw [← hmat_card]
    exact Nat.card_le_card_of_injective fOrb hfOrb_inj
  -- (2) Stabilizer `Stab ≤ H` and bijections with `P_ref`, `P_tr`, and `H ⧸ Stab ≃ Orbit`
  let Stab : Subgroup H :=
    { carrier := { h : H | h • R₀ = R₀ }
      mul_mem' := fun {a b} ha hb => by
        change (a * b) • R₀ = R₀
        rw [mul_smul, hb, ha]
      one_mem' := by simp
      inv_mem' := fun {a} ha => by
        change a⁻¹ • R₀ = R₀
        calc a⁻¹ • R₀ = a⁻¹ • (a • R₀) := by rw [ha]
          _ = (a⁻¹ * a) • R₀ := (mul_smul _ _ _).symm
          _ = R₀ := by simp }
  let eRef : Stab ≃ P_ref :=
    { toFun := fun h => ⟨(h.1 : G), h.1, rfl, h.2⟩
      invFun := fun g => ⟨Classical.choose g.2, (Classical.choose_spec g.2).2⟩
      left_inv := fun h => by
        apply Subtype.ext
        have hspec := (Classical.choose_spec (⟨h.1, rfl, h.2⟩ : ∃ x : H, (x : G) = (h.1 : G) ∧ x • R₀ = R₀)).1
        exact Subtype.ext hspec
      right_inv := fun g => by
        apply Subtype.ext
        exact (Classical.choose_spec g.2).1 }
  let eTr : Stab ≃ P_tr :=
    { toFun := fun h => ⟨((γ * h.1 : H) : G), γ * h.1, rfl, by rw [mul_smul, h.2]⟩
      invFun := fun g => ⟨γ⁻¹ * Classical.choose g.2, by
        change (γ⁻¹ * Classical.choose g.2) • R₀ = R₀
        rw [mul_smul, (Classical.choose_spec g.2).2, inv_smul_smul]⟩
      left_inv := fun h => by
        apply Subtype.ext
        have hspec := (Classical.choose_spec (⟨γ * h.1, rfl, by rw [mul_smul, h.2]⟩ :
          ∃ x : H, (x : G) = ((γ * h.1 : H) : G) ∧ x • R₀ = γ • R₀)).1
        have hxeq : Classical.choose (⟨γ * h.1, rfl, by rw [mul_smul, h.2]⟩ :
            ∃ x : H, (x : G) = ((γ * h.1 : H) : G) ∧ x • R₀ = γ • R₀) = γ * h.1 :=
          Subtype.ext hspec
        dsimp only
        rw [hxeq, inv_mul_cancel_left]
      right_inv := fun g => by
        apply Subtype.ext
        change ((γ * (γ⁻¹ * Classical.choose g.2) : H) : G) = g.1
        rw [mul_inv_cancel_left]
        exact (Classical.choose_spec g.2).1 }
  have hcard_ref : Nat.card P_ref = Nat.card Stab := (Nat.card_congr eRef).symm
  have hcard_tr : Nat.card P_tr = Nat.card Stab := (Nat.card_congr eTr).symm
  have hmass_eq : (Nat.card P_ref : ℝ) / (Nat.card G : ℝ) =
      (Nat.card P_tr : ℝ) / (Nat.card G : ℝ) := by
    rw [hcard_ref, hcard_tr]
  -- Orbit–Stabilizer bijection `H ⧸ Stab ≃ Set.range (fun h : H => h • R₀)`
  have hrel_iff : ∀ h₁ h₂ : H,
      (QuotientGroup.leftRel Stab) h₁ h₂ ↔ h₁ • R₀ = h₂ • R₀ := by
    intro h₁ h₂
    rw [QuotientGroup.leftRel_apply]
    change (h₁⁻¹ * h₂) • R₀ = R₀ ↔ h₁ • R₀ = h₂ • R₀
    rw [mul_smul]
    constructor
    · intro h
      have h2 := congrArg (fun x => h₁ • x) h
      simpa [smul_inv_smul] using h2.symm
    · intro h
      rw [← h, inv_smul_smul]
  let qToOrb : (H ⧸ Stab) → Set.range (fun h : H => h • R₀) :=
    Quotient.lift (fun h : H => ⟨h • R₀, h, rfl⟩) (fun h₁ h₂ hrel => Subtype.ext ((hrel_iff h₁ h₂).mp hrel))
  have hqToOrb_bij : Function.Bijective qToOrb := by
    constructor
    · intro q₁ q₂ heq
      induction q₁ using Quotient.inductionOn with | h h₁ =>
      induction q₂ using Quotient.inductionOn with | h h₂ =>
      apply Quotient.sound
      exact (hrel_iff h₁ h₂).mpr (congrArg Subtype.val heq)
    · rintro ⟨_, h, rfl⟩
      exact ⟨Quotient.mk _ h, rfl⟩
  have hH_split : Nat.card H = Nat.card Stab * Nat.card (Set.range fun h : H => h • R₀) := by
    have h1 := Subgroup.card_mul_index Stab
    rw [Subgroup.index_eq_card, Nat.card_congr (Equiv.ofBijective qToOrb hqToOrb_bij)] at h1
    exact h1.symm
  have hG_split : Nat.card G = Nat.card H * degE := by
    have h1 := Subgroup.card_mul_index H
    rw [hidx] at h1
    exact h1.symm
  -- (3) Lift invariance under any surjective homomorphism `π : G' →* G`
  have hpre_mass : ∀ S : Set G,
      (Nat.card (π ⁻¹' S) : ℝ) / (Nat.card G' : ℝ) = (Nat.card S : ℝ) / (Nat.card G : ℝ) := by
    intro S
    let sec : G → G' := fun g => Classical.choose (hπ_surj g)
    have hsec : ∀ g : G, π (sec g) = g := fun g => Classical.choose_spec (hπ_surj g)
    let ePre : (S × π.ker) ≃ (π ⁻¹' S : Set G') :=
      { toFun := fun p => ⟨sec p.1.1 * p.2.1, by
          show π (sec p.1.1 * p.2.1) ∈ S
          rw [map_mul, hsec, p.2.2, mul_one]
          exact p.1.2⟩
        invFun := fun x => (⟨π x.1, x.2⟩, ⟨(sec (π x.1))⁻¹ * x.1, by
          show π ((sec (π x.1))⁻¹ * x.1) = 1
          rw [map_mul, map_inv, hsec, inv_mul_cancel]⟩)
        left_inv := fun ⟨⟨g, hg⟩, ⟨k, hk⟩⟩ => by
          apply Prod.ext
          · apply Subtype.ext
            show π (sec g * k) = g
            rw [map_mul, hsec, hk, mul_one]
          · apply Subtype.ext
            show (sec (π (sec g * k)))⁻¹ * (sec g * k) = k
            have hπgk : π (sec g * k) = g := by rw [map_mul, hsec, hk, mul_one]
            rw [hπgk, inv_mul_cancel_left]
        right_inv := fun ⟨x, hx⟩ => by
          apply Subtype.ext
          show sec (π x) * ((sec (π x))⁻¹ * x) = x
          rw [mul_inv_cancel_left] }
    let eAll : (G × π.ker) ≃ G' :=
      { toFun := fun p => sec p.1 * p.2.1
        invFun := fun x => (π x, ⟨(sec (π x))⁻¹ * x, by
          show π ((sec (π x))⁻¹ * x) = 1
          rw [map_mul, map_inv, hsec, inv_mul_cancel]⟩)
        left_inv := fun ⟨g, ⟨k, hk⟩⟩ => by
          apply Prod.ext
          · show π (sec g * k) = g
            rw [map_mul, hsec, hk, mul_one]
          · apply Subtype.ext
            show (sec (π (sec g * k)))⁻¹ * (sec g * k) = k
            have hπgk : π (sec g * k) = g := by rw [map_mul, hsec, hk, mul_one]
            rw [hπgk, inv_mul_cancel_left]
        right_inv := fun x => by
          show sec (π x) * ((sec (π x))⁻¹ * x) = x
          rw [mul_inv_cancel_left] }
    have hcard_pre : Nat.card (π ⁻¹' S) = Nat.card S * Nat.card π.ker := by
      rw [← Nat.card_congr ePre, Nat.card_prod]
    have hcard_G' : Nat.card G' = Nat.card G * Nat.card π.ker := by
      rw [← Nat.card_congr eAll, Nat.card_prod]
    have hker_pos : (0 : ℝ) < (Nat.card π.ker : ℝ) := by
      have : Nonempty π.ker := ⟨⟨1, π.ker.one_mem⟩⟩
      exact Nat.cast_pos.mpr Nat.card_pos
    rw [hcard_pre, hcard_G', Nat.cast_mul, Nat.cast_mul, mul_div_mul_right _ _ hker_pos.ne']
  -- (4) Lower bound `(2^(-(s * n^2))) / degE ≤ |P_ref| / |G|`
  have hG_pos : (0 : ℝ) < (Nat.card G : ℝ) := by
    have : Nonempty G := ⟨1⟩
    exact Nat.cast_pos.mpr Nat.card_pos
  have hdegE_pos : 0 < degE := by
    have h1 : 0 < Nat.card G := by
      have : Nonempty G := ⟨1⟩
      exact Nat.card_pos
    rw [hG_split] at h1
    exact Nat.pos_of_mul_pos_left h1
  have hdegE_posR : (0 : ℝ) < (degE : ℝ) := Nat.cast_pos.mpr hdegE_pos
  have hpow2_pos : (0 : ℝ) < (2 : ℝ) ^ (s * n ^ 2) := pow_pos (by norm_num) _
  have hle_G : (Nat.card G : ℝ) ≤ (Nat.card P_ref : ℝ) * (2 : ℝ) ^ (s * n ^ 2) * (degE : ℝ) := by
    have hnat : Nat.card G ≤ Nat.card P_ref * 2 ^ (s * n ^ 2) * degE := by
      rw [hG_split, hH_split, hcard_ref]
      exact Nat.mul_le_mul_right degE (Nat.mul_le_mul_left (Nat.card Stab) horb_le)
    exact_mod_cast hnat
  have hmass_lb : ((2 : ℝ) ^ (-((s * n ^ 2 : ℕ) : ℤ))) / (degE : ℝ) ≤
      (Nat.card P_ref : ℝ) / (Nat.card G : ℝ) := by
    rw [zpow_neg, zpow_natCast, div_eq_mul_inv, ← mul_inv, inv_eq_one_div,
      div_le_div_iff₀ (mul_pos hpow2_pos hdegE_posR) hG_pos]
    linarith
  have hpre_ref := hpre_mass P_ref
  have hpre_tr := hpre_mass P_tr
  refine ⟨horb_le, hmass_eq, hpre_ref, hpre_tr, ?_, ?_⟩
  · rw [hpre_ref]; exact hmass_lb
  · rw [hpre_tr, ← hmass_eq]; exact hmass_lb

/-- **End-to-End Lifted Packet Mass Lower Bound Along the Comparison Sequence (`v1` lines 2012–2024):**
Connects the numerical orbit bound in `lemma51_sequence_limits` directly to a sequence of finite
Galois data extensions `(G m, H m, G' m, π m)` with `[G m : H m] = degE` and mod-`2^(s_m)`
diagonal action `ρ m`: proves that for all sufficiently large `m ≥ m₀`, BOTH lifted packets
`π_m⁻¹(P_ref m)` and `π_m⁻¹(P_tr m)` satisfy the exact Theorem 4.3 mass threshold
`(kSeq m)^(-1/2 + 1/8) ≤ min (mass(π_m⁻¹ P_ref m)) (mass(π_m⁻¹ P_tr m))`! -/
theorem lemma51_lifted_packet_mass_eventually_ge_kpow
    {d n degE c : ℕ} {ν τ B_res : ℝ}
    (hdegE : 0 < degE)
    (hν : 0 < ν) (hτ : 0 < τ) (hτB : τ < B_res)
    (hτ_n : τ * (4 * (n : ℝ) ^ 2) < 1)
    (ℓSeq : ℕ → ℕ) (hprime : ∀ m, Nat.Prime (ℓSeq m))
    (hℓ_unb : ∀ M : ℕ, ∃ m₀ : ℕ, ∀ m, m₀ ≤ m → M ≤ ℓSeq m)
    (tSeq : ℕ → ℕ)
    (ht_sub : ∀ δ : ℝ, 0 < δ → ∃ m₁ : ℕ, ∀ m, m₁ ≤ m →
      (tSeq m : ℝ) ≤ (c : ℝ) + δ * Real.logb 2 (ℓSeq m : ℝ))
    (G G' X : ℕ → Type*)
    [∀ m, Group (G m)] [∀ m, Fintype (G m)]
    [∀ m, Group (G' m)] [∀ m, Fintype (G' m)]
    (H : ∀ m, Subgroup (G m)) (hidx : ∀ m, (H m).index = degE)
    [∀ m, MulAction (H m) (X m)]
    (R₀ : ∀ m, X m) (γ : ∀ m, H m)
    (ρ : ∀ m, H m →
      Matrix (Fin n) (Fin n)
        (ZMod (2 ^ (Nat.floor (τ * Real.logb 2 (Nat.ceil ((ℓSeq m : ℝ) ^ ν) : ℝ))))))
    (hfactor : ∀ m (h₁ h₂ : H m), ρ m h₁ = ρ m h₂ → h₁ • R₀ m = h₂ • R₀ m)
    (π : ∀ m, G' m →* G m) (hπ_surj : ∀ m, Function.Surjective (π m)) :
    let kSeq : ℕ → ℝ := fun m => (Nat.ceil ((ℓSeq m : ℝ) ^ ν) : ℝ)
    let P_ref : ∀ m, Set (G m) := fun m => { g : G m | ∃ h : H m, (h : G m) = g ∧ h • R₀ m = R₀ m }
    let P_tr : ∀ m, Set (G m) := fun m => { g : G m | ∃ h : H m, (h : G m) = g ∧ h • R₀ m = γ m • R₀ m }
    ∃ m₀ : ℕ, ∀ m, m₀ ≤ m →
      (kSeq m) ^ (-(1 : ℝ) / 2 + 1 / 8) ≤
        (Nat.card ((π m) ⁻¹' P_ref m) : ℝ) / (Nat.card (G' m) : ℝ) ∧
      (kSeq m) ^ (-(1 : ℝ) / 2 + 1 / 8) ≤
        (Nat.card ((π m) ⁻¹' P_tr m) : ℝ) / (Nat.card (G' m) : ℝ) := by
  intro kSeq P_ref P_tr
  obtain ⟨⟨m₀, hm₀⟩, _, _, _⟩ :=
    lemma51_sequence_limits (d := d) (n := n) hdegE hν hτ hτB hτ_n ℓSeq hprime hℓ_unb tSeq ht_sub
  refine ⟨m₀, fun m hm => ?_⟩
  have hmass_num := (hm₀ m hm).2.2.2
  have hpkt := packet_orbit_and_lifted_mass_bound (H m) (hidx m) (R₀ m) (γ m)
    (ρ m) (hfactor m) (π m) (hπ_surj m)
  exact ⟨hmass_num.trans hpkt.2.2.2.2.1, hmass_num.trans hpkt.2.2.2.2.2⟩

/-- **Wire-Order Two-Residue Contradiction (`v1` lines 2026–2043, 2090–2135):**
Connects the limiting hot sizes (`2 * d * τ`, `2 * τ`, `τ > 0`) obtained from the comparison
sequence directly to the TWO subgroup residue measurements (`H₁ = Δ + R, H₂ = Δ` vs
`H₁' = Δ + γR, H₂' = Δ`) on the two limiting Hodge states `(X₁, X₂)` in `W : WireOrderSystem`:
1. Proves from `W`'s axioms alone that any surjective homomorphism `f : G ↠ G'` pushes `hot` to
   `hot` (`W.pushforward f (W.hot G) = W.hot G'`);
2. From the reference-packet hot quotient `q_AU_!(J) = hot(AUmodΔ)` and arrow `J → X₁`, proves
   `W.restrict incl_qR (W.pushforward q X₁) = W.hot qR`, hence its size is `2 * d * τ`;
3. From equality of the two residue measurements (`size(X₁|_{H₁}) = size(X₂|_{H₁'})` and
   `size(X₁|_{H₂}) = size(X₂|_{H₂'})`) plus split-sequence additivity on `0 → Δ → Δ + R' → qR' → 0`,
   proves `W.restrict incl_D' (W.pushforward q X₂) = W.hot D'`;
4. From the translated-packet factorization `f = lam_bar ∘ q`, `lam_bar ∘ incl_D' = j₁ ∘ f₁`
   with surjective `f₁ : D' ↠ B₁` and cold low-digit residue `W.size (W.restrict j₁ Z) ≤ 0`,
   derives `2 * τ ≤ 0`, contradicting `0 < τ` (`False`)! -/
theorem lemma51_wire_two_residue_contradiction
    (W : WireOrderSystem) {d : ℕ} {τ : ℝ} (hτ : 0 < τ)
    (A AmodΔ AUmodΔ qR D' H₁ H₂ H₁' H₂' JObj B₀ B₁ : W.Obj)
    (X₁ X₂ : W.State A) (J : W.State JObj) (Z : W.State B₀)
    (incl₁ : W.Hom H₁ A) (incl₂ : W.Hom H₂ A)
    (incl₁' : W.Hom H₁' A) (incl₂' : W.Hom H₂' A)
    (q : W.Hom A AmodΔ) (hq : W.IsSurj q)
    (incl_qR : W.Hom qR AmodΔ) (hincl_qR : W.IsInj incl_qR)
    (incl_D' : W.Hom D' AmodΔ) (hincl_D' : W.IsInj incl_D')
    (i_J : W.Hom JObj A) (q_AU : W.Hom JObj AUmodΔ) (hq_AU : W.IsSurj q_AU)
    (i_bar : W.Hom AUmodΔ AmodΔ) (qR_to_AU : W.Hom qR AUmodΔ)
    (f_row : W.Hom A B₀) (lam_bar : W.Hom AmodΔ B₀)
    (j₁ : W.Hom B₁ B₀) (hj₁ : W.IsInj j₁)
    (f₁ : W.Hom D' B₁) (hf₁ : W.IsSurj f₁)
    (hlog_qR : W.logCard qR = 2 * (d : ℝ) * τ)
    (hlog_D' : W.logCard D' = 2 * (d : ℝ) * τ)
    (hlog_B₁ : W.logCard B₁ = 2 * τ)
    -- Equality of the TWO subgroup residue measurements (from Theorem 4.3):
    (hmeas₁ : W.size (W.restrict incl₁ X₁) = W.size (W.restrict incl₁' X₂))
    (hmeas₂ : W.size (W.restrict incl₂ X₁) = W.size (W.restrict incl₂' X₂))
    -- Split-sequence additivity on `0 → Δ → Δ + R' → qR' → 0`:
    (hsplit₁ : W.size (W.restrict incl₁ X₁) - W.size (W.restrict incl₂ X₁) =
      W.size (W.restrict incl_qR (W.pushforward q X₁)))
    (hsplit₂ : W.size (W.restrict incl₁' X₂) - W.size (W.restrict incl₂' X₂) =
      W.size (W.restrict incl_D' (W.pushforward q X₂)))
    -- Reference packet arrows & hot quotient `J / Δ = hot(A_U / Δ)`:
    (harrow_J : W.Arrow i_J J X₁)
    (hcomm_ref : W.compHom q i_J = W.compHom i_bar q_AU)
    (hcomm_qR : W.compHom i_bar qR_to_AU = incl_qR)
    (hJ_hot : W.pushforward q_AU J = W.hot AUmodΔ)
    -- Translated packet arrows & cold low-digit residue `Z_{B₁}`:
    (harrow_row : W.Arrow f_row X₂ Z)
    (hcomm_lam : f_row = W.compHom lam_bar q)
    (hcomm_tr : W.compHom lam_bar incl_D' = W.compHom j₁ f₁)
    (hcold_B₁ : W.size (W.restrict j₁ Z) ≤ 0) :
    False := by
  -- Step 1: Surjections push `hot` to `hot` in `WireOrderSystem`
  have hpush_hot : W.pushforward f₁ (W.hot D') = W.hot B₁ := by
    have hcons := W.size_conservation f₁ hf₁ (W.hot D')
    have hcard := W.logCard_surj f₁ hf₁
    have hker_le : W.size (W.kerState f₁ (W.hot D')) ≤ W.logCard (W.kerObj f₁) := by
      rw [← W.size_hot (W.kerObj f₁)]
      exact W.size_mono (W.le_hot _)
    have hpf_le : W.size (W.pushforward f₁ (W.hot D')) ≤ W.logCard B₁ := by
      rw [← W.size_hot B₁]
      exact W.size_mono (W.le_hot _)
    rw [W.size_hot D'] at hcons
    have hpf_eq : W.size (W.pushforward f₁ (W.hot D')) = W.size (W.hot B₁) := by
      rw [W.size_hot B₁]
      linarith
    exact W.eq_of_le_of_size_eq (W.le_hot _) hpf_eq
  -- Step 2: Reference packet — `(X₁ / Δ)_{qR} = hot(qR)`
  have h1 : W.Arrow (W.compHom q i_J) J (W.pushforward q X₁) :=
    W.arrow_comp harrow_J (W.arrow_pushforward_proj q hq X₁)
  rw [hcomm_ref] at h1
  have h2 : W.Arrow i_bar (W.hot AUmodΔ) (W.pushforward q X₁) := by
    rw [← hJ_hot]
    exact W.arrow_quot_descend q_AU hq_AU i_bar J (W.pushforward q X₁) h1
  have h3 : W.Arrow incl_qR (W.hot qR) (W.pushforward q X₁) := by
    rw [← hcomm_qR]
    exact W.arrow_comp (W.arrow_to_hot qR_to_AU (W.hot qR)) h2
  have h4 : W.Arrow (W.idHom qR) (W.hot qR) (W.restrict incl_qR (W.pushforward q X₁)) := by
    rw [W.arrow_restrict_iff incl_qR hincl_qR, W.compHom_id]
    exact h3
  have hqR_hot : W.restrict incl_qR (W.pushforward q X₁) = W.hot qR :=
    W.le_antisymm (W.le_hot _) (W.le_of_arrow_id h4)
  -- Step 3: Two-measurement equality transfers hotness to `Z' = (X₂ / Δ)_{D'}`
  have hD'_size : W.size (W.restrict incl_D' (W.pushforward q X₂)) = W.size (W.hot D') := by
    rw [← hsplit₂, ← hmeas₁, ← hmeas₂, hsplit₁, hqR_hot, W.size_hot qR, W.size_hot D',
      hlog_qR, hlog_D']
  have hD'_hot : W.restrict incl_D' (W.pushforward q X₂) = W.hot D' :=
    W.eq_of_le_of_size_eq (W.le_hot _) hD'_size
  -- Step 4: Translated packet — `f₁_!(hot D') = hot B₁ ≤ Z_{B₁}` contradicts `2 * τ > 0`
  have hlam_bar : W.Arrow lam_bar (W.pushforward q X₂) Z := by
    apply W.arrow_quot_descend q hq lam_bar X₂ Z
    rwa [← hcomm_lam]
  have hD'_to_Z : W.Arrow (W.compHom lam_bar incl_D') (W.hot D') Z := by
    rw [← hD'_hot]
    exact W.arrow_comp (W.arrow_restrict_incl incl_D' hincl_D' (W.pushforward q X₂)) hlam_bar
  rw [hcomm_tr] at hD'_to_Z
  have hf₁_arr : W.Arrow f₁ (W.hot D') (W.restrict j₁ Z) :=
    (W.arrow_restrict_iff j₁ hj₁ f₁ (W.hot D') Z).mpr hD'_to_Z
  have hle_B₁ : W.le (W.hot B₁) (W.restrict j₁ Z) := by
    rw [← hpush_hot]
    exact (W.arrow_iff_pushforward_le f₁ hf₁ (W.hot D') (W.restrict j₁ Z)).mp hf₁_arr
  have hsize_le : W.size (W.hot B₁) ≤ W.size (W.restrict j₁ Z) := W.size_mono hle_B₁
  rw [W.size_hot B₁, hlog_B₁] at hsize_le
  linarith

/-- **Concrete Galois Orbit & Lifted Packet Mass Bound on the Actual Embedded `R` (`v1` lines 2012–2024):**
Instantiates `packet_orbit_and_lifted_mass_bound` on the CONCRETE subgroup space
`X = AddSubgroup ((Fin n → ZMod (2^s)) × (Fin n → ZMod (2^s)))` with base point
`R₀ = adaptedModSubgroup b` and diagonal action `h • S = S.map (diagModMulVecHom (ρ h).val)`:
1. `(adaptedModSubgroup b).map (scaleEmbedTwo hsN) = (dyadicAdaptedEmbed hsN b).range`;
2. Whenever `(ρ γ_H).val = γ.map (PadicInt.toZModPow s)`, the embedded translate is LITERALLY
   `((adaptedModSubgroup b).map (diagModMulVecHom (ρ γ_H).val)).map (scaleEmbedTwo hsN) =
     (dyadicTranslatedEmbed hsN γ b).range`;
3. Both lifted packets `π ⁻¹' galRefPacket H ρ b` and `π ⁻¹' galTrPacket H ρ b γ_H` have equal
   mass `≥ 2^(-(s * n^2 : ℤ)) / degE`! -/
theorem concrete_galois_orbit_and_lifted_mass_bound
    {d n s N degE : ℕ} (hsN : 2 ^ s ∣ N)
    (b : Fin d → (Fin n → ℤ))
    (γ : Matrix (Fin n) (Fin n) ℤ_[2])
    {G G' : Type*} [Group G] [Fintype G] [Group G'] [Fintype G']
    (H : Subgroup G) (hidx : H.index = degE)
    (ρ : H →* Matrix.GeneralLinearGroup (Fin n) (ZMod (2 ^ s)))
    (γ_H : H) (hγ_eq : (ρ γ_H).val = γ.map (PadicInt.toZModPow s))
    (π : G' →* G) (hπ_surj : Function.Surjective π) :
    (adaptedModSubgroup (s := s) b).map (scaleEmbedTwo hsN) = (dyadicAdaptedEmbed hsN b).range ∧
    ((adaptedModSubgroup (s := s) b).map (diagModMulVecHom (ρ γ_H).val)).map (scaleEmbedTwo hsN) =
      (dyadicTranslatedEmbed hsN γ b).range ∧
    (Nat.card (π ⁻¹' galRefPacket H ρ b) : ℝ) / (Nat.card G' : ℝ) =
      (Nat.card (π ⁻¹' galTrPacket H ρ b γ_H) : ℝ) / (Nat.card G' : ℝ) ∧
    ((2 : ℝ) ^ (-((s * n ^ 2 : ℕ) : ℤ))) / (degE : ℝ) ≤
      (Nat.card (π ⁻¹' galRefPacket H ρ b) : ℝ) / (Nat.card G' : ℝ) ∧
    ((2 : ℝ) ^ (-((s * n ^ 2 : ℕ) : ℤ))) / (degE : ℝ) ≤
      (Nat.card (π ⁻¹' galTrPacket H ρ b γ_H) : ℝ) / (Nat.card G' : ℝ) := by
  -- (1) `(adaptedModSubgroup b).map (scaleEmbedTwo hsN) = (dyadicAdaptedEmbed hsN b).range`
  have hcomm_scale : ∀ (z : ℤ) (a : ZMod (2 ^ s)),
      scaleEmbed (2 ^ s) N hsN (a * (z : ZMod (2 ^ s))) =
        scaleEmbed (2 ^ s) N hsN a * (z : ZMod N) := by
    intro z a
    have h1 : a * (z : ZMod (2 ^ s)) = z • a := by rw [zsmul_eq_mul, mul_comm]
    have h2 : scaleEmbed (2 ^ s) N hsN a * (z : ZMod N) = z • scaleEmbed (2 ^ s) N hsN a := by
      rw [zsmul_eq_mul, mul_comm]
    rw [h1, h2, map_zsmul]
  have hR_eq : (adaptedModSubgroup (s := s) b).map (scaleEmbedTwo hsN) =
      (dyadicAdaptedEmbed hsN b).range := by
    ext x
    simp only [AddSubgroup.mem_map, adaptedModSubgroup, AddMonoidHom.mem_range,
      exists_exists_eq_and]
    constructor
    · rintro ⟨u, rfl⟩
      refine ⟨u, ?_⟩
      ext i <;> simp only [dyadicAdaptedEmbed, scaleEmbedTwo, AddMonoidHom.coe_mk, ZeroHom.coe_mk,
        map_sum, hcomm_scale]
    · rintro ⟨u, rfl⟩
      refine ⟨u, ?_⟩
      ext i <;> simp only [dyadicAdaptedEmbed, scaleEmbedTwo, AddMonoidHom.coe_mk, ZeroHom.coe_mk,
        map_sum, hcomm_scale]
  -- (2) `((adaptedModSubgroup b).map (diagModMulVecHom (ρ γ_H).val)).map (scaleEmbedTwo hsN) = (dyadicTranslatedEmbed hsN γ b).range`
  have hTr_eq : ((adaptedModSubgroup (s := s) b).map (diagModMulVecHom (ρ γ_H).val)).map
      (scaleEmbedTwo hsN) = (dyadicTranslatedEmbed hsN γ b).range := by
    have hvec : ∀ (u : Fin d → ZMod (2 ^ s)) (i : Fin n),
        ((γ.map (PadicInt.toZModPow s)).mulVec
          (fun r => Finset.univ.sum fun k : Fin d => u k * (b k r : ZMod (2 ^ s)))) i =
        Finset.univ.sum fun k : Fin d =>
          u k * PadicInt.toZModPow s (γ.mulVec (fun r => (b k r : ℤ_[2])) i) := by
      intro u i
      simp only [Matrix.mulVec, dotProduct, Matrix.map_apply, Finset.mul_sum, map_sum,
        map_mul, map_intCast]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun k _ => ?_
      refine Finset.sum_congr rfl fun r _ => by ring
    ext x
    simp only [AddSubgroup.mem_map, adaptedModSubgroup, AddMonoidHom.mem_range,
      exists_exists_eq_and]
    constructor
    · rintro ⟨u, rfl⟩
      refine ⟨u, ?_⟩
      ext i <;>
        simp only [dyadicTranslatedEmbed, scaleEmbedTwo, diagModMulVecHom,
          AddMonoidHom.coe_mk, ZeroHom.coe_mk, hγ_eq, hvec]
    · rintro ⟨u, rfl⟩
      refine ⟨u, ?_⟩
      ext i <;>
        simp only [dyadicTranslatedEmbed, scaleEmbedTwo, diagModMulVecHom,
          AddMonoidHom.coe_mk, ZeroHom.coe_mk, hγ_eq, hvec]
  -- (3) Concrete `MulAction H (AddSubgroup ((Fin n → ZMod (2^s))^2))` via `ρ`
  let instAct : MulAction H (AddSubgroup ((Fin n → ZMod (2 ^ s)) × (Fin n → ZMod (2 ^ s)))) :=
    { smul := fun h S => S.map (diagModMulVecHom (ρ h).val)
      one_smul := fun S => by
        change S.map (diagModMulVecHom (ρ 1).val) = S
        rw [map_one]
        have hid : diagModMulVecHom (1 : Matrix (Fin n) (Fin n) (ZMod (2 ^ s))) =
            AddMonoidHom.id _ := by
          ext u i <;> simp [diagModMulVecHom]
        change S.map (diagModMulVecHom (1 : Matrix (Fin n) (Fin n) (ZMod (2 ^ s)))) = S
        rw [hid, AddSubgroup.map_id]
      mul_smul := fun h₁ h₂ S => by
        change S.map (diagModMulVecHom (ρ (h₁ * h₂)).val) =
          (S.map (diagModMulVecHom (ρ h₂).val)).map (diagModMulVecHom (ρ h₁).val)
        rw [map_mul, AddSubgroup.map_map]
        congr 1
        ext u i <;> simp [diagModMulVecHom, Matrix.mulVec_mulVec] }
  let _ := instAct
  have hpkt := packet_orbit_and_lifted_mass_bound (n := n) (s := s) (degE := degE)
    H hidx (adaptedModSubgroup (s := s) b) γ_H (fun h => (ρ h).val)
    (fun h₁ h₂ heq => by change (adaptedModSubgroup b).map (diagModMulVecHom (ρ h₁).val) =
      (adaptedModSubgroup b).map (diagModMulVecHom (ρ h₂).val); rw [heq])
    π hπ_surj
  have h1 := hpkt.2.1
  have h2 := hpkt.2.2.1
  have h3 := hpkt.2.2.2.1
  have h4 := hpkt.2.2.2.2.1
  have h5 := hpkt.2.2.2.2.2
  refine ⟨hR_eq, hTr_eq, ?_, h4, h5⟩
  exact h2.trans (h1.trans h3.symm)

/-! #### Part 6: Deriving Integral `ℚ`-Spanning Family `pBasis` & Uniform Dyadic Denominator `dyadicDenomExp` from `ℚ_[2]`-Spanning -/

/-- **Section 5.1 Integral `ℚ`-Spanning Family & Uniform `2`-Adic Denominator Clearing (`v1` lines 1902–1909, 1954–1985):**
Given ONLY that every `f ∈ rowSpace` lies in the `ℚ_[2]`-linear span of
`{gammaRowOfMat lam (γMat j) | j : Fin numGamma}` on the standard basis `Pi.single r 1`,
constructs in Lean:
1. an integral `ℚ`-spanning family `pBasis : Fin numBasis → (Fin n → ℤ) →ₗ[ℤ] ℤ` of `rowSpace`
   (by clearing rational denominators of `Module.finBasis ℚ rowSpace`; not claimed to be a
   saturated `ℤ`-basis of `P ∩ Λ∨`),
2. exact vanishing on `saturatedLattice (rowSpaceAnnihilator rowSpace)` (`hpBasis_mem`) and
   separation outside it (`hpBasis_sep`), and
3. ONE uniform `dyadicDenomExp : ℕ` (clearing all `numBasis * numGamma` `2`-adic denominators via
   `‖(2 : ℚ_[2]) ^ e * c‖ = ‖c‖ / 2^e ≤ 1`) yielding `hSpan_dyadic` (with `bCoeff i` chosen
   independently of `v`) for all `i` and all `v`! -/
theorem rowSpace_integral_basis_and_dyadic_span
    {n numGamma : ℕ}
    (lam : (Fin n → ℤ) →ₗ[ℤ] ℤ)
    (rowSpace : Submodule ℚ ((Fin n → ℚ) →ₗ[ℚ] ℚ))
    (γMat : Fin numGamma → Matrix (Fin n) (Fin n) ℤ_[2])
    (hRowSpace_in_gamma_span_Q2 :
      ∀ f ∈ rowSpace, ∃ c : Fin numGamma → ℚ_[2],
        ∀ r : Fin n,
          ((f (Pi.single r 1) : ℚ) : ℚ_[2]) =
            Finset.univ.sum (fun j =>
              c j * ((gammaRowOfMat lam (γMat j) (Pi.single r 1) : ℤ_[2]) : ℚ_[2]))) :
    ∃ (numBasis : ℕ)
      (pBasis : Fin numBasis → (Fin n → ℤ) →ₗ[ℤ] ℤ)
      (dyadicDenomExp : ℕ),
      (∀ i, ∀ v ∈ saturatedLattice (rowSpaceAnnihilator rowSpace), pBasis i v = 0) ∧
      (∀ v : Fin n → ℤ,
        v ∉ saturatedLattice (rowSpaceAnnihilator rowSpace) → ∃ i, pBasis i v ≠ 0) ∧
      (∀ (i : Fin numBasis) (v : Fin n → ℤ),
        ∃ b : Fin numGamma → ℤ_[2],
          (((2 : ℤ) ^ dyadicDenomExp * pBasis i v : ℤ) : ℤ_[2]) =
            Finset.univ.sum (fun j => b j * gammaRowOfMat lam (γMat j) v)) := by
  classical
  let numBasis : ℕ := Module.finrank ℚ rowSpace
  let bR := Module.finBasis ℚ rowSpace
  -- Clear rational denominators of each basis functional `f_i := (bR i).1` on `Pi.single r 1`
  let D_rat : Fin numBasis → ℕ := fun i =>
    Finset.univ.prod (fun r : Fin n => ((bR i).1 (Pi.single r 1)).den)
  have hD_pos : ∀ i : Fin numBasis, 0 < D_rat i := fun i =>
    Finset.prod_pos (fun r _ => ((bR i).1 (Pi.single r 1)).den_pos)
  let aInt : Fin numBasis → Fin n → ℤ := fun i r =>
    ((bR i).1 (Pi.single r 1)).num * ((D_rat i / ((bR i).1 (Pi.single r 1)).den : ℕ) : ℤ)
  have haInt_cast : ∀ (i : Fin numBasis) (r : Fin n),
      (aInt i r : ℚ) = (D_rat i : ℚ) * (bR i).1 (Pi.single r 1) := by
    intro i r
    set q : ℚ := (bR i).1 (Pi.single r 1)
    have hdvd : q.den ∣ D_rat i := Finset.dvd_prod_of_mem _ (Finset.mem_univ r)
    have hmul : q * (q.den : ℚ) = (q.num : ℚ) := Rat.mul_den_eq_num q
    have hdiv_cast : ((D_rat i / q.den : ℕ) : ℚ) * (q.den : ℚ) = (D_rat i : ℚ) := by
      exact_mod_cast Nat.div_mul_cancel hdvd
    change ((q.num * ((D_rat i / q.den : ℕ) : ℤ) : ℤ) : ℚ) = (D_rat i : ℚ) * q
    push_cast
    calc (q.num : ℚ) * ((D_rat i / q.den : ℕ) : ℚ)
        = (q * (q.den : ℚ)) * ((D_rat i / q.den : ℕ) : ℚ) := by rw [hmul]
      _ = (((D_rat i / q.den : ℕ) : ℚ) * (q.den : ℚ)) * q := by ring
      _ = (D_rat i : ℚ) * q := by rw [hdiv_cast]
  let pBasis : Fin numBasis → (Fin n → ℤ) →ₗ[ℤ] ℤ := fun i =>
    { toFun := fun v => Finset.univ.sum (fun r : Fin n => aInt i r * v r)
      map_add' := fun v₁ v₂ => by simp [mul_add, Finset.sum_add_distrib]
      map_smul' := fun c v => by
        simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum]
        refine Finset.sum_congr rfl fun r _ => by ring }
  have hpBasis_cast : ∀ (i : Fin numBasis) (v : Fin n → ℤ),
      (pBasis i v : ℚ) = (D_rat i : ℚ) * (bR i).1 (fun r => (v r : ℚ)) := by
    intro i v
    have hv_decomp : (fun r : Fin n => (v r : ℚ)) =
        Finset.univ.sum (fun r : Fin n => (v r : ℚ) • Pi.single r (1 : ℚ)) := by
      ext r; simp [Finset.sum_apply, Pi.single_apply]
    conv_rhs => rw [hv_decomp, map_sum]
    simp only [pBasis, LinearMap.coe_mk, AddHom.coe_mk, map_smul, smul_eq_mul]
    push_cast
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun r _ => ?_
    rw [haInt_cast i r]; ring
  have hpBasis_mem : ∀ i, ∀ v ∈ saturatedLattice (rowSpaceAnnihilator rowSpace), pBasis i v = 0 := by
    intro i v hv
    have hf0 : (bR i).1 (fun r => (v r : ℚ)) = 0 := hv (bR i).1 (bR i).2
    have hq0 : (pBasis i v : ℚ) = 0 := by rw [hpBasis_cast i v, hf0, mul_zero]
    exact Int.cast_eq_zero.mp hq0
  have hpBasis_sep : ∀ v : Fin n → ℤ,
      v ∉ saturatedLattice (rowSpaceAnnihilator rowSpace) → ∃ i, pBasis i v ≠ 0 := by
    intro v hv
    by_contra hall
    push Not at hall
    apply hv
    intro f hf
    have hcomb := bR.sum_repr ⟨f, hf⟩
    have hfeq : f = Finset.univ.sum (fun i : Fin numBasis => (bR.repr ⟨f, hf⟩ i) • (bR i).1) := by
      have hval := congrArg Subtype.val hcomb
      rw [Submodule.coe_sum] at hval
      exact hval.symm
    rw [hfeq, LinearMap.sum_apply]
    apply Finset.sum_eq_zero
    intro i _
    rw [LinearMap.smul_apply, smul_eq_mul]
    have hpi0 : (pBasis i v : ℚ) = 0 := by exact_mod_cast hall i
    rw [hpBasis_cast i v] at hpi0
    have hD_ne : (D_rat i : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (hD_pos i).ne'
    have hfi0 : (bR i).1 (fun r => (v r : ℚ)) = 0 := (mul_eq_zero.mp hpi0).resolve_left hD_ne
    change (bR.repr ⟨f, hf⟩ i) * (bR i).1 (fun r => (v r : ℚ)) = 0
    rw [hfi0, mul_zero]
  -- Extract `ℚ_[2]`-spanning coefficients for each `i : Fin numBasis` and clear all `2`-adic denominators
  choose cRaw hcRaw using fun i : Fin numBasis => hRowSpace_in_gamma_span_Q2 (bR i).1 (bR i).2
  let cScaled : Fin numBasis → Fin numGamma → ℚ_[2] := fun i j => (D_rat i : ℚ_[2]) * cRaw i j
  let dyadicDenomExp : ℕ :=
    Nat.ceil (Finset.univ.sum (fun i : Fin numBasis =>
      Finset.univ.sum (fun j : Fin numGamma => ‖cScaled i j‖)))
  have hnorm_le : ∀ (i : Fin numBasis) (j : Fin numGamma),
      ‖(2 : ℚ_[2]) ^ dyadicDenomExp * cScaled i j‖ ≤ 1 := by
    intro i j
    have hle_sum : ‖cScaled i j‖ ≤
        Finset.univ.sum (fun i' : Fin numBasis =>
          Finset.univ.sum (fun j' : Fin numGamma => ‖cScaled i' j'‖)) := by
      have h1 : ‖cScaled i j‖ ≤ Finset.univ.sum (fun j' : Fin numGamma => ‖cScaled i j'‖) :=
        Finset.single_le_sum (f := fun j' => ‖cScaled i j'‖) (fun _ _ => norm_nonneg _) (Finset.mem_univ j)
      have h2 : Finset.univ.sum (fun j' : Fin numGamma => ‖cScaled i j'‖) ≤
          Finset.univ.sum (fun i' : Fin numBasis => Finset.univ.sum (fun j' : Fin numGamma => ‖cScaled i' j'‖)) :=
        Finset.single_le_sum (f := fun i' => Finset.univ.sum (fun j' => ‖cScaled i' j'‖))
          (fun _ _ => Finset.sum_nonneg (fun _ _ => norm_nonneg _)) (Finset.mem_univ i)
      exact h1.trans h2
    have hle_e : ‖cScaled i j‖ ≤ (dyadicDenomExp : ℝ) := hle_sum.trans (Nat.le_ceil _)
    have he_lt_pow : (dyadicDenomExp : ℝ) ≤ (2 : ℝ) ^ dyadicDenomExp := by
      exact_mod_cast (Nat.lt_two_pow_self (n := dyadicDenomExp)).le
    have hle_pow : ‖cScaled i j‖ ≤ (2 : ℝ) ^ dyadicDenomExp := hle_e.trans he_lt_pow
    have hpow_pos : (0 : ℝ) < (2 : ℝ) ^ dyadicDenomExp := by positivity
    rw [norm_mul]
    change ‖((2 : ℕ) : ℚ_[2]) ^ dyadicDenomExp‖ * ‖cScaled i j‖ ≤ 1
    rw [Padic.norm_p_pow, zpow_neg, zpow_natCast, Nat.cast_ofNat, inv_mul_le_iff₀ hpow_pos, mul_one]
    exact hle_pow
  let bCoeff : Fin numBasis → Fin numGamma → ℤ_[2] := fun i j =>
    ⟨(2 : ℚ_[2]) ^ dyadicDenomExp * cScaled i j, hnorm_le i j⟩
  refine ⟨numBasis, pBasis, dyadicDenomExp, hpBasis_mem, hpBasis_sep, fun i v => ⟨bCoeff i, ?_⟩⟩
  apply Subtype.ext
  have hv_decomp : v = Finset.univ.sum (fun r : Fin n => (v r) • Pi.single r (1 : ℤ)) := by
    ext r; simp [Finset.sum_apply, Pi.single_apply]
  have hr_eq : ∀ r : Fin n,
      (((2 : ℤ) ^ dyadicDenomExp * aInt i r : ℤ) : ℚ_[2]) =
        Finset.univ.sum (fun j : Fin numGamma =>
          (bCoeff i j : ℚ_[2]) * ((gammaRowOfMat lam (γMat j) (Pi.single r 1) : ℤ_[2]) : ℚ_[2])) := by
    intro r
    have hq2_a : ((aInt i r : ℤ) : ℚ_[2]) = (D_rat i : ℚ_[2]) * ((bR i).1 (Pi.single r 1) : ℚ_[2]) := by
      have h1 := congrArg (Rat.cast : ℚ → ℚ_[2]) (haInt_cast i r)
      simpa using h1
    push_cast
    rw [hq2_a, hcRaw i r, Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    change (2 : ℚ_[2]) ^ dyadicDenomExp * ((D_rat i : ℚ_[2]) * (cRaw i j * _)) =
      ((2 : ℚ_[2]) ^ dyadicDenomExp * ((D_rat i : ℚ_[2]) * cRaw i j)) * _
    ring
  have hlhs : ((((2 : ℤ) ^ dyadicDenomExp * pBasis i v : ℤ) : ℤ_[2]) : ℚ_[2]) =
      Finset.univ.sum (fun r : Fin n =>
        (v r : ℚ_[2]) * (((2 : ℤ) ^ dyadicDenomExp * aInt i r : ℤ) : ℚ_[2])) := by
    rw [PadicInt.coe_intCast]
    simp only [pBasis, LinearMap.coe_mk, AddHom.coe_mk, Finset.mul_sum]
    push_cast
    refine Finset.sum_congr rfl fun r _ => by ring
  have hrhs : ((Finset.univ.sum (fun j : Fin numGamma =>
      bCoeff i j * gammaRowOfMat lam (γMat j) v) : ℤ_[2]) : ℚ_[2]) =
      Finset.univ.sum (fun r : Fin n =>
        (v r : ℚ_[2]) * Finset.univ.sum (fun j : Fin numGamma =>
          (bCoeff i j : ℚ_[2]) * ((gammaRowOfMat lam (γMat j) (Pi.single r 1) : ℤ_[2]) : ℚ_[2]))) := by
    have hgamma_lin : ∀ j : Fin numGamma,
        ((gammaRowOfMat lam (γMat j) v : ℤ_[2]) : ℚ_[2]) =
          Finset.univ.sum (fun r : Fin n =>
            (v r : ℚ_[2]) * ((gammaRowOfMat lam (γMat j) (Pi.single r 1) : ℤ_[2]) : ℚ_[2])) := by
      intro j
      have hlin_z : gammaRowOfMat lam (γMat j) v =
          Finset.univ.sum (fun r : Fin n => (v r : ℤ_[2]) * gammaRowOfMat lam (γMat j) (Pi.single r 1)) := by
        simp only [gammaRowOfMat, Matrix.mulVec, dotProduct, Finset.mul_sum]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun k _ => ?_
        refine Finset.sum_congr rfl fun r _ => ?_
        rw [Finset.sum_eq_single k]
        · simp; ring
        · intro s _ hsk; simp [Pi.single_eq_of_ne hsk]
        · intro hk; exact absurd (Finset.mem_univ k) hk
      rw [hlin_z]
      change PadicInt.Coe.ringHom (Finset.univ.sum _) = _
      rw [map_sum]
      refine Finset.sum_congr rfl fun r _ => ?_
      rw [map_mul, map_intCast]
      rfl
    change PadicInt.Coe.ringHom (Finset.univ.sum _) = _
    rw [map_sum]
    have hterm : ∀ j : Fin numGamma,
        PadicInt.Coe.ringHom (bCoeff i j * gammaRowOfMat lam (γMat j) v) =
          Finset.univ.sum (fun r : Fin n =>
            (v r : ℚ_[2]) * ((bCoeff i j : ℚ_[2]) *
              ((gammaRowOfMat lam (γMat j) (Pi.single r 1) : ℤ_[2]) : ℚ_[2]))) := by
      intro j
      rw [map_mul]
      change (bCoeff i j : ℚ_[2]) * ((gammaRowOfMat lam (γMat j) v : ℤ_[2]) : ℚ_[2]) = _
      rw [hgamma_lin j, Finset.mul_sum]
      refine Finset.sum_congr rfl fun r _ => by ring
    simp_rw [hterm]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun r _ => (Finset.mul_sum _ _ _).symm
  change ((((2 : ℤ) ^ dyadicDenomExp * pBasis i v : ℤ) : ℤ_[2]) : ℚ_[2]) =
    ((Finset.univ.sum (fun j : Fin numGamma =>
      bCoeff i j * gammaRowOfMat lam (γMat j) v) : ℤ_[2]) : ℚ_[2])
  rw [hlhs, hrhs]
  refine Finset.sum_congr rfl fun r _ => by rw [hr_eq r]

end

end IntegralMTBrauer
