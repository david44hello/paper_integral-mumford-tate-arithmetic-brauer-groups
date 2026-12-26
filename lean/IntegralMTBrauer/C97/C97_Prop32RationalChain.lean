-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import IntegralMTBrauer.Defs.PolySpec
public import IntegralMTBrauer.Defs.C97Interfaces
public import IntegralMTBrauer.C97.C97_GaussNormAndSheetSpec
public import IntegralMTBrauer.C97.C97_ApplicationWiring
public import Mathlib.RingTheory.Ideal.Quotient.Operations

@[expose] public section

namespace IntegralMTBrauer

open Polynomial

/-! ## Characteristic-Zero Depressed Cyclic-Cubic Étale-Sheet Family & Active-Slope Prop 3.2 Witnesses

1. **Generalized `Padic3RamField` Embedding:**
   `padic3RamMulEmbed k₀ e₀ he₀ : Padic3RamField k₀ →ₐ[ℚ_[3]] Padic3RamField ((k₀ + 1) * e₀ - 1)`
   sending `π_{k₀} ↦ π_{k₁}^{e₀}` and preserving `padic3RamFieldValuation` exactly.
2. **Characteristic-Zero Depressed Cyclic-Cubic Étale-Sheet Family (`0 < d = m / (k₀ + 1) < 1`):**
   Over `K₀ = Padic3RamField k₀` (ramification index `2 * (k₀ + 1)`) with `γ = π_{k₀}^m`,
   `α = γ^2 = π_{k₀}^{2m}` (`v₀(α) = d`),
   - `denomPoly = 1 - (27/4) γ^{-6} T^2` (`gaussNorm = 1`, since `v₀(27/(4 γ^6)) = 3 - 3d > 0`),
   - `H(T, V) = V^2 - denomPoly(T)` (quadratic étale sheet with `H(0, 1) = 0`, `H_V(0, 1) = 2` unit),
   - `P_sheet(Y) = Y^3 - α Y - T` (`P_sheet' = 3 Y^2 - α` has `HasSheetMinVal = d`),
   - exact integral quadratic Galois polynomials
     `A_±(Y) = (1/2) * (-Y ± (3/γ · Y^2 - 9/(2γ^3) T · Y - 2γ) · V / denomPoly)`
     satisfying `P(A_±) ≡ 0`, `A_+ ∘ A_+ ≡ A_-`, `A_+ ∘ A_- ≡ Y` modulo `(P_sheet, H)` identically!
   *(This is a characteristic-zero depressed cyclic-cubic family over `ℚ_[3]`, not a literal
   characteristic-three Artin--Schreier extension.)*
3. **Active-Interval Interface Consistency Witnesses for `MarkedTorsorRadiusInputC97`:**
   - **Wild (`p = ℓ = 3, n = 2, a = 3 > 1, e = 1, G = u2F3WildSubgroup` of order `3`):**
     `u_join = 0 < 1 = log 3 / log 3`, `compDeg = 1` below `0` and `compDeg = 3 ∣ |G|` on `(0, 1)`,
     `D(u) = (2/3) u`, `Dslope(u) = 2/3` (`hCTT_genus` with `g = 0, b = 1`), firing `hcofinal_cuts`
     on cofinal cuts `b' = (k + 1)/(k + 2)` with `D(b') = 2(k + 1)/(3(k + 2))` via
     `witness_gauss_rational_depressed_cubic (3 * k + 5) (2 * (k + 1))` (base index `6(k + 2)`).
   - **`p ≠ ℓ` (`p = 2, ℓ = 3, n = 2, a = 2 > 1, e = 1, G = {±I} ≤ GL_2(𝔽_3)` nontrivial 2-group):**
     `u_join = 0 < 1 = log 2 / log 2`, `compDeg = 1` below `0` and `compDeg = 2 ∣ |G|` on `(0, 1)`,
     `D(u) = u/2`, `Dslope(u) = 1/2` (`hCTT_genus` with `g = 0, b = 1`, `hHilbert_tame` with
     `P = {±I}, t₀ = 1, j = 1`), firing `hcofinal_cuts` (`D(b') < 1/2 ≤ 1 = v_2(|G|)`).
   *(Both are active-interval interface consistency witnesses exercising `hcofinal_cuts` at cofinal
   cuts, not constructions of an actual geometric torsor.)* -/

section GeneralizedPadic3RamEmbed

/-- `ℚ_[3]`-algebra embedding `Padic3RamField k₀ →ₐ[ℚ_[3]] Padic3RamField ((k₀ + 1) * e₀ - 1)`
for any `k₀ : ℕ` and `e₀ > 0`, sending `π_{k₀} ↦ π_{k₁}^{e₀}`. -/
noncomputable def padic3RamMulEmbed [Fact (Nat.Prime 3)] (k₀ e₀ : ℕ) (he₀ : 0 < e₀) :
    Padic3RamField k₀ →ₐ[ℚ_[3]] Padic3RamField ((k₀ + 1) * e₀ - 1) :=
  AdjoinRoot.liftAlgHom (padic3RamPoly k₀)
    (Algebra.ofId ℚ_[3] (Padic3RamField ((k₀ + 1) * e₀ - 1)))
    ((padic3RamPB ((k₀ + 1) * e₀ - 1)).gen ^ e₀) (by
      change Polynomial.eval₂ (algebraMap ℚ_[3] (Padic3RamField ((k₀ + 1) * e₀ - 1)))
        ((padic3RamPB ((k₀ + 1) * e₀ - 1)).gen ^ e₀) (X ^ (2 * (k₀ + 1)) + C (3 : ℚ_[3])) = 0
      rw [Polynomial.eval₂_add, Polynomial.eval₂_X_pow, Polynomial.eval₂_C, map_ofNat, ← pow_mul]
      have hk1 : (k₀ + 1) * e₀ - 1 + 1 = (k₀ + 1) * e₀ := Nat.sub_add_cancel (by nlinarith)
      have hexp : e₀ * (2 * (k₀ + 1)) = 2 * ((k₀ + 1) * e₀ - 1 + 1) := by rw [hk1]; ring
      rw [hexp, padic3RamGen_pow ((k₀ + 1) * e₀ - 1)]
      simp)

lemma padic3RamMulEmbed_gen [Fact (Nat.Prime 3)] (k₀ e₀ : ℕ) (he₀ : 0 < e₀) :
    padic3RamMulEmbed k₀ e₀ he₀ (padic3RamPB k₀).gen =
      (padic3RamPB ((k₀ + 1) * e₀ - 1)).gen ^ e₀ := by
  change AdjoinRoot.liftAlgHom (padic3RamPoly k₀) _ _ _ (AdjoinRoot.root (padic3RamPoly k₀)) = _
  exact AdjoinRoot.liftAlgHom_root _ _ _ _

lemma padic3RamPB_dim_mul [Fact (Nat.Prime 3)] (k₀ e₀ : ℕ) (he₀ : 0 < e₀) :
    (padic3RamPB ((k₀ + 1) * e₀ - 1)).dim = e₀ * (padic3RamPB k₀).dim := by
  have hk1 : (k₀ + 1) * e₀ - 1 + 1 = (k₀ + 1) * e₀ := Nat.sub_add_cancel (by nlinarith)
  rw [padic3RamPB_dim ((k₀ + 1) * e₀ - 1), padic3RamPB_dim k₀, hk1]; ring

lemma padic3RamMulEmbed_repr [Fact (Nat.Prime 3)] (k₀ e₀ : ℕ) (he₀ : 0 < e₀)
    (a : Padic3RamField k₀) (k : Fin (padic3RamPB ((k₀ + 1) * e₀ - 1)).dim) :
    (padic3RamPB ((k₀ + 1) * e₀ - 1)).basis.repr (padic3RamMulEmbed k₀ e₀ he₀ a) k =
      if _ : k.val % e₀ = 0 then
        (padic3RamPB k₀).basis.repr a ⟨k.val / e₀,
          Nat.div_lt_of_lt_mul (lt_of_lt_of_eq k.isLt (padic3RamPB_dim_mul k₀ e₀ he₀))⟩
      else 0 := by
  let k₁ := (k₀ + 1) * e₀ - 1
  let pb0 := padic3RamPB k₀
  let pb1 := padic3RamPB k₁
  have hdim1 : pb1.dim = e₀ * pb0.dim := padic3RamPB_dim_mul k₀ e₀ he₀
  have hlt_mul : ∀ i : Fin pb0.dim, e₀ * i.val < pb1.dim := fun i =>
    lt_of_lt_of_eq (Nat.mul_lt_mul_of_pos_left i.isLt he₀) hdim1.symm
  have ha_sum : a = Finset.univ.sum (fun i : Fin pb0.dim => pb0.basis.repr a i • pb0.basis i) :=
    (pb0.basis.sum_repr a).symm
  have hembed : padic3RamMulEmbed k₀ e₀ he₀ a =
      Finset.univ.sum (fun i : Fin pb0.dim =>
        pb0.basis.repr a i • pb1.basis ⟨e₀ * i.val, hlt_mul i⟩) := by
    conv_lhs => rw [ha_sum]
    rw [map_sum]
    refine Finset.sum_congr rfl (fun i _ => ?_)
    rw [map_smul, pb0.basis_eq_pow, map_pow, padic3RamMulEmbed_gen k₀ e₀ he₀, ← pow_mul, pb1.basis_eq_pow]
  rw [hembed, map_sum, Finsupp.finsetSum_apply]
  split_ifs with hmod
  · let i₀ : Fin pb0.dim := ⟨k.val / e₀, Nat.div_lt_of_lt_mul (lt_of_lt_of_eq k.isLt hdim1)⟩
    rw [Finset.sum_eq_single i₀]
    · rw [map_smul, Finsupp.smul_apply, smul_eq_mul, pb1.basis.repr_self]
      have heq : (⟨e₀ * i₀.val, hlt_mul i₀⟩ : Fin pb1.dim) = k := by
        apply Fin.ext; dsimp [i₀]
        have hdm := Nat.div_add_mod k.val e₀
        omega
      rw [heq, Finsupp.single_eq_same, mul_one]
    · intro i _ hi_ne
      rw [map_smul, Finsupp.smul_apply, smul_eq_mul, pb1.basis.repr_self]
      have hne : (⟨e₀ * i.val, hlt_mul i⟩ : Fin pb1.dim) ≠ k := by
        intro heq; apply hi_ne; apply Fin.ext
        have hval := congrArg Fin.val heq; dsimp at hval; dsimp [i₀]
        rw [← hval, Nat.mul_div_cancel_left _ he₀]
      rw [Finsupp.single_eq_of_ne hne.symm, mul_zero]
    · intro hnot; exact absurd (Finset.mem_univ i₀) hnot
  · refine Finset.sum_eq_zero (fun i _ => ?_)
    rw [map_smul, Finsupp.smul_apply, smul_eq_mul, pb1.basis.repr_self]
    have hne : (⟨e₀ * i.val, hlt_mul i⟩ : Fin pb1.dim) ≠ k := by
      intro heq
      have hval := congrArg Fin.val heq; dsimp at hval
      apply hmod
      rw [← hval, Nat.mul_mod_right]
    rw [Finsupp.single_eq_of_ne hne.symm, mul_zero]

lemma padic3RamMulEmbed_val [Fact (Nat.Prime 3)] (k₀ e₀ : ℕ) (he₀ : 0 < e₀)
    {a : Padic3RamField k₀} (ha : a ≠ 0) :
    (padic3RamFieldValuation ((k₀ + 1) * e₀ - 1)).v (padic3RamMulEmbed k₀ e₀ he₀ a) =
      (padic3RamFieldValuation k₀).v a := by
  let k₁ := (k₀ + 1) * e₀ - 1
  have hk1 : k₁ + 1 = (k₀ + 1) * e₀ := Nat.sub_add_cancel (by nlinarith)
  have hea : padic3RamMulEmbed k₀ e₀ he₀ a ≠ 0 := by
    intro h0; exact ha ((padic3RamMulEmbed k₀ e₀ he₀).injective (h0.trans (map_zero _).symm))
  rw [padic3RamFieldValuation_apply_ne k₁ hea, padic3RamFieldValuation_apply_ne k₀ ha]
  let pb0 := padic3RamPB k₀
  let pb1 := padic3RamPB k₁
  have hdim1 : pb1.dim = e₀ * pb0.dim := padic3RamPB_dim_mul k₀ e₀ he₀
  have hlt_mul : ∀ i : Fin pb0.dim, e₀ * i.val < pb1.dim := fun i =>
    lt_of_lt_of_eq (Nat.mul_lt_mul_of_pos_left i.isLt he₀) hdim1.symm
  have hd_eq : (pb1.dim : ℤ) = (e₀ : ℤ) * (pb0.dim : ℤ) := by
    rw [hdim1]; push_cast; ring
  have hZ : padic3RamZVal k₁ (padic3RamMulEmbed k₀ e₀ he₀ a) hea =
      (e₀ : ℤ) * padic3RamZVal k₀ a ha := by
    apply le_antisymm
    · obtain ⟨i₀, hi₀_ne, hi₀_eq⟩ := padic3RamZVal_exists_min k₀ ha
      let j₀ : Fin pb1.dim := ⟨e₀ * i₀.val, hlt_mul i₀⟩
      have hdiv : (⟨j₀.val / e₀, Nat.div_lt_of_lt_mul (lt_of_lt_of_eq j₀.isLt hdim1)⟩ : Fin pb0.dim) = i₀ := by
        apply Fin.ext; dsimp [j₀]; exact Nat.mul_div_cancel_left _ he₀
      have hj₀_ne : pb1.basis.repr (padic3RamMulEmbed k₀ e₀ he₀ a) j₀ ≠ 0 := by
        rw [padic3RamMulEmbed_repr k₀ e₀ he₀ a j₀]
        have hm : j₀.val % e₀ = 0 := by dsimp [j₀]; exact Nat.mul_mod_right _ _
        simp only [hm, ↓reduceDIte]
        rwa [hdiv]
      have hle := padic3RamZVal_le k₁ hea j₀ hj₀_ne
      have htv : padic3RamTermVal k₁ (padic3RamMulEmbed k₀ e₀ he₀ a) j₀ =
          (e₀ : ℤ) * padic3RamTermVal k₀ a i₀ := by
        dsimp [padic3RamTermVal]
        rw [padic3RamMulEmbed_repr k₀ e₀ he₀ a j₀]
        have hm : j₀.val % e₀ = 0 := by dsimp [j₀]; exact Nat.mul_mod_right _ _
        simp only [hm, ↓reduceDIte, hdiv]
        have hj_eq : (j₀.val : ℤ) = (e₀ : ℤ) * (i₀.val : ℤ) := Int.natCast_mul e₀ i₀.val
        change (pb1.dim : ℤ) * _ + (j₀.val : ℤ) = (e₀ : ℤ) * ((pb0.dim : ℤ) * _ + (i₀.val : ℤ))
        rw [hd_eq, hj_eq]; ring
      rw [← hi₀_eq, ← htv]; exact hle
    · obtain ⟨j₀, hj₀_ne, hj₀_eq⟩ := padic3RamZVal_exists_min k₁ hea
      have hmod : j₀.val % e₀ = 0 := by
        by_contra hne
        have h0 := padic3RamMulEmbed_repr k₀ e₀ he₀ a j₀
        simp only [hne, ↓reduceDIte] at h0
        exact hj₀_ne h0
      let i₀ : Fin pb0.dim := ⟨j₀.val / e₀, Nat.div_lt_of_lt_mul (lt_of_lt_of_eq j₀.isLt hdim1)⟩
      have hi₀_ne : pb0.basis.repr a i₀ ≠ 0 := by
        have hr := padic3RamMulEmbed_repr k₀ e₀ he₀ a j₀
        simp only [hmod, ↓reduceDIte] at hr
        rwa [← hr]
      have hle := padic3RamZVal_le k₀ ha i₀ hi₀_ne
      have htv : padic3RamTermVal k₁ (padic3RamMulEmbed k₀ e₀ he₀ a) j₀ =
          (e₀ : ℤ) * padic3RamTermVal k₀ a i₀ := by
        dsimp [padic3RamTermVal]
        rw [padic3RamMulEmbed_repr k₀ e₀ he₀ a j₀]
        simp only [hmod, ↓reduceDIte]
        have hj_eq : (j₀.val : ℤ) = (e₀ : ℤ) * (i₀.val : ℤ) := by
          dsimp [i₀]
          have hdm := Nat.div_add_mod j₀.val e₀
          have : j₀.val = e₀ * (j₀.val / e₀) := by omega
          exact_mod_cast this
        change (pb1.dim : ℤ) * _ + (j₀.val : ℤ) = (e₀ : ℤ) * ((pb0.dim : ℤ) * _ + (i₀.val : ℤ))
        rw [hd_eq, hj_eq]; ring
      rw [← hj₀_eq, htv]
      exact mul_le_mul_of_nonneg_left hle (by positivity)
  rw [hZ, Int.cast_mul, Int.cast_natCast]
  have hcast : ((2 * (k₁ + 1) : ℕ) : ℝ) = (e₀ : ℝ) * ((2 * (k₀ + 1) : ℕ) : ℝ) := by
    rw [hk1]; push_cast; ring
  rw [hcast]
  have he₀_ne : (e₀ : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr he₀.ne'
  have hk₀_ne : ((2 * (k₀ + 1) : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  field_simp [he₀_ne, hk₀_ne]

lemma padic3RamFieldValuation_two [Fact (Nat.Prime 3)] (k : ℕ) :
    (padic3RamFieldValuation k).v (2 : Padic3RamField k) = 0 := by
  have h2eq : (2 : Padic3RamField k) = padic3RamBaseEmbed k (2 : Padic3RamField 0) :=
    (map_ofNat _ 2).symm
  rw [h2eq, padic3RamBaseEmbed_val k (padic3Ram_two_ne 0), padic3RamFieldValuation_two_zero]

end GeneralizedPadic3RamEmbed

section BivarHelpers

lemma isIntegralBivar_C_C {K₀ : Type*} [Field K₀] (val₀ : FieldAdditiveValuation K₀)
    {c : K₀} (hc : c ≠ 0 → 0 ≤ val₀.v c) : IsIntegralBivar val₀ (C (C c)) := by
  intro j i hm
  rw [Polynomial.coeff_C] at hm ⊢
  split_ifs at hm ⊢ with hj0
  · rw [Polynomial.coeff_C] at hm ⊢
    split_ifs at hm ⊢ with hi0
    · exact hc hm
    · exact (hm rfl).elim
  · exact (hm rfl).elim

lemma isIntegralBivar_add {K₀ : Type*} [Field K₀] (val₀ : FieldAdditiveValuation K₀)
    {f g : (K₀[X])[X]} (hf : IsIntegralBivar val₀ f) (hg : IsIntegralBivar val₀ g) :
    IsIntegralBivar val₀ (f + g) := by
  intro j i hm
  rw [Polynomial.coeff_add, Polynomial.coeff_add] at hm ⊢
  by_cases h1 : (f.coeff j).coeff i = 0
  · rw [h1, zero_add] at hm ⊢; exact hg j i hm
  · by_cases h2 : (g.coeff j).coeff i = 0
    · rw [h2, add_zero] at hm ⊢; exact hf j i hm
    · exact le_trans (le_min (hf j i h1) (hg j i h2)) (val₀.hultra h1 h2 hm)

lemma isIntegralBivar_neg {K₀ : Type*} [Field K₀] (val₀ : FieldAdditiveValuation K₀)
    {f : (K₀[X])[X]} (hf : IsIntegralBivar val₀ f) :
    IsIntegralBivar val₀ (-f) := by
  intro j i hm
  rw [Polynomial.coeff_neg, Polynomial.coeff_neg] at hm ⊢
  rw [val₀.hneg]
  exact hf j i (neg_ne_zero.mp hm)

lemma isIntegralBivar_sub {K₀ : Type*} [Field K₀] (val₀ : FieldAdditiveValuation K₀)
    {f g : (K₀[X])[X]} (hf : IsIntegralBivar val₀ f) (hg : IsIntegralBivar val₀ g) :
    IsIntegralBivar val₀ (f - g) := by
  rw [sub_eq_add_neg]; exact isIntegralBivar_add val₀ hf (isIntegralBivar_neg val₀ hg)

lemma isIntegralBivar_X_pow {K₀ : Type*} [Field K₀] (val₀ : FieldAdditiveValuation K₀)
    (n : ℕ) : IsIntegralBivar val₀ (X ^ n : (K₀[X])[X]) := by
  intro j i hm
  rw [Polynomial.coeff_X_pow] at hm ⊢
  split_ifs at hm ⊢ with hjn
  · rw [Polynomial.coeff_one] at hm ⊢
    split_ifs at hm ⊢ with hi0
    · rw [val₀.hone]
    · exact (hm rfl).elim
  · exact (hm rfl).elim

lemma isIntegralBivar_C_X_pow {K₀ : Type*} [Field K₀] (val₀ : FieldAdditiveValuation K₀)
    (n : ℕ) : IsIntegralBivar val₀ (C (X ^ n : K₀[X]) : (K₀[X])[X]) := by
  intro j i hm
  rw [Polynomial.coeff_C] at hm ⊢
  split_ifs at hm ⊢ with hj0
  · rw [Polynomial.coeff_X_pow] at hm ⊢
    split_ifs at hm ⊢ with hin
    · rw [val₀.hone]
    · exact (hm rfl).elim
  · exact (hm rfl).elim

lemma isIntegralBivar_mul {K₀ : Type*} [Field K₀] (val₀ : FieldAdditiveValuation K₀)
    {f g : (K₀[X])[X]} (hf : IsIntegralBivar val₀ f) (hg : IsIntegralBivar val₀ g) :
    IsIntegralBivar val₀ (f * g) := by
  have hsum : ∀ (S : Finset (ℕ × ℕ)) (F : ℕ × ℕ → K₀),
      (∀ x ∈ S, F x ≠ 0 → 0 ≤ val₀.v (F x)) →
      (S.sum F ≠ 0 → 0 ≤ val₀.v (S.sum F)) := by
    intro S F hF
    induction S using Finset.cons_induction with
    | empty => intro h0; simp at h0
    | cons a s ha ih =>
      intro hne
      rw [Finset.sum_cons] at hne ⊢
      by_cases h1 : F a = 0
      · rw [h1, zero_add] at hne ⊢
        exact ih (fun x hx => hF x (Finset.mem_cons_of_mem hx)) hne
      · by_cases h2 : s.sum F = 0
        · rw [h2, add_zero] at hne ⊢
          exact hF a (Finset.mem_cons_self a s) h1
        · exact le_trans (le_min (hF a (Finset.mem_cons_self a s) h1)
            (ih (fun x hx => hF x (Finset.mem_cons_of_mem hx)) h2))
            (val₀.hultra h1 h2 hne)
  intro j i hm
  rw [Polynomial.coeff_mul, Polynomial.finsetSum_coeff] at hm ⊢
  have h1 : ∀ x ∈ Finset.antidiagonal j,
      ((f.coeff x.1 * g.coeff x.2).coeff i ≠ 0 →
        0 ≤ val₀.v ((f.coeff x.1 * g.coeff x.2).coeff i)) := fun x _ hne => by
    rw [Polynomial.coeff_mul] at hne ⊢
    exact hsum (Finset.antidiagonal i) (fun y => (f.coeff x.1).coeff y.1 * (g.coeff x.2).coeff y.2)
      (fun y _ hy => by
        have h1' : (f.coeff x.1).coeff y.1 ≠ 0 := left_ne_zero_of_mul hy
        have h2' : (g.coeff x.2).coeff y.2 ≠ 0 := right_ne_zero_of_mul hy
        rw [val₀.hmul h1' h2']
        exact add_nonneg (hf x.1 y.1 h1') (hg x.2 y.2 h2')) hne
  exact hsum (Finset.antidiagonal j) (fun x => (f.coeff x.1 * g.coeff x.2).coeff i) h1 hm

lemma bivarToSheet_C_denom_mul_invDenom {K₀ : Type*} [Field K₀] (denom : K₀[X]) :
    bivarToSheet denom (C denom) * sheetInvDenom denom = 1 := by
  dsimp only [bivarToSheet, sheetInvDenom]
  rw [Polynomial.coe_mapRingHom, Polynomial.map_C, ← Polynomial.C_mul]
  have hmul : algebraMap K₀[X] (Localization.Away denom) denom *
      IsLocalization.Away.invSelf denom = 1 := IsLocalization.Away.mul_invSelf denom
  rw [hmul, map_one]

lemma bivarToSheet_C_one_add_c_X_sq {K₀ : Type*} [Field K₀] (denom : K₀[X]) (c : K₀) :
    bivarToSheet denom (C (1 + C c * X ^ 2)) =
      1 + scalarToSheet denom c * bivarToSheet denom (C X) ^ 2 := by
  dsimp only [scalarToSheet, RingHom.comp_apply]
  rw [map_add, map_one, map_mul, map_pow, map_add, map_one, map_mul, map_pow]

end BivarHelpers

section DepressedCubicAlgebra

variable {K₀ : Type*} [Field K₀]

/-- Denominator `denom(T) = 1 - (27/4) γ^{-6} T^2` for the depressed cyclic cubic `Y^3 - γ^2 Y - T`. -/
noncomputable def dcDenom (γ : K₀) : K₀[X] :=
  1 + C (-((27 : K₀) / (4 * γ ^ 6))) * X ^ 2

/-- Quadratic étale sheet `H(T, V) = V^2 - denom(T)`. -/
noncomputable def dcSheetH (γ : K₀) : (K₀[X])[X] :=
  X ^ 2 - C (dcDenom γ)

/-- Monic depressed cubic `P_sheet(Y) = Y^3 - γ^2 Y - T`. -/
noncomputable def dcPolyP (γ : K₀) : (SheetLocRing K₀ (dcDenom γ))[X] :=
  X ^ 3 - C (scalarToSheet (dcDenom γ) (γ ^ 2)) * X - C (bivarToSheet (dcDenom γ) (C X))

/-- Numerator quadratic `β_raw(Y) = (3/γ) Y^2 - (9/(2γ^3)) T Y - 2γ`. -/
noncomputable def dcBetaRaw (γ : K₀) : (SheetLocRing K₀ (dcDenom γ))[X] :=
  C (scalarToSheet (dcDenom γ) ((3 : K₀) / γ)) * X ^ 2 +
    C (scalarToSheet (dcDenom γ) (-((9 : K₀) / (2 * γ ^ 3))) * bivarToSheet (dcDenom γ) (C X)) * X +
    C (scalarToSheet (dcDenom γ) (-(2 * γ)))

/-- Sheet-ring root difference `β(Y) = β_raw(Y) * V / denom`. -/
noncomputable def dcBeta (γ : K₀) : (SheetLocRing K₀ (dcDenom γ))[X] :=
  dcBetaRaw γ * C (bivarToSheet (dcDenom γ) X * sheetInvDenom (dcDenom γ))

/-- Galois sheet polynomial `A_{sg}(Y) = (1/2) * (-Y + sg * β(Y))` (`sg ∈ {1, -1}`). -/
noncomputable def dcPolyA (γ : K₀) (sg : ℤ) : (SheetLocRing K₀ (dcDenom γ))[X] :=
  C (scalarToSheet (dcDenom γ) (2 : K₀)⁻¹) * (-X + C (sg : SheetLocRing K₀ (dcDenom γ)) * dcBeta γ)

lemma dcPolyP_monic (γ : K₀) [Nontrivial (Localization.Away (dcDenom γ))] : (dcPolyP γ).Monic := by
  dsimp only [dcPolyP]
  have hlt1 : (C (scalarToSheet (dcDenom γ) (γ ^ 2)) * X : (SheetLocRing K₀ (dcDenom γ))[X]).degree <
      (X ^ 3 : (SheetLocRing K₀ (dcDenom γ))[X]).degree := by
    calc _ ≤ (C (scalarToSheet (dcDenom γ) (γ ^ 2))).degree + X.degree := Polynomial.degree_mul_le _ _
      _ ≤ 0 + 1 := add_le_add Polynomial.degree_C_le (le_of_eq Polynomial.degree_X)
      _ < (3 : WithBot ℕ) := by decide
      _ = (X ^ 3 : (SheetLocRing K₀ (dcDenom γ))[X]).degree := (Polynomial.degree_X_pow 3).symm
  have h2 : (X ^ 3 - C (scalarToSheet (dcDenom γ) (γ ^ 2)) * X : (SheetLocRing K₀ (dcDenom γ))[X]).Monic :=
    (monic_X_pow 3).sub_of_left hlt1
  refine h2.sub_of_left ?_
  have hdeg2 : (X ^ 3 - C (scalarToSheet (dcDenom γ) (γ ^ 2)) * X : (SheetLocRing K₀ (dcDenom γ))[X]).degree = 3 := by
    rw [Polynomial.degree_sub_eq_left_of_degree_lt hlt1, Polynomial.degree_X_pow]; rfl
  calc (C (bivarToSheet (dcDenom γ) (C X))).degree ≤ 0 := Polynomial.degree_C_le
    _ < (3 : WithBot ℕ) := by decide
    _ = _ := hdeg2.symm

lemma dcPolyP_natDegree (γ : K₀) [Nontrivial (Localization.Away (dcDenom γ))] :
    (dcPolyP γ).natDegree = 3 := by
  dsimp only [dcPolyP]
  have hdeg1 : (X ^ 3 - C (scalarToSheet (dcDenom γ) (γ ^ 2)) * X : (SheetLocRing K₀ (dcDenom γ))[X]).natDegree = 3 := by
    rw [Polynomial.natDegree_sub_eq_left_of_natDegree_lt]
    · exact Polynomial.natDegree_X_pow 3
    · calc _ ≤ (C (scalarToSheet (dcDenom γ) (γ ^ 2))).natDegree + X.natDegree := Polynomial.natDegree_mul_le
        _ ≤ 0 + 1 := add_le_add (by rw [Polynomial.natDegree_C]) (by rw [Polynomial.natDegree_X])
        _ < 3 := by omega
        _ = (X ^ 3 : (SheetLocRing K₀ (dcDenom γ))[X]).natDegree := (Polynomial.natDegree_X_pow 3).symm
  rw [Polynomial.natDegree_sub_eq_left_of_natDegree_lt]
  · exact hdeg1
  · rw [Polynomial.natDegree_C, hdeg1]; omega

lemma dcPolyA_natDegree_le (γ : K₀) [Nontrivial (Localization.Away (dcDenom γ))] (sg : ℤ) :
    (dcPolyA γ sg).natDegree ≤ 2 := by
  dsimp only [dcPolyA, dcBeta, dcBetaRaw]
  have hβr : (C (scalarToSheet (dcDenom γ) ((3 : K₀) / γ)) * X ^ 2 +
      C (scalarToSheet (dcDenom γ) (-((9 : K₀) / (2 * γ ^ 3))) * bivarToSheet (dcDenom γ) (C X)) * X +
      C (scalarToSheet (dcDenom γ) (-(2 * γ)))).natDegree ≤ 2 := by
    refine le_trans (Polynomial.natDegree_add_le _ _) (max_le ?_ (by rw [Polynomial.natDegree_C]; omega))
    refine le_trans (Polynomial.natDegree_add_le _ _) (max_le ?_ ?_)
    · exact le_trans Polynomial.natDegree_mul_le (by rw [Polynomial.natDegree_C, Polynomial.natDegree_X_pow])
    · exact le_trans Polynomial.natDegree_mul_le (by rw [Polynomial.natDegree_C, Polynomial.natDegree_X]; omega)
  have hβd : ((C (scalarToSheet (dcDenom γ) ((3 : K₀) / γ)) * X ^ 2 +
      C (scalarToSheet (dcDenom γ) (-((9 : K₀) / (2 * γ ^ 3))) * bivarToSheet (dcDenom γ) (C X)) * X +
      C (scalarToSheet (dcDenom γ) (-(2 * γ)))) *
      C (bivarToSheet (dcDenom γ) X * sheetInvDenom (dcDenom γ))).natDegree ≤ 2 :=
    le_trans Polynomial.natDegree_mul_le (by rw [Polynomial.natDegree_C, add_zero]; exact hβr)
  refine le_trans Polynomial.natDegree_mul_le ?_
  rw [Polynomial.natDegree_C, zero_add]
  refine le_trans (Polynomial.natDegree_add_le _ _) (max_le (by rw [Polynomial.natDegree_neg, Polynomial.natDegree_X]; omega) ?_)
  exact le_trans Polynomial.natDegree_mul_le (by rw [Polynomial.natDegree_C, zero_add]; exact hβd)

lemma dcBetaRaw_sq (γ : K₀) (hγ : γ ≠ 0) (h2 : (2 : K₀) ≠ 0) :
    dcBetaRaw γ ^ 2 =
      (C (scalarToSheet (dcDenom γ) (4 * γ ^ 2)) - C (scalarToSheet (dcDenom γ) 3) * X ^ 2) *
          C (bivarToSheet (dcDenom γ) (C (dcDenom γ))) +
        (C (scalarToSheet (dcDenom γ) (9 / γ ^ 2)) * X -
          C (scalarToSheet (dcDenom γ) (27 / γ ^ 4) * bivarToSheet (dcDenom γ) (C X))) * dcPolyP γ := by
  set s := scalarToSheet (dcDenom γ)
  set T_s := bivarToSheet (dcDenom γ) (C X)
  set c_den : K₀ := -((27 : K₀) / (4 * γ ^ 6))
  set c_b2 : K₀ := (3 : K₀) / γ
  set c_b1 : K₀ := -((9 : K₀) / (2 * γ ^ 3))
  set c_b0 : K₀ := -(2 * γ)
  have h4 : (4 : K₀) ≠ 0 := by
    have : (4 : K₀) = 2 * 2 := by norm_num
    rw [this]; exact mul_ne_zero h2 h2
  have hden_b : bivarToSheet (dcDenom γ) (C (dcDenom γ)) = 1 + s c_den * T_s ^ 2 :=
    bivarToSheet_C_one_add_c_X_sq (dcDenom γ) c_den
  have hm1 : s c_b2 ^ 2 = s (9 / γ ^ 2) := by
    rw [← map_pow]; congr 1; dsimp only [c_b2]; field_simp [hγ]; norm_num
  have hm2 : 2 * s c_b2 * s c_b1 = -s (27 / γ ^ 4) := by
    rw [← map_ofNat s 2, ← map_mul, ← map_mul, ← map_neg]; congr 1
    dsimp only [c_b2, c_b1]; field_simp [hγ, h2]; ring
  have hm3 : s c_b1 ^ 2 = -(s 3 * s c_den) := by
    rw [← map_pow, ← map_mul, ← map_neg]; congr 1
    dsimp only [c_b1, c_den]; field_simp [hγ, h2, h4]; ring
  have hm4 : 2 * s c_b2 * s c_b0 = -(s (9 / γ ^ 2) * s (γ ^ 2)) - s 3 := by
    rw [← map_ofNat s 2, ← map_mul, ← map_mul, ← map_mul, ← map_neg, ← map_sub]; congr 1
    dsimp only [c_b2, c_b0]; field_simp [hγ]; ring
  have hm5 : 2 * s c_b1 * s c_b0 = -s (9 / γ ^ 2) + s (27 / γ ^ 4) * s (γ ^ 2) := by
    rw [← map_ofNat s 2, ← map_mul, ← map_mul, ← map_neg, ← map_mul, ← map_add]; congr 1
    dsimp only [c_b1, c_b0]; field_simp [hγ, h2]; ring
  have hm6 : s c_b0 ^ 2 = s (4 * γ ^ 2) := by
    rw [← map_pow]; congr 1; dsimp only [c_b0]; ring
  have hm7 : s (4 * γ ^ 2) * s c_den = -s (27 / γ ^ 4) := by
    rw [← map_mul, ← map_neg]; congr 1; dsimp only [c_den]; field_simp [hγ, h4]
  rw [hden_b]
  change (C (s c_b2) * X ^ 2 + C (s c_b1 * T_s) * X + C (s c_b0)) ^ 2 =
    (C (s (4 * γ ^ 2)) - C (s 3) * X ^ 2) * C (1 + s c_den * T_s ^ 2) +
      (C (s (9 / γ ^ 2)) * X - C (s (27 / γ ^ 4) * T_s)) * (X ^ 3 - C (s (γ ^ 2)) * X - C T_s)
  have hC7 : C (s (4 * γ ^ 2)) * C (s c_den) = -C (s (27 / γ ^ 4)) := by
    rw [← map_mul, hm7, map_neg]
  calc (C (s c_b2) * X ^ 2 + C (s c_b1 * T_s) * X + C (s c_b0)) ^ 2
      = C (s c_b2 ^ 2) * X ^ 4 +
        C (2 * s c_b2 * s c_b1 * T_s) * X ^ 3 +
        C ((s c_b1 ^ 2) * T_s ^ 2 + 2 * s c_b2 * s c_b0) * X ^ 2 +
        C (2 * s c_b1 * s c_b0 * T_s) * X +
        C (s c_b0 ^ 2) := by simp only [map_add, map_mul, map_pow, map_ofNat]; ring
    _ = C (s (9 / γ ^ 2)) * X ^ 4 +
        C (-s (27 / γ ^ 4) * T_s) * X ^ 3 +
        C (-(s 3 * s c_den) * T_s ^ 2 + (-(s (9 / γ ^ 2) * s (γ ^ 2)) - s 3)) * X ^ 2 +
        C ((-s (9 / γ ^ 2) + s (27 / γ ^ 4) * s (γ ^ 2)) * T_s) * X +
        C (s (4 * γ ^ 2)) := by rw [hm1, hm2, hm3, hm4, hm5, hm6]
    _ = (C (s (4 * γ ^ 2)) - C (s 3) * X ^ 2) * C (1 + s c_den * T_s ^ 2) +
        (C (s (9 / γ ^ 2)) * X - C (s (27 / γ ^ 4) * T_s)) * (X ^ 3 - C (s (γ ^ 2)) * X - C T_s) := by
          simp only [Polynomial.C_add, Polynomial.C_sub, Polynomial.C_neg, Polynomial.C_mul, Polynomial.C_pow, Polynomial.C_1]
          have hstep : C (s (4 * γ ^ 2)) * (C (s c_den) * C T_s ^ 2) = -(C (s (27 / γ ^ 4)) * C T_s ^ 2) := by
            rw [← mul_assoc, hC7]; ring
          calc _ = (-(C (s (27 / γ ^ 4)) * C T_s ^ 2)) + (C (s (4 * γ ^ 2)) - C (s 3) * X ^ 2 -
                  C (s 3) * X ^ 2 * (C (s c_den) * C T_s ^ 2) +
                  (C (s (9 / γ ^ 2)) * X - C (s (27 / γ ^ 4)) * C T_s) * (X ^ 3 - C (s (γ ^ 2)) * X - C T_s)) := by ring
            _ = C (s (4 * γ ^ 2)) * (C (s c_den) * C T_s ^ 2) + (C (s (4 * γ ^ 2)) - C (s 3) * X ^ 2 -
                  C (s 3) * X ^ 2 * (C (s c_den) * C T_s ^ 2) +
                  (C (s (9 / γ ^ 2)) * X - C (s (27 / γ ^ 4)) * C T_s) * (X ^ 3 - C (s (γ ^ 2)) * X - C T_s)) := by
                  rw [hstep]
            _ = _ := by ring

lemma dcBetaRaw_lin (γ : K₀) (hγ : γ ≠ 0) (h2 : (2 : K₀) ≠ 0) :
    (C (scalarToSheet (dcDenom γ) ((3 : K₀) / γ)) * X -
        C (scalarToSheet (dcDenom γ) (-((9 : K₀) / (2 * γ ^ 3))) * bivarToSheet (dcDenom γ) (C X))) *
      dcBetaRaw γ =
      C (scalarToSheet (dcDenom γ) (9 / γ ^ 2)) * dcPolyP γ +
        C (scalarToSheet (dcDenom γ) 3 * bivarToSheet (dcDenom γ) (C (dcDenom γ))) * X := by
  set s := scalarToSheet (dcDenom γ)
  set T_s := bivarToSheet (dcDenom γ) (C X)
  set c_den : K₀ := -((27 : K₀) / (4 * γ ^ 6))
  set c_b2 : K₀ := (3 : K₀) / γ
  set c_b1 : K₀ := -((9 : K₀) / (2 * γ ^ 3))
  set c_b0 : K₀ := -(2 * γ)
  have h4 : (4 : K₀) ≠ 0 := by
    have : (4 : K₀) = 2 * 2 := by norm_num
    rw [this]; exact mul_ne_zero h2 h2
  have hden_b : bivarToSheet (dcDenom γ) (C (dcDenom γ)) = 1 + s c_den * T_s ^ 2 :=
    bivarToSheet_C_one_add_c_X_sq (dcDenom γ) c_den
  have hm1 : s c_b2 ^ 2 = s (9 / γ ^ 2) := by
    rw [← map_pow]; congr 1; dsimp only [c_b2]; field_simp [hγ]; norm_num
  have hm3 : s c_b1 ^ 2 = -(s 3 * s c_den) := by
    rw [← map_pow, ← map_mul, ← map_neg]; congr 1; dsimp only [c_b1, c_den]; field_simp [hγ, h2, h4]; ring
  have hm4 : s c_b2 * s c_b0 = -(s (9 / γ ^ 2) * s (γ ^ 2)) + s 3 := by
    rw [← map_mul, ← map_mul, ← map_neg, ← map_add]; congr 1; dsimp only [c_b2, c_b0]; field_simp [hγ]; ring
  have hm5 : -(s c_b1 * s c_b0) = -(s (9 / γ ^ 2)) := by
    rw [← map_mul, ← map_neg, ← map_neg]; congr 1; dsimp only [c_b1, c_b0]; field_simp [hγ, h2]
  rw [hden_b]
  change (C (s c_b2) * X - C (s c_b1 * T_s)) * (C (s c_b2) * X ^ 2 + C (s c_b1 * T_s) * X + C (s c_b0)) =
    C (s (9 / γ ^ 2)) * (X ^ 3 - C (s (γ ^ 2)) * X - C T_s) + C (s 3 * (1 + s c_den * T_s ^ 2)) * X
  calc (C (s c_b2) * X - C (s c_b1 * T_s)) * (C (s c_b2) * X ^ 2 + C (s c_b1 * T_s) * X + C (s c_b0))
      = C (s c_b2 ^ 2) * X ^ 3 +
        C (s c_b2 * s c_b0 - s c_b1 ^ 2 * T_s ^ 2) * X +
        C (-(s c_b1 * s c_b0) * T_s) := by simp only [map_sub, map_neg, map_mul, map_pow]; ring
    _ = C (s (9 / γ ^ 2)) * X ^ 3 +
        C (-(s (9 / γ ^ 2) * s (γ ^ 2)) + s 3 - (-(s 3 * s c_den)) * T_s ^ 2) * X +
        C (-(s (9 / γ ^ 2)) * T_s) := by rw [hm1, hm3, hm4, hm5]
    _ = C (s (9 / γ ^ 2)) * (X ^ 3 - C (s (γ ^ 2)) * X - C T_s) + C (s 3 * (1 + s c_den * T_s ^ 2)) * X := by
          simp only [map_add, map_sub, map_neg, map_mul, map_pow, map_one]; ring

lemma dcX_mul_betaRaw (γ : K₀) (hγ : γ ≠ 0) :
    X * dcBetaRaw γ =
      C (scalarToSheet (dcDenom γ) ((3 : K₀) / γ)) * dcPolyP γ +
        C (scalarToSheet (dcDenom γ) (-((9 : K₀) / (2 * γ ^ 3))) * bivarToSheet (dcDenom γ) (C X)) * X ^ 2 +
        C (scalarToSheet (dcDenom γ) γ) * X +
        C (scalarToSheet (dcDenom γ) ((3 : K₀) / γ) * bivarToSheet (dcDenom γ) (C X)) := by
  set s := scalarToSheet (dcDenom γ)
  set T_s := bivarToSheet (dcDenom γ) (C X)
  set c_b2 : K₀ := (3 : K₀) / γ
  set c_b1 : K₀ := -((9 : K₀) / (2 * γ ^ 3))
  set c_b0 : K₀ := -(2 * γ)
  have hm_lin : s c_b2 * s (γ ^ 2) + s c_b0 = s γ := by
    rw [← map_mul, ← map_add]; congr 1; dsimp only [c_b2, c_b0]; field_simp [hγ]; ring
  change X * (C (s c_b2) * X ^ 2 + C (s c_b1 * T_s) * X + C (s c_b0)) = _
  calc X * (C (s c_b2) * X ^ 2 + C (s c_b1 * T_s) * X + C (s c_b0))
      = C (s c_b2) * (X ^ 3 - C (s (γ ^ 2)) * X - C T_s) + C (s c_b1 * T_s) * X ^ 2 +
          C (s c_b2 * s (γ ^ 2) + s c_b0) * X + C (s c_b2 * T_s) := by
        simp only [map_add, map_mul]; ring
    _ = _ := by rw [hm_lin]; rfl

/-- Quotient ring `SheetLocRing K₀ (dcDenom γ) ⧸ (H)` as a flat definition so `CommRing` on
`(dcQuotRing γ)[X]` synthesizes in 1 step without hitting nested-typeclass depth limits. -/
def dcQuotRing (γ : K₀) : Type _ :=
  SheetLocRing K₀ (dcDenom γ) ⧸ Ideal.span {bivarToSheet (dcDenom γ) (dcSheetH γ)}

noncomputable instance dcQuotRingCommRing (γ : K₀) : CommRing (dcQuotRing γ) :=
  Ideal.Quotient.commRing (Ideal.span {bivarToSheet (dcDenom γ) (dcSheetH γ)})

/-- Quotient map `SheetLocRing K₀ (dcDenom γ) →+* dcQuotRing γ`. -/
noncomputable def dcQuotMk (γ : K₀) : SheetLocRing K₀ (dcDenom γ) →+* dcQuotRing γ :=
  Ideal.Quotient.mk (Ideal.span {bivarToSheet (dcDenom γ) (dcSheetH γ)})

lemma dcQuotRing_nontrivial (γ : K₀) : Nontrivial (dcQuotRing γ) := by
  have hden0 : Polynomial.eval₂ (algebraMap K₀ K₀) (0 : K₀) (dcDenom γ) ≠ 0 := by
    rw [Algebra.algebraMap_self, Polynomial.eval₂_id]
    dsimp only [dcDenom]; simp
  let ev : SheetLocRing K₀ (dcDenom γ) →+* K₀ := evalSheetHom (dcDenom γ) (0 : K₀) (1 : K₀) hden0
  have hker : Ideal.span {bivarToSheet (dcDenom γ) (dcSheetH γ)} ≤ RingHom.ker ev := by
    rw [Ideal.span_singleton_le_iff_mem, RingHom.mem_ker]
    dsimp only [ev]
    rw [evalSheetHom_bivar]
    dsimp only [dcSheetH, dcDenom]; simp [evalBivar]
  let φ : dcQuotRing γ →+* K₀ := Ideal.Quotient.lift _ ev hker
  exact φ.domain_nontrivial

lemma dcQuotMk_ker (γ : K₀) {r : SheetLocRing K₀ (dcDenom γ)} (hr : dcQuotMk γ r = 0) :
    ∃ q_H, r = q_H * bivarToSheet (dcDenom γ) (dcSheetH γ) := by
  obtain ⟨q_H, hq⟩ := Ideal.mem_span_singleton'.mp (Ideal.Quotient.eq_zero_iff_mem.mp hr)
  exact ⟨q_H, hq.symm⟩

lemma dcQuotMk_V_sq (γ : K₀) :
    dcQuotMk γ (bivarToSheet (dcDenom γ) X * sheetInvDenom (dcDenom γ)) ^ 2 =
      dcQuotMk γ (sheetInvDenom (dcDenom γ)) := by
  set H_s := bivarToSheet (dcDenom γ) (dcSheetH γ)
  set V_s := bivarToSheet (dcDenom γ) X
  set dinv := sheetInvDenom (dcDenom γ)
  have hH_zero : dcQuotMk γ H_s = 0 := Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span rfl)
  have hV2_eq : V_s ^ 2 = bivarToSheet (dcDenom γ) (C (dcDenom γ)) + H_s := by
    dsimp only [V_s, H_s, dcSheetH]; rw [map_sub, map_pow]; ring
  have hden_mul : bivarToSheet (dcDenom γ) (C (dcDenom γ)) * dinv = 1 :=
    bivarToSheet_C_denom_mul_invDenom (dcDenom γ)
  calc dcQuotMk γ (V_s * dinv) ^ 2
      = dcQuotMk γ (V_s ^ 2 * dinv * dinv) := by rw [← map_pow]; congr 1; ring
    _ = dcQuotMk γ ((bivarToSheet (dcDenom γ) (C (dcDenom γ)) + H_s) * dinv * dinv) := by rw [hV2_eq]
    _ = dcQuotMk γ ((bivarToSheet (dcDenom γ) (C (dcDenom γ)) * dinv) * dinv + H_s * dinv ^ 2) := by congr 1; ring
    _ = dcQuotMk γ dinv + dcQuotMk γ H_s * dcQuotMk γ (dinv ^ 2) := by rw [hden_mul, one_mul, map_add, map_mul]
    _ = dcQuotMk γ dinv := by rw [hH_zero, zero_mul, add_zero]

lemma dcQuotMk_den_mul (γ : K₀) :
    dcQuotMk γ (bivarToSheet (dcDenom γ) (C (dcDenom γ))) * dcQuotMk γ (sheetInvDenom (dcDenom γ)) = 1 := by
  rw [← map_mul, bivarToSheet_C_denom_mul_invDenom (dcDenom γ), map_one]

lemma dcQuotMk_two_inv2 (γ : K₀) (h2 : (2 : K₀) ≠ 0) :
    (2 : (dcQuotRing γ)[X]) * C (dcQuotMk γ (scalarToSheet (dcDenom γ) (2 : K₀)⁻¹)) = 1 := by
  rw [← map_ofNat C 2, ← map_mul, ← map_ofNat (dcQuotMk γ) 2, ← map_mul,
      ← map_ofNat (scalarToSheet (dcDenom γ)) 2, ← map_mul, mul_inv_cancel₀ h2, map_one, map_one, map_one]

lemma dcBeta_sq_modPH (γ : K₀) (hγ : γ ≠ 0) (h2 : (2 : K₀) ≠ 0)
    [Nontrivial (Localization.Away (dcDenom γ))] :
    ((dcBeta γ).map (dcQuotMk γ) ^ 2) %ₘ ((dcPolyP γ).map (dcQuotMk γ)) =
      (C (dcQuotMk γ (scalarToSheet (dcDenom γ) (4 * γ ^ 2))) -
        C (dcQuotMk γ (scalarToSheet (dcDenom γ) 3)) * X ^ 2) %ₘ ((dcPolyP γ).map (dcQuotMk γ)) := by
  set π := dcQuotMk γ
  set P_H := (dcPolyP γ).map π
  have hP_H : P_H.Monic := (dcPolyP_monic γ).map π
  have hmap1 := congrArg (Polynomial.map π) (dcBetaRaw_sq γ hγ h2)
  simp only [Polynomial.map_pow, Polynomial.map_add, Polynomial.map_sub, Polynomial.map_mul,
    Polynomial.map_C, Polynomial.map_X] at hmap1
  have hβ_eq : ((dcBeta γ).map π) ^ 2 = ((dcBetaRaw γ).map π) ^ 2 * C (π (sheetInvDenom (dcDenom γ))) := by
    dsimp only [dcBeta]
    rw [Polynomial.map_mul, Polynomial.map_C, mul_pow, ← map_pow C, dcQuotMk_V_sq γ]
  rw [hβ_eq, hmap1, add_mul, Polynomial.add_modByMonic]
  have hterm1 : (C (π (scalarToSheet (dcDenom γ) (4 * γ ^ 2))) - C (π (scalarToSheet (dcDenom γ) 3)) * X ^ 2) *
      C (π (bivarToSheet (dcDenom γ) (C (dcDenom γ)))) * C (π (sheetInvDenom (dcDenom γ))) =
      C (π (scalarToSheet (dcDenom γ) (4 * γ ^ 2))) - C (π (scalarToSheet (dcDenom γ) 3)) * X ^ 2 := by
    rw [mul_assoc, ← map_mul C, dcQuotMk_den_mul γ, map_one, mul_one]
  have hterm2 : ((C (π (scalarToSheet (dcDenom γ) (9 / γ ^ 2))) * X -
      C (π (scalarToSheet (dcDenom γ) (27 / γ ^ 4) * bivarToSheet (dcDenom γ) (C X)))) *
      P_H * C (π (sheetInvDenom (dcDenom γ)))) %ₘ P_H = 0 := by
    have hrw : (C (π (scalarToSheet (dcDenom γ) (9 / γ ^ 2))) * X -
        C (π (scalarToSheet (dcDenom γ) (27 / γ ^ 4) * bivarToSheet (dcDenom γ) (C X)))) *
        P_H * C (π (sheetInvDenom (dcDenom γ))) =
        P_H * ((C (π (scalarToSheet (dcDenom γ) (9 / γ ^ 2))) * X -
          C (π (scalarToSheet (dcDenom γ) (27 / γ ^ 4) * bivarToSheet (dcDenom γ) (C X)))) *
          C (π (sheetInvDenom (dcDenom γ)))) := by ring
    rw [hrw, Polynomial.self_mul_modByMonic hP_H]
  rw [hterm1, hterm2, add_zero]

lemma dcPolyA_quad_modPH (γ : K₀) (hγ : γ ≠ 0) (h2 : (2 : K₀) ≠ 0)
    [Nontrivial (Localization.Away (dcDenom γ))] (sg : ℤ) (hsg : sg = 1 ∨ sg = -1) :
    (((dcPolyA γ sg).map (dcQuotMk γ)) ^ 2 + X * ((dcPolyA γ sg).map (dcQuotMk γ)) +
      (X ^ 2 - C (dcQuotMk γ (scalarToSheet (dcDenom γ) (γ ^ 2))))) %ₘ ((dcPolyP γ).map (dcQuotMk γ)) = 0 := by
  set π := dcQuotMk γ
  set P_H := (dcPolyP γ).map π
  have h2C := dcQuotMk_two_inv2 γ h2
  have hsgC : (C (sg : dcQuotRing γ)) ^ 2 = 1 := by
    rcases hsg with rfl | rfl <;> simp
  have hA_map : (dcPolyA γ sg).map π =
      C (π (scalarToSheet (dcDenom γ) (2 : K₀)⁻¹)) * (-X + C (sg : dcQuotRing γ) * ((dcBeta γ).map π)) := by
    dsimp only [dcPolyA]
    rw [Polynomial.map_mul, Polynomial.map_add, Polynomial.map_neg, Polynomial.map_X,
        Polynomial.map_mul, Polynomial.map_C, Polynomial.map_C, map_intCast]
  have hexpand : ((dcPolyA γ sg).map π) ^ 2 + X * ((dcPolyA γ sg).map π) +
      (X ^ 2 - C (π (scalarToSheet (dcDenom γ) (γ ^ 2)))) =
      C (π (scalarToSheet (dcDenom γ) (2 : K₀)⁻¹)) ^ 2 *
        (((dcBeta γ).map π) ^ 2 - (C (π (scalarToSheet (dcDenom γ) (4 * γ ^ 2))) -
          C (π (scalarToSheet (dcDenom γ) 3)) * X ^ 2)) := by
    rw [hA_map]
    have h4eq : C (π (scalarToSheet (dcDenom γ) (4 * γ ^ 2))) = 4 * C (π (scalarToSheet (dcDenom γ) (γ ^ 2))) := by
      rw [map_mul, map_ofNat, map_mul, map_ofNat, map_mul, map_ofNat]
    have h3eq : C (π (scalarToSheet (dcDenom γ) 3)) = 3 := by rw [map_ofNat, map_ofNat, map_ofNat]
    rw [h4eq, h3eq]
    linear_combination (C (π (scalarToSheet (dcDenom γ) (2 : K₀)⁻¹)) ^ 2 * ((dcBeta γ).map π) ^ 2) * hsgC -
      ((1 + C (π (scalarToSheet (dcDenom γ) (2 : K₀)⁻¹))) * X ^ 2 +
        C (π (scalarToSheet (dcDenom γ) (2 : K₀)⁻¹)) * C (sg : dcQuotRing γ) * X * ((dcBeta γ).map π) -
        (2 * C (π (scalarToSheet (dcDenom γ) (2 : K₀)⁻¹)) + 1) * C (π (scalarToSheet (dcDenom γ) (γ ^ 2)))) * h2C
  rw [hexpand, Polynomial.mul_modByMonic, Polynomial.sub_modByMonic, dcBeta_sq_modPH γ hγ h2, sub_self,
      mul_zero, Polynomial.zero_modByMonic]

lemma dcPolyP_comp_A_modPH (γ : K₀) (hγ : γ ≠ 0) (h2 : (2 : K₀) ≠ 0)
    [Nontrivial (Localization.Away (dcDenom γ))] (sg : ℤ) (hsg : sg = 1 ∨ sg = -1) :
    (((dcPolyP γ).comp (dcPolyA γ sg)) %ₘ dcPolyP γ).map (dcQuotMk γ) = 0 := by
  set π := dcQuotMk γ
  set P_H := (dcPolyP γ).map π
  have hP_H : P_H.Monic := (dcPolyP_monic γ).map π
  rw [Polynomial.map_modByMonic π (dcPolyP_monic γ), Polynomial.map_comp]
  have hfac : P_H.comp ((dcPolyA γ sg).map π) =
      ((dcPolyA γ sg).map π - X) *
        (((dcPolyA γ sg).map π) ^ 2 + X * ((dcPolyA γ sg).map π) +
          (X ^ 2 - C (π (scalarToSheet (dcDenom γ) (γ ^ 2))))) + P_H := by
    dsimp only [P_H, dcPolyP]
    simp only [Polynomial.map_sub, Polynomial.map_pow, Polynomial.map_mul, Polynomial.map_C, Polynomial.map_X,
      Polynomial.sub_comp, Polynomial.pow_comp, Polynomial.mul_comp, Polynomial.C_comp, Polynomial.X_comp]
    ring
  rw [hfac, Polynomial.add_modByMonic, Polynomial.modByMonic_self hP_H, add_zero,
      Polynomial.mul_modByMonic, dcPolyA_quad_modPH γ hγ h2 sg hsg, mul_zero, Polynomial.zero_modByMonic]

lemma dcBeta_comp_A_modPH (γ : K₀) (hγ : γ ≠ 0) (h2 : (2 : K₀) ≠ 0)
    [Nontrivial (Localization.Away (dcDenom γ))] (sg : ℤ) (hsg : sg = 1 ∨ sg = -1) :
    (((dcBeta γ).comp (dcPolyA γ sg)).map (dcQuotMk γ)) %ₘ ((dcPolyP γ).map (dcQuotMk γ)) =
      (-(C (dcQuotMk γ (scalarToSheet (dcDenom γ) (2 : K₀)⁻¹)) *
        (C (sg : dcQuotRing γ) * 3 * X + (dcBeta γ).map (dcQuotMk γ)))) %ₘ ((dcPolyP γ).map (dcQuotMk γ)) := by
  set π := dcQuotMk γ
  set s := scalarToSheet (dcDenom γ)
  set P_H := (dcPolyP γ).map π
  set Vd := bivarToSheet (dcDenom γ) X * sheetInvDenom (dcDenom γ)
  set T_s := bivarToSheet (dcDenom γ) (C X)
  have hP_H : P_H.Monic := (dcPolyP_monic γ).map π
  have h2C := dcQuotMk_two_inv2 γ h2
  have hA_map : (dcPolyA γ sg).map π =
      C (π (s (2 : K₀)⁻¹)) * (-X + C (sg : dcQuotRing γ) * ((dcBeta γ).map π)) := by
    dsimp only [dcPolyA, s]
    rw [Polynomial.map_mul, Polynomial.map_add, Polynomial.map_neg, Polynomial.map_X,
        Polynomial.map_mul, Polynomial.map_C, Polynomial.map_C, map_intCast]
  have hlin_βV : ((C (π (s ((3 : K₀) / γ))) * X - C (π (s (-((9 : K₀) / (2 * γ ^ 3))) * T_s))) *
      ((dcBeta γ).map π) * C (π Vd)) %ₘ P_H = (3 * X) %ₘ P_H := by
    have hm := congrArg (Polynomial.map π) (dcBetaRaw_lin γ hγ h2)
    simp only [Polynomial.map_add, Polynomial.map_sub, Polynomial.map_mul, Polynomial.map_C, Polynomial.map_X] at hm
    have hrew : (C (π (s ((3 : K₀) / γ))) * X - C (π (s (-((9 : K₀) / (2 * γ ^ 3))) * T_s))) *
        ((dcBeta γ).map π) * C (π Vd) =
        ((C (π (s ((3 : K₀) / γ))) * X - C (π (s (-((9 : K₀) / (2 * γ ^ 3))) * T_s))) * ((dcBetaRaw γ).map π)) *
          C (π (sheetInvDenom (dcDenom γ))) := by
      dsimp only [dcBeta]
      rw [Polynomial.map_mul, Polynomial.map_C]
      calc _ = (C (π (s ((3 : K₀) / γ))) * X - C (π (s (-((9 : K₀) / (2 * γ ^ 3))) * T_s))) *
              ((dcBetaRaw γ).map π) * (C (π Vd) ^ 2) := by ring
        _ = _ := by rw [← map_pow C, dcQuotMk_V_sq γ]
    rw [hrew, hm, add_mul, Polynomial.add_modByMonic]
    have ht1 : (C (π (s (9 / γ ^ 2))) * P_H * C (π (sheetInvDenom (dcDenom γ)))) %ₘ P_H = 0 := by
      have hrw : C (π (s (9 / γ ^ 2))) * P_H * C (π (sheetInvDenom (dcDenom γ))) =
          P_H * (C (π (s (9 / γ ^ 2))) * C (π (sheetInvDenom (dcDenom γ)))) := by ring
      rw [hrw, Polynomial.self_mul_modByMonic hP_H]
    have ht2 : C (π (s 3 * bivarToSheet (dcDenom γ) (C (dcDenom γ)))) * X * C (π (sheetInvDenom (dcDenom γ))) = 3 * X := by
      rw [map_mul π, map_ofNat s 3, map_ofNat π 3, map_mul C, map_ofNat C 3]
      calc 3 * C (π (bivarToSheet (dcDenom γ) (C (dcDenom γ)))) * X * C (π (sheetInvDenom (dcDenom γ)))
          = 3 * (C (π (bivarToSheet (dcDenom γ) (C (dcDenom γ)))) * C (π (sheetInvDenom (dcDenom γ)))) * X := by ring
        _ = 3 * X := by rw [← map_mul C, dcQuotMk_den_mul γ, map_one, mul_one]
    rw [ht1, zero_add, ht2]
  have hcb2α : C (π (s ((3 : K₀) / γ))) * C (π (s (γ ^ 2))) + C (π (s (-(2 * γ)))) =
      -C (π (s (2 : K₀)⁻¹)) * C (π (s (-(2 * γ)))) := by
    have hsc : ((3 : K₀) / γ) * γ ^ 2 + -(2 * γ) = -(2 : K₀)⁻¹ * -(2 * γ) := by
      field_simp [hγ, h2]; ring
    rw [← map_mul C, ← map_mul π, ← map_mul s, ← map_add C, ← map_add π, ← map_add s,
        ← map_neg C, ← map_neg π, ← map_neg s, ← map_mul C, ← map_mul π, ← map_mul s, hsc]
  have hcomp_id : ((dcBeta γ).comp (dcPolyA γ sg)).map π =
      C (π (s ((3 : K₀) / γ))) * C (π Vd) *
        (((dcPolyA γ sg).map π) ^ 2 + X * ((dcPolyA γ sg).map π) + (X ^ 2 - C (π (s (γ ^ 2))))) -
      C (π (s (2 : K₀)⁻¹)) * ((dcBeta γ).map π) -
      C (π (s (2 : K₀)⁻¹)) * C (sg : dcQuotRing γ) *
        ((C (π (s ((3 : K₀) / γ))) * X - C (π (s (-((9 : K₀) / (2 * γ ^ 3))) * T_s))) * ((dcBeta γ).map π) * C (π Vd)) := by
    rw [Polynomial.map_comp]
    have hβm : (dcBeta γ).map π = (dcBetaRaw γ).map π * C (π Vd) := by
      dsimp only [dcBeta, Vd]; rw [Polynomial.map_mul, Polynomial.map_C]
    rw [hA_map, hβm]
    dsimp only [dcBeta, dcBetaRaw, s, Vd, T_s]
    simp only [Polynomial.map_mul, Polynomial.map_add, Polynomial.map_pow, Polynomial.map_C, Polynomial.map_X,
      Polynomial.mul_comp, Polynomial.add_comp, Polynomial.pow_comp, Polynomial.C_comp, Polynomial.X_comp]
    linear_combination (C (π Vd)) * hcb2α +
      (C (π (s ((3 : K₀) / γ))) * X ^ 2 * C (π Vd)) * h2C
  rw [hcomp_id, Polynomial.sub_modByMonic, Polynomial.sub_modByMonic,
      Polynomial.mul_modByMonic (C (π (s ((3 : K₀) / γ))) * C (π Vd)) _ P_H,
      dcPolyA_quad_modPH γ hγ h2 sg hsg, mul_zero, Polynomial.zero_modByMonic, zero_sub,
      Polynomial.mul_modByMonic (C (π (s (2 : K₀)⁻¹)) * C (sg : dcQuotRing γ)) _ P_H,
      hlin_βV, ← Polynomial.mul_modByMonic, ← Polynomial.neg_modByMonic, ← Polynomial.sub_modByMonic]
  congr 1; ring

lemma dcPolyA_comp_modPH (γ : K₀) (hγ : γ ≠ 0) (h2 : (2 : K₀) ≠ 0)
    [Nontrivial (Localization.Away (dcDenom γ))]
    (sg₁ sg₂ : ℤ) (h1 : sg₁ = 1 ∨ sg₁ = -1) (h2s : sg₂ = 1 ∨ sg₂ = -1) :
    (((dcPolyA γ sg₁).comp (dcPolyA γ sg₂)).map (dcQuotMk γ)) %ₘ ((dcPolyP γ).map (dcQuotMk γ)) =
      (if sg₁ = sg₂ then (dcPolyA γ (-sg₁)).map (dcQuotMk γ) else X) %ₘ ((dcPolyP γ).map (dcQuotMk γ)) := by
  set π := dcQuotMk γ
  set s := scalarToSheet (dcDenom γ)
  set P_H := (dcPolyP γ).map π
  have h2C := dcQuotMk_two_inv2 γ h2
  rw [Polynomial.map_comp]
  have hA1 : (dcPolyA γ sg₁).map π =
      C (π (s (2 : K₀)⁻¹)) * (-X + C (sg₁ : dcQuotRing γ) * ((dcBeta γ).map π)) := by
    dsimp only [dcPolyA, s]
    rw [Polynomial.map_mul, Polynomial.map_add, Polynomial.map_neg, Polynomial.map_X,
        Polynomial.map_mul, Polynomial.map_C, Polynomial.map_C, map_intCast]
  have hA2 : (dcPolyA γ sg₂).map π =
      C (π (s (2 : K₀)⁻¹)) * (-X + C (sg₂ : dcQuotRing γ) * ((dcBeta γ).map π)) := by
    dsimp only [dcPolyA, s]
    rw [Polynomial.map_mul, Polynomial.map_add, Polynomial.map_neg, Polynomial.map_X,
        Polynomial.map_mul, Polynomial.map_C, Polynomial.map_C, map_intCast]
  rw [hA1, Polynomial.mul_comp, Polynomial.C_comp, Polynomial.add_comp, Polynomial.neg_comp,
      Polynomial.X_comp, Polynomial.mul_comp, Polynomial.C_comp, ← Polynomial.map_comp]
  have hinner : (-((dcPolyA γ sg₂).map π) + C (sg₁ : dcQuotRing γ) * ((dcBeta γ).comp (dcPolyA γ sg₂)).map π) %ₘ P_H =
      (-((dcPolyA γ sg₂).map π) + C (sg₁ : dcQuotRing γ) *
        (-(C (π (s (2 : K₀)⁻¹)) * (C (sg₂ : dcQuotRing γ) * 3 * X + (dcBeta γ).map π)))) %ₘ P_H := by
    rw [Polynomial.add_modByMonic, Polynomial.add_modByMonic,
        Polynomial.mul_modByMonic (C (sg₁ : dcQuotRing γ)) _ P_H,
        dcBeta_comp_A_modPH γ hγ h2 sg₂ h2s,
        ← Polynomial.mul_modByMonic (C (sg₁ : dcQuotRing γ)) _ P_H]
  rw [Polynomial.mul_modByMonic (C (π (s (2 : K₀)⁻¹))) _ P_H, hinner,
      ← Polynomial.mul_modByMonic (C (π (s (2 : K₀)⁻¹))) _ P_H]
  congr 1
  rw [hA2]
  rcases h1 with rfl | rfl <;> rcases h2s with rfl | rfl <;> simp [dcPolyA]
  · linear_combination (X + (dcBeta γ).map π) *
      (by linear_combination -C (π (s (2 : K₀)⁻¹)) * h2C :
        C (π (s (2 : K₀)⁻¹)) - 2 * C (π (s (2 : K₀)⁻¹)) ^ 2 = 0)
  · linear_combination -X *
      (by linear_combination -h2C * (1 + 2 * C (π (s (2 : K₀)⁻¹))) :
        1 - 4 * C (π (s (2 : K₀)⁻¹)) ^ 2 = 0)
  · linear_combination -X *
      (by linear_combination -h2C * (1 + 2 * C (π (s (2 : K₀)⁻¹))) :
        1 - 4 * C (π (s (2 : K₀)⁻¹)) ^ 2 = 0)
  · linear_combination (X - (dcBeta γ).map π) *
      (by linear_combination -C (π (s (2 : K₀)⁻¹)) * h2C :
        C (π (s (2 : K₀)⁻¹)) - 2 * C (π (s (2 : K₀)⁻¹)) ^ 2 = 0)

/-- Explicit degree-2 representative `R_sg` of `(dcPolyP γ).derivative.comp (dcPolyA γ sg) %ₘ dcPolyP γ`
modulo `H`, with `γ^2` factored out of every coefficient. -/
noncomputable def dcDerivCompRep (γ : K₀) (sg : ℤ) : (SheetLocRing K₀ (dcDenom γ))[X] :=
  let s := scalarToSheet (dcDenom γ)
  let b := bivarToSheet (dcDenom γ)
  let dinv := sheetInvDenom (dcDenom γ)
  let inv2 : K₀ := (2 : K₀)⁻¹
  let c_b2 : K₀ := (3 : K₀) / γ
  let c_b1 : K₀ := -((9 : K₀) / (2 * γ ^ 3))
  let N2 : (K₀[X])[X] := C (C (-(3 * inv2 / γ ^ 2)) * dcDenom γ) + C (C (-(3 * inv2 * (sg : K₀) * c_b1 / γ ^ 2)) * X) * X
  let N1 : (K₀[X])[X] := C (C (-(3 * inv2 * (sg : K₀) / γ))) * X
  let N0 : (K₀[X])[X] := C (C (2 : K₀) * dcDenom γ) + C (C (-(3 * inv2 * (sg : K₀) * c_b2 / γ ^ 2)) * X) * X
  C (s (γ ^ 2) * b N2 * dinv) * X ^ 2 + C (s (γ ^ 2) * b N1 * dinv) * X + C (s (γ ^ 2) * b N0 * dinv)

lemma dcDerivComp_sub_rep_modPH (γ : K₀) (hγ : γ ≠ 0) (h2 : (2 : K₀) ≠ 0)
    [Nontrivial (Localization.Away (dcDenom γ))] (sg : ℤ) (hsg : sg = 1 ∨ sg = -1) :
    (((dcPolyP γ).derivative.comp (dcPolyA γ sg)) %ₘ dcPolyP γ - dcDerivCompRep γ sg).map (dcQuotMk γ) = 0 := by
  have : Nontrivial (dcQuotRing γ) := dcQuotRing_nontrivial γ
  let b := bivarToSheet (dcDenom γ)
  let s := scalarToSheet (dcDenom γ)
  let dinv := sheetInvDenom (dcDenom γ)
  let T_s := b (C X)
  let V_s := b X
  let π := dcQuotMk γ
  let P_H := (dcPolyP γ).map π
  let inv2 : K₀ := (2 : K₀)⁻¹
  let c_b2 : K₀ := (3 : K₀) / γ
  let c_b1 : K₀ := -((9 : K₀) / (2 * γ ^ 3))
  have hP_H : P_H.Monic := (dcPolyP_monic γ).map π
  have h2C := dcQuotMk_two_inv2 γ h2
  have hα_ne : γ ^ 2 ≠ 0 := pow_ne_zero 2 hγ
  rw [Polynomial.map_sub, Polynomial.map_modByMonic π (dcPolyP_monic γ), Polynomial.map_comp]
  have hR_deg : ((dcDerivCompRep γ sg).map π).degree < P_H.degree := by
    have hP_H_deg : P_H.degree = 3 := by
      have h1 : P_H.natDegree = (dcPolyP γ).natDegree := (dcPolyP_monic γ).natDegree_map π
      rw [Polynomial.degree_eq_natDegree hP_H.ne_zero, h1, dcPolyP_natDegree γ]; rfl
    rw [hP_H_deg]
    dsimp only [dcDerivCompRep]
    simp only [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_pow, Polynomial.map_C, Polynomial.map_X]
    refine lt_of_le_of_lt (Polynomial.degree_add_le _ _) (max_lt ?_ (lt_of_le_of_lt Polynomial.degree_C_le (by decide)))
    refine lt_of_le_of_lt (Polynomial.degree_add_le _ _) (max_lt ?_ ?_)
    · calc (C _ * X ^ 2).degree ≤ (C _).degree + (X ^ 2).degree := Polynomial.degree_mul_le _ _
        _ ≤ 0 + 2 := add_le_add Polynomial.degree_C_le (le_of_eq (Polynomial.degree_X_pow 2))
        _ < (3 : WithBot ℕ) := by decide
    · calc (C _ * X).degree ≤ (C _).degree + X.degree := Polynomial.degree_mul_le _ _
        _ ≤ 0 + 1 := add_le_add Polynomial.degree_C_le (le_of_eq Polynomial.degree_X)
        _ < (3 : WithBot ℕ) := by decide
  rw [sub_eq_zero, ← (Polynomial.modByMonic_eq_self_iff hP_H).mpr hR_deg]
  have hPd : (dcPolyP γ).derivative = C (s 3) * X ^ 2 - C (s (γ ^ 2)) := by
    dsimp only [dcPolyP, s]
    rw [Polynomial.derivative_sub, Polynomial.derivative_sub, Polynomial.derivative_X_pow,
        Polynomial.derivative_C_mul_X, Polynomial.derivative_C, sub_zero]
    simp [map_ofNat]
  have hPd_map : (dcPolyP γ).derivative.map π = C (π (s 3)) * X ^ 2 - C (π (s (γ ^ 2))) := by
    rw [hPd]; simp
  rw [hPd_map, Polynomial.sub_comp, Polynomial.mul_comp, Polynomial.C_comp, Polynomial.C_comp,
      Polynomial.pow_comp, Polynomial.X_comp]
  have hA_map : (dcPolyA γ sg).map π =
      C (π (s inv2)) * (-X + C (sg : dcQuotRing γ) * ((dcBeta γ).map π)) := by
    dsimp only [dcPolyA, inv2, s]
    rw [Polynomial.map_mul, Polynomial.map_add, Polynomial.map_neg, Polynomial.map_X,
        Polynomial.map_mul, Polynomial.map_C, Polynomial.map_C, map_intCast]
  have hXβ_map : X * (dcBetaRaw γ).map π =
      C (π (s c_b2)) * P_H + C (π (s c_b1 * T_s)) * X ^ 2 + C (π (s γ)) * X + C (π (s c_b2 * T_s)) := by
    have hm := congrArg (Polynomial.map π) (dcX_mul_betaRaw γ hγ)
    simpa only [Polynomial.map_mul, Polynomial.map_add, Polynomial.map_pow, Polynomial.map_C, Polynomial.map_X] using hm
  have hR_simp : (dcDerivCompRep γ sg).map π =
      C (π (s (-3 * inv2))) * X ^ 2 + C (π (s (2 * γ ^ 2))) -
      C (π (s 3)) * C (π (s inv2)) * C (sg : dcQuotRing γ) * C (π (V_s * dinv)) *
        (C (π (s c_b1 * T_s)) * X ^ 2 + C (π (s γ)) * X + C (π (s c_b2 * T_s))) := by
    have hN2_sheet : s (γ ^ 2) * b (C (C (-(3 * inv2 / γ ^ 2)) * dcDenom γ) +
        C (C (-(3 * inv2 * (sg : K₀) * c_b1 / γ ^ 2)) * X) * X) * dinv =
        s (-3 * inv2) - s 3 * s inv2 * (sg : SheetLocRing K₀ (dcDenom γ)) * (V_s * dinv) * (s c_b1 * T_s) := by
      rw [map_add, Polynomial.C_mul, Polynomial.C_mul, map_mul, map_mul, map_mul, mul_add, add_mul]
      have ht1 : s (γ ^ 2) * (s (-(3 * inv2 / γ ^ 2)) * b (C (dcDenom γ))) * dinv = s (-3 * inv2) := by
        have h1 : γ ^ 2 * -(3 * inv2 / γ ^ 2) = -3 * inv2 := by field_simp [hα_ne]
        calc s (γ ^ 2) * (s (-(3 * inv2 / γ ^ 2)) * b (C (dcDenom γ))) * dinv
            = (s (γ ^ 2) * s (-(3 * inv2 / γ ^ 2))) * (b (C (dcDenom γ)) * dinv) := by ring
          _ = s (γ ^ 2 * -(3 * inv2 / γ ^ 2)) * 1 := by rw [← map_mul, bivarToSheet_C_denom_mul_invDenom]
          _ = s (-3 * inv2) := by rw [h1, mul_one]
      have ht2 : s (γ ^ 2) * (s (-(3 * inv2 * (sg : K₀) * c_b1 / γ ^ 2)) * T_s * V_s) * dinv =
          -(s 3 * s inv2 * (sg : SheetLocRing K₀ (dcDenom γ)) * (V_s * dinv) * (s c_b1 * T_s)) := by
        have h1 : γ ^ 2 * -(3 * inv2 * (sg : K₀) * c_b1 / γ ^ 2) = -(3 * inv2 * (sg : K₀) * c_b1) := by
          field_simp [hα_ne]
        have h3 : s (γ ^ 2) * s (-(3 * inv2 * (sg : K₀) * c_b1 / γ ^ 2)) =
            -(s 3 * s inv2 * (sg : SheetLocRing K₀ (dcDenom γ)) * s c_b1) := by
          rw [← map_mul, h1, map_neg, map_mul, map_mul, map_mul, map_intCast]
        calc s (γ ^ 2) * (s (-(3 * inv2 * (sg : K₀) * c_b1 / γ ^ 2)) * T_s * V_s) * dinv
            = (s (γ ^ 2) * s (-(3 * inv2 * (sg : K₀) * c_b1 / γ ^ 2))) * (T_s * V_s * dinv) := by ring
          _ = -(s 3 * s inv2 * (sg : SheetLocRing K₀ (dcDenom γ)) * s c_b1) * (T_s * V_s * dinv) := by rw [h3]
          _ = _ := by ring
      change s (γ ^ 2) * (s (-(3 * inv2 / γ ^ 2)) * b (C (dcDenom γ))) * dinv +
        s (γ ^ 2) * (s (-(3 * inv2 * (sg : K₀) * c_b1 / γ ^ 2)) * T_s * V_s) * dinv = _
      rw [ht1, ht2, sub_eq_add_neg]
    have hN1_sheet : s (γ ^ 2) * b (C (C (-(3 * inv2 * (sg : K₀) / γ))) * X) * dinv =
        -(s 3 * s inv2 * (sg : SheetLocRing K₀ (dcDenom γ)) * (V_s * dinv) * s γ) := by
      rw [map_mul]
      have h1 : γ ^ 2 * -(3 * inv2 * (sg : K₀) / γ) = -(3 * inv2 * (sg : K₀) * γ) := by field_simp [hγ]
      have h3 : s (γ ^ 2) * s (-(3 * inv2 * (sg : K₀) / γ)) =
          -(s 3 * s inv2 * (sg : SheetLocRing K₀ (dcDenom γ)) * s γ) := by
        rw [← map_mul, h1, map_neg, map_mul, map_mul, map_mul, map_intCast]
      change s (γ ^ 2) * (s (-(3 * inv2 * (sg : K₀) / γ)) * V_s) * dinv = _
      calc s (γ ^ 2) * (s (-(3 * inv2 * (sg : K₀) / γ)) * V_s) * dinv
          = (s (γ ^ 2) * s (-(3 * inv2 * (sg : K₀) / γ))) * (V_s * dinv) := by ring
        _ = -(s 3 * s inv2 * (sg : SheetLocRing K₀ (dcDenom γ)) * s γ) * (V_s * dinv) := by rw [h3]
        _ = _ := by ring
    have hN0_sheet : s (γ ^ 2) * b (C (C (2 : K₀) * dcDenom γ) +
        C (C (-(3 * inv2 * (sg : K₀) * c_b2 / γ ^ 2)) * X) * X) * dinv =
        s (2 * γ ^ 2) - s 3 * s inv2 * (sg : SheetLocRing K₀ (dcDenom γ)) * (V_s * dinv) * (s c_b2 * T_s) := by
      rw [map_add, Polynomial.C_mul, Polynomial.C_mul, map_mul, map_mul, map_mul, mul_add, add_mul]
      have ht1 : s (γ ^ 2) * (s 2 * b (C (dcDenom γ))) * dinv = s (2 * γ ^ 2) := by
        calc s (γ ^ 2) * (s 2 * b (C (dcDenom γ))) * dinv
            = (s 2 * s (γ ^ 2)) * (b (C (dcDenom γ)) * dinv) := by ring
          _ = s (2 * γ ^ 2) * 1 := by rw [← map_mul, bivarToSheet_C_denom_mul_invDenom]
          _ = s (2 * γ ^ 2) := mul_one _
      have ht2 : s (γ ^ 2) * (s (-(3 * inv2 * (sg : K₀) * c_b2 / γ ^ 2)) * T_s * V_s) * dinv =
          -(s 3 * s inv2 * (sg : SheetLocRing K₀ (dcDenom γ)) * (V_s * dinv) * (s c_b2 * T_s)) := by
        have h1 : γ ^ 2 * -(3 * inv2 * (sg : K₀) * c_b2 / γ ^ 2) = -(3 * inv2 * (sg : K₀) * c_b2) := by
          field_simp [hα_ne]
        have h3 : s (γ ^ 2) * s (-(3 * inv2 * (sg : K₀) * c_b2 / γ ^ 2)) =
            -(s 3 * s inv2 * (sg : SheetLocRing K₀ (dcDenom γ)) * s c_b2) := by
          rw [← map_mul, h1, map_neg, map_mul, map_mul, map_mul, map_intCast]
        calc s (γ ^ 2) * (s (-(3 * inv2 * (sg : K₀) * c_b2 / γ ^ 2)) * T_s * V_s) * dinv
            = (s (γ ^ 2) * s (-(3 * inv2 * (sg : K₀) * c_b2 / γ ^ 2))) * (T_s * V_s * dinv) := by ring
          _ = -(s 3 * s inv2 * (sg : SheetLocRing K₀ (dcDenom γ)) * s c_b2) * (T_s * V_s * dinv) := by rw [h3]
          _ = _ := by ring
      change s (γ ^ 2) * (s 2 * b (C (dcDenom γ))) * dinv +
        s (γ ^ 2) * (s (-(3 * inv2 * (sg : K₀) * c_b2 / γ ^ 2)) * T_s * V_s) * dinv = _
      rw [ht1, ht2, sub_eq_add_neg]
    dsimp only [dcDerivCompRep]
    simp only [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_pow, Polynomial.map_C, Polynomial.map_X]
    rw [hN2_sheet, hN1_sheet, hN0_sheet]
    simp only [map_sub, map_neg, map_mul]
    rw [map_intCast π sg]
    ring
  have hstep : C (π (s 3)) * ((dcPolyA γ sg).map π) ^ 2 - C (π (s (γ ^ 2))) =
      C (π (s 3)) * (((dcPolyA γ sg).map π) ^ 2 + X * ((dcPolyA γ sg).map π) + (X ^ 2 - C (π (s (γ ^ 2))))) -
      C (π (s 3)) * C (π (s inv2)) * C (sg : dcQuotRing γ) *
        C (π (V_s * dinv)) * (C (π (s c_b2)) * P_H) + (dcDerivCompRep γ sg).map π := by
    rw [hR_simp, hA_map]
    have hβm : (dcBeta γ).map π = (dcBetaRaw γ).map π * C (π (V_s * dinv)) := by
      dsimp only [dcBeta, V_s, dinv]; rw [Polynomial.map_mul, Polynomial.map_C]
    have h3eq : C (π (s (-3 * inv2))) = -C (π (s 3)) * C (π (s inv2)) := by
      rw [neg_mul, map_neg, map_mul, map_neg, map_mul, map_neg, map_mul]; ring
    have h2αeq : C (π (s (2 * γ ^ 2))) = 2 * C (π (s (γ ^ 2))) := by
      rw [map_mul, map_ofNat, map_mul, map_ofNat, map_mul, map_ofNat]
    have h3c : C (π (s 3)) = 3 := by rw [map_ofNat, map_ofNat, map_ofNat]
    rw [hβm, h3eq, h2αeq, h3c]
    linear_combination
      -(3 * C (π (s inv2)) * C (sg : dcQuotRing γ) * C (π (V_s * dinv))) * hXβ_map +
      (3 * X ^ 2) * h2C
  rw [hstep, Polynomial.add_modByMonic, Polynomial.sub_modByMonic,
      Polynomial.mul_modByMonic (C (π (s 3))) _ P_H,
      dcPolyA_quad_modPH γ hγ h2 sg hsg, mul_zero, Polynomial.zero_modByMonic, zero_sub]
  have hPH_zero : (C (π (s 3)) * C (π (s inv2)) * C (sg : dcQuotRing γ) *
      C (π (V_s * dinv)) * (C (π (s c_b2)) * P_H)) %ₘ P_H = 0 := by
    have hrw : C (π (s 3)) * C (π (s inv2)) * C (sg : dcQuotRing γ) *
        C (π (V_s * dinv)) * (C (π (s c_b2)) * P_H) =
        P_H * (C (π (s 3)) * C (π (s inv2)) * C (sg : dcQuotRing γ) *
          C (π (V_s * dinv)) * C (π (s c_b2))) := by ring
    rw [hrw, Polynomial.self_mul_modByMonic hP_H]
  rw [hPH_zero, neg_zero, zero_add]

lemma dcBeta_scale_expand (γ : K₀) (hγ : γ ≠ 0) (sg : ℤ) :
    C (sg : SheetLocRing K₀ (dcDenom γ)) * dcBeta γ =
      C (scalarToSheet (dcDenom γ) γ * bivarToSheet (dcDenom γ) (C (C ((sg : K₀) * ((3 : K₀) / γ) / γ)) * X) * sheetInvDenom (dcDenom γ)) * X ^ 2 +
      C (scalarToSheet (dcDenom γ) γ * bivarToSheet (dcDenom γ) (C (C ((sg : K₀) * (-((9 : K₀) / (2 * γ ^ 3))) / γ) * X) * X) * sheetInvDenom (dcDenom γ)) * X +
      C (scalarToSheet (dcDenom γ) γ * bivarToSheet (dcDenom γ) (C (C ((sg : K₀) * (-2 : K₀))) * X) * sheetInvDenom (dcDenom γ)) := by
  have hc2 : scalarToSheet (dcDenom γ) γ * scalarToSheet (dcDenom γ) ((sg : K₀) * ((3 : K₀) / γ) / γ) =
      (sg : SheetLocRing K₀ (dcDenom γ)) * scalarToSheet (dcDenom γ) ((3 : K₀) / γ) := by
    rw [← map_mul, mul_div_cancel₀ _ hγ, map_mul, map_intCast]
  have hc1 : scalarToSheet (dcDenom γ) γ * scalarToSheet (dcDenom γ) ((sg : K₀) * (-((9 : K₀) / (2 * γ ^ 3))) / γ) =
      (sg : SheetLocRing K₀ (dcDenom γ)) * scalarToSheet (dcDenom γ) (-((9 : K₀) / (2 * γ ^ 3))) := by
    rw [← map_mul, mul_div_cancel₀ _ hγ, map_mul, map_intCast]
  have hc0 : scalarToSheet (dcDenom γ) γ * scalarToSheet (dcDenom γ) ((sg : K₀) * (-2 : K₀)) =
      (sg : SheetLocRing K₀ (dcDenom γ)) * scalarToSheet (dcDenom γ) (-(2 * γ)) := by
    rw [← map_mul, ← map_intCast (scalarToSheet (dcDenom γ)) sg, ← map_mul]; congr 1; ring
  have ht2 : scalarToSheet (dcDenom γ) γ * bivarToSheet (dcDenom γ) (C (C ((sg : K₀) * ((3 : K₀) / γ) / γ)) * X) * sheetInvDenom (dcDenom γ) =
      (sg : SheetLocRing K₀ (dcDenom γ)) * scalarToSheet (dcDenom γ) ((3 : K₀) / γ) * (bivarToSheet (dcDenom γ) X * sheetInvDenom (dcDenom γ)) := by
    rw [map_mul]
    change scalarToSheet (dcDenom γ) γ * (scalarToSheet (dcDenom γ) ((sg : K₀) * ((3 : K₀) / γ) / γ) * bivarToSheet (dcDenom γ) X) * sheetInvDenom (dcDenom γ) = _
    rw [← mul_assoc (scalarToSheet (dcDenom γ) γ), hc2]; ring
  have ht1 : scalarToSheet (dcDenom γ) γ * bivarToSheet (dcDenom γ) (C (C ((sg : K₀) * (-((9 : K₀) / (2 * γ ^ 3))) / γ) * X) * X) * sheetInvDenom (dcDenom γ) =
      (sg : SheetLocRing K₀ (dcDenom γ)) * (scalarToSheet (dcDenom γ) (-((9 : K₀) / (2 * γ ^ 3))) * bivarToSheet (dcDenom γ) (C X)) * (bivarToSheet (dcDenom γ) X * sheetInvDenom (dcDenom γ)) := by
    rw [Polynomial.C_mul, map_mul, map_mul]
    change scalarToSheet (dcDenom γ) γ * (scalarToSheet (dcDenom γ) ((sg : K₀) * (-((9 : K₀) / (2 * γ ^ 3))) / γ) * bivarToSheet (dcDenom γ) (C X) * bivarToSheet (dcDenom γ) X) * sheetInvDenom (dcDenom γ) = _
    rw [← mul_assoc (scalarToSheet (dcDenom γ) γ), ← mul_assoc (scalarToSheet (dcDenom γ) γ), hc1]; ring
  have ht0 : scalarToSheet (dcDenom γ) γ * bivarToSheet (dcDenom γ) (C (C ((sg : K₀) * (-2 : K₀))) * X) * sheetInvDenom (dcDenom γ) =
      (sg : SheetLocRing K₀ (dcDenom γ)) * scalarToSheet (dcDenom γ) (-(2 * γ)) * (bivarToSheet (dcDenom γ) X * sheetInvDenom (dcDenom γ)) := by
    rw [map_mul]
    change scalarToSheet (dcDenom γ) γ * (scalarToSheet (dcDenom γ) ((sg : K₀) * (-2 : K₀)) * bivarToSheet (dcDenom γ) X) * sheetInvDenom (dcDenom γ) = _
    rw [← mul_assoc (scalarToSheet (dcDenom γ) γ), hc0]; ring
  rw [ht2, ht1, ht0]
  dsimp only [dcBeta, dcBetaRaw]
  simp only [Polynomial.C_mul]; ring

lemma dcPolyA_sub_X_scale_expand (γ : K₀) (hγ : γ ≠ 0) (h2 : (2 : K₀) ≠ 0) (sg₁ sg₂ : ℤ) :
    let sg12 : K₀ := (sg₁ : K₀) * (sg₂ : K₀)
    C (sg₁ : SheetLocRing K₀ (dcDenom γ)) * (dcPolyA γ sg₂ - X) =
      C (scalarToSheet (dcDenom γ) γ * bivarToSheet (dcDenom γ) (C (C (sg12 * (2 : K₀)⁻¹ * ((3 : K₀) / γ) / γ)) * X) * sheetInvDenom (dcDenom γ)) * X ^ 2 +
      C (scalarToSheet (dcDenom γ) γ * bivarToSheet (dcDenom γ) (C (C (-(sg₁ : K₀) * (3 * (2 : K₀)⁻¹) / γ) * dcDenom γ) + C (C (sg12 * (2 : K₀)⁻¹ * (-((9 : K₀) / (2 * γ ^ 3))) / γ) * X) * X) * sheetInvDenom (dcDenom γ)) * X +
      C (scalarToSheet (dcDenom γ) γ * bivarToSheet (dcDenom γ) (C (C (-sg12)) * X) * sheetInvDenom (dcDenom γ)) := by
  intro sg12
  have hc2 : scalarToSheet (dcDenom γ) γ * scalarToSheet (dcDenom γ) (sg12 * (2 : K₀)⁻¹ * ((3 : K₀) / γ) / γ) =
      (sg₁ : SheetLocRing K₀ (dcDenom γ)) * scalarToSheet (dcDenom γ) (2 : K₀)⁻¹ *
        (sg₂ : SheetLocRing K₀ (dcDenom γ)) * scalarToSheet (dcDenom γ) ((3 : K₀) / γ) := by
    rw [← map_mul]; dsimp only [sg12]; rw [mul_div_cancel₀ _ hγ]
    simp only [map_mul, map_intCast]; ring
  have hc1a : scalarToSheet (dcDenom γ) γ * (scalarToSheet (dcDenom γ) (-(sg₁ : K₀) * (3 * (2 : K₀)⁻¹) / γ) * bivarToSheet (dcDenom γ) (C (dcDenom γ))) * sheetInvDenom (dcDenom γ) =
      (sg₁ : SheetLocRing K₀ (dcDenom γ)) * (-(scalarToSheet (dcDenom γ) (2 : K₀)⁻¹) - 1) := by
    have h3eq : γ * (-(sg₁ : K₀) * (3 * (2 : K₀)⁻¹) / γ) = -(sg₁ : K₀) * ((2 : K₀)⁻¹ + 1) := by
      field_simp [hγ, h2]; ring
    have h1' : scalarToSheet (dcDenom γ) γ * (scalarToSheet (dcDenom γ) (-(sg₁ : K₀) * (3 * (2 : K₀)⁻¹) / γ) * bivarToSheet (dcDenom γ) (C (dcDenom γ))) * sheetInvDenom (dcDenom γ) =
        scalarToSheet (dcDenom γ) (γ * (-(sg₁ : K₀) * (3 * (2 : K₀)⁻¹) / γ)) * (bivarToSheet (dcDenom γ) (C (dcDenom γ)) * sheetInvDenom (dcDenom γ)) := by
      rw [map_mul]; ring
    rw [h1', bivarToSheet_C_denom_mul_invDenom (dcDenom γ), mul_one, h3eq]
    simp only [map_mul, map_neg, map_add, map_one, map_intCast]; ring
  have hc1b : scalarToSheet (dcDenom γ) γ * scalarToSheet (dcDenom γ) (sg12 * (2 : K₀)⁻¹ * (-((9 : K₀) / (2 * γ ^ 3))) / γ) =
      (sg₁ : SheetLocRing K₀ (dcDenom γ)) * scalarToSheet (dcDenom γ) (2 : K₀)⁻¹ *
        (sg₂ : SheetLocRing K₀ (dcDenom γ)) * scalarToSheet (dcDenom γ) (-((9 : K₀) / (2 * γ ^ 3))) := by
    rw [← map_mul]; dsimp only [sg12]; rw [mul_div_cancel₀ _ hγ]
    simp only [map_mul, map_intCast]; ring
  have hc0 : scalarToSheet (dcDenom γ) γ * scalarToSheet (dcDenom γ) (-sg12) =
      (sg₁ : SheetLocRing K₀ (dcDenom γ)) * scalarToSheet (dcDenom γ) (2 : K₀)⁻¹ *
        (sg₂ : SheetLocRing K₀ (dcDenom γ)) * scalarToSheet (dcDenom γ) (-(2 * γ)) := by
    rw [← map_mul]; dsimp only [sg12]
    have h0' : γ * -((sg₁ : K₀) * (sg₂ : K₀)) = (sg₁ : K₀) * (2 : K₀)⁻¹ * (sg₂ : K₀) * -(2 * γ) := by
      field_simp [h2]
    rw [h0']; simp only [map_mul, map_neg, map_intCast]
  have ht2 : scalarToSheet (dcDenom γ) γ * bivarToSheet (dcDenom γ) (C (C (sg12 * (2 : K₀)⁻¹ * ((3 : K₀) / γ) / γ)) * X) * sheetInvDenom (dcDenom γ) =
      (sg₁ : SheetLocRing K₀ (dcDenom γ)) * scalarToSheet (dcDenom γ) (2 : K₀)⁻¹ *
        (sg₂ : SheetLocRing K₀ (dcDenom γ)) * scalarToSheet (dcDenom γ) ((3 : K₀) / γ) *
        (bivarToSheet (dcDenom γ) X * sheetInvDenom (dcDenom γ)) := by
    rw [map_mul]
    change scalarToSheet (dcDenom γ) γ * (scalarToSheet (dcDenom γ) (sg12 * (2 : K₀)⁻¹ * ((3 : K₀) / γ) / γ) * bivarToSheet (dcDenom γ) X) * sheetInvDenom (dcDenom γ) = _
    rw [← mul_assoc (scalarToSheet (dcDenom γ) γ), hc2]; ring
  have ht1 : scalarToSheet (dcDenom γ) γ * bivarToSheet (dcDenom γ) (C (C (-(sg₁ : K₀) * (3 * (2 : K₀)⁻¹) / γ) * dcDenom γ) + C (C (sg12 * (2 : K₀)⁻¹ * (-((9 : K₀) / (2 * γ ^ 3))) / γ) * X) * X) * sheetInvDenom (dcDenom γ) =
      (sg₁ : SheetLocRing K₀ (dcDenom γ)) * (-(scalarToSheet (dcDenom γ) (2 : K₀)⁻¹) - 1) +
      (sg₁ : SheetLocRing K₀ (dcDenom γ)) * scalarToSheet (dcDenom γ) (2 : K₀)⁻¹ *
        (sg₂ : SheetLocRing K₀ (dcDenom γ)) * (scalarToSheet (dcDenom γ) (-((9 : K₀) / (2 * γ ^ 3))) * bivarToSheet (dcDenom γ) (C X)) *
        (bivarToSheet (dcDenom γ) X * sheetInvDenom (dcDenom γ)) := by
    rw [map_add, Polynomial.C_mul, Polynomial.C_mul, map_mul, map_mul, map_mul, mul_add, add_mul]
    change scalarToSheet (dcDenom γ) γ * (scalarToSheet (dcDenom γ) (-(sg₁ : K₀) * (3 * (2 : K₀)⁻¹) / γ) * bivarToSheet (dcDenom γ) (C (dcDenom γ))) * sheetInvDenom (dcDenom γ) +
      scalarToSheet (dcDenom γ) γ * (scalarToSheet (dcDenom γ) (sg12 * (2 : K₀)⁻¹ * (-((9 : K₀) / (2 * γ ^ 3))) / γ) * bivarToSheet (dcDenom γ) (C X) * bivarToSheet (dcDenom γ) X) * sheetInvDenom (dcDenom γ) = _
    rw [hc1a, ← mul_assoc (scalarToSheet (dcDenom γ) γ), ← mul_assoc (scalarToSheet (dcDenom γ) γ), hc1b]; ring
  have ht0 : scalarToSheet (dcDenom γ) γ * bivarToSheet (dcDenom γ) (C (C (-sg12)) * X) * sheetInvDenom (dcDenom γ) =
      (sg₁ : SheetLocRing K₀ (dcDenom γ)) * scalarToSheet (dcDenom γ) (2 : K₀)⁻¹ *
        (sg₂ : SheetLocRing K₀ (dcDenom γ)) * scalarToSheet (dcDenom γ) (-(2 * γ)) *
        (bivarToSheet (dcDenom γ) X * sheetInvDenom (dcDenom γ)) := by
    rw [map_mul]
    change scalarToSheet (dcDenom γ) γ * (scalarToSheet (dcDenom γ) (-sg12) * bivarToSheet (dcDenom γ) X) * sheetInvDenom (dcDenom γ) = _
    rw [← mul_assoc (scalarToSheet (dcDenom γ) γ), hc0]; ring
  rw [ht2, ht1, ht0]
  dsimp only [dcPolyA, dcBeta, dcBetaRaw]
  simp only [Polynomial.C_add, Polynomial.C_sub, Polynomial.C_neg, Polynomial.C_mul, Polynomial.C_1]; ring

lemma dcPolyA_one_sub_neg_one (γ : K₀) (h2 : (2 : K₀) ≠ 0) :
    dcPolyA γ 1 - dcPolyA γ (-1) = C ((1 : ℤ) : SheetLocRing K₀ (dcDenom γ)) * dcBeta γ := by
  dsimp only [dcPolyA]; simp only [Int.cast_one, Int.cast_neg, map_one, map_neg, one_mul]
  have h2s : (2 : (SheetLocRing K₀ (dcDenom γ))[X]) * C (scalarToSheet (dcDenom γ) (2 : K₀)⁻¹) = 1 := by
    rw [← map_ofNat C 2, ← map_ofNat (scalarToSheet (dcDenom γ)) 2, ← map_mul, ← map_mul,
        mul_inv_cancel₀ h2, map_one, map_one]
  calc C (scalarToSheet (dcDenom γ) (2 : K₀)⁻¹) * (-X + dcBeta γ) -
        C (scalarToSheet (dcDenom γ) (2 : K₀)⁻¹) * (-X + -1 * dcBeta γ)
      = (2 * C (scalarToSheet (dcDenom γ) (2 : K₀)⁻¹)) * dcBeta γ := by ring
    _ = 1 * dcBeta γ := by rw [h2s]
    _ = dcBeta γ := one_mul _

lemma dcPolyA_neg_one_sub_one (γ : K₀) (h2 : (2 : K₀) ≠ 0) :
    dcPolyA γ (-1) - dcPolyA γ 1 = C ((-1 : ℤ) : SheetLocRing K₀ (dcDenom γ)) * dcBeta γ := by
  have h := dcPolyA_one_sub_neg_one γ h2
  simp only [Int.cast_one, Int.cast_neg, map_one, map_neg, one_mul] at h ⊢
  rw [← h]; ring

end DepressedCubicAlgebra

lemma dcBeta_hasSheetMinVal {K₀ : Type*} [Field K₀]
    (val₀ : FieldAdditiveValuation K₀) (γ : K₀) (d : ℝ)
    (hd_lt1 : d < 1) (hγ_ne : γ ≠ 0) (hγ_val : val₀.v γ = d / 2)
    (h2_ne : (2 : K₀) ≠ 0) (h2_val : val₀.v (2 : K₀) = 0)
    (h3_ne : (3 : K₀) ≠ 0) (h3_val : val₀.v (3 : K₀) = 1)
    (h9_ne : (9 : K₀) ≠ 0) (h9_val : val₀.v (9 : K₀) = 2)
    (sg : ℤ) (hsg : sg = 1 ∨ sg = -1) :
    HasSheetMinVal val₀ (dcDenom γ) (dcSheetH γ) 0 1
      (C (sg : SheetLocRing K₀ (dcDenom γ)) * dcBeta γ) (d / 2) := by
  have hval_div : ∀ {x y : K₀}, x ≠ 0 → y ≠ 0 → val₀.v (x / y) = val₀.v x - val₀.v y := fun hx hy => by
    rw [div_eq_mul_inv, val₀.hmul hx (inv_ne_zero hy), val₀.v_inv hy]; ring
  have hc_b2_ne : (3 : K₀) / γ ≠ 0 := div_ne_zero h3_ne hγ_ne
  have hc_b2_val : val₀.v ((3 : K₀) / γ) = 1 - d / 2 := by rw [hval_div h3_ne hγ_ne, h3_val, hγ_val]
  have hc_b1_ne : -((9 : K₀) / (2 * γ ^ 3)) ≠ 0 :=
    neg_ne_zero.mpr (div_ne_zero h9_ne (mul_ne_zero h2_ne (pow_ne_zero 3 hγ_ne)))
  have hc_b1_val : val₀.v (-((9 : K₀) / (2 * γ ^ 3))) = 2 - 3 * d / 2 := by
    rw [val₀.hneg, hval_div h9_ne (mul_ne_zero h2_ne (pow_ne_zero 3 hγ_ne)),
        val₀.hmul h2_ne (pow_ne_zero 3 hγ_ne), val₀.v_pow hγ_ne 3, h9_val, h2_val, hγ_val]; ring
  have hsg_val : ∀ x : K₀, x ≠ 0 → val₀.v ((sg : K₀) * x) = val₀.v x := fun x _ => by
    rcases hsg with rfl | rfl
    · simp
    · rw [Int.cast_neg, Int.cast_one, neg_one_mul, val₀.hneg]
  have hβ_exp := dcBeta_scale_expand γ hγ_ne sg
  have hN0_int : IsIntegralBivar val₀ (C (C ((sg : K₀) * (-2 : K₀))) * X) :=
    isIntegralBivar_mul val₀ (isIntegralBivar_C_C val₀ (fun _ => by
      rw [hsg_val _ (neg_ne_zero.mpr h2_ne), val₀.hneg, h2_val])) (by simpa using isIntegralBivar_X_pow val₀ 1)
  refine ⟨γ, hγ_ne, hγ_val, fun i => ?_, 0, 0, 1, C (C ((sg : K₀) * (-2 : K₀))) * X, ?_, hN0_int, ?_, ?_⟩
  · rw [hβ_exp, Polynomial.coeff_add, Polynomial.coeff_add, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow,
        Polynomial.coeff_C_mul, Polynomial.coeff_X, Polynomial.coeff_C]
    by_cases hi2 : i = 2
    · subst hi2
      refine ⟨0, 1, C (C ((sg : K₀) * ((3 : K₀) / γ) / γ)) * X, ?_,
        isIntegralBivar_mul val₀ (isIntegralBivar_C_C val₀ (fun _ => by
          have h1 : (sg : K₀) * ((3 : K₀) / γ) ≠ 0 := by rcases hsg with rfl | rfl <;> simp [hc_b2_ne]
          rw [hval_div h1 hγ_ne, hsg_val _ hc_b2_ne, hc_b2_val, hγ_val]; linarith))
          (by simpa using isIntegralBivar_X_pow val₀ 1)⟩
      simp only [↓reduceIte, mul_one, show (1 : ℕ) ≠ 2 by omega, show (2 : ℕ) ≠ 0 by omega,
        mul_zero, add_zero, zero_mul, zero_add, pow_one]
    · by_cases hi1 : i = 1
      · subst hi1
        refine ⟨0, 1, C (C ((sg : K₀) * (-((9 : K₀) / (2 * γ ^ 3))) / γ) * X) * X, ?_,
          by
            rw [Polynomial.C_mul]
            exact isIntegralBivar_mul val₀
              (isIntegralBivar_mul val₀ (isIntegralBivar_C_C val₀ (fun _ => by
                have h1 : (sg : K₀) * (-((9 : K₀) / (2 * γ ^ 3))) ≠ 0 := by
                  rcases hsg with rfl | rfl <;> simp [hc_b1_ne, h9_ne, h2_ne, hγ_ne]
                rw [hval_div h1 hγ_ne, hsg_val _ hc_b1_ne, hc_b1_val, hγ_val]; linarith))
                (by simpa using isIntegralBivar_C_X_pow val₀ 1))
              (by simpa using isIntegralBivar_X_pow val₀ 1)⟩
        simp only [show (1 : ℕ) ≠ 2 by omega, ↓reduceIte, mul_zero, zero_add, mul_one,
          show (1 : ℕ) ≠ 0 by omega, add_zero, zero_mul, pow_one]
      · by_cases hi0 : i = 0
        · subst hi0
          refine ⟨0, 1, C (C ((sg : K₀) * (-2 : K₀))) * X, ?_, hN0_int⟩
          simp only [hi2, ↓reduceIte, mul_zero, zero_add, show (1 : ℕ) ≠ 0 by omega, zero_mul, pow_one]
        · exact ⟨0, 0, 0, by
            simp only [hi2, show (1 : ℕ) ≠ i from Ne.symm hi1, hi0, ↓reduceIte,
              mul_zero, add_zero, map_zero, zero_mul], fun _ _ h => by simp at h⟩
  · rw [hβ_exp, Polynomial.coeff_add, Polynomial.coeff_add, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow,
        Polynomial.coeff_C_mul, Polynomial.coeff_X, Polynomial.coeff_C]
    simp only [show (0 : ℕ) ≠ 2 by omega, show (1 : ℕ) ≠ 0 by omega, ↓reduceIte,
      mul_zero, zero_add, zero_mul, pow_one]
  · simp only [evalBivar, Polynomial.eval₂_mul, Polynomial.eval₂_C, Polynomial.eval₂_X,
      Polynomial.coe_eval₂RingHom, Algebra.algebraMap_self, RingHom.id_apply, mul_one]
    rcases hsg with rfl | rfl <;> simp [h2_ne]
  · simp only [evalBivar, Polynomial.eval₂_mul, Polynomial.eval₂_C, Polynomial.eval₂_X,
      Polynomial.coe_eval₂RingHom, Algebra.algebraMap_self, RingHom.id_apply, mul_one]
    rw [hsg_val _ (neg_ne_zero.mpr h2_ne), val₀.hneg, h2_val]

lemma dcPolyA_sub_X_hasSheetMinVal {K₀ : Type*} [Field K₀]
    (val₀ : FieldAdditiveValuation K₀) (γ : K₀) (d : ℝ)
    (hd_lt1 : d < 1) (hγ_ne : γ ≠ 0) (hγ_val : val₀.v γ = d / 2)
    (h2_ne : (2 : K₀) ≠ 0) (h2_val : val₀.v (2 : K₀) = 0)
    (h3_ne : (3 : K₀) ≠ 0) (h3_val : val₀.v (3 : K₀) = 1)
    (h9_ne : (9 : K₀) ≠ 0) (h9_val : val₀.v (9 : K₀) = 2)
    (hdenom_C_int : IsIntegralBivar val₀ (C (dcDenom γ)))
    (sg₁ sg₂ : ℤ) (h1 : sg₁ = 1 ∨ sg₁ = -1) (h2 : sg₂ = 1 ∨ sg₂ = -1) :
    HasSheetMinVal val₀ (dcDenom γ) (dcSheetH γ) 0 1
      (C (sg₁ : SheetLocRing K₀ (dcDenom γ)) * (dcPolyA γ sg₂ - X)) (d / 2) := by
  have hval_div : ∀ {x y : K₀}, x ≠ 0 → y ≠ 0 → val₀.v (x / y) = val₀.v x - val₀.v y := fun hx hy => by
    rw [div_eq_mul_inv, val₀.hmul hx (inv_ne_zero hy), val₀.v_inv hy]; ring
  have hinv2_ne : (2 : K₀)⁻¹ ≠ 0 := inv_ne_zero h2_ne
  have hinv2_val : val₀.v (2 : K₀)⁻¹ = 0 := by rw [val₀.v_inv h2_ne, h2_val, neg_zero]
  have hc_b2_ne : (3 : K₀) / γ ≠ 0 := div_ne_zero h3_ne hγ_ne
  have hc_b2_val : val₀.v ((3 : K₀) / γ) = 1 - d / 2 := by rw [hval_div h3_ne hγ_ne, h3_val, hγ_val]
  have hc_b1_ne : -((9 : K₀) / (2 * γ ^ 3)) ≠ 0 :=
    neg_ne_zero.mpr (div_ne_zero h9_ne (mul_ne_zero h2_ne (pow_ne_zero 3 hγ_ne)))
  have hc_b1_val : val₀.v (-((9 : K₀) / (2 * γ ^ 3))) = 2 - 3 * d / 2 := by
    rw [val₀.hneg, hval_div h9_ne (mul_ne_zero h2_ne (pow_ne_zero 3 hγ_ne)),
        val₀.hmul h2_ne (pow_ne_zero 3 hγ_ne), val₀.v_pow hγ_ne 3, h9_val, h2_val, hγ_val]; ring
  have hsg1_val : ∀ x : K₀, x ≠ 0 → val₀.v ((sg₁ : K₀) * x) = val₀.v x := fun x _ => by
    rcases h1 with rfl | rfl
    · simp
    · rw [Int.cast_neg, Int.cast_one, neg_one_mul, val₀.hneg]
  have hsg2_val : ∀ x : K₀, x ≠ 0 → val₀.v ((sg₂ : K₀) * x) = val₀.v x := fun x _ => by
    rcases h2 with rfl | rfl
    · simp
    · rw [Int.cast_neg, Int.cast_one, neg_one_mul, val₀.hneg]
  let sg12 : K₀ := (sg₁ : K₀) * (sg₂ : K₀)
  have hsg12_val : ∀ x : K₀, x ≠ 0 → val₀.v (sg12 * x) = val₀.v x := fun x hx => by
    dsimp only [sg12]; rw [mul_assoc, hsg1_val _ (by rcases h2 with rfl | rfl <;> simp [hx]), hsg2_val _ hx]
  have hsg12_ne : sg12 ≠ 0 := by rcases h1 with rfl | rfl <;> rcases h2 with rfl | rfl <;> simp [sg12]
  let d2_c : K₀ := sg12 * (2 : K₀)⁻¹ * ((3 : K₀) / γ) / γ
  let d1_a : K₀ := -(sg₁ : K₀) * (3 * (2 : K₀)⁻¹) / γ
  let d1_b : K₀ := sg12 * (2 : K₀)⁻¹ * (-((9 : K₀) / (2 * γ ^ 3))) / γ
  let d0_c : K₀ := -sg12
  have hsub_exp : C (sg₁ : SheetLocRing K₀ (dcDenom γ)) * (dcPolyA γ sg₂ - X) =
      C (scalarToSheet (dcDenom γ) γ * bivarToSheet (dcDenom γ) (C (C d2_c) * X) * sheetInvDenom (dcDenom γ)) * X ^ 2 +
      C (scalarToSheet (dcDenom γ) γ * bivarToSheet (dcDenom γ) (C (C d1_a * dcDenom γ) + C (C d1_b * X) * X) * sheetInvDenom (dcDenom γ)) * X +
      C (scalarToSheet (dcDenom γ) γ * bivarToSheet (dcDenom γ) (C (C d0_c) * X) * sheetInvDenom (dcDenom γ)) :=
    dcPolyA_sub_X_scale_expand γ hγ_ne h2_ne sg₁ sg₂
  have hN0_int : IsIntegralBivar val₀ (C (C d0_c) * X) :=
    isIntegralBivar_mul val₀ (isIntegralBivar_C_C val₀ (fun _ => by
      dsimp only [d0_c]; rw [val₀.hneg]; have : val₀.v (sg12 * 1) = val₀.v 1 := hsg12_val 1 one_ne_zero
      rw [mul_one, val₀.hone] at this; rw [this])) (by simpa using isIntegralBivar_X_pow val₀ 1)
  refine ⟨γ, hγ_ne, hγ_val, fun i => ?_, 0, 0, 1, C (C d0_c) * X, ?_, hN0_int, ?_, ?_⟩
  · rw [hsub_exp, Polynomial.coeff_add, Polynomial.coeff_add, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow,
        Polynomial.coeff_C_mul, Polynomial.coeff_X, Polynomial.coeff_C]
    by_cases hi2 : i = 2
    · subst hi2
      refine ⟨0, 1, C (C d2_c) * X, ?_,
        isIntegralBivar_mul val₀ (isIntegralBivar_C_C val₀ (fun _ => by
          dsimp only [d2_c]
          have hnum : sg12 * (2 : K₀)⁻¹ * ((3 : K₀) / γ) ≠ 0 := mul_ne_zero (mul_ne_zero hsg12_ne hinv2_ne) hc_b2_ne
          rw [hval_div hnum hγ_ne, mul_assoc sg12, hsg12_val _ (mul_ne_zero hinv2_ne hc_b2_ne),
              val₀.hmul hinv2_ne hc_b2_ne, hinv2_val, hc_b2_val, hγ_val]; linarith))
          (by simpa using isIntegralBivar_X_pow val₀ 1)⟩
      simp only [↓reduceIte, mul_one, show (1 : ℕ) ≠ 2 by omega, show (2 : ℕ) ≠ 0 by omega,
        mul_zero, add_zero, zero_mul, zero_add, pow_one]
    · by_cases hi1 : i = 1
      · subst hi1
        refine ⟨0, 1, C (C d1_a * dcDenom γ) + C (C d1_b * X) * X, ?_,
          isIntegralBivar_add val₀
            (by
              rw [Polynomial.C_mul]
              exact isIntegralBivar_mul val₀ (isIntegralBivar_C_C val₀ (fun _ => by
                dsimp only [d1_a]
                have hnum : -(sg₁ : K₀) * (3 * (2 : K₀)⁻¹) ≠ 0 := by
                  rcases h1 with rfl | rfl <;> simp [mul_ne_zero h3_ne hinv2_ne]
                rw [hval_div hnum hγ_ne, neg_mul, val₀.hneg, hsg1_val _ (mul_ne_zero h3_ne hinv2_ne),
                    val₀.hmul h3_ne hinv2_ne, h3_val, hinv2_val, hγ_val]; linarith)) hdenom_C_int)
            (by
              rw [Polynomial.C_mul]
              exact isIntegralBivar_mul val₀
                (isIntegralBivar_mul val₀ (isIntegralBivar_C_C val₀ (fun _ => by
                  dsimp only [d1_b]
                  have hnum : sg12 * (2 : K₀)⁻¹ * (-((9 : K₀) / (2 * γ ^ 3))) ≠ 0 :=
                    mul_ne_zero (mul_ne_zero hsg12_ne hinv2_ne) hc_b1_ne
                  rw [hval_div hnum hγ_ne, mul_assoc sg12, hsg12_val _ (mul_ne_zero hinv2_ne hc_b1_ne),
                      val₀.hmul hinv2_ne hc_b1_ne, hinv2_val, hc_b1_val, hγ_val]; linarith))
                  (by simpa using isIntegralBivar_C_X_pow val₀ 1))
                (by simpa using isIntegralBivar_X_pow val₀ 1))⟩
        simp only [show (1 : ℕ) ≠ 2 by omega, ↓reduceIte, mul_zero, zero_add, mul_one,
          show (1 : ℕ) ≠ 0 by omega, add_zero, zero_mul, pow_one]
      · by_cases hi0 : i = 0
        · subst hi0
          refine ⟨0, 1, C (C d0_c) * X, ?_, hN0_int⟩
          simp only [hi2, ↓reduceIte, mul_zero, zero_add, show (1 : ℕ) ≠ 0 by omega, zero_mul, pow_one]
        · exact ⟨0, 0, 0, by
            simp only [hi2, show (1 : ℕ) ≠ i from Ne.symm hi1, hi0, ↓reduceIte,
              mul_zero, add_zero, map_zero, zero_mul], fun _ _ h => by simp at h⟩
  · rw [hsub_exp, Polynomial.coeff_add, Polynomial.coeff_add, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow,
        Polynomial.coeff_C_mul, Polynomial.coeff_X, Polynomial.coeff_C]
    simp only [show (0 : ℕ) ≠ 2 by omega, show (1 : ℕ) ≠ 0 by omega, ↓reduceIte,
      mul_zero, zero_add, zero_mul, pow_one]
  · simp only [evalBivar, Polynomial.eval₂_mul, Polynomial.eval₂_C, Polynomial.eval₂_X,
      Polynomial.coe_eval₂RingHom, Algebra.algebraMap_self, RingHom.id_apply, mul_one]
    exact neg_ne_zero.mpr hsg12_ne
  · simp only [evalBivar, Polynomial.eval₂_mul, Polynomial.eval₂_C, Polynomial.eval₂_X,
      Polynomial.coe_eval₂RingHom, Algebra.algebraMap_self, RingHom.id_apply, mul_one]
    dsimp only [d0_c]; rw [val₀.hneg]
    have : val₀.v (sg12 * 1) = val₀.v 1 := hsg12_val 1 one_ne_zero
    rw [mul_one, val₀.hone] at this; exact this

lemma dcDerivComp_hasSheetMinVal {K₀ : Type*} [Field K₀]
    (val₀ : FieldAdditiveValuation K₀) (γ : K₀) (d : ℝ)
    (hd_lt1 : d < 1) (hγ_ne : γ ≠ 0) (hγ_val : val₀.v γ = d / 2)
    (h2_ne : (2 : K₀) ≠ 0) (h2_val : val₀.v (2 : K₀) = 0)
    (h3_ne : (3 : K₀) ≠ 0) (h3_val : val₀.v (3 : K₀) = 1)
    (h9_ne : (9 : K₀) ≠ 0) (h9_val : val₀.v (9 : K₀) = 2)
    (hdenom_C_int : IsIntegralBivar val₀ (C (dcDenom γ)))
    [Nontrivial (Localization.Away (dcDenom γ))]
    (sg : ℤ) (hsg : sg = 1 ∨ sg = -1) :
    HasSheetMinVal val₀ (dcDenom γ) (dcSheetH γ) 0 1
      (((dcPolyP γ).derivative.comp (dcPolyA γ sg)) %ₘ dcPolyP γ) d := by
  have hval_div : ∀ {x y : K₀}, x ≠ 0 → y ≠ 0 → val₀.v (x / y) = val₀.v x - val₀.v y := fun hx hy => by
    rw [div_eq_mul_inv, val₀.hmul hx (inv_ne_zero hy), val₀.v_inv hy]; ring
  have hα_ne : γ ^ 2 ≠ 0 := pow_ne_zero 2 hγ_ne
  have hα_val : val₀.v (γ ^ 2) = d := by rw [val₀.v_pow hγ_ne 2, hγ_val]; ring
  have hinv2_ne : (2 : K₀)⁻¹ ≠ 0 := inv_ne_zero h2_ne
  have hinv2_val : val₀.v (2 : K₀)⁻¹ = 0 := by rw [val₀.v_inv h2_ne, h2_val, neg_zero]
  have hc_b2_ne : (3 : K₀) / γ ≠ 0 := div_ne_zero h3_ne hγ_ne
  have hc_b2_val : val₀.v ((3 : K₀) / γ) = 1 - d / 2 := by rw [hval_div h3_ne hγ_ne, h3_val, hγ_val]
  have hc_b1_ne : -((9 : K₀) / (2 * γ ^ 3)) ≠ 0 :=
    neg_ne_zero.mpr (div_ne_zero h9_ne (mul_ne_zero h2_ne (pow_ne_zero 3 hγ_ne)))
  have hc_b1_val : val₀.v (-((9 : K₀) / (2 * γ ^ 3))) = 2 - 3 * d / 2 := by
    rw [val₀.hneg, hval_div h9_ne (mul_ne_zero h2_ne (pow_ne_zero 3 hγ_ne)),
        val₀.hmul h2_ne (pow_ne_zero 3 hγ_ne), val₀.v_pow hγ_ne 3, h9_val, h2_val, hγ_val]; ring
  have hsg_val : ∀ x : K₀, x ≠ 0 → val₀.v ((sg : K₀) * x) = val₀.v x := fun x _ => by
    rcases hsg with rfl | rfl
    · simp
    · rw [Int.cast_neg, Int.cast_one, neg_one_mul, val₀.hneg]
  let N2 : (K₀[X])[X] := C (C (-(3 * (2 : K₀)⁻¹ / γ ^ 2)) * dcDenom γ) +
    C (C (-(3 * (2 : K₀)⁻¹ * (sg : K₀) * (-((9 : K₀) / (2 * γ ^ 3))) / γ ^ 2)) * X) * X
  let N1 : (K₀[X])[X] := C (C (-(3 * (2 : K₀)⁻¹ * (sg : K₀) / γ))) * X
  let N0 : (K₀[X])[X] := C (C (2 : K₀) * dcDenom γ) +
    C (C (-(3 * (2 : K₀)⁻¹ * (sg : K₀) * ((3 : K₀) / γ) / γ ^ 2)) * X) * X
  have hN2_int : IsIntegralBivar val₀ N2 := by
    dsimp only [N2]
    refine isIntegralBivar_add val₀ ?_ ?_
    · rw [Polynomial.C_mul]
      exact isIntegralBivar_mul val₀ (isIntegralBivar_C_C val₀ (fun _ => by
        rw [val₀.hneg, hval_div (mul_ne_zero h3_ne hinv2_ne) hα_ne, val₀.hmul h3_ne hinv2_ne,
            h3_val, hinv2_val, hα_val]; linarith)) hdenom_C_int
    · rw [Polynomial.C_mul]
      exact isIntegralBivar_mul val₀
        (isIntegralBivar_mul val₀ (isIntegralBivar_C_C val₀ (fun _ => by
          have hsg1 : (sg : K₀) * (-((9 : K₀) / (2 * γ ^ 3))) ≠ 0 := by
            rcases hsg with rfl | rfl <;> simp [hc_b1_ne, h9_ne, h2_ne, hγ_ne]
          have hnum : 3 * (2 : K₀)⁻¹ * (sg : K₀) * (-((9 : K₀) / (2 * γ ^ 3))) ≠ 0 := by
            rw [mul_assoc (3 * (2 : K₀)⁻¹)]; exact mul_ne_zero (mul_ne_zero h3_ne hinv2_ne) hsg1
          rw [val₀.hneg, hval_div hnum hα_ne, mul_assoc (3 * (2 : K₀)⁻¹),
              val₀.hmul (mul_ne_zero h3_ne hinv2_ne) hsg1, val₀.hmul h3_ne hinv2_ne,
              h3_val, hinv2_val, hsg_val _ hc_b1_ne, hc_b1_val, hα_val]; linarith))
          (by simpa using isIntegralBivar_C_X_pow val₀ 1))
        (by simpa using isIntegralBivar_X_pow val₀ 1)
  have hN1_int : IsIntegralBivar val₀ N1 := by
    dsimp only [N1]
    exact isIntegralBivar_mul val₀ (isIntegralBivar_C_C val₀ (fun _ => by
      have hnum : 3 * (2 : K₀)⁻¹ * (sg : K₀) ≠ 0 := by
        rcases hsg with rfl | rfl <;> simp [mul_ne_zero h3_ne hinv2_ne]
      rw [val₀.hneg, hval_div hnum hγ_ne, mul_comm (3 * (2 : K₀)⁻¹), hsg_val _ (mul_ne_zero h3_ne hinv2_ne),
          val₀.hmul h3_ne hinv2_ne, h3_val, hinv2_val, hγ_val]; linarith))
      (by simpa using isIntegralBivar_X_pow val₀ 1)
  have hN0_int : IsIntegralBivar val₀ N0 := by
    dsimp only [N0]
    refine isIntegralBivar_add val₀ ?_ ?_
    · rw [Polynomial.C_mul]
      exact isIntegralBivar_mul val₀ (isIntegralBivar_C_C val₀ (fun _ => by rw [h2_val])) hdenom_C_int
    · rw [Polynomial.C_mul]
      exact isIntegralBivar_mul val₀
        (isIntegralBivar_mul val₀ (isIntegralBivar_C_C val₀ (fun _ => by
          have hsg2 : (sg : K₀) * ((3 : K₀) / γ) ≠ 0 := by
            rcases hsg with rfl | rfl <;> simp [hc_b2_ne]
          have hnum : 3 * (2 : K₀)⁻¹ * (sg : K₀) * ((3 : K₀) / γ) ≠ 0 := by
            rw [mul_assoc (3 * (2 : K₀)⁻¹)]; exact mul_ne_zero (mul_ne_zero h3_ne hinv2_ne) hsg2
          rw [val₀.hneg, hval_div hnum hα_ne, mul_assoc (3 * (2 : K₀)⁻¹),
              val₀.hmul (mul_ne_zero h3_ne hinv2_ne) hsg2, val₀.hmul h3_ne hinv2_ne,
              h3_val, hinv2_val, hsg_val _ hc_b2_ne, hc_b2_val, hα_val]; linarith))
          (by simpa using isIntegralBivar_C_X_pow val₀ 1))
        (by simpa using isIntegralBivar_X_pow val₀ 1)
  have hcoeff_q : ∀ i, ∃ q_H, (((dcPolyP γ).derivative.comp (dcPolyA γ sg)) %ₘ dcPolyP γ).coeff i =
      q_H * bivarToSheet (dcDenom γ) (dcSheetH γ) + (dcDerivCompRep γ sg).coeff i := fun i => by
    have h0 : dcQuotMk γ ((((dcPolyP γ).derivative.comp (dcPolyA γ sg)) %ₘ dcPolyP γ - dcDerivCompRep γ sg).coeff i) = 0 := by
      have h1 := congrArg (fun p => p.coeff i) (dcDerivComp_sub_rep_modPH γ hγ_ne h2_ne sg hsg)
      simpa [Polynomial.coeff_map] using h1
    obtain ⟨q_H, hq⟩ := dcQuotMk_ker γ h0
    rw [Polynomial.coeff_sub] at hq
    exact ⟨q_H, eq_add_of_sub_eq hq⟩
  refine ⟨γ ^ 2, hα_ne, hα_val, fun i => ?_, 0, ?_⟩
  · obtain ⟨q_H, hq⟩ := hcoeff_q i
    rw [hq]
    dsimp only [dcDerivCompRep]
    rw [Polynomial.coeff_add, Polynomial.coeff_add, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow,
        Polynomial.coeff_C_mul, Polynomial.coeff_X, Polynomial.coeff_C]
    by_cases hi2 : i = 2
    · subst hi2
      refine ⟨q_H, 1, N2, ?_, hN2_int⟩
      simp only [↓reduceIte, mul_one, show (1 : ℕ) ≠ 2 by omega, show (2 : ℕ) ≠ 0 by omega,
        mul_zero, add_zero, pow_one]; rfl
    · by_cases hi1 : i = 1
      · subst hi1
        refine ⟨q_H, 1, N1, ?_, hN1_int⟩
        simp only [show (1 : ℕ) ≠ 2 by omega, ↓reduceIte, mul_zero, zero_add, mul_one,
          show (1 : ℕ) ≠ 0 by omega, add_zero, pow_one]; rfl
      · by_cases hi0 : i = 0
        · subst hi0
          refine ⟨q_H, 1, N0, ?_, hN0_int⟩
          simp only [hi2, ↓reduceIte, mul_zero, zero_add, show (1 : ℕ) ≠ 0 by omega, pow_one]; rfl
        · exact ⟨q_H, 0, 0, by
            simp only [hi2, show (1 : ℕ) ≠ i from Ne.symm hi1, hi0, ↓reduceIte,
              mul_zero, add_zero, map_zero, zero_mul], fun _ _ h => by simp at h⟩
  · obtain ⟨q_H, hq⟩ := hcoeff_q 0
    refine ⟨q_H, 1, N0, ?_, hN0_int, ?_, ?_⟩
    · rw [hq]; dsimp only [dcDerivCompRep]
      rw [Polynomial.coeff_add, Polynomial.coeff_add, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow,
          Polynomial.coeff_C_mul, Polynomial.coeff_X, Polynomial.coeff_C]
      simp only [show (0 : ℕ) ≠ 2 by omega, show (1 : ℕ) ≠ 0 by omega, ↓reduceIte,
        mul_zero, zero_add, pow_one]; rfl
    · have hev0 : evalBivar N0 (0 : K₀) (1 : K₀) = 2 := by dsimp only [N0, dcDenom]; simp [evalBivar]
      rw [hev0]; exact h2_ne
    · have hev0 : evalBivar N0 (0 : K₀) (1 : K₀) = 2 := by dsimp only [N0, dcDenom]; simp [evalBivar]
      rw [hev0]; exact h2_val

lemma dcPolyA_isIntegral {K₀ : Type*} [Field K₀] (val₀ : FieldAdditiveValuation K₀)
    {γ : K₀} {d : ℝ} (hd_pos : 0 < d) (hd_lt1 : d < 1)
    (hγ_ne : γ ≠ 0) (hγ_val : val₀.v γ = d / 2)
    (h2_ne : (2 : K₀) ≠ 0) (h2_val : val₀.v (2 : K₀) = 0)
    (h3_ne : (3 : K₀) ≠ 0) (h3_val : val₀.v (3 : K₀) = 1)
    (hdenom_C_int : IsIntegralBivar val₀ (C (dcDenom γ)))
    (sg : ℤ) (hsg : sg = 1 ∨ sg = -1) :
    IsIntegralSheetPoly val₀ (dcDenom γ) (dcPolyA γ sg) := fun i => by
  have hval_div : ∀ {x y : K₀}, x ≠ 0 → y ≠ 0 → val₀.v (x / y) = val₀.v x - val₀.v y := fun hx hy => by
    rw [div_eq_mul_inv, val₀.hmul hx (inv_ne_zero hy), val₀.v_inv hy]; ring
  have hinv2_ne : (2 : K₀)⁻¹ ≠ 0 := inv_ne_zero h2_ne
  have hinv2_val : val₀.v (2 : K₀)⁻¹ = 0 := by rw [val₀.v_inv h2_ne, h2_val, neg_zero]
  have h9_ne : (9 : K₀) ≠ 0 := by
    have : (9 : K₀) = 3 * 3 := by norm_num
    rw [this]; exact mul_ne_zero h3_ne h3_ne
  have h9_val : val₀.v (9 : K₀) = 2 := by
    have : (9 : K₀) = 3 * 3 := by norm_num
    rw [this, val₀.hmul h3_ne h3_ne, h3_val]; norm_num
  have hsg_ne : (sg : K₀) ≠ 0 := by rcases hsg with rfl | rfl <;> simp
  have hsg_val : ∀ x : K₀, x ≠ 0 → val₀.v ((sg : K₀) * x) = val₀.v x := fun x _ => by
    rcases hsg with rfl | rfl
    · simp
    · rw [Int.cast_neg, Int.cast_one, neg_one_mul, val₀.hneg]
  have hc_b2_ne : (3 : K₀) / γ ≠ 0 := div_ne_zero h3_ne hγ_ne
  have hc_b2_val : val₀.v ((3 : K₀) / γ) = 1 - d / 2 := by
    rw [hval_div h3_ne hγ_ne, h3_val, hγ_val]
  have hc_b1_ne : -((9 : K₀) / (2 * γ ^ 3)) ≠ 0 :=
    neg_ne_zero.mpr (div_ne_zero h9_ne (mul_ne_zero h2_ne (pow_ne_zero 3 hγ_ne)))
  have hc_b1_val : val₀.v (-((9 : K₀) / (2 * γ ^ 3))) = 2 - 3 * d / 2 := by
    rw [val₀.hneg, hval_div h9_ne (mul_ne_zero h2_ne (pow_ne_zero 3 hγ_ne)),
        val₀.hmul h2_ne (pow_ne_zero 3 hγ_ne), val₀.v_pow hγ_ne 3, h9_val, h2_val, hγ_val]; ring
  have hc_b0_ne : -(2 * γ) ≠ 0 := neg_ne_zero.mpr (mul_ne_zero h2_ne hγ_ne)
  have hc_b0_val : val₀.v (-(2 * γ)) = d / 2 := by
    rw [val₀.hneg, val₀.hmul h2_ne hγ_ne, h2_val, hγ_val, zero_add]
  have hA_coeff : dcPolyA γ sg =
      C (scalarToSheet (dcDenom γ) ((2 : K₀)⁻¹ * (sg : K₀) * ((3 : K₀) / γ)) * bivarToSheet (dcDenom γ) X * sheetInvDenom (dcDenom γ)) * X ^ 2 +
      C (scalarToSheet (dcDenom γ) (-(2 : K₀)⁻¹) +
        scalarToSheet (dcDenom γ) ((2 : K₀)⁻¹ * (sg : K₀) * (-((9 : K₀) / (2 * γ ^ 3)))) *
          bivarToSheet (dcDenom γ) (C X) * bivarToSheet (dcDenom γ) X * sheetInvDenom (dcDenom γ)) * X +
      C (scalarToSheet (dcDenom γ) ((2 : K₀)⁻¹ * (sg : K₀) * (-(2 * γ))) * bivarToSheet (dcDenom γ) X * sheetInvDenom (dcDenom γ)) := by
    dsimp only [dcPolyA, dcBeta, dcBetaRaw]
    rcases hsg with rfl | rfl <;>
      (simp only [Int.cast_one, Int.cast_neg, Polynomial.C_add, map_one, map_neg, map_mul,
        one_mul, mul_one]; ring)
  rw [hA_coeff, Polynomial.coeff_add, Polynomial.coeff_add, Polynomial.coeff_C_mul,
      Polynomial.coeff_X_pow, Polynomial.coeff_C_mul, Polynomial.coeff_X, Polynomial.coeff_C]
  by_cases hi2 : i = 2
  · subst hi2
    refine ⟨1, C (C ((2 : K₀)⁻¹ * (sg : K₀) * ((3 : K₀) / γ))) * X, ?_,
      isIntegralBivar_mul val₀ (isIntegralBivar_C_C val₀ (fun _ => by
        have h1 : (sg : K₀) * ((3 : K₀) / γ) ≠ 0 := mul_ne_zero hsg_ne hc_b2_ne
        rw [mul_assoc, val₀.hmul hinv2_ne h1, hinv2_val, zero_add, hsg_val _ hc_b2_ne, hc_b2_val]; linarith))
        (by simpa using isIntegralBivar_X_pow val₀ 1)⟩
    simp [scalarToSheet, map_mul, mul_assoc]
  · by_cases hi1 : i = 1
    · subst hi1
      refine ⟨1, C (C (-(2 : K₀)⁻¹) * dcDenom γ) + C (C ((2 : K₀)⁻¹ * (sg : K₀) * (-((9 : K₀) / (2 * γ ^ 3)))) * X) * X, ?_,
        isIntegralBivar_add val₀
          (by rw [Polynomial.C_mul]; exact isIntegralBivar_mul val₀ (isIntegralBivar_C_C val₀ (fun _ => by rw [val₀.hneg, hinv2_val])) hdenom_C_int)
          (by
            rw [Polynomial.C_mul]
            exact isIntegralBivar_mul val₀
              (isIntegralBivar_mul val₀ (isIntegralBivar_C_C val₀ (fun _ => by
                have h1 : (sg : K₀) * (-((9 : K₀) / (2 * γ ^ 3))) ≠ 0 := mul_ne_zero hsg_ne hc_b1_ne
                rw [mul_assoc, val₀.hmul hinv2_ne h1, hinv2_val, zero_add, hsg_val _ hc_b1_ne, hc_b1_val]; linarith))
                (by simpa using isIntegralBivar_C_X_pow val₀ 1))
              (by simpa using isIntegralBivar_X_pow val₀ 1))⟩
      simp only [show (1 : ℕ) ≠ 2 by omega, ↓reduceIte, mul_zero, zero_add, mul_one, pow_one]
      have hstep : bivarToSheet (dcDenom γ)
          (C (C (-(2 : K₀)⁻¹) * dcDenom γ) + C (C ((2 : K₀)⁻¹ * (sg : K₀) * (-((9 : K₀) / (2 * γ ^ 3)))) * X) * X) *
          sheetInvDenom (dcDenom γ) =
          scalarToSheet (dcDenom γ) (-(2 : K₀)⁻¹) +
          scalarToSheet (dcDenom γ) ((2 : K₀)⁻¹ * (sg : K₀) * (-((9 : K₀) / (2 * γ ^ 3)))) *
            bivarToSheet (dcDenom γ) (C X) * bivarToSheet (dcDenom γ) X * sheetInvDenom (dcDenom γ) := by
        rw [map_add, Polynomial.C_mul, Polynomial.C_mul, map_mul, map_mul, map_mul, add_mul,
            mul_assoc (bivarToSheet (dcDenom γ) (C (C (-(2 : K₀)⁻¹)))),
            bivarToSheet_C_denom_mul_invDenom (dcDenom γ), mul_one]
        rfl
      rw [hstep]
      simp only [show (1 : ℕ) ≠ 0 by omega, ↓reduceIte, add_zero]
    · by_cases hi0 : i = 0
      · subst hi0
        refine ⟨1, C (C ((2 : K₀)⁻¹ * (sg : K₀) * (-(2 * γ)))) * X, ?_,
          isIntegralBivar_mul val₀ (isIntegralBivar_C_C val₀ (fun _ => by
            have h1 : (sg : K₀) * (-(2 * γ)) ≠ 0 := mul_ne_zero hsg_ne hc_b0_ne
            rw [mul_assoc, val₀.hmul hinv2_ne h1, hinv2_val, zero_add, hsg_val _ hc_b0_ne, hc_b0_val]; linarith))
            (by simpa using isIntegralBivar_X_pow val₀ 1)⟩
        simp [scalarToSheet, map_mul, mul_assoc]
      · exact ⟨0, 0, by simp [hi2, hi1, hi0, eq_comm], fun _ _ h => by simp at h⟩

section DepressedCubicWitness

/-- **Characteristic-Zero Depressed Cyclic-Cubic Étale-Sheet Family (`p = 3, n = 2, D = m / (k₀ + 1) ∈ (0, 1)`):**
For EVERY `k₀ : ℕ` and `1 ≤ m ≤ k₀`, constructs `GaussFieldRationalSpecInput 2 3 (m / (k₀ + 1))`
over `K₀ = Padic3RamField k₀` (base ramification index `2 * (k₀ + 1)`) with `γ = π_{k₀}^m`,
`α = γ^2` (`v₀(α) = m / (k₀ + 1)`), `denomPoly = 1 - (27/4) γ^{-6} T^2` (`gaussNorm = 1`),
quadratic étale sheet `H(T, V) = V^2 - denomPoly(T)`, `P_sheet(Y) = Y^3 - α Y - T`, and exact
integral quadratic Galois polynomials `dcPolyA γ (±1)`. -/
noncomputable def witness_gauss_rational_depressed_cubic [Fact (Nat.Prime 3)]
    (k₀ m : ℕ) (hm1 : 1 ≤ m) (hmk : m ≤ k₀) :
    GaussFieldRationalSpecInput 2 3 ((m : ℝ) / ((k₀ + 1 : ℕ) : ℝ)) :=
  letI := (inferInstance : Field (Padic3RamField k₀))
  let K₀ := Padic3RamField k₀
  let val₀ := padic3RamFieldValuation k₀
  let d : ℝ := (m : ℝ) / ((k₀ + 1 : ℕ) : ℝ)
  have hd_pos : 0 < d := div_pos (Nat.cast_pos.mpr (by omega)) (Nat.cast_pos.mpr (by omega))
  have hd_lt1 : d < 1 := by
    dsimp only [d]; rw [div_lt_one (Nat.cast_pos.mpr (by omega))]; exact_mod_cast (show m < k₀ + 1 by omega)
  let π₀ : K₀ := (padic3RamPB k₀).gen
  have hπ₀_ne : π₀ ≠ 0 := (padic3RamFieldValuation_gen k₀).1
  have hπ₀_val : val₀.v π₀ = 1 / ((2 * (k₀ + 1) : ℕ) : ℝ) := (padic3RamFieldValuation_gen k₀).2
  let γ : K₀ := π₀ ^ m
  have hγ_ne : γ ≠ 0 := pow_ne_zero m hπ₀_ne
  have hγ_val : val₀.v γ = d / 2 := by
    dsimp only [γ, d]; rw [val₀.v_pow hπ₀_ne m, hπ₀_val]
    have hne : ((k₀ + 1 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    push_cast; field_simp [hne]
  have hα_ne : γ ^ 2 ≠ 0 := pow_ne_zero 2 hγ_ne
  have hα_val : val₀.v (γ ^ 2) = d := by rw [val₀.v_pow hγ_ne 2, hγ_val]; ring
  have h2_ne : (2 : K₀) ≠ 0 := padic3Ram_two_ne k₀
  have h2_val : val₀.v (2 : K₀) = 0 := padic3RamFieldValuation_two k₀
  have h3_ne : (3 : K₀) ≠ 0 := padic3Ram_three_ne k₀
  have h3_val : val₀.v (3 : K₀) = 1 := padic3RamFieldValuation_three k₀
  have h4_ne : (4 : K₀) ≠ 0 := by
    have : (4 : K₀) = 2 * 2 := by norm_num
    rw [this]; exact mul_ne_zero h2_ne h2_ne
  have h4_val : val₀.v (4 : K₀) = 0 := by
    have : (4 : K₀) = 2 * 2 := by norm_num
    rw [this, val₀.hmul h2_ne h2_ne, h2_val, add_zero]
  have h9_ne : (9 : K₀) ≠ 0 := by
    have : (9 : K₀) = 3 * 3 := by norm_num
    rw [this]; exact mul_ne_zero h3_ne h3_ne
  have h9_val : val₀.v (9 : K₀) = 2 := by
    have : (9 : K₀) = 3 * 3 := by norm_num
    rw [this, val₀.hmul h3_ne h3_ne, h3_val]; norm_num
  have h27_ne : (27 : K₀) ≠ 0 := by
    have : (27 : K₀) = 3 * 9 := by norm_num
    rw [this]; exact mul_ne_zero h3_ne h9_ne
  have h27_val : val₀.v (27 : K₀) = 3 := by
    have : (27 : K₀) = 3 * 9 := by norm_num
    rw [this, val₀.hmul h3_ne h9_ne, h3_val, h9_val]; norm_num
  have hval_div : ∀ {x y : K₀}, x ≠ 0 → y ≠ 0 → val₀.v (x / y) = val₀.v x - val₀.v y := fun hx hy => by
    rw [div_eq_mul_inv, val₀.hmul hx (inv_ne_zero hy), val₀.v_inv hy]; ring
  have hinv2_ne : (2 : K₀)⁻¹ ≠ 0 := inv_ne_zero h2_ne
  have hinv2_val : val₀.v (2 : K₀)⁻¹ = 0 := by rw [val₀.v_inv h2_ne, h2_val, neg_zero]
  have hc_den_val : val₀.v (-((27 : K₀) / (4 * γ ^ 6))) = 3 - 3 * d := by
    rw [val₀.hneg, hval_div h27_ne (mul_ne_zero h4_ne (pow_ne_zero 6 hγ_ne)),
        val₀.hmul h4_ne (pow_ne_zero 6 hγ_ne), val₀.v_pow hγ_ne 6, h27_val, h4_val, hγ_val]; ring
  have hc_b2_ne : (3 : K₀) / γ ≠ 0 := div_ne_zero h3_ne hγ_ne
  have hc_b2_val : val₀.v ((3 : K₀) / γ) = 1 - d / 2 := by rw [hval_div h3_ne hγ_ne, h3_val, hγ_val]
  have hc_b1_ne : -((9 : K₀) / (2 * γ ^ 3)) ≠ 0 :=
    neg_ne_zero.mpr (div_ne_zero h9_ne (mul_ne_zero h2_ne (pow_ne_zero 3 hγ_ne)))
  have hc_b1_val : val₀.v (-((9 : K₀) / (2 * γ ^ 3))) = 2 - 3 * d / 2 := by
    rw [val₀.hneg, hval_div h9_ne (mul_ne_zero h2_ne (pow_ne_zero 3 hγ_ne)),
        val₀.hmul h2_ne (pow_ne_zero 3 hγ_ne), val₀.v_pow hγ_ne 3, h9_val, h2_val, hγ_val]; ring
  have hc_b0_ne : -(2 * γ) ≠ 0 := neg_ne_zero.mpr (mul_ne_zero h2_ne hγ_ne)
  have hc_b0_val : val₀.v (-(2 * γ)) = d / 2 := by
    rw [val₀.hneg, val₀.hmul h2_ne hγ_ne, h2_val, hγ_val, zero_add]
  have hdenom_eval0 : Polynomial.eval (0 : K₀) (dcDenom γ) = 1 := by dsimp only [dcDenom]; simp
  have hdenom_eval0_ne : Polynomial.eval (0 : K₀) (dcDenom γ) ≠ 0 := by rw [hdenom_eval0]; exact one_ne_zero
  have hdenom_eval2_ne : Polynomial.eval₂ (algebraMap K₀ K₀) (0 : K₀) (dcDenom γ) ≠ 0 := by
    rw [Algebra.algebraMap_self, Polynomial.eval₂_id]; exact hdenom_eval0_ne
  letI : Nontrivial (Localization.Away (dcDenom γ)) :=
    nontrivial_localization_away_of_eval_ne (dcDenom γ) 0 hdenom_eval0_ne
  have hdenom_C_int : IsIntegralBivar val₀ (C (dcDenom γ)) := by
    have h1 : C (dcDenom γ) = (1 : (K₀[X])[X]) + C (C (-((27 : K₀) / (4 * γ ^ 6)))) * C (X ^ 2 : K₀[X]) := by
      dsimp only [dcDenom]
      rw [map_add, map_one, map_mul, Polynomial.C_pow]
    rw [h1]
    exact isIntegralBivar_add val₀ (isIntegralBivar_one val₀)
      (isIntegralBivar_mul val₀ (isIntegralBivar_C_C val₀ (fun _ => by linarith [hc_den_val]))
        (isIntegralBivar_C_X_pow val₀ 2))
  have hH_int_pf : IsIntegralBivar val₀ (dcSheetH γ) :=
    isIntegralBivar_sub val₀ (isIntegralBivar_X_pow val₀ 2) hdenom_C_int
  let A_s : u2F3WildSubgroup → (SheetLocRing K₀ (dcDenom γ))[X] := fun g =>
    if (g.1.val 0 1).val = 0 then X
    else if (g.1.val 0 1).val = 1 then dcPolyA γ 1
    else dcPolyA γ (-1)
  have hzero_modH_gt : ∀ F : (SheetLocRing K₀ (dcDenom γ))[X], F.map (dcQuotMk γ) = 0 →
      HasSheetPolyValGt val₀ (dcDenom γ) (dcSheetH γ) F 9 := fun F hF i => by
    have hci : dcQuotMk γ (F.coeff i) = 0 := by
      have h1 := congrArg (fun p => p.coeff i) hF
      simpa [Polynomial.coeff_map] using h1
    obtain ⟨q_H, hq⟩ := dcQuotMk_ker γ hci
    exact ⟨q_H, 0, 0, by simp [hq], fun _ _ h => by simp at h⟩
  have hP_sheet_int_pf : IsIntegralSheetPoly val₀ (dcDenom γ) (dcPolyP γ) := fun i => by
    dsimp only [dcPolyP]
    rw [Polynomial.coeff_sub, Polynomial.coeff_sub, Polynomial.coeff_X_pow,
        Polynomial.coeff_C_mul, Polynomial.coeff_X, Polynomial.coeff_C]
    by_cases hi3 : i = 3
    · subst hi3; exact ⟨0, 1, by simp, isIntegralBivar_one val₀⟩
    · by_cases hi1 : i = 1
      · subst hi1
        refine ⟨0, C (C (-(γ ^ 2))), ?_, isIntegralBivar_C_C val₀ (fun _ => by rw [val₀.hneg, hα_val]; linarith)⟩
        simp [scalarToSheet, map_neg]
      · by_cases hi0 : i = 0
        · subst hi0
          refine ⟨0, -(C X : (K₀[X])[X]), ?_, isIntegralBivar_neg val₀ (by simpa using isIntegralBivar_C_X_pow val₀ 1)⟩
          simp [map_neg]
        · exact ⟨0, 0, by simp [hi3, hi1, hi0, eq_comm], fun _ _ h => by simp at h⟩
  have hA_sg_int : ∀ sg : ℤ, (sg = 1 ∨ sg = -1) → IsIntegralSheetPoly val₀ (dcDenom γ) (dcPolyA γ sg) :=
    fun sg hsg => dcPolyA_isIntegral val₀ hd_pos hd_lt1 hγ_ne hγ_val h2_ne h2_val h3_ne h3_val hdenom_C_int sg hsg
  have hP_deriv_eq : (dcPolyP γ).derivative = C (scalarToSheet (dcDenom γ) 3) * X ^ 2 - C (scalarToSheet (dcDenom γ) (γ ^ 2)) := by
    dsimp only [dcPolyP]
    rw [Polynomial.derivative_sub, Polynomial.derivative_sub, Polynomial.derivative_X_pow,
        Polynomial.derivative_C_mul_X, Polynomial.derivative_C, sub_zero]
    simp [map_ofNat]
  have hP_deriv_min_pf : HasSheetMinVal val₀ (dcDenom γ) (dcSheetH γ) 0 1 (dcPolyP γ).derivative d := by
    refine ⟨γ ^ 2, hα_ne, hα_val, fun i => ?_, 0, 0, 0, -1, ?_, isIntegralBivar_neg val₀ (isIntegralBivar_one val₀),
      by simp [evalBivar], by simp [evalBivar, val₀.hneg, val₀.hone]⟩
    · rw [hP_deriv_eq, Polynomial.coeff_sub, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow, Polynomial.coeff_C]
      by_cases hi2 : i = 2
      · subst hi2
        refine ⟨0, 0, C (C ((3 : K₀) / γ ^ 2)), ?_,
          isIntegralBivar_C_C val₀ (fun _ => by rw [hval_div h3_ne hα_ne, h3_val, hα_val]; linarith)⟩
        simp only [↓reduceIte, mul_one, zero_mul, zero_add, pow_zero, show (2 : ℕ) ≠ 0 by omega, sub_zero]
        change scalarToSheet (dcDenom γ) 3 = scalarToSheet (dcDenom γ) (γ ^ 2) * scalarToSheet (dcDenom γ) ((3 : K₀) / γ ^ 2)
        rw [← map_mul, mul_div_cancel₀ _ hα_ne]
      · by_cases hi0 : i = 0
        · subst hi0
          refine ⟨0, 0, -1, ?_, isIntegralBivar_neg val₀ (isIntegralBivar_one val₀)⟩
          simp only [hi2, ↓reduceIte, mul_zero, zero_sub, zero_mul, zero_add, map_neg, map_one, pow_zero, mul_one]
          ring
        · exact ⟨0, 0, 0, by simp [hi2, hi0], fun _ _ h => by simp at h⟩
    · rw [hP_deriv_eq, Polynomial.coeff_sub, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow, Polynomial.coeff_C]
      simp only [show (0 : ℕ) ≠ 2 by omega, ↓reduceIte, mul_zero, zero_sub, zero_mul, zero_add,
        map_neg, map_one, pow_zero, mul_one]
      ring
  have hderiv_comp_sg : ∀ sg : ℤ, (sg = 1 ∨ sg = -1) →
      HasSheetMinVal val₀ (dcDenom γ) (dcSheetH γ) 0 1 (((dcPolyP γ).derivative.comp (dcPolyA γ sg)) %ₘ dcPolyP γ) d :=
    dcDerivComp_hasSheetMinVal val₀ γ d hd_lt1 hγ_ne hγ_val h2_ne h2_val h3_ne h3_val h9_ne h9_val hdenom_C_int
  have hP_deriv_comp_min_pf : ∀ g, HasSheetMinVal val₀ (dcDenom γ) (dcSheetH γ) 0 1 (((dcPolyP γ).derivative.comp (A_s g)) %ₘ dcPolyP γ) d := fun g => by
    dsimp only [A_s]
    split_ifs
    · rw [Polynomial.comp_X, (Polynomial.modByMonic_eq_self_iff (dcPolyP_monic γ)).mpr (by
        rw [hP_deriv_eq, Polynomial.degree_eq_natDegree (dcPolyP_monic γ).ne_zero, dcPolyP_natDegree γ]
        refine lt_of_le_of_lt (Polynomial.degree_sub_le _ _) (max_lt ?_ ?_)
        · calc _ ≤ (C (scalarToSheet (dcDenom γ) 3)).degree + (X ^ 2).degree := Polynomial.degree_mul_le _ _
            _ ≤ 0 + 2 := add_le_add Polynomial.degree_C_le (le_of_eq (Polynomial.degree_X_pow 2))
            _ < (3 : WithBot ℕ) := by decide
        · calc (C (scalarToSheet (dcDenom γ) (γ ^ 2))).degree ≤ 0 := Polynomial.degree_C_le
            _ < (3 : WithBot ℕ) := by decide)]
      exact hP_deriv_min_pf
    · exact hderiv_comp_sg 1 (Or.inl rfl)
    · exact hderiv_comp_sg (-1) (Or.inr rfl)
  have hdiff_β : ∀ sg : ℤ, (sg = 1 ∨ sg = -1) →
      HasSheetMinVal val₀ (dcDenom γ) (dcSheetH γ) 0 1 (C (sg : SheetLocRing K₀ (dcDenom γ)) * dcBeta γ) (d / 2) :=
    dcBeta_hasSheetMinVal val₀ γ d hd_lt1 hγ_ne hγ_val h2_ne h2_val h3_ne h3_val h9_ne h9_val
  have hdiff_X : ∀ sg₁ sg₂ : ℤ, (sg₁ = 1 ∨ sg₁ = -1) → (sg₂ = 1 ∨ sg₂ = -1) →
      HasSheetMinVal val₀ (dcDenom γ) (dcSheetH γ) 0 1
        (C (sg₁ : SheetLocRing K₀ (dcDenom γ)) * (dcPolyA γ sg₂ - X)) (d / 2) :=
    dcPolyA_sub_X_hasSheetMinVal val₀ γ d hd_lt1 hγ_ne hγ_val h2_ne h2_val h3_ne h3_val h9_ne h9_val hdenom_C_int
  have hA_diff_min_pf : ∀ g h, g ≠ h → ∃ b_sep : ℝ, b_sep ≤ d ∧
      HasSheetMinVal val₀ (dcDenom γ) (dcSheetH γ) 0 1 (A_s g - A_s h) b_sep := fun g h hgh => by
    have hne01 : (g.1.val 0 1).val ≠ (h.1.val 0 1).val := fun heq =>
      hgh (u2F3WildSubgroup_ext_01 (ZMod.val_injective 3 heq))
    have hg_lt : (g.1.val 0 1).val < 3 := (g.1.val 0 1).val_lt
    have hh_lt : (h.1.val 0 1).val < 3 := (h.1.val 0 1).val_lt
    refine ⟨d / 2, by linarith, ?_⟩
    dsimp only [A_s]
    have hcases : ((g.1.val 0 1).val = 0 ∨ (g.1.val 0 1).val = 1 ∨ (g.1.val 0 1).val = 2) ∧
        ((h.1.val 0 1).val = 0 ∨ (h.1.val 0 1).val = 1 ∨ (h.1.val 0 1).val = 2) := ⟨by omega, by omega⟩
    rcases hcases with ⟨hg0 | hg1 | hg2, hh0 | hh1 | hh2⟩
    · exact (hne01 (hg0.trans hh0.symm)).elim
    · rw [hg0, hh1]; simp only [↓reduceIte, show (1 : ℕ) ≠ 0 by omega]
      have heq : X - dcPolyA γ 1 = C ((-1 : ℤ) : SheetLocRing K₀ (dcDenom γ)) * (dcPolyA γ 1 - X) := by simp; ring
      rw [heq]; exact hdiff_X (-1) 1 (Or.inr rfl) (Or.inl rfl)
    · rw [hg0, hh2]; simp only [↓reduceIte, show (2 : ℕ) ≠ 0 by omega, show (2 : ℕ) ≠ 1 by omega]
      have heq : X - dcPolyA γ (-1) = C ((-1 : ℤ) : SheetLocRing K₀ (dcDenom γ)) * (dcPolyA γ (-1) - X) := by simp; ring
      rw [heq]; exact hdiff_X (-1) (-1) (Or.inr rfl) (Or.inr rfl)
    · rw [hg1, hh0]; simp only [↓reduceIte, show (1 : ℕ) ≠ 0 by omega]
      have heq : dcPolyA γ 1 - X = C ((1 : ℤ) : SheetLocRing K₀ (dcDenom γ)) * (dcPolyA γ 1 - X) := by simp
      rw [heq]; exact hdiff_X 1 1 (Or.inl rfl) (Or.inl rfl)
    · exact (hne01 (hg1.trans hh1.symm)).elim
    · rw [hg1, hh2]; simp only [↓reduceIte, show (1 : ℕ) ≠ 0 by omega, show (2 : ℕ) ≠ 0 by omega,
        show (2 : ℕ) ≠ 1 by omega]
      rw [dcPolyA_one_sub_neg_one γ h2_ne]; exact hdiff_β 1 (Or.inl rfl)
    · rw [hg2, hh0]; simp only [↓reduceIte, show (2 : ℕ) ≠ 0 by omega, show (2 : ℕ) ≠ 1 by omega]
      have heq : dcPolyA γ (-1) - X = C ((1 : ℤ) : SheetLocRing K₀ (dcDenom γ)) * (dcPolyA γ (-1) - X) := by simp
      rw [heq]; exact hdiff_X 1 (-1) (Or.inl rfl) (Or.inr rfl)
    · rw [hg2, hh1]; simp only [↓reduceIte, show (1 : ℕ) ≠ 0 by omega, show (2 : ℕ) ≠ 0 by omega,
        show (2 : ℕ) ≠ 1 by omega]
      rw [dcPolyA_neg_one_sub_one γ h2_ne]; exact hdiff_β (-1) (Or.inr rfl)
    · exact (hne01 (hg2.trans hh2.symm)).elim
  have hP_shift0_int_pf : IsIntegralBivar val₀ (-(C X : (K₀[X])[X])) :=
    isIntegralBivar_neg val₀ (by simpa using isIntegralBivar_C_X_pow val₀ 1)
  have hP_shift0_eq_pf :
      (Polynomial.taylor (scalarToSheet (dcDenom γ) (0 : K₀)) (dcPolyP γ)).coeff 0 =
        bivarToSheet (dcDenom γ) (-(C X : (K₀[X])[X])) * sheetInvDenom (dcDenom γ) ^ 0 := by
    dsimp only [dcPolyP]
    rw [map_zero (scalarToSheet (dcDenom γ)), Polynomial.taylor_zero, Polynomial.coeff_sub, Polynomial.coeff_sub,
        Polynomial.coeff_X_pow, Polynomial.coeff_C_mul, Polynomial.coeff_X, Polynomial.coeff_C_zero]
    simp [map_neg]
  { hD_nonneg := hd_pos.le
    wildGroup := u2F3WildSubgroup
    wildGroup_isPGroup := u2F3WildSubgroup_isPGroup
    hTrivial_zero := fun h => (u2F3WildSubgroup_ne_bot h).elim
    K₀ := Padic3RamField k₀
    instFieldK₀ := inferInstance
    instAlgQpK₀ := inferInstance
    instFinDimQpK₀ := Module.Finite.of_basis (padic3RamPB k₀).basis
    val₀ := val₀
    hv₀_p_eq_one := padic3RamFieldValuation_three k₀
    hmu_p₀ := padic3RamField_exists_mu3 k₀
    precM := 9
    hprecM := by linarith
    denomPoly := dcDenom γ
    hdenom_gaussNorm := by
      rw [gaussNorm_eq_one_iff_hasMinCoeffVal_zero 3 val₀ (dcDenom γ)]
      refine ⟨fun i hi => ?_, 0, by simp [dcDenom], by simp [dcDenom, val₀.hone]⟩
      change (1 + C (-((27 : K₀) / (4 * γ ^ 6))) * X ^ 2 : K₀[X]).coeff i ≠ 0 at hi
      change 0 ≤ val₀.v ((1 + C (-((27 : K₀) / (4 * γ ^ 6))) * X ^ 2 : K₀[X]).coeff i)
      rw [Polynomial.coeff_add, Polynomial.coeff_one, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow] at hi ⊢
      by_cases hi0 : i = 0
      · subst hi0; simp [val₀.hone]
      · by_cases hi2 : i = 2
        · subst hi2; simp only [hi0, ↓reduceIte, zero_add, mul_one]; linarith [hc_den_val]
        · simp [hi0, hi2] at hi
    H := dcSheetH γ
    hH_int := hH_int_pf
    P_sheet := dcPolyP γ
    hP_sheet_monic := dcPolyP_monic γ
    hP_sheet_deg := (dcPolyP_natDegree γ).trans u2F3WildSubgroup_card.symm
    hP_sheet_int := hP_sheet_int_pf
    A_sheet := A_s
    hA_sheet_deg := fun g => by
      rw [u2F3WildSubgroup_card]
      dsimp only [A_s]
      split_ifs
      · rw [Polynomial.natDegree_X]; omega
      · exact lt_of_le_of_lt (dcPolyA_natDegree_le γ 1) (by omega)
      · exact lt_of_le_of_lt (dcPolyA_natDegree_le γ (-1)) (by omega)
    hA_sheet_int := fun g => by
      dsimp only [A_s]
      split_ifs
      · intro i; rw [Polynomial.coeff_X]
        split_ifs
        · exact ⟨0, 1, by simp, isIntegralBivar_one val₀⟩
        · exact ⟨0, 0, by simp, fun _ _ h => by simp at h⟩
      · exact hA_sg_int 1 (Or.inl rfl)
      · exact hA_sg_int (-1) (Or.inr rfl)
    hA_sheet_one := fun i => by
      have hA1 : A_s 1 = X := by dsimp only [A_s]; rw [u2F3_one_entry_01]; simp
      have h0 : A_s 1 - X = 0 := sub_eq_zero.mpr hA1
      rw [h0, Polynomial.zero_modByMonic, Polynomial.coeff_zero]
      exact ⟨0, by simp⟩
    t_ref := 0
    u_ref := 1
    c₀ := 0
    ht_ref_int := val₀.isIntegral_zero
    hu_ref_int := val₀.isIntegral_one
    hc₀_int := val₀.isIntegral_zero
    hdenom_unit_ref := ⟨hdenom_eval0_ne, by rw [hdenom_eval0, val₀.hone]⟩
    hH_ref_pos := fun h => (h (by dsimp only [dcSheetH, dcDenom]; simp [evalBivar])).elim
    hH_U_unit_ref := by
      dsimp only
      have hdH : (dcSheetH γ).derivative = C 2 * X := by
        dsimp only [dcSheetH]
        rw [Polynomial.derivative_sub, Polynomial.derivative_X_pow, Polynomial.derivative_C, sub_zero]; simp
      rw [hdH]
      have hev : evalBivar (C 2 * X : (K₀[X])[X]) 0 1 = (2 : K₀) := by simp [evalBivar]
      rw [hev]; exact ⟨h2_ne, h2_val⟩
    hP_shift_red_pos := fun i hi_lt hci => by
      rw [u2F3WildSubgroup_card] at hi_lt
      change (Polynomial.taylor (0 : K₀) ((dcPolyP γ).map (evalSheetHom (dcDenom γ) 0 1 hdenom_eval2_ne))).coeff i ≠ 0 at hci
      rw [Polynomial.taylor_zero] at hci ⊢
      dsimp only [dcPolyP] at hci ⊢
      rw [Polynomial.map_sub, Polynomial.map_sub, Polynomial.map_pow, Polynomial.map_X, Polynomial.map_mul,
          Polynomial.map_C, Polynomial.map_X, Polynomial.map_C, evalSheetHom_scalar, evalSheetHom_bivar,
          Algebra.algebraMap_self, RingHom.id_apply,
          Polynomial.coeff_sub, Polynomial.coeff_sub, Polynomial.coeff_X_pow,
          Polynomial.coeff_C_mul, Polynomial.coeff_X, Polynomial.coeff_C] at hci ⊢
      have hi3 : i ≠ 3 := by omega
      have hT0 : evalBivar (C X : (K₀[X])[X]) (0 : K₀) (1 : K₀) = 0 := by simp [evalBivar]
      by_cases hi1 : i = 1
      · subst hi1
        simp only [show (1 : ℕ) ≠ 3 by omega, ↓reduceIte, mul_one, zero_sub, show (1 : ℕ) ≠ 0 by omega,
          sub_zero, val₀.hneg, hα_val]
        exact hd_pos
      · simp [hi3, hi1, hT0, eq_comm] at hci
    P_shift0_num := -(C X : (K₀[X])[X])
    P_shift0_pow := 0
    hP_shift0_int := hP_shift0_int_pf
    hP_shift0_eq := hP_shift0_eq_pf
    hP_shift0_deriv_unit := by
      have hdT_P : bivarDerivT (-(C X : (K₀[X])[X])) = -1 := by
        rw [bivarDerivT_neg, bivarDerivT_C, Polynomial.derivative_X, map_one]
      have hdU_P : (-(C X : (K₀[X])[X])).derivative = 0 := by simp
      dsimp only
      rw [hdT_P, hdU_P]
      simp [evalBivar, val₀.hneg, val₀.hone]
    hP_deriv_min_sheet := hP_deriv_min_pf
    hP_deriv_comp_min_sheet := hP_deriv_comp_min_pf
    hP_comp_rem_sheet := fun g => hzero_modH_gt _ (by
      dsimp only [A_s]
      split_ifs
      · rw [Polynomial.comp_X, Polynomial.modByMonic_self (dcPolyP_monic γ), Polynomial.map_zero]
      · exact dcPolyP_comp_A_modPH γ hγ_ne h2_ne 1 (Or.inl rfl)
      · exact dcPolyP_comp_A_modPH γ hγ_ne h2_ne (-1) (Or.inr rfl))
    hA_comp_rem_sheet := fun g h => hzero_modH_gt _ (by
      have hmul01 : ((h * g).1.val 0 1).val = ((h.1.val 0 1).val + (g.1.val 0 1).val) % 3 := by
        rw [u2F3WildSubgroup_mul_01 h g, ZMod.val_add]
      have hg_lt : (g.1.val 0 1).val < 3 := (g.1.val 0 1).val_lt
      have hh_lt : (h.1.val 0 1).val < 3 := (h.1.val 0 1).val_lt
      rw [Polynomial.map_modByMonic (dcQuotMk γ) (dcPolyP_monic γ), Polynomial.map_sub,
          Polynomial.sub_modByMonic, sub_eq_zero]
      dsimp only [A_s]
      rw [hmul01]
      have hcases : ((g.1.val 0 1).val = 0 ∨ (g.1.val 0 1).val = 1 ∨ (g.1.val 0 1).val = 2) ∧
          ((h.1.val 0 1).val = 0 ∨ (h.1.val 0 1).val = 1 ∨ (h.1.val 0 1).val = 2) := ⟨by omega, by omega⟩
      rcases hcases with ⟨hg0 | hg1 | hg2, hh0 | hh1 | hh2⟩
      · rw [hg0, hh0]; simp
      · rw [hg0, hh1]; simp
      · rw [hg0, hh2]; simp
      · rw [hg1, hh0]; simp
      · rw [hg1, hh1]; simp only [↓reduceIte, show (1 : ℕ) ≠ 0 by omega, show (1 + 1) % 3 = 2 by omega,
          show (2 : ℕ) ≠ 0 by omega, show (2 : ℕ) ≠ 1 by omega]
        have hres := dcPolyA_comp_modPH γ hγ_ne h2_ne 1 1 (Or.inl rfl) (Or.inl rfl)
        simp only [↓reduceIte] at hres; exact hres
      · rw [hg1, hh2]; simp only [↓reduceIte, show (1 : ℕ) ≠ 0 by omega, show (2 : ℕ) ≠ 0 by omega,
          show (2 : ℕ) ≠ 1 by omega, show (2 + 1) % 3 = 0 by omega]
        rw [Polynomial.map_X]
        have hres := dcPolyA_comp_modPH γ hγ_ne h2_ne 1 (-1) (Or.inl rfl) (Or.inr rfl)
        simp only [show (1 : ℤ) ≠ -1 by decide, ↓reduceIte] at hres; exact hres
      · rw [hg2, hh0]; simp
      · rw [hg2, hh1]; simp only [↓reduceIte, show (1 : ℕ) ≠ 0 by omega, show (2 : ℕ) ≠ 0 by omega,
          show (2 : ℕ) ≠ 1 by omega, show (1 + 2) % 3 = 0 by omega]
        rw [Polynomial.map_X]
        have hres := dcPolyA_comp_modPH γ hγ_ne h2_ne (-1) 1 (Or.inr rfl) (Or.inl rfl)
        simp only [show (-1 : ℤ) ≠ 1 by decide, ↓reduceIte] at hres; exact hres
      · rw [hg2, hh2]; simp only [↓reduceIte, show (2 : ℕ) ≠ 0 by omega, show (2 : ℕ) ≠ 1 by omega,
          show (2 + 2) % 3 = 1 by omega, show (1 : ℕ) ≠ 0 by omega]
        have hres := dcPolyA_comp_modPH γ hγ_ne h2_ne (-1) (-1) (Or.inr rfl) (Or.inr rfl)
        simp only [↓reduceIte, neg_neg] at hres; exact hres)
    hA_diff_min_sheet := hA_diff_min_pf
    specIndex := fun e₀ => 2 * (k₀ + 1) * max e₀ 1
    hspecIndex_ge := fun e₀ he₀ => by
      have hmax : max e₀ 1 = e₀ := max_eq_left (by omega)
      rw [hmax]
      have : 1 ≤ 2 * (k₀ + 1) := by omega
      nlinarith
    K := fun e₀ => Padic3RamField ((k₀ + 1) * max e₀ 1 - 1)
    instFieldK := fun _ => inferInstance
    instAlgK₀ := fun e₀ =>
      (padic3RamMulEmbed k₀ (max e₀ 1) (lt_of_lt_of_le Nat.zero_lt_one (le_max_right e₀ 1))).toRingHom.toAlgebra
    instAlgQp := fun _ => inferInstance
    instFinDimQp := fun e₀ => Module.Finite.of_basis (padic3RamPB ((k₀ + 1) * max e₀ 1 - 1)).basis
    val_K := fun e₀ => padic3RamFieldValuation ((k₀ + 1) * max e₀ 1 - 1)
    hval_K_compat := fun e₀ a ha =>
      padic3RamMulEmbed_val k₀ (max e₀ 1) (lt_of_lt_of_le Nat.zero_lt_one (le_max_right e₀ 1)) ha
    hComplete_K := fun e₀ _ => padic3RamFieldValuation_isComplete ((k₀ + 1) * max e₀ 1 - 1)
    hBaseLattice_K := fun e₀ _ a ha => by
      have hk1 : (k₀ + 1) * max e₀ 1 - 1 + 1 = (k₀ + 1) * max e₀ 1 :=
        Nat.sub_add_cancel (Nat.mul_pos (Nat.succ_pos k₀) (lt_of_lt_of_le Nat.zero_lt_one (le_max_right e₀ 1)))
      have heq : 2 * ((k₀ + 1) * max e₀ 1 - 1 + 1) = 2 * (k₀ + 1) * max e₀ 1 := by rw [hk1]; ring
      refine ⟨padic3RamZVal ((k₀ + 1) * max e₀ 1 - 1) a ha, ?_⟩
      rw [padic3RamFieldValuation_apply_ne ((k₀ + 1) * max e₀ 1 - 1) ha, heq]
    pi := fun e₀ => (padic3RamPB ((k₀ + 1) * max e₀ 1 - 1)).gen
    hpi_val := fun e₀ _ => by
      have hk1 : (k₀ + 1) * max e₀ 1 - 1 + 1 = (k₀ + 1) * max e₀ 1 :=
        Nat.sub_add_cancel (Nat.mul_pos (Nat.succ_pos k₀) (lt_of_lt_of_le Nat.zero_lt_one (le_max_right e₀ 1)))
      have heq : 2 * ((k₀ + 1) * max e₀ 1 - 1 + 1) = 2 * (k₀ + 1) * max e₀ 1 := by rw [hk1]; ring
      have hg := padic3RamFieldValuation_gen ((k₀ + 1) * max e₀ 1 - 1)
      rw [heq] at hg
      exact hg
    hUpperBreak_and_Abrashkin := fun e₀ s _ hs1 hsp P hP_irred val' hmap_val _ _ hEis _ _ _ => by
      have hk1 : (k₀ + 1) * max e₀ 1 - 1 + 1 = (k₀ + 1) * max e₀ 1 :=
        Nat.sub_add_cancel (Nat.mul_pos (Nat.succ_pos k₀) (lt_of_lt_of_le Nat.zero_lt_one (le_max_right e₀ 1)))
      have heq : 2 * ((k₀ + 1) * max e₀ 1 - 1 + 1) = 2 * (k₀ + 1) * max e₀ 1 := by rw [hk1]; ring
      rw [← heq] at hEis ⊢
      have hpos_k1 : 0 < (k₀ + 1) * max e₀ 1 - 1 := by
        have hk0 : 1 ≤ k₀ := le_trans hm1 hmk
        have hge2 : 2 ≤ (k₀ + 1) * max e₀ 1 := by
          have : 1 ≤ max e₀ 1 := le_max_right e₀ 1
          nlinarith
        omega
      exact padic3Ram_cubic_hUpperBreak_and_Abrashkin ((k₀ + 1) * max e₀ 1 - 1) s hpos_k1 hs1 hsp
        P hP_irred _ val' hmap_val hEis }

/-- **Wild Active-Interval Interface Consistency Witness (`n = 2, ℓ = 3, p = 3, a = 3 > 1, e = 1`,
`G = u2F3WildSubgroup ≠ ⊥` of order `3`)**:
- `u_join = 0 < 1 = log 3 / log 3`, `compDeg = 1` below `0`, `compDeg = 3 ∣ |G|` on `(0, 1)`,
- `D(u) = (2/3) u`, `Dslope(u) = 2/3` (`hCTT_genus` with `g = 0, b = 1`: `-2 = -3/1 - 1 + 3*(2/3)`),
- non-vacuously fires `hcofinal_cuts` at `p = ℓ = 3` on cofinal cuts `b' = (k + 1)/(k + 2) → 1⁻`
  with `D(b') = 2(k + 1)/(3(k + 2))` via `witness_gauss_rational_depressed_cubic (3 * k + 5) (2 * (k + 1))`
  (base index `6 * (k + 2)`),
- nontrivial `MarkingExtends r := r ≤ 1`.
*(Active-interval interface consistency witness exercising `hcofinal_cuts` at cofinal cuts; not a
construction of an actual geometric torsor.)* -/
noncomputable def wildPosIntervalMarkedRadiusInput [Fact (Nat.Prime 3)] :
    MarkedTorsorRadiusInputC97 2 3 3 3 1 u2F3WildSubgroup :=
  have hlog_div : Real.log (3 : ℝ) / Real.log ((3 : ℕ) : ℝ) = 1 := by
    have : ((3 : ℕ) : ℝ) = (3 : ℝ) := by norm_num
    rw [this, div_self (ne_of_gt (Real.log_pos (by norm_num)))]
  { ha := by norm_num
    he := Or.inl rfl
    D := fun u => (2 : ℝ) / 3 * u
    Dslope := fun _ => 2 / 3
    compDeg := fun u => if u < 0 then 1 else 3
    u_join := 0
    hu_join_le := by rw [hlog_div]; norm_num
    hcompDeg_below := fun u hu => by simp [hu]
    hcompDeg_above := fun u hu _ => by
      have hnot : ¬ (u < 0) := not_lt.mpr (le_of_lt hu)
      simp [hnot]
    hD_init := by norm_num
    hCTT_genus := fun u hu _ => by
      have hnot : ¬ (u < 0) := not_lt.mpr (le_of_lt hu)
      refine ⟨0, 1, ?_, le_rfl, ?_⟩
      · simp [hnot]
      · simp [hnot]; norm_num
    hCTT_annulus := fun _ _ _ _ _ => ⟨1, 0, 2, Nat.zero_lt_one, le_rfl, by norm_num⟩
    hcofinal_cuts := fun _ b₀ hb₀_gt hb₀_lt => by
      rw [hlog_div] at hb₀_lt
      obtain ⟨k, hk⟩ := exists_nat_one_div_lt (sub_pos.mpr hb₀_lt)
      set b' : ℝ := ((k + 1 : ℕ) : ℝ) / ((k + 2 : ℕ) : ℝ)
      have hb'_lt1 : b' < 1 := by
        dsimp only [b']; rw [div_lt_one (Nat.cast_pos.mpr (by omega))]; exact_mod_cast (show k + 1 < k + 2 by omega)
      have hb'_ge : b₀ ≤ b' := by
        have hk' : (1 : ℝ) / ((k + 2 : ℕ) : ℝ) < 1 - b₀ := by
          refine lt_of_le_of_lt ?_ hk
          exact one_div_le_one_div_of_le (by positivity) (by push_cast; linarith)
        have hb'_eq : b' = 1 - 1 / ((k + 2 : ℕ) : ℝ) := by
          dsimp only [b']
          have hpos : ((k + 2 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
          field_simp [hpos]; push_cast; ring
        linarith
      have hDb'_eq : (2 : ℝ) / 3 * b' = ((2 * (k + 1) : ℕ) : ℝ) / (((3 * k + 5) + 1 : ℕ) : ℝ) := by
        dsimp only [b']
        have h1 : ((k + 2 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
        have h2 : (((3 * k + 5) + 1 : ℕ) : ℝ) = 3 * ((k + 2 : ℕ) : ℝ) := by push_cast; ring
        rw [h2]; push_cast; field_simp [h1]
      refine ⟨b', hb'_ge, by rw [hlog_div]; exact hb'_lt1,
        fun _ => ⟨by
          rw [hDb'_eq]
          exact witness_gauss_rational_depressed_cubic (3 * k + 5) (2 * (k + 1)) (by omega) (by omega)⟩,
        fun hne => (hne rfl).elim,
        1, ![0, b'], rfl, rfl, ?_, ?_⟩
      · intro i; fin_cases i; dsimp; linarith
      · intro i; fin_cases i
        refine ⟨b' / 2, by dsimp; linarith, by dsimp; linarith, ?_⟩
        dsimp; ring
    hHilbert_tame := fun hne _ => (hne rfl).elim
    K' := ℚ_[3]
    instFieldK' := inferInstance
    instCharZeroK' := inferInstance
    val := padicFieldValuation 3 1 one_pos
    hComp := padicFieldValuation_isComplete 3 1 one_pos
    hv_p := by
      dsimp [padicFieldValuation]
      have h3 : Padic.valuation (3 : ℚ_[3]) = 1 :=
        show Padic.valuation ((3 : ℕ) : ℚ_[3]) = 1 from Padic.valuation_p
      rw [h3]; simp
    AdmissibleCut := fun u => u < 0
    hAdmissible_cofinal := fun b₀ hb₀ => ⟨b₀, hb₀, le_rfl, hb₀⟩
    F₀ := fun _ => 1
    s₀ := fun _ => 1
    hs₀_ne := fun _ _ _ => one_ne_zero
    hs₀_pow := fun _ _ _ => pow_one 1
    w := fun _ _ => 0
    hw0 := fun _ _ _ => rfl
    c_margin := fun _ => 1
    hc_pos := fun _ _ _ => zero_lt_one
    hw_gauss := fun _ _ _ _ _ hne => (hne rfl).elim
    hw_tail := fun _ _ _ _ => ⟨0, fun _ _ hne => (hne rfl).elim⟩
    u₀_tr := fun _ _ => 1
    hu₀_tr_ne := fun _ _ _ _ _ _ => one_ne_zero
    hzero_compat := fun _ _ _ _ _ _ => by simp
    v_tr := fun _ _ _ => 0
    hv_tr0 := fun _ _ _ _ _ _ => rfl
    c_tr := fun _ _ => 1
    hc_tr_pos := fun _ _ _ _ _ _ => zero_lt_one
    hv_tr_gauss := fun _ _ _ _ _ _ _ _ hne => (hne rfl).elim
    hv_tr_tail := fun _ _ _ _ _ _ _ => ⟨0, fun _ _ hne => (hne rfl).elim⟩
    hcoboundary := fun _ _ _ _ _ _ t wt₁ wt₂ vt _ hw₁ hw₂ hv => by
      have h0lim : ∀ L : ℚ_[3], IsSeriesLim (padicFieldValuation 3 1 one_pos) (fun _ => 0) t L → L = 0 := by
        intro L hL
        by_contra hne
        obtain ⟨N, hN⟩ := hL ((padicFieldValuation 3 1 one_pos).v L + 1)
        have hsum0 : (Finset.range (N + 1)).sum (fun k => (0 : ℚ_[3]) * t ^ k) = 0 := by simp
        have hge := hN N le_rfl (by rw [hsum0]; exact hne)
        rw [hsum0, sub_zero] at hge; linarith
      rw [h0lim wt₁ hw₁, h0lim wt₂ hw₂, h0lim vt hv]; simp
    u_ref := -1
    hu_ref_adm := by norm_num
    hu_ref_lt := by norm_num
    idCoord_ref := 1
    hs₀_ref_anchor := rfl
    MarkingExtends := fun r => r ≤ 1
    hMarking_of_compatible_sections := fun r hr hcompat => by
      rcases hcompat with ⟨_, _, _, hreal_cov, _, _, _⟩
      by_contra hgt
      have hr1 : 1 < r := lt_of_not_ge hgt
      have hlogp : (0 : ℝ) < Real.log ((3 : ℕ) : ℝ) := Real.log_pos (by norm_num)
      have hlogr : 0 < Real.log r / Real.log ((3 : ℕ) : ℝ) := div_pos (Real.log_pos hr1) hlogp
      obtain ⟨u, _, hu_lt, hle⟩ := hreal_cov ((Real.log r / Real.log ((3 : ℕ) : ℝ)) / 2) (by linarith)
      simp only [show ¬((1 : ℕ) = 3) by decide, ↓reduceIte, sub_zero] at hle
      linarith }

/-- End-to-end verification that `wildPosIntervalMarkedRadiusInput` (`p = ℓ = 3, a = 3 > 1`,
`u_join = 0 < 1 = log 3 / log 3`, `compDeg = 3 ∣ |G|`, `Dslope = 2/3`) fires
`prop_3_2_from_ultrametric_gauss` with nontrivial `MarkingExtends r := r ≤ 1`! -/
theorem wildPosIntervalMarkedRadiusInput_fires_prop_3_2 [Fact (Nat.Prime 3)] :
    u2F3WildSubgroup ≠ ⊥ ∧
    wildPosIntervalMarkedRadiusInput.u_join < Real.log (3 : ℝ) / Real.log ((3 : ℕ) : ℝ) ∧
    wildPosIntervalMarkedRadiusInput.MarkingExtends
      (3 * ((3 : ℕ) : ℝ) ^ (-(radiusLossExponent 2 3 3 (Nat.card u2F3WildSubgroup)))) := by
  have hlog_div : Real.log (3 : ℝ) / Real.log ((3 : ℕ) : ℝ) = 1 := by
    have : ((3 : ℕ) : ℝ) = (3 : ℝ) := by norm_num
    rw [this, div_self (ne_of_gt (Real.log_pos (by norm_num)))]
  have hp32 := (prop_3_2_from_ultrametric_gauss (n := 2) (ℓ := 3) (by omega) (by decide) u2F3WildSubgroup).1
    3 3 1 wildPosIntervalMarkedRadiusInput
  exact ⟨u2F3WildSubgroup_ne_bot, by change (0 : ℝ) < _; rw [hlog_div]; norm_num, hp32⟩

end DepressedCubicWitness

section NonEllActiveSlopeWitness

/-- Nontrivial `2`-subgroup `{ ±I } ≤ GL_2(𝔽_3)` of order `2` for the `p = 2 ≠ 3 = ℓ` active-slope
witness. -/
def negIdZMod3Elem : Matrix.GeneralLinearGroup (Fin 2) (ZMod 3) :=
  ⟨-1, -1, by simp, by simp⟩

def negIdZMod3Subgroup : Subgroup (Matrix.GeneralLinearGroup (Fin 2) (ZMod 3)) where
  carrier := { g | g = 1 ∨ g = negIdZMod3Elem }
  mul_mem' := by
    rintro a b (rfl | rfl) (rfl | rfl)
    · exact Or.inl (mul_one 1)
    · exact Or.inr (one_mul _)
    · exact Or.inr (mul_one _)
    · left; ext i j; fin_cases i <;> fin_cases j <;> decide
  one_mem' := Or.inl rfl
  inv_mem' := by
    rintro a (rfl | rfl)
    · exact Or.inl inv_one
    · right
      have hsq : negIdZMod3Elem * negIdZMod3Elem = 1 := by
        ext i j; fin_cases i <;> fin_cases j <;> decide
      exact inv_eq_of_mul_eq_one_right hsq

lemma negIdZMod3Subgroup_ne_bot : negIdZMod3Subgroup ≠ ⊥ := by
  intro hbot
  have hmem : negIdZMod3Elem ∈ negIdZMod3Subgroup := Or.inr rfl
  rw [hbot, Subgroup.mem_bot] at hmem
  have h00 : (negIdZMod3Elem.val 0 0) = ((1 : Matrix.GeneralLinearGroup (Fin 2) (ZMod 3)).val 0 0) :=
    congrArg (fun g => g.val 0 0) hmem
  revert h00; decide

lemma negIdZMod3Subgroup_card : Nat.card negIdZMod3Subgroup = 2 := by
  classical
  have hne : (1 : Matrix.GeneralLinearGroup (Fin 2) (ZMod 3)) ≠ negIdZMod3Elem := by
    intro h
    have h00 : ((1 : Matrix.GeneralLinearGroup (Fin 2) (ZMod 3)).val 0 0) = negIdZMod3Elem.val 0 0 :=
      congrArg (fun g => g.val 0 0) h
    revert h00; decide
  let e : Fin 2 ≃ negIdZMod3Subgroup :=
    { toFun := fun i => if i.val = 0 then ⟨1, Or.inl rfl⟩ else ⟨negIdZMod3Elem, Or.inr rfl⟩
      invFun := fun g => if g.1 = 1 then ⟨0, by omega⟩ else ⟨1, by omega⟩
      left_inv := fun i => by fin_cases i <;> simp [hne.symm]
      right_inv := fun g => by
        rcases g with ⟨g, hg | hg⟩
        · subst hg; simp
        · subst hg; simp [hne.symm] }
  rw [Nat.card_congr e.symm, Nat.card_eq_fintype_card, Fintype.card_fin]

lemma negIdZMod3Subgroup_isPGroup : IsPGroup 2 negIdZMod3Subgroup := by
  have : Fact (Nat.Prime 2) := ⟨by decide⟩
  exact IsPGroup.of_card (n := 1) (by rw [negIdZMod3Subgroup_card]; norm_num)

/-- **`p ≠ ℓ` Active-Interval Interface Consistency Witness (`n = 2, ℓ = 3, p = 2 ≠ 3, a = 2 > 1, e = 1`,
`G = { ±I } ≤ GL_2(𝔽_3)` nontrivial 2-group of order `2`)**:
- `u_join = 0 < 1 = log 2 / log 2`, `compDeg = 1` below `0`, `compDeg = 2 ∣ |G|` on `(0, 1)`,
- `D(u) = u / 2`, `Dslope(u) = 1 / 2` (`hCTT_genus` with `g = 0, b = 1`: `-2 = -2/1 - 1 + 2*(1/2)`),
- non-vacuously fires `hcofinal_cuts` (`D(b') = b'/2 < 1/2 ≤ 1 = v_2(|G|)`) and `hHilbert_tame`
  (`P = { ±I }`, `t₀ = 1`, `j = 1`),
- nontrivial `MarkingExtends r := r ≤ 1`.
*(Active-interval interface consistency witness for the `p ≠ ℓ` branch with nontrivial `2`-group,
not a tamely ramified local extension or a construction of an actual geometric torsor.)* -/
noncomputable def nonEllPosIntervalMarkedRadiusInput [Fact (Nat.Prime 3)] [Fact (Nat.Prime 2)] :
    MarkedTorsorRadiusInputC97 2 3 2 2 1 negIdZMod3Subgroup :=
  have hlog_div : Real.log (2 : ℝ) / Real.log ((2 : ℕ) : ℝ) = 1 := by
    have : ((2 : ℕ) : ℝ) = (2 : ℝ) := by norm_num
    rw [this, div_self (ne_of_gt (Real.log_pos (by norm_num)))]
  { ha := by norm_num
    he := Or.inl rfl
    D := fun u => u / 2
    Dslope := fun _ => 1 / 2
    compDeg := fun u => if u < 0 then 1 else 2
    u_join := 0
    hu_join_le := by rw [hlog_div]; norm_num
    hcompDeg_below := fun u hu => by simp [hu]
    hcompDeg_above := fun u hu _ => by
      have hnot : ¬ (u < 0) := not_lt.mpr (le_of_lt hu)
      simp [hnot]
    hD_init := by norm_num
    hCTT_genus := fun u hu _ => by
      have hnot : ¬ (u < 0) := not_lt.mpr (le_of_lt hu)
      refine ⟨0, 1, ?_, le_rfl, ?_⟩
      · simp [hnot]
      · simp [hnot]
    hCTT_annulus := fun _ _ _ _ _ => ⟨1, 0, 2, Nat.zero_lt_one, le_rfl, by norm_num⟩
    hcofinal_cuts := fun _ b₀ hb₀_gt hb₀_lt => by
      rw [hlog_div] at hb₀_lt
      have hfac : (Nat.card negIdZMod3Subgroup).factorization 2 = 1 := by
        rw [negIdZMod3Subgroup_card]
        exact Nat.Prime.factorization_self (by decide)
      refine ⟨b₀, le_rfl, by rw [hlog_div]; exact hb₀_lt,
        fun h23 => by omega,
        fun _ => by rw [hfac]; norm_num; linarith,
        1, ![0, b₀], rfl, rfl, ?_, ?_⟩
      · intro i; fin_cases i; dsimp; linarith
      · intro i; fin_cases i
        refine ⟨b₀ / 2, by dsimp; linarith, by dsimp; linarith, ?_⟩
        dsimp; ring
    hHilbert_tame := fun _ _ =>
      ⟨negIdZMod3Subgroup, 1, 1, negIdZMod3Subgroup_isPGroup,
        by rw [negIdZMod3Subgroup_card],
        Nat.zero_lt_one, by decide, le_rfl,
        by simp,
        by rw [negIdZMod3Subgroup_card]; norm_num⟩
    K' := ℚ_[2]
    instFieldK' := inferInstance
    instCharZeroK' := inferInstance
    val := padicFieldValuation 2 1 one_pos
    hComp := padicFieldValuation_isComplete 2 1 one_pos
    hv_p := by
      dsimp [padicFieldValuation]
      have h2 : Padic.valuation (2 : ℚ_[2]) = 1 :=
        show Padic.valuation ((2 : ℕ) : ℚ_[2]) = 1 from Padic.valuation_p
      rw [h2]; simp
    AdmissibleCut := fun u => u < 0
    hAdmissible_cofinal := fun b₀ hb₀ => ⟨b₀, hb₀, le_rfl, hb₀⟩
    F₀ := fun _ => 1
    s₀ := fun _ => 1
    hs₀_ne := fun _ _ _ => one_ne_zero
    hs₀_pow := fun _ _ _ => pow_one 1
    w := fun _ _ => 0
    hw0 := fun _ _ _ => rfl
    c_margin := fun _ => 1
    hc_pos := fun _ _ _ => zero_lt_one
    hw_gauss := fun _ _ _ _ _ hne => (hne rfl).elim
    hw_tail := fun _ _ _ _ => ⟨0, fun _ _ hne => (hne rfl).elim⟩
    u₀_tr := fun _ _ => 1
    hu₀_tr_ne := fun _ _ _ _ _ _ => one_ne_zero
    hzero_compat := fun _ _ _ _ _ _ => by simp
    v_tr := fun _ _ _ => 0
    hv_tr0 := fun _ _ _ _ _ _ => rfl
    c_tr := fun _ _ => 1
    hc_tr_pos := fun _ _ _ _ _ _ => zero_lt_one
    hv_tr_gauss := fun _ _ _ _ _ _ _ _ hne => (hne rfl).elim
    hv_tr_tail := fun _ _ _ _ _ _ _ => ⟨0, fun _ _ hne => (hne rfl).elim⟩
    hcoboundary := fun _ _ _ _ _ _ t wt₁ wt₂ vt _ hw₁ hw₂ hv => by
      have h0lim : ∀ L : ℚ_[2], IsSeriesLim (padicFieldValuation 2 1 one_pos) (fun _ => 0) t L → L = 0 := by
        intro L hL
        by_contra hne
        obtain ⟨N, hN⟩ := hL ((padicFieldValuation 2 1 one_pos).v L + 1)
        have hsum0 : (Finset.range (N + 1)).sum (fun k => (0 : ℚ_[2]) * t ^ k) = 0 := by simp
        have hge := hN N le_rfl (by rw [hsum0]; exact hne)
        rw [hsum0, sub_zero] at hge; linarith
      rw [h0lim wt₁ hw₁, h0lim wt₂ hw₂, h0lim vt hv]; simp
    u_ref := -1
    hu_ref_adm := by norm_num
    hu_ref_lt := by norm_num
    idCoord_ref := 1
    hs₀_ref_anchor := rfl
    MarkingExtends := fun r => r ≤ 1
    hMarking_of_compatible_sections := fun r hr hcompat => by
      rcases hcompat with ⟨_, _, _, hreal_cov, _, _, _⟩
      by_contra hgt
      have hr1 : 1 < r := lt_of_not_ge hgt
      have hlogp : (0 : ℝ) < Real.log ((2 : ℕ) : ℝ) := Real.log_pos (by norm_num)
      have hlogr : 0 < Real.log r / Real.log ((2 : ℕ) : ℝ) := div_pos (Real.log_pos hr1) hlogp
      obtain ⟨u, _, hu_lt, hle⟩ := hreal_cov ((Real.log r / Real.log ((2 : ℕ) : ℝ)) / 2) (by linarith)
      simp only [show ¬((1 : ℕ) = 2) by decide, ↓reduceIte, sub_zero] at hle
      linarith }

/-- End-to-end verification that `nonEllPosIntervalMarkedRadiusInput` (`p = 2 ≠ 3 = ℓ, a = 2 > 1`,
`u_join = 0 < 1 = log 2 / log 2`, `compDeg = 2 ∣ |G|`, `Dslope = 1/2`) fires
`prop_3_2_from_ultrametric_gauss` with nontrivial `MarkingExtends r := r ≤ 1`! -/
theorem nonEllPosIntervalMarkedRadiusInput_fires_prop_3_2 [Fact (Nat.Prime 3)] [Fact (Nat.Prime 2)] :
    negIdZMod3Subgroup ≠ ⊥ ∧
    nonEllPosIntervalMarkedRadiusInput.u_join < Real.log (2 : ℝ) / Real.log ((2 : ℕ) : ℝ) ∧
    nonEllPosIntervalMarkedRadiusInput.MarkingExtends
      (2 * ((2 : ℕ) : ℝ) ^ (-(radiusLossExponent 2 3 2 (Nat.card negIdZMod3Subgroup)))) := by
  have hlog_div : Real.log (2 : ℝ) / Real.log ((2 : ℕ) : ℝ) = 1 := by
    have : ((2 : ℕ) : ℝ) = (2 : ℝ) := by norm_num
    rw [this, div_self (ne_of_gt (Real.log_pos (by norm_num)))]
  have hp32 := (prop_3_2_from_ultrametric_gauss (n := 2) (ℓ := 3) (by omega) (by decide) negIdZMod3Subgroup).1
    2 2 1 nonEllPosIntervalMarkedRadiusInput
  exact ⟨negIdZMod3Subgroup_ne_bot, by change (0 : ℝ) < _; rw [hlog_div]; norm_num, hp32⟩

end NonEllActiveSlopeWitness

end IntegralMTBrauer
