-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import IntegralMTBrauer.Defs.IntegralMTAndBrauer
public import Mathlib.Data.Nat.Totient
public import Mathlib.FieldTheory.Finite.Basic
public import Mathlib.NumberTheory.Padics.PadicIntegers
public import Mathlib.NumberTheory.Padics.Hensel
public import Mathlib.Topology.Algebra.Group.Basic
public import Mathlib.Algebra.Polynomial.Roots

@[expose] public section

namespace IntegralMTBrauer

/-! ## Section 6.1: Torus Cocharacter Splitting, Closed Pro-`ℓ` Image, and Split `b`-Torsion (`v1` 2357--2368)

Derives ALL THREE good-prime algebraic inclusions/counts in `TorusQuotientInput` directly from:
1. A group homomorphism splitting section `s : T →* MA` satisfying `fA (s t) = t ^ b` for all `t`;
2. Closedness of `fA.range` in a topological group `T` together with pro-`ℓ` convergence
   `x ^ (ℓ ^ m) → 1` on `redT.ker` (via Euler's theorem `ℓ ^ (φ(b) * m) ≡ 1 (mod b)` for `ℓ ∤ b`,
   without assuming `b`-th root extraction on `redT.ker`);
3. Surjectivity of `redT : T →* TF`;
4. A split-torus embedding `ι : TF →* (Fin dimT → Kˣ)` into a field `K` (deriving
   `Nat.card ((powMonoidHom b : TF →* TF).ker) ≤ b ^ dimT` from `X ^ b - 1` having at most `b`
   roots in `K`).

Also includes pure-Mathlib scalar Hensel `b`-th root extraction on `1 + ℓ ℤ_[ℓ]`. -/

/-- **Closed Pro-`ℓ` Image Inclusion (`v1` 2357--2365):**
If `s : T →* MA` satisfies `fA (s t) = t ^ b` with `0 < b`, `ℓ` prime, `¬ (ℓ ∣ b)`,
`fA.range` is closed in the topological group `T`, and `x ^ (ℓ ^ m) → 1` for every `x ∈ redT.ker`,
then `redT.ker ≤ fA.range` (without assuming `b`-th roots on `redT.ker`). -/
theorem ker_le_range_of_closed_and_pro_l
    {MA T TF : Type*} [Group MA] [Group T] [TopologicalSpace T] [IsTopologicalGroup T] [Group TF]
    (fA : MA →* T) (redT : T →* TF) {ℓ b : ℕ}
    (hℓ : ℓ.Prime) (hb_pos : 0 < b) (hndvd : ¬ (ℓ ∣ b))
    (s : T →* MA) (hs : ∀ t : T, fA (s t) = t ^ b)
    (hclosed : IsClosed (fA.range : Set T))
    (hpro_l : ∀ x ∈ redT.ker, Filter.Tendsto (fun m : ℕ => x ^ (ℓ ^ m)) Filter.atTop (nhds 1)) :
    redT.ker ≤ fA.range := by
  intro x hx
  have hcop : Nat.Coprime ℓ b := hℓ.coprime_iff_not_dvd.mpr hndvd
  set e : ℕ := Nat.totient b
  have he_pos : 0 < e := Nat.totient_pos.mpr hb_pos
  have heuler : ℓ ^ e ≡ 1 [MOD b] := Nat.ModEq.pow_totient hcop
  have hmem_seq : ∀ m : ℕ, x ^ (ℓ ^ (e * m)) * x⁻¹ ∈ (fA.range : Set T) := by
    intro m
    have hpow_pos : 1 ≤ ℓ ^ (e * m) := Nat.one_le_pow _ _ hℓ.pos
    have hmod : ℓ ^ (e * m) ≡ 1 [MOD b] := by
      rw [pow_mul]
      simpa [one_pow] using heuler.pow m
    have hdvd : b ∣ (ℓ ^ (e * m) - 1) := by
      rw [Nat.ModEq.comm] at hmod
      exact (Nat.modEq_iff_dvd' hpow_pos).mp hmod
    rcases hdvd with ⟨k, hk⟩
    have hpow_eq : x ^ (ℓ ^ (e * m)) * x⁻¹ = (x ^ k) ^ b := by
      have hsucc : ℓ ^ (e * m) = (ℓ ^ (e * m) - 1) + 1 := (Nat.sub_add_cancel hpow_pos).symm
      rw [hsucc, pow_succ, mul_inv_cancel_right, hk, mul_comm, pow_mul]
    rw [hpow_eq, ← hs (x ^ k)]
    exact ⟨s (x ^ k), rfl⟩
  have htend_sub : Filter.Tendsto (fun m : ℕ => x ^ (ℓ ^ (e * m))) Filter.atTop (nhds 1) := by
    refine (hpro_l x hx).comp ?_
    exact Filter.tendsto_atTop_atTop.mpr (fun N => ⟨N, fun m hm =>
      le_trans hm (Nat.le_mul_of_pos_left m he_pos)⟩)
  have htend_inv : Filter.Tendsto (fun m : ℕ => x ^ (ℓ ^ (e * m)) * x⁻¹) Filter.atTop (nhds x⁻¹) := by
    simpa [one_mul] using htend_sub.mul_const x⁻¹
  have hinv_mem : x⁻¹ ∈ (fA.range : Set T) :=
    hclosed.mem_of_tendsto htend_inv (Filter.Eventually.of_forall hmem_seq)
  have hx_mem : (x⁻¹)⁻¹ ∈ fA.range := fA.range.inv_mem hinv_mem
  simpa using hx_mem

/-- From a splitting homomorphism `s : T →* MA` with `∀ t, fA (s t) = t ^ b` and surjectivity of
`redT`, deduce `(powMonoidHom b : TF →* TF).range ≤ fA.range.map redT`. -/
theorem pow_range_le_map_range_of_pow_section
    {MA T TF : Type*} [Group MA] [Group T] [CommGroup TF]
    (fA : MA →* T) (redT : T →* TF) (b : ℕ)
    (s : T →* MA) (hs : ∀ t : T, fA (s t) = t ^ b)
    (hred_surj : Function.Surjective redT) :
    (powMonoidHom b : TF →* TF).range ≤ fA.range.map redT := by
  rintro u ⟨v, rfl⟩
  obtain ⟨t, rfl⟩ := hred_surj v
  refine ⟨t ^ b, ⟨s t, hs t⟩, ?_⟩
  simp [powMonoidHom, map_pow]

/-- **Split-Torus `b`-Torsion Kernel Count (`v1` 2367--2368):**
If `TF` embeds via an injective homomorphism `ι : TF →* (Fin dimT → Kˣ)` into a split torus over
a field `K` and `0 < b`, then `Nat.card ((powMonoidHom b : TF →* TF).ker) ≤ b ^ dimT`. -/
theorem card_pow_ker_le_of_split_torus
    {TF K : Type*} [CommGroup TF] [Fintype TF] [Field K]
    (dimT b : ℕ) (hb_pos : 0 < b)
    (ι : TF →* (Fin dimT → Kˣ)) (hι_inj : Function.Injective ι) :
    Nat.card ((powMonoidHom b : TF →* TF).ker) ≤ b ^ dimT := by
  classical
  let P : Polynomial K := Polynomial.X ^ b - 1
  have hP_ne : P ≠ 0 := Polynomial.X_pow_sub_C_ne_zero hb_pos (1 : K)
  have hP_deg : P.natDegree = b := Polynomial.natDegree_X_pow_sub_C
  let R : Finset K := P.roots.toFinset
  have hR_card : R.card ≤ b := by
    calc
      R.card ≤ P.roots.card := Multiset.toFinset_card_le _
      _ ≤ P.natDegree := Polynomial.card_roots' P
      _ = b := hP_deg
  let f : (powMonoidHom b : TF →* TF).ker → (Fin dimT → { x : K // x ∈ R }) :=
    fun u i => ⟨((ι u.1 i : Kˣ) : K), by
      rw [Multiset.mem_toFinset, Polynomial.mem_roots hP_ne]
      have hu : u.1 ^ b = 1 := u.2
      have hιu : (ι u.1) ^ b = 1 := by rw [← map_pow, hu, map_one]
      have hi : (ι u.1 i) ^ b = 1 := congrFun hιu i
      have hval : ((ι u.1 i : Kˣ) : K) ^ b = 1 := by
        simpa [Units.val_pow_eq_pow_val] using congrArg Units.val hi
      simp [P, hval]⟩
  have hf_inj : Function.Injective f := by
    intro u v huv
    apply Subtype.ext
    apply hι_inj
    ext i
    have h1 := congrArg Subtype.val (congrFun huv i)
    exact h1
  have hcard_le : Nat.card ((powMonoidHom b : TF →* TF).ker) ≤
      Nat.card (Fin dimT → { x : K // x ∈ R }) :=
    Nat.card_le_card_of_injective f hf_inj
  have hcard_rhs : Nat.card (Fin dimT → { x : K // x ∈ R }) = R.card ^ dimT := by
    rw [Nat.card_eq_fintype_card, Fintype.card_fun, Fintype.card_coe, Fintype.card_fin]
  calc
    Nat.card ((powMonoidHom b : TF →* TF).ker) ≤ R.card ^ dimT := by
      rwa [hcard_rhs] at hcard_le
    _ ≤ b ^ dimT := Nat.pow_le_pow_left hR_card dimT

/-- Pure-Mathlib Hensel `b`-th root extraction on the multiplicative first congruence kernel
`1 + ℓ ℤ_[ℓ]` whenever `ℓ ∤ b`: for every `a : ℤ_[ℓ]`, there exists `u : ℤ_[ℓ]`
such that `(1 + (ℓ : ℤ_[ℓ]) * u) ^ b = 1 + (ℓ : ℤ_[ℓ]) * a`. -/
theorem padic_first_congruence_pow_surj
    (ℓ : ℕ) [Fact ℓ.Prime] {b : ℕ} (hndvd : ¬ (ℓ ∣ b)) (a : ℤ_[ℓ]) :
    ∃ u : ℤ_[ℓ], (1 + (ℓ : ℤ_[ℓ]) * u) ^ b = 1 + (ℓ : ℤ_[ℓ]) * a := by
  have hp : ℓ.Prime := Fact.out
  let F : Polynomial ℤ_[ℓ] := Polynomial.X ^ b - Polynomial.C (1 + (ℓ : ℤ_[ℓ]) * a)
  have hF_eval : F.eval 1 = -((ℓ : ℤ_[ℓ]) * a) := by
    simp [F, one_pow]
  have hF_deriv : F.derivative.eval 1 = (b : ℤ_[ℓ]) := by
    simp [F, Polynomial.derivative_sub, Polynomial.derivative_pow, Polynomial.derivative_C,
      one_pow]
  have hnorm_b : ‖(b : ℤ_[ℓ])‖ = 1 := by
    have hnotlt : ¬ ‖(b : ℤ_[ℓ])‖ < 1 := by
      rw [PadicInt.norm_lt_one_iff_dvd]
      intro hdvd
      rcases hdvd with ⟨c, hc⟩
      have hmod : PadicInt.toZMod (b : ℤ_[ℓ]) = 0 := by
        rw [hc, map_mul, map_natCast, ZMod.natCast_self, zero_mul]
      rw [map_natCast, ZMod.natCast_eq_zero_iff] at hmod
      exact hndvd hmod
    exact le_antisymm (PadicInt.norm_le_one _) (not_lt.mp hnotlt)
  have hnorm_eval : ‖F.eval 1‖ < ‖F.derivative.eval 1‖ ^ 2 := by
    rw [hF_eval, hF_deriv, hnorm_b, one_pow, norm_neg, norm_mul]
    have hnorm_l : ‖(ℓ : ℤ_[ℓ])‖ = (ℓ : ℝ)⁻¹ := by
      rw [← PadicInt.norm_p]
    have hnorm_a : ‖a‖ ≤ 1 := PadicInt.norm_le_one a
    have hl_gt : (1 : ℝ) < ℓ := Nat.one_lt_cast.mpr hp.one_lt
    have hl_inv_lt : (ℓ : ℝ)⁻¹ < 1 := inv_lt_one_of_one_lt₀ hl_gt
    calc
      ‖(ℓ : ℤ_[ℓ])‖ * ‖a‖ ≤ ‖(ℓ : ℤ_[ℓ])‖ * 1 :=
        mul_le_mul_of_nonneg_left hnorm_a (norm_nonneg _)
      _ = (ℓ : ℝ)⁻¹ := by rw [mul_one, hnorm_l]
      _ < 1 := hl_inv_lt
  obtain ⟨z, hz_root, hz_close, _, _⟩ := hensels_lemma (F := F) (a := (1 : ℤ_[ℓ])) hnorm_eval
  have hz_pow : z ^ b = 1 + (ℓ : ℤ_[ℓ]) * a := by
    have : z ^ b - (1 + (ℓ : ℤ_[ℓ]) * a) = 0 := by simpa [F] using hz_root
    exact sub_eq_zero.mp this
  have hdiff_lt : ‖z - 1‖ < 1 := by
    have h2 : ‖z - 1‖ < ‖F.derivative.eval 1‖ := hz_close
    rwa [hF_deriv, hnorm_b] at h2
  have hdvd_diff : (ℓ : ℤ_[ℓ]) ∣ (z - 1) :=
    (PadicInt.norm_lt_one_iff_dvd (z - 1)).mp hdiff_lt
  rcases hdvd_diff with ⟨u, hu⟩
  refine ⟨u, ?_⟩
  have hz_eq : z = 1 + (ℓ : ℤ_[ℓ]) * u := eq_add_of_sub_eq' hu
  rw [← hz_eq]
  exact hz_pow

end IntegralMTBrauer
