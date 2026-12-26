-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import IntegralMTBrauer.Defs.MixedTransport
public import IntegralMTBrauer.Defs.C97Interfaces
public import IntegralMTBrauer.C97.C97_Lemma51SequenceBinding

import Mathlib.GroupTheory.QuotientGroup.Finite
import Mathlib.Tactic

namespace IntegralMTBrauer

@[expose] public section

/-! ### Section 5.1 Wire Quotient Conservation & Flag Size-Difference Identity (`v1` lines 2026–2043)

Proves the limiting wire-calculus pushforward functoriality `p_! X = t_! (q_! X)` and flag
kernel-size subtraction identities directly from the `WireOrderSystem` axioms (conservation of
size, cardinality additivity, quotient descent, and pushforward universal property):
1. `wire_pushforward_comp`: for surjective `q : A ↠ B`, surjective `t : B ↠ C`, and surjective
   `p := t ∘ q : A ↠ C`, `pushforward (compHom t q) X = pushforward t (pushforward q X)`.
2. `wire_quotient_kernel_size_sub`:
   `size (kerState (compHom t q) X) - size (kerState q X) = size (kerState t (pushforward q X))`.
3. `wire_quotient_kernel_logCard_sub`:
   `logCard (kerObj (compHom t q)) - logCard (kerObj q) = logCard (kerObj t)`.
4. `wire_quotient_restrict_size_sub` & `wire_quotient_restrict_logCard_sub`:
   exact structural transfer when the subgroup restrictions `restrict incl_big X`,
   `restrict incl_small X`, and `restrict incl_quot (pushforward q X)` are identified with the
   corresponding kernel states `kerState (compHom t q) X`, `kerState q X`, and
   `kerState t (pushforward q X)` via exact `kerObj` equalities. -/

/-- **Pushforward functoriality for composite surjections in `WireOrderSystem`:**
If `q : A ↠ B`, `t : B ↠ C`, and `p := t ∘ q : A ↠ C` are surjective, then
`p_! X = t_! (q_! X)` for every state `X : W.State A`. -/
theorem wire_pushforward_comp (W : WireOrderSystem) {A B C : W.Obj}
    (q : W.Hom A B) (t : W.Hom B C)
    (hq : W.IsSurj q) (ht : W.IsSurj t) (hp : W.IsSurj (W.compHom t q))
    (X : W.State A) :
    W.pushforward (W.compHom t q) X = W.pushforward t (W.pushforward q X) := by
  have hle₁ : W.le (W.pushforward (W.compHom t q) X) (W.pushforward t (W.pushforward q X)) := by
    have harr : W.Arrow (W.compHom t q) X (W.pushforward t (W.pushforward q X)) :=
      W.arrow_comp (W.arrow_pushforward_proj q hq X)
        (W.arrow_pushforward_proj t ht (W.pushforward q X))
    exact (W.arrow_iff_pushforward_le (W.compHom t q) hp X _).mp harr
  have hle₂ : W.le (W.pushforward t (W.pushforward q X)) (W.pushforward (W.compHom t q) X) := by
    have harr : W.Arrow t (W.pushforward q X) (W.pushforward (W.compHom t q) X) :=
      W.arrow_quot_descend q hq t X (W.pushforward (W.compHom t q) X)
        (W.arrow_pushforward_proj (W.compHom t q) hp X)
    exact (W.arrow_iff_pushforward_le t ht (W.pushforward q X) _).mp harr
  exact W.le_antisymm hle₁ hle₂

/-- **Flag kernel-size subtraction from three applications of `WireOrderSystem.size_conservation`:**
For surjective `q : A ↠ B`, `t : B ↠ C`, and `p := t ∘ q : A ↠ C`,
`size (kerState p X) - size (kerState q X) = size (kerState t (pushforward q X))`. -/
theorem wire_quotient_kernel_size_sub (W : WireOrderSystem) {A B C : W.Obj}
    (q : W.Hom A B) (t : W.Hom B C)
    (hq : W.IsSurj q) (ht : W.IsSurj t) (hp : W.IsSurj (W.compHom t q))
    (X : W.State A) :
    W.size (W.kerState (W.compHom t q) X) - W.size (W.kerState q X) =
      W.size (W.kerState t (W.pushforward q X)) := by
  have h1 := W.size_conservation (W.compHom t q) hp X
  have h2 := W.size_conservation q hq X
  have h3 := W.size_conservation t ht (W.pushforward q X)
  rw [wire_pushforward_comp W q t hq ht hp X] at h1
  linarith

/-- **Flag kernel log-cardinality subtraction from `WireOrderSystem.logCard_surj`:**
For surjective `q : A ↠ B`, `t : B ↠ C`, and `p := t ∘ q : A ↠ C`,
`logCard (kerObj p) - logCard (kerObj q) = logCard (kerObj t)`. -/
theorem wire_quotient_kernel_logCard_sub (W : WireOrderSystem) {A B C : W.Obj}
    (q : W.Hom A B) (t : W.Hom B C)
    (hq : W.IsSurj q) (ht : W.IsSurj t) (hp : W.IsSurj (W.compHom t q)) :
    W.logCard (W.kerObj (W.compHom t q)) - W.logCard (W.kerObj q) = W.logCard (W.kerObj t) := by
  have h1 := W.logCard_surj (W.compHom t q) hp
  have h2 := W.logCard_surj q hq
  have h3 := W.logCard_surj t ht
  linarith

/-- **Exact structural subgroup-restriction subtraction (`v1` lines 2036–2039):**
When the subgroup restrictions `restrict incl_big X`, `restrict incl_small X`, and
`restrict incl_quot (pushforward q X)` are structurally identified with the kernel states of
`t ∘ q`, `q`, and `t` via exact `kerObj` equalities (`heq_big`, `heq_small`, `heq_quot`),
proves `size (restrict incl_big X) - size (restrict incl_small X) =
size (restrict incl_quot (pushforward q X))`. -/
theorem wire_quotient_restrict_size_sub (W : WireOrderSystem)
    {A B C H_big H_small H_quot : W.Obj}
    (incl_big : W.Hom H_big A) (incl_small : W.Hom H_small A) (incl_quot : W.Hom H_quot B)
    (q : W.Hom A B) (t : W.Hom B C)
    (hq : W.IsSurj q) (ht : W.IsSurj t) (hp : W.IsSurj (W.compHom t q))
    (heq_big : W.kerObj (W.compHom t q) = H_big)
    (heq_small : W.kerObj q = H_small)
    (heq_quot : W.kerObj t = H_quot)
    (X : W.State A)
    (hstate_big : W.restrict incl_big X = heq_big ▸ W.kerState (W.compHom t q) X)
    (hstate_small : W.restrict incl_small X = heq_small ▸ W.kerState q X)
    (hstate_quot : W.restrict incl_quot (W.pushforward q X) =
      heq_quot ▸ W.kerState t (W.pushforward q X)) :
    W.size (W.restrict incl_big X) - W.size (W.restrict incl_small X) =
      W.size (W.restrict incl_quot (W.pushforward q X)) := by
  cases heq_big
  cases heq_small
  cases heq_quot
  rw [hstate_big, hstate_small, hstate_quot]
  exact wire_quotient_kernel_size_sub W q t hq ht hp X

/-- **Exact structural subgroup log-cardinality subtraction:**
Under `kerObj` equalities `heq_big`, `heq_small`, `heq_quot`, proves
`logCard H_big - logCard H_small = logCard H_quot`. -/
theorem wire_quotient_restrict_logCard_sub (W : WireOrderSystem)
    {A B C H_big H_small H_quot : W.Obj}
    (q : W.Hom A B) (t : W.Hom B C)
    (hq : W.IsSurj q) (ht : W.IsSurj t) (hp : W.IsSurj (W.compHom t q))
    (heq_big : W.kerObj (W.compHom t q) = H_big)
    (heq_small : W.kerObj q = H_small)
    (heq_quot : W.kerObj t = H_quot) :
    W.logCard H_big - W.logCard H_small = W.logCard H_quot := by
  cases heq_big
  cases heq_small
  cases heq_quot
  exact wire_quotient_kernel_logCard_sub W q t hq ht hp

/-! #### Finite-Wire Quotient Flag Kernel & Order Compatibility (`v1` lines 2026–2043) -/

/-- **Generic finite-group quotient flag kernel identification (no coprimality needed):**
For any `AddCommGroup A` and subgroups `Δ_emb R' : AddSubgroup A`, setting
`q := QuotientAddGroup.mk' Δ_emb`, `Q' := R'.map q`, `t := QuotientAddGroup.mk' Q'`, and
`p := t.comp q`:
1. `Q'.comap q = Δ_emb ⊔ R'`,
2. `p.ker = Δ_emb ⊔ R'`, `q.ker = Δ_emb`, and `t.ker = Q'`,
3. `q`, `t`, and `p` are all surjective,
4. `Nat.card p.ker = Nat.card q.ker * Nat.card t.ker`. -/
theorem finite_quotient_flag_kernels {A : Type*} [AddCommGroup A]
    (Δ_emb R' : AddSubgroup A) :
    let q := QuotientAddGroup.mk' Δ_emb
    let Q' := R'.map q
    let t := QuotientAddGroup.mk' Q'
    let p := t.comp q
    Q'.comap q = Δ_emb ⊔ R' ∧
    p.ker = Δ_emb ⊔ R' ∧
    q.ker = Δ_emb ∧
    t.ker = Q' ∧
    Function.Surjective q ∧ Function.Surjective t ∧ Function.Surjective p ∧
    Nat.card p.ker = Nat.card q.ker * Nat.card t.ker := by
  intro q Q' t p
  have hq_ker : q.ker = Δ_emb := QuotientAddGroup.ker_mk' Δ_emb
  have ht_ker : t.ker = Q' := QuotientAddGroup.ker_mk' Q'
  have hcomap : Q'.comap q = Δ_emb ⊔ R' := by
    ext x
    simp only [AddSubgroup.mem_comap, Q', AddSubgroup.mem_map, AddSubgroup.mem_sup]
    constructor
    · rintro ⟨r, hr, hqr⟩
      have hsub : x - r ∈ Δ_emb := by
        have h0 : q (x - r) = 0 := by rw [map_sub, hqr, sub_self]
        rwa [← hq_ker, AddMonoidHom.mem_ker]
      exact ⟨x - r, hsub, r, hr, sub_add_cancel x r⟩
    · rintro ⟨δ, hδ, r, hr, rfl⟩
      refine ⟨r, hr, ?_⟩
      have hqδ : q δ = 0 := by rw [← AddMonoidHom.mem_ker, hq_ker]; exact hδ
      rw [map_add, hqδ, zero_add]
  have hp_ker : p.ker = Δ_emb ⊔ R' := by
    ext x
    change t (q x) = 0 ↔ x ∈ Δ_emb ⊔ R'
    rw [← AddMonoidHom.mem_ker, ht_ker]
    exact SetLike.ext_iff.mp hcomap x
  have hq_surj : Function.Surjective q := QuotientAddGroup.mk'_surjective Δ_emb
  have ht_surj : Function.Surjective t := QuotientAddGroup.mk'_surjective Q'
  have hp_surj : Function.Surjective p := ht_surj.comp hq_surj
  -- Exact cardinality product `|Δ_emb ⊔ R'| = |Δ_emb| * |R'.map q|` via first isomorphism theorem
  let f : p.ker →+ t.ker :=
    { toFun := fun x => ⟨q x.1, by
        rw [ht_ker]
        have hx : x.1 ∈ Q'.comap q := by rw [hcomap, ← hp_ker]; exact x.2
        exact hx⟩
      map_zero' := by apply Subtype.ext; simp
      map_add' := fun a b => by apply Subtype.ext; simp }
  have hf_surj : Function.Surjective f := by
    rintro ⟨y, hy⟩
    rw [ht_ker] at hy
    obtain ⟨r, hr, rfl⟩ := hy
    refine ⟨⟨r, ?_⟩, rfl⟩
    rw [hp_ker]
    exact AddSubgroup.mem_sup_right hr
  have hf_ker_card : Nat.card f.ker = Nat.card q.ker := by
    let e : f.ker ≃ q.ker :=
      { toFun := fun x => ⟨x.1.1, by
          have h0 : q x.1.1 = 0 := congrArg Subtype.val x.2
          exact h0⟩
        invFun := fun x => ⟨⟨x.1, by
          rw [hp_ker]
          exact AddSubgroup.mem_sup_left ((SetLike.ext_iff.mp hq_ker x.1).mp x.2)⟩, by
          apply Subtype.ext
          exact x.2⟩
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl }
    exact Nat.card_congr e
  have hcard_mul : Nat.card p.ker = Nat.card q.ker * Nat.card t.ker := by
    have h1 := AddSubgroup.card_mul_index f.ker
    have hidx : f.ker.index = Nat.card t.ker := by
      rw [AddSubgroup.index_eq_card]
      exact Nat.card_congr (QuotientAddGroup.quotientKerEquivOfSurjective f hf_surj).toEquiv
    rw [hidx, hf_ker_card] at h1
    exact h1.symm
  exact ⟨hcomap, hp_ker, hq_ker, ht_ker, hq_surj, ht_surj, hp_surj, hcard_mul⟩

/-- **Concrete `WireAmbient n N` flag kernel & exact order verification (`v1` lines 2026–2043):**
Instantiates `finite_quotient_flag_kernels` on `WireAmbient n N` for `Δ_emb = deltaEmbed hℓN Δ`
and BOTH the reference dyadic subgroup `R = (dyadicAdaptedEmbed hsN b).range` and the translated
subgroup `R' = (dyadicTranslatedEmbed hsN γ b).range` (with `γ_inv * γ = 1 mod 2^s`), proving
all six kernel equalities AND exact finite orders `|Δ_emb ⊔ R| = |Δ_emb| * 2^(2 d s)`,
`|Δ_emb ⊔ R'| = |Δ_emb| * 2^(2 d s)`, `|q(R)| = 2^(2 d s)`, `|q(R')| = 2^(2 d s)`. -/
theorem wireAmbient_flag_kernels_and_orders
    {d n ℓ s N : ℕ} (hN : 0 < N) (hℓN : ℓ ∣ N) (hsN : 2 ^ s ∣ N)
    (hcop : Nat.Coprime (2 ^ s) ℓ)
    (D_adapt : ℕ) (hcop2 : Nat.Coprime D_adapt (2 ^ s))
    (b colVecZ : Fin d → (Fin n → ℤ))
    (hdual : ∀ k j : Fin d,
      Finset.univ.sum (fun i : Fin n => colVecZ k i * b j i) =
        if k = j then (D_adapt : ℤ) else 0)
    (Δ : Submodule (ZMod ℓ) (Fin n → ZMod ℓ))
    (γ γ_inv : Matrix (Fin n) (Fin n) ℤ_[2])
    (hγ_inv : (γ_inv.map (PadicInt.toZModPow s)) * (γ.map (PadicInt.toZModPow s)) = 1) :
    let Δ_emb := deltaEmbed hℓN Δ
    let R_ref := (dyadicAdaptedEmbed hsN b).range
    let R_tr := (dyadicTranslatedEmbed hsN γ b).range
    let q := QuotientAddGroup.mk' Δ_emb
    let t_ref := QuotientAddGroup.mk' (R_ref.map q)
    let t_tr := QuotientAddGroup.mk' (R_tr.map q)
    (t_ref.comp q).ker = Δ_emb ⊔ R_ref ∧
    (t_tr.comp q).ker = Δ_emb ⊔ R_tr ∧
    q.ker = Δ_emb ∧
    t_ref.ker = R_ref.map q ∧
    t_tr.ker = R_tr.map q ∧
    Nat.card t_ref.ker = 2 ^ (2 * d * s) ∧
    Nat.card t_tr.ker = 2 ^ (2 * d * s) ∧
    Nat.card (t_ref.comp q).ker = Nat.card Δ_emb * 2 ^ (2 * d * s) ∧
    Nat.card (t_tr.comp q).ker = Nat.card Δ_emb * 2 ^ (2 * d * s) := by
  intro Δ_emb R_ref R_tr q t_ref t_tr
  have href := finite_quotient_flag_kernels Δ_emb R_ref
  have htr := finite_quotient_flag_kernels Δ_emb R_tr
  have hdy := dyadicAdaptedEmbed_inj_and_card hN hsN D_adapt hcop2 b colVecZ hdual
  have hspl_ref := coprime_torsion_inf_bot_and_quot_equiv Δ_emb R_ref hcop
    (deltaEmbed_torsion hℓN Δ) hdy.2.1
  have hcard_ref : Nat.card t_ref.ker = 2 ^ (2 * d * s) := by
    rw [href.2.2.2.1, hspl_ref.2.2, hdy.2.2]
  -- For `R_tr`: `dyadicTranslatedEmbed hsN γ b` is injective and `2^s`-torsion
  have hs_pos : 0 < 2 ^ s := Nat.pow_pos Nat.zero_lt_two
  have : NeZero (2 ^ s) := ⟨hs_pos.ne'⟩
  have htr_inj : Function.Injective (dyadicTranslatedEmbed hsN γ b) := by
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
      let w : Fin n → ZMod (2 ^ s) := fun r =>
        Finset.univ.sum fun k : Fin d => u k * (b k r : ZMod (2 ^ s))
      have hmulVec0 : (γ.map (PadicInt.toZModPow s)).mulVec w = 0 := by
        ext i
        have hrew : (γ.map (PadicInt.toZModPow s)).mulVec w i =
            Finset.univ.sum fun k : Fin d =>
              u k * PadicInt.toZModPow s (γ.mulVec (fun r => (b k r : ℤ_[2])) i) := by
          simp only [Matrix.mulVec, dotProduct, Matrix.map_apply, w, Finset.mul_sum, map_sum,
            map_mul, map_intCast]
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun r _ => by ring
        rw [hrew]; exact hmod i
      have hw0 : w = 0 := by
        calc w = (1 : Matrix (Fin n) (Fin n) (ZMod (2 ^ s))).mulVec w := (Matrix.one_mulVec w).symm
          _ = ((γ_inv.map (PadicInt.toZModPow s)) * (γ.map (PadicInt.toZModPow s))).mulVec w := by
              rw [hγ_inv]
          _ = (γ_inv.map (PadicInt.toZModPow s)).mulVec ((γ.map (PadicInt.toZModPow s)).mulVec w) :=
              (Matrix.mulVec_mulVec _ _ _).symm
          _ = 0 := by rw [hmulVec0, Matrix.mulVec_zero]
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
  have htr_tor : ∀ y ∈ R_tr, (2 ^ s) • y = 0 := by
    rintro _ ⟨u, rfl⟩
    ext i
    · exact scaleEmbed_nsmul_eq_zero hsN _
    · exact scaleEmbed_nsmul_eq_zero hsN _
  have hspl_tr := coprime_torsion_inf_bot_and_quot_equiv Δ_emb R_tr hcop
    (deltaEmbed_torsion hℓN Δ) htr_tor
  have hcard_tr : Nat.card t_tr.ker = 2 ^ (2 * d * s) := by
    rw [htr.2.2.2.1, hspl_tr.2.2]
    let eR := AddEquiv.ofBijective (dyadicTranslatedEmbed hsN γ b).rangeRestrict
      ⟨fun a b hab => htr_inj (congrArg Subtype.val hab),
       (dyadicTranslatedEmbed hsN γ b).rangeRestrict_surjective⟩
    rw [← Nat.card_congr eR.toEquiv, Nat.card_eq_fintype_card, Fintype.card_prod,
      Fintype.card_fun, ZMod.card, Fintype.card_fin, ← pow_add, ← pow_mul]
    congr 1; ring
  have hcard_big_ref : Nat.card (t_ref.comp q).ker = Nat.card Δ_emb * 2 ^ (2 * d * s) := by
    rw [href.2.2.2.2.2.2.2, href.2.2.1, hcard_ref]
  have hcard_big_tr : Nat.card (t_tr.comp q).ker = Nat.card Δ_emb * 2 ^ (2 * d * s) := by
    rw [htr.2.2.2.2.2.2.2, htr.2.2.1, hcard_tr]
  exact ⟨href.2.1, htr.2.1, href.2.2.1, href.2.2.2.1, htr.2.2.2.1,
    hcard_ref, hcard_tr, hcard_big_ref, hcard_big_tr⟩

end

end IntegralMTBrauer
