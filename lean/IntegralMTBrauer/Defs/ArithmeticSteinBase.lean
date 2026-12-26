-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import Mathlib.AlgebraicGeometry.FunctionField
public import Mathlib.AlgebraicGeometry.Morphisms.Flat
public import Mathlib.AlgebraicGeometry.Morphisms.Proper
public import Mathlib.AlgebraicGeometry.Morphisms.UniversallyClosed
public import Mathlib.NumberTheory.NumberField.Basic
public import Mathlib.NumberTheory.Zsqrtd.GaussianInt
public import Mathlib.RingTheory.DedekindDomain.Basic

namespace IntegralMTBrauer

@[expose] public section

open CategoryTheory AlgebraicGeometry Opposite

/-! ### Section 7.2 Pure Scheme Definitions for the Arithmetic Stein Base (`v1` lines 2637--2668)

100% pure definition layer with ZERO project proof imports (Mathlib only), suitable for direct
import into statement and challenge interfaces:

1. `algebraicConstantsField Y := integralClosure ℚ Y.functionField` (with `Field` instance) and
   `algebraicConstantsRingOfIntegers Y := integralClosure ℤ (algebraicConstantsField Y)`.
2. `steinBaseScheme Y := Spec (CommRingCat.of 𝒪_F)` and `steinMapOfEquiv Y eΓ : Y ⟶ Spec 𝒪_F`
   for any ring equivalence `eΓ : Γ(Y, ⊤) ≃+* 𝒪_F` (keeping `Defs/ArithmeticSteinBase.lean`
   completely proof-free; `C97_ArithmeticSteinBaseBridge.lean` constructs the canonical equivalence
   `globalSectionsEquivRingOfIntegers` and specializes `steinMapOfEquiv` to it).
3. `ArithmeticBrauerSchemeInput`: scheme-backed Section 7.2 input structure replacing the abstract
   topological/stalk fields with an actual proper normal integral `Scheme` `Y`, separated `P`, and
   open immersion `ι : Y ⟶ P` over `Spec ℤ`. Its `hQin_exact_subquotient` premise quantifies over
   `eΓ : Γ(Y, ⊤) ≃+* 𝒪_F`, takes BOTH `IsProper (steinMapOfEquiv Y eΓ)` and
   `Flat (steinMapOfEquiv Y eΓ)` (alongside `IsClopen (Set.range ι)`), and allows a subgroup
   `S_sub : AddSubgroup Sha` as source of `π : S_sub →+ Q` (capturing the needed finiteness
   consequence of Qin p. 3's two-sided subquotient almost-isomorphism). -/

/-- Helper instance: on any nonempty scheme `Y`, the top open `(⊤ : Y.Opens)` is nonempty. -/
instance instNonemptyTopOpens (Y : Scheme.{0}) [Nonempty Y] : Nonempty (⊤ : Y.Opens) :=
  ⟨⟨Nonempty.some inferInstance, trivial⟩⟩

/-- The field of algebraic constants `F` in the function field `K(Y)`, defined as the integral
closure of `ℚ` in `Y.functionField` (`v1` line 2648). -/
noncomputable abbrev algebraicConstantsField (Y : Scheme.{0}) [IsIntegral Y]
    [CharZero Y.functionField] : Subalgebra ℚ Y.functionField :=
  integralClosure ℚ Y.functionField

/-- `algebraicConstantsField Y` is a field (every element algebraic over `ℚ` inside the field
`Y.functionField` has its inverse in the integral closure of `ℚ`). -/
noncomputable instance instFieldAlgebraicConstantsField (Y : Scheme.{0}) [IsIntegral Y]
    [CharZero Y.functionField] : Field (algebraicConstantsField Y) :=
  (isField_of_isIntegral_of_isField' (R := ℚ) (S := algebraicConstantsField Y)
    (Field.toIsField ℚ)).toField

/-- The ring of integers `𝒪_F := integralClosure ℤ F` of the algebraic constants field
`F = algebraicConstantsField Y` (`v1` line 2649). -/
noncomputable abbrev algebraicConstantsRingOfIntegers (Y : Scheme.{0}) [IsIntegral Y]
    [CharZero Y.functionField] : Type :=
  integralClosure ℤ (algebraicConstantsField Y)

/-- The Stein-base scheme `Spec (CommRingCat.of 𝒪_F)` (`v1` line 2649). -/
noncomputable def steinBaseScheme (Y : Scheme.{0}) [IsIntegral Y] [CharZero Y.functionField] :
    Scheme.{0} :=
  Spec (CommRingCat.of (algebraicConstantsRingOfIntegers Y))

/-- The Stein morphism `Y ⟶ Spec (CommRingCat.of 𝒪_F)` induced by a ring isomorphism
`eΓ : Γ(Y, ⊤) ≃+* 𝒪_F` (`Spec` reverses arrows, so `eΓ.symm : 𝒪_F ≃+* Γ(Y, ⊤)` induces
`Y.toSpecΓ ≫ Spec.map eΓ.symm`). -/
noncomputable def steinMapOfEquiv
    (Y : Scheme.{0}) [IsIntegral Y] [CharZero Y.functionField]
    (eΓ : Γ(Y, ⊤) ≃+* algebraicConstantsRingOfIntegers Y) :
    Y ⟶ steinBaseScheme Y :=
  Y.toSpecΓ ≫ Spec.map (CommRingCat.ofHom eΓ.symm.toRingHom)

/-- **Scheme-Backed Arithmetic Brauer Input (`v1` Section 7.2):**
Replaces the 9 abstract topological/stalk fields (`StalkIdx`, `SteinBase`, `StalkDom`, `hStein_inj`,
`YTop`, `PTop`, `openImm`, `hopenImm_open`, `hopenImm_closed`) of `ArithmeticBrauerFromAlterationInput`
with an ACTUAL proper normal integral `Scheme` `Y`, separated `P`, and open immersion `ι : Y ⟶ P`
over `Spec ℤ`.

- In `C97_ArithmeticSteinBaseBridge.lean`, Lean derives the canonical ring equivalence
  `eΓ := globalSectionsEquivRingOfIntegers Y π_Y hNorm : Γ(Y, ⊤) ≃+* 𝒪_F`, proves
  `IsProper (steinMapOfEquiv Y eΓ)`, `Flat (steinMapOfEquiv Y eΓ)`, `IsClopen (Set.range ι)`,
  `IsClosedImmersion ι`, and `IsClosedImmersion (Y ⟶ P ×_{Spec ℤ} Spec 𝒪_F)` directly on `Scheme`,
  and passes the proved properness, flatness, and clopenness into `hQin_exact_subquotient`.
- **Qin p. 3 Subgroup Source & Scope Qualification:** `hQin_exact_subquotient` allows a subgroup
  `S_sub : AddSubgroup Sha` as the source of `π : S_sub →+ Q` (`Function.Surjective π`); this
  captures the needed finiteness consequence of Qin p. 3's two-sided subquotient almost-isomorphism
  (without encoding the entire almost-isomorphism). It remains an external theorem input that also
  packages Qin p. 3 Theorem 1.2's remaining unformalized geometric hypotheses and identifications:
  regularity of the total space `Y`, projectivity and geometric connectedness of the generic fiber
  of `steinMapOfEquiv Y eΓ` over the number field `F`, and the cohomological identification tying
  the alteration `Y → X` and the abstract abelian groups (`BrX`, `BrY`, `Sha`, `BrGeomInvY`) to `Y`.
  Likewise `hQin_prop_2_2` and `hSha_finite` remain external arithmetic inputs. -/
structure ArithmeticBrauerSchemeInput where
  Y : Scheme.{0}
  instIntegralY : IsIntegral Y
  instCharZeroY : CharZero Y.functionField
  P : Scheme.{0}
  π_Y : Y ⟶ Spec (CommRingCat.of ℤ)
  instProperY : IsProper π_Y
  π_P : P ⟶ Spec (CommRingCat.of ℤ)
  instSepP : IsSeparated π_P
  ι : Y ⟶ P
  instOpenImm : IsOpenImmersion ι
  hcomm : ι ≫ π_P = π_Y
  hNorm : ∀ U : Y.Opens, IsAffineOpen U → IsIntegrallyClosed Γ(Y, U)
  instDedekindROI :
    letI := instIntegralY
    letI := instCharZeroY
    IsDedekindDomain (algebraicConstantsRingOfIntegers Y)
  BrX : Type
  instAddCommGroupX : AddCommGroup BrX
  BrY : Type
  instAddCommGroupY : AddCommGroup BrY
  BrKX : Type
  instAddCommGroupKX : AddCommGroup BrKX
  BrKY : Type
  instAddCommGroupKY : AddCommGroup BrKY
  Sha : Type
  instAddCommGroupSha : AddCommGroup Sha
  BrGeomInvY : Type
  instAddCommGroupGeomY : AddCommGroup BrGeomInvY
  pullback :
    letI := instAddCommGroupX
    letI := instAddCommGroupY
    BrX →+ BrY
  ιX :
    letI := instAddCommGroupX
    letI := instAddCommGroupKX
    BrX →+ BrKX
  hιX_inj : Function.Injective ιX
  ιY :
    letI := instAddCommGroupY
    letI := instAddCommGroupKY
    BrY →+ BrKY
  gres :
    letI := instAddCommGroupKX
    letI := instAddCommGroupKY
    BrKX →+ BrKY
  cor :
    letI := instAddCommGroupKX
    letI := instAddCommGroupKY
    BrKY →+ BrKX
  hcomm_generic : ∀ x : BrX, ιY (pullback x) = gres (ιX x)
  alterationDeg : ℕ
  halterationDeg_pos : 0 < alterationDeg
  hcor_gres :
    letI := instAddCommGroupKX
    ∀ g : BrKX, cor (gres g) = alterationDeg • g
  hQin_prop_2_2 :
    letI := instAddCommGroupX
    ∀ p : ℕ, Nat.Prime p → Finite { x : BrX // p • x = 0 }
  qinBeta :
    letI := instAddCommGroupY
    letI := instAddCommGroupGeomY
    BrY →+ BrGeomInvY
  hQin_exact_subquotient :
    letI := instIntegralY
    letI := instCharZeroY
    ∀ (eΓ : Γ(Y, ⊤) ≃+* algebraicConstantsRingOfIntegers Y),
      IsProper (steinMapOfEquiv Y eΓ) →
      Flat (steinMapOfEquiv Y eΓ) →
      IsClopen (Set.range ι) →
      letI := instAddCommGroupSha
      letI := instAddCommGroupY
      letI := instAddCommGroupGeomY
      ∃ (K₁ K₂ : AddSubgroup BrY)
        (S_sub : AddSubgroup Sha)
        (Q : Type) (_ : AddCommGroup Q)
        (π : ↥S_sub →+ Q) (ψ : ↥K₂ →+ Q),
        K₁ ≤ K₂ ∧
        K₂ ≤ qinBeta.ker ∧
        Finite K₁ ∧
        (∃ S : Finset BrY, ∀ y : BrY, qinBeta y = 0 → ∃ s ∈ S, y - s ∈ K₂) ∧
        Function.Surjective π ∧
        ∀ x y : ↥K₂, ψ x = ψ y → (x : BrY) - (y : BrY) ∈ K₁
  hSha_finite : Finite Sha

end

end IntegralMTBrauer
