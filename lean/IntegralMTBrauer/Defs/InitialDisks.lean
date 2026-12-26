-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import IntegralMTBrauer.Defs.RadiusAndDifferent
public import Mathlib.NumberTheory.Height.NumberField
public import Mathlib.RingTheory.RamificationInertia.Basic

@[expose] public section

namespace IntegralMTBrauer

open NumberField

/-! ## Section 3.2 Pure Definitions: Initial Disks, Absolute Weights & Puiseux Radius (`v1` lines 665--712)

Pure definitions only (zero proof imports), using Mathlib's actual `NumberField.FinitePlace`
and `NumberField.absLogHeight₁`. -/

/-- Underlying rational prime `p` below a finite place `v` of a number field `F`,
defined as the residue field characteristic `ringChar (𝓞 F ⧸ v.maximalIdeal.asIdeal)`. -/
noncomputable def placePrime {F : Type*} [Field F] [NumberField F]
    (v : FinitePlace F) : ℕ :=
  ringChar (𝓞 F ⧸ v.maximalIdeal.asIdeal)

/-- Local degree `[F_v : ℚ_p] = e_v * f_v` of a finite place `v` of a number field `F`. -/
noncomputable def placeLocalDeg {F : Type*} [Field F] [NumberField F]
    (v : FinitePlace F) : ℕ :=
  v.maximalIdeal.asIdeal.ramificationIdx ℤ * v.maximalIdeal.asIdeal.inertiaDeg ℤ

/-- Absolute weight `n_v = [F_v : ℚ_p] / [F : ℚ]` (`v1` line 673) of a finite place `v`
of a number field `F`. -/
noncomputable def placeWeight {F : Type*} [Field F] [NumberField F]
    (v : FinitePlace F) : ℝ :=
  (placeLocalDeg v : ℝ) / (Module.finrank ℚ F : ℝ)

/-- Paper-normalized nonarchimedean absolute value `|x|_v^{paper} = (v x)^{1 / [F_v : ℚ_p]}`
(`v1` line 672, normalized so `|p|_v^{paper} = p⁻¹`), distinguishing it from Mathlib's raw
`FinitePlace` value `v x` which carries the local degree exponent `e_v * f_v`. -/
noncomputable def paperAbsVal {F : Type*} [Field F] [NumberField F]
    (v : FinitePlace F) (x : F) : ℝ :=
  (v x) ^ ((placeLocalDeg v : ℝ)⁻¹)

open scoped Classical in
/-- Initial disk radius `a_v = min({1} ∪ {|d|_v^{paper} : d ∈ D})` (`v1` line 673) for a finite
set `D : Finset F` of nonzero differences (including `D = ∅`, where `a_v = 1`). -/
noncomputable def initialDiskRadius {F : Type*} [Field F] [NumberField F]
    (D : Finset F) (v : FinitePlace F) : ℝ :=
  (insert (1 : ℝ) (D.image (paperAbsVal v))).min' (Finset.insert_nonempty _ _)

/-- Puiseux convergence radius `R_v = a_v * p_v^{-m₀ * L_{p_v}}` (`v1` line 696) after a fixed
positive integer power substitution `w = t^{m₀}`, with no extra factor `e`. -/
noncomputable def puiseuxRadius {F : Type*} [Field F] [NumberField F]
    (n ℓ cardG m₀ : ℕ) (D : Finset F) (v : FinitePlace F) : ℝ :=
  initialDiskRadius D v *
    ((placePrime v : ℝ) ^ (-((m₀ : ℝ) * radiusLossExponent n ℓ (placePrime v) cardG)))

/-- Archimedean absolute weight `n_v = mult(v) / [F : ℚ]` (`v1` lines 686--687) of an infinite place
`v : NumberField.InfinitePlace F` (`mult(v) = 1` for real places, `2` for complex places). -/
noncomputable def archPlaceWeight {F : Type*} [Field F] [NumberField F]
    (v : InfinitePlace F) : ℝ :=
  (v.mult : ℝ) / (Module.finrank ℚ F : ℝ)

open scoped Classical in
/-- Archimedean initial disk radius `a_{v,∞} = min({1} ∪ {|d|_v : d ∈ D})` (`v1` lines 686--687)
with ordinary absolute values at an infinite place `v : NumberField.InfinitePlace F`
(including `D = ∅`, where `a_{v,∞} = 1`). -/
noncomputable def archInitialDiskRadius {F : Type*} [Field F] [NumberField F]
    (D : Finset F) (v : InfinitePlace F) : ℝ :=
  (insert (1 : ℝ) (D.image (fun d => v d))).min' (Finset.insert_nonempty _ _)

end IntegralMTBrauer
