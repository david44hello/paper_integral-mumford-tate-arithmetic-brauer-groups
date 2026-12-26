<!-- LIVE-LINKS-START -->
**Checked by two separate proof checkers: Lean 4 and nanoda. Statements compared with Comparator.**

The formal deductions corresponding to the main theorems of the paper are proved, given cited theorems from the literature and unformalized geometric, analytic, and cohomological bridge steps of this paper's own proof (listed below; zero custom Lean axioms). Lemma A.1 (`lem_8_1_tame_action`) and selected foundational and interface-consistency witnesses are unconditional.

| Check | What it tells the reader | Result |
| --- | --- | --- |
| Lean 4 | the proofs follow from the stated hypotheses under Lean's standard axioms | passed |
| nanoda | an independent proof checker re-verified the exported proofs | passed |
| Comparator | the theorems that are proved are exactly the ones we state | passed |

Blog & proof news: https://mathpreprints.org/u/davegoel/lean/repo/paper_integral-mumford-tate-arithmetic-brauer-groups/
<!-- LIVE-LINKS-END -->

# Lean 4 Formalization: The Integral Mumford–Tate Conjecture Holds Across All Primes; Arithmetic Brauer Groups Are Finite

Theorem numbers as in version 2 of the paper.

In Lean declaration names, `8` and `9` are sequential repository aliases for Appendices A and B, and Theorem 1.2 is split into geometric and arithmetic declarations.

The paper's link is on the [front page of this repository](https://github.com/david44hello/paper_integral-mumford-tate-arithmetic-brauer-groups).

## What Is Proved and What Is Assumed

This repository contains Lean 4 (`v4.35.0`, Mathlib `56a005855ea17e0b0958f73ec801ae140b0a1679`) formalizations of foundational objects and conditional mathematical deductions corresponding to version 2 of the paper, with zero custom Lean axioms (every exported theorem depends only on Lean's three standard axioms).

### Unconditional Results (No External Mathematical Input Structures)
- **Foundational objects and witnesses (`P202Foundations/`):** Finitely generated subfields of `ℂ`, smooth projective varieties over `K`, complex points with analytic topology, pure and multi-weight rational Hodge structures, the Hopf-ideal Mumford–Tate point subgroup `M(R)` (proved to be a subgroup of `GL_n(R)` for every `ℚ`-algebra `R`; formulated on the raw matrix-and-inverse polynomial algebra before quotienting by `XY = YX = I`) and its `ℤ_ℓ`-points `M(ℤ_ℓ)`, the étale sheaf `𝔾ₘ`, the cohomological Brauer group `H²(X_ét, 𝔾ₘ)` with a proved `Gal(K̄/K)`-action (`instDistribMulActionGaloisBrauer`) on `Br(X_{K̄})`, regular integral schemes proper and flat over `Spec ℤ`, the Gauss-norm completion of `K(t)` (`WithGaussNorm`, `GaussFunctionField`), and ten unconditional example witnesses (`P202Foundations.witness_*`).
- **Lemma A.1 (`IntegralMTBrauer.lem_8_1_tame_action`, Appendix A.2):** Faithful unconditional proof from Mathlib alone that for distinct primes `p ≠ ℓ` and any `p`-subgroup `P ≤ GL_n(𝔽_ℓ)`, the prime-to-`p` part of `|normalizerAutImage P|` is at most `C_n = n! ((n!)^2)!`.
- **Interface consistency witnesses (`IntegralMTBrauer.nonvacuity_witnesses`):** Fourteen explicit consistency clauses for selected proof-engine interfaces, including degenerate and synthetic instances; these do not establish existence of the four foundational realization inputs (`RealTheorem11Input`, `RealGeometricBrauerInput`, `RealArithmeticBrauerInput`, `RealGaussFieldInput`), construct a positive-rank geometric cohomology family, or compute `Br(Spec ℤ[i])`.

### Conditional Deductions (`PROVED GIVEN` Explicit Typed Input Structures)
The remaining results are formal deductions from explicit typed input structures (zero `axiom` declarations anywhere in the repository). The cited external results and unformalized bridge steps listed below are not formalized in Lean. These inputs combine cited theorems from the literature with supplied geometric and cohomological realizations, analytic estimates, specialization and comparison data, and compatibility conditions whose construction from the printed hypotheses has not been formalized in Lean:

1. **Theorem 1.1 (`thm_1_1_on_foundations`, `thm_1_1_integral_mumford_tate_combined`, `thm_1_1_1_integral_mumford_tate_local_index`, `thm_1_1_2_residual_equations`, `thm_1_1_3_residual_semisimplicity`) and Section 5 (`sec_5_integral_index_from_residual_equations`):**
   - **Individual local indices only:** Every local-index statement asserts, at each prime `ℓ`, containment `Γ_ℓ ≤ M(ℤ_ℓ)`, `FiniteIndex`, `0 < index`, and a single uniform bound `index ≤ B` independent of `ℓ`. No assertion of finite index in the infinite product is made.
   - **Proved in Lean:** Construction of one finite Galois intermediate field `K' = commonExtField ...` via `InfiniteGalois` (returned as a finite extension `FiniteDimensional K.K K'` in `thm_1_1_on_foundations`, matching version 2 Theorem 1.1), unconditional bridge `sharedRationalModelOfMT` from the Hopf-ideal Mumford–Tate group to `SharedRationalModel`, Section 5.1 good-prime torus deductions, affine Bézout, Witt-lift reduction feeding the supplied complex Jordan bound, exceptional-prime local `p`-adic Lie openness (including `ℓ = 2`), Section 5.2 log membership/span/invariant-form vanishing, formal Jacobian + commutator fiber bound, inductive congruence lifting, Section 5.3 congruence closure, rational semisimple algebra PID lattice + regular-trace Gram determinant nonvanishing + Noetherian mod-`ℓ` lifts (using `fg` and degree-1 residual equations alongside `alg`), and transfer to `ThmMainGeometricConclusion` for a supplied `GeometricCohomologyRealization`.
   - **Explicit inputs (`RealTheorem11Input`, `Theorem11GaloisFieldExtensionInput`, `TorusQuotientInputC97`, `SemisimpleReductionInputFromTangentAndBezout`, `SemisimpleAlgebraInputFromSmithProj`):** Cited version 2 inputs (Barez Theorems A and B and specialization, Goel dyadic comparison at `2`, archived all-prime affine monodromy identity, Abdulali CM realization, Cadoret–Moonen Theorem A(i), complex Jordan theorem) and the formalization's Hopf-ideal comparison assumption `CartierNullstellensatzMT` (Cartier reducedness + Hilbert's Nullstellensatz over `ℂ`), together with unformalized geometric and cohomological bridges (identifying `GeometricCohomologyRealization` with the canonical geometric Betti–étale and Hodge realizations, `π₁(S)` specialization factorization and Hilbert point selection, reductive integral model existence, CM torus comparison and splitting data, and `p`-adic tangent-Lie / closedness bridge data).
2. **Theorem 1.2, geometric and arithmetic parts (`thm_1_2_1_on_foundations`, `thm_1_2_2_on_foundations`, `thm_1_2_1_geometric_brauer_finiteness`, `thm_1_2_2_arithmetic_brauer_finiteness`):**
   - **Proved in Lean:** Finiteness of the actual cohomological Brauer groups `CohomologicalBrauerGroup X.carrier` and geometric Galois invariants `galoisBrauerInvariants K.K X.hom` (under `instDistribMulActionGaloisBrauer`), whole-quotient large-prime invariant vanishing `(L / ℓ L)^{Γ_ℓ} = 0` via maximal-minor persistence from `W^M = 0`, level-1 Kummer descent, König inverse-limit finiteness, prime-power Bézout splitting, Galois descent, `d`-torsion finiteness, restriction–corestriction degree annihilation, and scheme-level Stein base `Γ(Y, ⊤) ≃+* 𝒪_F`, `IsProper`, `Flat`, and `IsClopen`.
   - **Explicit inputs (`RealGeometricBrauerInput`, `RealArithmeticBrauerInput`, `GeometricBrauerInputC97`, `ArithmeticBrauerSchemeInput`):** Cited results (de Jong alteration existence, Qin Theorem 1.2 and Proposition 2.2, Tate–Shafarevich finiteness) together with supplied compatible Kummer, Lefschetz, and comparison systems (`GeometricBrauerInputC97` and `fg`) and an abstract arithmetic Brauer diagram with a partially realized Stein base (`RealArithmeticBrauerInput`; constructing the alteration morphism, generic fiber identification, `CohomologicalBrauerGroup ar.Y`, and cohomological pullback/corestriction maps remains outside Lean).
3. **Lemma 3.1 (`lem_3_1_on_foundations`, `lem_3_1_gauss_different_bound`) and Proposition 3.2 (`prop_3_2_marked_radius`):**
   - **Proved in Lean:** Finite `p`-subgroup exponent and nilpotency-class bounds (`1 ≤ n`, `p > max(2, n)`), `e₀ → ∞` different limit, Legendre valuation, cofinal piecewise-linear CTT integration, global weighted radius-slope sum, Mathlib `Polynomial.gaussNorm = 1` denominator transfer (`unitGaussNorm = 1` in `lem_3_1_on_foundations`), Hensel étale-sheet lift, shifted-Eisenstein irreducibility and specialized-extension Galois recovery (in `lem_3_1_gauss_different_bound`), Tate-algebra Kummer power-series gluing, and Mathlib `NumberField` initial disks, absolute weights, finite-place and all-places Weil logarithmic height bounds (`NumberField.absLogHeight₁`), Puiseux radius identities, and extension invariance.
   - **Explicit inputs (`RealGaussFieldInput`, `GaussFieldRationalSpecInput`, `MarkedTorsorRadiusInputC97`):** Cited results (Temkin stability, Cohen–Temkin–Trushin slope/skeleton formulas, Abrashkin Theorem 4.5, Hilbert tame action) together with localized étale-sheet specialization data and an abstract marking-extension predicate `MarkingExtends` (quantifying over arbitrary finite Galois extensions of `GaussFunctionField ℂ_p`, actual marked Berkovich torsors, ramification-filtration identification, and geometric torsor descent remain outside Lean).
4. **Theorem 3.3 (`thm_3_3_simultaneous_residues`, `thm_3_3_1_column_arrows`, `thm_3_3_2_row_arrows_cold`), Lemma 4.1 (`lem_4_1_stable_kernel`), Proposition 4.2 (`prop_4_2_residual_equations`), Lemma B.1 (`lem_9_1_mixed_refine`, Appendix B.1), and Lemma B.2 (`lem_9_2_extra_prime_restriction`, Appendix B.2):**
   - **Proved in Lean:** Controlled-translation permutation rank bounds and single-letter-error obstruction, conditional Busemann refinement inequalities, conditional properties of supplied mixed-pad restriction maps and approximants (including fixed-height and monotone moving-height energy truncation, plus separate finite `L_j`-grid carry-truncation, rare-error Shannon entropy, mixed-pad relabeling, and completion estimates), bounded aggregate phase-cost Markov decay, diagonal stage selection, column/row wire arrows and cold tail bounds for supplied column/row families, minimum-dimension odd-`D` small-container descent, finite-to-limiting wire realization, ultrafilter representative quotient-grading pushforward hotness, rational Bézout Frobenius weight-splitting, and off-block polynomial lifting.
   - **Explicit inputs (`WholeWordFactorizedBusemannInput`, `MixedPadMacroFamilyInput`, `V1MixedPadMacroFamilyInput`, `MixedTransportInputC97`, `StableKernelInputFromTorusSeparation`, `ResidualEquationsInputFromSharedModel`):** External companion papers (`A` and `M`) together with supplied limiting rates, supplied restriction map `rho` and macroscopic defect bounds, volume-test/window estimates, packet/wire/quotient-grading realizations, one-sided dyadic spanning and torus-separation data, and Frobenius/Künneth/Poincaré equivariant maps.

See [CLAIM_MAP.tsv](CLAIM_MAP.tsv) for the full theorem-by-theorem mapping and [WHAT_TO_READ.md](WHAT_TO_READ.md) for the mathematical guide to the library.

## Directory Layout

- `P202Foundations/` and `P202Foundations.lean`: Foundational mathematical definitions, supporting constructions/proofs, and ten unconditional witnesses (`F1_VarietiesAndBetti.lean`, `F2_HodgeAndMumfordTate.lean`, `F3_GaloisAndBrauer.lean`, `F4_GaussAndWire.lean`, `F5_MainTheoremStatements.lean`).
- `IntegralMTBrauer/Defs/`: Eleven shared definition and typed interface modules (including `FoundationsBridgeDefs.lean` and supporting interface lemmas; no imports from `Proofs/`, `C97/`, `Paper/Statements.lean`, or `FoundationsBridge.lean`).
- `IntegralMTBrauer/FoundationsBridge.lean`: Conditional proofs of Theorem 1.1, Theorem 1.2 (geometric and arithmetic), and Lemma 3.1 on `P202Foundations` objects.
- `IntegralMTBrauer/Paper/Statements.lean`: All 18 underlying proof-engine statements (version 2 numbering, with `8`/`9` aliasing Appendices A/B).
- `IntegralMTBrauer/Proofs/` and `IntegralMTBrauer/C97/`: Formal proof modules backing the exported statements.
- `IntegralMTBrauer.lean`: Root entry point exporting both `Paper/Statements.lean` and `FoundationsBridge.lean`.
- `PrintAxioms.lean`: Standalone axiom-dependency check for all 33 real-object, witness, and proof-engine declarations.
- `CLAIM_MAP.tsv`, `WHAT_TO_READ.md`: Claim inventory and reader guide.
- `scripts/check.sh`, `scripts/audit.py`: Reproducible build, source scan, and axiom-audit scripts.

## How to Verify

Install [elan](https://github.com/leanprover/elan) (which automatically fetches the pinned toolchain in `lean-toolchain`), then run from this `lean/` directory:

```bash
./scripts/check.sh && lake env lean PrintAxioms.lean
```

Expected output: `PASS Build, source scan and mapped declaration audit.` followed by `#print axioms` output listing only Lean's three standard axioms for all 33 declarations.

For independent statement-to-proof checking against `../comparator/Challenge.lean`, see [../comparator/README.md](../comparator/README.md).

Copyright (C) Dave Goel 2026–now. Licensed under the Apache License 2.0; see `../LICENSE`.
