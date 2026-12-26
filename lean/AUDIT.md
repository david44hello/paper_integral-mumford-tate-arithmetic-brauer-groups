# Kernel axiom audit

Lean reported dependencies for 22 distinct declarations in 22 mapped rows of CLAIM_MAP.tsv. Rows without a declaration: 0.

The permitted kernel axioms are `propext`, `Classical.choice` and `Quot.sound`. CLAIM_MAP.tsv describes the scope of each statement.

| Lean declaration | CLAIM_MAP.tsv lines | Kernel axioms |
| --- | --- | --- |
| `IntegralMTBrauer.lem_3_1_gauss_different_bound` | 12 | `Classical.choice`, `Quot.sound`, `propext` |
| `IntegralMTBrauer.lem_3_1_on_foundations` | 5 | `Classical.choice`, `Quot.sound`, `propext` |
| `IntegralMTBrauer.lem_4_1_stable_kernel` | 17 | `Classical.choice`, `Quot.sound`, `propext` |
| `IntegralMTBrauer.lem_8_1_tame_action` | 20 | `Classical.choice`, `Quot.sound`, `propext` |
| `IntegralMTBrauer.lem_9_1_mixed_refine` | 21 | `Classical.choice`, `Quot.sound`, `propext` |
| `IntegralMTBrauer.lem_9_2_extra_prime_restriction` | 22 | `Classical.choice`, `Quot.sound`, `propext` |
| `IntegralMTBrauer.nonvacuity_witnesses` | 23 | `Classical.choice`, `Quot.sound`, `propext` |
| `IntegralMTBrauer.prop_3_2_marked_radius` | 13 | `Classical.choice`, `Quot.sound`, `propext` |
| `IntegralMTBrauer.prop_4_2_residual_equations` | 18 | `Classical.choice`, `Quot.sound`, `propext` |
| `IntegralMTBrauer.sec_5_integral_index_from_residual_equations` | 19 | `Classical.choice`, `Quot.sound`, `propext` |
| `IntegralMTBrauer.thm_1_1_1_integral_mumford_tate_local_index` | 6 | `Classical.choice`, `Quot.sound`, `propext` |
| `IntegralMTBrauer.thm_1_1_2_residual_equations` | 7 | `Classical.choice`, `Quot.sound`, `propext` |
| `IntegralMTBrauer.thm_1_1_3_residual_semisimplicity` | 8 | `Classical.choice`, `Quot.sound`, `propext` |
| `IntegralMTBrauer.thm_1_1_integral_mumford_tate_combined` | 9 | `Classical.choice`, `Quot.sound`, `propext` |
| `IntegralMTBrauer.thm_1_1_on_foundations` | 2 | `Classical.choice`, `Quot.sound`, `propext` |
| `IntegralMTBrauer.thm_1_2_1_geometric_brauer_finiteness` | 10 | `Classical.choice`, `Quot.sound`, `propext` |
| `IntegralMTBrauer.thm_1_2_1_on_foundations` | 3 | `Classical.choice`, `Quot.sound`, `propext` |
| `IntegralMTBrauer.thm_1_2_2_arithmetic_brauer_finiteness` | 11 | `Classical.choice`, `Quot.sound`, `propext` |
| `IntegralMTBrauer.thm_1_2_2_on_foundations` | 4 | `Classical.choice`, `Quot.sound`, `propext` |
| `IntegralMTBrauer.thm_3_3_1_column_arrows` | 15 | `Classical.choice`, `Quot.sound`, `propext` |
| `IntegralMTBrauer.thm_3_3_2_row_arrows_cold` | 16 | `Classical.choice`, `Quot.sound`, `propext` |
| `IntegralMTBrauer.thm_3_3_simultaneous_residues` | 14 | `Classical.choice`, `Quot.sound`, `propext` |
