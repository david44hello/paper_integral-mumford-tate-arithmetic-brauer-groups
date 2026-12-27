# The Integral Mumford-Tate Conjecture Holds Across All Primes; Arithmetic Brauer Groups Are Finite

**Author:** Dave Goel ([ORCID 0009-0008-7568-1943](https://orcid.org/0009-0008-7568-1943))  
**Version:** `v3` (2026-12-27)  
**Permanent record:** https://mathpreprints.org/OFZYG.PKUCT  
**Preprint (Zenodo, v3):** https://doi.org/10.5281/zenodo.25680277  
**All versions (Zenodo):** https://doi.org/10.5281/zenodo.25458406

## Abstract

For every fixed finite collection of smooth projective varieties and cohomological degrees over a finitely generated field of characteristic zero, we establish the integral Mumford–Tate conjecture in the sense of uniform local indices. Starting from the rational Mumford–Tate comparison and arithmetic tensor geometry, we prove that after a single finite field extension, the indices of the l-adic Galois images in the integral points of the joint Mumford–Tate group are bounded independently of the prime l (with no assertion of finite index in the infinite adelic product). Over the same finite extension, up to each fixed total-degree bound and for every sufficiently large prime l, the polynomial equations over F_l in matrix and inverse matrix entries satisfied by the reduced Galois image are exactly the reductions of the integral polynomial equations of the Mumford–Tate group. As consequences, the mod-l Galois representations over this extension are semisimple for all sufficiently large primes, and for any smooth projective variety over the original field only finitely many classes in the geometric Brauer group are Galois-invariant. Combining this geometric finiteness with de Jong's alteration theorem, Qin's exact sequence up to finite groups, and Tate–Shafarevich finiteness over number fields, we prove that the cohomological Brauer group is finite for every regular integral scheme proper and flat over Z. The proof compares the orbit of a small-height rational subspace at the fixed auxiliary prime 2 with a Galois-stable residual relation space at a varying odd prime.

## Lean 4 Verification

Lean source link (when available): https://github.com/david44hello/paper_integral-mumford-tate-arithmetic-brauer-groups/tree/main/lean

## Contents

- `paper/integral_mumford_tate_arithmetic_brauer_groups_v3.pdf`: the paper (v3, 38 pages).
- `paper/integral_mumford_tate_arithmetic_brauer_groups_v3.tex`: its LaTeX source.
- `paper/figures/fig1_local_index_landscape.pdf, paper/figures/fig2_two_prime_mechanism.pdf`: the figures.
- `lean/` and `comparator/`: the Lean 4 formalization.
- `SHA256SUMS`: checksums of the files.

Earlier versions remain available at their tags.

## License

- The paper (`paper/`): Copyright (C) Dave Goel 2026–now. All rights reserved.
- The Lean 4 files and the documentation of this repository: Copyright (C) Dave Goel 2026–now. Apache License, Version 2.0.

<!-- TIMESTAMP_PROOFS_START -->
## Cryptographic Timestamp Proofs

Independent RFC 3161 and OpenTimestamps (Bitcoin blockchain) cryptographic timestamp proofs for each public release:

- **`v1`** — [`timestamps/v1/TIMESTAMP_PROOF.md`](https://github.com/david44hello/paper_integral-mumford-tate-arithmetic-brauer-groups/blob/main/timestamps/v1/TIMESTAMP_PROOF.md) | signed manifest [`timestamps/v1/SHA256SUMS.txt`](https://github.com/david44hello/paper_integral-mumford-tate-arithmetic-brauer-groups/blob/main/timestamps/v1/SHA256SUMS.txt) (3 files: PDF, source archive) | RFC 3161 (DigiCert): `2026-12-20 17:31:43 UTC` (verified) | Bitcoin (OpenTimestamps): **Confirmed in Bitcoin block #980959** (`2026-12-20 17:44:32 UTC`)
- **`v2`** — [`timestamps/v2/TIMESTAMP_PROOF.md`](https://github.com/david44hello/paper_integral-mumford-tate-arithmetic-brauer-groups/blob/main/timestamps/v2/TIMESTAMP_PROOF.md) | signed manifest [`timestamps/v2/SHA256SUMS.txt`](https://github.com/david44hello/paper_integral-mumford-tate-arithmetic-brauer-groups/blob/main/timestamps/v2/SHA256SUMS.txt) (3 files: PDF, TeX source, source archive) | RFC 3161 (DigiCert): `2026-12-24 17:24:14 UTC` (verified) | Bitcoin (OpenTimestamps): **Confirmed in Bitcoin block #981465** (`2026-12-24 19:41:33 UTC`)
- **`v3`** — [`timestamps/v3/TIMESTAMP_PROOF.md`](https://github.com/david44hello/paper_integral-mumford-tate-arithmetic-brauer-groups/blob/main/timestamps/v3/TIMESTAMP_PROOF.md) | signed manifest [`timestamps/v3/SHA256SUMS.txt`](https://github.com/david44hello/paper_integral-mumford-tate-arithmetic-brauer-groups/blob/main/timestamps/v3/SHA256SUMS.txt) (3 files: PDF, TeX source, source archive) | RFC 3161 (DigiCert): `2026-12-27 09:25:23 UTC` (verified) | Bitcoin (OpenTimestamps): **Confirmed in Bitcoin block #981820** (`2026-12-27 09:37:34 UTC`)

Each proof certifies its own signed `timestamps/<version>/SHA256SUMS.txt` manifest (distinct from any repository root `SHA256SUMS` file), listing the exact files covered by that release timestamp.

*Verify independently:* drag any `.ots` file together with its certified file onto [opentimestamps.org](https://opentimestamps.org), or verify any `.tsr` file with `openssl ts -verify`.
<!-- TIMESTAMP_PROOFS_END -->
