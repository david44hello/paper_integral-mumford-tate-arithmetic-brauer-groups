# Lake Comparator Configuration

This directory contains `Challenge.lean` and `comparator.json` for independent statement-to-proof checking of all 22 exported theorems (4 foundational bridge theorems + 18 underlying proof-engine statements, numbered as in version 2 of the paper, with `8` and `9` in declaration names aliasing Appendices A and B) with `lake comparator`.

The Comparator challenge imports shared definition and interface modules (`P202Foundations` and `IntegralMTBrauer/Defs/`), including foundational constructions, supporting proofs, and witnesses. It does not import the project's solution modules (`Proofs/`, `C97/`, `Paper/Statements.lean`, `FoundationsBridge.lean`). Comparator checks the 22 exported statements relative to these shared dependencies.

To run standard and paranoid comparator checks, copy `P202Foundations/`, `P202Foundations.lean`, `IntegralMTBrauer/`, `IntegralMTBrauer.lean`, `lean-toolchain`, and `lake-manifest.json` from `lean/` alongside `Challenge.lean`, `comparator.json`, and `lakefile.toml` from `comparator/` into a single fresh flat staging directory (with `.lake/packages` copied or hard-linked from the pinned Mathlib pool), then run from inside that flat staging directory:

```bash
lake --no-cache build P202Foundations Challenge IntegralMTBrauer
lake comparator --config=comparator.json
lake comparator --paranoid --config=comparator.json
```

To run with a standalone external `nanoda` kernel binary (for example, `nanoda 0.4.32`), copy `comparator.json` in the staging directory, set `"enable_nanoda": false`, and supply `"external_kernels": {"nanoda": ["/path/to/nanoda_bin"]}`.

Copyright (C) Dave Goel 2026–now. Licensed under the Apache License 2.0; see `../LICENSE`.
