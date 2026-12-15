# LocalRicciScalar4DTauCeti (Lean 4)

Portable Lean `v4.35.0` (`module` mode) companion package built on `TauCeti` (pinned to commit `040e460d13a512f97280ca701265d75f71114490`) accompanying *Local Scalar-Curvature Bounds Force Smooth Extension in Four-Dimensional Ricci Flow*.

## Quick Reproduction

```sh
lake build LocalRicciScalar4DTauCeti
lake env lean PrintAxioms.lean
lake env leanchecker --verbose LocalRicciScalar4DTauCeti
```

All `32` mapped theorems in `CLAIM_MAP.tsv` (plus `5` public definitions `rmNormSq`, `ricNormSq`, `ricTracelessNormSq`, `rmRicRicContraction`, `diracW1`) build with zero errors, zero warnings, zero `sorry`, and axiom lists that are subsets of Lean's three standard axioms (`propext`, `Classical.choice`, `Quot.sound`).

See `CLAIM_MAP.tsv` for exact declaration-to-paper mapping and `AUDIT.md` for the verification record and SHA-256 manifest.

Copyright (C) Dave Goel 2026–now. Licensed under the Apache License 2.0; see `LICENSE`.
