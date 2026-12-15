# LocalRicciScalar4D (Lean 4)

Lean `v4.35.0` (`module` mode) formalization of the unconditional analytic, metric-topological, measure-theoretic, and four-dimensional orthogonal-group core engines and abstract conditional-implication deductions for *Local Scalar-Curvature Bounds Force Smooth Extension in Four-Dimensional Ricci Flow*.

## Quick Reproduction

```sh
lake build LocalRicciScalar4D
lake env lean PrintAxioms.lean
```

All 18 mapped declarations in `CLAIM_MAP.tsv` build with zero errors, zero warnings, zero `sorry`, and axiom lists that are subsets of Lean's three standard axioms (`propext`, `Classical.choice`, `Quot.sound`).

See `WHAT_TO_READ.md` for a guided tour, `CLAIM_MAP.tsv` for exact declaration-to-paper mapping, and `AUDIT.md` for the verification record and SHA-256 manifest.

Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see `LICENSE`.
