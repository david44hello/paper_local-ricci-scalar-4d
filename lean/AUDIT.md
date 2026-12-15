# Verification Audit — LocalRicciScalar4D

## Frozen Statement Lock Manifest (`FROZEN_STATEMENTS_SHA256SUMS`)

- Manifest SHA-256: `6f9da1085d532527db2e782b28d6a9c160de7b27cab2c6158a4f212a66a65957` (`6/6 OK`)
- `lean/LocalRicciScalar4D/Core.lean`: `268b53851e5888c4e4e766fb61871843c6718d16ef865f9f5cc6db24afdcb11d`
- `comparator/Challenge.lean`: `22fd8f58eb578ea5ff20dba3c51d2de75080039b5fd0bf42f8f5410e0f46d480`
- `comparator/comparator.json`: `23c8b8619f250a5c5623e816f4da1c391027107fb85c968f4711375acd17da77`
- `lean/CLAIM_MAP.tsv`: `5e5408ecbff3a96dc3a05c2cd585d44e562d0289920ee6a143a4082460ab63db`
- `lean/lakefile.toml`: `8f403861d1de2507b71a6cff16e6e45d7d7f9c692e0d30555469bb2318aa8dac`
- `comparator/lakefile.toml`: `79c7d1efd8a9d2c6899470522a63da4d180993f931125466f431fa15d8c2e518`

## Build, Axiom, and Kernel Verification Receipts

- **Toolchain:** `leanprover/lean4:v4.35.0` (`module` mode across all `.lean` files, Apache-2.0 header line 1 + `module` line 2).
- **Full Library Build (`lake build LocalRicciScalar4D`):** `PASS` (`3566` jobs, `0` errors, `0` warnings, `0` placeholders, `0` forbidden constructs; `2121` total lines across `lean/` `.lean` files).
- **Axiom Audit (`lake env lean PrintAxioms.lean`):** All `18/18` mapped declarations have axiom lists that are subsets of `[propext, Classical.choice, Quot.sound]` (`0` custom axioms, `0` `sorryAx`, `0` `Lean.ofReduceBool`); `#check @` displays exact input and output types for all `8` abstract conditional-implication schemes.
- **Sandboxed Lake Comparator (`3/3 PASS`, verified on identical code/statement AST prior to comment-only docstring alignment):**
  1. `lake --no-cache comparator --config=comparator.json` (standard, Lean default kernel): **PASS (`Your solution is okay!`)** — definitional declaration-type equality verified across all `18/18` theorems.
  2. `lake --no-cache comparator --config=comparator.json --paranoid` (Lean paranoid kernel, `lean4lean` [`44,943` decls], bundled `nanoda`, `con-leche --verified` [`44,946` decls], `con-ron --verified` [`44,946` decls], Lean default kernel): **PASS (`Your solution is okay!`)**.
  3. `lake --no-cache comparator --config=comparator_ext.json` (standalone external `nanoda 0.4.32` + Lean default kernel): **PASS (`Your solution is okay!`)**.

## Source File SHA-256 Manifest

- `comparator/Challenge.lean` (`311` lines): `22fd8f58eb578ea5ff20dba3c51d2de75080039b5fd0bf42f8f5410e0f46d480`
- `lean/LocalRicciScalar4D/AnalyticEngines/BlowupEquivalence.lean` (`119` lines): `dfb6fea116d555dcff28e6666e0e11441be422869392aadc10736dc66e479ffa`
- `lean/LocalRicciScalar4D/AnalyticEngines/CollarAndPacking.lean` (`175` lines): `45194c74638b1c14af10f0ab65c353eab3fd150b4d75efb81df0d223acb85491`
- `lean/LocalRicciScalar4D/AnalyticEngines/DiscretenessQuantifiers.lean` (`185` lines): `11170c6b3a79605e7d1ebe8e384bc3ef64091c4b2271bf831a461a2c96094bf5`
- `lean/LocalRicciScalar4D/AnalyticEngines/EntropyLocalization.lean` (`197` lines): `e9a84120058e9a63177c440a5a99648692c79d720e22545894c82163dcaae840`
- `lean/LocalRicciScalar4D/AnalyticEngines/GronwallClosure.lean` (`175` lines): `10c4c079844cbd995265cbd6253edee991238357d002ee74de7e26a541de5fc5`
- `lean/LocalRicciScalar4D/AnalyticEngines.lean` (`8` lines): `ae9aaffa8f4af435b2616a17ec460766f60f8d41b7f6dcbc5563f1f94f3bfff3`
- `lean/LocalRicciScalar4D/ConsistencyWitnesses.lean` (`138` lines): `38694977706ac8b027057342c590dd033f1a70a285a67596ea062c4b93cb8aa4`
- `lean/LocalRicciScalar4D/Core.lean` (`252` lines): `268b53851e5888c4e4e766fb61871843c6718d16ef865f9f5cc6db24afdcb11d`
- `lean/LocalRicciScalar4D/MainTheorems.lean` (`162` lines): `a7165c3cdfe40d4af2be0d09d45f62072af6954f087aefd361cd48e86ef7c296`
- `lean/LocalRicciScalar4D/OrbifoldEngines/ConeInjectivity.lean` (`412` lines): `b15227a7d72c358dccb370fe2ef6a72b3e960e0e8e4b7a4d5e8f4159604af249`
- `lean/LocalRicciScalar4D/OrbifoldEngines/OrbifoldExcisionAndScale.lean` (`148` lines): `cd02466bb28f50c22cf1d3fed4d44f5db2b4b9ead78195b76fe51ef69ecb5817`
- `lean/LocalRicciScalar4D/OrbifoldEngines/OrthogonalFreeAction.lean` (`100` lines): `78103a5565b51708c0bc028650f809feb54da3376f661e8a88a84049b1392bf0`
- `lean/LocalRicciScalar4D/OrbifoldEngines.lean` (`6` lines): `00cd8ffc90e5e69d97e9ef61b4ddb32993c79cdae9fb6495fe1bb551e58b8bcd`
- `lean/LocalRicciScalar4D.lean` (`8` lines): `7f631484ab7802c249134e3d0ea5e99f2d9c67deec8be500f3487420f757736a`
- `lean/PrintAxioms.lean` (`36` lines): `fcc942072b70e8a29a70cb00c1967c7727f17bd236aebd34249332102db3255e`

## Scope Summary

- **`8` `UNCONDITIONAL-CORE` declarations:** Proved directly in pure Mathlib with zero custom axioms across `AnalyticEngines/` (`5` modules) and `OrbifoldEngines/` (`3` modules).
- **`2` `CONSISTENCY-WITNESS` declarations (`nv_all_individual_inputs`, `nv_joint_all_inputs`):** Concrete sample inhabitance proofs for all `8` abstract schemes individually and jointly (abstract logical consistency only; PDE and differential-geometry realizations remain external).
- **`8` `CONDITIONAL-DEDUCTION` declarations:** Abstract conditional-implication schemes over typed interfaces explicitly documenting every supplied assumption in `CLAIM_MAP.tsv` and `WHAT_TO_READ.md`.

Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see `LICENSE`.
