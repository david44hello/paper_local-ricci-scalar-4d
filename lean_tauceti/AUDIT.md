# Verification Audit — LocalRicciScalar4DTauCeti (`lean_tauceti/`)

## Pinned Dependencies & Toolchain

- **Lean Toolchain:** `leanprover/lean4:v4.35.0` (`module` mode across all `.lean` files, Apache-2.0 header line 1 + `module` line 2).
- **`TauCeti` Dependency:** `https://github.com/TauCetiProject/TauCeti.git`, pinned commit `040e460d13a512f97280ca701265d75f71114490`.
- **Package Configuration & Claim Map SHA-256:**
- `lean_tauceti/lakefile.toml`: `4fbe402d7abb04c5e24fd0dd128274ee60b3e6224c3f9efd981571658b5dbfed`
- `lean_tauceti/lake-manifest.json`: `089de835e752a4314d61c458faea7954ecd726bc70b313cc3615c06041b4df45`
- `lean_tauceti/lean-toolchain`: `ca5f1f601d34c49079e38d7e7041eb0f2a9c227fbc1df0f404820069a052330c`
- `lean_tauceti/CLAIM_MAP.tsv`: `f6607ae2897309dd3119a19f7eed426eb4bde89c18cb5c513d7e18a2b6902b5e`

## Build, Axiom, and Kernel Replay Receipts

- **Full Library Build (`lake build LocalRicciScalar4DTauCeti`):** `PASS` (`3506` jobs, `0` errors, `0` warnings, `0` placeholders, `0` forbidden constructs; `1482` total lines across `lean_tauceti/` `.lean` files).
- **Axiom Audit (`lake env lean PrintAxioms.lean`):** All `32/32` mapped theorems have axiom lists that are subsets of `[propext, Classical.choice, Quot.sound]` (`0` custom axioms, `0` `sorryAx`, `0` `Lean.ofReduceBool`).
- **Kernel Replay (`lake env leanchecker --verbose`):** `PASS` across all `5` modules (`LocalRicciScalar4DTauCeti`, `RiemannianCurvature4D`, `WassersteinCompactness`, `HopfRinowProperness`, `ParabolicDriftBarrier`).

## Source File SHA-256 Manifest

- `lean_tauceti/PrintAxioms.lean` (`44` lines): `17631148113261380b457703ee2adc34c713882b3e72dda1f56a4303a345fbd0`
- `lean_tauceti/LocalRicciScalar4DTauCeti/HopfRinowProperness.lean` (`130` lines): `8c3a5af0da0bce2169c3045440e5d3ca06235402b54fc3a5547b5a9bd4c39c7b`
- `lean_tauceti/LocalRicciScalar4DTauCeti/ParabolicDriftBarrier.lean` (`121` lines): `b525f485fd412303aadea6b469309bd69406121e35f060b411cce3459c868aaa`
- `lean_tauceti/LocalRicciScalar4DTauCeti/RiemannianCurvature4D.lean` (`824` lines): `d35298558a495203e9096865a1261cfcf2d520611da11b0c0cd648abe06cf701`
- `lean_tauceti/LocalRicciScalar4DTauCeti/WassersteinCompactness.lean` (`356` lines): `8a1b1e2793a07be74da41ad069cf58c3292417e096692a863f605f27246265ac`
- `lean_tauceti/LocalRicciScalar4DTauCeti.lean` (`7` lines): `c63b501d4fa78df038a861abaded617520f942d141d2eb13ef5e9be7f5f8bb22`

## Scope Summary

- **`32` mapped `UNCONDITIONAL-CORE` theorems** (plus `5` public definitions `rmNormSq`, `ricNormSq`, `ricTracelessNormSq`, `rmRicRicContraction`, `diracW1`) across `4` modules (`RiemannianCurvature4D.lean` [`12`], `WassersteinCompactness.lean` [`10`], `HopfRinowProperness.lean` [`6`], `ParabolicDriftBarrier.lean` [`4`]): proved directly on top of `TauCeti` (`040e460d`) and Mathlib (`v4.35.0`) with zero `sorry` and zero custom axioms.
- Standalone static smooth-manifold curvature contractions, single-slice proper-space and complete-Riemannian `W₁` compactness, Hopf–Rinow properness/exhaustions/minimizing geodesics, and fixed-domain Euclidean parabolic drift minimum/comparison engines; no full baseline interface input is removed end-to-end by this companion alone (time-dependent Ricci-flow metric evolution, Chern–Gauss–Bonnet integration, Chen's noncompact `-2/t` estimate, inter-slice Gaussian transfer and diagonal extraction, heat-kernel comparison, and orbifold bubble-tree theory remain outside scope).

Copyright (C) Dave Goel 2026–now. Licensed under the Apache License 2.0; see `LICENSE`.
