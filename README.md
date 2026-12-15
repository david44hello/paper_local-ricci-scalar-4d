# Local Scalar-Curvature Bounds Force Smooth Extension in Four-Dimensional Ricci Flow

Preprint manuscript (`v1.12`), standalone pure-Mathlib Lean 4 (`v4.35.0`) formalization (`lean/` + `comparator/`), and additive `TauCeti` Lean 4 companion (`lean_tauceti/`) for:

> **Dave Goel** (ORCID [0009-0008-7568-1943](https://orcid.org/0009-0008-7568-1943)), *Local Scalar-Curvature Bounds Force Smooth Extension in Four-Dimensional Ricci Flow* (December 15, 2026).

---

## Preprint (`paper/` & `figs/`)

- [`paper/Goel_local_ricci_scalar_4d.pdf`](paper/Goel_local_ricci_scalar_4d.pdf) — Preprint PDF (`v1.12`, `48` pages, US Letter).
- [`paper/P_151A_v1.12.tex`](paper/P_151A_v1.12.tex) — Frozen LaTeX source (compiles directly from `paper/` against `../figs/`).
- [`figs/`](figs/) — Figures 1–3 (`fig1_4d_ricci_scalar_landscape.pdf`, `fig2_collar_cgb_localization.pdf`, `fig3_orbifold_stopped_tree.pdf`).

---

## Standalone Pure-Mathlib Lean 4 Verification (`lean/` & `comparator/`)

The standalone pure-Mathlib library (`LocalRicciScalar4D`, Lean `v4.35.0` + Mathlib `v4.35.0`, `module` mode, `16` `.lean` files = `2,432` lines) verifies **`18` checked top-level declarations** against `comparator/Challenge.lean` using `lake comparator` and `nanoda 0.4.32`, with **zero `sorry`**, **zero custom axioms** (only Lean's three standard axioms `propext`, `Classical.choice`, `Quot.sound`), and **zero warnings**:

- **`8` Unconditional Pure-Mathlib Core Engines (`UNCONDITIONAL-CORE`):**
  1. `lem_A1_ims_gradient_and_entropy_localization` — IMS quadratic partition gradient identity, pointwise splitting, Shannon/Gibbs `-log |s|`, and discrete `W`-functional lower bound from the supplied localization inequality.
  2. `thm_2_2_simon_gronwall_ode_and_algebraic_closure` — signed Simon–Young closure Eq. (2.15), differentiable coupled Gronwall ODE sup and truncated `L⁴` dissipation retaining `-F(t)` Eq. (2.20), and exact Chern–Gauss–Bonnet constants `C₁, C₂`.
  3. `prop_B2_volume_packing_compactness_and_collar_barrier` — metric compactness from uniform `ε`-packing, finiteness without accumulation in compact `K`, annulus gap selection, and IVT continuous-time collar barrier.
  4. `thm_2_1_quantifier_chain_and_chebyshev_tightness` — all `7` inequalities of Eq. (2.6), `MeasureTheory` Chebyshev `8/9` concentration, and Markov coupling tightness `2/L + √ε`.
  5. `thm_1_1_1_2_singular_set_equality_and_pseudolocality_gap` — exact singular-set equality `Σ_Rm = Σ_R` promoting `[s, T)` bounds to `[0, T)` via Eq. (1.2) + supplied local transfer, pointed-limit entropy transfer Eqs. (4.9)–(4.11), and pseudolocality blowup contradiction Eqs. (4.14)–(4.15).
  6. `lem_5_1_o4_free_action_in_so4_and_equivariant_vanishing` — `O(4) \ SO(4)` fixed-line theorem, free `S³`-action `⇒ Γ ≤ SO(4)`, and equivariant gauge vector vanishing.
  7. `thm_2_1_so4_orbifold_cone_injectivity_bound` — `2/k ≤ sin(π/k)` and full Hermitian spectral half-displacement bound `(1/2) ‖γ w − w‖ ≥ sin(π/|Γ|) ‖w‖ ≥ 2 e^{-A} ‖w‖` Eq. (2.5) (orbifold quotient-injectivity interpretation remains external).
  8. `lem_5_1_D2_satake_excision_limit_and_ray_avoidance` — eventual `ε ↓ 0` Satake excision limit Eqs. (5.3)–(5.6), Lebesgue avoidance of `N` real centers, and `ENNReal` stopped-radius subadditivity Eq. (D.7).
- **`2` Structural Consistency Witnesses (`CONSISTENCY-WITNESS`):** `nv_all_individual_inputs`, `nv_joint_all_inputs` (abstract logical consistency only).
- **`8` Conditional Abstract Deduction Schemes (`CONDITIONAL-DEDUCTION`):** `thm_2_1`, `thm_2_2`, `thm_1_4`, `thm_3_1`, `thm_1_1`, `thm_1_2`, `lem_5_1`, `thm_1_3` over explicit typed interfaces (`Thm21Input`–`Thm13Input`); Ricci-flow PDE and differential-geometry realizations remain in the paper.

> **Historical source-line note (`v1.12` vs. preserved `lean/CLAIM_MAP.tsv`):** The Lean files under `lean/` and `comparator/` are preserved byte-for-byte as verified; the `paper_lines` column in `lean/CLAIM_MAP.tsv` records pre-polish (`v1.05`) TeX line numbers. Exact `v1.12` TeX (`paper/P_151A_v1.12.tex`) anchors: Theorem 1.1 (`L152`), Theorem 1.2 (`L173`), Theorem 1.3 (`L188`), Theorem 1.4 (`L201`), Theorem 2.1 (`L262`), Theorem 2.2 (`L406`), Eq. (2.15) (`L450`), Theorem 3.1 (`L502`), Prop. A.1 (`L911`), Prop. B.2 (`L1106`), Prop. B.3 (`L1201`), Prop. C.3 (`L1457`), Eq. (D.7) (`L1608`), Prop. D.3 (`L1746`).

---

## Additive `TauCeti` Lean 4 Companion (`lean_tauceti/`)

Built on Lean `v4.35.0` and pinned `TauCeti` (`040e460d13a512f97280ca701265d75f71114490`), `lean_tauceti/` (`LocalRicciScalar4DTauCeti`, `1,482` Lean lines) proves **`32` unconditional `PROVED` theorems** plus **`5` public definitions** (`0` conditional schemes, `0` `sorry`, `0` custom axioms, `0` warnings) across four modules:

- `RiemannianCurvature4D.lean` (`12` theorems + `4` public `@[expose]` defs): orthonormal-basis independence of `rmNormSq`, `ricNormSq`, `ricTracelessNormSq`, and `rmRicRicContraction`; `|Ric|² ≤ (n − 1) |Rm|²` (`3 |Rm|²` / `4 |Rm|²` in 4D), `|Ric|² = |Ric∘|² + R²/n`, signed Simon–Young & Eq. (2.15) on smooth manifolds, and 4D pointwise constant-curvature evaluation.
- `WassersteinCompactness.lean` (`10` theorems + `1` public def `diracW1`): `W₁` isometry, anchor triangle & spatial-ball bounds, Markov tails, and single-slice `ProperSpace` `W₁` + narrow compactness.
- `HopfRinowProperness.lean` (`6` theorems): Hopf–Rinow properness, compact exhaustions, minimizing geodesics, and single-slice complete-Riemannian `W₁` compactness.
- `ParabolicDriftBarrier.lean` (`4` theorems): fixed compact Euclidean-cylinder parabolic drift minimum, comparison, and uniqueness principles.

*Additive companion boundary:* `lean_tauceti/` does not discharge any full Phase-1 baseline interface end-to-end; time-dependent Ricci-flow evolution, Chern–Gauss–Bonnet integration, Chen's `-2/t`, inter-slice Gaussian transfer / diagonal extraction, heat-kernel comparison, and orbifold bubble-tree theory remain in the paper.

---

## How to Verify

From the repository root:

```bash
sha256sum -c SHA256SUMS && sha256sum -c lean/FROZEN_STATEMENTS_SHA256SUMS && (cd lean && lake build LocalRicciScalar4D && lake env lean PrintAxioms.lean && lake env leanchecker --verbose LocalRicciScalar4D)
```

For Lake Comparator verification (including `nanoda 0.4.32`), see [comparator/README.md](comparator/README.md). For the additive `TauCeti` companion, see [lean_tauceti/README.md](lean_tauceti/README.md).

---

## Repository Layout

| Path | Role |
|---|---|
| `paper/` | Preprint PDF (`v1.12`, `48` pages) and frozen LaTeX source (`P_151A_v1.12.tex`) |
| `figs/` | Figures 1–3 (`fig1`–`fig3` PDFs) |
| `lean/` | Standalone pure-Mathlib Lean 4.35.0 formalization (`LocalRicciScalar4D`), `CLAIM_MAP.tsv`, `FROZEN_STATEMENTS_SHA256SUMS`, `PrintAxioms.lean`, `WHAT_TO_READ.md`, `AUDIT.md`, `LICENSE` |
| `comparator/` | Lake Comparator challenge (`Challenge.lean`, `comparator.json`, `lakefile.toml`, `README.md`) |
| `lean_tauceti/` | Additive `TauCeti`-backed Lean 4.35.0 companion (`LocalRicciScalar4DTauCeti`, `32` unconditional theorems + `5` public defs, `CLAIM_MAP.tsv`, `AUDIT.md`, `LICENSE`) |
| `SHA256SUMS` | Root SHA-256 manifest for preprint, figures, metadata, and `lean/FROZEN_STATEMENTS_SHA256SUMS` |
| `CITATION.cff` | Citation metadata (`v1.12`) |
| `LICENSE` | Dual-scope license (`All rights reserved` for `paper/` & `figs/`; Apache License 2.0 for `lean/`, `comparator/`, `lean_tauceti/`) |

---

## License

- **Preprint manuscript and figures (`paper/`, `figs/`):** All rights reserved. Copyright © 2026 Dave Goel.
- **Lean 4 formalization, Lake Comparator files, and `TauCeti` companion (`lean/`, `comparator/`, `lean_tauceti/`):** Copyright © Dave Goel 2026–now. Licensed under the Apache License, Version 2.0; see [lean/LICENSE](lean/LICENSE) and [lean_tauceti/LICENSE](lean_tauceti/LICENSE).
