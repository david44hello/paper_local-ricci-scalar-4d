# Local Scalar-Curvature Bounds Force Smooth Extension in Four-Dimensional Ricci Flow

Preprint manuscript (`v2.00`), standalone pure-Mathlib Lean 4 (`v4.35.0`) formalization (`lean/` + `comparator/`), and additive `TauCeti` Lean 4 companion (`lean_tauceti/`) for:

> **Dave Goel** (ORCID [0009-0008-7568-1943](https://orcid.org/0009-0008-7568-1943)), *Local Scalar-Curvature Bounds Force Smooth Extension in Four-Dimensional Ricci Flow* (December 15, 2026; Zenodo Concept DOI: [10.5281/zenodo.25245389](https://doi.org/10.5281/zenodo.25245389)).

> **Two-paper split & Lean archive crosswalk (`v2.00`):** Beginning with `v2.00`, this paper focuses exclusively on smooth 4-manifolds (Theorems 1.1–1.3, Appendices A–C, where `v2.00` Theorem 1.3 corresponds to former `v1.12` Theorem 1.4). The closed 4-orbifold theorem (former `v1.12` Theorem 1.3 / Section 5 / Appendix D) now appears as the standalone companion paper *Bounded Scalar Curvature Forces Smooth Extension on 4D Orbifolds* at [`david44hello/paper_four-orbifold-ricci-scalar`](https://github.com/david44hello/paper_four-orbifold-ricci-scalar). The verified Apache-2.0 Lean 4 archives (`lean/`, `comparator/`, `lean_tauceti/`) are preserved byte-for-byte intact and continue to serve both papers; the original combined `v1.12` preprint remains archived at tag `v1.12`.

---

## Preprint (`paper/` & `figs/`)

- [`paper/P_151A_P1_v2.00_2b0d37da.pdf`](paper/P_151A_P1_v2.00_2b0d37da.pdf) — Preprint PDF (`v2.00`, `35` pages, US Letter).
- [`paper/P_151A_P1_v2.00.tex`](paper/P_151A_P1_v2.00.tex) — Clean standalone LaTeX source (compiles directly from `paper/` against `../figs/`).
- [`figs/`](figs/) — Figures 1–2 (`fig1_p1_local_4d_ricci_landscape.pdf`, `fig2_p1_collar_cgb_localization.pdf`).

---

## Standalone Pure-Mathlib Lean 4 Verification (`lean/` & `comparator/`)

The standalone pure-Mathlib library (`LocalRicciScalar4D`, Lean `v4.35.0` + Mathlib `v4.35.0`, `module` mode, `16` `.lean` files = `2,432` lines) verifies **`18` checked top-level declarations** against `comparator/Challenge.lean` using `lake comparator` and `nanoda 0.4.32`, with **zero `sorry`**, **zero custom axioms** (only Lean's three standard axioms `propext`, `Classical.choice`, `Quot.sound`), and **zero warnings**:

- **`8` Unconditional Pure-Mathlib Core Engines (`UNCONDITIONAL-CORE`):**
  1. `lem_A1_ims_gradient_and_entropy_localization` — IMS quadratic partition gradient identity, pointwise splitting, Shannon/Gibbs `-log |s|`, and discrete `W`-functional lower bound from the supplied localization inequality.
  2. `thm_2_2_simon_gronwall_ode_and_algebraic_closure` — signed Simon–Young closure Eq. (2.15), differentiable coupled Gronwall ODE sup and truncated `L⁴` dissipation retaining `-F(t)` Eq. (2.20), and exact Chern–Gauss–Bonnet constants `C₁, C₂`.
  3. `prop_B2_volume_packing_compactness_and_collar_barrier` — metric compactness from uniform `ε`-packing, finiteness without accumulation in compact `K`, annulus gap selection, and IVT continuous-time collar barrier.
  4. `thm_2_1_quantifier_chain_and_chebyshev_tightness` — all `7` inequalities of Eq. (2.6), `MeasureTheory` Chebyshev `8/9` concentration, and Markov coupling tightness `2/L + √ε`.
  5. `thm_1_1_1_2_singular_set_equality_and_pseudolocality_gap` — exact singular-set equality `Σ_Rm = Σ_R` promoting `[s, T)` bounds to `[0, T)` via Eq. (1.2) + supplied local transfer, pointed-limit entropy transfer Eqs. (4.9)–(4.11), and pseudolocality blowup contradiction Eqs. (4.14)–(4.15).
  6. `lem_5_1_o4_free_action_in_so4_and_equivariant_vanishing` — `O(4) \ SO(4)` fixed-line theorem, free `S³`-action `⇒ Γ ≤ SO(4)`, and equivariant gauge vector vanishing (serves companion 4-orbifold paper [`paper_four-orbifold-ricci-scalar`](https://github.com/david44hello/paper_four-orbifold-ricci-scalar)).
  7. `thm_2_1_so4_orbifold_cone_injectivity_bound` — `2/k ≤ sin(π/k)` and full Hermitian spectral half-displacement bound `(1/2) ‖γ w − w‖ ≥ sin(π/|Γ|) ‖w‖ ≥ 2 e^{-A} ‖w‖` (orbifold quotient-injectivity interpretation remains external; serves companion 4-orbifold paper).
  8. `lem_5_1_D2_satake_excision_limit_and_ray_avoidance` — eventual `ε ↓ 0` Satake excision limit, Lebesgue avoidance of `N` real centers, and `ENNReal` stopped-radius subadditivity (serves companion 4-orbifold paper).
- **`2` Structural Consistency Witnesses (`CONSISTENCY-WITNESS`):** `nv_all_individual_inputs`, `nv_joint_all_inputs` (abstract logical consistency only).
- **`8` Conditional Abstract Deduction Schemes (`CONDITIONAL-DEDUCTION`):** `thm_2_1`, `thm_2_2`, `thm_1_4` (Theorem 1.3 in `v2.00`), `thm_3_1`, `thm_1_1`, `thm_1_2`, plus `lem_5_1` and `thm_1_3` (companion 4-orbifold paper), over explicit typed interfaces (`Thm21Input`–`Thm13Input`); Ricci-flow PDE and differential-geometry realizations remain in the papers.

> **Historical numbering note:** The Lean files under `lean/` and `comparator/` are preserved byte-for-byte as verified against the combined `v1` statement lock (`lean/CLAIM_MAP.tsv` `paper_lines` records pre-split `v1.05` coordinates; `v2.00` Paper A Theorem 1.3 = `thm_1_4`, while `lem_5_1` / `thm_1_3` and engines 6–8 serve companion Paper B [`paper_four-orbifold-ricci-scalar`](https://github.com/david44hello/paper_four-orbifold-ricci-scalar)).

---

## Additive `TauCeti` Lean 4 Companion (`lean_tauceti/`)

Built on Lean `v4.35.0` and pinned `TauCeti` (`040e460d13a512f97280ca701265d75f71114490`), `lean_tauceti/` (`LocalRicciScalar4DTauCeti`, `1,482` Lean lines) proves **`32` unconditional `PROVED` theorems** plus **`5` public definitions** (`0` conditional schemes, `0` `sorry`, `0` custom axioms, `0` warnings) across four modules:

- `RiemannianCurvature4D.lean` (`12` theorems + `4` public `@[expose]` defs): orthonormal-basis independence of `rmNormSq`, `ricNormSq`, `ricTracelessNormSq`, and `rmRicRicContraction`; `|Ric|² ≤ (n − 1) |Rm|²` (`3 |Rm|²` / `4 |Rm|²` in 4D), `|Ric|² = |Ric∘|² + R²/n`, signed Simon–Young & Eq. (2.15) on smooth manifolds, and 4D pointwise constant-curvature evaluation.
- `WassersteinCompactness.lean` (`10` theorems + `1` public def `diracW1`): `W₁` isometry, anchor triangle & spatial-ball bounds, Markov tails, and single-slice `ProperSpace` `W₁` + narrow compactness.
- `HopfRinowProperness.lean` (`6` theorems): Hopf–Rinow properness, compact exhaustions, minimizing geodesics, and single-slice complete-Riemannian `W₁` compactness.
- `ParabolicDriftBarrier.lean` (`4` theorems): fixed compact Euclidean-cylinder parabolic drift minimum, comparison, and uniqueness principles.

*Additive companion boundary:* `lean_tauceti/` does not discharge any full Phase-1 baseline interface end-to-end; time-dependent Ricci-flow evolution, Chern–Gauss–Bonnet integration, Chen's `-2/t`, inter-slice Gaussian transfer / diagonal extraction, heat-kernel comparison, and orbifold bubble-tree theory remain in the papers.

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
| `paper/` | Preprint PDF (`v2.00`, `35` pages) and standalone LaTeX source (`P_151A_P1_v2.00.tex`) |
| `figs/` | Figures 1–2 (`fig1_p1_local_4d_ricci_landscape.pdf`, `fig2_p1_collar_cgb_localization.pdf`) |
| `lean/` | Standalone pure-Mathlib Lean 4.35.0 formalization (`LocalRicciScalar4D`), `CLAIM_MAP.tsv`, `FROZEN_STATEMENTS_SHA256SUMS`, `PrintAxioms.lean`, `WHAT_TO_READ.md`, `AUDIT.md`, `LICENSE` |
| `comparator/` | Lake Comparator challenge (`Challenge.lean`, `comparator.json`, `lakefile.toml`, `README.md`) |
| `lean_tauceti/` | Additive `TauCeti`-backed Lean 4.35.0 companion (`LocalRicciScalar4DTauCeti`, `32` unconditional theorems + `5` public defs, `CLAIM_MAP.tsv`, `AUDIT.md`, `LICENSE`) |
| `SHA256SUMS` | Root SHA-256 manifest for preprint, figures, metadata, and `lean/FROZEN_STATEMENTS_SHA256SUMS` |
| `CITATION.cff` | Citation metadata (`v2.00`, Zenodo Concept DOI `10.5281/zenodo.25245389`) |
| `LICENSE` | Dual-scope license (`All rights reserved` for `paper/` & `figs/`; Apache License 2.0 for `lean/`, `comparator/`, `lean_tauceti/`) |

---

## License

- **Preprint manuscript and figures (`paper/`, `figs/`):** All rights reserved. Copyright © 2026 Dave Goel.
- **Lean 4 formalization, Lake Comparator files, and `TauCeti` companion (`lean/`, `comparator/`, `lean_tauceti/`):** Copyright © Dave Goel 2026–now. Licensed under the Apache License, Version 2.0; see [lean/LICENSE](lean/LICENSE) and [lean_tauceti/LICENSE](lean_tauceti/LICENSE).
