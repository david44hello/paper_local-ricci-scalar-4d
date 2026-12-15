# What to Read — `LocalRicciScalar4D`

A quick reading map for *Local Scalar-Curvature Bounds Force Smooth Extension in Four-Dimensional Ricci Flow* (Lean 4 `v4.35.0`, `module` mode).

## 1. Where the Unconditional Pure-Mathlib Proofs Live (`8` Core Engines)

- **`LocalRicciScalar4D/AnalyticEngines/` (`5` engines covering Sections 1–4 and Appendices A–B):**
  - `EntropyLocalization.lean` (`lem_A1_ims_gradient_and_entropy_localization`): exact IMS quadratic partition-of-unity gradient identity in `EuclideanSpace`, pointwise `|∇(φ_i u)|²` splitting, Shannon/Gibbs `-log |s|` entropy lower bound, and global discrete Perelman `W`-functional lower bound from the supplied discrete `W`-localization inequality (Appendix A, Lemma A.1).
  - `GronwallClosure.lean` (`thm_2_2_simon_gronwall_ode_and_algebraic_closure`): Simon's signed pointwise Young curvature bound (Eq. (2.15), with pointwise norm bound as input), full differentiable coupled Gronwall ODE yielding both the uniform sup bound on `F(t)` and the truncated dissipation inequality retaining `-F(t)` (Eq. (2.20) and its consequence; uniform dissipation uses `F ≥ 0`), and exact Chern–Gauss–Bonnet constants `C₁ = 17 C_A + 128π²(|χ| + C_bdy)` and `C₂ = R_- + 16 Λ₀` (Section 2.2, Theorem 2.2).
  - `CollarAndPacking.lean` (`prop_B2_volume_packing_compactness_and_collar_barrier`): metric-space compactness from assumed uniform `ε`-separated packing bounds, finiteness of subsets with no accumulation point anywhere in compact `K`, finite-set annulus gap selection in `(r₁, r₂)`, and continuous-time Intermediate Value Theorem collar barrier preventing interior escape and exterior penetration (does not construct the collar; Appendix B, Lemma B.1(3) & Proposition B.2).
  - `DiscretenessQuantifiers.lean` (`thm_2_1_quantifier_chain_and_chebyshev_tightness`): seven numerical inequalities of Eq. (2.6), plus `MeasureTheory` probability Chebyshev `8/9`-mass concentration and Markov coupling tightness `2/L + √ε` (Section 2.1, Theorem 2.1 & Appendix B, Lemma B.4; Gaussian transfer and tight subsequence remain external).
  - `BlowupEquivalence.lean` (`thm_1_1_1_2_singular_set_equality_and_pseudolocality_gap`): exact singular-set equality `Σ_Rm = Σ_R` (Eqs. (1.2), (1.5), (1.8)) using earlier-slab bounds to promote `[s, T)` tail bounds to `[0, T)` together with the supplied local transfer equivalence, pointed-limit Perelman entropy transfer (Eqs. (4.9)–(4.11)), and complete-flow pseudolocality blowup contradiction (Eqs. (4.14)–(4.15)) (Sections 1.2, 3, and 4).
- **`LocalRicciScalar4D/OrbifoldEngines/` (`3` engines covering Section 2.1, Section 5, and Appendix D):**
  - `OrthogonalFreeAction.lean` (`lem_5_1_o4_free_action_in_so4_and_equivariant_vanishing`): `O(4) \ SO(4)` fixed-line theorem (`det A = -1 ⇒ ∃ v ≠ 0, A v = v`), free `S³`-action implies `Γ ≤ SO(4)`, and equivariant gauge vector vanishing `V(p̃_j) = 0` for any nontrivial free `Γ` (Section 5.1 & Appendix D).
  - `ConeInjectivity.lean` (`thm_2_1_so4_orbifold_cone_injectivity_bound`): concavity bound `2 / k ≤ sin(π / k)` for `k ≥ 2`, and spectral injectivity lower bound `(1/2) ‖γ w - w‖ ≥ sin(π / |Γ|) ‖w‖ ≥ 2 e^{-A} ‖w‖` for every nonidentity `γ ∈ Γ` of a finite subgroup `Γ ≤ O(4)` (`|Γ| ≥ 2`, `|Γ| ≤ e^A`) acting freely on `S³` (Section 2.1, Eq. (2.5)).
  - `OrbifoldExcisionAndScale.lean` (`lem_5_1_D2_satake_excision_limit_and_ray_avoidance`): eventual `ε ↓ 0` Satake orbifold Euler characteristic excision limit `χ_orb(O⁴) = χ_exc + ∑ 1 / |Γ_j|` (Eqs. (5.3)–(5.6)), avoidance of `N` real centers in `[0, r₀']` yielding `2 c_* = (ρ')² / 2`, and `ENNReal` measure subadditivity for the stopped-radius bad set (Eq. (D.7)) (Section 5.1, Lemma 5.1 & Appendix D, Lemma D.2).

## 2. Where the Abstract Conditional Implications & Witnesses Live (`10` Declarations)

- **`LocalRicciScalar4D/Core.lean`:** Pure-Mathlib definitions and the `8` abstract assumption-packaging structures (`Thm21Input`, `Thm22Input`, `Thm14Input`, `Thm31Input`, `Thm11Input`, `Thm12Input`, `Lem51Input`, `Thm13Input`).
- **`LocalRicciScalar4D/ConsistencyWitnesses.lean`:** Structural sample inhabitance witnesses (`nv_all_individual_inputs`, `nv_joint_all_inputs`) checking logical consistency only.
- **`LocalRicciScalar4D/MainTheorems.lean`:** `8` abstract conditional-implication deductions for Theorems 1.1–1.4, 2.1, 2.2, 3.1, and Lemma 5.1, explicitly separating cited external literature from unformalized PDE and geometric-analysis steps of this paper (see `lean/CLAIM_MAP.tsv`).

## 3. Audit & Machine-Checked Verification

- `lean/CLAIM_MAP.tsv`: Exact `18`-row scope map.
- `lean/FROZEN_STATEMENTS_SHA256SUMS`: Frozen SHA-256 manifest of the `6` statement-lock files.
- `lean/PrintAxioms.lean`: `#print axioms` audit across all `18` declarations (each a subset of `[propext, Classical.choice, Quot.sound]`).
- `lean/AUDIT.md`: Full verification record and SHA-256 manifest.
- `comparator/Challenge.lean` & `comparator/comparator.json`: Sandboxed Lake Comparator targets.

Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see `LICENSE`.
