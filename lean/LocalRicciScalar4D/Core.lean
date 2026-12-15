-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.LinearAlgebra.Matrix.Orthogonal
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
public import Mathlib.Topology.MetricSpace.Basic

/-!
# Core Definitions and Conditional-Implication Interfaces for `LocalRicciScalar4D`

Pure-Mathlib definitions and abstract typed conditional-implication schemes accompanying
*Local Scalar-Curvature Bounds Force Smooth Extension in Four-Dimensional Ricci Flow*.

## Scope Architecture

- **8 Unconditional Pure-Mathlib Core Engines (`UNCONDITIONAL-CORE`):**
  1. `lem_A1_ims_gradient_and_entropy_localization` (Appendix A, Lemma A.1)
  2. `thm_2_2_simon_gronwall_ode_and_algebraic_closure` (Section 2.2, Theorem 2.2)
  3. `prop_B2_volume_packing_compactness_and_collar_barrier` (Appendix B, Lemma B.1(3) & Prop. B.2)
  4. `thm_2_1_quantifier_chain_and_chebyshev_tightness` (Section 2.1, Theorem 2.1 & Appendix B, Lemma B.4)
  5. `thm_1_1_1_2_singular_set_equality_and_pseudolocality_gap` (Sections 1.2, 3, 4; Eqs. (1.2), (1.5), (1.8), (4.9)–(4.15))
  6. `lem_5_1_o4_free_action_in_so4_and_equivariant_vanishing` (Section 5.1 & Appendix D)
  7. `thm_2_1_so4_orbifold_cone_injectivity_bound` (Section 2.1, Eq. (2.5))
  8. `lem_5_1_D2_satake_excision_limit_and_ray_avoidance` (Section 5.1, Lemma 5.1, Eqs. (5.3)–(5.6) & Appendix D, Lemma D.2, Eq. (D.7))
- **2 Structural Interface Witnesses (`CONSISTENCY-WITNESS`):**
  `nv_all_individual_inputs`, `nv_joint_all_inputs` verifying abstract inhabitance of the typed
  assumption structures below (logical consistency only; PDE and geometric-analysis realizations
  remain external).
- **8 Abstract Conditional-Implication Schemes (`CONDITIONAL-DEDUCTION`):**
  `thm_2_1_local_discreteness`, `thm_2_2_local_l2_curvature_bound`,
  `thm_1_4_local_discreteness_and_l2_bound`, `thm_3_1_localized_bubble_tree_elimination`,
  `thm_1_1_local_scalar_blowup`, `thm_1_2_complete_noncompact_extension`,
  `lem_5_1_orbifold_cgb_and_global_l2`, and `thm_1_3_closed_four_orbifold_extension`.
-/

public section

open scoped Topology

namespace LocalRicciScalar4D

/-! ### Part 1: Pure-Mathlib Definitions for Unconditional Core Engines -/

/-- Normalized quadratic partition-of-unity weight `φ_i = η_i / √S`. -/
@[expose] public noncomputable def quadPartitionWeight (S : ℝ) (η : ℝ) : ℝ :=
  η / Real.sqrt S

/-- Gradient of `φ_i = η_i / √S` for `S = ∑_j η_j²`, given pointwise values `η` and gradients `g`. -/
@[expose] public noncomputable def quadPartitionGrad {ι : Type*} {d : ℕ}
    (s : Finset ι) (η : ι → ℝ) (g : ι → EuclideanSpace ℝ (Fin d)) (i : ι) :
    EuclideanSpace ℝ (Fin d) :=
  let S : ℝ := ∑ j ∈ s, (η j) ^ 2
  (1 / Real.sqrt S) • g i - (η i / (S * Real.sqrt S)) • (∑ j ∈ s, η j • g j)

/-- A subgroup `Γ ≤ O(4)` acts freely on `S³` (equivalently on `ℝ⁴ \ {0}`). -/
@[expose] public def ActsFreelyOnNonzero4 (Γ : Subgroup (Matrix.orthogonalGroup (Fin 4) ℝ)) : Prop :=
  ∀ γ ∈ Γ, γ ≠ 1 → ∀ v : Fin 4 → ℝ, v ≠ 0 →
    (γ : Matrix (Fin 4) (Fin 4) ℝ).mulVec v ≠ v

/-- Singular set `Σ_Rm` of a time-evolving curvature-norm function `Rm_fn` on `[0, T)`:
points admitting no open neighborhood with a uniform curvature bound on `[0, T)`. -/
@[expose] public def singularSetRm {M : Type*} [TopologicalSpace M] (T : ℝ) (Rm_fn : M → ℝ → ℝ) : Set M :=
  {x | ¬ ∃ U : Set M, IsOpen U ∧ x ∈ U ∧ ∃ C : ℝ, ∀ y ∈ U, ∀ t ∈ Set.Ico (0 : ℝ) T, Rm_fn y t ≤ C}

/-- Local scalar-curvature blowup set `Σ_R` (Eq. (1.5)): points where `R` is unbounded on
`B_{g(t)}(x, ρ)` at arbitrarily late times `t ∈ [s, T)` for every `ρ > 0` and every `s ∈ [0, T)`. -/
@[expose] public def localScalarBlowupSet {M : Type*} (T : ℝ) (B : M → ℝ → ℝ → Set M) (R_fn : M → ℝ → ℝ) : Set M :=
  {x | ∀ ρ : ℝ, 0 < ρ → ∀ s ∈ Set.Ico (0 : ℝ) T, ∀ R₀ : ℝ,
    ∃ t ∈ Set.Ico s T, ∃ y ∈ B x ρ t, R₀ < R_fn y t}

/-- Abstract orbifold Euler characteristic `χ(O \ {p_1, …, p_k}) + ∑_{j=1}^k 1 / |Γ_j|` (Eq. (5.3)). -/
@[expose] public noncomputable def orbifoldEulerChar {k : ℕ} (χ_exc : ℝ) (ord : Fin k → ℕ) : ℝ :=
  χ_exc + ∑ j : Fin k, (1 : ℝ) / (ord j : ℝ)

/-! ### Part 2: Abstract Typed Conditional-Implication Schemes -/

/-- Abstract scheme for Theorem 2.1 (Section 2.1): supplies a closed-ball finiteness criterion
(`closedBallCompact`) and non-accumulation of `𝒮_T` in `B_{d_{M_T}}(x̄₀, r₂)` (`noAccumulationInBall`). -/
structure Thm21Input where
  PointT : Type
  dMT : PointT → PointT → ℝ
  x0Bar : PointT
  ST : Set PointT
  r0 : ℝ
  hr0 : 0 < r0
  /-- Abstract finiteness criterion for non-accumulating subsets of closed balls `{d_{M_T}(x̄₀, ·) ≤ r'}`. -/
  closedBallCompact : ∀ r' : ℝ, 0 < r' → r' < r0 →
    ∀ S : Set PointT, (∀ y ∈ S, dMT x0Bar y ≤ r') →
      (∀ z, dMT x0Bar z < r0 → ¬ (∀ ε > 0, ∃ w ∈ S, w ≠ z ∧ dMT w z < ε)) → S.Finite
  /-- Supplied non-accumulation of `𝒮_T` in `B_{d_{M_T}}(x̄₀, r₂)` (Section 2.1, Steps 1–5). -/
  noAccumulationInBall : ∀ r2 : ℝ, 0 < r2 → r2 < r0 →
    ∀ y : PointT, dMT x0Bar y < r2 →
      ¬ (∀ ε > 0, ∃ w ∈ ST, w ≠ y ∧ dMT w y < ε)

/-- Abstract scheme for Theorem 2.2 (Section 2.2): supplies regular-collar/domain existence
(`collarFromDiscreteness`) and energy closure (`gronwallClosure`). -/
structure Thm22Input where
  Domain : Type
  Collar : Type
  r0 : ℝ
  hr0 : 0 < r0
  hasRegularCollar : ℝ → ℝ → Prop
  domainEnclosed : Domain → Collar → ℝ → ℝ → Prop
  l2RmBounded : Domain → Prop
  l4RicBounded : Domain → Collar → Prop
  collarFromDiscreteness : ∀ r1 r2 : ℝ, 0 < r1 → r1 < r2 → r2 < r0 →
    hasRegularCollar r1 r2 ∧ ∃ (Ω : Domain) (UA : Collar), domainEnclosed Ω UA r1 r2
  gronwallClosure : ∀ (Ω : Domain) (UA : Collar) (r1 r2 : ℝ),
    domainEnclosed Ω UA r1 r2 → l2RmBounded Ω ∧ l4RicBounded Ω UA

/-- Abstract scheme for Theorem 1.4 (Section 1.2): pairs `Thm21Input` and `Thm22Input` sharing `r₀`. -/
structure Thm14Input where
  t21 : Thm21Input
  t22 : Thm22Input
  hr0_eq : t21.r0 = t22.r0

/-- Abstract scheme for the Section 3 application of Theorem 3.1: bubble-tree extraction and
functional contraction are conditional on an attempted singular point `y ∈ 𝒮_T` inside the inner
ball (matching Lemma C.2 and Proposition C.3). -/
structure Thm31Input where
  PointT : Type
  PointM : Type
  dMT : PointT → PointT → ℝ
  x0Bar : PointT
  x0 : PointM
  ST : Set PointT
  r0 : ℝ
  hr0 : 0 < r0
  /-- Local `L²`-Rm and `L⁴`-Ricci bounds on a fixed smooth compact domain with regular collar. -/
  hasLocalL2OnCore : ℝ → ℝ → Prop
  /-- Finite bubble tree & continuous outermost scale around an attempted singular point `y ∈ 𝒮_T` (Lemma C.2). -/
  hasBufferedBubbleTree : ℝ → PointT → Prop
  /-- Vanishing of root Ricci energy `K_i → 0` for the attempted singular point `y` (Prop. C.3). -/
  vanishingRootEnergy : ℝ → PointT → Prop
  /-- Uniform curvature bound on `B_{g(t)}(x₀, (1-δ)r₀) × [0, T)`. -/
  unifCurvBoundOnBall : ℝ → Prop
  /-- Smooth convergence `g(t) → g_T` on a neighborhood of `x₀`. -/
  smoothConvNearX0 : Prop
  localL2Available : ∀ r1 r2 : ℝ, 0 < r1 → r1 < r2 → r2 < r0 → hasLocalL2OnCore r1 r2
  treeFromL2 : ∀ r2 : ℝ, 0 < r2 → r2 < r0 → ∀ y ∈ ST, dMT x0Bar y < r2 →
    (∃ r1, 0 < r1 ∧ dMT x0Bar y < r1 ∧ r1 < r2 ∧ hasLocalL2OnCore r1 r2) →
    hasBufferedBubbleTree r2 y
  contractionFromTree : ∀ r2 : ℝ, 0 < r2 → r2 < r0 → ∀ y ∈ ST, dMT x0Bar y < r2 →
    hasBufferedBubbleTree r2 y → vanishingRootEnergy r2 y
  eliminateSingularities : ∀ r2 : ℝ, 0 < r2 → r2 < r0 → ∀ y ∈ ST, dMT x0Bar y < r2 →
    vanishingRootEnergy r2 y → False
  curvBoundFromNoSing : (∀ r2 : ℝ, 0 < r2 → r2 < r0 → ∀ y : PointT, dMT x0Bar y < r2 → y ∉ ST) →
    (∀ δ : ℝ, 0 < δ → δ < 1 → unifCurvBoundOnBall δ) ∧ smoothConvNearX0

/-- Abstract scheme for Theorem 1.1 (Sections 1.2 and 3): combines `Thm31Input` with the earlier-slab
upper bound of Eq. (1.2) and the local scalar-to-curvature equivalence to derive `Σ_Rm = Σ_R`
(Eq. (1.8)) for the exact late-time `Eq. (1.5)` definition. -/
structure Thm11Input where
  M : Type
  instTop : TopologicalSpace M
  T : ℝ
  hT : 0 < T
  x0 : M
  r0 : ℝ
  hr0 : 0 < r0
  B : M → ℝ → ℝ → Set M
  R_fn : M → ℝ → ℝ
  Rm_fn : M → ℝ → ℝ
  t31 : Thm31Input
  /-- Earlier-slab upper scalar bound implied by Eq. (1.2) on every compact subinterval `[0, s]`. -/
  earlierSlabBound : ∀ s ∈ Set.Ico (0 : ℝ) T, ∃ M_s : ℝ,
    ∀ y : M, ∀ t ∈ Set.Icc (0 : ℝ) s, R_fn y t ≤ M_s
  /-- All-time local scalar bound on `B_{g(t)}(x, ρ) × [0, T)` yields an open neighborhood of `x`
  with uniformly bounded curvature. -/
  localScalarImpliesOpenCurvBound : ∀ x : M,
    (∃ ρ > 0, ∃ R₀ : ℝ, ∀ t ∈ Set.Ico (0 : ℝ) T, ∀ y ∈ B x ρ t, R_fn y t ≤ R₀) →
    ∃ U : Set M, @IsOpen M instTop U ∧ x ∈ U ∧
      ∃ C : ℝ, ∀ y ∈ U, ∀ t ∈ Set.Ico (0 : ℝ) T, Rm_fn y t ≤ C
  /-- Uniform curvature bound on an open neighborhood of `x` yields an all-time local scalar bound
  on small evolving balls around `x`. -/
  openCurvBoundImpliesLocalScalar : ∀ x : M,
    (∃ U : Set M, @IsOpen M instTop U ∧ x ∈ U ∧
      ∃ C : ℝ, ∀ y ∈ U, ∀ t ∈ Set.Ico (0 : ℝ) T, Rm_fn y t ≤ C) →
    ∃ ρ > 0, ∃ R₀ : ℝ, ∀ t ∈ Set.Ico (0 : ℝ) T, ∀ y ∈ B x ρ t, R_fn y t ≤ R₀

/-- Abstract scheme for Theorem 1.2 (Sections 1.2 and 4, Eqs. (4.4)–(4.15)): if global curvature
were unbounded, pointed extraction + Theorem 1.1 + `[HP26, Corollary 5.4]` yield a blowup sequence
`(t_k, Q_k)` violating the real pseudolocality gap at a chosen late time `t_*`; Shi's extension
`[Shi89]` then continues the flow smoothly past `T`. -/
structure Thm12Input where
  T : ℝ
  hT : 0 < T
  τ₀ : ℝ
  hτ₀ : 0 < τ₀
  i_inf : ℝ
  hi_inf : 0 < i_inf
  M_inf : ℝ
  hM_inf : 0 < M_inf
  globalUnifCurvBound : Prop
  smoothCompleteExtension : Prop
  /-- On failure of `globalUnifCurvBound`, for any admissible late time `t_*` (Eq. (4.14)), pointed
  limit extraction and `[HP26, Corollary 5.4]` produce a blowup sequence `(t_k, Q_k)` with
  `t_k < T`, `t_k → T`, `Q_k → ∞`, and eventually `Q_k ≤ 1 / (t_k - t_*)` (the estimate
  immediately following Eq. (4.15)). -/
  blowupExtract : ¬ globalUnifCurvBound →
    ∀ t_star : ℝ,
      max (3 * T / 4)
        (T - (1 / 2) * τ₀ * min (1 / 64) (min (i_inf ^ 2 / 4) (1 / (8 * M_inf)))) < t_star →
      t_star < T →
      ∃ (t_k Q : ℕ → ℝ),
        (∀ k, t_k k < T) ∧
        Filter.Tendsto t_k Filter.atTop (𝓝 T) ∧
        Filter.Tendsto Q Filter.atTop Filter.atTop ∧
        (∀ᶠ k in Filter.atTop, Q k ≤ 1 / (t_k k - t_star))
  /-- Shi's short-time existence and derivative estimates `[Shi89]` extend any complete flow with
  uniformly bounded curvature on `[0, T)` smoothly past `T`. -/
  shiExtension : globalUnifCurvBound → smoothCompleteExtension

/-- Abstract scheme for Lemma 5.1 (Section 5.1, Eqs. (5.3)–(5.11)): derives global `L²`-Rm and
`L⁴`-Ricci bounds from the supplied orbifold Chern–Gauss–Bonnet identity. -/
structure Lem51Input where
  k : ℕ
  χ_exc : ℝ
  ord : Fin k → ℕ
  hord : ∀ j, 0 < ord j
  intCGB : ℝ → ℝ
  intRmSq : ℝ → ℝ
  T : ℝ
  hT : 0 < T
  cgbIdentity : ∀ t ∈ Set.Ico (0 : ℝ) T, intCGB t = orbifoldEulerChar χ_exc ord
  globalL4IntBound : Prop
  l2AndL4FromCGB : (∀ t ∈ Set.Ico (0 : ℝ) T, intCGB t = orbifoldEulerChar χ_exc ord) →
    (∃ C : ℝ, ∀ t ∈ Set.Ico (0 : ℝ) T, intRmSq t ≤ C) ∧ globalL4IntBound

/-- Abstract scheme for Theorem 1.3 (Sections 1.2 and 5, Appendix D): packages heat bounds,
single-chart and multi-chart elimination, curvature transfer, and orbifold extension. -/
structure Thm13Input where
  l51 : Lem51Input
  hasOrbifoldHeatBounds : Prop
  singleChartEliminated : Prop
  multiChartEliminated : Prop
  unifOrbifoldCurvBound : Prop
  smoothOrbifoldLimit : Prop
  smoothOrbifoldExtension : Prop
  heatBoundsAvailable : hasOrbifoldHeatBounds
  eliminateSingleChart : hasOrbifoldHeatBounds → l51.globalL4IntBound → singleChartEliminated
  eliminateMultiChart : hasOrbifoldHeatBounds → l51.globalL4IntBound → multiChartEliminated
  curvBoundFromElim : singleChartEliminated → multiChartEliminated → unifOrbifoldCurvBound
  extensionFromCurvBound : unifOrbifoldCurvBound → smoothOrbifoldLimit ∧ smoothOrbifoldExtension

end LocalRicciScalar4D
