-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import TauCeti.Geometry.Manifold.Riemannian.Geodesic.HopfRinow
public import LocalRicciScalar4DTauCeti.WassersteinCompactness

/-!
# Hopf–Rinow Properness, Minimizing Geodesics, and Riemannian `W₁` Compactness

Unconditional `TauCeti` formalization connecting `TauCeti.Manifold.tfae_expDomain_eq_univ`
(the Hopf–Rinow theorem on smooth complete Riemannian manifolds) directly to the geometric and
optimal-transport compactness steps of *Local Scalar-Curvature Bounds Force Smooth Extension in
Four-Dimensional Ricci Flow*:

1. Complete smooth Riemannian manifolds are proper (`ProperSpace M`), so closed subsets of closed
   geodesic balls are compact (Appendix A Lemma A.4 `K = \overline{B(q, 16r)}` and Appendix B
   Proposition B.2 `Ω ⊂ \overline{B(x_0, r_3)}`).
2. Existence of increasing compact exhaustions with diverging distance (Section 4) and minimizing
   geodesic segments between arbitrary points (Appendix A Lemma A.4).
3. Single-slice Riemannian `W₁` compactness: on any complete smooth Riemannian manifold `(M, g)`,
   every sequence in `TauCeti.WassersteinSpace 1 M` with uniform variance about bounded centers,
   or with uniformly bounded `W₁`-anchor distance and pairwise variance, admits a `W₁`-convergent
   (and weakly convergent) subsequence (supporting the anchoring paragraph preceding Appendix B,
   Lemma B.1 and the fixed-slice compactness step of Proposition B.2; Lemma B.1(3) is terminal-ball
   compactness by packing, and inter-slice Gaussian transfer / diagonal extraction remain external).
-/

public section

noncomputable section

open Bundle Filter Manifold MeasureTheory Set Topology TauCeti TauCeti.Manifold
open scoped ContDiff ENNReal Manifold

namespace LocalRicciScalar4DTauCeti

section HopfRinow

variable
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
  {M : Type*} [MetricSpace M] [ChartedSpace H M]
  [FiniteDimensional ℝ E] [I.Boundaryless]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)] [IsManifold I ∞ M]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]
  [IsRiemannianManifold I M]

include I

/-- **Hopf–Rinow properness.** Every complete smooth Riemannian manifold is a proper metric space. -/
theorem properSpace_of_complete_riemannian [CompleteSpace M] (p : M) : ProperSpace M :=
  ((TauCeti.Manifold.tfae_expDomain_eq_univ (I := I) p).out 3 2).1 ‹CompleteSpace M›

/-- **Appendix A Lemma A.4 & Appendix B Proposition B.2.** On a complete smooth Riemannian
manifold, every closed subset `Ω` contained in a closed metric ball `\overline{B(q, r)}` is
compact. -/
theorem isCompact_closed_subset_closedBall_of_complete_riemannian [CompleteSpace M]
    (q : M) (r : ℝ) {Ω : Set M} (hΩ_closed : IsClosed Ω)
    (hΩ_sub : Ω ⊆ Metric.closedBall q r) :
    IsCompact Ω := by
  let _ : ProperSpace M := properSpace_of_complete_riemannian I q
  exact (isCompact_closedBall q r).of_isClosed_subset hΩ_closed hΩ_sub

/-- **Section 4 compact exhaustion.** Every complete smooth Riemannian manifold admits an
increasing exhaustion by compact sets `K n` along which `dist p (q n) → ∞` whenever `q n ∉ K n`. -/
theorem exists_compact_exhaustion_of_complete_riemannian [CompleteSpace M] (p : M) :
    ∃ K : ℕ → Set M, (∀ n, IsCompact (K n)) ∧ Monotone K ∧ (⋃ n, K n) = univ ∧
      ∀ q : ℕ → M, (∀ n, q n ∉ K n) → Tendsto (fun n ↦ dist p (q n)) atTop atTop :=
  ((TauCeti.Manifold.tfae_expDomain_eq_univ (I := I) p).out 3 5).1 ‹CompleteSpace M›

/-- **Appendix A Lemma A.4 minimizing geodesic existence.** Any two points `p, q` of a complete
smooth Riemannian manifold are joined by a minimizing geodesic segment on `[0, 1]`. -/
theorem exists_minimizing_geodesic_of_complete_riemannian [CompleteSpace M] (p q : M) :
    ∃ γ : ℝ → M, IsGeodesicCurveOn I γ (Icc 0 1) ∧ γ 0 = p ∧ γ 1 = q ∧
      pathELength I γ 0 1 = edist p q ∧
      ∀ s ∈ Icc (0 : ℝ) 1, ∀ t ∈ Icc (0 : ℝ) 1, s ≤ t →
        pathELength I γ s t = edist (γ s) (γ t) := by
  have hexp : expDomain I M p = univ :=
    ((TauCeti.Manifold.tfae_expDomain_eq_univ (I := I) p).out 3 1).1 ‹CompleteSpace M›
  exact exists_isGeodesicCurveOn_Icc_pathELength_eq_edist hexp q

/-- **Appendix B single-slice Riemannian `W₁` compactness (anchored moving centers).**
On a complete second-countable smooth Riemannian manifold `(M, g)` equipped with its Borel
σ-algebra, every sequence `ν : ℕ → WassersteinSpace 1 M` with uniformly bounded second moments
(`≤ V`) about centers `z k` at uniformly bounded distance (`≤ D`) from a basepoint `x₀` admits a
strictly increasing subsequence converging both in `WassersteinSpace 1 M` and narrowly as
probability measures. Supports the fixed-slice compactness step in the anchoring paragraph
preceding Appendix B, Lemma B.1 and in Proposition B.2 (inter-slice diagonal extraction remains
external). -/
theorem complete_riemannian_w1_compactness_of_uniform_variance
    [MeasurableSpace M] [BorelSpace M] [CompleteSpace M] [SecondCountableTopology M]
    (x₀ : M) (ν : ℕ → TauCeti.WassersteinSpace 1 M) (z : ℕ → M)
    {V D : ℝ≥0∞} (hV : V ≠ ⊤) (hD : D ≠ ⊤)
    (hvar : ∀ k,
      ∫⁻ y, edist (z k) y ^ (2 : ℝ) ∂((ν k : ProbabilityMeasure M) : Measure M) ≤ V)
    (hcent : ∀ k, edist x₀ (z k) ≤ D) :
    ∃ μ_lim : TauCeti.WassersteinSpace 1 M, ∃ ψ : ℕ → ℕ, StrictMono ψ ∧
      Tendsto (fun k ↦ ν (ψ k)) atTop (𝓝 μ_lim) ∧
      Tendsto (fun k ↦ (ν (ψ k) : ProbabilityMeasure M)) atTop
        (𝓝 (μ_lim : ProbabilityMeasure M)) := by
  let _ : ProperSpace M := properSpace_of_complete_riemannian I x₀
  exact exists_w1_subseq_of_uniform_variance_and_bounded_centers x₀ ν z hV hD hvar hcent

/-- **Appendix B single-slice Riemannian `W₁` compactness (first-moment anchor + pairwise variance).**
On a complete second-countable smooth Riemannian manifold `(M, g)` equipped with its Borel
σ-algebra, every sequence `ν : ℕ → WassersteinSpace 1 M` with uniformly bounded `W₁`-anchor
distance `d_{W₁}(δ_{x₀}, ν_k) ≤ D` and uniformly bounded pairwise variance
`∫∫ d(x, y)² dν_k(x) dν_k(y) ≤ V` (`D, V < ∞`) admits a strictly increasing subsequence converging
both in `WassersteinSpace 1 M` and narrowly as probability measures. Supports the anchoring
paragraph preceding Appendix B, Lemma B.1 and the fixed-slice step of Proposition B.2
(Lemma B.1(3) is terminal-ball packing compactness; diagonal extraction across slices remains
external). -/
theorem complete_riemannian_w1_compactness_of_anchor_and_pairwise_variance
    [MeasurableSpace M] [BorelSpace M] [CompleteSpace M] [SecondCountableTopology M]
    (x₀ : M) (ν : ℕ → TauCeti.WassersteinSpace 1 M)
    {D V : ℝ≥0∞} (hD : D ≠ ⊤) (hV : V ≠ ⊤)
    (hanchor : ∀ k, edist (diracW1 x₀) (ν k) ≤ D)
    (hpvar : ∀ k,
      ∫⁻ x, (∫⁻ y, edist x y ^ (2 : ℝ) ∂((ν k : ProbabilityMeasure M) : Measure M))
        ∂((ν k : ProbabilityMeasure M) : Measure M) ≤ V) :
    ∃ μ_lim : TauCeti.WassersteinSpace 1 M, ∃ ψ : ℕ → ℕ, StrictMono ψ ∧
      Tendsto (fun k ↦ ν (ψ k)) atTop (𝓝 μ_lim) ∧
      Tendsto (fun k ↦ (ν (ψ k) : ProbabilityMeasure M)) atTop
        (𝓝 (μ_lim : ProbabilityMeasure M)) := by
  let _ : ProperSpace M := properSpace_of_complete_riemannian I x₀
  exact exists_w1_subseq_of_first_moment_anchor_and_pairwise_variance x₀ ν hD hV hanchor hpvar

end HopfRinow

end LocalRicciScalar4DTauCeti
