-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import TauCeti.MeasureTheory.OptimalTransport.Wasserstein.Compactness
public import TauCeti.MeasureTheory.OptimalTransport.Wasserstein.WeakConvergence

/-!
# Wasserstein `W₁` Compactness, Dirac Embedding, and Anchor Bounds

Unconditional `TauCeti` formalization supporting Appendix B (Lemma B.1 and Proposition B.2) of
*Local Scalar-Curvature Bounds Force Smooth Extension in Four-Dimensional Ricci Flow*:

1. Isometric Dirac embedding `diracW1 : X → WassersteinSpace 1 X`, exact first-moment identity
   `edist (diracW1 x₀) μ = ∫⁻ y, edist x₀ y ∂μ`, and `1`-Lipschitz continuity of the anchor
   distance `y ↦ dist (diracW1 y) μ` (Proposition B.2, Eq. (B.3) setup).
2. Three-term `W₁` anchor triangle inequality for `H₄`-centers (Lemma B.1(2)) and spatial-ball
   containment from `Φ_t` and the anchor bound (Proposition B.2).
3. Unconditional Markov first-moment tail estimate from a uniform second-moment bound, implying
   relative compactness `IsCompact (closure S)` in `TauCeti.WassersteinSpace 1 X` on any proper
   metric space `(X, d)`.
4. Subsequential `W₁`-convergence (and narrow/weak convergence of the underlying probability
   measures) for any sequence in `WassersteinSpace 1 X` with uniform variance about bounded
   centers on a proper metric space (the single-slice compactness step of Appendix B, Lemma B.1
   and Proposition B.2; inter-slice Gaussian transfer and diagonal extraction across time slices
   remain external).
-/

public section

noncomputable section

open Filter MeasureTheory Set Topology
open scoped ENNReal NNReal

namespace LocalRicciScalar4DTauCeti

section DiracAndAnchor

variable {X : Type*} [MetricSpace X] [MeasurableSpace X] [BorelSpace X]
  [SecondCountableTopology X] [StandardBorelSpace X]

/-- The canonical Dirac probability law embedded into `TauCeti.WassersteinSpace 1 X`. -/
def diracW1 (x : X) : TauCeti.WassersteinSpace 1 X :=
  TauCeti.WassersteinSpace.mk (diracProba x)
    (by simpa only [diracProba, ProbabilityMeasure.coe_mk] using TauCeti.hasFiniteMoment_dirac 1 x)

omit [SecondCountableTopology X] [StandardBorelSpace X] in
@[simp]
theorem coe_diracW1 (x : X) :
    ((diracW1 x : ProbabilityMeasure X) : Measure X) = Measure.dirac x := by
  rw [diracW1, TauCeti.WassersteinSpace.coe_mk]
  simp only [diracProba, ProbabilityMeasure.coe_mk]

/-- The Dirac embedding into `WassersteinSpace 1 X` preserves extended metric distances. -/
theorem edist_diracW1 (x y : X) : edist (diracW1 x) (diracW1 y) = edist x y := by
  rw [TauCeti.WassersteinSpace.edist_def, coe_diracW1, coe_diracW1,
    TauCeti.wassersteinEDist_dirac_dirac one_ne_zero]

/-- The Dirac embedding into `WassersteinSpace 1 X` preserves metric distances. -/
theorem dist_diracW1 (x y : X) : dist (diracW1 x) (diracW1 y) = dist x y := by
  simp only [dist_edist, edist_diracW1]

/-- The Dirac embedding `x ↦ δ_x` is an isometry `X → WassersteinSpace 1 X`. -/
theorem isometry_diracW1 : Isometry (diracW1 (X := X)) :=
  Isometry.of_dist_eq dist_diracW1

/-- The `W₁`-distance from a Dirac mass `δ_{x₀}` equals the first moment about `x₀`. -/
theorem edist_diracW1_eq_lintegral (x₀ : X) (μ : TauCeti.WassersteinSpace 1 X) :
    edist (diracW1 x₀) μ =
      ∫⁻ y, edist x₀ y ∂((μ : ProbabilityMeasure X) : Measure X) := by
  rw [TauCeti.WassersteinSpace.edist_def, coe_diracW1,
    TauCeti.wassersteinEDist_dirac_left measurable_edist,
    eLpNorm_one_eq_lintegral_enorm]
  · simp only [enorm_eq_self]
  · exact measurable_edist_right.aestronglyMeasurable

/-- **Proposition B.2 `1`-Lipschitz property of `Φ_t`.** For any fixed reference law `μ` in
`WassersteinSpace 1 X`, the distance function `y ↦ d_{W₁}(δ_y, μ)` is `1`-Lipschitz. -/
theorem lipschitzWith_one_wasserstein_anchor_dist (μ : TauCeti.WassersteinSpace 1 X) :
    LipschitzWith 1 (fun y : X ↦ dist (diracW1 y) μ) := by
  refine LipschitzWith.of_dist_le_mul fun x y ↦ ?_
  rw [NNReal.coe_one, one_mul, Real.dist_eq, ← dist_diracW1 x y]
  exact abs_dist_sub_le (diracW1 x) (diracW1 y) μ

/-- **Appendix B, Lemma B.1(2) three-term `W₁` anchor triangle bound.**
For any center `z`, basepoint `x₀`, and laws `ν_y, ν_0 ∈ WassersteinSpace 1 X`,
`d(z, x₀) ≤ d_{W₁}(δ_z, ν_y) + d_{W₁}(ν_y, ν_0) + d_{W₁}(ν_0, δ_{x₀})`. -/
theorem anchor_dist_triangle_three_term (z x₀ : X)
    (ν_y ν_0 : TauCeti.WassersteinSpace 1 X) :
    dist z x₀ ≤ dist (diracW1 z) ν_y + dist ν_y ν_0 + dist ν_0 (diracW1 x₀) := by
  calc
    dist z x₀ = dist (diracW1 z) (diracW1 x₀) := (dist_diracW1 z x₀).symm
    _ ≤ dist (diracW1 z) ν_y + dist ν_y (diracW1 x₀) := dist_triangle _ _ _
    _ ≤ dist (diracW1 z) ν_y + (dist ν_y ν_0 + dist ν_0 (diracW1 x₀)) := by
      gcongr
      exact dist_triangle _ _ _
    _ = dist (diracW1 z) ν_y + dist ν_y ν_0 + dist ν_0 (diracW1 x₀) := by ring

/-- **Appendix B, Proposition B.2 spatial-ball containment from `Φ_t` and anchor bound.**
For any point `y`, basepoint `x₀`, and anchor law `ν_0 ∈ WassersteinSpace 1 X`,
`d(x₀, y) ≤ d_{W₁}(δ_y, ν_0) + d_{W₁}(ν_0, δ_{x₀})`. -/
theorem spatial_ball_from_phi_and_anchor (x₀ y : X)
    (ν_0 : TauCeti.WassersteinSpace 1 X) :
    dist x₀ y ≤ dist (diracW1 y) ν_0 + dist ν_0 (diracW1 x₀) := by
  calc
    dist x₀ y = dist (diracW1 y) (diracW1 x₀) := by
      rw [dist_comm, dist_diracW1]
    _ ≤ dist (diracW1 y) ν_0 + dist ν_0 (diracW1 x₀) := dist_triangle _ _ _

end DiracAndAnchor

section SecondMomentCompactness

variable {X : Type*} [MetricSpace X] [MeasurableSpace X] [BorelSpace X]

private lemma ennreal_sq_add_le (a b : ℝ≥0∞) :
    (a + b) ^ (2 : ℝ) ≤ 2 * a ^ (2 : ℝ) + 2 * b ^ (2 : ℝ) := by
  have hpow : ∀ x : ℝ≥0∞, x ^ (2 : ℝ) = x * x := fun x ↦ by
    rw [show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, ENNReal.rpow_natCast, sq]
  rw [hpow, hpow, hpow]
  by_cases ha : a = ∞
  · subst ha; simp
  by_cases hb : b = ∞
  · subst hb; simp
  lift a to ℝ≥0 using ha
  lift b to ℝ≥0 using hb
  norm_cast
  have hreal : ((a + b : ℝ≥0) : ℝ) * (a + b) ≤ 2 * (a * a) + 2 * (b * b) := by
    push_cast
    nlinarith [sq_nonneg ((a : ℝ) - b)]
  exact_mod_cast hreal

/-- **Markov first-moment tail bound from a uniform second-moment bound.**
If `∫⁻ y, edist x₀ y ^ 2 ∂μ ≤ M`, then for every radius `R > 0`,
`∫⁻ y in {y | R ≤ nndist x₀ y}, edist x₀ y ∂μ ≤ M / R`. -/
theorem setLIntegral_edist_tail_le_div_of_second_moment (x₀ : X) (μ : Measure X)
    {M : ℝ≥0∞} (hM : ∫⁻ y, edist x₀ y ^ (2 : ℝ) ∂μ ≤ M) {R : ℝ≥0} (hR : 0 < R) :
    ∫⁻ y in {y | R ≤ nndist x₀ y}, edist x₀ y ^ (1 : ℝ≥0∞).toReal ∂μ ≤ M / (R : ℝ≥0∞) := by
  have hR0 : (R : ℝ≥0∞) ≠ 0 := ENNReal.coe_ne_zero.2 hR.ne'
  have hRtop : (R : ℝ≥0∞) ≠ ∞ := ENNReal.coe_ne_top
  rw [ENNReal.le_div_iff_mul_le (Or.inl hR0) (Or.inl hRtop), mul_comm,
    ← lintegral_const_mul' (R : ℝ≥0∞) _ hRtop]
  calc
    ∫⁻ y in {y | R ≤ nndist x₀ y}, (R : ℝ≥0∞) * edist x₀ y ^ (1 : ℝ≥0∞).toReal ∂μ
        ≤ ∫⁻ y in {y | R ≤ nndist x₀ y}, edist x₀ y ^ (2 : ℝ) ∂μ := by
      refine setLIntegral_mono_ae' ?_ (Filter.Eventually.of_forall fun y hy ↦ ?_)
      · exact (isClosed_le continuous_const (continuous_nndist.comp (continuous_const.prodMk continuous_id))).measurableSet
      · simp only [ENNReal.toReal_one, ENNReal.rpow_one]
        have hRy : (R : ℝ≥0∞) ≤ edist x₀ y := by
          rw [edist_nndist]
          exact ENNReal.coe_le_coe.2 hy
        have hsq : edist x₀ y ^ (2 : ℝ) = edist x₀ y * edist x₀ y := by
          rw [show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, ENNReal.rpow_natCast, sq]
        rw [hsq]
        exact mul_le_mul_left hRy (edist x₀ y)
    _ ≤ ∫⁻ y, edist x₀ y ^ (2 : ℝ) ∂μ := setLIntegral_le_lintegral _ _
    _ ≤ M := hM

/-- **Relative compactness in `W₁` on a proper metric space from uniform second moments.**
On any proper metric space `(X, d)`, a family `S ⊆ WassersteinSpace 1 X` whose second moments about
a fixed basepoint `x₀` are uniformly bounded by a finite `M` has compact closure in
`WassersteinSpace 1 X`. -/
theorem isCompact_closure_w1_of_uniform_second_moment [ProperSpace X]
    (x₀ : X) {S : Set (TauCeti.WassersteinSpace 1 X)} {M : ℝ≥0∞} (hM : M ≠ ∞)
    (hbound : ∀ μ ∈ S,
      ∫⁻ y, edist x₀ y ^ (2 : ℝ) ∂((μ : ProbabilityMeasure X) : Measure X) ≤ M) :
    IsCompact (closure S) := by
  rw [TauCeti.WassersteinSpace.isCompact_closure_iff_exists_setLIntegral_edist_rpow_le
    ENNReal.one_ne_top x₀]
  intro ε hε
  by_cases hεtop : ε = ∞
  · refine ⟨1, fun μ _ ↦ ?_⟩
    simp [hεtop]
  · set R : ℝ≥0 := max 1 (M.toNNReal / ε.toNNReal + 1)
    have hRpos : 0 < R := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
    refine ⟨R, fun μ hμ ↦ (setLIntegral_edist_tail_le_div_of_second_moment x₀ _
      (hbound μ hμ) hRpos).trans ?_⟩
    have hR0 : (R : ℝ≥0∞) ≠ 0 := ENNReal.coe_ne_zero.2 hRpos.ne'
    rw [ENNReal.div_le_iff_le_mul (Or.inl hR0) (Or.inl ENNReal.coe_ne_top)]
    have hε0 : ε.toNNReal ≠ 0 := (ENNReal.toNNReal_pos hε.ne' hεtop).ne'
    have hnn : M.toNNReal ≤ ε.toNNReal * R := by
      have hdiv : M.toNNReal / ε.toNNReal ≤ R :=
        le_trans (le_add_of_nonneg_right zero_le_one) (le_max_right _ _)
      calc
        M.toNNReal = ε.toNNReal * (M.toNNReal / ε.toNNReal) := by
          rw [mul_div_cancel₀ _ hε0]
        _ ≤ ε.toNNReal * R := by gcongr
    calc
      M = (M.toNNReal : ℝ≥0∞) := (ENNReal.coe_toNNReal hM).symm
      _ ≤ ((ε.toNNReal * R : ℝ≥0) : ℝ≥0∞) := ENNReal.coe_le_coe.2 hnn
      _ = ε * (R : ℝ≥0∞) := by
        rw [ENNReal.coe_mul, ENNReal.coe_toNNReal hεtop]

/-- **Appendix B, Lemma B.1 / Proposition B.2 single-slice `W₁` compactness.**
On a proper metric space `(X, d)`, any sequence `ν : ℕ → WassersteinSpace 1 X` with uniformly
bounded second moments (`≤ V`) about centers `z k` at uniformly bounded distance (`≤ D`) from a
basepoint `x₀` admits a strictly increasing subsequence converging both in `WassersteinSpace 1 X`
and narrowly as probability measures. -/
theorem exists_w1_subseq_of_uniform_variance_and_bounded_centers [ProperSpace X]
    (x₀ : X) (ν : ℕ → TauCeti.WassersteinSpace 1 X) (z : ℕ → X)
    {V D : ℝ≥0∞} (hV : V ≠ ∞) (hD : D ≠ ∞)
    (hvar : ∀ k,
      ∫⁻ y, edist (z k) y ^ (2 : ℝ) ∂((ν k : ProbabilityMeasure X) : Measure X) ≤ V)
    (hcent : ∀ k, edist x₀ (z k) ≤ D) :
    ∃ μ_lim : TauCeti.WassersteinSpace 1 X, ∃ ψ : ℕ → ℕ, StrictMono ψ ∧
      Tendsto (fun k ↦ ν (ψ k)) atTop (𝓝 μ_lim) ∧
      Tendsto (fun k ↦ (ν (ψ k) : ProbabilityMeasure X)) atTop
        (𝓝 (μ_lim : ProbabilityMeasure X)) := by
  set M : ℝ≥0∞ := 2 * D ^ (2 : ℝ) + 2 * V
  have hM : M ≠ ∞ := by
    have hD2 : D ^ (2 : ℝ) ≠ ∞ := ENNReal.rpow_ne_top_of_nonneg (by norm_num) hD
    exact ENNReal.add_ne_top.2 ⟨ENNReal.mul_ne_top (by norm_num) hD2,
      ENNReal.mul_ne_top (by norm_num) hV⟩
  have hbound : ∀ μ ∈ Set.range ν,
      ∫⁻ y, edist x₀ y ^ (2 : ℝ) ∂((μ : ProbabilityMeasure X) : Measure X) ≤ M := by
    rintro _ ⟨k, rfl⟩
    let μk : Measure X := ((ν k : ProbabilityMeasure X) : Measure X)
    have hmeas1 : AEMeasurable (fun _ : X ↦ 2 * D ^ (2 : ℝ)) μk := aemeasurable_const
    have hmeas2 : AEMeasurable (fun y : X ↦ 2 * edist (z k) y ^ (2 : ℝ)) μk :=
      ((measurable_edist_right.pow_const (2 : ℝ)).const_mul 2).aemeasurable
    calc
      ∫⁻ y, edist x₀ y ^ (2 : ℝ) ∂μk
          ≤ ∫⁻ y, (2 * D ^ (2 : ℝ) + 2 * edist (z k) y ^ (2 : ℝ)) ∂μk := by
        refine lintegral_mono fun y ↦ ?_
        have htri : edist x₀ y ≤ D + edist (z k) y :=
          (edist_triangle x₀ (z k) y).trans (by gcongr; exact hcent k)
        exact (ENNReal.rpow_le_rpow htri (by norm_num)).trans (ennreal_sq_add_le D (edist (z k) y))
      _ = (∫⁻ _ : X, (2 * D ^ (2 : ℝ)) ∂μk) +
            ∫⁻ y, (2 * edist (z k) y ^ (2 : ℝ)) ∂μk :=
        lintegral_add_left' hmeas1 _
      _ = 2 * D ^ (2 : ℝ) + 2 * ∫⁻ y, edist (z k) y ^ (2 : ℝ) ∂μk := by
        rw [lintegral_const, measure_univ, mul_one,
          lintegral_const_mul' (2 : ℝ≥0∞) _ (by norm_num)]
      _ ≤ 2 * D ^ (2 : ℝ) + 2 * V := by
        gcongr
        exact hvar k
  have hK : IsCompact (closure (Set.range ν)) :=
    isCompact_closure_w1_of_uniform_second_moment x₀ hM hbound
  obtain ⟨μ_lim, -, ψ, hψ, hlim⟩ :=
    hK.tendsto_subseq fun k ↦ subset_closure (Set.mem_range_self k)
  exact ⟨μ_lim, ψ, hψ, hlim,
    (TauCeti.WassersteinSpace.continuous_toProbabilityMeasure.continuousAt.tendsto).comp hlim⟩

/-- **Existence of an anchored center from first-moment anchor and pairwise variance.**
For any probability measure `μ` with first moment `∫⁻ x, edist x₀ x ∂μ ≤ D` and pairwise variance
`∫⁻ x, ∫⁻ y, edist x y ^ 2 ∂μ ∂μ ≤ V` (with `D, V < ∞`), Markov's inequality yields a point `z`
satisfying both `edist x₀ z ≤ 3 * D + 1` and `∫⁻ y, edist z y ^ 2 ∂μ ≤ 3 * V + 1`. -/
theorem exists_anchored_center_of_first_moment_and_pairwise_variance [SecondCountableTopology X]
    (x₀ : X) (μ : Measure X) [IsProbabilityMeasure μ]
    {D V : ℝ≥0∞} (hD : D ≠ ∞) (hV : V ≠ ∞)
    (hfirst : ∫⁻ x, edist x₀ x ∂μ ≤ D)
    (hvar : ∫⁻ x, (∫⁻ y, edist x y ^ (2 : ℝ) ∂μ) ∂μ ≤ V) :
    ∃ z : X, edist x₀ z ≤ 3 * D + 1 ∧ ∫⁻ y, edist z y ^ (2 : ℝ) ∂μ ≤ 3 * V + 1 := by
  let f : X → ℝ≥0∞ := fun x ↦ edist x₀ x
  let g : X → ℝ≥0∞ := fun x ↦ ∫⁻ y, edist x y ^ (2 : ℝ) ∂μ
  let A : Set X := {x | 3 * D + 1 < f x}
  let B : Set X := {x | 3 * V + 1 < g x}
  have hf_meas : Measurable f := measurable_edist_right
  have hg_meas : Measurable g :=
    (measurable_edist.pow_const (2 : ℝ)).lintegral_prod_right'
  have hA_le : μ A ≤ (1 : ℝ≥0∞) / 3 := by
    have hpos : (3 * D + 1 : ℝ≥0∞) ≠ 0 := by simp
    have htop : (3 * D + 1 : ℝ≥0∞) ≠ ∞ :=
      ENNReal.add_ne_top.2 ⟨ENNReal.mul_ne_top (by norm_num) hD, by norm_num⟩
    have hmarkov : (3 * D + 1) * μ A ≤ ∫⁻ x, f x ∂μ := by
      calc
        (3 * D + 1) * μ A = ∫⁻ _ in A, (3 * D + 1 : ℝ≥0∞) ∂μ := by
          rw [setLIntegral_const]
        _ ≤ ∫⁻ x in A, f x ∂μ := by
          refine setLIntegral_mono' (measurableSet_lt measurable_const hf_meas) ?_
          intro x hx
          exact le_of_lt hx
        _ ≤ ∫⁻ x, f x ∂μ := setLIntegral_le_lintegral _ _
    have h3 : (3 * D + 1) * μ A ≤ D := hmarkov.trans hfirst
    have hdiv : μ A ≤ D / (3 * D + 1) :=
      (ENNReal.le_div_iff_mul_le (Or.inl hpos) (Or.inl htop)).2 (by rwa [mul_comm])
    refine hdiv.trans ?_
    rw [ENNReal.div_le_iff_le_mul (Or.inl hpos) (Or.inl htop), one_div,
      ← ENNReal.div_eq_inv_mul,
      ENNReal.le_div_iff_mul_le (Or.inl (by norm_num)) (Or.inl (by norm_num)), mul_comm]
    exact le_self_add
  have hB_le : μ B ≤ (1 : ℝ≥0∞) / 3 := by
    have hpos : (3 * V + 1 : ℝ≥0∞) ≠ 0 := by simp
    have htop : (3 * V + 1 : ℝ≥0∞) ≠ ∞ :=
      ENNReal.add_ne_top.2 ⟨ENNReal.mul_ne_top (by norm_num) hV, by norm_num⟩
    have hmarkov : (3 * V + 1) * μ B ≤ ∫⁻ x, g x ∂μ := by
      calc
        (3 * V + 1) * μ B = ∫⁻ _ in B, (3 * V + 1 : ℝ≥0∞) ∂μ := by
          rw [setLIntegral_const]
        _ ≤ ∫⁻ x in B, g x ∂μ := by
          refine setLIntegral_mono' (measurableSet_lt measurable_const hg_meas) ?_
          intro x hx
          exact le_of_lt hx
        _ ≤ ∫⁻ x, g x ∂μ := setLIntegral_le_lintegral _ _
    have h3 : (3 * V + 1) * μ B ≤ V := hmarkov.trans hvar
    have hdiv : μ B ≤ V / (3 * V + 1) :=
      (ENNReal.le_div_iff_mul_le (Or.inl hpos) (Or.inl htop)).2 (by rwa [mul_comm])
    refine hdiv.trans ?_
    rw [ENNReal.div_le_iff_le_mul (Or.inl hpos) (Or.inl htop), one_div,
      ← ENNReal.div_eq_inv_mul,
      ENNReal.le_div_iff_mul_le (Or.inl (by norm_num)) (Or.inl (by norm_num)), mul_comm]
    exact le_self_add
  have hunion_lt : μ (A ∪ B) < μ univ := by
    have hle : μ (A ∪ B) ≤ (1 : ℝ≥0∞) / 3 + (1 : ℝ≥0∞) / 3 :=
      (measure_union_le A B).trans (add_le_add hA_le hB_le)
    have hlt : ((1 : ℝ≥0∞) / 3 + (1 : ℝ≥0∞) / 3) < 1 := by
      rw [← ENNReal.add_div]
      rw [ENNReal.div_lt_iff (Or.inl (by norm_num)) (Or.inl (by norm_num))]
      norm_num
    rw [measure_univ]
    exact lt_of_le_of_lt hle hlt
  have hne : (A ∪ B)ᶜ.Nonempty := by
    by_contra hempty
    rw [Set.not_nonempty_iff_eq_empty, Set.compl_empty_iff] at hempty
    rw [hempty] at hunion_lt
    exact lt_irrefl _ hunion_lt
  obtain ⟨z, hz⟩ := hne
  rw [Set.mem_compl_iff, Set.mem_union, not_or] at hz
  exact ⟨z, le_of_not_gt hz.1, le_of_not_gt hz.2⟩

/-- **Appendix B, Lemma B.1 exact-input `W₁` compactness from first-moment anchor and pairwise
variance.**
On a proper metric space `(X, d)`, any sequence `ν : ℕ → WassersteinSpace 1 X` with uniformly
bounded `W₁`-distance to `δ_{x₀}` (`edist (diracW1 x₀) (ν k) ≤ D`) and uniformly bounded pairwise
variance (`∫⁻ x, ∫⁻ y, edist x y ^ 2 ∂ν_k ∂ν_k ≤ V`, with `D, V < ∞`) admits a strictly increasing
subsequence converging both in `WassersteinSpace 1 X` and narrowly as probability measures. -/
theorem exists_w1_subseq_of_first_moment_anchor_and_pairwise_variance [ProperSpace X]
    (x₀ : X) (ν : ℕ → TauCeti.WassersteinSpace 1 X)
    {D V : ℝ≥0∞} (hD : D ≠ ∞) (hV : V ≠ ∞)
    (hanchor : ∀ k, edist (diracW1 x₀) (ν k) ≤ D)
    (hpvar : ∀ k,
      ∫⁻ x, (∫⁻ y, edist x y ^ (2 : ℝ) ∂((ν k : ProbabilityMeasure X) : Measure X))
        ∂((ν k : ProbabilityMeasure X) : Measure X) ≤ V) :
    ∃ μ_lim : TauCeti.WassersteinSpace 1 X, ∃ ψ : ℕ → ℕ, StrictMono ψ ∧
      Tendsto (fun k ↦ ν (ψ k)) atTop (𝓝 μ_lim) ∧
      Tendsto (fun k ↦ (ν (ψ k) : ProbabilityMeasure X)) atTop
        (𝓝 (μ_lim : ProbabilityMeasure X)) := by
  have hex : ∀ k, ∃ z : X,
      edist x₀ z ≤ 3 * D + 1 ∧
        ∫⁻ y, edist z y ^ (2 : ℝ) ∂((ν k : ProbabilityMeasure X) : Measure X) ≤ 3 * V + 1 := by
    intro k
    have hfirst : ∫⁻ x, edist x₀ x ∂((ν k : ProbabilityMeasure X) : Measure X) ≤ D := by
      rw [← edist_diracW1_eq_lintegral]
      exact hanchor k
    exact exists_anchored_center_of_first_moment_and_pairwise_variance
      x₀ ((ν k : ProbabilityMeasure X) : Measure X) hD hV hfirst (hpvar k)
  choose z hz_cent hz_var using hex
  have hD' : 3 * D + 1 ≠ ∞ :=
    ENNReal.add_ne_top.2 ⟨ENNReal.mul_ne_top (by norm_num) hD, by norm_num⟩
  have hV' : 3 * V + 1 ≠ ∞ :=
    ENNReal.add_ne_top.2 ⟨ENNReal.mul_ne_top (by norm_num) hV, by norm_num⟩
  exact exists_w1_subseq_of_uniform_variance_and_bounded_centers x₀ ν z hV' hD' hz_var hz_cent

end SecondMomentCompactness

end LocalRicciScalar4DTauCeti
