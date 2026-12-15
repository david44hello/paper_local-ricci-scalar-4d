-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import LocalRicciScalar4D.Core
import LocalRicciScalar4D.AnalyticEngines.BlowupEquivalence

/-!
# Main Theorems (Abstract Conditional-Implication Schemes) for `LocalRicciScalar4D`

Abstract conditional-implication schemes for the eight main theorems and lemmas of
*Local Scalar-Curvature Bounds Force Smooth Extension in Four-Dimensional Ricci Flow*:
- `thm_2_1_local_discreteness` (Section 2.1, Theorem 2.1)
- `thm_2_2_local_l2_curvature_bound` (Section 2.2, Theorem 2.2)
- `thm_1_4_local_discreteness_and_l2_bound` (Section 1.2, Theorem 1.4)
- `thm_3_1_localized_bubble_tree_elimination` (Section 3, Theorem 3.1)
- `thm_1_1_local_scalar_blowup` (Sections 1.2 and 3, Theorem 1.1)
- `thm_1_2_complete_noncompact_extension` (Sections 1.2 and 4, Theorem 1.2)
- `lem_5_1_orbifold_cgb_and_global_l2` (Section 5.1, Lemma 5.1)
- `thm_1_3_closed_four_orbifold_extension` (Sections 1.2 and 5, Theorem 1.3)
-/

public section

namespace LocalRicciScalar4D

/-- Abstract scheme for Theorem 2.1 (Section 2.1): local discreteness and finite intersection of
`𝒮_T` with every closed ball `{d_{M_T}(x̄₀, ·) ≤ r'}` (`r' < r₂ < r₀`). -/
theorem thm_2_1_local_discreteness (inp : Thm21Input) (r₂ : ℝ) (hr₂ : 0 < r₂) (hr₂lt : r₂ < inp.r0) :
    (∀ y : inp.PointT, inp.dMT inp.x0Bar y < r₂ →
      ¬ (∀ ε > 0, ∃ w ∈ inp.ST, w ≠ y ∧ inp.dMT w y < ε)) ∧
    (∀ r' : ℝ, 0 < r' → r' < r₂ →
      ({y : inp.PointT | y ∈ inp.ST ∧ inp.dMT inp.x0Bar y ≤ r'}).Finite) := by
  refine ⟨inp.noAccumulationInBall r₂ hr₂ hr₂lt, ?_⟩
  intro r' hr' hr'lt
  apply inp.closedBallCompact r' hr' (lt_trans hr'lt hr₂lt)
  · intro y hy
    exact hy.2
  · intro z hz hacc
    let r_mid : ℝ := (max (inp.dMT inp.x0Bar z) r₂ + inp.r0) / 2
    have hrmid_pos : 0 < r_mid := by
      have h1 : r₂ ≤ max (inp.dMT inp.x0Bar z) r₂ := le_max_right _ _
      dsimp only [r_mid]
      linarith
    have hrmid_lt : r_mid < inp.r0 := by
      have h1 : max (inp.dMT inp.x0Bar z) r₂ < inp.r0 := max_lt hz hr₂lt
      dsimp only [r_mid]
      linarith
    have hz_lt : inp.dMT inp.x0Bar z < r_mid := by
      have h1 : inp.dMT inp.x0Bar z ≤ max (inp.dMT inp.x0Bar z) r₂ := le_max_left _ _
      have h2 : max (inp.dMT inp.x0Bar z) r₂ < inp.r0 := max_lt hz hr₂lt
      dsimp only [r_mid]
      linarith
    refine inp.noAccumulationInBall r_mid hrmid_pos hrmid_lt z hz_lt ?_
    intro ε hε
    obtain ⟨w, hw, hwne, hdist⟩ := hacc ε hε
    exact ⟨w, hw.1, hwne, hdist⟩

/-- Abstract scheme for Theorem 2.2 (Section 2.2): smooth regular collar and localized `L²`-Rm /
`L⁴`-Ricci bounds on the enclosed compact domain `Ω`. -/
theorem thm_2_2_local_l2_curvature_bound (inp : Thm22Input)
    (r₁ r₂ : ℝ) (hr₁ : 0 < r₁) (hr₁₂ : r₁ < r₂) (hr₂ : r₂ < inp.r0) :
    inp.hasRegularCollar r₁ r₂ ∧
    ∃ (Ω : inp.Domain) (UA : inp.Collar),
      inp.domainEnclosed Ω UA r₁ r₂ ∧ inp.l2RmBounded Ω ∧ inp.l4RicBounded Ω UA := by
  obtain ⟨hcol, Ω, UA, henc⟩ := inp.collarFromDiscreteness r₁ r₂ hr₁ hr₁₂ hr₂
  obtain ⟨hl2, hl4⟩ := inp.gronwallClosure Ω UA r₁ r₂ henc
  exact ⟨hcol, Ω, UA, henc, hl2, hl4⟩

/-- Abstract scheme for Theorem 1.4 (Section 1.2): combines Part 1 (closed sub-ball finiteness)
and Part 2 (regular collar and localized `L²`-Rm / `L⁴`-Ricci bounds) for paired interfaces sharing `r₀`. -/
theorem thm_1_4_local_discreteness_and_l2_bound (inp : Thm14Input)
    (r₁ r₂ : ℝ) (hr₁ : 0 < r₁) (hr₁₂ : r₁ < r₂) (hr₂ : r₂ < inp.t21.r0) :
    (∀ r' : ℝ, 0 < r' → r' < r₂ →
      ({y : inp.t21.PointT | y ∈ inp.t21.ST ∧ inp.t21.dMT inp.t21.x0Bar y ≤ r'}).Finite) ∧
    inp.t22.hasRegularCollar r₁ r₂ ∧
    ∃ (Ω : inp.t22.Domain) (UA : inp.t22.Collar),
      inp.t22.domainEnclosed Ω UA r₁ r₂ ∧ inp.t22.l2RmBounded Ω ∧ inp.t22.l4RicBounded Ω UA := by
  have h21 := thm_2_1_local_discreteness inp.t21 r₂ (lt_trans hr₁ hr₁₂) hr₂
  have h22 := thm_2_2_local_l2_curvature_bound inp.t22 r₁ r₂ hr₁ hr₁₂ (inp.hr0_eq ▸ hr₂)
  exact ⟨h21.2, h22.1, h22.2⟩

/-- Abstract scheme for the Section 3 application of Theorem 3.1: conditional bubble-tree extraction
and functional contraction on any attempted singular point `y ∈ 𝒮_T` eliminates `𝒮_T` in every
sub-ball `B_{d_{M_T}}(x̄₀, r₂)`, giving uniform curvature bounds and smooth convergence near `x₀`. -/
theorem thm_3_1_localized_bubble_tree_elimination (inp : Thm31Input) :
    (∀ r₂ : ℝ, 0 < r₂ → r₂ < inp.r0 → ∀ y : inp.PointT, inp.dMT inp.x0Bar y < r₂ → y ∉ inp.ST) ∧
    (∀ δ : ℝ, 0 < δ → δ < 1 → inp.unifCurvBoundOnBall δ) ∧
    inp.smoothConvNearX0 := by
  have hnoSing :
      ∀ r₂ : ℝ, 0 < r₂ → r₂ < inp.r0 → ∀ y : inp.PointT, inp.dMT inp.x0Bar y < r₂ → y ∉ inp.ST := by
    intro r₂ hr₂ hr₂lt y hy_lt hy_mem
    let r₁ : ℝ := (max 0 (inp.dMT inp.x0Bar y) + r₂) / 2
    have hmax_lt : max 0 (inp.dMT inp.x0Bar y) < r₂ := max_lt hr₂ hy_lt
    have hr₁_pos : 0 < r₁ := by
      have h0 : (0 : ℝ) ≤ max 0 (inp.dMT inp.x0Bar y) := le_max_left _ _
      dsimp only [r₁]
      linarith
    have hy_lt_r₁ : inp.dMT inp.x0Bar y < r₁ := by
      have hy_le : inp.dMT inp.x0Bar y ≤ max 0 (inp.dMT inp.x0Bar y) := le_max_right _ _
      dsimp only [r₁]
      linarith
    have hr₁_lt_r₂ : r₁ < r₂ := by
      dsimp only [r₁]
      linarith
    have hl2 : ∃ r₁', 0 < r₁' ∧ inp.dMT inp.x0Bar y < r₁' ∧ r₁' < r₂ ∧ inp.hasLocalL2OnCore r₁' r₂ :=
      ⟨r₁, hr₁_pos, hy_lt_r₁, hr₁_lt_r₂, inp.localL2Available r₁ r₂ hr₁_pos hr₁_lt_r₂ hr₂lt⟩
    have htree := inp.treeFromL2 r₂ hr₂ hr₂lt y hy_mem hy_lt hl2
    have hvan := inp.contractionFromTree r₂ hr₂ hr₂lt y hy_mem hy_lt htree
    exact inp.eliminateSingularities r₂ hr₂ hr₂lt y hy_mem hy_lt hvan
  obtain ⟨hcurv, hsmooth⟩ := inp.curvBoundFromNoSing hnoSing
  exact ⟨hnoSing, hcurv, hsmooth⟩

/-- Abstract scheme for Theorem 1.1 (Sections 1.2 and 3): combines `Thm31Input` with the earlier-slab
bound of Eq. (1.2) to obtain uniform curvature bounds, smooth convergence near `x₀`, and exact
singular-set equality `Σ_Rm = Σ_R` (Eqs. (1.5), (1.8)). -/
theorem thm_1_1_local_scalar_blowup (inp : Thm11Input) :
    (∀ δ : ℝ, 0 < δ → δ < 1 → inp.t31.unifCurvBoundOnBall δ) ∧
    inp.t31.smoothConvNearX0 ∧
    @singularSetRm inp.M inp.instTop inp.T inp.Rm_fn =
      localScalarBlowupSet inp.T inp.B inp.R_fn := by
  have h31 := thm_3_1_localized_bubble_tree_elimination inp.t31
  refine ⟨h31.2.1, h31.2.2, ?_⟩
  let _ : TopologicalSpace inp.M := inp.instTop
  exact thm_1_1_1_2_singular_set_equality_and_pseudolocality_gap.1
    inp.T inp.B inp.R_fn inp.Rm_fn inp.hT inp.earlierSlabBound
    (fun x => ⟨inp.localScalarImpliesOpenCurvBound x, inp.openCurvBoundImpliesLocalScalar x⟩)

/-- Abstract scheme for Theorem 1.2 (Sections 1.2 and 4): rules out curvature blowup via the real
pseudolocality gap contradiction (Eqs. (4.14)–(4.15)) and applies Shi's extension. -/
theorem thm_1_2_complete_noncompact_extension (inp : Thm12Input) :
    inp.globalUnifCurvBound ∧ inp.smoothCompleteExtension := by
  have hcurv : inp.globalUnifCurvBound := by
    by_contra h
    obtain ⟨t_star, ht_low, ht_high, _, hgap⟩ :=
      thm_1_1_1_2_singular_set_equality_and_pseudolocality_gap.{0}.2.2
        inp.T inp.τ₀ inp.i_inf inp.M_inf inp.hT inp.hτ₀ inp.hi_inf inp.hM_inf
    obtain ⟨t_k, Q, htk_lt, htk_tend, hQ_tend, hbound⟩ :=
      inp.blowupExtract h t_star ht_low ht_high
    exact hgap t_k Q htk_lt htk_tend hQ_tend hbound
  exact ⟨hcurv, inp.shiExtension hcurv⟩

/-- Abstract scheme for Lemma 5.1 (Section 5.1, Eqs. (5.3)–(5.11)): derives global `L²`-Rm and
`L⁴`-Ricci bounds from the supplied orbifold Chern–Gauss–Bonnet identity. -/
theorem lem_5_1_orbifold_cgb_and_global_l2 (inp : Lem51Input) :
    (∀ t ∈ Set.Ico (0 : ℝ) inp.T, inp.intCGB t = orbifoldEulerChar inp.χ_exc inp.ord) ∧
    (∃ C : ℝ, ∀ t ∈ Set.Ico (0 : ℝ) inp.T, inp.intRmSq t ≤ C) ∧
    inp.globalL4IntBound := by
  obtain ⟨hl2, hl4⟩ := inp.l2AndL4FromCGB inp.cgbIdentity
  exact ⟨inp.cgbIdentity, hl2, hl4⟩

/-- Abstract scheme for Theorem 1.3 (Sections 1.2 and 5): combines supplied orbifold heat bounds,
single-chart and multi-chart elimination, curvature transfer, and smooth orbifold extension. -/
theorem thm_1_3_closed_four_orbifold_extension (inp : Thm13Input) :
    inp.unifOrbifoldCurvBound ∧ inp.smoothOrbifoldLimit ∧ inp.smoothOrbifoldExtension := by
  have h51 := lem_5_1_orbifold_cgb_and_global_l2 inp.l51
  have hsingle := inp.eliminateSingleChart inp.heatBoundsAvailable h51.2.2
  have hmulti := inp.eliminateMultiChart inp.heatBoundsAvailable h51.2.2
  have hcurv := inp.curvBoundFromElim hsingle hmulti
  obtain ⟨hlim, hext⟩ := inp.extensionFromCurvBound hcurv
  exact ⟨hcurv, hlim, hext⟩

end LocalRicciScalar4D
