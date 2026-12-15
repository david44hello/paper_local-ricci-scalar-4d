-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import LocalRicciScalar4D.Core
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

/-!
# Orbifold Excision Limit, Geodesic-Ray Avoidance, and Stopped-Radius Volume Covering

Pure-Mathlib proofs for Section 5.1 (Lemma 5.1) and Appendix D (Lemma D.2):
1. Satake orbifold Euler characteristic `ε`-excision limit recovering
   `χ_orb(O⁴) = χ_exc + ∑ 1 / |Γ_j|`.
2. Lebesgue-measure geodesic-ray avoidance of `N` singular centers at scale `ρ' = r₀' / (10 N + 10)`
   giving `2 c_* = (1/2) (ρ')² > 0` and an explicit avoiding parameter `t ∈ [0, r₀']`.
3. `ENNReal` measure subadditivity for the orbifold-stopped curvature-radius bad set.
-/

public section

open scoped Topology

namespace LocalRicciScalar4D

private lemma satake_excision_limit {k : ℕ} (ord : Fin k → ℕ) (χ_exc I_lim : ℝ)
    (I : ℝ → ℝ) (β : Fin k → ℝ → ℝ)
    (_hord : ∀ j, 0 < ord j)
    (hI : Filter.Tendsto I (nhdsWithin 0 (Set.Ioi 0)) (𝓝 I_lim))
    (hβ : ∀ j, Filter.Tendsto (β j) (nhdsWithin 0 (Set.Ioi 0)) (𝓝 1))
    (heq : ∀ᶠ ε in nhdsWithin (0 : ℝ) (Set.Ioi 0),
      χ_exc = I ε + ∑ j : Fin k, (-(1 / (ord j : ℝ)) * β j ε)) :
    I_lim = orbifoldEulerChar χ_exc ord := by
  have hI_eq :
      I =ᶠ[nhdsWithin 0 (Set.Ioi 0)]
        fun ε => χ_exc + ∑ j : Fin k, (1 / (ord j : ℝ)) * β j ε := by
    filter_upwards [heq] with ε h
    have hsum :
        ∑ j : Fin k, (-(1 / (ord j : ℝ)) * β j ε) =
          -(∑ j : Fin k, (1 / (ord j : ℝ)) * β j ε) := by
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun j _ => ?_
      ring
    linarith
  have hsum_tendsto :
      Filter.Tendsto (fun ε => χ_exc + ∑ j : Fin k, (1 / (ord j : ℝ)) * β j ε)
        (nhdsWithin 0 (Set.Ioi 0)) (𝓝 (orbifoldEulerChar χ_exc ord)) := by
    unfold orbifoldEulerChar
    refine Filter.Tendsto.const_add χ_exc ?_
    have hterm :
        ∀ j ∈ (Finset.univ : Finset (Fin k)),
          Filter.Tendsto (fun ε => (1 / (ord j : ℝ)) * β j ε)
            (nhdsWithin 0 (Set.Ioi 0)) (𝓝 ((1 : ℝ) / (ord j : ℝ))) := by
      intro j _
      simpa [mul_one] using (hβ j).const_mul ((1 : ℝ) / (ord j : ℝ))
    exact tendsto_finsetSum Finset.univ hterm
  exact tendsto_nhds_unique hI (hsum_tendsto.congr' hI_eq.symm)

private lemma geodesic_ray_avoidance (r₀' : ℝ) (N : ℕ) (c : Fin N → ℝ) (hr₀' : 0 < r₀') :
    let ρ' : ℝ := r₀' / (10 * (N : ℝ) + 10)
    0 < (1 / 2 : ℝ) * ρ' ^ 2 ∧
    ∃ t ∈ Set.Icc (0 : ℝ) r₀', ∀ j : Fin N, ρ' ≤ |t - c j| := by
  intro ρ'
  have hden : 0 < 10 * (N : ℝ) + 10 := by positivity
  have hρ' : 0 < ρ' := div_pos hr₀' hden
  refine ⟨by positivity, ?_⟩
  let B : Set ℝ := ⋃ j : Fin N, Set.Ioo (c j - ρ') (c j + ρ')
  have hB_le : MeasureTheory.volume B ≤ ENNReal.ofReal (2 * (N : ℝ) * ρ') := by
    calc
      MeasureTheory.volume B
          ≤ ∑ j : Fin N, MeasureTheory.volume (Set.Ioo (c j - ρ') (c j + ρ')) :=
            MeasureTheory.measure_iUnion_fintype_le _ _
      _ = ∑ _j : Fin N, ENNReal.ofReal (2 * ρ') := by
            refine Finset.sum_congr rfl fun j _ => ?_
            rw [Real.volume_Ioo]
            congr 1
            ring
      _ = (N : ENNReal) * ENNReal.ofReal (2 * ρ') := by
            simp [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      _ = ENNReal.ofReal (2 * (N : ℝ) * ρ') := by
            rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg N)]
            congr 1
            ring
  have hlt_real : 2 * (N : ℝ) * ρ' < r₀' := by
    have h1 : 2 * (N : ℝ) < 10 * (N : ℝ) + 10 := by linarith
    calc
      2 * (N : ℝ) * ρ' = (2 * (N : ℝ)) * (r₀' / (10 * (N : ℝ) + 10)) := rfl
      _ < (10 * (N : ℝ) + 10) * (r₀' / (10 * (N : ℝ) + 10)) :=
          mul_lt_mul_of_pos_right h1 (div_pos hr₀' hden)
      _ = r₀' := mul_div_cancel₀ r₀' (ne_of_gt hden)
  have hvol_lt : MeasureTheory.volume B < MeasureTheory.volume (Set.Icc (0 : ℝ) r₀') := by
    rw [Real.volume_Icc, sub_zero]
    exact lt_of_le_of_lt hB_le (ENNReal.ofReal_lt_ofReal_iff hr₀' |>.mpr hlt_real)
  have hdiff_ne : (Set.Icc (0 : ℝ) r₀' \ B).Nonempty := by
    by_contra hemp
    rw [Set.not_nonempty_iff_eq_empty, Set.sdiff_eq_empty] at hemp
    exact not_le_of_gt hvol_lt (MeasureTheory.measure_mono hemp)
  obtain ⟨t, ht_Icc, ht_notB⟩ := hdiff_ne
  refine ⟨t, ht_Icc, fun j => ?_⟩
  have hnot : t ∉ Set.Ioo (c j - ρ') (c j + ρ') := fun h =>
    ht_notB (Set.mem_iUnion.mpr ⟨j, h⟩)
  by_contra hlt
  push Not at hlt
  rw [abs_lt] at hlt
  exact hnot ⟨by linarith, by linarith⟩

private lemma stopped_radius_bad_set_volume {O : Type*} [MeasurableSpace O]
    (μ : MeasureTheory.Measure O) {k : ℕ}
    (l_g l_hat : O → ℝ) (dist_pt : O → Fin k → ℝ) (r : ℝ)
    (hcover : ∀ y : O, l_hat y < r → l_g y < r ∨ ∃ j : Fin k, dist_pt y j < r) :
    μ {y | l_hat y < r} ≤ μ {y | l_g y < r} + ∑ j : Fin k, μ {y | dist_pt y j < r} := by
  have hsub : {y | l_hat y < r} ⊆ {y | l_g y < r} ∪ ⋃ j : Fin k, {y | dist_pt y j < r} := by
    intro y hy
    rcases hcover y hy with h1 | ⟨j, hj⟩
    · exact Or.inl h1
    · exact Or.inr (Set.mem_iUnion.mpr ⟨j, hj⟩)
  calc
    μ {y | l_hat y < r}
        ≤ μ ({y | l_g y < r} ∪ ⋃ j : Fin k, {y | dist_pt y j < r}) :=
          MeasureTheory.measure_mono hsub
    _ ≤ μ {y | l_g y < r} + μ (⋃ j : Fin k, {y | dist_pt y j < r}) :=
          MeasureTheory.measure_union_le _ _
    _ ≤ μ {y | l_g y < r} + ∑ j : Fin k, μ {y | dist_pt y j < r} :=
          add_le_add le_rfl (MeasureTheory.measure_iUnion_fintype_le _ _)

/-- Section 5.1, Lemma 5.1 (Eqs. (5.3)–(5.6)) & Appendix D, Lemma D.2 (Eq. (D.7)): Satake orbifold
Euler characteristic eventual `ε ↓ 0` excision limit, avoidance of `N` real centers in `[0, r₀']`
giving `2 c_* = (ρ')²/2`, and `ENNReal` subadditivity for the stopped-radius bad set. -/
theorem lem_5_1_D2_satake_excision_limit_and_ray_avoidance :
    (∀ {k : ℕ} (ord : Fin k → ℕ) (χ_exc I_lim : ℝ) (I : ℝ → ℝ) (β : Fin k → ℝ → ℝ),
      (∀ j, 0 < ord j) →
      Filter.Tendsto I (nhdsWithin 0 (Set.Ioi 0)) (𝓝 I_lim) →
      (∀ j, Filter.Tendsto (β j) (nhdsWithin 0 (Set.Ioi 0)) (𝓝 1)) →
      (∀ᶠ ε in nhdsWithin (0 : ℝ) (Set.Ioi 0),
        χ_exc = I ε + ∑ j : Fin k, (-(1 / (ord j : ℝ)) * β j ε)) →
      I_lim = orbifoldEulerChar χ_exc ord) ∧
    (∀ (r₀' : ℝ) (N : ℕ) (c : Fin N → ℝ),
      0 < r₀' →
      let ρ' : ℝ := r₀' / (10 * (N : ℝ) + 10)
      0 < (1 / 2 : ℝ) * ρ' ^ 2 ∧
      ∃ t ∈ Set.Icc (0 : ℝ) r₀', ∀ j : Fin N, ρ' ≤ |t - c j|) ∧
    (∀ {O : Type*} [MeasurableSpace O] (μ : MeasureTheory.Measure O) {k : ℕ}
      (l_g l_hat : O → ℝ) (dist_pt : O → Fin k → ℝ) (r : ℝ),
      (∀ y : O, l_hat y < r → l_g y < r ∨ ∃ j : Fin k, dist_pt y j < r) →
      μ {y | l_hat y < r} ≤ μ {y | l_g y < r} + ∑ j : Fin k, μ {y | dist_pt y j < r}) :=
  ⟨fun ord χ_exc I_lim I β hord hI hβ heq => satake_excision_limit ord χ_exc I_lim I β hord hI hβ heq,
   geodesic_ray_avoidance,
   fun {_ _} μ {_} l_g l_hat dist_pt r hcover => stopped_radius_bad_set_volume μ l_g l_hat dist_pt r hcover⟩

end LocalRicciScalar4D
