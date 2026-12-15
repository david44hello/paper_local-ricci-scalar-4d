-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import LocalRicciScalar4D.Core
import Mathlib.Topology.Order.Basic
import Mathlib.Tactic

/-!
# Sections 1.2, 3, and 4: Singular-Set Equality `Σ_Rm = Σ_R` & Pseudolocality Contradiction

Pure-Mathlib unconditional proof of:
1. Exact singular-set identification `Σ_Rm = Σ_R` (Eqs. (1.2), (1.5), (1.8)), using the earlier-slab
   scalar upper bound on `[0, s]` to promote a late-time `[s, T)` local scalar bound to `[0, T)`
   and combining with the supplied local transfer equivalence,
2. Pointed-limit Perelman entropy lower-bound transfer (Eqs. (4.9)–(4.11)), and
3. Complete-flow pseudolocality blowup contradiction (Eqs. (4.14)–(4.15))
(`thm_1_1_1_2_singular_set_equality_and_pseudolocality_gap`).
-/

public section

open scoped Topology

namespace LocalRicciScalar4D

/-- Sections 1.2, 3, and 4: Exact singular-set equality `Σ_Rm = Σ_R` (Eqs. (1.2), (1.5), (1.8))
using earlier-slab bounds to promote `[s, T)` tail bounds to `[0, T)` together with the supplied
local transfer equivalence, pointed-limit Perelman entropy transfer (Eqs. (4.9)–(4.11)), and
complete-flow pseudolocality blowup contradiction (Eq. (4.14) and the estimate immediately
following Eq. (4.15), for `t_k < T` with `t_k → T`). -/
theorem thm_1_1_1_2_singular_set_equality_and_pseudolocality_gap :
    (∀ {M : Type*} [TopologicalSpace M] (T : ℝ) (B : M → ℝ → ℝ → Set M) (R_fn Rm_fn : M → ℝ → ℝ),
      0 < T →
      (∀ s ∈ Set.Ico (0 : ℝ) T, ∃ M_s : ℝ, ∀ y : M, ∀ t ∈ Set.Icc (0 : ℝ) s, R_fn y t ≤ M_s) →
      (∀ x : M,
        (∃ ρ > 0, ∃ R₀ : ℝ, ∀ t ∈ Set.Ico (0 : ℝ) T, ∀ y ∈ B x ρ t, R_fn y t ≤ R₀) ↔
        (∃ U : Set M, IsOpen U ∧ x ∈ U ∧
          ∃ C : ℝ, ∀ y ∈ U, ∀ t ∈ Set.Ico (0 : ℝ) T, Rm_fn y t ≤ C)) →
      singularSetRm T Rm_fn = localScalarBlowupSet T B R_fn) ∧
    (∀ (T A : ℝ) (ν_init ν_half : ℝ → ℝ) (τ : ℝ) (W_k : ℕ → ℝ) (W_inf : ℝ),
      0 < T → 0 < τ → τ ≤ T →
      (∀ s ∈ Set.Ioc (0 : ℝ) (2 * T), -A ≤ ν_init s) →
      (∀ s ∈ Set.Ioc (0 : ℝ) T, ν_init (s + T / 2) ≤ ν_half s) →
      (∀ k : ℕ, ν_half τ ≤ W_k k) →
      Filter.Tendsto W_k Filter.atTop (𝓝 W_inf) →
      -A ≤ W_inf) ∧
    (∀ (T τ₀ i_inf M_inf : ℝ),
      0 < T → 0 < τ₀ → 0 < i_inf → 0 < M_inf →
      let m : ℝ := min (1 / 64) (min (i_inf ^ 2 / 4) (1 / (8 * M_inf)))
      ∃ t_star : ℝ,
        max (3 * T / 4) (T - (1 / 2) * τ₀ * m) < t_star ∧ t_star < T ∧
        T - t_star < τ₀ * m ∧
        ∀ (t_k Q : ℕ → ℝ),
          (∀ k, t_k k < T) →
          Filter.Tendsto t_k Filter.atTop (𝓝 T) →
          Filter.Tendsto Q Filter.atTop Filter.atTop →
          ¬ (∀ᶠ k in Filter.atTop, Q k ≤ 1 / (t_k k - t_star))) := by
  refine ⟨?_, ?_, ?_⟩
  · intro M _ T B R_fn Rm_fn hT hslab hiff
    ext x
    simp only [singularSetRm, localScalarBlowupSet, Set.mem_ofPred_eq]
    rw [← hiff x]
    have htail_iff :
        (∃ ρ > 0, ∃ R₀ : ℝ, ∀ t ∈ Set.Ico (0 : ℝ) T, ∀ y ∈ B x ρ t, R_fn y t ≤ R₀) ↔
        (∃ ρ > 0, ∃ s ∈ Set.Ico (0 : ℝ) T, ∃ R₀ : ℝ,
          ∀ t ∈ Set.Ico s T, ∀ y ∈ B x ρ t, R_fn y t ≤ R₀) := by
      constructor
      · rintro ⟨ρ, hρ, R₀, hbd⟩
        exact ⟨ρ, hρ, 0, ⟨le_rfl, hT⟩, R₀, hbd⟩
      · rintro ⟨ρ, hρ, s, hs, R₀, htail⟩
        obtain ⟨M_s, hMs⟩ := hslab s hs
        refine ⟨ρ, hρ, max R₀ M_s, ?_⟩
        intro t ht y hy
        rcases le_or_gt t s with hts | hst
        · exact (hMs y t ⟨ht.1, hts⟩).trans (le_max_right R₀ M_s)
        · exact (htail t ⟨hst.le, ht.2⟩ y hy).trans (le_max_left R₀ M_s)
    rw [htail_iff]
    push Not
    rfl
  · intro T A ν_init ν_half τ W_k W_inf hT hτ hτT hν_init hν_half hWk htend
    refine ge_of_tendsto htend (Filter.Eventually.of_forall fun k => ?_)
    have h1 : -A ≤ ν_init (τ + T / 2) := hν_init (τ + T / 2) ⟨by linarith, by linarith⟩
    have h2 : ν_init (τ + T / 2) ≤ ν_half τ := hν_half τ ⟨hτ, hτT⟩
    exact h1.trans (h2.trans (hWk k))
  · intro T τ₀ i_inf M_inf hT hτ₀ hi hM
    dsimp only
    set m : ℝ := min (1 / 64) (min (i_inf ^ 2 / 4) (1 / (8 * M_inf)))
    have hm_pos : 0 < m := by
      have h1 : (0 : ℝ) < 1 / 64 := by norm_num
      have h2 : (0 : ℝ) < i_inf ^ 2 / 4 := by positivity
      have h3 : (0 : ℝ) < 1 / (8 * M_inf) := by positivity
      exact lt_min h1 (lt_min h2 h3)
    set lo : ℝ := max (3 * T / 4) (T - (1 / 2) * τ₀ * m)
    have hlo_lt : lo < T := max_lt (by linarith) (by nlinarith)
    set t_star : ℝ := (lo + T) / 2 with htdef
    have hlo_tstar : lo < t_star := by linarith [hlo_lt, htdef]
    have htstar_T : t_star < T := by linarith [hlo_lt, htdef]
    have hgap : T - t_star < τ₀ * m := by
      have hle : T - (1 / 2) * τ₀ * m ≤ lo := le_max_right _ _
      nlinarith [htdef]
    refine ⟨t_star, hlo_tstar, htstar_T, hgap, ?_⟩
    intro t_k Q _ htk hQ hbound
    have hmid_lt : (t_star + T) / 2 < T := by linarith
    have htk_ev : ∀ᶠ k in Filter.atTop, (t_star + T) / 2 < t_k k :=
      htk.eventually (Ioi_mem_nhds hmid_lt)
    have hQ_ev : ∀ᶠ k in Filter.atTop, 2 / (T - t_star) < Q k :=
      hQ.eventually (Filter.eventually_gt_atTop (2 / (T - t_star)))
    obtain ⟨k, htk_k, hQ_k, hbd_k⟩ := (htk_ev.and (hQ_ev.and hbound)).exists
    have hdiff_pos : 0 < (T - t_star) / 2 := by linarith
    have hdiff_le : (T - t_star) / 2 ≤ t_k k - t_star := by linarith
    have hinv_le : 1 / (t_k k - t_star) ≤ 2 / (T - t_star) := by
      have h1 := one_div_le_one_div_of_le hdiff_pos hdiff_le
      have h2 : 1 / ((T - t_star) / 2) = 2 / (T - t_star) := by
        have hne : T - t_star ≠ 0 := by linarith
        field_simp [hne]
      linarith
    linarith

end LocalRicciScalar4D
