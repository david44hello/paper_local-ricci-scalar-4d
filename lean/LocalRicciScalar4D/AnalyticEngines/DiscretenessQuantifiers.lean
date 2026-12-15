-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import LocalRicciScalar4D.Core
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.Tactic

/-!
# Section 2.1, Theorem 2.1 (Steps 2–5): Non-Circular Quantifier Chain & Chebyshev/Markov Tightness

Pure-Mathlib unconditional proof of:
1. All 7 strict/nonstrict inequalities of the Step 2–5 quantifier chain (Eq. (2.6)),
2. Probability-measure Chebyshev `8/9`-mass concentration bound on `B(z, 3√H₄ η)`, and
3. Probability-coupling Markov tightness bound `2/L + √ε` (Appendix B, Lemma B.4)
(`thm_2_1_quantifier_chain_and_chebyshev_tightness`).
-/

public section

open MeasureTheory

namespace LocalRicciScalar4D

private theorem markov_real_le {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] (f : Ω → ℝ) (c : ℝ) (hf_meas : Measurable f)
    (hf_nn : ∀ x, 0 ≤ f x) (hc : 0 < c) (hf_int : Integrable f μ) :
    μ.real {x | c ≤ f x} ≤ (∫ x, f x ∂μ) / c := by
  let B : Set Ω := {x | c ≤ f x}
  have hB_meas : MeasurableSet B := measurableSet_le measurable_const hf_meas
  have hle1 : c * μ.real B ≤ ∫ x in B, f x ∂μ := by
    have hconst : ∫ _x in B, c ∂μ = c * μ.real B := by
      rw [setIntegral_const, smul_eq_mul, mul_comm]
    rw [← hconst]
    refine setIntegral_mono_on (integrableOn_const (by simp)) hf_int.integrableOn hB_meas ?_
    intro x hx
    exact hx
  have hle2 : ∫ x in B, f x ∂μ ≤ ∫ x, f x ∂μ :=
    setIntegral_le_integral hf_int (Filter.Eventually.of_forall hf_nn)
  rw [le_div_iff₀ hc]
  linarith

private theorem chebyshev_eight_ninths {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] (d : Ω → ℝ) (H₄ η : ℝ)
    (hd_meas : Measurable d) (_hd_nn : ∀ x, 0 ≤ d x) (hH : 0 < H₄) (hη : 0 < η)
    (hd_int : Integrable (fun x => (d x) ^ 2) μ)
    (hvar : ∫ x, (d x) ^ 2 ∂μ ≤ H₄ * η ^ 2) :
    (8 : ℝ) / 9 ≤ μ.real {x | d x < 3 * Real.sqrt H₄ * η} := by
  let A : Set Ω := {x | d x < 3 * Real.sqrt H₄ * η}
  let B : Set Ω := {x | 9 * H₄ * η ^ 2 ≤ (d x) ^ 2}
  have hA_meas : MeasurableSet A := measurableSet_lt hd_meas measurable_const
  have hcompl : Aᶜ ⊆ B := by
    intro x hx
    simp only [Set.mem_compl_iff, Set.mem_ofPred_eq, not_lt, A, B] at hx ⊢
    have hsq : (3 * Real.sqrt H₄ * η) ^ 2 ≤ (d x) ^ 2 :=
      pow_le_pow_left₀ (by positivity) hx 2
    have h9 : (3 * Real.sqrt H₄ * η) ^ 2 = 9 * H₄ * η ^ 2 := by
      have hsqH : Real.sqrt H₄ ^ 2 = H₄ := Real.sq_sqrt hH.le
      calc
        (3 * Real.sqrt H₄ * η) ^ 2 = 9 * Real.sqrt H₄ ^ 2 * η ^ 2 := by ring
        _ = 9 * H₄ * η ^ 2 := by rw [hsqH]
    linarith
  have hc_pos : 0 < 9 * H₄ * η ^ 2 := by positivity
  have hB_le : μ.real B ≤ 1 / 9 := by
    have hm := markov_real_le μ (fun x => (d x) ^ 2) (9 * H₄ * η ^ 2)
      (hd_meas.pow_const 2) (fun x => sq_nonneg (d x)) hc_pos hd_int
    have hdiv : (∫ x, (d x) ^ 2 ∂μ) / (9 * H₄ * η ^ 2) ≤ (H₄ * η ^ 2) / (9 * H₄ * η ^ 2) :=
      div_le_div_of_nonneg_right hvar hc_pos.le
    have hsimp : (H₄ * η ^ 2) / (9 * H₄ * η ^ 2) = 1 / 9 := by
      have hne : H₄ * η ^ 2 ≠ 0 := by positivity
      field_simp [hne]
    linarith
  have hAc_le : μ.real Aᶜ ≤ μ.real B := measureReal_mono hcompl
  have hsum : μ.real A + μ.real Aᶜ = 1 := by
    rw [measureReal_compl hA_meas]
    simp [MeasureTheory.measureReal_def, measure_univ]
  linarith

private theorem coupling_markov_tightness {Ω : Type*} [MeasurableSpace Ω] (π : Measure Ω)
    [IsProbabilityMeasure π] (D P : Ω → ℝ) (L ε : ℝ)
    (hD_meas : Measurable D) (hP_meas : Measurable P)
    (hD_nn : ∀ z, 0 ≤ D z) (hP_nn : ∀ z, 0 ≤ P z)
    (hL : 0 < L) (hε : 0 < ε)
    (hD_int : Integrable D π) (hP_int : Integrable P π)
    (hD_le : ∫ z, D z ∂π ≤ 2) (hP_le : ∫ z, P z ∂π ≤ ε) :
    π.real ({z | L < D z} ∪ {z | Real.sqrt ε < P z}) ≤ 2 / L + Real.sqrt ε := by
  have h1 : π.real {z | L < D z} ≤ 2 / L := by
    have hsub : {z | L < D z} ⊆ {z | L ≤ D z} := fun z (hz : L < D z) => le_of_lt hz
    have hm := markov_real_le π D L hD_meas hD_nn hL hD_int
    exact (measureReal_mono hsub).trans (hm.trans (div_le_div_of_nonneg_right hD_le hL.le))
  have h2 : π.real {z | Real.sqrt ε < P z} ≤ Real.sqrt ε := by
    have hsub : {z | Real.sqrt ε < P z} ⊆ {z | Real.sqrt ε ≤ P z} :=
      fun z (hz : Real.sqrt ε < P z) => le_of_lt hz
    have hsq_pos : 0 < Real.sqrt ε := Real.sqrt_pos.mpr hε
    have hm := markov_real_le π P (Real.sqrt ε) hP_meas hP_nn hsq_pos hP_int
    have hdiv : (∫ z, P z ∂π) / Real.sqrt ε ≤ ε / Real.sqrt ε :=
      div_le_div_of_nonneg_right hP_le hsq_pos.le
    have hsimp : ε / Real.sqrt ε = Real.sqrt ε := by
      rw [div_eq_iff hsq_pos.ne', Real.mul_self_sqrt hε.le]
    exact (measureReal_mono hsub).trans (hm.trans (hdiv.trans_eq hsimp))
  exact (measureReal_union_le _ _).trans (add_le_add h1 h2)

/-- Section 2.1, Theorem 2.1 (Steps 2–5, Eq. (2.6)) & Appendix B, Lemma B.4: Seven numerical
inequalities of the non-circular quantifier chain, MeasureTheory Chebyshev `8/9`-mass
concentration bound, and coupling-Markov tightness bound `2/L + √ε`. -/
theorem thm_2_1_quantifier_chain_and_chebyshev_tightness :
    (∀ α A H₄ C_star τ₀ A' η : ℝ,
      0 < α → α < 1 / 16 → 0 ≤ A → 0 < H₄ → 0 ≤ C_star → 0 < τ₀ → 1 ≤ A' → 0 < η →
      let ρ₀ : ℝ := (α / 32) * Real.exp (-A)
      let τ : ℝ := η ^ 2
      η < α ^ ((3 : ℝ) / 2) / 16 →
      η < α / (32 * (C_star + 4 * Real.sqrt H₄ + Real.sqrt 8)) →
      η < ρ₀ * Real.sqrt τ₀ / 4 →
      η < ρ₀ / (16 * A') →
        1 + 2 * Real.sqrt (H₄ * τ) ≤ 2 ∧
        τ < (1 / 2) * α * (α / 8) ^ 2 ∧
        (C_star + 2 * Real.sqrt H₄) * η + α / 32 ≤ α / 16 ∧
        α / 2 < 3 * α / 4 - α / 8 ∧
        α / 4 ≤ α / 2 - (4 * Real.sqrt H₄ + Real.sqrt 8) * η ∧
        2 * τ < τ₀ * ρ₀ ^ 2 / 8 ∧
        A' * η < ρ₀ / 16) ∧
    (∀ {Ω : Type*} [MeasurableSpace Ω] (μ : MeasureTheory.Measure Ω)
      [MeasureTheory.IsProbabilityMeasure μ] (d : Ω → ℝ) (H₄ η : ℝ),
      Measurable d → (∀ x, 0 ≤ d x) → 0 < H₄ → 0 < η →
      MeasureTheory.Integrable (fun x => (d x) ^ 2) μ →
      ∫ x, (d x) ^ 2 ∂μ ≤ H₄ * η ^ 2 →
      (8 : ℝ) / 9 ≤ μ.real {x | d x < 3 * Real.sqrt H₄ * η}) ∧
    (∀ {Ω : Type*} [MeasurableSpace Ω] (π : MeasureTheory.Measure Ω)
      [MeasureTheory.IsProbabilityMeasure π] (D P : Ω → ℝ) (L ε : ℝ),
      Measurable D → Measurable P → (∀ z, 0 ≤ D z) → (∀ z, 0 ≤ P z) →
      0 < L → 0 < ε →
      MeasureTheory.Integrable D π → MeasureTheory.Integrable P π →
      ∫ z, D z ∂π ≤ 2 → ∫ z, P z ∂π ≤ ε →
      π.real ({z | L < D z} ∪ {z | Real.sqrt ε < P z}) ≤ 2 / L + Real.sqrt ε) := by
  refine ⟨?_, fun μ _ d H₄ η hm hnn hH hη hint hvar =>
    chebyshev_eight_ninths μ d H₄ η hm hnn hH hη hint hvar,
    fun π _ D P L ε hDm hPm hDn hPn hL hε hDi hPi hDl hPl =>
    coupling_markov_tightness π D P L ε hDm hPm hDn hPn hL hε hDi hPi hDl hPl⟩
  intro α A H₄ C_star τ₀ A' η hα hα16 hA hH hC hτ₀ hA' hη
  dsimp only
  intro hη1 hη2 hη3 hη4
  have hsqrtH_pos : 0 < Real.sqrt H₄ := Real.sqrt_pos.mpr hH
  have hsqrt8_pos : 0 < Real.sqrt 8 := Real.sqrt_pos.mpr (by norm_num)
  have hden_pos : 0 < C_star + 4 * Real.sqrt H₄ + Real.sqrt 8 := by positivity
  have hη2_mul : (C_star + 4 * Real.sqrt H₄ + Real.sqrt 8) * η < α / 32 := by
    have hmul := (lt_div_iff₀ (by positivity : 0 < 32 * (C_star + 4 * Real.sqrt H₄ + Real.sqrt 8))).mp hη2
    linarith
  have h1 : 1 + 2 * Real.sqrt (H₄ * η ^ 2) ≤ 2 := by
    have hsq : Real.sqrt (H₄ * η ^ 2) = Real.sqrt H₄ * η := by
      rw [Real.sqrt_mul hH.le, Real.sqrt_sq hη.le]
    rw [hsq]
    nlinarith
  have h2 : η ^ 2 < (1 / 2) * α * (α / 8) ^ 2 := by
    have hsq_lt : η ^ 2 < (α ^ ((3 : ℝ) / 2) / 16) ^ 2 :=
      pow_lt_pow_left₀ hη1 hη.le (by norm_num)
    have hrpow : (α ^ ((3 : ℝ) / 2)) ^ 2 = α ^ 3 := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hα.le]
      norm_num
    have hdiv : (α ^ ((3 : ℝ) / 2) / 16) ^ 2 = α ^ 3 / 256 := by
      rw [div_pow, hrpow]
      norm_num
    rw [hdiv] at hsq_lt
    have hα3 : 0 < α ^ 3 := pow_pos hα 3
    linarith
  have h3 : (C_star + 2 * Real.sqrt H₄) * η + α / 32 ≤ α / 16 := by
    nlinarith
  have h4 : α / 2 < 3 * α / 4 - α / 8 := by linarith
  have h5 : α / 4 ≤ α / 2 - (4 * Real.sqrt H₄ + Real.sqrt 8) * η := by
    nlinarith
  have h6 : 2 * η ^ 2 < τ₀ * ((α / 32) * Real.exp (-A)) ^ 2 / 8 := by
    have hsq_lt : η ^ 2 < ((α / 32) * Real.exp (-A) * Real.sqrt τ₀ / 4) ^ 2 :=
      pow_lt_pow_left₀ hη3 hη.le (by norm_num)
    have hsqτ : Real.sqrt τ₀ ^ 2 = τ₀ := Real.sq_sqrt hτ₀.le
    have hrhs : ((α / 32) * Real.exp (-A) * Real.sqrt τ₀ / 4) ^ 2 =
        τ₀ * ((α / 32) * Real.exp (-A)) ^ 2 / 16 := by
      rw [div_pow, mul_pow, hsqτ]
      ring
    rw [hrhs] at hsq_lt
    linarith
  have h7 : A' * η < (α / 32) * Real.exp (-A) / 16 := by
    have hmul := (lt_div_iff₀ (by positivity : 0 < 16 * A')).mp hη4
    linarith
  exact ⟨h1, h2, h3, h4, h5, h6, h7⟩

end LocalRicciScalar4D
