-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import LocalRicciScalar4D.Core
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic

/-!
# Section 2.2, Theorem 2.2: Localized Simon Gronwall ODE and Chern–Gauss–Bonnet Closure

Pure-Mathlib unconditional proof of Simon's signed pointwise Young curvature bound (Eq. (2.15),
with pointwise norm bound as input), the coupled differentiable Gronwall ODE giving both the
uniform sup bound on `F(t)` and the truncated dissipation inequality retaining `-F(t)` (Eq. (2.20)
and its consequence; uniform dissipation uses `F ≥ 0`), and the exact Chern–Gauss–Bonnet coupling
constants `C₁ = 17 C_A + 128π²(|χ| + C_bdy)` and `C₂ = R_- + 16 Λ₀`.
-/

public section

namespace LocalRicciScalar4D

private theorem gronwall_coupled_ode (t₁ t C₁ C₂ : ℝ) (F F' G : ℝ → ℝ)
    (ht : t₁ ≤ t) (hC₁ : 0 ≤ C₁) (hC₂ : 0 ≤ C₂) (hF0 : 0 ≤ F t₁)
    (hderiv : ∀ s ∈ Set.Icc t₁ t, HasDerivAt F (F' s) s)
    (hF'cont : ContinuousOn F' (Set.Icc t₁ t))
    (hGcont : ContinuousOn G (Set.Icc t₁ t))
    (hGnn : ∀ s ∈ Set.Icc t₁ t, 0 ≤ G s)
    (hineq : ∀ s ∈ Set.Icc t₁ t, F' s + G s ≤ C₁ + C₂ * F s) :
    F t ≤ (F t₁ + C₁ * (t - t₁)) * Real.exp (C₂ * (t - t₁)) ∧
    ∫ s in t₁..t, G s ≤
      F t₁ - F t + C₁ * (t - t₁) +
        C₂ * (t - t₁) * (F t₁ + C₁ * (t - t₁)) * Real.exp (C₂ * (t - t₁)) := by
  let h : ℝ → ℝ := fun s => Real.exp (-C₂ * (s - t₁)) * F s - C₁ * (s - t₁)
  have hh_deriv : ∀ s ∈ Set.Icc t₁ t,
      HasDerivAt h
        (Real.exp (-C₂ * (s - t₁)) * (F' s - C₂ * F s) - C₁) s := by
    intro s hs
    have hlin : HasDerivAt (fun x => -C₂ * (x - t₁)) (-C₂) s := by
      simpa using ((hasDerivAt_id s).sub_const t₁).const_mul (-C₂)
    have hexp : HasDerivAt (fun x => Real.exp (-C₂ * (x - t₁)))
        (Real.exp (-C₂ * (s - t₁)) * (-C₂)) s := hlin.exp
    have hprod := hexp.mul (hderiv s hs)
    have hlin2 : HasDerivAt (fun x => C₁ * (x - t₁)) C₁ s := by
      simpa using ((hasDerivAt_id s).sub_const t₁).const_mul C₁
    convert hprod.sub hlin2 using 1
    ring
  let h' : ℝ → ℝ := fun s => Real.exp (-C₂ * (s - t₁)) * (F' s - C₂ * F s) - C₁
  have hF_cont : ContinuousOn F (Set.Icc t₁ t) := fun s hs =>
    (hderiv s hs).continuousAt.continuousWithinAt
  have hh'_cont : ContinuousOn h' (Set.Icc t₁ t) := by
    have hexp_cont : ContinuousOn (fun s => Real.exp (-C₂ * (s - t₁))) (Set.Icc t₁ t) :=
      (Real.continuous_exp.comp (continuous_const.mul (continuous_id.sub continuous_const))).continuousOn
    exact (hexp_cont.mul (hF'cont.sub (continuousOn_const.mul hF_cont))).sub continuousOn_const
  have hh_le : ∀ s ∈ Set.Icc t₁ t, h s ≤ h t₁ := by
    intro s hs
    have hsub : Set.Icc t₁ s ⊆ Set.Icc t₁ t := fun x hx => ⟨hx.1, hx.2.trans hs.2⟩
    have hh'_int : IntervalIntegrable h' MeasureTheory.volume t₁ s :=
      (hh'_cont.mono hsub).intervalIntegrable_of_Icc hs.1
    have hftc_h : ∫ x in t₁..s, h' x = h s - h t₁ := by
      refine intervalIntegral.integral_eq_sub_of_hasDerivAt ?_ hh'_int
      intro x hx
      rw [Set.uIcc_of_le hs.1] at hx
      exact hh_deriv x (hsub hx)
    have hint_le : ∫ x in t₁..s, h' x ≤ ∫ _x in t₁..s, (0 : ℝ) := by
      refine intervalIntegral.integral_mono_on hs.1 hh'_int intervalIntegrable_const ?_
      intro x hx
      have hx' : x ∈ Set.Icc t₁ t := hsub hx
      have h1 : F' x - C₂ * F x ≤ C₁ := by linarith [hineq x hx', hGnn x hx']
      have hexp_le1 : Real.exp (-C₂ * (x - t₁)) ≤ 1 := by
        rw [Real.exp_le_one_iff]
        nlinarith [hx'.1]
      have hexp_pos : 0 < Real.exp (-C₂ * (x - t₁)) := Real.exp_pos _
      dsimp only [h']
      nlinarith
    rw [hftc_h, intervalIntegral.integral_zero] at hint_le
    linarith
  have hF_bound : ∀ s ∈ Set.Icc t₁ t,
      F s ≤ (F t₁ + C₁ * (s - t₁)) * Real.exp (C₂ * (s - t₁)) := by
    intro s hs
    have hle : h s ≤ h t₁ := hh_le s hs
    simp only [h, sub_self, mul_zero, Real.exp_zero, one_mul, sub_zero] at hle
    have hmul := mul_le_mul_of_nonneg_right (show Real.exp (-C₂ * (s - t₁)) * F s ≤ F t₁ + C₁ * (s - t₁) by linarith)
      (Real.exp_pos (C₂ * (s - t₁))).le
    have hcancel : Real.exp (-C₂ * (s - t₁)) * F s * Real.exp (C₂ * (s - t₁)) = F s := by
      calc
        Real.exp (-C₂ * (s - t₁)) * F s * Real.exp (C₂ * (s - t₁))
            = (Real.exp (-C₂ * (s - t₁)) * Real.exp (C₂ * (s - t₁))) * F s := by ring
        _ = Real.exp (-C₂ * (s - t₁) + C₂ * (s - t₁)) * F s := by rw [← Real.exp_add]
        _ = F s := by simp
    rwa [hcancel] at hmul
  have hsup : F t ≤ (F t₁ + C₁ * (t - t₁)) * Real.exp (C₂ * (t - t₁)) :=
    hF_bound t (Set.right_mem_Icc.mpr ht)
  refine ⟨hsup, ?_⟩
  set M : ℝ := (F t₁ + C₁ * (t - t₁)) * Real.exp (C₂ * (t - t₁)) with hMdef
  have hF_le_M : ∀ s ∈ Set.Icc t₁ t, F s ≤ M := by
    intro s hs
    refine (hF_bound s hs).trans ?_
    have hlin_le : F t₁ + C₁ * (s - t₁) ≤ F t₁ + C₁ * (t - t₁) := by nlinarith [hs.2]
    have hlin_nn : 0 ≤ F t₁ + C₁ * (s - t₁) := by nlinarith [hs.1]
    have hexp_le : Real.exp (C₂ * (s - t₁)) ≤ Real.exp (C₂ * (t - t₁)) := by
      apply Real.exp_le_exp.mpr
      nlinarith [hs.2]
    exact mul_le_mul hlin_le hexp_le (Real.exp_pos _).le (by nlinarith [hs.1, ht])
  have hF'_int : IntervalIntegrable F' MeasureTheory.volume t₁ t :=
    hF'cont.intervalIntegrable_of_Icc ht
  have hG_int : IntervalIntegrable G MeasureTheory.volume t₁ t :=
    hGcont.intervalIntegrable_of_Icc ht
  have hftc : ∫ s in t₁..t, F' s = F t - F t₁ := by
    refine intervalIntegral.integral_eq_sub_of_hasDerivAt ?_ hF'_int
    intro s hs
    rw [Set.uIcc_of_le ht] at hs
    exact hderiv s hs
  have hsum_le : ∫ s in t₁..t, (F' s + G s) ≤ ∫ _s in t₁..t, (C₁ + C₂ * M) := by
    refine intervalIntegral.integral_mono_on ht (hF'_int.add hG_int) intervalIntegrable_const ?_
    intro s hs
    exact (hineq s hs).trans (by nlinarith [hF_le_M s hs])
  rw [intervalIntegral.integral_add hF'_int hG_int, hftc, intervalIntegral.integral_const,
    smul_eq_mul] at hsum_le
  rw [hMdef] at hsum_le
  linarith

/-- Section 2.2, Theorem 2.2: Pointwise signed Simon–Young curvature closure (Eq. (2.15), with
pointwise norm bound as input), differentiable coupled Gronwall ODE sup bound & truncated
dissipation inequality retaining `-F(t)` (Eq. (2.20) and its consequence; uniform dissipation uses
`F ≥ 0`), and exact Chern–Gauss–Bonnet constants `C₁ = 17 C_A + 128π²(|χ| + C_bdy)` and
`C₂ = R_- + 16 Λ₀`. -/
theorem thm_2_2_simon_gronwall_ode_and_algebraic_closure :
    (∀ R C_sc Λ₀ rm ric rmRic : ℝ,
      2 ≤ R + C_sc → R + C_sc ≤ Λ₀ → 0 ≤ rm → 0 ≤ ric → |rmRic| ≤ rm * ric ^ 2 →
      let f : ℝ := ric ^ 2 / (R + C_sc)
      4 * rmRic / (R + C_sc) ≤ f ^ 2 + 4 * rm ^ 2 ∧ ric ^ 4 ≤ Λ₀ ^ 2 * f ^ 2) ∧
    (∀ (t₁ t C₁ C₂ : ℝ) (F F' G : ℝ → ℝ),
      t₁ ≤ t → 0 ≤ C₁ → 0 ≤ C₂ → 0 ≤ F t₁ →
      (∀ s ∈ Set.Icc t₁ t, HasDerivAt F (F' s) s) →
      ContinuousOn F' (Set.Icc t₁ t) →
      ContinuousOn G (Set.Icc t₁ t) →
      (∀ s ∈ Set.Icc t₁ t, 0 ≤ G s) →
      (∀ s ∈ Set.Icc t₁ t, F' s + G s ≤ C₁ + C₂ * F s) →
      F t ≤ (F t₁ + C₁ * (t - t₁)) * Real.exp (C₂ * (t - t₁)) ∧
      ∫ s in t₁..t, G s ≤
        F t₁ - F t + C₁ * (t - t₁) +
          C₂ * (t - t₁) * (F t₁ + C₁ * (t - t₁)) * Real.exp (C₂ * (t - t₁))) ∧
    (∀ C_A C_bdy χ R_neg Λ₀ F_val intRmSq intRmSqPhi intRicSq : ℝ,
      0 ≤ C_A → 0 ≤ C_bdy → 0 ≤ R_neg → 2 ≤ Λ₀ → 0 ≤ F_val →
      intRmSqPhi ≤ intRmSq →
      intRmSq ≤ 32 * Real.pi ^ 2 * (|χ| + C_bdy) + 4 * intRicSq →
      intRicSq ≤ Λ₀ * F_val + C_A →
      C_A + 4 * intRmSqPhi + R_neg * F_val ≤
        (17 * C_A + 128 * Real.pi ^ 2 * (|χ| + C_bdy)) + (R_neg + 16 * Λ₀) * F_val) := by
  refine ⟨?_, gronwall_coupled_ode, ?_⟩
  · intro R C_sc Λ₀ rm ric rmRic h2 hΛ _ _ hrmRic
    dsimp only
    have hpos : 0 < R + C_sc := by linarith
    have hle1 : rmRic ≤ rm * ric ^ 2 := (le_abs_self rmRic).trans hrmRic
    have hdiv : 4 * rmRic / (R + C_sc) ≤ 4 * rm * (ric ^ 2 / (R + C_sc)) := by
      have hmul : 4 * rmRic ≤ 4 * rm * ric ^ 2 := by linarith
      calc
        4 * rmRic / (R + C_sc) ≤ (4 * rm * ric ^ 2) / (R + C_sc) :=
          div_le_div_of_nonneg_right hmul hpos.le
        _ = 4 * rm * (ric ^ 2 / (R + C_sc)) := by ring
    have hyoung : 4 * rm * (ric ^ 2 / (R + C_sc)) ≤ (ric ^ 2 / (R + C_sc)) ^ 2 + 4 * rm ^ 2 := by
      nlinarith [sq_nonneg (ric ^ 2 / (R + C_sc) - 2 * rm)]
    have hric4 : ric ^ 4 ≤ Λ₀ ^ 2 * (ric ^ 2 / (R + C_sc)) ^ 2 := by
      have hsq : (R + C_sc) ^ 2 ≤ Λ₀ ^ 2 := by nlinarith
      have heq : ric ^ 4 = (R + C_sc) ^ 2 * (ric ^ 2 / (R + C_sc)) ^ 2 := by
        field_simp [hpos.ne']
      rw [heq]
      exact mul_le_mul_of_nonneg_right hsq (sq_nonneg _)
    exact ⟨hdiv.trans hyoung, hric4⟩
  · intro C_A C_bdy χ R_neg Λ₀ F_val intRmSq intRmSqPhi intRicSq _ _ _ _ _ h1 h2 h3
    linarith

end LocalRicciScalar4D
