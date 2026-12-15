-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import LocalRicciScalar4D.Core
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Tactic

/-!
# Appendix A, Lemma A.1: IMS Quadratic Partition-of-Unity Gradient & Entropy Localization

Pure-Mathlib unconditional proof of the exact IMS gradient identity for `φ_i = η_i / √S`,
pointwise `|∇(φ_i u)|²` splitting, Shannon/Gibbs `-log |s|` entropy lower bound, and the global
discrete Perelman `W`-functional lower bound derived from the supplied discrete `W`-localization
inequality (`lem_A1_ims_gradient_and_entropy_localization`).
-/

public section

namespace LocalRicciScalar4D

private theorem ims_quad_partition_identities {ι : Type*} {d : ℕ}
    (s : Finset ι) (η : ι → ℝ) (g : ι → EuclideanSpace ℝ (Fin d))
    (hS : 0 < ∑ j ∈ s, (η j) ^ 2) :
    let S : ℝ := ∑ j ∈ s, (η j) ^ 2
    (∑ i ∈ s, (quadPartitionWeight S (η i)) ^ 2 = 1) ∧
    (∑ i ∈ s, quadPartitionWeight S (η i) • quadPartitionGrad s η g i = 0) ∧
    (∑ i ∈ s, ‖quadPartitionGrad s η g i‖ ^ 2 =
      (1 / S) * (∑ i ∈ s, ‖g i‖ ^ 2) - (1 / S ^ 2) * ‖∑ j ∈ s, η j • g j‖ ^ 2) ∧
    (∑ i ∈ s, ‖quadPartitionGrad s η g i‖ ^ 2 ≤ (1 / S) * ∑ i ∈ s, ‖g i‖ ^ 2) := by
  set S : ℝ := ∑ j ∈ s, (η j) ^ 2 with hSdef
  set V : EuclideanSpace ℝ (Fin d) := ∑ j ∈ s, η j • g j with hVdef
  have hS_ne : S ≠ 0 := hS.ne'
  have hsq : Real.sqrt S ^ 2 = S := Real.sq_sqrt hS.le
  have hsqrt_pos : 0 < Real.sqrt S := Real.sqrt_pos.mpr hS
  have hsqrt_ne : Real.sqrt S ≠ 0 := hsqrt_pos.ne'
  have h1 : ∑ i ∈ s, (quadPartitionWeight S (η i)) ^ 2 = 1 := by
    simp only [quadPartitionWeight, div_pow, hsq, ← Finset.sum_div]
    exact div_self hS_ne
  have h2 : ∑ i ∈ s, quadPartitionWeight S (η i) • quadPartitionGrad s η g i = 0 := by
    have hterm : ∀ i ∈ s, quadPartitionWeight S (η i) • quadPartitionGrad s η g i =
        (1 / S) • (η i • g i) - ((η i) ^ 2 / S ^ 2) • V := by
      intro i _
      simp only [quadPartitionWeight, quadPartitionGrad, ← hSdef, ← hVdef, smul_sub, smul_smul]
      congr 1
      · congr 1
        field_simp [hsqrt_ne, hS_ne]
        rw [hsq]
      · congr 1
        field_simp [hsqrt_ne, hS_ne]
        rw [hsq]
    rw [Finset.sum_congr rfl hterm, Finset.sum_sub_distrib, ← Finset.smul_sum, ← Finset.sum_smul,
      ← hVdef, ← Finset.sum_div, ← hSdef]
    have hcoeff : S / S ^ 2 = 1 / S := by field_simp [hS_ne]
    rw [hcoeff, sub_self]
  have h3 : ∑ i ∈ s, ‖quadPartitionGrad s η g i‖ ^ 2 =
      (1 / S) * (∑ i ∈ s, ‖g i‖ ^ 2) - (1 / S ^ 2) * ‖V‖ ^ 2 := by
    have hexp : ∀ i ∈ s, ‖quadPartitionGrad s η g i‖ ^ 2 =
        (1 / S) * ‖g i‖ ^ 2 - (2 / S ^ 2) * @inner ℝ _ _ (η i • g i) V +
          ((η i) ^ 2 / S ^ 3) * ‖V‖ ^ 2 := by
      intro i _
      simp only [quadPartitionGrad, ← hSdef, ← hVdef]
      rw [norm_sub_sq_real, norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs,
        mul_pow, mul_pow, sq_abs, sq_abs, inner_smul_left, inner_smul_right, inner_smul_left]
      simp only [conj_trivial]
      have hA : (1 / Real.sqrt S) ^ 2 = 1 / S := by
        rw [div_pow, one_pow, hsq]
      have hB : (η i / (S * Real.sqrt S)) ^ 2 = (η i) ^ 2 / S ^ 3 := by
        rw [div_pow, mul_pow, hsq]
        ring
      have hC : 1 / Real.sqrt S * (η i / (S * Real.sqrt S)) = (1 / S ^ 2) * η i := by
        field_simp [hsqrt_ne, hS_ne]
        rw [hsq]
        ring
      rw [hA, hB]
      have hmid : 2 * (1 / Real.sqrt S * (η i / (S * Real.sqrt S) * @inner ℝ _ _ (g i) V)) =
          (2 / S ^ 2) * (η i * @inner ℝ _ _ (g i) V) := by
        calc
          2 * (1 / Real.sqrt S * (η i / (S * Real.sqrt S) * @inner ℝ _ _ (g i) V))
              = 2 * ((1 / Real.sqrt S * (η i / (S * Real.sqrt S))) * @inner ℝ _ _ (g i) V) := by ring
          _ = 2 * (((1 / S ^ 2) * η i) * @inner ℝ _ _ (g i) V) := by rw [hC]
          _ = (2 / S ^ 2) * (η i * @inner ℝ _ _ (g i) V) := by ring
      rw [hmid]
    rw [Finset.sum_congr rfl hexp, Finset.sum_add_distrib, Finset.sum_sub_distrib,
      ← Finset.mul_sum, ← Finset.mul_sum, ← Finset.sum_mul, ← sum_inner, ← hVdef,
      real_inner_self_eq_norm_sq, ← Finset.sum_div, ← hSdef]
    have hS3 : S / S ^ 3 = 1 / S ^ 2 := by field_simp [hS_ne]
    rw [hS3]
    ring
  have h4 : ∑ i ∈ s, ‖quadPartitionGrad s η g i‖ ^ 2 ≤ (1 / S) * ∑ i ∈ s, ‖g i‖ ^ 2 := by
    rw [h3]
    have hnn : 0 ≤ (1 / S ^ 2) * ‖V‖ ^ 2 := by positivity
    linarith
  exact ⟨h1, h2, h3, h4⟩

private theorem ims_pointwise_splitting {ι : Type*} {d : ℕ}
    (s : Finset ι) (φ : ι → ℝ) (dφ : ι → EuclideanSpace ℝ (Fin d))
    (u : ℝ) (gu : EuclideanSpace ℝ (Fin d))
    (hsum1 : ∑ i ∈ s, (φ i) ^ 2 = 1)
    (hsum0 : ∑ i ∈ s, φ i • dφ i = 0) :
    ∑ i ∈ s, ‖φ i • gu + u • dφ i‖ ^ 2 = ‖gu‖ ^ 2 + u ^ 2 * ∑ i ∈ s, ‖dφ i‖ ^ 2 := by
  have hexp : ∀ i ∈ s, ‖φ i • gu + u • dφ i‖ ^ 2 =
      (φ i) ^ 2 * ‖gu‖ ^ 2 + 2 * u * @inner ℝ _ _ (φ i • dφ i) gu + u ^ 2 * ‖dφ i‖ ^ 2 := by
    intro i _
    rw [norm_add_sq_real, norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs,
      mul_pow, mul_pow, sq_abs, sq_abs, inner_smul_left, inner_smul_right, inner_smul_left,
      real_inner_comm]
    simp only [conj_trivial]
    ring
  rw [Finset.sum_congr rfl hexp, Finset.sum_add_distrib, Finset.sum_add_distrib,
    ← Finset.sum_mul, ← Finset.mul_sum, ← Finset.mul_sum, ← sum_inner,
    hsum1, hsum0, inner_zero_left]
  ring

private theorem shannon_gibbs_bounds {ι : Type*} (s : Finset ι) (p : ι → ℝ)
    (hs : s.Nonempty) (hp : ∀ i ∈ s, 0 ≤ p i) (hsum : ∑ i ∈ s, p i = 1) :
    -(Real.log (s.card : ℝ)) ≤ ∑ i ∈ s, p i * Real.log (p i) ∧
    0 ≤ -(∑ i ∈ s, p i * Real.log (p i)) := by
  have hcard_pos : (0 : ℝ) < (s.card : ℝ) := Nat.cast_pos.mpr hs.card_pos
  have hcard_ne : (s.card : ℝ) ≠ 0 := hcard_pos.ne'
  have hlow : -(Real.log (s.card : ℝ)) ≤ ∑ i ∈ s, p i * Real.log (p i) := by
    have hpt : ∀ i ∈ s, p i - 1 / (s.card : ℝ) ≤ p i * Real.log (p i * (s.card : ℝ)) := by
      intro i hi
      rcases eq_or_lt_of_le (hp i hi) with hp0 | hppos
      · rw [← hp0, zero_mul, zero_sub]
        exact neg_nonpos.mpr (by positivity)
      · have hprod_pos : 0 < p i * (s.card : ℝ) := mul_pos hppos hcard_pos
        have hlog := Real.log_le_sub_one_of_pos (inv_pos.mpr hprod_pos)
        rw [Real.log_inv] at hlog
        have hmul := mul_le_mul_of_nonneg_left hlog hppos.le
        have hinv : p i * (p i * (s.card : ℝ))⁻¹ = 1 / (s.card : ℝ) := by
          field_simp [hppos.ne', hcard_ne]
        linarith
    have hsum_le := Finset.sum_le_sum hpt
    rw [Finset.sum_sub_distrib, hsum, Finset.sum_const, nsmul_eq_mul,
      mul_one_div_cancel hcard_ne, sub_self] at hsum_le
    have hsplit : ∑ i ∈ s, p i * Real.log (p i * (s.card : ℝ)) =
        (∑ i ∈ s, p i * Real.log (p i)) + Real.log (s.card : ℝ) := by
      have hterm : ∀ i ∈ s, p i * Real.log (p i * (s.card : ℝ)) =
          p i * Real.log (p i) + p i * Real.log (s.card : ℝ) := by
        intro i hi
        rcases eq_or_lt_of_le (hp i hi) with hp0 | hppos
        · simp [← hp0]
        · rw [Real.log_mul hppos.ne' hcard_ne, mul_add]
      rw [Finset.sum_congr rfl hterm, Finset.sum_add_distrib, ← Finset.sum_mul, hsum, one_mul]
    linarith
  have hnonneg : 0 ≤ -(∑ i ∈ s, p i * Real.log (p i)) := by
    have hle0 : ∑ i ∈ s, p i * Real.log (p i) ≤ 0 := by
      refine Finset.sum_nonpos fun i hi => ?_
      have hpi_le1 : p i ≤ 1 := by
        rw [← hsum]
        exact Finset.single_le_sum (fun j hj => hp j hj) hi
      rcases eq_or_lt_of_le (hp i hi) with hp0 | hppos
      · simp [← hp0]
      · exact mul_nonpos_of_nonneg_of_nonpos hppos.le (Real.log_nonpos hppos.le hpi_le1)
    linarith
  exact ⟨hlow, hnonneg⟩

/-- Appendix A, Lemma A.1: Exact IMS quadratic partition-of-unity gradient identity, pointwise
product-gradient splitting, Shannon/Gibbs `-log N` lower bound, and global discrete Perelman
`W`-functional lower bound derived from the supplied discrete `W`-localization inequality. -/
theorem lem_A1_ims_gradient_and_entropy_localization :
    (∀ {ι : Type*} {d : ℕ} (s : Finset ι) (η : ι → ℝ) (g : ι → EuclideanSpace ℝ (Fin d)),
      let S : ℝ := ∑ j ∈ s, (η j) ^ 2
      0 < S →
        (∑ i ∈ s, (quadPartitionWeight S (η i)) ^ 2 = 1) ∧
        (∑ i ∈ s, quadPartitionWeight S (η i) • quadPartitionGrad s η g i = 0) ∧
        (∑ i ∈ s, ‖quadPartitionGrad s η g i‖ ^ 2 =
          (1 / S) * (∑ i ∈ s, ‖g i‖ ^ 2) - (1 / S ^ 2) * ‖∑ j ∈ s, η j • g j‖ ^ 2) ∧
        (∑ i ∈ s, ‖quadPartitionGrad s η g i‖ ^ 2 ≤ (1 / S) * ∑ i ∈ s, ‖g i‖ ^ 2)) ∧
    (∀ {ι : Type*} {d : ℕ} (s : Finset ι) (φ : ι → ℝ) (dφ : ι → EuclideanSpace ℝ (Fin d))
      (u : ℝ) (gu : EuclideanSpace ℝ (Fin d)),
      ∑ i ∈ s, (φ i) ^ 2 = 1 →
      ∑ i ∈ s, φ i • dφ i = 0 →
      ∑ i ∈ s, ‖φ i • gu + u • dφ i‖ ^ 2 = ‖gu‖ ^ 2 + u ^ 2 * ∑ i ∈ s, ‖dφ i‖ ^ 2) ∧
    (∀ {ι : Type*} (s : Finset ι) (p : ι → ℝ),
      s.Nonempty → (∀ i ∈ s, 0 ≤ p i) → ∑ i ∈ s, p i = 1 →
        -(Real.log (s.card : ℝ)) ≤ ∑ i ∈ s, p i * Real.log (p i) ∧
        0 ≤ -(∑ i ∈ s, p i * Real.log (p i))) ∧
    (∀ {ι : Type*} (s : Finset ι) (a W_loc : ι → ℝ) (τ T C₁ A₀ N_ov W_glob : ℝ),
      0 < τ → τ ≤ 2 * T → 0 ≤ C₁ → 1 ≤ N_ov →
      (∀ i ∈ s, 0 ≤ a i) → ∑ i ∈ s, a i = 1 →
      (∀ i ∈ s, -A₀ ≤ W_loc i) →
      (∑ i ∈ s, a i * W_loc i) - 4 * τ * C₁ - Real.log N_ov ≤ W_glob →
      -A₀ - 8 * T * C₁ - Real.log N_ov ≤ W_glob) := by
  refine ⟨fun s η g hS => ims_quad_partition_identities s η g hS,
          fun s φ dφ u gu h1 h0 => ims_pointwise_splitting s φ dφ u gu h1 h0,
          fun s p hs hp hsum => shannon_gibbs_bounds s p hs hp hsum, ?_⟩
  intro ι s a W_loc τ T C₁ A₀ N_ov W_glob _ hτT hC₁ _ ha ha1 hW hglob
  have hsumW : -A₀ ≤ ∑ i ∈ s, a i * W_loc i := by
    have h1 : ∑ i ∈ s, a i * (-A₀) ≤ ∑ i ∈ s, a i * W_loc i :=
      Finset.sum_le_sum fun i hi => mul_le_mul_of_nonneg_left (hW i hi) (ha i hi)
    rw [← Finset.sum_mul, ha1, one_mul] at h1
    exact h1
  nlinarith

end LocalRicciScalar4D
