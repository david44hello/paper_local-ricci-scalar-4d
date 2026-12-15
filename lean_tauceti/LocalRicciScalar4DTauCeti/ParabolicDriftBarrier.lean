-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import TauCeti.Analysis.PDE.MaximumPrinciple.Parabolic

/-!
# Parabolic Drift Minimum Principle and Comparison on Compact Euclidean Cylinders

Unconditional `TauCeti` formalization wrapping `TauCeti.Analysis.PDE.MaximumPrinciple.Parabolic`
on a fixed compact domain `K` in a finite-dimensional real inner product space `E` (including
`EuclideanSpace ℝ (Fin 4)`):

1. Lower-bound preservation (`R ≥ -R_-`) for parabolic reaction-diffusion supersolutions
   `∂ₜ R ≥ Δ R + b · ∇ R + c R²` with `c ≥ 0` (modeling the algebraic quadratic-nonnegativity
   step behind preservation of an initial scalar lower bound `-R_-` in the sentence immediately
   after Eq. (A.4) in Appendix A, on fixed compact Euclidean domains; it does not derive Chen's
   noncompact `-2/t` lower bound, and time-dependent Riemannian metric Laplacians `Δ_{g(t)}`
   remain external).
2. Comparison and uniqueness for the parabolic drift-diffusion operator `∂ₜ - Δ - b · ∇` on
   `[0, T] × K`.
-/

public section

noncomputable section

open InnerProductSpace Laplacian Set

namespace LocalRicciScalar4DTauCeti

section ParabolicDrift

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- **Fixed-domain parabolic reaction-diffusion lower bound.**
If `R : ℝ → E → ℝ` is continuous on `[0, T] × K` (`K` compact), `C²` in space and differentiable
in time on `(0, T) × interior K`, satisfies `∂ₜ R ≥ Δ R + b · ∇ R + c R²` with `c ≥ 0`, and obeys
`R ≥ -R_minus` on the parabolic boundary `({0} × K) ∪ ([0, T] × frontier K)`, then
`R t x ≥ -R_minus` on all of `[0, T] × K`. -/
theorem scalar_supersolution_lower_bound_on_compact_cylinder
    {K : Set E} {T R_minus c : ℝ} {R : ℝ → E → ℝ} {b : ℝ → E → E}
    (hK : IsCompact K) (hc : 0 ≤ c)
    (hcont : ContinuousOn (Function.uncurry R) (Icc 0 T ×ˢ K))
    (hcd : ∀ ⦃t⦄, t ∈ Ioo 0 T → ∀ ⦃x⦄, x ∈ interior K → ContDiffAt ℝ 2 (R t) x)
    (hdiff : ∀ ⦃t⦄, t ∈ Ioo 0 T → ∀ ⦃x⦄, x ∈ interior K →
      DifferentiableAt ℝ (fun s ↦ R s x) t)
    (hreact : ∀ ⦃t⦄, t ∈ Ioo 0 T → ∀ ⦃x⦄, x ∈ interior K →
      Δ (R t) x + fderiv ℝ (R t) x (b t x) + c * (R t x) ^ 2 ≤ deriv (fun s ↦ R s x) t)
    (hinit : ∀ ⦃x⦄, x ∈ K → -R_minus ≤ R 0 x)
    (hlat : ∀ ⦃t⦄, t ∈ Icc 0 T → ∀ ⦃x⦄, x ∈ frontier K → -R_minus ≤ R t x) :
    ∀ ⦃t⦄, t ∈ Icc 0 T → ∀ ⦃x⦄, x ∈ K → -R_minus ≤ R t x := by
  refine TauCeti.ge_of_laplacian_add_fderiv_le_deriv_ge_parabolicBoundary
    (b := b) hK hcont hcd hdiff ?_ hinit hlat
  intro t ht x hx
  have hsq : 0 ≤ c * (R t x) ^ 2 := mul_nonneg hc (sq_nonneg _)
  linarith [hreact ht hx]

/-- **4D Euclidean specialization (`c = 1/2`, modeling `2 |Ric|² ≥ R² / 2`).** -/
theorem scalar_supersolution_lower_bound_4d_euclidean
    {K : Set (EuclideanSpace ℝ (Fin 4))} {T R_minus : ℝ}
    {R : ℝ → EuclideanSpace ℝ (Fin 4) → ℝ}
    {b : ℝ → EuclideanSpace ℝ (Fin 4) → EuclideanSpace ℝ (Fin 4)}
    (hK : IsCompact K)
    (hcont : ContinuousOn (Function.uncurry R) (Icc 0 T ×ˢ K))
    (hcd : ∀ ⦃t⦄, t ∈ Ioo 0 T → ∀ ⦃x⦄, x ∈ interior K → ContDiffAt ℝ 2 (R t) x)
    (hdiff : ∀ ⦃t⦄, t ∈ Ioo 0 T → ∀ ⦃x⦄, x ∈ interior K →
      DifferentiableAt ℝ (fun s ↦ R s x) t)
    (hreact : ∀ ⦃t⦄, t ∈ Ioo 0 T → ∀ ⦃x⦄, x ∈ interior K →
      Δ (R t) x + fderiv ℝ (R t) x (b t x) + (1 / 2 : ℝ) * (R t x) ^ 2 ≤
        deriv (fun s ↦ R s x) t)
    (hinit : ∀ ⦃x⦄, x ∈ K → -R_minus ≤ R 0 x)
    (hlat : ∀ ⦃t⦄, t ∈ Icc 0 T → ∀ ⦃x⦄, x ∈ frontier K → -R_minus ≤ R t x) :
    ∀ ⦃t⦄, t ∈ Icc 0 T → ∀ ⦃x⦄, x ∈ K → -R_minus ≤ R t x :=
  scalar_supersolution_lower_bound_on_compact_cylinder hK (by norm_num) hcont hcd hdiff hreact
    hinit hlat

/-- **Parabolic drift-diffusion comparison principle on compact cylinders.** -/
theorem parabolic_drift_comparison_on_compact_cylinder
    {K : Set E} {T : ℝ} {u v : ℝ → E → ℝ} {b : ℝ → E → E}
    (hK : IsCompact K)
    (hucont : ContinuousOn (Function.uncurry u) (Icc 0 T ×ˢ K))
    (hvcont : ContinuousOn (Function.uncurry v) (Icc 0 T ×ˢ K))
    (hucd : ∀ ⦃t⦄, t ∈ Ioo 0 T → ∀ ⦃x⦄, x ∈ interior K → ContDiffAt ℝ 2 (u t) x)
    (hvcd : ∀ ⦃t⦄, t ∈ Ioo 0 T → ∀ ⦃x⦄, x ∈ interior K → ContDiffAt ℝ 2 (v t) x)
    (hudiff : ∀ ⦃t⦄, t ∈ Ioo 0 T → ∀ ⦃x⦄, x ∈ interior K →
      DifferentiableAt ℝ (fun s ↦ u s x) t)
    (hvdiff : ∀ ⦃t⦄, t ∈ Ioo 0 T → ∀ ⦃x⦄, x ∈ interior K →
      DifferentiableAt ℝ (fun s ↦ v s x) t)
    (hL : ∀ ⦃t⦄, t ∈ Ioo 0 T → ∀ ⦃x⦄, x ∈ interior K →
      deriv (fun s ↦ u s x) t - (Δ (u t) x + fderiv ℝ (u t) x (b t x)) ≤
        deriv (fun s ↦ v s x) t - (Δ (v t) x + fderiv ℝ (v t) x (b t x)))
    (hinit : ∀ ⦃x⦄, x ∈ K → u 0 x ≤ v 0 x)
    (hlat : ∀ ⦃t⦄, t ∈ Icc 0 T → ∀ ⦃x⦄, x ∈ frontier K → u t x ≤ v t x) :
    ∀ ⦃t⦄, t ∈ Icc 0 T → ∀ ⦃x⦄, x ∈ K → u t x ≤ v t x :=
  TauCeti.le_of_deriv_sub_laplacian_sub_fderiv_le_of_le_parabolicBoundary
    hK hucont hvcont hucd hvcd hudiff hvdiff hL hinit hlat

/-- **Parabolic drift-diffusion uniqueness on compact cylinders.** -/
theorem parabolic_drift_uniqueness_on_compact_cylinder
    {K : Set E} {T : ℝ} {u v : ℝ → E → ℝ} {b : ℝ → E → E}
    (hK : IsCompact K)
    (hucont : ContinuousOn (Function.uncurry u) (Icc 0 T ×ˢ K))
    (hvcont : ContinuousOn (Function.uncurry v) (Icc 0 T ×ˢ K))
    (hucd : ∀ ⦃t⦄, t ∈ Ioo 0 T → ∀ ⦃x⦄, x ∈ interior K → ContDiffAt ℝ 2 (u t) x)
    (hvcd : ∀ ⦃t⦄, t ∈ Ioo 0 T → ∀ ⦃x⦄, x ∈ interior K → ContDiffAt ℝ 2 (v t) x)
    (hudiff : ∀ ⦃t⦄, t ∈ Ioo 0 T → ∀ ⦃x⦄, x ∈ interior K →
      DifferentiableAt ℝ (fun s ↦ u s x) t)
    (hvdiff : ∀ ⦃t⦄, t ∈ Ioo 0 T → ∀ ⦃x⦄, x ∈ interior K →
      DifferentiableAt ℝ (fun s ↦ v s x) t)
    (hL : ∀ ⦃t⦄, t ∈ Ioo 0 T → ∀ ⦃x⦄, x ∈ interior K →
      deriv (fun s ↦ u s x) t - (Δ (u t) x + fderiv ℝ (u t) x (b t x)) =
        deriv (fun s ↦ v s x) t - (Δ (v t) x + fderiv ℝ (v t) x (b t x)))
    (hinit : ∀ ⦃x⦄, x ∈ K → u 0 x = v 0 x)
    (hlat : ∀ ⦃t⦄, t ∈ Icc 0 T → ∀ ⦃x⦄, x ∈ frontier K → u t x = v t x) :
    ∀ ⦃t⦄, t ∈ Icc 0 T → ∀ ⦃x⦄, x ∈ K → u t x = v t x := fun t ht x hx ↦
  TauCeti.eqOn_of_deriv_sub_laplacian_sub_fderiv_eq_of_eqOn_parabolicBoundary
    hK hucont hvcont hucd hvcd hudiff hvdiff hL hinit hlat (x := (t, x)) ⟨ht, hx⟩

end ParabolicDrift

end LocalRicciScalar4DTauCeti
