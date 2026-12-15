-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import LocalRicciScalar4D.Core

/-!
# Orthogonal Free Actions in Dimension Four

Pure-Mathlib proofs of the elementary 4D orthogonal-group facts from Section 5.1 and Appendix D
of *Local Scalar-Curvature Bounds Force Smooth Extension in Four-Dimensional Ricci Flow*:
1. Every `A ∈ O(4)` with `det A = -1` has eigenvalue `1`, hence fixes a nonzero vector in `ℝ⁴`.
2. Consequently, any subgroup `Γ ≤ O(4)` acting freely on `S³` (equivalently `ℝ⁴ \ {0}`) lies
   inside `SO(4)`.
3. For any nontrivial `Γ ≤ O(4)` acting freely on `ℝ⁴ \ {0}`, every `Γ`-invariant vector vanishes
   (`V(p̃_j) = 0` in the equivariant gauge step).
-/

public section

open scoped Matrix

namespace LocalRicciScalar4D

private lemma det_sub_one_eq_zero_of_orthogonal_det_neg_one
    (A : Matrix.orthogonalGroup (Fin 4) ℝ)
    (hdet : Matrix.det (A : Matrix (Fin 4) (Fin 4) ℝ) = -1) :
    Matrix.det ((A : Matrix (Fin 4) (Fin 4) ℝ) - 1) = 0 := by
  set M : Matrix (Fin 4) (Fin 4) ℝ := (A : Matrix (Fin 4) (Fin 4) ℝ)
  have hM : Mᵀ * M = 1 := by
    simpa [M, Matrix.star_eq_conjTranspose] using A.2.1
  have h1 : Mᵀ * (1 - M) = Mᵀ - 1 := by
    rw [mul_sub, mul_one, hM]
  have h2 : Matrix.det (M - 1) = Matrix.det (Mᵀ - 1) := by
    rw [← Matrix.det_transpose, Matrix.transpose_sub, Matrix.transpose_one]
  have h3 : Matrix.det (Mᵀ - 1) = Matrix.det Mᵀ * Matrix.det (1 - M) := by
    rw [← h1, Matrix.det_mul]
  have h4 : Matrix.det (1 - M) = Matrix.det (M - 1) := by
    have hneg : (1 : Matrix (Fin 4) (Fin 4) ℝ) - M = -(M - 1) := by abel
    rw [hneg, Matrix.det_neg, Fintype.card_fin]
    norm_num
  rw [h2, h3, Matrix.det_transpose, hdet, h4] at *
  linarith

private lemma orthogonal_det_neg_one_has_fixed_nonzero
    (A : Matrix.orthogonalGroup (Fin 4) ℝ)
    (hdet : Matrix.det (A : Matrix (Fin 4) (Fin 4) ℝ) = -1) :
    ∃ v : Fin 4 → ℝ, v ≠ 0 ∧ (A : Matrix (Fin 4) (Fin 4) ℝ).mulVec v = v := by
  have h0 : Matrix.det ((A : Matrix (Fin 4) (Fin 4) ℝ) - 1) = 0 :=
    det_sub_one_eq_zero_of_orthogonal_det_neg_one A hdet
  obtain ⟨v, hv_ne, hv_eq⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr h0
  refine ⟨v, hv_ne, ?_⟩
  rw [Matrix.sub_mulVec, Matrix.one_mulVec] at hv_eq
  exact sub_eq_zero.mp hv_eq

private lemma orthogonal_det_eq_one_or_neg_one (A : Matrix.orthogonalGroup (Fin 4) ℝ) :
    Matrix.det (A : Matrix (Fin 4) (Fin 4) ℝ) = 1 ∨
      Matrix.det (A : Matrix (Fin 4) (Fin 4) ℝ) = -1 := by
  set M : Matrix (Fin 4) (Fin 4) ℝ := (A : Matrix (Fin 4) (Fin 4) ℝ)
  have hM : Mᵀ * M = 1 := by
    simpa [M, Matrix.star_eq_conjTranspose] using A.2.1
  have hsq : (Matrix.det M) ^ 2 = 1 := by
    calc
      (Matrix.det M) ^ 2 = Matrix.det Mᵀ * Matrix.det M := by rw [Matrix.det_transpose, sq]
      _ = Matrix.det (Mᵀ * M) := (Matrix.det_mul Mᵀ M).symm
      _ = Matrix.det (1 : Matrix (Fin 4) (Fin 4) ℝ) := by rw [hM]
      _ = 1 := Matrix.det_one
  exact sq_eq_one_iff.mp hsq

/-- Section 5.1 & Appendix D: Every element of `O(4) \ SO(4)` fixes a nonzero vector in `ℝ⁴`,
every subgroup of `O(4)` acting freely on `S³` lies inside `SO(4)`, and every invariant vector for
a nontrivial subgroup acting freely on `S³` vanishes (`V(p̃_j) = 0`). -/
theorem lem_5_1_o4_free_action_in_so4_and_equivariant_vanishing :
    (∀ A : Matrix.orthogonalGroup (Fin 4) ℝ,
      Matrix.det (A : Matrix (Fin 4) (Fin 4) ℝ) = -1 →
      ∃ v : Fin 4 → ℝ, v ≠ 0 ∧ (A : Matrix (Fin 4) (Fin 4) ℝ).mulVec v = v) ∧
    (∀ Γ : Subgroup (Matrix.orthogonalGroup (Fin 4) ℝ),
      ActsFreelyOnNonzero4 Γ →
      ∀ γ ∈ Γ, Matrix.det (γ : Matrix (Fin 4) (Fin 4) ℝ) = 1) ∧
    (∀ Γ : Subgroup (Matrix.orthogonalGroup (Fin 4) ℝ),
      (∃ γ ∈ Γ, γ ≠ 1) → ActsFreelyOnNonzero4 Γ →
      ∀ w : Fin 4 → ℝ,
        (∀ γ ∈ Γ, (γ : Matrix (Fin 4) (Fin 4) ℝ).mulVec w = w) → w = 0) := by
  refine ⟨orthogonal_det_neg_one_has_fixed_nonzero, ?_, ?_⟩
  · intro Γ hfree γ hγ
    rcases orthogonal_det_eq_one_or_neg_one γ with h1 | hm1
    · exact h1
    · exfalso
      have hne : γ ≠ 1 := by
        intro h
        subst h
        have : Matrix.det ((1 : Matrix.orthogonalGroup (Fin 4) ℝ) : Matrix (Fin 4) (Fin 4) ℝ) = 1 :=
          Matrix.det_one
        linarith
      obtain ⟨v, hv_ne, hv_fix⟩ := orthogonal_det_neg_one_has_fixed_nonzero γ hm1
      exact hfree γ hγ hne v hv_ne hv_fix
  · intro Γ ⟨γ, hγ, hne⟩ hfree w hw
    by_contra hw_ne
    exact hfree γ hγ hne w hw_ne (hw γ hγ)

end LocalRicciScalar4D
