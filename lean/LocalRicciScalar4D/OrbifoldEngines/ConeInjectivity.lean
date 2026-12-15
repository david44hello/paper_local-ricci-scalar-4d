-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import LocalRicciScalar4D.Core
import Mathlib.Analysis.Matrix.Spectrum
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.GroupTheory.OrderOfElement

/-!
# Flat Orbifold Cone Injectivity Radius Bound (`SO(4)`)

Pure-Mathlib proof for Section 2.1, Eq. (2.5) of
*Local Scalar-Curvature Bounds Force Smooth Extension in Four-Dimensional Ricci Flow*:
1. Concavity lower bound `2 / k ≤ sin (π / k)` for `k ≥ 2`.
2. Spectral injectivity lower bound
   `sin (π / |Γ|) * ‖w‖ ≤ (1 / 2) * ‖γ w - w‖` and `2 e^{-A} ‖w‖ ≤ (1 / 2) * ‖γ w - w‖`
   for every nontrivial element `γ` of a finite subgroup `Γ ≤ O(4)` acting freely on `S³`
   with `2 ≤ |Γ| ≤ e^A`.
-/

public section

open scoped Matrix

namespace LocalRicciScalar4D

private lemma two_div_le_sin_pi_div (k : ℕ) (hk : 2 ≤ k) :
    (2 : ℝ) / (k : ℝ) ≤ Real.sin (Real.pi / (k : ℝ)) := by
  have hk_pos : (0 : ℝ) < (k : ℝ) := by positivity
  have hk_ge2 : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
  have hpi_pos : (0 : ℝ) < Real.pi := Real.pi_pos
  have hx_nonneg : 0 ≤ Real.pi / (k : ℝ) := by positivity
  have hx_le : Real.pi / (k : ℝ) ≤ Real.pi / 2 :=
    div_le_div_of_nonneg_left hpi_pos.le (by norm_num) hk_ge2
  have hsin := Real.mul_le_sin hx_nonneg hx_le
  have hcancel : (2 : ℝ) / Real.pi * (Real.pi / (k : ℝ)) = (2 : ℝ) / (k : ℝ) := by
    field_simp [ne_of_gt hpi_pos, ne_of_gt hk_pos]
  linarith

private lemma toEuclideanLin_ofLp (M : Matrix (Fin 4) (Fin 4) ℝ)
    (u : EuclideanSpace ℝ (Fin 4)) :
    (Matrix.toEuclideanLin M u).ofLp = M.mulVec u.ofLp := rfl

private lemma orthogonal_norm_eq (Q : Matrix (Fin 4) (Fin 4) ℝ) (hQ : Qᵀ * Q = 1)
    (w : EuclideanSpace ℝ (Fin 4)) :
    ‖Matrix.toEuclideanLin Q w‖ = ‖w‖ := by
  have hsq : ‖Matrix.toEuclideanLin Q w‖ ^ 2 = ‖w‖ ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
    have hlhs :
        ∑ i : Fin 4, ‖(Matrix.toEuclideanLin Q w) i‖ ^ 2 =
          dotProduct (Q.mulVec w.ofLp) (Q.mulVec w.ofLp) := by
      simp [Real.norm_eq_abs, dotProduct, sq]
    have hrhs : ∑ i : Fin 4, ‖w i‖ ^ 2 = dotProduct w.ofLp w.ofLp := by
      simp [Real.norm_eq_abs, dotProduct, sq]
    rw [hlhs, hrhs, Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, Matrix.mulVec_mulVec, hQ,
      Matrix.one_mulVec]
  nlinarith [norm_nonneg (Matrix.toEuclideanLin Q w), norm_nonneg w]

private lemma inner_toEuclideanLin_eq_dotProduct (M : Matrix (Fin 4) (Fin 4) ℝ)
    (u v : EuclideanSpace ℝ (Fin 4)) :
    inner ℝ (Matrix.toEuclideanLin M u) v = dotProduct (M.mulVec u.ofLp) v.ofLp := by
  rw [PiLp.inner_apply]
  simp only [RCLike.inner_apply, conj_trivial, dotProduct]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [toEuclideanLin_ofLp, mul_comm]

private lemma norm_sub_sq_eq_two_sub_symm (Q : Matrix (Fin 4) (Fin 4) ℝ) (hQ : Qᵀ * Q = 1)
    (w : EuclideanSpace ℝ (Fin 4)) :
    ‖Matrix.toEuclideanLin Q w - w‖ ^ 2 =
      2 * ‖w‖ ^ 2 - inner ℝ (Matrix.toEuclideanLin (Q + Qᵀ) w) w := by
  have hnorm : ‖Matrix.toEuclideanLin Q w‖ = ‖w‖ := orthogonal_norm_eq Q hQ w
  have hsymm :
      inner ℝ (Matrix.toEuclideanLin (Q + Qᵀ) w) w =
        2 * inner ℝ (Matrix.toEuclideanLin Q w) w := by
    rw [inner_toEuclideanLin_eq_dotProduct, inner_toEuclideanLin_eq_dotProduct,
      Matrix.add_mulVec, add_dotProduct]
    have hQt : dotProduct (Qᵀ.mulVec w.ofLp) w.ofLp = dotProduct (Q.mulVec w.ofLp) w.ofLp := by
      rw [dotProduct_comm, Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose,
        Matrix.transpose_transpose]
    rw [hQt]
    ring
  rw [norm_sub_sq_real, hnorm, hsymm]
  ring

private lemma mat_pow_mulVec_of_eigenvector (U : Matrix (Fin 4) (Fin 4) ℂ)
    (u : Fin 4 → ℂ) (ζ : ℂ) (hu : U.mulVec u = ζ • u) :
    ∀ k : ℕ, (U ^ k).mulVec u = ζ ^ k • u
  | 0 => by simp
  | k + 1 => by
      rw [pow_succ', ← Matrix.mulVec_mulVec, mat_pow_mulVec_of_eigenvector U u ζ hu k,
        Matrix.mulVec_smul, hu, smul_smul, pow_succ', mul_comm]

private lemma symm_eigenvalue_upper_bound
    (Q : Matrix (Fin 4) (Fin 4) ℝ)
    (hQtQ : Qᵀ * Q = 1) (hQQt : Q * Qᵀ = 1)
    (hfree : ∀ v : Fin 4 → ℝ, v ≠ 0 → Q.mulVec v ≠ v)
    (m : ℕ) (hm : 2 ≤ m) (hpow : Q ^ m = 1)
    (μ : ℝ) (v : EuclideanSpace ℝ (Fin 4)) (hv_norm : ‖v‖ = 1)
    (heig : (Q + Qᵀ).mulVec v.ofLp = μ • v.ofLp) :
    4 * Real.sin (Real.pi / (m : ℝ)) ^ 2 ≤ 2 - μ := by
  have hv_ne : v.ofLp ≠ 0 := by
    intro h0
    have : v = 0 := by
      ext j
      exact congrFun h0 j
    rw [this, norm_zero] at hv_norm
    norm_num at hv_norm
  have hH_inner : inner ℝ (Matrix.toEuclideanLin (Q + Qᵀ) v) v = μ := by
    rw [inner_toEuclideanLin_eq_dotProduct, heig]
    have hdot : dotProduct (μ • v.ofLp) v.ofLp = μ * ‖v‖ ^ 2 := by
      rw [smul_dotProduct, EuclideanSpace.norm_sq_eq]
      congr 1
      simp [Real.norm_eq_abs, dotProduct, sq]
    rw [hdot, hv_norm]
    ring
  have hQ_inner : inner ℝ (Matrix.toEuclideanLin Q v) v = μ / 2 := by
    have hsymm :
        inner ℝ (Matrix.toEuclideanLin (Q + Qᵀ) v) v =
          2 * inner ℝ (Matrix.toEuclideanLin Q v) v := by
      rw [inner_toEuclideanLin_eq_dotProduct, inner_toEuclideanLin_eq_dotProduct,
        Matrix.add_mulVec, add_dotProduct]
      have hQt : dotProduct (Qᵀ.mulVec v.ofLp) v.ofLp = dotProduct (Q.mulVec v.ofLp) v.ofLp := by
        rw [dotProduct_comm, Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose,
          Matrix.transpose_transpose]
      rw [hQt]
      ring
    linarith
  have hμ_abs : |μ| ≤ 2 := by
    have hcs := abs_real_inner_le_norm (Matrix.toEuclideanLin Q v) v
    rw [orthogonal_norm_eq Q hQtQ v, hv_norm, hQ_inner] at hcs
    rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)] at hcs
    linarith
  have hμ_bounds : -1 ≤ μ / 2 ∧ μ / 2 ≤ 1 := by
    rw [abs_le] at hμ_abs
    constructor <;> linarith
  set θ : ℝ := Real.arccos (μ / 2)
  have hθ_nonneg : 0 ≤ θ := Real.arccos_nonneg (μ / 2)
  have hθ_le_pi : θ ≤ Real.pi := Real.arccos_le_pi (μ / 2)
  have hcos : Real.cos θ = μ / 2 := Real.cos_arccos hμ_bounds.1 hμ_bounds.2
  have hμ_eq : μ = 2 * Real.cos θ := by linarith
  have hθ_pos : 0 < θ := by
    by_contra hle
    have hθ0 : θ = 0 := le_antisymm (not_lt.mp hle) hθ_nonneg
    have hμ2 : μ = 2 := by rw [hμ_eq, hθ0, Real.cos_zero]; ring
    have hsub0 : ‖Matrix.toEuclideanLin Q v - v‖ ^ 2 = 0 := by
      rw [norm_sub_sq_eq_two_sub_symm Q hQtQ v, hv_norm, hH_inner, hμ2]
      ring
    have hsub : Matrix.toEuclideanLin Q v - v = 0 := norm_eq_zero.mp (sq_eq_zero_iff.mp hsub0)
    have hfix : Q.mulVec v.ofLp = v.ofLp := by
      have hEq : Matrix.toEuclideanLin Q v = v := sub_eq_zero.mp hsub
      ext j
      have hj := congrArg (fun x : EuclideanSpace ℝ (Fin 4) => x j) hEq
      simpa [toEuclideanLin_ofLp] using hj
    exact hfree v.ofLp hv_ne hfix
  have hquad_real : (Q * Q).mulVec v.ofLp + v.ofLp = μ • Q.mulVec v.ofLp := by
    have h1 := congrArg Q.mulVec heig
    rw [Matrix.add_mulVec, Matrix.mulVec_add, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec,
      hQQt, Matrix.one_mulVec, Matrix.mulVec_smul] at h1
    exact h1
  let U : Matrix (Fin 4) (Fin 4) ℂ := Q.map Complex.ofRealHom
  let vc : Fin 4 → ℂ := fun j => (v.ofLp j : ℂ)
  have hvc_ne : vc ≠ 0 := by
    intro h0
    apply hv_ne
    ext j
    have hj := congrFun h0 j
    exact Complex.ofReal_eq_zero.mp hj
  have hUm : U ^ m = 1 := by
    change (Q.map Complex.ofRealHom) ^ m = 1
    rw [← Matrix.map_pow, hpow]
    ext i j
    by_cases hij : i = j <;> simp [Matrix.one_apply, hij]
  have hquad_c : (U * U).mulVec vc + vc = (μ : ℂ) • U.mulVec vc := by
    ext i
    have hi := congrFun hquad_real i
    have hmul : ∀ M : Matrix (Fin 4) (Fin 4) ℝ,
        ((M.map Complex.ofRealHom).mulVec vc) i = ((M.mulVec v.ofLp i : ℝ) : ℂ) := by
      intro M
      simp [Matrix.mulVec, dotProduct, vc]
    have hUU : U * U = (Q * Q).map Complex.ofRealHom := Matrix.map_mul.symm
    rw [Pi.add_apply, Pi.smul_apply, smul_eq_mul, hUU, hmul (Q * Q), hmul Q]
    change (((Q * Q).mulVec v.ofLp i : ℝ) : ℂ) + ((v.ofLp i : ℝ) : ℂ) =
      (μ : ℂ) * ((Q.mulVec v.ofLp i : ℝ) : ℂ)
    exact_mod_cast hi
  set lam : ℂ := Complex.exp ((θ : ℂ) * Complex.I)
  set lam_bar : ℂ := Complex.exp (-((θ : ℂ) * Complex.I))
  have hlam_mul : lam * lam_bar = 1 := by
    rw [← Complex.exp_add]
    simp
  have hlam_add : lam + lam_bar = (μ : ℂ) := by
    have hdef : Complex.cos (θ : ℂ) = (lam + lam_bar) / 2 := by
      simp [lam, lam_bar, Complex.cos]
    rw [hμ_eq]
    push_cast
    rw [hdef]
    ring
  have hlam_pow_one : lam ^ m = 1 := by
    let u : Fin 4 → ℂ := U.mulVec vc - lam_bar • vc
    by_cases hu : u = 0
    · have hveig : U.mulVec vc = lam_bar • vc := sub_eq_zero.mp hu
      have hm_eq : (U ^ m).mulVec vc = lam_bar ^ m • vc :=
        mat_pow_mulVec_of_eigenvector U vc lam_bar hveig m
      rw [hUm, Matrix.one_mulVec] at hm_eq
      have hbar_pow : lam_bar ^ m = 1 := by
        obtain ⟨j, hj⟩ : ∃ j, vc j ≠ 0 := by
          by_contra hall
          push Not at hall
          exact hvc_ne (funext hall)
        have hEqj := congrFun hm_eq j
        simp only [Pi.smul_apply, smul_eq_mul] at hEqj
        exact mul_right_cancel₀ hj (by rw [one_mul]; exact hEqj.symm)
      have hprod : (lam ^ m) * (lam_bar ^ m) = 1 := by
        rw [← mul_pow, hlam_mul, one_pow]
      rw [hbar_pow, mul_one] at hprod
      exact hprod
    · have hueig : U.mulVec u = lam • u := by
        ext i
        have hqi := congrFun hquad_c i
        simp only [u, Matrix.mulVec_sub, Matrix.mulVec_smul, Pi.sub_apply, Pi.smul_apply,
          smul_eq_mul] at hqi ⊢
        have hUU_i : U.mulVec (U.mulVec vc) i = (U * U).mulVec vc i := by
          rw [Matrix.mulVec_mulVec]
        rw [hUU_i]
        have hstep : (U * U).mulVec vc i = (μ : ℂ) * U.mulVec vc i - vc i := by
          exact eq_sub_of_add_eq hqi
        rw [hstep, ← hlam_add]
        have h1 : lam * (lam_bar * vc i) = vc i := by
          rw [← mul_assoc, hlam_mul, one_mul]
        linear_combination h1
      have hm_eq : (U ^ m).mulVec u = lam ^ m • u :=
        mat_pow_mulVec_of_eigenvector U u lam hueig m
      rw [hUm, Matrix.one_mulVec] at hm_eq
      obtain ⟨j, hj⟩ : ∃ j, u j ≠ 0 := by
        by_contra hall
        push Not at hall
        exact hu (funext hall)
      have hEqj := congrFun hm_eq j
      simp only [Pi.smul_apply, smul_eq_mul] at hEqj
      exact mul_right_cancel₀ hj (by rw [one_mul]; exact hEqj.symm)
  have hexp1 : Complex.exp ((m : ℂ) * ((θ : ℂ) * Complex.I)) = 1 := by
    rw [← Complex.exp_nat_mul] at *
    exact hlam_pow_one
  obtain ⟨n, hn⟩ := Complex.exp_eq_one_iff.mp hexp1
  have hn_real : (m : ℝ) * θ = (n : ℝ) * (2 * Real.pi) := by
    have hI : ((m : ℂ) * (θ : ℂ)) * Complex.I = ((n : ℂ) * (2 * (Real.pi : ℂ))) * Complex.I := by
      linear_combination hn
    have hC : (m : ℂ) * (θ : ℂ) = (n : ℂ) * (2 * (Real.pi : ℂ)) :=
      mul_right_cancel₀ Complex.I_ne_zero hI
    exact_mod_cast hC
  have hn_pos : (0 : ℝ) < (n : ℝ) := by
    have hmθ_pos : (0 : ℝ) < (m : ℝ) * θ := by positivity
    have h2pi_pos : (0 : ℝ) < 2 * Real.pi := by positivity
    nlinarith
  have hn_int_pos : (0 : ℤ) < n := by exact_mod_cast hn_pos
  have hn_ge1 : (1 : ℝ) ≤ (n : ℝ) := by
    have : (1 : ℤ) ≤ n := hn_int_pos
    exact_mod_cast this
  have hθ_ge : Real.pi / (m : ℝ) ≤ θ / 2 := by
    have hm_pos : (0 : ℝ) < (m : ℝ) := by positivity
    have h2pi_le : 2 * Real.pi ≤ (m : ℝ) * θ := by nlinarith [Real.pi_pos]
    rw [div_le_div_iff₀ hm_pos (by norm_num : (0 : ℝ) < 2)]
    linarith
  have hsin_le : Real.sin (Real.pi / (m : ℝ)) ≤ Real.sin (θ / 2) := by
    apply Real.sin_le_sin_of_le_of_le_pi_div_two
    · have : 0 ≤ Real.pi / (m : ℝ) := by positivity
      linarith [Real.pi_pos]
    · linarith
    · exact hθ_ge
  have hsin_nonneg : 0 ≤ Real.sin (Real.pi / (m : ℝ)) := by
    apply Real.sin_nonneg_of_nonneg_of_le_pi
    · positivity
    · have hm_ge1 : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast (le_trans (by norm_num : 1 ≤ 2) hm)
      exact div_le_self Real.pi_pos.le hm_ge1
  have hsq_le : Real.sin (Real.pi / (m : ℝ)) ^ 2 ≤ Real.sin (θ / 2) ^ 2 := by
    nlinarith
  have hhalf : 2 - 2 * Real.cos θ = 4 * Real.sin (θ / 2) ^ 2 := by
    have hcos_double : Real.cos θ = 1 - 2 * Real.sin (θ / 2) ^ 2 := by
      have h := Real.cos_two_mul' (θ / 2)
      have h2 : 2 * (θ / 2) = θ := by ring
      rw [h2] at h
      have hpyth := Real.sin_sq_add_cos_sq (θ / 2)
      linarith
    linarith
  rw [hμ_eq, hhalf]
  linarith

private lemma so4_cone_injectivity_bound
    (Γ : Subgroup (Matrix.orthogonalGroup (Fin 4) ℝ)) [Finite Γ] (A : ℝ)
    (hfree : ActsFreelyOnNonzero4 Γ) (hcard : 2 ≤ Nat.card Γ)
    (hexp : (Nat.card Γ : ℝ) ≤ Real.exp A)
    (γ : Matrix.orthogonalGroup (Fin 4) ℝ) (hγ : γ ∈ Γ) (hne : γ ≠ 1)
    (w : EuclideanSpace ℝ (Fin 4)) :
    Real.sin (Real.pi / (Nat.card Γ : ℝ)) * ‖w‖ ≤
      (1 / 2 : ℝ) * ‖Matrix.toEuclideanLin (γ : Matrix (Fin 4) (Fin 4) ℝ) w - w‖ ∧
    2 * Real.exp (-A) * ‖w‖ ≤
      (1 / 2 : ℝ) * ‖Matrix.toEuclideanLin (γ : Matrix (Fin 4) (Fin 4) ℝ) w - w‖ := by
  set Q : Matrix (Fin 4) (Fin 4) ℝ := (γ : Matrix (Fin 4) (Fin 4) ℝ)
  have hQtQ : Qᵀ * Q = 1 := by simpa [Q, Matrix.star_eq_conjTranspose] using γ.2.1
  have hQQt : Q * Qᵀ = 1 := by simpa [Q, Matrix.star_eq_conjTranspose] using γ.2.2
  let g : Γ := ⟨γ, hγ⟩
  have hg_ne : g ≠ 1 := fun h => hne (congrArg Subtype.val h)
  set m : ℕ := orderOf g
  have hm_dvd : m ∣ Nat.card Γ := orderOf_dvd_natCard g
  have hm_pos : 0 < m := orderOf_pos g
  have hm_ne1 : m ≠ 1 := fun h => hg_ne (orderOf_eq_one_iff.mp h)
  have hm_ge2 : 2 ≤ m := by omega
  have hcard_pos : 0 < Nat.card Γ := by omega
  have hm_le_card : m ≤ Nat.card Γ := Nat.le_of_dvd hcard_pos hm_dvd
  have hpow : Q ^ m = 1 := by
    have hg_pow : g ^ m = 1 := pow_orderOf_eq_one g
    have hγ_pow : γ ^ m = 1 := by
      have h := congrArg Subtype.val hg_pow
      simpa [g] using h
    have hQ_pow : (γ ^ m : Matrix.orthogonalGroup (Fin 4) ℝ).1 = (1 : Matrix (Fin 4) (Fin 4) ℝ) := by
      rw [hγ_pow]
      rfl
    simpa [Q] using hQ_pow
  let H : Matrix (Fin 4) (Fin 4) ℝ := Q + Qᵀ
  have hH : H.IsHermitian := by
    rw [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial]
    simp [H, Matrix.transpose_add, add_comm]
  let b := hH.eigenvectorBasis
  let μ := hH.eigenvalues
  have hsin_card_le_m : Real.sin (Real.pi / (Nat.card Γ : ℝ)) ≤ Real.sin (Real.pi / (m : ℝ)) := by
    apply Real.sin_le_sin_of_le_of_le_pi_div_two
    · have : 0 ≤ Real.pi / (Nat.card Γ : ℝ) := by positivity
      linarith [Real.pi_pos]
    · have hm2 : (2 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm_ge2
      exact div_le_div_of_nonneg_left Real.pi_pos.le (by norm_num) hm2
    · have hm_pos_r : (0 : ℝ) < (m : ℝ) := by positivity
      have hle_r : (m : ℝ) ≤ (Nat.card Γ : ℝ) := by exact_mod_cast hm_le_card
      exact div_le_div_of_nonneg_left Real.pi_pos.le hm_pos_r hle_r
  have hsin_card_nonneg : 0 ≤ Real.sin (Real.pi / (Nat.card Γ : ℝ)) := by
    apply Real.sin_nonneg_of_nonneg_of_le_pi
    · positivity
    · have h1 : (1 : ℝ) ≤ (Nat.card Γ : ℝ) := by exact_mod_cast (le_trans (by norm_num : 1 ≤ 2) hcard)
      exact div_le_self Real.pi_pos.le h1
  have hμ_bound : ∀ i : Fin 4, 4 * Real.sin (Real.pi / (Nat.card Γ : ℝ)) ^ 2 ≤ 2 - μ i := by
    intro i
    have hv_norm : ‖b i‖ = 1 := b.orthonormal.1 i
    have heig : H.mulVec (b i).ofLp = (μ i) • (b i).ofLp := hH.mulVec_eigenvectorBasis i
    have h1 := symm_eigenvalue_upper_bound Q hQtQ hQQt (hfree γ hγ hne) m hm_ge2 hpow
      (μ i) (b i) hv_norm heig
    have h2 : Real.sin (Real.pi / (Nat.card Γ : ℝ)) ^ 2 ≤ Real.sin (Real.pi / (m : ℝ)) ^ 2 := by
      nlinarith
    linarith
  have hw_expand : w = ∑ i : Fin 4, inner ℝ (b i) w • b i := (b.sum_repr' w).symm
  have hHw_expand :
      Matrix.toEuclideanLin H w = ∑ i : Fin 4, (μ i * inner ℝ (b i) w) • b i := by
    conv_lhs => rw [hw_expand]
    rw [map_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [map_smul]
    have hbi : Matrix.toEuclideanLin H (b i) = (μ i) • b i := by
      ext j
      have hj := congrFun (hH.mulVec_eigenvectorBasis i) j
      simpa [toEuclideanLin_ofLp] using hj
    rw [hbi, smul_smul, mul_comm]
  have hinner_Hw : inner ℝ (Matrix.toEuclideanLin H w) w = ∑ i : Fin 4, μ i * (inner ℝ (b i) w) ^ 2 := by
    rw [hHw_expand, sum_inner]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [real_inner_smul_left]
    ring
  have hnorm_w_sq : ‖w‖ ^ 2 = ∑ i : Fin 4, (inner ℝ (b i) w) ^ 2 := by
    have h := b.sum_sq_norm_inner_right w
    simpa [Real.norm_eq_abs, sq_abs] using h.symm
  have hdiff_sq :
      4 * Real.sin (Real.pi / (Nat.card Γ : ℝ)) ^ 2 * ‖w‖ ^ 2 ≤
        ‖Matrix.toEuclideanLin Q w - w‖ ^ 2 := by
    rw [norm_sub_sq_eq_two_sub_symm Q hQtQ w, hinner_Hw, hnorm_w_sq, Finset.mul_sum,
      Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_le_sum fun i _ => ?_
    have hi := hμ_bound i
    have hsq : 0 ≤ (inner ℝ (b i) w) ^ 2 := sq_nonneg _
    nlinarith
  have hfirst :
      Real.sin (Real.pi / (Nat.card Γ : ℝ)) * ‖w‖ ≤
        (1 / 2 : ℝ) * ‖Matrix.toEuclideanLin Q w - w‖ := by
    have hA : 0 ≤ Real.sin (Real.pi / (Nat.card Γ : ℝ)) * ‖w‖ :=
      mul_nonneg hsin_card_nonneg (norm_nonneg w)
    have hB : 0 ≤ (1 / 2 : ℝ) * ‖Matrix.toEuclideanLin Q w - w‖ := by positivity
    nlinarith
  refine ⟨hfirst, ?_⟩
  have h2_div : (2 : ℝ) * Real.exp (-A) ≤ Real.sin (Real.pi / (Nat.card Γ : ℝ)) := by
    have hcard_pos_r : (0 : ℝ) < (Nat.card Γ : ℝ) := by positivity
    have h1 : (2 : ℝ) / Real.exp A ≤ (2 : ℝ) / (Nat.card Γ : ℝ) :=
      div_le_div_of_nonneg_left (by norm_num) hcard_pos_r hexp
    have h2 : (2 : ℝ) / (Nat.card Γ : ℝ) ≤ Real.sin (Real.pi / (Nat.card Γ : ℝ)) :=
      two_div_le_sin_pi_div (Nat.card Γ) hcard
    have h3 : (2 : ℝ) * Real.exp (-A) = (2 : ℝ) / Real.exp A := by
      rw [Real.exp_neg, div_eq_mul_inv]
    linarith
  exact le_trans (mul_le_mul_of_nonneg_right h2_div (norm_nonneg w)) hfirst

/-- Section 2.1, Eq. (2.5): Concavity lower bound `2 / k ≤ sin (π / k)` for `k ≥ 2`, and spectral
injectivity-radius lower bound `(1/2) ‖γ w - w‖ ≥ sin(π / |Γ|) ‖w‖ ≥ 2 e^{-A} ‖w‖` for every
nonidentity element `γ ∈ Γ` of a finite subgroup `Γ ≤ O(4)` (`|Γ| ≥ 2`) acting freely on `S³`
with `|Γ| ≤ e^A`. -/
theorem thm_2_1_so4_orbifold_cone_injectivity_bound :
    (∀ k : ℕ, 2 ≤ k → (2 : ℝ) / (k : ℝ) ≤ Real.sin (Real.pi / (k : ℝ))) ∧
    (∀ (Γ : Subgroup (Matrix.orthogonalGroup (Fin 4) ℝ)) [Finite Γ] (A : ℝ),
      ActsFreelyOnNonzero4 Γ → 2 ≤ Nat.card Γ → (Nat.card Γ : ℝ) ≤ Real.exp A →
      ∀ γ ∈ Γ, γ ≠ 1 → ∀ w : EuclideanSpace ℝ (Fin 4),
        Real.sin (Real.pi / (Nat.card Γ : ℝ)) * ‖w‖ ≤
          (1 / 2 : ℝ) * ‖Matrix.toEuclideanLin (γ : Matrix (Fin 4) (Fin 4) ℝ) w - w‖ ∧
        2 * Real.exp (-A) * ‖w‖ ≤
          (1 / 2 : ℝ) * ‖Matrix.toEuclideanLin (γ : Matrix (Fin 4) (Fin 4) ℝ) w - w‖) :=
  ⟨two_div_le_sin_pi_div, fun Γ _ A hfree hcard hexp γ hγ hne w =>
    so4_cone_injectivity_bound Γ A hfree hcard hexp γ hγ hne w⟩

end LocalRicciScalar4D
