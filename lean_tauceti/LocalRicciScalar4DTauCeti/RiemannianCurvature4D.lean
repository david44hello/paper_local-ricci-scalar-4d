-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Curvature.Ricci
public import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Curvature.Scalar
public import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Curvature.Metric

/-!
# Pointwise Four-Dimensional Riemannian Curvature Norms and Contraction Bounds

Unconditional `TauCeti` companion for
*Local Scalar-Curvature Bounds Force Smooth Extension in Four-Dimensional Ricci Flow*
(Section 2.2, Theorem 2.2 Eq. (2.15); Section 3, Theorem 1.1; Section 5.1, Lemma 5.1):

On any real smooth manifold `(M, I)` with `[RiemannianBundle (TangentSpace I)]`, any smooth
covariant derivative `cov` on `TangentSpace I`, and any orthonormal basis
`b : OrthonormalBasis ι ℝ (TangentSpace I x)`:
1. Basis independence of `ricNormSq`, `rmNormSq`, `ricTracelessNormSq`, and `rmRicRicContraction`
   across any two orthonormal bases `b, b'` of `TangentSpace I x`.
2. Ricci–Riemann contraction bound `ricNormSq ≤ (n - 1) * rmNormSq` via
   `CovariantDerivative.curvatureTensor_self`, specializing in 4D to `|Ric|² ≤ 3 |Rm|² ≤ 4 |Rm|²`.
3. Exact traceless-Ricci orthogonal decomposition `|Ric|² = |Ric∘|² + R² / n` (in 4D,
   `|Ric|² = |Ric∘|² + R² / 4`), yielding `R² ≤ 4 |Ric|²` (`|R| ≤ 2 |Ric|`) and
   `R² ≤ 12 |Rm|²` (`|R| ≤ 4 |Rm|`).
4. Simon's pointwise curvature contraction bound `|Rm(Ric, Ric)| ≤ |Rm| * |Ric|²` and direct
   signed Simon–Young closure `Rm(Ric, Ric) ≤ ε |Rm|² + (1 / (4 ε)) |Ric|⁴` (`ε > 0`), plus Eq. (2.15).
5. Evaluation of an assumed 4D pointwise constant-curvature model (`Ric = 3 κ g`, `R = 12 κ`,
   `|Ric∘|² = 0`, `|Ric|² = 36 κ²`, `|Rm|² = 24 κ²`, `Rm(Ric, Ric) = 108 κ³`), attaining equality
   in `R² ≤ 4 |Ric|²` with nonzero contraction for `κ ≠ 0`.
-/

public section

open Bundle CovariantDerivative
open scoped ContDiff Manifold

noncomputable section

namespace LocalRicciScalar4DTauCeti

section Definitions

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [T2Space M] [IsManifold I ∞ M]
  [RiemannianBundle (TangentSpace I : M → Type _)]
  (cov : CovariantDerivative I E (TangentSpace I : M → Type _))
  [ContMDiffCovariantDerivative cov ∞]

/-- Full squared norm `|Rm|² = ∑_{i,j,k,l} ⟪b l, R(b i, b j) b k⟫²` of the curvature tensor in an
orthonormal basis `b` of `TangentSpace I x`. -/
@[expose] public noncomputable def rmNormSq {ι : Type*} [Fintype ι] (x : M)
    (b : OrthonormalBasis ι ℝ (TangentSpace I x)) : ℝ :=
  ∑ i : ι, ∑ j : ι, ∑ k : ι, ∑ l : ι,
    (inner ℝ (b l) (cov.curvatureTensor x (b i) (b j) (b k))) ^ 2

/-- Full squared norm `|Ric|² = ∑_{i,j} Ric(b i, b j)²` of the Ricci tensor in an orthonormal basis
`b` of `TangentSpace I x`. -/
@[expose] public noncomputable def ricNormSq {ι : Type*} [Fintype ι] (x : M)
    (b : OrthonormalBasis ι ℝ (TangentSpace I x)) : ℝ :=
  ∑ i : ι, ∑ j : ι, (cov.ricciTensor x (b i) (b j)) ^ 2

/-- Squared norm `|Ric∘|² = ∑_{i,j} (Ric(b i, b j) - (R / n) ⟪b i, b j⟫)²` of the traceless Ricci
tensor in an orthonormal basis `b` of `TangentSpace I x`. -/
@[expose] public noncomputable def ricTracelessNormSq {ι : Type*} [Fintype ι] (x : M)
    (b : OrthonormalBasis ι ℝ (TangentSpace I x)) : ℝ :=
  ∑ i : ι, ∑ j : ι,
    (cov.ricciTensor x (b i) (b j) -
      (cov.scalarCurvature x / (Fintype.card ι : ℝ)) * inner ℝ (b i) (b j)) ^ 2

/-- Pointwise curvature–Ricci contraction `Rm(Ric, Ric)` from Section 2.2 (Theorem 2.2, Eq. (2.15))
in the `TauCeti` curvature convention (`Ric(u, v) = ∑_i ⟪b i, R(b i, u) v⟫`):
`∑_{i,j,k,l} ⟪b l, R(b i, b j) b k⟫ * Ric(b i, b l) * Ric(b j, b k)`.
When `Ric = c g`, this evaluates to `+c² R` (`+108 κ³` on a 4D space form of curvature `κ`). -/
@[expose] public noncomputable def rmRicRicContraction {ι : Type*} [Fintype ι] (x : M)
    (b : OrthonormalBasis ι ℝ (TangentSpace I x)) : ℝ :=
  ∑ i : ι, ∑ j : ι, ∑ k : ι, ∑ l : ι,
    inner ℝ (b l) (cov.curvatureTensor x (b i) (b j) (b k)) *
      cov.ricciTensor x (b i) (b l) * cov.ricciTensor x (b j) (b k)

theorem rmNormSq_nonneg {ι : Type*} [Fintype ι] (x : M)
    (b : OrthonormalBasis ι ℝ (TangentSpace I x)) :
    0 ≤ rmNormSq cov x b := by
  unfold rmNormSq
  exact Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ =>
    Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _

theorem ricNormSq_nonneg {ι : Type*} [Fintype ι] (x : M)
    (b : OrthonormalBasis ι ℝ (TangentSpace I x)) :
    0 ≤ ricNormSq cov x b := by
  unfold ricNormSq
  exact Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _

theorem ricTracelessNormSq_nonneg {ι : Type*} [Fintype ι] (x : M)
    (b : OrthonormalBasis ι ℝ (TangentSpace I x)) :
    0 ≤ ricTracelessNormSq cov x b := by
  unfold ricTracelessNormSq
  exact Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _

end Definitions

section BasisIndependence

private lemma sum_mul_linearMap_eq_inner_riesz
    {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    {ι : Type*} [Fintype ι] (b : OrthonormalBasis ι ℝ V) (f g : V →ₗ[ℝ] ℝ) :
    ∑ i : ι, f (b i) * g (b i) =
      inner ℝ ((InnerProductSpace.toDual ℝ V).symm f.toContinuousLinearMap)
        ((InnerProductSpace.toDual ℝ V).symm g.toContinuousLinearMap) := by
  set wf : V := (InnerProductSpace.toDual ℝ V).symm f.toContinuousLinearMap
  set wg : V := (InnerProductSpace.toDual ℝ V).symm g.toContinuousLinearMap
  have hwf : ∀ v : V, f v = inner ℝ wf v := fun v => by
    rw [InnerProductSpace.toDual_symm_apply]
    rfl
  have hwg : ∀ v : V, g v = inner ℝ wg v := fun v => by
    rw [InnerProductSpace.toDual_symm_apply]
    rfl
  have hsum :
      ∑ i : ι, f (b i) * g (b i) = ∑ i : ι, inner ℝ wf (b i) * inner ℝ (b i) wg := by
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [hwf (b i), hwg (b i), real_inner_comm (b i) wg]
  rw [hsum]
  exact b.sum_inner_mul_inner wf wg

private lemma sum_mul_linearMap_eq
    {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    {ι ι' : Type*} [Fintype ι] [Fintype ι']
    (b : OrthonormalBasis ι ℝ V) (b' : OrthonormalBasis ι' ℝ V) (f g : V →ₗ[ℝ] ℝ) :
    ∑ i : ι, f (b i) * g (b i) = ∑ i' : ι', f (b' i') * g (b' i') := by
  rw [sum_mul_linearMap_eq_inner_riesz b f g, sum_mul_linearMap_eq_inner_riesz b' f g]

private lemma sum_sq_linearMap_eq
    {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    {ι ι' : Type*} [Fintype ι] [Fintype ι']
    (b : OrthonormalBasis ι ℝ V) (b' : OrthonormalBasis ι' ℝ V) (f : V →ₗ[ℝ] ℝ) :
    ∑ i : ι, (f (b i)) ^ 2 = ∑ i' : ι', (f (b' i')) ^ 2 := by
  simpa [sq] using sum_mul_linearMap_eq b b' f f

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [T2Space M] [IsManifold I ∞ M]
  [RiemannianBundle (TangentSpace I : M → Type _)]
  (cov : CovariantDerivative I E (TangentSpace I : M → Type _))
  [ContMDiffCovariantDerivative cov ∞]

/-- Basis independence of `ricNormSq` across any two orthonormal bases of `TangentSpace I x`. -/
theorem ricNormSq_eq_of_orthonormalBasis {ι ι' : Type*} [Fintype ι] [Fintype ι'] (x : M)
    (b : OrthonormalBasis ι ℝ (TangentSpace I x))
    (b' : OrthonormalBasis ι' ℝ (TangentSpace I x)) :
    ricNormSq cov x b = ricNormSq cov x b' := by
  unfold ricNormSq
  calc
    ∑ i : ι, ∑ j : ι, (cov.ricciTensor x (b i) (b j)) ^ 2
        = ∑ i : ι, ∑ j' : ι', (cov.ricciTensor x (b i) (b' j')) ^ 2 :=
          Finset.sum_congr rfl fun i _ => sum_sq_linearMap_eq b b' (cov.ricciTensor x (b i))
    _ = ∑ j' : ι', ∑ i : ι, (cov.ricciTensor x (b i) (b' j')) ^ 2 := Finset.sum_comm
    _ = ∑ j' : ι', ∑ i' : ι', (cov.ricciTensor x (b' i') (b' j')) ^ 2 :=
          Finset.sum_congr rfl fun j' _ =>
            sum_sq_linearMap_eq b b' ((cov.ricciTensor x).flip (b' j'))
    _ = ∑ i' : ι', ∑ j' : ι', (cov.ricciTensor x (b' i') (b' j')) ^ 2 := Finset.sum_comm

/-- Basis independence of `rmNormSq` across any two orthonormal bases of `TangentSpace I x`. -/
theorem rmNormSq_eq_of_orthonormalBasis {ι ι' : Type*} [Fintype ι] [Fintype ι'] (x : M)
    (b : OrthonormalBasis ι ℝ (TangentSpace I x))
    (b' : OrthonormalBasis ι' ℝ (TangentSpace I x)) :
    rmNormSq cov x b = rmNormSq cov x b' := by
  unfold rmNormSq
  let R := cov.curvatureTensor (I := I) (M := M) (F := E) (V := TangentSpace I) x
  have hstep_l : ∀ u v w : TangentSpace I x,
      ∑ l : ι, (inner ℝ (b l) (R u v w)) ^ 2 = ∑ l' : ι', (inner ℝ (b' l') (R u v w)) ^ 2 :=
    fun u v w => sum_sq_linearMap_eq b b' ((innerₗ (TangentSpace I x)).flip (R u v w))
  have hstep_k : ∀ u v w' : TangentSpace I x,
      ∑ k : ι, (inner ℝ w' (R u v (b k))) ^ 2 = ∑ k' : ι', (inner ℝ w' (R u v (b' k'))) ^ 2 :=
    fun u v w' => sum_sq_linearMap_eq b b' ((innerₗ (TangentSpace I x) w').comp (R u v))
  have hstep_j : ∀ u v' w' : TangentSpace I x,
      ∑ j : ι, (inner ℝ w' (R u (b j) v')) ^ 2 = ∑ j' : ι', (inner ℝ w' (R u (b' j') v')) ^ 2 :=
    fun u v' w' =>
      sum_sq_linearMap_eq b b' ((innerₗ (TangentSpace I x) w').comp ((R u).flip v'))
  have hstep_i : ∀ u' v' w' : TangentSpace I x,
      ∑ i : ι, (inner ℝ w' (R (b i) u' v')) ^ 2 = ∑ i' : ι', (inner ℝ w' (R (b' i') u' v')) ^ 2 :=
    fun u' v' w' =>
      sum_sq_linearMap_eq b b' ((innerₗ (TangentSpace I x) w').comp ((R.flip u').flip v'))
  calc
    ∑ i : ι, ∑ j : ι, ∑ k : ι, ∑ l : ι, (inner ℝ (b l) (R (b i) (b j) (b k))) ^ 2
        = ∑ i : ι, ∑ j : ι, ∑ k : ι, ∑ l' : ι', (inner ℝ (b' l') (R (b i) (b j) (b k))) ^ 2 :=
          Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ =>
            Finset.sum_congr rfl fun k _ => hstep_l (b i) (b j) (b k)
    _ = ∑ i : ι, ∑ j : ι, ∑ l' : ι', ∑ k : ι, (inner ℝ (b' l') (R (b i) (b j) (b k))) ^ 2 :=
          Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => Finset.sum_comm
    _ = ∑ i : ι, ∑ j : ι, ∑ l' : ι', ∑ k' : ι', (inner ℝ (b' l') (R (b i) (b j) (b' k'))) ^ 2 :=
          Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ =>
            Finset.sum_congr rfl fun l' _ => hstep_k (b i) (b j) (b' l')
    _ = ∑ i : ι, ∑ l' : ι', ∑ j : ι, ∑ k' : ι', (inner ℝ (b' l') (R (b i) (b j) (b' k'))) ^ 2 :=
          Finset.sum_congr rfl fun _ _ => Finset.sum_comm
    _ = ∑ i : ι, ∑ l' : ι', ∑ k' : ι', ∑ j : ι, (inner ℝ (b' l') (R (b i) (b j) (b' k'))) ^ 2 :=
          Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => Finset.sum_comm
    _ = ∑ i : ι, ∑ l' : ι', ∑ k' : ι', ∑ j' : ι', (inner ℝ (b' l') (R (b i) (b' j') (b' k'))) ^ 2 :=
          Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun l' _ =>
            Finset.sum_congr rfl fun k' _ => hstep_j (b i) (b' k') (b' l')
    _ = ∑ l' : ι', ∑ i : ι, ∑ k' : ι', ∑ j' : ι', (inner ℝ (b' l') (R (b i) (b' j') (b' k'))) ^ 2 :=
          Finset.sum_comm
    _ = ∑ l' : ι', ∑ k' : ι', ∑ i : ι, ∑ j' : ι', (inner ℝ (b' l') (R (b i) (b' j') (b' k'))) ^ 2 :=
          Finset.sum_congr rfl fun _ _ => Finset.sum_comm
    _ = ∑ l' : ι', ∑ k' : ι', ∑ j' : ι', ∑ i : ι, (inner ℝ (b' l') (R (b i) (b' j') (b' k'))) ^ 2 :=
          Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => Finset.sum_comm
    _ = ∑ l' : ι', ∑ k' : ι', ∑ j' : ι', ∑ i' : ι', (inner ℝ (b' l') (R (b' i') (b' j') (b' k'))) ^ 2 :=
          Finset.sum_congr rfl fun l' _ => Finset.sum_congr rfl fun k' _ =>
            Finset.sum_congr rfl fun j' _ => hstep_i (b' j') (b' k') (b' l')
    _ = ∑ l' : ι', ∑ k' : ι', ∑ i' : ι', ∑ j' : ι', (inner ℝ (b' l') (R (b' i') (b' j') (b' k'))) ^ 2 :=
          Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => Finset.sum_comm
    _ = ∑ l' : ι', ∑ i' : ι', ∑ k' : ι', ∑ j' : ι', (inner ℝ (b' l') (R (b' i') (b' j') (b' k'))) ^ 2 :=
          Finset.sum_congr rfl fun _ _ => Finset.sum_comm
    _ = ∑ i' : ι', ∑ l' : ι', ∑ k' : ι', ∑ j' : ι', (inner ℝ (b' l') (R (b' i') (b' j') (b' k'))) ^ 2 :=
          Finset.sum_comm
    _ = ∑ i' : ι', ∑ l' : ι', ∑ j' : ι', ∑ k' : ι', (inner ℝ (b' l') (R (b' i') (b' j') (b' k'))) ^ 2 :=
          Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => Finset.sum_comm
    _ = ∑ i' : ι', ∑ j' : ι', ∑ l' : ι', ∑ k' : ι', (inner ℝ (b' l') (R (b' i') (b' j') (b' k'))) ^ 2 :=
          Finset.sum_congr rfl fun _ _ => Finset.sum_comm
    _ = ∑ i' : ι', ∑ j' : ι', ∑ k' : ι', ∑ l' : ι', (inner ℝ (b' l') (R (b' i') (b' j') (b' k'))) ^ 2 :=
          Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => Finset.sum_comm

/-- Basis independence of `rmRicRicContraction` across any two orthonormal bases of
`TangentSpace I x`. -/
theorem rmRicRicContraction_eq_of_orthonormalBasis {ι ι' : Type*} [Fintype ι] [Fintype ι'] (x : M)
    (b : OrthonormalBasis ι ℝ (TangentSpace I x))
    (b' : OrthonormalBasis ι' ℝ (TangentSpace I x)) :
    rmRicRicContraction cov x b = rmRicRicContraction cov x b' := by
  unfold rmRicRicContraction
  let R := cov.curvatureTensor (I := I) (M := M) (F := E) (V := TangentSpace I) x
  let Ric := cov.ricciTensor x
  have hstep_l : ∀ u v w : TangentSpace I x,
      ∑ l : ι, inner ℝ (b l) (R u v w) * Ric u (b l) * Ric v w =
        ∑ l' : ι', inner ℝ (b' l') (R u v w) * Ric u (b' l') * Ric v w := by
    intro u v w
    have h := sum_mul_linearMap_eq b b'
      ((innerₗ (TangentSpace I x)).flip (R u v w)) (Ric u)
    have h1 :
        ∑ l : ι, inner ℝ (b l) (R u v w) * Ric u (b l) * Ric v w =
          Ric v w * ∑ l : ι, inner ℝ (b l) (R u v w) * Ric u (b l) := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun _ _ => by ring
    have h2 :
        ∑ l' : ι', inner ℝ (b' l') (R u v w) * Ric u (b' l') * Ric v w =
          Ric v w * ∑ l' : ι', inner ℝ (b' l') (R u v w) * Ric u (b' l') := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun _ _ => by ring
    rw [h1, h2]
    exact congrArg (Ric v w * ·) h
  have hstep_k : ∀ u v l' : TangentSpace I x,
      ∑ k : ι, inner ℝ l' (R u v (b k)) * Ric u l' * Ric v (b k) =
        ∑ k' : ι', inner ℝ l' (R u v (b' k')) * Ric u l' * Ric v (b' k') := by
    intro u v l'
    have h := sum_mul_linearMap_eq b b'
      ((innerₗ (TangentSpace I x) l').comp (R u v)) (Ric v)
    have h1 :
        ∑ k : ι, inner ℝ l' (R u v (b k)) * Ric u l' * Ric v (b k) =
          Ric u l' * ∑ k : ι, inner ℝ l' (R u v (b k)) * Ric v (b k) := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun _ _ => by ring
    have h2 :
        ∑ k' : ι', inner ℝ l' (R u v (b' k')) * Ric u l' * Ric v (b' k') =
          Ric u l' * ∑ k' : ι', inner ℝ l' (R u v (b' k')) * Ric v (b' k') := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun _ _ => by ring
    rw [h1, h2]
    exact congrArg (Ric u l' * ·) h
  have hstep_j : ∀ u k' l' : TangentSpace I x,
      ∑ j : ι, inner ℝ l' (R u (b j) k') * Ric u l' * Ric (b j) k' =
        ∑ j' : ι', inner ℝ l' (R u (b' j') k') * Ric u l' * Ric (b' j') k' := by
    intro u k' l'
    have h := sum_mul_linearMap_eq b b'
      ((innerₗ (TangentSpace I x) l').comp ((R u).flip k')) (Ric.flip k')
    have h1 :
        ∑ j : ι, inner ℝ l' (R u (b j) k') * Ric u l' * Ric (b j) k' =
          Ric u l' * ∑ j : ι, inner ℝ l' (R u (b j) k') * Ric (b j) k' := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun _ _ => by ring
    have h2 :
        ∑ j' : ι', inner ℝ l' (R u (b' j') k') * Ric u l' * Ric (b' j') k' =
          Ric u l' * ∑ j' : ι', inner ℝ l' (R u (b' j') k') * Ric (b' j') k' := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun _ _ => by ring
    rw [h1, h2]
    exact congrArg (Ric u l' * ·) h
  have hstep_i : ∀ j' k' l' : TangentSpace I x,
      ∑ i : ι, inner ℝ l' (R (b i) j' k') * Ric (b i) l' * Ric j' k' =
        ∑ i' : ι', inner ℝ l' (R (b' i') j' k') * Ric (b' i') l' * Ric j' k' := by
    intro j' k' l'
    have h := sum_mul_linearMap_eq b b'
      ((innerₗ (TangentSpace I x) l').comp ((R.flip j').flip k')) (Ric.flip l')
    have h1 :
        ∑ i : ι, inner ℝ l' (R (b i) j' k') * Ric (b i) l' * Ric j' k' =
          Ric j' k' * ∑ i : ι, inner ℝ l' (R (b i) j' k') * Ric (b i) l' := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun _ _ => by ring
    have h2 :
        ∑ i' : ι', inner ℝ l' (R (b' i') j' k') * Ric (b' i') l' * Ric j' k' =
          Ric j' k' * ∑ i' : ι', inner ℝ l' (R (b' i') j' k') * Ric (b' i') l' := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun _ _ => by ring
    rw [h1, h2]
    exact congrArg (Ric j' k' * ·) h
  calc
    ∑ i : ι, ∑ j : ι, ∑ k : ι, ∑ l : ι,
        inner ℝ (b l) (R (b i) (b j) (b k)) * Ric (b i) (b l) * Ric (b j) (b k)
        = ∑ i : ι, ∑ j : ι, ∑ k : ι, ∑ l' : ι',
            inner ℝ (b' l') (R (b i) (b j) (b k)) * Ric (b i) (b' l') * Ric (b j) (b k) :=
          Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ =>
            Finset.sum_congr rfl fun k _ => hstep_l (b i) (b j) (b k)
    _ = ∑ i : ι, ∑ j : ι, ∑ l' : ι', ∑ k : ι,
            inner ℝ (b' l') (R (b i) (b j) (b k)) * Ric (b i) (b' l') * Ric (b j) (b k) :=
          Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => Finset.sum_comm
    _ = ∑ i : ι, ∑ j : ι, ∑ l' : ι', ∑ k' : ι',
            inner ℝ (b' l') (R (b i) (b j) (b' k')) * Ric (b i) (b' l') * Ric (b j) (b' k') :=
          Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ =>
            Finset.sum_congr rfl fun l' _ => hstep_k (b i) (b j) (b' l')
    _ = ∑ i : ι, ∑ l' : ι', ∑ j : ι, ∑ k' : ι',
            inner ℝ (b' l') (R (b i) (b j) (b' k')) * Ric (b i) (b' l') * Ric (b j) (b' k') :=
          Finset.sum_congr rfl fun _ _ => Finset.sum_comm
    _ = ∑ i : ι, ∑ l' : ι', ∑ k' : ι', ∑ j : ι,
            inner ℝ (b' l') (R (b i) (b j) (b' k')) * Ric (b i) (b' l') * Ric (b j) (b' k') :=
          Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => Finset.sum_comm
    _ = ∑ i : ι, ∑ l' : ι', ∑ k' : ι', ∑ j' : ι',
            inner ℝ (b' l') (R (b i) (b' j') (b' k')) * Ric (b i) (b' l') * Ric (b' j') (b' k') :=
          Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun l' _ =>
            Finset.sum_congr rfl fun k' _ => hstep_j (b i) (b' k') (b' l')
    _ = ∑ l' : ι', ∑ i : ι, ∑ k' : ι', ∑ j' : ι',
            inner ℝ (b' l') (R (b i) (b' j') (b' k')) * Ric (b i) (b' l') * Ric (b' j') (b' k') :=
          Finset.sum_comm
    _ = ∑ l' : ι', ∑ k' : ι', ∑ i : ι, ∑ j' : ι',
            inner ℝ (b' l') (R (b i) (b' j') (b' k')) * Ric (b i) (b' l') * Ric (b' j') (b' k') :=
          Finset.sum_congr rfl fun _ _ => Finset.sum_comm
    _ = ∑ l' : ι', ∑ k' : ι', ∑ j' : ι', ∑ i : ι,
            inner ℝ (b' l') (R (b i) (b' j') (b' k')) * Ric (b i) (b' l') * Ric (b' j') (b' k') :=
          Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => Finset.sum_comm
    _ = ∑ l' : ι', ∑ k' : ι', ∑ j' : ι', ∑ i' : ι',
            inner ℝ (b' l') (R (b' i') (b' j') (b' k')) * Ric (b' i') (b' l') * Ric (b' j') (b' k') :=
          Finset.sum_congr rfl fun l' _ => Finset.sum_congr rfl fun k' _ =>
            Finset.sum_congr rfl fun j' _ => hstep_i (b' j') (b' k') (b' l')
    _ = ∑ l' : ι', ∑ k' : ι', ∑ i' : ι', ∑ j' : ι',
            inner ℝ (b' l') (R (b' i') (b' j') (b' k')) * Ric (b' i') (b' l') * Ric (b' j') (b' k') :=
          Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => Finset.sum_comm
    _ = ∑ l' : ι', ∑ i' : ι', ∑ k' : ι', ∑ j' : ι',
            inner ℝ (b' l') (R (b' i') (b' j') (b' k')) * Ric (b' i') (b' l') * Ric (b' j') (b' k') :=
          Finset.sum_congr rfl fun _ _ => Finset.sum_comm
    _ = ∑ i' : ι', ∑ l' : ι', ∑ k' : ι', ∑ j' : ι',
            inner ℝ (b' l') (R (b' i') (b' j') (b' k')) * Ric (b' i') (b' l') * Ric (b' j') (b' k') :=
          Finset.sum_comm
    _ = ∑ i' : ι', ∑ l' : ι', ∑ j' : ι', ∑ k' : ι',
            inner ℝ (b' l') (R (b' i') (b' j') (b' k')) * Ric (b' i') (b' l') * Ric (b' j') (b' k') :=
          Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => Finset.sum_comm
    _ = ∑ i' : ι', ∑ j' : ι', ∑ l' : ι', ∑ k' : ι',
            inner ℝ (b' l') (R (b' i') (b' j') (b' k')) * Ric (b' i') (b' l') * Ric (b' j') (b' k') :=
          Finset.sum_congr rfl fun _ _ => Finset.sum_comm
    _ = ∑ i' : ι', ∑ j' : ι', ∑ k' : ι', ∑ l' : ι',
            inner ℝ (b' l') (R (b' i') (b' j') (b' k')) * Ric (b' i') (b' l') * Ric (b' j') (b' k') :=
          Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => Finset.sum_comm

end BasisIndependence

section ContractionAndDecomposition

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [T2Space M] [IsManifold I ∞ M]
  [RiemannianBundle (TangentSpace I : M → Type _)]
  (cov : CovariantDerivative I E (TangentSpace I : M → Type _))
  [ContMDiffCovariantDerivative cov ∞]

/-- Ricci–Riemann contraction bound using `CovariantDerivative.curvatureTensor_self`:
`|Ric|² ≤ (n - 1) |Rm|²`. -/
theorem ricNormSq_le_card_sub_one_mul_rmNormSq {ι : Type*} [Fintype ι] [DecidableEq ι] (x : M)
    (b : OrthonormalBasis ι ℝ (TangentSpace I x)) :
    ricNormSq cov x b ≤ ((Fintype.card ι : ℝ) - 1) * rmNormSq cov x b := by
  by_cases hne : Nonempty ι
  · have hcard_pos : 1 ≤ Fintype.card ι := Fintype.card_pos_iff.mpr hne
    have hpoint : ∀ i j : ι,
        (cov.ricciTensor x (b i) (b j)) ^ 2 ≤
          ((Fintype.card ι : ℝ) - 1) *
            ∑ k : ι, ∑ l : ι, (inner ℝ (b l) (cov.curvatureTensor x (b k) (b i) (b j))) ^ 2 := by
      intro i j
      rw [cov.ricciTensor_eq_sum_inner x b (b i) (b j)]
      have herase :
          ∑ k : ι, inner ℝ (b k) (cov.curvatureTensor x (b k) (b i) (b j)) =
            ∑ k ∈ Finset.univ.erase i,
              inner ℝ (b k) (cov.curvatureTensor x (b k) (b i) (b j)) := by
        rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i)]
        have hzero : cov.curvatureTensor x (b i) (b i) (b j) = 0 := by
          simp [cov.curvatureTensor_self x (b i)]
        rw [hzero, inner_zero_right, zero_add]
      rw [herase]
      have hcs :
          (∑ k ∈ Finset.univ.erase i,
              inner ℝ (b k) (cov.curvatureTensor x (b k) (b i) (b j))) ^ 2 ≤
            ((Finset.univ.erase i).card : ℝ) *
              ∑ k ∈ Finset.univ.erase i,
                (inner ℝ (b k) (cov.curvatureTensor x (b k) (b i) (b j))) ^ 2 := by
        simpa using Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ.erase i) (fun _ => (1 : ℝ))
          (fun k => inner ℝ (b k) (cov.curvatureTensor x (b k) (b i) (b j)))
      have hcard_eq : ((Finset.univ.erase i).card : ℝ) = (Fintype.card ι : ℝ) - 1 := by
        rw [Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_univ,
          Nat.cast_sub hcard_pos, Nat.cast_one]
      rw [hcard_eq] at hcs
      have hnonneg : (0 : ℝ) ≤ (Fintype.card ι : ℝ) - 1 := by
        have : (1 : ℝ) ≤ (Fintype.card ι : ℝ) := by exact_mod_cast hcard_pos
        linarith
      have hsum_le :
          ∑ k ∈ Finset.univ.erase i, (inner ℝ (b k) (cov.curvatureTensor x (b k) (b i) (b j))) ^ 2 ≤
            ∑ k : ι, ∑ l : ι, (inner ℝ (b l) (cov.curvatureTensor x (b k) (b i) (b j))) ^ 2 := by
        calc
          ∑ k ∈ Finset.univ.erase i,
              (inner ℝ (b k) (cov.curvatureTensor x (b k) (b i) (b j))) ^ 2
              ≤ ∑ k : ι, (inner ℝ (b k) (cov.curvatureTensor x (b k) (b i) (b j))) ^ 2 :=
                Finset.sum_le_univ_sum_of_nonneg fun _ => sq_nonneg _
          _ ≤ ∑ k : ι, ∑ l : ι, (inner ℝ (b l) (cov.curvatureTensor x (b k) (b i) (b j))) ^ 2 :=
                Finset.sum_le_sum fun k _ =>
                  Finset.single_le_sum
                    (f := fun l : ι => (inner ℝ (b l) (cov.curvatureTensor x (b k) (b i) (b j))) ^ 2)
                    (fun l _ => sq_nonneg _) (Finset.mem_univ k)
      exact le_trans hcs (mul_le_mul_of_nonneg_left hsum_le hnonneg)
    have htotal :
        ricNormSq cov x b ≤
          ((Fintype.card ι : ℝ) - 1) *
            ∑ i : ι, ∑ j : ι, ∑ k : ι, ∑ l : ι,
              (inner ℝ (b l) (cov.curvatureTensor x (b k) (b i) (b j))) ^ 2 := by
      unfold ricNormSq
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun i _ => ?_
      rw [Finset.mul_sum]
      exact Finset.sum_le_sum fun j _ => hpoint i j
    have hreindex :
        ∑ i : ι, ∑ j : ι, ∑ k : ι, ∑ l : ι,
            (inner ℝ (b l) (cov.curvatureTensor x (b k) (b i) (b j))) ^ 2 =
          rmNormSq cov x b := by
      unfold rmNormSq
      calc
        ∑ i : ι, ∑ j : ι, ∑ k : ι, ∑ l : ι,
            (inner ℝ (b l) (cov.curvatureTensor x (b k) (b i) (b j))) ^ 2
            = ∑ i : ι, ∑ k : ι, ∑ j : ι, ∑ l : ι,
                (inner ℝ (b l) (cov.curvatureTensor x (b k) (b i) (b j))) ^ 2 :=
              Finset.sum_congr rfl fun _ _ => Finset.sum_comm
        _ = ∑ k : ι, ∑ i : ι, ∑ j : ι, ∑ l : ι,
              (inner ℝ (b l) (cov.curvatureTensor x (b k) (b i) (b j))) ^ 2 := Finset.sum_comm
    rwa [hreindex] at htotal
  · have : IsEmpty ι := not_nonempty_iff.mp hne
    simp [ricNormSq, rmNormSq]

/-- Four-dimensional Ricci–Riemann contraction bounds: `|Ric|² ≤ 3 |Rm|²` and
`|Ric|² ≤ 4 |Rm|²`. -/
theorem ricNormSq_le_three_and_four_mul_rmNormSq_4d {ι : Type*} [Fintype ι] [DecidableEq ι] (x : M)
    (b : OrthonormalBasis ι ℝ (TangentSpace I x)) (hdim : Fintype.card ι = 4) :
    ricNormSq cov x b ≤ 3 * rmNormSq cov x b ∧ ricNormSq cov x b ≤ 4 * rmNormSq cov x b := by
  have h1 := ricNormSq_le_card_sub_one_mul_rmNormSq cov x b
  rw [hdim] at h1
  norm_num at h1
  exact ⟨h1, by linarith [rmNormSq_nonneg cov x b]⟩

/-- Exact orthogonal decomposition of the Ricci tensor into traceless Ricci and scalar curvature:
`|Ric|² = |Ric∘|² + R² / n`. -/
theorem ricNormSq_eq_ricTracelessNormSq_add_scalar_sq_div {ι : Type*} [Fintype ι] [Nonempty ι]
    (x : M) (b : OrthonormalBasis ι ℝ (TangentSpace I x)) :
    ricNormSq cov x b =
      ricTracelessNormSq cov x b + (cov.scalarCurvature x) ^ 2 / (Fintype.card ι : ℝ) := by
  classical
  have hn_pos : (0 : ℝ) < (Fintype.card ι : ℝ) := by exact_mod_cast Fintype.card_pos (α := ι)
  have hn_ne : (Fintype.card ι : ℝ) ≠ 0 := ne_of_gt hn_pos
  set R : ℝ := cov.scalarCurvature x
  set n : ℝ := (Fintype.card ι : ℝ)
  set c : ℝ := R / n
  have hinner_eq : ∀ i j : ι, inner ℝ (b i) (b j) = if i = j then (1 : ℝ) else 0 := fun i j =>
    orthonormal_iff_ite.mp b.orthonormal i j
  have hcross :
      ∑ i : ι, ∑ j : ι, cov.ricciTensor x (b i) (b j) * inner ℝ (b i) (b j) = R := by
    calc
      ∑ i : ι, ∑ j : ι, cov.ricciTensor x (b i) (b j) * inner ℝ (b i) (b j)
          = ∑ i : ι, cov.ricciTensor x (b i) (b i) := by
            refine Finset.sum_congr rfl fun i _ => ?_
            simp [hinner_eq]
      _ = R := (cov.scalarCurvature_eq_sum x b).symm
  have hdelta_sq : ∑ i : ι, ∑ j : ι, (inner ℝ (b i) (b j)) ^ 2 = n := by
    calc
      ∑ i : ι, ∑ j : ι, (inner ℝ (b i) (b j)) ^ 2
          = ∑ _i : ι, (1 : ℝ) := by
            refine Finset.sum_congr rfl fun i _ => ?_
            simp [hinner_eq]
      _ = n := by simp [n]
  have hexpand :
      ricTracelessNormSq cov x b =
        ricNormSq cov x b - 2 * c * R + c ^ 2 * n := by
    unfold ricTracelessNormSq ricNormSq
    change ∑ i : ι, ∑ j : ι,
        (cov.ricciTensor x (b i) (b j) - c * inner ℝ (b i) (b j)) ^ 2 =
      (∑ i : ι, ∑ j : ι, (cov.ricciTensor x (b i) (b j)) ^ 2) - 2 * c * R + c ^ 2 * n
    have hterm :
        ∀ i j : ι,
          (cov.ricciTensor x (b i) (b j) - c * inner ℝ (b i) (b j)) ^ 2 =
            (cov.ricciTensor x (b i) (b j)) ^ 2 -
              2 * c * (cov.ricciTensor x (b i) (b j) * inner ℝ (b i) (b j)) +
              c ^ 2 * (inner ℝ (b i) (b j)) ^ 2 := fun i j => by ring
    simp_rw [hterm, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum]
    rw [hcross, hdelta_sq]
  rw [hexpand]
  dsimp only [c]
  field_simp [hn_ne]
  ring

/-- Basis independence of `ricTracelessNormSq` across any two orthonormal bases of
`TangentSpace I x`. -/
theorem ricTracelessNormSq_eq_of_orthonormalBasis {ι ι' : Type*} [Fintype ι] [Fintype ι'] (x : M)
    (b : OrthonormalBasis ι ℝ (TangentSpace I x))
    (b' : OrthonormalBasis ι' ℝ (TangentSpace I x)) :
    ricTracelessNormSq cov x b = ricTracelessNormSq cov x b' := by
  have hcard : Fintype.card ι = Fintype.card ι' := by
    rw [← Module.finrank_eq_card_basis b.toBasis, ← Module.finrank_eq_card_basis b'.toBasis]
  by_cases hne : Nonempty ι
  · have : Nonempty ι := hne
    have : Nonempty ι' := Fintype.card_pos_iff.mp (hcard ▸ Fintype.card_pos)
    have h1 := ricNormSq_eq_ricTracelessNormSq_add_scalar_sq_div cov x b
    have h2 := ricNormSq_eq_ricTracelessNormSq_add_scalar_sq_div cov x b'
    have hric := ricNormSq_eq_of_orthonormalBasis cov x b b'
    rw [hcard] at h1
    linarith
  · have : IsEmpty ι := not_nonempty_iff.mp hne
    have : IsEmpty ι' := Fintype.card_eq_zero_iff.mp (hcard.symm.trans Fintype.card_eq_zero)
    unfold ricTracelessNormSq
    simp

/-- Four-dimensional traceless-Ricci orthogonal decomposition and scalar-curvature bounds:
`|Ric|² = |Ric∘|² + R² / 4`, `R² ≤ 4 |Ric|²`, `|R| ≤ 2 |Ric|`, `R² ≤ 12 |Rm|²`, and
`|R| ≤ 4 |Rm|`. -/
theorem scalarCurvature_bounds_4d {ι : Type*} [Fintype ι] [DecidableEq ι] (x : M)
    (b : OrthonormalBasis ι ℝ (TangentSpace I x)) (hdim : Fintype.card ι = 4) :
    ricNormSq cov x b = ricTracelessNormSq cov x b + (cov.scalarCurvature x) ^ 2 / 4 ∧
    (cov.scalarCurvature x) ^ 2 ≤ 4 * ricNormSq cov x b ∧
    |cov.scalarCurvature x| ≤ 2 * Real.sqrt (ricNormSq cov x b) ∧
    (cov.scalarCurvature x) ^ 2 ≤ 12 * rmNormSq cov x b ∧
    |cov.scalarCurvature x| ≤ 4 * Real.sqrt (rmNormSq cov x b) := by
  have : Nonempty ι := Fintype.card_pos_iff.mp (by omega)
  have hdecomp := ricNormSq_eq_ricTracelessNormSq_add_scalar_sq_div cov x b
  rw [hdim] at hdecomp
  norm_num at hdecomp
  have hR_ric : (cov.scalarCurvature x) ^ 2 ≤ 4 * ricNormSq cov x b := by
    linarith [ricTracelessNormSq_nonneg cov x b]
  have hRic_rm := (ricNormSq_le_three_and_four_mul_rmNormSq_4d cov x b hdim).1
  have hR_rm : (cov.scalarCurvature x) ^ 2 ≤ 12 * rmNormSq cov x b := by linarith
  have hR_abs_ric : |cov.scalarCurvature x| ≤ 2 * Real.sqrt (ricNormSq cov x b) := by
    have hsq : |cov.scalarCurvature x| ^ 2 ≤ (2 * Real.sqrt (ricNormSq cov x b)) ^ 2 := by
      rw [sq_abs, mul_pow, Real.sq_sqrt (ricNormSq_nonneg cov x b)]
      linarith
    nlinarith [abs_nonneg (cov.scalarCurvature x), Real.sqrt_nonneg (ricNormSq cov x b)]
  have hR_abs_rm : |cov.scalarCurvature x| ≤ 4 * Real.sqrt (rmNormSq cov x b) := by
    have hsq : |cov.scalarCurvature x| ^ 2 ≤ (4 * Real.sqrt (rmNormSq cov x b)) ^ 2 := by
      rw [sq_abs, mul_pow, Real.sq_sqrt (rmNormSq_nonneg cov x b)]
      linarith [rmNormSq_nonneg cov x b]
    nlinarith [abs_nonneg (cov.scalarCurvature x), Real.sqrt_nonneg (rmNormSq cov x b)]
  exact ⟨hdecomp, hR_ric, hR_abs_ric, hR_rm, hR_abs_rm⟩

end ContractionAndDecomposition

section SimonYoungClosure

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [T2Space M] [IsManifold I ∞ M]
  [RiemannianBundle (TangentSpace I : M → Type _)]
  (cov : CovariantDerivative I E (TangentSpace I : M → Type _))
  [ContMDiffCovariantDerivative cov ∞]

/-- Simon's pointwise full-tensor Cauchy–Schwarz bound (Section 2.2, Eq. (2.15)):
`|Rm(Ric, Ric)| ≤ |Rm| * |Ric|²`. -/
theorem abs_rmRicRicContraction_le {ι : Type*} [Fintype ι] (x : M)
    (b : OrthonormalBasis ι ℝ (TangentSpace I x)) :
    |rmRicRicContraction cov x b| ≤ Real.sqrt (rmNormSq cov x b) * ricNormSq cov x b := by
  let A : (ι × ι) × (ι × ι) → ℝ := fun p =>
    inner ℝ (b p.2.2) (cov.curvatureTensor x (b p.1.1) (b p.1.2) (b p.2.1))
  let B : (ι × ι) × (ι × ι) → ℝ := fun p =>
    cov.ricciTensor x (b p.1.1) (b p.2.2) * cov.ricciTensor x (b p.1.2) (b p.2.1)
  have hsum_eq : rmRicRicContraction cov x b = ∑ p : (ι × ι) × (ι × ι), A p * B p := by
    unfold rmRicRicContraction
    rw [Fintype.sum_prod_type, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    rw [Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ => ?_
    simp [A, B, mul_assoc]
  have hA_sq : ∑ p : (ι × ι) × (ι × ι), (A p) ^ 2 = rmNormSq cov x b := by
    unfold rmNormSq
    rw [Fintype.sum_prod_type, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    rw [Fintype.sum_prod_type]
  have hB_sq : ∑ p : (ι × ι) × (ι × ι), (B p) ^ 2 = (ricNormSq cov x b) ^ 2 := by
    unfold ricNormSq
    rw [Fintype.sum_prod_type, Fintype.sum_prod_type]
    have hsplit :
        ∑ i : ι, ∑ j : ι, ∑ q : ι × ι, (B ((i, j), q)) ^ 2 =
          ∑ i : ι, ∑ j : ι,
            (∑ l : ι, (cov.ricciTensor x (b i) (b l)) ^ 2) *
              (∑ k : ι, (cov.ricciTensor x (b j) (b k)) ^ 2) := by
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
      rw [Fintype.sum_prod_type, Finset.sum_comm, Finset.sum_mul]
      refine Finset.sum_congr rfl fun l _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ => ?_
      simp [B, mul_pow]
    rw [hsplit, sq, Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.mul_sum]
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq (s := Finset.univ) A B
  rw [← hsum_eq, hA_sq, hB_sq] at hcs
  have hsq :
      |rmRicRicContraction cov x b| ^ 2 ≤ (Real.sqrt (rmNormSq cov x b) * ricNormSq cov x b) ^ 2 := by
    rw [sq_abs, mul_pow, Real.sq_sqrt (rmNormSq_nonneg cov x b)]
    exact hcs
  have hrhs_nonneg : 0 ≤ Real.sqrt (rmNormSq cov x b) * ricNormSq cov x b :=
    mul_nonneg (Real.sqrt_nonneg _) (ricNormSq_nonneg cov x b)
  nlinarith [abs_nonneg (rmRicRicContraction cov x b)]

/-- Direct Simon–Young algebraic closure on the smooth-manifold curvature tensors:
for every `ε > 0`, `Rm(Ric, Ric) ≤ ε |Rm|² + (1 / (4 ε)) |Ric|⁴`. -/
theorem rmRicRicContraction_le_simon_young {ι : Type*} [Fintype ι] (x : M)
    (b : OrthonormalBasis ι ℝ (TangentSpace I x)) {ε : ℝ} (hε : 0 < ε) :
    rmRicRicContraction cov x b ≤
      ε * rmNormSq cov x b + (1 / (4 * ε)) * (ricNormSq cov x b) ^ 2 := by
  have habs := abs_rmRicRicContraction_le cov x b
  have hle : rmRicRicContraction cov x b ≤ Real.sqrt (rmNormSq cov x b) * ricNormSq cov x b :=
    le_trans (le_abs_self _) habs
  have hsq :
      0 ≤ (2 * ε * Real.sqrt (rmNormSq cov x b) - ricNormSq cov x b) ^ 2 := sq_nonneg _
  have h4ε : 0 < 4 * ε := by positivity
  have hmul :
      4 * ε * (Real.sqrt (rmNormSq cov x b) * ricNormSq cov x b) ≤
        4 * ε * (ε * rmNormSq cov x b + (1 / (4 * ε)) * (ricNormSq cov x b) ^ 2) := by
    have hrm_sq : Real.sqrt (rmNormSq cov x b) ^ 2 = rmNormSq cov x b :=
      Real.sq_sqrt (rmNormSq_nonneg cov x b)
    have h1 : 4 * ε * (ε * rmNormSq cov x b) = (2 * ε * Real.sqrt (rmNormSq cov x b)) ^ 2 := by
      rw [mul_pow, mul_pow, hrm_sq]; ring
    have h2 : 4 * ε * ((1 / (4 * ε)) * (ricNormSq cov x b) ^ 2) = (ricNormSq cov x b) ^ 2 := by
      field_simp [ne_of_gt hε]
    have h3 :
        4 * ε * (ε * rmNormSq cov x b + (1 / (4 * ε)) * (ricNormSq cov x b) ^ 2) =
          (2 * ε * Real.sqrt (rmNormSq cov x b)) ^ 2 + (ricNormSq cov x b) ^ 2 := by
      rw [mul_add, h1, h2]
    rw [h3]
    nlinarith [hsq]
  exact le_trans hle (le_of_mul_le_mul_left hmul h4ε)

/-- Direct Section 2.2, Eq. (2.15) bound on the smooth-manifold curvature tensors:
with `f = |Ric|² / (R + C_sc)` and `R + C_sc > 0`,
`4 Rm(Ric, Ric) / (R + C_sc) ≤ f² + 4 |Rm|²`. -/
theorem simon_eq_2_15_on_manifold {ι : Type*} [Fintype ι] (x : M)
    (b : OrthonormalBasis ι ℝ (TangentSpace I x)) (C_sc : ℝ)
    (hden : 0 < cov.scalarCurvature x + C_sc) :
    let f : ℝ := ricNormSq cov x b / (cov.scalarCurvature x + C_sc)
    4 * rmRicRicContraction cov x b / (cov.scalarCurvature x + C_sc) ≤
      f ^ 2 + 4 * rmNormSq cov x b := by
  intro f
  have hy := rmRicRicContraction_le_simon_young cov x b (ε := cov.scalarCurvature x + C_sc) hden
  have hdiv :
      4 * rmRicRicContraction cov x b / (cov.scalarCurvature x + C_sc) ≤
        4 * ((cov.scalarCurvature x + C_sc) * rmNormSq cov x b +
          (1 / (4 * (cov.scalarCurvature x + C_sc))) * (ricNormSq cov x b) ^ 2) /
            (cov.scalarCurvature x + C_sc) :=
    div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hy (by norm_num)) hden.le
  have hsimp :
      4 * ((cov.scalarCurvature x + C_sc) * rmNormSq cov x b +
          (1 / (4 * (cov.scalarCurvature x + C_sc))) * (ricNormSq cov x b) ^ 2) /
            (cov.scalarCurvature x + C_sc) =
        f ^ 2 + 4 * rmNormSq cov x b := by
    dsimp only [f]
    field_simp [ne_of_gt hden]
    ring
  linarith

end SimonYoungClosure

section ConstantCurvatureWitness

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [T2Space M] [IsManifold I ∞ M]
  [RiemannianBundle (TangentSpace I : M → Type _)]
  (cov : CovariantDerivative I E (TangentSpace I : M → Type _))
  [ContMDiffCovariantDerivative cov ∞]

/-- Evaluation of an assumed four-dimensional pointwise constant-curvature model: if
`R(w, u) v = κ (⟪u, v⟫ w - ⟪w, v⟫ u)` on a 4D tangent space, then
`Ric = 3 κ g`, `R = 12 κ`, `|Ric∘|² = 0`, `|Ric|² = 36 κ²`, `|Rm|² = 24 κ²`, and
`Rm(Ric, Ric) = 108 κ³`. This attains equality in `R² ≤ 4 |Ric|²` only (whereas
`|Ric|² / |Rm|² = 3/2 < 3` and `R² / |Rm|² = 6 < 12` for `κ ≠ 0`), and gives a nonzero
contraction `108 κ³` for `κ ≠ 0` matching `+c² R` under the non-skew pairing sign. -/
theorem constant_curvature_4d_sharpness {ι : Type*} [Fintype ι] [DecidableEq ι] (x : M)
    (b : OrthonormalBasis ι ℝ (TangentSpace I x)) (hdim : Fintype.card ι = 4) (κ : ℝ)
    (hconst : ∀ w u v : TangentSpace I x,
      cov.curvatureTensor x w u v = κ • (inner ℝ u v • w - inner ℝ w v • u)) :
    cov.ricciTensor x = (3 * κ) • innerₗ (TangentSpace I x) ∧
    cov.scalarCurvature x = 12 * κ ∧
    ricTracelessNormSq cov x b = 0 ∧
    ricNormSq cov x b = 36 * κ ^ 2 ∧
    rmNormSq cov x b = 24 * κ ^ 2 ∧
    rmRicRicContraction cov x b = 108 * κ ^ 3 := by
  have hfin : Module.finrank ℝ (TangentSpace I x) = 4 := by
    rw [Module.finrank_eq_card_basis b.toBasis, hdim]
  have hmodel : ∀ w u v : TangentSpace I x,
      cov.curvatureTensor x w u v =
        (κ • innerₗ (TangentSpace I x)) u v • w - (κ • innerₗ (TangentSpace I x)) w v • u := by
    intro w u v
    rw [hconst w u v]
    simp only [LinearMap.smul_apply, innerₗ_apply_apply, smul_sub, smul_smul, smul_eq_mul]
  have hric : cov.ricciTensor x = (3 * κ) • innerₗ (TangentSpace I x) := by
    rw [cov.ricciTensor_eq_of_curvatureTensor_eq_smul_sub x (κ • innerₗ (TangentSpace I x)) hmodel,
      hfin, smul_smul]
    norm_num
  have hscal : cov.scalarCurvature x = 12 * κ := by
    rw [cov.scalarCurvature_eq_of_curvatureTensor_eq_smul_inner_sub x κ hconst, hfin]
    norm_num
  have hinner_eq : ∀ i j : ι, inner ℝ (b i) (b j) = if i = j then (1 : ℝ) else 0 := fun i j =>
    orthonormal_iff_ite.mp b.orthonormal i j
  have htrace0 : ricTracelessNormSq cov x b = 0 := by
    unfold ricTracelessNormSq
    refine Finset.sum_eq_zero fun i _ => Finset.sum_eq_zero fun j _ => ?_
    rw [hric, hscal, hdim]
    simp only [LinearMap.smul_apply, innerₗ_apply_apply, smul_eq_mul]
    ring
  have hric_sq : ricNormSq cov x b = 36 * κ ^ 2 := by
    have : Nonempty ι := Fintype.card_pos_iff.mp (by omega)
    have hdecomp := (scalarCurvature_bounds_4d cov x b hdim).1
    rw [htrace0, hscal] at hdecomp
    linarith
  have hcomp : ∀ i j k l : ι,
      inner ℝ (b l) (cov.curvatureTensor x (b i) (b j) (b k)) =
        κ * ((if j = k then (1 : ℝ) else 0) * (if l = i then (1 : ℝ) else 0) -
          (if i = k then (1 : ℝ) else 0) * (if l = j then (1 : ℝ) else 0)) := by
    intro i j k l
    rw [hconst (b i) (b j) (b k), inner_smul_right, inner_sub_right, inner_smul_right,
      inner_smul_right, hinner_eq j k, hinner_eq l i, hinner_eq i k, hinner_eq l j]
  have hrm_sq : rmNormSq cov x b = 24 * κ ^ 2 := by
    unfold rmNormSq
    simp_rw [hcomp]
    have hinner_sum : ∀ i j : ι,
        ∑ k : ι, ∑ l : ι,
          (κ * ((if j = k then (1 : ℝ) else 0) * (if l = i then (1 : ℝ) else 0) -
            (if i = k then (1 : ℝ) else 0) * (if l = j then (1 : ℝ) else 0))) ^ 2 =
          if i = j then 0 else 2 * κ ^ 2 := by
      intro i j
      by_cases hij : i = j
      · subst hij
        simp
      · have hsplit :
            ∀ k l : ι,
              (κ * ((if j = k then (1 : ℝ) else 0) * (if l = i then (1 : ℝ) else 0) -
                (if i = k then (1 : ℝ) else 0) * (if l = j then (1 : ℝ) else 0))) ^ 2 =
              (if k = j then (if l = i then κ ^ 2 else 0) else 0) +
                (if k = i then (if l = j then κ ^ 2 else 0) else 0) := by
          intro k l
          by_cases hkj : k = j <;> by_cases hli : l = i <;>
            by_cases hki : k = i <;> by_cases hlj : l = j <;>
            simp_all [eq_comm]
        simp_rw [hsplit, Finset.sum_add_distrib]
        have h1 : ∑ k : ι, ∑ l : ι, (if k = j then (if l = i then κ ^ 2 else (0 : ℝ)) else 0) = κ ^ 2 := by
          simp
        have h2 : ∑ k : ι, ∑ l : ι, (if k = i then (if l = j then κ ^ 2 else (0 : ℝ)) else 0) = κ ^ 2 := by
          simp
        rw [h1, h2, ite_eq_right_iff.mpr (fun h => absurd h hij)]
        ring
    simp_rw [hinner_sum]
    have houter :
        ∑ i : ι, ∑ j : ι, (if i = j then (0 : ℝ) else 2 * κ ^ 2) =
          (Fintype.card ι : ℝ) * ((Fintype.card ι : ℝ) - 1) * (2 * κ ^ 2) := by
      have hrow : ∀ i : ι,
          ∑ j : ι, (if i = j then (0 : ℝ) else 2 * κ ^ 2) =
            ((Fintype.card ι : ℝ) - 1) * (2 * κ ^ 2) := by
        intro i
        have h1 :
            ∑ j : ι, (if i = j then (0 : ℝ) else 2 * κ ^ 2) =
              ∑ j ∈ Finset.univ.erase i, (2 * κ ^ 2) := by
          rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i)]
          simp only [↓reduceIte, zero_add]
          refine Finset.sum_congr rfl fun j hj => ?_
          exact ite_eq_right_iff.mpr (fun h => absurd h (Ne.symm (Finset.ne_of_mem_erase hj)))
        rw [h1, Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_univ,
          nsmul_eq_mul]
        have hpos : 1 ≤ Fintype.card ι := by omega
        rw [Nat.cast_sub hpos, Nat.cast_one]
      simp_rw [hrow, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      ring
    rw [houter, hdim]
    norm_num
    ring
  have hrmRicRic : rmRicRicContraction cov x b = 108 * κ ^ 3 := by
    unfold rmRicRicContraction
    have hric_ij : ∀ u v : ι, cov.ricciTensor x (b u) (b v) = if u = v then 3 * κ else 0 := by
      intro u v
      rw [hric]
      simp only [LinearMap.smul_apply, innerₗ_apply_apply, smul_eq_mul, hinner_eq u v]
      split_ifs <;> ring
    have hcollapse :
        ∑ i : ι, ∑ j : ι, ∑ k : ι, ∑ l : ι,
            inner ℝ (b l) (cov.curvatureTensor x (b i) (b j) (b k)) *
              cov.ricciTensor x (b i) (b l) * cov.ricciTensor x (b j) (b k) =
          (3 * κ) ^ 2 * ∑ i : ι, ∑ j : ι,
            inner ℝ (b i) (cov.curvatureTensor x (b i) (b j) (b j)) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      simp_rw [hric_ij]
      have hl_sum : ∀ k : ι,
          ∑ l : ι,
              inner ℝ (b l) (cov.curvatureTensor x (b i) (b j) (b k)) *
                (if i = l then 3 * κ else 0) * (if j = k then 3 * κ else 0) =
            inner ℝ (b i) (cov.curvatureTensor x (b i) (b j) (b k)) *
              (3 * κ) * (if j = k then 3 * κ else 0) := by
        intro k
        rw [Finset.sum_eq_single i]
        · simp
        · intro l _ hli
          simp [Ne.symm hli]
        · intro hi
          exact absurd (Finset.mem_univ i) hi
      simp_rw [hl_sum]
      rw [Finset.sum_eq_single j]
      · simp; ring
      · intro k _ hkj
        simp [Ne.symm hkj]
      · intro hj
        exact absurd (Finset.mem_univ j) hj
    rw [hcollapse, Finset.sum_comm, ← cov.scalarCurvature_eq_sum_inner_curvatureTensor x b, hscal]
    ring
  exact ⟨hric, hscal, htrace0, hric_sq, hrm_sq, hrmRicRic⟩

end ConstantCurvatureWitness

end LocalRicciScalar4DTauCeti
