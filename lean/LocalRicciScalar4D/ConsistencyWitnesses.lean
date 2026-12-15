-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import LocalRicciScalar4D.Core

/-!
# Structural Interface Inhabitation Witnesses for `LocalRicciScalar4D`

Concrete sample inhabitance proofs (`nv_all_individual_inputs`, `nv_joint_all_inputs`) verifying
abstract logical consistency of the 8 typed assumption schemes in `Core.lean`. These are
structural consistency checks only; PDE and differential-geometry realizations remain external.
-/

public section

namespace LocalRicciScalar4D

private def sampleThm21 : Thm21Input where
  PointT := Unit
  dMT _ _ := 0
  x0Bar := ()
  ST := ∅
  r0 := 1
  hr0 := zero_lt_one
  closedBallCompact _ _ _ S _ _ := Set.toFinite S
  noAccumulationInBall _ _ _ _ _ h := by
    obtain ⟨_, hw, _, _⟩ := h 1 zero_lt_one
    exact hw

private def sampleThm22 : Thm22Input where
  Domain := Unit
  Collar := Unit
  r0 := 1
  hr0 := zero_lt_one
  hasRegularCollar _ _ := True
  domainEnclosed _ _ _ _ := True
  l2RmBounded _ := True
  l4RicBounded _ _ := True
  collarFromDiscreteness _ _ _ _ _ := ⟨trivial, (), (), trivial⟩
  gronwallClosure _ _ _ _ _ := ⟨trivial, trivial⟩

private def sampleThm14 : Thm14Input where
  t21 := sampleThm21
  t22 := sampleThm22
  hr0_eq := rfl

private def sampleThm31 : Thm31Input where
  PointT := Unit
  PointM := Unit
  dMT _ _ := 0
  x0Bar := ()
  x0 := ()
  ST := ∅
  r0 := 1
  hr0 := zero_lt_one
  hasLocalL2OnCore _ _ := True
  hasBufferedBubbleTree _ _ := True
  vanishingRootEnergy _ _ := True
  unifCurvBoundOnBall _ := True
  smoothConvNearX0 := True
  localL2Available _ _ _ _ _ := trivial
  treeFromL2 _ _ _ _ _ _ _ := trivial
  contractionFromTree _ _ _ _ _ _ _ := trivial
  eliminateSingularities _ _ _ _ hy _ _ := hy
  curvBoundFromNoSing _ := ⟨fun _ _ _ => trivial, trivial⟩

private def sampleThm11 : Thm11Input where
  M := Unit
  instTop := inferInstance
  T := 1
  hT := zero_lt_one
  x0 := ()
  r0 := 1
  hr0 := zero_lt_one
  B _ _ _ := Set.univ
  R_fn _ _ := 0
  Rm_fn _ _ := 0
  t31 := sampleThm31
  earlierSlabBound _ _ := ⟨0, fun _ _ _ => le_rfl⟩
  localScalarImpliesOpenCurvBound _ _ := ⟨Set.univ, isOpen_univ, trivial, 0, fun _ _ _ _ => le_rfl⟩
  openCurvBoundImpliesLocalScalar _ _ := ⟨1, zero_lt_one, 0, fun _ _ _ _ => le_rfl⟩

private def sampleThm12 : Thm12Input where
  T := 1
  hT := zero_lt_one
  τ₀ := 1
  hτ₀ := zero_lt_one
  i_inf := 1
  hi_inf := zero_lt_one
  M_inf := 1
  hM_inf := zero_lt_one
  globalUnifCurvBound := True
  smoothCompleteExtension := True
  blowupExtract h := False.elim (h trivial)
  shiExtension _ := trivial

private def sampleLem51 : Lem51Input where
  k := 0
  χ_exc := 0
  ord := Fin.elim0
  hord j := j.elim0
  intCGB _ := 0
  intRmSq _ := 0
  T := 1
  hT := zero_lt_one
  cgbIdentity _ _ := by simp [orbifoldEulerChar]
  globalL4IntBound := True
  l2AndL4FromCGB _ := ⟨⟨0, fun _ _ => le_rfl⟩, trivial⟩

private def sampleThm13 : Thm13Input where
  l51 := sampleLem51
  hasOrbifoldHeatBounds := True
  singleChartEliminated := True
  multiChartEliminated := True
  unifOrbifoldCurvBound := True
  smoothOrbifoldLimit := True
  smoothOrbifoldExtension := True
  heatBoundsAvailable := trivial
  eliminateSingleChart _ _ := trivial
  eliminateMultiChart _ _ := trivial
  curvBoundFromElim _ _ := trivial
  extensionFromCurvBound _ := ⟨trivial, trivial⟩

/-- Structural inhabitance of all 8 abstract schemes individually (logical consistency only). -/
theorem nv_all_individual_inputs :
    Nonempty Thm21Input ∧ Nonempty Thm22Input ∧ Nonempty Thm14Input ∧ Nonempty Thm31Input ∧
    Nonempty Thm11Input ∧ Nonempty Thm12Input ∧ Nonempty Lem51Input ∧ Nonempty Thm13Input :=
  ⟨⟨sampleThm21⟩, ⟨sampleThm22⟩, ⟨sampleThm14⟩, ⟨sampleThm31⟩,
   ⟨sampleThm11⟩, ⟨sampleThm12⟩, ⟨sampleLem51⟩, ⟨sampleThm13⟩⟩

/-- Joint structural inhabitance of all 8 abstract schemes simultaneously (logical consistency only). -/
theorem nv_joint_all_inputs :
    Nonempty (Thm21Input × Thm22Input × Thm14Input × Thm31Input ×
      Thm11Input × Thm12Input × Lem51Input × Thm13Input) :=
  ⟨(sampleThm21, sampleThm22, sampleThm14, sampleThm31,
    sampleThm11, sampleThm12, sampleLem51, sampleThm13)⟩

end LocalRicciScalar4D
