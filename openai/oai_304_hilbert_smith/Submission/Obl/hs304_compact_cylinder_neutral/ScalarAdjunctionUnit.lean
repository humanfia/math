import Submission.Obl.hs304_compact_cylinder_neutral.DerivedAdjunctionUnit
import Submission.Obl.hs304_compact_cylinder_neutral.ConstantPullbackMate
import Submission.Obl.hs304_compact_cylinder_neutral.IntervalScalarUnit

set_option autoImplicit false
set_option backward.defeqAttrib.useBackward true
set_option backward.isDefEq.respectTransparency false

namespace Submission.Obl.hs304_compact_cylinder_neutral

open CategoryTheory CategoryTheory.Limits
open Submission.Lib.HS304SheafWitt
open Submission.Lib.HS304DerivedSheaves
open scoped Submission.Lib.HS304DerivedSheaves

noncomputable section

local instance scalarAdjunctionDerived (X : TopCat.{0}) : HasDerivedCategory (RealSheaf X) :=
  derivedChoice X
local instance scalarAdjunctionTriangulated (X : TopCat.{0}) :
    (testObjects X).IsTriangulated := testObjects_triangulated X

/-- Canonical scalar acyclicity makes the actual derived adjunction unit
invertible on the constant object. This uses the fixed derived adjunction. -/
theorem derivedConstant_unit_isIso {X Y : TopCat.{0}} (f : X ⟶ Y)
    [IsIso (constantPushMap f)] [IsIso (canonicalConstantPush f)] :
    IsIso ((derivedPullbackPushforwardAdjunction (R := ℝ) f).unit.app
      (realConstantComplex Y)) := by
  let F := TopCat.Sheaf.pullback (ModuleCat ℝ) f
  let G := TopCat.Sheaf.pushforward (ModuleCat ℝ) f
  let adj := TopCat.Sheaf.pullbackPushforwardAdjunction (ModuleCat ℝ) f
  let K := singlePlusObject Y (realConstant Y)
  haveI : IsIso (singlePushUnit f (realConstant X)) := by
    apply (isIso_comp_left_iff
      ((DerivedCategory.Plus.singleFunctor (RealSheaf Y) 0).map (constantPushMap f)) _).mp
    exact inferInstanceAs (IsIso (canonicalConstantPush f))
  have hU : IsIso (G.rightDerivedFunctorPlusUnit.app
      (singlePlusObject X (realConstant X))) := by
    have h : IsIso (singlePushUnit f (realConstant X)) := inferInstance
    dsimp only [singlePushUnit] at h
    have h₁ := (isIso_comp_left_iff (singlePlusComparison Y _).inv _).mp h
    have h₂ := (isIso_comp_left_iff
      (DerivedCategory.Plus.Q.map (mapSingleComparison f (realConstant X)).inv) _).mp h₁
    exact (isIso_comp_right_iff _ ((derivedPush f).map
      (singlePlusComparison X (realConstant X)).hom)).mp h₂
  let eF : F.mapCochainComplexPlus.obj K ≅
      singlePlusObject X (F.obj (realConstant Y)) :=
    (CochainComplex.Plus.ι (RealSheaf X)).preimageIso
      ((HomologicalComplex.singleMapHomologicalComplex F (ComplexShape.up ℤ) 0).app
        (realConstant Y))
  let eC : singlePlusObject X (F.obj (realConstant Y)) ≅
      singlePlusObject X (realConstant X) :=
    (CochainComplex.Plus.ι (RealSheaf X)).preimageIso
      ((CochainComplex.singleFunctor (RealSheaf X) 0).mapIso
        (Submission.Obl.hs304_verdier_core_stability.constantPullbackIso f))
  let e := eF ≪≫ eC
  haveI : IsIso (G.rightDerivedFunctorPlusUnit.app (F.mapCochainComplexPlus.obj K)) :=
    (NatTrans.isIso_app_iff_of_iso G.rightDerivedFunctorPlusUnit e).mpr hU
  haveI : IsIso (adj.unit.app (realConstant Y)) :=
    constantPullback_unit_isIso_of_constantPush f
  haveI : IsIso ((cochainPlusAdjunction adj).unit.app K) :=
    cochainPlusAdjunction_unit_single_isIso adj (realConstant Y)
  exact exactDerivedAdjunction_unit_isIso_of_cochain adj K

/-- For a connected nonempty source the only scalar input needed for
the actual adjunction unit is the fixed canonical derived constant map. -/
theorem pointConstant_unit_isIso {X : TopCat.{0}} [PreconnectedSpace X] [Nonempty X]
    (q : X ⟶ TestSpace.point.top) [IsIso (canonicalConstantPush q)] :
    IsIso ((derivedPullbackPushforwardAdjunction (R := ℝ) q).unit.app
      (realConstantComplex TestSpace.point.top)) := by
  haveI := constantPushMap_isIso_of_preconnected q
  exact derivedConstant_unit_isIso q

/-- The normalized point and one-ball fields, together with the specified
actual pushes, imply the actual scalar interval adjunction unit is an iso. -/
theorem normalizedIntervalScalarUnit
    (q : TopCat.of unitInterval ⟶ TestSpace.point.top)
    (DB : Duality (TestCategory (TestSpace.closedBall 1).top))
    (DP : Duality (TestCategory TestSpace.point.top))
    (F : ∀ p : (TestSpace.closedBall 1).top ⟶ TestSpace.point.top, DualityFunctor DB DP)
    (α : ∀ p : (TestSpace.closedBall 1).top ⟶ TestSpace.point.top,
      (F p).functor ⋙ testInclusion TestSpace.point.top ≅
        testInclusion (TestSpace.closedBall 1).top ⋙ derivedPush p)
    (x : TestCategory TestSpace.point.top)
    (xi : x.obj ≅ realConstantComplex TestSpace.point.top)
    (d : ℤ) (xd : DP.obj x ≅ x⟦-d⟧)
    (B : TestCategory (TestSpace.closedBall 1).top)
    (bi : B.obj ≅ realConstantComplex (TestSpace.closedBall 1).top)
    (hc : ∀ s : ℤ, s ≠ d - 1 →
      IsZero (cohomologySheaf (TestSpace.closedBall 1).top (DB.obj B).obj s))
    (hi : Nonempty (onBallInterior 1
      (cohomologySheaf (TestSpace.closedBall 1).top (DB.obj B).obj (d - 1)) ≅
        onBallInterior 1 (realConstant (TestSpace.closedBall 1).top)))
    (hb : ∀ z : (TestSpace.closedBall 1).top,
      z.val ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin 1)) 1 →
      IsZero (sheafStalk (TestSpace.closedBall 1).top
        (cohomologySheaf (TestSpace.closedBall 1).top (DB.obj B).obj (d - 1)) z)) :
    IsIso ((derivedPullbackPushforwardAdjunction (R := ℝ) q).unit.app
      (realConstantComplex TestSpace.point.top)) := by
  haveI : IsIso (canonicalConstantPush q) :=
    interval_canonicalConstantPush_isIso_of_ballOne q (fun p r hr =>
      ballOne_constantPointImage_cohomology_zero p DB DP (F p) (α p)
        x xi d xd B bi hc hi hb r hr)
  exact pointConstant_unit_isIso q

end
end Submission.Obl.hs304_compact_cylinder_neutral
