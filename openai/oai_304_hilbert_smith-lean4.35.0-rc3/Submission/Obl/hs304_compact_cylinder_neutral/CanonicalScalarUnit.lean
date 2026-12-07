import Submission.Obl.hs304_compact_cylinder_neutral.DerivedZeroUnit
import Submission.Obl.hs304_compact_cylinder_neutral.ConnectedConstantPush
import Submission.Obl.hs304_compact_cylinder_neutral.ScalarBallOne

set_option autoImplicit false
set_option backward.defeqAttrib.useBackward true
set_option backward.isDefEq.respectTransparency false

namespace Submission.Obl.hs304_compact_cylinder_neutral

open CategoryTheory CategoryTheory.Limits TopologicalSpace
open Submission.Lib.HS304SheafWitt
open scoped Submission.Lib.HS304DerivedSheaves

noncomputable section

local instance canonicalScalarDerived (X : TopCat.{0}) : HasDerivedCategory (RealSheaf X) :=
  derivedChoice X
local instance canonicalScalarTriangulated (X : TopCat.{0}) : (testObjects X).IsTriangulated :=
  testObjects_triangulated X

/-- The native actual single-to-derived comparison is invertible in degree
zero, with its original canonical unit and all single-complex comparisons. -/
theorem singlePushUnit_isIso_homology_zero {X Y : TopCat.{0}} (f : X ⟶ Y)
    (A : RealSheaf X) :
    IsIso ((DerivedCategory.Plus.homologyFunctor (RealSheaf Y) 0).map (singlePushUnit f A)) := by
  let F := TopCat.Sheaf.pushforward (ModuleCat ℝ) f
  let H := DerivedCategory.Plus.homologyFunctor (RealSheaf Y) 0
  haveI : IsIso (H.map (F.rightDerivedFunctorPlusUnit.app (singlePlusObject X A))) :=
    rightDerivedUnit_isIso_homology_zero_single F A
  simp only [singlePushUnit, Functor.map_comp]
  infer_instance

/-- The canonical coefficient-one derived map is an isomorphism when a
connected source has scalar cohomology only in degree zero. -/
theorem canonicalConstantPush_isIso_of_cohomology_vanishing {X : TopCat.{0}}
    [PreconnectedSpace X] [Nonempty X] (q : X ⟶ TestSpace.point.top)
    (h : ∀ r : ℤ, r ≠ 0 → IsZero (cohomologySheaf TestSpace.point.top
      ((derivedPush q).obj (realConstantComplex X)) r)) :
    IsIso (canonicalConstantPush q) := by
  apply (DerivedCategory.Plus.isIso_iff _).mpr
  intro r
  by_cases hr : r = 0
  · subst r
    haveI : IsIso (constantPushMap q) := constantPushMap_isIso_of_preconnected q
    haveI := singlePushUnit_isIso_homology_zero q (realConstant X)
    simp only [canonicalConstantPush, Functor.map_comp]
    infer_instance
  · have hs : IsZero (cohomologySheaf TestSpace.point.top
        (realConstantComplex TestSpace.point.top) r) := by
      change IsZero ((DerivedCategory.Plus.homologyFunctor
        (RealSheaf TestSpace.point.top) r).obj
          ((DerivedCategory.Plus.singleFunctor (RealSheaf TestSpace.point.top) 0).obj
            (realConstant TestSpace.point.top)))
      rcases lt_or_gt_of_ne hr with hneg | hpos
      · exact DerivedCategory.Plus.isZero_homology_of_isGE _ 0 r hneg
      · exact DerivedCategory.Plus.isZero_homology_of_isLE _ 0 r hpos
    exact isIso_of_source_target_iso_zero _ hs.isoZero (h r hr).isoZero

/-- The scalar one-ball calculation includes the canonical coefficient-one
map itself, with no freely chosen rescaling or replacement by an arbitrary iso. -/
theorem ballOne_canonicalConstantPush_isIso
    (q : (TestSpace.closedBall 1).top ⟶ TestSpace.point.top)
    (DB : Duality (TestCategory (TestSpace.closedBall 1).top))
    (DP : Duality (TestCategory TestSpace.point.top))
    (F : DualityFunctor DB DP)
    (α : F.functor ⋙ testInclusion TestSpace.point.top ≅
      testInclusion (TestSpace.closedBall 1).top ⋙ derivedPush q)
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
    IsIso (canonicalConstantPush q) := by
  letI : PreconnectedSpace (TestSpace.closedBall 1).top := by
    change PreconnectedSpace ↥(Metric.closedBall (0 : EuclideanSpace ℝ (Fin 1)) 1)
    exact Subtype.preconnectedSpace
      (convex_closedBall (0 : EuclideanSpace ℝ (Fin 1)) 1).isPreconnected
  letI : Nonempty (TestSpace.closedBall 1).top := ⟨⟨0, by simp⟩⟩
  exact canonicalConstantPush_isIso_of_cohomology_vanishing q
    (ballOne_constantPointImage_cohomology_zero q DB DP F α x xi d xd B bi hc hi hb)

end
end Submission.Obl.hs304_compact_cylinder_neutral
