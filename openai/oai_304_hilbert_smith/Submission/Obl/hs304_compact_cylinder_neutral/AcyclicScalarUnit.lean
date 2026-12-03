import Submission.Obl.hs304_compact_cylinder_neutral.ScalarAdjunctionUnit
import Submission.Obl.hs304_compact_cylinder_neutral.PointImageCohomology
import Submission.Obl.hs304_closed_ball_constant_positive_acyclic.BallApplication
import Submission.Obl.hs304_closed_ball_constant_positive_acyclic.ResolutionZeros

set_option autoImplicit false
set_option backward.defeqAttrib.useBackward true
set_option backward.isDefEq.respectTransparency false

namespace Submission.Obl.hs304_compact_cylinder_neutral

open CategoryTheory CategoryTheory.Limits TopologicalSpace
open Submission.Lib.HS304SheafWitt
open Submission.Lib.HS304DerivedSheaves
open Submission.Obl.hs304_closed_ball_constant_positive_acyclic
open scoped Submission.Lib.HS304DerivedSheaves

noncomputable section

local instance acyclicScalarDerived (X : TopCat.{0}) : HasDerivedCategory (RealSheaf X) :=
  derivedChoice X

/-- Accepted closed-ball global primitives compute the actual scalar image
in every nonzero degree. No normalized duality data is required. -/
theorem ball_constantPointImage_cohomology_zero (n : ℕ)
    (q : (TestSpace.closedBall n).top ⟶ TestSpace.point.top) (r : ℤ) (hr : r ≠ 0) :
    IsZero (cohomologySheaf TestSpace.point.top
      ((derivedPush q).obj (realConstantComplex (TestSpace.closedBall n).top)) r) := by
  rcases lt_or_gt_of_ne hr with hneg | hpos
  · haveI : ((derivedPush q).obj
        (realConstantComplex (TestSpace.closedBall n).top)).IsGE 0 :=
      rightDerivedSingle_isGE_zero (TopCat.Sheaf.pushforward (ModuleCat ℝ) q)
        (realConstant (TestSpace.closedBall n).top)
    exact DerivedCategory.Plus.isZero_homology_of_isGE _ 0 r hneg
  · let I := injectiveResolution (realConstant (TestSpace.closedBall n).top)
    exact pointPush_single_cohomology_zero_of_primitives q _ I r
      (closed_ball_global_primitives n I
        (resolution_zeroCocyclesNearConnected _ I) r hpos)

/-- The actual coefficient-one derived map from any closed ball to the
specified point is invertible, using the accepted acyclicity theorem. -/
theorem ball_canonicalConstantPush_isIso (n : ℕ)
    (q : (TestSpace.closedBall n).top ⟶ TestSpace.point.top) :
    IsIso (canonicalConstantPush q) := by
  letI : PreconnectedSpace (TestSpace.closedBall n).top := by
    change PreconnectedSpace ↥(Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) 1)
    exact Subtype.preconnectedSpace
      (convex_closedBall (0 : EuclideanSpace ℝ (Fin n)) 1).isPreconnected
  letI : Nonempty (TestSpace.closedBall n).top := ⟨⟨0, by simp⟩⟩
  exact canonicalConstantPush_isIso_of_cohomology_vanishing q
    (ball_constantPointImage_cohomology_zero n q)

/-- The literal scalar interval projection has invertible actual derived
adjunction unit, independently of all normalized duality models. -/
theorem intervalScalarUnit (q : TopCat.of unitInterval ⟶ TestSpace.point.top) :
    IsIso ((derivedPullbackPushforwardAdjunction (R := ℝ) q).unit.app
      (realConstantComplex TestSpace.point.top)) := by
  haveI : IsIso (canonicalConstantPush q) :=
    interval_canonicalConstantPush_isIso_of_ballOne q
      (fun p => ball_constantPointImage_cohomology_zero 1 p)
  exact pointConstant_unit_isIso q

end
end Submission.Obl.hs304_compact_cylinder_neutral
