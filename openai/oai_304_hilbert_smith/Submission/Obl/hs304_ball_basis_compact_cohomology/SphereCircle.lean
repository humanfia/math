import Submission.Obl.hs304_ball_basis_compact_cohomology.SphereStep
import Submission.Obl.hs304_ball_basis_compact_cohomology.SphereClosedCoverDegreeOne
import Submission.Obl.hs304_ball_basis_compact_cohomology.SphereDegreeZeroQuotient

set_option autoImplicit false
set_option backward.defeqAttrib.useBackward true
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace Submission.Obl.hs304_ball_basis_compact_cohomology.SphereCalculation

open CategoryTheory CategoryTheory.Limits TopologicalSpace
open Submission.Lib.HS304SheafWitt

noncomputable section

local instance sphereCircleDerivedChoice (X : TopCat.{0}) : HasDerivedCategory (RealSheaf X) :=
  derivedChoice X
local instance sphereCirclePointSubsingleton : Subsingleton TestSpace.point.top := by
  constructor
  intro x y
  apply Subtype.ext
  exact (Set.mem_singleton_iff.mp x.property).trans (Set.mem_singleton_iff.mp y.property).symm
local instance sphereCircleBallPreconnected : PreconnectedSpace (TestSpace.closedBall 1).top :=
  isPreconnected_iff_preconnectedSpace.mp
    (convex_closedBall (0 : EuclideanSpace ℝ (Fin 1)) 1).isPreconnected
local instance sphereCircleSphereT2 : T2Space (TestSpace.sphere 1).top := by
  change T2Space ↥(Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1)
  infer_instance

/-- The circle's actual top cohomology is the reduced ordinary coefficient
quotient of the zero-sphere, with no independent scalar choices. -/
def circleTopIsoOfZeroSphere
    (hcoker : cokernel (locallyConstantDirectUnit (toPoint (TestSpace.sphere 0).top)) ≅
      realConstant TestSpace.point.top) :
    cohomologySheaf TestSpace.point.top
      ((derivedPush (toPoint (TestSpace.sphere 1).top)).obj
        (realConstantComplex (TestSpace.sphere 1).top)) 1 ≅ realConstant TestSpace.point.top := by
  let q := toPoint (TestSpace.sphere 1).top
  let A := Cylinder.Hemispheres.upper 1
  let B := Cylinder.Hemispheres.lower 1
  let C := A ∩ B
  let eA := Cylinder.Hemispheres.upperHomeomorph 1
  let eB := Cylinder.Hemispheres.lowerHomeomorph 1
  let eC : (TestSpace.sphere 0).top ≃ₜ C := Cylinder.Hemispheres.equatorHomeomorph 1
  letI : PreconnectedSpace A := eA.surjective.denseRange.preconnectedSpace eA.continuous
  letI : PreconnectedSpace B := eB.surjective.denseRange.preconnectedSpace eB.continuous
  have hA : A.Nonempty := by
    let x := eA ⟨0, by simp⟩
    exact ⟨x.val, x.property⟩
  have hB : B.Nonempty := by
    let x := eB ⟨0, by simp⟩
    exact ⟨x.val, x.property⟩
  let H := DerivedCategory.Plus.homologyFunctor (RealSheaf TestSpace.point.top) 1
  let ea := derivedConstantHomeomorphIso eA (subsetInclusion A ≫ q)
  let eb := derivedConstantHomeomorphIso eB (subsetInclusion B ≫ q)
  have hzA : IsZero (cohomologySheaf TestSpace.point.top
      ((derivedPush (subsetInclusion A ≫ q)).obj (realConstantComplex (TopCat.of A))) 1) :=
    (closedBall_directImage_positiveCohomology 1 1 (by norm_num)).of_iso (H.mapIso ea).symm
  have hzB : IsZero (cohomologySheaf TestSpace.point.top
      ((derivedPush (subsetInclusion B ≫ q)).obj (realConstantComplex (TopCat.of B))) 1) :=
    (closedBall_directImage_positiveCohomology 1 1 (by norm_num)).of_iso (H.mapIso eb).symm
  exact (closedCoverFirstCohomologyIso q A B (Cylinder.Hemispheres.upper_closed 1)
      (Cylinder.Hemispheres.lower_closed 1) (Cylinder.Hemispheres.cover 1) hzA hzB).symm ≪≫
    connectedPatchesDifferenceCokernelIso q A B hA hB ≪≫
    (pointCoefficientCokernelHomeomorphIso eC).symm ≪≫ hcoker

end
end Submission.Obl.hs304_ball_basis_compact_cohomology.SphereCalculation
