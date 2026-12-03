import Submission.Obl.hs304_ball_basis_compact_cohomology.SphereStep
import Submission.Obl.hs304_ball_basis_compact_cohomology.SphereFirstVanishing
import Submission.Obl.hs304_ball_basis_compact_cohomology.SphereCircle
import Submission.Obl.hs304_ball_basis_compact_cohomology.SphereZero
import Submission.Obl.hs304_ball_basis_compact_cohomology.SphereInduction
import Submission.Obl.hs304_ball_basis_compact_cohomology.InteriorAssembly

set_option autoImplicit false
set_option backward.defeqAttrib.useBackward true
set_option backward.isDefEq.respectTransparency false

namespace Submission.Obl.hs304_ball_basis_compact_cohomology

open CategoryTheory CategoryTheory.Limits
open Submission.Lib.HS304SheafWitt

noncomputable section

local instance sphereAssemblyDerivedChoice (X : TopCat.{0}) :
    HasDerivedCategory (RealSheaf X) := derivedChoice X

local instance sphereAssemblyPointSubsingleton : Subsingleton TestSpace.point.top := by
  constructor
  intro x y
  apply Subtype.ext
  exact (Set.mem_singleton_iff.mp x.property).trans (Set.mem_singleton_iff.mp y.property).symm
local instance sphereAssemblyPointT2 : T2Space TestSpace.point.top := by
  change T2Space ↥({0} : Set (EuclideanSpace ℝ (Fin 1)))
  infer_instance

/-- The actual cohomology object of the standard sphere at the specified point. -/
abbrev sphereCohomologyObject (n : ℕ) (r : ℤ) : RealSheaf TestSpace.point.top :=
  cohomologySheaf TestSpace.point.top
    ((derivedPush (toPoint (TestSpace.sphere n).top)).obj
      (realConstantComplex (TestSpace.sphere n).top)) r

/-- All full-interior values follow from the zero-sphere and degree-one
sphere base calculations; every higher-degree recurrence is already actual. -/
def compactInteriorValueIsoOfSphereBases
    (hzero : ∀ r : ℤ, 0 < r → IsZero (sphereCohomologyObject 0 r))
    (hone : ∀ n : ℕ, IsZero (sphereCohomologyObject (n + 2) 1))
    (hcircle : sphereCohomologyObject 1 1 ≅ realConstant TestSpace.point.top)
    (hcoker : cokernel (locallyConstantDirectUnit (toPoint (TestSpace.sphere 0).top)) ≅
      realConstant TestSpace.point.top) (n : ℕ) :
    compactInteriorValue n ≅ compactValue n := by
  apply compactInteriorValueIsoOfSphereCohomology
  · exact sphereVanishingOfRecurrence sphereCohomologyObject
      SphereCalculation.spherePositiveStep hzero hone
  · intro m hm
    cases m with
    | zero => omega
    | succ m =>
        exact sphereTopIsoOfRecurrence sphereCohomologyObject
          (realConstant TestSpace.point.top) SphereCalculation.spherePositiveStep hcircle m
  · exact hcoker


/-- The literal coefficient-one reduced zero-sphere map has one constant
coefficient sheaf as its cokernel. -/
def sphereZeroReducedCoefficientIso :
    cokernel (locallyConstantDirectUnit (toPoint (TestSpace.sphere 0).top)) ≅
      realConstant TestSpace.point.top :=
  SphereCalculation.sphereZeroLocallyConstantCokernelIso
    (toPoint (TestSpace.sphere 0).top) (locallyConstantDirectUnit _) (fun _ _ => rfl)

/-- The complete actual full-interior compact-support calculation, including
zero-dimensional balls and all positive dimensions. -/
def compactInteriorValueIso (n : ℕ) : compactInteriorValue n ≅ compactValue n :=
  compactInteriorValueIsoOfSphereBases
    (fun r hr => SphereCalculation.sphereZero_derivedCohomology_isZero
      (toPoint (TestSpace.sphere 0).top) r hr.ne')
    SphereCalculation.higherSphere_firstCohomologyIsZero
    (SphereCalculation.circleTopIsoOfZeroSphere sphereZeroReducedCoefficientIso)
    sphereZeroReducedCoefficientIso n

end
end Submission.Obl.hs304_ball_basis_compact_cohomology
