import Submission.Lib.HS304SheafWitt
import Submission.Obl.hs304_ball_dual_constant_envelope.SingleTriangles

set_option autoImplicit false
set_option backward.defeqAttrib.useBackward true

namespace Submission.Obl.hs304_verdier_core_stability

open CategoryTheory CategoryTheory.Limits
open Submission.Lib.HS304SheafWitt

noncomputable section

local instance concentrationDerivedChoice (X : TopCat.{0}) : HasDerivedCategory (RealSheaf X) := derivedChoice X
local instance concentrationTestTriangulated (X : TopCat.{0}) : (testObjects X).IsTriangulated :=
  testObjects_triangulated X
local instance concentrationTestRetracts (X : TopCat.{0}) : (testObjects X).IsStableUnderRetracts := by
  dsimp [testObjects]
  infer_instance

/-- A derived object concentrated in a single degree is the actual cohomology
sheaf placed in that degree. -/
def concentratedIsoSingle (X : TopCat.{0}) (A : Ambient X) (r : ℤ)
    (hA : ∀ s : ℤ, s ≠ r → IsZero (cohomologySheaf X A s)) :
    A ≅ (DerivedCategory.Plus.singleFunctor (RealSheaf X) r).obj
      (cohomologySheaf X A r) :=
  Classical.choice
    (Submission.Obl.hs304_ball_dual_constant_envelope.plus_iso_single_of_homology A r hA)

/-- Concentration reduces thick core membership to degree-zero membership
of the surviving cohomology sheaf. -/
theorem test_of_concentrated (X : TopCat.{0}) (A : Ambient X) (r : ℤ)
    (hA : ∀ s : ℤ, s ≠ r → IsZero (cohomologySheaf X A s))
    (hH : testObjects X ((DerivedCategory.Plus.singleFunctor (RealSheaf X) 0).obj
      (cohomologySheaf X A r))) : testObjects X A := by
  apply (testObjects X).prop_of_iso (concentratedIsoSingle X A r hA).symm
  exact Submission.Obl.hs304_ball_dual_constant_envelope.prop_single_of_prop_single_zero
    (testObjects X) (cohomologySheaf X A r) r hH

end

end Submission.Obl.hs304_verdier_core_stability
