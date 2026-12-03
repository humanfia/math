import Submission.Obl.hs304_test_witt_localization.Assembly
import Submission.Obl.hs304_test_witt_localization.ExactnessAssembly
import Submission.Obl.hs304_test_witt_localization.Reduction.Geometry

set_option autoImplicit false
set_option backward.defeqAttrib.useBackward true

namespace Submission.Obl.hs304_test_witt_localization

open CategoryTheory CategoryTheory.Limits
open Submission.Lib.HS304SheafWitt Submission.Lib.HS304SphereWittInputs

noncomputable section

local instance formOperationsDerivedChoice (X : TopCat.{0}) :
    HasDerivedCategory (RealSheaf X) := derivedChoice X
local instance formOperationsTriangulated (X : TopCat.{0}) :
    (testObjects X).IsTriangulated := testObjects_triangulated X

/-- Apply the complete same-tree neutral lifting and surgery constructions to
the frozen actual quotient. Their integral assembly uses the accepted support
image and object-kernel theorems. -/
theorem quotient_exactness {j : ℕ} (T : Geometry j) (hgerm : GermLocalization T) :
    QuotientWittExactness T := by
  intro X U i hi hX C instCat instAdd instShift instZero instShiftAdd instTri instBiprods
    D hD F hF q hq
  letI := hF
  letI : Linear ℝ (TestCategory X.top) := testLinear X.top
  letI : Linear ℚ (TestCategory X.top) := Linear.ofRingMorphism
    ((Linear.toCatCenter ℝ (TestCategory X.top)).comp (algebraMap ℚ ℝ))
  letI := Submission.Obl.hs304_open_support_localization_kernel.openSupport_triangulated
    X U i hi
  exact ExactnessAssembly.exact_of_neutral_lift_and_reduction T hgerm X U i hi D hD F hF q hq
    (Submission.Obl.hs304_localization_neutral_form_lift.neutral_form_lift F (T.exact X) (openSupport X U i).trW)
    (Reduction.geometric_reduction T X U i hi F hF)

end
end Submission.Obl.hs304_test_witt_localization
