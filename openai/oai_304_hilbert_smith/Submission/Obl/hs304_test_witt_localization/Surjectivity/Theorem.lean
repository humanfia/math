-- The actual form-lift construction is adapted from same-tree o186/x0833;
-- its original credits and exact source commit are retained in the imported files.
import Submission.Obl.hs304_test_witt_localization.Surjectivity.FormLiftGeometry
import Submission.Obl.hs304_test_witt_localization.Assembly
import Submission.Obl.hs304_test_witt_localization.FormLift

set_option autoImplicit false

namespace Submission.Obl.hs304_test_witt_localization.Surjectivity

open CategoryTheory CategoryTheory.Limits
open Submission.Lib.HS304SheafWitt Submission.Lib.HS304SphereWittInputs

noncomputable section

local instance surjectivityTheoremDerivedChoice (X : TopCat.{0}) :
    HasDerivedCategory (RealSheaf X) := derivedChoice X
local instance surjectivityTheoremTriangulated (X : TopCat.{0}) :
    (testObjects X).IsTriangulated := testObjects_triangulated X

/-- Actual form lifting gives integral surjectivity for every specified native
class map, without neighboring push-composition or identity assumptions. -/
theorem quotient_surjectivity {j : ℕ} (T : Geometry j) (hgerm : GermLocalization T) :
    Submission.Obl.hs304_test_witt_localization.QuotientWittSurjectivity T := by
  intro X U i hi hX C instCat instAdd instShift instZero instShiftAdd instTri instBiprods
    D hD F hF q hq hnonempty hcontractible
  letI := hnonempty
  letI := hcontractible
  apply Submission.Obl.hs304_test_witt_localization.nativeWitt_surjective_of_classes q
  intro B
  obtain ⟨Q, ⟨e⟩⟩ := exists_form_lift_geometry j T hgerm X U i hi C D hD F hF B
  exact ⟨wittClass (T.duality X) Q, (hq Q).trans
    (Submission.Obl.hs304_test_witt_localization.nativeWittClass_isometry e).symm⟩

end
end Submission.Obl.hs304_test_witt_localization.Surjectivity
