import Submission.Obl.hs304_open_support_witt_image
import Submission.Obl.hs304_sphere_unit_degree.SurgeryReduction

set_option autoImplicit false

namespace Submission.Obl.hs304_sphere_unit_degree

open Submission.Lib.HS304SheafWitt

noncomputable section

local instance supportedImageDerived (X : TopCat.{0}) : HasDerivedCategory (RealSheaf X) :=
  derivedChoice X
local instance supportedImageTestTriangulated (X : TopCat.{0}) :
    (testObjects X).IsTriangulated := testObjects_triangulated X

/-- Accepted supported-form descent supplies the exact image property
used by the split-germ detector. -/
theorem geometry_supportedFormImage {j : ℕ} (T : Geometry j) :
    SupportedFormImage T := by
  intro X U i hi
  exact Submission.hs304_open_support_witt_image j T
    (Submission.hs304_compact_source_germ_calculus j T) X U i hi

end

end Submission.Obl.hs304_sphere_unit_degree
