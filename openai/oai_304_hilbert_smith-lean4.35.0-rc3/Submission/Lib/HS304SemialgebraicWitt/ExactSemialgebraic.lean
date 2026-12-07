-- Adapted from: here:o173
-- Native and semialgebraic category/presentation proofs developed by x0633.
import Submission.Lib.HS304SemialgebraicWitt.RestrictedWitt
import Submission.Lib.HS304SemialgebraicWitt.ExactFunctor

set_option autoImplicit false
set_option backward.defeqAttrib.useBackward true
set_option backward.isDefEq.respectTransparency false

namespace Submission.Lib.HS304SemialgebraicWitt

open CategoryTheory
open Submission.Lib.HS304SheafWitt Submission.Lib.HS304SphereWittInputs

noncomputable section

local instance exactSemialgebraicDerived (X : TopCat.{0}) : HasDerivedCategory (RealSheaf X) := derivedChoice X
local instance exactSemialgebraicTestTriangulated (X : TopCat.{0}) : (testObjects X).IsTriangulated :=
  testObjects_triangulated X
local instance exactSemialgebraicTriangulated {j : ℕ} (T : Geometry j) : (semialgebraicTestObjects T).IsTriangulated :=
  semialgebraicTestObjects_triangulated T

/-- The actual restricted duality inherits exactness and its full bidual
connecting square from the supplied geometric duality. -/
theorem semialgebraicDuality_isExact {j : ℕ} (T : Geometry j) (h : SemialgebraicDuality T) :
    (semialgebraicDuality T h).IsExact := by
  let F := semialgebraicExactInclusion T h
  letI : F.functor.Full := inferInstanceAs ((semialgebraicTestObjects T).ι.Full)
  letI : F.functor.Faithful := inferInstanceAs ((semialgebraicTestObjects T).ι.Faithful)
  exact native_exact_of_full_faithful F (T.exact _)

end
end Submission.Lib.HS304SemialgebraicWitt
