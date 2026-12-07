import Submission.Obl.hs304_local_ball_dual_interior_constant.ScalarDual
import Submission.Obl.hs304_local_orientation_underlying_normalization.ConstantScalars

set_option autoImplicit false
set_option backward.defeqAttrib.useBackward true
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace Submission.Obl.hs304_local_ball_dual_interior_constant

open CategoryTheory CategoryTheory.Limits
open Submission.Lib.HS304SheafWitt

noncomputable section

local instance scalarDualConstantDerivedChoice (X : TopCat.{0}) :
    HasDerivedCategory (RealSheaf X) := derivedChoice X
local instance scalarDualConstantSheafLinear (X : TopCat.{0}) : Linear ℝ (RealSheaf X) :=
  realSheafLinear X
local instance scalarDualConstantTriangulated {X : TestSpace} (L : LocalCategoryData X) :
    L.objects.IsTriangulated := L.triangulated

/-- The surviving cohomology sheaf of the dual of a literal constant model
has only scalar endomorphisms on a preconnected test space. -/
theorem constantDualCohomology_end_scalar
    {j : ℕ} {L : ∀ X : TestSpace, LocalCategoryData X} (M : LocalTheory j L)
    (X : TestSpace) [PreconnectedSpace X.top] (A : LocalCategory (L X))
    (eA : A.obj ≅ realConstantComplex X.top) (q : ℤ)
    (hc : ∀ r : ℤ, r ≠ q → IsZero (cohomologySheaf X.top ((M.duality X).obj A).obj r))
    (f : cohomologySheaf X.top ((M.duality X).obj A).obj q ⟶
      cohomologySheaf X.top ((M.duality X).obj A).obj q) :
    ∃ c : ℝ, f = c • 𝟙 _ :=
  concentratedDual_end_scalar M X A q hc
    (Submission.Obl.hs304_local_orientation_underlying_normalization.localConstant_end_scalar
      (L X) A eA) f

end
end Submission.Obl.hs304_local_ball_dual_interior_constant
