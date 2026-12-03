import Submission.Obl.hs304_local_verdier_theory_exists.GeometricDerivedBiduality
import Submission.Obl.hs304_local_verdier_theory_exists.AdditiveDescent

set_option autoImplicit false
set_option backward.defeqAttrib.useBackward true
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace Submission.Obl.hs304_local_verdier_theory_exists
open CategoryTheory
open Submission.Lib.HS304SheafWitt
noncomputable section

local instance geometricAdditiveChoice (X : TestSpace) : HasDerivedCategory (RealSheaf X.top) := derivedChoice X.top
local instance geometricAdditiveCoefficient (X : TestSpace) :
    (actualFlabbyBiduality X).functor.Additive := actualFlabbyBiduality_additive X

/-- The actual normalized weak dual is additive on the native bounded derived
category, with its original localization comparison and evaluation. -/
theorem actualNormalizedBoundedDerivedBiduality_additive (j : ℕ) (X : TestSpace) :
    (actualNormalizedBoundedDerivedBiduality j X).functor.Additive :=
  normalizedBoundedCoefficientBidualityOfUnshifted_additive
    (Geometric.flasqueSheaves ℝ X.top) (actualFlabbyBiduality X) j
    (fun F hF => @actualFlabby_contains_injectives X F hF)
    (actualFlabbyHomotopy_bounded X) (actualFlabbyHomotopy_denominators X)

end
end Submission.Obl.hs304_local_verdier_theory_exists
