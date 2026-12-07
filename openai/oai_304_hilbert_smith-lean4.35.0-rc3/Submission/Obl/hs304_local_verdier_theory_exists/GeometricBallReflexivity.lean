import Submission.Obl.hs304_local_verdier_theory_exists.Geometric.CompactDual.BallDoubleModel
import Submission.Obl.hs304_local_verdier_theory_exists.GeometricNativeConstants

set_option autoImplicit false
set_option backward.defeqAttrib.useBackward true
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace Submission.Obl.hs304_local_verdier_theory_exists
open CategoryTheory CategoryTheory.Limits Opposite
open Submission.Lib.HS304SheafWitt
noncomputable section

local instance geometricBallReflexiveChoice (X : TestSpace) :
    HasDerivedCategory (RealSheaf X.top) := derivedChoice X.top
local instance geometricBallReflexiveModules : HasDerivedCategory (ModuleCat.{0} ℝ) :=
  HasDerivedCategory.standard _

/-- The exact native double-dual model needed by the final local-theory
criterion, with the auxiliary module derived category chosen internally. -/
def actualBallNativeDoubleModel (n : ℕ) :
    (((boundedRawDerivedCompactDual (TestSpace.closedBall n)).obj
      (op ((boundedRawDerivedCompactDual (TestSpace.closedBall n)).obj
        (op (actualBoundedConstant (TestSpace.closedBall n)))))).obj).obj ≅
          (realConstantComplex (TestSpace.closedBall n).top).obj :=
  Geometric.rawDerivedRealBallConstantDoubleIso n

/-- Every literal constant closed ball is reflexive for the ORIGINAL
actual normalized geometric evaluation, in every dimension and normalization. -/
theorem actualNormalizedBallConstant_reflexive (j n : ℕ) :
    (actualNormalizedBoundedDerivedBiduality j (TestSpace.closedBall n)).reflexive
      ((boundedAmbientToFull (TestSpace.closedBall n).top).obj
        (actualBoundedConstant (TestSpace.closedBall n))) := by
  apply actualNormalizedBallConstant_reflexive_of_native_double_model j n
  exact actualBallNativeDoubleModel n

end
end Submission.Obl.hs304_local_verdier_theory_exists
