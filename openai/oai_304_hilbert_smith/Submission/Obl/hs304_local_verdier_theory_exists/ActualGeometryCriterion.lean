import Submission.Obl.hs304_local_verdier_theory_exists.ActualLocalAssemblySign
import Submission.Obl.hs304_local_verdier_theory_exists.GeometricModelInputBridge

/-! The frozen local-theory conclusion reduces to exactly two native geometric
object computations. All evaluations and finite bidualities are already fixed. -/

set_option autoImplicit false
set_option backward.defeqAttrib.useBackward true
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace Submission.Obl.hs304_local_verdier_theory_exists
open CategoryTheory CategoryTheory.Limits Opposite
open Submission.Lib.HS304SheafWitt
noncomputable section
local instance geometryCriterionDerived (X : TopCat.{0}) : HasDerivedCategory (RealSheaf X) := derivedChoice X

/-- Native closed-ball double-dual models and the one whole-Euclidean shifted
constant model suffice for the complete actual local theory. -/
theorem actualLocalTheoryOfNativeGeometricModels (j : ℕ)
    (hb : ∀ (X : TestSpace) (A : TestCategory X.top), ∃ a b : ℤ, ∀ r : ℤ,
      r < a ∨ b < r → IsZero (cohomologySheaf X.top A.obj r))
    (hball : ∀ n : ℕ,
      (((boundedRawDerivedCompactDual (TestSpace.closedBall n)).obj
        (op ((boundedRawDerivedCompactDual (TestSpace.closedBall n)).obj
          (op (actualBoundedConstant (TestSpace.closedBall n)))))).obj).obj ≅
            (realConstantComplex (TestSpace.closedBall n).top).obj)
    (hwhole : (((boundedRawDerivedCompactDual
        (TestSpace.euclideanOpen (2 * j + 3) ⊤)).obj
      (op (actualBoundedConstant (TestSpace.euclideanOpen (2 * j + 3) ⊤)))).obj).obj ≅
        (realConstantComplex (TestSpace.euclideanOpen (2 * j + 3) ⊤).top).obj⟦(2 * (j : ℤ) + 3)⟧) :
    ∃ L : ∀ X : TestSpace, LocalCategoryData X, Nonempty (LocalTheory j L) :=
  actualLocalTheory_of_ballReflexivity_and_wholeSelfDual j hb
    (fun n => actualNormalizedBallConstant_reflexive_of_native_double_model j n (hball n))
    (actualNormalizedFullConstantSelfdualOfNativeShiftedModel j _ hwhole)

end
end Submission.Obl.hs304_local_verdier_theory_exists
