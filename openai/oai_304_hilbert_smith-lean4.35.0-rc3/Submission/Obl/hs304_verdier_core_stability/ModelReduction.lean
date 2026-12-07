import Submission.Obl.hs304_verdier_core_stability.BallReduction
import Submission.Obl.hs304_verdier_core_stability.Concentration

set_option autoImplicit false
set_option backward.defeqAttrib.useBackward true

namespace Submission.Obl.hs304_verdier_core_stability

open CategoryTheory CategoryTheory.Limits
open Submission.Lib.HS304SheafWitt

noncomputable section

local instance modelReductionDerivedChoice (X : TopCat.{0}) : HasDerivedCategory (RealSheaf X) := derivedChoice X
local instance modelReductionTestTriangulated (X : TopCat.{0}) : (testObjects X).IsTriangulated :=
  testObjects_triangulated X
local instance modelReductionLocalTriangulated {X : TestSpace} (L : LocalCategoryData X) : L.objects.IsTriangulated :=
  L.triangulated

/-- The exact categorical assembly of the two geometric statements: closed
balls generate compact polyhedral images, and their relative constant sheaves
are compact-source objects. -/
theorem core_stability_of_ball_calculations
    (hspan : ∀ X : TestSpace, generators X.top ≤ (ballImages X.top).triangEnvelope)
    (hrelative : ∀ (n : ℕ) (F : RealSheaf (TestSpace.closedBall n).top),
      Nonempty (onBallInterior n F ≅ onBallInterior n (realConstant _)) →
      (∀ z : (TestSpace.closedBall n).top,
        z.val ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1 →
        IsZero (sheafStalk _ F z)) →
      testObjects _ ((DerivedCategory.Plus.singleFunctor (RealSheaf _) 0).obj F))
    {j : ℕ} (L : ∀ X : TestSpace, LocalCategoryData X) (M : LocalTheory j L)
    (v : ∀ n : ℕ, TestCategory (TestSpace.closedBall n).top)
    (vIso : ∀ n : ℕ, (v n).obj ≅ realConstantComplex (TestSpace.closedBall n).top)
    (hc : ∀ (n : ℕ) (r : ℤ), r ≠ (2 * j + 3 : ℤ) - n →
      IsZero (cohomologySheaf _ ((M.duality (TestSpace.closedBall n)).obj
        ((coreToLocal (L (TestSpace.closedBall n))).obj (v n))).obj r))
    (hi : ∀ n : ℕ, Nonempty (onBallInterior n
      (cohomologySheaf _ ((M.duality (TestSpace.closedBall n)).obj
        ((coreToLocal (L (TestSpace.closedBall n))).obj (v n))).obj
          ((2 * j + 3 : ℤ) - n)) ≅ onBallInterior n (realConstant _)))
    (hb : ∀ (n : ℕ) (z : (TestSpace.closedBall n).top),
      z.val ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1 →
      IsZero (sheafStalk _ (cohomologySheaf _
        ((M.duality (TestSpace.closedBall n)).obj
          ((coreToLocal (L (TestSpace.closedBall n))).obj (v n))).obj
            ((2 * j + 3 : ℤ) - n)) z))
    (X : TestSpace) (A : TestCategory X.top) :
    testObjects X.top ((M.duality X).obj ((coreToLocal (L X)).obj A)).obj := by
  apply core_stability_of_ball_images L M v vIso hspan _ X A
  intro n
  apply test_of_concentrated _ _ ((2 * j + 3 : ℤ) - n) (hc n)
  exact hrelative n _ (hi n) (hb n)

end

end Submission.Obl.hs304_verdier_core_stability
