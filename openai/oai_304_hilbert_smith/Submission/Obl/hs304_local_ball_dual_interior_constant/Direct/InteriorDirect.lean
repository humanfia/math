-- Adapted from this LOT tree, obligation o181, session x0840, commit 71d1ec6dda1fe4ad4add4fc5f94e1ed4c35d99a3,
-- Submission/Obl/hs304_local_point_ball_models/InteriorDirect.lean. Original source credits are retained below.
import Submission.Obl.hs304_local_ball_dual_interior_constant.Direct.LocalLineAtlas
import Submission.Obl.hs304_local_ball_dual_interior_constant.Direct.InteriorStalkLine

/-!
# Direct interior constancy from the Euclidean origin calculation

The local-duality stalk comparison supplies the real lines; scalar rigidity
on the connected chart basis and the etale covering supply their gluing.
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true

open CategoryTheory CategoryTheory.Limits
open Submission.Lib.HS304SheafWitt
open scoped Submission.Lib.HS304SheafCharacters

namespace Submission.Obl.hs304_local_ball_dual_interior_constant.Direct

noncomputable section

local instance interiorDirectChoice (X : TopCat.{0}) :
    HasDerivedCategory (RealSheaf X) := derivedChoice X
local instance interiorDirectAmbientLinear (X : TopCat.{0}) :
    Linear ℝ (Ambient X) := ambientLinear X
local instance interiorDirectTriangulated {X : TestSpace} (L : LocalCategoryData X) :
    L.objects.IsTriangulated := L.triangulated

theorem ballInterior_constant_of_origin_costalk_line {j : ℕ}
    {L : ∀ X : TestSpace, LocalCategoryData X} (M : LocalTheory j L)
    (x : TestCategory TestSpace.point.top)
    (xi : x.obj ≅ realConstantComplex TestSpace.point.top)
    (xd : (M.duality TestSpace.point).obj ((coreToLocal (L TestSpace.point)).obj x) ≅
      ((coreToLocal (L TestSpace.point)).obj x)⟦-(2 * j + 3 : ℤ)⟧)
    (n : ℕ) (A : LocalCategory (L (TestSpace.closedBall n)))
    (ai : A.obj ≅ realConstantComplex (TestSpace.closedBall n).top)
    (hc : ∀ r : ℤ, r ≠ (2 * j + 3 : ℤ) - n → IsZero
      (cohomologySheaf (TestSpace.closedBall n).top
        ((M.duality (TestSpace.closedBall n)).obj A).obj r))
    (hn : ((derivedPush (TopCat.ofHom (ContinuousMap.const TestSpace.point.top
      (⟨0, trivial⟩ : (TestSpace.euclideanOpen n ⊤).top)))).obj
        (realConstantComplex TestSpace.point.top) ⟶
          (realConstantComplex (TestSpace.euclideanOpen n ⊤).top)⟦(n : ℤ)⟧) ≃ₗ[ℝ] ℝ) :
    Nonempty (onBallInterior n (cohomologySheaf (TestSpace.closedBall n).top
      ((M.duality (TestSpace.closedBall n)).obj A).obj ((2 * j + 3 : ℤ) - n)) ≅
      onBallInterior n (realConstant (TestSpace.closedBall n).top)) := by
  apply ballInterior_constant_of_line_stalks M n A ai ((2 * j + 3 : ℤ) - n) hc
  intro z hz
  exact ⟨ballInteriorDualStalkLine M x xi xd n A ai z hz hn⟩

end

end Submission.Obl.hs304_local_ball_dual_interior_constant.Direct
