import Submission.Obl.hs304_local_point_ball_models.InteriorTransport
import Submission.Obl.hs304_local_point_ball_models.StalkCostalkLinear

set_option autoImplicit false
set_option maxRecDepth 2500
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace Submission.Obl.hs304_local_point_ball_models

open CategoryTheory CategoryTheory.Limits
open Submission.Lib.HS304SheafWitt

noncomputable section

local instance interiorStalkChoice (X : TopCat.{0}) :
    HasDerivedCategory (RealSheaf X) := derivedChoice X
local instance interiorStalkAmbientLinear (X : TopCat.{0}) :
    Linear ℝ (Ambient X) := ambientLinear X
local instance interiorStalkLocalTriangulated {X : TestSpace} (D : LocalCategoryData X) :
    D.objects.IsTriangulated := D.triangulated

/-- The numerical full-Euclidean origin costalk gives every actual interior dual stalk.
The proof uses the local theory's open restrictions and a homeomorphism sending the
chosen point to the origin; no separate costalk excision theorem is required. -/
def ballInteriorDualStalkLine {j : ℕ} {L : ∀ X : TestSpace, LocalCategoryData X}
    (M : LocalTheory j L)
    (x : TestCategory TestSpace.point.top)
    (xi : x.obj ≅ realConstantComplex TestSpace.point.top)
    (xd : (M.duality TestSpace.point).obj ((coreToLocal (L TestSpace.point)).obj x) ≅
      ((coreToLocal (L TestSpace.point)).obj x)⟦-(2 * j + 3 : ℤ)⟧)
    (n : ℕ) (A : LocalCategory (L (TestSpace.closedBall n)))
    (ai : A.obj ≅ realConstantComplex (TestSpace.closedBall n).top)
    (z : (TestSpace.closedBall n).top) (hz : z.val ∈ Metric.ball 0 1)
    (hn : ((derivedPush (TopCat.ofHom (ContinuousMap.const TestSpace.point.top
      (⟨0, trivial⟩ : (TestSpace.euclideanOpen n ⊤).top)))).obj
        (realConstantComplex TestSpace.point.top) ⟶
          (realConstantComplex (TestSpace.euclideanOpen n ⊤).top)⟦(n : ℤ)⟧) ≃ₗ[ℝ] ℝ) :
    sheafStalk (TestSpace.closedBall n).top
      (cohomologySheaf (TestSpace.closedBall n).top ((M.duality (TestSpace.closedBall n)).obj A).obj
        ((2 * j + 3 : ℤ) - n)) z ≃ₗ[ℝ] ℝ := by
  let Y := TestSpace.euclideanOpen n ⊤
  let d : ℤ := 2 * j + 3
  let q : ℤ := d - n
  let data := ballInteriorEuclideanDualModel M n A ai z hz
  let C := data.1
  let ci := data.2.1
  let z₀ : Y.top := ⟨0, trivial⟩
  let eT : C.obj⟦d - q⟧ ≅ (realConstantComplex Y.top)⟦(n : ℤ)⟧ :=
    (shiftFunctor _ (d - q)).mapIso ci ≪≫
      eqToIso (congrArg (fun t : ℤ => (realConstantComplex Y.top)⟦t⟧)
        (by dsimp [d, q]; omega))
  let line := localDualStalkLineIsoOfCostalkLine M x xi xd Y C q z₀
    ((Linear.homCongr ℝ (Iso.refl _) eT).trans hn)
  exact (data.2.2 q).toLinearEquiv.trans line

end

end Submission.Obl.hs304_local_point_ball_models
