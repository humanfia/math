import Submission.Obl.hs304_regular_ball_middle_duality.Restriction
import Submission.Obl.hs304_regular_ball_middle_duality.MiddleTruncation

set_option autoImplicit false
set_option backward.defeqAttrib.useBackward true
set_option backward.isDefEq.respectTransparency false

namespace Submission.Obl.hs304_regular_ball_middle_duality

open CategoryTheory CategoryTheory.Limits TopologicalSpace
open Submission.Lib.HS304SheafWitt Submission.Lib.HS304MiddleDuality

noncomputable section

local instance testTransportDerivedChoice (X : TopCat.{0}) : HasDerivedCategory (RealSheaf X) := derivedChoice X
local instance testTransportTestTriangulated (X : TopCat.{0}) : (testObjects X).IsTriangulated := testObjects_triangulated X
local instance testTransportLocalTriangulated {X : TestSpace} (L : LocalCategoryData X) : L.objects.IsTriangulated :=
  L.triangulated

/-- The original test object's cohomology restricts to the actual cohomology
of its specified local restriction. -/
theorem testRestriction_regular {j : ℕ} (T : Geometry j)
    (U : TestSpace) (i : C(U.top, (TestSpace.sphere (2 * j + 3)).top))
    (hi : Topology.IsOpenEmbedding i)
    (A : TestCategory (TestSpace.sphere (2 * j + 3)).top)
    (hA : ∀ r : ℤ, FiniteConstant U.top
      ((openSheafRestriction i hi).obj (cohomologySheaf _ A.obj r))) :
    Regular U.top
      ((Submission.Lib.HS304RegularLocalWitt.restriction T U i hi).functor.obj A).obj := by
  intro r
  exact finiteConstant_of_iso ((testRestrictionHomologyIso T U i hi r).app A).symm (hA r)

/-- Local compatible middle duality transports to the exact global stalk
functor in the frozen theorem. -/
def testMiddleDualityFromRegular {j : ℕ} (T : Geometry j)
    (U : TestSpace) (i : C(U.top, (TestSpace.sphere (2 * j + 3)).top))
    (hi : Topology.IsOpenEmbedding i) (x : U.top)
    (M : MiddleDualityData (T.localTheory.duality U)
      (localMiddleStalkFunctor (T.localData U) x) (regularLocal (T.localData U))) :
    MiddleDualityData (T.duality (TestSpace.sphere (2 * j + 3)))
      ((testInclusion (TestSpace.sphere (2 * j + 3)).top ⋙
        DerivedCategory.Plus.homologyFunctor (RealSheaf (TestSpace.sphere (2 * j + 3)).top) 0) ⋙
          realStalkFunctor (TestSpace.sphere (2 * j + 3)).top (i x))
      (fun A => Regular U.top
        ((Submission.Lib.HS304RegularLocalWitt.restriction T U i hi).functor.obj A).obj) :=
  (M.pullback (Submission.Lib.HS304RegularLocalWitt.restriction T U i hi)
    (fun A B e hB => regular_of_iso ((localInclusion _).mapIso e).symm hB)).transportFunctor
      (testRestrictionStalkIso T U i hi x).symm

end
end Submission.Obl.hs304_regular_ball_middle_duality
