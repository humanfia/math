import Submission.Obl.hs304_regular_ball_middle_duality.CoreConstants
import Submission.Obl.hs304_regular_ball_middle_duality.ConstantFull

set_option autoImplicit false
set_option backward.defeqAttrib.useBackward true

/-!
Perfect middle duality for the specified finite constants on a connected
Euclidean open set, at any of its points: the local stalk of degree-zero
cohomology, the actual local duality, `finiteDualComparison` and
`finiteBidualCoherence`.
-/

namespace Submission.Obl.hs304_regular_ball_middle_duality

open CategoryTheory TopologicalSpace
open Submission.Lib.HS304SheafWitt Submission.Lib.HS304MiddleDuality

noncomputable section

local instance localCoreDerivedChoice (X : TopCat.{0}) : HasDerivedCategory (RealSheaf X) :=
  derivedChoice X
local instance localCoreTriangulated {X : TestSpace} (L : LocalCategoryData X) :
    L.objects.IsTriangulated := L.triangulated

/-- The finite constants of a local theory on a connected open set. -/
def localConstantCore {j : ℕ} {L : ∀ X : TestSpace, LocalCategoryData X}
    (M : LocalTheory j L) (U : Opens (EuclideanSpace ℝ (Fin (2 * j + 3))))
    [PreconnectedSpace U] (x₀ : (TestSpace.euclideanOpen (2 * j + 3) U).top) :
    ConstantCore (M.duality (TestSpace.euclideanOpen (2 * j + 3) U))
      (localMiddleStalkFunctor (L (TestSpace.euclideanOpen (2 * j + 3) U)) x₀)
      (M.finiteConstants U) where
  full := finiteConstants_map_surjective M U x₀
  stalk := finiteConstantsMiddleStalkIso M U x₀
  dual := M.finiteDualComparison U
  bidual := M.finiteBidualCoherence U

/-- Perfect middle duality on all local objects isomorphic to finite constants. -/
def localConstantDuality {j : ℕ} {L : ∀ X : TestSpace, LocalCategoryData X}
    (M : LocalTheory j L) (U : Opens (EuclideanSpace ℝ (Fin (2 * j + 3))))
    [PreconnectedSpace U] (x₀ : (TestSpace.euclideanOpen (2 * j + 3) U).top) :
    MiddleDualityData (M.duality (TestSpace.euclideanOpen (2 * j + 3) U))
      (localMiddleStalkFunctor (L (TestSpace.euclideanOpen (2 * j + 3) U)) x₀)
      (constantObjects (M.finiteConstants U)) :=
  (localConstantCore M U x₀).middleDualityData

end

end Submission.Obl.hs304_regular_ball_middle_duality
