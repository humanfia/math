import Submission.Lib.HS304CharacterGeometry.Basic
import Submission.Obl.hs304_local_dual_stalk_costalk_zero.ConstantCohomology
import Mathlib.Analysis.Normed.Module.Connected

set_option autoImplicit false
set_option backward.defeqAttrib.useBackward true
set_option backward.isDefEq.respectTransparency false

namespace Submission.Obl.hs304_compact_character_class_covariance

open CategoryTheory
open Submission.Lib.HS304SheafWitt

noncomputable section

local instance sphereConstantChoice (X : TopCat.{0}) :
    HasDerivedCategory.{1} (RealSheaf X) := derivedChoice X
local instance sphereConstantTriangulated (X : TopCat.{0}) :
    (testObjects X).IsTriangulated := testObjects_triangulated X

/-- The source sphere of the frozen geometry is connected. -/
theorem sourceSphere_preconnected (j : ℕ) :
    PreconnectedSpace (TestSpace.sphere (2 * j + 3)).top := by
  change PreconnectedSpace ↥(Metric.sphere
    (0 : EuclideanSpace ℝ (Fin ((2 * j + 3) + 1))) 1)
  apply isPreconnected_iff_preconnectedSpace.mp
  apply isPreconnected_sphere
  apply Module.one_lt_rank_of_one_lt_finrank
  rw [finrank_euclideanSpace_fin]
  omega

/-- The given native sphere orientation supplies a native constant
single in every cohomology degree. -/
def shiftedOrientationSingleIso {j : ℕ} (T : Geometry j) (q : ℤ) :
    (testInclusion (TestSpace.sphere (2 * j + 3)).top).obj (T.orientation.obj⟦-q⟧) ≅
      (DerivedCategory.Plus.singleFunctor
        (RealSheaf (TestSpace.sphere (2 * j + 3)).top) q).obj
          (realConstant (TestSpace.sphere (2 * j + 3)).top) :=
  ((testInclusion (TestSpace.sphere (2 * j + 3)).top).commShiftIso (-q)).app
      T.orientation.obj ≪≫
    (shiftFunctor _ (-q)).mapIso T.orientationIso ≪≫
      Submission.Obl.hs304_local_dual_stalk_costalk_zero.shiftedConstantSingleIso _ q

end
end Submission.Obl.hs304_compact_character_class_covariance
