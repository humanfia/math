import Submission.Lib.HS304RegularLocalWitt
import Submission.Lib.HS304SheetGeometry.Source
import Submission.Obl.hs304_verdier_sphere_line.ConstantRestriction

/-! Actual restriction of the specified finite constant coefficient objects. -/

set_option autoImplicit false
set_option backward.defeqAttrib.useBackward true
set_option backward.isDefEq.respectTransparency false

namespace Submission.Obl.hs304_regular_ball_global_form_normalization

open CategoryTheory TopologicalSpace
open Submission.Lib.HS304SheafWitt

noncomputable section

local instance finiteRestrictionDerived (X : TopCat.{0}) :
    HasDerivedCategory (RealSheaf X) := derivedChoice X
local instance finiteRestrictionTri {X : TestSpace} (L : LocalCategoryData X) :
    L.objects.IsTriangulated := L.triangulated

/-- The actual restriction of a specified finite constant object is the
specified object with the same coefficients on the smaller chart. -/
def finiteConstantRestrictionIso {j : ℕ} {L : ∀ X : TestSpace, LocalCategoryData X}
    (M : LocalTheory j L)
    (U V : Opens (EuclideanSpace ℝ (Fin (2 * j + 3))))
    (i : C((TestSpace.euclideanOpen (2 * j + 3) V).top,
      (TestSpace.euclideanOpen (2 * j + 3) U).top)) (hi : Topology.IsOpenEmbedding i)
    (W : FGModuleCat.{0} ℝ) :
    (M.restrict (TestSpace.euclideanOpen (2 * j + 3) U)
      (TestSpace.euclideanOpen (2 * j + 3) V) i hi).functor.obj
        ((M.finiteConstants U).obj W) ≅ (M.finiteConstants V).obj W := by
  let X := TestSpace.euclideanOpen (2 * j + 3) U
  let Y := TestSpace.euclideanOpen (2 * j + 3) V
  let R := M.ambientRestriction X Y i hi
  exact (localInclusion (L Y)).preimageIso
    ((M.restrictionUnderlying X Y i hi).app ((M.finiteConstants U).obj W) ≪≫
      R.functor.mapIso ((M.finiteConstantsUnderlying U).app W) ≪≫
      Submission.Obl.hs304_verdier_sphere_line.restrictionSingleIso i hi R _ ≪≫
      (DerivedCategory.Plus.singleFunctor (RealSheaf Y.top) 0).mapIso
        ((Submission.Lib.HS304SheetGeometry.openConstantIso ℝ (TopCat.ofHom i) hi).app
          ((forget₂ (FGModuleCat.{0} ℝ) (ModuleCat.{0} ℝ)).obj W)) ≪≫
      ((M.finiteConstantsUnderlying V).app W).symm)

end
end Submission.Obl.hs304_regular_ball_global_form_normalization
