import Submission.Lib.HS304RegularLocalWitt
import Submission.Lib.HS304MiddleDuality
import Submission.Obl.hs304_verdier_sphere_line.ConstantRestriction

set_option autoImplicit false
set_option backward.defeqAttrib.useBackward true

namespace Submission.Obl.hs304_regular_local_witt_signature

open CategoryTheory CategoryTheory.Limits
open Submission.Lib.HS304SheafWitt Submission.Lib.HS304RegularLocalWitt
open Submission.Lib.HS304MiddleDuality

noncomputable section

local instance orientationDerivedChoice (X : TopCat.{0}) : HasDerivedCategory (RealSheaf X) := derivedChoice X
local instance orientationTestTriangulated (X : TopCat.{0}) : (testObjects X).IsTriangulated :=
  testObjects_triangulated X
local instance orientationLocalTriangulated {X : TestSpace} (L : LocalCategoryData X) : L.objects.IsTriangulated :=
  L.triangulated

variable {j : ℕ} (T : Geometry j) (U : TestSpace)
  (i : C(U.top, (TestSpace.sphere (2 * j + 3)).top))
  (hi : Topology.IsOpenEmbedding i)

/-- The actual restricted orientation has the constant real line as its
underlying ambient object. All comparisons come from the supplied geometry. -/
def restrictedOrientationIso :
    ((restriction T U i hi).mapForm T.orientation).obj.obj ≅
      realConstantComplex U.top := by
  let X := TestSpace.sphere (2 * j + 3)
  let R := T.localTheory.ambientRestriction X U i hi
  let e : ((T.inclusionDuality X).functor.obj T.orientation.obj).obj ≅
      realConstantComplex X.top :=
    (localInclusion (T.localData X)).mapIso
      ((T.inclusionUnderlying X).app T.orientation.obj) ≪≫ T.orientationIso
  exact (T.localTheory.restrictionUnderlying X U i hi).app
      ((T.inclusionDuality X).functor.obj T.orientation.obj) ≪≫
    R.functor.mapIso e ≪≫
    Submission.Obl.hs304_verdier_sphere_line.restrictionConstantIso i hi R

/-- The actual middle stalk of every restricted orientation is one real line. -/
def restrictedOrientationStalkIso (x : U.top) :
    (localMiddleStalkFunctor (T.localData U) x).obj
      ((restriction T U i hi).mapForm T.orientation).obj ≅ ModuleCat.of ℝ ℝ :=
  (DerivedCategory.Plus.homologyFunctor (RealSheaf U.top) 0 ⋙
      realStalkFunctor U.top x).mapIso (restrictedOrientationIso T U i hi) ≪≫
    (constantCoefficientComplexStalkIso U.top x).app (ModuleCat.of ℝ ℝ)

theorem restrictedOrientation_finrank (x : U.top) :
    Module.finrank ℝ ((localMiddleStalkFunctor (T.localData U) x).obj
      ((restriction T U i hi).mapForm T.orientation).obj) = 1 := by
  simpa using (restrictedOrientationStalkIso T U i hi x).toLinearEquiv.finrank_eq

end
end Submission.Obl.hs304_regular_local_witt_signature
