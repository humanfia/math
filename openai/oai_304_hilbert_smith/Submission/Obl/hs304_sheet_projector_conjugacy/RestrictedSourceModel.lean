import Submission.Obl.hs304_sheet_projector_conjugacy.SourceCoefficientModels
import Submission.Obl.hs304_sheet_projector_conjugacy.RestrictedCoefficientModel

set_option autoImplicit false
set_option backward.defeqAttrib.useBackward true
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 400000

namespace Submission.Obl.hs304_sheet_projector_conjugacy

open CategoryTheory CategoryTheory.Limits TopologicalSpace
open Submission.Lib.HS304SheafWitt Submission.Lib.HS304CharacterGeometry
open Submission.Lib.HS304TestTopology Submission.Lib.HS304SheafCharacters
open Submission.Lib.HS304SheetGeometry

noncomputable section

local instance restrictedSourceDerived (X : TopCat.{0}) :
    HasDerivedCategory (RealSheaf X) := derivedChoice X
local instance restrictedSourceTriangulated {X : TestSpace} (L : LocalCategoryData X) :
    L.objects.IsTriangulated := L.triangulated
local instance restrictedSourceCoreTriangulated (X : TopCat.{0}) :
    (testObjects X).IsTriangulated := testObjects_triangulated X

theorem restrictedRealLcIso_const_source (X : TopCat.{0}) (U : Opens X) (z : Circle) :
    (coefficientRestriction ℝ U).map
        ((constantSheaf (Opens.grothendieckTopology X) (ModuleCat.{0} ℝ)).map
          (complexPlaneScalarMap (z : ℂ))) ≫ (restrictedRealLcIso X U).hom =
      (restrictedRealLcIso X U).hom ≫
        sourceRealMultiplier (TopCat.of U) (LocallyConstant.const U z) :=
  restrictedRealLcIso_const X U z

/-- The source coefficient comparison formed by restricting the original
global real constant/locally-constant comparison. -/
def sourceRestrictedLcCoefficientIso {j : ℕ} (T : Geometry j)
    (U : Opens (TestSpace.sphere (2 * j + 3)).top) [IsIso (planeCoefficientMap T)] :
    (localInclusion (T.localData (openSpace (TestSpace.sphere (2 * j + 3)) U))).obj
        (sourceForm T U).obj ≅
      (DerivedCategory.Plus.singleFunctor (RealSheaf (TopCat.of U)) 0).obj
        (complexPlaneModuleSheaf (TopCat.of U)) :=
  sourceChangedCoefficientIso T U (restrictedRealLcIso (TestSpace.sphere (2 * j + 3)).top U)

theorem sourceRestrictedLcCoefficientIso_prefix {j : ℕ} (T : Geometry j)
    (U : Opens (TestSpace.sphere (2 * j + 3)).top) [IsIso (planeCoefficientMap T)] :
    sourceRestrictedLcCoefficientIso T U = sourceCoefficientPrefixIso T U ≪≫
      (DerivedCategory.Plus.singleFunctor (RealSheaf (TopCat.of U)) 0).mapIso
        (restrictedRealLcIso (TestSpace.sphere (2 * j + 3)).top U) :=
  sourceChangedCoefficientIso_prefix T U _

/-- The accepted literal source multiplier has exactly the coefficient
square in this restricted-global model. -/
theorem sourceCircleIso_restricted_lc_coefficient {j : ℕ} (T : Geometry j)
    (U : Opens (TestSpace.sphere (2 * j + 3)).top) [IsIso (planeCoefficientMap T)]
    (u : LocallyConstant U Circle) :
    (localInclusion (T.localData (openSpace (TestSpace.sphere (2 * j + 3)) U))).map
        (sourceCircleIso T U u).hom ≫ (sourceRestrictedLcCoefficientIso T U).hom =
      (sourceRestrictedLcCoefficientIso T U).hom ≫
        (DerivedCategory.Plus.singleFunctor (RealSheaf (TopCat.of U)) 0).map
          (sourceRealMultiplier (TopCat.of U) u) :=
  sourceCircleIso_changed_coefficient T U
    (restrictedRealLcIso (TestSpace.sphere (2 * j + 3)).top U)
    (restrictedRealLcIso_const_source (TestSpace.sphere (2 * j + 3)).top U) u

end
end Submission.Obl.hs304_sheet_projector_conjugacy
