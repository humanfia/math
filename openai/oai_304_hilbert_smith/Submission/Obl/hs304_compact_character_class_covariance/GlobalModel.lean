import Submission.Obl.hs304_compact_character_class_covariance.LocalModel
import Submission.Obl.hs304_compact_character_class_covariance.NativeComposition
import Submission.Obl.hs304_compact_character_class_covariance.Canonical.CharacterModelPostcomposition
import Submission.Lib.HS304CharacterGeometry.Model
import Submission.Obl.hs304_compact_source_germ_calculus.Bookkeeping

set_option autoImplicit false
set_option backward.defeqAttrib.useBackward true
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option linter.style.haveILetI false
set_option maxHeartbeats 1000000

namespace Submission.Obl.hs304_compact_character_class_covariance

open CategoryTheory CategoryTheory.Limits
open Submission.Lib.HS304SheafWitt Submission.Lib.HS304CharacterGeometry
open Submission.Lib.HS304DerivedSheaves
open Submission.Obl.hs304_compact_source_germ_calculus
open Canonical.CharacterModels
open scoped Submission.Lib.HS304DerivedSheaves

noncomputable section

local instance globalModelDerived (X : TopCat.{0}) :
    HasDerivedCategory (RealSheaf X) := derivedChoice X
local instance globalModelTests (X : TopCat.{0}) :
    (testObjects X).IsTriangulated := testObjects_triangulated X
local instance globalModelLocal {X : TestSpace} (L : LocalCategoryData X) :
    L.objects.IsTriangulated := L.triangulated

variable {j p : ℕ} [Fact p.Prime] (T : Geometry j) (C : Chart j p)
  [IsIso (planeCoefficientMap T)]

/-- The fixed total coefficient comparison already exists before puncturing. -/
def globalTotalAmbientIso (X : TestSpace) (t : C(C.Orbit, X.top)) :
    (testInclusion X.top).obj (totalForm T C X t).obj ≅
      (derivedPush (TopCat.ofHom (C.testMap X t))).obj
        (Chart.coefficient (TestSpace.sphere (2 * j + 3)).top) :=
  (T.underlyingPush (TestSpace.sphere (2 * j + 3)) X (C.testMap X t)).app (spherePlane T).obj ≪≫
    (derivedPush (TopCat.ofHom (C.testMap X t))).mapIso (asIso (planeCoefficientMap T))

/-- A global morphism whose local inverse defines the canonical projectors. -/
def globalModelMap (X : TestSpace) (t : C(C.Orbit, X.top)) :
    C.orbitObject X t ⟶ (testInclusion X.top).obj (totalForm T C X t).obj :=
  (C.orbitComparison X t ≫ C.collapseComparison X t) ≫ (globalTotalAmbientIso T C X t).inv

theorem totalAmbientIso_global (X : TestSpace) (t : C(C.Orbit, X.top)) :
    totalAmbientIso T C X t =
      restrictedAmbientIso T X (t C.infinity) (totalForm T C X t) ≪≫
        (restriction T X (t C.infinity)).mapIso (globalTotalAmbientIso T C X t) := by
  apply Iso.ext
  simp only [totalAmbientIso, globalTotalAmbientIso, Functor.mapIso_trans, Iso.trans_hom,
    Category.assoc]

theorem globalModelMap_puncture_isIso (X : TestSpace) (t : C(C.Orbit, X.top))
    [IsIso C.orbitUnit] [IsIso (C.kappa T X t)] :
    IsIso ((restriction T X (t C.infinity)).map (globalModelMap T C X t)) := by
  haveI := modelComparison_isIso T C X t
  dsimp only [globalModelMap]
  rw [Functor.map_comp, Functor.map_comp]
  change IsIso (C.modelComparison T X t ≫
    (restriction T X (t C.infinity)).map (globalTotalAmbientIso T C X t).inv)
  infer_instance

/-- Canonical postcomposition at the total native ambient objects. -/
def globalTotalPushIso (X Y : TestSpace) (t : C(C.Orbit, X.top)) (g : C(X.top, Y.top)) :
    (derivedPush (TopCat.ofHom g)).obj ((testInclusion X.top).obj (totalForm T C X t).obj) ≅
      (testInclusion Y.top).obj (totalForm T C Y (g.comp t)).obj :=
  (derivedPush (TopCat.ofHom g)).mapIso (globalTotalAmbientIso T C X t) ≪≫
    (derivedPushforwardCompIso ℝ (TopCat.ofHom (C.testMap X t)) (TopCat.ofHom g)).symm.app
      (Chart.coefficient (TestSpace.sphere (2 * j + 3)).top) ≪≫
    (globalTotalAmbientIso T C Y (g.comp t)).symm

theorem globalModelMap_postcompose (X Y : TestSpace) (t : C(C.Orbit, X.top))
    (g : C(X.top, Y.top)) :
    (derivedPush (TopCat.ofHom g)).map (globalModelMap T C X t) ≫
        (globalTotalPushIso T C X Y t g).hom =
      (derivedPushforwardCompIso ℝ (TopCat.ofHom t) (TopCat.ofHom g)).inv.app
          ((DerivedCategory.Plus.singleFunctor (RealSheaf (TopCat.of C.Orbit)) 0).obj
            C.orbitCoefficient) ≫ globalModelMap T C Y (g.comp t) := by
  exact LocalModel.postcompose_model_map (derivedPush (TopCat.ofHom g))
    (C.orbitComparison X t ≫ C.collapseComparison X t)
    (C.orbitComparison Y (g.comp t) ≫ C.collapseComparison Y (g.comp t))
    ((derivedPushforwardCompIso ℝ (TopCat.ofHom (C.testMap X t)) (TopCat.ofHom g)).symm.app
      (Chart.coefficient (TestSpace.sphere (2 * j + 3)).top))
    ((derivedPushforwardCompIso ℝ (TopCat.ofHom t) (TopCat.ofHom g)).symm.app
      ((DerivedCategory.Plus.singleFunctor (RealSheaf (TopCat.of C.Orbit)) 0).obj
        C.orbitCoefficient))
    (globalTotalAmbientIso T C X t) (globalTotalAmbientIso T C Y (g.comp t))
    (orbitCollapseComparison_postcompose C X Y t g)

end
end Submission.Obl.hs304_compact_character_class_covariance
