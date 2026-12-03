import Submission.Obl.hs304_sheet_projector_conjugacy.SheetAmbientComparison
import Submission.Obl.hs304_sheet_projector_conjugacy.AmbientConjugacy
import Submission.Obl.hs304_sheet_projector_conjugacy.RestrictedSourceModel
import Submission.Obl.hs304_sheet_projector_conjugacy.FunctorPhaseTransport

set_option autoImplicit false
set_option backward.defeqAttrib.useBackward true
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1000000

namespace Submission.Obl.hs304_sheet_projector_conjugacy

open CategoryTheory CategoryTheory.Functor TopologicalSpace
open Submission.Lib.HS304SheafWitt Submission.Lib.HS304CharacterGeometry
open Submission.Lib.HS304TestTopology Submission.Lib.HS304SheetGeometry
open Submission.Lib.HS304DerivedSheaves
open scoped Submission.Lib.HS304DerivedSheaves

noncomputable section

local instance sheetCoefficientComparisonDerived (X : TopCat.{0}) :
    HasDerivedCategory (RealSheaf X) := derivedChoice X
local instance sheetCoefficientComparisonCoreTriangulated (X : TopCat.{0}) :
    (testObjects X).IsTriangulated := testObjects_triangulated X
local instance sheetCoefficientComparisonLocalTriangulated {X : TestSpace}
    (L : LocalCategoryData X) : L.objects.IsTriangulated := L.triangulated
local instance sheetCoefficientComparisonRestrictionAdditive {X : TopCat.{0}} (U : Opens X) :
    (topologicalRestriction ℝ U).Additive := ⟨by intros; rfl⟩

local instance sheetCoefficientComparisonRestrictionExact {X : TopCat.{0}} (U : Opens X) :
    (topologicalRestriction ℝ U).PreservesHomology :=
  openRestriction_exact ℝ (openInclusion U) (openInclusion_isOpenEmbedding U)

/-- The natural target comparison on the coefficient plane is the original
pinned form comparison followed by the cochain-pinned restriction comparison. -/
theorem sheetTargetAmbientIso_coefficient {j p : ℕ} [Fact p.Prime]
    (T : Geometry j) (C : Chart j p)
    (h : C(C.Orbit, (TestSpace.sphere (2 * j + 3)).top)) [IsIso (planeCoefficientMap T)] :
    (sheetTargetAmbientIso T C h).app (spherePlane T).obj ≪≫
        (derivedPush (TopCat.ofHom (C.testMap (TestSpace.sphere (2 * j + 3)) h)) ⋙
          (topologicalRestriction ℝ (puncturedOpen (TestSpace.sphere (2 * j + 3))
            (h C.infinity))).rightDerivedFunctorPlus).mapIso (asIso (planeCoefficientMap T)) =
      totalAmbientIso T C (TestSpace.sphere (2 * j + 3)) h ≪≫
        (puncturedRestrictionIso T (TestSpace.sphere (2 * j + 3)) (h C.infinity)).app
          ((derivedPush (TopCat.ofHom (C.testMap (TestSpace.sphere (2 * j + 3)) h))).obj
            (Chart.coefficient (TestSpace.sphere (2 * j + 3)).top)) := by
  let X := TestSpace.sphere (2 * j + 3)
  let b := h C.infinity
  let R := restriction T X b
  let F := derivedPush (TopCat.ofHom (C.testMap X h))
  let π := (T.underlyingPush X X (C.testMap X h)).app (spherePlane T).obj
  let p := (restrictedAmbientIso T X b (totalForm T C X h)).hom ≫ R.map π.hom
  have hn := congrArg (fun a => p ≫ a)
    ((puncturedRestrictionIso T X b).hom.naturality (F.map (planeCoefficientMap T)))
  apply Iso.ext
  simpa only [p, π, F, R, X, b, sheetTargetAmbientIso, nativeOpenPushAmbientIso,
    totalAmbientIso, restrictedAmbientIso, puncturedRestrictionIso,
    Iso.trans_hom, Iso.app_hom, NatTrans.comp_app, Functor.mapIso_hom,
    isoWhiskerLeft_hom, isoWhiskerRight_hom, whiskerLeft_app, whiskerRight_app,
    Functor.comp_map, Functor.comp_obj, Functor.map_comp, asIso_hom,
    Chart.coefficient, totalForm, restriction, restrictedForm, sheetTargetFunctor,
    DualityFunctor.mapForm, puncture, localOpenInclusion,
    punctureInclusion, Category.assoc] using hn.symm

/-- The native coefficient-plane comparison and the orbit model comparison
use exactly the same canonical units, before and after restriction. -/
theorem orbitToNativeIso_coefficient {j p : ℕ} [Fact p.Prime]
    (T : Geometry j) (C : Chart j p) (X : TestSpace) (h : C(C.Orbit, X.top))
    [IsIso (planeCoefficientMap T)] [IsIso C.orbitUnit] [IsIso (C.kappa T X h)] :
    (orbitToNativeIso T C X h).hom ≫ (totalAmbientIso T C X h).hom ≫
        (puncturedRestrictionIso T X (h C.infinity)).hom.app
          ((derivedPush (TopCat.ofHom (C.testMap X h))).obj
            (Chart.coefficient (TestSpace.sphere (2 * j + 3)).top)) =
      (puncturedRestrictionIso T X (h C.infinity)).hom.app (C.orbitObject X h) ≫
        (topologicalRestriction ℝ (puncturedOpen X (h C.infinity))).rightDerivedFunctorPlus.map
          (C.orbitComparison X h ≫ C.collapseComparison X h) := by
  let e := totalAmbientIso T C X h
  let δ := puncturedRestrictionIso T X (h C.infinity)
  let R := restriction T X (h C.infinity)
  let q := C.orbitComparison X h ≫ C.collapseComparison X h
  have hc : (orbitToNativeIso T C X h).hom ≫ e.hom = C.modelComparison T X h := by
    change (C.modelComparison T X h ≫ e.inv) ≫ e.hom = _
    calc
      _ = C.modelComparison T X h ≫ (e.inv ≫ e.hom) := Category.assoc _ _ _
      _ = C.modelComparison T X h ≫ 𝟙 _ :=
        congrArg (fun a => C.modelComparison T X h ≫ a) e.inv_hom_id
      _ = _ := Category.comp_id _
  have hm : C.modelComparison T X h = R.map q := (R.map_comp _ _).symm
  calc
    _ = C.modelComparison T X h ≫ δ.hom.app
        ((derivedPush (TopCat.ofHom (C.testMap X h))).obj
          (Chart.coefficient (TestSpace.sphere (2 * j + 3)).top)) := by
      exact (Category.assoc _ _ _).symm.trans (congrArg
        (fun a => a ≫ δ.hom.app
          ((derivedPush (TopCat.ofHom (C.testMap X h))).obj
            (Chart.coefficient (TestSpace.sphere (2 * j + 3)).top))) hc)
    _ = R.map q ≫ δ.hom.app
        ((derivedPush (TopCat.ofHom (C.testMap X h))).obj
          (Chart.coefficient (TestSpace.sphere (2 * j + 3)).top)) := congrArg
      (fun a => a ≫ δ.hom.app
        ((derivedPush (TopCat.ofHom (C.testMap X h))).obj
          (Chart.coefficient (TestSpace.sphere (2 * j + 3)).top))) hm
    _ = _ := δ.hom.naturality q

/-- The natural source comparison agrees with the entire pinned native
coefficient prefix, using naturality of its cochain restriction comparison. -/
theorem sourceNativeAmbientIso_coefficient {j : ℕ} (T : Geometry j)
    (U : Opens (TestSpace.sphere (2 * j + 3)).top) [IsIso (planeCoefficientMap T)] :
    (sourceNativeAmbientIso T U).app (spherePlane T).obj ≪≫
        (topologicalRestriction ℝ U).rightDerivedFunctorPlus.mapIso
          (asIso (planeCoefficientMap T)) ≪≫
        exactDerivedSingleIso (topologicalRestriction ℝ U) 0
          (Submission.Lib.HS304TestTopology.constantModuleSheaf ℝ
            Submission.Lib.HS304SheafCharacters.realComplexPlaneModule
              (TestSpace.sphere (2 * j + 3)).top) =
      sourceCoefficientPrefixIso T U := by
  let X := TestSpace.sphere (2 * j + 3)
  let Z := openSpace X U
  let i := sourceInclusion U
  let hi := sourceInclusion_open U
  let R := T.localTheory.ambientRestriction X Z i hi
  let p := (T.localTheory.restrictionUnderlying X Z i hi).hom.app
      ((T.inclusionDuality X).functor.obj (spherePlane T).obj) ≫
    R.functor.map ((localInclusion (T.localData X)).map
      ((T.inclusionUnderlying X).hom.app (spherePlane T).obj))
  let σ := exactDerivedSingleIso (topologicalRestriction ℝ U) 0
    (constantModuleSheaf ℝ Submission.Lib.HS304SheafCharacters.realComplexPlaneModule X.top)
  have hn := congrArg (fun a => p ≫ a ≫ σ.hom)
    ((restrictionDerivedIso i hi R).hom.naturality (planeCoefficientMap T))
  apply Iso.ext
  simpa only [sourceNativeAmbientIso, sourceCoefficientPrefixIso,
    p, σ, X, Z, i, hi, R, Iso.trans_hom, Iso.app_hom, NatTrans.comp_app,
    Functor.mapIso_hom, isoWhiskerLeft_hom, isoWhiskerRight_hom,
    whiskerLeft_app, whiskerRight_app, Functor.comp_map, Functor.comp_obj, Functor.map_comp,
    Chart.coefficient, constantModuleSheaf, sourceNativeRestriction, sourceForm,
    DualityFunctor.mapForm, asIso_hom, topologicalRestriction, coefficientRestriction,
    openSheafRestriction, sourceInclusion, openInclusion, Category.assoc] using hn.symm

/-- The canonical exact-single comparison followed by the restricted-global
ordinary coefficient model. -/
def sourceOpenLcIso (X : TopCat.{0}) (U : Opens X) :
    (topologicalRestriction ℝ U).rightDerivedFunctorPlus.obj (Chart.coefficient X) ≅
      (DerivedCategory.Plus.singleFunctor (RealSheaf (TopCat.of U)) 0).obj
        (Submission.Lib.HS304SheafCharacters.complexPlaneModuleSheaf (TopCat.of U)) :=
  exactDerivedSingleIso (topologicalRestriction ℝ U) 0
      (constantModuleSheaf ℝ Submission.Lib.HS304SheafCharacters.realComplexPlaneModule X) ≪≫
    (DerivedCategory.Plus.singleFunctor (RealSheaf (TopCat.of U)) 0).mapIso
      (restrictedRealLcIso X U)

/-- The entire normalized source plane coefficient map is exactly the
checked replacement coefficient model. -/
theorem sourceNativeAmbientIso_lc_coefficient {j : ℕ} (T : Geometry j)
    (U : Opens (TestSpace.sphere (2 * j + 3)).top) [IsIso (planeCoefficientMap T)] :
    (sourceNativeAmbientIso T U).app (spherePlane T).obj ≪≫
      (topologicalRestriction ℝ U).rightDerivedFunctorPlus.mapIso (asIso (planeCoefficientMap T)) ≪≫
        sourceOpenLcIso (TestSpace.sphere (2 * j + 3)).top U =
      sourceRestrictedLcCoefficientIso T U := by
  let S := DerivedCategory.Plus.singleFunctor (RealSheaf (TopCat.of U)) 0
  have hn := congrArg (fun e => e ≪≫ S.mapIso
    (restrictedRealLcIso (TestSpace.sphere (2 * j + 3)).top U))
      (sourceNativeAmbientIso_coefficient T U)
  calc
    _ = sourceCoefficientPrefixIso T U ≪≫
        S.mapIso (restrictedRealLcIso (TestSpace.sphere (2 * j + 3)).top U) := by
      simpa only [sourceOpenLcIso, Iso.trans_assoc] using hn
    _ = _ := (sourceRestrictedLcCoefficientIso_prefix T U).symm

/-- The literal source multiplier intertwines in the raw restricted
coefficient model used by the canonical ambient source comparison. -/
theorem sourceNativeAmbientIso_phase {j : ℕ} (T : Geometry j)
    (U : Opens (TestSpace.sphere (2 * j + 3)).top) [IsIso (planeCoefficientMap T)]
    (u : LocallyConstant U Circle) :
    (localInclusion (T.localData (openSpace (TestSpace.sphere (2 * j + 3)) U))).map
        (sourceCircleIso T U u).hom ≫
      ((sourceNativeAmbientIso T U).hom.app (spherePlane T).obj ≫
        (topologicalRestriction ℝ U).rightDerivedFunctorPlus.map (planeCoefficientMap T)) =
      ((sourceNativeAmbientIso T U).hom.app (spherePlane T).obj ≫
        (topologicalRestriction ℝ U).rightDerivedFunctorPlus.map (planeCoefficientMap T)) ≫
      ((sourceOpenLcIso (TestSpace.sphere (2 * j + 3)).top U).hom ≫
        (DerivedCategory.Plus.singleFunctor (RealSheaf (TopCat.of U)) 0).map
          (sourceRealMultiplier (TopCat.of U) u) ≫
        (sourceOpenLcIso (TestSpace.sphere (2 * j + 3)).top U).inv) := by
  let k := (sourceNativeAmbientIso T U).hom.app (spherePlane T).obj ≫
    (topologicalRestriction ℝ U).rightDerivedFunctorPlus.map (planeCoefficientMap T)
  let s := sourceOpenLcIso (TestSpace.sphere (2 * j + 3)).top U
  let S := DerivedCategory.Plus.singleFunctor (RealSheaf (TopCat.of U)) 0
  have he : k ≫ s.hom = (sourceRestrictedLcCoefficientIso T U).hom := by
    simpa only [k, s, Iso.trans_hom, Iso.app_hom, Functor.mapIso_hom, asIso_hom,
      Category.assoc] using congrArg Iso.hom (sourceNativeAmbientIso_lc_coefficient T U)
  have hp := sourceCircleIso_restricted_lc_coefficient T U u
  have hc :
      (localInclusion (T.localData (openSpace (TestSpace.sphere (2 * j + 3)) U))).map
          (sourceCircleIso T U u).hom ≫ (k ≫ s.hom) =
        (k ≫ s.hom) ≫ S.map (sourceRealMultiplier (TopCat.of U) u) :=
    (congrArg (fun q =>
      (localInclusion (T.localData (openSpace (TestSpace.sphere (2 * j + 3)) U))).map
        (sourceCircleIso T U u).hom ≫ q) he).trans
      (hp.trans (congrArg (fun q => q ≫ S.map (sourceRealMultiplier (TopCat.of U) u)) he.symm))
  exact intertwines_of_postcompose_iso k s _ _ hc


end
end Submission.Obl.hs304_sheet_projector_conjugacy
