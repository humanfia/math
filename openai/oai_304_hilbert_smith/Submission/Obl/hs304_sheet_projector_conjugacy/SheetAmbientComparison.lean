import Submission.Obl.hs304_sheet_projector_conjugacy.SheetSourceInterface
import Submission.Obl.hs304_sheet_projector_conjugacy.ComposedOpenPush

set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option backward.defeqAttrib.useBackward true
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace Submission.Obl.hs304_sheet_projector_conjugacy

open CategoryTheory CategoryTheory.Functor TopologicalSpace
open Submission.Lib.HS304SheafWitt Submission.Lib.HS304CharacterGeometry
open Submission.Lib.HS304SheetGeometry Submission.Lib.HS304TestTopology

noncomputable section

local instance sheetAmbientComparisonDerived (X : TopCat.{0}) :
    HasDerivedCategory (RealSheaf X) := derivedChoice X
local instance sheetAmbientComparisonCoreTriangulated (X : TopCat.{0}) :
    (testObjects X).IsTriangulated := testObjects_triangulated X
local instance sheetAmbientComparisonLocalTriangulated {X : TestSpace}
    (L : LocalCategoryData X) : L.objects.IsTriangulated := L.triangulated
local instance sheetAmbientComparisonRestrictionAdditive {X : TopCat.{0}} (U : Opens X) :
    (topologicalRestriction ℝ U).Additive := ⟨by intros; rfl⟩

/-- The actual source restriction is its cochain-pinned ambient restriction
on every global core object. -/
def sourceNativeAmbientIso {j : ℕ} (T : Geometry j)
    (U : Opens (TestSpace.sphere (2 * j + 3)).top) :
    sourceNativeRestriction T U ⋙
        localInclusion (T.localData (openSpace (TestSpace.sphere (2 * j + 3)) U)) ≅
      testInclusion (TestSpace.sphere (2 * j + 3)).top ⋙
        (topologicalRestriction ℝ U).rightDerivedFunctorPlus := by
  let S := TestSpace.sphere (2 * j + 3)
  let V := openSpace S U
  let i := sourceInclusion U
  let hi := sourceInclusion_open U
  let I := (T.inclusionDuality S).functor
  let J := localInclusion (T.localData S)
  let R := T.localTheory.ambientRestriction S V i hi
  exact isoWhiskerLeft I (T.localTheory.restrictionUnderlying S V i hi) ≪≫
    isoWhiskerRight (isoWhiskerRight (T.inclusionUnderlying S) J) R.functor ≪≫
    isoWhiskerLeft (testInclusion S.top) (restrictionDerivedIso i hi R)

variable {j p : ℕ} [Fact p.Prime] (T : Geometry j) (C : Chart j p)
    (h : C(C.Orbit, (TestSpace.sphere (2 * j + 3)).top))

/-- The target push/restriction comparison, natural on all global sources. -/
def sheetTargetAmbientIso :
    sheetTargetFunctor T C h ⋙
        localInclusion (T.localData (puncture (TestSpace.sphere (2 * j + 3)) (h C.infinity))) ≅
      testInclusion (TestSpace.sphere (2 * j + 3)).top ⋙
        derivedPush (TopCat.ofHom (C.testMap (TestSpace.sphere (2 * j + 3)) h)) ⋙
        (topologicalRestriction ℝ
          (puncturedOpen (TestSpace.sphere (2 * j + 3)) (h C.infinity))).rightDerivedFunctorPlus :=
  nativeOpenPushAmbientIso T (TestSpace.sphere (2 * j + 3))
    (TestSpace.sphere (2 * j + 3)) (C.testMap (TestSpace.sphere (2 * j + 3)) h)
    (puncturedOpen (TestSpace.sphere (2 * j + 3)) (h C.infinity))

/-- The source proper push comparison has the same global source domain. -/
def sheetSourceAmbientIso :
    sheetSourceFunctor T C h ⋙
        localInclusion (T.localData (puncture (TestSpace.sphere (2 * j + 3)) (h C.infinity))) ≅
      testInclusion (TestSpace.sphere (2 * j + 3)).top ⋙
        (topologicalRestriction ℝ (sourceOpen C h)).rightDerivedFunctorPlus ⋙
          derivedPush (TopCat.ofHom (sheetSourceProjection C h)) :=
  isoWhiskerLeft (sourceNativeRestriction T (sourceOpen C h))
      (T.localTheory.properUnderlying
        (openSpace (TestSpace.sphere (2 * j + 3)) (sourceOpen C h))
        (puncture (TestSpace.sphere (2 * j + 3)) (h C.infinity))
        (sheetSourceProjection C h) (sheetSourceProjection_proper C h)) ≪≫
    isoWhiskerRight (sourceNativeAmbientIso T (sourceOpen C h))
      (derivedPush (TopCat.ofHom (sheetSourceProjection C h)))

/-- The natural ambient comparison in the collapse/orbit/test order of
the canonical modelComparison. -/
def sheetCanonicalAmbientComparison :
    sheetTargetFunctor T C h ⋙
        localInclusion (T.localData (puncture (TestSpace.sphere (2 * j + 3)) (h C.infinity))) ≅
      sheetSourceFunctor T C h ⋙
        localInclusion (T.localData (puncture (TestSpace.sphere (2 * j + 3)) (h C.infinity))) :=
  sheetTargetAmbientIso T C h ≪≫
    isoWhiskerLeft (testInclusion (TestSpace.sphere (2 * j + 3)).top)
      (composedOpenPushIso (TopCat.ofHom C.collapse) (TopCat.ofHom C.orbitMap)
        (TopCat.ofHom h) (puncturedOpen (TestSpace.sphere (2 * j + 3)) (h C.infinity))) ≪≫
    (sheetSourceAmbientIso T C h).symm

end
end Submission.Obl.hs304_sheet_projector_conjugacy
