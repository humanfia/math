-- Ported from this LOT tree, o254 `hs304_punctured_deck_transport_descent`, commit df25acf3,
-- Submission/Obl/hs304_punctured_deck_transport_descent/GlobalComparison.lean; only its module path and namespace were changed.
-- Its own provenance comments follow.
-- From this LOT tree, o254/x1231, commit ead9d77a.
import Submission.Lib.HS304PuncturedDeck
import Submission.Lib.HS304CharacterRefinement.CanonicalNativeOpenPush

set_option autoImplicit false
set_option backward.defeqAttrib.useBackward true
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option linter.style.haveILetI false

namespace Submission.hs304_concrete_character_measures.Descent

open CategoryTheory CategoryTheory.Functor
open Submission.Lib.HS304SheafWitt Submission.Lib.HS304CharacterGeometry
open Submission.Lib.HS304PuncturedDeck
open Submission.Lib.HS304CharacterRefinement

noncomputable section

local instance globalComparisonDerived (X : TopCat.{0}) : HasDerivedCategory (RealSheaf X) :=
  derivedChoice X
local instance globalComparisonCore (X : TopCat.{0}) : (testObjects X).IsTriangulated :=
  testObjects_triangulated X
local instance globalComparisonLocal {X : TestSpace} (L : LocalCategoryData X) :
    L.objects.IsTriangulated := L.triangulated
local instance globalComparisonRestrictionAdditive {X U : TestSpace}
    (i : C(U.top, X.top)) (hi : Topology.IsOpenEmbedding i) :
    (openSheafRestriction i hi).Additive := openRestrictionAdditive i hi

/-- Before changing coefficients, the punctured ambient comparison is a
natural isomorphism on the entire global sphere category. -/
def globalRestrictedPushIso {j : ℕ} (D : Data j) (T : Geometry j) :
    nativeRestrictedCorePush T (TestSpace.sphere (2 * j + 3)) D.target
        (puncture D.target D.omitted) D.map (punctureInclusion D.target D.omitted)
        (punctureInclusion_open D.target D.omitted) ⋙
        localInclusion (T.localData (puncture D.target D.omitted)) ≅
      testInclusion (TestSpace.sphere (2 * j + 3)).top ⋙
        derivedPush (TopCat.ofHom D.map) ⋙ restriction T D.target D.omitted := by
  let P := (T.push (TestSpace.sphere (2 * j + 3)) D.target D.map).functor
  let I := (T.inclusionDuality D.target).functor
  let J := localInclusion (T.localData D.target)
  let R := restriction T D.target D.omitted
  exact isoWhiskerLeft (P ⋙ I)
      (T.localTheory.restrictionUnderlying D.target (puncture D.target D.omitted)
        (punctureInclusion D.target D.omitted) (punctureInclusion_open D.target D.omitted)) ≪≫
    isoWhiskerRight (isoWhiskerLeft P (isoWhiskerRight (T.inclusionUnderlying D.target) J)) R ≪≫
    isoWhiskerRight (T.underlyingPush (TestSpace.sphere (2 * j + 3)) D.target D.map) R

/-- Its component at the sphere plane is exactly the fixed ambient iso,
followed only by the prescribed global coefficient map. -/
theorem ambientIso_global {j : ℕ} (D : Data j) (T : Geometry j)
    [IsIso (planeCoefficientMap T)] :
    D.ambientIso T = (globalRestrictedPushIso D T).app (spherePlane T).obj ≪≫
      (restriction T D.target D.omitted).mapIso
        ((derivedPush (TopCat.ofHom D.map)).mapIso (asIso (planeCoefficientMap T))) := by
  apply Iso.ext
  simp only [Data.ambientIso, restrictedAmbientIso, globalRestrictedPushIso,
    Iso.trans_hom, Iso.app_hom, Functor.mapIso_hom,
    isoWhiskerLeft_hom, isoWhiskerRight_hom, whiskerLeft_app, whiskerRight_app,
    NatTrans.comp_app, Category.assoc]
  rfl

/-- Canonical cochain restriction and open base change continue that same
global natural isomorphism, before choosing a coefficient presentation. -/
def globalRegionPushIso {j : ℕ} (D : Data j) (T : Geometry j) :
    nativeRestrictedCorePush T (TestSpace.sphere (2 * j + 3)) D.target
        (puncture D.target D.omitted) D.map (punctureInclusion D.target D.omitted)
        (punctureInclusion_open D.target D.omitted) ⋙
        localInclusion (T.localData (puncture D.target D.omitted)) ≅
      testInclusion (TestSpace.sphere (2 * j + 3)).top ⋙
        (openSheafRestriction D.regionInclusion D.regionInclusion_open).rightDerivedFunctorPlus ⋙
          derivedPush (TopCat.ofHom D.projection) :=
  globalRestrictedPushIso D T ≪≫
    isoWhiskerLeft (testInclusion (TestSpace.sphere (2 * j + 3)).top ⋙
        derivedPush (TopCat.ofHom D.map))
      (Submission.Lib.HS304SheetGeometry.restrictionDerivedIso
        (punctureInclusion D.target D.omitted) (punctureInclusion_open D.target D.omitted)
        (T.localTheory.ambientRestriction D.target (puncture D.target D.omitted)
          (punctureInclusion D.target D.omitted) (punctureInclusion_open D.target D.omitted))) ≪≫
    isoWhiskerLeft (testInclusion (TestSpace.sphere (2 * j + 3)).top)
      (Submission.Lib.HS304CompactSourceFunctors.ambientOpenBaseChange
        (TestSpace.sphere (2 * j + 3)) D.target D.region (puncture D.target D.omitted)
        D.map D.projection D.regionInclusion (punctureInclusion D.target D.omitted)
        D.regionInclusion_open (punctureInclusion_open D.target D.omitted) D.isPullback)

/-- The literal fixed comparison is the preceding natural component and
only the prescribed source coefficient change. This retains all degrees. -/
theorem comparison_global {j : ℕ} (D : Data j) (T : Geometry j)
    [IsIso (planeCoefficientMap T)] :
    D.comparison T = (globalRegionPushIso D T).app (spherePlane T).obj ≪≫
      (derivedPush (TopCat.ofHom D.projection)).mapIso
        ((openSheafRestriction D.regionInclusion D.regionInclusion_open).rightDerivedFunctorPlus.mapIso
          (asIso (planeCoefficientMap T)) ≪≫ D.restrictedCoefficientIso) := by
  let S := TestSpace.sphere (2 * j + 3)
  let F := derivedPush (TopCat.ofHom D.map)
  let Q := derivedPush (TopCat.ofHom D.projection)
  let R := restriction T D.target D.omitted
  let U := (openSheafRestriction D.regionInclusion D.regionInclusion_open).rightDerivedFunctorPlus
  let a := asIso (planeCoefficientMap T)
  let delta := Submission.Lib.HS304SheetGeometry.restrictionDerivedIso
    (punctureInclusion D.target D.omitted) (punctureInclusion_open D.target D.omitted)
    (T.localTheory.ambientRestriction D.target (puncture D.target D.omitted)
      (punctureInclusion D.target D.omitted) (punctureInclusion_open D.target D.omitted))
  let beta := Submission.Lib.HS304CompactSourceFunctors.ambientOpenBaseChange
    S D.target D.region (puncture D.target D.omitted)
    D.map D.projection D.regionInclusion (punctureInclusion D.target D.omitted)
    D.regionInclusion_open (punctureInclusion_open D.target D.omitted) D.isPullback
  have hdelta := delta.hom.naturality (F.map a.hom)
  have hbeta := beta.hom.naturality a.hom
  apply Iso.ext
  rw [Data.comparison, ambientIso_global]
  simp only [globalRegionPushIso, Iso.trans_hom, Functor.mapIso_hom, Functor.map_comp,
    NatTrans.comp_app, isoWhiskerLeft_hom, whiskerLeft_app, Iso.app_hom, Category.assoc]
  change (globalRestrictedPushIso D T).hom.app (spherePlane T).obj ≫
      R.map (F.map a.hom) ≫ delta.hom.app (F.obj (Chart.coefficient S.top)) ≫
        beta.hom.app (Chart.coefficient S.top) ≫ Q.map D.restrictedCoefficientIso.hom =
    (globalRestrictedPushIso D T).hom.app (spherePlane T).obj ≫
      delta.hom.app (F.obj ((testInclusion S.top).obj (spherePlane T).obj)) ≫
        beta.hom.app ((testInclusion S.top).obj (spherePlane T).obj) ≫
          Q.map (U.map a.hom) ≫ Q.map D.restrictedCoefficientIso.hom
  erw [reassoc_of% hdelta, reassoc_of% hbeta]
  rfl

end
end Submission.hs304_concrete_character_measures.Descent
