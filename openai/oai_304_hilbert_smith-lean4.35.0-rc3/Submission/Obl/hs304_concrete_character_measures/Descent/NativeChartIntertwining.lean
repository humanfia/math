-- Ported from this LOT tree, o254 `hs304_punctured_deck_transport_descent`, commit df25acf3,
-- Submission/Obl/hs304_punctured_deck_transport_descent/NativeChartIntertwining.lean; only its module path and namespace were changed.
-- Its own provenance comments follow.
import Submission.Obl.hs304_concrete_character_measures.Descent.ChartSourceTransport
import Submission.Obl.hs304_concrete_character_measures.Descent.NativeNormalization
import Submission.Lib.HS304CharacterRefinement.CanonicalNativeOpenPush

/-!
The chart transport is that of o254/x1311, ChartSourceTransport.lean,
commit ba238bd0.  This file lifts its exact ambient square through the
fixed Data.comparison.  In particular it retains the actual native
chart-push composition comparison, before any compatible choice.
-/

set_option autoImplicit false
set_option backward.defeqAttrib.useBackward true
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1000000

namespace Submission.hs304_concrete_character_measures.Descent

open CategoryTheory CategoryTheory.Functor Topology
open Submission.Lib.HS304SheafWitt Submission.Lib.HS304DerivedSheaves
open Submission.Lib.HS304CharacterGeometry Submission.Lib.HS304PuncturedDeck
open Submission.Lib.HS304CharacterRefinement Submission.Lib.HS304TestTopology
open scoped Submission.Lib.HS304DerivedSheaves

noncomputable section

local instance nativeChartIntertwiningDerived (X : TopCat.{0}) :
    HasDerivedCategory (RealSheaf X) := derivedChoice X
local instance nativeChartIntertwiningCore (X : TopCat.{0}) :
    (testObjects X).IsTriangulated := testObjects_triangulated X
local instance nativeChartIntertwiningLocal {X : TestSpace} (L : LocalCategoryData X) :
    L.objects.IsTriangulated := L.triangulated
local instance nativeChartIntertwiningOpenAdditive {X Y : TopCat.{0}} (i : X ⟶ Y)
    (hi : IsOpenEmbedding i) : (openModuleRestriction ℝ i hi).Additive where
  map_add := by intros; rfl

namespace ChartDeck

variable {j : ℕ} (D : Data j) (T : Geometry j)

/-- The actual native chart push followed by the specified puncturing. -/
abbrev nativePush :=
  nativeRestrictedCorePush T (space D) D.target (puncture D.target D.omitted)
    (map D) (punctureInclusion D.target D.omitted)
    (punctureInclusion_open D.target D.omitted)

/-- The specified native chart push is compared with actual cochain
restriction, independently of any compatible composition witness. -/
def nativePushCochainIso :
    nativePush D T ⋙ localInclusion (T.localData (puncture D.target D.omitted)) ≅
      testInclusion (space D).top ⋙ derivedPush (TopCat.ofHom (map D)) ⋙
        (openModuleRestriction ℝ (TopCat.ofHom (punctureInclusion D.target D.omitted))
          (punctureInclusion_open D.target D.omitted)).rightDerivedFunctorPlus :=
  nativeRestrictedCorePushAmbientIso T (space D) D.target (puncture D.target D.omitted)
    (map D) (punctureInclusion D.target D.omitted)
    (punctureInclusion_open D.target D.omitted) ≪≫
  isoWhiskerLeft (testInclusion (space D).top ⋙ derivedPush (TopCat.ofHom (map D)))
    (derivedOpenRestrictionPullbackIso ℝ
      (TopCat.ofHom (punctureInclusion D.target D.omitted))
      (punctureInclusion_open D.target D.omitted)).symm

/-- Whole-chart translation on the actual ambient core push. -/
def translatedCorePushIso :
    (T.push (space D) (space D)
      (D.translation : C(D.chart, D.chart))).functor ⋙
        (testInclusion (space D).top ⋙ derivedPush (TopCat.ofHom (map D))) ≅
      testInclusion (space D).top ⋙ derivedPush (TopCat.ofHom (map D)) :=
  (Functor.associator _ _ _).symm ≪≫
    isoWhiskerRight (T.underlyingPush (space D) (space D)
      (D.translation : C(D.chart, D.chart))) (derivedPush (TopCat.ofHom (map D))) ≪≫
    Functor.associator _ _ _ ≪≫
    isoWhiskerLeft (testInclusion (space D).top) (pushTranslationIso D)

/-- The literal native counterpart of the ambient translation comparison.
It is a natural isomorphism on the whole chart core. -/
def nativeTranslationAmbientIso :
    ((T.push (space D) (space D)
      (D.translation : C(D.chart, D.chart))).functor ⋙ nativePush D T) ⋙
        localInclusion (T.localData (puncture D.target D.omitted)) ≅
      nativePush D T ⋙ localInclusion (T.localData (puncture D.target D.omitted)) :=
  Functor.associator _ _ _ ≪≫
    isoWhiskerLeft (T.push (space D) (space D)
      (D.translation : C(D.chart, D.chart))).functor (nativePushCochainIso D T) ≪≫
    (Functor.associator _ _ _).symm ≪≫
    isoWhiskerRight (translatedCorePushIso D T)
      (openModuleRestriction ℝ (TopCat.ofHom (punctureInclusion D.target D.omitted))
        (punctureInclusion_open D.target D.omitted)).rightDerivedFunctorPlus ≪≫
    (nativePushCochainIso D T).symm

/-- Full inclusion lifts the fixed ambient comparison, without asserting
that it is a compatible comparison of duality functors. -/
def nativeTranslationIso :
    (T.push (space D) (space D)
      (D.translation : C(D.chart, D.chart))).functor ⋙ nativePush D T ≅ nativePush D T :=
  ((Functor.whiskeringRight _ _ _).obj
    (localInclusion (T.localData (puncture D.target D.omitted)))).preimageIso
      (nativeTranslationAmbientIso D T)

/-- The native comparison has exactly its prescribed ambient component. -/
theorem nativeTranslationIso_map (B : TestCategory (space D).top) :
    (localInclusion (T.localData (puncture D.target D.omitted))).map
        ((nativeTranslationIso D T).app B).hom ≫
      ((nativePushCochainIso D T).app B).hom =
    ((nativePushCochainIso D T).app
      ((T.push (space D) (space D)
        (D.translation : C(D.chart, D.chart))).functor.obj B)).hom ≫
      (openModuleRestriction ℝ (TopCat.ofHom (punctureInclusion D.target D.omitted))
        (punctureInclusion_open D.target D.omitted)).rightDerivedFunctorPlus.map
          ((derivedPush (TopCat.ofHom (map D))).map
            ((T.underlyingPush (space D) (space D)
              (D.translation : C(D.chart, D.chart))).app B).hom ≫
            ((pushTranslationIso D).app B.obj).hom) := by
  have h := congrArg (fun η => η.app B)
    (((Functor.whiskeringRight _ _ _).obj
      (localInclusion (T.localData (puncture D.target D.omitted)))).map_preimage
        (nativeTranslationAmbientIso D T).hom)
  change (localInclusion (T.localData (puncture D.target D.omitted))).map
      ((nativeTranslationIso D T).app B).hom =
    (nativeTranslationAmbientIso D T).hom.app B at h
  rw [h]
  simp only [nativeTranslationAmbientIso, translatedCorePushIso, Iso.trans_hom,
    Iso.symm_hom, NatTrans.comp_app, isoWhiskerLeft_hom, isoWhiskerRight_hom,
    whiskerLeft_app, whiskerRight_app, Functor.associator_hom_app,
    Functor.associator_inv_app, Category.id_comp, Category.comp_id,
    Functor.map_comp, Category.assoc, Iso.app_hom, Iso.inv_hom_id_app]
  rfl

variable [IsIso (planeCoefficientMap T)]
  (A : LocalCategory (T.localData (space D)))
  (c : (localInclusion (T.localData (space D))).obj A ≅ Chart.coefficient (space D).top)

/-- A compact chart class carried into the exact frozen native form by
the fixed canonical open-square and Data.comparison chain. -/
def nativeSourceMap {B : TestCategory (space D).top}
    (b : (T.inclusionDuality (space D)).functor.obj B ⟶ A) :
    (nativePush D T).obj B ⟶ (D.form T).obj :=
  (localInclusion (T.localData (puncture D.target D.omitted))).preimage
    (((nativePushCochainIso D T).app B).hom ≫
      regionalSourceMap D T A c b ≫ (D.comparison T).inv)

/-- No scalar, adjunction or compatible-comparison choice is suppressed
in the ambient image of the native source class. -/
theorem nativeSourceMap_comparison {B : TestCategory (space D).top}
    (b : (T.inclusionDuality (space D)).functor.obj B ⟶ A) :
    (localInclusion (T.localData (puncture D.target D.omitted))).map
        (nativeSourceMap D T A c b) ≫ (D.comparison T).hom =
      ((nativePushCochainIso D T).app B).hom ≫ regionalSourceMap D T A c b := by
  rw [nativeSourceMap, Functor.map_preimage]
  simp only [Category.assoc, Iso.inv_hom_id, Category.comp_id]

variable
  (e : A ≅ (T.localTheory.proper (space D) (space D)
    (D.translation : C(D.chart, D.chart)) D.translation.isProperMap).functor.obj A)
  (he : (localInclusion (T.localData (space D))).map e.hom ≫
      ((T.localTheory.properUnderlying (space D) (space D)
        (D.translation : C(D.chart, D.chart)) D.translation.isProperMap).app A).hom ≫
      (derivedPush (TopCat.ofHom (D.translation : C(D.chart, D.chart)))).map c.hom =
    c.hom ≫ (coefficientTranslationIso D).hom)

include he

/-- The actual frozen nativeEnd intertwines the canonically translated
source class with the actual whole-chart native comparison. This is an
exact derived-category identity, for every compact chart core object. -/
theorem nativeSourceMap_intertwines (hsquare :
    IsPullback (TopCat.ofHom (regionInclusion D))
      (TopCat.ofHom (D.regionTranslation : C(D.region.top, D.region.top)))
      (TopCat.ofHom (D.translation : C(D.chart, D.chart)))
      (TopCat.ofHom (regionInclusion D)))
    {B : TestCategory (space D).top}
    (b : (T.inclusionDuality (space D)).functor.obj B ⟶ A) :
    nativeSourceMap D T A c
        (canonicalProperSourceMap T (space D)
          (D.translation : C(D.chart, D.chart)) D.translation.isProperMap A e b) ≫
      D.nativeEnd T =
    ((nativeTranslationIso D T).app B).hom ≫ nativeSourceMap D T A c b := by
  let J := localInclusion (T.localData (puncture D.target D.omitted))
  have hn : J.map (D.nativeEnd T) ≫ (D.comparison T).hom =
      (D.comparison T).hom ≫ D.regionEnd := by
    rw [nativeEnd_map]
    simp only [Category.assoc, Iso.inv_hom_id, Category.comp_id]
  apply J.map_injective
  apply (cancel_mono (D.comparison T).hom).mp
  simp only [Functor.map_comp, Category.assoc]
  rw [hn, ← Category.assoc, nativeSourceMap_comparison]
  simp only [Category.assoc]
  rw [regionalSourceMap_intertwines D T A c e he hsquare b]
  erw [← reassoc_of% (nativeTranslationIso_map D T B)]
  erw [nativeSourceMap_comparison]

end ChartDeck
end
end Submission.hs304_concrete_character_measures.Descent
