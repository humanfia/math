-- Ported from this LOT tree, o254 `hs304_punctured_deck_transport_descent`, commit df25acf3,
-- Submission/Obl/hs304_punctured_deck_transport_descent/ChartSourceTransport.lean; only its module path and namespace were changed.
-- Its own provenance comments follow.
import Submission.Obl.hs304_concrete_character_measures.Descent.ProperCoreComparison
import Submission.Obl.hs304_concrete_character_measures.Descent.ChartDeckNaturality

set_option autoImplicit false
set_option backward.defeqAttrib.useBackward true
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 800000

namespace Submission.hs304_concrete_character_measures.Descent

open CategoryTheory TopologicalSpace Topology
open Submission.Lib.HS304SheafWitt Submission.Lib.HS304CharacterGeometry
open Submission.Lib.HS304PuncturedDeck Submission.Lib.HS304DerivedSheaves
open Submission.Lib.HS304TestTopology
open Submission.Obl.hs304_orbit_generator_eq_punctured_deck

noncomputable section

local instance sourceTransportDerived (X : TopCat.{0}) : HasDerivedCategory (RealSheaf X) :=
  derivedChoice X
local instance sourceTransportCore (X : TopCat.{0}) :
    (testObjects X).IsTriangulated := testObjects_triangulated X
local instance sourceTransportLocal {X : TestSpace} (L : LocalCategoryData X) :
    L.objects.IsTriangulated := L.triangulated
local instance sourceTransportOpenAdditive {X Y : TopCat.{0}} (i : X ⟶ Y)
    (hi : IsOpenEmbedding i) : (openModuleRestriction ℝ i hi).Additive where
  map_add := by intros; rfl

/-- Construct equality transport component by component. The object-level
form avoids the functor-equality reduction documented in accepted o248
EqToHomNormalForms. -/
private def objectwiseFunctorEqIso {C B : Type*} [Category* C] [Category* B]
    {F G : C ⥤ B} (h : F = G) : F ≅ G :=
  NatIso.ofComponents (fun A => eqToIso (Functor.congr_obj h A)) (by
    cases h
    intro A A' a
    simp)

namespace ChartDeck

variable {j : ℕ} (D : Data j)

/-- The actual comparison of the whole-chart push with its translated
source, using the canonical composition comparison and equality of maps. -/
def pushTranslationIso :
    derivedPush (TopCat.ofHom (D.translation : C(D.chart, D.chart))) ⋙
      derivedPush (TopCat.ofHom (map D)) ≅ derivedPush (TopCat.ofHom (map D)) :=
  (derivedPushforwardCompIso ℝ
    (TopCat.ofHom (D.translation : C(D.chart, D.chart))) (TopCat.ofHom (map D))).symm ≪≫
  objectwiseFunctorEqIso (congrArg (fun f => derivedPush f) (translation_over D))

def coefficientTranslationIso : Chart.coefficient (space D).top ≅
    (derivedPush (TopCat.ofHom (D.translation : C(D.chart, D.chart)))).obj
      (Chart.coefficient (space D).top) := by
  letI : IsIso (canonicalConstantDerivedPush ℝ
      Submission.Lib.HS304SheafCharacters.realComplexPlaneModule
      (TopCat.ofHom (D.translation : C(D.chart, D.chart)))) :=
    canonicalConstantDerivedPush_isIso_of_iso ℝ
    Submission.Lib.HS304SheafCharacters.realComplexPlaneModule
    (TopCat.isoOfHomeo (X := (space D).top) (Y := (space D).top) D.translation)
  exact asIso (canonicalConstantDerivedPush ℝ
    Submission.Lib.HS304SheafCharacters.realComplexPlaneModule
    (TopCat.ofHom (D.translation : C(D.chart, D.chart))))

theorem endomorphism_eq : endomorphism D =
    (derivedPush (TopCat.ofHom (map D))).map (coefficientTranslationIso D).hom ≫
      ((pushTranslationIso D).app (Chart.coefficient (space D).top)).hom := by
  unfold endomorphism
  rw [derivedInvariantPushEnd_eqToHom]
  simp only [pushTranslationIso, objectwiseFunctorEqIso, Iso.app_hom, Iso.trans_hom,
    Iso.symm_hom, NatTrans.comp_app, NatIso.ofComponents_hom_app, eqToIso.hom]
  rfl

variable (T : Geometry j) (A : LocalCategory (T.localData (space D)))
  (c : (localInclusion (T.localData (space D))).obj A ≅ Chart.coefficient (space D).top)

/-- The actual compact source map expressed in the supplied whole-chart
coefficient frame. -/
def sourceCoefficientMap {B : TestCategory (space D).top}
    (b : (T.inclusionDuality (space D)).functor.obj B ⟶ A) :
    B.obj ⟶ Chart.coefficient (space D).top :=
  ((nativeInclusionAmbientIso T (space D)).app B).inv ≫
    (localInclusion (T.localData (space D))).map b ≫ c.hom

variable (e : A ≅ (T.localTheory.proper (space D) (space D)
    (D.translation : C(D.chart, D.chart)) D.translation.isProperMap).functor.obj A)
  (he : (localInclusion (T.localData (space D))).map e.hom ≫
    ((T.localTheory.properUnderlying (space D) (space D)
      (D.translation : C(D.chart, D.chart)) D.translation.isProperMap).app A).hom ≫
      (derivedPush (TopCat.ofHom (D.translation : C(D.chart, D.chart)))).map c.hom =
    c.hom ≫ (coefficientTranslationIso D).hom)

include he

theorem sourceCoefficientMap_translated {B : TestCategory (space D).top}
    (b : (T.inclusionDuality (space D)).functor.obj B ⟶ A) :
    sourceCoefficientMap D T A c
      (canonicalProperSourceMap T (space D)
        (D.translation : C(D.chart, D.chart)) D.translation.isProperMap A e b) =
      ((T.underlyingPush (space D) (space D)
        (D.translation : C(D.chart, D.chart))).app B).hom ≫
      (derivedPush (TopCat.ofHom (D.translation : C(D.chart, D.chart)))).map
        (sourceCoefficientMap D T A c b) ≫ (coefficientTranslationIso D).inv := by
  unfold sourceCoefficientMap
  rw [canonicalProperSourceMap_ambient T (space D)
    (D.translation : C(D.chart, D.chart)) D.translation.isProperMap A e _ c
    (coefficientTranslationIso D) he b]
  simp only [Iso.inv_hom_id_assoc]

/-- Exact whole-chart intertwining. The source test object is translated;
the coefficient action is the literal action whose puncture is regionEnd. -/
theorem sourceCoefficientMap_intertwines {B : TestCategory (space D).top}
    (b : (T.inclusionDuality (space D)).functor.obj B ⟶ A) :
    (derivedPush (TopCat.ofHom (map D))).map
        (sourceCoefficientMap D T A c
          (canonicalProperSourceMap T (space D)
            (D.translation : C(D.chart, D.chart)) D.translation.isProperMap A e b)) ≫
      endomorphism D =
    (derivedPush (TopCat.ofHom (map D))).map
        ((T.underlyingPush (space D) (space D)
          (D.translation : C(D.chart, D.chart))).app B).hom ≫
      ((pushTranslationIso D).app B.obj).hom ≫
      (derivedPush (TopCat.ofHom (map D))).map (sourceCoefficientMap D T A c b) := by
  let F := derivedPush (TopCat.ofHom (map D))
  let G := derivedPush (TopCat.ofHom (D.translation : C(D.chart, D.chart)))
  rw [sourceCoefficientMap_translated D T A c e he b, F.map_comp, Category.assoc]
  change F.map ((T.underlyingPush (space D) (space D)
      (D.translation : C(D.chart, D.chart))).app B).hom ≫
    (F.map (G.map (sourceCoefficientMap D T A c b) ≫ (coefficientTranslationIso D).inv) ≫
      endomorphism D) = _
  rw [endomorphism_eq, translated_push_intertwines]
  rfl

omit he

/-- A source map carried to the actual regional coefficient push, using
only the canonical chart open base-change chain. -/
def regionalSourceMap {B : TestCategory (space D).top}
    (b : (T.inclusionDuality (space D)).functor.obj B ⟶ A) :
    (openModuleRestriction ℝ (TopCat.ofHom (punctureInclusion D.target D.omitted))
        (punctureInclusion_open D.target D.omitted)).rightDerivedFunctorPlus.obj
      ((derivedPush (TopCat.ofHom (map D))).obj B.obj) ⟶
    (derivedPush (TopCat.ofHom D.projection)).obj (Chart.coefficient D.region.top) :=
  (openModuleRestriction ℝ (TopCat.ofHom (punctureInclusion D.target D.omitted))
      (punctureInclusion_open D.target D.omitted)).rightDerivedFunctorPlus.map
    ((derivedPush (TopCat.ofHom (map D))).map (sourceCoefficientMap D T A c b)) ≫
      (regionComparison D).hom

include he

/-- The fixed regionEnd intertwines with the canonically translated
compact map, with every ambient source comparison retained. -/
theorem regionalSourceMap_intertwines (hsquare :
    IsPullback (TopCat.ofHom (regionInclusion D))
      (TopCat.ofHom (D.regionTranslation : C(D.region.top, D.region.top)))
      (TopCat.ofHom (D.translation : C(D.chart, D.chart)))
      (TopCat.ofHom (regionInclusion D)))
    {B : TestCategory (space D).top}
    (b : (T.inclusionDuality (space D)).functor.obj B ⟶ A) :
    regionalSourceMap D T A c
        (canonicalProperSourceMap T (space D)
          (D.translation : C(D.chart, D.chart)) D.translation.isProperMap A e b) ≫
      D.regionEnd =
    (openModuleRestriction ℝ (TopCat.ofHom (punctureInclusion D.target D.omitted))
        (punctureInclusion_open D.target D.omitted)).rightDerivedFunctorPlus.map
      ((derivedPush (TopCat.ofHom (map D))).map
          ((T.underlyingPush (space D) (space D)
            (D.translation : C(D.chart, D.chart))).app B).hom ≫
        ((pushTranslationIso D).app B.obj).hom) ≫
      regionalSourceMap D T A c b := by
  let R := (openModuleRestriction ℝ (TopCat.ofHom (punctureInclusion D.target D.omitted))
    (punctureInclusion_open D.target D.omitted)).rightDerivedFunctorPlus
  simp only [regionalSourceMap, Category.assoc]
  rw [← endomorphism_region D hsquare, ← R.map_comp_assoc,
    sourceCoefficientMap_intertwines D T A c e he b]
  simp only [Functor.map_comp, Category.assoc]
  rfl

end ChartDeck
end
end Submission.hs304_concrete_character_measures.Descent
