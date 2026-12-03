-- Ported from this LOT tree, o254 `hs304_punctured_deck_transport_descent`, commit df25acf3,
-- Submission/Obl/hs304_punctured_deck_transport_descent/ChartDeckNaturality.lean; only its module path and namespace were changed.
-- Its own provenance comments follow.
-- The chart map and its preimage-square presentation are adapted from this
-- LOT tree, o254/x1309, commit 6822fdc8, ancestor-offer branch x1264-offer-o166,
-- Submission/Obl/hs304_concrete_character_measures/ProperChartTubes.lean.
import Submission.Lib.HS304PuncturedDeck
import Submission.Obl.hs304_compact_character_class_covariance.PreimageSquares
import Submission.Obl.hs304_orbit_generator_eq_punctured_deck.DerivedOpenConstantActions
import Submission.Obl.hs304_orbit_generator_eq_punctured_deck.EqToHomNormalForms

set_option autoImplicit false
set_option backward.defeqAttrib.useBackward true
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 800000

namespace Submission.hs304_concrete_character_measures.Descent

open CategoryTheory CategoryTheory.Limits TopologicalSpace Topology
open Submission.Lib.HS304SheafWitt Submission.Lib.HS304CharacterGeometry
open Submission.Lib.HS304PuncturedDeck Submission.Lib.HS304DerivedSheaves
open Submission.Lib.HS304TestTopology
open Submission.Obl.hs304_compact_character_class_covariance
open Submission.Obl.hs304_orbit_generator_eq_punctured_deck

noncomputable section

local instance chartDeckDerived (X : TopCat.{0}) : HasDerivedCategory (RealSheaf X) :=
  derivedChoice X
local instance chartDeckOpenAdditive {X Y : TopCat.{0}} (i : X ⟶ Y)
    (hi : IsOpenEmbedding i) : (openModuleRestriction ℝ i hi).Additive where
  map_add := by intros; rfl

section FunctorTransport

variable {C B : Type*} [Category* C] [Category* B]

/-- Transporting a source map by the inverse coefficient action
intertwines in this direction with the induced invariant push action. -/
theorem translated_push_intertwines (G : C ⥤ C) (F : C ⥤ B)
    (β : G ⋙ F ≅ F) {K A : C} (k : K ≅ G.obj K) (a : A ⟶ K) :
    F.map (G.map a ≫ k.inv) ≫ (F.map k.hom ≫ (β.app K).hom) =
      (β.app A).hom ≫ F.map a := by
  have hk : F.map k.inv ≫ F.map k.hom = 𝟙 _ := by
    rw [← F.map_comp, k.inv_hom_id, F.map_id]
  simp only [F.map_comp, Category.assoc]
  rw [reassoc_of% hk]
  exact β.hom.naturality a

end FunctorTransport

private theorem nativeCoefficientAction_open
    {X Y U V : TopCat.{0}} (q : X ⟶ Y) (p : U ⟶ V) (g : X ⟶ X) (h : U ⟶ U)
    (hq : g ≫ q = q) (hp : h ≫ p = p)
    (i : U ⟶ X) (k : V ⟶ Y) (hi : IsOpenEmbedding i) (hk : IsOpenEmbedding k)
    (sq : IsPullback i p q k) (sg : IsPullback i h g i) :
    let E := (derivedPushforwardOpenSquareIso ℝ q p i k hi hk sq).app
        (Chart.coefficient X) ≪≫
      (derivedPush p).mapIso
        (squareConstantRestrictionIso ℝ
          Submission.Lib.HS304SheafCharacters.realComplexPlaneModule i hi)
    (openModuleRestriction ℝ k hk).rightDerivedFunctorPlus.map
        (derivedInvariantPushEnd ℝ q g hq
          (canonicalConstantDerivedPush ℝ
            Submission.Lib.HS304SheafCharacters.realComplexPlaneModule g)) ≫ E.hom =
      E.hom ≫ ((derivedPush p).map
          (canonicalConstantDerivedPush ℝ
            Submission.Lib.HS304SheafCharacters.realComplexPlaneModule h) ≫
        (derivedPushforwardCompIso ℝ h p).inv.app (Chart.coefficient U) ≫
        eqToHom (Functor.congr_obj (congrArg (fun f => derivedPush f) hp)
          (Chart.coefficient U))) := by
  dsimp only
  rw [derivedInvariantPushEnd_eqToHom]
  have h := canonicalConstantInvariantPushEnd_openBaseChange ℝ
    Submission.Lib.HS304SheafCharacters.realComplexPlaneModule q p g h hq hp
    i k hi hk sq sg
  dsimp only at h
  rw [derivedInvariantPushEnd_eqToHom, derivedInvariantPushEnd_eqToHom] at h
  exact h


namespace ChartDeck

variable {j : ℕ} (D : Data j)

abbrev space : TestSpace := TestSpace.euclideanOpen (2 * j + 3) D.chart

def map : C((space D).top, D.target.top) := D.map.comp D.inclusion

def regionInclusion : C(D.region.top, (space D).top) :=
  ⟨Subtype.val, continuous_subtype_val⟩

theorem regionInclusion_open : IsOpenEmbedding (regionInclusion D) :=
  D.regionOpen.isOpen.isOpenEmbedding_subtypeVal

theorem region_isPullback :
    IsPullback (TopCat.ofHom (regionInclusion D)) (TopCat.ofHom D.projection)
      (TopCat.ofHom (map D)) (TopCat.ofHom (punctureInclusion D.target D.omitted)) :=
  preimageOpen_isPullback (TopCat.ofHom (map D)) (puncturedOpen D.target D.omitted)

theorem translation_over :
    TopCat.ofHom (D.translation : C(D.chart, D.chart)) ≫ TopCat.ofHom (map D) =
      TopCat.ofHom (map D) := by
  ext w
  exact D.invariant w

/-- The whole-chart coefficient-one deck map, before puncturing. -/
def endomorphism : End ((derivedPush (TopCat.ofHom (map D))).obj
    (Chart.coefficient (space D).top)) :=
  derivedInvariantPushEnd ℝ (TopCat.ofHom (map D))
    (TopCat.ofHom (D.translation : C(D.chart, D.chart))) (translation_over D)
    (canonicalConstantDerivedPush ℝ
      Submission.Lib.HS304SheafCharacters.realComplexPlaneModule
      (TopCat.ofHom (D.translation : C(D.chart, D.chart))))

/-- The actual canonical open-square and coefficient restriction chain
from the whole-chart push to the fixed regional coefficient object. -/
def regionComparison :
    (openModuleRestriction ℝ (TopCat.ofHom (punctureInclusion D.target D.omitted))
        (punctureInclusion_open D.target D.omitted)).rightDerivedFunctorPlus.obj
      ((derivedPush (TopCat.ofHom (map D))).obj (Chart.coefficient (space D).top)) ≅
    (derivedPush (TopCat.ofHom D.projection)).obj (Chart.coefficient D.region.top) :=
  (derivedPushforwardOpenSquareIso ℝ (TopCat.ofHom (map D)) (TopCat.ofHom D.projection)
    (TopCat.ofHom (regionInclusion D)) (TopCat.ofHom (punctureInclusion D.target D.omitted))
    (regionInclusion_open D) (punctureInclusion_open D.target D.omitted)
    (region_isPullback D)).app (Chart.coefficient (space D).top) ≪≫
  (derivedPush (TopCat.ofHom D.projection)).mapIso
    (squareConstantRestrictionIso ℝ
      Submission.Lib.HS304SheafCharacters.realComplexPlaneModule
      (TopCat.ofHom (regionInclusion D)) (regionInclusion_open D))

/-- The fixed regional deck action is precisely the restriction of the
whole-chart action through the actual canonical comparison chain. -/
theorem endomorphism_region (hsquare :
    IsPullback (TopCat.ofHom (regionInclusion D))
      (TopCat.ofHom (D.regionTranslation : C(D.region.top, D.region.top)))
      (TopCat.ofHom (D.translation : C(D.chart, D.chart)))
      (TopCat.ofHom (regionInclusion D))) :
    (openModuleRestriction ℝ (TopCat.ofHom (punctureInclusion D.target D.omitted))
        (punctureInclusion_open D.target D.omitted)).rightDerivedFunctorPlus.map
      (endomorphism D) ≫ (regionComparison D).hom =
      (regionComparison D).hom ≫ D.regionEnd := by
  rw [regionEnd_eqToHom]
  exact nativeCoefficientAction_open
    (TopCat.ofHom (map D)) (TopCat.ofHom D.projection)
    (TopCat.ofHom (D.translation : C(D.chart, D.chart)))
    (TopCat.ofHom (D.regionTranslation : C(D.region.top, D.region.top)))
    (translation_over D) D.translation_over
    (TopCat.ofHom (regionInclusion D)) (TopCat.ofHom (punctureInclusion D.target D.omitted))
    (regionInclusion_open D) (punctureInclusion_open D.target D.omitted)
    (region_isPullback D) hsquare

end ChartDeck
end
end Submission.hs304_concrete_character_measures.Descent
