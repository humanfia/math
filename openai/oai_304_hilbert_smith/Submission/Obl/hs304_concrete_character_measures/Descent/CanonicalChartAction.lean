-- Ported from this LOT tree, o254 `hs304_punctured_deck_transport_descent`, commit df25acf3,
-- Submission/Obl/hs304_punctured_deck_transport_descent/CanonicalChartAction.lean; only its module path and namespace were changed.
-- Its own provenance comments follow.
import Submission.Obl.hs304_concrete_character_measures.Descent.CanonicalChartLift
import Submission.Obl.hs304_concrete_character_measures.Descent.CoefficientFrames
import Submission.Obl.hs304_connected_open_square_plane_transport

set_option autoImplicit false
set_option backward.defeqAttrib.useBackward true
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1000000

namespace Submission.hs304_concrete_character_measures.Descent

open CategoryTheory Topology
open Submission.Lib.HS304SheafWitt Submission.Lib.HS304DerivedSheaves
open Submission.Lib.HS304CharacterGeometry Submission.Lib.HS304CharacterRefinement
open Submission.Lib.HS304TestTopology Submission.Lib.HS304PuncturedDeck
open Submission.Lib.HS304SheafCharacters
open scoped Submission.Lib.HS304DerivedSheaves

noncomputable section

local instance chartActionDerived (X : TopCat.{0}) :
    HasDerivedCategory (RealSheaf X) := derivedChoice X
local instance chartActionCore (X : TopCat.{0}) :
    (testObjects X).IsTriangulated := testObjects_triangulated X
local instance chartActionLocal {X : TestSpace} (L : LocalCategoryData X) :
    L.objects.IsTriangulated := L.triangulated

/-- The coefficient-one transport square is independent of the frame
of a constant plane on a connected source. -/
theorem canonicalPlanePush_square_change_frame (X : TopCat.{0}) [PreconnectedSpace X]
    (q : X ⟶ X) {A : Ambient X} (v : A ⟶ (derivedPush q).obj A)
    (c₁ c₂ : A ≅ Chart.coefficient X)
    (h : v ≫ (derivedPush q).map c₁.hom = c₁.hom ≫
      canonicalConstantDerivedPush ℝ realComplexPlaneModule q) :
    v ≫ (derivedPush q).map c₂.hom = c₂.hom ≫
      canonicalConstantDerivedPush ℝ realComplexPlaneModule q := by
  let F := derivedPush q
  let u := canonicalConstantDerivedPush ℝ realComplexPlaneModule q
  change v ≫ F.map c₁.hom = c₁.hom ≫ u at h
  have hv : v = c₁.hom ≫ u ≫ F.map c₁.inv := by
    have hh := congrArg (fun k => k ≫ F.map c₁.inv) h
    simp only [Category.assoc, ← F.map_comp, Iso.hom_inv_id, F.map_id] at hh
    erw [Category.comp_id] at hh
    exact hh
  rw [hv, canonicalPlanePush_frame_independent X q c₁ c₂]
  simp only [Category.assoc, ← (derivedPush q).map_comp,
    Iso.inv_hom_id, (derivedPush q).map_id]
  erw [Category.comp_id]

namespace ChartDeck

variable {j : ℕ} (D : Data j) (T : Geometry j) [IsIso (planeCoefficientMap T)]

/-- The literal whole-chart restriction of the given sphere plane. -/
abbrev sourceForm :=
  Submission.Obl.hs304_connected_open_square_plane_transport.openPlane
    T D.chart D.inclusion D.inclusion_open

/-- The accepted square-source isometry may be framed by the actual
global coefficient unit, with its exact coefficient-one square. -/
theorem exists_coefficientUnit_isometry :
    ∃ e : (sourceForm D T).Isometry
        ((T.localTheory.proper (space D) (space D)
          (D.translation : C(D.chart, D.chart)) D.translation.isProperMap).toDualityFunctor.mapForm
            (sourceForm D T)),
      (localInclusion (T.localData (space D))).map e.iso.hom ≫
        ((T.localTheory.properUnderlying (space D) (space D)
          (D.translation : C(D.chart, D.chart)) D.translation.isProperMap).app
            (sourceForm D T).obj).hom ≫
        (derivedPush (TopCat.ofHom (D.translation : C(D.chart, D.chart)))).map
          (nativeCoefficientUnitIso D T).hom =
      (nativeCoefficientUnitIso D T).hom ≫ (coefficientTranslationIso D).hom := by
  obtain ⟨c, e, he⟩ := Submission.hs304_connected_open_square_plane_transport
    j T D.chart D.connected D.inclusion D.inclusion_open D.translation D.square
      (sourceForm D T) rfl
  refine ⟨e, ?_⟩
  letI : PreconnectedSpace (space D).top :=
    isPreconnected_iff_preconnectedSpace.mp D.connected.isPreconnected
  simpa only [Category.assoc, coefficientTranslationIso, asIso_hom] using
    canonicalPlanePush_square_change_frame (space D).top
    (TopCat.ofHom (D.translation : C(D.chart, D.chart)))
    ((localInclusion (T.localData (space D))).map e.iso.hom ≫
      ((T.localTheory.properUnderlying (space D) (space D)
        (D.translation : C(D.chart, D.chart)) D.translation.isProperMap).app
          (sourceForm D T).obj).hom) c (nativeCoefficientUnitIso D T)
    (by simpa only [Category.assoc] using he)

/-- The canonical global cutoff lift satisfies the exact frozen deck
intertwining equation. All maps and comparisons retain their origins. -/
theorem canonicalLiftedSourceMap_intertwines
    (e : (sourceForm D T).Isometry
      ((T.localTheory.proper (space D) (space D)
        (D.translation : C(D.chart, D.chart)) D.translation.isProperMap).toDualityFunctor.mapForm
          (sourceForm D T)))
    (he : (localInclusion (T.localData (space D))).map e.iso.hom ≫
        ((T.localTheory.properUnderlying (space D) (space D)
          (D.translation : C(D.chart, D.chart)) D.translation.isProperMap).app
            (sourceForm D T).obj).hom ≫
        (derivedPush (TopCat.ofHom (D.translation : C(D.chart, D.chart)))).map
          (nativeCoefficientUnitIso D T).hom =
      (nativeCoefficientUnitIso D T).hom ≫ (coefficientTranslationIso D).hom)
    (hsquare : IsPullback (TopCat.ofHom (regionInclusion D))
      (TopCat.ofHom (D.regionTranslation : C(D.region.top, D.region.top)))
      (TopCat.ofHom (D.translation : C(D.chart, D.chart)))
      (TopCat.ofHom (regionInclusion D)))
    {B : TestCategory (space D).top}
    (a : (T.inclusionDuality (space D)).functor.obj B ⟶ (sourceForm D T).obj) :
    canonicalLiftedSourceMap D T
        (canonicalProperSourceMap T (space D)
          (D.translation : C(D.chart, D.chart)) D.translation.isProperMap
          (sourceForm D T).obj e.iso a) ≫ D.nativeEnd T =
      ((nativeTranslationIso D T).app B).hom ≫ canonicalLiftedSourceMap D T a := by
  rw [canonicalLiftedSourceMap_eq_nativeSourceMap, canonicalLiftedSourceMap_eq_nativeSourceMap]
  exact nativeSourceMap_intertwines D T (sourceForm D T).obj
    (nativeCoefficientUnitIso D T) e.iso he hsquare a

end ChartDeck
end
end Submission.hs304_concrete_character_measures.Descent
