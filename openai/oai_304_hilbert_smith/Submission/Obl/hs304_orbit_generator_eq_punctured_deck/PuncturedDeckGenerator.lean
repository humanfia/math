-- Adapted from this LOT tree, o239 `hs304_native_orbit_generator_isometry`,
-- session x1000 (uncommitted work filed by lot as x1000 stopped), commit 207751e7 (branch x1000 at 207751e7),
-- Submission/Obl/hs304_native_orbit_generator_isometry/PuncturedDeckGenerator.lean.
-- The namespace was renamed into this obligation's namespace. x1212 rewrote the
-- proofs of nativeDeck_ambient_total and nativeDeck_eq_pinned, whose `let`-based
-- versions did not check.
import Submission.Obl.hs304_orbit_generator_eq_punctured_deck.ChartCanonicalTranslation
import Submission.Obl.hs304_orbit_generator_eq_punctured_deck.ChartCanonicalCollapse

set_option autoImplicit false
set_option backward.defeqAttrib.useBackward true
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1000000

namespace Submission.Obl.hs304_orbit_generator_eq_punctured_deck

open CategoryTheory
open Submission.Lib.HS304SheafWitt Submission.Lib.HS304CharacterGeometry
open Submission.Lib.HS304PuncturedDeck

noncomputable section

local instance deckGeneratorDerived (Z : TopCat.{0}) :
    HasDerivedCategory (RealSheaf Z) := derivedChoice Z
local instance deckGeneratorCoreTriangulated (Z : TopCat.{0}) :
    (testObjects Z).IsTriangulated := testObjects_triangulated Z
local instance deckGeneratorLocalTriangulated {Z : TestSpace} (L : LocalCategoryData Z) :
    L.objects.IsTriangulated := L.triangulated

variable {j p : ℕ} [Fact p.Prime] (T : Geometry j) (C : Chart j p)
    (X : TestSpace) (t : C(C.Orbit, X.top))

def specifiedSphereFiniteIso :
    (restriction T X (t C.infinity)).obj
        ((derivedPush (TopCat.ofHom (C.testMap X t))).obj
          (Chart.coefficient (TestSpace.sphere (2 * j + 3)).top)) ≅
      (derivedPush (TopCat.ofHom (finiteSourceProjection C X t))).obj
        (Chart.coefficient (finiteSourceTest C X t).top) :=
  (specifiedPunctureRestrictionIso C X t T).app _ ≪≫ canonicalSphereFiniteIso C X t

def specifiedCompactFiniteIso :
    (restriction T X (t C.infinity)).obj
        ((derivedPush (TopCat.ofHom (t.comp C.orbitMap))).obj
          (Chart.coefficient (TopCat.of (OnePoint C.W)))) ≅
      (derivedPush (TopCat.ofHom (finiteSourceProjection C X t))).obj
        (Chart.coefficient (finiteSourceTest C X t).top) :=
  (specifiedPunctureRestrictionIso C X t T).app _ ≪≫ canonicalCompactFiniteIso C X t

theorem specifiedSphereFiniteIso_collapse :
    C.kappa T X t ≫ (specifiedSphereFiniteIso T C X t).hom =
      (specifiedCompactFiniteIso T C X t).hom := by
  have hn := (specifiedPunctureRestrictionIso C X t T).hom.naturality
    (C.collapseComparison X t)
  have h := congrArg (fun z => z ≫ (canonicalSphereFiniteIso C X t).hom) hn
  simpa only [specifiedSphereFiniteIso, specifiedCompactFiniteIso, Chart.kappa,
    Iso.trans_hom, Iso.app_hom, Category.assoc, canonicalSphereFiniteIso_collapse] using h

theorem specifiedCompactFiniteIso_translation :
    restrictedTestOrbitTranslation C T X t ≫ (specifiedCompactFiniteIso T C X t).hom =
      (specifiedCompactFiniteIso T C X t).hom ≫ (ofChart C X t).regionEnd := by
  have hn := (specifiedPunctureRestrictionIso C X t T).hom.naturality
    (testOrbitTranslation C X t)
  have h := congrArg (fun z => z ≫ (canonicalCompactFiniteIso C X t).hom) hn
  simpa only [specifiedCompactFiniteIso, restrictedTestOrbitTranslation,
    Iso.trans_hom, Iso.app_hom, Category.assoc, canonicalCompactFiniteIso_translation] using h

theorem specifiedSphereFiniteIso_collapsedTranslation [IsIso (C.kappa T X t)] :
    collapsedLiteralGenerator C T X t ≫ (specifiedSphereFiniteIso T C X t).hom =
      (specifiedSphereFiniteIso T C X t).hom ≫ (ofChart C X t).regionEnd := by
  apply (cancel_epi (C.kappa T X t)).1
  simp only [collapsedLiteralGenerator, Category.assoc, IsIso.hom_inv_id_assoc]
  rw [specifiedSphereFiniteIso_collapse, ← Category.assoc,
    specifiedSphereFiniteIso_collapse, specifiedCompactFiniteIso_translation]

theorem nativeDeck_ambient_total [IsIso (planeCoefficientMap T)]
    [IsIso (C.kappa T X t)] :
    (localInclusion (T.localData (puncture X (t C.infinity)))).map
        ((ofChart C X t).nativeEnd T) ≫ (totalAmbientIso T C X t).hom =
      (totalAmbientIso T C X t).hom ≫ collapsedLiteralGenerator C T X t := by
  have hc := specifiedSphereFiniteIso_collapsedTranslation T C X t
  have key : (specifiedSphereFiniteIso T C X t).hom ≫ (ofChart C X t).regionEnd ≫
      (specifiedSphereFiniteIso T C X t).inv = collapsedLiteralGenerator C T X t := by
    rw [← Category.assoc, ← hc, Category.assoc, Iso.hom_inv_id, Category.comp_id]
  have hE : (ofChart C X t).comparison T =
      totalAmbientIso T C X t ≪≫ specifiedSphereFiniteIso T C X t := rfl
  rw [puncturedDeck_nativeEnd_map, hE]
  simp only [Iso.trans_hom, Iso.trans_inv, Category.assoc, Iso.inv_hom_id, Category.comp_id]
  rw [key]

/-- The exact coefficient/orbit/collapse generator is the concrete native
endomorphism specified by the accepted punctured-deck definitions. -/
theorem nativeDeck_eq_pinned [IsIso (planeCoefficientMap T)]
    [IsIso C.orbitUnit] [IsIso (C.kappa T X t)] :
    (localInclusion (T.localData (puncture X (t C.infinity)))).map
        ((ofChart C X t).nativeEnd T) =
      (orbitToNativeIso T C X t).inv ≫ restrictedLiteralGenerator C T X t ≫
        (orbitToNativeIso T C X t).hom := by
  have hv := (localInclusion (T.localData (puncture X (t C.infinity)))).map_preimage
    ((orbitToNativeIso T C X t).inv ≫ restrictedLiteralGenerator C T X t ≫
      (orbitToNativeIso T C X t).hom)
  have hvt := pinnedGenerator_ambient_total C T X t _ hv
  have h3 := (nativeDeck_ambient_total T C X t).trans
    (hvt.symm.trans (congrArg (fun z => z ≫ (totalAmbientIso T C X t).hom) hv))
  exact (cancel_mono (totalAmbientIso T C X t).hom).1 h3

end
end Submission.Obl.hs304_orbit_generator_eq_punctured_deck
