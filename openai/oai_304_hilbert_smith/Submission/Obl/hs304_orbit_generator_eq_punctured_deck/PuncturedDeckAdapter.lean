-- Adapted from this LOT tree, o239 `hs304_native_orbit_generator_isometry`,
-- session x1000, commit fffa3467 (branch x1000 at 207751e7),
-- Submission/Obl/hs304_native_orbit_generator_isometry/PuncturedDeckAdapter.lean.
-- Only the namespace was renamed into this obligation's namespace.
import Submission.Lib.HS304PuncturedDeck
import Submission.Obl.hs304_orbit_generator_eq_punctured_deck.CompactSourceTopology
import Submission.Obl.hs304_orbit_generator_eq_punctured_deck.DerivedOpenSquareConstants

set_option autoImplicit false
set_option backward.defeqAttrib.useBackward true
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace Submission.Obl.hs304_orbit_generator_eq_punctured_deck

open CategoryTheory
open Submission.Lib.HS304CharacterGeometry Submission.Lib.HS304SheafWitt
open Submission.Lib.HS304DerivedSheaves Submission.Lib.HS304PuncturedDeck
open Submission.Lib.HS304SheafCharacters
open scoped Submission.Lib.HS304DerivedSheaves

noncomputable section

local instance puncturedAdapterDerived (Z : TopCat.{0}) :
    HasDerivedCategory (RealSheaf Z) := derivedChoice Z
local instance puncturedAdapterCoreTriangulated (Z : TopCat.{0}) :
    (testObjects Z).IsTriangulated := testObjects_triangulated Z
local instance puncturedAdapterLocalTriangulated {Z : TestSpace} (L : LocalCategoryData Z) :
    L.objects.IsTriangulated := L.triangulated

variable {j p : ℕ} [Fact p.Prime] (C : Chart j p) (X : TestSpace) (t : C(C.Orbit, X.top))

local instance puncturedAdapterAction : AddAction (PadicInt p) C.W := C.action
local instance puncturedAdapterContinuous : ContinuousVAdd (PadicInt p) C.W := C.continuousAction

theorem puncturedDeck_region : (ofChart C X t).region = finiteSourceTest C X t := rfl

theorem puncturedDeck_projection :
    (ofChart C X t).projection = finiteSourceProjection C X t := rfl

theorem puncturedDeck_inclusion :
    (ofChart C X t).regionInclusion = finiteSourceInclusion C X t := rfl

theorem puncturedDeck_translation :
    (ofChart C X t).regionTranslation = finiteSourceTranslation C X t (-1) := rfl

theorem puncturedDeck_coefficient :
    (ofChart C X t).restrictedCoefficientIso =
      squareConstantRestrictionIso ℝ realComplexPlaneModule
        (TopCat.ofHom (finiteSourceInclusion C X t))
        (finiteSourceInclusion_open C X t) := rfl

theorem puncturedDeck_form (T : Geometry j) :
    (ofChart C X t).form T = spectralForm T C X t := rfl

theorem puncturedDeck_ambientIso (T : Geometry j) [IsIso (planeCoefficientMap T)] :
    (ofChart C X t).ambientIso T = totalAmbientIso T C X t := rfl

theorem puncturedDeck_nativeEnd_map (T : Geometry j) [IsIso (planeCoefficientMap T)] :
    (localInclusion (T.localData (puncture X (t C.infinity)))).map
        ((ofChart C X t).nativeEnd T) =
      ((ofChart C X t).comparison T).hom ≫ (ofChart C X t).regionEnd ≫
        ((ofChart C X t).comparison T).inv :=
  (localInclusion (T.localData (puncture X (t C.infinity)))).map_preimage _

end
end Submission.Obl.hs304_orbit_generator_eq_punctured_deck
