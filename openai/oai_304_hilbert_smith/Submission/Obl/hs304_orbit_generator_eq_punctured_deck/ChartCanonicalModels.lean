-- Adapted from this LOT tree, o239 `hs304_native_orbit_generator_isometry`,
-- session x1000, commit b2af70e0 (branch x1000 at 207751e7),
-- Submission/Obl/hs304_native_orbit_generator_isometry/ChartCanonicalModels.lean.
-- Only the namespace was renamed into this obligation's namespace.
import Submission.Obl.hs304_orbit_generator_eq_punctured_deck.PuncturedDeckAdapter

set_option autoImplicit false
set_option backward.defeqAttrib.useBackward true
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1000000

namespace Submission.Obl.hs304_orbit_generator_eq_punctured_deck

open CategoryTheory Topology
open Submission.Lib.HS304SheafWitt Submission.Lib.HS304CharacterGeometry
open Submission.Lib.HS304DerivedSheaves Submission.Lib.HS304TestTopology
open Submission.Lib.HS304PuncturedDeck
open Submission.Lib.HS304SheafCharacters
open scoped Submission.Lib.HS304DerivedSheaves

noncomputable section

local instance chartCanonicalDerived (Z : TopCat.{0}) :
    HasDerivedCategory (RealSheaf Z) := derivedChoice Z
local instance chartCanonicalRestrictionAdditive {U Z : TopCat.{0}}
    (i : U ⟶ Z) (hi : IsOpenEmbedding i) :
    (openModuleRestriction ℝ i hi).Additive where
  map_add := by intros; rfl

variable {j p : ℕ} [Fact p.Prime] (C : Chart j p) (X : TestSpace) (t : C(C.Orbit, X.top))

local instance chartCanonicalCompactAction : AddAction (PadicInt p) (OnePoint C.W) :=
  C.compactAction
local instance chartCanonicalCompactContinuous : ContinuousVAdd (PadicInt p) (OnePoint C.W) :=
  C.continuousCompactAction
local instance chartCanonicalAction : AddAction (PadicInt p) C.W := C.action
local instance chartCanonicalContinuous : ContinuousVAdd (PadicInt p) C.W := C.continuousAction

def canonicalPunctureRestriction : Ambient X.top ⥤ Ambient (puncture X (t C.infinity)).top :=
  (openModuleRestriction ℝ (TopCat.ofHom (punctureInclusion X (t C.infinity)))
    (punctureInclusion_open X (t C.infinity))).rightDerivedFunctorPlus

def canonicalSphereFiniteIso :
    (canonicalPunctureRestriction C X t).obj
        ((derivedPush (TopCat.ofHom (C.testMap X t))).obj
          (Chart.coefficient (TestSpace.sphere (2 * j + 3)).top)) ≅
      (derivedPush (TopCat.ofHom (finiteSourceProjection C X t))).obj
        (Chart.coefficient (finiteSourceTest C X t).top) :=
  (derivedPushforwardOpenSquareIso ℝ (TopCat.ofHom (C.testMap X t))
    (TopCat.ofHom (finiteSourceProjection C X t))
    (TopCat.ofHom (finiteSourceInclusion C X t))
    (TopCat.ofHom (punctureInclusion X (t C.infinity)))
    (finiteSourceInclusion_open C X t) (punctureInclusion_open X (t C.infinity))
    (finiteSource_isPullback C X t)).app _ ≪≫
  (derivedPush (TopCat.ofHom (finiteSourceProjection C X t))).mapIso
    (squareConstantRestrictionIso ℝ realComplexPlaneModule
      (TopCat.ofHom (finiteSourceInclusion C X t)) (finiteSourceInclusion_open C X t))

def canonicalCompactFiniteIso :
    (canonicalPunctureRestriction C X t).obj
        ((derivedPush (TopCat.ofHom (t.comp C.orbitMap))).obj
          (Chart.coefficient (TopCat.of (OnePoint C.W)))) ≅
      (derivedPush (TopCat.ofHom (finiteSourceProjection C X t))).obj
        (Chart.coefficient (finiteSourceTest C X t).top) :=
  (derivedPushforwardOpenSquareIso ℝ (TopCat.ofHom (t.comp C.orbitMap))
    (TopCat.ofHom (finiteSourceProjection C X t))
    (TopCat.ofHom (finiteSourceCompactInclusion C X t))
    (TopCat.ofHom (punctureInclusion X (t C.infinity)))
    (finiteSourceCompactInclusion_open C X t) (punctureInclusion_open X (t C.infinity))
    (compactTestMap_finiteSource_isPullback C X t)).app _ ≪≫
  (derivedPush (TopCat.ofHom (finiteSourceProjection C X t))).mapIso
    (squareConstantRestrictionIso ℝ realComplexPlaneModule
      (TopCat.ofHom (finiteSourceCompactInclusion C X t))
      (finiteSourceCompactInclusion_open C X t))

def specifiedPunctureRestrictionIso (T : Geometry j) :
    restriction T X (t C.infinity) ≅ canonicalPunctureRestriction C X t :=
  Submission.Lib.HS304SheetGeometry.restrictionDerivedIso
    (punctureInclusion X (t C.infinity)) (punctureInclusion_open X (t C.infinity))
    (T.localTheory.ambientRestriction X (puncture X (t C.infinity))
      (punctureInclusion X (t C.infinity)) (punctureInclusion_open X (t C.infinity)))

theorem puncturedDeck_comparison_factorization (T : Geometry j)
    [IsIso (planeCoefficientMap T)] :
    (ofChart C X t).comparison T = totalAmbientIso T C X t ≪≫
      (specifiedPunctureRestrictionIso C X t T).app _ ≪≫ canonicalSphereFiniteIso C X t := rfl


end
end Submission.Obl.hs304_orbit_generator_eq_punctured_deck
