-- Adapted from this LOT tree, o239 `hs304_native_orbit_generator_isometry`,
-- session x1000 (uncommitted work filed by lot as x1000 stopped), commit 207751e7 (branch x1000 at 207751e7),
-- Submission/Obl/hs304_native_orbit_generator_isometry/ChartCanonicalCollapse.lean.
-- The namespace was renamed into this obligation's namespace; x1000's final
-- `simpa` normalization failed to check and is replaced by `exact h` (x1212).
import Submission.Obl.hs304_orbit_generator_eq_punctured_deck.ChartCanonicalModels
import Submission.Obl.hs304_orbit_generator_eq_punctured_deck.DerivedOpenConstantSource

set_option autoImplicit false
set_option backward.defeqAttrib.useBackward true
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1000000

namespace Submission.Obl.hs304_orbit_generator_eq_punctured_deck

open CategoryTheory Topology
open Submission.Lib.HS304SheafWitt Submission.Lib.HS304CharacterGeometry
open Submission.Lib.HS304DerivedSheaves Submission.Lib.HS304TestTopology
open Submission.Lib.HS304SheafCharacters
open scoped Submission.Lib.HS304DerivedSheaves

noncomputable section

local instance chartCanonicalCollapseDerived (Z : TopCat.{0}) :
    HasDerivedCategory (RealSheaf Z) := derivedChoice Z
local instance chartCanonicalCollapseRestrictionAdditive {U Z : TopCat.{0}}
    (i : U ⟶ Z) (hi : IsOpenEmbedding i) :
    (openModuleRestriction ℝ i hi).Additive where
  map_add := by intros; rfl

variable {j p : ℕ} [Fact p.Prime] (C : Chart j p) (X : TestSpace) (t : C(C.Orbit, X.top))

theorem canonicalSphereFiniteIso_collapse :
    (canonicalPunctureRestriction C X t).map (C.collapseComparison X t) ≫
        (canonicalSphereFiniteIso C X t).hom = (canonicalCompactFiniteIso C X t).hom := by
  have h := canonicalConstantSourceMap_openBaseChange ℝ realComplexPlaneModule
    (X := (TestSpace.sphere (2 * j + 3)).top) (Y := TopCat.of (OnePoint C.W))
    (Z := X.top) (U := (finiteSourceTest C X t).top)
    (V := (puncture X (t C.infinity)).top)
    (TopCat.ofHom C.collapse) (TopCat.ofHom (t.comp C.orbitMap))
    (TopCat.ofHom (finiteSourceProjection C X t))
    (TopCat.ofHom (finiteSourceInclusion C X t))
    (TopCat.ofHom (finiteSourceCompactInclusion C X t))
    (TopCat.ofHom (punctureInclusion X (t C.infinity)))
    (finiteSourceInclusion_open C X t) (finiteSourceCompactInclusion_open C X t)
    (punctureInclusion_open X (t C.infinity))
    (collapse_finiteSource_isPullback C X t)
    (compactTestMap_finiteSource_isPullback C X t)
    (finiteSource_isPullback C X t)
  exact h

end
end Submission.Obl.hs304_orbit_generator_eq_punctured_deck
