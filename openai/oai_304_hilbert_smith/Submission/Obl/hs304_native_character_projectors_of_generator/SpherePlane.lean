-- Adapted from this LOT tree, obligation o215, session x0775, commit 9ea454d.
-- Original source: Submission/Obl/hs304_canonical_orbit_spectral_forms/SpherePlane.lean.
-- Earlier source attributions are retained below.
-- Adapted from this LOT tree, o166/x0611, commit b60178b,
-- Submission/Obl/hs304_concrete_character_measures/SpherePlane.lean.
-- Retains only the sphere-plane abbreviation needed for coefficient comparisons.
import Submission.Obl.hs304_native_character_projectors_of_generator.FormClassMap

namespace Submission.Obl.hs304_native_character_projectors_of_generator

open Submission.Lib.HS304SheafWitt

noncomputable section

abbrev spherePlane {j : ℕ} (T : Geometry j) :=
  Submission.Lib.HS304CharacterGeometry.spherePlane T

end
end Submission.Obl.hs304_native_character_projectors_of_generator
