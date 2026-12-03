import Submission.Obl.hs304_open_core_image_duality.OpenRestrictionUniqueness

set_option autoImplicit false

namespace Submission.Obl.hs304_native_character_projectors_of_generator

open CategoryTheory
open Submission.Lib.HS304SheafWitt Submission.Lib.HS304DerivedSheaves
open scoped Submission.Lib.HS304DerivedSheaves

noncomputable section

local instance (X : TopCat.{0}) : HasDerivedCategory (RealSheaf X) := derivedChoice X

/-- Use the accepted comparison with the actual derived inverse image. -/
abbrev ambientRestrictionPullbackIso {X U : TestSpace}
    (i : C(U.top, X.top)) (hi : Topology.IsOpenEmbedding i)
    (R : OpenRestriction X U i hi) :
    R.functor ≅ derivedPullback (R := ℝ) (TopCat.ofHom i) :=
  Submission.Obl.hs304_open_core_image_duality.openRestrictionPullbackComparison i hi R

end
end Submission.Obl.hs304_native_character_projectors_of_generator
