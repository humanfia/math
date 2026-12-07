-- Adapted from: here:o166
-- Source: session x0611, commit 026b779, Submission/Obl/hs304_concrete_character_measures/RestrictionComparison.lean.
import Submission.Lib.HS304SheafWitt.Basic
import Submission.Lib.HS304TestTopology.OpenSquareBaseChange
import Submission.Lib.HS304DerivedSheaves.DerivedPullback

set_option autoImplicit false
set_option backward.defeqAttrib.useBackward true
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace Submission.Lib.HS304OpenCoefficientTransport

open CategoryTheory
open Submission.Lib.HS304SheafWitt Submission.Lib.HS304DerivedSheaves
open scoped Submission.Lib.HS304DerivedSheaves

noncomputable section

local instance restrictionComparisonDerivedChoice (X : TopCat.{0}) :
    HasDerivedCategory (RealSheaf X) := derivedChoice X
local instance restrictionComparisonAdditive {X U : TestSpace}
    (i : C(U.top, X.top)) (hi : Topology.IsOpenEmbedding i) :
    (openSheafRestriction i hi).Additive := openRestrictionAdditive i hi

/-- The comparison on all cochains identifies a supplied ambient restriction
with the actual chosen derived functor. -/
def ambientRestrictionDerivedIso {X U : TestSpace}
    (i : C(U.top, X.top)) (hi : Topology.IsOpenEmbedding i)
    (R : OpenRestriction X U i hi) :
    R.functor ≅ (openSheafRestriction i hi).rightDerivedFunctorPlus := by
  letI : R.functor.IsRightDerivedFunctor R.comparison.hom
      (CochainComplex.Plus.quasiIso (RealSheaf X.top)) :=
    Functor.isRightDerivedFunctor_of_inverts _ R.functor R.comparison.symm
  exact Functor.rightDerivedUnique _ _ R.comparison.hom
    (openSheafRestriction i hi).rightDerivedFunctorPlusUnit
    (CochainComplex.Plus.quasiIso (RealSheaf X.top))

/-- Every supplied ambient open restriction is canonically the actual
inverse image; its cochain comparison determines the identification. -/
def ambientRestrictionPullbackIso {X U : TestSpace}
    (i : C(U.top, X.top)) (hi : Topology.IsOpenEmbedding i)
    (R : OpenRestriction X U i hi) :
    R.functor ≅ derivedPullback (R := ℝ) (TopCat.ofHom i) :=
  ambientRestrictionDerivedIso i hi R ≪≫
    derivedPlusNatIso (Submission.Lib.HS304TestTopology.openRestrictionPullbackIso ℝ
      (TopCat.ofHom i) hi)

end
end Submission.Lib.HS304OpenCoefficientTransport
