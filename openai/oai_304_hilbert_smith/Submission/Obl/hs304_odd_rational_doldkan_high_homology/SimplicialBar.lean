import Mathlib
import ChallengeDeps

/-!
Readability abbreviations for a composite of existing Mathlib functors.
The frozen child types expand these composites and need no new library.
-/

namespace Submission.Obl.hs304_odd_rational_doldkan_high_homology

open CategoryTheory

/-- The nerve of the additive group of a rational vector space, using
Mathlib's group type-tag, single-object category, and nerve functors. -/
def additiveNerve : ModuleCat.{0} ℚ ⥤ SSet.{0} :=
  forget₂ (ModuleCat.{0} ℚ) AddCommGrpCat.{0} ⋙
    AddCommGrpCat.toCommGrp ⋙ forget₂ CommGrpCat.{0} GrpCat.{0} ⋙
      forget₂ GrpCat.{0} MonCat.{0} ⋙ MonCat.toCat ⋙ CategoryTheory.nerveFunctor

/-- The diagonal of the degreewise additive nerves. -/
def barDiagonal (A : SimplicialObject (ModuleCat.{0} ℚ)) : SSet.{0} :=
  CategoryTheory.Functor.diag _ ⋙
    CategoryTheory.Functor.uncurry.obj (A ⋙ additiveNerve)

end Submission.Obl.hs304_odd_rational_doldkan_high_homology
