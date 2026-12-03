-- Adapted from this LOT tree, obligation o215, session x0775, commit 9ea454d.
-- Original source: Submission/Obl/hs304_canonical_orbit_spectral_forms/FormClassMap.lean.
-- Earlier source attributions are retained below.
-- Adapted from this LOT tree, o166/x0611, commit b60178b,
-- Submission/Obl/hs304_concrete_character_measures/FormClassMap.lean.
-- Uses the accepted elementary wrappers and the elementaryFunctor construction
-- from the same branch, SquarePlane.lean; unused Witt class helpers are omitted.
import Submission.Lib.HS304CharacterGeometry.Model
import Submission.Lib.HS304CategoricalForms.DualityFunctor

set_option autoImplicit false
set_option backward.defeqAttrib.useBackward true
set_option backward.isDefEq.respectTransparency false

namespace Submission.Obl.hs304_native_character_projectors_of_generator.ConcreteBridge

open CategoryTheory CategoryTheory.Limits Submission.Lib

variable {C B : Type*} [Category* C] [Category* B] [Preadditive C] [Preadditive B]
  [HasShift C ℤ] [HasShift B ℤ] [HasZeroObject C] [HasZeroObject B]
  [∀ n : ℤ, (shiftFunctor C n).Additive] [∀ n : ℤ, (shiftFunctor B n).Additive]
  [Pretriangulated C] [Pretriangulated B]

abbrev forget (D : HS304SheafWitt.Duality C) := HS304CharacterGeometry.elementaryDuality D

abbrev abstractForm (D : HS304SheafWitt.Duality C) (A : D.Form) :=
  HS304CharacterGeometry.elementaryForm D A

abbrev elementaryFunctor {D : HS304SheafWitt.Duality C} {E : HS304SheafWitt.Duality B}
    (F : HS304SheafWitt.DualityFunctor D E) :
    HS304CategoricalForms.DualityFunctor (forget D) (forget E) :=
  ⟨F.functor, F.comparison, F.coherent⟩

end Submission.Obl.hs304_native_character_projectors_of_generator.ConcreteBridge
