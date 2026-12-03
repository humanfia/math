-- Ported from this LOT tree, o254 `hs304_punctured_deck_transport_descent`, commit df25acf3,
-- Submission/Obl/hs304_punctured_deck_transport_descent/ActionIso.lean; only its module path and namespace were changed.
-- Its own provenance comments follow.
import Submission.Obl.hs304_concrete_character_measures.Descent.NativeNormalization
import Submission.Obl.hs304_orbit_generator_eq_punctured_deck.EqToHomNormalForms
import Submission.Lib.HS304TestTopology.DerivedCanonicalConstants

set_option autoImplicit false
set_option backward.defeqAttrib.useBackward true
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option linter.style.haveILetI false

namespace Submission.hs304_concrete_character_measures.Descent

open CategoryTheory
open Submission.Lib.HS304SheafWitt Submission.Lib.HS304CharacterGeometry
open Submission.Lib.HS304PuncturedDeck

noncomputable section

local instance actionIsoDerived (X : TopCat.{0}) : HasDerivedCategory (RealSheaf X) :=
  derivedChoice X
local instance actionIsoLocal {X : TestSpace} (L : LocalCategoryData X) :
    L.objects.IsTriangulated := L.triangulated

/-- Invariant direct image preserves invertibility of the source action.
The accepted object-level normal form avoids reducing equality of whole functors. -/
theorem derivedInvariantPushEnd_isIso (R : Type) [Ring R] {X Y : TopCat.{0}}
    [HasDerivedCategory.{1} (Submission.Lib.HS304DerivedSheaves.CoeffSheaf R X)]
    [HasDerivedCategory.{1} (Submission.Lib.HS304DerivedSheaves.CoeffSheaf R Y)]
    (q : X ⟶ Y) (g : X ⟶ X) (h : g ≫ q = q)
    {A : Submission.Lib.HS304DerivedSheaves.DerivedSheaves (R := R) X}
    (a : A ⟶ (Submission.Lib.HS304DerivedSheaves.derivedPushforward (R := R) g).obj A)
    [IsIso a] :
    IsIso (Submission.Obl.hs304_orbit_generator_eq_punctured_deck.derivedInvariantPushEnd
      R q g h a) := by
  rw [Submission.Obl.hs304_orbit_generator_eq_punctured_deck.derivedInvariantPushEnd_eqToHom]
  infer_instance

/-- The coefficient-one map is invertible for the literal homeomorphism. -/
theorem constantHomeoPush_isIso (X : TopCat.{0}) (g : X ≃ₜ X)
    (V : ModuleCat.{0} ℝ) :
    IsIso (Submission.Lib.HS304TestTopology.canonicalConstantDerivedPush ℝ V
      (TopCat.ofHom (g : C(X, X)))) :=
  Submission.Lib.HS304TestTopology.canonicalConstantDerivedPush_isIso_of_iso
    ℝ V (TopCat.isoOfHomeo (X := X) (Y := X) g)

/-- Exact ambient invertibility, without a cohomological faithfulness step. -/
theorem regionEnd_isIso {j : ℕ} (D : Data j) : IsIso D.regionEnd := by
  letI := constantHomeoPush_isIso D.region.top D.regionTranslation
    Submission.Lib.HS304SheafCharacters.realComplexPlaneModule
  rw [Submission.Obl.hs304_orbit_generator_eq_punctured_deck.regionEnd_eqToHom]
  infer_instance

/-- Full faithfulness reflects invertibility of the frozen native lift. -/
theorem nativeEnd_isIso {j : ℕ} (D : Data j) (T : Geometry j)
    [IsIso (planeCoefficientMap T)] : IsIso (D.nativeEnd T) := by
  let J := localInclusion (T.localData (puncture D.target D.omitted))
  letI := regionEnd_isIso D
  haveI : IsIso (J.map (D.nativeEnd T)) := by
    rw [nativeEnd_map]
    infer_instance
  exact isIso_of_fully_faithful J _

/-- The isomorphism has exactly the frozen native endomorphism as its forward map. -/
def nativeActionIso {j : ℕ} (D : Data j) (T : Geometry j)
    [IsIso (planeCoefficientMap T)] : (D.form T).obj ≅ (D.form T).obj := by
  letI := nativeEnd_isIso D T
  exact asIso (D.nativeEnd T)

theorem nativeActionIso_hom {j : ℕ} (D : Data j) (T : Geometry j)
    [IsIso (planeCoefficientMap T)] : (nativeActionIso D T).hom = D.nativeEnd T := rfl

end
end Submission.hs304_concrete_character_measures.Descent
