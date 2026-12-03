-- Ported from this LOT tree, o254 `hs304_punctured_deck_transport_descent`, commit df25acf3,
-- Submission/Obl/hs304_punctured_deck_transport_descent/NativeNormalization.lean; only its module path and namespace were changed.
-- Its own provenance comments follow.
-- From this LOT tree, o254/x1231, commit ead9d77a.
import Submission.Lib.HS304PuncturedDeck

set_option autoImplicit false
set_option backward.defeqAttrib.useBackward true
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option linter.style.haveILetI false

namespace Submission.hs304_concrete_character_measures.Descent

open CategoryTheory CategoryTheory.Limits
open Submission.Lib.HS304SheafWitt Submission.Lib.HS304CharacterGeometry
open Submission.Lib.HS304PuncturedDeck

noncomputable section

local instance normalizationDerived (X : TopCat.{0}) : HasDerivedCategory (RealSheaf X) :=
  derivedChoice X
local instance normalizationCore (X : TopCat.{0}) : (testObjects X).IsTriangulated :=
  testObjects_triangulated X
local instance normalizationLocal {X : TestSpace} (L : LocalCategoryData X) :
    L.objects.IsTriangulated := L.triangulated

/-- The defining lift retains its precise ambient endomorphism. -/
theorem nativeEnd_map {j : ℕ} (D : Data j) (T : Geometry j)
    [IsIso (planeCoefficientMap T)] :
    (localInclusion (T.localData (puncture D.target D.omitted))).map (D.nativeEnd T) =
      (D.comparison T).hom ≫ D.regionEnd ≫ (D.comparison T).inv := by
  exact Functor.map_preimage _ _

/-- An exact square through the fixed comparison identifies a proposed map
with the frozen native endomorphism. -/
theorem nativeEnd_eq_of_square {j : ℕ} (D : Data j) (T : Geometry j)
    [IsIso (planeCoefficientMap T)] (u : End (D.form T).obj)
    (h : (localInclusion (T.localData (puncture D.target D.omitted))).map u ≫
      (D.comparison T).hom = (D.comparison T).hom ≫ D.regionEnd) :
    D.nativeEnd T = u := by
  apply (localInclusion (T.localData (puncture D.target D.omitted))).map_injective
  rw [nativeEnd_map]
  rw [← Category.assoc, ← h, Category.assoc, Iso.hom_inv_id, Category.comp_id]

/-- Pairing preservation follows once the actual descended isometry has the
exact fixed coefficient square. No cohomology comparison suffices here. -/
theorem nativeEnd_preserves_of_isometry {j : ℕ} (D : Data j) (T : Geometry j)
    [IsIso (planeCoefficientMap T)]
    (e : (D.form T).Isometry (D.form T))
    (h : (localInclusion (T.localData (puncture D.target D.omitted))).map e.iso.hom ≫
      (D.comparison T).hom = (D.comparison T).hom ≫ D.regionEnd) :
    D.nativeEnd T ≫ (D.form T).pairing.hom ≫
      (T.localTheory.duality (puncture D.target D.omitted)).map (D.nativeEnd T) =
        (D.form T).pairing.hom := by
  rw [nativeEnd_eq_of_square D T e.iso.hom h]
  exact e.preserves

end
end Submission.hs304_concrete_character_measures.Descent
