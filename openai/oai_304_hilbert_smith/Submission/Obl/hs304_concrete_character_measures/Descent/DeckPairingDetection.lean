-- Ported from this LOT tree, o254 `hs304_punctured_deck_transport_descent`, commit df25acf3,
-- Submission/Obl/hs304_punctured_deck_transport_descent/DeckPairingDetection.lean; only its module path and namespace were changed.
-- Its own provenance comments follow.
import Submission.Obl.hs304_concrete_character_measures.Descent.ProperPairingDetection
import Submission.Obl.hs304_concrete_character_measures.Descent.GlobalComparison

set_option autoImplicit false
set_option maxHeartbeats 1600000
set_option backward.defeqAttrib.useBackward true
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option linter.style.haveILetI false

namespace Submission.hs304_concrete_character_measures.Descent

open CategoryTheory TopologicalSpace Topology
open Submission.Lib.HS304SheafWitt Submission.Lib.HS304DerivedSheaves
open Submission.Lib.HS304CharacterGeometry Submission.Lib.HS304PuncturedDeck
open Submission.Lib.HS304CharacterRefinement
open scoped Submission.Lib.HS304DerivedSheaves

noncomputable section

local instance deckPairingDetectionDerived (X : TopCat.{0}) :
    HasDerivedCategory (RealSheaf X) := derivedChoice X
local instance deckPairingDetectionCore (X : TopCat.{0}) :
    (testObjects X).IsTriangulated := testObjects_triangulated X
local instance deckPairingDetectionTriangulated {X : TestSpace}
    (L : LocalCategoryData X) : L.objects.IsTriangulated := L.triangulated
local instance deckPairingDetectionRestrictionAdditive {X U : TestSpace}
    (i : C(U.top, X.top)) (hi : IsOpenEmbedding i) :
    (openSheafRestriction i hi).Additive := openRestrictionAdditive i hi

/-- Actual ambient restriction to the punctured preimage, on every
global sphere core object, before any coefficient presentation. -/
abbrev deckSourceRestriction {j : ℕ} (D : Data j) :=
  testInclusion (TestSpace.sphere (2 * j + 3)).top ⋙
    (openSheafRestriction D.regionInclusion D.regionInclusion_open).rightDerivedFunctorPlus

/-- The literal specified punctured native sphere direct image. -/
abbrev deckNativePush {j : ℕ} (D : Data j) (T : Geometry j) :=
  nativeRestrictedCorePush T (TestSpace.sphere (2 * j + 3)) D.target
    (puncture D.target D.omitted) D.map (punctureInclusion D.target D.omitted)
    (punctureInclusion_open D.target D.omitted)

/-- One global compact-source approximation to the sphere plane that is
an actual isomorphism on a neighborhood of the entire punctured fibre. -/
structure DeckCutoff {j : ℕ} (D : Data j) (T : Geometry j)
    (y : (puncture D.target D.omitted).top) where
  object : TestCategory (TestSpace.sphere (2 * j + 3)).top
  map : object ⟶ (spherePlane T).obj
  neighborhood : TopCat.{0}
  inclusion : neighborhood ⟶ D.region.top
  open_embedding : IsOpenEmbedding inclusion
  contains_fiber : (TopCat.ofHom D.projection) ⁻¹' {y} ⊆ Set.range inclusion
  invertible : IsIso ((derivedPullback (R := ℝ) inclusion).map
    ((deckSourceRestriction D).map map))

namespace DeckCutoff

/-- This is the actual image of the global cutoff map. Its target is
definitionally the exact form in the frozen deck statement. -/
def pushed {j : ℕ} {D : Data j} {T : Geometry j}
    {y : (puncture D.target D.omitted).top} (C : DeckCutoff D T y) :
    (deckNativePush D T).obj C.object ⟶ (D.form T).obj :=
  (deckNativePush D T).map C.map

end DeckCutoff

/-- Equality of actual compact cutoff blocks detects the entire H^q
native pairing expression. The literal globalRegionPushIso supplies the
ambient comparison; no regional isometry witness is substituted for it. -/
theorem nativeEnd_pairing_homology_eq_of_cutoff_blocks {j : ℕ}
    (D : Data j) (T : Geometry j) [IsIso (planeCoefficientMap T)]
    (hprojection : IsProperMap D.projection) (q : ℤ)
    (hblocks : ∀ y : (puncture D.target D.omitted).top, ∃ C : DeckCutoff D T y,
      (localInclusion (T.localData (puncture D.target D.omitted)) ⋙
        DerivedCategory.Plus.homologyFunctor (RealSheaf (puncture D.target D.omitted).top) q ⋙
        Submission.Lib.HS304SheafCharacters.sheafStalk (K := ℝ) y).map
          (C.pushed ≫ D.nativeEnd T ≫ (D.form T).pairing.hom ≫
            (T.localTheory.duality (puncture D.target D.omitted)).map (D.nativeEnd T) ≫
            (T.localTheory.duality (puncture D.target D.omitted)).map C.pushed) =
      (localInclusion (T.localData (puncture D.target D.omitted)) ⋙
        DerivedCategory.Plus.homologyFunctor (RealSheaf (puncture D.target D.omitted).top) q ⋙
        Submission.Lib.HS304SheafCharacters.sheafStalk (K := ℝ) y).map
          (C.pushed ≫ (D.form T).pairing.hom ≫
            (T.localTheory.duality (puncture D.target D.omitted)).map C.pushed)) :
    (localInclusion (T.localData (puncture D.target D.omitted)) ⋙
      DerivedCategory.Plus.homologyFunctor (RealSheaf (puncture D.target D.omitted).top) q).map
        (D.nativeEnd T ≫ (D.form T).pairing.hom ≫
          (T.localTheory.duality (puncture D.target D.omitted)).map (D.nativeEnd T)) =
    (localInclusion (T.localData (puncture D.target D.omitted)) ⋙
      DerivedCategory.Plus.homologyFunctor (RealSheaf (puncture D.target D.omitted).top) q).map
        (D.form T).pairing.hom := by
  apply nativePush_pairing_homology_eq_of_source_neighborhoods T.localTheory
    (puncture D.target D.omitted) (TopCat.ofHom D.projection) hprojection.isClosedMap
    (deckNativePush D T) (deckSourceRestriction D) (globalRegionPushIso D T) q
    (D.nativeEnd T ≫ (D.form T).pairing.hom ≫
      (T.localTheory.duality (puncture D.target D.omitted)).map (D.nativeEnd T))
    (D.form T).pairing.hom
  intro y
  obtain ⟨C, hC⟩ := hblocks y
  refine ⟨C.object, C.map, C.neighborhood, C.inclusion,
    C.open_embedding, C.contains_fiber, C.invertible, ?_⟩
  simpa only [DeckCutoff.pushed, Category.assoc] using hC

end
end Submission.hs304_concrete_character_measures.Descent
