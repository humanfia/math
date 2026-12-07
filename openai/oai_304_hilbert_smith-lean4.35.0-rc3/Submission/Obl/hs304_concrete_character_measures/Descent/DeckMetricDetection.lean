-- Ported from this LOT tree, o254 `hs304_punctured_deck_transport_descent`, commit df25acf3,
-- Submission/Obl/hs304_punctured_deck_transport_descent/DeckMetricDetection.lean; only its module path and namespace were changed.
-- Its own provenance comments follow.
import Submission.Obl.hs304_concrete_character_measures.Descent.DeckPairingDetection
import Submission.Lib.HS304PointWitt

/-! Detect a scalar multiple of the full native metric using the actual
compact cutoff maps. Both cutoff factors, including the actual native
dual, are cancelled on proper-fibre stalks by the existing detector. -/

set_option autoImplicit false
set_option backward.defeqAttrib.useBackward true
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1200000

namespace Submission.hs304_concrete_character_measures.Descent

open CategoryTheory TopologicalSpace Topology
open Submission.Lib.HS304SheafWitt Submission.Lib.HS304DerivedSheaves
open Submission.Lib.HS304CharacterGeometry Submission.Lib.HS304PuncturedDeck
open Submission.Lib.HS304CharacterRefinement
open scoped Submission.Lib.HS304DerivedSheaves

noncomputable section

local instance deckMetricDetectionDerived (X : TopCat.{0}) :
    HasDerivedCategory (RealSheaf X) := derivedChoice X
local instance deckMetricDetectionCore (X : TopCat.{0}) :
    (testObjects X).IsTriangulated := testObjects_triangulated X
local instance deckMetricDetectionLocal {X : TestSpace} (L : LocalCategoryData X) :
    L.objects.IsTriangulated := L.triangulated
local instance deckMetricDetectionAmbientLinear (X : TopCat.{0}) :
    Linear ℝ (Ambient X) := ambientLinear X
local instance deckMetricDetectionSheafLinear (X : TopCat.{0}) :
    Linear ℝ (RealSheaf X) := realSheafLinear X
local instance deckMetricDetectionHomologyLinear (X : TopCat.{0}) (q : ℤ) :
    (DerivedCategory.Plus.homologyFunctor (RealSheaf X) q).Linear ℝ := by
  letI := Submission.Lib.HS304PointWitt.derived_homology_linear (C := RealSheaf X) q
  change (DerivedCategory.Plus.ι ⋙ DerivedCategory.homologyFunctor (RealSheaf X) q).Linear ℝ
  infer_instance
local instance deckMetricDetectionRestrictionAdditive {X U : TestSpace}
    (i : C(U.top, X.top)) (hi : IsOpenEmbedding i) :
    (openSheafRestriction i hi).Additive := openRestrictionAdditive i hi

/-- A common scalar factor on the full cutoff blocks detects that same
factor on the whole native pairing cohomology map. -/
theorem nativeEnd_pairing_homology_smul_of_cutoff_blocks {j : ℕ}
    (D : Data j) (T : Geometry j) [IsIso (planeCoefficientMap T)]
    (hprojection : IsProperMap D.projection) (q : ℤ) (s : ℝ)
    (hblocks : ∀ y : (puncture D.target D.omitted).top, ∃ C : DeckCutoff D T y,
      (localInclusion (T.localData (puncture D.target D.omitted)) ⋙
        DerivedCategory.Plus.homologyFunctor (RealSheaf (puncture D.target D.omitted).top) q).map
          (C.pushed ≫ D.nativeEnd T ≫ (D.form T).pairing.hom ≫
            (T.localTheory.duality (puncture D.target D.omitted)).map (D.nativeEnd T) ≫
            (T.localTheory.duality (puncture D.target D.omitted)).map C.pushed) =
      s • (localInclusion (T.localData (puncture D.target D.omitted)) ⋙
        DerivedCategory.Plus.homologyFunctor (RealSheaf (puncture D.target D.omitted).top) q).map
          (C.pushed ≫ (D.form T).pairing.hom ≫
            (T.localTheory.duality (puncture D.target D.omitted)).map C.pushed)) :
    (localInclusion (T.localData (puncture D.target D.omitted)) ⋙
      DerivedCategory.Plus.homologyFunctor (RealSheaf (puncture D.target D.omitted).top) q).map
        (D.nativeEnd T ≫ (D.form T).pairing.hom ≫
          (T.localTheory.duality (puncture D.target D.omitted)).map (D.nativeEnd T)) =
    s • (localInclusion (T.localData (puncture D.target D.omitted)) ⋙
      DerivedCategory.Plus.homologyFunctor (RealSheaf (puncture D.target D.omitted).top) q).map
        (D.form T).pairing.hom := by
  let V := puncture D.target D.omitted
  let H := localInclusion (T.localData V) ⋙
    DerivedCategory.Plus.homologyFunctor (RealSheaf V.top) q
  let metric := D.nativeEnd T ≫ (D.form T).pairing.hom ≫
    (T.localTheory.duality V).map (D.nativeEnd T)
  have hfull : H.map metric = H.map (s • (D.form T).pairing.hom) := by
    apply nativePush_pairing_homology_eq_of_source_neighborhoods T.localTheory
      V (TopCat.ofHom D.projection) hprojection.isClosedMap
      (deckNativePush D T) (deckSourceRestriction D) (globalRegionPushIso D T) q
      metric (s • (D.form T).pairing.hom)
    intro y
    obtain ⟨C, hC⟩ := hblocks y
    refine ⟨C.object, C.map, C.neighborhood, C.inclusion,
      C.open_embedding, C.contains_fiber, C.invertible, ?_⟩
    have hC' : H.map (C.pushed ≫ metric ≫ (T.localTheory.duality V).map C.pushed) =
        H.map (C.pushed ≫ (s • (D.form T).pairing.hom) ≫
          (T.localTheory.duality V).map C.pushed) := by
      erw [Linear.smul_comp, Linear.comp_smul, Functor.map_smul]
      simpa only [metric, Category.assoc] using hC
    simpa only [H, Functor.comp_map, Functor.comp_obj, DeckCutoff.pushed, Category.assoc] using
      congrArg (Submission.Lib.HS304SheafCharacters.sheafStalk (K := ℝ) y).map hC'
  simpa only [Functor.map_smul] using hfull

end
end Submission.hs304_concrete_character_measures.Descent
