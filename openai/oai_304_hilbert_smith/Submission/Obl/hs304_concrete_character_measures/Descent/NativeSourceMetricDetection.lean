-- Ported from this LOT tree, o254 `hs304_punctured_deck_transport_descent`, commit df25acf3,
-- Submission/Obl/hs304_punctured_deck_transport_descent/NativeSourceMetricDetection.lean; only its module path and namespace were changed.
-- Its own provenance comments follow.
import Submission.Obl.hs304_concrete_character_measures.Descent.CanonicalDeckCutoffs
import Submission.Obl.hs304_concrete_character_measures.Descent.CanonicalChartLift
import Submission.Obl.hs304_concrete_character_measures.Descent.DeckMetricDetection

/-! The actual nativeSourceMap classes used in the chart block calculation
detect a full metric similitude on the frozen native form. Canonical
proper-fibre cutoffs give the required detecting family. -/

set_option autoImplicit false
set_option backward.defeqAttrib.useBackward true
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1200000

namespace Submission.hs304_concrete_character_measures.Descent

open CategoryTheory CategoryTheory.Functor TopologicalSpace Topology
open Submission.Lib.HS304SheafWitt Submission.Lib.HS304DerivedSheaves
open Submission.Lib.HS304CharacterGeometry Submission.Lib.HS304CharacterRefinement
open Submission.Lib.HS304PuncturedDeck Submission.Lib.HS304TestTopology
open Submission.Obl.hs304_compact_character_class_covariance
open scoped Submission.Lib.HS304DerivedSheaves

noncomputable section

local instance nativeSourceDetectionDerived (X : TopCat.{0}) :
    HasDerivedCategory (RealSheaf X) := derivedChoice X
local instance nativeSourceDetectionCore (X : TopCat.{0}) :
    (testObjects X).IsTriangulated := testObjects_triangulated X
local instance nativeSourceDetectionLocal {X : TestSpace} (L : LocalCategoryData X) :
    L.objects.IsTriangulated := L.triangulated
local instance nativeSourceDetectionSheafLinear (X : TopCat.{0}) :
    Linear ℝ (RealSheaf X) := realSheafLinear X

/-- The actual detector cutoff is the canonical native source class,
preceded only by the specified native composition isomorphism. -/
theorem CanonicalDeckCutoff.pushed_eq_nativeSourceMap {j : ℕ}
    {D : Data j} {T : Geometry j} [IsIso (planeCoefficientMap T)]
    {y : (puncture D.target D.omitted).top} (C : CanonicalDeckCutoff D T y) :
    C.toDeckCutoff.pushed =
      (restrictedCoreFunctor T D.target D.omitted).functor.map
        ((nativeCompositionIso T (ChartDeck.space D) (TestSpace.sphere (2 * j + 3))
          D.target D.inclusion D.map).app C.source).hom ≫
      ChartDeck.nativeSourceMap D T _ (ChartDeck.nativeCoefficientUnitIso D T) C.sourceMap := by
  rw [← ChartDeck.canonicalLiftedSourceMap_eq_nativeSourceMap]
  let R := (restrictedCoreFunctor T D.target D.omitted).functor
  let ν := (nativeCompositionIso T (ChartDeck.space D) (TestSpace.sphere (2 * j + 3))
    D.target D.inclusion D.map).app C.source
  let p := (canonicalOpenSourceClassEquiv T (TestSpace.sphere (2 * j + 3))
    (ChartDeck.space D) D.inclusion D.inclusion_open C.source (spherePlane T).obj).symm C.sourceMap
  change R.map ((T.push (TestSpace.sphere (2 * j + 3)) D.target D.map).functor.map p) =
    R.map ν.hom ≫ R.map (ν.inv ≫
      (T.push (TestSpace.sphere (2 * j + 3)) D.target D.map).functor.map p)
  rw [← R.map_comp, Iso.hom_inv_id_assoc]

/-- A scalar metric identity tested on every actual chart source class
implies the full cohomology-sheaf metric identity for the frozen native
endomorphism. No isometry or scalarity of derived ghosts is assumed. -/
theorem nativeEnd_pairing_homology_smul_of_nativeSourceMap_blocks {j : ℕ}
    (D : Data j) (T : Geometry j) [IsIso (planeCoefficientMap T)]
    (hprojection : IsProperMap D.projection) (q : ℤ) (s : ℝ)
    (hblocks : ∀ (B : TestCategory (ChartDeck.space D).top)
      (a : (T.inclusionDuality (ChartDeck.space D)).functor.obj B ⟶
        (nativeCoreOpenRestriction T (TestSpace.sphere (2 * j + 3))
          (ChartDeck.space D) D.inclusion D.inclusion_open).obj (spherePlane T).obj),
      let m := ChartDeck.nativeSourceMap D T _ (ChartDeck.nativeCoefficientUnitIso D T) a
      (localInclusion (T.localData (puncture D.target D.omitted)) ⋙
        DerivedCategory.Plus.homologyFunctor (RealSheaf (puncture D.target D.omitted).top) q).map
          (m ≫ D.nativeEnd T ≫ (D.form T).pairing.hom ≫
            (T.localTheory.duality (puncture D.target D.omitted)).map (D.nativeEnd T) ≫
            (T.localTheory.duality (puncture D.target D.omitted)).map m) =
      s • (localInclusion (T.localData (puncture D.target D.omitted)) ⋙
        DerivedCategory.Plus.homologyFunctor (RealSheaf (puncture D.target D.omitted).top) q).map
          (m ≫ (D.form T).pairing.hom ≫
            (T.localTheory.duality (puncture D.target D.omitted)).map m)) :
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
  apply nativeEnd_pairing_homology_smul_of_cutoff_blocks D T hprojection q s
  intro y
  obtain ⟨C⟩ := canonicalDeckCutoff_exists_of_chart_frame D T hprojection
    (ChartDeck.nativeCoefficientUnitIso D T) y
  refine ⟨C.toDeckCutoff, ?_⟩
  let m := ChartDeck.nativeSourceMap D T _ (ChartDeck.nativeCoefficientUnitIso D T) C.sourceMap
  let d := (restrictedCoreFunctor T D.target D.omitted).functor.map
    ((nativeCompositionIso T (ChartDeck.space D) (TestSpace.sphere (2 * j + 3))
      D.target D.inclusion D.map).app C.source).hom
  have hc := hblocks C.source C.sourceMap
  have hconj := congrArg (fun t => H.map d ≫ t ≫ H.map ((T.localTheory.duality V).map d)) hc
  simpa only [m, d, H, CanonicalDeckCutoff.pushed_eq_nativeSourceMap,
    Functor.map_comp, Duality.map_comp, Category.assoc, Linear.smul_comp,
    Linear.comp_smul] using hconj

end
end Submission.hs304_concrete_character_measures.Descent
