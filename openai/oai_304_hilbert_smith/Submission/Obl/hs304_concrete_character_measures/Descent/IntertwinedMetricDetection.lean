-- Ported from this LOT tree, o254 `hs304_punctured_deck_transport_descent`, commit df25acf3,
-- Submission/Obl/hs304_punctured_deck_transport_descent/IntertwinedMetricDetection.lean; only its module path and namespace were changed.
-- Its own provenance comments follow.
import Submission.Obl.hs304_concrete_character_measures.Descent.NativeSourceMetricDetection
import Submission.Obl.hs304_concrete_character_measures.Descent.ActionIso

/-! Translated source classes also detect the full native metric. Their
intertwiner with the actual native action makes them invertible on the
same proper-fibre stalks as the canonical source cutoffs. -/

set_option autoImplicit false
set_option backward.defeqAttrib.useBackward true
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1500000

namespace Submission.hs304_concrete_character_measures.Descent

open CategoryTheory CategoryTheory.Functor TopologicalSpace Topology
open Submission.Lib.HS304SheafWitt Submission.Lib.HS304DerivedSheaves
open Submission.Lib.HS304CharacterGeometry Submission.Lib.HS304CharacterRefinement
open Submission.Lib.HS304PuncturedDeck Submission.Lib.HS304TestTopology
open Submission.Obl.hs304_compact_character_class_covariance
open scoped Submission.Lib.HS304DerivedSheaves

noncomputable section

local instance intertwinedMetricDerived (X : TopCat.{0}) :
    HasDerivedCategory (RealSheaf X) := derivedChoice X
local instance intertwinedMetricCore (X : TopCat.{0}) :
    (testObjects X).IsTriangulated := testObjects_triangulated X
local instance intertwinedMetricLocal {X : TestSpace} (L : LocalCategoryData X) :
    L.objects.IsTriangulated := L.triangulated
local instance intertwinedMetricAmbientLinear (X : TopCat.{0}) :
    Linear ℝ (Ambient X) := ambientLinear X
local instance intertwinedMetricSheafLinear (X : TopCat.{0}) :
    Linear ℝ (RealSheaf X) := realSheafLinear X
local instance intertwinedMetricHomologyLinear (X : TopCat.{0}) (q : ℤ) :
    (DerivedCategory.Plus.homologyFunctor (RealSheaf X) q).Linear ℝ := by
  letI := Submission.Lib.HS304PointWitt.derived_homology_linear (C := RealSheaf X) q
  change (DerivedCategory.Plus.ι ⋙ DerivedCategory.homologyFunctor (RealSheaf X) q).Linear ℝ
  infer_instance
local instance intertwinedMetricRestrictionAdditive {X U : TestSpace}
    (i : C(U.top, X.top)) (hi : IsOpenEmbedding i) :
    (openSheafRestriction i hi).Additive := openRestrictionAdditive i hi

/-- A common factor on source classes intertwining with the actual
native action detects that factor on the FULL native cohomology metric.
The classes may have different source objects from the original cutoffs. -/
theorem nativeEnd_pairing_homology_smul_of_intertwined_source_blocks {j : ℕ}
    (D : Data j) (T : Geometry j) [IsIso (planeCoefficientMap T)]
    (hprojection : IsProperMap D.projection) (q : ℤ) (s : ℝ)
    (hblocks : ∀ (B : TestCategory (ChartDeck.space D).top)
      (a : (T.inclusionDuality (ChartDeck.space D)).functor.obj B ⟶
        (nativeCoreOpenRestriction T (TestSpace.sphere (2 * j + 3))
          (ChartDeck.space D) D.inclusion D.inclusion_open).obj (spherePlane T).obj),
      ∃ (Q : LocalCategory (T.localData (puncture D.target D.omitted)))
        (n : Q ⟶ (D.form T).obj) (κ : Q ≅ (ChartDeck.nativePush D T).obj B),
        n ≫ D.nativeEnd T = κ.hom ≫
          ChartDeck.nativeSourceMap D T _ (ChartDeck.nativeCoefficientUnitIso D T) a ∧
        (localInclusion (T.localData (puncture D.target D.omitted)) ⋙
          DerivedCategory.Plus.homologyFunctor (RealSheaf (puncture D.target D.omitted).top) q).map
            (n ≫ D.nativeEnd T ≫ (D.form T).pairing.hom ≫
              (T.localTheory.duality (puncture D.target D.omitted)).map (D.nativeEnd T) ≫
              (T.localTheory.duality (puncture D.target D.omitted)).map n) =
        s • (localInclusion (T.localData (puncture D.target D.omitted)) ⋙
          DerivedCategory.Plus.homologyFunctor (RealSheaf (puncture D.target D.omitted).top) q).map
            (n ≫ (D.form T).pairing.hom ≫
              (T.localTheory.duality (puncture D.target D.omitted)).map n)) :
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
  let u := nativeActionIso D T
  have hfull : H.map metric = H.map (s • (D.form T).pairing.hom) := by
    apply sheaf_hom_eq_of_stalk_eq
    intro y
    let K := H ⋙ Submission.Lib.HS304SheafCharacters.sheafStalk (K := ℝ) y
    obtain ⟨C⟩ := canonicalDeckCutoff_exists_of_chart_frame D T hprojection
      (ChartDeck.nativeCoefficientUnitIso D T) y
    let C₀ := C.toDeckCutoff
    haveI : IsIso (K.map C₀.pushed) :=
      nativePush_stalk_isIso_of_source_neighborhood V (TopCat.ofHom D.projection)
        hprojection.isClosedMap (deckNativePush D T) (deckSourceRestriction D)
        (globalRegionPushIso D T) y C₀.inclusion C₀.open_embedding C₀.contains_fiber
        C₀.map C₀.invertible q
    haveI : IsIso (K.map ((T.localTheory.duality V).map C₀.pushed)) :=
      nativePush_dual_stalk_isIso_of_source_neighborhood T.localTheory V
        (TopCat.ofHom D.projection) hprojection.isClosedMap y C₀.inclusion C₀.open_embedding
        C₀.contains_fiber (deckNativePush D T) (deckSourceRestriction D)
        (globalRegionPushIso D T) C₀.map C₀.invertible q
    let m := ChartDeck.nativeSourceMap D T _ (ChartDeck.nativeCoefficientUnitIso D T) C.sourceMap
    let e := (restrictedCoreFunctor T D.target D.omitted).functor.mapIso
      ((nativeCompositionIso T (ChartDeck.space D) (TestSpace.sphere (2 * j + 3))
        D.target D.inclusion D.map).app C.source)
    have hm : m = e.inv ≫ C₀.pushed := by
      rw [CanonicalDeckCutoff.pushed_eq_nativeSourceMap]
      change m = e.inv ≫ e.hom ≫ m
      rw [Iso.inv_hom_id_assoc]
    obtain ⟨Q, n, κ, ht, hc⟩ := hblocks C.source C.sourceMap
    have ht' : n ≫ u.hom = κ.hom ≫ m := ht
    have hn : n = κ.hom ≫ m ≫ u.inv := by
      have h := congrArg (fun t => t ≫ u.inv) ht'
      simpa only [Category.assoc, Iso.hom_inv_id, Category.comp_id] using h
    haveI : IsIso (K.map n) := by
      rw [hn, hm]
      simp only [Functor.map_comp]
      infer_instance
    haveI : IsIso (K.map ((T.localTheory.duality V).map n)) := by
      rw [hn, hm]
      simp only [Duality.map_comp, Functor.map_comp]
      infer_instance
    have hc' : H.map (n ≫ metric ≫ (T.localTheory.duality V).map n) =
        H.map (n ≫ (s • (D.form T).pairing.hom) ≫ (T.localTheory.duality V).map n) := by
      erw [Linear.smul_comp, Linear.comp_smul, Functor.map_smul]
      simpa only [metric, Category.assoc] using hc
    apply (cancel_mono (K.map ((T.localTheory.duality V).map n))).mp
    apply (cancel_epi (K.map n)).mp
    simpa only [K, Functor.comp_map, Functor.map_comp, Category.assoc] using
      congrArg (Submission.Lib.HS304SheafCharacters.sheafStalk (K := ℝ) y).map hc'
  simpa only [Functor.map_smul] using hfull

end
end Submission.hs304_concrete_character_measures.Descent
