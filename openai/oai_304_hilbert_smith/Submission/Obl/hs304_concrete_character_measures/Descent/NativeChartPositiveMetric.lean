-- Ported from this LOT tree, o254 `hs304_punctured_deck_transport_descent`, commit df25acf3,
-- Submission/Obl/hs304_punctured_deck_transport_descent/NativeChartPositiveMetric.lean; only its module path and namespace were changed.
-- Its own provenance comments follow.
import Submission.Obl.hs304_concrete_character_measures.Descent.ChartTranslationComposition
import Submission.Obl.hs304_concrete_character_measures.Descent.CompositionNormSign

/-! The positive norm from the global composition cocycle applies to the
literal native chart translation comparison, with the same two scalar
factors after the prescribed puncturing. -/

set_option autoImplicit false
set_option backward.defeqAttrib.useBackward true
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1500000

namespace Submission.hs304_concrete_character_measures.Descent

open CategoryTheory CategoryTheory.Functor
open Submission.Lib.HS304SheafWitt Submission.Lib.HS304DerivedSheaves
open Submission.Lib.HS304CharacterGeometry Submission.Lib.HS304PuncturedDeck
open Submission.Lib.HS304CharacterRefinement Submission.Lib.HS304TestTopology
open Submission.Obl.hs304_compact_character_class_covariance
open CompatibleNorms
open scoped Submission.Lib.HS304DerivedSheaves

noncomputable section

local instance nativeChartPositiveDerived (X : TopCat.{0}) :
    HasDerivedCategory (RealSheaf X) := derivedChoice X
local instance nativeChartPositiveCore (X : TopCat.{0}) :
    (testObjects X).IsTriangulated := testObjects_triangulated X
local instance nativeChartPositiveLocal {X : TestSpace} (L : LocalCategoryData X) :
    L.objects.IsTriangulated := L.triangulated
local instance nativeChartPositiveSheafLinear (X : TopCat.{0}) :
    Linear ℝ (RealSheaf X) := realSheafLinear X

/-- A global scalar pair passes through the specified native restriction
with the SAME scalars, including the actual target dual component. -/
theorem restrictedCore_scalarPair {j : ℕ} (T : Geometry j)
    (X : TestSpace) (b : X.top) (q : ℤ) {C : Type*} [Category* C]
    (F : C ⥤ TestCategory X.top) (τ : F ⟶ F) (c d : ℝ)
    (h : ScalarPair (CompositionNormSign.homologyAt X q) (T.duality X) τ c d) :
    ScalarPair (localInclusion (T.localData (puncture X b)) ⋙
      DerivedCategory.Plus.homologyFunctor (RealSheaf (puncture X b).top) q)
      (T.localTheory.duality (puncture X b))
      (Functor.whiskerRight τ (restrictedCoreFunctor T X b).functor) c d := by
  let R := restrictedCoreFunctor T X b
  let H := localInclusion (T.localData (puncture X b)) ⋙
    DerivedCategory.Plus.homologyFunctor (RealSheaf (puncture X b).top) q
  refine ⟨fun A => restrictedCoreEnd_homology_scalar_of_global T X b
    (F.obj A) (τ.app A) q c (h.1 A), ?_⟩
  intro A
  have hd := restrictedCoreEnd_homology_scalar_of_global T X b
    ((T.duality X).obj (F.obj A)) ((T.duality X).map (τ.app A)) q d (h.2 A)
  have hn := R.naturality (τ.app A)
  apply (cancel_epi (H.mapIso (R.compare (F.obj A))).hom).mp
  change H.map (R.compare (F.obj A)).hom ≫
      H.map ((T.localTheory.duality (puncture X b)).map (R.functor.map (τ.app A))) =
    H.map (R.compare (F.obj A)).hom ≫ (d • 𝟙 _)
  rw [← H.map_comp, ← hn, H.map_comp]
  erw [hd]
  change (d • 𝟙 _) ≫ H.map (R.compare (F.obj A)).hom =
    H.map (R.compare (F.obj A)).hom ≫ (d • 𝟙 _)
  erw [Linear.smul_comp, Linear.comp_smul, Category.id_comp]

namespace ChartDeck

variable {j : ℕ} (D : Data j) (T : Geometry j)

/-- The comparison defect used in the fixed native translation admits
a positive scalar norm, simultaneously on every chart source object. -/
theorem globalTranslationDefect_homology_scalars_pos (q : ℤ) :
    ∃ c d : ℝ, 0 < c * d ∧ ∀ B : TestCategory (space D).top,
      (DerivedCategory.Plus.homologyFunctor
        (RealSheaf (puncture D.target D.omitted).top) q).map
        ((localInclusion (T.localData (puncture D.target D.omitted))).map
          ((restrictedCoreFunctor T D.target D.omitted).functor.map
            ((globalTranslationDefect D T).app B).hom)) = c • 𝟙 _ ∧
      (DerivedCategory.Plus.homologyFunctor
        (RealSheaf (puncture D.target D.omitted).top) q).map
        ((localInclusion (T.localData (puncture D.target D.omitted))).map
          ((T.localTheory.duality (puncture D.target D.omitted)).map
            ((restrictedCoreFunctor T D.target D.omitted).functor.map
              ((globalTranslationDefect D T).app B).hom))) = d • 𝟙 _ := by
  let ν := nativeCompositionIso T (space D) (space D) D.target
    (D.translation : C(D.chart, D.chart)) (map D)
  let α := corePushMapEqIso T (space D) D.target
    ((map D).comp (D.translation : C(D.chart, D.chart))) (map D) (translation_map_eq D)
  let σ := Submission.Obl.hs304_open_core_image_duality.comparisonTrans
    (compatibleGlobalTranslation D T)
    (Submission.Obl.hs304_open_core_image_duality.comparisonSymm
      (compatibleCorePushMapEq T (space D) D.target
        ((map D).comp (D.translation : C(D.chart, D.chart))) (map D)
        (translation_map_eq D)))
  let κ := Submission.Obl.hs304_compactification_image_descent.CompatibleIso.toCompositionComparison σ
  obtain ⟨c, d, hpair, -⟩ := CompositionNormSign.chart_scalarPair T D.chart D.connected
    D.target (map D) q (globalTranslationDefect D T).hom
  have hconj := scalarPair_conj α.symm hpair
  change ScalarPair (CompositionNormSign.homologyAt D.target q) (T.duality D.target)
    (α.hom ≫ (globalTranslationDefect D T).hom ≫ α.inv) c d at hconj
  have heq : α.hom ≫ (globalTranslationDefect D T).hom ≫ α.inv =
      ν.inv ≫ κ.iso.hom := by
    unfold globalTranslationDefect
    rw [globalTranslationIso_eq_composition]
    change α.hom ≫ ((ν ≪≫ α).inv ≫ (compatibleGlobalTranslation D T).iso.hom) ≫ α.inv =
      ν.inv ≫ ((compatibleGlobalTranslation D T).iso.hom ≫ α.inv)
    simp only [Iso.trans_inv, Category.assoc, Iso.hom_inv_id_assoc]
  rw [heq] at hconj
  obtain ⟨r, hr⟩ := D.square
  have hgi : (D.translation : C(D.chart, D.chart)).comp
      (D.translation.symm : C(D.chart, D.chart)) = ContinuousMap.id D.chart := by
    apply ContinuousMap.ext
    intro x
    exact D.translation.apply_symm_apply x
  have hr' : (r : C(D.chart, D.chart)).comp (r : C(D.chart, D.chart)) =
      (D.translation : C(D.chart, D.chart)) := by
    apply ContinuousMap.ext
    intro x
    exact congrArg (fun h : D.chart ≃ₜ D.chart => h x) hr
  have hpos := CompositionNormSign.deck_composition_norm_pos T D.chart D.connected
    D.target (D.translation : C(D.chart, D.chart))
    (D.translation.symm : C(D.chart, D.chart)) (r : C(D.chart, D.chart))
    hgi hr' (map D) (translation_map_eq D) κ q hconj
  have hp := restrictedCore_scalarPair T D.target D.omitted q
    (T.push (space D) D.target (map D)).functor (globalTranslationDefect D T).hom c d hpair
  exact ⟨c, d, hpos, fun B => ⟨hp.1 B, hp.2 B⟩⟩

/-- A POSITIVE factor works for every off-diagonal pairing block under
the actual native translation comparison. -/
theorem nativeTranslation_pairing_homology_factor_pos (q : ℤ) :
    ∃ a : ℝ, 0 < a ∧ ∀ (B C : TestCategory (space D).top)
      (p : B ⟶ (T.duality (space D)).obj C),
      (DerivedCategory.Plus.homologyFunctor
        (RealSheaf (puncture D.target D.omitted).top) q).map
        ((localInclusion (T.localData (puncture D.target D.omitted))).map
          (GlobalPairingBlocks.transportedBlock
            ((T.push (space D) (space D)
              (D.translation : C(D.chart, D.chart))).comp (nativePushDuality D T))
            (nativePushDuality D T) (nativeTranslationIso D T) p)) =
      a • (DerivedCategory.Plus.homologyFunctor
        (RealSheaf (puncture D.target D.omitted).top) q).map
        ((localInclusion (T.localData (puncture D.target D.omitted))).map
          ((nativePushDuality D T).functor.map p ≫
            ((nativePushDuality D T).compare C).hom)) := by
  obtain ⟨c, d, hpos, h⟩ := globalTranslationDefect_homology_scalars_pos D T q
  refine ⟨c * d, hpos, ?_⟩
  intro B C p
  let H := localInclusion (T.localData (puncture D.target D.omitted)) ⋙
    DerivedCategory.Plus.homologyFunctor (RealSheaf (puncture D.target D.omitted).top) q
  apply GlobalPairingBlocks.map_transportedBlock_eq_smul
    ((T.push (space D) (space D)
      (D.translation : C(D.chart, D.chart))).comp (nativePushDuality D T))
    (nativePushDuality D T) H (nativeTranslationIso D T)
      (compatibleNativeTranslation D T) p c d
  · erw [nativeTranslation_blockDefect]
    exact (h B).1
  · erw [nativeTranslation_blockDefect]
    exact (h C).2

end ChartDeck
end
end Submission.hs304_concrete_character_measures.Descent
