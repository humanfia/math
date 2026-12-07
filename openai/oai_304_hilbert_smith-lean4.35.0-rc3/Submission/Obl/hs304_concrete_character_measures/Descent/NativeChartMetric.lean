-- Ported from this LOT tree, o254 `hs304_punctured_deck_transport_descent`, commit df25acf3,
-- Submission/Obl/hs304_punctured_deck_transport_descent/NativeChartMetric.lean; only its module path and namespace were changed.
-- Its own provenance comments follow.
import Submission.Obl.hs304_concrete_character_measures.Descent.NativeChartIntertwining
import Submission.Obl.hs304_concrete_character_measures.Descent.ChartNativeScalar
import Submission.Obl.hs304_concrete_character_measures.Descent.GlobalPairingBlocks
import Submission.Obl.hs304_open_core_image_duality.FunctorComparisons
import Submission.Obl.hs304_compactification_image_descent.Calculus

/-! The comparison in the literal chart translation square is restricted
from a natural isomorphism on the whole target core, before puncturing.
Its ratio to a compatible composition comparison is therefore controlled
by the global chart scalar theorem, in both arguments of a pairing. -/

set_option autoImplicit false
set_option backward.defeqAttrib.useBackward true
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1500000

namespace Submission.hs304_concrete_character_measures.Descent

open CategoryTheory CategoryTheory.Functor Topology
open Submission.Lib.HS304SheafWitt Submission.Lib.HS304DerivedSheaves
open Submission.Lib.HS304CharacterGeometry Submission.Lib.HS304PuncturedDeck
open Submission.Lib.HS304CharacterRefinement Submission.Lib.HS304TestTopology
open scoped Submission.Lib.HS304DerivedSheaves

noncomputable section

local instance nativeChartMetricDerived (X : TopCat.{0}) :
    HasDerivedCategory (RealSheaf X) := derivedChoice X
local instance nativeChartMetricCore (X : TopCat.{0}) :
    (testObjects X).IsTriangulated := testObjects_triangulated X
local instance nativeChartMetricLocal {X : TestSpace} (L : LocalCategoryData X) :
    L.objects.IsTriangulated := L.triangulated
local instance nativeChartMetricSheafLinear (X : TopCat.{0}) :
    Linear ℝ (RealSheaf X) := realSheafLinear X
local instance nativeChartMetricOpenAdditive {X Y : TopCat.{0}} (i : X ⟶ Y)
    (hi : IsOpenEmbedding i) : (openModuleRestriction ℝ i hi).Additive where
  map_add := by intros; rfl

namespace ChartDeck

variable {j : ℕ} (D : Data j) (T : Geometry j)

/-- The actual ambient translation comparison before puncturing. -/
def globalTranslationAmbientIso :
    ((T.push (space D) (space D)
      (D.translation : C(D.chart, D.chart))).functor ⋙
        (T.push (space D) D.target (map D)).functor) ⋙ testInclusion D.target.top ≅
      (T.push (space D) D.target (map D)).functor ⋙ testInclusion D.target.top :=
  Functor.associator _ _ _ ≪≫
    isoWhiskerLeft (T.push (space D) (space D)
      (D.translation : C(D.chart, D.chart))).functor
        (T.underlyingPush (space D) D.target (map D)) ≪≫
    translatedCorePushIso D T ≪≫
    (T.underlyingPush (space D) D.target (map D)).symm

/-- This is a comparison on every chart core object, with target the
whole target core rather than the punctured local category. -/
def globalTranslationIso :
    (T.push (space D) (space D)
      (D.translation : C(D.chart, D.chart))).functor ⋙
        (T.push (space D) D.target (map D)).functor ≅
      (T.push (space D) D.target (map D)).functor :=
  ((Functor.whiskeringRight _ _ _).obj (testInclusion D.target.top)).preimageIso
    (globalTranslationAmbientIso D T)

/-- The pre-puncture comparison has exactly the ambient translation
component used in the chart coefficient square. -/
theorem globalTranslationIso_map (B : TestCategory (space D).top) :
    (testInclusion D.target.top).map ((globalTranslationIso D T).app B).hom ≫
      ((T.underlyingPush (space D) D.target (map D)).app B).hom =
    ((T.underlyingPush (space D) D.target (map D)).app
      ((T.push (space D) (space D)
        (D.translation : C(D.chart, D.chart))).functor.obj B)).hom ≫
      (derivedPush (TopCat.ofHom (map D))).map
        ((T.underlyingPush (space D) (space D)
          (D.translation : C(D.chart, D.chart))).app B).hom ≫
        ((pushTranslationIso D).app B.obj).hom := by
  have h := congrArg (fun η => η.app B)
    (((Functor.whiskeringRight _ _ _).obj (testInclusion D.target.top)).map_preimage
      (globalTranslationAmbientIso D T).hom)
  change (testInclusion D.target.top).map ((globalTranslationIso D T).app B).hom =
    (globalTranslationAmbientIso D T).hom.app B at h
  rw [h]
  simp only [globalTranslationAmbientIso, translatedCorePushIso, Iso.trans_hom,
    Iso.symm_hom, NatTrans.comp_app, isoWhiskerLeft_hom, isoWhiskerRight_hom,
    whiskerLeft_app, whiskerRight_app, Functor.associator_hom_app,
    Functor.associator_inv_app, Category.id_comp, Category.comp_id,
    Category.assoc, Iso.app_hom, Iso.inv_hom_id_app]
  rfl

/-- The fixed native restriction on a whole target core object, compared
with actual cochain restriction. -/
def coreRestrictionCochainIso :
    (restrictedCoreFunctor T D.target D.omitted).functor ⋙
      localInclusion (T.localData (puncture D.target D.omitted)) ≅
    testInclusion D.target.top ⋙
      (openModuleRestriction ℝ (TopCat.ofHom (punctureInclusion D.target D.omitted))
        (punctureInclusion_open D.target D.omitted)).rightDerivedFunctorPlus :=
  nativeCoreOpenAmbientIso T D.target (puncture D.target D.omitted)
    (punctureInclusion D.target D.omitted)
    (punctureInclusion_open D.target D.omitted) ≪≫
  isoWhiskerLeft (testInclusion D.target.top)
    (derivedOpenRestrictionPullbackIso ℝ
      (TopCat.ofHom (punctureInclusion D.target D.omitted))
      (punctureInclusion_open D.target D.omitted)).symm

theorem nativePushCochainIso_hom_factor (B : TestCategory (space D).top) :
    ((nativePushCochainIso D T).app B).hom =
      ((coreRestrictionCochainIso D T).app
        ((T.push (space D) D.target (map D)).functor.obj B)).hom ≫
      (openModuleRestriction ℝ (TopCat.ofHom (punctureInclusion D.target D.omitted))
        (punctureInclusion_open D.target D.omitted)).rightDerivedFunctorPlus.map
          ((T.underlyingPush (space D) D.target (map D)).app B).hom := by
  simp only [nativePushCochainIso, nativeRestrictedCorePushAmbientIso,
    coreRestrictionCochainIso, Iso.trans_hom, NatTrans.comp_app,
    isoWhiskerLeft_hom, isoWhiskerRight_hom, whiskerLeft_app, whiskerRight_app,
    Iso.symm_hom, Category.assoc, Iso.app_hom]
  rw [← Category.assoc, ← NatTrans.naturality]
  simp only [Category.assoc]

/-- The exact translation comparison used in nativeSourceMap is the
restriction of the whole-target core comparison. -/
theorem nativeTranslationIso_eq_restriction (B : TestCategory (space D).top) :
    ((nativeTranslationIso D T).app B).hom =
      (restrictedCoreFunctor T D.target D.omitted).functor.map
        ((globalTranslationIso D T).app B).hom := by
  let J := localInclusion (T.localData (puncture D.target D.omitted))
  let R := (openModuleRestriction ℝ
    (TopCat.ofHom (punctureInclusion D.target D.omitted))
    (punctureInclusion_open D.target D.omitted)).rightDerivedFunctorPlus
  let P := (T.push (space D) D.target (map D)).functor
  let G := (T.push (space D) (space D)
    (D.translation : C(D.chart, D.chart))).functor
  let u := ((globalTranslationIso D T).app B).hom
  have hn := (coreRestrictionCochainIso D T).hom.naturality u
  change J.map ((restrictedCoreFunctor T D.target D.omitted).functor.map u) ≫
      ((coreRestrictionCochainIso D T).app (P.obj B)).hom =
    ((coreRestrictionCochainIso D T).app (P.obj (G.obj B))).hom ≫
      R.map ((testInclusion D.target.top).map u) at hn
  apply J.map_injective
  apply (cancel_mono ((nativePushCochainIso D T).app B).hom).mp
  rw [nativeTranslationIso_map]
  symm
  rw [nativePushCochainIso_hom_factor, ← Category.assoc, hn]
  simp only [Category.assoc]
  rw [← R.map_comp, globalTranslationIso_map, R.map_comp, R.map_comp]
  rw [nativePushCochainIso_hom_factor]
  simp only [Category.assoc]
  rfl

/-- A compatible composition comparison exists before puncturing.
The equality f g = f is used only to identify its target functor. -/
def compatibleGlobalTranslation :
    DualityFunctor.CompatibleIso
      ((T.push (space D) (space D)
        (D.translation : C(D.chart, D.chart))).comp
          (T.push (space D) D.target (map D)))
      (T.push (space D) D.target (map D)) := by
  have hmap : (map D).comp (D.translation : C(D.chart, D.chart)) = map D := by
    ext x
    exact D.invariant x
  have h := T.compositionComparison (space D) (space D) D.target
    (D.translation : C(D.chart, D.chart)) (map D)
  rw [hmap] at h
  exact Submission.Obl.hs304_compactification_image_descent.CompatibleIso.ofCompositionComparison
    (Classical.choice h)

/-- The global, pre-puncture discrepancy between literal and compatible
translation comparisons. -/
def globalTranslationDefect :
    (T.push (space D) D.target (map D)).functor ≅
      (T.push (space D) D.target (map D)).functor :=
  (globalTranslationIso D T).symm ≪≫ (compatibleGlobalTranslation D T).iso

/-- The original defect and its actual dual have one common scalar each
on all chart core objects after the specified native puncturing. -/
theorem globalTranslationDefect_homology_scalars (q : ℤ) :
    ∃ c d : ℝ, ∀ B : TestCategory (space D).top,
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
  obtain ⟨c, hc⟩ := connectedChart_restrictedPush_homology_scalar T D.chart
    D.connected D.target (map D) D.omitted (globalTranslationDefect D T).hom q
  obtain ⟨d, hd⟩ := connectedChart_restrictedDual_homology_scalar T D.chart
    D.connected D.target (map D) D.omitted (globalTranslationDefect D T).hom q
  exact ⟨c, d, fun B => ⟨hc B, hd B⟩⟩

/-- The duality functor whose underlying functor is the actual native
chart push followed by the specified puncturing. -/
def nativePushDuality :
    DualityFunctor (T.duality (space D))
      (T.localTheory.duality (puncture D.target D.omitted)) :=
  (T.push (space D) D.target (map D)).comp
    (restrictedCoreFunctor T D.target D.omitted)

/-- The compatible comparison is first constructed globally and only
then postcomposed with the specified puncturing duality functor. -/
def compatibleNativeTranslation :
    DualityFunctor.CompatibleIso
      ((T.push (space D) (space D)
        (D.translation : C(D.chart, D.chart))).comp (nativePushDuality D T))
      (nativePushDuality D T) :=
  Submission.Obl.hs304_open_core_image_duality.comparisonTrans
    (Submission.Obl.hs304_open_core_image_duality.comparisonSymm
      (Submission.Obl.hs304_open_core_image_duality.comparisonAssociator
        (T.push (space D) (space D) (D.translation : C(D.chart, D.chart)))
        (T.push (space D) D.target (map D))
        (restrictedCoreFunctor T D.target D.omitted)))
    (Submission.Obl.hs304_open_core_image_duality.comparisonPostcompose
      (compatibleGlobalTranslation D T) (restrictedCoreFunctor T D.target D.omitted))

/-- Equality as natural isomorphisms, retaining the whole-target origin
of every component in the fixed native comparison. -/
theorem nativeTranslationIso_eq_whisker :
    nativeTranslationIso D T =
      isoWhiskerRight (globalTranslationIso D T)
        (restrictedCoreFunctor T D.target D.omitted).functor := by
  apply Iso.ext
  apply NatTrans.ext
  funext B
  exact nativeTranslationIso_eq_restriction D T B

/-- The pairing comparison defect is literally the specified puncture
restriction of one global chart-push natural automorphism. -/
theorem nativeTranslation_blockDefect (B : TestCategory (space D).top) :
    ((GlobalPairingBlocks.blockDefect
      ((T.push (space D) (space D)
        (D.translation : C(D.chart, D.chart))).comp (nativePushDuality D T))
      (nativePushDuality D T) (nativeTranslationIso D T)
      (compatibleNativeTranslation D T)).app B).hom =
    (restrictedCoreFunctor T D.target D.omitted).functor.map
      ((globalTranslationDefect D T).app B).hom := by
  rw [nativeTranslationIso_eq_whisker]
  simp only [GlobalPairingBlocks.blockDefect, compatibleNativeTranslation,
    Submission.Obl.hs304_open_core_image_duality.comparisonTrans,
    Submission.Obl.hs304_open_core_image_duality.comparisonSymm,
    Submission.Obl.hs304_open_core_image_duality.comparisonAssociator,
    Submission.Obl.hs304_open_core_image_duality.comparisonPostcompose,
    globalTranslationDefect, Iso.trans_hom, Iso.symm_hom, Iso.app_hom,
    NatTrans.comp_app, isoWhiskerRight_hom, isoWhiskerRight_inv,
    whiskerRight_app, Functor.associator_inv_app,
    Functor.map_comp]
  erw [Category.id_comp]

/-- Every off-diagonal pairing block has the same cohomological metric
factor under the actual native translation comparison. No pairing is
required to be nonsingular, and the second factor is the actual dual. -/
theorem nativeTranslation_pairing_homology_factor (q : ℤ) :
    ∃ a : ℝ, ∀ (B C : TestCategory (space D).top)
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
  obtain ⟨c, d, h⟩ := globalTranslationDefect_homology_scalars D T q
  refine ⟨c * d, ?_⟩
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
