-- Ported from this LOT tree, o254 `hs304_punctured_deck_transport_descent`, commit df25acf3,
-- Submission/Obl/hs304_punctured_deck_transport_descent/NativeDeckMetricFactor.lean; only its module path and namespace were changed.
-- Its own provenance comments follow.
import Submission.Obl.hs304_concrete_character_measures.Descent.CanonicalChartMetric
import Submission.Obl.hs304_concrete_character_measures.Descent.CanonicalSourceBlocks
import Submission.Obl.hs304_concrete_character_measures.Descent.IntertwinedMetricDetection
import Submission.Obl.hs304_concrete_character_measures.Descent.PairingFactorAssembly

set_option autoImplicit false
set_option backward.defeqAttrib.useBackward true
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1000000

namespace Submission.hs304_concrete_character_measures.Descent

open CategoryTheory
open Submission.Lib.HS304SheafWitt Submission.Lib.HS304DerivedSheaves
open Submission.Lib.HS304CharacterGeometry Submission.Lib.HS304CharacterRefinement
open Submission.Lib.HS304PuncturedDeck
open scoped Submission.Lib.HS304DerivedSheaves

noncomputable section

local instance deckMetricFactorDerived (X : TopCat.{0}) :
    HasDerivedCategory (RealSheaf X) := derivedChoice X
local instance deckMetricFactorCore (X : TopCat.{0}) :
    (testObjects X).IsTriangulated := testObjects_triangulated X
local instance deckMetricFactorLocal {X : TestSpace} (L : LocalCategoryData X) :
    L.objects.IsTriangulated := L.triangulated
local instance deckMetricFactorSheafLinear (X : TopCat.{0}) :
    Linear ℝ (RealSheaf X) := realSheafLinear X
local instance deckMetricFactorAmbientLinear (X : TopCat.{0}) :
    Linear ℝ (Ambient X) := ambientLinear X
local instance deckMetricFactorTestLinear (X : TopCat.{0}) :
    Linear ℝ (TestCategory X) := testLinear X
local instance deckMetricFactorHomologyLinear (X : TopCat.{0}) (q : ℤ) :
    (DerivedCategory.Plus.homologyFunctor (RealSheaf X) q).Linear ℝ := by
  letI := Submission.Lib.HS304PointWitt.derived_homology_linear (C := RealSheaf X) q
  change (DerivedCategory.Plus.ι ⋙ DerivedCategory.homologyFunctor (RealSheaf X) q).Linear ℝ
  infer_instance

section Algebra

variable {C B V : Type*}
    [Category* C] [Preadditive C] [HasShift C ℤ]
    [Category* B] [Preadditive B] [HasShift B ℤ]
    [Category* V] [Preadditive V] [HasShift V ℤ]
    {D : Duality C} {E : Duality B} {K : Duality V}

/-- A pairing block under a composite duality functor retains the
actual first functor's source duality comparison. -/
theorem comp_pairing_block (G : DualityFunctor D E) (F : DualityFunctor E K)
    {A B₀ : C} (z : A ⟶ D.obj B₀) :
    F.functor.map (G.functor.map z ≫ (G.compare B₀).hom) ≫
        (F.compare (G.functor.obj B₀)).hom =
      (G.comp F).functor.map z ≫ ((G.comp F).compare B₀).hom := by
  simp only [DualityFunctor.comp, DualityFunctor.compare, Iso.app_hom,
    NatIso.ofComponents_hom_app, Iso.trans_hom, Functor.mapIso_hom,
    Functor.comp_map, Functor.map_comp, Category.assoc]

end Algebra

namespace ChartDeck

variable {j : ℕ} (D : Data j) (T : Geometry j) [IsIso (planeCoefficientMap T)]

/-- The actual pinned native deck map has one STRICTLY POSITIVE full
cohomological metric factor in every degree. This retains all comparison
normalizations and the ACTUAL native dual of the fixed map. -/
theorem nativeEnd_pairing_homology_factor_pos
    (hprojection : IsProperMap D.projection)
    (hsquare : IsPullback (TopCat.ofHom (regionInclusion D))
      (TopCat.ofHom (D.regionTranslation : C(D.region.top, D.region.top)))
      (TopCat.ofHom (D.translation : C(D.chart, D.chart)))
      (TopCat.ofHom (regionInclusion D))) (q : ℤ) :
    let H := localInclusion (T.localData (puncture D.target D.omitted)) ⋙
      DerivedCategory.Plus.homologyFunctor (RealSheaf (puncture D.target D.omitted).top) q
    ∃ c : ℝ, 0 < c ∧
      H.map (D.nativeEnd T ≫ (D.form T).pairing.hom ≫
        (T.localTheory.duality (puncture D.target D.omitted)).map (D.nativeEnd T)) =
      c • H.map (D.form T).pairing.hom := by
  let W := space D
  let E := T.localTheory.duality (puncture D.target D.omitted)
  let I := (T.inclusionDuality W).toDualityFunctor
  let G := T.push W W (D.translation : C(D.chart, D.chart))
  let Φ := nativePushDuality D T
  let H := localInclusion (T.localData (puncture D.target D.omitted)) ⋙
    DerivedCategory.Plus.homologyFunctor (RealSheaf (puncture D.target D.omitted).top) q
  letI : Φ.functor.Linear ℝ := nativePushDuality_linear D T
  obtain ⟨e, he⟩ := exists_coefficientUnit_isometry D T
  obtain ⟨χ, hχ, hsource⟩ := canonicalProperSourceMap_pairing_blocks_pos
    T D.chart D.connected D.translation
  obtain ⟨ℓ, hℓ, hout⟩ := nativeTranslation_pairing_homology_factor_pos D T q
  obtain ⟨β, _hβ, hincoming⟩ := canonicalLiftedSourceMap_pairing_homology_factor D T q
  refine ⟨(ℓ * χ)⁻¹, inv_pos.mpr (mul_pos hℓ hχ), ?_⟩
  apply nativeEnd_pairing_homology_smul_of_intertwined_source_blocks D T hprojection q
  intro B a
  let a' := canonicalProperSourceMap T W (D.translation : C(D.chart, D.chart))
    D.translation.isProperMap (sourceForm D T).obj e.iso a
  let m := canonicalLiftedSourceMap D T a
  let n := canonicalLiftedSourceMap D T a'
  let κ := (nativeTranslationIso D T).app B
  have ht : n ≫ D.nativeEnd T = κ.hom ≫ m :=
    canonicalLiftedSourceMap_intertwines D T e he hsquare a
  refine ⟨Φ.functor.obj (G.functor.obj B), n, κ, ?_, ?_⟩
  · rw [← canonicalLiftedSourceMap_eq_nativeSourceMap]
    exact ht
  obtain ⟨z, hz⟩ := exists_core_pairing_block T W (sourceForm D T) B B a a
  let zg := G.functor.map z ≫ (G.compare B).hom
  let p := Φ.functor.map z ≫ (Φ.compare B).hom
  let p' := (G.comp Φ).functor.map z ≫ ((G.comp Φ).compare B).hom
  have hsource' : a' ≫ (sourceForm D T).pairing.hom ≫
      (T.localTheory.duality W).map a' =
      χ • (I.functor.map zg ≫ (I.compare (G.functor.obj B)).hom) :=
    hsource (sourceForm D T) (nativeCoefficientUnitIso D T) e B B a a z hz
  have hzg : I.functor.map (χ • zg) ≫ (I.compare (G.functor.obj B)).hom =
      a' ≫ (sourceForm D T).pairing.hom ≫ (T.localTheory.duality W).map a' := by
    rw [Submission.Obl.hs304_local_sheet_witt_comparison.inclusionDuality_linear,
      Linear.smul_comp]
    exact hsource'.symm
  have hp' : Φ.functor.map zg ≫ (Φ.compare (G.functor.obj B)).hom = p' :=
    comp_pairing_block G Φ z
  have htrans : H.map (n ≫ (D.form T).pairing.hom ≫ E.map n) =
      (β * χ) • H.map p' := by
    calc
      _ = β • H.map (Φ.functor.map (χ • zg) ≫ (Φ.compare (G.functor.obj B)).hom) :=
        hincoming (G.functor.obj B) (G.functor.obj B) a' a' (χ • zg) hzg
      _ = _ := by
        rw [Φ.functor.map_smul, Linear.smul_comp, H.map_smul, smul_smul, hp']
  have hout' : H.map (κ.inv ≫ p' ≫ E.map κ.inv) = ℓ • H.map p := by
    simpa only [GlobalPairingBlocks.transportedBlock, p, p', κ, H, E, G, Φ, W,
      Functor.comp_map, Category.assoc] using hout B B z
  exact map_pairing_factor_of_intertwining E H (D.form T).pairing.hom (D.nativeEnd T)
    m n κ p p' β χ ℓ hχ.ne' hℓ.ne' (hincoming B B a a z hz) htrans
    hout' ht

end ChartDeck
end
end Submission.hs304_concrete_character_measures.Descent
