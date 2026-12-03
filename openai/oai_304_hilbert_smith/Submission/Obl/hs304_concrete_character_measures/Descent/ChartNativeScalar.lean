-- Ported from this LOT tree, o254 `hs304_punctured_deck_transport_descent`, commit df25acf3,
-- Submission/Obl/hs304_punctured_deck_transport_descent/ChartNativeScalar.lean; only its module path and namespace were changed.
-- Its own provenance comments follow.
import Submission.Obl.hs304_concrete_character_measures.Descent.WholeChartScalar
import Submission.Obl.hs304_concrete_character_measures.Descent.NativeDualScalar

set_option autoImplicit false
set_option maxHeartbeats 2000000
set_option backward.defeqAttrib.useBackward true
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option linter.style.haveILetI false

namespace Submission.hs304_concrete_character_measures.Descent

open CategoryTheory
open Submission.Lib.HS304SheafWitt Submission.Lib.HS304CharacterGeometry
open Submission.Lib.HS304DualityComparisons

noncomputable section

local instance chartNativeScalarChoice (Z : TopCat.{0}) :
    HasDerivedCategory (RealSheaf Z) := derivedChoice Z
local instance chartNativeScalarCore (Z : TopCat.{0}) :
    (testObjects Z).IsTriangulated := testObjects_triangulated Z
local instance chartNativeScalarLocal {Z : TestSpace} (L : LocalCategoryData Z) :
    L.objects.IsTriangulated := L.triangulated
local instance chartNativeScalarSheafLinear (Z : TopCat.{0}) :
    Linear ℝ (RealSheaf Z) := realSheafLinear Z

/-- The specified native inclusion and puncturing transfer a scalar
cohomology map, for an arbitrary core object and arbitrary endomorphism. -/
theorem restrictedCoreEnd_homology_scalar_of_global {j : ℕ} (T : Geometry j)
    (X : TestSpace) (b : X.top) (A : TestCategory X.top) (u : End A) (q : ℤ) (c : ℝ)
    (hu : (DerivedCategory.Plus.homologyFunctor (RealSheaf X.top) q).map
      ((testInclusion X.top).map u) = c • 𝟙 _) :
    (DerivedCategory.Plus.homologyFunctor (RealSheaf (puncture X b).top) q).map
      ((localInclusion (T.localData (puncture X b))).map
        ((restrictedCoreFunctor T X b).functor.map u)) = c • 𝟙 _ := by
  let G := restrictedCoreFunctor T X b
  let J := localInclusion (T.localData (puncture X b))
  let K := DerivedCategory.Plus.homologyFunctor (RealSheaf (puncture X b).top) q
  let a := (restrictedCoreUnderlyingIso T X b).app A
  have hr := cochainRestriction_homology_scalar (punctureInclusion X b)
    (punctureInclusion_open X b)
    (T.localTheory.ambientRestriction X (puncture X b) (punctureInclusion X b)
      (punctureInclusion_open X b)) A.obj ((testInclusion X.top).map u) q c hu
  have hn := (restrictedCoreUnderlyingIso T X b).hom.naturality u
  change J.map (G.functor.map u) ≫ a.hom =
    a.hom ≫ (restriction T X b).map ((testInclusion X.top).map u) at hn
  apply (cancel_mono (K.mapIso a).hom).mp
  change K.map (J.map (G.functor.map u)) ≫ K.map a.hom = (c • 𝟙 _) ≫ K.map a.hom
  rw [← K.map_comp, hn, K.map_comp]
  erw [hr]
  change K.map a.hom ≫ (c • 𝟙 _) = (c • 𝟙 _) ≫ K.map a.hom
  erw [Linear.comp_smul, Linear.smul_comp, Category.id_comp, Category.comp_id]

variable {j n : ℕ} (T : Geometry j) (W : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin n)))
    (hW : IsConnected (W : Set (EuclideanSpace ℝ (Fin n))))
    (X : TestSpace) (f : C(W, X.top))

include hW

/-- The actual underlyingPush comparison carries unrestricted chart
scalarity to the specified native push functor. -/
theorem connectedChart_nativePush_homology_scalar
    (ω : (T.push (TestSpace.euclideanOpen n W) X f).functor ⟶
      (T.push (TestSpace.euclideanOpen n W) X f).functor) (q : ℤ) :
    ∃ c : ℝ, ∀ A : TestCategory (TestSpace.euclideanOpen n W).top,
      (DerivedCategory.Plus.homologyFunctor (RealSheaf X.top) q).map
        ((testInclusion X.top).map (ω.app A)) = c • 𝟙 _ := by
  let S := TestSpace.euclideanOpen n W
  let e := T.underlyingPush S X f
  let δ := e.inv ≫ Functor.whiskerRight ω (testInclusion X.top) ≫ e.hom
  let H := DerivedCategory.Plus.homologyFunctor (RealSheaf X.top) q
  obtain ⟨c, hc⟩ := connectedChart_naturalEnd_homology_scalar T W hW X f q δ
  refine ⟨c, ?_⟩
  intro A
  have hn : (testInclusion X.top).map (ω.app A) ≫ (e.app A).hom =
      (e.app A).hom ≫ δ.app A := by
    change (testInclusion X.top).map (ω.app A) ≫ (e.app A).hom =
      (e.app A).hom ≫ ((e.app A).inv ≫
        (testInclusion X.top).map (ω.app A) ≫ (e.app A).hom)
    simp only [Iso.hom_inv_id_assoc]
  apply (cancel_mono (H.mapIso (e.app A)).hom).mp
  change H.map ((testInclusion X.top).map (ω.app A)) ≫ H.map (e.app A).hom =
    (c • 𝟙 _) ≫ H.map (e.app A).hom
  rw [← H.map_comp, hn, H.map_comp, hc A]
  change H.map (e.app A).hom ≫ (c • 𝟙 _) = (c • 𝟙 _) ≫ H.map (e.app A).hom
  erw [Linear.comp_smul, Linear.smul_comp, Category.id_comp, Category.comp_id]

/-- The same one scalar works on every core object after the prescribed
puncturing of the native chart push. -/
theorem connectedChart_restrictedPush_homology_scalar (b : X.top)
    (ω : (T.push (TestSpace.euclideanOpen n W) X f).functor ⟶
      (T.push (TestSpace.euclideanOpen n W) X f).functor) (q : ℤ) :
    ∃ c : ℝ, ∀ A : TestCategory (TestSpace.euclideanOpen n W).top,
      (DerivedCategory.Plus.homologyFunctor (RealSheaf (puncture X b).top) q).map
        ((localInclusion (T.localData (puncture X b))).map
          ((restrictedCoreFunctor T X b).functor.map (ω.app A))) = c • 𝟙 _ := by
  obtain ⟨c, hc⟩ := connectedChart_nativePush_homology_scalar T W hW X f ω q
  exact ⟨c, fun A => restrictedCoreEnd_homology_scalar_of_global T X b _ (ω.app A) q c (hc A)⟩

/-- Control of the actual dual argument for every chart source object.
The comparison is the literal composite push/inclusion/restriction one. -/
theorem connectedChart_restrictedDual_homology_scalar (b : X.top)
    (ω : (T.push (TestSpace.euclideanOpen n W) X f).functor ⟶
      (T.push (TestSpace.euclideanOpen n W) X f).functor) (q : ℤ) :
    ∃ c : ℝ, ∀ A : TestCategory (TestSpace.euclideanOpen n W).top,
      (DerivedCategory.Plus.homologyFunctor (RealSheaf (puncture X b).top) q).map
        ((localInclusion (T.localData (puncture X b))).map
          ((T.localTheory.duality (puncture X b)).map
            ((restrictedCoreFunctor T X b).functor.map (ω.app A)))) = c • 𝟙 _ := by
  let S := TestSpace.euclideanOpen n W
  let P := T.push S X f
  let G := restrictedCoreFunctor T X b
  let H := localInclusion (T.localData (puncture X b)) ⋙
    DerivedCategory.Plus.homologyFunctor (RealSheaf (puncture X b).top) q
  obtain ⟨c, hc⟩ := connectedChart_restrictedPush_homology_scalar T W hW X f b
    (dualityNatEnd P ω) q
  refine ⟨c, ?_⟩
  intro A
  let e := (P.comp G).compare A
  have hn := map_dualityNatEnd_app_compare P G ω A
  apply (cancel_epi (H.mapIso e).hom).mp
  change H.map e.hom ≫ H.map ((T.localTheory.duality (puncture X b)).map
      (G.functor.map (ω.app A))) = H.map e.hom ≫ (c • 𝟙 _)
  rw [← H.map_comp, ← hn, H.map_comp]
  erw [hc ((T.duality S).obj A)]
  change (c • 𝟙 _) ≫ H.map e.hom = H.map e.hom ≫ (c • 𝟙 _)
  erw [Linear.smul_comp, Linear.comp_smul, Category.id_comp]

end
end Submission.hs304_concrete_character_measures.Descent
