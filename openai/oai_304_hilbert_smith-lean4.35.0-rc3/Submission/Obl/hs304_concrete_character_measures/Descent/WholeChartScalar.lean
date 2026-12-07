-- Ported from this LOT tree, o254 `hs304_punctured_deck_transport_descent`, commit df25acf3,
-- Submission/Obl/hs304_punctured_deck_transport_descent/WholeChartScalar.lean; only its module path and namespace were changed.
-- Its own provenance comments follow.
import Submission.Obl.hs304_concrete_character_measures.Descent.CarrierCofinality
import Submission.Obl.hs304_concrete_character_measures.Descent.CarrierConstants
import Submission.Obl.hs304_concrete_character_measures.Descent.PointProbes

/-! Combine x1311's compact-probe and point-field scalarity with connected
compact-carrier cofinality. The outgoing chart map is completely arbitrary.
This classifies cohomology maps, not derived comparison morphisms. -/

set_option autoImplicit false
set_option maxHeartbeats 2000000
set_option backward.defeqAttrib.useBackward true
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option linter.style.haveILetI false

namespace Submission.hs304_concrete_character_measures.Descent

open CategoryTheory CategoryTheory.Functor CategoryTheory.Limits Set TopologicalSpace
open Submission.Lib.HS304SheafWitt Submission.Lib.HS304CharacterGeometry
open Submission.Obl.hs304_compact_character_class_covariance

noncomputable section

local instance wholeChartDerived (Z : TopCat.{0}) :
    HasDerivedCategory (RealSheaf Z) := derivedChoice Z
local instance wholeChartCore (Z : TopCat.{0}) :
    (testObjects Z).IsTriangulated := testObjects_triangulated Z
local instance wholeChartSheafLinear (Z : TopCat.{0}) :
    Linear ℝ (RealSheaf Z) := realSheafLinear Z
local instance wholeChartT2 (Z : TestSpace) : T2Space Z.top := testT2 Z

/-- Naturality carries a scalar component to a retract without any
additivity or linearity assumption on the functor itself. -/
theorem natEnd_scalar_of_retract {C B : Type*} [Category* C] [Category* B]
    [Preadditive B] [Linear ℝ B] (F : C ⥤ B) (τ : F ⟶ F)
    {A A' : C} (r : Retract A A') (c : ℝ) (h : τ.app A' = c • 𝟙 _) :
    τ.app A = c • 𝟙 _ := by
  have hn := congrArg (fun z => z ≫ F.map r.r) (τ.naturality r.i)
  simpa only [h, Linear.comp_smul, Linear.smul_comp, Category.id_comp,
    Category.assoc, ← F.map_comp, r.retract, F.map_id, Category.comp_id] using hn.symm

/-- Every global natural endomorphism of actual direct image on the
compact-source core of a connected Euclidean chart is scalar in each
cohomology degree, simultaneously on all source objects. The chart need
not be compact, and its outgoing map need not be closed or proper. -/
theorem connectedChart_naturalEnd_homology_scalar {j n : ℕ} (T : Geometry j)
    (W : Opens (EuclideanSpace ℝ (Fin n)))
    (hW : IsConnected (W : Set (EuclideanSpace ℝ (Fin n))))
    (Y : TestSpace) (f : C(W, Y.top)) (q : ℤ)
    (θ : testInclusion (TestSpace.euclideanOpen n W).top ⋙ derivedPush (TopCat.ofHom f) ⟶
      testInclusion (TestSpace.euclideanOpen n W).top ⋙ derivedPush (TopCat.ofHom f)) :
    ∃ c : ℝ, ∀ A : TestCategory (TestSpace.euclideanOpen n W).top,
      (DerivedCategory.Plus.homologyFunctor (RealSheaf Y.top) q).map (θ.app A) = c • 𝟙 _ := by
  let W₀ := TestSpace.euclideanOpen n W
  letI : PathConnectedSpace W₀.top :=
    isPathConnected_iff_pathConnectedSpace.mp (W.isOpen.isConnected_iff_isPathConnected.mp hW)
  let hT := Submission.Obl.hs304_compact_source_germ_calculus.germLocalization j T
  let H := DerivedCategory.Plus.homologyFunctor (RealSheaf Y.top) q
  let F := testInclusion W₀.top ⋙ derivedPush (TopCat.ofHom f) ⋙ H
  let τ : F ⟶ F := whiskerRight θ H
  obtain ⟨c, hc⟩ := point_naturalEnd_homology_scalar T hT W₀ Y f q θ
  obtain ⟨z, hz⟩ := hW.nonempty
  let x₀ : W := ⟨z, hz⟩
  refine ⟨c, ?_⟩
  intro A
  obtain ⟨R, B, ⟨r₀⟩⟩ := testObject_retract_carrierPush W x₀ hW A
  letI : CompactSpace R.space.top := isCompact_iff_compactSpace.mp R.compact
  letI : PreconnectedSpace R.space.top :=
    isPreconnected_iff_preconnectedSpace.mp R.connected.isPreconnected
  let P := T.push R.space W₀ R.inclusion
  let e : (P.functor.obj B).obj ≅ R.ambientPush.obj B :=
    (T.underlyingPush R.space W₀ R.inclusion).app B
  let r : Retract A (P.functor.obj B) :=
    { i := ObjectProperty.homMk (r₀.i ≫ e.inv)
      r := ObjectProperty.homMk (e.hom ≫ r₀.r)
      retract := by
        apply ObjectProperty.hom_ext
        change (r₀.i ≫ e.inv) ≫ (e.hom ≫ r₀.r) = 𝟙 A.obj
        simpa only [Category.assoc, Iso.inv_hom_id_assoc] using r₀.retract }
  obtain ⟨d, hd⟩ := probe_naturalEnd_homology_scalar T hT R.space W₀ Y R.inclusion f
    (f.comp R.inclusion).continuous.isClosedMap q (R.shiftedConstant q)
    (R.shiftedConstantIso q) θ
  let xR : R.space.top := ⟨(x₀ : EuclideanSpace ℝ (Fin n)), R.point_mem⟩
  let Q := pointProbe T R.space q xR
  let a : P.functor.obj Q ≅ pointProbe T W₀ q x₀ :=
    (nativeCompositionIso T TestSpace.point R.space W₀
      (ContinuousMap.const TestSpace.point.top xR) R.inclusion).app (T.pointObject⟦-q⟧)
  have hd₀ : H.map (θ.app (pointProbe T W₀ q x₀)) = d • 𝟙 _ :=
    natEnd_scalar_of_iso F τ a d (hd Q)
  have hdc : d = c :=
    end_scalar_unique (pointProbeCohomology_not_isZero T W₀ Y f q x₀) hd₀ (hc x₀)
  subst d
  exact natEnd_scalar_of_retract F τ r c (hd B)

end
end Submission.hs304_concrete_character_measures.Descent
