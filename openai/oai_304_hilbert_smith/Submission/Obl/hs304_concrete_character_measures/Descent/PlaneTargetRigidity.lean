-- Ported from this LOT tree, o254 `hs304_punctured_deck_transport_descent`, commit df25acf3,
-- Submission/Obl/hs304_punctured_deck_transport_descent/PlaneTargetRigidity.lean; only its module path and namespace were changed.
-- Its own provenance comments follow.
import Submission.Obl.hs304_concrete_character_measures.Descent.EquivalenceTargetRigidity
import Submission.Obl.hs304_native_character_projectors_of_generator.PlaneCoefficient
import Submission.Obl.hs304_translated_region_contraction.Degree.GeometryTranslation

set_option autoImplicit false
set_option backward.defeqAttrib.useBackward true
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1000000
set_option linter.style.haveILetI false

namespace Submission.hs304_concrete_character_measures.Descent

open CategoryTheory CategoryTheory.Limits TopologicalSpace
open Submission.Lib.HS304SheafWitt Submission.Lib.HS304CharacterGeometry
open Submission.Lib.HS304SheafCharacters
open Submission.Obl.hs304_native_character_projectors_of_generator
  (planeRealAxis planeImaginaryAxis planeRealPart planeImaginaryPart plane_axis_components
    constantComplexFunctor_additive)

noncomputable section

local instance planeTargetDerived (X : TopCat.{0}) :
    HasDerivedCategory (RealSheaf X) := derivedChoice X
local instance planeTargetCore (X : TopCat.{0}) :
    (testObjects X).IsTriangulated := testObjects_triangulated X
local instance planeTargetSheafLinear (X : TopCat.{0}) :
    Linear ℝ (RealSheaf X) := realSheafLinear X
local instance planeTargetAmbientLinear (X : TopCat.{0}) :
    Linear ℝ (Ambient X) := ambientLinear X

/-- A specified scalar action on constant real targets determines the
same action on the actual coefficient plane. -/
theorem constantPlane_scalar_action (X : TopCat.{0}) (B : Ambient X) (u : End B) (c : ℝ)
    (h : ∀ b : B ⟶ realConstantComplex X, u ≫ b = c • b)
    (a : B ⟶ Chart.coefficient X) : u ≫ a = c • a := by
  let K := constantComplexFunctor X
  let i₁ := K.map planeRealAxis
  let i₂ := K.map planeImaginaryAxis
  let p₁ := K.map planeRealPart
  let p₂ := K.map planeImaginaryPart
  letI : K.Additive := constantComplexFunctor_additive X
  have ht : p₁ ≫ i₁ + p₂ ≫ i₂ = 𝟙 (Chart.coefficient X) := by
    change K.map planeRealPart ≫ K.map planeRealAxis +
      K.map planeImaginaryPart ≫ K.map planeImaginaryAxis =
        𝟙 (K.obj realComplexPlaneModule)
    rw [← K.map_comp, ← K.map_comp, ← K.map_add, plane_axis_components, K.map_id]
  have h₁ : (u ≫ a) ≫ p₁ = (c • a) ≫ p₁ := by
    simpa only [Category.assoc, Linear.smul_comp] using h (a ≫ p₁)
  have h₂ : (u ≫ a) ≫ p₂ = (c • a) ≫ p₂ := by
    simpa only [Category.assoc, Linear.smul_comp] using h (a ≫ p₂)
  have hh := congrArg₂ (fun f g => f ≫ i₁ + g ≫ i₂) h₁ h₂
  simpa only [Category.assoc, ← Preadditive.comp_add, ht, Category.comp_id] using hh

/-- Two constant coefficient axes extend exact target rigidity to the
actual real complex plane, including any specified plane frame. -/
theorem equivalenceChart_naturalEnd_plane_maps {j : ℕ} (T : Geometry j)
    (W : Opens (EuclideanSpace ℝ (Fin (2 * j + 3))))
    (hW : IsConnected (W : Set (EuclideanSpace ℝ (Fin (2 * j + 3)))))
    (F : TestCategory (TestSpace.euclideanOpen (2 * j + 3) W).top ⥤
      TestCategory (TestSpace.euclideanOpen (2 * j + 3) W).top)
    [F.IsEquivalence] (τ : F ⟶ F) :
    ∃ c : ℝ, ∀ (B : TestCategory (TestSpace.euclideanOpen (2 * j + 3) W).top)
      (A : Ambient (TestSpace.euclideanOpen (2 * j + 3) W).top)
      (e : A ≅ Chart.coefficient (TestSpace.euclideanOpen (2 * j + 3) W).top)
      (b : (F.obj B).obj ⟶ A),
      (testInclusion (TestSpace.euclideanOpen (2 * j + 3) W).top).map
        (τ.app B) ≫ b = c • b := by
  obtain ⟨c, hc⟩ := equivalenceChart_naturalEnd_constantSingle_maps T W hW F τ
  refine ⟨c, ?_⟩
  intro B A e b
  let X := (TestSpace.euclideanOpen (2 * j + 3) W).top
  let K := constantComplexFunctor X
  let J := testInclusion X
  let i₁ := K.map planeRealAxis
  let i₂ := K.map planeImaginaryAxis
  let p₁ := K.map planeRealPart
  let p₂ := K.map planeImaginaryPart
  letI : K.Additive := constantComplexFunctor_additive X
  have ht : p₁ ≫ i₁ + p₂ ≫ i₂ = 𝟙 (Chart.coefficient X) := by
    change K.map planeRealPart ≫ K.map planeRealAxis +
      K.map planeImaginaryPart ≫ K.map planeImaginaryAxis =
        𝟙 (K.obj realComplexPlaneModule)
    rw [← K.map_comp, ← K.map_comp, ← K.map_add, plane_axis_components, K.map_id]
  have hplane (a : (F.obj B).obj ⟶ Chart.coefficient X) :
      J.map (τ.app B) ≫ a = c • a := by
    have h₁ := hc 0 B (a ≫ p₁)
    have h₂ := hc 0 B (a ≫ p₂)
    have h₁' : (J.map (τ.app B) ≫ a) ≫ p₁ = (c • a) ≫ p₁ := by
      simpa only [Category.assoc, Linear.smul_comp] using h₁
    have h₂' : (J.map (τ.app B) ≫ a) ≫ p₂ = (c • a) ≫ p₂ := by
      simpa only [Category.assoc, Linear.smul_comp] using h₂
    have h := congrArg₂ (fun u v => u ≫ i₁ + v ≫ i₂) h₁' h₂'
    simpa only [Category.assoc, ← Preadditive.comp_add, ht, Category.comp_id] using h
  apply (cancel_mono e.hom).mp
  simpa only [Category.assoc, Linear.smul_comp] using hplane (b ≫ e.hom)

/-- In particular, every whole-chart source homeomorphism comparison
has an exact scalar action on arrows into the literal framed plane.
The core object being translated need not be a single. -/
theorem homeoChart_naturalEnd_plane_maps {j : ℕ} (T : Geometry j)
    (W : Opens (EuclideanSpace ℝ (Fin (2 * j + 3))))
    (hW : IsConnected (W : Set (EuclideanSpace ℝ (Fin (2 * j + 3)))))
    (g : W ≃ₜ W)
    (τ : (T.push (TestSpace.euclideanOpen (2 * j + 3) W)
        (TestSpace.euclideanOpen (2 * j + 3) W) (g : C(W, W))).functor ⟶
      (T.push (TestSpace.euclideanOpen (2 * j + 3) W)
        (TestSpace.euclideanOpen (2 * j + 3) W) (g : C(W, W))).functor) :
    ∃ c : ℝ, ∀ (B : TestCategory (TestSpace.euclideanOpen (2 * j + 3) W).top)
      (A : Ambient (TestSpace.euclideanOpen (2 * j + 3) W).top)
      (_e : A ≅ Chart.coefficient (TestSpace.euclideanOpen (2 * j + 3) W).top)
      (b : ((T.push (TestSpace.euclideanOpen (2 * j + 3) W)
        (TestSpace.euclideanOpen (2 * j + 3) W) (g : C(W, W))).functor.obj B).obj ⟶ A),
      (testInclusion (TestSpace.euclideanOpen (2 * j + 3) W).top).map
        (τ.app B) ≫ b = c • b := by
  let X := TestSpace.euclideanOpen (2 * j + 3) W
  let P := (T.push X X (g : C(W, W))).functor
  letI : P.IsEquivalence :=
    Submission.Obl.hs304_translated_region_contraction.geometryHomeomorphPushEquivalence T X X g
  exact equivalenceChart_naturalEnd_plane_maps T W hW P τ

end
end Submission.hs304_concrete_character_measures.Descent
