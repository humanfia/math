-- Ported from this LOT tree, o254 `hs304_punctured_deck_transport_descent`, commit df25acf3,
-- Submission/Obl/hs304_punctured_deck_transport_descent/CoefficientFrames.lean; only its module path and namespace were changed.
-- Its own provenance comments follow.
-- Adapted from this LOT tree, o247/x1187, 6af3a859,
-- Submission/Obl/hs304_punctured_square_deck_isometry/CoefficientFrames.lean.
import Submission.Obl.hs304_local_orientation_underlying_normalization.ConstantScalars
import Submission.Obl.hs304_native_character_projectors_of_generator.PlaneCoefficient
import Submission.Lib.HS304FiniteLineExtension.ConstantLinear
import Submission.Lib.HS304OpenCoefficientTransport.CanonicalCoefficientNaturality

set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option backward.defeqAttrib.useBackward true
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace Submission.hs304_concrete_character_measures.Descent

open CategoryTheory CategoryTheory.Limits
open Submission.Lib.HS304SheafWitt Submission.Lib.HS304CharacterGeometry
open Submission.Lib.HS304SheafCharacters
open Submission.Obl.hs304_native_character_projectors_of_generator
  (planeRealAxis planeImaginaryAxis planeRealPart planeImaginaryPart
   planeRealAxis_part planeRealAxis_imaginaryPart planeImaginaryAxis_realPart
   planeImaginaryAxis_part plane_axis_components)
open Submission.Obl.hs304_local_orientation_underlying_normalization
open Submission.Lib.HS304OpenCoefficientTransport

noncomputable section

local instance framesDerived (X : TopCat.{0}) : HasDerivedCategory (RealSheaf X) :=
  derivedChoice X
local instance framesAmbientLinear (X : TopCat.{0}) : Linear ℝ (Ambient X) :=
  ambientLinear X
local instance framesConstantAdditive (X : TopCat.{0}) :
    (constantComplexFunctor X).Additive :=
  Submission.Lib.HS304FiniteLineExtension.constantComplexFunctor_additive X
local instance framesConstantLinear (X : TopCat.{0}) :
    (constantComplexFunctor X).Linear ℝ :=
  Submission.Lib.HS304FiniteLineExtension.constantComplexFunctor_linear X

/-- Two split axes detect an endomorphism by its four scalar components. -/
theorem splitAxes_end_ext {C : Type*} [Category* C] [Preadditive C]
    {L P : C} (i₁ i₂ : L ⟶ P) (p₁ p₂ : P ⟶ L)
    (htotal : p₁ ≫ i₁ + p₂ ≫ i₂ = 𝟙 P) (u v : P ⟶ P)
    (h₁₁ : i₁ ≫ u ≫ p₁ = i₁ ≫ v ≫ p₁)
    (h₁₂ : i₁ ≫ u ≫ p₂ = i₁ ≫ v ≫ p₂)
    (h₂₁ : i₂ ≫ u ≫ p₁ = i₂ ≫ v ≫ p₁)
    (h₂₂ : i₂ ≫ u ≫ p₂ = i₂ ≫ v ≫ p₂) : u = v := by
  have h₁ : i₁ ≫ u = i₁ ≫ v := by
    have h := congrArg₂ (fun a b => a ≫ i₁ + b ≫ i₂) h₁₁ h₁₂
    simpa only [Category.assoc, ← Preadditive.comp_add, htotal, Category.comp_id] using h
  have h₂ : i₂ ≫ u = i₂ ≫ v := by
    have h := congrArg₂ (fun a b => a ≫ i₁ + b ≫ i₂) h₂₁ h₂₂
    simpa only [Category.assoc, ← Preadditive.comp_add, htotal, Category.comp_id] using h
  have h := congrArg₂ (fun a b => p₁ ≫ a + p₂ ≫ b) h₁ h₂
  simpa only [← Category.assoc, ← Preadditive.add_comp, htotal, Category.id_comp] using h

/-- Every derived endomorphism of the constant real plane on a connected
space comes from one actual linear coefficient map. -/
theorem constantPlane_end_lift (X : TopCat.{0}) [PreconnectedSpace X]
    (u : Chart.coefficient X ⟶ Chart.coefficient X) :
    ∃ m : realComplexPlaneModule ⟶ realComplexPlaneModule,
      (constantComplexFunctor X).map m = u := by
  let F := constantComplexFunctor X
  let i₁ := F.map planeRealAxis
  let i₂ := F.map planeImaginaryAxis
  let p₁ := F.map planeRealPart
  let p₂ := F.map planeImaginaryPart
  obtain ⟨a, ha⟩ := realConstantComplex_end_scalar X (i₁ ≫ u ≫ p₁)
  obtain ⟨b, hb⟩ := realConstantComplex_end_scalar X (i₁ ≫ u ≫ p₂)
  obtain ⟨c, hc⟩ := realConstantComplex_end_scalar X (i₂ ≫ u ≫ p₁)
  obtain ⟨d, hd⟩ := realConstantComplex_end_scalar X (i₂ ≫ u ≫ p₂)
  let m : realComplexPlaneModule ⟶ realComplexPlaneModule :=
    a • (planeRealPart ≫ planeRealAxis) +
      b • (planeRealPart ≫ planeImaginaryAxis) +
      c • (planeImaginaryPart ≫ planeRealAxis) +
      d • (planeImaginaryPart ≫ planeImaginaryAxis)
  refine ⟨m, ?_⟩
  have ht : p₁ ≫ i₁ + p₂ ≫ i₂ = 𝟙 (Chart.coefficient X) := by
    change F.map planeRealPart ≫ F.map planeRealAxis +
      F.map planeImaginaryPart ≫ F.map planeImaginaryAxis = 𝟙 (F.obj realComplexPlaneModule)
    rw [← F.map_comp, ← F.map_comp, ← F.map_add, plane_axis_components, F.map_id]
  apply splitAxes_end_ext i₁ i₂ p₁ p₂ ht
  · rw [ha]
    change F.map planeRealAxis ≫ F.map m ≫ F.map planeRealPart =
      a • 𝟙 (F.obj (ModuleCat.of ℝ ℝ))
    simp only [← F.map_comp, m, Preadditive.comp_add, Preadditive.add_comp, Linear.comp_smul,
      Linear.smul_comp, Category.assoc, planeRealAxis_part, planeRealAxis_imaginaryPart,
      planeImaginaryAxis_realPart, Category.comp_id, comp_zero, smul_zero, add_zero, F.map_smul,
      F.map_id]
  · rw [hb]
    change F.map planeRealAxis ≫ F.map m ≫ F.map planeImaginaryPart =
      b • 𝟙 (F.obj (ModuleCat.of ℝ ℝ))
    simp only [← F.map_comp, m, Preadditive.comp_add, Preadditive.add_comp, Linear.comp_smul,
      Linear.smul_comp, Category.assoc, planeRealAxis_part, planeRealAxis_imaginaryPart,
      planeImaginaryAxis_part, Category.comp_id, comp_zero, smul_zero, add_zero, zero_add,
      F.map_smul, F.map_id]
  · rw [hc]
    change F.map planeImaginaryAxis ≫ F.map m ≫ F.map planeRealPart =
      c • 𝟙 (F.obj (ModuleCat.of ℝ ℝ))
    simp only [← F.map_comp, m, Preadditive.comp_add, Preadditive.add_comp, Linear.comp_smul,
      Linear.smul_comp, Category.assoc, planeRealAxis_part, planeImaginaryAxis_realPart,
      planeImaginaryAxis_part, Category.comp_id, comp_zero, smul_zero, add_zero, zero_add,
      F.map_smul, F.map_id]
  · rw [hd]
    change F.map planeImaginaryAxis ≫ F.map m ≫ F.map planeImaginaryPart =
      d • 𝟙 (F.obj (ModuleCat.of ℝ ℝ))
    simp only [← F.map_comp, m, Preadditive.comp_add, Preadditive.add_comp, Linear.comp_smul,
      Linear.smul_comp, Category.assoc, planeRealAxis_imaginaryPart, planeImaginaryAxis_realPart,
      planeImaginaryAxis_part, Category.comp_id, comp_zero, smul_zero, add_zero, zero_add,
      F.map_smul, F.map_id]

/-- On a connected source, the coefficient-one derived action is natural
for every actual constant-plane endomorphism, including a change of frame. -/
theorem canonicalPlanePush_commutes (X : TopCat.{0}) [PreconnectedSpace X]
    (q : X ⟶ X) (u : Chart.coefficient X ⟶ Chart.coefficient X) :
    u ≫ Submission.Lib.HS304TestTopology.canonicalConstantDerivedPush ℝ
      realComplexPlaneModule q =
    Submission.Lib.HS304TestTopology.canonicalConstantDerivedPush ℝ
      realComplexPlaneModule q ≫ (derivedPush q).map u := by
  obtain ⟨m, rfl⟩ := constantPlane_end_lift X u
  exact canonicalConstantDerivedPush_naturality ℝ q m

/-- The coefficient-one source action does not depend on the chosen
constant-plane frame on a connected chart. -/
theorem canonicalPlanePush_frame_independent (X : TopCat.{0}) [PreconnectedSpace X]
    (q : X ⟶ X) {A : Ambient X} (c₁ c₂ : A ≅ Chart.coefficient X) :
    c₁.hom ≫ Submission.Lib.HS304TestTopology.canonicalConstantDerivedPush ℝ
      realComplexPlaneModule q ≫ (derivedPush q).map c₁.inv =
    c₂.hom ≫ Submission.Lib.HS304TestTopology.canonicalConstantDerivedPush ℝ
      realComplexPlaneModule q ≫ (derivedPush q).map c₂.inv := by
  let R := derivedPush q
  let z := Submission.Lib.HS304TestTopology.canonicalConstantDerivedPush ℝ
    realComplexPlaneModule q
  have h := canonicalPlanePush_commutes X q (c₁.inv ≫ c₂.hom)
  change (c₁.inv ≫ c₂.hom) ≫ z = z ≫ R.map (c₁.inv ≫ c₂.hom) at h
  have hh := congrArg (fun k => c₁.hom ≫ k ≫ R.map c₂.inv) h
  simpa only [Category.assoc, Iso.hom_inv_id_assoc, ← R.map_comp,
    Iso.hom_inv_id, Category.comp_id] using hh.symm

end
end Submission.hs304_concrete_character_measures.Descent
