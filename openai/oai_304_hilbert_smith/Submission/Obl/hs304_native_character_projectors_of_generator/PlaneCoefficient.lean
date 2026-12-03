-- Adapted from this LOT tree, obligation o215, session x0775, commit 9ea454d.
-- Original source: Submission/Obl/hs304_canonical_orbit_spectral_forms/PlaneCoefficient.lean.
-- Earlier source attributions are retained below.
-- Adapted from this LOT tree, o166/x0611, commit b60178b,
-- Submission/Obl/hs304_concrete_character_measures/PlaneCoefficient.lean.
-- The coordinate splitting follows the same-tree o004/x0111 LocalComplexDouble.lean construction,
-- here with ModuleCat coefficients and the prescribed two-axis sphere map.
import Submission.Obl.hs304_native_character_projectors_of_generator.SpherePlane
import Submission.Lib.HS304SheafCharacters.RealCharacterSheaf

set_option autoImplicit false
set_option backward.defeqAttrib.useBackward true
set_option backward.isDefEq.respectTransparency false

namespace Submission.Obl.hs304_native_character_projectors_of_generator

open CategoryTheory CategoryTheory.Limits
open Submission.Lib.HS304SheafWitt

noncomputable section

abbrev planeRealAxis : ModuleCat.of ℝ ℝ ⟶ Submission.Lib.HS304SheafCharacters.realComplexPlaneModule :=
  Submission.Lib.HS304CharacterGeometry.realAxis

abbrev planeImaginaryAxis : ModuleCat.of ℝ ℝ ⟶ Submission.Lib.HS304SheafCharacters.realComplexPlaneModule :=
  Submission.Lib.HS304CharacterGeometry.imaginaryAxis

def planeRealPart : Submission.Lib.HS304SheafCharacters.realComplexPlaneModule ⟶ ModuleCat.of ℝ ℝ :=
  ModuleCat.ofHom Complex.reLm

def planeImaginaryPart : Submission.Lib.HS304SheafCharacters.realComplexPlaneModule ⟶ ModuleCat.of ℝ ℝ :=
  ModuleCat.ofHom Complex.imLm

@[simp] theorem planeRealAxis_part : planeRealAxis ≫ planeRealPart = 𝟙 _ := by
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro x
  rfl
@[simp] theorem planeRealAxis_imaginaryPart : planeRealAxis ≫ planeImaginaryPart = 0 := by
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro x
  rfl
@[simp] theorem planeImaginaryAxis_realPart : planeImaginaryAxis ≫ planeRealPart = 0 := by
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro x
  change (Complex.I * (x : ℂ)).re = 0
  simp
@[simp] theorem planeImaginaryAxis_part : planeImaginaryAxis ≫ planeImaginaryPart = 𝟙 _ := by
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro x
  change (Complex.I * (x : ℂ)).im = x
  simp

theorem plane_axis_components :
    planeRealPart ≫ planeRealAxis + planeImaginaryPart ≫ planeImaginaryAxis = 𝟙 _ := by
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro z
  change (z.re : ℂ) + Complex.I * (z.im : ℂ) = z
  simpa only [mul_comm] using Complex.re_add_im z

variable {C D : Type*} [Category* C] [Category* D] [Preadditive C] [Preadditive D]
  [HasBinaryBiproducts C] (H : C ⥤ D) [H.Additive]
  (F : ModuleCat.{0} ℝ ⥤ D) [F.Additive] (A : C)
  (e : H.obj A ≅ F.obj (ModuleCat.of ℝ ℝ))

def twoAxisCoefficientMap : H.obj (A ⊞ A) ⟶
    F.obj Submission.Lib.HS304SheafCharacters.realComplexPlaneModule :=
  H.map biprod.fst ≫ e.hom ≫ F.map planeRealAxis +
    H.map biprod.snd ≫ e.hom ≫ F.map planeImaginaryAxis

def twoAxisCoefficientInverse : F.obj Submission.Lib.HS304SheafCharacters.realComplexPlaneModule ⟶
    H.obj (A ⊞ A) :=
  F.map planeRealPart ≫ e.inv ≫ H.map biprod.inl +
    F.map planeImaginaryPart ≫ e.inv ≫ H.map biprod.inr

theorem twoAxisCoefficient_hom_inv :
    twoAxisCoefficientMap H F A e ≫ twoAxisCoefficientInverse H F A e = 𝟙 _ := by
  simp only [twoAxisCoefficientMap, twoAxisCoefficientInverse,
    Preadditive.add_comp, Preadditive.comp_add, Category.assoc]
  simp only [← F.map_comp_assoc, planeRealAxis_part, planeRealAxis_imaginaryPart,
    planeImaginaryAxis_realPart, planeImaginaryAxis_part, F.map_id, F.map_zero,
    Category.id_comp, zero_comp, comp_zero, Iso.hom_inv_id_assoc,
    add_zero, zero_add]
  rw [← H.map_comp, ← H.map_comp, ← H.map_add, biprod.total, H.map_id]

theorem twoAxisCoefficient_inv_hom :
    twoAxisCoefficientInverse H F A e ≫ twoAxisCoefficientMap H F A e = 𝟙 _ := by
  simp only [twoAxisCoefficientMap, twoAxisCoefficientInverse,
    Preadditive.add_comp, Preadditive.comp_add, Category.assoc]
  simp only [← H.map_comp_assoc, biprod.inl_fst, biprod.inl_snd, biprod.inr_fst,
    biprod.inr_snd, H.map_id, H.map_zero, Category.id_comp, zero_comp, comp_zero,
    Iso.inv_hom_id_assoc, add_zero, zero_add]
  rw [← F.map_comp, ← F.map_comp, ← F.map_add, plane_axis_components, F.map_id]

theorem twoAxisCoefficientMap_isIso : IsIso (twoAxisCoefficientMap H F A e) :=
  ⟨⟨twoAxisCoefficientInverse H F A e, twoAxisCoefficient_hom_inv H F A e,
    twoAxisCoefficient_inv_hom H F A e⟩⟩

section Sphere

local instance planeCoefficientDerivedChoice (X : TopCat.{0}) : HasDerivedCategory (RealSheaf X) :=
  derivedChoice X
local instance planeCoefficientTestTriangulated (X : TopCat.{0}) :
    (testObjects X).IsTriangulated := testObjects_triangulated X
local instance planeCoefficientTestInclusionAdditive (X : TopCat.{0}) :
    (testInclusion X).Additive := ⟨by intros; rfl⟩
theorem constantComplexFunctor_additive (X : TopCat.{0}) :
    (constantComplexFunctor X).Additive := by
  constructor
  intro A B f g
  let C := constantSheaf (Opens.grothendieckTopology X) (ModuleCat.{0} ℝ)
  let Q := DerivedCategory.Plus.singleFunctor (RealSheaf X) 0
  have hC : C.map (f + g) = C.map f + C.map g := Functor.map_add C
  have hQ : Q.map (C.map f + C.map g) = Q.map (C.map f) + Q.map (C.map g) :=
    Functor.map_add Q
  exact (congrArg Q.map hC).trans hQ

local instance planeCoefficientConstantAdditive (X : TopCat.{0}) :
    (constantComplexFunctor X).Additive := constantComplexFunctor_additive X

def spherePlaneCoefficientMap {j : ℕ} (T : Geometry j) :
    (testInclusion (TestSpace.sphere (2 * j + 3)).top).obj (spherePlane T).obj ⟶
      (constantComplexFunctor (TestSpace.sphere (2 * j + 3)).top).obj
        Submission.Lib.HS304SheafCharacters.realComplexPlaneModule :=
  Submission.Lib.HS304CharacterGeometry.planeCoefficientMap T

theorem spherePlaneCoefficientMap_isIso {j : ℕ} (T : Geometry j) :
    IsIso (spherePlaneCoefficientMap T) :=
  twoAxisCoefficientMap_isIso (testInclusion _) (constantComplexFunctor _) T.orientation.obj T.orientationIso

end Sphere

end
end Submission.Obl.hs304_native_character_projectors_of_generator
