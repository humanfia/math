import Submission.Obl.hs304_compact_source_bounded.BoundedClosure
import Mathlib.CategoryTheory.ObjectProperty.Equivalence

/-! The literal bounded part of the fixed ambient D^+ is the native full D^b. -/

set_option autoImplicit false
set_option backward.defeqAttrib.useBackward true
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace Submission.Obl.hs304_local_verdier_theory_exists
open CategoryTheory
open Submission.Lib.HS304SheafWitt
open Submission.Obl.hs304_compact_source_bounded
noncomputable section

local instance boundedAmbientChoice (X : TopCat.{0}) : HasDerivedCategory (RealSheaf X) := derivedChoice X

/-- Forget only the duplicated full-subcategory wrapper, preserving the
actual object and morphism in the native derived category. -/
def boundedAmbientToFull (X : TopCat.{0}) :
    (boundedAbove X).FullSubcategory ⥤
      (DerivedCategory.TStructure.t (C := RealSheaf X)).bounded.FullSubcategory where
  obj A := ⟨A.obj.obj, A.obj.property, by
    obtain ⟨b, hb⟩ := A.property
    exact ⟨b, (DerivedCategory.Plus.isLE_ι_obj_iff A.obj b).mpr hb⟩⟩
  map f := ObjectProperty.homMk f.hom.hom

/-- This functor is literally the fixed ambient inclusion in the full category. -/
def boundedAmbientToFullUnderlying (X : TopCat.{0}) :
    boundedAmbientToFull X ⋙ DerivedCategory.TStructure.t.bounded.ι ≅
      (boundedAbove X).ι ⋙ DerivedCategory.Plus.ι := Iso.refl _

def boundedAmbientToFullFullyFaithful (X : TopCat.{0}) :
    (boundedAmbientToFull X).FullyFaithful where
  preimage f := ObjectProperty.homMk (ObjectProperty.homMk f.hom)
  map_preimage _ := rfl
  preimage_map _ := rfl

/-- Every bounded actual derived object has its canonical bounded-below wrapper. -/
theorem boundedAmbientToFull_essSurj (X : TopCat.{0}) :
    (boundedAmbientToFull X).EssSurj where
  mem_essImage A := by
    let B : Ambient X := ⟨A.obj, A.property.1⟩
    have hB : boundedAbove X B := by
      obtain ⟨b, hb⟩ := A.property.2
      exact ⟨b, (DerivedCategory.Plus.isLE_ι_obj_iff B b).mp hb⟩
    exact ⟨⟨B, hB⟩, ⟨Iso.refl _⟩⟩

/-- The equivalence retains the specified literal ambient inclusion. -/
def boundedAmbientEquivalence (X : TopCat.{0}) :
    (boundedAbove X).FullSubcategory ≌
      (DerivedCategory.TStructure.t (C := RealSheaf X)).bounded.FullSubcategory := by
  let h := boundedAmbientToFullFullyFaithful X
  letI := h.full
  letI := h.faithful
  letI := boundedAmbientToFull_essSurj X
  letI : (boundedAmbientToFull X).IsEquivalence := {}
  exact (boundedAmbientToFull X).asEquivalence

end
end Submission.Obl.hs304_local_verdier_theory_exists
