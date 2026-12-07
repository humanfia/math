-- Adapted from: here:o166
-- Source: o166/x0614, commit cd7bb46, and o166/x0899, commit b46e376, ProjectorTransport.lean.
import Submission.Lib.HS304CharacterGeometry
import Submission.Lib.HS304WittBridge

set_option autoImplicit false
set_option backward.defeqAttrib.useBackward true

/-!
# Transport of native projector classes

An exact duality-preserving functor `Φ`, followed by an isometry `Φ A ≅ A'` which carries the
image of one projector family to another, carries the native projector class of the first
family to that of the second.
-/

namespace Submission.Lib.HS304CharacterRefinement

open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated Opposite
open Submission.Lib.HS304SheafWitt Submission.Lib.HS304CharacterGeometry
open Submission.Lib.HS304WittBridge.Witt.SharedBridge

noncomputable section

variable {C : Type*} [Category* C] [Preadditive C] [HasShift C ℤ] [HasZeroObject C]
  [∀ n : ℤ, (shiftFunctor C n).Additive] [Pretriangulated C]
  {B : Type*} [Category* B] [Preadditive B] [HasShift B ℤ] [HasZeroObject B]
  [∀ n : ℤ, (shiftFunctor B n).Additive] [Pretriangulated B]
  {D : Duality C} {D' : Duality B}

omit [HasShift C ℤ] [HasZeroObject C] [∀ n : ℤ, (shiftFunctor C n).Additive] [Pretriangulated C]
  [HasShift B ℤ] [HasZeroObject B] [∀ n : ℤ, (shiftFunctor B n).Additive]
  [Pretriangulated B] in
/-- An additive functor and an isomorphism intertwining two endomorphisms intertwine their
reflections. -/
theorem reflection_intertwine (Φ : C ⥤ B) [Φ.Additive] {X : C} {Y : B} (ι : Φ.obj X ⟶ Y)
    (e : X ⟶ X) (e' : Y ⟶ Y) (h : ι ≫ e' = Φ.map e ≫ ι) :
    ι ≫ (e' + e' - 𝟙 Y) = Φ.map (e + e - 𝟙 X) ≫ ι := by
  simp only [Preadditive.comp_sub, Preadditive.comp_add, Preadditive.sub_comp,
    Preadditive.add_comp, Functor.map_sub, Functor.map_add, CategoryTheory.Functor.map_id,
    Category.comp_id, Category.id_comp, h]

omit [HasShift C ℤ] [HasZeroObject C] [∀ n : ℤ, (shiftFunctor C n).Additive] [Pretriangulated C]
  [HasShift B ℤ] [HasZeroObject B] [∀ n : ℤ, (shiftFunctor B n).Additive]
  [Pretriangulated B] in
theorem reflection_pairing_aux (Φ : C ⥤ B) [Φ.Additive] {X X' : C} {Y Z W : B}
    (ι : Φ.obj X ⟶ Y) (e : X ⟶ X) (e' : Y ⟶ Y) (h : ι ≫ e' = Φ.map e ≫ ι)
    (p : Y ⟶ Z) (d : Z ⟶ W) (a : X ⟶ X') (c : Φ.obj X' ⟶ W) (hι : ι ≫ p ≫ d = Φ.map a ≫ c) :
    ι ≫ ((e' + e' - 𝟙 Y) ≫ p) ≫ d = Φ.map ((e + e - 𝟙 X) ≫ a) ≫ c := by
  rw [← Category.assoc, ← Category.assoc, reflection_intertwine Φ ι e e' h, Functor.map_comp,
    Category.assoc, Category.assoc, hι, Category.assoc]

/-- An isometry `Φ A ≅ A'` carrying the image of `e` to `e'` is an isometry of the
corresponding native projector forms. -/
def projectorFormIsometry (Φ : ExactDualityFunctor D D') (A : D.Form) (A' : D'.Form)
    (ι : (Φ.toDualityFunctor.mapForm A).Isometry A')
    (e : A.obj ⟶ A.obj) (he : e ≫ e = e)
    (hs : letI : (elementaryDuality D).functor.Additive := D.additive
      (elementaryForm D A).SelfAdjoint e)
    (e' : A'.obj ⟶ A'.obj) (he' : e' ≫ e' = e')
    (hs' : letI : (elementaryDuality D').functor.Additive := D'.additive
      (elementaryForm D' A').SelfAdjoint e')
    (h : ι.iso.hom ≫ e' = Φ.functor.map e ≫ ι.iso.hom) :
    letI : (elementaryDuality D).functor.Additive := D.additive
    letI : (elementaryDuality D').functor.Additive := D'.additive
    (Φ.toDualityFunctor.mapForm (nativeForm D ((elementaryForm D A).projectorForm e he hs))).Isometry
      (nativeForm D' ((elementaryForm D' A').projectorForm e' he' hs')) := by
  letI : (elementaryDuality D).functor.Additive := D.additive
  letI : (elementaryDuality D').functor.Additive := D'.additive
  letI := Φ.additive
  refine ⟨ι.iso, ?_⟩
  have hι := ι.preserves
  change ι.iso.hom ≫ A'.pairing.hom ≫ D'.map ι.iso.hom =
    Φ.functor.map A.pairing.hom ≫ (Φ.toDualityFunctor.compare A.obj).hom at hι
  change ι.iso.hom ≫ ((e' + e' - 𝟙 A'.obj) ≫ A'.pairing.hom) ≫ D'.map ι.iso.hom =
    Φ.functor.map ((e + e - 𝟙 A.obj) ≫ A.pairing.hom) ≫ (Φ.toDualityFunctor.compare A.obj).hom
  exact reflection_pairing_aux Φ.functor ι.iso.hom e e' h A'.pairing.hom (D'.map ι.iso.hom)
    A.pairing.hom (Φ.toDualityFunctor.compare A.obj).hom hι

variable [HasBinaryBiproducts C] [HasBinaryBiproducts B]

/-- A projector-intertwining isometry identifies the actual two-form integral
projector classes under the specified exact functor. -/
theorem nativeProjectorClass_transport (hD : D.IsExact) (hD' : D'.IsExact)
    (Φ : ExactDualityFunctor D D') (A : D.Form) (A' : D'.Form)
    (ι : (Φ.toDualityFunctor.mapForm A).Isometry A') {Γ : Type*}
    (P : Submission.Lib.HS304CategoricalForms.SpectralProjectors (elementaryForm D A) Γ)
    (P' : Submission.Lib.HS304CategoricalForms.SpectralProjectors (elementaryForm D' A') Γ)
    (E : Set Γ)
    (h : ι.iso.hom ≫ P'.projector E = Φ.functor.map (P.projector E) ≫ ι.iso.hom) :
    mapSharedWittGroup hD hD' Φ (nativeProjectorClass D A P E) =
      nativeProjectorClass D' A' P' E := by
  letI : (elementaryDuality D).functor.Additive := D.additive
  letI : (elementaryDuality D').functor.Additive := D'.additive
  change mapSharedWittGroup hD hD' Φ
      (wittClass D (nativeForm D ((elementaryForm D A).projectorForm
        (P.projector E) (P.idempotent E) (P.selfAdjoint E))) + wittClass D A) =
    wittClass D' (nativeForm D' ((elementaryForm D' A').projectorForm
      (P'.projector E) (P'.idempotent E) (P'.selfAdjoint E))) + wittClass D' A'
  rw [map_add, mapSharedWittGroup_wittClass, mapSharedWittGroup_wittClass]
  exact congrArg₂ (· + ·)
    (shared_class_isometry D' (projectorFormIsometry Φ A A' ι
      (P.projector E) (P.idempotent E) (P.selfAdjoint E)
      (P'.projector E) (P'.idempotent E) (P'.selfAdjoint E) h))
    (shared_class_isometry D' ι)

end

end Submission.Lib.HS304CharacterRefinement
