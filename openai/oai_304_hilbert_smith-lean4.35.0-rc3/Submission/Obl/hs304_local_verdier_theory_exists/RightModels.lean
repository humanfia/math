-- Adapted from this LOT tree, o168, session x0621, commit
-- cef5ba4df072df00552ac81808d60af5e09d0ce8,
-- Submission/Lib/HS304ExactDualityRestriction/RightModels.lean.
-- Adapted from: here:o168
import Submission.Obl.hs304_local_verdier_theory_exists.BidualDescent
import Mathlib.CategoryTheory.Localization.Adjunction
import Mathlib.CategoryTheory.HomCongr
import Mathlib.CategoryTheory.ObjectProperty.FullSubcategory

set_option autoImplicit false
set_option backward.defeqAttrib.useBackward true
set_option backward.isDefEq.respectTransparency false

namespace Submission.Obl.hs304_local_verdier_theory_exists
open CategoryTheory
open Submission.Lib.HS304CategoricalForms
noncomputable section
variable {C B : Type*} [Category* C] [Category* B]
    (F : C ⥤ B) (R : B ⥤ C) (e : R ⋙ F ≅ 𝟭 B)
    (h : ∀ (X : C) (Y : B), Function.Bijective
      (F.map : (X ⟶ R.obj Y) → (F.obj X ⟶ F.obj (R.obj Y))))

/-- Maps into chosen right models are precisely maps to the represented target. -/
def rightModelHomEquiv (X : C) (Y : B) : (F.obj X ⟶ Y) ≃ (X ⟶ R.obj Y) :=
  ((Equiv.ofBijective _ (h X Y)).trans (Iso.homCongr (Iso.refl _) (e.app Y))).symm

@[simp]
theorem rightModelHomEquiv_symm_apply (X : C) (Y : B) (f : X ⟶ R.obj Y) :
    (rightModelHomEquiv F R e h X Y).symm f = F.map f ≫ e.hom.app Y := by
  dsimp [rightModelHomEquiv]
  simp

/-- Target detection by the models gives the actual reflection adjunction. -/
def rightModelAdjunction : F ⊣ R :=
  Adjunction.mkOfHomEquiv {
    homEquiv := rightModelHomEquiv F R e h
    homEquiv_naturality_left_symm := by
      intro X' X Y f g
      simp [F.map_comp, Category.assoc]
    homEquiv_naturality_right := by
      intro X Y Y' f g
      apply (rightModelHomEquiv F R e h X Y').symm.injective
      rw [Equiv.symm_apply_apply, rightModelHomEquiv_symm_apply, F.map_comp,
        Category.assoc]
      have he := e.hom.naturality g
      dsimp at he
      rw [he]
      rw [← Category.assoc, ← rightModelHomEquiv_symm_apply F R e h X Y,
        Equiv.symm_apply_apply] }

/-- Its counit is the specified model comparison, rather than a new choice. -/
theorem rightModelAdjunction_counit : (rightModelAdjunction F R e h).counit = e.hom := by
  ext Y
  simp [rightModelAdjunction, Adjunction.mkOfHomEquiv, Adjunction.mk',
    rightModelHomEquiv]

include R e h in
/-- A model functor detecting all maps into its values exhibits a localization. -/
theorem isLocalization_of_rightModels :
    F.IsLocalization ((MorphismProperty.isomorphisms B).inverseImage F) := by
  let adj := rightModelAdjunction F R e h
  have : IsIso adj.counit := by
    change IsIso (rightModelAdjunction F R e h).counit
    rw [rightModelAdjunction_counit]
    infer_instance
  have hf := adj.fullyFaithfulROfIsIsoCounit
  have := hf.full
  have := hf.faithful
  exact adj.isLocalization
section Subcategory
variable (P : ObjectProperty C)
    (hP : ∀ (X : C) (Y : P.FullSubcategory), Function.Bijective
      (F.map : (X ⟶ Y.obj) → (F.obj X ⟶ F.obj Y.obj)))

/-- Detection of maps into all model objects makes their image fully faithful. -/
def rightModelsFullyFaithful : (P.ι ⋙ F).FullyFaithful where
  preimage {X Y} f := ObjectProperty.homMk ((Equiv.ofBijective _ (hP X.obj Y)).symm f)
  map_preimage {X Y} f := (Equiv.ofBijective _ (hP X.obj Y)).apply_symm_apply f
  preimage_map {X Y} f := by
    apply ObjectProperty.hom_ext
    exact (Equiv.ofBijective _ (hP X.obj Y)).symm_apply_apply f.hom

variable [(P.ι ⋙ F).EssSurj]

/-- Essentially surjective right models identify the target with their full category. -/
def rightModelsEquivalence : P.FullSubcategory ≌ B := by
  have := (rightModelsFullyFaithful F P hP).full
  have := (rightModelsFullyFaithful F P hP).faithful
  letI : (P.ι ⋙ F).IsEquivalence := {}
  exact (P.ι ⋙ F).asEquivalence

/-- Choose right models functorially through the resulting equivalence. -/
def rightModels : B ⥤ C := (rightModelsEquivalence F P hP).inverse ⋙ P.ι

/-- The values of the right model functor represent the actual target objects. -/
def rightModelsComparison : rightModels F P hP ⋙ F ≅ 𝟭 B :=
  Functor.associator _ _ _ ≪≫ (rightModelsEquivalence F P hP).counitIso

include P hP in
/-- A full class of right models detecting every map into it exhibits the target
as the localization of the original category at the maps it inverts. -/
theorem isLocalization_of_subcategory_rightModels :
    F.IsLocalization ((MorphismProperty.isomorphisms B).inverseImage F) :=
  isLocalization_of_rightModels F (rightModels F P hP) (rightModelsComparison F P hP)
    (fun X Y => hP X ((rightModelsEquivalence F P hP).inverse.obj Y))
end Subcategory

/-- The right-model criterion supplies precisely the localization needed to
descend the source's coherent evaluation across its given dual comparison. -/
def rightModelBiduality (D : Biduality C) (E : Bᵒᵖ ⥤ B)
    (c : D.functor ⋙ F ≅ F.op ⋙ E) : Biduality B := by
  have := isLocalization_of_rightModels F R e h
  exact localizedBidualityOfComparison D F E c
    ((MorphismProperty.isomorphisms B).inverseImage F)

end
end Submission.Obl.hs304_local_verdier_theory_exists
