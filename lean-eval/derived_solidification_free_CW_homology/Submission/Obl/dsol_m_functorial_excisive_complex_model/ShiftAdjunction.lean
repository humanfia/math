import Submission.Obl.dsol_d1_free_profinite_corepresentable.Projective
import Mathlib.CategoryTheory.Triangulated.Adjunction

set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

noncomputable section

open CategoryTheory Functor

namespace Submission.Obl.dsol_m_functorial_excisive_complex_model

open scoped Submission.Obl.dsol_m_functorial_excisive_complex_model

/-- Shift compatibility of a natural transformation can be checked after precomposition. -/
lemma commShift_of_precomp
    {C D E : Type*} [Category* C] [Category* D] [Category* E]
    [HasShift C ℤ] [HasShift D ℤ] [HasShift E ℤ]
    (Q : C ⥤ D) [Q.CommShift ℤ]
    [((whiskeringLeft C D E).obj Q).Faithful]
    {F G : D ⥤ E} [F.CommShift ℤ] [G.CommShift ℤ]
    (τ : F ⟶ G) [NatTrans.CommShift (whiskerLeft Q τ) ℤ] :
    NatTrans.CommShift τ ℤ where
  shift_comm n := by
    apply ((whiskeringLeft C D E).obj Q).map_injective
    ext X
    have h := (whiskerLeft Q τ).shift_app_comm n X
    simp only [commShiftIso_comp_hom_app, whiskerLeft_app,
      Category.assoc] at h
    rw [← τ.naturality_assoc] at h
    exact (cancel_epi (F.map ((Q.commShiftIso n).hom.app X))).mp h

section Adjoint

variable {C D : Type*} [Category* C] [Category* D] [Preadditive C] [Preadditive D]
  {F : C ⥤ D} {G : D ⥤ C} [F.Additive] [G.Additive] (adj : F ⊣ G)

open Submission.Obl.dsol_d2_left_adjoint_is_left_derived
open Submission.Obl.dsol_d1_free_profinite_corepresentable

scoped instance : NatTrans.CommShift (mapComplexAdjunction adj (.up ℤ)).unit ℤ where
  shift_comm n := by
    ext K i
    delta mapComplexAdjunction
    simp [commShiftIso_comp_hom_app]

lemma whisker_homotopy_unit :
    whiskerLeft (HomotopyCategory.quotient C (.up ℤ))
        (homotopyAdjunction adj (.up ℤ)).unit =
      (rightUnitor _).hom ≫ (leftUnitor _).inv ≫
      whiskerRight (mapComplexAdjunction adj (.up ℤ)).unit _ ≫
      (Functor.associator _ _ _).hom ≫
      whiskerLeft (F.mapHomologicalComplex (.up ℤ))
        (G.mapHomotopyCategoryFactors (.up ℤ)).inv ≫
      (Functor.associator _ _ _).inv ≫
      whiskerRight (F.mapHomotopyCategoryFactors (.up ℤ)).inv _ ≫
      (Functor.associator _ _ _).hom := by
  ext K
  delta homotopyAdjunction Functor.mapHomotopyCategoryFactors
    CategoryTheory.Quotient.lift.isLift
  simp
  erw [CategoryTheory.Functor.map_id, Category.comp_id, Category.comp_id]
  rfl

scoped instance : (homotopyAdjunction adj (.up ℤ)).CommShift ℤ := by
  apply Adjunction.CommShift.mk'
  have : NatTrans.CommShift
      (whiskerLeft (HomotopyCategory.quotient C (.up ℤ))
        (homotopyAdjunction adj (.up ℤ)).unit) ℤ := by
    rw [whisker_homotopy_unit]
    infer_instance
  exact commShift_of_precomp (HomotopyCategory.quotient C (.up ℤ)) _

end Adjoint

end Submission.Obl.dsol_m_functorial_excisive_complex_model
