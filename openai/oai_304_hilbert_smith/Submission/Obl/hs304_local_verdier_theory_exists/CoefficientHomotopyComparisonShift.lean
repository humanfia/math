import Submission.Obl.hs304_local_verdier_theory_exists.CoefficientDualComparisonShift
import Submission.Obl.hs304_local_verdier_theory_exists.NativeHomotopyShift

set_option autoImplicit false
set_option backward.defeqAttrib.useBackward true
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace Submission.Obl.hs304_local_verdier_theory_exists
open CategoryTheory CategoryTheory.Functor Opposite
open CategoryTheory.Pretriangulated CategoryTheory.Pretriangulated.Opposite
open Submission.Lib.HS304CategoricalForms
open scoped Submission.Obl.hs304_local_verdier_theory_exists.Contravariant
noncomputable section

section Opposite
variable {C B E : Type*} [Category* C] [Category* B] [Category* E]
    [HasShift C ℤ] [HasShift B ℤ] [HasShift E ℤ]
    (F : C ⥤ B) (G : B ⥤ E) [F.CommShift ℤ] [G.CommShift ℤ]

/-- The literal reassociation of opposite composite functors respects the
canonical negative shifts. -/
theorem opComp_commShift : NatTrans.CommShift (Functor.opComp F G).hom ℤ := by
  change commShiftCompatible (oppositeCommShift (F ⋙ G))
    (compositionCommShift F.op G.op) (𝟙 (F.op ⋙ G.op))
  rw [opComp_shiftData]
  letI := compositionCommShift F.op G.op
  change NatTrans.CommShift (𝟙 (F.op ⋙ G.op)) ℤ
  infer_instance

end Opposite

variable {C : Type*} [Category* C] [Preadditive C]
    (P : ObjectProperty C) (D : Biduality P.FullSubcategory) [D.functor.Additive]
    (F : Cᵒᵖ ⥤ C) [F.Additive]
    (e : D.functor ⋙ P.ι ≅ P.ι.op ⋙ F)

theorem coefficientHomotopyDualComparison_commShift :
    letI : (homotopyBiduality D).functor.CommShift ℤ := nativeHomotopyDualCommShift D
    NatTrans.CommShift (coefficientHomotopyDualComparison P D F e).hom ℤ := by
  letI : (cochainBiduality D).functor.CommShift ℤ := cochainDualCommShift D
  letI : (cochainDual D).CommShift ℤ := cochainDualCommShift D
  letI : (homotopyBiduality D).functor.CommShift ℤ := nativeHomotopyDualCommShift D
  letI : (bidualHomotopyFunctor D).CommShift ℤ := nativeHomotopyDualCommShift D
  letI := bidualHomotopyComparison_native_commShift D
  letI := nativeCochainHomotopyComparison_commShift F
  letI := coefficientComplexDualComparison_commShift P D F e
  letI := opComp_commShift (P.ι.mapHomologicalComplex (.up ℤ))
    (HomotopyCategory.quotient C (.up ℤ))
  letI := opComp_commShift (HomotopyCategory.quotient P.FullSubcategory (.up ℤ))
    (P.ι.mapHomotopyCategory (.up ℤ))
  letI : ((whiskeringLeft (CochainComplex P.FullSubcategory ℤ)ᵒᵖ
      (HomotopyCategory P.FullSubcategory (.up ℤ))ᵒᵖ
      (HomotopyCategory C (.up ℤ))).obj
        (HomotopyCategory.quotient P.FullSubcategory (.up ℤ)).op).Faithful := ⟨by
    intro G H α β h
    ext K
    obtain ⟨I, hI⟩ := HomotopyCategory.quotient_obj_surjective K.unop
    have hI' : op ((HomotopyCategory.quotient P.FullSubcategory (.up ℤ)).obj I) = K :=
      congrArg op hI
    rw [← hI']
    exact NatTrans.congr_app h (op I)⟩
  apply Submission.Obl.hs304_open_core_image_duality.shiftCompatible_of_precomp
    (HomotopyCategory.quotient P.FullSubcategory (.up ℤ)).op
  let l :=
    (Functor.associator (HomotopyCategory.quotient P.FullSubcategory (.up ℤ)).op
      (bidualHomotopyFunctor D) (P.ι.mapHomotopyCategory (.up ℤ))).symm ≪≫
    Functor.isoWhiskerRight (bidualHomotopyComparison D).symm
      (P.ι.mapHomotopyCategory (.up ℤ)) ≪≫
    Functor.associator (cochainDual D) (HomotopyCategory.quotient P.FullSubcategory (.up ℤ))
      (P.ι.mapHomotopyCategory (.up ℤ)) ≪≫
    Functor.isoWhiskerLeft (cochainDual D) (P.ι.mapHomotopyCategoryFactors (.up ℤ)) ≪≫
    (Functor.associator (cochainDual D) (P.ι.mapHomologicalComplex (.up ℤ))
      (HomotopyCategory.quotient C (.up ℤ))).symm
  let k := Functor.isoWhiskerRight (coefficientComplexDualComparison P D F e)
    (HomotopyCategory.quotient C (.up ℤ))
  let r :=
    Functor.associator (P.ι.mapHomologicalComplex (.up ℤ)).op
      (Contravariant.complexFunctor F) (HomotopyCategory.quotient C (.up ℤ)) ≪≫
    Functor.isoWhiskerLeft (P.ι.mapHomologicalComplex (.up ℤ)).op
      (nativeCochainHomotopyComparison F) ≪≫
    (Functor.associator (P.ι.mapHomologicalComplex (.up ℤ)).op
      (HomotopyCategory.quotient C (.up ℤ)).op
      (Contravariant.homotopyFunctorCov F).leftOp).symm ≪≫
    Functor.isoWhiskerRight
      ((Functor.opComp (P.ι.mapHomologicalComplex (.up ℤ))
        (HomotopyCategory.quotient C (.up ℤ))).symm ≪≫
       NatIso.op (P.ι.mapHomotopyCategoryFactors (.up ℤ)) ≪≫
       Functor.opComp (HomotopyCategory.quotient P.FullSubcategory (.up ℤ))
        (P.ι.mapHomotopyCategory (.up ℤ)))
      (Contravariant.homotopyFunctorCov F).leftOp ≪≫
    Functor.associator (HomotopyCategory.quotient P.FullSubcategory (.up ℤ)).op
      (P.ι.mapHomotopyCategory (.up ℤ)).op
      (Contravariant.homotopyFunctorCov F).leftOp
  letI hl : NatTrans.CommShift l.hom ℤ := by dsimp [l]; infer_instance
  letI hk : NatTrans.CommShift k.hom ℤ := by dsimp [k]; infer_instance
  letI hr : NatTrans.CommShift r.hom ℤ := by dsimp [r]; infer_instance
  have hcomp := NatTrans.CommShift.comp l.hom (k.hom ≫ r.hom) ℤ
  have hEq : whiskerLeft (HomotopyCategory.quotient P.FullSubcategory (.up ℤ)).op
      (coefficientHomotopyDualComparison P D F e).hom = (l ≪≫ k ≪≫ r).hom := by
    ext K
    simp [l, k, r, coefficientHomotopyDualComparison,
      bidualHomotopyComparison, nativeCochainHomotopyComparison,
      CategoryTheory.Functor.map_id, Functor.mapHomotopyCategoryFactors_hom_app]
    simp only [HomotopyCategory.quotient_obj_as]
    repeat' first
      | erw [CategoryTheory.Functor.map_id]
      | erw [Category.id_comp]
      | erw [Category.comp_id]
  rw [hEq]
  exact hcomp

end
end Submission.Obl.hs304_local_verdier_theory_exists
