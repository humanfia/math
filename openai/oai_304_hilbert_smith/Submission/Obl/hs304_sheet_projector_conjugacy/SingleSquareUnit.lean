import Submission.Obl.hs304_sheet_projector_conjugacy.SingleFunctorUnit

set_option autoImplicit false
set_option backward.defeqAttrib.useBackward true
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace Submission.Obl.hs304_sheet_projector_conjugacy

open CategoryTheory CategoryTheory.Limits
open Submission.Lib.HS304DerivedSheaves
open scoped Submission.Lib.HS304DerivedSheaves

noncomputable section

variable {C D E H : Type*} [Category* C] [Category* D] [Category* E] [Category* H]
  [Abelian C] [Abelian D] [Abelian E] [Abelian H]
  [HasDerivedCategory C] [HasDerivedCategory D] [HasDerivedCategory E] [HasDerivedCategory H]
  [EnoughInjectives C] [EnoughInjectives D] [EnoughInjectives E]

/-- A square with exact vertical functors has its canonical derived square
normalized by the very same degree-zero units and exact comparisons. -/
theorem singleDerivedUnit_square (F : C ⥤ D) (G : D ⥤ H) (J : C ⥤ E) (K : E ⥤ H)
    [F.Additive] [G.Additive] [J.Additive] [K.Additive]
    [F.PreservesInjectiveObjects] [J.PreservesInjectiveObjects]
    [G.PreservesHomology] [J.PreservesHomology]
    (e : F ⋙ G ≅ J ⋙ K) (A : C) :
    G.rightDerivedFunctorPlus.map (singleDerivedUnit F A) ≫
        ((derivedCompositionIso F G).symm ≪≫ derivedPlusNatIso e ≪≫
          derivedCompositionIso J K).hom.app
            ((DerivedCategory.Plus.singleFunctor C 0).obj A) ≫
        K.rightDerivedFunctorPlus.map (exactDerivedSingleIso J 0 A).hom =
      (exactDerivedSingleIso G 0 (F.obj A)).hom ≫
        (DerivedCategory.Plus.singleFunctor H 0).map (e.hom.app A) ≫
        singleDerivedUnit K (J.obj A) := by
  let X := (DerivedCategory.Plus.singleFunctor C 0).obj A
  let c := (derivedCompositionIso F G).app X
  let d := (derivedCompositionIso J K).app X
  let a := (derivedPlusNatIso e).hom.app X
  let t := (DerivedCategory.Plus.singleFunctor H 0).map (e.hom.app A)
  let s := (exactDerivedSingleIso J 0 A).hom
  have hF : singleDerivedUnit (F ⋙ G) A ≫ c.hom =
      singleDerivedUnit G (F.obj A) ≫ G.rightDerivedFunctorPlus.map (singleDerivedUnit F A) :=
    singleDerivedUnit_comp F G A
  have hJ : singleDerivedUnit (J ⋙ K) A ≫ d.hom =
      singleDerivedUnit K (J.obj A) ≫ K.rightDerivedFunctorPlus.map (singleDerivedUnit J A) :=
    singleDerivedUnit_comp J K A
  have he : singleDerivedUnit (F ⋙ G) A ≫ a = t ≫ singleDerivedUnit (J ⋙ K) A :=
    singleDerivedUnit_natTrans e.hom A
  letI := singleDerivedUnit_isIso G (F.obj A)
  apply (cancel_epi (singleDerivedUnit G (F.obj A))).mp
  change singleDerivedUnit G (F.obj A) ≫
      (G.rightDerivedFunctorPlus.map (singleDerivedUnit F A) ≫
        (c.inv ≫ a ≫ d.hom) ≫ K.rightDerivedFunctorPlus.map s) =
    singleDerivedUnit G (F.obj A) ≫
      ((exactDerivedSingleIso G 0 (F.obj A)).hom ≫ t ≫ singleDerivedUnit K (J.obj A))
  calc
    _ = (singleDerivedUnit (F ⋙ G) A ≫ a) ≫ d.hom ≫ K.rightDerivedFunctorPlus.map s := by
      rw [← Category.assoc, ← hF]
      simp only [Category.assoc, Iso.hom_inv_id_assoc]
    _ = t ≫ (singleDerivedUnit (J ⋙ K) A ≫ d.hom) ≫ K.rightDerivedFunctorPlus.map s := by
      rw [he]; simp only [Category.assoc]
    _ = t ≫ singleDerivedUnit K (J.obj A) ≫
        (K.rightDerivedFunctorPlus.map (singleDerivedUnit J A) ≫ K.rightDerivedFunctorPlus.map s) := by
      rw [hJ]; simp only [Category.assoc]
    _ = t ≫ singleDerivedUnit K (J.obj A) := by
      rw [← K.rightDerivedFunctorPlus.map_comp, singleDerivedUnit_exact_single,
        K.rightDerivedFunctorPlus.map_id, Category.comp_id]
    _ = _ := by
      rw [← Category.assoc, singleDerivedUnit_exact_single, Category.id_comp]

end
end Submission.Obl.hs304_sheet_projector_conjugacy
