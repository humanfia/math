-- Adapted from: here:o028
import Mathlib.CategoryTheory.Triangulated.Opposite.OpOp
import Mathlib.CategoryTheory.Triangulated.Opposite.Functor

/-!
# Explicit comparisons of canonical opposite shift data

Some of these functors are definitionally equal while their chosen
CommShift structures must still be compared. The equations here compare
the actual structures, including reassociation and double opposites.
commShiftCompatible exposes both structures as explicit arguments.
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
namespace Submission.Lib.HS304SignatureAlgebra
open CategoryTheory CategoryTheory.Functor CategoryTheory.Limits Opposite
open CategoryTheory.Pretriangulated CategoryTheory.Pretriangulated.Opposite
variable {A B C : Type*} [Category* A] [Category* B] [Category* C]
  [HasShift A ℤ] [HasShift B ℤ] [HasShift C ℤ]

theorem commShiftData_ext {F : A ⥤ B} (s₁ s₂ : F.CommShift ℤ)
    (h : ∀ n, Functor.commShiftIso F (self := s₁) n = Functor.commShiftIso F (self := s₂) n) :
    s₁ = s₂ := by
  cases s₁
  cases s₂
  congr
  funext n
  exact h n

noncomputable abbrev oppositeCommShift (F : A ⥤ B) [F.CommShift ℤ] : F.op.CommShift ℤ :=
  CategoryTheory.Pretriangulated.Opposite.commShiftFunctorOpInt F

noncomputable abbrev compositionCommShift (F : A ⥤ B) (G : B ⥤ C)
    [F.CommShift ℤ] [G.CommShift ℤ] : (F ⋙ G).CommShift ℤ :=
  Functor.CommShift.comp (A := ℤ) F G

theorem opComp_shiftData (F : A ⥤ B) (G : B ⥤ C) [F.CommShift ℤ] [G.CommShift ℤ] :
    (letI := compositionCommShift F G
     oppositeCommShift (F ⋙ G)) =
    (letI := oppositeCommShift F
     letI := oppositeCommShift G
     compositionCommShift F.op G.op) := by
  apply commShiftData_ext
  intro n
  ext X
  erw [Functor.commShiftIso_comp_hom_app F.op G.op n X]
  simp [Functor.commShiftIso_comp_hom_app F.op G.op n X,
    Functor.op_commShiftIso_hom_app (F ⋙ G) X n (-n) (add_neg_cancel n),
    Functor.op_commShiftIso_hom_app F X n (-n) (add_neg_cancel n),
    Functor.op_commShiftIso_hom_app G (F.op.obj X) n (-n) (add_neg_cancel n),
    Functor.commShiftIso_comp_inv_app, Functor.map_comp, op_comp, Category.assoc]
  erw [Functor.op_commShiftIso_hom_app G (op (F.obj X.unop)) n (-n) (add_neg_cancel n)]
  simp only [unop_comp, Quiver.Hom.unop_op, Category.assoc]
  simp only [← G.map_comp_assoc, ← unop_comp, Iso.inv_hom_id, unop_id, G.map_id,
    Category.id_comp]
  simp only [Iso.unop_hom_inv_id_app_assoc]

noncomputable abbrev doubleOppositeCommShift (F : A ⥤ B) [F.CommShift ℤ] :
    F.op.op.CommShift ℤ := by
  letI := oppositeCommShift F
  exact oppositeCommShift F.op

theorem opOp_shiftData (F : A ⥤ B) [F.CommShift ℤ] :
    compositionCommShift F (opOp B) =
      (letI := doubleOppositeCommShift F
       compositionCommShift (opOp A) F.op.op) := by
  apply commShiftData_ext
  intro n
  ext X
  erw [Functor.commShiftIso_comp_hom_app F (opOp B) n X,
    Functor.commShiftIso_comp_hom_app (opOp A) F.op.op n X]
  simp [commShiftIso_opOp_hom_app _ n (-n) (add_neg_cancel n),
    Functor.op_commShiftIso_hom_app _ _ n (-n) (add_neg_cancel n),
    Functor.op_commShiftIso_inv_app _ _ (-n) n (neg_add_cancel n),
    Functor.map_comp, op_comp, Category.assoc]

theorem composition_shiftData_assoc {E : Type*} [Category* E] [HasShift E ℤ]
    (F : A ⥤ B) (G : B ⥤ C) (H : C ⥤ E)
    [F.CommShift ℤ] [G.CommShift ℤ] [H.CommShift ℤ] :
    (letI := compositionCommShift F G
     compositionCommShift (F ⋙ G) H) =
    (letI := compositionCommShift G H
     compositionCommShift F (G ⋙ H)) := by
  apply commShiftData_ext
  intro n
  ext X
  erw [Functor.commShiftIso_comp_hom_app (F ⋙ G) H n X,
    Functor.commShiftIso_comp_hom_app F (G ⋙ H) n X]
  simp [Functor.commShiftIso_comp_hom_app F G n X,
    Functor.commShiftIso_comp_hom_app G H n (F.obj X), Functor.map_comp, Category.assoc]

noncomputable abbrev rightOpShiftData (F : Aᵒᵖ ⥤ B) [F.CommShift ℤ] :
    F.rightOp.CommShift ℤ := by
  letI := oppositeCommShift F
  exact compositionCommShift (opOp A) F.op

theorem rightOpComp_shiftData (F : Aᵒᵖ ⥤ B) (G : B ⥤ C)
    [F.CommShift ℤ] [G.CommShift ℤ] :
    (letI := compositionCommShift F G
     rightOpShiftData (F ⋙ G)) =
    (letI := rightOpShiftData F
     letI := oppositeCommShift G
     compositionCommShift F.rightOp G.op) := by
  letI := oppositeCommShift F
  letI := oppositeCommShift G
  have h := congrArg
    (fun s => @Functor.CommShift.comp _ _ _ _ _ _ (opOp A) (F.op ⋙ G.op) ℤ
      _ _ _ _ inferInstance s) (opComp_shiftData F G)
  exact h.trans (composition_shiftData_assoc (opOp A) F.op G.op).symm

theorem rightOpCompOp_shiftData (F : A ⥤ B) (G : Bᵒᵖ ⥤ C)
    [F.CommShift ℤ] [G.CommShift ℤ] :
    (letI := oppositeCommShift F
     letI := compositionCommShift F.op G
     rightOpShiftData (F.op ⋙ G)) =
    (letI := rightOpShiftData G
     compositionCommShift F G.rightOp) := by
  letI := oppositeCommShift F
  letI := oppositeCommShift G
  have hp := congrArg
    (fun s => @Functor.CommShift.comp _ _ _ _ _ _ (F ⋙ opOp B) G.op ℤ
      _ _ _ _ s (oppositeCommShift G)) (opOp_shiftData F).symm
  exact (rightOpComp_shiftData F.op G).trans
    (hp.trans (composition_shiftData_assoc F (opOp B) G.op))

end Submission.Lib.HS304SignatureAlgebra

namespace Submission.Lib.HS304SignatureAlgebra
open CategoryTheory CategoryTheory.Functor Opposite
open CategoryTheory.Pretriangulated CategoryTheory.Pretriangulated.Opposite
variable {A B : Type*} [Category* A] [Category* B] [HasShift A ℤ] [HasShift B ℤ]

/-- Compatibility with two explicit shift structures. -/
def commShiftCompatible {F G : A ⥤ B} (sF : F.CommShift ℤ) (sG : G.CommShift ℤ)
    (α : F ⟶ G) : Prop := @NatTrans.CommShift _ _ _ _ _ _ α ℤ _ _ _ sF sG

theorem rightOpNatTrans_shiftData {F G : Aᵒᵖ ⥤ B} [F.CommShift ℤ] [G.CommShift ℤ]
    (α : F ⟶ G) [NatTrans.CommShift α ℤ] :
    commShiftCompatible (rightOpShiftData G) (rightOpShiftData F) (NatTrans.rightOp α) := by
  letI := rightOpShiftData F
  letI := rightOpShiftData G
  change NatTrans.CommShift (whiskerLeft (opOp A) (NatTrans.op α)) ℤ
  infer_instance

end Submission.Lib.HS304SignatureAlgebra
