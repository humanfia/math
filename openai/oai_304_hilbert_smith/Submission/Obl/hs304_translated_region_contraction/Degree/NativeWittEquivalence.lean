-- Adapted from this LOT tree, o242 (hs304_translated_pole_localization_data), branch x1196
-- at e6f20f1f, file NativeWittEquivalence.lean; only the namespace and module paths are changed.
-- Credits of that file, if any, follow.
import Submission.Obl.hs304_shift_dense_double_relation_reflection.PreimageClass
import Submission.Lib.HS304SemialgebraicWitt.NativeWitt

set_option autoImplicit false
set_option backward.defeqAttrib.useBackward true
set_option backward.isDefEq.respectTransparency false
set_option linter.style.haveILetI false

namespace Submission.Obl.hs304_translated_region_contraction

open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated
open Submission.Lib.HS304SheafWitt Submission.Lib.HS304SemialgebraicWitt
open Submission.Obl.hs304_shift_dense_double_relation_reflection

noncomputable section

universe v₁ v₂ u₁ u₂

variable {C : Type u₁} [Category.{v₁} C] [HasShift C ℤ] [Preadditive C]
    [∀ n : ℤ, (shiftFunctor C n).Additive] [HasZeroObject C] [Pretriangulated C]
    [HasBinaryBiproducts C]
    {B : Type u₂} [Category.{v₂} B] [HasShift B ℤ] [Preadditive B]
    [∀ n : ℤ, (shiftFunctor B n).Additive] [HasZeroObject B] [Pretriangulated B]
    [HasBinaryBiproducts B]
    {D : Duality C} {E : Duality B}
    (F : ExactDualityFunctor D E) [F.functor.IsEquivalence]

/-- The actual source class of a target form under an equivalence. -/
def equivalencePreimageClass (A : E.Form) : WittGroup D :=
  preimageClass F.toDualityFunctor A (Functor.EssSurj.mem_essImage (F := F.functor) A.obj)

/-- The inverse map is defined on the literal native form presentation;
lagrangian objects lift because the underlying functor is an equivalence. -/
def equivalenceInverseWittMap : WittGroup E →+ WittGroup D := by
  letI := F.additive
  apply liftWitt (equivalencePreimageClass F)
  · intro A B e
    exact preimageClass_isometry F.toDualityFunctor _ _ e
  · intro A B Z h
    obtain ⟨e, he⟩ := h
    exact (preimageClass_isometry F.toDualityFunctor _
      (Functor.EssSurj.mem_essImage (F := F.functor) (Form.orthSum A B).obj)
      (Form.isometryOfIsOrthogonalSum e he)).trans
        (preimageClass_orthSum F.toDualityFunctor _ _
          (Functor.EssSurj.mem_essImage (F := F.functor) (Form.orthSum A B).obj))
  · intro A B h
    obtain ⟨e, he⟩ := h
    have hi := preimageClass_isometry F.toDualityFunctor
      (Functor.EssSurj.mem_essImage (F := F.functor) B.obj)
      (Functor.EssSurj.mem_essImage (F := F.functor) (Form.neg A).obj)
      (Form.Isometry.symm (Form.isometryNegOfIsOpposite e he))
    change equivalencePreimageClass F A + equivalencePreimageClass F B = 0
    rw [show equivalencePreimageClass F B = -equivalencePreimageClass F A from
      hi.trans (preimageClass_neg F.toDualityFunctor _ _), add_neg_cancel]
  · intro A h
    obtain ⟨L⟩ := h
    exact preimageClass_lagrangian F _ L
      (Functor.EssSurj.mem_essImage (F := F.functor) L.obj)

theorem equivalenceInverseWittMap_class (A : E.Form) :
    equivalenceInverseWittMap F (wittClass E A) = equivalencePreimageClass F A :=
  liftWitt_wittClass _ _ _ _ _ A

theorem nativeMapWittGroup_bijective_of_equivalence :
    Function.Bijective (nativeMapWittGroup F) := by
  have hleft : (equivalenceInverseWittMap F).comp (nativeMapWittGroup F) =
      AddMonoidHom.id _ := by
    apply nativeWitt_hom_ext
    intro A
    rw [AddMonoidHom.comp_apply, nativeMapWittGroup_class,
      equivalenceInverseWittMap_class]
    exact preimageClass_mapForm F.toDualityFunctor A _
  have hright : (nativeMapWittGroup F).comp (equivalenceInverseWittMap F) =
      AddMonoidHom.id _ := by
    apply nativeWitt_hom_ext
    intro A
    rw [AddMonoidHom.comp_apply, equivalenceInverseWittMap_class]
    change nativeMapWittGroup F
      (wittClass D (preimageForm F.toDualityFunctor A _)) = wittClass E A
    rw [nativeMapWittGroup_class]
    exact nativeWittClass_isometry E (preimageFormIsometry F.toDualityFunctor A _)
  exact ⟨Function.HasLeftInverse.injective ⟨_, fun x => congrArg (fun f => f x) hleft⟩,
    Function.HasRightInverse.surjective ⟨_, fun x => congrArg (fun f => f x) hright⟩⟩

/-- An actual exact equivalence induces an integral equivalence of the
native Witt quotients with the original native class map. -/
def nativeWittEquivalence : WittGroup D ≃+ WittGroup E :=
  AddEquiv.ofBijective (nativeMapWittGroup F) (nativeMapWittGroup_bijective_of_equivalence F)

end

end Submission.Obl.hs304_translated_region_contraction
