-- Copied for o258 from this LOT tree, obligation o252 (hs304_reduced_stage_chain),
-- branch x1223 (sessions x1223/x1298 and, for the files it merged, x1218), file
-- Submission/Obl/hs304_reduced_stage_chain/SumSplitting.lean; only the namespace is renamed.
import Submission.Lib.HS304PointWitt.SummandForms
import Submission.Lib.HS304WittKernel
import Submission.Obl.hs304_shift_dense_double_relation_reflection.Functor

set_option autoImplicit false
set_option backward.defeqAttrib.useBackward true
set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSectionVars false

/-!
# Witt classes of a category split into two orthogonal subcategories

If every object of `C` is a biproduct of an object from `C_U` and one from `C_V`
(both included fully faithfully and exactly), and there are no morphisms from the
first kind to duals of the second, then every Witt class of `C` is a sum of classes
coming from `C_U` and from `C_V` (lib `forms_of_orthogonal_biprod`).
-/

namespace Submission.Obl.hs304_hemisphere_two_region_base

open CategoryTheory CategoryTheory.Limits
open Submission.Lib.HS304SheafWitt Submission.Lib.HS304SemialgebraicWitt
open Submission.Obl.hs304_shift_dense_double_relation_reflection

noncomputable section

section Biprod

variable {C A : Type*} [Category* C] [Category* A] [Preadditive C] [Preadditive A]
  [HasBinaryBiproducts C] [HasBinaryBiproducts A]
  (F : C ⥤ A) [F.Full] [F.Faithful] [F.Additive]

/-- A biproduct decomposition after a full faithful additive functor reflects. -/
def isoBiprodOfDesc {X XU XV : C} (iU : F.obj XU ⟶ F.obj X) (iV : F.obj XV ⟶ F.obj X)
    (hiso : IsIso (biprod.desc iU iV)) : X ≅ XU ⊞ XV where
  hom := biprod.lift (F.preimage (inv (biprod.desc iU iV) ≫ biprod.fst))
    (F.preimage (inv (biprod.desc iU iV) ≫ biprod.snd))
  inv := biprod.desc (F.preimage iU) (F.preimage iV)
  hom_inv_id := by
    apply F.map_injective
    rw [biprod.lift_desc, F.map_add, F.map_comp, F.map_comp, F.map_preimage, F.map_preimage,
      F.map_preimage, F.map_preimage, F.map_id, Category.assoc, Category.assoc,
      ← Preadditive.comp_add]
    have h : biprod.desc iU iV = biprod.fst ≫ iU + biprod.snd ≫ iV := by
      apply biprod.hom_ext' <;> simp
    rw [← h, IsIso.inv_hom_id]
  inv_hom_id := by
    have hU : iU ≫ inv (biprod.desc iU iV) = biprod.inl := by
      rw [IsIso.comp_inv_eq, biprod.inl_desc]
    have hV : iV ≫ inv (biprod.desc iU iV) = biprod.inr := by
      rw [IsIso.comp_inv_eq, biprod.inr_desc]
    apply biprod.hom_ext'
    · rw [biprod.inl_desc_assoc, Category.comp_id]
      apply biprod.hom_ext
      · rw [Category.assoc, biprod.lift_fst, biprod.inl_fst]
        apply F.map_injective
        rw [F.map_comp, F.map_preimage, F.map_preimage, F.map_id, ← Category.assoc, hU,
          biprod.inl_fst]
      · rw [Category.assoc, biprod.lift_snd, biprod.inl_snd]
        apply F.map_injective
        rw [F.map_comp, F.map_preimage, F.map_preimage, F.map_zero, ← Category.assoc, hU,
          biprod.inl_snd]
    · rw [biprod.inr_desc_assoc, Category.comp_id]
      apply biprod.hom_ext
      · rw [Category.assoc, biprod.lift_fst, biprod.inr_fst]
        apply F.map_injective
        rw [F.map_comp, F.map_preimage, F.map_preimage, F.map_zero, ← Category.assoc, hV,
          biprod.inr_fst]
      · rw [Category.assoc, biprod.lift_snd, biprod.inr_snd]
        apply F.map_injective
        rw [F.map_comp, F.map_preimage, F.map_preimage, F.map_id, ← Category.assoc, hV,
          biprod.inr_snd]

end Biprod

section Witt

variable {C CU CV : Type*} [Category* C] [Category* CU] [Category* CV]
  [Preadditive C] [Preadditive CU] [Preadditive CV]
  [HasShift C ℤ] [HasShift CU ℤ] [HasShift CV ℤ]
  [HasZeroObject C] [HasZeroObject CU] [HasZeroObject CV]
  [∀ n : ℤ, (shiftFunctor C n).Additive] [∀ n : ℤ, (shiftFunctor CU n).Additive]
  [∀ n : ℤ, (shiftFunctor CV n).Additive]
  [Pretriangulated C] [Pretriangulated CU] [Pretriangulated CV]
  [HasBinaryBiproducts C] [HasBinaryBiproducts CU] [HasBinaryBiproducts CV]
  {D : Duality C} {DU : Duality CU} {DV : Duality CV}
  (ιU : ExactDualityFunctor DU D) (ιV : ExactDualityFunctor DV D)
  [ιU.functor.Full] [ιU.functor.Faithful] [ιV.functor.Full] [ιV.functor.Faithful]

/-- Every Witt class of an orthogonally split category is a sum from the two parts. -/
theorem wittClass_sum_surjective
    (split : ∀ X : C, ∃ (XU : CU) (XV : CV),
      Nonempty (X ≅ ιU.functor.obj XU ⊞ ιV.functor.obj XV))
    (cross : ∀ (XU : CU) (XV : CV) (f : ιU.functor.obj XU ⟶ D.obj (ιV.functor.obj XV)), f = 0)
    (x : WittGroup D) :
    ∃ (u : WittGroup DU) (v : WittGroup DV),
      x = nativeMapWittGroup ιU u + nativeMapWittGroup ιV v := by
  obtain ⟨A, rfl⟩ := Submission.Lib.HS304WittKernel.wittClass_surjective D x
  obtain ⟨XU, XV, ⟨e⟩⟩ := split A.obj
  obtain ⟨B, E, eL, eM, h⟩ :=
    Submission.Lib.HS304PointWitt.forms_of_orthogonal_biprod D A e (cross XU XV _)
  let B' := liftForm ιU.toDualityFunctor B XU eL.symm
  let E' := liftForm ιV.toDualityFunctor E XV eM.symm
  refine ⟨wittClass DU B', wittClass DV E', ?_⟩
  rw [nativeMapWittGroup_class, nativeMapWittGroup_class, nativeWittClass_orthogonal D h,
    nativeWittClass_isometry D (liftFormIsometry ιU.toDualityFunctor B XU eL.symm),
    nativeWittClass_isometry D (liftFormIsometry ιV.toDualityFunctor E XV eM.symm)]

end Witt

end
end Submission.Obl.hs304_hemisphere_two_region_base
