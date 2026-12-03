-- Integrated from this obligation's session x0834, branch cc4c851.
import Submission.Obl.hs304_test_witt_localization.NativeStableNeutral
import Submission.Lib.HS304WittKernel
import Submission.Lib.HS304SemialgebraicWitt.NativeWitt
import Submission.Obl.hs304_shift_dense_double_relation_reflection.PreimageClass

set_option autoImplicit false
set_option backward.defeqAttrib.useBackward true
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace Submission.Obl.hs304_test_witt_localization.KernelAssembly

open CategoryTheory CategoryTheory.Limits
open Submission.Lib.HS304SheafWitt
open Submission.Lib.HS304SemialgebraicWitt
open Submission.Obl.hs304_shift_dense_double_relation_reflection

noncomputable section

universe v₁ u₁ v₂ u₂

section Algebra

variable {C : Type u₁} [Category.{v₁} C] [Preadditive C] [HasShift C ℤ]
  [HasZeroObject C] [∀ n : ℤ, (shiftFunctor C n).Additive] [Pretriangulated C]
  [HasBinaryBiproducts C]
  {B : Type u₂} [Category.{v₂} B] [Preadditive B] [HasShift B ℤ]
  [HasZeroObject B] [∀ n : ℤ, (shiftFunctor B n).Additive] [Pretriangulated B]
  [HasBinaryBiproducts B] {D : Duality C} {E : Duality B}

/-- Stable neutrality, neutral lifting, and neutral-image reduction give a
single actual killed representative of a class with zero image. -/
theorem killedRepresentative_of_zero_image (F : ExactDualityFunctor D E) (hE : E.IsExact)
    (hLift : ∀ N : E.Form, N.IsNeutral → ∃ M : D.Form, M.IsNeutral ∧
      Nonempty ((F.toDualityFunctor.mapForm M).Isometry N))
    (hReduce : ∀ A : D.Form, (F.toDualityFunctor.mapForm A).IsNeutral →
      ∃ K : D.Form, IsZero (F.functor.obj K.obj) ∧ wittClass D K = wittClass D A)
    (A : D.Form) (hA : wittClass E (F.toDualityFunctor.mapForm A) = 0) :
    ∃ K : D.Form, IsZero (F.functor.obj K.obj) ∧ wittClass D K = wittClass D A := by
  obtain ⟨N, P, hN, hP, hOrth⟩ :=
    native_witt_zero_stably_neutral E hE (F.toDualityFunctor.mapForm A) hA
  obtain ⟨M, hM, ⟨eM⟩⟩ := hLift N hN
  let S := Form.orthSum A M
  have hsum : A.IsOrthogonalSum M S := Form.isOrthogonalSum_orthSum A M
  obtain ⟨f, hf⟩ := nativeMapOrthogonal F.toDualityFunctor F.additive hsum
  obtain ⟨g, hg⟩ := hOrth
  let e₁ : (F.toDualityFunctor.mapForm S).Isometry
      (Form.orthSum (F.toDualityFunctor.mapForm A) (F.toDualityFunctor.mapForm M)) :=
    Form.isometryOfIsOrthogonalSum f hf
  let e₂ := Form.Isometry.sum (Form.Isometry.refl (F.toDualityFunctor.mapForm A)) eM
  let e₃ : P.Isometry (Form.orthSum (F.toDualityFunctor.mapForm A) N) :=
    Form.isometryOfIsOrthogonalSum g hg
  have hS : (F.toDualityFunctor.mapForm S).IsNeutral :=
    Form.isNeutral_of_isometry
      (Form.Isometry.symm (Form.Isometry.trans e₁ (Form.Isometry.trans e₂ (Form.Isometry.symm e₃)))) hP
  obtain ⟨K, hK, hc⟩ := hReduce S hS
  refine ⟨K, hK, hc.trans ?_⟩
  change wittClass D (Form.orthSum A M) = wittClass D A
  rw [wittClass_orthSum, wittClass_eq_zero_of_isNeutral hM, add_zero]

/-- The actual native group presentation needs no further kernel argument
once the two geometric form operations have been established. -/
theorem kernel_le_of_neutral_lift_and_reduction (F : ExactDualityFunctor D E)
    (hE : E.IsExact) (q : WittGroup D →+ WittGroup E)
    (hq : ∀ A : D.Form, q (wittClass D A) = wittClass E (F.toDualityFunctor.mapForm A))
    (hLift : ∀ N : E.Form, N.IsNeutral → ∃ M : D.Form, M.IsNeutral ∧
      Nonempty ((F.toDualityFunctor.mapForm M).Isometry N))
    (hReduce : ∀ A : D.Form, (F.toDualityFunctor.mapForm A).IsNeutral →
      ∃ K : D.Form, IsZero (F.functor.obj K.obj) ∧ wittClass D K = wittClass D A) :
    q.ker ≤ AddSubgroup.closure {x : WittGroup D | ∃ A : D.Form,
      IsZero (F.functor.obj A.obj) ∧ wittClass D A = x} := by
  letI := F.additive
  apply (Submission.Lib.HS304WittKernel.kernel_le_killedFormClasses_iff D F.functor q).mpr
  intro A hA
  apply killedRepresentative_of_zero_image F hE hLift hReduce A
  rw [← hq]
  exact hA

/-- Any form on an object killed by the functor has zero image class. -/
theorem killed_class_maps_zero (F : DualityFunctor D E)
    (q : WittGroup D →+ WittGroup E)
    (hq : ∀ A : D.Form, q (wittClass D A) = wittClass E (F.mapForm A))
    (A : D.Form) (hA : IsZero (F.functor.obj A.obj)) : q (wittClass D A) = 0 := by
  rw [hq]
  let e : (F.mapForm A).Isometry (Submission.Lib.HS304WittKernel.zeroForm E) :=
    { iso := hA.iso (isZero_zero B)
      preserves := hA.eq_of_src _ _ }
  exact (wittClass_eq_of_isometry e).trans (Submission.Lib.HS304WittKernel.zeroForm_class E)

end Algebra

end
end Submission.Obl.hs304_test_witt_localization.KernelAssembly
