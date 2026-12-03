import Submission.Obl.hs304_witt_localization_rows.LinearTransfer
import Submission.Obl.hs304_witt_localization_rows.KernelImage
import Submission.Lib.HS304PoleRowInputs
import Submission.Obl.hs304_localization_witt_kernel_forms.Localization
import Submission.Obl.hs304_open_support_witt_exactness.FormsBridge
import Submission.Obl.hs304_shift_dense_double_relation_reflection.PreimageClass

set_option autoImplicit false
set_option backward.defeqAttrib.useBackward true

namespace Submission.Obl.hs304_witt_localization_rows

open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated
open Submission.Lib.HS304SheafWitt Submission.Lib.HS304SemialgebraicWitt
open Submission.Lib.HS304WittKernel
open Submission.Obl.hs304_shift_dense_double_relation_reflection

noncomputable section

universe v₁ v₂ v₃ u₁ u₂ u₃

variable {J : Type u₁} [Category.{v₁} J] [Preadditive J] [HasShift J ℤ]
  [HasZeroObject J] [∀ n : ℤ, (shiftFunctor J n).Additive]
  [Pretriangulated J] [HasBinaryBiproducts J]
  {K : Type u₂} [Category.{v₂} K] [Preadditive K] [HasShift K ℤ]
  [HasZeroObject K] [∀ n : ℤ, (shiftFunctor K n).Additive]
  [Pretriangulated K] [HasBinaryBiproducts K]
  {Q : Type u₃} [Category.{v₃} Q] [Preadditive Q] [HasShift Q ℤ]
  [HasZeroObject Q] [∀ n : ℤ, (shiftFunctor Q n).Additive]
  [Pretriangulated Q] [HasBinaryBiproducts Q]
  {DJ : Duality J} {DK : Duality K} {DQ : Duality Q}

/-- The retract hypothesis in `LocalizationRows` gives the usual closure property. -/
theorem essImage_stableUnderRetracts (ι : J ⥤ K)
    (hι : ∀ (Y : K) (Z : J), Nonempty (Retract Y (ι.obj Z)) → ι.essImage Y) :
    ι.essImage.IsStableUnderRetracts where
  of_retract {X Y} r hY := hι X hY.witness ⟨r.trans hY.getIso.symm.retract⟩

/-- Exactness at the ambient Witt group for an exact localization with a
fully faithful retract-closed subcategory. -/
theorem source_exactness [IsTriangulated K] [Linear ℚ K]
    (hK : DK.IsExact) (ι : ExactDualityFunctor DJ DK) (π : ExactDualityFunctor DK DQ)
    [ι.functor.Full] [ι.functor.Faithful]
    (hι : ∀ (Y : K) (Z : J), Nonempty (Retract Y (ι.functor.obj Z)) → ι.functor.essImage Y)
    [π.functor.IsLocalization ι.functor.essImage.trW] :
    Function.Exact (nativeMapWittGroup ι) (nativeMapWittGroup π) := by
  letI := ι.additive
  letI := ι.commShift
  letI : ι.functor.IsTriangulated := ⟨ι.distinguished⟩
  letI := π.additive
  letI := π.commShift
  letI : π.functor.IsTriangulated := ⟨π.distinguished⟩
  letI := essImage_stableUnderRetracts ι.functor hι
  have hker := localization_kernel_eq π.functor ι.functor.essImage
  intro x
  constructor
  · intro hx
    have hk := Submission.Obl.hs304_localization_witt_kernel_forms.kernel_le_of_exact_localization
      hK π ι.functor.essImage (nativeMapWittGroup π) (nativeMapWittGroup_class π) hx
    have hr : AddSubgroup.closure {z : WittGroup DK | ∃ A : DK.Form,
        IsZero (π.functor.obj A.obj) ∧ wittClass DK A = z} ≤
        (nativeMapWittGroup ι).range := by
      apply (AddSubgroup.closure_le _).mpr
      rintro z ⟨A, hA, rfl⟩
      have hA' : ι.functor.essImage A.obj := by
        rw [← hker]
        exact hA
      refine ⟨wittClass DJ (preimageForm ι.toDualityFunctor A hA'), ?_⟩
      rw [nativeMapWittGroup_class]
      exact nativeWittClass_isometry DK (preimageFormIsometry ι.toDualityFunctor A hA')
    exact hr hk
  · rintro ⟨z, rfl⟩
    obtain ⟨A, rfl⟩ := wittClass_surjective DJ z
    rw [nativeMapWittGroup_class, nativeMapWittGroup_class]
    apply Submission.Obl.hs304_open_support_witt_exactness.class_of_isZero
    exact le_kernel_of_isLocalization π.functor ι.functor.essImage
      (ι.functor.obj A.obj) ⟨A.obj, ⟨Iso.refl _⟩⟩

local instance (X : TopCat.{0}) : HasDerivedCategory (RealSheaf X) := derivedChoice X
local instance (X : TopCat.{0}) : Linear ℝ (Ambient X) := ambientLinear X

/-- The actual derived sheaf embedding supplies precisely the ambient hypotheses
needed by integral Witt kernel exactness. -/
theorem source_exactness_of_embedding
    (X : TopCat.{0}) (E : K ⥤ Ambient X)
    [E.CommShift ℤ] [E.Additive] [E.IsTriangulated] [E.Full] [E.Faithful]
    (hK : DK.IsExact) (ι : ExactDualityFunctor DJ DK) (π : ExactDualityFunctor DK DQ)
    [ι.functor.Full] [ι.functor.Faithful]
    (hι : ∀ (Y : K) (Z : J), Nonempty (Retract Y (ι.functor.obj Z)) → ι.functor.essImage Y)
    [π.functor.IsLocalization ι.functor.essImage.trW] :
    Function.Exact (nativeMapWittGroup ι) (nativeMapWittGroup π) := by
  letI := linearOfFullyFaithful E ℝ
  letI := Submission.Obl.hs304_localization_witt_kernel_forms.rationalLinear K
  letI := IsTriangulated.of_fully_faithful_triangulated_functor E
  exact source_exactness hK ι π hι

end

end Submission.Obl.hs304_witt_localization_rows
