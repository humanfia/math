import Submission.Obl.hs304_witt_localization_rows.PresentationOperations

set_option autoImplicit false
set_option backward.defeqAttrib.useBackward true
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option linter.style.haveILetI false

namespace Submission.Obl.hs304_witt_localization_rows.BoundaryDescent

open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated
open Submission.Lib.HS304SheafWitt Submission.Lib.HS304TranslatedDuality
open Submission.Obl.hs304_witt_localization_rows
open Submission.Obl.hs304_witt_localization_rows.Interface
open Submission.Obl.hs304_shift_dense_double_relation_reflection

noncomputable section

universe v₁ v₂ v₃ u₁ u₂ u₃

variable {J : Type u₁} [Category.{v₁} J] [Preadditive J] [HasShift J ℤ]
  [HasZeroObject J] [∀ n : ℤ, (shiftFunctor J n).Additive]
  [Pretriangulated J] [HasBinaryBiproducts J]
  {K : Type u₂} [Category.{v₂} K] [Preadditive K] [HasShift K ℤ]
  [HasZeroObject K] [∀ n : ℤ, (shiftFunctor K n).Additive]
  [Pretriangulated K] [HasBinaryBiproducts K] [Linear ℚ K]
  {Q : Type u₃} [Category.{v₃} Q] [Preadditive Q] [HasShift Q ℤ]
  [HasZeroObject Q] [∀ n : ℤ, (shiftFunctor Q n).Additive]
  [Pretriangulated Q] [HasBinaryBiproducts Q]
  {DJ : Duality J} {DK : Duality K} {DQ : Duality Q}
  (hJ : DJ.IsExact) (hK : DK.IsExact)
  (ι : ExactDualityFunctor DJ DK) (π : ExactDualityFunctor DK DQ)
  [ι.functor.Full] [ι.functor.Faithful]
  (hker : π.functor.kernel ≤ ι.functor.essImage)
  (W : MorphismProperty K) [W.HasRightCalculusOfFractions] [π.functor.IsLocalization W]
  (hInv : ConePullbackInvariant hJ hK ι π)

/-- The positive symmetric-cone boundary on the actual integral Witt quotient. -/
def boundary : WittGroup DQ →+ WittGroup (neighborDuality DJ hJ) :=
  liftWitt (formValue hJ hK ι π hker W)
    (formValue_isometry hJ hK ι π hker W hInv)
    (formValue_isOrthogonalSum hJ hK ι π hker W hInv)
    (formValue_isOpposite hJ hK ι π hker W hInv)
    (formValue_neutral hJ hK ι π hker W hInv)

/-- The descended boundary has the specified value on every actual quotient form. -/
theorem boundary_class (B : DQ.Form) :
    boundary hJ hK ι π hker W hInv (wittClass DQ B) = formValue hJ hK ι π hker W B := by
  simp only [boundary, liftWitt_wittClass]

/-- The boundary graph is exactly the relation of all actual symmetric
presentations and positive neighboring subcategory cones. -/
theorem boundary_isBoundary : IsBoundary hJ hK ι π (boundary hJ hK ι π hker W hInv) := by
  intro x y
  constructor
  · rintro ⟨B, C, V, s, e, hB, hC, hRep, he⟩
    have hs : s = (DK.eta V).hom ≫ DK.map s := by
      obtain ⟨u, v, hs, _, _⟩ := hRep
      exact hs
    let S : PairingPresentation π B := ⟨V, s, hs, e, he.symm⟩
    rw [← hB, boundary_class]
    exact (formValue_compute hJ hK ι π hker W hInv B S C hRep).trans hC
  · intro hδ
    obtain ⟨B, hB⟩ := Submission.Lib.HS304WittKernel.wittClass_surjective DQ x
    let S := chosenDatum hJ hK ι π hker W B
    refine ⟨B, S.cone, S.presentation.obj, S.presentation.morphism,
      S.presentation.iso, hB, ?_, S.represents, S.presentation.preserves.symm⟩
    change wittClass _ S.cone = y
    calc
      _ = formValue hJ hK ι π hker W B := rfl
      _ = boundary hJ hK ι π hker W hInv (wittClass DQ B) :=
        (boundary_class hJ hK ι π hker W hInv B).symm
      _ = boundary hJ hK ι π hker W hInv x := congrArg _ hB
      _ = y := hδ

include hker W hInv in
/-- Denominator invariance alone supplies the additive boundary with its
complete positive-cone graph, once the object kernel has its specified model. -/
theorem exists_boundary : ∃ δ : WittGroup DQ →+ WittGroup (neighborDuality DJ hJ),
    IsBoundary hJ hK ι π δ :=
  ⟨boundary hJ hK ι π hker W hInv, boundary_isBoundary hJ hK ι π hker W hInv⟩

end

end Submission.Obl.hs304_witt_localization_rows.BoundaryDescent
