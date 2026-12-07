import Submission.Obl.hs304_witt_localization_rows.BoundaryMap
import Submission.Obl.hs304_witt_localization_rows.SourceExactness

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

local instance (X : TopCat.{0}) : HasDerivedCategory (RealSheaf X) := derivedChoice X
local instance (X : TopCat.{0}) : Linear ℝ (Ambient X) := ambientLinear X

/-- Under the actual localization-row hypotheses, denominator invariance
supplies a positive-cone boundary with its complete graph. -/
theorem exists_boundary_of_embedding
    (X : TopCat.{0}) (E : K ⥤ Ambient X)
    [E.CommShift ℤ] [E.Additive] [E.IsTriangulated] [E.Full] [E.Faithful]
    (hJ : DJ.IsExact) (hK : DK.IsExact)
    (ι : ExactDualityFunctor DJ DK) (π : ExactDualityFunctor DK DQ)
    [ι.functor.Full] [ι.functor.Faithful]
    (hι : ∀ (Y : K) (Z : J), Nonempty (Retract Y (ι.functor.obj Z)) → ι.functor.essImage Y)
    [π.functor.IsLocalization ι.functor.essImage.trW]
    (hInv : ConePullbackInvariant hJ hK ι π) :
    ∃ δ : WittGroup DQ →+ WittGroup (neighborDuality DJ hJ), IsBoundary hJ hK ι π δ := by
  letI := linearOfFullyFaithful E ℝ
  letI := Submission.Obl.hs304_localization_witt_kernel_forms.rationalLinear K
  letI := IsTriangulated.of_fully_faithful_triangulated_functor E
  letI := ι.additive
  letI := ι.commShift
  letI : ι.functor.IsTriangulated := ⟨ι.distinguished⟩
  letI := π.additive
  letI := π.commShift
  letI : π.functor.IsTriangulated := ⟨π.distinguished⟩
  letI := essImage_stableUnderRetracts ι.functor hι
  have hker : π.functor.kernel ≤ ι.functor.essImage :=
    (localization_kernel_eq π.functor ι.functor.essImage).le
  exact exists_boundary hJ hK ι π hker ι.functor.essImage.trW hInv

end

end Submission.Obl.hs304_witt_localization_rows.BoundaryDescent
