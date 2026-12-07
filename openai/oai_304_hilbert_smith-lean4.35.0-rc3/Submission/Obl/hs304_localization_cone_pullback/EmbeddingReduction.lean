import Submission.Obl.hs304_localization_cone_pullback.MatrixReduction
import Submission.Obl.hs304_localization_cone_pullback.LinearTransfer
import Submission.Obl.hs304_localization_witt_kernel_forms.Localization
import Submission.Obl.hs304_open_support_localization_kernel.Kernel
import Submission.Lib.HS304SheafWitt.Basic

set_option autoImplicit false
set_option backward.defeqAttrib.useBackward true
set_option linter.style.haveILetI false

namespace Submission.Obl.hs304_localization_cone_pullback

open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated
open Submission.Lib.HS304SheafWitt Submission.Lib.HS304TranslatedDuality
open Submission.Lib.HS304LocalizationBoundary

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

-- Adapted from this LOT tree, o249/x1216, commit 9be79359018cffe3687963e25a2ca422ecae6215,
-- Submission/Obl/hs304_witt_localization_rows/SourceExactness.lean.
/-- The retract condition in the frozen statement is closure under retracts
of the whole essential image. -/
theorem essImage_stableUnderRetracts (ι : J ⥤ K)
    (hι : ∀ (Y : K) (Z : J), Nonempty (Retract Y (ι.obj Z)) → ι.essImage Y) :
    ι.essImage.IsStableUnderRetracts where
  of_retract {X Y} r hY := hι X hY.witness ⟨r.trans hY.getIso.symm.retract⟩

local instance (X : TopCat.{0}) : HasDerivedCategory (RealSheaf X) := derivedChoice X
local instance (X : TopCat.{0}) : Linear ℝ (Ambient X) := ambientLinear X

/-- All the frozen hypotheses outside symmetric surgery supply the scalar
structure and the precise localization kernel needed by the reduction. -/
theorem conePullbackInvariant_of_embedding_core
    (X : TopCat.{0}) (E : K ⥤ Ambient X)
    [E.CommShift ℤ] [E.Additive] [E.IsTriangulated] [E.Full] [E.Faithful]
    (hJ : DJ.IsExact) (hK : DK.IsExact)
    (ι : ExactDualityFunctor DJ DK) (π : ExactDualityFunctor DK DQ)
    [ι.functor.Full] [ι.functor.Faithful]
    (hι : ∀ (Y : K) (Z : J), Nonempty (Retract Y (ι.functor.obj Z)) → ι.functor.essImage Y)
    [π.functor.IsLocalization ι.functor.essImage.trW]
    (hCore : UnimodularConeLagrangians DK hK) :
    ConePullbackInvariant hJ hK ι π := by
  letI := linearOfFullyFaithful E ℝ
  letI := Submission.Obl.hs304_localization_witt_kernel_forms.rationalLinear K
  letI := IsTriangulated.of_fully_faithful_triangulated_functor E
  letI := ι.additive
  letI := ι.commShift
  letI : ι.functor.IsTriangulated := ⟨ι.distinguished⟩
  letI := essImage_stableUnderRetracts ι.functor hι
  letI := π.additive
  have hker : π.functor.kernel ≤ ι.functor.essImage := by
    intro Y hY
    exact (Submission.Obl.hs304_open_support_localization_kernel.isZero_obj_iff
      ι.functor.essImage π.functor Y).mp hY
  exact conePullbackInvariant_of_unimodularConeLagrangians hJ hK ι π hker hCore

end

end Submission.Obl.hs304_localization_cone_pullback
