import Mathlib
import ChallengeDeps
import Submission.Lib.HS304LocalizationBoundary
import Submission.Lib.HS304PoleRowInputs
import Submission.Lib.HS304SemialgebraicWitt
import Submission.Lib.HS304SheafWitt
import Submission.Lib.HS304TranslatedDuality
import Submission.Obl.hs304_localization_cone_pullback.Proof
set_option linter.unusedVariables false

/-!
# `Submission.hs304_localization_cone_pullback`

Prove the theorem at the end of this file and keep its statement exactly as
it is. Put helper declarations in `namespace Submission.Obl.hs304_localization_cone_pullback`, where others can
reuse them, or make them `private`. Only this file and `Submission/Obl/hs304_localization_cone_pullback/`
belong to this obligation.
-/

theorem Submission.hs304_localization_cone_pullback : ∀ (X : TopCat.{0}) (J K Q : Type 1) [CategoryTheory.Category.{1} J] [CategoryTheory.Preadditive J] [CategoryTheory.HasShift J ℤ] [CategoryTheory.Limits.HasZeroObject J] [∀ n : ℤ, (CategoryTheory.shiftFunctor J n).Additive] [CategoryTheory.Pretriangulated J] [CategoryTheory.Limits.HasBinaryBiproducts J] [CategoryTheory.Category.{1} K] [CategoryTheory.Preadditive K] [CategoryTheory.HasShift K ℤ] [CategoryTheory.Limits.HasZeroObject K] [∀ n : ℤ, (CategoryTheory.shiftFunctor K n).Additive] [CategoryTheory.Pretriangulated K] [CategoryTheory.Limits.HasBinaryBiproducts K] [CategoryTheory.Category.{1} Q] [CategoryTheory.Preadditive Q] [CategoryTheory.HasShift Q ℤ] [CategoryTheory.Limits.HasZeroObject Q] [∀ n : ℤ, (CategoryTheory.shiftFunctor Q n).Additive] [CategoryTheory.Pretriangulated Q] [CategoryTheory.Limits.HasBinaryBiproducts Q] (E : CategoryTheory.Functor K (Submission.Lib.HS304SheafWitt.Ambient X)) [E.CommShift ℤ], E.Additive → E.IsTriangulated → E.Full → E.Faithful → ∀ (DJ : Submission.Lib.HS304SheafWitt.Duality J) (DK : Submission.Lib.HS304SheafWitt.Duality K) (DQ : Submission.Lib.HS304SheafWitt.Duality Q) (hJ : DJ.IsExact) (hK : DK.IsExact) (_hQ : DQ.IsExact) (ι : Submission.Lib.HS304SheafWitt.ExactDualityFunctor DJ DK) (π : Submission.Lib.HS304SheafWitt.ExactDualityFunctor DK DQ), ι.functor.Full → ι.functor.Faithful → (∀ (Y : K) (Z : J), Nonempty (CategoryTheory.Retract Y (ι.functor.obj Z)) → ι.functor.essImage Y) → π.functor.IsLocalization ι.functor.essImage.trW → Submission.Lib.HS304LocalizationBoundary.ConePullbackInvariant hJ hK ι π := by
  intro X J K Q
    _ _ _ _ _ _ _
    _ _ _ _ _ _ _
    _ _ _ _ _ _ _
    E _ hEadd hEtri hEfull hEfaith DJ DK DQ hJ hK hQ ι π hιfull hιfaith hι hπ
  exact Submission.Obl.hs304_localization_cone_pullback.conePullbackInvariant_of_embedding
    X E hEadd hEtri hEfull hEfaith hJ hK ι π hιfull hιfaith hι hπ
