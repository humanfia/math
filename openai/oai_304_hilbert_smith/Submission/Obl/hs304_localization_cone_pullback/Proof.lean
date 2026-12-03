import Submission.Obl.hs304_localization_cone_pullback.Surgery
import Submission.Obl.hs304_localization_cone_pullback.Enriched.Ambient
import Submission.Obl.hs304_localization_cone_pullback.EmbeddingReduction

set_option autoImplicit false
set_option linter.style.haveILetI false

namespace Submission.Obl.hs304_localization_cone_pullback

open CategoryTheory CategoryTheory.Limits
open Submission.Lib.HS304SheafWitt Submission.Lib.HS304LocalizationBoundary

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

/-- The actual ambient embedding supplies the enriched octahedra and
rational scalars for symmetric surgery; the kernel reduction then gives
invariance of the supported neighboring cone class. -/
theorem conePullbackInvariant_of_embedding
    (X : TopCat.{0}) (E : K ⥤ Ambient X) [E.CommShift ℤ]
    (hEadd : E.Additive) (hEtri : E.IsTriangulated) (hEfull : E.Full) (hEfaith : E.Faithful)
    (hJ : DJ.IsExact) (hK : DK.IsExact)
    (ι : ExactDualityFunctor DJ DK) (π : ExactDualityFunctor DK DQ)
    (hιfull : ι.functor.Full) (hιfaith : ι.functor.Faithful)
    (hι : ∀ (Y : K) (Z : J), Nonempty (Retract Y (ι.functor.obj Z)) → ι.functor.essImage Y)
    (hπ : π.functor.IsLocalization ι.functor.essImage.trW) :
    ConePullbackInvariant hJ hK ι π := by
  letI := hEadd
  letI := hEtri
  letI := hEfull
  letI := hEfaith
  letI := hιfull
  letI := hιfaith
  letI := hπ
  letI : HasDerivedCategory (RealSheaf X) := derivedChoice X
  letI : Linear ℝ (Ambient X) := ambientLinear X
  letI := linearOfFullyFaithful E ℝ
  letI := Submission.Obl.hs304_localization_witt_kernel_forms.rationalLinear K
  exact conePullbackInvariant_of_embedding_core X E hJ hK ι π hι
    (unimodularConeLagrangians_of_biEnriched DK hK
      (Enriched.biEnrichedOctahedra_of_ambient_embedding X E))

end
end Submission.Obl.hs304_localization_cone_pullback
