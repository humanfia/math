-- Adapted from: here:o048
import Submission.Lib.RationalCurveConstancy.Affine
import Submission.Lib.PrimeChartCompactification.ProjectiveLine
import Submission.Lib.HeckeChartTrace.Descent
namespace Submission.Lib.RationalCurveConstancy
open AlgebraicGeometry CategoryTheory CartesianMonoidalCategory
open Submission.Lib.PrimeChartCompactification.ProjectiveLine
open Submission.Lib.HeckeChartTrace CategoryTheory.MonObj
attribute [local instance] MvPolynomial.gradedAlgebra
universe u
variable (K : Type u) [Field K]
/-- The zero homogeneous ideal is a generic point and the homogeneous local rings
embed in ordinary localizations of the polynomial domain. -/
theorem projectiveLine_integral : IsIntegral (Proj (grading K)) := by
  let p : ProjectiveSpectrum (grading K) := affineChart K (⊥ : PrimeSpectrum (Polynomial K))
  let z : ProjectiveSpectrum (grading K) :=
    ⟨⊥, Ideal.isPrime_bot, fun h => p.not_irrelevant_le (h.trans bot_le)⟩
  have hz : IsGenericPoint z Set.univ := by
    rw [isGenericPoint_def, Set.eq_univ_iff_forall]
    exact fun y => (ProjectiveSpectrum.le_iff_mem_closure (grading K) z y).mp
      (show z.asHomogeneousIdeal ≤ y.asHomogeneousIdeal from bot_le)
  have : IrreducibleSpace (Proj (grading K)) :=
    { isPreirreducible_univ := hz.isIrreducible.isPreirreducible
      toNonempty := ⟨z⟩ }
  have h (x : Proj (grading K)) : _root_.IsReduced ((Proj (grading K)).presheaf.stalk x) := by
    let P := x.asHomogeneousIdeal.toIdeal
    have : P.IsPrime := x.isPrime
    let A := HomogeneousLocalization.AtPrime (grading K) P
    have : _root_.IsReduced A := isReduced_of_injective (algebraMap A (Localization.AtPrime P))
      (HomogeneousLocalization.val_injective _)
    let e := (Proj.stalkIso (grading K) x).commRingCatIsoToRingEquiv
    exact isReduced_of_injective e.toRingHom e.injective
  have : IsReduced (Proj (grading K)) := @isReduced_of_isReduced_stalk _ h
  exact isIntegral_of_irreducibleSpace_of_isReduced _
end Submission.Lib.RationalCurveConstancy
