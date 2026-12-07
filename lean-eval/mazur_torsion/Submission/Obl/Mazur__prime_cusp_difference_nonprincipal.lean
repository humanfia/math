import Mathlib
import ChallengeDeps
import Submission.Lib.CuspidalTorsion
import Submission.Lib.GeometricDivisors
import Submission.Lib.ModularCuspChart
import Submission.Lib.PrimeChartGenericFiber
import Submission.Lib.CuspidalDivisorCriterion
import Submission.Obl.Mazur__prime_cusp_difference_nonprincipal.CuspSupport
import Submission.Lib.GeometricCuspOrders
import Submission.Lib.PrimeLevelModularUnit
open AlgebraicGeometry CategoryTheory Limits
open Submission.Lib Submission.Lib.CuspidalDivisorCriterion Submission.Lib.PrimeLevelModularUnit
open Submission.Obl.Mazur__prime_cusp_difference_nonprincipal
theorem Submission.Mazur.prime_cusp_difference_nonprincipal :
    ∀ (p : ℕ) [Fact (Nat.Prime p)], 13 < p →
    ∀ (C : CategoryTheory.Over (AlgebraicGeometry.Spec (CommRingCat.of ℚ)))
      [AlgebraicGeometry.SmoothOfRelativeDimension 1 C.hom]
      [AlgebraicGeometry.IsProper C.hom]
      [AlgebraicGeometry.GeometricallyIntegral C.hom]
      (i : Quiver.Hom ((CategoryTheory.Over.pullback Submission.Lib.PrimeChartGenericFiber.genericInclusion).obj (Submission.Lib.ModularCuspChart.chart p)) C),
    AlgebraicGeometry.IsOpenImmersion i.left →
    ¬ Submission.Lib.GeometricDivisors.IsPrincipal (Submission.Lib.CuspidalTorsion.cuspDifference p i) := by
  intro p _ hp C _ _ _ i hi
  let K := AlgebraicClosure ℚ
  let Y := geometricCurve C
  let s := geometricStructure C
  have : IsIntegral Y := pullback_of_geometrically
    (GeometricallyIntegral.geometrically_isIntegral (f := C.hom)) _ _
  have : SmoothOfRelativeDimension 1 s :=
    inferInstanceAs (SmoothOfRelativeDimension 1 (pullback.snd _ _))
  refine (GeometricCuspOrders.cusp_divisor_from_support i hp (fieldUnit p) (((p : ℚ)^12)⁻¹)
    (inv_ne_zero (pow_ne_zero _ (Nat.cast_ne_zero.mpr (NeZero.ne p))))
    (unit_integral_expansion p).symm (fricke_unit_expansion p) ?_).2
  intro x hinf hzero
  let z := divisorPoint x
  have : ValuationRing (Y.presheaf.stalk z) :=
    SmoothCurveExtension.valuationRing_stalk_of_smooth_curve s z
  let q := (Spec.preimage (Y.fromSpecStalk z ≫ s)).hom.comp (algebraMap ℚ K)
  exact model_unit_order_zero K i z q (j_regular_away i x hinf hzero)
