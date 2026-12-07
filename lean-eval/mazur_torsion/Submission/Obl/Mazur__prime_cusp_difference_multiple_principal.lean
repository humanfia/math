import Mathlib
import ChallengeDeps
import Submission.Lib.CuspidalTorsion
import Submission.Lib.GeometricDivisors
import Submission.Lib.ModularCuspChart
import Submission.Lib.PrimeChartGenericFiber
import Submission.Obl.Mazur__prime_cusp_difference_multiple_principal.CuspSupport
set_option linter.unusedVariables false
open AlgebraicGeometry
open Submission.Lib.CuspidalDivisorCriterion Submission.Lib.CuspDivisorFiber
open Submission.Lib.PrimeLevelModularUnit
open Submission.Obl.Mazur__prime_cusp_difference_multiple_principal
/-- The discriminant ratio cuts out the specified multiple of the cusp difference. -/
theorem Submission.Mazur.prime_cusp_difference_multiple_principal : ∀ (p : ℕ) [Fact (Nat.Prime p)], ∀ (C : CategoryTheory.Over (AlgebraicGeometry.Spec (CommRingCat.of ℚ))) [AlgebraicGeometry.SmoothOfRelativeDimension 1 C.hom] [AlgebraicGeometry.IsProper C.hom] [AlgebraicGeometry.GeometricallyIntegral C.hom] (i : Quiver.Hom ((CategoryTheory.Over.pullback Submission.Lib.PrimeChartGenericFiber.genericInclusion).obj (Submission.Lib.ModularCuspChart.chart p)) C), AlgebraicGeometry.IsOpenImmersion i.left → Submission.Lib.GeometricDivisors.IsPrincipal ((p - 1) • (Submission.Lib.CuspidalTorsion.cuspDifference p i)) := by
  intro p _ C _ _ _ i hi
  have : IsIntegral (geometricCurve C) :=
    pullback_of_geometrically (GeometricallyIntegral.geometrically_isIntegral (f := C.hom)) _ _
  let e := chartFunctionOnModel Qbar i
  exact cusp_multiple_principal_of_orders i (e (fieldUnit p))
    ((map_ne_zero_iff e e.injective).mpr (fieldUnit_ne_zero p)) (fieldUnit_divisor i)
