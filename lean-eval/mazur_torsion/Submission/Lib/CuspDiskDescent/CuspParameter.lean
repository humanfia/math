-- Adapted from: here:o017
import Submission.Lib.ModularPolynomialChart
import Mathlib.RingTheory.PowerSeries.Substitution
namespace Submission.Lib.CuspDiskDescent
open PowerSeries Submission.Lib.ModularCuspChart
/-- The reciprocal of j has leading term q at the width-one cusp over ℤ localized at five. -/
theorem invJ_initial : constantCoeff invJ = 0 ∧ coeff 1 invJ = 1 := by
  let J := PowerSeries.map (Int.castRingHom BaseRing) Submission.Lib.PrimeModularPolynomial.jqInt
  have hJ : constantCoeff J = 1 := by
    rw [← coeff_zero_eq_constantCoeff_apply]
    simp [J, coeff_zero_eq_constantCoeff_apply, Submission.Lib.PrimeModularPolynomial.constantCoeff_jqInt]
  have h : invJ * J = X := Submission.Lib.ModularPolynomialChart.invJ_mul_jq
  have hz : constantCoeff invJ = 0 := by simpa [hJ] using congrArg constantCoeff h
  exact ⟨hz, by simpa [coeff_one_mul, hJ, hz] using congrArg (coeff (R := BaseRing) 1) h⟩
end Submission.Lib.CuspDiskDescent
