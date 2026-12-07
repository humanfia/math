import Submission.CM163DerivativeKernel

set_option warningAsError false

namespace CM163Certificate

theorem pY_inverse_kernel :
    pairMul pYReduced pYInverseNumerator =
      pairScale pYInverseDenominator pairOne := by
  decide +kernel

def vPrimeEquationVec : PairVec :=
  pairAdd (pairScale vPrimeDenominator pXReduced)
    (pairMul pYReduced vPrimeNumerator)

theorem vPrimeEquationVec_eq_zero : vPrimeEquationVec = pairZero := by
  decide +kernel

def vSecondEquationVec : PairVec :=
  pairAdd
    (pairScale (vPrimeDenominator ^ 2 * vSecondDenominator) pXXReduced)
    (pairAdd
      (pairScale (2 * vPrimeDenominator * vSecondDenominator)
        (pairMul pXYReduced vPrimeNumerator))
      (pairAdd
        (pairScale vSecondDenominator
          (pairMul pYYReduced (pairMul vPrimeNumerator vPrimeNumerator)))
        (pairScale (vPrimeDenominator ^ 2)
          (pairMul pYReduced vSecondNumerator))))

theorem vSecondEquationVec_eq_zero : vSecondEquationVec = pairZero := by
  decide +kernel

end CM163Certificate
