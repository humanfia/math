import Submission.CM163ImplicitDerivatives

set_option warningAsError false

namespace CM163Certificate

def xTwelfthSubSixteenVec : PairVec :=
  pairSub (pairPow pairX 12) (pairScale 16 pairOne)

def yTwelfthSubSixteenVec : PairVec :=
  pairSub (pairPow pairY 12) (pairScale 16 pairOne)

def yTwelfthSubSixteenInverseNumerator : PairVec :=
  pairOfSix (-158440) 22800 (-5601) 0 0 0

def yTwelfthSubSixteenInverseDenominator : Int := 2561280

def yInverseNumerator : PairVec := pairOfSix (-28) 4 (-1) 0 0 0

def yInverseDenominator : Int := 2

theorem xTwelfthSubSixteen_inverse_kernel :
    pairMul xTwelfthSubSixteenVec xTwelfthSubSixteenInverseNumerator =
      pairScale xTwelfthSubSixteenInverseDenominator pairOne := by
  decide +kernel

theorem yTwelfthSubSixteen_inverse_kernel :
    pairMul yTwelfthSubSixteenVec yTwelfthSubSixteenInverseNumerator =
      pairScale yTwelfthSubSixteenInverseDenominator pairOne := by
  decide +kernel

theorem x_inverse_kernel :
    pairMul pairX xInverseNumerator =
      pairScale xInverseDenominator pairOne := by
  decide +kernel

theorem y_inverse_kernel :
    pairMul pairY yInverseNumerator =
      pairScale yInverseDenominator pairOne := by
  decide +kernel

def wValueEquationVec : PairVec :=
  pairAdd (pairScale (640320 ^ 3) (pairPow pairX 12))
    (pairPow xTwelfthSubSixteenVec 3)

theorem wValueEquationVec_eq_zero : wValueEquationVec = pairZero := by
  decide +kernel

def xParameterPrimeNumerator : PairVec :=
  pairScale (-24) (pairMul (pairPow pairX 11)
    (pairAdd (pairPow pairX 12) (pairScale 8 pairOne)))

def xParameterSecondNumerator : PairVec :=
  pairScale 24 (pairMul (pairPow pairX 10)
    (pairAdd (pairScale 25 (pairPow pairX 24))
      (pairAdd (pairScale 664 (pairPow pairX 12))
        (pairScale 1408 pairOne))))

def yParameterPrimeNumerator : PairVec :=
  pairScale (-24) (pairMul (pairPow pairY 11)
    (pairAdd (pairPow pairY 12) (pairScale 8 pairOne)))

def yParameterSecondNumerator : PairVec :=
  pairScale 24 (pairMul (pairPow pairY 10)
    (pairAdd (pairScale 25 (pairPow pairY 24))
      (pairAdd (pairScale 664 (pairPow pairY 12))
        (pairScale 1408 pairOne))))

def wPrimeEquationVec : PairVec :=
  pairSub
    (pairMul wPrimeNumerator (pairPow xTwelfthSubSixteenVec 4))
    (pairScale wPrimeDenominator xParameterPrimeNumerator)

theorem wPrimeEquationVec_eq_zero : wPrimeEquationVec = pairZero := by
  decide +kernel

def wSecondEquationVec : PairVec :=
  pairSub
    (pairMul wSecondNumerator (pairPow xTwelfthSubSixteenVec 5))
    (pairScale wSecondDenominator xParameterSecondNumerator)

theorem wSecondEquationVec_eq_zero : wSecondEquationVec = pairZero := by
  decide +kernel

def yPrimeEquationVec : PairVec :=
  pairSub
    (pairScale vPrimeDenominator
      (pairMul yPrimeNumerator (pairPow yTwelfthSubSixteenVec 4)))
    (pairScale yPrimeDenominator
      (pairMul yParameterPrimeNumerator vPrimeNumerator))

theorem yPrimeEquationVec_eq_zero : yPrimeEquationVec = pairZero := by
  decide +kernel

def ySecondEquationVec : PairVec :=
  pairSub
    (pairScale (vPrimeDenominator ^ 2 * vSecondDenominator)
      (pairMul ySecondNumerator (pairPow yTwelfthSubSixteenVec 5)))
    (pairScale ySecondDenominator
      (pairAdd
        (pairScale vSecondDenominator
          (pairMul yParameterSecondNumerator
            (pairMul vPrimeNumerator vPrimeNumerator)))
        (pairScale (vPrimeDenominator ^ 2)
          (pairMul yParameterPrimeNumerator
            (pairMul vSecondNumerator yTwelfthSubSixteenVec)))))

theorem ySecondEquationVec_eq_zero : ySecondEquationVec = pairZero := by
  decide +kernel

end CM163Certificate
