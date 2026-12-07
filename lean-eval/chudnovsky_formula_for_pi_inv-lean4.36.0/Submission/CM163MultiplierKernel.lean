import Submission.CM163DiscriminantRadical

set_option warningAsError false

namespace CM163Certificate

def discriminantExpressionVec : PairVec :=
  pairMul (pairSub pairX pairY)
    (pairMul
      (pairSub (pairAdd (pairScale 2 pairX) pairY)
        (pairScale 4 pairOne))
      (pairSub (pairAdd pairX (pairScale 2 pairY))
        (pairScale 4 pairOne)))

theorem discriminantExpressionVec_eq :
    discriminantExpressionVec = discriminantElementVec := by
  decide +kernel

theorem multiplierSquaredVec_identity :
    pairScale 2 multiplierSquaredNumerator =
      pairAdd (pairScale 1782 pairOne) discriminantElementVec := by
  decide +kernel

theorem multiplierOverSqrtVec_identity :
    pairScale 2 multiplierOverSqrtNumerator =
      pairAdd (pairScale 3586 pairOne) discriminantElementVec := by
  decide +kernel

def wPrimeInverseNumerator : PairVec := pairOfSix
  7782775743617433600000
  108180582836282327040000
  (-27045145709070581760000)
  3642339048012958924800000
  (-27045145709070581760000)
  0

def wPrimeInverseDenominator : Int := 333141193

def yPrimeInverseNumerator : PairVec := pairOfSix
  (-132883113046524061286400000)
  14457284221343744655360000
  (-3614321055335936163840000)
  (-137746569608710595543040000)
  3014074476109441597440000
  697725845415302922240000

def yPrimeInverseDenominator : Int := 13658788913

theorem wPrime_inverse_kernel :
    pairMul wPrimeNumerator wPrimeInverseNumerator =
      pairScale (wPrimeDenominator * wPrimeInverseDenominator) pairOne := by
  decide +kernel

theorem yPrime_inverse_kernel :
    pairMul yPrimeNumerator yPrimeInverseNumerator =
      pairScale (yPrimeDenominator * yPrimeInverseDenominator) pairOne := by
  decide +kernel

def multiplierDerivativeRatioVec : PairVec :=
  pairAdd
    (pairScale (41 * wPrimeDenominator)
      (pairMul multiplierSquaredNumerator yPrimeNumerator))
    (pairScale (multiplierSquaredDenominator * yPrimeDenominator)
      wPrimeNumerator)

theorem multiplierDerivativeRatioVec_eq_zero :
    multiplierDerivativeRatioVec = pairZero := by
  decide +kernel

def finalGuilleraRatioVec : PairVec :=
  pairSub
    (pairScale (41 * 545140134)
      (pairMul multiplierPrimeFactorNumerator
        multiplierOverSqrtNumerator))
    (pairScale
      (2 * 53360 ^ 3 * multiplierPrimeFactorDenominator *
        multiplierOverSqrtDenominator * 13591409) pairOne)

theorem finalGuilleraRatioVec_eq_zero :
    finalGuilleraRatioVec = pairZero := by
  decide +kernel

end CM163Certificate
