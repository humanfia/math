import Submission.CM163LargeFinal

set_option warningAsError false

noncomputable section

namespace CM163Certificate

def smallFactorPairVec : PairVec :=
  pairAdd
    (pairMul (pairPow pairX 8) (pairPow pairY 4))
    (pairAdd
      (pairMul (pairPow pairX 4) (pairPow pairY 8))
      (pairScale 16 pairOne))

theorem smallFactorPairVec_eq_zero : smallFactorPairVec = pairZero := by
  decide +kernel

theorem guilleraSmallFactor_eq_zero_of_cubic_pair {x y : ℂ}
    (hy : guilleraCubic y = 0)
    (hpair : x ^ 2 + x * y - 4 * x + y ^ 2 - 4 * y + 28 = 0) :
    guilleraSmallFactor x y = 0 := by
  have h := congrArg (pairEval x y) smallFactorPairVec_eq_zero
  simp only [smallFactorPairVec, pairEval_add, pairEval_mul hy hpair,
    pairEval_pow hy hpair, pairEval_X, pairEval_Y, pairEval_scale,
    pairEval_one, pairEval_zero] at h
  unfold guilleraSmallFactor
  push_cast at h
  linear_combination h

theorem guilleraRadical_small_factor_eq_zero :
    guilleraSmallFactor (guilleraURadical : ℂ) guilleraVRadical = 0 := by
  exact guilleraSmallFactor_eq_zero_of_cubic_pair guilleraVRadical_cubic
    guilleraRadical_pair_relation

end CM163Certificate
