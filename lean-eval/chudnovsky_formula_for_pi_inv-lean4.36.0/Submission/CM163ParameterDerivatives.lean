import Submission.CM163ParameterKernel

set_option warningAsError false

noncomputable section

namespace CM163Certificate

local notation "u₀" => (guilleraURadical : ℂ)
local notation "v₀" => guilleraVRadical

theorem pairEval_ne_zero_of_inverse (a inverse : PairVec) (den : Int)
    (hkernel : pairMul a inverse = pairScale den pairOne)
    (hden : (den : ℂ) ≠ 0) : pairEval u₀ v₀ a ≠ 0 := by
  intro ha
  have h := congrArg (pairEval u₀ v₀) hkernel
  rw [pairEval_mul guilleraVRadical_cubic guilleraRadical_pair_relation,
    pairEval_scale, pairEval_one, ha, zero_mul] at h
  apply hden
  simpa using h.symm

theorem u₀_ne_zero : u₀ ≠ 0 := by
  have h := pairEval_ne_zero_of_inverse pairX xInverseNumerator
    xInverseDenominator x_inverse_kernel (by norm_num [xInverseDenominator])
  simpa using h

theorem v₀_ne_zero : v₀ ≠ 0 := by
  have h := pairEval_ne_zero_of_inverse pairY yInverseNumerator
    yInverseDenominator y_inverse_kernel (by norm_num [yInverseDenominator])
  simpa using h

theorem u₀_twelfth_sub_sixteen_ne_zero : u₀ ^ 12 - 16 ≠ 0 := by
  have h := pairEval_ne_zero_of_inverse xTwelfthSubSixteenVec
    xTwelfthSubSixteenInverseNumerator xTwelfthSubSixteenInverseDenominator
    xTwelfthSubSixteen_inverse_kernel
    (by norm_num [xTwelfthSubSixteenInverseDenominator])
  simpa [xTwelfthSubSixteenVec, pairEval_sub,
    pairEval_pow guilleraVRadical_cubic guilleraRadical_pair_relation,
    pairEval_scale] using h

theorem v₀_twelfth_sub_sixteen_ne_zero : v₀ ^ 12 - 16 ≠ 0 := by
  have h := pairEval_ne_zero_of_inverse yTwelfthSubSixteenVec
    yTwelfthSubSixteenInverseNumerator yTwelfthSubSixteenInverseDenominator
    yTwelfthSubSixteen_inverse_kernel
    (by norm_num [yTwelfthSubSixteenInverseDenominator])
  simpa [yTwelfthSubSixteenVec, pairEval_sub,
    pairEval_pow guilleraVRadical_cubic guilleraRadical_pair_relation,
    pairEval_scale] using h

def weberParameter (z : ℂ) : ℂ := z ^ 12 / (z ^ 12 - 16) ^ 3

def weberParameterPrime (z : ℂ) : ℂ :=
  -24 * z ^ 11 * (z ^ 12 + 8) / (z ^ 12 - 16) ^ 4

def weberParameterSecond (z : ℂ) : ℂ :=
  24 * z ^ 10 * (25 * z ^ 24 + 664 * z ^ 12 + 1408) /
    (z ^ 12 - 16) ^ 5

def guilleraWPrime : ℂ :=
  pairFractionEval u₀ v₀ wPrimeNumerator wPrimeDenominator

def guilleraWSecond : ℂ :=
  pairFractionEval u₀ v₀ wSecondNumerator wSecondDenominator

def guilleraYPrime : ℂ :=
  pairFractionEval u₀ v₀ yPrimeNumerator yPrimeDenominator

def guilleraYSecond : ℂ :=
  pairFractionEval u₀ v₀ ySecondNumerator ySecondDenominator

theorem weberParameter_u₀_value :
    weberParameter u₀ = -(1 : ℂ) / 640320 ^ 3 := by
  have h := congrArg (pairEval u₀ v₀) wValueEquationVec_eq_zero
  simp only [wValueEquationVec, pairEval_add, pairEval_scale,
    pairEval_pow guilleraVRadical_cubic guilleraRadical_pair_relation,
    xTwelfthSubSixteenVec, pairEval_sub, pairEval_X, pairEval_one,
    pairEval_zero] at h
  unfold weberParameter
  have hden := u₀_twelfth_sub_sixteen_ne_zero
  field_simp [hden]
  push_cast at h
  ring_nf at h ⊢
  linear_combination h

theorem guilleraWPrime_eq :
    guilleraWPrime = weberParameterPrime u₀ := by
  have h := congrArg (pairEval u₀ v₀) wPrimeEquationVec_eq_zero
  simp only [wPrimeEquationVec, pairEval_sub,
    pairEval_mul guilleraVRadical_cubic guilleraRadical_pair_relation,
    pairEval_pow guilleraVRadical_cubic guilleraRadical_pair_relation,
    pairEval_scale, pairEval_zero, xTwelfthSubSixteenVec,
    xParameterPrimeNumerator, pairEval_add, pairEval_X, pairEval_one] at h
  unfold guilleraWPrime pairFractionEval weberParameterPrime
  have hd : (wPrimeDenominator : ℂ) ≠ 0 := by
    norm_num [wPrimeDenominator]
  have hx := u₀_twelfth_sub_sixteen_ne_zero
  field_simp [hd, hx]
  push_cast at h
  ring_nf at h ⊢
  linear_combination h

theorem guilleraWSecond_eq :
    guilleraWSecond = weberParameterSecond u₀ := by
  have h := congrArg (pairEval u₀ v₀) wSecondEquationVec_eq_zero
  simp only [wSecondEquationVec, pairEval_sub,
    pairEval_mul guilleraVRadical_cubic guilleraRadical_pair_relation,
    pairEval_pow guilleraVRadical_cubic guilleraRadical_pair_relation,
    pairEval_scale, pairEval_zero, xTwelfthSubSixteenVec,
    xParameterSecondNumerator, pairEval_add, pairEval_X, pairEval_one] at h
  unfold guilleraWSecond pairFractionEval weberParameterSecond
  have hd : (wSecondDenominator : ℂ) ≠ 0 := by
    norm_num [wSecondDenominator]
  have hx := u₀_twelfth_sub_sixteen_ne_zero
  field_simp [hd, hx]
  push_cast at h
  ring_nf at h ⊢
  linear_combination h

theorem guilleraYPrime_eq :
    guilleraYPrime = weberParameterPrime v₀ * guilleraVPrime := by
  have h := congrArg (pairEval u₀ v₀) yPrimeEquationVec_eq_zero
  simp only [yPrimeEquationVec, pairEval_sub, pairEval_scale,
    pairEval_mul guilleraVRadical_cubic guilleraRadical_pair_relation,
    pairEval_pow guilleraVRadical_cubic guilleraRadical_pair_relation,
    pairEval_zero, yTwelfthSubSixteenVec, yParameterPrimeNumerator,
    pairEval_add, pairEval_Y, pairEval_one] at h
  unfold guilleraYPrime guilleraVPrime pairFractionEval weberParameterPrime
  have hdy : (yPrimeDenominator : ℂ) ≠ 0 := by
    norm_num [yPrimeDenominator]
  have hdv : (vPrimeDenominator : ℂ) ≠ 0 := by
    norm_num [vPrimeDenominator]
  have hy := v₀_twelfth_sub_sixteen_ne_zero
  field_simp [hdy, hdv, hy]
  push_cast at h
  ring_nf at h ⊢
  linear_combination h

theorem guilleraYSecond_eq :
    guilleraYSecond =
      weberParameterSecond v₀ * guilleraVPrime ^ 2 +
        weberParameterPrime v₀ * guilleraVSecond := by
  have h := congrArg (pairEval u₀ v₀) ySecondEquationVec_eq_zero
  simp only [ySecondEquationVec, pairEval_sub, pairEval_scale,
    pairEval_add,
    pairEval_mul guilleraVRadical_cubic guilleraRadical_pair_relation,
    pairEval_pow guilleraVRadical_cubic guilleraRadical_pair_relation,
    pairEval_zero, yTwelfthSubSixteenVec, yParameterPrimeNumerator,
    yParameterSecondNumerator, pairEval_Y, pairEval_one] at h
  unfold guilleraYSecond guilleraVPrime guilleraVSecond pairFractionEval
  unfold weberParameterPrime weberParameterSecond
  have hdy : (ySecondDenominator : ℂ) ≠ 0 := by
    norm_num [ySecondDenominator]
  have hdv : (vPrimeDenominator : ℂ) ≠ 0 := by
    norm_num [vPrimeDenominator]
  have hddv : (vSecondDenominator : ℂ) ≠ 0 := by
    norm_num [vSecondDenominator]
  have hy := v₀_twelfth_sub_sixteen_ne_zero
  field_simp [hdy, hdv, hddv, hy]
  push_cast at h
  ring_nf at h ⊢
  linear_combination h

end CM163Certificate
