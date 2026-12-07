import Submission.CM163MultiplierKernel

set_option warningAsError false

noncomputable section

namespace CM163Certificate

local notation "u₀" => (guilleraURadical : ℂ)
local notation "v₀" => guilleraVRadical

theorem pairEval_discriminantElementVec :
    pairEval u₀ v₀ discriminantElementVec = cmDiscriminantElement := by
  rw [← discriminantExpressionVec_eq]
  simp only [discriminantExpressionVec,
    pairEval_mul guilleraVRadical_cubic guilleraRadical_pair_relation,
    pairEval_sub, pairEval_add, pairEval_scale, pairEval_X, pairEval_Y,
    pairEval_one, cmDiscriminantElement]
  push_cast
  ring

/-- The square-root branch selected by the oriented radical pair. -/
def guilleraMultiplier : ℂ :=
  ((Real.sqrt 163 : ℝ) : ℂ) / 82 - Complex.I / 82

theorem guilleraMultiplier_ne_zero : guilleraMultiplier ≠ 0 := by
  intro h
  have hi := congrArg Complex.im h
  norm_num [guilleraMultiplier] at hi

theorem guilleraMultiplier_squared :
    guilleraMultiplier ^ 2 =
      pairFractionEval u₀ v₀ multiplierSquaredNumerator
        multiplierSquaredDenominator := by
  have h := congrArg (pairEval u₀ v₀) multiplierSquaredVec_identity
  simp only [pairEval_scale, pairEval_add, pairEval_one,
    pairEval_discriminantElementVec] at h
  rw [cmDiscriminantElement_eq] at h
  have hs : (((Real.sqrt 163 : ℝ) : ℂ) ^ 2) = 163 := by
    exact_mod_cast sqrt163_sq
  have hm : guilleraMultiplier ^ 2 =
      ((1782 : ℂ) - 22 * Complex.I * Real.sqrt 163) / 73964 := by
    unfold guilleraMultiplier
    field_simp
    ring_nf
    rw [Complex.I_sq, hs]
    ring
  have hv : pairFractionEval u₀ v₀ multiplierSquaredNumerator
      multiplierSquaredDenominator =
      ((1782 : ℂ) - 22 * Complex.I * Real.sqrt 163) / 73964 := by
    unfold pairFractionEval
    calc
      pairEval u₀ v₀ multiplierSquaredNumerator /
          (multiplierSquaredDenominator : ℂ) =
          (2 * pairEval u₀ v₀ multiplierSquaredNumerator) / 73964 := by
            norm_num [multiplierSquaredDenominator]
            ring
      _ = ((1782 : ℂ) - 22 * Complex.I * Real.sqrt 163) / 73964 := by
        congr 1
        push_cast at h
        ring_nf at h ⊢
        exact h
  rw [hm, hv]

theorem guilleraMultiplier_over_sqrt :
    guilleraMultiplier / (Real.sqrt 163 : ℝ) =
      pairFractionEval u₀ v₀ multiplierOverSqrtNumerator
        multiplierOverSqrtDenominator := by
  have h := congrArg (pairEval u₀ v₀) multiplierOverSqrtVec_identity
  simp only [pairEval_scale, pairEval_add, pairEval_one,
    pairEval_discriminantElementVec] at h
  rw [cmDiscriminantElement_eq] at h
  have hs : (((Real.sqrt 163 : ℝ) : ℂ) ^ 2) = 163 := by
    exact_mod_cast sqrt163_sq
  have hs0 : ((Real.sqrt 163 : ℝ) : ℂ) ≠ 0 := by
    exact_mod_cast sqrt163_pos.ne'
  have hm : guilleraMultiplier / (Real.sqrt 163 : ℝ) =
      ((3586 : ℂ) - 22 * Complex.I * Real.sqrt 163) / 294052 := by
    unfold guilleraMultiplier
    field_simp [hs0]
    ring_nf
    rw [hs]
    ring
  have hv : pairFractionEval u₀ v₀ multiplierOverSqrtNumerator
      multiplierOverSqrtDenominator =
      ((3586 : ℂ) - 22 * Complex.I * Real.sqrt 163) / 294052 := by
    unfold pairFractionEval
    calc
      pairEval u₀ v₀ multiplierOverSqrtNumerator /
          (multiplierOverSqrtDenominator : ℂ) =
          (2 * pairEval u₀ v₀ multiplierOverSqrtNumerator) / 294052 := by
            norm_num [multiplierOverSqrtDenominator]
            ring
      _ = ((3586 : ℂ) - 22 * Complex.I * Real.sqrt 163) / 294052 := by
        congr 1
        push_cast at h
        ring_nf at h ⊢
        exact h
  rw [hm, hv]

theorem guilleraWPrime_ne_zero : guilleraWPrime ≠ 0 := by
  unfold guilleraWPrime pairFractionEval
  apply div_ne_zero
  · exact pairEval_ne_zero_of_inverse wPrimeNumerator
      wPrimeInverseNumerator (wPrimeDenominator * wPrimeInverseDenominator)
      wPrime_inverse_kernel (by
        norm_num [wPrimeDenominator, wPrimeInverseDenominator])
  · norm_num [wPrimeDenominator]

theorem guilleraYPrime_ne_zero : guilleraYPrime ≠ 0 := by
  unfold guilleraYPrime pairFractionEval
  apply div_ne_zero
  · exact pairEval_ne_zero_of_inverse yPrimeNumerator
      yPrimeInverseNumerator (yPrimeDenominator * yPrimeInverseDenominator)
      yPrime_inverse_kernel (by
        norm_num [yPrimeDenominator, yPrimeInverseDenominator])
  · norm_num [yPrimeDenominator]

theorem multiplierSquared_derivative_ratio :
    pairFractionEval u₀ v₀ multiplierSquaredNumerator
        multiplierSquaredDenominator * (41 * guilleraYPrime) +
      guilleraWPrime = 0 := by
  have h := congrArg (pairEval u₀ v₀)
    multiplierDerivativeRatioVec_eq_zero
  simp only [multiplierDerivativeRatioVec, pairEval_add,
    pairEval_scale,
    pairEval_mul guilleraVRadical_cubic guilleraRadical_pair_relation,
    pairEval_zero] at h
  unfold guilleraYPrime guilleraWPrime pairFractionEval
  have hm : (multiplierSquaredDenominator : ℂ) ≠ 0 := by
    norm_num [multiplierSquaredDenominator]
  have hy : (yPrimeDenominator : ℂ) ≠ 0 := by
    norm_num [yPrimeDenominator]
  have hw : (wPrimeDenominator : ℂ) ≠ 0 := by
    norm_num [wPrimeDenominator]
  field_simp [hm, hy, hw]
  push_cast at h ⊢
  ring_nf at h ⊢
  linear_combination h

theorem guilleraAlphaPrime_ne_zero : guilleraAlphaPrime ≠ 0 := by
  unfold guilleraAlphaPrime
  exact div_ne_zero (mul_ne_zero (by norm_num) guilleraWPrime_ne_zero)
    guillera_alpha_delta_cast_ne_zero

theorem guilleraBetaPrime_ne_zero : guilleraBetaPrime ≠ 0 := by
  unfold guilleraBetaPrime
  have hden : ((2 * guilleraAlpha - 1 : ℝ) : ℂ) ≠ 0 := by
    exact_mod_cast guillera_two_alpha_sub_one_ne_zero
  exact div_ne_zero (mul_ne_zero (by norm_num) guilleraYPrime_ne_zero) hden

theorem guilleraMultiplier_squared_derivatives :
    guilleraMultiplier ^ 2 =
      guilleraAlphaPrime / (41 * guilleraBetaPrime) := by
  rw [guilleraMultiplier_squared]
  have hratio := multiplierSquared_derivative_ratio
  unfold guilleraAlphaPrime guilleraBetaPrime
  have hdelta := guillera_alpha_delta_cast_ne_zero
  have hsign : ((2 * guilleraAlpha - 1 : ℝ) : ℂ) =
      -((1 - 2 * guilleraAlpha : ℝ) : ℂ) := by
    push_cast
    ring
  rw [hsign]
  have hy := guilleraYPrime_ne_zero
  field_simp [hdelta, hy]
  ring_nf at hratio ⊢
  linear_combination hratio

def guilleraMultiplierPrimeFactor : ℂ :=
  pairFractionEval u₀ v₀ multiplierPrimeFactorNumerator
    multiplierPrimeFactorDenominator

/-- The pointwise algebraic multiplier-prime value in Guillera's `u` orientation. -/
def guilleraMultiplierPrime : ℂ :=
  guilleraAlphaPrime * guilleraMultiplier *
    ((1 - 2 * guilleraAlpha : ℝ) : ℂ) *
      guilleraMultiplierPrimeFactor

def guilleraA : ℂ :=
  -2 * (guilleraAlpha : ℂ) * guilleraBeta * 41 *
    (guilleraMultiplierPrime / guilleraAlphaPrime)

def guilleraB : ℂ :=
  (Real.sqrt 163 : ℝ) * (1 - 2 * guilleraAlpha : ℝ)

theorem finalGuilleraRatio_certificate :
    (41 : ℂ) / (2 * 53360 ^ 3) * guilleraMultiplierPrimeFactor *
        pairFractionEval u₀ v₀ multiplierOverSqrtNumerator
          multiplierOverSqrtDenominator =
      (13591409 : ℂ) / 545140134 := by
  have h := congrArg (pairEval u₀ v₀) finalGuilleraRatioVec_eq_zero
  simp only [finalGuilleraRatioVec, pairEval_sub, pairEval_scale,
    pairEval_mul guilleraVRadical_cubic guilleraRadical_pair_relation,
    pairEval_one, pairEval_zero] at h
  unfold guilleraMultiplierPrimeFactor pairFractionEval
  have hg : (multiplierPrimeFactorDenominator : ℂ) ≠ 0 := by
    norm_num [multiplierPrimeFactorDenominator]
  have hm : (multiplierOverSqrtDenominator : ℂ) ≠ 0 := by
    norm_num [multiplierOverSqrtDenominator]
  field_simp [hg, hm]
  push_cast at h
  ring_nf at h ⊢
  linear_combination h

theorem guilleraA_div_B :
    guilleraA / guilleraB = (13591409 : ℂ) / 545140134 := by
  rw [← finalGuilleraRatio_certificate,
    ← guilleraMultiplier_over_sqrt]
  unfold guilleraA guilleraB guilleraMultiplierPrime
  have ha := guilleraAlphaPrime_ne_zero
  have hs : ((Real.sqrt 163 : ℝ) : ℂ) ≠ 0 := by
    exact_mod_cast sqrt163_pos.ne'
  have hd := guillera_alpha_delta_cast_ne_zero
  have hab : (guilleraAlpha : ℂ) * (guilleraBeta : ℂ) =
      -(1 : ℂ) / (4 * 53360 ^ 3) := by
    have hr := guillera_alpha_beta_product
    norm_num [guilleraAlphaProduct] at hr
    calc
      (guilleraAlpha : ℂ) * (guilleraBeta : ℂ) =
          ((guilleraAlpha * guilleraBeta : ℝ) : ℂ) := by push_cast; rfl
      _ = (-(1 : ℝ) / 607725492224000 : ℝ) := by rw [hr]; norm_num
      _ = -(1 : ℂ) / (4 * 53360 ^ 3) := by norm_num
  field_simp [ha, hs, hd]
  have habclear : (4 : ℂ) * 53360 ^ 3 * guilleraAlpha * guilleraBeta = -1 := by
    rw [show (4 : ℂ) * 53360 ^ 3 * guilleraAlpha * guilleraBeta =
      (4 * 53360 ^ 3) *
        ((guilleraAlpha : ℂ) * (guilleraBeta : ℂ)) by ring, hab]
    norm_num
  calc
    -(2 ^ 2 * (guilleraAlpha : ℂ) * guilleraBeta * guilleraMultiplier *
        guilleraMultiplierPrimeFactor * 53360 ^ 3) =
        -(((4 : ℂ) * 53360 ^ 3 * guilleraAlpha * guilleraBeta) *
          (guilleraMultiplier * guilleraMultiplierPrimeFactor)) := by ring
    _ = guilleraMultiplier * guilleraMultiplierPrimeFactor := by
      rw [habclear]
      ring

end CM163Certificate
