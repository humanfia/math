import Submission.CM163AlphaQuotient

set_option warningAsError false

noncomputable section

namespace CM163Certificate

local notation "u₀" => (guilleraURadical : ℂ)
local notation "v₀" => guilleraVRadical
local notation "a₀" => (guilleraAlpha : ℂ)

theorem guilleraAlpha_relation_complex :
    a₀ ^ 2 - a₀ + (alphaK : ℂ) = 0 := by
  have hp := guillera_alpha_beta_product
  norm_num [guilleraBeta, guilleraAlphaProduct] at hp
  have hr : guilleraAlpha ^ 2 - guilleraAlpha -
      (1 : ℝ) / 607725492224000 = 0 := by
    nlinarith [hp]
  have hc := congrArg (fun x : ℝ => (x : ℂ)) hr
  norm_num [alphaK] at hc ⊢
  exact hc

@[simp] theorem alphaQEval_zero :
    alphaQEval u₀ v₀ a₀ alphaQZero = 0 := by
  simp [alphaQEval, alphaQZero, qPairEval, qPairZero, qCubicEval,
    qCubicZero]

@[simp] theorem alphaQEval_one :
    alphaQEval u₀ v₀ a₀ alphaQOne = 1 := by
  simp [alphaQEval, alphaQOne, qPairEval, qPairOne, qPairZero,
    qCubicEval, qCubicOne, qCubicZero]

@[simp] theorem alphaQEval_var :
    alphaQEval u₀ v₀ a₀ alphaQVar = a₀ := by
  simp [alphaQEval, alphaQVar, qPairEval, qPairOne, qPairZero,
    qCubicEval, qCubicOne, qCubicZero]

theorem alphaQEval_ofPair (q : QPairVec) :
    alphaQEval u₀ v₀ a₀ (alphaQOfPair q) = qPairEval u₀ v₀ q := by
  simp [alphaQEval, alphaQOfPair, qPairEval, qPairZero,
    qCubicEval, qCubicZero]

theorem alphaQEval_mul_CM (p q : AlphaQVec) :
    alphaQEval u₀ v₀ a₀ (alphaQMul p q) =
      alphaQEval u₀ v₀ a₀ p * alphaQEval u₀ v₀ a₀ q := by
  exact alphaQEval_mul guilleraVRadical_cubic
    guilleraRadical_pair_relation guilleraAlpha_relation_complex p q

theorem alphaK_cast_eq_product :
    (alphaK : ℂ) = (guilleraAlpha : ℂ) * guilleraBeta := by
  have hp := guillera_alpha_beta_product
  have hc := congrArg (fun x : ℝ => (x : ℂ)) hp
  norm_num [alphaK, guilleraAlphaProduct] at hc ⊢
  exact hc.symm

theorem alphaDeltaVec_eval :
    alphaQEval u₀ v₀ a₀ alphaDeltaVec =
      ((1 - 2 * guilleraAlpha : ℝ) : ℂ) := by
  simp only [alphaDeltaVec, alphaQEval_sub, alphaQEval_scale,
    alphaQEval_one, alphaQEval_var]
  push_cast
  ring

theorem alpha_delta_square :
    (((1 - 2 * guilleraAlpha : ℝ) : ℂ) ^ 2) =
      1 - 4 * (alphaK : ℂ) := by
  rw [alphaK_cast_eq_product]
  have hbeta : (guilleraBeta : ℂ) =
      1 - (guilleraAlpha : ℂ) := by
    change ((1 - guilleraAlpha : ℝ) : ℂ) =
      1 - (guilleraAlpha : ℂ)
    push_cast
    rfl
  rw [hbeta]
  push_cast
  ring

theorem alphaDeltaInverseVec_eval :
    alphaQEval u₀ v₀ a₀ alphaDeltaInverseVec =
      1 / ((1 - 2 * guilleraAlpha : ℝ) : ℂ) := by
  simp only [alphaDeltaInverseVec, alphaQEval_scale,
    alphaDeltaVec_eval]
  push_cast
  have hd := guillera_alpha_delta_cast_ne_zero
  have hs := alpha_delta_square
  push_cast at hd hs
  rw [← hs]
  field_simp [hd]

@[simp] theorem wPrimeQ_eval :
    qPairEval u₀ v₀ wPrimeQ = guilleraWPrime := by
  simp [wPrimeQ, guilleraWPrime, qPairEval_pairVecToQ]

@[simp] theorem wSecondQ_eval :
    qPairEval u₀ v₀ wSecondQ = guilleraWSecond := by
  simp [wSecondQ, guilleraWSecond, qPairEval_pairVecToQ]

@[simp] theorem yPrimeQ_eval :
    qPairEval u₀ v₀ yPrimeQ = guilleraYPrime := by
  simp [yPrimeQ, guilleraYPrime, qPairEval_pairVecToQ]

@[simp] theorem ySecondQ_eval :
    qPairEval u₀ v₀ ySecondQ = guilleraYSecond := by
  simp [ySecondQ, guilleraYSecond, qPairEval_pairVecToQ]

theorem alphaPrimeQ_eval :
    alphaQEval u₀ v₀ a₀ alphaPrimeQ = guilleraAlphaPrime := by
  simp only [alphaPrimeQ, alphaQEval_scale, alphaQEval_mul_CM,
    alphaQEval_ofPair, wPrimeQ_eval,
    alphaDeltaInverseVec_eval]
  unfold guilleraAlphaPrime
  ring

theorem betaPrimeQ_eval :
    alphaQEval u₀ v₀ a₀ betaPrimeQ = guilleraBetaPrime := by
  simp only [betaPrimeQ, alphaQEval_scale, alphaQEval_mul_CM,
    alphaQEval_ofPair, yPrimeQ_eval,
    alphaDeltaInverseVec_eval]
  unfold guilleraBetaPrime
  have hsign : ((2 * guilleraAlpha - 1 : ℝ) : ℂ) =
      -((1 - 2 * guilleraAlpha : ℝ) : ℂ) := by
    push_cast
    ring
  rw [hsign]
  ring

theorem alphaSecondQ_eval :
    alphaQEval u₀ v₀ a₀ alphaSecondQ = guilleraAlphaSecond := by
  simp only [alphaSecondQ, alphaQEval_mul_CM, alphaQEval_add,
    alphaQEval_scale, alphaQEval_ofPair, alphaPrimeQ_eval,
    wSecondQ_eval, alphaDeltaInverseVec_eval]
  unfold guilleraAlphaSecond
  ring

theorem betaSecondQ_eval :
    alphaQEval u₀ v₀ a₀ betaSecondQ = guilleraBetaSecond := by
  simp only [betaSecondQ, alphaQEval_neg, alphaQEval_mul_CM,
    alphaQEval_add, alphaQEval_scale, alphaQEval_ofPair,
    betaPrimeQ_eval, ySecondQ_eval,
    alphaDeltaInverseVec_eval]
  unfold guilleraBetaSecond
  have hsign : ((2 * guilleraAlpha - 1 : ℝ) : ℂ) =
      -((1 - 2 * guilleraAlpha : ℝ) : ℂ) := by
    push_cast
    ring
  rw [hsign]
  ring

theorem multiplierLogFactorQ_eval :
    alphaQEval u₀ v₀ a₀ multiplierLogFactorQ =
      ((1 - 2 * guilleraAlpha : ℝ) : ℂ) *
        guilleraMultiplierPrimeFactor := by
  simp only [multiplierLogFactorQ, alphaQEval_mul_CM,
    alphaDeltaVec_eval, alphaQEval_ofPair, multiplierPrimeFactorQ,
    qPairEval_pairVecToQ, guilleraMultiplierPrimeFactor]

theorem multiplierFormula_cleared_semantic :
    2 * (alphaK : ℂ) * guilleraAlphaPrime ^ 2 * guilleraBetaPrime *
        (((1 - 2 * guilleraAlpha : ℝ) : ℂ) *
          guilleraMultiplierPrimeFactor) =
      (alphaK : ℂ) *
          (guilleraAlphaSecond * guilleraBetaPrime -
            guilleraBetaSecond * guilleraAlphaPrime) +
        (guilleraAlphaPrime + guilleraBetaPrime) *
          (2 * (guilleraAlpha : ℂ) - 1) * guilleraAlphaPrime *
            guilleraBetaPrime := by
  have h := congrArg (alphaQEval u₀ v₀ a₀)
    multiplierFormulaCleared_kernel
  simp only [multiplierFormulaClearedLeft,
    multiplierFormulaClearedRight, alphaQEval_scale,
    alphaQEval_mul_CM, alphaQEval_add, alphaQEval_sub,
    alphaPrimeQ_eval, betaPrimeQ_eval, alphaSecondQ_eval,
    betaSecondQ_eval, multiplierLogFactorQ_eval,
    alphaQEval_var, alphaQEval_one] at h
  push_cast at h
  rw [show (((1 - 2 * guilleraAlpha : ℝ) : ℂ)) =
      1 - 2 * (guilleraAlpha : ℂ) by push_cast; rfl]
  ring_nf at h ⊢
  linear_combination h

theorem multiplierLogFactor_formula :
    ((1 - 2 * guilleraAlpha : ℝ) : ℂ) *
        guilleraMultiplierPrimeFactor =
      (1 / 2) * (1 + guilleraBetaPrime / guilleraAlphaPrime) *
          (2 * (guilleraAlpha : ℂ) - 1) /
            ((guilleraAlpha : ℂ) * guilleraBeta) +
        1 / (2 * guilleraAlphaPrime) *
          (guilleraAlphaSecond / guilleraAlphaPrime -
            guilleraBetaSecond / guilleraBetaPrime) := by
  have h := multiplierFormula_cleared_semantic
  have ha := guilleraAlphaPrime_ne_zero
  have hb := guilleraBetaPrime_ne_zero
  have hk : (alphaK : ℂ) ≠ 0 := by norm_num [alphaK]
  rw [← alphaK_cast_eq_product]
  field_simp [ha, hb, hk]
  ring_nf at h ⊢
  linear_combination h

theorem multiplier_inverse_term :
    1 / (41 * guilleraMultiplier) =
      guilleraMultiplier * guilleraBetaPrime / guilleraAlphaPrime := by
  have hs := guilleraMultiplier_squared_derivatives
  have hm := guilleraMultiplier_ne_zero
  have ha := guilleraAlphaPrime_ne_zero
  have hb := guilleraBetaPrime_ne_zero
  have hs' : 41 * guilleraMultiplier ^ 2 * guilleraBetaPrime =
      guilleraAlphaPrime := by
    rw [hs]
    field_simp [hb]
  field_simp [hm, ha]
  ring_nf at hs' ⊢
  exact hs'.symm

/-- Guillera's equation (9), with every divided quantity separately proved
nonzero. -/
theorem guilleraMultiplierPrime_formula :
    guilleraMultiplierPrime / guilleraAlphaPrime =
      (1 / 2) *
          (guilleraMultiplier + 1 / (41 * guilleraMultiplier)) *
          ((guilleraAlpha : ℂ) - guilleraBeta) /
            ((guilleraAlpha : ℂ) * guilleraBeta) +
        guilleraMultiplier / (2 * guilleraAlphaPrime) *
          (guilleraAlphaSecond / guilleraAlphaPrime -
            guilleraBetaSecond / guilleraBetaPrime) := by
  have hf := multiplierLogFactor_formula
  have ha := guilleraAlphaPrime_ne_zero
  have hbeta : (guilleraBeta : ℂ) = 1 - guilleraAlpha := by
    change ((1 - guilleraAlpha : ℝ) : ℂ) =
      1 - (guilleraAlpha : ℂ)
    push_cast
    rfl
  have hmprime : guilleraMultiplierPrime / guilleraAlphaPrime =
      guilleraMultiplier *
        (((1 - 2 * guilleraAlpha : ℝ) : ℂ) *
          guilleraMultiplierPrimeFactor) := by
    unfold guilleraMultiplierPrime
    field_simp [ha]
  rw [hmprime, hf, multiplier_inverse_term, hbeta]
  ring

end CM163Certificate
