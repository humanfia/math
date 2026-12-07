import Submission.CM163CurvatureIdentity

set_option warningAsError false

noncomputable section

namespace CM163Certificate

local notation "Jₘ" => _root_.modularJ
local notation "k₀" => (alphaK : ℂ)
local notation "δ₀" => (((1 - 2 * guilleraAlpha : ℝ) : ℂ))
local notation "s₀" => (((Real.sqrt 163 : ℝ) : ℂ))

theorem modularJ_tau163_alphaK :
    Jₘ tau163 = 1 / (4 * k₀) := by
  rw [← round7_modularJ_eq, modularJ_tau163_value]
  norm_num [alphaK]

theorem guilleraAlphaPrime_add_BetaPrime_ne_zero :
    guilleraAlphaPrime + guilleraBetaPrime ≠ 0 := by
  intro hsum
  apply cmLambda_sq_sub_ne_zero
  rw [cmLambda_derivative_ratio]
  have hrewrite : guilleraAlphaPrime = -guilleraBetaPrime := by
    linear_combination hsum
  rw [hrewrite]
  field_simp [guilleraBetaPrime_ne_zero]
  ring

theorem modularJ_tau163_sub_one_term :
    Jₘ tau163 / (2 * (Jₘ tau163 - 1)) = 1 / (2 * δ₀ ^ 2) := by
  rw [modularJ_tau163_alphaK]
  have hjsub : 1 / (4 * k₀) - 1 = δ₀ ^ 2 / (4 * k₀) := by
    rw [alpha_delta_square]
    norm_num [alphaK]
  rw [hjsub]
  norm_num [alphaK]
  field_simp [alphaK_ne_zero, guillera_alpha_delta_cast_ne_zero]

def cmHolomorphicCoefficient : ℂ :=
  Jₘ tau163 / (cmLambda ^ 2 - cmLambda) * cmCurvature -
    1 / 2 - Jₘ tau163 / (2 * (Jₘ tau163 - 1))

theorem cmCurvature_alpha_formula :
    cmCurvature =
      8 * k₀ * (k₀ + δ₀ ^ 2) / δ₀ ^ 2 *
          (guilleraAlphaPrime / guilleraBetaPrime) *
          (guilleraAlphaPrime / guilleraBetaPrime + 1) +
        4 * k₀ ^ 2 / δ₀ *
          (guilleraAlphaPrime * guilleraBetaSecond -
            guilleraAlphaSecond * guilleraBetaPrime) /
          guilleraBetaPrime ^ 3 := by
  unfold cmCurvature
  rw [cmAOne_alpha, cmBOne_alpha, cmATwo_alpha, cmBTwo_alpha]
  field_simp [alphaK_ne_zero, guillera_alpha_delta_cast_ne_zero,
    guilleraBetaPrime_ne_zero]
  ring

theorem cmHolomorphicCoefficient_alpha :
    cmHolomorphicCoefficient =
      1 + k₀ / δ₀ *
        (guilleraAlphaPrime * guilleraBetaSecond -
          guilleraAlphaSecond * guilleraBetaPrime) /
        (guilleraAlphaPrime * guilleraBetaPrime *
          (guilleraAlphaPrime + guilleraBetaPrime)) := by
  unfold cmHolomorphicCoefficient
  rw [modularJ_tau163_sub_one_term, modularJ_tau163_alphaK,
    cmLambda_derivative_ratio,
    cmCurvature_alpha_formula,
    alpha_delta_square]
  have hδ' : (((1 - guilleraAlpha * 2 : ℝ) : ℂ)) ≠ 0 := by
    simpa only [mul_comm] using guillera_alpha_delta_cast_ne_zero
  have h1 : (1 : ℂ) - 4 * k₀ ≠ 0 := by
    rw [← alpha_delta_square]
    exact pow_ne_zero 2 guillera_alpha_delta_cast_ne_zero
  norm_num [alphaK]
  field_simp [alphaK_ne_zero, guillera_alpha_delta_cast_ne_zero,
    hδ', h1,
    guilleraAlphaPrime_ne_zero, guilleraBetaPrime_ne_zero,
    guilleraAlphaPrime_add_BetaPrime_ne_zero]
  field_simp [alphaK_ne_zero, hδ', h1]
  ring

theorem sqrt163_multiplier_identity :
    s₀ = 41 * guilleraMultiplier + 1 / guilleraMultiplier := by
  have hs : s₀ ^ 2 = 163 := by
    exact_mod_cast sqrt163_sq
  have hmul : s₀ * guilleraMultiplier =
      1 + 41 * guilleraMultiplier ^ 2 := by
    unfold guilleraMultiplier
    field_simp
    ring_nf
    rw [Complex.I_sq, hs]
    ring
  field_simp [guilleraMultiplier_ne_zero]
  linear_combination hmul

theorem multiplier_plus_inverse :
    guilleraMultiplier + 1 / (41 * guilleraMultiplier) = s₀ / 41 := by
  have h := sqrt163_multiplier_identity
  have hm := guilleraMultiplier_ne_zero
  field_simp [hm]
  rw [show guilleraMultiplier * s₀ = s₀ * guilleraMultiplier by ring,
    h]
  field_simp [hm]

theorem alpha_sub_beta_cast :
    (guilleraAlpha : ℂ) - guilleraBeta = -δ₀ := by
  unfold guilleraBeta
  push_cast
  ring

theorem guilleraMultiplierPrime_ratio_simplified :
    guilleraMultiplierPrime / guilleraAlphaPrime =
      -s₀ * δ₀ / (82 * k₀) +
        guilleraMultiplier / (2 * guilleraAlphaPrime) *
          (guilleraAlphaSecond / guilleraAlphaPrime -
            guilleraBetaSecond / guilleraBetaPrime) := by
  rw [guilleraMultiplierPrime_formula, multiplier_plus_inverse,
    alpha_sub_beta_cast, ← alphaK_cast_eq_product]
  ring

theorem alphaPrime_multiplier_relation :
    guilleraAlphaPrime =
      41 * guilleraMultiplier ^ 2 * guilleraBetaPrime := by
  have h := guilleraMultiplier_squared_derivatives
  have hb := guilleraBetaPrime_ne_zero
  field_simp [hb] at h
  rw [← h]
  ring

theorem cmHolomorphicCoefficient_eq_guilleraRatio :
    cmHolomorphicCoefficient = guilleraA / guilleraB := by
  rw [cmHolomorphicCoefficient_alpha]
  unfold guilleraA guilleraB
  have hfac :
      -2 * (guilleraAlpha : ℂ) * guilleraBeta * 41 = -2 * k₀ * 41 := by
    rw [alphaK_cast_eq_product]
    ring
  rw [hfac, guilleraMultiplierPrime_ratio_simplified,
    alphaPrime_multiplier_relation, sqrt163_multiplier_identity]
  have hs : s₀ ≠ 0 := by exact_mod_cast sqrt163_pos.ne'
  have hsum : 41 * guilleraMultiplier ^ 2 + 1 ≠ 0 := by
    have heq : 41 * guilleraMultiplier ^ 2 + 1 =
        s₀ * guilleraMultiplier := by
      have h := sqrt163_multiplier_identity
      field_simp [guilleraMultiplier_ne_zero] at h
      exact h.symm
    rw [heq]
    exact mul_ne_zero hs guilleraMultiplier_ne_zero
  have hden :
      guilleraMultiplier ^ 2 * δ₀ * 41 + δ₀ ≠ 0 := by
    rw [show guilleraMultiplier ^ 2 * δ₀ * 41 + δ₀ =
        δ₀ * (41 * guilleraMultiplier ^ 2 + 1) by ring]
    exact mul_ne_zero guillera_alpha_delta_cast_ne_zero hsum
  have hδ' : (((1 - guilleraAlpha * 2 : ℝ) : ℂ)) ≠ 0 := by
    simpa only [mul_comm] using guillera_alpha_delta_cast_ne_zero
  have hδc : 1 - (guilleraAlpha : ℂ) * 2 ≠ 0 := by
    have h := hδ'
    push_cast at h
    exact h
  have hden' :
      guilleraMultiplier ^ 2 * (((1 - guilleraAlpha * 2 : ℝ) : ℂ)) * 41 +
          (((1 - guilleraAlpha * 2 : ℝ) : ℂ)) ≠ 0 := by
    rw [show guilleraMultiplier ^ 2 * (((1 - guilleraAlpha * 2 : ℝ) : ℂ)) * 41 +
        (((1 - guilleraAlpha * 2 : ℝ) : ℂ)) =
      (((1 - guilleraAlpha * 2 : ℝ) : ℂ)) *
        (41 * guilleraMultiplier ^ 2 + 1) by ring]
    exact mul_ne_zero hδ' hsum
  norm_num [alphaK]
  field_simp [alphaK_ne_zero, guillera_alpha_delta_cast_ne_zero,
    hδ', guilleraMultiplier_ne_zero, guilleraBetaPrime_ne_zero,
    hsum, hden, hden']
  field_simp [alphaK_ne_zero, guillera_alpha_delta_cast_ne_zero,
    hδ', guilleraMultiplier_ne_zero, guilleraBetaPrime_ne_zero,
    hsum, hden, hden']
  apply mul_left_cancel₀ hδc
  field_simp [hδc]
  ring

end CM163Certificate
