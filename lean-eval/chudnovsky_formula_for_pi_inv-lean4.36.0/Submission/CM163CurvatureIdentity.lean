import Submission.CM163CurvatureCoefficients

set_option warningAsError false

noncomputable section

open Complex UpperHalfPlane

namespace CM163Certificate

local notation "D" => Derivative.normalizedDerivOfComplex
local notation "Jₘ" => _root_.modularJ
local notation "k₀" => (alphaK : ℂ)
local notation "δ₀" => (((1 - 2 * guilleraAlpha : ℝ) : ℂ))

def cmCurvature : ℂ :=
  (cmATwo * cmBOne - cmAOne * cmBTwo) / cmBOne ^ 3

theorem alphaK_ne_zero : k₀ ≠ 0 := by
  norm_num [alphaK]

theorem cmBOne_ne_zero : cmBOne ≠ 0 := by
  rw [cmBOne_alpha]
  exact div_ne_zero
    (mul_ne_zero guillera_alpha_delta_cast_ne_zero
      guilleraBetaPrime_ne_zero)
    (mul_ne_zero (by norm_num) (pow_ne_zero 2 alphaK_ne_zero))

theorem cmDB_ne_zero : D cmB tau163 ≠ 0 := by
  change D Jₘ tau163 ≠ 0
  exact round7_DJ_ne_zero tau163_high

theorem cmDU_ne_zero : D cmU tau163 ≠ 0 := by
  intro hU
  have h := cmB_first_derivative_tau163
  rw [hU, mul_zero] at h
  exact cmDB_ne_zero h

theorem cmCurvature_eq_derivative_cross :
    cmCurvature =
      (D (D cmA) tau163 * D cmB tau163 -
        D cmA tau163 * D (D cmB) tau163) /
          (D cmB tau163) ^ 3 := by
  rw [cmA_first_derivative_tau163, cmB_first_derivative_tau163,
    cmA_second_derivative_tau163, cmB_second_derivative_tau163]
  unfold cmCurvature
  field_simp [cmBOne_ne_zero, cmDU_ne_zero]
  ring

theorem cmCurvature_modular :
    cmCurvature =
      (cmLambda ^ 2 - cmLambda) *
          D (D cmB) tau163 / (D cmB tau163) ^ 2 +
        cmNu / D cmB tau163 := by
  rw [cmCurvature_eq_derivative_cross,
    cmA_first_modular, cmA_second_modular]
  field_simp [cmDB_ne_zero]
  ring

theorem cmLambda_multiplier :
    cmLambda = -41 * guilleraMultiplier ^ 2 := by
  have hs : (((Real.sqrt 163 : ℝ) : ℂ) ^ 2) = 163 := by
    exact_mod_cast sqrt163_sq
  unfold cmLambda guilleraMultiplier
  rw [coe_tau163]
  field_simp
  ring_nf
  rw [Complex.I_sq, hs]
  ring

theorem cmLambda_derivative_ratio :
    cmLambda = -guilleraAlphaPrime / guilleraBetaPrime := by
  rw [cmLambda_multiplier, guilleraMultiplier_squared_derivatives]
  field_simp [guilleraBetaPrime_ne_zero]

theorem cmLambda_ne_zero : cmLambda ≠ 0 := by
  rw [cmLambda_multiplier]
  exact mul_ne_zero (by norm_num) (pow_ne_zero 2 guilleraMultiplier_ne_zero)

theorem cmLambda_sub_one_ne_zero : cmLambda - 1 ≠ 0 := by
  have hs : (((Real.sqrt 163 : ℝ) : ℂ) ^ 2) = 163 := by
    exact_mod_cast sqrt163_sq
  have hvalue : cmLambda =
      (-81 + Complex.I * Real.sqrt 163) / 82 := by
    unfold cmLambda
    rw [coe_tau163]
    field_simp
    ring_nf
    rw [Complex.I_sq, hs]
    ring
  intro h
  have him := congrArg Complex.im h
  rw [hvalue] at him
  norm_num [Complex.div_im, Complex.mul_im] at him

theorem cmLambda_sq_sub_ne_zero : cmLambda ^ 2 - cmLambda ≠ 0 := by
  rw [show cmLambda ^ 2 - cmLambda =
      cmLambda * (cmLambda - 1) by ring]
  exact mul_ne_zero cmLambda_ne_zero cmLambda_sub_one_ne_zero

theorem tau163_square_sub_41 :
    (tau163 : ℂ) ^ 2 - 41 =
      Complex.I * Real.sqrt 163 * (tau163 : ℂ) := by
  have hs : (((Real.sqrt 163 : ℝ) : ℂ) ^ 2) = 163 := by
    exact_mod_cast sqrt163_sq
  rw [coe_tau163]
  field_simp
  ring_nf
  rw [Complex.I_sq, hs]
  ring

theorem cmAnomaly_cancellation :
    cmNu / (cmLambda ^ 2 - cmLambda) =
      -1 / (2 * ((Real.pi * tau163.im : ℝ) : ℂ)) := by
  have hp : (Real.pi : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
  have hs : ((Real.sqrt 163 : ℝ) : ℂ) ≠ 0 := by
    exact_mod_cast sqrt163_pos.ne'
  have ht := tau163_ne_zero
  have hfactor : cmLambda ^ 2 - cmLambda =
      (tau163 : ℂ) ^ 2 * ((tau163 : ℂ) ^ 2 - 41) / 41 ^ 2 := by
    unfold cmLambda
    ring
  rw [hfactor, tau163_square_sub_41, tau163_im]
  unfold cmNu
  field_simp [hp, hs, ht, Complex.I_ne_zero]
  rw [Complex.I_sq]
  push_cast
  ring

end CM163Certificate
