import Submission.CM163HolomorphicCoefficient

set_option warningAsError false

noncomputable section

open Complex UpperHalfPlane

namespace CM163Certificate

local notation "D" => Derivative.normalizedDerivOfComplex
local notation "Jₘ" => _root_.modularJ

theorem cmCurvatureExpression_eq_holomorphic :
    Jₘ tau163 * D (D cmB) tau163 / (D cmB tau163) ^ 2 - 1 / 2 -
        Jₘ tau163 / (2 * (Jₘ tau163 - 1)) -
      Jₘ tau163 /
        (2 * ((Real.pi * tau163.im : ℝ) : ℂ) * D cmB tau163) =
      cmHolomorphicCoefficient := by
  have hL := cmLambda_sq_sub_ne_zero
  have hL' : -cmLambda + cmLambda ^ 2 ≠ 0 := by
    rw [show -cmLambda + cmLambda ^ 2 =
      cmLambda ^ 2 - cmLambda by ring]
    exact hL
  have hLcancel :
      (-cmLambda + cmLambda ^ 2) *
          (-cmLambda + cmLambda ^ 2)⁻¹ = 1 :=
    mul_inv_cancel₀ hL'
  have hD := cmDB_ne_zero
  have hp : (Real.pi : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
  have him : ((tau163.im : ℝ) : ℂ) ≠ 0 := by
    exact_mod_cast tau163.im_pos.ne'
  have hNu : cmNu =
      -(cmLambda ^ 2 - cmLambda) /
        (2 * ((Real.pi * tau163.im : ℝ) : ℂ)) := by
    calc
      cmNu = (cmLambda ^ 2 - cmLambda) * cmNu /
          (cmLambda ^ 2 - cmLambda) :=
        (mul_div_cancel_left₀ cmNu hL).symm
      _ = (cmLambda ^ 2 - cmLambda) *
          (cmNu / (cmLambda ^ 2 - cmLambda)) := by ring
      _ = (cmLambda ^ 2 - cmLambda) *
          (-1 / (2 * ((Real.pi * tau163.im : ℝ) : ℂ))) := by
        rw [cmAnomaly_cancellation]
      _ = _ := by ring
  have hexpand :
      Jₘ tau163 / (cmLambda ^ 2 - cmLambda) *
          ((cmLambda ^ 2 - cmLambda) * D (D cmB) tau163 /
              (D cmB tau163) ^ 2 + cmNu / D cmB tau163) =
        Jₘ tau163 * D (D cmB) tau163 / (D cmB tau163) ^ 2 +
          Jₘ tau163 * cmNu /
            ((cmLambda ^ 2 - cmLambda) * D cmB tau163) := by
    field_simp [hL, hD]
    linear_combination
      Jₘ tau163 * D (D cmB) tau163 * hLcancel
  have hterm :
      Jₘ tau163 * cmNu /
          ((cmLambda ^ 2 - cmLambda) * D cmB tau163) =
        -Jₘ tau163 /
          (2 * ((Real.pi * tau163.im : ℝ) : ℂ) * D cmB tau163) := by
    rw [hNu]
    field_simp [hL, hD, hp, him]
    linear_combination -Jₘ tau163 * hLcancel
  unfold cmHolomorphicCoefficient
  rw [cmCurvature_modular]
  rw [hexpand, hterm]
  ring

theorem one_sub_s2_tau163_div_six :
    (1 - _root_.s2 tau163) / 6 =
      (13591409 : ℂ) / 545140134 := by
  have hcurv := one_sub_s2_div_six_eq_curvature tau163_high
  have hbridge := cmCurvatureExpression_eq_holomorphic
  change
    Jₘ tau163 * D (D cmB) tau163 / (D cmB tau163) ^ 2 - 1 / 2 -
        Jₘ tau163 / (2 * (Jₘ tau163 - 1)) -
      Jₘ tau163 /
        (2 * ((Real.pi * tau163.im : ℝ) : ℂ) * D cmB tau163) =
      cmHolomorphicCoefficient at hbridge
  simpa only [cmB] using hcurv.trans
    (hbridge.trans
      (cmHolomorphicCoefficient_eq_guilleraRatio.trans guilleraA_div_B))

theorem s2_tau163_value :
    _root_.s2 tau163 = (77265280 : ℂ) / 90856689 := by
  have h := one_sub_s2_tau163_div_six
  calc
    _root_.s2 tau163 =
        1 - 6 * ((1 - _root_.s2 tau163) / 6) := by
      field_simp
      ring
    _ = 1 - 6 * ((13591409 : ℂ) / 545140134) := by rw [h]
    _ = (77265280 : ℂ) / 90856689 := by norm_num

end CM163Certificate
