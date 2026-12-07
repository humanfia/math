import Submission.CM163Products

set_option warningAsError false

noncomputable section

open Complex
open scoped ComplexConjugate Real

namespace CM163Certificate

open Degree41Analytic Degree41TaylorKernel WeberSystemCertificate

def guilleraVLeading : ℂ :=
  (weberPhase ^ 4 * weberLead tau163) ^ 2

def guilleraULeading : ℂ :=
  (weberPhase ^ 13 * weberF2Lead tau163) ^ 2

theorem guilleraVAnalytic_product :
    guilleraVAnalytic = guilleraVLeading * oddProduct (halfQ tau163) ^ 2 := by
  simp only [guilleraVAnalytic, guilleraState, stateValue, phaseExponent,
    kindValue]
  norm_num
  rw [weberF_eq_weberLead_mul_oddProduct]
  unfold guilleraVLeading
  ring

theorem guilleraUAnalytic_product :
    guilleraUAnalytic = guilleraULeading *
      plusProduct (Function.Periodic.qParam 1 tau163) ^ 2 := by
  rw [guilleraUAnalytic_eq_f2_state_sq]
  simp only [stateValue, phaseExponent, kindValue]
  norm_num
  rw [weberF2_eq_lead_mul_plusProduct]
  rw [coe_tau163]
  unfold guilleraULeading
  ring

theorem weberF2Lead_eq_exp (z : UpperHalfPlane) :
    weberF2Lead z = weberSqrtTwo *
      Complex.exp (Real.pi * Complex.I * (z : ℂ) / 12) := by
  unfold weberF2Lead Function.Periodic.qParam
  rw [div_eq_mul_inv, ← Complex.exp_neg, mul_assoc,
    ← Complex.exp_add]
  congr 2
  simp only [coe_twicePoint, twiceArg]
  norm_num
  ring

theorem guilleraULeading_closed :
    guilleraULeading =
      ((-2 * Real.exp (-Real.pi * Real.sqrt 163 / 12) : ℝ) : ℂ) := by
  rw [guilleraULeading, weberF2Lead_eq_exp]
  unfold weberPhase
  rw [show
      (Complex.exp (-Real.pi * Complex.I / 24) ^ 13 *
          (weberSqrtTwo *
            Complex.exp (Real.pi * Complex.I * (tau163 : ℂ) / 12))) ^ 2 =
        weberSqrtTwo ^ 2 *
          Complex.exp (26 * (-Real.pi * Complex.I / 24) +
            2 * (Real.pi * Complex.I * (tau163 : ℂ) / 12)) by
    rw [mul_pow, mul_pow, ← pow_mul, ← Complex.exp_nat_mul,
      ← Complex.exp_nat_mul]
    rw [show
        Complex.exp ((13 * 2 : Nat) * (-Real.pi * Complex.I / 24)) *
            (weberSqrtTwo ^ 2 *
              Complex.exp ((2 : Nat) *
                (Real.pi * Complex.I * (tau163 : ℂ) / 12))) =
          weberSqrtTwo ^ 2 *
            (Complex.exp ((13 * 2 : Nat) * (-Real.pi * Complex.I / 24)) *
              Complex.exp ((2 : Nat) *
                (Real.pi * Complex.I * (tau163 : ℂ) / 12))) by ring,
      ← Complex.exp_add]
    congr 1]
  rw [weberSqrtTwo_sq]
  have hexponent :
      26 * (-Real.pi * Complex.I / 24) +
          2 * (Real.pi * Complex.I * (tau163 : ℂ) / 12) =
        ((-Real.pi * Real.sqrt 163 / 12 : ℝ) : ℂ) -
          Real.pi * Complex.I := by
    rw [coe_tau163]
    apply Complex.ext
    · simp [Complex.mul_re]
      ring
    · simp [Complex.mul_im]
      ring
  rw [hexponent, sub_eq_add_neg, Complex.exp_add,
    ← Complex.ofReal_exp, Complex.exp_neg_pi_mul_I]
  push_cast
  ring

theorem guilleraVLeading_closed :
    guilleraVLeading =
      ((Real.exp (Real.pi * Real.sqrt 163 / 24) : ℝ) : ℂ) *
        ((Real.sin (Real.pi / 8) : ℝ) -
          (Real.cos (Real.pi / 8) : ℝ) * Complex.I) := by
  unfold guilleraVLeading weberPhase weberLead
  rw [show
      (Complex.exp (-Real.pi * Complex.I / 24) ^ 4 *
          Complex.exp (-Real.pi * Complex.I * (tau163 : ℂ) / 24)) ^ 2 =
        Complex.exp (8 * (-Real.pi * Complex.I / 24) +
          2 * (-Real.pi * Complex.I * (tau163 : ℂ) / 24)) by
    rw [mul_pow, ← pow_mul, ← Complex.exp_nat_mul,
      ← Complex.exp_nat_mul, ← Complex.exp_add]
    congr 1]
  have hexponent :
      8 * (-Real.pi * Complex.I / 24) +
          2 * (-Real.pi * Complex.I * (tau163 : ℂ) / 24) =
        ((Real.pi * Real.sqrt 163 / 24 : ℝ) : ℂ) -
          (3 * Real.pi / 8) * Complex.I := by
    rw [coe_tau163]
    apply Complex.ext
    · simp [Complex.mul_re]
      ring
    · simp [Complex.mul_im]
      ring
  rw [hexponent, sub_eq_add_neg, Complex.exp_add,
    ← Complex.ofReal_exp]
  rw [show -(3 * (Real.pi : ℂ) / 8 * Complex.I) =
      ((-(3 * Real.pi / 8) : ℝ) : ℂ) * Complex.I by
    push_cast
    ring,
    Complex.exp_ofReal_mul_I]
  simp only [Real.cos_neg, Real.sin_neg]
  rw [show 3 * Real.pi / 8 = Real.pi / 2 - Real.pi / 8 by ring,
    Real.cos_pi_div_two_sub, Real.sin_pi_div_two_sub]
  push_cast
  ring

theorem plusProduct_conj (q : ℂ) (hq : ‖q‖ < 1) :
    plusProduct (conj q) = conj (plusProduct q) := by
  have hm := multipliable_plus_terms hq
  have hmap := hm.map_tprod Complex.conjAe Complex.continuous_conj
  calc
    plusProduct (conj q) =
        ∏' n : Nat, Complex.conjAe (1 + q ^ (n + 1)) := by
      apply tprod_congr
      intro n
      simp
    _ = Complex.conjAe (plusProduct q) := by
      exact hmap.symm
    _ = conj (plusProduct q) := rfl

theorem plusProduct_neg_cmNome_real :
    (plusProduct (-(cmNome : ℝ))).im = 0 := by
  have hnorm : ‖(-(cmNome : ℝ) : ℂ)‖ < 1 := by
    rw [norm_neg, norm_real, Real.norm_of_nonneg cmNome_pos.le]
    exact cmNome_lt_two_pow_neg_thirty_six.trans (by norm_num)
  have hconj := plusProduct_conj (-(cmNome : ℝ) : ℂ) hnorm
  have hfixed : conj (-(cmNome : ℝ) : ℂ) = -(cmNome : ℝ) := by simp
  rw [hfixed] at hconj
  have him := congrArg Complex.im hconj
  change (plusProduct (-(cmNome : ℝ))).im =
      -(plusProduct (-(cmNome : ℝ))).im at him
  linarith

theorem plusProduct_neg_cmNome_re_pos :
    0 < (plusProduct (-(cmNome : ℝ))).re := by
  have hnorm : ‖(-(cmNome : ℝ) : ℂ)‖ ≤ (1 / 2 : ℝ) := by
    rw [norm_neg, norm_real, Real.norm_of_nonneg cmNome_pos.le]
    exact (cmNome_lt_two_pow_neg_thirty_six.trans (by norm_num)).le
  have hclose := plusProduct_sub_one_norm_le (-(cmNome : ℝ) : ℂ) hnorm
  have hre : |(plusProduct (-(cmNome : ℝ))).re - 1| ≤
      ‖plusProduct (-(cmNome : ℝ)) - 1‖ := by
    simpa using Complex.abs_re_le_norm
      (plusProduct (-(cmNome : ℝ)) - 1)
  have hsmall : 4 * ‖(-(cmNome : ℝ) : ℂ)‖ < 1 := by
    rw [norm_neg, norm_real, Real.norm_of_nonneg cmNome_pos.le]
    nlinarith [cmNome_lt_two_pow_neg_thirty_six]
  have habs : |(plusProduct (-(cmNome : ℝ))).re - 1| < 1 :=
    lt_of_le_of_lt (hre.trans hclose) hsmall
  linarith [(abs_lt.mp habs).1]

theorem guilleraUAnalytic_im : guilleraUAnalytic.im = 0 := by
  rw [guilleraUAnalytic_product, qParam_tau163_eq_neg_cmNome,
    guilleraULeading_closed]
  have hp2im : (plusProduct (-(cmNome : ℝ)) ^ 2).im = 0 := by
    rw [pow_two, Complex.mul_im, plusProduct_neg_cmNome_real]
    ring
  simp only [Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
    zero_mul]
  rw [hp2im]
  ring

theorem guilleraUAnalytic_re_neg : guilleraUAnalytic.re < 0 := by
  rw [guilleraUAnalytic_product, qParam_tau163_eq_neg_cmNome,
    guilleraULeading_closed]
  have hp := plusProduct_neg_cmNome_re_pos
  have him := plusProduct_neg_cmNome_real
  have hp2re : (plusProduct (-(cmNome : ℝ)) ^ 2).re =
      (plusProduct (-(cmNome : ℝ))).re ^ 2 := by
    rw [pow_two, Complex.mul_re, him]
    ring
  simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
    zero_mul, sub_zero]
  rw [hp2re]
  exact mul_neg_of_neg_of_pos (mul_neg_of_neg_of_pos (by norm_num)
    (Real.exp_pos _)) (sq_pos_of_pos hp)

end CM163Certificate
