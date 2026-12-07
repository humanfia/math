import Submission.CM163Leading

set_option warningAsError false

noncomputable section

open Complex Finset
open scoped Real

namespace CM163Certificate

open Degree41Analytic Degree41TaylorKernel WeberSystemCertificate

def cmAmplitude : ℝ := Real.exp (Real.pi * Real.sqrt 163 / 24)

theorem sqrt163_lower_decimal : (12767 : ℝ) / 1000 < Real.sqrt 163 := by
  have hs0 := Real.sqrt_nonneg (163 : ℝ)
  have hs2 := sqrt163_sq
  nlinarith

theorem sqrt163_upper_decimal : Real.sqrt 163 < (12768 : ℝ) / 1000 := by
  have hs0 := Real.sqrt_nonneg (163 : ℝ)
  have hs2 := sqrt163_sq
  nlinarith

theorem cmExponent_bounds :
    (80215061 : ℝ) / 48000000 < Real.pi * Real.sqrt 163 / 24 ∧
      Real.pi * Real.sqrt 163 / 24 < (522291 : ℝ) / 312500 := by
  constructor
  · have hp := Real.pi_gt_d4
    norm_num at hp
    have hs := sqrt163_lower_decimal
    have hmul : (6283 : ℝ) / 2000 * ((12767 : ℝ) / 1000) <
        Real.pi * Real.sqrt 163 :=
      mul_lt_mul hp hs.le (by norm_num) (Real.pi_pos.le)
    nlinarith
  · have hp := Real.pi_lt_d4
    norm_num at hp
    have hs := sqrt163_upper_decimal
    have hspos : 0 < Real.sqrt 163 := Real.sqrt_pos.2 (by norm_num)
    have hfirst : Real.pi * Real.sqrt 163 <
        (3927 : ℝ) / 1250 * Real.sqrt 163 :=
      mul_lt_mul_of_pos_right hp hspos
    have hsecond : (3927 : ℝ) / 1250 * Real.sqrt 163 <
        (3927 : ℝ) / 1250 * ((12768 : ℝ) / 1000) :=
      mul_lt_mul_of_pos_left hs (by norm_num)
    have hmul : Real.pi * Real.sqrt 163 <
        (3927 : ℝ) / 1250 * ((12768 : ℝ) / 1000) :=
      hfirst.trans hsecond
    nlinarith

theorem cmAmplitude_lower : (531 : ℝ) / 100 < cmAmplitude := by
  let a : ℝ := Real.pi * Real.sqrt 163 / 24
  let x0 : ℝ := (80215061 : ℝ) / 48000000 - 1
  have hx0 : 0 ≤ x0 := by norm_num [x0]
  have hax : x0 < a - 1 := by
    dsimp [a, x0]
    linarith [cmExponent_bounds.1]
  have hseries := Real.sum_le_exp_of_nonneg hx0 5
  have hexpmono : Real.exp x0 < Real.exp (a - 1) :=
    Real.exp_lt_exp.mpr hax
  have h1 := Real.exp_one_gt_d9
  norm_num at h1
  have hsumpos : 0 <
      (∑ m ∈ Finset.range 5, x0 ^ m / m.factorial) := by
    norm_num [x0, Finset.sum_range_succ, Nat.factorial]
  have hprod :
      ((27182818283 : ℝ) / 10000000000) *
          (∑ m ∈ Finset.range 5, x0 ^ m / m.factorial) <
        Real.exp 1 * Real.exp (a - 1) := by
    exact (mul_lt_mul_of_pos_right h1 hsumpos).trans
      (mul_lt_mul_of_pos_left (hseries.trans_lt hexpmono) (Real.exp_pos _))
  calc
    (531 : ℝ) / 100 <
        ((27182818283 : ℝ) / 10000000000) *
          (∑ m ∈ Finset.range 5, x0 ^ m / m.factorial) := by
      norm_num [x0, Finset.sum_range_succ, Nat.factorial]
    _ < Real.exp 1 * Real.exp (a - 1) := hprod
    _ = Real.exp (1 + (a - 1)) := (Real.exp_add _ _).symm
    _ = Real.exp a := by ring_nf
    _ = cmAmplitude := by rfl

theorem cmAmplitude_upper : cmAmplitude < (533 : ℝ) / 100 := by
  let a : ℝ := Real.pi * Real.sqrt 163 / 24
  let x1 : ℝ := (522291 : ℝ) / 312500 - 1
  have hx10 : 0 ≤ x1 := by norm_num [x1]
  have hx11 : x1 ≤ 1 := by norm_num [x1]
  have hax : a - 1 < x1 := by
    dsimp [a, x1]
    linarith [cmExponent_bounds.2]
  have hbound := Real.exp_bound' hx10 hx11 (n := 5) (by norm_num)
  have hexpmono : Real.exp (a - 1) < Real.exp x1 :=
    Real.exp_lt_exp.mpr hax
  have h1 := Real.exp_one_lt_d9
  norm_num at h1
  have hbound' : Real.exp x1 ≤
      ((∑ m ∈ Finset.range 5, x1 ^ m / m.factorial) +
        x1 ^ 5 * ((5 : ℝ) + 1) / ((Nat.factorial 5 : ℝ) * 5)) := by
    simpa using hbound
  have hprod : Real.exp 1 * Real.exp (a - 1) <
      ((13591409143 : ℝ) / 5000000000) *
        ((∑ m ∈ Finset.range 5, x1 ^ m / m.factorial) +
          x1 ^ 5 * ((5 : ℝ) + 1) / ((Nat.factorial 5 : ℝ) * 5)) := by
    exact (mul_lt_mul_of_pos_right h1 (Real.exp_pos _)).trans
      (mul_lt_mul_of_pos_left (hexpmono.trans_le hbound')
        (by norm_num : (0 : ℝ) < (13591409143 : ℝ) / 5000000000))
  calc
    cmAmplitude = Real.exp a := by rfl
    _ = Real.exp (1 + (a - 1)) := by ring_nf
    _ = Real.exp 1 * Real.exp (a - 1) := Real.exp_add _ _
    _ < ((13591409143 : ℝ) / 5000000000) *
        ((∑ m ∈ Finset.range 5, x1 ^ m / m.factorial) +
          x1 ^ 5 * ((5 : ℝ) + 1) / ((Nat.factorial 5 : ℝ) * 5)) := hprod
    _ < (533 : ℝ) / 100 := by
      norm_num [x1, Finset.sum_range_succ, Nat.factorial]

theorem sin_pi_div_eight_bounds :
    (382 : ℝ) / 1000 < Real.sin (Real.pi / 8) ∧
      Real.sin (Real.pi / 8) < (383 : ℝ) / 1000 := by
  rw [Real.sin_pi_div_eight]
  have hs2lo : (1414 : ℝ) / 1000 < Real.sqrt 2 := by
    nlinarith [Real.sqrt_nonneg (2 : ℝ),
      Real.sq_sqrt (show (0 : ℝ) ≤ 2 by norm_num)]
  have hs2hi : Real.sqrt 2 < (1415 : ℝ) / 1000 := by
    nlinarith [Real.sqrt_nonneg (2 : ℝ),
      Real.sq_sqrt (show (0 : ℝ) ≤ 2 by norm_num)]
  have hr0 : 0 ≤ Real.sqrt (2 - Real.sqrt 2) := Real.sqrt_nonneg _
  have hrad : 0 ≤ 2 - Real.sqrt 2 := by
    nlinarith [Real.sqrt_nonneg (2 : ℝ),
      Real.sq_sqrt (show (0 : ℝ) ≤ 2 by norm_num)]
  have hr2 := Real.sq_sqrt hrad
  constructor <;> nlinarith

theorem cos_pi_div_eight_bounds :
    (923 : ℝ) / 1000 < Real.cos (Real.pi / 8) ∧
      Real.cos (Real.pi / 8) < (925 : ℝ) / 1000 := by
  rw [Real.cos_pi_div_eight]
  have hs2lo : (1414 : ℝ) / 1000 < Real.sqrt 2 := by
    nlinarith [Real.sqrt_nonneg (2 : ℝ),
      Real.sq_sqrt (show (0 : ℝ) ≤ 2 by norm_num)]
  have hs2hi : Real.sqrt 2 < (1415 : ℝ) / 1000 := by
    nlinarith [Real.sqrt_nonneg (2 : ℝ),
      Real.sq_sqrt (show (0 : ℝ) ≤ 2 by norm_num)]
  have hr0 : 0 ≤ Real.sqrt (2 + Real.sqrt 2) := Real.sqrt_nonneg _
  have hrad : 0 ≤ 2 + Real.sqrt 2 := by positivity
  have hr2 := Real.sq_sqrt hrad
  constructor <;> nlinarith

theorem guilleraVLeading_re_bounds :
    (202 : ℝ) / 100 < guilleraVLeading.re ∧
      guilleraVLeading.re < (205 : ℝ) / 100 := by
  rw [guilleraVLeading_closed]
  simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
    Complex.sub_re, Complex.mul_re, Complex.I_re, Complex.I_im,
    mul_zero, mul_one, sub_zero, zero_mul]
  constructor
  · have h1 : (531 : ℝ) / 100 * ((382 : ℝ) / 1000) <
        cmAmplitude * ((382 : ℝ) / 1000) :=
      mul_lt_mul_of_pos_right cmAmplitude_lower (by norm_num)
    have h2 : cmAmplitude * ((382 : ℝ) / 1000) <
        cmAmplitude * Real.sin (Real.pi / 8) :=
      mul_lt_mul_of_pos_left sin_pi_div_eight_bounds.1 (Real.exp_pos _)
    simpa [cmAmplitude] using (show (202 : ℝ) / 100 <
        cmAmplitude * Real.sin (Real.pi / 8) by
      exact (by norm_num : (202 : ℝ) / 100 <
        (531 : ℝ) / 100 * ((382 : ℝ) / 1000)).trans (h1.trans h2))
  · have h1 : cmAmplitude * Real.sin (Real.pi / 8) <
        (533 : ℝ) / 100 * Real.sin (Real.pi / 8) :=
      mul_lt_mul_of_pos_right cmAmplitude_upper
        (sin_pi_div_eight_bounds.1.trans' (by norm_num))
    have h2 : (533 : ℝ) / 100 * Real.sin (Real.pi / 8) <
        (533 : ℝ) / 100 * ((383 : ℝ) / 1000) :=
      mul_lt_mul_of_pos_left sin_pi_div_eight_bounds.2 (by norm_num)
    simpa [cmAmplitude] using (h1.trans h2).trans (by norm_num)

theorem guilleraVLeading_im_bounds :
    (-494 : ℝ) / 100 < guilleraVLeading.im ∧
      guilleraVLeading.im < (-489 : ℝ) / 100 := by
  rw [guilleraVLeading_closed]
  simp only [Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
    Complex.sub_im, Complex.mul_im, Complex.I_re, Complex.I_im,
    mul_zero, mul_one, zero_mul]
  constructor
  · have h1 : cmAmplitude * Real.cos (Real.pi / 8) <
        (533 : ℝ) / 100 * Real.cos (Real.pi / 8) :=
      mul_lt_mul_of_pos_right cmAmplitude_upper
        (cos_pi_div_eight_bounds.1.trans' (by norm_num))
    have h2 : (533 : ℝ) / 100 * Real.cos (Real.pi / 8) <
        (533 : ℝ) / 100 * ((925 : ℝ) / 1000) :=
      mul_lt_mul_of_pos_left cos_pi_div_eight_bounds.2 (by norm_num)
    have h := h1.trans h2
    dsimp [cmAmplitude] at h ⊢
    nlinarith
  · have h1 : (531 : ℝ) / 100 * ((923 : ℝ) / 1000) <
        cmAmplitude * ((923 : ℝ) / 1000) :=
      mul_lt_mul_of_pos_right cmAmplitude_lower (by norm_num)
    have h2 : cmAmplitude * ((923 : ℝ) / 1000) <
        cmAmplitude * Real.cos (Real.pi / 8) :=
      mul_lt_mul_of_pos_left cos_pi_div_eight_bounds.1 (Real.exp_pos _)
    have h := h1.trans h2
    dsimp [cmAmplitude] at h ⊢
    nlinarith

end CM163Certificate
