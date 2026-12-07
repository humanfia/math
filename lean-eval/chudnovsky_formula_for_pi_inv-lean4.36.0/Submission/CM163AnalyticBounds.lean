import Submission.CM163Bounds

set_option warningAsError false

noncomputable section

open Complex
open scoped Real

namespace CM163Certificate

open Degree41Analytic Degree41TaylorKernel WeberSystemCertificate

theorem norm_halfQ_tau163 : ‖halfQ tau163‖ = cmHalfNome := by
  rw [halfQ_tau163, norm_mul, norm_I, one_mul, norm_real,
    Real.norm_of_nonneg cmHalfNome_pos.le]

theorem oddProduct_cm163_sub_one_norm_lt :
    ‖oddProduct (halfQ tau163) - 1‖ < (1 : ℝ) / 65536 := by
  have ht : ‖halfQ tau163‖ ≤ (1 / 2 : ℝ) := by
    rw [norm_halfQ_tau163]
    exact (cmHalfNome_lt_two_pow_neg_eighteen.trans (by norm_num)).le
  have htail := oddTailFrom_norm_sub_one_le 0 (halfQ tau163) ht
  have hclose : ‖oddProduct (halfQ tau163) - 1‖ ≤
      4 * ‖halfQ tau163‖ := by
    simpa [oddProduct, oddTailFrom] using htail
  calc
    ‖oddProduct (halfQ tau163) - 1‖ ≤ 4 * ‖halfQ tau163‖ := hclose
    _ = 4 * cmHalfNome := by rw [norm_halfQ_tau163]
    _ < 4 * (((2 : ℝ) ^ 18)⁻¹) :=
      mul_lt_mul_of_pos_left cmHalfNome_lt_two_pow_neg_eighteen (by norm_num)
    _ = (1 : ℝ) / 65536 := by norm_num

theorem oddProduct_cm163_sq_sub_one_norm_lt :
    ‖oddProduct (halfQ tau163) ^ 2 - 1‖ < (1 : ℝ) / 20000 := by
  let O := oddProduct (halfQ tau163)
  have hsub : ‖O - 1‖ < (1 : ℝ) / 65536 := by
    simpa [O] using oddProduct_cm163_sub_one_norm_lt
  have hO : ‖O‖ < 1 + (1 : ℝ) / 65536 := by
    calc
      ‖O‖ = ‖(O - 1) + 1‖ := by ring_nf
      _ ≤ ‖O - 1‖ + ‖(1 : ℂ)‖ := norm_add_le _ _
      _ < (1 : ℝ) / 65536 + 1 := by simpa using add_lt_add_right hsub 1
      _ = 1 + (1 : ℝ) / 65536 := by ring
  have hplus : ‖O + 1‖ < 2 + (1 : ℝ) / 65536 := by
    calc
      ‖O + 1‖ ≤ ‖O‖ + ‖(1 : ℂ)‖ := norm_add_le _ _
      _ < (1 + (1 : ℝ) / 65536) + 1 := by
        simpa using add_lt_add_right hO 1
      _ = 2 + (1 : ℝ) / 65536 := by ring
  rw [show O ^ 2 - 1 = (O - 1) * (O + 1) by ring, norm_mul]
  calc
    ‖O - 1‖ * ‖O + 1‖ ≤
        ((1 : ℝ) / 65536) * (2 + (1 : ℝ) / 65536) :=
      mul_le_mul hsub.le hplus.le (norm_nonneg _) (by norm_num)
    _ < (1 : ℝ) / 20000 := by norm_num

theorem guilleraVLeading_norm_lt_seven : ‖guilleraVLeading‖ < 7 := by
  have hrepos : 0 < guilleraVLeading.re :=
    (by norm_num : (0 : ℝ) < 202 / 100).trans guilleraVLeading_re_bounds.1
  have himneg : guilleraVLeading.im < 0 :=
    guilleraVLeading_im_bounds.2.trans (by norm_num)
  calc
    ‖guilleraVLeading‖ ≤
        |guilleraVLeading.re| + |guilleraVLeading.im| :=
      Complex.norm_le_abs_re_add_abs_im _
    _ = guilleraVLeading.re - guilleraVLeading.im := by
      rw [abs_of_pos hrepos, abs_of_neg himneg]
      ring
    _ < (205 : ℝ) / 100 - (-494 : ℝ) / 100 := by
      linarith [guilleraVLeading_re_bounds.2, guilleraVLeading_im_bounds.1]
    _ < 7 := by norm_num

theorem guilleraVAnalytic_sub_leading_norm_lt :
    ‖guilleraVAnalytic - guilleraVLeading‖ < (1 : ℝ) / 1000 := by
  rw [guilleraVAnalytic_product]
  rw [show guilleraVLeading * oddProduct (halfQ tau163) ^ 2 -
      guilleraVLeading = guilleraVLeading *
        (oddProduct (halfQ tau163) ^ 2 - 1) by ring, norm_mul]
  calc
    ‖guilleraVLeading‖ *
        ‖oddProduct (halfQ tau163) ^ 2 - 1‖ ≤
      7 * ((1 : ℝ) / 20000) :=
        mul_le_mul guilleraVLeading_norm_lt_seven.le
          oddProduct_cm163_sq_sub_one_norm_lt.le (norm_nonneg _) (by norm_num)
    _ < (1 : ℝ) / 1000 := by norm_num

theorem guilleraVAnalytic_rectangle :
    (2 : ℝ) < guilleraVAnalytic.re ∧
      guilleraVAnalytic.re < (21 : ℝ) / 10 ∧
      (-5 : ℝ) < guilleraVAnalytic.im ∧
      guilleraVAnalytic.im < (-24 : ℝ) / 5 := by
  have hre := Complex.abs_re_le_norm
    (guilleraVAnalytic - guilleraVLeading)
  have him := Complex.abs_im_le_norm
    (guilleraVAnalytic - guilleraVLeading)
  have hnorm := guilleraVAnalytic_sub_leading_norm_lt
  have hre' : |guilleraVAnalytic.re - guilleraVLeading.re| <
      (1 : ℝ) / 1000 := by
    exact lt_of_le_of_lt (by simpa using hre) hnorm
  have him' : |guilleraVAnalytic.im - guilleraVLeading.im| <
      (1 : ℝ) / 1000 := by
    exact lt_of_le_of_lt (by simpa using him) hnorm
  constructor
  · linarith [guilleraVLeading_re_bounds.1, (abs_lt.mp hre').1]
  constructor
  · linarith [guilleraVLeading_re_bounds.2, (abs_lt.mp hre').2]
  constructor
  · linarith [guilleraVLeading_im_bounds.1, (abs_lt.mp him').1]
  · linarith [guilleraVLeading_im_bounds.2, (abs_lt.mp him').2]

theorem exp_neg_pi_sqrt163_div_twelve_eq :
    Real.exp (-Real.pi * Real.sqrt 163 / 12) = (cmAmplitude ^ 2)⁻¹ := by
  rw [cmAmplitude, ← Real.exp_nat_mul, ← Real.exp_neg]
  congr 1
  ring

theorem exp_neg_pi_sqrt163_div_twelve_mul_amplitude_sq :
    Real.exp (-Real.pi * Real.sqrt 163 / 12) * cmAmplitude ^ 2 = 1 := by
  rw [exp_neg_pi_sqrt163_div_twelve_eq]
  exact inv_mul_cancel₀ (ne_of_gt (sq_pos_of_pos (Real.exp_pos _)))

theorem exp_neg_pi_sqrt163_div_twelve_bounds :
    (10000 : ℝ) / 284089 < Real.exp (-Real.pi * Real.sqrt 163 / 12) ∧
      Real.exp (-Real.pi * Real.sqrt 163 / 12) < (10000 : ℝ) / 281961 := by
  let e := Real.exp (-Real.pi * Real.sqrt 163 / 12)
  have he : 0 < e := Real.exp_pos _
  have hid : e * cmAmplitude ^ 2 = 1 := by
    simpa [e] using exp_neg_pi_sqrt163_div_twelve_mul_amplitude_sq
  have hlo2 : cmAmplitude ^ 2 < ((533 : ℝ) / 100) ^ 2 :=
    pow_lt_pow_left₀ cmAmplitude_upper (Real.exp_pos _).le (by norm_num)
  have hhi2 : ((531 : ℝ) / 100) ^ 2 < cmAmplitude ^ 2 :=
    pow_lt_pow_left₀ cmAmplitude_lower (by norm_num) (by norm_num)
  constructor
  · have hmul := mul_lt_mul_of_pos_left hlo2 he
    rw [hid] at hmul
    change (10000 : ℝ) / 284089 < e
    norm_num at hmul ⊢
    nlinarith
  · have hmul := mul_lt_mul_of_pos_left hhi2 he
    rw [hid] at hmul
    change e < (10000 : ℝ) / 281961
    norm_num at hmul ⊢
    nlinarith

theorem exp_neg_pi_sqrt163_div_twelve_lt :
    Real.exp (-Real.pi * Real.sqrt 163 / 12) < (4 : ℝ) / 100 := by
  let e := Real.exp (-Real.pi * Real.sqrt 163 / 12)
  have he : 0 < e := Real.exp_pos _
  have ha : (531 : ℝ) / 100 < cmAmplitude := cmAmplitude_lower
  have ha2 : ((531 : ℝ) / 100) ^ 2 < cmAmplitude ^ 2 := by
    nlinarith [Real.exp_pos (Real.pi * Real.sqrt 163 / 24)]
  have hid : e * cmAmplitude ^ 2 = 1 := by
    rw [show e = (cmAmplitude ^ 2)⁻¹ by
      simpa [e] using exp_neg_pi_sqrt163_div_twelve_eq]
    exact inv_mul_cancel₀ (ne_of_gt (sq_pos_of_pos (Real.exp_pos _)))
  have hmul := mul_lt_mul_of_pos_left ha2 he
  rw [hid] at hmul
  change e < (4 : ℝ) / 100
  norm_num at hmul ⊢
  nlinarith

theorem plusProduct_cm163_norm_lt :
    ‖plusProduct (-(cmNome : ℝ))‖ < (11 : ℝ) / 10 := by
  have hq : ‖(-(cmNome : ℝ) : ℂ)‖ ≤ (1 / 2 : ℝ) := by
    rw [norm_neg, norm_real, Real.norm_of_nonneg cmNome_pos.le]
    exact (cmNome_lt_two_pow_neg_thirty_six.trans (by norm_num)).le
  have hclose := plusProduct_sub_one_norm_le (-(cmNome : ℝ) : ℂ) hq
  calc
    ‖plusProduct (-(cmNome : ℝ))‖ =
        ‖(plusProduct (-(cmNome : ℝ)) - 1) + 1‖ := by ring_nf
    _ ≤ ‖plusProduct (-(cmNome : ℝ)) - 1‖ + ‖(1 : ℂ)‖ :=
      norm_add_le _ _
    _ ≤ 4 * ‖(-(cmNome : ℝ) : ℂ)‖ + 1 := by
      exact add_le_add hclose (by norm_num)
    _ < (11 : ℝ) / 10 := by
      rw [norm_neg, norm_real, Real.norm_of_nonneg cmNome_pos.le]
      nlinarith [cmNome_lt_two_pow_neg_thirty_six]

theorem plusProduct_cm163_re_bounds :
    (999999999 : ℝ) / 1000000000 <
        (plusProduct (-(cmNome : ℝ))).re ∧
      (plusProduct (-(cmNome : ℝ))).re <
        (1000000001 : ℝ) / 1000000000 := by
  have hq : ‖(-(cmNome : ℝ) : ℂ)‖ ≤ (1 / 2 : ℝ) := by
    rw [norm_neg, norm_real, Real.norm_of_nonneg cmNome_pos.le]
    exact (cmNome_lt_two_pow_neg_thirty_six.trans (by norm_num)).le
  have hclose := plusProduct_sub_one_norm_le (-(cmNome : ℝ) : ℂ) hq
  have hsmall : 4 * ‖(-(cmNome : ℝ) : ℂ)‖ <
      (1 : ℝ) / 1000000000 := by
    rw [norm_neg, norm_real, Real.norm_of_nonneg cmNome_pos.le]
    nlinarith [cmNome_lt_two_pow_neg_thirty_six]
  have hre := Complex.abs_re_le_norm
    (plusProduct (-(cmNome : ℝ)) - 1)
  have habs : |(plusProduct (-(cmNome : ℝ))).re - 1| <
      (1 : ℝ) / 1000000000 := by
    exact lt_of_le_of_lt (hre.trans hclose) hsmall
  constructor <;> nlinarith [(abs_lt.mp habs).1, (abs_lt.mp habs).2]

theorem guilleraUAnalytic_re_formula :
    guilleraUAnalytic.re =
      -2 * Real.exp (-Real.pi * Real.sqrt 163 / 12) *
        (plusProduct (-(cmNome : ℝ))).re ^ 2 := by
  rw [guilleraUAnalytic_product, qParam_tau163_eq_neg_cmNome,
    guilleraULeading_closed]
  simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
    zero_mul, sub_zero, pow_two]
  rw [plusProduct_neg_cmNome_real]
  ring

theorem guilleraUAnalytic_sharp_bounds :
    (-71 : ℝ) / 1000 < guilleraUAnalytic.re ∧
      guilleraUAnalytic.re < (-70 : ℝ) / 1000 := by
  let e := Real.exp (-Real.pi * Real.sqrt 163 / 12)
  let p := (plusProduct (-(cmNome : ℝ))).re
  have he := exp_neg_pi_sqrt163_div_twelve_bounds
  have hp := plusProduct_cm163_re_bounds
  have helo : (10000 : ℝ) / 284089 < e := by simpa [e] using he.1
  have hehi : e < (10000 : ℝ) / 281961 := by simpa [e] using he.2
  have hp0 : 0 < p := by
    exact (by norm_num : (0 : ℝ) < (999999999 : ℝ) / 1000000000).trans hp.1
  have hp2lo : ((999999999 : ℝ) / 1000000000) ^ 2 < p ^ 2 := by
    exact pow_lt_pow_left₀ hp.1 (by norm_num) (by norm_num)
  have hp2hi : p ^ 2 < ((1000000001 : ℝ) / 1000000000) ^ 2 := by
    exact pow_lt_pow_left₀ hp.2 hp0.le (by norm_num)
  have hmlo : (7 : ℝ) / 100 < 2 * e * p ^ 2 := by
    have hprod :
        2 * ((10000 : ℝ) / 284089) *
            (((999999999 : ℝ) / 1000000000) ^ 2) <
          2 * e * p ^ 2 :=
      mul_lt_mul'' (mul_lt_mul_of_pos_left helo (by norm_num)) hp2lo
        (by norm_num) (by positivity)
    exact (by norm_num : (7 : ℝ) / 100 <
      2 * ((10000 : ℝ) / 284089) *
        (((999999999 : ℝ) / 1000000000) ^ 2)).trans hprod
  have hmhi : 2 * e * p ^ 2 < (71 : ℝ) / 1000 := by
    have hprod : 2 * e * p ^ 2 <
        2 * ((10000 : ℝ) / 281961) *
          (((1000000001 : ℝ) / 1000000000) ^ 2) :=
      mul_lt_mul'' (mul_lt_mul_of_pos_left hehi (by norm_num)) hp2hi
        (mul_pos two_pos (Real.exp_pos _)).le (sq_nonneg p)
    exact hprod.trans (by norm_num)
  rw [guilleraUAnalytic_re_formula]
  dsimp only [e, p] at hmlo hmhi
  constructor <;> linarith

theorem guilleraUAnalytic_norm_lt_tenth :
    ‖guilleraUAnalytic‖ < (1 : ℝ) / 10 := by
  rw [guilleraUAnalytic_product, qParam_tau163_eq_neg_cmNome,
    guilleraULeading_closed, norm_mul, norm_pow, norm_real]
  have he := exp_neg_pi_sqrt163_div_twelve_lt
  have hp := plusProduct_cm163_norm_lt
  have hp2 : ‖plusProduct (-(cmNome : ℝ))‖ ^ 2 <
      ((11 : ℝ) / 10) ^ 2 :=
    pow_lt_pow_left₀ hp (norm_nonneg _) (by norm_num)
  rw [Real.norm_eq_abs,
    abs_of_neg (mul_neg_of_neg_of_pos (by norm_num) (Real.exp_pos _))]
  have hprod :
      (2 * Real.exp (-Real.pi * Real.sqrt 163 / 12)) *
          ‖plusProduct (-(cmNome : ℝ))‖ ^ 2 <
        (2 * ((4 : ℝ) / 100)) * (((11 : ℝ) / 10) ^ 2) := by
    gcongr
  have hnum : (2 * ((4 : ℝ) / 100)) * (((11 : ℝ) / 10) ^ 2) <
      (1 : ℝ) / 10 := by norm_num
  nlinarith [hprod.trans hnum]

theorem guilleraUAnalytic_rectangle :
    (-1 : ℝ) / 10 < guilleraUAnalytic.re ∧
      guilleraUAnalytic.re < 0 ∧ guilleraUAnalytic.im = 0 := by
  have hre := Complex.abs_re_le_norm guilleraUAnalytic
  constructor
  · have habs : |guilleraUAnalytic.re| < (1 : ℝ) / 10 :=
      hre.trans_lt guilleraUAnalytic_norm_lt_tenth
    simpa only [neg_div] using (abs_lt.mp habs).1
  exact ⟨guilleraUAnalytic_re_neg, guilleraUAnalytic_im⟩

end CM163Certificate
