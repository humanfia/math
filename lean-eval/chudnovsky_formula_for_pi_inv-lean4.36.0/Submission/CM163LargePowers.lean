import Submission.CM163LargeBase

set_option warningAsError false

noncomputable section

open Complex

namespace CM163Certificate

theorem largeV_fourth_re : (guilleraVAnalytic ^ 4).re = largeR4 := by
  dsimp [largeR4, largeA, largeB, largeR, largeY]
  norm_num [pow_succ, Complex.mul_re]
  ring

theorem largeV_fourth_im : (guilleraVAnalytic ^ 4).im = largeI4 := by
  dsimp [largeI4, largeA, largeB, largeR, largeY]
  norm_num [pow_succ, Complex.mul_im]
  ring

theorem largeV_eighth_re : (guilleraVAnalytic ^ 8).re = largeR8 := by
  rw [show guilleraVAnalytic ^ 8 =
    guilleraVAnalytic ^ 4 * guilleraVAnalytic ^ 4 by ring,
    Complex.mul_re, largeV_fourth_re, largeV_fourth_im]
  dsimp [largeR8]
  ring

theorem largeV_eighth_im : (guilleraVAnalytic ^ 8).im = largeI8 := by
  rw [show guilleraVAnalytic ^ 8 =
    guilleraVAnalytic ^ 4 * guilleraVAnalytic ^ 4 by ring,
    Complex.mul_im, largeV_fourth_re, largeV_fourth_im]
  dsimp [largeI8]
  ring

theorem guilleraUAnalytic_eq_ofReal_largeU :
    guilleraUAnalytic = (largeU : ℂ) := by
  apply Complex.ext
  · rfl
  · simpa [largeU] using guilleraUAnalytic_im

theorem largeU_fourth_re : (guilleraUAnalytic ^ 4).re = largeU ^ 4 := by
  rw [guilleraUAnalytic_eq_ofReal_largeU, ← Complex.ofReal_pow]
  rfl

theorem largeU_fourth_im : (guilleraUAnalytic ^ 4).im = 0 := by
  rw [guilleraUAnalytic_eq_ofReal_largeU, ← Complex.ofReal_pow]
  rfl

theorem largeU_eighth_re : (guilleraUAnalytic ^ 8).re = largeU ^ 8 := by
  rw [guilleraUAnalytic_eq_ofReal_largeU, ← Complex.ofReal_pow]
  rfl

theorem largeU_eighth_im : (guilleraUAnalytic ^ 8).im = 0 := by
  rw [guilleraUAnalytic_eq_ofReal_largeU, ← Complex.ofReal_pow]
  rfl

theorem largeW_re :
    largeW.re = largeU ^ 8 * largeR4 + largeU ^ 4 * largeR8 := by
  dsimp only [largeW]
  rw [Complex.add_re, Complex.mul_re, Complex.mul_re,
    largeU_eighth_re, largeU_eighth_im, largeU_fourth_re,
    largeU_fourth_im, largeV_fourth_re, largeV_fourth_im,
    largeV_eighth_re, largeV_eighth_im]
  ring

theorem largeW_im :
    largeW.im = largeU ^ 8 * largeI4 + largeU ^ 4 * largeI8 := by
  dsimp only [largeW]
  rw [Complex.add_im, Complex.mul_im, Complex.mul_im,
    largeU_eighth_re, largeU_eighth_im, largeU_fourth_re,
    largeU_fourth_im, largeV_fourth_re, largeV_fourth_im,
    largeV_eighth_re, largeV_eighth_im]
  ring

theorem largeU_eighth_mul_R4_lt_one : largeU ^ 8 * largeR4 < 1 := by
  have hnonneg : 0 ≤ largeU ^ 8 := by positivity
  have hRabs : |largeR4| < (96 : ℝ) :=
    abs_lt.2 ⟨largeR4_bounds.1, largeR4_bounds.2.trans (by norm_num)⟩
  have habs : |largeU ^ 8 * largeR4| < (1 : ℝ) / 10000000 := by
    rw [abs_mul, abs_of_nonneg hnonneg]
    have h1 : largeU ^ 8 * |largeR4| ≤
        ((1 : ℝ) / 1000000000) * |largeR4| :=
      mul_le_mul_of_nonneg_right largeU_eighth_upper.le (abs_nonneg _)
    have h2 : ((1 : ℝ) / 1000000000) * |largeR4| <
        ((1 : ℝ) / 1000000000) * 96 :=
      mul_lt_mul_of_pos_left hRabs (by norm_num)
    exact (h1.trans_lt h2).trans (by norm_num)
  exact ((le_abs_self _).trans_lt habs).trans (by norm_num)

theorem largeU_fourth_mul_R8_lt_neg_ten :
    largeU ^ 4 * largeR8 < (-10 : ℝ) := by
  have hpos : 0 < largeU ^ 4 := by linarith [largeU_fourth_lower]
  have h1 : largeU ^ 4 * largeR8 < largeU ^ 4 * (-500000) :=
    mul_lt_mul_of_pos_left largeR8_upper hpos
  have h2 : largeU ^ 4 * (-500000) <
      ((1 : ℝ) / 50000) * (-500000) :=
    mul_lt_mul_of_neg_right largeU_fourth_lower (by norm_num)
  have h := h1.trans h2
  norm_num at h ⊢
  exact h

theorem largeW_re_upper : largeW.re < (-9 : ℝ) := by
  rw [largeW_re]
  linarith [largeU_eighth_mul_R4_lt_one, largeU_fourth_mul_R8_lt_neg_ten]

theorem largeU_eighth_mul_I4_abs_lt :
    |largeU ^ 8 * largeI4| < (1 : ℝ) / 1000 := by
  have hnonneg : 0 ≤ largeU ^ 8 := by positivity
  have hIpos : 0 < largeI4 := (by norm_num : (0 : ℝ) < 714).trans largeI4_bounds.1
  rw [abs_mul, abs_of_nonneg hnonneg, abs_of_pos hIpos]
  have h1 : largeU ^ 8 * largeI4 <
      ((1 : ℝ) / 1000000000) * largeI4 :=
    mul_lt_mul_of_pos_right largeU_eighth_upper hIpos
  have h2 : ((1 : ℝ) / 1000000000) * largeI4 <
      ((1 : ℝ) / 1000000000) * 882 :=
    mul_lt_mul_of_pos_left largeI4_bounds.2 (by norm_num)
  exact (h1.trans h2).trans (by norm_num)

theorem largeU_fourth_mul_I8_abs_lt :
    |largeU ^ 4 * largeI8| < (51 : ℝ) / 10 := by
  rw [abs_mul, abs_of_nonneg (by positivity : 0 ≤ largeU ^ 4)]
  have h1 : largeU ^ 4 * |largeI8| ≤
      ((3 : ℝ) / 100000) * |largeI8| :=
    mul_le_mul_of_nonneg_right largeU_fourth_upper.le (abs_nonneg _)
  have h2 : ((3 : ℝ) / 100000) * |largeI8| <
      ((3 : ℝ) / 100000) * 170000 :=
    mul_lt_mul_of_pos_left largeI8_abs_upper (by norm_num)
  exact (h1.trans_lt h2).trans_eq (by norm_num)

theorem largeW_im_abs_upper : |largeW.im| < (6 : ℝ) := by
  rw [largeW_im]
  calc
    |largeU ^ 8 * largeI4 + largeU ^ 4 * largeI8| ≤
        |largeU ^ 8 * largeI4| + |largeU ^ 4 * largeI8| := abs_add_le _ _
    _ < (1 : ℝ) / 1000 + (51 : ℝ) / 10 :=
      add_lt_add largeU_eighth_mul_I4_abs_lt largeU_fourth_mul_I8_abs_lt
    _ < 6 := by norm_num

theorem guilleraVAnalytic_norm_lt_six : ‖guilleraVAnalytic‖ < (6 : ℝ) := by
  have hsquare := Complex.sq_norm guilleraVAnalytic
  rw [Complex.normSq_apply] at hsquare
  have hr2 : largeR ^ 2 < (441 : ℝ) / 100 := by
    have h := guilleraVAnalytic_rectangle.2.1
    have hp := guilleraVAnalytic_rectangle.1
    dsimp [largeR] at ⊢
    nlinarith
  have hy2 : largeY ^ 2 < (25 : ℝ) := by
    have hlo := guilleraVAnalytic_rectangle.2.2.1
    have hhi := guilleraVAnalytic_rectangle.2.2.2
    dsimp [largeY] at ⊢
    nlinarith
  have hsum : largeR ^ 2 + largeY ^ 2 < (36 : ℝ) := by linarith
  have hn := norm_nonneg guilleraVAnalytic
  dsimp [largeR, largeY] at hsum
  nlinarith only [hsquare, hsum, hn]

theorem largeZ_norm_upper : ‖largeZ‖ < (1 : ℝ) / 10 := by
  dsimp only [largeZ]
  rw [norm_mul, norm_pow, norm_pow]
  have huNorm : ‖guilleraUAnalytic‖ ^ 4 = largeU ^ 4 := by
    rw [show ‖guilleraUAnalytic‖ = -largeU by
      have hreal := Complex.abs_re_eq_norm.mpr guilleraUAnalytic_im
      change |largeU| = ‖guilleraUAnalytic‖ at hreal
      rw [abs_of_neg (by linarith [largeU_bounds.2] : largeU < 0)] at hreal
      exact hreal.symm]
    ring
  rw [huNorm]
  exact fourth_power_norm_product_lt_tenth largeU_fourth_upper
    guilleraVAnalytic_norm_lt_six

end CM163Certificate
