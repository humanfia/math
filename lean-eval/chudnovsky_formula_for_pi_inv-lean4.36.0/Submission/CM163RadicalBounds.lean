import Submission.CM163AnalyticBounds
import Submission.CM163Radicals

set_option warningAsError false

noncomputable section

open Complex
open scoped Real

namespace CM163Certificate

def guilleraRealCubic (x : ℝ) : ℝ := x ^ 3 - 4 * x ^ 2 + 28 * x + 2

theorem guilleraURadical_real_cubic :
    guilleraRealCubic guilleraURadical = 0 := by
  have h := congrArg Complex.re guilleraURadical_cubic
  norm_num [guilleraRealCubic, guilleraCubic, pow_succ,
    Complex.mul_re] at h ⊢
  exact h

theorem guilleraRealCubic_dividedDifference_pos (a b : ℝ) :
    0 < b ^ 2 + b * a + a ^ 2 - 4 * b - 4 * a + 28 := by
  nlinarith [sq_nonneg (3 * (a + b) - 8), sq_nonneg (a - b)]

theorem guilleraRealCubic_strictMono : StrictMono guilleraRealCubic := by
  intro a b hab
  have hq := guilleraRealCubic_dividedDifference_pos a b
  have hfactor : guilleraRealCubic b - guilleraRealCubic a =
      (b - a) * (b ^ 2 + b * a + a ^ 2 - 4 * b - 4 * a + 28) := by
    unfold guilleraRealCubic
    ring
  have hdiff : 0 < guilleraRealCubic b - guilleraRealCubic a := by
    rw [hfactor]
    exact mul_pos (sub_pos.mpr hab) hq
  linarith

theorem guilleraURadical_bounds :
    (-71 : ℝ) / 1000 < guilleraURadical ∧
      guilleraURadical < (-70 : ℝ) / 1000 := by
  have hlo : guilleraRealCubic ((-71 : ℝ) / 1000) < 0 := by
    norm_num [guilleraRealCubic]
  have hhi : 0 < guilleraRealCubic ((-70 : ℝ) / 1000) := by
    norm_num [guilleraRealCubic]
  constructor
  · by_contra hn
    have hu : guilleraURadical ≤ (-71 : ℝ) / 1000 := le_of_not_gt hn
    have hmono := guilleraRealCubic_strictMono.monotone hu
    rw [guilleraURadical_real_cubic] at hmono
    linarith
  · by_contra hn
    have hu : (-70 : ℝ) / 1000 ≤ guilleraURadical := le_of_not_gt hn
    have hmono := guilleraRealCubic_strictMono.monotone hu
    rw [guilleraURadical_real_cubic] at hmono
    linarith

theorem guilleraURadical_eq_of_real_cubic {x : ℝ}
    (hx : guilleraRealCubic x = 0) : x = guilleraURadical := by
  rcases lt_trichotomy x guilleraURadical with h | h | h
  · have := guilleraRealCubic_strictMono h
    rw [hx, guilleraURadical_real_cubic] at this
    exact (lt_irrefl 0 this).elim
  · exact h
  · have := guilleraRealCubic_strictMono h
    rw [hx, guilleraURadical_real_cubic] at this
    exact (lt_irrefl 0 this).elim

theorem guilleraVRadical_im_ne_zero : guilleraVRadical.im ≠ 0 := by
  intro him
  have hcubic := congrArg Complex.re guilleraVRadical_cubic
  have hreal : guilleraRealCubic guilleraVRadical.re = 0 := by
    norm_num [guilleraRealCubic, guilleraCubic, pow_succ,
      Complex.mul_re, him] at hcubic ⊢
    exact hcubic
  have hre : guilleraVRadical.re = guilleraURadical :=
    guilleraURadical_eq_of_real_cubic hreal
  have hpair := congrArg Complex.re guilleraRadical_pair_relation
  have hzero : 3 * guilleraURadical ^ 2 - 8 * guilleraURadical + 28 = 0 := by
    norm_num [pow_succ, Complex.mul_re, hre, him] at hpair
    nlinarith
  have hpos := guilleraRealCubic_dividedDifference_pos
    guilleraURadical guilleraURadical
  nlinarith

theorem guilleraVRadical_re_eq :
    guilleraVRadical.re = (4 - guilleraURadical) / 2 := by
  have hpair := congrArg Complex.im guilleraRadical_pair_relation
  have hfactor : guilleraVRadical.im *
      (guilleraURadical + 2 * guilleraVRadical.re - 4) = 0 := by
    norm_num [pow_succ, Complex.mul_im] at hpair
    nlinarith
  rcases mul_eq_zero.mp hfactor with h | h
  · exact (guilleraVRadical_im_ne_zero h).elim
  · linarith

theorem guilleraVRadical_im_neg : guilleraVRadical.im < 0 := by
  have hs3lo : 0 < Real.sqrt 3 := Real.sqrt_pos.2 (by norm_num)
  have hs3hi : Real.sqrt 3 < 2 := by
    nlinarith [Real.sqrt_nonneg (3 : ℝ), sqrt3_sq]
  have hs163lo : (12 : ℝ) < Real.sqrt 163 := by
    nlinarith [Real.sqrt_nonneg (163 : ℝ), sqrt163_sq]
  have hscaled : 467 * Real.sqrt 3 < 99 * Real.sqrt 163 := by
    nlinarith
  have hcoef :
      467 * Real.sqrt 3 / 27744 - 33 * Real.sqrt 163 / 9248 < 0 := by
    linarith
  have hfirst :
      (467 * Real.sqrt 3 / 27744 - 33 * Real.sqrt 163 / 9248) *
          guilleraH ^ 2 < 0 :=
    mul_neg_of_neg_of_pos hcoef (sq_pos_of_pos guilleraH_pos)
  have hsecond : 0 < Real.sqrt 3 * guilleraH / 6 :=
    div_pos (mul_pos hs3lo guilleraH_pos) (by norm_num)
  simp only [guilleraVRadical, Complex.add_im, Complex.ofReal_re,
    Complex.ofReal_im,
    Complex.mul_im, Complex.I_re, Complex.I_im, mul_zero, mul_one, zero_add]
  linarith

theorem guilleraVRadical_im_sq :
    guilleraVRadical.im ^ 2 =
      (3 : ℝ) / 4 * guilleraURadical ^ 2 -
        2 * guilleraURadical + 24 := by
  have hpair := congrArg Complex.re guilleraRadical_pair_relation
  have hre := guilleraVRadical_re_eq
  norm_num [pow_succ, Complex.mul_re] at hpair
  rw [hre] at hpair
  nlinarith

theorem guilleraVRadical_rectangle :
    (2 : ℝ) < guilleraVRadical.re ∧
      guilleraVRadical.re < (21 : ℝ) / 10 ∧
      (-5 : ℝ) < guilleraVRadical.im ∧
      guilleraVRadical.im < (-24 : ℝ) / 5 := by
  have hu := guilleraURadical_bounds
  have hre := guilleraVRadical_re_eq
  have him2 := guilleraVRadical_im_sq
  have himneg := guilleraVRadical_im_neg
  have hu0 : guilleraURadical < 0 := hu.2.trans (by norm_num)
  have hulower : (-1 : ℝ) / 10 < guilleraURadical :=
    (by norm_num : (-1 : ℝ) / 10 < (-71 : ℝ) / 1000).trans hu.1
  have him2lower : (24 : ℝ) < guilleraVRadical.im ^ 2 := by
    rw [him2]
    nlinarith [sq_nonneg guilleraURadical]
  have him2upper : guilleraVRadical.im ^ 2 < (25 : ℝ) := by
    rw [him2]
    nlinarith [sq_nonneg (guilleraURadical + 1 / 10),
      sq_nonneg guilleraURadical]
  constructor
  · rw [hre]
    linarith
  constructor
  · rw [hre]
    linarith
  constructor
  · nlinarith
  · nlinarith

end CM163Certificate
