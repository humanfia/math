import Submission.CM163AnalyticU
import Submission.CM163SmallRadical

set_option warningAsError false

noncomputable section

namespace CM163EliminationCertificate

open Complex
open CM163Certificate

theorem fourth_power_im_pos_of_rectangle {v : ℂ}
    (hrelo : (2 : ℝ) < v.re) (hrehi : v.re < (21 : ℝ) / 10)
    (himhi : v.im < (-24 : ℝ) / 5) :
    0 < (v ^ 4).im := by
  have hrpos : 0 < v.re := (by norm_num : (0 : ℝ) < 2).trans hrelo
  have hyneg : v.im < 0 := himhi.trans (by norm_num)
  have hr2hi : v.re ^ 2 < (441 : ℝ) / 100 := by nlinarith
  have hy2lo : (576 : ℝ) / 25 < v.im ^ 2 := by nlinarith
  have hdiff : v.re ^ 2 - v.im ^ 2 < 0 := by linarith
  have hleft : 4 * v.re * v.im < 0 := by
    exact mul_neg_of_pos_of_neg (mul_pos (by norm_num) hrpos) hyneg
  have hformula :
      (v ^ 4).im = 4 * v.re * v.im * (v.re ^ 2 - v.im ^ 2) := by
    norm_num [pow_succ, Complex.mul_im]
    ring
  rw [hformula]
  exact mul_pos_of_neg_of_neg hleft hdiff

theorem fourth_powers_eq_of_small_factor {u : ℝ} {v w : ℂ}
    (hu : u ≠ 0)
    (hv : guilleraSmallFactor (u : ℂ) v = 0)
    (hw : guilleraSmallFactor (u : ℂ) w = 0)
    (hvim : 0 < (v ^ 4).im) (hwim : 0 < (w ^ 4).im) :
    v ^ 4 = w ^ 4 := by
  have hfactor :
      ((u : ℂ) ^ 4) * (v ^ 4 - w ^ 4) *
        ((u : ℂ) ^ 4 + v ^ 4 + w ^ 4) = 0 := by
    unfold guilleraSmallFactor at hv hw
    linear_combination hv - hw
  rcases mul_eq_zero.mp hfactor with hprefix | hsum
  · rcases mul_eq_zero.mp hprefix with hu4 | hvw
    · exact (pow_ne_zero 4 (ofReal_ne_zero.mpr hu) hu4).elim
    · exact sub_eq_zero.mp hvw
  · have hi := congrArg Complex.im hsum
    have huim : ((Complex.ofReal u) ^ 4).im = 0 := by
      norm_num [pow_succ, Complex.mul_im]
    simp only [Complex.add_im, Complex.zero_im, huim, zero_add] at hi
    nlinarith

theorem eq_of_fourth_power_eq_in_rectangle {v w : ℂ}
    (hpow : v ^ 4 = w ^ 4)
    (hvre : (2 : ℝ) < v.re) (hvim : v.im < (-24 : ℝ) / 5)
    (hwre : (2 : ℝ) < w.re) (hwim : w.im < (-24 : ℝ) / 5) :
    v = w := by
  have hfactor : (v - w) * (v + w) * (v ^ 2 + w ^ 2) = 0 := by
    linear_combination hpow
  rcases mul_eq_zero.mp hfactor with hprefix | hsquares
  · rcases mul_eq_zero.mp hprefix with hsub | hadd
    · exact sub_eq_zero.mp hsub
    · have hi := congrArg Complex.im hadd
      norm_num at hi
      nlinarith
  · have hvprod : v.re * v.im < 0 :=
      mul_neg_of_pos_of_neg ((by norm_num : (0 : ℝ) < 2).trans hvre)
        (hvim.trans (by norm_num))
    have hwprod : w.re * w.im < 0 :=
      mul_neg_of_pos_of_neg ((by norm_num : (0 : ℝ) < 2).trans hwre)
        (hwim.trans (by norm_num))
    have hi := congrArg Complex.im hsquares
    norm_num [pow_two, Complex.mul_im] at hi
    nlinarith

theorem guilleraVAnalytic_eq_radical :
    guilleraVAnalytic = guilleraVRadical := by
  have hu : guilleraURadical ≠ 0 :=
    ne_of_lt (guilleraURadical_bounds.2.trans (by norm_num))
  have ha := guilleraAnalytic_small_factor_eq_zero
  rw [guilleraUAnalytic_eq_radical] at ha
  have hv4im : 0 < (guilleraVAnalytic ^ 4).im :=
    fourth_power_im_pos_of_rectangle guilleraVAnalytic_rectangle.1
      guilleraVAnalytic_rectangle.2.1
      guilleraVAnalytic_rectangle.2.2.2
  have hr4im : 0 < (guilleraVRadical ^ 4).im :=
    fourth_power_im_pos_of_rectangle guilleraVRadical_rectangle.1
      guilleraVRadical_rectangle.2.1
      guilleraVRadical_rectangle.2.2.2
  have hpow : guilleraVAnalytic ^ 4 = guilleraVRadical ^ 4 :=
    fourth_powers_eq_of_small_factor hu ha
      guilleraRadical_small_factor_eq_zero hv4im hr4im
  exact eq_of_fourth_power_eq_in_rectangle hpow
    guilleraVAnalytic_rectangle.1 guilleraVAnalytic_rectangle.2.2.2
    guilleraVRadical_rectangle.1 guilleraVRadical_rectangle.2.2.2

theorem guilleraAnalytic_pair_eq_radicals :
    guilleraUAnalytic = (guilleraURadical : ℂ) ∧
      guilleraVAnalytic = guilleraVRadical :=
  ⟨guilleraUAnalytic_eq_radical, guilleraVAnalytic_eq_radical⟩

end CM163EliminationCertificate
