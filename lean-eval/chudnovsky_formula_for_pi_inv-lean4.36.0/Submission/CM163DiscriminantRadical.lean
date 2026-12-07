import Submission.CM163AlphaBeta

set_option warningAsError false

noncomputable section

open Complex

namespace CM163Certificate

def cmDiscriminantElement : ℂ :=
  ((guilleraURadical : ℂ) - guilleraVRadical) *
    (2 * (guilleraURadical : ℂ) + guilleraVRadical - 4) *
    ((guilleraURadical : ℂ) + 2 * guilleraVRadical - 4)

theorem cmDiscriminantElement_eq :
    cmDiscriminantElement = -22 * Complex.I * Real.sqrt 163 := by
  have h3 : guilleraH ^ 3 =
      467 + 33 * (Real.sqrt 3 * Real.sqrt 163) := by
    simpa [guilleraRadicand, sqrt489_eq_sqrt3_mul_sqrt163] using
      guilleraH_cube
  have h4 : guilleraH ^ 4 =
      (467 + 33 * (Real.sqrt 3 * Real.sqrt 163)) * guilleraH := by
    simpa [sqrt489_eq_sqrt3_mul_sqrt163] using guilleraH_pow_four
  have h5 : guilleraH ^ 5 =
      (467 + 33 * (Real.sqrt 3 * Real.sqrt 163)) * guilleraH ^ 2 := by
    simpa [sqrt489_eq_sqrt3_mul_sqrt163] using guilleraH_pow_five
  have h6 : guilleraH ^ 6 =
      (467 + 33 * (Real.sqrt 3 * Real.sqrt 163)) ^ 2 := by
    simpa [sqrt489_eq_sqrt3_mul_sqrt163] using guilleraH_pow_six
  have hs3 : Real.sqrt 3 ^ 3 = 3 * Real.sqrt 3 := by
    calc
      Real.sqrt 3 ^ 3 = Real.sqrt 3 ^ 2 * Real.sqrt 3 := by ring
      _ = 3 * Real.sqrt 3 := by rw [sqrt3_sq]
  have hs163 : Real.sqrt 163 ^ 3 = 163 * Real.sqrt 163 := by
    calc
      Real.sqrt 163 ^ 3 = Real.sqrt 163 ^ 2 * Real.sqrt 163 := by ring
      _ = 163 * Real.sqrt 163 := by rw [sqrt163_sq]
  apply Complex.ext <;>
    norm_num [cmDiscriminantElement, guilleraURadical,
      guilleraVRadical, pow_succ, Complex.add_re, Complex.add_im,
      Complex.sub_re, Complex.sub_im, Complex.mul_re, Complex.mul_im]
  all_goals rw [sqrt489_eq_sqrt3_mul_sqrt163]
  all_goals ring_nf
  all_goals rw [h3, h4, h5, h6, sqrt3_sq, sqrt163_sq, hs3, hs163]
  all_goals ring_nf
  all_goals rw [sqrt3_sq, sqrt163_sq]
  all_goals ring_nf
  all_goals try rw [hs3]
  all_goals try rw [hs163]
  all_goals ring_nf

end CM163Certificate
