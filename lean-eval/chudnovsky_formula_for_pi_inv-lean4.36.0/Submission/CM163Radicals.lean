import Submission.CM163Interface

set_option warningAsError false

noncomputable section

open Complex
open scoped ComplexConjugate Real

namespace CM163Certificate

/-- The positive real radicand in Guillera's degree-41 CM parametrization. -/
def guilleraRadicand : ℝ := 467 + 33 * Real.sqrt 489

/-- Guillera's real cube root `H = (467 + 33 √489)^(1/3)`. -/
def guilleraH : ℝ := guilleraRadicand ^ ((3 : ℝ)⁻¹)

theorem sqrt489_sq : Real.sqrt 489 ^ 2 = (489 : ℝ) := by
  exact Real.sq_sqrt (by norm_num)

theorem sqrt3_sq : Real.sqrt 3 ^ 2 = (3 : ℝ) := by
  exact Real.sq_sqrt (by norm_num)

theorem sqrt163_sq : Real.sqrt 163 ^ 2 = (163 : ℝ) := by
  exact Real.sq_sqrt (by norm_num)

theorem sqrt489_eq_sqrt3_mul_sqrt163 :
    Real.sqrt 489 = Real.sqrt 3 * Real.sqrt 163 := by
  rw [← Real.sqrt_mul (show (0 : ℝ) ≤ 3 by norm_num) (163 : ℝ)]
  norm_num

theorem guilleraRadicand_pos : 0 < guilleraRadicand := by
  unfold guilleraRadicand
  positivity

theorem guilleraH_pos : 0 < guilleraH := by
  exact Real.rpow_pos_of_pos guilleraRadicand_pos _

theorem guilleraH_cube : guilleraH ^ 3 = guilleraRadicand := by
  exact Real.rpow_inv_natCast_pow guilleraRadicand_pos.le (by norm_num)

theorem guilleraH_pow_four :
    guilleraH ^ 4 = (467 + 33 * Real.sqrt 489) * guilleraH := by
  calc
    guilleraH ^ 4 = guilleraH ^ 3 * guilleraH := by ring
    _ = (467 + 33 * Real.sqrt 489) * guilleraH := by
      rw [guilleraH_cube]
      rfl

theorem guilleraH_pow_five :
    guilleraH ^ 5 = (467 + 33 * Real.sqrt 489) * guilleraH ^ 2 := by
  calc
    guilleraH ^ 5 = guilleraH ^ 3 * guilleraH ^ 2 := by ring
    _ = (467 + 33 * Real.sqrt 489) * guilleraH ^ 2 := by
      rw [guilleraH_cube]
      rfl

theorem guilleraH_pow_six :
    guilleraH ^ 6 = (467 + 33 * Real.sqrt 489) ^ 2 := by
  calc
    guilleraH ^ 6 = (guilleraH ^ 3) ^ 2 := by ring
    _ = (467 + 33 * Real.sqrt 489) ^ 2 := by
      rw [guilleraH_cube]
      rfl

/-- The real Weber-square value in Guillera's exact parametrization. -/
def guilleraURadical : ℝ :=
  (-467 / 13872 + 11 * Real.sqrt 489 / 4624) * guilleraH ^ 2
    - guilleraH / 3 + 4 / 3

/-- The complex Weber-square value in Guillera's exact parametrization. -/
def guilleraVRadical : ℂ :=
  ((467 / 27744 - 11 * Real.sqrt 489 / 9248) * guilleraH ^ 2
      + guilleraH / 6 + 4 / 3 : ℝ)
    + (((467 * Real.sqrt 3 / 27744 - 33 * Real.sqrt 163 / 9248) *
          guilleraH ^ 2 - Real.sqrt 3 * guilleraH / 6 : ℝ) : ℂ) * Complex.I

/-- The common cubic satisfied by Guillera's two Weber-square values. -/
def guilleraCubic (x : ℂ) : ℂ := x ^ 3 - 4 * x ^ 2 + 28 * x + 2

theorem guilleraURadical_cubic :
    guilleraCubic (guilleraURadical : ℂ) = 0 := by
  have h3 : guilleraH ^ 3 = 467 + 33 * Real.sqrt 489 := by
    simpa [guilleraRadicand] using guilleraH_cube
  have hs3 : Real.sqrt 489 ^ 3 = 489 * Real.sqrt 489 := by
    calc
      Real.sqrt 489 ^ 3 = Real.sqrt 489 ^ 2 * Real.sqrt 489 := by ring
      _ = 489 * Real.sqrt 489 := by rw [sqrt489_sq]
  have hreal : guilleraURadical ^ 3 - 4 * guilleraURadical ^ 2 +
      28 * guilleraURadical + 2 = (0 : ℝ) := by
    unfold guilleraURadical
    ring_nf
    rw [h3, guilleraH_pow_four, guilleraH_pow_five,
      guilleraH_pow_six, sqrt489_sq, hs3]
    ring_nf
    rw [sqrt489_sq, hs3]
    ring
  unfold guilleraCubic
  exact_mod_cast hreal

theorem guilleraVRadical_cubic : guilleraCubic guilleraVRadical = 0 := by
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
    norm_num [guilleraCubic, guilleraVRadical, pow_succ,
      Complex.add_re, Complex.add_im, Complex.sub_re, Complex.sub_im,
      Complex.mul_re, Complex.mul_im]
  all_goals
    rw [sqrt489_eq_sqrt3_mul_sqrt163]
    ring_nf
    rw [h3, h4, h5, h6, sqrt3_sq, sqrt163_sq, hs3, hs163]
    ring_nf
    rw [sqrt3_sq, sqrt163_sq]
    ring_nf
    try rw [hs3]
    try rw [hs163]
  all_goals ring_nf

/-- The small symmetric relation selecting the two nonreal conjugate branches
once the real cubic root is fixed. -/
theorem guilleraRadical_pair_relation :
    (guilleraURadical : ℂ) ^ 2 +
        (guilleraURadical : ℂ) * guilleraVRadical -
        4 * (guilleraURadical : ℂ) + guilleraVRadical ^ 2 -
        4 * guilleraVRadical + 28 = 0 := by
  have h3 : guilleraH ^ 3 =
      467 + 33 * (Real.sqrt 3 * Real.sqrt 163) := by
    simpa [guilleraRadicand, sqrt489_eq_sqrt3_mul_sqrt163] using
      guilleraH_cube
  have h4 : guilleraH ^ 4 =
      (467 + 33 * (Real.sqrt 3 * Real.sqrt 163)) * guilleraH := by
    simpa [sqrt489_eq_sqrt3_mul_sqrt163] using guilleraH_pow_four
  apply Complex.ext <;>
    norm_num [guilleraURadical, guilleraVRadical, pow_two,
      Complex.add_re, Complex.add_im, Complex.sub_re, Complex.sub_im,
      Complex.mul_re, Complex.mul_im]
  all_goals rw [sqrt489_eq_sqrt3_mul_sqrt163]
  all_goals ring_nf
  all_goals rw [h4, sqrt3_sq, sqrt163_sq]
  all_goals ring_nf
  all_goals rw [h3]
  all_goals ring_nf
  all_goals rw [sqrt3_sq, sqrt163_sq]
  all_goals ring_nf

end CM163Certificate
