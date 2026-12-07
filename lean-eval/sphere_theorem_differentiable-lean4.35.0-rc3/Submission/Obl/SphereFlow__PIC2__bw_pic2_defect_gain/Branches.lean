import Submission.Obl.SphereFlow__PIC2__bw_pic2_defect_gain.Parameters

open scoped BigOperators

namespace Submission.Obl.SphereFlow__PIC2__bw_pic2_defect_gain

open Submission.Obl.SphereFlow__PIC2__shifted_cone_step
open Submission.Obl.SphereFlow__PIC2__bw_deformation_inverse
open Submission.Obl.SphereFlow__PIC2__strict_pic2_margin (test PIC Frame IsFrame)

variable {n : ℕ}

lemma defect_positive {R : Tensor n} (hR : Alg R) (hn : 4 ≤ n) (hs : 0 < scal R)
    (a b q : ℝ) (hP : Matrix.PosSemidef (shift (ric R) ((1 - q) * (scal R / n))))
    (hA : 0 ≤ 4 * b + 2 * ((n : ℝ) - 2) * b ^ 2)
    (hB : 0 ≤ 4 * a - (4 * b + 2 * ((n : ℝ) - 2) * b ^ 2) * q)
    (hC : 0 <
      (4 * a * (1 - 2 * q) + (4 * b + 2 * ((n : ℝ) - 2) * b ^ 2) * q ^ 2) *
          (scal R / n) ^ 2 +
        2 * defectCoeff n a b / ((n : ℝ) * (1 + 2 * ((n : ℝ) - 1) * a)) *
          normSq (shift (ric R) (scal R / n)))
    {e : Frame n} (he : IsFrame e) (x y : ℝ) : 0 < test (rawDefect a b R) e x y := by
  have hnpos : 0 < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
  have hμ : 0 < scal R / (n : ℝ) := div_pos hs hnpos
  rw [rawDefect_shifted hR a b q (ne_of_gt hnpos)]
  simp only [test_add, test_smul]
  apply add_pos_of_nonneg_of_pos
  · apply add_nonneg
    · exact add_nonneg (mul_nonneg hA (test_wedge_nonneg _ hP e x y))
        (mul_nonneg (mul_nonneg hB hμ.le) (test_kulkarni_nonneg _ hP e x y))
    · exact mul_nonneg (by positivity) (test_kulkarni_nonneg _ (square_posSemidef _) e x y)
  · exact mul_pos hC (test_round_pos he x y)

lemma first_branch (hn : 4 ≤ n) (b : ℝ) (hb : 0 < b) (hb' : b ≤ 1 / 2)
    {R : Tensor n} (hR : Alg R) (hsc : 0 < scal R)
    (hP : Matrix.PosSemidef (shift (ric R)
      ((1 - 1 / (1 + ((n : ℝ) - 2) * b ^ 2)) * (scal R / n))))
    {e : Frame n} (he : IsFrame e) (x y : ℝ) :
    0 < test (rawDefect
      ((2 * b + ((n : ℝ) - 2) * b ^ 2) / (2 * (1 + ((n : ℝ) - 2) * b ^ 2))) b R) e x y := by
  let a := (2 * b + ((n : ℝ) - 2) * b ^ 2) / (2 * (1 + ((n : ℝ) - 2) * b ^ 2))
  let q := 1 / (1 + ((n : ℝ) - 2) * b ^ 2)
  have hn' : (4 : ℝ) ≤ n := by exact_mod_cast hn
  have hnpos : 0 < (n : ℝ) := by linarith
  have hn2 : 0 < (n : ℝ) - 2 := by linarith
  have ha : 0 < a := by dsimp [a]; positivity
  have hk : 0 < 1 + 2 * ((n : ℝ) - 1) * a := by
    have : 0 < (n : ℝ) - 1 := by linarith
    positivity
  obtain ⟨hA, hB, hC, hF⟩ := first_parameters (n : ℝ) b hn' hb hb'
  apply defect_positive hR hn hsc a b q hP hA.le (le_of_eq hB.symm) ?_ he x y
  exact add_pos_of_pos_of_nonneg
    (mul_pos hC (sq_pos_of_pos (div_pos hsc hnpos)))
    (mul_nonneg (div_nonneg (mul_nonneg (by norm_num) hF) (mul_nonneg hnpos.le hk.le))
      (normSq_nonneg _))

lemma second_branch (hn : 4 ≤ n) (t : ℝ) (ht : 0 ≤ t)
    {R : Tensor n} (hR : Alg R) (hsc : 0 < scal R)
    (hP : Matrix.PosSemidef (shift (ric R)
      ((1 - 4 / ((n : ℝ) + 2 + 4 * t)) * (scal R / n))))
    {e : Frame n} (he : IsFrame e) (x y : ℝ) :
    0 < test (rawDefect ((t + 1) / 2) (1 / 2) R) e x y := by
  have hn' : (4 : ℝ) ≤ n := by exact_mod_cast hn
  have hnpos : 0 < (n : ℝ) := by linarith
  have hn1 : 0 < (n : ℝ) - 1 := by linarith
  have hk : 0 < (n : ℝ) + ((n : ℝ) - 1) * t := by positivity
  have hμ : 0 < scal R / (n : ℝ) := div_pos hsc hnpos
  have hA : 4 * (1 / 2 : ℝ) + 2 * ((n : ℝ) - 2) * (1 / 2) ^ 2 = ((n : ℝ) + 2) / 2 := by
    ring
  have htrace : (∑ i, ric R i i) = (n : ℝ) * (scal R / n) := by
    rw [← scal_eq_trace, mul_div_cancel₀ _ (ne_of_gt hnpos)]
  have hnorm := traceless_norm_bound (ric R) (scal R / n)
    (4 / ((n : ℝ) + 2 + 4 * t)) htrace hP
  have hK : 2 * defectCoeff n ((t + 1) / 2) (1 / 2) /
      ((n : ℝ) * (1 + 2 * ((n : ℝ) - 1) * ((t + 1) / 2))) =
      -t / (2 * ((n : ℝ) + ((n : ℝ) - 1) * t)) := by
    unfold defectCoeff
    have hk' : 1 + 2 * ((n : ℝ) - 1) * ((t + 1) / 2) = (n : ℝ) + ((n : ℝ) - 1) * t := by
      ring
    rw [hk']
    field_simp
    ring
  apply defect_positive hR hn hsc ((t + 1) / 2) (1 / 2)
    (4 / ((n : ℝ) + 2 + 4 * t)) hP ?_ ?_ ?_ he x y
  · rw [hA]
    positivity
  · rw [hA]
    convert second_linear_coeff (n : ℝ) t hn' ht using 1 <;> ring
  · rw [hA, hK]
    have hc := mul_pos (second_scalar_coeff (n : ℝ) t hn' ht) (sq_pos_of_pos hμ)
    have hb := mul_le_mul_of_nonneg_left hnorm
      (show 0 ≤ t / (2 * ((n : ℝ) + ((n : ℝ) - 1) * t)) from
        div_nonneg ht (by positivity))
    have hfinal := add_pos_of_pos_of_nonneg hc (sub_nonneg.mpr hb)
    convert hfinal using 1 <;> ring

end Submission.Obl.SphereFlow__PIC2__bw_pic2_defect_gain
