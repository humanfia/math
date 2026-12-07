import Submission.Obl.SphereFlow__PIC2__bw_pic2_defect_gain.TraceBounds

namespace Submission.Obl.SphereFlow__PIC2__bw_pic2_defect_gain

lemma first_parameters (N b : ℝ) (hN : 4 ≤ N) (hb : 0 < b) (hb' : b ≤ 1 / 2) :
    let a := (2 * b + (N - 2) * b ^ 2) / (2 * (1 + (N - 2) * b ^ 2))
    let q := 1 / (1 + (N - 2) * b ^ 2)
    let A := 4 * b + 2 * (N - 2) * b ^ 2
    0 < A ∧ 4 * a - A * q = 0 ∧
      0 < 4 * a * (1 - 2 * q) + A * q ^ 2 ∧
      0 ≤ N * b ^ 2 * (1 - 2 * b) - 2 * (a - b) * (1 - 2 * b + N * b ^ 2) := by
  have hN2 : 0 < N - 2 := by linarith
  have hd : 0 < 1 + (N - 2) * b ^ 2 := by positivity
  have hd1 : 1 < 1 + (N - 2) * b ^ 2 := by
    have : 0 < (N - 2) * b ^ 2 := by positivity
    linarith
  dsimp only
  have ha : 0 < (2 * b + (N - 2) * b ^ 2) / (2 * (1 + (N - 2) * b ^ 2)) := by
    positivity
  have hq : 1 / (1 + (N - 2) * b ^ 2) < 1 := (div_lt_one hd).mpr hd1
  have hA : 0 < 4 * b + 2 * (N - 2) * b ^ 2 := by positivity
  have hB : 4 * ((2 * b + (N - 2) * b ^ 2) / (2 * (1 + (N - 2) * b ^ 2))) -
      (4 * b + 2 * (N - 2) * b ^ 2) * (1 / (1 + (N - 2) * b ^ 2)) = 0 := by
    field_simp
    ring
  refine ⟨hA, hB, ?_, ?_⟩
  · have heq :
        4 * ((2 * b + (N - 2) * b ^ 2) / (2 * (1 + (N - 2) * b ^ 2))) *
          (1 - 2 * (1 / (1 + (N - 2) * b ^ 2))) +
        (4 * b + 2 * (N - 2) * b ^ 2) * (1 / (1 + (N - 2) * b ^ 2)) ^ 2 =
        4 * ((2 * b + (N - 2) * b ^ 2) / (2 * (1 + (N - 2) * b ^ 2))) *
          (1 - 1 / (1 + (N - 2) * b ^ 2)) := by
      field_simp
      ring
    rw [heq]
    exact mul_pos (mul_pos (by norm_num) ha) (sub_pos.mpr hq)
  · have heq :
        N * b ^ 2 * (1 - 2 * b) -
          2 * ((2 * b + (N - 2) * b ^ 2) / (2 * (1 + (N - 2) * b ^ 2)) - b) *
            (1 - 2 * b + N * b ^ 2) =
        b ^ 2 * (1 - 2 * b) * (2 + 2 * (N - 2) * b) / (1 + (N - 2) * b ^ 2) := by
      field_simp
      ring
    rw [heq]
    exact div_nonneg (mul_nonneg (mul_nonneg (sq_nonneg b) (by linarith))
      (by positivity)) hd.le

lemma second_linear_coeff (N t : ℝ) (hN : 4 ≤ N) (ht : 0 ≤ t) :
    0 ≤ 2 * (t + 1) - (N + 2) / 2 * (4 / (N + 2 + 4 * t)) := by
  have hd : 0 < N + 2 + 4 * t := by linarith
  have heq : 2 * (t + 1) - (N + 2) / 2 * (4 / (N + 2 + 4 * t)) =
      2 * t * (N + 6 + 4 * t) / (N + 2 + 4 * t) := by
    field_simp
    ring
  rw [heq]
  exact div_nonneg (mul_nonneg (mul_nonneg (by norm_num) ht) (by linarith)) hd.le

lemma second_scalar_coeff (N t : ℝ) (hN : 4 ≤ N) (ht : 0 ≤ t) :
    0 < 2 * (t + 1) * (1 - 2 * (4 / (N + 2 + 4 * t))) +
      (N + 2) / 2 * (4 / (N + 2 + 4 * t)) ^ 2 -
      t / (2 * (N + (N - 1) * t)) * (N * (N - 1) * (4 / (N + 2 + 4 * t)) ^ 2) := by
  have hd : 0 < N + 2 + 4 * t := by linarith
  have hN1 : 0 < N - 1 := by linarith
  have hk : 0 < N + (N - 1) * t := by nlinarith
  have hN4 : 0 ≤ N - 4 := by linarith
  have heq :
      2 * (t + 1) * (1 - 2 * (4 / (N + 2 + 4 * t))) +
        (N + 2) / 2 * (4 / (N + 2 + 4 * t)) ^ 2 -
        t / (2 * (N + (N - 1) * t)) * (N * (N - 1) * (4 / (N + 2 + 4 * t)) ^ 2) =
      ((N - 4) ^ 3 * (2 + 4 * t + 2 * t ^ 2) +
       (N - 4) ^ 2 * (24 + 46 * t + 46 * t ^ 2 + 16 * t ^ 3) +
       (N - 4) * (88 + 120 * t + 208 * t ^ 2 + 144 * t ^ 3 + 32 * t ^ 4) +
       (96 + 8 * t + 280 * t ^ 2 + 320 * t ^ 3 + 96 * t ^ 4)) /
        ((N + (N - 1) * t) * (N + 2 + 4 * t) ^ 2) := by
    field_simp
    ring
  rw [heq]
  positivity

end Submission.Obl.SphereFlow__PIC2__bw_pic2_defect_gain
