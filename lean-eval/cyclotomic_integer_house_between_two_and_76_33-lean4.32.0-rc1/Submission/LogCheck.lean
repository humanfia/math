import Submission.LogMoment

#check Real.lt_log_one_add_of_pos
#check Real.log_pow
#check Real.log_mul

lemma test_log_three : (1097 : ℝ) / 1000 < Real.log 3 := by
  let R : ℝ := 3 * ((9 : ℝ) / 10) ^ 10
  have hlog109 : (2 : ℝ) / 19 < Real.log ((10 : ℝ) / 9) := by
    have h := Real.lt_log_one_add_of_pos (x := (1 : ℝ) / 9) (by norm_num)
    convert h using 1 <;> norm_num
  have hRone : 1 < R := by
    dsimp [R]
    norm_num
  have hlogR : 2 * (R - 1) / (R + 1) < Real.log R := by
    have h := Real.lt_log_one_add_of_pos (x := R - 1) (by linarith)
    convert h using 1 <;> ring
  have hfactor : (3 : ℝ) = ((10 : ℝ) / 9) ^ 10 * R := by
    dsimp [R]
    norm_num
  have hlogeq : Real.log 3 = 10 * Real.log ((10 : ℝ) / 9) + Real.log R := by
    rw [hfactor, Real.log_mul (by norm_num) (by positivity), Real.log_pow]
    norm_num
  rw [hlogeq]
  dsimp [R] at hlogR
  norm_num at hlogR
  nlinarith
