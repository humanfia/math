import Submission.Obl.iharm_jensen_extremizing_sequence.Definitions

namespace Submission.Obl.iharm_jensen_extremizing_sequence

lemma log_square_bound {K : ℝ} (hK : 1 ≤ K) : (1 + Real.log K) ^ 2 ≤ 4 * K := by
  have hpos : 0 < K := by linarith
  have hspos : 0 < Real.sqrt K := Real.sqrt_pos.mpr hpos
  have hlog := Real.log_le_sub_one_of_pos hspos
  rw [Real.log_sqrt hpos.le] at hlog
  have hl0 : 0 ≤ Real.log K := Real.log_nonneg hK
  have hs := Real.sq_sqrt hpos.le
  nlinarith [Real.sqrt_nonneg K, sq_nonneg (2 * Real.sqrt K - (1 + Real.log K))]

lemma quadratic_bound_of_box_growth {E : Type*} [NormedAddCommGroup E]
    (v : E × ℝ → ℝ) {G : ℝ} (hG : 0 < G)
    (hg : ∀ K : ℝ, 2 ≤ K → ∀ (x : E) (t : ℝ), ‖x‖ ≤ K → |t| ≤ K →
      |v (x, t)| ≤ G * K * (1 + Real.log K) ^ 2) (x : E) :
    |v (x, 1)| ≤ 16 * G * (1 + ‖x‖ ^ 2) := by
  let K := max 2 ‖x‖
  have hK : 2 ≤ K := le_max_left _ _
  have hK0 : 0 ≤ K := by linarith
  have hnorm : ‖x‖ ≤ K := le_max_right _ _
  have hquad : K ^ 2 ≤ 4 * (1 + ‖x‖ ^ 2) := by
    rcases le_total ‖x‖ 2 with hx | hx
    · rw [show K = 2 from max_eq_left hx]
      nlinarith [sq_nonneg ‖x‖]
    · rw [show K = ‖x‖ from max_eq_right hx]
      nlinarith [sq_nonneg ‖x‖]
  calc
    |v (x, 1)| ≤ G * K * (1 + Real.log K) ^ 2 :=
      hg K hK x 1 hnorm (by simpa using (show (1 : ℝ) ≤ K by linarith))
    _ ≤ G * K * (4 * K) := mul_le_mul_of_nonneg_left
      (log_square_bound (by linarith)) (mul_nonneg hG.le hK0)
    _ = 4 * G * K ^ 2 := by ring
    _ ≤ 4 * G * (4 * (1 + ‖x‖ ^ 2)) :=
      mul_le_mul_of_nonneg_left hquad (by positivity)
    _ = 16 * G * (1 + ‖x‖ ^ 2) := by ring

end Submission.Obl.iharm_jensen_extremizing_sequence
