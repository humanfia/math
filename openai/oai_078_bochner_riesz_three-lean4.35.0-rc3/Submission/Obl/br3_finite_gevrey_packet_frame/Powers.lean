import Submission.Obl.br3_finite_gevrey_packet_frame.Interface

namespace Submission.Obl.br3_finite_gevrey_packet_frame

theorem floor_power {lam : ℝ} (hlam : 0 < lam) (P F : ℝ) :
    (lam ^ (-(P + 2)) * F) ^ 2 = lam ^ (-(2 * (P + 2))) * F ^ 2 := by
  rw [mul_pow]
  congr 1
  rw [← Real.rpow_natCast, ← Real.rpow_mul hlam.le]
  congr 1
  ring

theorem count_floor_power {lam : ℝ} (hlam : 0 < lam) (P : ℝ) :
    lam ^ (2 : ℕ) * lam ^ (-(P + 2)) = lam ^ (-P) := by
  rw [← Real.rpow_natCast, ← Real.rpow_add hlam]
  congr 1
  ring

end Submission.Obl.br3_finite_gevrey_packet_frame
