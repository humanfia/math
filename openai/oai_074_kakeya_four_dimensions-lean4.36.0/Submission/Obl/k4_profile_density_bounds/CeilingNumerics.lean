import Submission.Obl.k4_profile_density_bounds.Common

open MeasureTheory Set Filter
open scoped ENNReal

namespace Submission.Obl.k4_profile_density_bounds

lemma dyadic_ceiling_le {N : ℝ} (hN : 0 < N) (Λ u : ℝ) :
    ENNReal.ofReal (Λ * N ^ 2) * ENNReal.ofReal ((width N u) ^ 2) ≤
      ENNReal.ofReal (4 * Λ * N ^ (2 - 2 * u)) := by
  by_cases hΛ : 0 ≤ Λ
  · rw [← ENNReal.ofReal_mul (mul_nonneg hΛ (sq_nonneg N))]
    apply ENNReal.ofReal_le_ofReal
    have hsq : (width N u) ^ 2 ≤ (2 * N ^ (-u)) ^ 2 :=
      pow_le_pow_left₀ (width_pos N u).le (width_bounds hN u).2 2
    calc
      Λ * N ^ 2 * (width N u) ^ 2 ≤ Λ * N ^ 2 * (2 * N ^ (-u)) ^ 2 := by gcongr
      _ = 4 * Λ * N ^ (2 - 2 * u) := by
        have hid : N ^ 2 * (N ^ (-u)) ^ 2 = N ^ (2 - 2 * u) := by
          rw [← Real.rpow_natCast N 2, ← Real.rpow_natCast (N ^ (-u)) 2,
            ← Real.rpow_mul hN.le, ← Real.rpow_add hN]
          congr 1
          ring
        calc
          _ = 4 * Λ * (N ^ 2 * (N ^ (-u)) ^ 2) := by ring
          _ = _ := by rw [hid]
  · have hneg : Λ * N ^ 2 ≤ 0 := mul_nonpos_of_nonpos_of_nonneg (le_of_not_ge hΛ) (sq_nonneg N)
    rw [ENNReal.ofReal_of_nonpos hneg, zero_mul]
    exact bot_le

end Submission.Obl.k4_profile_density_bounds
