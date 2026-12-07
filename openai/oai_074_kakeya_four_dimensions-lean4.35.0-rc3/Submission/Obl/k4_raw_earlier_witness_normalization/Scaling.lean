import Mathlib

namespace Submission.Obl.k4_raw_earlier_witness_normalization

theorem rescale_first_le {B a K : ℝ} (hB : 0 < B) (ha : |a| ≤ B * K) :
    |B⁻¹ * a| ≤ K := by
  rw [abs_mul, abs_inv, abs_of_pos hB]
  calc
    B⁻¹ * |a| ≤ B⁻¹ * (B * K) := mul_le_mul_of_nonneg_left ha (inv_nonneg.mpr hB.le)
    _ = K := by rw [← mul_assoc, inv_mul_cancel₀ hB.ne', one_mul]

theorem rescale_first_ge {B a K : ℝ} (hB : 0 < B) (ha : B * K ≤ |a|) :
    K ≤ |B⁻¹ * a| := by
  rw [abs_mul, abs_inv, abs_of_pos hB]
  calc
    K = B⁻¹ * (B * K) := by rw [← mul_assoc, inv_mul_cancel₀ hB.ne', one_mul]
    _ ≤ B⁻¹ * |a| := mul_le_mul_of_nonneg_left ha (inv_nonneg.mpr hB.le)

theorem rescale_second_le {B a K : ℝ} (hB : 0 < B) (ha : |a| ≤ B ^ 2 * K) :
    |(B⁻¹) ^ 2 * a| ≤ K := by
  rw [abs_mul, abs_pow, abs_inv, abs_of_pos hB]
  calc
    (B⁻¹) ^ 2 * |a| ≤ (B⁻¹) ^ 2 * (B ^ 2 * K) :=
      mul_le_mul_of_nonneg_left ha (sq_nonneg _)
    _ = K := by rw [← mul_assoc, ← mul_pow, inv_mul_cancel₀ hB.ne']; simp

end Submission.Obl.k4_raw_earlier_witness_normalization
