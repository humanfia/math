import Mathlib

namespace Submission.Obl.SphereFlow__Geodesic__minimizing_curve_exists

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Positive definite quadratic forms are nonnegative, including at zero. -/
theorem positive_quadratic_nonneg (B : E →L[ℝ] E →L[ℝ] ℝ)
    (hpos : ∀ v : E, v ≠ 0 → 0 < B v v) (v : E) : 0 ≤ B v v := by
  by_cases hv : v = 0
  · simp [hv]
  · exact (hpos v hv).le

/-- Cauchy--Schwarz for a positive definite continuous bilinear form, without changing the
norm or inner-product instances on the coordinate space. -/
theorem quadratic_cauchy_schwarz (B : E →L[ℝ] E →L[ℝ] ℝ)
    (hB : ∀ u v, B u v = B v u)
    (hpos : ∀ v : E, v ≠ 0 → 0 < B v v) (u v : E) :
    |B u v| ≤ Real.sqrt (B u u) * Real.sqrt (B v v) := by
  by_cases hv : v = 0
  · simp [hv]
  have hb := hpos v hv
  have hn := positive_quadratic_nonneg B hpos (B v v • u - B u v • v)
  have he : B (B v v • u - B u v • v) (B v v • u - B u v • v) =
      B v v * (B v v * B u u - (B u v) ^ 2) := by
    simp only [map_sub, map_smul, sub_apply, smul_apply, smul_eq_mul]
    rw [hB v u]
    ring
  rw [he] at hn
  have hsq : (B u v) ^ 2 ≤ B u u * B v v := by
    have := nonneg_of_mul_nonneg_right hn hb
    nlinarith
  apply (sq_le_sq₀ (abs_nonneg _) (mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))).mp
  rw [sq_abs, mul_pow, Real.sq_sqrt (positive_quadratic_nonneg B hpos u), Real.sq_sqrt hb.le]
  exact hsq

end Submission.Obl.SphereFlow__Geodesic__minimizing_curve_exists
