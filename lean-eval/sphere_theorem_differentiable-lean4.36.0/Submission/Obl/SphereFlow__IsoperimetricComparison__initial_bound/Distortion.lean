import Mathlib

namespace Submission.Obl.SphereFlow__IsoperimetricComparison__initial_bound

/-- The determinant of a pulled-back planar quadratic form. -/
lemma planar_metric_gram_det (g₁₁ g₁₂ g₂₂ x₁ y₁ x₂ y₂ : ℝ) :
    (g₁₁ * x₁ ^ 2 + 2 * g₁₂ * x₁ * y₁ + g₂₂ * y₁ ^ 2) *
      (g₁₁ * x₂ ^ 2 + 2 * g₁₂ * x₂ * y₂ + g₂₂ * y₂ ^ 2) -
      (g₁₁ * x₁ * x₂ + g₁₂ * (x₁ * y₂ + y₁ * x₂) + g₂₂ * y₁ * y₂) ^ 2 =
      (g₁₁ * g₂₂ - g₁₂ ^ 2) * (x₁ * y₂ - x₂ * y₁) ^ 2 := by ring

lemma planar_metric_area_density (g₁₁ g₁₂ g₂₂ x₁ y₁ x₂ y₂ : ℝ)
    (hdet : 0 ≤ g₁₁ * g₂₂ - g₁₂ ^ 2) :
    Real.sqrt ((g₁₁ * x₁ ^ 2 + 2 * g₁₂ * x₁ * y₁ + g₂₂ * y₁ ^ 2) *
      (g₁₁ * x₂ ^ 2 + 2 * g₁₂ * x₂ * y₂ + g₂₂ * y₂ ^ 2) -
      (g₁₁ * x₁ * x₂ + g₁₂ * (x₁ * y₂ + y₁ * x₂) + g₂₂ * y₁ * y₂) ^ 2) =
      Real.sqrt (g₁₁ * g₂₂ - g₁₂ ^ 2) * |x₁ * y₂ - x₂ * y₁| := by
  rw [planar_metric_gram_det, Real.sqrt_mul hdet, Real.sqrt_sq_eq_abs]

/-- An upper quadratic-form bound controls the area distortion. -/
lemma planar_metric_area_distortion {g₁₁ g₁₂ g₂₂ ε : ℝ}
    (hε : 0 ≤ ε) (h₂₂ : 0 ≤ g₂₂)
    (hupper₁ : g₁₁ ≤ 1 + ε) (hupper₂ : g₂₂ ≤ 1 + ε) :
    Real.sqrt (g₁₁ * g₂₂ - g₁₂ ^ 2) ≤ 1 + ε := by
  have hprod := mul_le_mul hupper₁ hupper₂ h₂₂ (by linarith : 0 ≤ 1 + ε)
  have hsq : g₁₁ * g₂₂ - g₁₂ ^ 2 ≤ (1 + ε) ^ 2 := by nlinarith [sq_nonneg g₁₂]
  have h := Real.sqrt_le_sqrt hsq
  rwa [Real.sqrt_sq_eq_abs, abs_of_nonneg (by linarith : 0 ≤ 1 + ε)] at h

/-- The numerical effect of metric distortion on the sharp planar estimate. -/
theorem isoperimetric_of_distortion {A Aflat L Lflat ε : ℝ}
    (hε : 0 ≤ ε) (hεsmall : ε ≤ 1 / 2)
    (hflat : 4 * Real.pi * Aflat ≤ Lflat ^ 2)
    (harea : A ≤ (1 + ε) * Aflat)
    (hlength : (1 - ε) * Lflat ^ 2 ≤ L ^ 2) :
    4 * Real.pi * A ≤ (1 + 4 * ε) * L ^ 2 := by
  have hden : 0 < 1 - ε := by linarith
  have hfactor : (1 + ε) / (1 - ε) ≤ 1 + 4 * ε := by
    apply (div_le_iff₀ hden).mpr
    nlinarith [mul_nonneg hε (show 0 ≤ 1 - 2 * ε by linarith)]
  have h1 : 4 * Real.pi * A ≤ (1 + ε) * Lflat ^ 2 := by
    have ha := mul_le_mul_of_nonneg_left harea (by positivity : (0 : ℝ) ≤ 4 * Real.pi)
    have hf := mul_le_mul_of_nonneg_left hflat (by linarith : 0 ≤ 1 + ε)
    nlinarith
  have h2 : Lflat ^ 2 ≤ L ^ 2 / (1 - ε) := (le_div_iff₀ hden).mpr (by nlinarith [hlength])
  calc
    4 * Real.pi * A ≤ (1 + ε) * Lflat ^ 2 := h1
    _ ≤ (1 + ε) * (L ^ 2 / (1 - ε)) := mul_le_mul_of_nonneg_left h2 (by linarith)
    _ = (1 + ε) / (1 - ε) * L ^ 2 := by ring
    _ ≤ (1 + 4 * ε) * L ^ 2 := mul_le_mul_of_nonneg_right hfactor (sq_nonneg L)

/-- Quadratic metric error at the scale of the boundary produces the
quartic length remainder required by the scalar comparison reduction. -/
theorem short_area_of_quadratic_distortion {A Aflat L Lflat C : ℝ}
    (hC : 0 ≤ C) (hsmall : C * L ^ 2 ≤ 1 / 2)
    (hflat : 4 * Real.pi * Aflat ≤ Lflat ^ 2)
    (harea : A ≤ (1 + C * L ^ 2) * Aflat)
    (hlength : (1 - C * L ^ 2) * Lflat ^ 2 ≤ L ^ 2) :
    4 * Real.pi * A ≤ L ^ 2 + 4 * C * L ^ 4 := by
  have h := isoperimetric_of_distortion (by positivity : 0 ≤ C * L ^ 2)
    hsmall hflat harea hlength
  nlinarith

end Submission.Obl.SphereFlow__IsoperimetricComparison__initial_bound
