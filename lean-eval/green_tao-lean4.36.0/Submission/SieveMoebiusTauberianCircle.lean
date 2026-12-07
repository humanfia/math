import Submission.SieveMoebiusTauberianKernel
import Mathlib.Analysis.Complex.CauchyIntegral

namespace Submission.SieveMoebiusTauberianCircle

open Complex Metric
open Submission.SieveMoebiusPrimitives
open Submission.SieveMoebiusTauberianKernel

theorem circleIntegral_truncatedLaplace_mul_contourWeight
    (profile : ℝ → ℂ) (time : ℝ) {radius : ℝ}
    (hRadius : 0 < radius)
    (hDifferentiable : Differentiable ℂ (newmanTruncatedLaplace profile time)) :
    (∮ z in C(0, radius),
        newmanTruncatedLaplace profile time z * newmanContourWeight time radius z) =
      2 * Real.pi * I * newmanPrimitive profile time := by
  let numerator : ℂ → ℂ := fun z =>
    newmanTruncatedLaplace profile time z * exp (z * time) *
      (1 + z ^ 2 / (radius : ℂ) ^ 2)
  have hNumerator : Differentiable ℂ numerator := by
    dsimp [numerator]
    fun_prop
  have hZero : (0 : ℂ) ∈ ball 0 radius := by
    simpa using hRadius
  have hCauchy := hNumerator.differentiableOn.circleIntegral_sub_inv_smul hZero
  calc
    (∮ z in C(0, radius),
        newmanTruncatedLaplace profile time z * newmanContourWeight time radius z) =
        ∮ z in C(0, radius), (z - 0)⁻¹ • numerator z := by
      apply circleIntegral.integral_congr hRadius.le
      intro z hz
      have hzNorm : ‖z‖ = radius := by
        simpa [mem_sphere] using hz
      have hzNe : z ≠ 0 := by
        intro hzZero
        subst z
        simp at hzNorm
        linarith
      simp only [smul_eq_mul, sub_zero]
      rw [newmanContourWeight]
      dsimp [numerator]
      field_simp
    _ = (2 * Real.pi * I) • numerator 0 := hCauchy
    _ = 2 * Real.pi * I * newmanPrimitive profile time := by
      simp [numerator, newmanTruncatedLaplace_zero]

end Submission.SieveMoebiusTauberianCircle
