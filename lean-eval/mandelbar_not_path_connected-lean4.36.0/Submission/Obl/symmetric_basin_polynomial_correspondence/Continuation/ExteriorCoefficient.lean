import Submission.Port.RealIrreducible
import Submission.Obl.symmetric_basin_polynomial_correspondence.Continuation.ExteriorBounds

open Set Filter Function Topology Metric Complex MeasureTheory
open scoped Real ContDiff

namespace Submission.Obl.symmetric_basin_polynomial_correspondence.Continuation

noncomputable section

/-- A deliberately coarse area-theorem coefficient estimate. The
constant is immaterial for compactness of normalized univalent maps. -/
theorem exterior_first_coefficient_bound {g h : ℂ → ℂ}
    (hg : AnalyticOnNhd ℂ g {z | 1 < ‖z‖}) (hi : InjOn g {z | 1 < ‖z‖})
    (hh : AnalyticOnNhd ℂ h (ball 0 1))
    (he : ∀ z, 1 < ‖z‖ → g z = z + h z⁻¹) : ‖deriv h 0‖ ≤ 20 := by
  obtain ⟨R₀, hR₀, hb⟩ := exterior_annulus_image_bound hg hh he
  let b := ‖deriv h 0‖
  let R := max R₀ (max 4 (b + 1))
  have hR4 : 4 ≤ R := (le_max_left _ _).trans (le_max_right _ _)
  have hbR : b + 1 ≤ R := (le_max_right _ _).trans (le_max_right _ _)
  have hRpos : 0 < R := by linarith
  have hR2 : (2 : ℝ) ≤ R := by linarith
  have hK : closedAnnulus 2 R ⊆ {z : ℂ | 1 < ‖z‖} := by
    intro z hz
    have := (closedAnnulus_norm.mp hz).1
    change 1 < ‖z‖
    linarith
  have hupper := integral_norm_deriv_sq_le_ball_area
    (isCompact_closedAnnulus 2 R).measurableSet
    (f := fun z => g z - h 0)
    (fun z hz => (hg z (hK hz)).differentiableAt.sub_const _)
    (fun z hz w hw heq => hi (hK hz) (hK hw) (sub_left_inj.mp heq))
    (R := R + (b + 1) / R) (by positivity)
    (hb R (le_max_left _ _))
  have hderiv (z : ℂ) (hz : z ∈ closedAnnulus 2 R) :
      ‖deriv (fun w => g w - h 0) z‖ ^ 2 =
        ‖1 - inverseQuadraticTerm (deriv h) z‖ ^ 2 := by
    rw [deriv_sub_const, deriv_exterior_expansion hh he (hK hz)]
  rw [setIntegral_congr_fun (isCompact_closedAnnulus 2 R).measurableSet hderiv] at hupper
  have hlower := exterior_derivative_area_lower hh.deriv (by norm_num : (1 : ℝ) < 2) hR2
  have harea : R ^ 2 - 4 + (1 / 4 - R⁻¹ ^ 2) * b ^ 2 ≤
      (R + (b + 1) / R) ^ 2 := by
    apply (mul_le_mul_iff_right₀ Real.pi_pos).mp
    convert hlower.trans hupper using 1 <;> dsimp only [b] <;> norm_num <;> ring
  have hbinv : 0 ≤ (b + 1) / R := by positivity
  have hbinv1 : (b + 1) / R ≤ 1 := (div_le_one hRpos).mpr hbR
  have hsmall : ((b + 1) / R) ^ 2 ≤ 1 := by nlinarith
  have hinv : R⁻¹ ≤ (1 / 4 : ℝ) := by
    calc R⁻¹ ≤ (4 : ℝ)⁻¹ := (inv_le_inv₀ hRpos (by norm_num)).mpr hR4
         _ = 1 / 4 := by norm_num
  have hinv0 : 0 ≤ R⁻¹ := inv_nonneg.mpr hRpos.le
  have hinv2 : R⁻¹ ^ 2 ≤ (1 / 8 : ℝ) := by nlinarith
  have hprod : (1 / 8 : ℝ) * b ^ 2 ≤ (1 / 4 - R⁻¹ ^ 2) * b ^ 2 := by
    gcongr
    linarith
  have hcancel : R * ((b + 1) / R) = b + 1 := by field_simp
  have hcoarse : b ^ 2 / 8 ≤ 7 + 2 * b := by nlinarith [harea, hprod]
  change b ≤ 20
  by_contra hnot
  have hgt : 20 < b := lt_of_not_ge hnot
  nlinarith [sq_nonneg (b - 20)]

/-- The estimate applies to the expansion supplied by class Sigma. -/
theorem classSigma_coefficient_bound {g : ℂ → ℂ}
    (hg : g ∈ LeanPool.LeanComplexAnalysis.classSigma) :
    ∃ h : ℂ → ℂ, AnalyticOnNhd ℂ h (ball 0 1) ∧
      (∀ z, 1 < ‖z‖ → g z = z + h z⁻¹) ∧ ‖deriv h 0‖ ≤ 20 := by
  obtain ⟨hga, hgi, h, hha, he⟩ := hg
  have hh : AnalyticOnNhd ℂ h (ball 0 1) := hha.differentiableOn.analyticOnNhd isOpen_ball
  have hg' : AnalyticOnNhd ℂ g {z | 1 < ‖z‖} :=
    hga.differentiableOn.analyticOnNhd (isOpen_lt continuous_const continuous_norm)
  simp only [one_div] at he
  exact ⟨h, hh, he, exterior_first_coefficient_bound hg' hgi hh he⟩

end

end Submission.Obl.symmetric_basin_polynomial_correspondence.Continuation
