import Submission.Port.RealIrreducible
import Submission.Obl.symmetric_basin_polynomial_correspondence.Continuation.ExteriorMoments

open Set Filter Function Topology Metric Complex MeasureTheory
open scoped Real ContDiff

namespace Submission.Obl.symmetric_basin_polynomial_correspondence.Continuation

noncomputable section

/-- The elementary Hilbert-space identity, integrated over a compact set. -/
theorem integral_norm_sub_sq_complex {K : Set ℂ} (hK : IsCompact K)
    {f g : ℂ → ℂ} (hf : ContinuousOn f K) (hg : ContinuousOn g K) :
    (∫ z in K, ‖f z - g z‖ ^ 2) = (∫ z in K, ‖f z‖ ^ 2) +
      (∫ z in K, ‖g z‖ ^ 2) - 2 * (∫ z in K, f z * (starRingEnd ℂ) (g z)).re := by
  have hfi : Integrable (fun z => ‖f z‖ ^ 2) (volume.restrict K) := ContinuousOn.integrableOn_compact (μ := volume) hK (hf.norm.pow 2)
  have hgi : Integrable (fun z => ‖g z‖ ^ 2) (volume.restrict K) := ContinuousOn.integrableOn_compact (μ := volume) hK (hg.norm.pow 2)
  have hfg : ContinuousOn (fun z => f z * (starRingEnd ℂ) (g z)) K := hf.mul (continuous_conj.comp_continuousOn hg)
  have hri : Integrable (fun z => (f z * (starRingEnd ℂ) (g z)).re) (volume.restrict K) := ContinuousOn.integrableOn_compact (μ := volume) hK (continuous_re.comp_continuousOn hfg)
  have he (z : ℂ) : ‖f z - g z‖ ^ 2 = ‖f z‖ ^ 2 + ‖g z‖ ^ 2 -
      2 * (f z * (starRingEnd ℂ) (g z)).re := by
    simpa only [Complex.normSq_eq_norm_sq] using Complex.normSq_sub (f z) (g z)
  simp_rw [he]
  rw [integral_sub (f := fun z => ‖f z‖ ^ 2 + ‖g z‖ ^ 2)
    (g := fun z => 2 * (f z * (starRingEnd ℂ) (g z)).re)
    (hfi.add hgi) (hri.const_mul 2), integral_add hfi hgi, integral_const_mul]
  congr 2
  exact Complex.reCLM.integral_comp_comm (ContinuousOn.integrableOn_compact (μ := volume) hK hfg)

/-- Projection on the inverse-quadratic coordinate bounds the derivative
coefficient by its area energy. -/
theorem inverseQuadraticTerm_energy_lower {h : ℂ → ℂ}
    (hh : AnalyticOnNhd ℂ h (ball 0 1)) {r R : ℝ} (hr : 1 < r) (hrR : r ≤ R) :
    (π * (r⁻¹ ^ 2 - R⁻¹ ^ 2)) * ‖h 0‖ ^ 2 ≤
      ∫ z in closedAnnulus r R, ‖inverseQuadraticTerm h z‖ ^ 2 := by
  let K := closedAnnulus r R
  let F := inverseQuadraticTerm h
  let B : ℂ → ℂ := fun z => z⁻¹ ^ 2
  let c := h 0
  let β := π * (r⁻¹ ^ 2 - R⁻¹ ^ 2)
  have hK : IsCompact K := isCompact_closedAnnulus r R
  have hF : ContinuousOn F K := fun z hz =>
    (inverseQuadraticTerm_analyticAt hh
      (hr.trans_le (closedAnnulus_norm.mp hz).1)).continuousAt.continuousWithinAt
  have hB : ContinuousOn B K := by
    intro z hz
    have hn : z ≠ 0 := norm_pos_iff.mp
      (zero_lt_one.trans (hr.trans_le (closedAnnulus_norm.mp hz).1))
    exact ((continuousAt_inv₀ hn).pow 2).continuousWithinAt
  have hcB : ContinuousOn (fun z => c * B z) K := continuousOn_const.mul hB
  have hnorm : (∫ z in K, ‖c * B z‖ ^ 2) = β * ‖c‖ ^ 2 := by
    simp_rw [norm_mul, mul_pow, B, norm_inv_sq_sq]
    rw [integral_const_mul, integral_inv_norm_four (zero_lt_one.trans hr) hrR]
    exact mul_comm _ _
  have hmoment : (∫ z in K, F z * (starRingEnd ℂ) (c * B z)) =
      (β : ℂ) * (‖c‖ ^ 2 : ℝ) := by
    have he (z : ℂ) : F z * (starRingEnd ℂ) (c * B z) =
        (starRingEnd ℂ) c * (F z * (starRingEnd ℂ) (B z)) := by
      rw [map_mul]
      ring
    simp_rw [he]
    rw [integral_const_mul]
    change (starRingEnd ℂ) c * (∫ z in closedAnnulus r R,
      inverseQuadraticTerm h z * (starRingEnd ℂ) (z⁻¹ ^ 2)) = _
    rw [integral_inverseQuadraticTerm_conj_inv_sq hh hr hrR]
    change (starRingEnd ℂ) c * ((β : ℂ) * c) = _
    rw [mul_left_comm, ← Complex.normSq_eq_conj_mul_self, Complex.normSq_eq_norm_sq]
  have he := integral_norm_sub_sq_complex hK hF hcB
  rw [hnorm, hmoment] at he
  simp only [mul_re, ofReal_re, ofReal_im, mul_zero, sub_zero] at he
  have hn : 0 ≤ ∫ z in K, ‖F z - c * B z‖ ^ 2 := integral_nonneg (fun _ => sq_nonneg _)
  change β * ‖c‖ ^ 2 ≤ ∫ z in K, ‖F z‖ ^ 2
  linarith

/-- The constant term and inverse-quadratic coefficient contribute
orthogonally to the area integral of an exterior derivative. -/
theorem exterior_derivative_area_lower {h : ℂ → ℂ}
    (hh : AnalyticOnNhd ℂ h (ball 0 1)) {r R : ℝ} (hr : 1 < r) (hrR : r ≤ R) :
    π * (R ^ 2 - r ^ 2) + π * (r⁻¹ ^ 2 - R⁻¹ ^ 2) * ‖h 0‖ ^ 2 ≤
      ∫ z in closedAnnulus r R, ‖1 - inverseQuadraticTerm h z‖ ^ 2 := by
  have hF : ContinuousOn (inverseQuadraticTerm h) (closedAnnulus r R) := fun z hz =>
    (inverseQuadraticTerm_analyticAt hh
      (hr.trans_le (closedAnnulus_norm.mp hz).1)).continuousAt.continuousWithinAt
  have he := integral_norm_sub_sq_complex (isCompact_closedAnnulus r R) hF
    (continuousOn_const (c := (1 : ℂ)))
  simp only [map_one, mul_one, norm_one, one_pow, integral_const,
    measureReal_restrict_apply MeasurableSet.univ, univ_inter, smul_eq_mul, mul_one,
    integral_inverseQuadraticTerm_eq_zero hh hr hrR, zero_re, mul_zero, sub_zero] at he
  rw [volume_real_closedAnnulus (zero_lt_one.trans hr) hrR] at he
  have hn (z : ℂ) : ‖1 - inverseQuadraticTerm h z‖ ^ 2 =
      ‖inverseQuadraticTerm h z - 1‖ ^ 2 := by rw [norm_sub_rev]
  simp_rw [hn]
  rw [he]
  linarith [inverseQuadraticTerm_energy_lower hh hr hrR]

end

end Submission.Obl.symmetric_basin_polynomial_correspondence.Continuation
