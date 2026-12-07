import Submission.CaratheodoryAngularEnergy
import Mathlib.MeasureTheory.Integral.IntervalIntegral.ContDiff
import Mathlib.MeasureTheory.Integral.MeanInequalities

noncomputable section

open Set Metric Function Filter MeasureTheory
open scoped ENNReal NNReal Topology Real

namespace Submission

theorem enorm_sub_le_rpow_mul_rpow_lintegral_deriv_sq_of_contDiffOn_Icc
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    [MeasurableSpace E] [BorelSpace E]
    (curve : ℝ → E) {a b : ℝ} (hcurve : ContDiffOn ℝ 1 curve (Set.Icc a b))
    (hab : a ≤ b) :
    ‖curve b - curve a‖ₑ ≤
      (∫⁻ x in Set.Icc a b, ‖deriv curve x‖ₑ ^ (2 : ℝ)) ^ (1 / 2 : ℝ) *
        (ENNReal.ofReal (b - a)) ^ (1 / 2 : ℝ) := by
  apply (enorm_sub_le_lintegral_deriv_of_contDiffOn_Icc hcurve hab).trans
  let intervalMeasure := volume.restrict (Set.Icc a b)
  have hholder := ENNReal.lintegral_mul_le_Lp_mul_Lq intervalMeasure
    (p := (2 : ℝ)) (q := (2 : ℝ))
    (Real.holderConjugate_iff.mpr ⟨by norm_num, by norm_num⟩)
    ((aemeasurable_deriv curve intervalMeasure).enorm)
    (measurable_const.aemeasurable :
      AEMeasurable (fun _ : ℝ ↦ (1 : ℝ≥0∞)) intervalMeasure)
  change (∫⁻ x, ‖deriv curve x‖ₑ ∂intervalMeasure) ≤ _
  simpa only [Pi.mul_apply, mul_one, ENNReal.one_rpow, lintegral_const, one_mul,
    one_div, intervalMeasure, Measure.restrict_apply_univ, Real.volume_Icc] using hholder

namespace JordanInsideRiemannData

theorem complexInverseMap_analyticOnNhd {r : UnitSphere → Plane}
    {domains : JordanDomainData r} (data : JordanInsideRiemannData domains) :
    AnalyticOnNhd ℂ data.complexInverseMap (Metric.ball (0 : ℂ) 1) :=
  data.complexInverseMap_differentiable.analyticOnNhd isOpen_ball

theorem complexInverseMap_real_contDiffOn {r : UnitSphere → Plane}
    {domains : JordanDomainData r} (data : JordanInsideRiemannData domains) :
    ContDiffOn ℝ 1 data.complexInverseMap (Metric.ball (0 : ℂ) 1) := by
  exact data.complexInverseMap_analyticOnNhd.restrictScalars.contDiffOn
    isOpen_ball.uniqueDiffOn

end JordanInsideRiemannData

end Submission
