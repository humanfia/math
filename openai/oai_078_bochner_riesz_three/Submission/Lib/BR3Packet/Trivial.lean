/-
Adapted from: here:o023

Finite packet-score algebra and Hilbert/measure bounds, developed on branch x0075.
-/

import Mathlib

/-!
Uniform estimates without oscillation. These handle null input sets and bounded
frequency ranges once the large-frequency packet estimate is established.
-/

open MeasureTheory
open scoped ENNReal

namespace Submission.Lib.BR3Packet

/-- A pointwise restricted input has L1 mass at most the measure of its set. -/
theorem lintegral_enorm_le_measure
    {V : Type*} [MeasurableSpace V] {μ : Measure V}
    {F : Set V} (hF : MeasurableSet F) {f : V → ℂ}
    (hf : ∀ v, ‖f v‖ ≤ F.indicator (fun _ => (1 : ℝ)) v) :
    (∫⁻ v, ‖f v‖ₑ ∂μ) ≤ μ F := by
  calc
    _ ≤ ∫⁻ v, F.indicator (fun _ => (1 : ℝ≥0∞)) v ∂μ := by
      apply lintegral_mono
      intro v
      by_cases hv : v ∈ F
      · simpa [Set.indicator_of_mem hv, ← ofReal_norm] using
          ENNReal.ofReal_le_ofReal (hf v)
      · have hzero : f v = 0 := norm_eq_zero.mp <|
          le_antisymm (by simpa [hv] using hf v) (norm_nonneg _)
        simp [hzero, hv]
    _ = μ F := lintegral_indicator_one hF

/-- A uniformly bounded integral kernel acts from L1 into a bounded output
region. All integrability edge cases are covered by the Bochner integral bound. -/
theorem eLpNorm_three_integral_kernel_le
    {Q V : Type*} [MeasurableSpace Q] [MeasurableSpace V]
    {μ : Measure V} {ν : Measure Q} (kernel : Q → V → ℂ) (f : V → ℂ)
    {S : Set Q} (hS : MeasurableSet S)
    (hg : AEStronglyMeasurable (fun q => ∫ v, kernel q v * f v ∂μ) ν)
    {b : ℝ} (_hb : 0 ≤ b) (hkernel : ∀ q v, ‖kernel q v‖ ≤ b)
    (hsupport : ∀ q, q ∉ S → ∀ v, kernel q v = 0) :
    eLpNorm (fun q => ∫ v, kernel q v * f v ∂μ) 3 ν ≤
      ENNReal.ofReal b * (∫⁻ v, ‖f v‖ₑ ∂μ) * ν S ^ ((1 : ℝ) / 3) := by
  have hbound (q : Q) :
      ‖∫ v, kernel q v * f v ∂μ‖ₑ ≤
        ENNReal.ofReal b * ∫⁻ v, ‖f v‖ₑ ∂μ := by
    refine (enorm_integral_le_lintegral_enorm _).trans ?_
    calc
      _ ≤ ∫⁻ v, ENNReal.ofReal b * ‖f v‖ₑ ∂μ := by
        apply lintegral_mono
        intro v
        change ‖kernel q v * f v‖ₑ ≤ ENNReal.ofReal b * ‖f v‖ₑ
        rw [enorm_mul]
        exact mul_le_mul' (by simpa only [ofReal_norm] using
          ENNReal.ofReal_le_ofReal (hkernel q v)) le_rfl
      _ = _ := lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
  have hzero (q : Q) (hq : q ∉ S) : (∫ v, kernel q v * f v ∂μ) = 0 := by
    simp [hsupport q hq]
  rw [eLpNorm_eq_lintegral_rpow_enorm_toReal (by norm_num : (3 : ℝ≥0∞) ≠ 0)
    (by norm_num : (3 : ℝ≥0∞) ≠ ⊤) hg]
  norm_num only [ENNReal.toReal_ofNat]
  calc
    _ ≤ (∫⁻ q, S.indicator (fun _ =>
        (ENNReal.ofReal b * ∫⁻ v, ‖f v‖ₑ ∂μ) ^ (3 : ℝ)) q ∂ν) ^ ((1 : ℝ) / 3) := by
      apply ENNReal.rpow_le_rpow _ (by norm_num)
      apply lintegral_mono
      intro q
      by_cases hq : q ∈ S
      · rw [Set.indicator_of_mem hq]
        exact ENNReal.rpow_le_rpow (hbound q) (by norm_num)
      · simp [hzero q hq, hq]
    _ = _ := by
      rw [lintegral_indicator_const hS, ENNReal.mul_rpow_of_nonneg _ _ (by norm_num),
        ← ENNReal.rpow_mul]
      norm_num

/-- The restricted form of the trivial kernel estimate. -/
theorem eLpNorm_three_integral_kernel_restricted_le
    {Q V : Type*} [MeasurableSpace Q] [MeasurableSpace V]
    {μ : Measure V} {ν : Measure Q} (kernel : Q → V → ℂ) (f : V → ℂ)
    {S : Set Q} (hS : MeasurableSet S)
    (hg : AEStronglyMeasurable (fun q => ∫ v, kernel q v * f v ∂μ) ν)
    {b : ℝ} (hb : 0 ≤ b) (hkernel : ∀ q v, ‖kernel q v‖ ≤ b)
    (hsupport : ∀ q, q ∉ S → ∀ v, kernel q v = 0)
    {F : Set V} (hF : MeasurableSet F)
    (hf : ∀ v, ‖f v‖ ≤ F.indicator (fun _ => (1 : ℝ)) v) :
    eLpNorm (fun q => ∫ v, kernel q v * f v ∂μ) 3 ν ≤
      ENNReal.ofReal b * μ F * ν S ^ ((1 : ℝ) / 3) := by
  refine (eLpNorm_three_integral_kernel_le kernel f hS hg hb hkernel hsupport).trans ?_
  exact mul_le_mul' (mul_le_mul' le_rfl (lintegral_enorm_le_measure hF hf)) le_rfl

end Submission.Lib.BR3Packet
