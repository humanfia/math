/-
Adapted from: here:o023
-/

import Mathlib

/-!
The norm option in the canonical root score, for a restricted input.
-/

open MeasureTheory
open scoped ENNReal

namespace Submission.Lib.BR3Packet

/-- For a restricted input, the L2 norm option has the same volume dependence as
all the root aperture scores: `‖f‖₂³ ≤ U^(1/2) μ(F)` when `μ(F) ≤ U`. -/
theorem restricted_root_norm_bound
    {V : Type*} [MeasurableSpace V] {μ : Measure V}
    {f : V → ℂ} (hf : AEStronglyMeasurable f μ) {F : Set V} (hF : MeasurableSet F)
    (hbound : ∀ v, ‖f v‖ ≤ F.indicator (fun _ => (1 : ℝ)) v)
    {U : ℝ≥0∞} (hU : μ F ≤ U) :
    eLpNorm f 2 μ ^ 3 ≤ U ^ ((1 : ℝ) / 2) * μ F := by
  have hnorm : eLpNorm f 2 μ ≤ μ F ^ ((1 : ℝ) / 2) := by
    have h := eLpNorm_mono_real (p := 2) hf hbound
    rw [eLpNorm_indicator_const hF.nullMeasurableSet (by norm_num : (2 : ℝ≥0∞) ≠ 0)
      (by norm_num : (2 : ℝ≥0∞) ≠ ⊤)] at h
    simpa using h
  calc
    _ ≤ (μ F ^ ((1 : ℝ) / 2)) ^ 3 := pow_le_pow_left' hnorm 3
    _ = μ F ^ ((1 : ℝ) / 2) * μ F := by
      rw [← ENNReal.rpow_natCast _ 3, ← ENNReal.rpow_mul,
        show ((1 : ℝ) / 2) * ((3 : ℕ) : ℝ) = (1 / 2 : ℝ) + 1 by norm_num,
        ENNReal.rpow_add_of_nonneg _ _ (by norm_num) (by norm_num), ENNReal.rpow_one]
    _ ≤ _ := mul_le_mul' (ENNReal.rpow_le_rpow hU (by norm_num)) le_rfl

end Submission.Lib.BR3Packet
