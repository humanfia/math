-- Copied from qinz1yang/differential-geometry@fd2f07fb (Apache-2.0; see NOTICE and
-- LICENSES/differential-geometry/): DifferentialGeometry/Analysis/Integration/Lp/Compact.lean.
-- Changed: module names DifferentialGeometry.* -> Submission.DG.* in imports and `from`; `set_option maxSynthPendingDepth 3` (the library's lakefile option) added.
import Mathlib.MeasureTheory.Function.LpSeminorm.Basic
import Mathlib.MeasureTheory.Function.StronglyMeasurable.Lemmas
import Mathlib.MeasureTheory.Measure.Regular
import Mathlib.MeasureTheory.Integral.IntegrableOn

set_option maxSynthPendingDepth 3


noncomputable section

open Set MeasureTheory
open scoped ENNReal

namespace MeasureTheory

variable {X F : Type*} [TopologicalSpace X] [T2Space X] [MeasurableSpace X] [BorelSpace X]
  [NormedAddCommGroup F] {μ : Measure X} [IsFiniteMeasureOnCompacts μ]

theorem ContinuousOn.memLp_restrict_compact {S : Set X} (hS : IsCompact S)
    {f : X → F} (hf : ContinuousOn f S) (p : ℝ≥0∞) : MemLp f p (μ.restrict S) := by
  let : IsFiniteMeasure (μ.restrict S) := isFiniteMeasure_restrict.mpr hS.measure_ne_top
  obtain ⟨C, hC⟩ := hS.exists_bound_of_continuousOn hf
  apply MemLp.of_bound (hf.aestronglyMeasurable_of_isCompact hS hS.measurableSet) C
  filter_upwards [ae_restrict_mem hS.measurableSet] with x hx
  exact hC x hx

end MeasureTheory

end
