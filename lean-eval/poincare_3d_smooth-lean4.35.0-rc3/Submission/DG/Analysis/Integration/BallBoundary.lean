-- Copied from qinz1yang/differential-geometry@fd2f07fb (Apache-2.0; see NOTICE and
-- LICENSES/differential-geometry/): DifferentialGeometry/Analysis/Integration/BallBoundary.lean.
-- Changed: module names DifferentialGeometry.* -> Submission.DG.* in imports and `from`; `set_option maxSynthPendingDepth 3` (the library's lakefile option) added.
import Mathlib.MeasureTheory.Constructions.BorelSpace.Metric
import Mathlib.MeasureTheory.Measure.Restrict

set_option maxSynthPendingDepth 3


open Metric

namespace MeasureTheory

variable {X : Type*} [PseudoMetricSpace X] [MeasurableSpace X] [OpensMeasurableSpace X]
  {μ : Measure X} {c : X} {r : ℝ}

theorem ae_mem_ball_of_measure_sphere_eq_zero (h : μ (sphere c r) = 0) :
    ∀ᵐ x ∂μ.restrict (closedBall c r), x ∈ ball c r := by
  have hzero : ∀ᵐ x ∂μ, x ∉ sphere c r := by
    rw [ae_iff]
    convert h using 1
    congr 1
    ext x
    simp only [Set.mem_ofPred_eq, not_not]
  filter_upwards [ae_restrict_mem measurableSet_closedBall, ae_restrict_of_ae hzero] with x hx hxn
  exact lt_of_le_of_ne hx hxn

end MeasureTheory
