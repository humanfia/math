-- Copied from qinz1yang/differential-geometry@fd2f07fb (Apache-2.0; see NOTICE and
-- LICENSES/differential-geometry/): DifferentialGeometry/Analysis/Calculus/Cutoff/Clamp/RadialBump.lean.
-- Changed: module names DifferentialGeometry.* -> Submission.DG.* in imports and `from`; `set_option maxSynthPendingDepth 3` (the library's lakefile option) added.
import Mathlib.Analysis.Calculus.BumpFunction.Basic

set_option maxSynthPendingDepth 3


set_option autoImplicit false

namespace ContDiffBump

open Set
open scoped ContDiff

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace Real E]
  [HasContDiffBump E]


noncomputable def radial (b : ContDiffBump (0 : E)) (x : E) : E :=
  b x • x


theorem radial_contDiff (b : ContDiffBump (0 : E)) :
    ContDiff Real (∞ : WithTop ℕ∞) b.radial := by
  exact b.contDiff.smul contDiff_id


theorem radial_mapsTo (b : ContDiffBump (0 : E)) :
    MapsTo b.radial Set.univ (Metric.ball 0 b.rOut) := by
  intro x _hx
  by_cases hbx : b x = 0
  · rw [radial, hbx, zero_smul, Metric.mem_ball, dist_self]
    exact b.rOut_pos
  · have hxout : x ∈ Metric.ball (0 : E) b.rOut := by
      rw [← b.support_eq]
      exact hbx
    rw [Metric.mem_ball, dist_zero_right] at hxout ⊢
    rw [radial, norm_smul, Real.norm_eq_abs, abs_of_nonneg b.nonneg]
    calc
      b x * ‖x‖ ≤ 1 * ‖x‖ :=
        mul_le_mul_of_nonneg_right b.le_one (norm_nonneg x)
      _ = ‖x‖ := one_mul _
      _ < b.rOut := hxout


theorem radial_eq_self (b : ContDiffBump (0 : E)) {x : E}
    (hx : x ∈ Metric.closedBall 0 b.rIn) : b.radial x = x := by
  rw [radial, b.one_of_mem_closedBall hx, one_smul]

end ContDiffBump
