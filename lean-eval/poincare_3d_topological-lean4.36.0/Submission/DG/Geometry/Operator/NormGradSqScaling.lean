-- Copied from qinz1yang/differential-geometry@fd2f07fb (Apache-2.0; see NOTICE and
-- LICENSES/differential-geometry/): DifferentialGeometry/Geometry/Operator/NormGradSqScaling.lean.
-- Changed: module names DifferentialGeometry.* -> Submission.DG.* in imports and `from`; `set_option maxSynthPendingDepth 3` (the library's lakefile option) added.
import Submission.DG.Geometry.Operator.Gradient.NormSquared
import Submission.DG.Geometry.Operator.Scaling

set_option maxSynthPendingDepth 3


set_option autoImplicit false

noncomputable section

open Bundle Manifold
open scoped Manifold ContDiff

namespace DifferentialGeometry.Geometry.Operator

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace Real E]
  [FiniteDimensional Real E]
variable {H : Type*} [TopologicalSpace H]
variable {I : ModelWithCorners Real E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

theorem normGradSqFun_scaleMetric
    (c : Real) (hc : 0 < c) (g : SmoothRiemannianMetric I M)
    (f : M → Real) (x : M) :
    normGradSqFun (I := I) (scaleMetric (I := I) c hc g) f x =
      c⁻¹ * normGradSqFun (I := I) g f x := by
  rw [normGradSqFun_def, normGradSqFun_def]
  rw [show gradFun (I := I) (scaleMetric (I := I) c hc g) f x =
      c⁻¹ • gradFun (I := I) g f x by
    exact gradientFun_scale (I := I) c hc g f x]
  rw [scaleMetric_inner]
  simp only [map_smul, smul_apply, smul_eq_mul]
  field_simp [ne_of_gt hc]

end DifferentialGeometry.Geometry.Operator
