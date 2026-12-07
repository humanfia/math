-- Copied from qinz1yang/differential-geometry@fd2f07fb (Apache-2.0; see NOTICE and
-- LICENSES/differential-geometry/): DifferentialGeometry/Geometry/Metric/RoundCylinder.lean.
-- Changed: module names DifferentialGeometry.* -> Submission.DG.* in imports and `from`; `set_option maxSynthPendingDepth 3` (the library's lakefile option) added.
import Submission.DG.Geometry.Metric.Cylinder
import Submission.DG.Geometry.Metric.Sphere.Round.Metric
import Submission.DG.Geometry.Metric.Scaling

set_option maxSynthPendingDepth 3


noncomputable section
open scoped Manifold ContDiff RealInnerProductSpace
open DifferentialGeometry DifferentialGeometry.Geometry

namespace DifferentialGeometry.Geometry.Metric

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {n : ℕ} [Fact (Module.finrank ℝ E = n + 1)]

def roundCylinderMetric :
    SmoothRiemannianMetric ((𝓡 n).prod 𝓘(ℝ)) (Metric.sphere (0 : E) 1 × ℝ) :=
  cylinderMetric (scaleMetric 2 (by norm_num) (roundMetric (E := E) (n := n)))

@[simp] theorem roundCylinderMetric_inner (x : Metric.sphere (0 : E) 1 × ℝ)
    (v w : TangentSpace ((𝓡 n).prod 𝓘(ℝ)) x) :
    (roundCylinderMetric (E := E) (n := n)).inner x v w =
      2 * inner ℝ (dIncl x.1 v.1) (dIncl x.1 w.1) + v.2 * w.2 := by
  rw [roundCylinderMetric, cylinderMetric_inner]
  exact congrArg (fun a : ℝ ↦ 2 * a + v.2 * w.2) (roundMetric_inner x.1 v.1 w.1)

end DifferentialGeometry.Geometry.Metric
