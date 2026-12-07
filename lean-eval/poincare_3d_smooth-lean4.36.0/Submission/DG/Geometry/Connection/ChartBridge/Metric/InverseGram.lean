-- Copied from qinz1yang/differential-geometry@fd2f07fb (Apache-2.0; see NOTICE and
-- LICENSES/differential-geometry/): DifferentialGeometry/Geometry/Connection/ChartBridge/Metric/InverseGram.lean.
-- Changed: module names DifferentialGeometry.* -> Submission.DG.* in imports and `from`; `set_option maxSynthPendingDepth 3` (the library's lakefile option) added.
import Submission.DG.Geometry.Operator.Gradient.Basic
import Submission.DG.Geometry.Metric.TensorInner.Cotangent.InverseMetric
import Submission.DG.Geometry.Metric.TensorInner.Tensor0S.Coordinates.MetricComparison

set_option maxSynthPendingDepth 3

open DifferentialGeometry.Geometry.Operator

noncomputable section

open Bundle Manifold
open scoped Manifold Topology ContDiff BigOperators Matrix

namespace DifferentialGeometry.Geometry.Connection

open DifferentialGeometry.Tensor0SBundle

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M]

theorem chartInvGram_inverse
    (g : SmoothRiemannianMetric I M) (alpha : M) {x : M}
    (hx : x ∈ (trivializationAt E (TangentSpace I) alpha).baseSet) :
    MetricInverseInBasis (I := I) g x
      (DifferentialGeometry.Tensor.Coordinates.chartBasisFamily (I := I) alpha hx)
      (fun i j => chartInvGramMatrix (I := I) g alpha x i j) := by
  classical
  have hgram : ∀ i j : Fin (Module.finrank ℝ E),
      g.inner x (DifferentialGeometry.Tensor.Coordinates.chartBasisFamily (I := I) alpha hx i)
          (DifferentialGeometry.Tensor.Coordinates.chartBasisFamily (I := I) alpha hx j) =
        DifferentialGeometry.Tensor.Coordinates.chartGramMatrix (I := I) g alpha x i j := by
    intro i j
    rw [DifferentialGeometry.Tensor.Coordinates.chartBasisFamily_apply, DifferentialGeometry.Tensor.Coordinates.chartBasisFamily_apply]
    exact (DifferentialGeometry.Tensor.Coordinates.chartGramMatrix_apply (I := I) g alpha x i j).symm
  intro i j
  refine ⟨?_, ?_⟩
  · simp only [hgram]
    rw [← Matrix.mul_apply,
      chartInvGramMatrix_mul_chartGramMatrix (I := I) g alpha hx,
      Matrix.one_apply]
  · simp only [hgram]
    rw [← Matrix.mul_apply,
      chartGramMatrix_mul_chartInvGramMatrix (I := I) g alpha hx,
      Matrix.one_apply]

end DifferentialGeometry.Geometry.Connection
