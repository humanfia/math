-- Copied from qinz1yang/differential-geometry@fd2f07fb (Apache-2.0; see NOTICE and
-- LICENSES/differential-geometry/): DifferentialGeometry/Geometry/Geodesic/Chart/OpenSubtype.lean.
-- Changed: module names DifferentialGeometry.* -> Submission.DG.* in imports and `from`; `set_option maxSynthPendingDepth 3` (the library's lakefile option) added.
import Submission.DG.Geometry.Geodesic.Equation.Basic

set_option maxSynthPendingDepth 3


noncomputable section

open scoped ContDiff Manifold

namespace DifferentialGeometry.Geometry.Riemannian.Geodesic

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
  [FiniteDimensional ℝ F]

theorem chartChristoffelContraction_opens_basepoint_eq
    (U : TopologicalSpace.Opens F) (G : SmoothRiemannianMetric 𝓘(ℝ, F) U)
    (α β : U) (v w y : F) :
    chartChristoffelContraction G α v w y =
      chartChristoffelContraction G β v w y := by
  rfl

end DifferentialGeometry.Geometry.Riemannian.Geodesic
