-- Copied from qinz1yang/differential-geometry@fd2f07fb (Apache-2.0; see NOTICE and
-- LICENSES/differential-geometry/): DifferentialGeometry/Geometry/Metric/Distance/Lipschitz.lean.
-- Changed: module names DifferentialGeometry.* -> Submission.DG.* in imports and `from`; `set_option maxSynthPendingDepth 3` (the library's lakefile option) added.
import Submission.DG.Geometry.Metric.Distance.Finiteness
import Mathlib.Tactic.Linarith

set_option maxSynthPendingDepth 3


set_option autoImplicit false
open DifferentialGeometry
open scoped Manifold ContDiff ENNReal

namespace DifferentialGeometry.Geometry.Metric

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]


theorem riemannianDistance_toReal_lipschitz
    [PreconnectedSpace M]
    (g : SmoothRiemannianMetric I M) (p : M) :
    ∀ x y : M,
      edist ((riemannianEDistOf g p x).toReal)
        ((riemannianEDistOf g p y).toReal) ≤ riemannianEDistOf g x y := by
  intro x y
  have hpx := riemannianEDistOf_ne_top (I := I) g p x
  have hpy := riemannianEDistOf_ne_top (I := I) g p y
  have hxy := riemannianEDistOf_ne_top (I := I) g x y
  have hyx := riemannianEDistOf_ne_top (I := I) g y x
  have h1 := riemannianEDistOf_toReal_triangle (I := I) g p x y hpx hxy
  have h2 := riemannianEDistOf_toReal_triangle (I := I) g p y x hpy hyx
  have habs : |(riemannianEDistOf g p x).toReal -
      (riemannianEDistOf g p y).toReal| ≤
      (riemannianEDistOf g x y).toReal := by
    rw [abs_le]
    rw [riemannianEDistOf_comm (I := I) g y x] at h2
    constructor <;> linarith
  rw [edist_dist, Real.dist_eq]
  rw [← ENNReal.ofReal_toReal hxy]
  exact ENNReal.ofReal_le_ofReal habs

end DifferentialGeometry.Geometry.Metric
