-- Copied from qinz1yang/differential-geometry@fd2f07fb (Apache-2.0; see NOTICE and
-- LICENSES/differential-geometry/): DifferentialGeometry/Geometry/Geodesic/Minimizing/TriangleEquality.lean.
-- Changed: module names DifferentialGeometry.* -> Submission.DG.* in imports and `from`; `set_option maxSynthPendingDepth 3` (the library's lakefile option) added.
import Submission.DG.Geometry.Comparison.Toponogov.CompleteTriangleEquality

set_option maxSynthPendingDepth 3


namespace DifferentialGeometry.Geometry.Riemannian

export DifferentialGeometry.PDE.RicciFlow.Perelman.CanonicalNeighborhood
  (intrinsicGeodesic_continues_of_distance_add unit_intrinsic_vector_eq_of_short_endpoint
    exists_intrinsicGeodesic_eq_short_metric_segment
    exists_intrinsicGeodesic_eq_centered_metric_segment)

end DifferentialGeometry.Geometry.Riemannian
