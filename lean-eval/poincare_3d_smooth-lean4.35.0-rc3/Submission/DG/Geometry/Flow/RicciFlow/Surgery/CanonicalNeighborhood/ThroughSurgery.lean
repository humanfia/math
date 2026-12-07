-- Copied from qinz1yang/differential-geometry@fd2f07fb (Apache-2.0; see NOTICE and
-- LICENSES/differential-geometry/): DifferentialGeometry/Geometry/Flow/RicciFlow/Surgery/CanonicalNeighborhood/ThroughSurgery.lean.
-- Changed: module names DifferentialGeometry.* -> Submission.DG.* in imports and `from`; `set_option maxSynthPendingDepth 3` (the library's lakefile option) added.
import Submission.DG.Geometry.Flow.RicciFlow.Surgery.CanonicalNeighborhood.UniformEstimates
import Submission.DG.Geometry.Flow.RicciFlow.Surgery.Pinching.ThroughSurgery
import Submission.DG.Geometry.Flow.RicciFlow.Surgery.Noncollapsing.ThroughSurgery
import Submission.DG.Geometry.Flow.RicciFlow.Surgery.CanonicalNeighborhood.Continuation

set_option maxSynthPendingDepth 3


set_option autoImplicit false

noncomputable section

open scoped Manifold ContDiff

namespace DifferentialGeometry.PDE.RicciFlow.Surgery.Topology

universe u

theorem canonical_neighborhoods_through_surgery (P₀ : OrientedThreeStage.{u})
    [SimplyConnectedSpace P₀.Carrier] (g₀ : P₀.Metric) :
    CanonicalNeighborhoodsThroughSurgeryStrong P₀ g₀ :=
  canonicalNeighborhoodsThroughSurgeryStrong_of_leaves P₀ g₀
    (pinchingThroughSurgery P₀ g₀) (noncollapsing_through_surgery P₀ g₀)
    (canonical_neighborhood_continuation P₀ g₀) (spatial_canonical_continuation P₀ g₀)

end DifferentialGeometry.PDE.RicciFlow.Surgery.Topology

end
