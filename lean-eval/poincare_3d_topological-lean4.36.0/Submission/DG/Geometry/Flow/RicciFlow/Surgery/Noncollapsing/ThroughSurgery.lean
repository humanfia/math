-- Copied from qinz1yang/differential-geometry@fd2f07fb (Apache-2.0; see NOTICE and
-- LICENSES/differential-geometry/): DifferentialGeometry/Geometry/Flow/RicciFlow/Surgery/Noncollapsing/ThroughSurgery.lean.
-- Changed: module names DifferentialGeometry.* -> Submission.DG.* in imports and `from`; `set_option maxSynthPendingDepth 3` (the library's lakefile option) added.
import Submission.DG.Geometry.Flow.RicciFlow.Surgery.Noncollapsing.ReducedVolumeBounds
import Submission.DG.Geometry.Flow.RicciFlow.Surgery.Topology.SmallScaleNoncollapsingThroughSurgery
import Submission.DG.Geometry.Flow.RicciFlow.Surgery.ReducedVolume.Monotonicity
import Submission.DG.Geometry.Flow.RicciFlow.Surgery.ReducedVolume.LocalUpperBound
import Submission.DG.Geometry.Flow.RicciFlow.Surgery.Topology.InitialRegularBlock

set_option maxSynthPendingDepth 3


set_option autoImplicit false

noncomputable section

open scoped Manifold ContDiff

namespace DifferentialGeometry.PDE.RicciFlow.Surgery.Topology

universe u

theorem noncollapsing_through_surgery (P₀ : OrientedThreeStage.{u})
    [SimplyConnectedSpace P₀.Carrier] (g₀ : P₀.Metric) :
    NoncollapsingThroughSurgery P₀ g₀ :=
  noncollapsingThroughSurgery_of_reducedVolume_of_smallScale P₀ g₀
    (historyReducedVolumeMonotone_holds.{u}) (historyReducedVolumeLocalUpperBound_holds.{u})
    (historyReducedVolumeInitialLowerBound_holds P₀ g₀)
    (smallScaleNoncollapsingThroughSurgery_of_simplyConnectedSpace P₀ g₀)

end DifferentialGeometry.PDE.RicciFlow.Surgery.Topology

end
