import ChallengeDeps
import Submission.Helpers
import Submission.MidEdge
import Submission.Phase
import Submission.Geometry
import Submission.Observable
import Submission.LocalCancellation
import Submission.LocalPartition
import Submission.LoopReversal
import Submission.LoopWinding
import Submission.Strip
import Submission.Reflection
import Submission.StripTopology
import Submission.BoundaryWinding
import Submission.EmbeddedArc
import Submission.MixedContour
import Submission.PolygonRotation
import Submission.WeakPolygonRotation
import Submission.ContourRotation
import Submission.CycleTopology
import Submission.HoneycombCycleSupport
import Submission.LoopPartition
import Submission.LocalConfiguration
import Submission.LocalTriplet
import Submission.LocalBijection
import Submission.LocalPair
import Submission.LocalIdentity
import Submission.PolygonWinding
import Submission.StripIdentity
import Submission.StripLimits
import Submission.CriticalDivergence
import Submission.GeneratingSeries
import Submission.ConnectiveSeries
import Submission.BridgeRecurrence
import Submission.BridgeDecomposition

open LeanEval.Combinatorics.HoneycombConnectiveConstant
open Filter Topology

namespace Submission

theorem honeycomb_connective_constant :
    Tendsto
      (fun n ↦ (walkCount n : ℝ) ^ (1 / n : ℝ))
      atTop
      (nhds (Real.sqrt (2 + Real.sqrt 2))) := by
  exact Submission.ConnectiveSeries.honeycomb_limit_of_series_bounds
    Submission.CriticalDivergence.critical_vertexSeries_not_summable
    Submission.BridgeDecomposition.subcritical_vertexSeries_summable

end Submission
