-- Copied from qinz1yang/differential-geometry@fd2f07fb (Apache-2.0; see NOTICE and
-- LICENSES/differential-geometry/): DifferentialGeometry/Topology/Connected/FiniteEDistance.lean.
-- Changed: module names DifferentialGeometry.* -> Submission.DG.* in imports and `from`; `set_option maxSynthPendingDepth 3` (the library's lakefile option) added.
import Submission.DG.Topology.EMetricSpace.CompactImage

set_option maxSynthPendingDepth 3


namespace DifferentialGeometry.Analysis

theorem edist_ne_top_of_preconnected {X : Type*} [PseudoEMetricSpace X] [PreconnectedSpace X]
    (x y : X) : edist x y ≠ ⊤ :=
  (EMetric.edist_lt_top_of_continuous_of_preconnected (f := id) continuous_id x y).ne

end DifferentialGeometry.Analysis
