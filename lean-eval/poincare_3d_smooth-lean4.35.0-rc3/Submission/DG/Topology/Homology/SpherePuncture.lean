-- Copied from qinz1yang/differential-geometry@fd2f07fb (Apache-2.0; see NOTICE and
-- LICENSES/differential-geometry/): DifferentialGeometry/Topology/Homology/SpherePuncture.lean.
-- Changed: module names DifferentialGeometry.* -> Submission.DG.* in imports and `from`; `set_option maxSynthPendingDepth 3` (the library's lakefile option) added.
import Submission.DG.External.CanonicalTopology.Topology.Homology.SpherePuncture

set_option maxSynthPendingDepth 3


noncomputable section

open ContinuousMap Set Metric
open scoped Topology

universe u

namespace DifferentialGeometry.Topology

variable {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

theorem integralSingularHomology_subsingleton_of_punctured_sphere (n : ℕ) (hn : n ≠ 0)
    (v : sphere (0 : E) 1) :
    Subsingleton (integralSingularHomology n ({v}ᶜ : Set (sphere (0 : E) 1))) := by
  let := spherePuncture_contractible v
  exact integralSingularHomology_subsingleton_of_contractible n hn _

end DifferentialGeometry.Topology
