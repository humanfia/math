-- Copied from qinz1yang/differential-geometry@fd2f07fb (Apache-2.0; see NOTICE and
-- LICENSES/differential-geometry/): DifferentialGeometry/Topology/ThreeManifold/ConnectedSum/Finite.lean.
-- Changed: module names DifferentialGeometry.* -> Submission.DG.* in imports and `from`; `set_option maxSynthPendingDepth 3` (the library's lakefile option) added.
import Submission.DG.Topology.ThreeManifold.ConnectedSum.Construction
import Submission.DG.Topology.ThreeManifold.StandardSphere

set_option maxSynthPendingDepth 3


noncomputable section

namespace DifferentialGeometry.Topology

universe u v

def finiteConnectedSum : List (ConnectedClosedOrientedManifold.{u} 3) →
    ConnectedClosedOrientedManifold.{u} 3
  | [] => standardThreeSphereLift
  | [M] => M
  | M :: N :: L => connectedSum M (finiteConnectedSum (N :: L))

@[simp]
theorem finiteConnectedSum_nil :
    finiteConnectedSum ([] : List (ConnectedClosedOrientedManifold.{u} 3)) =
      standardThreeSphereLift := rfl

@[simp]
theorem finiteConnectedSum_singleton (M : ConnectedClosedOrientedManifold.{u} 3) :
    finiteConnectedSum [M] = M := rfl

@[simp]
theorem finiteConnectedSum_cons_cons (M N : ConnectedClosedOrientedManifold.{u} 3)
    (L : List (ConnectedClosedOrientedManifold.{u} 3)) :
    finiteConnectedSum (M :: N :: L) = connectedSum M (finiteConnectedSum (N :: L)) := rfl

end DifferentialGeometry.Topology
