-- Copied from qinz1yang/differential-geometry@fd2f07fb (Apache-2.0; see NOTICE and
-- LICENSES/differential-geometry/): DifferentialGeometry/Topology/ThreeManifold/ConnectedSum/OrientedLawsAssembly.lean.
-- Changed: module names DifferentialGeometry.* -> Submission.DG.* in imports and `from`; `set_option maxSynthPendingDepth 3` (the library's lakefile option) added.
import Submission.DG.Topology.ThreeManifold.ConnectedSum.AssociativeFlattening
import Submission.DG.Topology.ThreeManifold.ConnectedSum.OrientedLaws
import Submission.DG.Topology.ThreeManifold.ConnectedSum.OrientedTransport

set_option maxSynthPendingDepth 3


set_option autoImplicit false
noncomputable section

namespace DifferentialGeometry.Topology

universe u

theorem binaryConnectedSumLaws_holds : binaryConnectedSumLaws.{u} :=
  binaryConnectedSumLaws_of_unit_assoc_comm_transport sphereUnitLaws_holds
    connectedSumCommutative_holds connectedSumAssociative_holds
    connectedSumOrientedTransport_holds

theorem connectedSumLaws_holds : connectedSumLaws.{u} :=
  connectedSumLaws_of_binaryConnectedSumLaws binaryConnectedSumLaws_holds

end DifferentialGeometry.Topology
