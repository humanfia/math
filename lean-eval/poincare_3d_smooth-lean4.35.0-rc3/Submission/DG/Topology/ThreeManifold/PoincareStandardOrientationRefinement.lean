-- Copied from qinz1yang/differential-geometry@fd2f07fb (Apache-2.0; see NOTICE and
-- LICENSES/differential-geometry/): DifferentialGeometry/Topology/ThreeManifold/PoincareStandardSumClosed.lean, DifferentialGeometry/Topology/ThreeManifold/PoincareStandardSumClosedAssociative.lean, DifferentialGeometry/Topology/ThreeManifold/PoincareStandardOrientationRefinement.lean.
-- Changed: module names DifferentialGeometry.* -> Submission.DG.* in imports and `from`; `set_option maxSynthPendingDepth 3` (the library's lakefile option) added; files concatenated in import order, each in its own `section`.
import Submission.DG.Topology.ThreeManifold.PoincareStandardOriented
import Submission.DG.Topology.ThreeManifold.ConnectedSum.OrientedTransport
import Submission.DG.Topology.ThreeManifold.ConnectedSum.OrientedLaws
import Submission.DG.Topology.ThreeManifold.ConnectedSum.AssociativeFlattening

set_option maxSynthPendingDepth 3

-- ====== begin DifferentialGeometry/Topology/ThreeManifold/PoincareStandardSumClosed.lean ======
section


set_option autoImplicit false
noncomputable section

open scoped Manifold ContDiff

namespace DifferentialGeometry.Topology

universe u

theorem poincareStandardSumClosed_of_unit_commutative_associative
    (hunit : sphereUnitLaws.{u}) (hcomm : connectedSumCommutative.{u})
    (hassoc : connectedSumAssociative.{u})
    (hup : ∀ F : ConnectedClosedOrientedManifold.{u} 3,
      isPoincareStandard F.Carrier → isOrientedPoincareStandard F.toClosedOrientedManifold) :
    poincareStandardSumClosed.{u} :=
  poincareStandardSumClosed_of_isOrientedPoincareStandardSumClosed
    (isOrientedPoincareStandardSumClosed_of_connectedSumLaws
      (connectedSumLaws_of_unit_commutative_associative hunit hcomm hassoc)) hup

end DifferentialGeometry.Topology
end
end
-- ====== end DifferentialGeometry/Topology/ThreeManifold/PoincareStandardSumClosed.lean ======

-- ====== begin DifferentialGeometry/Topology/ThreeManifold/PoincareStandardSumClosedAssociative.lean ======
section


set_option autoImplicit false
noncomputable section

open scoped Manifold ContDiff

namespace DifferentialGeometry.Topology

universe u

theorem poincareStandardSumClosed_of_associative
    (hassoc : connectedSumAssociative.{u})
    (hup : ∀ F : ConnectedClosedOrientedManifold.{u} 3,
      isPoincareStandard F.Carrier → isOrientedPoincareStandard F.toClosedOrientedManifold) :
    poincareStandardSumClosed.{u} :=
  poincareStandardSumClosed_of_unit_commutative_associative
    sphereUnitLaws_holds connectedSumCommutative_holds hassoc hup

end DifferentialGeometry.Topology
end
end
-- ====== end DifferentialGeometry/Topology/ThreeManifold/PoincareStandardSumClosedAssociative.lean ======

-- ====== begin DifferentialGeometry/Topology/ThreeManifold/PoincareStandardOrientationRefinement.lean ======
section


set_option autoImplicit false
noncomputable section

open scoped Manifold ContDiff

namespace DifferentialGeometry.Topology

universe u

def poincareStandardOrientationRefinement : Prop :=
  ∀ F : ConnectedClosedOrientedManifold.{u} 3,
    isPoincareStandard F.Carrier → isOrientedPoincareStandard F.toClosedOrientedManifold

theorem poincareStandardSumClosed_of_orientationRefinement
    (h : poincareStandardOrientationRefinement.{u}) : poincareStandardSumClosed.{u} :=
  poincareStandardSumClosed_of_associative connectedSumAssociative_holds h

end DifferentialGeometry.Topology
end
end
-- ====== end DifferentialGeometry/Topology/ThreeManifold/PoincareStandardOrientationRefinement.lean ======
