-- Copied from qinz1yang/differential-geometry@fd2f07fb (Apache-2.0; see NOTICE and
-- LICENSES/differential-geometry/): DifferentialGeometry/Topology/Homology/TriangleBoundaryDegree.lean.
-- Changed: module names DifferentialGeometry.* -> Submission.DG.* in imports and `from`; `set_option maxSynthPendingDepth 3` (the library's lakefile option) added.
import Submission.DG.Topology.Homology.ContractibleCoverSignFunctional
import Submission.DG.Topology.Homology.TriangleRayComplement
import Submission.DG.External.CanonicalTopology.Topology.Homology.EuclideanLocalVanishing
import Submission.DG.Topology.Homology.TriangleBoundary

set_option maxSynthPendingDepth 3


noncomputable section

namespace DifferentialGeometry.Topology.SimplexDegree

universe u

private instance : PathConnectedSpace puncturedPlane.{u} :=
  puncturedSpace_pathConnected_of_finrank (liftedSphereSpace.{u} 0)
    (by rw [liftedSphereSpace_finrank]; norm_num)

private instance : ContractibleSpace puncturedPlanePositiveRayComplement.{u} :=
  puncturedPlanePositiveRayComplement_contractibleSpace

private instance : ContractibleSpace puncturedPlaneNegativeRayComplement.{u} :=
  puncturedPlaneNegativeRayComplement_contractibleSpace

def puncturedPlaneDiagonalDegree : integralSingularHomology 1 puncturedPlane.{u} →ₗ[ℤ] ℤ :=
  integralHomologyOneCoverSignFunctional puncturedPlanePositiveRayComplement
    puncturedPlaneNegativeRayComplement isOpen_puncturedPlanePositiveRayComplement
    isOpen_puncturedPlaneNegativeRayComplement puncturedPlaneRayComplements_cover
    puncturedPlaneRayOverlapSign true


theorem puncturedPlaneDiagonalDegree_standardTriangleBoundaryClass :
    puncturedPlaneDiagonalDegree standardTriangleBoundaryClass.{u} = 1 := by
  change integralHomologyOneCoverSignFunctional puncturedPlanePositiveRayComplement
    puncturedPlaneNegativeRayComplement isOpen_puncturedPlanePositiveRayComplement
    isOpen_puncturedPlaneNegativeRayComplement puncturedPlaneRayComplements_cover
    puncturedPlaneRayOverlapSign true
      (integralHomologyClassOf 0 (integralChainHom 1 standardTriangleBoundaryChain) _) = 1
  rw [integralHomologyOneCoverSignFunctional_apply
    puncturedPlanePositiveRayComplement puncturedPlaneNegativeRayComplement
    isOpen_puncturedPlanePositiveRayComplement isOpen_puncturedPlaneNegativeRayComplement
    puncturedPlaneRayComplements_cover puncturedPlaneRayOverlapSign true
    (integralChainHom 1 standardTriangleBoundaryChain) _
    trianglePositiveEdgeChain triangleNegativeEdgeChain triangleEdgeChain_split
    (triangleOverlapVertex 0) (triangleOverlapVertex 1) triangleEdgeBoundaryChain_inclusion]
  simp [puncturedPlaneRayOverlapSign_apply, triangleOverlapVertex, standardTriangleVertex]

end DifferentialGeometry.Topology.SimplexDegree
