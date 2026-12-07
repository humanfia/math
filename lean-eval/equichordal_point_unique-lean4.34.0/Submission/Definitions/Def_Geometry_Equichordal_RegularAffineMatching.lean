import Submission.Definitions.Def_Geometry_Equichordal_RegularAffineTrajectories

namespace Geometry.Equichordal

/-- Pairs of actual regular affine trajectories with opposite initial phases.
The topology is the subspace topology of the product of the two open regular loci. -/
abbrev RawBoundaryTrajectory.RegularAffineMatching {cfg : GeneralizedConfig}
    {D : BoundaryFanData cfg} (T : RawBoundaryTrajectory cfg D) :=
  {xy : T.regularAffineLocus × T.regularAffineLocus //
    T.regularAffinePhase xy.1 = -T.regularAffinePhase xy.2}

end Geometry.Equichordal
