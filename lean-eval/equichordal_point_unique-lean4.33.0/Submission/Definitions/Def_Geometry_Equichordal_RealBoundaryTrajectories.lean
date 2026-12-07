import Submission.Definitions.Def_Geometry_Equichordal_RawBoundaryTrajectories

namespace Geometry.Equichordal

open LeanEval.Geometry.Equichordal Set

/-- The points of the raw stable trajectory all of whose forward phases lie on the
actual real frontier. -/
def RawBoundaryTrajectory.realLocus {cfg : GeneralizedConfig} {D : BoundaryFanData cfg}
    (T : RawBoundaryTrajectory cfg D) :
    Set (DirectLimit (BoundaryAnchoredHistory D) T.transition) :=
  {x | ∀ k : ℕ, ∃ p : Plane, p ∈ frontier cfg.K ∧
    T.phase (T.shift^[k] x) = affineToCP2 (complexifyPoint p)}

end Geometry.Equichordal
