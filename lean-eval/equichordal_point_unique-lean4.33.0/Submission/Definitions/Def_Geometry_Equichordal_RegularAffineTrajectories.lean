import Submission.Definitions.Def_Geometry_Equichordal_RealBoundaryTrajectories
import Submission.Definitions.Def_Geometry_Equichordal_AffineCovering

namespace Geometry.Equichordal

/-- The actual raw trajectories whose every forward phase is affine and avoids
both centered isotropic discriminants. -/
def RawBoundaryTrajectory.regularAffineLocus {cfg : GeneralizedConfig}
    {D : BoundaryFanData cfg} (T : RawBoundaryTrajectory cfg D) :
    Set (DirectLimit (BoundaryAnchoredHistory D) T.transition) :=
  {x | ∀ k : ℕ, ∃ p : ℂ × ℂ,
    T.phase (T.shift^[k] x) = affineToCP2 p ∧
    affineDiscriminant (cfg.b : ℂ) p ≠ 0 ∧
    affineDiscriminant (-(cfg.b : ℂ)) p ≠ 0}

/-- The affine initial phase of a regular raw trajectory. Its value is uniquely
determined by projectivization. -/
noncomputable def RawBoundaryTrajectory.regularAffinePhase {cfg : GeneralizedConfig}
    {D : BoundaryFanData cfg} (T : RawBoundaryTrajectory cfg D)
    (x : T.regularAffineLocus) : ℂ × ℂ :=
  Classical.choose (x.property 0)

end Geometry.Equichordal
