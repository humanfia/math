import Submission.Definitions.Def_Geometry_Equichordal_BoundaryFanData
import Submission.Definitions.Def_Geometry_Equichordal_ProjectiveCartesian

namespace Geometry.Equichordal

/-- The Cartesian phase of a finite signed fan based on the stable boundary germ. -/
noncomputable def boundaryFanPhase {cfg : GeneralizedConfig} (D : BoundaryFanData cfg)
    (w : List Bool) (z : ℂ) : ℂ × ℂ :=
  let Ψ := fanWordCurve (cfg.b : ℂ) D.B.μ (boundaryFanSeed D.B)
  semiProjectivePoint (cfg.b : ℂ) (Ψ w z).1 (Ψ w z).2

/-- Products of small endpoint parameters joined by an actual finite projective history. -/
def boundaryFanEndpointProductSet {cfg : GeneralizedConfig} (D : BoundaryFanData cfg)
    (r : ℝ) : Set ℂ :=
  {c | ∃ (N : ℕ) (u v : List Bool) (z t : ℂ)
    (H : CartesianProjectiveHistory (cfg.b : ℂ) N),
    ‖z‖ < r ∧ ‖t‖ < r ∧
    H.val 0 = affineToCP2 (-boundaryFanPhase D u z) ∧
    H.val (Fin.last N) = affineToCP2 (boundaryFanPhase D v t) ∧
    c = z * t / (D.B.μ : ℂ) ^ N}

/-- Word pairs having a projective history with parameters somewhere in a specified set. -/
def boundaryFanEndpointTypes {cfg : GeneralizedConfig} (D : BoundaryFanData cfg)
    (N : ℕ) (S : Set (ℂ × ℂ)) : Set (List Bool × List Bool) :=
  {w | ∃ p ∈ S, ∃ H : CartesianProjectiveHistory (cfg.b : ℂ) N,
    H.val 0 = affineToCP2 (-boundaryFanPhase D w.1 p.1) ∧
    H.val (Fin.last N) = affineToCP2 (boundaryFanPhase D w.2 p.2)}

end Geometry.Equichordal
