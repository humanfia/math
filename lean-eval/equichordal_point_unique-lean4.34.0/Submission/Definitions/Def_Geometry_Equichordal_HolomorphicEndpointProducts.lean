import Submission.Definitions.Def_Geometry_Equichordal_FanEndpointProducts

namespace Geometry.Equichordal

open Metric Set

/-- Endpoint products realized on a disk by two unramified holomorphic parameters
and pointwise actual projective histories with fixed length and endpoint words. -/
def boundaryFanHolomorphicProductSet {cfg : GeneralizedConfig}
    (D : BoundaryFanData cfg) (r : ℝ) : Set ℂ :=
  {c | ∃ (N : ℕ) (A B : List Bool) (a : ℂ) (ε : ℝ) (u v : ℂ → ℂ),
    0 < ε ∧
    AnalyticOnNhd ℂ u (ball a ε) ∧ AnalyticOnNhd ℂ v (ball a ε) ∧
    (∀ z ∈ ball a ε, deriv u z ≠ 0 ∧ deriv v z ≠ 0) ∧
    (∀ z ∈ ball a ε, ‖u z‖ < r ∧ ‖v z‖ < r ∧
      ∃ H : CartesianProjectiveHistory (cfg.b : ℂ) N,
        H.val 0 = affineToCP2 (-boundaryFanPhase D A (u z)) ∧
        H.val (Fin.last N) = affineToCP2 (boundaryFanPhase D B (v z))) ∧
    c = u a * v a / (D.B.μ : ℂ) ^ N}

end Geometry.Equichordal
