import Submission.P2M.Sol_6743f102a76e4d3db7908a655509776e
import Submission.Definitions.Def_Geometry_Equichordal_CenteredBoundaryOrbits
import Submission.Definitions.Def_Geometry_Equichordal_BoundaryKoenigsPair

open Geometry.Equichordal LeanEval.Geometry.Equichordal
open Topology Filter Metric Set Function
set_option maxHeartbeats 1000000 in
theorem Geometry.Equichordal.boundary_koenigs_global_stable_parametrization (cfg : GeneralizedConfig)
    (D : CenteredBoundaryOrbitData cfg)
    (K : BoundaryKoenigsPair (frontier cfg.K) cfg.b) :
    ∃ Φ : ℝ → frontier cfg.K,
      IsOpenEmbedding Φ ∧ AnalyticOnNhd ℝ (fun t => (Φ t : Plane)) univ ∧
      range Φ = {p : frontier cfg.K | (p : Plane) ≠ axisPoint (1 / 2)} ∧
      (Φ 0 : Plane) = axisPoint (-1 / 2) ∧
      (∀ t : ℝ, (t : ℂ) ∈ ball (0 : ℂ) K.ε →
        complexifyPoint (Φ t) = K.Φs (t : ℂ)) ∧
      (∀ t : ℝ, Φ (K.μ * t) = D.U (Φ t)) := by
  first
    | (revert cfg D K; exact @_root_.P2M_Sol_6743f102a76e4d3db7908a655509776e.solution)
    | (revert cfg D K; exact no_implicit_lambda% _root_.P2M_Sol_6743f102a76e4d3db7908a655509776e.solution)
    | (revert cfg D K; exact _root_.P2M_Sol_6743f102a76e4d3db7908a655509776e.solution)
    | (apply _root_.P2M_Sol_6743f102a76e4d3db7908a655509776e.solution <;> assumption)
    | exact _root_.P2M_Sol_6743f102a76e4d3db7908a655509776e.solution
    | (intros; apply _root_.P2M_Sol_6743f102a76e4d3db7908a655509776e.solution <;> assumption)
