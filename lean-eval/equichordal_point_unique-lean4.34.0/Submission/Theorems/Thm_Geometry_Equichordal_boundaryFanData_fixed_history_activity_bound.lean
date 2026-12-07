import Submission.P2M.Sol_a9b0c72410224b4387463870ae9ba5d3
import Submission.Definitions.Def_Geometry_Equichordal_BoundaryFanData
import Submission.Definitions.Def_Geometry_Equichordal_FanCharacteristics
import Submission.Definitions.Def_Geometry_Equichordal_ProjectiveCartesian
import Mathlib.Analysis.Normed.Group.Continuity

open Geometry.Equichordal Metric Set Filter Topology
set_option maxHeartbeats 1000000 in
theorem Geometry.Equichordal.boundaryFanData_fixed_history_activity_bound (cfg : GeneralizedConfig) (D : BoundaryFanData cfg) (R : ℝ) (hR : 0 < R) :
    let Ψ := fanWordCurve (cfg.b : ℂ) D.B.μ (boundaryFanSeed D.B)
    let Φ := fun (w : List Bool) (z : ℂ) =>
      semiProjectivePoint (cfg.b : ℂ) (Ψ w z).1 (Ψ w z).2
    ∃ r : ℝ, 0 < r ∧ r < R ∧ r < D.r ∧ ∀ N : ℕ, ∃ K : ℕ,
      ∀ (u v : List Bool) (z t : ℂ) (H : CartesianProjectiveHistory (cfg.b : ℂ) N),
        ‖z‖ ≤ r → ‖t‖ ≤ r →
        H.val 0 = affineToCP2 (-Φ u z) →
        H.val (Fin.last N) = affineToCP2 (Φ v t) →
        (fanWordActiveTrace u).length < K ∧ (fanWordActiveTrace v).length < K := by
  first
    | (revert cfg D R hR; exact @_root_.P2M_Sol_a9b0c72410224b4387463870ae9ba5d3.solution)
    | (revert cfg D R hR; exact no_implicit_lambda% _root_.P2M_Sol_a9b0c72410224b4387463870ae9ba5d3.solution)
    | (revert cfg D R hR; exact _root_.P2M_Sol_a9b0c72410224b4387463870ae9ba5d3.solution)
    | (apply _root_.P2M_Sol_a9b0c72410224b4387463870ae9ba5d3.solution <;> assumption)
    | exact _root_.P2M_Sol_a9b0c72410224b4387463870ae9ba5d3.solution
    | (intros; apply _root_.P2M_Sol_a9b0c72410224b4387463870ae9ba5d3.solution <;> assumption)
