import Submission.P2M.Sol_5e01ce85746e4562bf63c4c774caf667
import Submission.Definitions.Def_Geometry_Equichordal_BoundaryFanData
import Submission.Definitions.Def_Geometry_Equichordal_FanCharacteristics
import Mathlib.Analysis.Normed.Group.Continuity

open Geometry.Equichordal Metric Set Filter Topology
set_option maxHeartbeats 1000000 in
theorem Geometry.Equichordal.boundaryFanData_activity_tail_uniform_collapse (cfg : GeneralizedConfig) (D : BoundaryFanData cfg) (R : ℝ) (hR : 0 < R) :
    let Ψ := fanWordCurve (cfg.b : ℂ) D.B.μ (boundaryFanSeed D.B)
    ∃ r : ℝ, 0 < r ∧ r < R ∧ r < D.r ∧
      ∀ ε : ℝ, 0 < ε → ∃ K : ℕ, ∀ w : List Bool,
        K ≤ (fanWordActiveTrace w).length → ∀ z : ℂ, ‖z‖ < r →
          ‖Ψ w z - (fanHalfCenter (fanWordIndex 0 w), 0)‖ < ε ∧
          ‖semiProjectivePoint (cfg.b : ℂ) (Ψ w z).1 (Ψ w z).2 -
            (fanHalfCenter (fanWordIndex 0 w), 0)‖ < ε := by
  first
    | (revert cfg D R hR; exact @_root_.P2M_Sol_5e01ce85746e4562bf63c4c774caf667.solution)
    | (revert cfg D R hR; exact no_implicit_lambda% _root_.P2M_Sol_5e01ce85746e4562bf63c4c774caf667.solution)
    | (revert cfg D R hR; exact _root_.P2M_Sol_5e01ce85746e4562bf63c4c774caf667.solution)
    | (apply _root_.P2M_Sol_5e01ce85746e4562bf63c4c774caf667.solution <;> assumption)
    | exact _root_.P2M_Sol_5e01ce85746e4562bf63c4c774caf667.solution
    | (intros; apply _root_.P2M_Sol_5e01ce85746e4562bf63c4c774caf667.solution <;> assumption)
