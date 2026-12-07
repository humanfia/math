import Submission.P2M.Sol_4d9e7758bf9c40d3b9c8fe4bedfb8211
import Submission.Definitions.Def_Geometry_Equichordal_RawBoundaryTrajectories
import Submission.Definitions.Def_Geometry_Equichordal_FanWordCore
import Submission.Definitions.Def_Geometry_Equichordal_FanEndpointProducts

open Geometry.Equichordal Set Metric Function
set_option maxHeartbeats 1000000 in
theorem Geometry.Equichordal.rawBoundaryTrajectory_reduced_fan_stage_cover (cfg : GeneralizedConfig) (D : BoundaryFanData cfg)
    (T : RawBoundaryTrajectory cfg D) (R : ℝ) (hR : 0 < R) :
    ∃ r : ℝ, 0 < r ∧ r < R ∧ r < D.r ∧
      ∀ x : DirectLimit (BoundaryAnchoredHistory D) T.transition,
        ‖T.parameter x‖ < r → ∃ w : List Bool,
          fanWordCore w = w ∧
          T.phase x = affineToCP2 (boundaryFanPhase D w (T.parameter x)) ∧
          x ∈ range (fun H : BoundaryAnchoredHistory D w.length =>
            (⟦⟨w.length, H⟩⟧ : DirectLimit (BoundaryAnchoredHistory D) T.transition)) := by
  first
    | (revert cfg D T R hR; exact @_root_.P2M_Sol_4d9e7758bf9c40d3b9c8fe4bedfb8211.solution)
    | (revert cfg D T R hR; exact no_implicit_lambda% _root_.P2M_Sol_4d9e7758bf9c40d3b9c8fe4bedfb8211.solution)
    | (revert cfg D T R hR; exact _root_.P2M_Sol_4d9e7758bf9c40d3b9c8fe4bedfb8211.solution)
    | (apply _root_.P2M_Sol_4d9e7758bf9c40d3b9c8fe4bedfb8211.solution <;> assumption)
    | exact _root_.P2M_Sol_4d9e7758bf9c40d3b9c8fe4bedfb8211.solution
    | (intros; apply _root_.P2M_Sol_4d9e7758bf9c40d3b9c8fe4bedfb8211.solution <;> assumption)
