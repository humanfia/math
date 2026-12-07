import Submission.P2M.Sol_46c425ee8cc64fba9a0225bbc2229a21
import Submission.Definitions.Def_Geometry_Equichordal_RawBoundaryTrajectories

open Geometry.Equichordal Metric Set Topology
set_option maxHeartbeats 1000000 in
theorem Geometry.Equichordal.boundaryFanData_raw_trajectory_dynamics (cfg : GeneralizedConfig) (D : BoundaryFanData cfg) :
    ∃ T : RawBoundaryTrajectory cfg D, Continuous T.arrow ∧
      ∀ n (x : BoundaryAnchoredHistory D (n + 1)),
        (T.arrow ⟦⟨n + 1, x⟩⟧).val =
          (anchoredHistoryPhase x 0, anchoredHistoryPhase x 1) := by
  first
    | (revert cfg D; exact @_root_.P2M_Sol_46c425ee8cc64fba9a0225bbc2229a21.solution)
    | (revert cfg D; exact no_implicit_lambda% _root_.P2M_Sol_46c425ee8cc64fba9a0225bbc2229a21.solution)
    | (revert cfg D; exact _root_.P2M_Sol_46c425ee8cc64fba9a0225bbc2229a21.solution)
    | (apply _root_.P2M_Sol_46c425ee8cc64fba9a0225bbc2229a21.solution <;> assumption)
    | exact _root_.P2M_Sol_46c425ee8cc64fba9a0225bbc2229a21.solution
    | (intros; apply _root_.P2M_Sol_46c425ee8cc64fba9a0225bbc2229a21.solution <;> assumption)
