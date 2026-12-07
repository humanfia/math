import Submission.P2M.Sol_fba90976881145559f7fe1ba9731aabe
import Submission.Definitions.Def_Geometry_Equichordal_FiniteBoundaryHistoryModels

open Geometry.Equichordal Set Metric Filter Topology
set_option maxHeartbeats 1000000 in
theorem Geometry.Equichordal.boundaryAnchoredHistory_horizontal_drop_image (cfg : GeneralizedConfig) (D : BoundaryFanData cfg) (n : ℕ) :
    anchoredHistoryDrop n '' closure
      {H : BoundaryAnchoredHistory D (n + 1) | H.IsOrdinary} =
      closure {H : BoundaryAnchoredHistory D n | H.IsOrdinary} := by
  first
    | (revert cfg D n; exact @_root_.P2M_Sol_fba90976881145559f7fe1ba9731aabe.solution)
    | (revert cfg D n; exact no_implicit_lambda% _root_.P2M_Sol_fba90976881145559f7fe1ba9731aabe.solution)
    | (revert cfg D n; exact _root_.P2M_Sol_fba90976881145559f7fe1ba9731aabe.solution)
    | (apply _root_.P2M_Sol_fba90976881145559f7fe1ba9731aabe.solution <;> assumption)
    | exact _root_.P2M_Sol_fba90976881145559f7fe1ba9731aabe.solution
    | (intros; apply _root_.P2M_Sol_fba90976881145559f7fe1ba9731aabe.solution <;> assumption)
