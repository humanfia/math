import Submission.P2M.Sol_2b3e2cd5bdeb4aba81b7d737d6c2d246
import Submission.Definitions.Def_Geometry_Equichordal_FiniteBoundaryHistoryModels
import Mathlib.Topology.IsLocalHomeomorph

open Geometry.Equichordal Set Filter Topology Metric
set_option maxHeartbeats 1000000 in
theorem Geometry.Equichordal.boundaryAnchoredHistory_ordinary_parameter_localHomeomorph (cfg : GeneralizedConfig) (D : BoundaryFanData cfg) (n : ℕ) :
    IsOpen {H : BoundaryAnchoredHistory D n | H.IsOrdinary} ∧
    IsLocalHomeomorphOn
      (anchoredHistoryParameter : BoundaryAnchoredHistory D n → ball (0 : ℂ) D.r)
      {H : BoundaryAnchoredHistory D n | H.IsOrdinary} := by
  first
    | (revert cfg D n; exact @_root_.P2M_Sol_2b3e2cd5bdeb4aba81b7d737d6c2d246.solution)
    | (revert cfg D n; exact no_implicit_lambda% _root_.P2M_Sol_2b3e2cd5bdeb4aba81b7d737d6c2d246.solution)
    | (revert cfg D n; exact _root_.P2M_Sol_2b3e2cd5bdeb4aba81b7d737d6c2d246.solution)
    | (apply _root_.P2M_Sol_2b3e2cd5bdeb4aba81b7d737d6c2d246.solution <;> assumption)
    | exact _root_.P2M_Sol_2b3e2cd5bdeb4aba81b7d737d6c2d246.solution
    | (intros; apply _root_.P2M_Sol_2b3e2cd5bdeb4aba81b7d737d6c2d246.solution <;> assumption)
