import Submission.P2M.Sol_e4e518e2c4364763b2921dc651f0a086
import Submission.Definitions.Def_Geometry_Equichordal_FiniteBoundaryHistoryModels

open Geometry.Equichordal Set Metric Filter Topology
open scoped Manifold ContDiff
set_option maxHeartbeats 1000000 in
theorem Geometry.Equichordal.finiteBoundaryHistoryModel_horizontal_image (cfg : GeneralizedConfig) (D : BoundaryFanData cfg)
    (n : ℕ) (M : FiniteBoundaryHistoryModel cfg D n) :
    IsProperMap M.history ∧
    (∀ H : BoundaryAnchoredHistory D n, (M.history ⁻¹' {H}).Finite) ∧
    Dense {x : M.carrier | (M.history x).IsOrdinary} ∧
    range M.history = closure {H : BoundaryAnchoredHistory D n | H.IsOrdinary} := by
  first
    | (revert cfg D n M; exact @_root_.P2M_Sol_e4e518e2c4364763b2921dc651f0a086.solution)
    | (revert cfg D n M; exact no_implicit_lambda% _root_.P2M_Sol_e4e518e2c4364763b2921dc651f0a086.solution)
    | (revert cfg D n M; exact _root_.P2M_Sol_e4e518e2c4364763b2921dc651f0a086.solution)
    | (apply _root_.P2M_Sol_e4e518e2c4364763b2921dc651f0a086.solution <;> assumption)
    | exact _root_.P2M_Sol_e4e518e2c4364763b2921dc651f0a086.solution
    | (intros; apply _root_.P2M_Sol_e4e518e2c4364763b2921dc651f0a086.solution <;> assumption)
