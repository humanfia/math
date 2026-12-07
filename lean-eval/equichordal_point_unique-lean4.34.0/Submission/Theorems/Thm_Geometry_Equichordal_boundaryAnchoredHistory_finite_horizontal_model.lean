import Submission.P2M.Sol_5b9a94fb954f4d25975864c71a48f5f4
import Submission.Definitions.Def_Geometry_Equichordal_FiniteBoundaryHistoryModels
import Submission.Definitions.Def_Geometry_Equichordal_ProjectiveCoordinateRatios

open Geometry.Equichordal Set Metric Filter Topology
open scoped Manifold ContDiff
set_option maxHeartbeats 1000000 in
theorem Geometry.Equichordal.boundaryAnchoredHistory_finite_horizontal_model (cfg : GeneralizedConfig) (D : BoundaryFanData cfg) (n : ℕ) :
    ∃ M : FiniteBoundaryHistoryModel cfg D n,
      IsProperMap M.history ∧
      (∀ H : BoundaryAnchoredHistory D n, (M.history ⁻¹' {H}).Finite) ∧
      Dense {x : M.carrier | (M.history x).IsOrdinary} ∧
      range M.history = closure {H : BoundaryAnchoredHistory D n | H.IsOrdinary} ∧
      ∀ i : Fin (n + 1), HasLocalHolomorphicProjectiveLifts 2
        (fun x : M.carrier => anchoredHistoryPhase (M.history x) i) := by
  first
    | (revert cfg D n; exact @_root_.P2M_Sol_5b9a94fb954f4d25975864c71a48f5f4.solution)
    | (revert cfg D n; exact no_implicit_lambda% _root_.P2M_Sol_5b9a94fb954f4d25975864c71a48f5f4.solution)
    | (revert cfg D n; exact _root_.P2M_Sol_5b9a94fb954f4d25975864c71a48f5f4.solution)
    | (apply _root_.P2M_Sol_5b9a94fb954f4d25975864c71a48f5f4.solution <;> assumption)
    | exact _root_.P2M_Sol_5b9a94fb954f4d25975864c71a48f5f4.solution
    | (intros; apply _root_.P2M_Sol_5b9a94fb954f4d25975864c71a48f5f4.solution <;> assumption)
