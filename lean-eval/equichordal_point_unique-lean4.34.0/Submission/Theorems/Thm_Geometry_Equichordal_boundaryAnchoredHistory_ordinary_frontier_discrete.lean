import Submission.P2M.Sol_b3b481d1c47b4f229aed607d5e0c9dcf
import Submission.Definitions.Def_Geometry_Equichordal_FiniteBoundaryHistoryModels
import Mathlib.Topology.DiscreteSubset

open Geometry.Equichordal Set Metric Filter Topology
open scoped Manifold ContDiff
set_option maxHeartbeats 1000000 in
theorem Geometry.Equichordal.boundaryAnchoredHistory_ordinary_frontier_discrete (cfg : GeneralizedConfig) (D : BoundaryFanData cfg) (n : ℕ) :
    let F := frontier {H : BoundaryAnchoredHistory D n | H.IsOrdinary}
    let q : BoundaryAnchoredHistory D n → ball (0 : ℂ) D.r := anchoredHistoryParameter
    IsDiscrete F ∧ IsClosed (q '' F) ∧ IsDiscrete (q '' F) ∧
      (∀ K : Set (BoundaryAnchoredHistory D n), IsCompact K → (K ∩ F).Finite) ∧
      ∃ ε : ℝ, 0 < ε ∧ ε ≤ D.r ∧ ∀ H ∈ F, ε ≤ ‖(q H).val‖ := by
  first
    | (revert cfg D n; exact @_root_.P2M_Sol_b3b481d1c47b4f229aed607d5e0c9dcf.solution)
    | (revert cfg D n; exact no_implicit_lambda% _root_.P2M_Sol_b3b481d1c47b4f229aed607d5e0c9dcf.solution)
    | (revert cfg D n; exact _root_.P2M_Sol_b3b481d1c47b4f229aed607d5e0c9dcf.solution)
    | (apply _root_.P2M_Sol_b3b481d1c47b4f229aed607d5e0c9dcf.solution <;> assumption)
    | exact _root_.P2M_Sol_b3b481d1c47b4f229aed607d5e0c9dcf.solution
    | (intros; apply _root_.P2M_Sol_b3b481d1c47b4f229aed607d5e0c9dcf.solution <;> assumption)
