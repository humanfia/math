import Submission.P2M.Sol_ade89282f2bb4a6fbfde412578e2b842
import Submission.Definitions.Def_Geometry_Equichordal_RegularAffineTrajectories
import Submission.Definitions.Def_Geometry_Equichordal_FiniteBoundaryHistoryModels
import Mathlib.Topology.DiscreteSubset

open Geometry.Equichordal Set Metric Topology
set_option maxHeartbeats 1000000 in
theorem Geometry.Equichordal.rawBoundaryTrajectory_regular_frontier_locally_finite (cfg : GeneralizedConfig) (D : BoundaryFanData cfg)
    (T : RawBoundaryTrajectory cfg D) :
    IsDiscrete (frontier T.regularAffineLocus) ∧
      (∀ K : Set (DirectLimit (BoundaryAnchoredHistory D) T.transition),
        IsCompact K → (K ∩ frontier T.regularAffineLocus).Finite) ∧
      (∀ n : ℕ, (frontier {H : BoundaryAnchoredHistory D n | H.IsOrdinary}).Finite) ∧
      ∀ x ∈ frontier T.regularAffineLocus, T.parameter x ≠ 0 := by
  first
    | (revert cfg D T; exact @_root_.P2M_Sol_ade89282f2bb4a6fbfde412578e2b842.solution)
    | (revert cfg D T; exact no_implicit_lambda% _root_.P2M_Sol_ade89282f2bb4a6fbfde412578e2b842.solution)
    | (revert cfg D T; exact _root_.P2M_Sol_ade89282f2bb4a6fbfde412578e2b842.solution)
    | (apply _root_.P2M_Sol_ade89282f2bb4a6fbfde412578e2b842.solution <;> assumption)
    | exact _root_.P2M_Sol_ade89282f2bb4a6fbfde412578e2b842.solution
    | (intros; apply _root_.P2M_Sol_ade89282f2bb4a6fbfde412578e2b842.solution <;> assumption)
