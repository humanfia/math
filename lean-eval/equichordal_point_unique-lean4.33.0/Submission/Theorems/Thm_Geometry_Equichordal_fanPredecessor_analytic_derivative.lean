import Submission.P2M.Sol_fafc3b61d9934fdfa52800c46fdcb21c
import Submission.Definitions.Def_Geometry_Equichordal_FanCoordinates
import Mathlib.Analysis.Analytic.Basic

open Geometry.Equichordal ContinuousLinearMap Topology Filter Metric Set
set_option maxHeartbeats 1000000 in
theorem Geometry.Equichordal.fanPredecessor_analytic_derivative (b : ℂ) (s : Bool) :
    IsOpen (fanPredecessorDomain b) ∧
    AnalyticOnNhd ℂ (fanPredecessor b s) (fanPredecessorDomain b) ∧
    ∀ x : ℂ, x + b ≠ 0 →
      (x, 0) ∈ fanPredecessorDomain b ∧
      fanPredecessor b s (x, 0) = ((if s then 1 else -1) - x, 0) ∧
      HasFDerivAt (fanPredecessor b s) (fanPredecessorDerivative b x) (x, 0) := by
  first
    | (revert b s; exact @_root_.P2M_Sol_fafc3b61d9934fdfa52800c46fdcb21c.solution)
    | (revert b s; exact no_implicit_lambda% _root_.P2M_Sol_fafc3b61d9934fdfa52800c46fdcb21c.solution)
    | (revert b s; exact _root_.P2M_Sol_fafc3b61d9934fdfa52800c46fdcb21c.solution)
    | (apply _root_.P2M_Sol_fafc3b61d9934fdfa52800c46fdcb21c.solution <;> assumption)
    | exact _root_.P2M_Sol_fafc3b61d9934fdfa52800c46fdcb21c.solution
    | (intros; apply _root_.P2M_Sol_fafc3b61d9934fdfa52800c46fdcb21c.solution <;> assumption)
