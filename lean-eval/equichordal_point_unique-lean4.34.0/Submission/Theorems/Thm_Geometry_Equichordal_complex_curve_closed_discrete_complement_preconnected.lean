import Submission.P2M.Sol_93a9b8f9471f4405893e93b74b1bea0a
import Mathlib.Geometry.Manifold.ChartedSpace
import Mathlib.Analysis.Complex.Basic
import Mathlib.Topology.Connected.Basic
import Mathlib.Topology.DiscreteSubset

open Topology Filter Set
set_option maxHeartbeats 1000000 in
theorem Geometry.Equichordal.complex_curve_closed_discrete_complement_preconnected {M : Type*} [TopologicalSpace M] [T1Space M]
    [ChartedSpace ℂ M] [PreconnectedSpace M] (B : Set M)
    (hBclosed : IsClosed B) (hB : IsDiscrete B) :
    Dense Bᶜ ∧ IsPreconnected Bᶜ := by
  first
    | (revert M B hBclosed hB; exact @_root_.P2M_Sol_93a9b8f9471f4405893e93b74b1bea0a.solution)
    | (revert M B hBclosed hB; exact no_implicit_lambda% _root_.P2M_Sol_93a9b8f9471f4405893e93b74b1bea0a.solution)
    | (revert M B hBclosed hB; exact _root_.P2M_Sol_93a9b8f9471f4405893e93b74b1bea0a.solution)
    | (apply _root_.P2M_Sol_93a9b8f9471f4405893e93b74b1bea0a.solution <;> assumption)
    | exact _root_.P2M_Sol_93a9b8f9471f4405893e93b74b1bea0a.solution
    | (intros; apply _root_.P2M_Sol_93a9b8f9471f4405893e93b74b1bea0a.solution <;> assumption)
