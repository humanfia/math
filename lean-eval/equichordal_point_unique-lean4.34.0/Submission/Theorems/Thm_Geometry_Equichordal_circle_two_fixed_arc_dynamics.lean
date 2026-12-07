import Submission.P2M.Sol_c23f0b4f629b42288602a83b1393842a
import Submission.Definitions.Def_Geometry_Equichordal_CircleDynamics
import Mathlib.Topology.Order.MonotoneConvergence
import Mathlib.Tactic

open Geometry.Equichordal
open Topology Filter Metric Set
set_option maxHeartbeats 1000000 in
theorem Geometry.Equichordal.circle_two_fixed_arc_dynamics (D : CircleTwoFixedData) (ε : Bool)
    (x : D.C) (hx : x ∈ D.arc ε) :
    Tendsto (fun n : ℕ => (D.T^[n]) x) atTop (𝓝 D.p) ∧
    Tendsto (fun n : ℕ => (D.T.symm^[n]) x) atTop (𝓝 D.q) := by
  first
    | (revert D ε x hx; exact @_root_.P2M_Sol_c23f0b4f629b42288602a83b1393842a.solution)
    | (revert D ε x hx; exact no_implicit_lambda% _root_.P2M_Sol_c23f0b4f629b42288602a83b1393842a.solution)
    | (revert D ε x hx; exact _root_.P2M_Sol_c23f0b4f629b42288602a83b1393842a.solution)
    | (apply _root_.P2M_Sol_c23f0b4f629b42288602a83b1393842a.solution <;> assumption)
    | exact _root_.P2M_Sol_c23f0b4f629b42288602a83b1393842a.solution
    | (intros; apply _root_.P2M_Sol_c23f0b4f629b42288602a83b1393842a.solution <;> assumption)
