import Submission.P2M.Sol_e0834810d2064d6f9c9ca0a56ed8a4d5
import Submission.Definitions.Def_Geometry_Equichordal_Radial

open LeanEval.Geometry.Equichordal Metric Set Topology Filter Bornology
open scoped Pointwise
open Geometry.Equichordal

set_option maxHeartbeats 1000000 in
theorem Geometry.Equichordal.witness_eq_radial_exit {K : Set Plane} {P u : Plane} {a : ℝ}
    
    (hK : IsCompact K) (hconv : Convex ℝ K)
    (hP : P ∈ interior K) (hu : u ∈ sphere (0 : Plane) 1)
    (ha : 0 < a) (hfront : P + a • u ∈ frontier K) :
    a = radialExit K P u := by
  first
    | (revert K P u a hK hconv hP hu ha hfront; exact @_root_.P2M_Sol_e0834810d2064d6f9c9ca0a56ed8a4d5.solution)
    | (revert K P u a hK hconv hP hu ha hfront; exact no_implicit_lambda% _root_.P2M_Sol_e0834810d2064d6f9c9ca0a56ed8a4d5.solution)
    | (revert K P u a hK hconv hP hu ha hfront; exact _root_.P2M_Sol_e0834810d2064d6f9c9ca0a56ed8a4d5.solution)
    | (apply _root_.P2M_Sol_e0834810d2064d6f9c9ca0a56ed8a4d5.solution <;> assumption)
    | exact _root_.P2M_Sol_e0834810d2064d6f9c9ca0a56ed8a4d5.solution
    | (intros; apply _root_.P2M_Sol_e0834810d2064d6f9c9ca0a56ed8a4d5.solution <;> assumption)
