import Submission.P2M.Sol_1bb84297362e4742b5c6ce9bf2e7c3cc
import Submission.Definitions.Def_Geometry_Equichordal_Radial

open LeanEval.Geometry.Equichordal Metric Set Topology Filter Bornology
open scoped Pointwise
open Geometry.Equichordal

set_option maxHeartbeats 1000000 in
theorem Geometry.Equichordal.radialExit_eq_inv_gauge {K : Set Plane} {P u : Plane}
    
    (hK : IsCompact K) (hconv : Convex ℝ K)
    (hP : P ∈ interior K) (hu : u ∈ sphere (0 : Plane) 1) :
    radialExit K P u = (gauge (-P +ᵥ K) u)⁻¹ := by
  first
    | (revert K P u hK hconv hP hu; exact @_root_.P2M_Sol_1bb84297362e4742b5c6ce9bf2e7c3cc.solution)
    | (revert K P u hK hconv hP hu; exact no_implicit_lambda% _root_.P2M_Sol_1bb84297362e4742b5c6ce9bf2e7c3cc.solution)
    | (revert K P u hK hconv hP hu; exact _root_.P2M_Sol_1bb84297362e4742b5c6ce9bf2e7c3cc.solution)
    | (apply _root_.P2M_Sol_1bb84297362e4742b5c6ce9bf2e7c3cc.solution <;> assumption)
    | exact _root_.P2M_Sol_1bb84297362e4742b5c6ce9bf2e7c3cc.solution
    | (intros; apply _root_.P2M_Sol_1bb84297362e4742b5c6ce9bf2e7c3cc.solution <;> assumption)
