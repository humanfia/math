import Submission.P2M.Sol_1192299e11784ad7a3ad3b1d469f5844
import Submission.Definitions.Def_Geometry_Equichordal_Radial

open LeanEval.Geometry.Equichordal Metric Set Topology Filter Bornology
open scoped Pointwise
open Geometry.Equichordal

set_option maxHeartbeats 1000000 in
theorem Geometry.Equichordal.ray_inter_frontier_unique {K : Set Plane} {P u : Plane}
    
    (hK : IsCompact K) (hconv : Convex ℝ K)
    (hP : P ∈ interior K) (hu : u ∈ sphere (0 : Plane) 1) :
    ∃! r : ℝ, 0 < r ∧ P + r • u ∈ frontier K := by
  first
    | (revert K P u hK hconv hP hu; exact @_root_.P2M_Sol_1192299e11784ad7a3ad3b1d469f5844.solution)
    | (revert K P u hK hconv hP hu; exact no_implicit_lambda% _root_.P2M_Sol_1192299e11784ad7a3ad3b1d469f5844.solution)
    | (revert K P u hK hconv hP hu; exact _root_.P2M_Sol_1192299e11784ad7a3ad3b1d469f5844.solution)
    | (apply _root_.P2M_Sol_1192299e11784ad7a3ad3b1d469f5844.solution <;> assumption)
    | exact _root_.P2M_Sol_1192299e11784ad7a3ad3b1d469f5844.solution
    | (intros; apply _root_.P2M_Sol_1192299e11784ad7a3ad3b1d469f5844.solution <;> assumption)
