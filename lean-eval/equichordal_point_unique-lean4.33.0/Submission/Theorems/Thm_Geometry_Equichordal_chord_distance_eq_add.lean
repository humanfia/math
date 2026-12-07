import Submission.P2M.Sol_4800d342a87c4390a0ca2976712ba835
import Submission.Definitions.Def_Geometry_Equichordal_Radial

open LeanEval.Geometry.Equichordal Metric Set Topology Filter Bornology
open scoped Pointwise
open Geometry.Equichordal

set_option maxHeartbeats 1000000 in
theorem Geometry.Equichordal.chord_distance_eq_add {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {P u : E} {a b : ℝ}
    
    (hu : u ∈ sphere (0 : E) 1) (ha : 0 ≤ a) (hb : 0 ≤ b) :
    dist (P + a • u) (P - b • u) = a + b := by
  first
    | (revert E P u a b hu ha hb; exact @_root_.P2M_Sol_4800d342a87c4390a0ca2976712ba835.solution)
    | (revert E P u a b hu ha hb; exact no_implicit_lambda% _root_.P2M_Sol_4800d342a87c4390a0ca2976712ba835.solution)
    | (revert E P u a b hu ha hb; exact _root_.P2M_Sol_4800d342a87c4390a0ca2976712ba835.solution)
    | (apply _root_.P2M_Sol_4800d342a87c4390a0ca2976712ba835.solution <;> assumption)
    | exact _root_.P2M_Sol_4800d342a87c4390a0ca2976712ba835.solution
    | (intros; apply _root_.P2M_Sol_4800d342a87c4390a0ca2976712ba835.solution <;> assumption)
