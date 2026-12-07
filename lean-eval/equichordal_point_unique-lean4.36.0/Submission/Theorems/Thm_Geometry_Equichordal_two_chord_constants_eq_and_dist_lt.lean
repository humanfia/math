import Submission.P2M.Sol_09db77d7fbf64caf97c1e98d78b7f6a5
import Submission.Definitions.Def_Geometry_Equichordal_Radial

open LeanEval.Geometry.Equichordal Metric Set Topology Filter Bornology
open scoped Pointwise
open Geometry.Equichordal

set_option maxHeartbeats 1000000 in
theorem Geometry.Equichordal.two_chord_constants_eq_and_dist_lt {K : Set Plane} {P Q : Plane} {LP LQ : ℝ}
    
    (hK : IsCompact K) (hconv : Convex ℝ K)
    (hP : HasChordLength K P LP) (hQ : HasChordLength K Q LQ)
    (hPQ : P ≠ Q) :
    LP = LQ ∧ dist P Q < LP ∧
      dist P Q / LP ∈ Set.Ioo (0 : ℝ) 1 := by
  first
    | (revert K P Q LP LQ hK hconv hP hQ hPQ; exact @_root_.P2M_Sol_09db77d7fbf64caf97c1e98d78b7f6a5.solution)
    | (revert K P Q LP LQ hK hconv hP hQ hPQ; exact no_implicit_lambda% _root_.P2M_Sol_09db77d7fbf64caf97c1e98d78b7f6a5.solution)
    | (revert K P Q LP LQ hK hconv hP hQ hPQ; exact _root_.P2M_Sol_09db77d7fbf64caf97c1e98d78b7f6a5.solution)
    | (apply _root_.P2M_Sol_09db77d7fbf64caf97c1e98d78b7f6a5.solution <;> assumption)
    | exact _root_.P2M_Sol_09db77d7fbf64caf97c1e98d78b7f6a5.solution
    | (intros; apply _root_.P2M_Sol_09db77d7fbf64caf97c1e98d78b7f6a5.solution <;> assumption)
