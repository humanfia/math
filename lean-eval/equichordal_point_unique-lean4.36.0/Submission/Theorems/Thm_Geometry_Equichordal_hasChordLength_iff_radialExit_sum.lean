import Submission.P2M.Sol_29a94ee075da48bcaae5a38af8cf44da
import Submission.Definitions.Def_Geometry_Equichordal_Radial

open LeanEval.Geometry.Equichordal Metric Set Topology Filter Bornology
open scoped Pointwise
open Geometry.Equichordal

set_option maxHeartbeats 1000000 in
theorem Geometry.Equichordal.hasChordLength_iff_radialExit_sum {K : Set Plane} {P : Plane}
    
    (hK : IsCompact K) (hconv : Convex ℝ K)
    (hP : P ∈ interior K) (L : ℝ) :
    HasChordLength K P L ↔
      0 < L ∧ ∀ u, u ∈ sphere (0 : Plane) 1 →
        radialExit K P u + radialExit K P (-u) = L := by
  first
    | (revert K P hK hconv hP L; exact @_root_.P2M_Sol_29a94ee075da48bcaae5a38af8cf44da.solution)
    | (revert K P hK hconv hP L; exact no_implicit_lambda% _root_.P2M_Sol_29a94ee075da48bcaae5a38af8cf44da.solution)
    | (revert K P hK hconv hP L; exact _root_.P2M_Sol_29a94ee075da48bcaae5a38af8cf44da.solution)
    | (apply _root_.P2M_Sol_29a94ee075da48bcaae5a38af8cf44da.solution <;> assumption)
    | exact _root_.P2M_Sol_29a94ee075da48bcaae5a38af8cf44da.solution
    | (intros; apply _root_.P2M_Sol_29a94ee075da48bcaae5a38af8cf44da.solution <;> assumption)
