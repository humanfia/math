import Submission.P2M.Sol_c758025f23804dfab8f9ad78c4e4e8f9
import Submission.Definitions.Def_Geometry_Equichordal_Radial

open LeanEval.Geometry.Equichordal Metric Set Topology Filter Bornology
open scoped Pointwise
open Geometry.Equichordal

set_option maxHeartbeats 1000000 in
theorem Geometry.Equichordal.frontierEquiv_of_radialExit {K : Set Plane} {P : Plane}
    
    (hK : IsCompact K) (hconv : Convex ℝ K)
    (hP : P ∈ interior K) :
    ∃ e : sphere (0 : Plane) 1 ≃ₜ frontier K,
      ∀ u, (e u).1 = P + radialExit K P u.1 • u.1 := by
  first
    | (revert K P hK hconv hP; exact @_root_.P2M_Sol_c758025f23804dfab8f9ad78c4e4e8f9.solution)
    | (revert K P hK hconv hP; exact no_implicit_lambda% _root_.P2M_Sol_c758025f23804dfab8f9ad78c4e4e8f9.solution)
    | (revert K P hK hconv hP; exact _root_.P2M_Sol_c758025f23804dfab8f9ad78c4e4e8f9.solution)
    | (apply _root_.P2M_Sol_c758025f23804dfab8f9ad78c4e4e8f9.solution <;> assumption)
    | exact _root_.P2M_Sol_c758025f23804dfab8f9ad78c4e4e8f9.solution
    | (intros; apply _root_.P2M_Sol_c758025f23804dfab8f9ad78c4e4e8f9.solution <;> assumption)
