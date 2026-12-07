import Submission.P2M.Sol_2e00490795e34d93a606508bbb66ddb1
import Submission.Definitions.Def_Geometry_Equichordal_Radial

open LeanEval.Geometry.Equichordal Metric Set Topology Filter Bornology
open scoped Pointwise
open Geometry.Equichordal

set_option maxHeartbeats 1000000 in
theorem Geometry.Equichordal.radialExit_continuous {K : Set Plane} {P : Plane}
    
    (hK : IsCompact K) (hconv : Convex ℝ K)
    (hP : P ∈ interior K) :
    ContinuousOn (radialExit K P) (sphere (0 : Plane) 1) := by
  first
    | (revert K P hK hconv hP; exact @_root_.P2M_Sol_2e00490795e34d93a606508bbb66ddb1.solution)
    | (revert K P hK hconv hP; exact no_implicit_lambda% _root_.P2M_Sol_2e00490795e34d93a606508bbb66ddb1.solution)
    | (revert K P hK hconv hP; exact _root_.P2M_Sol_2e00490795e34d93a606508bbb66ddb1.solution)
    | (apply _root_.P2M_Sol_2e00490795e34d93a606508bbb66ddb1.solution <;> assumption)
    | exact _root_.P2M_Sol_2e00490795e34d93a606508bbb66ddb1.solution
    | (intros; apply _root_.P2M_Sol_2e00490795e34d93a606508bbb66ddb1.solution <;> assumption)
