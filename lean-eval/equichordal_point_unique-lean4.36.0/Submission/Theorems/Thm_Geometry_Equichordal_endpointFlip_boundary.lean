import Submission.P2M.Sol_526a6ea20b1c4a078b7734b930a8e879
import Submission.Definitions.Def_Geometry_Equichordal_EndpointFlip
import Submission.Definitions.Def_Geometry_Equichordal_Radial

open LeanEval.Geometry.Equichordal
open Geometry.Equichordal
open Metric Set

set_option maxHeartbeats 1000000 in
theorem Geometry.Equichordal.endpointFlip_boundary {K : Set Plane} {P X : Plane}
    (hK : IsCompact K) (hconv : Convex ℝ K)
    (hP : HasChordLength K P 1) (hX : X ∈ frontier K) :
    X ∈ flipDomain P ∧ endpointFlip P X ∈ frontier K := by
  first
    | (revert K P X hK hconv hP hX; exact @_root_.P2M_Sol_526a6ea20b1c4a078b7734b930a8e879.solution)
    | (revert K P X hK hconv hP hX; exact no_implicit_lambda% _root_.P2M_Sol_526a6ea20b1c4a078b7734b930a8e879.solution)
    | (revert K P X hK hconv hP hX; exact _root_.P2M_Sol_526a6ea20b1c4a078b7734b930a8e879.solution)
    | (apply _root_.P2M_Sol_526a6ea20b1c4a078b7734b930a8e879.solution <;> assumption)
    | exact _root_.P2M_Sol_526a6ea20b1c4a078b7734b930a8e879.solution
    | (intros; apply _root_.P2M_Sol_526a6ea20b1c4a078b7734b930a8e879.solution <;> assumption)
