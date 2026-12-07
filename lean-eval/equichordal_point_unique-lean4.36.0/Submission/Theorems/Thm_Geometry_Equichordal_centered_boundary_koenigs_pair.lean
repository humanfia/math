import Submission.P2M.Sol_2220e04646e04b71b48c59c18061e721
import Submission.Definitions.Def_Geometry_Equichordal_BoundaryKoenigsPair
import Submission.Definitions.Def_Geometry_Equichordal_BoundaryAnalyticCharts

open Geometry.Equichordal LeanEval.Geometry.Equichordal
open Topology Filter Metric Set
set_option maxHeartbeats 1000000 in
theorem Geometry.Equichordal.centered_boundary_koenigs_pair {C : Set Plane} {b : ℝ} (hb : 0 < b) (hbhalf : b < 1 / 2)
    (R : RegularBoundaryGermAt C (axisPoint (-1 / 2)))
    (hp : axisPoint (-1 / 2) ∈ C)
    (hdomain : C ⊆ flipDomain (axisPoint b))
    (hflip : MapsTo (endpointFlip (axisPoint b)) C C)
    (hneg : MapsTo (fun p : Plane => -p) C C) :
    Nonempty (BoundaryKoenigsPair C b) := by
  first
    | (revert C b hb hbhalf R hp hdomain hflip hneg; exact @_root_.P2M_Sol_2220e04646e04b71b48c59c18061e721.solution)
    | (revert C b hb hbhalf R hp hdomain hflip hneg; exact no_implicit_lambda% _root_.P2M_Sol_2220e04646e04b71b48c59c18061e721.solution)
    | (revert C b hb hbhalf R hp hdomain hflip hneg; exact _root_.P2M_Sol_2220e04646e04b71b48c59c18061e721.solution)
    | (apply _root_.P2M_Sol_2220e04646e04b71b48c59c18061e721.solution <;> assumption)
    | exact _root_.P2M_Sol_2220e04646e04b71b48c59c18061e721.solution
    | (intros; apply _root_.P2M_Sol_2220e04646e04b71b48c59c18061e721.solution <;> assumption)
