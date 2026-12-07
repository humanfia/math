import Submission.P2M.Sol_8848957e2ecd4e7b8254f7850aa99791
import Submission.Definitions.Def_Geometry_Equichordal_BoundaryAnalyticCharts

open LeanEval.Geometry.Equichordal Geometry.Equichordal
open Topology Filter Metric Set

set_option maxHeartbeats 1000000 in
theorem Geometry.Equichordal.regularBoundaryGerm_of_strong
    (D : FixedLineHornData) (R : HornRetraction D)
    (C : Set Plane) (p : Plane) (x : ℂ)
    (hp : p ∈ C) (hcircle : Nonempty (C ≃ₜ Circle))
    (hpaxis : complexifyPoint p = (x, 0))
    (hxreal : x.im = 0) (hxinner : x.re ∈ D.inner)
    (hstrong : StrongBoundaryGermAt D R C p x) :
    Nonempty (RegularBoundaryGermAt C p) := by
  first
    | (revert D R C p x hp hcircle hpaxis hxreal hxinner hstrong; exact @_root_.P2M_Sol_8848957e2ecd4e7b8254f7850aa99791.solution)
    | (revert D R C p x hp hcircle hpaxis hxreal hxinner hstrong; exact no_implicit_lambda% _root_.P2M_Sol_8848957e2ecd4e7b8254f7850aa99791.solution)
    | (revert D R C p x hp hcircle hpaxis hxreal hxinner hstrong; exact _root_.P2M_Sol_8848957e2ecd4e7b8254f7850aa99791.solution)
    | (apply _root_.P2M_Sol_8848957e2ecd4e7b8254f7850aa99791.solution <;> assumption)
    | exact _root_.P2M_Sol_8848957e2ecd4e7b8254f7850aa99791.solution
    | (intros; apply _root_.P2M_Sol_8848957e2ecd4e7b8254f7850aa99791.solution <;> assumption)
