import Submission.P2M.Sol_1d2e55f5b12647a28bbfc5c6cd3507a5
import Submission.Definitions.Def_Geometry_Equichordal_BoundaryAnalyticCharts

open LeanEval.Geometry.Equichordal Geometry.Equichordal
open Topology Filter Metric Set

set_option maxHeartbeats 1000000 in
theorem Geometry.Equichordal.boundaryAnalyticChart_of_germ
    (C : Set Plane) (p : Plane) (hp : p ∈ C)
    (G : RegularBoundaryGermAt C p) :
    ∃ D : BoundaryAnalyticChart C, D.center = ⟨p, hp⟩ := by
  first
    | (revert C p hp G; exact @_root_.P2M_Sol_1d2e55f5b12647a28bbfc5c6cd3507a5.solution)
    | (revert C p hp G; exact no_implicit_lambda% _root_.P2M_Sol_1d2e55f5b12647a28bbfc5c6cd3507a5.solution)
    | (revert C p hp G; exact _root_.P2M_Sol_1d2e55f5b12647a28bbfc5c6cd3507a5.solution)
    | (apply _root_.P2M_Sol_1d2e55f5b12647a28bbfc5c6cd3507a5.solution <;> assumption)
    | exact _root_.P2M_Sol_1d2e55f5b12647a28bbfc5c6cd3507a5.solution
    | (intros; apply _root_.P2M_Sol_1d2e55f5b12647a28bbfc5c6cd3507a5.solution <;> assumption)
