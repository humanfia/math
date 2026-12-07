import Submission.P2M.Sol_785fca327553428da808b76cf815ff86
import Submission.Definitions.Def_Geometry_Equichordal_EndpointFlip

open LeanEval.Geometry.Equichordal
open Geometry.Equichordal
open Metric Set

set_option maxHeartbeats 1000000 in
theorem Geometry.Equichordal.endpointFlip_involution_geometry {O X : Plane} (hX : X ∈ flipDomain O) :
    endpointFlip O X ∈ flipDomain O ∧
    dist (endpointFlip O X) X = 1 ∧
    endpointFlip O (endpointFlip O X) = X := by
  first
    | (revert O X hX; exact @_root_.P2M_Sol_785fca327553428da808b76cf815ff86.solution)
    | (revert O X hX; exact no_implicit_lambda% _root_.P2M_Sol_785fca327553428da808b76cf815ff86.solution)
    | (revert O X hX; exact _root_.P2M_Sol_785fca327553428da808b76cf815ff86.solution)
    | (apply _root_.P2M_Sol_785fca327553428da808b76cf815ff86.solution <;> assumption)
    | exact _root_.P2M_Sol_785fca327553428da808b76cf815ff86.solution
    | (intros; apply _root_.P2M_Sol_785fca327553428da808b76cf815ff86.solution <;> assumption)
