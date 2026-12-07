import Submission.P2M.Sol_e23176ff95de4a29ab6fe33950557718
import Submission.Definitions.Def_Geometry_Equichordal_CenteredEndpointMap

open LeanEval.Geometry.Equichordal Geometry.Equichordal

set_option maxHeartbeats 1000000 in
theorem Geometry.Equichordal.centeredEndpointMap_square_and_complexification (O : Plane) :
    (∀ X : Plane, centeredEndpointMap O (centeredEndpointMap O X) =
      endpointFlip (-O) (endpointFlip O X)) ∧
    (∀ z : AffinePoint, complexCenteredEndpointMap O (complexCenteredEndpointMap O z) =
      complexEndpointFlip (-O) (complexEndpointFlip O z)) ∧
    (∀ X ∈ flipDomain O, complexCenteredEndpointMap O (complexifyPoint X) =
      complexifyPoint (centeredEndpointMap O X)) := by
  first
    | (revert O; exact @_root_.P2M_Sol_e23176ff95de4a29ab6fe33950557718.solution)
    | (revert O; exact no_implicit_lambda% _root_.P2M_Sol_e23176ff95de4a29ab6fe33950557718.solution)
    | (revert O; exact _root_.P2M_Sol_e23176ff95de4a29ab6fe33950557718.solution)
    | (apply _root_.P2M_Sol_e23176ff95de4a29ab6fe33950557718.solution <;> assumption)
    | exact _root_.P2M_Sol_e23176ff95de4a29ab6fe33950557718.solution
    | (intros; apply _root_.P2M_Sol_e23176ff95de4a29ab6fe33950557718.solution <;> assumption)
