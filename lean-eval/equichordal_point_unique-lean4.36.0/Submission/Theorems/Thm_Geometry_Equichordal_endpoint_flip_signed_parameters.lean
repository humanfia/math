import Submission.P2M.Sol_a573157166b84b61847cf0d9568a2287
import Submission.Definitions.Def_Geometry_Equichordal_EndpointFlip
import Submission.Definitions.Def_Geometry_Equichordal_ComplexEndpointFlip
import Submission.Definitions.Def_Geometry_Equichordal_CartesianAffine

open LeanEval.Geometry.Equichordal Geometry.Equichordal

set_option maxHeartbeats 1000000 in
theorem Geometry.Equichordal.endpoint_flip_signed_parameters (O X : Plane) (hO : O 1 = 0) (hX : X ∈ flipDomain O) :
    ∃! w : ℂ × ℂˣ,
      w.1 = (‖X-O‖ : ℂ) ∧
      affineRelationParam (O 0 : ℂ) w =
        (complexifyPoint X, complexifyPoint (-endpointFlip O X)) := by
  first
    | (revert O X hO hX; exact @_root_.P2M_Sol_a573157166b84b61847cf0d9568a2287.solution)
    | (revert O X hO hX; exact no_implicit_lambda% _root_.P2M_Sol_a573157166b84b61847cf0d9568a2287.solution)
    | (revert O X hO hX; exact _root_.P2M_Sol_a573157166b84b61847cf0d9568a2287.solution)
    | (apply _root_.P2M_Sol_a573157166b84b61847cf0d9568a2287.solution <;> assumption)
    | exact _root_.P2M_Sol_a573157166b84b61847cf0d9568a2287.solution
    | (intros; apply _root_.P2M_Sol_a573157166b84b61847cf0d9568a2287.solution <;> assumption)
