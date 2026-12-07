import Submission.P2M.Sol_053adbf3d0e04630bf436ec013588894
import Submission.Definitions.Def_Geometry_Equichordal_ComplexEndpointFlip

open LeanEval.Geometry.Equichordal Geometry.Equichordal Metric Set

set_option maxHeartbeats 1000000 in
theorem Geometry.Equichordal.complexEndpointFlip_mapsTo_involutive (O : Plane) :
    MapsTo (complexEndpointFlip O) (complexEndpointFlipDomain O) (complexEndpointFlipDomain O) ∧
      ∀ z ∈ complexEndpointFlipDomain O, complexEndpointFlip O (complexEndpointFlip O z) = z := by
  first
    | (revert O; exact @_root_.P2M_Sol_053adbf3d0e04630bf436ec013588894.solution)
    | (revert O; exact no_implicit_lambda% _root_.P2M_Sol_053adbf3d0e04630bf436ec013588894.solution)
    | (revert O; exact _root_.P2M_Sol_053adbf3d0e04630bf436ec013588894.solution)
    | (apply _root_.P2M_Sol_053adbf3d0e04630bf436ec013588894.solution <;> assumption)
    | exact _root_.P2M_Sol_053adbf3d0e04630bf436ec013588894.solution
    | (intros; apply _root_.P2M_Sol_053adbf3d0e04630bf436ec013588894.solution <;> assumption)
