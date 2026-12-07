import Submission.P2M.Sol_d2d7b3b01f744c378516a62d52e11162
import Submission.Definitions.Def_Geometry_Equichordal_ComplexEndpointFlip

open LeanEval.Geometry.Equichordal Geometry.Equichordal Metric Set

set_option maxHeartbeats 1000000 in
theorem Geometry.Equichordal.complexEndpointFlip_isOpen_analytic (O : Plane) :
    IsOpen (complexEndpointFlipDomain O) ∧
      AnalyticOnNhd ℂ (complexEndpointFlip O) (complexEndpointFlipDomain O) := by
  first
    | (revert O; exact @_root_.P2M_Sol_d2d7b3b01f744c378516a62d52e11162.solution)
    | (revert O; exact no_implicit_lambda% _root_.P2M_Sol_d2d7b3b01f744c378516a62d52e11162.solution)
    | (revert O; exact _root_.P2M_Sol_d2d7b3b01f744c378516a62d52e11162.solution)
    | (apply _root_.P2M_Sol_d2d7b3b01f744c378516a62d52e11162.solution <;> assumption)
    | exact _root_.P2M_Sol_d2d7b3b01f744c378516a62d52e11162.solution
    | (intros; apply _root_.P2M_Sol_d2d7b3b01f744c378516a62d52e11162.solution <;> assumption)
