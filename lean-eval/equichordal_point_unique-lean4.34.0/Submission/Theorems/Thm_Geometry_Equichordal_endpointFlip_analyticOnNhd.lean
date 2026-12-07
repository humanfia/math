import Submission.P2M.Sol_ff1111bcee2b4a8d8d4f932fdfbf1c4d
import Submission.Definitions.Def_Geometry_Equichordal_EndpointFlip

open LeanEval.Geometry.Equichordal Geometry.Equichordal

set_option maxHeartbeats 1000000 in
theorem Geometry.Equichordal.endpointFlip_analyticOnNhd (O : Plane) :
    AnalyticOnNhd ℝ (endpointFlip O) (flipDomain O) := by
  first
    | (revert O; exact @_root_.P2M_Sol_ff1111bcee2b4a8d8d4f932fdfbf1c4d.solution)
    | (revert O; exact no_implicit_lambda% _root_.P2M_Sol_ff1111bcee2b4a8d8d4f932fdfbf1c4d.solution)
    | (revert O; exact _root_.P2M_Sol_ff1111bcee2b4a8d8d4f932fdfbf1c4d.solution)
    | (apply _root_.P2M_Sol_ff1111bcee2b4a8d8d4f932fdfbf1c4d.solution <;> assumption)
    | exact _root_.P2M_Sol_ff1111bcee2b4a8d8d4f932fdfbf1c4d.solution
    | (intros; apply _root_.P2M_Sol_ff1111bcee2b4a8d8d4f932fdfbf1c4d.solution <;> assumption)
