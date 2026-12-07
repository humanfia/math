import Submission.P2M.Sol_883fc11fac814240855d8be30a297016
import Submission.Definitions.Def_Geometry_Equichordal_CenteredEndpointMap

open LeanEval.Geometry.Equichordal Geometry.Equichordal

set_option maxHeartbeats 1000000 in
theorem Geometry.Equichordal.centeredEndpointMap_complex_chart (O : Plane) : Nonempty (ComplexCenteredEndpointChart O) := by
  first
    | (revert O; exact @_root_.P2M_Sol_883fc11fac814240855d8be30a297016.solution)
    | (revert O; exact no_implicit_lambda% _root_.P2M_Sol_883fc11fac814240855d8be30a297016.solution)
    | (revert O; exact _root_.P2M_Sol_883fc11fac814240855d8be30a297016.solution)
    | (apply _root_.P2M_Sol_883fc11fac814240855d8be30a297016.solution <;> assumption)
    | exact _root_.P2M_Sol_883fc11fac814240855d8be30a297016.solution
    | (intros; apply _root_.P2M_Sol_883fc11fac814240855d8be30a297016.solution <;> assumption)
