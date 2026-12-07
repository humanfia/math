import Submission.P2M.Sol_b36816fbaf6b41d793b10ee3b4f7f633
import Submission.Definitions.Def_Geometry_Equichordal_ComplexEndpointFlip
import Submission.Definitions.Def_Geometry_Equichordal_AxialDynamics

open LeanEval.Geometry.Equichordal Geometry.Equichordal
open Metric Set
set_option maxHeartbeats 1000000 in
theorem Geometry.Equichordal.complexEndpointFlip_fderiv_axis (o x : ℝ) (hp : axisPoint x ∈ flipDomain (axisPoint o))
    (v : AffinePoint) :
    fderiv ℂ (complexEndpointFlip (axisPoint o))
      (complexifyPoint (axisPoint x)) v =
      (v.1, ((-(1 - ‖axisPoint x - axisPoint o‖) /
        ‖axisPoint x - axisPoint o‖ : ℝ) : ℂ) * v.2) := by
  first
    | (revert o x hp v; exact @_root_.P2M_Sol_b36816fbaf6b41d793b10ee3b4f7f633.solution)
    | (revert o x hp v; exact no_implicit_lambda% _root_.P2M_Sol_b36816fbaf6b41d793b10ee3b4f7f633.solution)
    | (revert o x hp v; exact _root_.P2M_Sol_b36816fbaf6b41d793b10ee3b4f7f633.solution)
    | (apply _root_.P2M_Sol_b36816fbaf6b41d793b10ee3b4f7f633.solution <;> assumption)
    | exact _root_.P2M_Sol_b36816fbaf6b41d793b10ee3b4f7f633.solution
    | (intros; apply _root_.P2M_Sol_b36816fbaf6b41d793b10ee3b4f7f633.solution <;> assumption)
