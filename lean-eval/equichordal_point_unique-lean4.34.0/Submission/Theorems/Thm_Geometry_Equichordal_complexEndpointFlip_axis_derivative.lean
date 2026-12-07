import Submission.P2M.Sol_35840016d68241baadc26057dcd578b6
import Submission.Definitions.Def_Geometry_Equichordal_AxialDynamics
import Submission.Definitions.Def_Geometry_Equichordal_ComplexEndpointFlip

open LeanEval.Geometry.Equichordal Geometry.Equichordal

set_option maxHeartbeats 1000000 in
theorem Geometry.Equichordal.complexEndpointFlip_axis_derivative {o x : ℝ} (hxo : x ≠ o) :
    DifferentiableAt ℂ (complexEndpointFlip (axisPoint o))
      (complexifyPoint (axisPoint x)) ∧
    ∀ v : AffinePoint,
      fderiv ℂ (complexEndpointFlip (axisPoint o))
        (complexifyPoint (axisPoint x)) v =
          (v.1, (1 - ((|x - o| : ℝ) : ℂ)⁻¹) * v.2) := by
  first
    | (revert o x hxo; exact @_root_.P2M_Sol_35840016d68241baadc26057dcd578b6.solution)
    | (revert o x hxo; exact no_implicit_lambda% _root_.P2M_Sol_35840016d68241baadc26057dcd578b6.solution)
    | (revert o x hxo; exact _root_.P2M_Sol_35840016d68241baadc26057dcd578b6.solution)
    | (apply _root_.P2M_Sol_35840016d68241baadc26057dcd578b6.solution <;> assumption)
    | exact _root_.P2M_Sol_35840016d68241baadc26057dcd578b6.solution
    | (intros; apply _root_.P2M_Sol_35840016d68241baadc26057dcd578b6.solution <;> assumption)
