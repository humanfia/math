import Submission.P2M.Sol_caecf96c662e48b59b412d8fb7739b13
import Submission.Definitions.Def_Geometry_Equichordal_CenteredEndpointMap
import Submission.Definitions.Def_Geometry_Equichordal_AxialDynamics
import Submission.Definitions.Def_Geometry_Equichordal_CartesianAffine
import Mathlib.Tactic.Abel
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith

open Geometry.Equichordal LeanEval.Geometry.Equichordal
set_option maxHeartbeats 1000000 in
theorem Geometry.Equichordal.cartesian_affine_real_target_bound_selects_centeredEndpointMap (b : ℝ) (p q : Plane)
    (hq : ‖q + axisPoint b‖ < 1)
    (hrel : CartesianAffineRelation (b : ℂ) (complexifyPoint p) (complexifyPoint q)) :
    q = centeredEndpointMap (axisPoint b) p := by
  first
    | (revert b p q hq hrel; exact @_root_.P2M_Sol_caecf96c662e48b59b412d8fb7739b13.solution)
    | (revert b p q hq hrel; exact no_implicit_lambda% _root_.P2M_Sol_caecf96c662e48b59b412d8fb7739b13.solution)
    | (revert b p q hq hrel; exact _root_.P2M_Sol_caecf96c662e48b59b412d8fb7739b13.solution)
    | (apply _root_.P2M_Sol_caecf96c662e48b59b412d8fb7739b13.solution <;> assumption)
    | exact _root_.P2M_Sol_caecf96c662e48b59b412d8fb7739b13.solution
    | (intros; apply _root_.P2M_Sol_caecf96c662e48b59b412d8fb7739b13.solution <;> assumption)
