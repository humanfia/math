import Submission.P2M.Sol_8665859961124527ba9b9ddf3a788f5b
import Submission.Definitions.Def_Geometry_Equichordal_FanCoordinates
import Mathlib.Analysis.SpecialFunctions.Exp

open Geometry.Equichordal
set_option maxHeartbeats 1000000 in
theorem Geometry.Equichordal.fanSlopeTransfer_exponential_perturbation_bound (b c x : ℂ) (d E t : ℝ) (hd : 0 < d)
    (hE : 0 ≤ E) (hcm : d ≤ ‖c - b‖) (hcp : d ≤ ‖c + b‖)
    (hsmall : E * t ^ 2 ≤ d / 2) (hxc : ‖x - c‖ ≤ E * t ^ 2) :
    x + b ≠ 0 ∧ ‖fanSlopeTransfer b x‖ ≤
      ‖fanSlopeTransfer b c‖ * Real.exp (4 * E / d * t ^ 2) := by
  first
    | (revert b c x d E t hd hE hcm hcp hsmall hxc; exact @_root_.P2M_Sol_8665859961124527ba9b9ddf3a788f5b.solution)
    | (revert b c x d E t hd hE hcm hcp hsmall hxc; exact no_implicit_lambda% _root_.P2M_Sol_8665859961124527ba9b9ddf3a788f5b.solution)
    | (revert b c x d E t hd hE hcm hcp hsmall hxc; exact _root_.P2M_Sol_8665859961124527ba9b9ddf3a788f5b.solution)
    | (apply _root_.P2M_Sol_8665859961124527ba9b9ddf3a788f5b.solution <;> assumption)
    | exact _root_.P2M_Sol_8665859961124527ba9b9ddf3a788f5b.solution
    | (intros; apply _root_.P2M_Sol_8665859961124527ba9b9ddf3a788f5b.solution <;> assumption)
