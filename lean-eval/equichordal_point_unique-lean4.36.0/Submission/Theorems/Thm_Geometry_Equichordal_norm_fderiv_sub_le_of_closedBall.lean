import Submission.P2M.Sol_7fa9424e2ac74ff594c25c607cf3695e
import Mathlib.Analysis.Complex.Liouville

open Topology Filter Metric Set

set_option maxHeartbeats 1000000 in
theorem Geometry.Equichordal.norm_fderiv_sub_le_of_closedBall
    {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [NormedAddCommGroup F] [NormedSpace ℂ F] [CompleteSpace F]
    {f g : E → F} {x : E} {R C : ℝ}
    (hR : 0 < R)
    (hf : AnalyticOnNhd ℂ f (Metric.closedBall x R))
    (hg : AnalyticOnNhd ℂ g (Metric.closedBall x R))
    (hC : ∀ w ∈ Metric.closedBall x R, ‖f w - g w‖ ≤ C)
    (hCnonneg : 0 ≤ C) :
    ‖fderiv ℂ f x - fderiv ℂ g x‖ ≤ C / R := by
  first
    | (revert E F f g x R C hR hf hg hC hCnonneg; exact @_root_.P2M_Sol_7fa9424e2ac74ff594c25c607cf3695e.solution)
    | (revert E F f g x R C hR hf hg hC hCnonneg; exact no_implicit_lambda% _root_.P2M_Sol_7fa9424e2ac74ff594c25c607cf3695e.solution)
    | (revert E F f g x R C hR hf hg hC hCnonneg; exact _root_.P2M_Sol_7fa9424e2ac74ff594c25c607cf3695e.solution)
    | (apply _root_.P2M_Sol_7fa9424e2ac74ff594c25c607cf3695e.solution <;> assumption)
    | exact _root_.P2M_Sol_7fa9424e2ac74ff594c25c607cf3695e.solution
    | (intros; apply _root_.P2M_Sol_7fa9424e2ac74ff594c25c607cf3695e.solution <;> assumption)
