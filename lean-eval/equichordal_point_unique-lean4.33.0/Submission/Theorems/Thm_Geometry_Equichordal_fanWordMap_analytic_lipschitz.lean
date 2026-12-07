import Submission.P2M.Sol_84a853aeb79445ee97b890fdc74129a8
import Submission.Definitions.Def_Geometry_Equichordal_FanComposition
import Mathlib.Analysis.Analytic.Basic

open Geometry.Equichordal Metric Set
set_option maxHeartbeats 1000000 in
theorem Geometry.Equichordal.fanWordMap_analytic_lipschitz (b : ℝ) (hb : 0 < b) (hb1 : b < 1 / 2) (w : List Bool) (k : ℤ) :
    fanWordMap (b : ℂ) w (fanHalfCenter k, 0) =
      (fanHalfCenter (fanWordIndex k w), 0) ∧
    AnalyticAt ℂ (fanWordMap (b : ℂ) w) (fanHalfCenter k, 0) ∧
    ∃ r L : ℝ, 0 < r ∧ 0 < L ∧
      ∀ p ∈ ball (fanHalfCenter k, (0 : ℂ)) r,
      ∀ q ∈ ball (fanHalfCenter k, (0 : ℂ)) r,
        ‖fanWordMap (b : ℂ) w p - fanWordMap (b : ℂ) w q‖ ≤ L * ‖p - q‖ := by
  first
    | (revert b hb hb1 w k; exact @_root_.P2M_Sol_84a853aeb79445ee97b890fdc74129a8.solution)
    | (revert b hb hb1 w k; exact no_implicit_lambda% _root_.P2M_Sol_84a853aeb79445ee97b890fdc74129a8.solution)
    | (revert b hb hb1 w k; exact _root_.P2M_Sol_84a853aeb79445ee97b890fdc74129a8.solution)
    | (apply _root_.P2M_Sol_84a853aeb79445ee97b890fdc74129a8.solution <;> assumption)
    | exact _root_.P2M_Sol_84a853aeb79445ee97b890fdc74129a8.solution
    | (intros; apply _root_.P2M_Sol_84a853aeb79445ee97b890fdc74129a8.solution <;> assumption)
