import Submission.P2M.Sol_b7a709183fb14adc87c5f7cedc3ed066
import Submission.Definitions.Def_Geometry_Equichordal_FanHistoryCharts
import Mathlib.Tactic

open Geometry.Equichordal
set_option maxHeartbeats 1000000 in
theorem Geometry.Equichordal.fanHistory_coordinates (b : ℂ) (μ : ℝ) (φ : ℂ → ℂ × ℂ)
    (n : ℕ) (w : Fin n → Bool) (z : ℂ) :
    List.ofFn (fanHistory b μ φ w z) = fanWordTrajectory b μ φ (List.ofFn w) z ∧
    ∀ j : Fin (n + 1),
      fanHistory b μ φ w z j =
        semiProjectivePoint b
          (fanWordCurve b μ φ ((List.ofFn w).drop j.val) ((μ : ℂ) ^ j.val * z)).1
          (fanWordCurve b μ φ ((List.ofFn w).drop j.val) ((μ : ℂ) ^ j.val * z)).2 := by
  first
    | (revert b μ φ n w z; exact @_root_.P2M_Sol_b7a709183fb14adc87c5f7cedc3ed066.solution)
    | (revert b μ φ n w z; exact no_implicit_lambda% _root_.P2M_Sol_b7a709183fb14adc87c5f7cedc3ed066.solution)
    | (revert b μ φ n w z; exact _root_.P2M_Sol_b7a709183fb14adc87c5f7cedc3ed066.solution)
    | (apply _root_.P2M_Sol_b7a709183fb14adc87c5f7cedc3ed066.solution <;> assumption)
    | exact _root_.P2M_Sol_b7a709183fb14adc87c5f7cedc3ed066.solution
    | (intros; apply _root_.P2M_Sol_b7a709183fb14adc87c5f7cedc3ed066.solution <;> assumption)
