import Submission.P2M.Sol_450e29ca212b41059e81c576c704f105
import Submission.Definitions.Def_Geometry_Equichordal_FanCharacteristics
import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Analytic.Basic

open Geometry.Equichordal Metric Set Filter Topology
set_option maxHeartbeats 1000000 in
theorem Geometry.Equichordal.fanWordCurve_analytic_characteristic_bound (b : ℝ) (hb : 0 < b) (hb1 : b < 1 / 2)
    (φ : ℂ → ℂ × ℂ) (hφ : AnalyticAt ℂ φ 0)
    (hφ0 : φ 0 = (fanHalfCenter 0, 0)) (hx : (deriv φ 0).1 = 0)
    (R : ℝ) (hR : 0 < R) :
    let μ := (1 - 2 * b) / (1 + 2 * b)
    ∃ r C : ℝ, 0 < r ∧ r < R ∧ 0 < C ∧
      ∀ w : List Bool,
        AnalyticOnNhd ℂ (fanWordCurve (b : ℂ) μ φ w) (ball 0 r) ∧
        ∀ z : ℂ, ‖z‖ < r →
          ‖(fanWordCurve (b : ℂ) μ φ w z).1 - fanHalfCenter (fanWordIndex 0 w)‖ ≤
            C * fanWordCharacteristic b w * ‖z‖ ^ 2 ∧
          ‖(fanWordCurve (b : ℂ) μ φ w z).2‖ ≤
            C * fanWordCharacteristic b w * ‖z‖ := by
  first
    | (revert b hb hb1 φ hφ hφ0 hx R hR; exact @_root_.P2M_Sol_450e29ca212b41059e81c576c704f105.solution)
    | (revert b hb hb1 φ hφ hφ0 hx R hR; exact no_implicit_lambda% _root_.P2M_Sol_450e29ca212b41059e81c576c704f105.solution)
    | (revert b hb hb1 φ hφ hφ0 hx R hR; exact _root_.P2M_Sol_450e29ca212b41059e81c576c704f105.solution)
    | (apply _root_.P2M_Sol_450e29ca212b41059e81c576c704f105.solution <;> assumption)
    | exact _root_.P2M_Sol_450e29ca212b41059e81c576c704f105.solution
    | (intros; apply _root_.P2M_Sol_450e29ca212b41059e81c576c704f105.solution <;> assumption)
