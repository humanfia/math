import Submission.P2M.Sol_3dea61b42f844744bb9e2cd39b97a6c4
import Mathlib.Analysis.Analytic.Order
import Mathlib.Analysis.Complex.Basic

open Filter Topology Metric Set
set_option maxHeartbeats 1000000 in
theorem Geometry.Equichordal.analytic_curve_quadratic_linear_bounds (c : ℂ) (φ : ℂ → ℂ × ℂ)
    (hφ : AnalyticAt ℂ φ 0) (hφ0 : φ 0 = (c, 0)) (hx : (deriv φ 0).1 = 0) :
    ∃ P Q r : ℝ, 0 < P ∧ 0 < Q ∧ 0 < r ∧
      AnalyticOnNhd ℂ φ (ball 0 r) ∧
      ∀ z : ℂ, ‖z‖ < r → ‖(φ z).1 - c‖ ≤ P * ‖z‖ ^ 2 ∧ ‖(φ z).2‖ ≤ Q * ‖z‖ := by
  first
    | (revert c φ hφ hφ0 hx; exact @_root_.P2M_Sol_3dea61b42f844744bb9e2cd39b97a6c4.solution)
    | (revert c φ hφ hφ0 hx; exact no_implicit_lambda% _root_.P2M_Sol_3dea61b42f844744bb9e2cd39b97a6c4.solution)
    | (revert c φ hφ hφ0 hx; exact _root_.P2M_Sol_3dea61b42f844744bb9e2cd39b97a6c4.solution)
    | (apply _root_.P2M_Sol_3dea61b42f844744bb9e2cd39b97a6c4.solution <;> assumption)
    | exact _root_.P2M_Sol_3dea61b42f844744bb9e2cd39b97a6c4.solution
    | (intros; apply _root_.P2M_Sol_3dea61b42f844744bb9e2cd39b97a6c4.solution <;> assumption)
