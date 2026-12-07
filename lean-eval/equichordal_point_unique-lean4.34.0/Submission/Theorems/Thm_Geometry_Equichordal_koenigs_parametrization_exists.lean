import Submission.P2M.Sol_7f1ce0d887824c9ca5379ef63590cc94
import Mathlib.Analysis.Complex.LocallyUniformLimit
import Mathlib.Analysis.Analytic.Order
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.Analytic
import Mathlib.Tactic

open Topology Filter Metric Set
set_option maxHeartbeats 1000000 in
theorem Geometry.Equichordal.koenigs_parametrization_exists
    {g : ℂ → ℂ} {μ : ℂ}
    (hg : AnalyticAt ℂ g 0) (hg0 : g 0 = 0)
    (hder : deriv g 0 = μ) (hμ0 : μ ≠ 0) (hμ : ‖μ‖ < 1) :
    ∃ ε > 0, ∃ φ : ℂ → ℂ,
      AnalyticOnNhd ℂ φ (Metric.ball 0 ε) ∧
      φ 0 = 0 ∧ deriv φ 0 = 1 ∧
      Set.InjOn φ (Metric.ball 0 ε) ∧
      Set.MapsTo (fun z : ℂ => μ*z) (Metric.ball 0 ε) (Metric.ball 0 ε) ∧
      Set.EqOn (g ∘ φ) (fun z => φ (μ*z)) (Metric.ball 0 ε) ∧
      (μ.im = 0 →
        (∀ᶠ t : ℝ in nhds 0, (g (t : ℂ)).im = 0) →
          ∀ᶠ t : ℝ in nhds 0, (φ (t : ℂ)).im = 0) := by
  first
    | (revert g μ hg hg0 hder hμ0 hμ; exact @_root_.P2M_Sol_7f1ce0d887824c9ca5379ef63590cc94.solution)
    | (revert g μ hg hg0 hder hμ0 hμ; exact no_implicit_lambda% _root_.P2M_Sol_7f1ce0d887824c9ca5379ef63590cc94.solution)
    | (revert g μ hg hg0 hder hμ0 hμ; exact _root_.P2M_Sol_7f1ce0d887824c9ca5379ef63590cc94.solution)
    | (apply _root_.P2M_Sol_7f1ce0d887824c9ca5379ef63590cc94.solution <;> assumption)
    | exact _root_.P2M_Sol_7f1ce0d887824c9ca5379ef63590cc94.solution
    | (intros; apply _root_.P2M_Sol_7f1ce0d887824c9ca5379ef63590cc94.solution <;> assumption)
