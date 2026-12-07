import Submission.P2M.Sol_cb89a611b985490ebf72cdf40396804d
import Mathlib.Analysis.Complex.LocallyUniformLimit
import Mathlib.Analysis.Analytic.Order
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.Analytic
import Mathlib.Tactic

open Topology Filter Metric Set
set_option maxHeartbeats 1000000 in
theorem Geometry.Equichordal.scalar_realAnalytic_exists_holomorphicExtension
    {f : ℝ → ℝ} {t₀ : ℝ} (hf : AnalyticAt ℝ f t₀) :
    ∃ ε > 0, ∃ F : ℂ → ℂ,
      AnalyticOnNhd ℂ F (Metric.ball (t₀ : ℂ) ε) ∧
      (∀ t : ℝ, (t : ℂ) ∈ Metric.ball (t₀ : ℂ) ε →
        F t = Complex.ofReal (f t)) := by
  first
    | (revert f t₀ hf; exact @_root_.P2M_Sol_cb89a611b985490ebf72cdf40396804d.solution)
    | (revert f t₀ hf; exact no_implicit_lambda% _root_.P2M_Sol_cb89a611b985490ebf72cdf40396804d.solution)
    | (revert f t₀ hf; exact _root_.P2M_Sol_cb89a611b985490ebf72cdf40396804d.solution)
    | (apply _root_.P2M_Sol_cb89a611b985490ebf72cdf40396804d.solution <;> assumption)
    | exact _root_.P2M_Sol_cb89a611b985490ebf72cdf40396804d.solution
    | (intros; apply _root_.P2M_Sol_cb89a611b985490ebf72cdf40396804d.solution <;> assumption)
