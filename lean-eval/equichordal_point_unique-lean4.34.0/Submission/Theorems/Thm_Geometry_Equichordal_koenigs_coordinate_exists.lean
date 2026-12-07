import Submission.P2M.Sol_1b8c7b873ba349fc88e1b1d286a5f894
import Mathlib.Analysis.Complex.LocallyUniformLimit
import Mathlib.Analysis.Analytic.Order
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.Analytic
import Mathlib.Tactic

open Topology Filter Metric Set
set_option maxHeartbeats 1000000 in
theorem Geometry.Equichordal.koenigs_coordinate_exists
    {g : ℂ → ℂ} {μ : ℂ}
    (hg : AnalyticAt ℂ g 0) (hg0 : g 0 = 0)
    (hder : deriv g 0 = μ) (hμ0 : μ ≠ 0) (hμ : ‖μ‖ < 1) :
    ∃ r > 0, ∃ ψ : ℂ → ℂ,
      AnalyticOnNhd ℂ ψ (Metric.ball 0 r) ∧
      ψ 0 = 0 ∧ deriv ψ 0 = 1 ∧
      Set.MapsTo g (Metric.ball 0 r) (Metric.ball 0 r) ∧
      Set.EqOn (ψ ∘ g) (fun z => μ * ψ z) (Metric.ball 0 r) ∧
      (∀ z ∈ Metric.ball 0 r,
        Tendsto (fun n : ℕ => μ⁻¹ ^ n * (g^[n]) z) atTop (nhds (ψ z))) ∧
      (μ.im = 0 →
        (∀ᶠ t : ℝ in nhds 0, (g (t : ℂ)).im = 0) →
          ∀ᶠ t : ℝ in nhds 0, (ψ (t : ℂ)).im = 0) := by
  first
    | (revert g μ hg hg0 hder hμ0 hμ; exact @_root_.P2M_Sol_1b8c7b873ba349fc88e1b1d286a5f894.solution)
    | (revert g μ hg hg0 hder hμ0 hμ; exact no_implicit_lambda% _root_.P2M_Sol_1b8c7b873ba349fc88e1b1d286a5f894.solution)
    | (revert g μ hg hg0 hder hμ0 hμ; exact _root_.P2M_Sol_1b8c7b873ba349fc88e1b1d286a5f894.solution)
    | (apply _root_.P2M_Sol_1b8c7b873ba349fc88e1b1d286a5f894.solution <;> assumption)
    | exact _root_.P2M_Sol_1b8c7b873ba349fc88e1b1d286a5f894.solution
    | (intros; apply _root_.P2M_Sol_1b8c7b873ba349fc88e1b1d286a5f894.solution <;> assumption)
