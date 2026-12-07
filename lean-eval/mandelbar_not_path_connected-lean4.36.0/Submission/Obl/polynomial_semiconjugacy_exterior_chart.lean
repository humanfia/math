import Submission.Port.RealIrreducible
import Mathlib
import ChallengeDeps
import Submission.Obl.polynomial_semiconjugacy_exterior_chart.Exterior
set_option linter.unusedVariables false

/-!
# Exterior coordinates for an entire polynomial semiconjugacy

The reciprocal polynomial map has a superattracting fixed point at zero.
A convergent logarithmic series constructs its local Böttcher coordinate;
inverting a local analytic inverse gives the polynomial's exterior chart.
Composing that chart with the given entire map transports the semiconjugacy.
-/

theorem Submission.polynomial_semiconjugacy_exterior_chart : ∀ c : ℂ, ∀ H : Polynomial ℂ, 2 ≤ H.natDegree → ∀ p : ℂ → ℂ, Differentiable ℂ p → (∀ t : ℂ, p (H.eval t) = (Nat.iterate (LeanEval.ComplexAnalysis.Tantibar c) 10) (p t)) → ∃ d : ℕ, ∃ R : ℝ, ∃ b g : ℂ → ℂ, 2 ≤ d ∧ 1 ≤ R ∧ DifferentiableOn ℂ g {w : ℂ | R < ‖w‖} ∧ Filter.Tendsto (fun t : ℂ => ‖b t‖) (Filter.cocompact ℂ) Filter.atTop ∧ Filter.Eventually (fun t : ℂ => g (b t) = p t) (Filter.cocompact ℂ) ∧ (∀ w : ℂ, R < ‖w‖ → g (w ^ d) = (Nat.iterate (LeanEval.ComplexAnalysis.Tantibar c) 10) (g w)) := by
  intro c H hd p hp hsem
  obtain ⟨R, b, j, hR, hj, hb, hjb, hconj⟩ :=
    Submission.Obl.polynomial_semiconjugacy_exterior_chart.polynomial_exterior_coordinate H hd
  refine ⟨H.natDegree, R, b, (fun w => p (j w)), hd, hR, ?_, hb, ?_, ?_⟩
  · intro w hw
    exact (hp (j w)).comp_differentiableWithinAt w (hj w hw)
  · filter_upwards [hjb] with t ht
    rw [ht]
  · intro w hw
    dsimp only
    rw [hconj w hw, hsem]
