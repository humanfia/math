import Mathlib
import ChallengeDeps
import Submission.Obl.iharm_semiconvex_jensen.ContactLipschitz
import Submission.Obl.iharm_semiconvex_jensen.Semiconvexity
import Submission.Obl.iharm_semiconvex_jensen.Assembly
set_option linter.unusedVariables false

/-!
# `Submission.iharm_semiconvex_jensen`

Prove the theorem at the end of this file and keep its statement exactly as
it is. Put helper declarations in `namespace Submission.Obl.iharm_semiconvex_jensen`, where others can
reuse them, or make them `private`. Only this file and `Submission/Obl/iharm_semiconvex_jensen/`
belong to this obligation.
-/

theorem Submission.iharm_semiconvex_jensen : ∀ (E : Type) [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] (f : E → ℝ) (x₀ : E) (r η K : ℝ) (μ : MeasureTheory.Measure E) [μ.IsAddHaarMeasure] (P : E → Prop), 0 < r → 0 < η → ContinuousOn f (Metric.closedBall x₀ r) → (∀ x ∈ Metric.closedBall x₀ r, f x ≤ f x₀) → ConvexOn ℝ (Metric.ball x₀ r) (fun x => f x + K / 2 * ‖x‖ ^ 2) → (∀ᵐ x ∂μ, P x) → ∃ z ∈ Metric.ball x₀ r, P z ∧ ∃ p : E, ‖p‖ ≤ 2 * η * r ∧ ∀ x ∈ Metric.closedBall x₀ r, f x ≤ f z + inner ℝ p (x - z) + η / 2 * ‖x - z‖ ^ 2 := by
  intro E _ _ _ _ _ f x₀ r η K μ _ P hr hη hf hmax hconv hP
  let K' : ℝ := max K 0
  have hK' : 0 ≤ K' := le_max_right _ _
  have hconv' : ConvexOn ℝ (Metric.ball x₀ r) (fun x => f x + K' / 2 * ‖x‖ ^ 2) :=
    Submission.Obl.iharm_semiconvex_jensen.semiconvex_constant_mono (le_max_left _ _) hconv
  let L : NNReal := ⟨2 * K' + η, by positivity⟩
  refine Submission.Obl.iharm_semiconvex_jensen.jensen_of_contact_lipschitz L hr hη hf hmax
    ?_ μ hP
  intro y z p q hy hz hyp hzq
  exact Submission.Obl.iharm_semiconvex_jensen.contact_covector_lipschitz
    hr hη.le hK' hconv' hy hz hyp hzq
