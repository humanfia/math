import Mathlib
import ChallengeDeps
import Submission.Obl.iharm_semiconvex_jensen
import Submission.Obl.iharm_semiconvex_contact_jets.Selection
import Submission.Obl.iharm_semiconvex_contact_jets.Assembly
set_option linter.unusedVariables false

/-!
# `Submission.iharm_semiconvex_contact_jets`

Prove the theorem at the end of this file and keep its statement exactly as
it is. Put helper declarations in `namespace Submission.Obl.iharm_semiconvex_contact_jets`, where others can
reuse them, or make them `private`. Only this file and `Submission/Obl/iharm_semiconvex_contact_jets/`
belong to this obligation.

The proof: `jets_of_quadratic_selection` (`Assembly`, by x0022) builds the jet sequences from
quadratic test polynomials once a contact point can be selected for each of them;
`exists_contact_point` (`Selection`, by x0025) selects that point from the Jensen hypothesis
and the seed's Alexandrov theorem.
-/

theorem Submission.iharm_semiconvex_contact_jets : (∀ (E : Type) [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] (f : E → ℝ) (x₀ : E) (r η K : ℝ) (μ : MeasureTheory.Measure E) [μ.IsAddHaarMeasure] (P : E → Prop), 0 < r → 0 < η → ContinuousOn f (Metric.closedBall x₀ r) → (∀ x ∈ Metric.closedBall x₀ r, f x ≤ f x₀) → ConvexOn ℝ (Metric.ball x₀ r) (fun x => f x + K / 2 * ‖x‖ ^ 2) → (∀ᵐ x ∂μ, P x) → ∃ z ∈ Metric.ball x₀ r, P z ∧ ∃ p : E, ‖p‖ ≤ 2 * η * r ∧ ∀ x ∈ Metric.closedBall x₀ r, f x ≤ f z + inner ℝ p (x - z) + η / 2 * ‖x - z‖ ^ 2) → ∀ (V : Type) [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V] (N : ℕ) (U : Fin N → Set V) (g : Fin N → V → ℝ) (Ψ : (Fin N → V) → ℝ) (zh : Fin N → V), (∀ j, IsOpen (U j)) → (∀ j, ContinuousOn (g j) (U j)) → (∀ j, ∃ Q : V →L[ℝ] V →L[ℝ] ℝ, ConvexOn ℝ (U j) (fun y => g j y + Q y y)) → (∀ j, zh j ∈ U j) → ContDiffAt ℝ 2 Ψ zh → (∀ᶠ y in nhds zh, Finset.univ.sum (fun j => g j (y j)) - Ψ y ≤ Finset.univ.sum (fun j => g j (zh j)) - Ψ zh) → ∃ (x : ℕ → Fin N → V) (p : ℕ → Fin N → (V →L[ℝ] ℝ)) (A : ℕ → Fin N → V →L[ℝ] V →L[ℝ] ℝ) (B : ℕ → (Fin N → V) →L[ℝ] (Fin N → V) →L[ℝ] ℝ), (∀ j, Filter.Tendsto (fun n => p n j) Filter.atTop (nhds (fderiv ℝ (fun y => Ψ (Function.update zh j y)) (zh j)))) ∧ Filter.Tendsto B Filter.atTop (nhds (fderiv ℝ (fderiv ℝ Ψ) zh)) ∧ ∀ n, (∀ j, x n j ∈ U j) ∧ (∀ j, ∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧ ∀ h : V, ‖h‖ < δ → (g j) ((x n j) + h) ≤ (g j) (x n j) + (p n j) h + (A n j) h h / 2 + ε * ‖h‖ ^ 2) ∧ ∀ v : Fin N → V, Finset.univ.sum (fun j => A n j (v j) (v j)) ≤ B n v v := by
  intro hJ V _ _ _ N U g Ψ zh hU hg hconv hzh hΨ hmax
  apply Submission.Obl.iharm_semiconvex_contact_jets.jets_of_quadratic_selection hΨ hmax
  intro a D H hloc ρ η hρ hη
  exact Submission.Obl.iharm_semiconvex_contact_jets.exists_contact_point hJ hU hg hconv
    (Submission.Lib.IHarmQuadratic.bilinearTest_contDiff a D H zh).continuous
    (Submission.Obl.iharm_semiconvex_contact_jets.bilinearTest_semiconcave a D H zh)
    hzh hloc hρ hη
