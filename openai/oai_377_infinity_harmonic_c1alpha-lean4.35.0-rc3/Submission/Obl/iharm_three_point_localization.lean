import Submission.Obl.iharm_three_point_localization.LocalizationAssembly

open Metric Set

theorem Submission.iharm_three_point_localization (E : Type) [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] (L δ : ℝ) (hδ : 0 < δ) :
    ∃ C : ℝ, 0 < C ∧ ∃ B : E → ℝ, ContDiff ℝ 2 B ∧ (∀ z : E, δ / 2 ≤ B z) ∧
      ∀ ρ : ℝ, 0 < ρ → ∃ ε : ℝ, 0 < ε ∧
        ∀ (U : E → ℝ) (P : E) (a : ℝ) (Ψ : (Fin 3 → E) → ℝ),
          Ψ = (fun v => inner ℝ P (v 0) + inner ℝ P (v 1) - 2 * inner ℝ P (v 2) +
            (B ((1 / 2 : ℝ) • (v 0 + v 1)) *
              (‖v 0 - v 1‖ - ‖v 0 - v 1‖ * Real.sqrt ‖v 0 - v 1‖ / 8) +
              ‖v 2 - (1 / 2 : ℝ) • (v 0 + v 1)‖ ^ 2 / ‖v 0 - v 1‖ ^ 2)) →
          ContinuousOn U (ball 0 1) →
          (∀ x ∈ ball (0 : E) 1, ∀ y ∈ ball (0 : E) 1, |U x - U y| ≤ L * ‖x - y‖) →
          (∀ x ∈ ball (0 : E) 1, |U x - inner ℝ P x - a| ≤ ε) →
          ∀ x ∈ ball (0 : E) (1 / 4), ∀ y ∈ ball (0 : E) (1 / 4),
            δ * ‖x - y‖ < U x + U y - 2 * U ((1 / 2 : ℝ) • (x + y)) →
            ∃ v : Fin 3 → E, (∀ j, v j ∈ ball (0 : E) 1) ∧ ‖P‖ ≤ C ∧
              ‖(1 / 2 : ℝ) • (v 0 + v 1)‖ ≤ 1 / 2 ∧
              0 < ‖v 0 - v 1‖ ∧ ‖v 0 - v 1‖ < ρ ∧
              ‖v 2 - (1 / 2 : ℝ) • (v 0 + v 1)‖ ≤ C * ‖v 0 - v 1‖ ^ 2 ∧
              IsLocalMax (fun v => U (v 0) + U (v 1) - 2 * U (v 2) - Ψ v) v := by
  exact Submission.Obl.iharm_three_point_localization.localization E L δ hδ
