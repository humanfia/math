import Mathlib
import ChallengeDeps
import Submission.Obl.iharm_three_point_second_variation.Glue
set_option linter.unusedVariables false

/-!
# `Submission.iharm_three_point_second_variation`

Prove the theorem at the end of this file and keep its statement exactly as
it is. Put helper declarations in `namespace Submission.Obl.iharm_three_point_second_variation`, where others can
reuse them, or make them `private`. Only this file and `Submission/Obl/iharm_three_point_second_variation/`
belong to this obligation.
-/

theorem Submission.iharm_three_point_second_variation : ∀ (E : Type) [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E], ∀ (δ C : ℝ), 0 < δ → 0 < C → ∀ B : E → ℝ, ContDiff ℝ 2 B → (∀ z : E, δ / 2 ≤ B z) → ∃ ρ : ℝ, 0 < ρ ∧ ∀ (P : E) (zh : Fin 3 → E) (Ψ : (Fin 3 → E) → ℝ), Ψ = (fun v => inner ℝ P (v 0) + inner ℝ P (v 1) - 2 * inner ℝ P (v 2) + (B ((1 / 2 : ℝ) • (v 0 + v 1)) * (‖v 0 - v 1‖ - ‖v 0 - v 1‖ * Real.sqrt ‖v 0 - v 1‖ / 8) + ‖v 2 - (1 / 2 : ℝ) • (v 0 + v 1)‖ ^ 2 / ‖v 0 - v 1‖ ^ 2)) → ‖P‖ ≤ C → ‖((1 / 2 : ℝ) • (zh 0 + zh 1))‖ ≤ 1 / 2 → 0 < ‖zh 0 - zh 1‖ → ‖zh 0 - zh 1‖ < ρ → ‖zh 2 - ((1 / 2 : ℝ) • (zh 0 + zh 1))‖ ≤ C * ‖zh 0 - zh 1‖ ^ 2 → ContDiffAt ℝ 2 Ψ zh ∧ fderiv ℝ (fderiv ℝ Ψ) zh (fun j => (if j = 2 then (-1 / 2 : ℝ) else 1) • (InnerProductSpace.toDual ℝ E).symm (fderiv ℝ (fun y => Ψ (Function.update zh j y)) (zh j))) (fun j => (if j = 2 then (-1 / 2 : ℝ) else 1) • (InnerProductSpace.toDual ℝ E).symm (fderiv ℝ (fun y => Ψ (Function.update zh j y)) (zh j))) < 0 := by
  intro E _ _ _ δ C hδ hC B hB hBlow
  exact Submission.Obl.iharm_three_point_second_variation.main_of_hessianIdentity
    Submission.Obl.iharm_three_point_second_variation.hessianIdentity δ C hδ hC B hB hBlow
