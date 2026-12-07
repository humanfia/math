import Mathlib
import ChallengeDeps
import Submission.Lib.FiniteMorseApproximation
import Submission.Obl.Weinstein__finiteBorelCriticalCrossings.LocalClasses
set_option linter.unusedVariables false

/-!
# `Submission.Weinstein.finiteBorelCriticalCrossings`

Prove the theorem at the end of this file and keep its statement exactly as
it is. Put helper declarations in `namespace Submission.Obl.Weinstein__finiteBorelCriticalCrossings`, where others can
reuse them, or make them `private`. Only this file and `Submission/Obl/Weinstein__finiteBorelCriticalCrossings/`
belong to this obligation.
-/

open Submission.Obl.Weinstein__finiteBorelCriticalCrossings

theorem Submission.Weinstein.finiteBorelCriticalCrossings : ∀ (Q : Type*) [Fintype Q] (e i : ℤ), (e = 1 ∨ e = -1) → ∀ H₀ C τ : ℝ, 0 ≤ H₀ → 1 ≤ C → 0 < τ → τ ≤ 1 → ∃ L V : ℝ, 0 < L ∧ 0 < V ∧ ∀ P : Submission.Lib.FiniteMorseApproximation.Family Q, P.Isolated L C → P.IndexTests L V H₀ e i → P.Selected L H₀ C (Submission.Lib.FiniteMorseApproximation.grading e i) τ := by
  intro Q _ e i he H C τ hH hC hτ _
  let A := (Fintype.card Q : ℝ) * (2*(H+C+1))
  obtain ⟨J,hJ⟩ := exists_nat_gt (max 0 (2*A/τ))
  have hL : 0 < (J:ℝ) := (le_max_left _ _).trans_lt hJ
  have hJn : 0 < J := by exact_mod_cast hL
  have budget : A/J + A/J < τ := by
    have h := (div_lt_iff₀ hτ).mp ((le_max_right _ _).trans_lt hJ)
    rw [← add_div,div_lt_iff₀ hL]
    linarith
  let V := CappedSystem.reserve (H+1) C J
  have hv : H+C+2 ≤ V := by
    dsimp [V,CappedSystem.reserve,CappedSystem.ceiling]
    nlinarith [mul_nonneg hL.le (zero_le_one.trans hC)]
  refine ⟨J,V,hL,by linarith,?_⟩
  intro P iso test
  obtain ⟨D⟩ := FamilyIndex.has_collars P iso
  obtain ⟨N,k,deg⟩ := SignedDegrees.choose P he test
  apply selected_of_localization P iso D (J := J) (N := N) (k := k+1) hL hJn hH hC budget test
  exact ⟨reference_of_layers P iso D deg test hH (by linarith : H+1 < V),
    sample_of_layers P iso D deg test hv⟩
