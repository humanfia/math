import ChallengeDeps
import Submission

set_option backward.isDefEq.respectTransparency false

theorem main_theorem (f : PositiveReal → PositiveReal) :
    IsAdmissible f ↔
      ∃ c : ℝ, 0 ≤ c ∧ ∀ x : PositiveReal, (f x : ℝ) = (x : ℝ) + c := by
  exact Submission.main_theorem f
