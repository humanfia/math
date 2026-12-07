import ChallengeDeps
import Submission.Helpers

namespace Submission

theorem putnam_2025_a4 :
  IsLeast {k : ℕ | ∃ A : Fin 2025 → Matrix (Fin k) (Fin k) ℝ,
    ∀ i j : Fin 2025, i ≤ j →
      (A i * A j = A j * A i ↔ j.val - i.val ∈ ({0, 1, 2024} : Set ℕ))}
  ((3) : ℕ ) := by
  refine ⟨Submission.Helpers.three_mem, fun k hk => Submission.Helpers.three_le_of_good k hk⟩

end Submission
