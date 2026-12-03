import Mathlib
import Submission
import ChallengeDeps

/-- **Erdős Problem #197 (Disproof: no partition of ℕ avoids monotone 3-APs under both enumerations).**
Can `ℕ` be partitioned into two sets, each of which can be enumerated (permuted) so that it contains
no monotone three-term arithmetic progression in the order of enumeration? The answer is no. -/
theorem erdos_197 :
    ¬ ∃ left right : Set ℕ, IsCompl left right ∧
      (∃ enumerateLeft : ℕ ≃ left, ¬ HasMonotoneAP (Subtype.val ∘ enumerateLeft) 3) ∧
      (∃ enumerateRight : ℕ ≃ right, ¬ HasMonotoneAP (Subtype.val ∘ enumerateRight) 3) := by
  exact Submission.erdos_197
