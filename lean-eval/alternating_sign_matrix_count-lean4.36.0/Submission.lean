import Submission.FinalProof

open LeanEval.Combinatorics.AlternatingSignMatrix

namespace Submission

theorem alternating_sign_matrix_count (n : ℕ) :
    (Nat.card (ASMatrix n) : ℚ) = robbinsProduct n :=
  Helpers.alternating_sign_matrix_count_of_recurrence
    Helpers.interlacingCountRecurrence_proved n

end Submission
