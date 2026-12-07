import ChallengeDeps
import Submission


namespace IMO2026P6

theorem result (a : ℕ → ℕ) (ha : IsValidSeq a) :
    ∃ T L : ℕ, 0 < T ∧ 0 < L ∧ ∀ n, a (n + T) = a n + L := by
  exact Submission.IMO2026P6.result a ha

end IMO2026P6
