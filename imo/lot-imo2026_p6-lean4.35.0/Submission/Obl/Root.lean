import ChallengeDeps
import Submission.Helpers
import Submission.Obl.increment_bound
import Submission.Obl.large_prime_descent
import Submission.Obl.small_primes_suffice
import Submission.Obl.periodic_implies_main
set_option backward.isDefEq.respectTransparency false

namespace Submission

/-- For any sequence satisfying Definition 1, there exist positive integers `T` and `L` such that
`a (n + T) = a n + L` for every `n`. Equivalently, the sequence of consecutive differences is
purely periodic. -/
theorem main_theorem (a : ℕ → ℕ) (ha : IsValidSeq a) :
    ∃ T L : ℕ, 0 < T ∧ 0 < L ∧ ∀ n, a (n + T) = a n + L :=
  Submission.periodic_implies_main a ha
    (Submission.small_primes_suffice a ha
      (Submission.large_prime_descent a ha (Submission.increment_bound a ha)))

end Submission
