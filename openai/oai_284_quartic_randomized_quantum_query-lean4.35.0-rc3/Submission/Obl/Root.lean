import Submission.Obl.Root.Proof
import Submission.Obl.Quartic__forrelation_hard
import Submission.Obl.Quartic__forrelation_easy
import Submission.Obl.Quartic__tournament
import Submission.Obl.Quartic__quantum_totalization
import Submission.Obl.Quartic__capped_product
import Submission.Obl.Quartic__randomized_totalization

open QueryComplexity

namespace Submission

theorem theorem_1_1_lower :
    ∀ α : ℝ, α < 4 → ∀ C : ℝ,
      ∃ (n : ℕ) (f : BoolFun n), 1 ≤ n ∧ C * (1 + (Q f : ℝ)) ^ α < (R f : ℝ) := by
  exact Obl.Root.prove_from_components
    Quartic.forrelation_hard Quartic.forrelation_easy Quartic.tournament
    Quartic.quantum_totalization Quartic.capped_product Quartic.randomized_totalization

end Submission
