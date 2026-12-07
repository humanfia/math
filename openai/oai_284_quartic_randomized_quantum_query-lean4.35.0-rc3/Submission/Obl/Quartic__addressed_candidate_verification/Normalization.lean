import Submission.Obl.Quartic__addressed_candidate_verification.Assembly
import Submission.Obl.Quartic__quantum_list_verification.Basic

set_option autoImplicit false

namespace Submission.Obl.Quartic__addressed_candidate_verification

/-- Exact normalization on every input, supplied by the accepted standard-bit library. -/
theorem normalized_algorithms : NormalizedAlgorithms := by
  intro n w q A x
  exact Submission.Obl.Quartic__quantum_list_verification.finalState_normSq A x

end Submission.Obl.Quartic__addressed_candidate_verification
