import Submission.Obl.Quartic__execute_samplers.Assembly
import Submission.Obl.Quartic__quantum_list_verification.Basic

set_option autoImplicit false

namespace Submission.Obl.Quartic__execute_samplers

open QueryComplexity

lemma normalized : Normalized := by
  intro n w c A x
  exact Submission.Obl.Quartic__quantum_list_verification.finalState_normSq A x

lemma oracle_apply_vec {n w : ℕ} (x : Fin n → Bool) (v : QBasis n w → ℂ)
    (s : QBasis n w) :
    Matrix.mulVec (oracle x) v s = v (s.1, xor s.2.1 (x s.1), s.2.2) :=
  Submission.Obl.Quartic__quantum_list_verification.oracle_mulVec x v s

end Submission.Obl.Quartic__execute_samplers
