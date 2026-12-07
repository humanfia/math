import Mathlib
import Submission.AnthropicFLT.P2M.Util
import Submission.AnthropicFLT.P2M.Sol.S_NumberField_InfinitePlace_natCard_units_completion_quotient_range_powMonoidHom_of_isComplex
import Submission.Compat.Completion

set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 400000
set_option backward.isDefEq.respectTransparency.types false

set_option autoImplicit false
theorem NumberField.InfinitePlace.natCard_units_completion_quotient_range_powMonoidHom_of_isComplex {K : Type*} [Field K]
    (w : NumberField.InfinitePlace K) (hw : w.IsComplex) {n : ℕ} (hn : 0 < n) :
    Nat.card ((w.UCompletion)ˣ ⧸ (powMonoidHom n : (w.UCompletion)ˣ →* (w.UCompletion)ˣ).range) = 1 := by p2m_exact_reverting @_root_.P2MW.S_NumberField_InfinitePlace_natCard_units_completion_quotient_range_powMonoidHom_of_isComplex.solution
