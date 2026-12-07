import Mathlib
import Submission.AnthropicFLT.Definitions.Def_NumberField_InfinitePlaceTransport
import Submission.AnthropicFLT.P2M.Util
import Submission.AnthropicFLT.P2M.Sol.S_NumberField_InfinitePlaceTransport_transport_algebraMap_completion
import Submission.Compat.Completion

set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 400000
set_option backward.isDefEq.respectTransparency.types false

set_option autoImplicit false
open scoped NumberField.LiesOver
theorem NumberField.InfinitePlaceTransport.transport_algebraMap_completion (K L : Type*) [Field K] [Field L] [Algebra K L]
    (σ : L ≃ₐ[K] L) (v : NumberField.InfinitePlace K) {w w' : NumberField.InfinitePlace L}
    [w.1.LiesOver v.1] [w'.1.LiesOver v.1] (h : σ • w = w') (y : v.UCompletion) :
    NumberField.InfinitePlaceTransport.transport σ h (algebraMap v.UCompletion w.UCompletion y)
      = algebraMap v.UCompletion w'.UCompletion y := by p2m_exact_reverting @_root_.P2MW.S_NumberField_InfinitePlaceTransport_transport_algebraMap_completion.solution
