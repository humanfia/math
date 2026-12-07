import Mathlib
import Submission.AnthropicFLT.Definitions.Def_NumberField_InfinitePlaceTransport
import Submission.AnthropicFLT.P2M.Util
import Submission.AnthropicFLT.P2M.Sol.S_NumberField_InfinitePlaceTransport_transport_one
import Submission.Compat.Completion

set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 400000
set_option backward.isDefEq.respectTransparency.types false

set_option autoImplicit false
theorem NumberField.InfinitePlaceTransport.transport_one (E K : Type*) [Field E] [Field K] [Algebra E K]
    (w : NumberField.InfinitePlace K) (h : (1 : K ≃ₐ[E] K) • w = w) :
    NumberField.InfinitePlaceTransport.transport (1 : K ≃ₐ[E] K) h = RingEquiv.refl w.UCompletion := by p2m_exact_reverting @_root_.P2MW.S_NumberField_InfinitePlaceTransport_transport_one.solution
