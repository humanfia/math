import Mathlib
import Submission.AnthropicFLT.Definitions.Def_NumberField_PlaceTransport
import Submission.AnthropicFLT.Definitions.Def_NumberField_PlaceDecompositionAction
import Submission.AnthropicFLT.P2M.Util
import Submission.AnthropicFLT.P2M.Sol.S_NumberField_PlaceTransport_transport_eq_actRingEquiv

set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 400000
set_option backward.isDefEq.respectTransparency.types false

set_option autoImplicit false
open scoped NumberField.PlaceTransport
theorem NumberField.PlaceTransport.transport_eq_actRingEquiv (E K : Type*) [Field E] [Field K] [NumberField K] [Algebra E K]
    (w : IsDedekindDomain.HeightOneSpectrum (NumberField.RingOfIntegers K)) (σ : NumberField.PlaceDecomp.decomp E K w)
    (h : (σ : K ≃ₐ[E] K) • w = w) :
    NumberField.PlaceTransport.transport (σ : K ≃ₐ[E] K) h = NumberField.PlaceDecomp.actRingEquiv σ := by p2m_exact_reverting @_root_.P2MW.S_NumberField_PlaceTransport_transport_eq_actRingEquiv.solution
