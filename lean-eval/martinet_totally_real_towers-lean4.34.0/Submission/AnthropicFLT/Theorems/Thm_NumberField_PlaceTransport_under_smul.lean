import Mathlib
import Submission.AnthropicFLT.Definitions.Def_NumberField_PlaceTransport
import Submission.AnthropicFLT.P2M.Util
import Submission.AnthropicFLT.P2M.Sol.S_NumberField_PlaceTransport_under_smul

set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 400000
set_option backward.isDefEq.respectTransparency.types false

set_option autoImplicit false
open scoped NumberField.PlaceTransport
theorem NumberField.PlaceTransport.under_smul (E K : Type*) [Field E] [Field K] [Algebra E K]
    (σ : K ≃ₐ[E] K) (w : IsDedekindDomain.HeightOneSpectrum (NumberField.RingOfIntegers K)) :
    (σ • w).under (NumberField.RingOfIntegers E) = w.under (NumberField.RingOfIntegers E) := by p2m_exact_reverting @_root_.P2MW.S_NumberField_PlaceTransport_under_smul.solution
