import Mathlib
import Submission.AnthropicFLT.P2M.Util
import Submission.AnthropicFLT.P2M.Sol.S_NumberField_natCard_sUnit_quotient_range_powMonoidHom

set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 400000
set_option backward.isDefEq.respectTransparency.types false

set_option autoImplicit false
theorem NumberField.natCard_sUnit_quotient_range_powMonoidHom (K : Type*) [Field K] [NumberField K]
    (S : Set (IsDedekindDomain.HeightOneSpectrum (NumberField.RingOfIntegers K))) [Finite S]
    {n : ℕ} (hμ : (primitiveRoots n K).Nonempty) :
    Nat.card (↥(S.unit K) ⧸ (powMonoidHom n : ↥(S.unit K) →* ↥(S.unit K)).range)
      = n ^ (Nat.card S + NumberField.Units.rank K + 1) := by p2m_exact_reverting @_root_.P2MW.S_NumberField_natCard_sUnit_quotient_range_powMonoidHom.solution
