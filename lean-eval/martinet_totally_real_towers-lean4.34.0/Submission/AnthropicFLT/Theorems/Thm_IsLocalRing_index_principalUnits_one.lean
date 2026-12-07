import Mathlib
import Submission.AnthropicFLT.Definitions.Def_LocalRing_PrincipalUnits
import Submission.AnthropicFLT.P2M.Util
import Submission.AnthropicFLT.P2M.Sol.S_IsLocalRing_index_principalUnits_one

set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 400000
set_option backward.isDefEq.respectTransparency.types false

set_option autoImplicit false
open IsLocalRing
theorem IsLocalRing.index_principalUnits_one {R : Type*} [CommRing R] [IsLocalRing R] :
    (principalUnits R 1).index = Nat.card (ResidueField R)ˣ := by p2m_exact_reverting @_root_.P2MW.S_IsLocalRing_index_principalUnits_one.solution
