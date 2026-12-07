import Mathlib
import Submission.AnthropicFLT.Definitions.Def_LocalRing_PrincipalUnits
import Submission.AnthropicFLT.P2M.Util
import Submission.AnthropicFLT.P2M.Sol.S_IsLocalRing_exists_mem_principalUnits_coe_sub_one_eq

set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 400000
set_option backward.isDefEq.respectTransparency.types false

set_option autoImplicit false
open IsLocalRing
theorem IsLocalRing.exists_mem_principalUnits_coe_sub_one_eq {R : Type*} [CommRing R] [IsLocalRing R]
    {k : ℕ} (hk : 1 ≤ k) {x : R} (hx : x ∈ maximalIdeal R ^ k) :
    ∃ u ∈ principalUnits R k, (u : R) - 1 = x := by p2m_exact_reverting @_root_.P2MW.S_IsLocalRing_exists_mem_principalUnits_coe_sub_one_eq.solution
