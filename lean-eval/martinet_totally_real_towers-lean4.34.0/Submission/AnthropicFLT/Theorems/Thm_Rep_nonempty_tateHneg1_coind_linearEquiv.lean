import Mathlib
import Submission.AnthropicFLT.Definitions.Def_GroupCohomology_TateCohomology
import Submission.AnthropicFLT.P2M.Util
import Submission.AnthropicFLT.P2M.Sol.S_Rep_nonempty_tateHneg1_coind_linearEquiv

set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 400000
set_option backward.isDefEq.respectTransparency.types false

set_option autoImplicit false
open CategoryTheory Rep
theorem Rep.nonempty_tateHneg1_coind_linearEquiv {k G : Type*} [CommRing k] [Group G] [Fintype G]
    (S : Subgroup G) [Fintype S] (B : Rep k S) :
    Nonempty ((Rep.coind S.subtype B).tateHneg1 ≃ₗ[k] B.tateHneg1) := by p2m_exact_reverting @_root_.P2MW.S_Rep_nonempty_tateHneg1_coind_linearEquiv.solution
