import Mathlib
import Submission.AnthropicFLT.Definitions.Def_GroupCohomology_TateCohomology
import Submission.AnthropicFLT.P2M.Util
import Submission.AnthropicFLT.P2M.Sol.S_Rep_card_smul_eq_zero_of_tateH0

set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 400000
set_option backward.isDefEq.respectTransparency.types false

set_option autoImplicit false
universe u
open CategoryTheory Rep
theorem Rep.card_smul_eq_zero_of_tateH0 {k G : Type*} [CommRing k] [Group G] [Fintype G] (A : Rep k G)
    (x : A.tateH0) : (Fintype.card G : k) • x = 0 := by p2m_exact_reverting @_root_.P2MW.S_Rep_card_smul_eq_zero_of_tateH0.solution
