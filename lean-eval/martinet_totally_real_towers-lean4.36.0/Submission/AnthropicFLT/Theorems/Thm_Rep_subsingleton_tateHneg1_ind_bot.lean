import Mathlib
import Submission.AnthropicFLT.Definitions.Def_GroupCohomology_TateCohomology
import Submission.AnthropicFLT.P2M.Util
import Submission.AnthropicFLT.P2M.Sol.S_Rep_subsingleton_tateHneg1_ind_bot

set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 400000
set_option backward.isDefEq.respectTransparency.types false

set_option autoImplicit false
universe u
open CategoryTheory Rep
theorem Rep.subsingleton_tateHneg1_ind_bot {k G : Type*} [CommRing k] [Group G] [Fintype G]
    (A : Rep k (⊥ : Subgroup G)) : Subsingleton (Rep.ind (⊥ : Subgroup G).subtype A).tateHneg1 := by p2m_exact_reverting @_root_.P2MW.S_Rep_subsingleton_tateHneg1_ind_bot.solution
