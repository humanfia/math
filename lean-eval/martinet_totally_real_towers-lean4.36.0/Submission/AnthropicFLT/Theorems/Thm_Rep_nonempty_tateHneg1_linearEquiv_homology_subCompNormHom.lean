import Mathlib
import Submission.AnthropicFLT.Definitions.Def_GroupCohomology_TateCohomology
import Submission.AnthropicFLT.P2M.Util
import Submission.AnthropicFLT.P2M.Sol.S_Rep_nonempty_tateHneg1_linearEquiv_homology_subCompNormHom

set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 400000
set_option backward.isDefEq.respectTransparency.types false

set_option autoImplicit false
universe u
open CategoryTheory Rep
theorem Rep.nonempty_tateHneg1_linearEquiv_homology_subCompNormHom
    {k G : Type u} [CommRing k] [CommGroup G] [Fintype G] (A : Rep k G) (g : G) (hg : ∀ x, x ∈ Subgroup.zpowers g) :
    Nonempty (A.tateHneg1 ≃ₗ[k] (FiniteCyclicGroup.subCompNormHom A g).homology) := by p2m_exact_reverting @_root_.P2MW.S_Rep_nonempty_tateHneg1_linearEquiv_homology_subCompNormHom.solution
