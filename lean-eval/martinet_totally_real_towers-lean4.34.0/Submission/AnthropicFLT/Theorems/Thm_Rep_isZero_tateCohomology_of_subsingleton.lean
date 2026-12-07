import Mathlib
import Submission.AnthropicFLT.Definitions.Def_GroupCohomology_TateCohomology
import Submission.AnthropicFLT.P2M.Util
import Submission.AnthropicFLT.P2M.Sol.S_Rep_isZero_tateCohomology_of_subsingleton

set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 400000
set_option backward.isDefEq.respectTransparency.types false

set_option autoImplicit false
universe u
open CategoryTheory Rep
theorem Rep.isZero_tateCohomology_of_subsingleton {k G : Type u} [CommRing k] [Group G] [Fintype G] [Subsingleton G]
    (A : Rep.{u} k G) (q : ℤ) : CategoryTheory.Limits.IsZero (A.tateCohomology q) := by p2m_exact_reverting @_root_.P2MW.S_Rep_isZero_tateCohomology_of_subsingleton.solution
