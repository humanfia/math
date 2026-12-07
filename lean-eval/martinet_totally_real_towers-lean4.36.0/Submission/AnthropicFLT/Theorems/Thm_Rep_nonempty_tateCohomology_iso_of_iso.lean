import Mathlib
import Submission.AnthropicFLT.Definitions.Def_GroupCohomology_TateCohomology
import Submission.AnthropicFLT.P2M.Util
import Submission.AnthropicFLT.P2M.Sol.S_Rep_nonempty_tateCohomology_iso_of_iso

set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 400000
set_option backward.isDefEq.respectTransparency.types false

set_option autoImplicit false
universe u
open CategoryTheory Rep
theorem Rep.nonempty_tateCohomology_iso_of_iso {k G : Type u} [CommRing k] [Group G] [Fintype G]
    {A B : Rep.{u} k G} (e : A ≅ B) (q : ℤ) : Nonempty (A.tateCohomology q ≅ B.tateCohomology q) := by p2m_exact_reverting @_root_.P2MW.S_Rep_nonempty_tateCohomology_iso_of_iso.solution
