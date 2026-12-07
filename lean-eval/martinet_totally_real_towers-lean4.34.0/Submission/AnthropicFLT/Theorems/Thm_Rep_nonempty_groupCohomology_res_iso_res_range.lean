import Mathlib
import Submission.AnthropicFLT.P2M.Util
import Submission.AnthropicFLT.P2M.Sol.S_Rep_nonempty_groupCohomology_res_iso_res_range

set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 400000
set_option backward.isDefEq.respectTransparency.types false

set_option autoImplicit false
universe u
open CategoryTheory Rep
theorem Rep.nonempty_groupCohomology_res_iso_res_range {k G P : Type u} [CommRing k] [Group G] [Group P]
    (f : P →* G) (hf : Function.Injective f) (A : Rep.{u} k G) (n : ℕ) :
    Nonempty (groupCohomology (Rep.res f A) n ≅ groupCohomology (Rep.res f.range.subtype A) n) := by p2m_exact_reverting @_root_.P2MW.S_Rep_nonempty_groupCohomology_res_iso_res_range.solution
