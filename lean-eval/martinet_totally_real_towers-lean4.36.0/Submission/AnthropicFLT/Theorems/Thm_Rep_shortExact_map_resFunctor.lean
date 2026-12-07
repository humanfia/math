import Mathlib
import Submission.AnthropicFLT.P2M.Util
import Submission.AnthropicFLT.P2M.Sol.S_Rep_shortExact_map_resFunctor

set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 400000
set_option backward.isDefEq.respectTransparency.types false

set_option autoImplicit false
universe u
open CategoryTheory Rep
theorem Rep.shortExact_map_resFunctor {k G H : Type u} [CommRing k] [Group G] [Group H] (f : H →* G)
    {X : ShortComplex (Rep.{u} k G)} (hX : X.ShortExact) :
    (X.map (Rep.resFunctor f)).ShortExact := by p2m_exact_reverting @_root_.P2MW.S_Rep_shortExact_map_resFunctor.solution
