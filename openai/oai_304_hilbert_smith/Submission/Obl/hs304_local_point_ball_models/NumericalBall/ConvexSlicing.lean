-- Adapted from this LOT tree, obligation o202, session x0838, commit 30efcdd305b0, Submission/Obl/hs304_closed_ball_costalk_vanishing/ConvexSlicing.lean.
import Submission.Obl.hs304_local_point_ball_models.NumericalBall.Framework
import Submission.Obl.hs304_closed_ball_constant_positive_acyclic.SliceAcyclic

/-!
# Compact-convex acyclicity from accepted o229

The section framework's unit section supplies the zero-cocycle hypothesis of
accepted o229. We import its compact-convex slicing calculation and adapt its
interface to `NearAcyclic`.
-/

set_option autoImplicit false

namespace Submission.Obl.hs304_local_point_ball_models.NumericalBall

open CategoryTheory TopologicalSpace Opposite Topology
open Submission.Obl.hs304_compact_source_bounded

noncomputable section

variable {K : TopCat.{0}} {I : CochainComplex (TopCat.Sheaf (ModuleCat.{0} ℝ) K) ℤ}

/-- Acyclicity near a compact convex set, using the accepted slicing theorem. -/
theorem nearAcyclic_of_convex (hR : FlasqueResolution I) {e : (I.X 0).obj.obj (op ⊤)}
    (he : UnitSection I e) {N : ℕ} (φ : K → (Fin N → ℝ)) (hφ : IsEmbedding φ)
    {Z : Set K} (hZ : IsCompact Z) (hconv : Convex ℝ (φ '' Z)) (p q : ℤ) (hpq : p + 1 = q)
    (hq : 1 ≤ q) : NearAcyclic I Z p q := by
  have h0 : Submission.Obl.hs304_closed_ball_constant_positive_acyclic.ZeroCocyclesNearConnected I := by
    intro W c hc T _ hT hTW
    obtain ⟨W', h, hTW', r, hr⟩ := nearConstant_of_isPreconnected he hT W hTW c hc
    refine ⟨W', h, r • e, isCocycle_smul r he.cocycle, hTW', ?_⟩
    rw [res_smul, hr]
  exact Submission.Obl.hs304_closed_ball_constant_positive_acyclic.coboundary_near_compact_convex
    φ hφ hR.flasque hR.exact h0 Z hZ hconv p q hpq hq

end

end Submission.Obl.hs304_local_point_ball_models.NumericalBall
