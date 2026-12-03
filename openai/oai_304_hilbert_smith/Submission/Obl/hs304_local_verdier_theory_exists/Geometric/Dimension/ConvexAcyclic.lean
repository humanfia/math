-- Adapted from this LOT tree, o164, session x0609, commit
-- 69b94def4bc4841bd0b7bc76e344a2890dfa93c6,
-- Submission/Obl/hs304_compact_source_duality/Dimension/ConvexAcyclic.lean.
-- Original source attributions are retained below.
import Submission.Obl.hs304_local_verdier_theory_exists.Geometric.Dimension.ConvexVanishing

/-! Compatibility with session x0898's compact-subspace cohomology API
(o164/x0898, Dimension/ConvexAcyclic.lean and CompactConvex.lean, 723ef03).
The bisection proof is shared with `ConvexVanishing` here. -/

set_option autoImplicit false

namespace Submission.Obl.hs304_local_verdier_theory_exists.Geometric.Dimension

open CategoryTheory CategoryTheory.Limits

noncomputable section

variable {N : ℕ} {R : ℝ}

alias mv_H1_injective := mv_H1_injective_preconnected

theorem convex_cube_vanish (W : Set (Cube N R)) (hW : IsClosed W)
    (hcW : Convex ℝ (Subtype.val '' W : Set (Fin N → ℝ))) (q : ℤ) (hq : 0 < q) :
    IsZero ((H q (Cube N R)).obj (L W)) := cube_convex_vanish W hW hcW q hq

end

end Submission.Obl.hs304_local_verdier_theory_exists.Geometric.Dimension
