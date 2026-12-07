-- Copied from qinz1yang/differential-geometry@fd2f07fb (Apache-2.0; see NOTICE and
-- LICENSES/differential-geometry/): DifferentialGeometry/Topology/PiecewiseLinear/BallComplement.lean.
-- Changed: module names DifferentialGeometry.* -> Submission.DG.* in imports and `from`; `set_option maxSynthPendingDepth 3` (the library's lakefile option) added.
/-
Copyright (c) 2026 DifferentialGeometry contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: DifferentialGeometry contributors
-/
import Submission.DG.Topology.PiecewiseLinear.BallFrontier
import Submission.DG.Topology.PiecewiseLinear.SubcomplexComplement

set_option maxSynthPendingDepth 3


open Set

namespace DifferentialGeometry.Topology.PiecewiseLinear

theorem IsPolyhedron.sdiff_interior_of_isPLBall {n : ℕ}
    {P D : Set (EuclideanSpace ℝ (Fin (n + 1)))} (hP : IsPolyhedron P)
    (hD : IsPLBall (n + 1) D) : IsPolyhedron (P \ interior D) := by
  have heq : P \ interior D = closure (P \ D) ∪ (P ∩ frontier D) := by
    apply Subset.antisymm
    · intro x hx
      by_cases hxD : x ∈ D
      · exact Or.inr ⟨hx.1, subset_closure hxD, hx.2⟩
      · exact Or.inl (subset_closure ⟨hx.1, hxD⟩)
    · refine union_subset ?_ (fun _ hx => ⟨hx.1, hx.2.2⟩)
      exact closure_minimal (fun _ hx => ⟨hx.1, fun h => hx.2 (interior_subset h)⟩)
        (hP.isClosed.sdiff isOpen_interior)
  rw [heq]
  exact (hP.closure_sdiff hD.isPolyhedron).union (hP.inter hD.isPLSphere_frontier.isPolyhedron)

end DifferentialGeometry.Topology.PiecewiseLinear
