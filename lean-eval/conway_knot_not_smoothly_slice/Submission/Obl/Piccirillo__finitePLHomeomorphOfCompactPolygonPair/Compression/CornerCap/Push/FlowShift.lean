-- Adapted from this LOT tree, o014 (x0096, x0043), f1bea47, Submission/Obl/Piccirillo__vertexMovesOfTopEquivalence/CornerCap/Push/FlowShift.lean.
import Mathlib

noncomputable section

namespace Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.Compression.CornerCap.Push
section

open Set

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_corner_boundary_disk_relative_neat_pushin.invariantFlowShift, obligation o363, Submission/Obl/hs_corner_boundary_disk_relative_neat_pushin/FlowShift.lean:11-20, lib 73afa41051ce.
--   where it stands there: section | namespace Submission.Obl.hs_corner_boundary_disk_relative_neat_pushin | open Set
/-- Shifting each orbit by a continuous time which is constant on that orbit
is a homeomorphism. -/
def invariantFlowShift {X : Type*} [TopologicalSpace X] (F : Flow ℝ X)
    (τ : X → ℝ) (hτ : Continuous τ) (hinv : ∀ t x, τ (F t x) = τ x) : X ≃ₜ X where
  toFun x := F (τ x) x
  invFun x := F (-τ x) x
  left_inv x := by simp only [hinv, ← F.map_add, neg_add_cancel, F.map_zero_apply]
  right_inv x := by simp only [hinv, ← F.map_add, add_neg_cancel, F.map_zero_apply]
  continuous_toFun := F.continuous hτ continuous_id
  continuous_invFun := F.continuous hτ.neg continuous_id

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_corner_boundary_disk_relative_neat_pushin.invariantFlowShift_fixed, obligation o363, Submission/Obl/hs_corner_boundary_disk_relative_neat_pushin/FlowShift.lean:30-36, lib 73afa41051ce.
--   where it stands there: section | namespace Submission.Obl.hs_corner_boundary_disk_relative_neat_pushin | open Set
/-- Points assigned time zero stay fixed. -/
theorem invariantFlowShift_fixed
    {X : Type*} [TopologicalSpace X] (F : Flow ℝ X)
    (τ : X → ℝ) (hτ : Continuous τ) (hinv : ∀ t x, τ (F t x) = τ x)
    {x : X} (hx : τ x = 0) : invariantFlowShift F τ hτ hinv x = x := by
  change F (τ x) x = x
  rw [hx, F.map_zero_apply]

end
end Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.Compression.CornerCap.Push
