-- Adapted from this LOT tree, o156/dad7e10, Submission/Obl/Piccirillo__plDiskSpanningTetrahedronMeridian/MarkedTower/TerminalModel/PlanarDisk/TraceContinuity.lean.
-- Adapted from o150/x0392 at 715ed45, TerminalModel/PlanarDisk/TraceContinuity.lean.
-- Adapted from this LOT tree, o022/x0272 f0d0cb5, Submission/Obl/Piccirillo__finitePLHomeomorphOfCompactPolygonPair/PlanarDisk/TraceContinuity.lean.
-- Adapted from same-tree o014, x0025/x0405 at 04837b3, Submission/Obl/Piccirillo__vertexMovesOfTopEquivalence/PlanarDisk/TraceContinuity.lean.
import Mathlib

noncomputable section


section
open Set
namespace Submission.Obl.Piccirillo__rankOneOfSliceBraid.Meridian.MarkedTower.TerminalModel.DiskModel.DiskAffine
variable {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_tetrahedron_pl_boundary_image.continuousOn_finite_affine_cover, obligation o407, Submission/Obl/hs_tetrahedron_pl_boundary_image/Topology.lean:24-37, lib 73afa41051ce.
--   where it stands there: open Set | namespace Submission.Obl.hs_tetrahedron_pl_boundary_image | variable {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y] | variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
/-- Pasting finitely many affine formulas on closed simplices gives continuity. -/
theorem continuousOn_finite_affine_cover [FiniteDimensional ℝ E]
    {ι : Type*} [Finite ι] (S : Finset (ι → E)) (f : E → F)
    (h : ∀ s ∈ S, ∃ A : E →ᵃ[ℝ] F,
      ∀ x ∈ convexHull ℝ (range s), f x = A x) :
    ContinuousOn f (⋃ s ∈ S, convexHull ℝ (range s)) := by
  rw [show (⋃ s ∈ S, convexHull ℝ (range s)) =
      ⋃ s : S, convexHull ℝ (range s.val) by ext; simp]
  apply (locallyFinite_of_finite _).continuousOn_iUnion
  · intro s
    exact (finite_range s.val).isCompact_convexHull ℝ |>.isClosed
  · intro s
    obtain ⟨A, hA⟩ := h s.val s.property
    exact A.continuous_of_finiteDimensional.continuousOn.congr hA

end Submission.Obl.Piccirillo__rankOneOfSliceBraid.Meridian.MarkedTower.TerminalModel.DiskModel.DiskAffine
end

end
