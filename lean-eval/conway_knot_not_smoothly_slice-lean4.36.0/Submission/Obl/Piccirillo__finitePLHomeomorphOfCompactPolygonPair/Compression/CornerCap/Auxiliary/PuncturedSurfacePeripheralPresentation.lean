-- Adapted from this LOT tree, o014 (x0096, x0043), f1bea47, Submission/Obl/Piccirillo__vertexMovesOfTopEquivalence/CornerCap/Auxiliary/PuncturedSurfacePeripheralPresentation.lean.
import Mathlib

noncomputable section

namespace Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.Compression.CornerCap.PuncturedSurfacePeripheralPresentation
section

open Set Topology
variable (X : Type*) [TopologicalSpace X]

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_punctured_surface_peripheral_presentation.componentSet, obligation o042, Submission/Obl/hs_punctured_surface_peripheral_presentation/Components.lean:13-14, lib 73afa41051ce.
--   where it stands there: namespace Submission.Obl.hs_punctured_surface_peripheral_presentation | open Set Topology | section | variable (X : Type*) [TopologicalSpace X]
/-- A component, indexed independently of a choice of basepoint. -/
def componentSet (c : ConnectedComponents X) : Set X := ConnectedComponents.mk ⁻¹' {c}

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_punctured_surface_peripheral_presentation.componentSet_connected, obligation o042, Submission/Obl/hs_punctured_surface_peripheral_presentation/Components.lean:16-19, lib 73afa41051ce.
--   where it stands there: namespace Submission.Obl.hs_punctured_surface_peripheral_presentation | open Set Topology | section | variable (X : Type*) [TopologicalSpace X]
theorem componentSet_connected (c : ConnectedComponents X) : IsConnected (componentSet X c) := by
  obtain ⟨x, rfl⟩ := ConnectedComponents.surjective_coe c
  simpa only [componentSet, connectedComponents_preimage_singleton] using
    (isConnected_connectedComponent (x := x))

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_punctured_surface_peripheral_presentation.componentSet_closed, obligation o042, Submission/Obl/hs_punctured_surface_peripheral_presentation/Components.lean:21-24, lib 73afa41051ce.
--   where it stands there: namespace Submission.Obl.hs_punctured_surface_peripheral_presentation | open Set Topology | section | variable (X : Type*) [TopologicalSpace X]
theorem componentSet_closed (c : ConnectedComponents X) : IsClosed (componentSet X c) := by
  obtain ⟨x, rfl⟩ := ConnectedComponents.surjective_coe c
  simpa only [componentSet, connectedComponents_preimage_singleton] using
    (isClosed_connectedComponent (x := x))

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_punctured_surface_peripheral_presentation.componentSet_open, obligation o042, Submission/Obl/hs_punctured_surface_peripheral_presentation/Components.lean:26-28, lib 73afa41051ce.
--   where it stands there: namespace Submission.Obl.hs_punctured_surface_peripheral_presentation | open Set Topology | section | variable (X : Type*) [TopologicalSpace X]
theorem componentSet_open [LocallyConnectedSpace X] (c : ConnectedComponents X) :
    IsOpen (componentSet X c) :=
  (isOpen_discrete {c}).preimage ConnectedComponents.continuous_coe

end
end Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.Compression.CornerCap.PuncturedSurfacePeripheralPresentation

namespace Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.Compression.CornerCap.PuncturedSurfacePeripheralPresentation
section

open Set

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_punctured_surface_peripheral_presentation.diskBoundaryInclusion, obligation o042, Submission/Obl/hs_punctured_surface_peripheral_presentation/PolygonCollar.lean:27-29, lib 73afa41051ce.
--   where it stands there: namespace Submission.Obl.hs_punctured_surface_peripheral_presentation | open Set | section
def diskBoundaryInclusion : C(Circle, Metric.closedBall (0 : ℂ) 1) where
  toFun z := ⟨z, by simp only [Metric.mem_closedBall, dist_zero_right, Circle.norm_coe, le_refl]⟩
  continuous_toFun := by fun_prop

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_punctured_surface_peripheral_presentation.diskBoundarySet, obligation o042, Submission/Obl/hs_punctured_surface_peripheral_presentation/PolygonSkeletonCollar.lean:20-20, lib 73afa41051ce.
--   where it stands there: namespace Submission.Obl.hs_punctured_surface_peripheral_presentation | open Set | section
def diskBoundarySet : Set (Metric.closedBall (0 : ℂ) 1) := {z | ‖(z : ℂ)‖ = 1}

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_punctured_surface_peripheral_presentation.isCompact_diskBoundarySet, obligation o042, Submission/Obl/hs_punctured_surface_peripheral_presentation/PolygonSkeletonCollar.lean:30-31, lib 73afa41051ce.
--   where it stands there: namespace Submission.Obl.hs_punctured_surface_peripheral_presentation | open Set | section
theorem isCompact_diskBoundarySet : IsCompact diskBoundarySet :=
  (isClosed_eq (continuous_norm.comp continuous_subtype_val) continuous_const).isCompact

end
end Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.Compression.CornerCap.PuncturedSurfacePeripheralPresentation
