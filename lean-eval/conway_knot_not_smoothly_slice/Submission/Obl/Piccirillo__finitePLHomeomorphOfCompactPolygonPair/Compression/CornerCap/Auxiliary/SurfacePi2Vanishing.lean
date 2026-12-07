-- Adapted from this LOT tree, o014 (x0096, x0043), f1bea47, Submission/Obl/Piccirillo__vertexMovesOfTopEquivalence/CornerCap/Auxiliary/SurfacePi2Vanishing.lean.
import Mathlib

noncomputable section

namespace Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.Compression.CornerCap.SurfacePi2Vanishing
section

open Set Topology
variable {E X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_surface_pi2_vanishing.chartedSpace_of_localHomeomorph, obligation o052, Submission/Obl/hs_surface_pi2_vanishing/ManifoldCover.lean:28-35, lib 73afa41051ce.
--   where it stands there: section | section | namespace Submission.Obl.hs_surface_pi2_vanishing | open Set Topology | variable {E X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
/-- Pull manifold charts back through a local homeomorphism. -/
@[instance_reducible]
def chartedSpace_of_localHomeomorph [TopologicalSpace E] [ChartedSpace E X]
    {p : Y → X} (hp : IsLocalHomeomorph p) : ChartedSpace E Y where
  atlas := Set.range fun y => (hp.localInverseAt y).symm.trans (chartAt E (p y))
  chartAt y := (hp.localInverseAt y).symm.trans (chartAt E (p y))
  mem_chart_source y := by simp
  chart_mem_atlas y := ⟨y, rfl⟩

end
end Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.Compression.CornerCap.SurfacePi2Vanishing
