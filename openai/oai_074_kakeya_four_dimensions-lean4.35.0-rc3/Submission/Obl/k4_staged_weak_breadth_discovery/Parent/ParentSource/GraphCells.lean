-- Ported by x1082 from this LOT tree, obligation o294 (k4_physical_row_packet_source), branch x1082 and the branches merged into it; namespace Submission.Obl.k4_physical_row_packet_source renamed to Submission.Obl.k4_staged_weak_breadth_discovery. Earlier provenance lines are kept below.
-- Ported from this LOT tree (oai_074): obligation o287 k4_physical_parent_potential_source,
-- file Submission/Obl/k4_physical_parent_potential_source/ParentSource/GraphCells.lean on the union of branches x1035 7054b970, x1065 bf5af759, x1066 90ebad49, x1037 47d17da5
-- (x1082, 2026-10-22); namespace Submission.Obl.k4_physical_parent_potential_source renamed to Submission.Obl.k4_staged_weak_breadth_discovery.Parent. Per-file credits below are the original authors'.
/- Adapted from this LOT tree, o265, session x0943, commit 2677a0404c1ed53d6c31d9fee7cfe07a1745d292,
Submission/Obl/k4_staged_weak_breadth_discovery/GraphCells.lean.
All earlier source attributions below are retained. -/
-- Adapted from this LOT tree, o204, branch x0749, commit 111b78d1fe6b;
-- source Submission/Obl/k4_uniform_sampled_isotropic_branches/GraphCells.lean.
-- Existing source attributions are preserved below.

import Submission.Lib.K4MovingMeshBoxes.Geometry
import Submission.Lib.K4OriginalGeometricReference.GraphCells

-- Keep the native-source API through aliases to the accepted library.
namespace Submission.Obl.k4_staged_weak_breadth_discovery.Parent.ParentSource.PhysicalGraphCells

export Submission.Lib.K4OriginalGeometricReference.PhysicalGraphCells (
  baseCode pointCode graph_cells_over_base_cover
  graph_cells_of_rectangular_fiber_oscillation graph_cells_of_fiber_oscillation
  graph_cells_volume graph_cells_rectangular_volume graph_cells_moving_volume)

end Submission.Obl.k4_staged_weak_breadth_discovery.Parent.ParentSource.PhysicalGraphCells
