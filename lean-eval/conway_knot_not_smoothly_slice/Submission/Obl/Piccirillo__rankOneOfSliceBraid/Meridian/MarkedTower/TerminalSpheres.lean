-- Adapted from this LOT tree, o156/dad7e10, Submission/Obl/Piccirillo__plDiskSpanningTetrahedronMeridian/MarkedTower/TerminalSpheres.lean.
-- Adapted from o150/x0392 at 715ed45, TerminalSpheres.lean.
import Submission.Obl.Piccirillo__rankOneOfSliceBraid.Meridian.MarkedTower.TerminalBoundaryCharts
import Submission.Obl.Piccirillo__rankOneOfSliceBraid.DiskStraightening.TriangulatedSurfaceSpheres
import Submission.Obl.Piccirillo__rankOneOfSliceBraid.Meridian.MarkedTower.PhysicalTerminalDisk
import Submission.Obl.Piccirillo__productTubeOfEdgeCircle.OpenChart
import Submission.Obl.Piccirillo__parametrizePlanarMultisection.Orientation

open Set Function Topology LeanEval.KnotTheory
open LeanEval.Topology.ClassificationOfSurfaces.Moise (Plane)
open Submission.Lib.LiftedPolyhedra Submission.Lib.LiftedPolyhedra.MarkedWeights

namespace Submission.Obl.Piccirillo__rankOneOfSliceBraid.Meridian.MarkedTower

/-- The connected components of the actual terminal frontier are spheres. -/
theorem terminal_frontier_spheres {Y : Type} [TopologicalSpace Y] [T2Space Y] {q : Y → R3}
    (hq : IsLocalHomeomorph q) {S V : Set Y} (conn : IsPathConnected S)
    (N : CollaredNeighborhood S V) (flat : HasHalfSpaceCharts N.carrier)
    (sheets : HasSheetPresentation q (frontier N.carrier)) (split : DoubleCoverSections N.carrier)
    (x : frontier N.carrier) : Nonempty (connectedComponent x ≃ₜ RimSphere) := by
  classical
  let _ := collared_carrier_path_connected N conn
  let _ : ChartedSpace Plane (frontier N.carrier) := (frontier_plane_charts flat).some
  let _ : Submission.Obl.Piccirillo__rankOneOfSliceBraid.DiskStraightening.TriangulatedSurfaceSpheres.PlaneFacts := {
    openDisk := fun ho f cf fi => Piccirillo__collarTriangulatedRegion.open_range_disk ho f cf fi
    punctured := fun z {r} hr => Piccirillo__parametrizePlanarMultisection.preconnected_punctured_ball
      (Module.one_lt_rank_of_one_lt_finrank (by simp)) z hr }
  obtain ⟨n,P,cov⟩ := sheets
  exact Submission.Obl.Piccirillo__rankOneOfSliceBraid.DiskStraightening.TriangulatedSurfaceSpheres.sphere_of_sheet_component hq P cov (interior_frontier N.compact.isClosed) x
    (Submission.Obl.Piccirillo__rankOneOfSliceBraid.DiskStraightening.BoundaryCoverSections.sections_of_half_space_boundary hq N.compact
      (fun _ _ => Piccirillo__productTubeOfEdgeCircle.TubeModel.open_image) flat split x)

end Submission.Obl.Piccirillo__rankOneOfSliceBraid.Meridian.MarkedTower
