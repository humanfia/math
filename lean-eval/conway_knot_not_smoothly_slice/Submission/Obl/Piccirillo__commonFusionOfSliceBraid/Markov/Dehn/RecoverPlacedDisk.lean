import Submission.Obl.Piccirillo__commonFusionOfSliceBraid.Markov.Dehn.ResolvePlacedPolygons
import Submission.Obl.Piccirillo__commonFusionOfSliceBraid.Markov.Dehn.ResolvedMeridian
import Submission.Obl.Piccirillo__commonFusionOfSliceBraid.DiskDescent.GeometricGerm

/-! Resolution of the actual placed disk through every level of the meridian tower. -/

namespace Submission.Obl.Piccirillo__commonFusionOfSliceBraid.PolygonClocks.DiskTower

open Set Function Topology
open DiskDescent.Source

theorem placed_disks_resolve : ResolvesPlacedDisks := by
  intro D B U h A H hd L S W opened P
  let := L.hausdorff
  obtain ⟨_,⟨R⟩⟩ := P.curves H
  apply P.resolution_of_sheet_tubes H opened hd R
  have cf : ContinuousOn P.lower P.mesh.space :=
    (S.down.continuous.comp_continuousOn P.continuous).mono P.space.subset
  exact CrossingDiagram.geometric_sheet_tube R P.physical_faces (fun e => ⟨P.diagram.dis e,P.general e⟩)
    cf L.localProjection P.finite (P.regular H) (P.inside_source H) P.two

theorem closed_meridian_disks : Meridian.ClosedMeridianDisks :=
  closed_meridians_of_resolution placed_disks_resolve

end Submission.Obl.Piccirillo__commonFusionOfSliceBraid.PolygonClocks.DiskTower
