-- Adapted from this LOT tree, o154/x0408 at 61b884a, Submission/Obl/Piccirillo__approximateEdgeTubeRelativeToCaps/SurfacePolygonalization.lean.
import Submission.Obl.Piccirillo__commonFusionOfSliceBraid.EdgeTube.ShellRim
import Submission.Obl.Piccirillo__commonFusionOfSliceBraid.EdgeTube.RegionAssembly
import Submission.Obl.Piccirillo__commonFusionOfSliceBraid.EdgeTube.RegionIntersections

namespace Submission.Obl.Piccirillo__commonFusionOfSliceBraid.EdgeTube

open Set Geometry LeanEval.KnotTheory
open scoped Classical

/-- On the fixed measured shell, sufficiently many crosscuts give a
corner-free tree component. Its complete exposed curve bounds the assembled
disk and therefore supplies the marked rectangular comparison. -/
theorem polygonalize_diameter : PolygonalizesAxis := by
  classical
  apply polygonalization_of_charted_levels
  intro h S dim polar _
  let n := 2*(Nat.card (SurfaceCuts.TwoPage S.mesh) + 3*Nat.card (CoarseTriangle S.mesh))+3
  obtain ⟨C⟩ := S.surface_cuts dim polar n
  obtain ⟨N⟩ := C.polar_gaps false
  obtain ⟨R⟩ := C.polar_gaps true
  obtain ⟨P⟩ := C.cuts.parallel_region S.finite C.hit_pages N R (by dsimp [n]; omega)
  have ij : P.low < P.high := by
    have adj : P.low.val + 1 = P.high.val := congrArg Fin.val P.next
    exact show P.low.val < P.high.val by omega
  have pages := fun a => (C.hit_pages a).mp
  have common : C.cuts.intersectsAlongSeams P.component :=
    fun u v ru rv ne x hx => P.common_seam S.finite pages u v ne ru rv x hx.1 hx.2
  exact SurfaceCuts.charted_pair_of_region S C.m C.cuts ij C.start C.finish
    (fun k t ht => ⟨C.m.space.symm ▸ C.inside k ht,C.level k t ht⟩) P.component P.tree common
    ((P.exposed_eq S.finite pages).trans (C.pairRim_eq ij))

end Submission.Obl.Piccirillo__commonFusionOfSliceBraid.EdgeTube
