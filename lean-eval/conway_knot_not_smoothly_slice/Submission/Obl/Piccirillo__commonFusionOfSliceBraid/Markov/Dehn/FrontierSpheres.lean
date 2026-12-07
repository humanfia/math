import Submission.Obl.Piccirillo__commonFusionOfSliceBraid.Markov.Dehn.ManifoldMeridian
import Submission.Obl.Piccirillo__commonFusionOfSliceBraid.Markov.Dehn.CollarCharts
import Submission.Obl.Piccirillo__commonFusionOfSliceBraid.Markov.Dehn.SphereLibrary.BoundaryCoverSections
import Submission.Obl.Piccirillo__commonFusionOfSliceBraid.Markov.Dehn.SphereLibrary.TriangulatedSurfaceSpheres
import Submission.Obl.Piccirillo__collarTriangulatedRegion.OpenDisk
import Submission.Obl.Piccirillo__productTubeOfEdgeCircle.OpenChart
import Submission.Obl.Piccirillo__parametrizePlanarMultisection.Orientation

namespace Submission.Obl.Piccirillo__commonFusionOfSliceBraid.PolygonClocks.DiskTower

open Set Topology Metric LeanEval.KnotTheory
open Submission.Obl.Piccirillo__commonFusionOfSliceBraid.Markov.Dehn.SphereLibrary

private theorem planar_facts : TriangulatedSurfaceSpheres.PlaneFacts where
  openDisk ho f cf inj := Piccirillo__collarTriangulatedRegion.open_range_disk ho f cf inj
  punctured x _ hr := Piccirillo__parametrizePlanarMultisection.preconnected_punctured_ball
    (Module.one_lt_rank_of_one_lt_finrank (by simp)) x hr

/-- Every boundary component of the actual marked terminal region is a
two-sphere, including the component containing the singular disk's rim. -/
theorem TerminalRegion.component_sphere {D B U : Set R3} {h : R3 ≃ₜ R3} {A : PreparedMeridian D B U h}
    {W : Set A.lift.ambient} (N : TerminalRegion A W) (x : frontier N.carrier) :
    Nonempty (connectedComponent x ≃ₜ sphere (0 : R3) 1) := by
  let := A.lift.hausdorff
  let := N.finiteIndex
  let := isPathConnected_iff_pathConnectedSpace.mp N.connected
  let := (charted_frontier_of_charts N.charts).some
  let := planar_facts
  have dom : BoundaryCoverSections.EuclideanDomainPrinciple :=
    fun _ _ ou cont inj => Piccirillo__productTubeOfEdgeCircle.TubeModel.open_image ou cont inj
  exact TriangulatedSurfaceSpheres.sphere_of_sheet_component A.lift.localProjection N.sheets N.covers
    (interior_frontier N.compact.isClosed) x
    (BoundaryCoverSections.sections_of_half_space_boundary A.lift.localProjection N.compact dom N.charts N.sections x)

theorem TerminalRegion.componentIn_sphere {D B U : Set R3} {h : R3 ≃ₜ R3} {A : PreparedMeridian D B U h}
    {W : Set A.lift.ambient} (N : TerminalRegion A W) {x : A.lift.ambient} (hx : x ∈ frontier N.carrier) :
    Nonempty (connectedComponentIn (frontier N.carrier) x ≃ₜ sphere (0 : R3) 1) := by
  obtain ⟨e⟩ := N.component_sphere ⟨x,hx⟩
  rw [connectedComponentIn_eq_image hx]
  exact ⟨(IsEmbedding.subtypeVal.homeomorphImage _).symm.trans e⟩

end Submission.Obl.Piccirillo__commonFusionOfSliceBraid.PolygonClocks.DiskTower
