import Submission.Obl.Piccirillo__commonFusionOfSliceBraid.Markov.Dehn.PlacedCurves
import Submission.Obl.Piccirillo__commonFusionOfSliceBraid.Markov.Dehn.CurveClearance
import Submission.Obl.Piccirillo__commonFusionOfSliceBraid.Markov.Dehn.ResolveTower

namespace Submission.Obl.Piccirillo__commonFusionOfSliceBraid.PolygonClocks.DiskTower.PlacedSpan

open Set Function Topology Geometry LeanEval.KnotTheory
open Submission.Obl.Piccirillo__commonFusionOfSliceBraid.DiskDescent.Source

variable {D B U : Set R3} {h : R3 ≃ₜ R3} {A : PreparedMeridian D B U h}
    {L : LiftedDisk (A.flatDisk.restrict D)} {S : DoubleCoverStep L} {W : Set L.ambient}
    (P : PlacedSpan S W) (H : MeridianFrame D B)

theorem marked_polygons : Nonempty (MarkedPolygons H.triangle (P.planeMap H)) := by
  obtain ⟨fin,⟨C⟩⟩ := P.curves H
  let N : PairedDiagram (P.coords H) P.lower L.projection :=
    ⟨P.diagram,C,fin,P.exchange_free H,P.inside_source H,P.two,P.physical_faces,fun e => ⟨P.diagram.dis e,P.general e⟩⟩
  have cv : Convex ℝ (CrossingDiagram.planeDomain (P.coords H)) := by
    change Convex ℝ ((P.coords H).project '' P.mesh.space)
    rw [P.plane_domain H]
    exact convex_convexHull ..
  have marked := N.marked_polygons P.finite (P.regular H) cv
  exact (congrArg (fun T => Nonempty (MarkedPolygons T (P.planeMap H))) (P.plane_domain H)).mp marked

/-- The prescribed lower neighborhood contains disjoint open tubes for
all the actual transverse image circles. Both orders of a circle use the
same tube, and no tube meets the image of the original meridian rim. -/
theorem choose_curve_neighborhoods (C : MarkedPolygons H.triangle (P.planeMap H))
    (opened : IsOpen W) (hd : IsCompact D) :
    ∃ V : C.Index → Set L.ambient,
      (∀ i, IsOpen (V i) ∧ CurveNeighborhoods.core C i ⊆ V i ∧ V i ⊆ P.safeRegion) ∧
      (∀ i, V (C.mate i) = V i) ∧ ∀ i j, i ≠ j → C.mate i ≠ j → Disjoint (V i) (V j) := by
  let := L.hausdorff
  exact CurveNeighborhoods.neighborhoods C (P.plane_continuous H) (P.open_safeRegion opened hd)
    (fun _ hx _ hy ne eq => P.double_safe H hx hy ne eq)

end Submission.Obl.Piccirillo__commonFusionOfSliceBraid.PolygonClocks.DiskTower.PlacedSpan
