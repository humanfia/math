import Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.PlanarRimCoordinates
import Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.PlanarDisk.SpatialDisk
import Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.MeridianBall.PolygonEngulfment

namespace Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair

open Set Function LeanEval.KnotTheory
open Submission.Obl.Piccirillo__collarTriangulatedRegion.Moise (PolygonalCircle)
open LeanEval.Topology.ClassificationOfSurfaces.Moise (Plane)

open Submission.Obl.Piccirillo__plBallOfPolyhedralBoundaryImage in
/-- A triangulated disk spanning a polygonal triangle rim in an open set
can be enclosed in a PL ball contained in that open set. -/
theorem engulf_triangulated_disk_rim {P : PLKnot} {W : Set R3} (disk : TriangulatedDiskIn P W)
    (ow : IsOpen W) (K : PolygonalCircle) {A : Set Plane} (region : K.closedRegion = A)
    (convex : Convex ℝ A) {j : Plane → R3} (cont : ContinuousOn j (frontier A))
    (inj : InjOn j (frontier A)) (rim : j '' frontier A = P.image)
    (F : Finset (Plane →ᵃ[ℝ] R3)) (aff : ∀ x ∈ frontier A, ∃ L ∈ F, j x = L x) :
    MeridianBall.EngulfedIn P.image W := by
  subst A
  have full : (interior K.closedRegion).Nonempty := K.interior_closedRegion ▸ K.isConnected_interiorRegion.nonempty
  obtain ⟨T,finite,e,ps,inside,mark⟩ := triangulated_disk_of_plane_rim disk K.isCompact_closedRegion
    convex full cont inj rim
  obtain ⟨d,_,df,_⟩ := DiskModel.marked_complex_chart T finite K rfl e F (by
    intro x hx
    obtain ⟨L,hL,eq⟩ := aff x.val hx
    exact ⟨L,hL,(mark x hx).trans eq⟩)
  obtain ⟨b,u,hf,small,big⟩ := MeridianBall.engulf_polygon_chart K d df ow inside
  exact ⟨b,u,hf,ps.trans small,big⟩

end Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair
