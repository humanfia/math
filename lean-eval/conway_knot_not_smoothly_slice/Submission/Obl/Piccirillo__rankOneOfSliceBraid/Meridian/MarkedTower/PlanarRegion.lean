-- Adapted from this LOT tree, o156/dad7e10, Submission/Obl/Piccirillo__plDiskSpanningTetrahedronMeridian/MarkedTower/PlanarRegion.lean.
-- Adapted from o150/x0392 at 715ed45, PlanarRegion.lean.
import Submission.Obl.Piccirillo__rankOneOfSliceBraid.Meridian.MarkedTower.PlanarFilling
import Submission.Obl.Piccirillo__rankOneOfSliceBraid.Meridian.MarkedTower.MeshFrontier
import Submission.Obl.Piccirillo__rankOneOfSliceBraid.Meridian.MarkedTower.PlanarMesh

open Set Function
open LeanEval.Topology.ClassificationOfSurfaces.Moise (Plane)
open Submission.Obl.Piccirillo__collarTriangulatedRegion.Moise (PolygonalCircle)

namespace Submission.Obl.Piccirillo__rankOneOfSliceBraid.Meridian.MarkedTower

/-- A compact contractible planar region with connected interior and a
frontier covered by finitely many lines is a single closed polygonal disk. -/
theorem polygon_of_planar_region {W : Set Plane} [ContractibleSpace W]
    (compact : IsCompact W) (reg : closure (interior W) = W) (conn : IsConnected (interior W))
    (lines : List (Plane →ᵃ[ℝ] ℝ)) (nc : ∀ l ∈ lines, Surjective l)
    (bd : ∀ x ∈ frontier W, ∃ l ∈ lines, l x = 0) :
    ∃ J : PolygonalCircle, W = J.closedRegion ∧ frontier W = J.carrier := by
  classical
  obtain ⟨M,hM⟩ := mesh_of_frontier_lines compact reg lines nc bd
  have hn : M.triangles.Nonempty := by
    obtain ⟨x,hx⟩ := conn.nonempty
    have here := hM.symm ▸ (interior_subset hx : x ∈ W)
    rw [LeanEval.Topology.ClassificationOfSurfaces.Moise.TriangleMesh.toPlaneComplex_support] at here
    obtain ⟨t,ht,_⟩ := mem_iUnion₂.mp here
    exact ⟨t,ht⟩
  obtain ⟨J,hJ⟩ := polygon_on_mesh_frontier M hn
  rw [hM] at hJ
  have eq := polygon_region_of_frontier_loop J reg conn.isPreconnected hJ
    (fun h => (id_nullhomotopic W).comp_left (ContinuousMap.inclusion h))
  exact ⟨J,eq,eq ▸ J.frontier_closedRegion⟩

end Submission.Obl.Piccirillo__rankOneOfSliceBraid.Meridian.MarkedTower
