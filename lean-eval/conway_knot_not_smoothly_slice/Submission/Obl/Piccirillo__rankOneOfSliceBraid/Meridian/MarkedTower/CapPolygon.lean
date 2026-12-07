-- Adapted from this LOT tree, o156/dad7e10, Submission/Obl/Piccirillo__plDiskSpanningTetrahedronMeridian/MarkedTower/CapPolygon.lean.
-- Adapted from o150/x0392 at 715ed45, CapPolygon.lean.
import Submission.Obl.Piccirillo__rankOneOfSliceBraid.Meridian.MarkedTower.CapDeformation
import Submission.Obl.Piccirillo__rankOneOfSliceBraid.Meridian.MarkedTower.CapTopology
import Submission.Obl.Piccirillo__rankOneOfSliceBraid.Meridian.MarkedTower.PlanarRegion

open Set Function
open LeanEval.Topology.ClassificationOfSurfaces.Moise (Plane)
open Submission.Obl.Piccirillo__collarTriangulatedRegion.Moise (PolygonalCircle)
open Submission.Lib.LiftedPolyhedra.MarkedWeights

namespace Submission.Obl.Piccirillo__rankOneOfSliceBraid.Meridian.MarkedTower

/-- The frontier cut on a protected planar collar is one polygon enclosing
its cap. The certificate needs only a finite line cover of the cut. -/
theorem polygon_of_capped_neighborhood {A D : Set Plane} [ContractibleSpace D]
    (aC : IsClosed A) (dC : IsCompact D) {U : Set A}
    (N : CollaredNeighborhood (Subtype.val ⁻¹' D : Set A) U)
    (seam : IsPathConnected (Subtype.val ⁻¹' D : Set A))
    (inside : D ∪ Subtype.val '' N.carrier ⊆ interior (D ∪ A))
    (lines : List (Plane →ᵃ[ℝ] ℝ)) (nc : ∀ l ∈ lines, Surjective l)
    (cut : ∀ a ∈ frontier N.carrier, ∃ l ∈ lines, l a.val = 0) :
    ∃ J : PolygonalCircle, D ∪ Subtype.val '' N.carrier = J.closedRegion ∧
      Subtype.val '' frontier N.carrier = J.carrier ∧ D ⊆ J.interiorRegion := by
  let W := D ∪ Subtype.val '' N.carrier
  obtain ⟨cp,intEq,reg,fr⟩ := capped_neighborhood_topology aC dC N inside
  obtain ⟨e,_⟩ := capped_neighborhood_equiv dC N
  let _ : ContractibleSpace W := e.symm.contractibleSpace
  have pd : IsPathConnected D := isPathConnected_iff_pathConnectedSpace.mpr inferInstance
  have pn := (collared_interior_path_connected N seam).image' continuous_subtype_val.continuousOn
  obtain ⟨a,ha⟩ := seam.nonempty
  have cc : IsConnected (interior W) := intEq ▸ (pd.union pn ⟨a.val,ha,⟨a,N.contains ha,rfl⟩⟩).isConnected
  have bound (x) (hx : x ∈ frontier W) : ∃ l ∈ lines, l x = 0 := by
    obtain ⟨a,ha,rfl⟩ := fr ▸ hx
    exact cut a ha
  obtain ⟨J,eq,hj⟩ := polygon_of_planar_region cp reg cc lines nc bound
  refine ⟨J,eq,fr.symm.trans hj,?_⟩
  rw [← J.interior_closedRegion,← eq,intEq]
  exact subset_union_left

end Submission.Obl.Piccirillo__rankOneOfSliceBraid.Meridian.MarkedTower
