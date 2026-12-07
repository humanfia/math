-- Adapted from this LOT tree, o156/dad7e10, Submission/Obl/Piccirillo__plDiskSpanningTetrahedronMeridian/MarkedTower/Orientation/CreaseHalfspaces.lean.
-- Adapted from o150/x0392 at 715ed45, Orientation/CreaseHalfspaces.lean.
-- Adapted from LOT o011, branch x0328, 0ed8345, Submission/Obl/Piccirillo__commonFusionOfSliceBraid/DiskDescent/CreaseHalfspaces.lean.
import Submission.Obl.Piccirillo__rankOneOfSliceBraid.Meridian.MarkedTower.Orientation.MarkedCells

/-! The cut at a geometric fold excludes the adjacent triangle except along
the common crease. -/

namespace Submission.Obl.Piccirillo__rankOneOfSliceBraid.Meridian.MarkedTower.OrientedSheets

open Geometry Set Function LeanEval.KnotTheory Matrix
open PolygonClocks.Meridian (MarkedEdgeCell wing_against_plane)
open LeanEval.Topology.ClassificationOfSurfaces.Moise (TriangleMesh)

noncomputable section

theorem cell_height_axes {p q a b a' b' : Vec} (C : MarkedEdgeCell p q a b a' b') :
    C.cell.height p = 0 ∧ C.cell.height.linear a = 0 ∧ C.cell.height.linear b = 0 := by
  have cuts (u : ℝ × ℝ) : C.cell.height (p + u.1 • a + u.2 • b) = 0 :=
    (congrArg C.cell.height (C.initial u)).symm.trans (C.cell.height_place (u,0))
  have origin : C.cell.height p = 0 := by simpa using cuts (0,0)
  have axis (v : Vec) (h : C.cell.height (p+v) = 0) : C.cell.height.linear v = 0 := by
    simpa only [vadd_eq_add,origin,add_zero,add_comm v p,h] using (C.cell.height.map_vadd p v).symm
  exact ⟨origin,axis a (by simpa using cuts (1,0)),axis b (by simpa using cuts (0,1))⟩

/-- A simplex on the wrong side can meet the cut only along its actual common
edge. In particular its surviving part already belongs to the current triangle. -/
theorem MeshDiagram.AlongEdge.clip {N : TriangleMesh} {p : N.Vertex → R3} {s t : N.triangles} {axis : Vec}
    (h : MeshDiagram.AlongEdge N p s t axis) (faithful : FaithfulEdges N p) (H : Vec →ᵃ[ℝ] ℝ)
    (flat : H.linear axis = 0) {x d : R3} (hx : x ∈ faceHull N p s.val ∩ faceHull N p t.val)
    (zero : H (physicalCoordinates x) = 0) (hd : d ∈ faceHull N p t.val) (behind : H (physicalCoordinates d) < 0)
    {y : R3} (hy : y ∈ faceHull N p t.val) (forward : 0 ≤ H (physicalCoordinates y)) : y ∈ faceHull N p s.val := by
  classical
  by_cases st : s = t
  · exact st ▸ hy
  obtain ⟨u,v,ne,hu,hv,r,nonzero,along⟩ := h
  let D := H.comp physicalCoordinates.toAffineEquiv.toAffineMap
  have cut : H.linear (r • (physicalCoordinates (p v) - physicalCoordinates (p u))) = 0 := along ▸ flat
  rw [map_smul,smul_eq_mul] at cut
  have eq : D (p v) = D (p u) := sub_eq_zero.mp <| (H.linear_apply_vsub _ _).symm.trans
    ((mul_eq_zero.mp cut).resolve_left nonzero)
  let e : Finset N.Vertex := {u,v}
  have sub : e ⊆ s.val ∩ t.val := by simpa [e,Finset.insert_subset_iff] using And.intro hu hv
  have es := sub.trans Finset.inter_subset_left
  have et := sub.trans Finset.inter_subset_right
  have card : e.card = 2 := Finset.card_pair ne
  have shared := inter_eq_edge st card es et
  have edge : faceHull N p e = segment ℝ (p u) (p v) := by
    simp only [faceHull,e,Finset.coe_insert,Finset.coe_singleton,image_insert_eq,image_singleton,convexHull_pair]
  have inside : x ∈ segment ℝ (p u) (p v) := edge ▸ shared ▸ faithful s t ⟨u,hu⟩ ▸ hx
  obtain ⟨a,b,_,_,sum,comb⟩ := inside
  have zu : D (p u) = 0 := by
    change D x = 0 at zero
    rwa [← comb,Convex.combo_affine_apply sum,eq,smul_eq_mul,smul_eq_mul,← add_mul,sum,one_mul] at zero
  obtain ⟨i,removed⟩ := missing_vertex N et card
  let w := meshVertex N t i
  have labels : t.val = insert w e := by
    rw [← removed, Finset.insert_erase (show meshVertex N t i ∈ t.val from (meshOrder N t i).property)]
  have triangle : faceHull N p t.val = convexHull ℝ ({p w,p u,p v} : Set R3) := by
    change convexHull ℝ (p '' (t.val : Set N.Vertex)) = _
    rw [labels]
    simp only [e,Finset.coe_insert,Finset.coe_singleton,image_insert_eq,image_singleton]
  have result := wing_against_plane D zu (eq.trans zu) (triangle ▸ hd) behind y (triangle ▸ hy) forward
  rw [← edge] at result
  exact convexHull_mono (𝕜 := ℝ) (image_mono (show (e : Set N.Vertex) ⊆ s.val from es)) result

end
end Submission.Obl.Piccirillo__rankOneOfSliceBraid.Meridian.MarkedTower.OrientedSheets
