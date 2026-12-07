-- Adapted from this LOT tree, o156/dad7e10, Submission/Obl/Piccirillo__plDiskSpanningTetrahedronMeridian/MarkedTower/SourceEdgeIncidence.lean.
-- Adapted from o150/x0392 at 715ed45, SourceEdgeIncidence.lean.
import Submission.Obl.Piccirillo__rankOneOfSliceBraid.Meridian.MarkedTower.PlanarSource

open Set Function Geometry LeanEval.KnotTheory

namespace Submission.Obl.Piccirillo__rankOneOfSliceBraid.Meridian.MarkedTower.DoublePoints.PlanarCoordinates

/-- The two original triangular faces incident to an interior source edge, recovered
without changing the labels of the given complex. -/
theorem two_incident_faces {K : SimplicialComplex ℝ R3} (c : PlanarCoordinates K) (fin : K.faces.Finite)
    (reg : closure (interior (c.project '' K.space)) = c.project '' K.space)
    {e t : Finset R3} (ht : t ∈ K.faces) (tc : t.card = 3) (et : e ⊆ t) (ec : e.card = 2)
    {x : R3} (xe : x ∈ convexHull ℝ (e : Set R3)) (inside : c.project x ∈ interior (c.project '' K.space)) :
    ∃ l r : Finset R3, l ≠ r ∧ ∀ v : Finset R3, (v ∈ K.faces ∧ v.card = 3 ∧ e ⊆ v) ↔ v = l ∨ v = r := by
  classical
  have fv : K.vertices.Finite := K.vertices_eq.symm ▸ fin.biUnion (fun s _ => s.finite_toSet)
  let : Fintype K.vertices := fv.fintype
  let M := c.planeMesh
  let labels (u : Finset R3) := Finset.subtype (· ∈ K.vertices) u
  have inV {v : Finset R3} (hv : v ∈ K.faces) : (v : Set R3) ⊆ K.vertices := fun i hi =>
    K.vertices_eq.symm ▸ mem_iUnion₂.mpr ⟨v,hv,hi⟩
  have lab {v : Finset R3} (hv : (v : Set R3) ⊆ K.vertices) : sourceVertices (labels v) = v :=
    Finset.subtype_map_of_mem (p := (· ∈ K.vertices)) hv
  have lt' := lab (inV ht)
  have le' := lab ((show (e : Set R3) ⊆ t from et).trans (inV ht))
  have card (u : Finset K.vertices) : (sourceVertices u).card = u.card := Finset.card_map _
  have htM : labels t ∈ M.triangles := c.mem_planeMesh.mpr ⟨by rwa [lt'],by rwa [← card,lt']⟩
  have subset {u : Finset K.vertices} : labels e ⊆ u ↔ e ⊆ sourceVertices u := by
    calc
      _ ↔ sourceVertices (labels e) ⊆ sourceVertices u := Finset.map_subset_map.symm
      _ ↔ _ := by rw [le']
  have current : labels e ⊆ labels t := subset.mpr (by rwa [lt'])
  have no : ¬M.IsBoundaryEdge (labels e) := by
    intro boundary
    have point : c.project x ∈ convexHull ℝ (M.position '' ((show Finset M.Vertex from labels e) : Set M.Vertex)) := by
      change c.project x ∈ convexHull ℝ ((fun i : K.vertices => c.project i) '' (labels e : Set K.vertices))
      rw [c.projected_hull,le']
      exact mem_image_of_mem _ xe
    have fr := M.boundaryEdgeCarrier_subset_frontier boundary point
    have support : M.toPlaneComplex.support = c.project '' K.space := c.planeMesh_support (c.triangles_cover fin reg)
    exact Set.disjoint_left.mp disjoint_interior_frontier inside (support ▸ fr)
  have ec' : (labels e).card = 2 := by rwa [← card,le']
  have two := M.card_incidentTriangles_eq_two_of_not_boundary htM ec' current no
  let N : Finset (Finset K.vertices) := M.incidentTriangles (labels e)
  obtain ⟨l,r,lr,pair⟩ := Finset.card_eq_two.mp (show N.card = 2 from two)
  have incident (u : Finset K.vertices) : u ∈ M.incidentTriangles (labels e) ↔
      sourceVertices u ∈ K.faces ∧ (sourceVertices u).card = 3 ∧ e ⊆ sourceVertices u := by
    have h := M.mem_incidentTriangles_iff (e := (show Finset M.Vertex from labels e))
      (t := (show Finset M.Vertex from u))
    constructor
    · intro hu
      obtain ⟨ht,he⟩ := h.mp hu
      obtain ⟨hf,ct⟩ := c.mem_planeMesh.mp ht
      exact ⟨hf,(card u).trans ct,subset.mp he⟩
    · rintro ⟨hf,ct,he⟩
      exact h.mpr ⟨c.mem_planeMesh.mpr ⟨hf,(card u).symm.trans ct⟩,subset.mpr he⟩
  have which (u : Finset K.vertices) : (sourceVertices u ∈ K.faces ∧ (sourceVertices u).card = 3 ∧
      e ⊆ sourceVertices u) ↔ u = l ∨ u = r := by
    rw [← incident]
    change u ∈ N ↔ _
    rw [pair,Finset.mem_insert,Finset.mem_singleton]
  refine ⟨sourceVertices l,sourceVertices r,fun eq => lr (Finset.map_injective _ eq),fun v => ?_⟩
  constructor
  · intro hv
    have back := lab (inV hv.1)
    exact ((which (labels v)).mp (by rwa [back])).imp (fun eq => back.symm.trans (congrArg sourceVertices eq))
      (fun eq => back.symm.trans (congrArg sourceVertices eq))
  · rintro (rfl | rfl)
    · exact (which l).mpr (Or.inl rfl)
    · exact (which r).mpr (Or.inr rfl)

end Submission.Obl.Piccirillo__rankOneOfSliceBraid.Meridian.MarkedTower.DoublePoints.PlanarCoordinates
