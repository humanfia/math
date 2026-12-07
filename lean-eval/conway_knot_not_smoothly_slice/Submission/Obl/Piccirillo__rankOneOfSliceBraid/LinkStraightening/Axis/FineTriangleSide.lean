-- Adapted from this LOT tree, o154/efd26ca at efd26ca, Submission/Obl/Piccirillo__approximateEdgeTubeRelativeToCaps/FineTriangleSide.lean.
import Submission.Obl.Piccirillo__rankOneOfSliceBraid.LinkStraightening.Axis.TriangleSheets
import Submission.Obl.Piccirillo__rankOneOfSliceBraid.LinkStraightening.Axis.CoarseCrossings

open Set Geometry Filter Topology LeanEval.KnotTheory
open Submission.Obl.Piccirillo__plBallOfPolyhedralBoundaryImage.Slicing
open LeanEval.Topology.ClassificationOfSurfaces.Moise (TriangleMesh)

namespace Submission.Obl.Piccirillo__rankOneOfSliceBraid.LinkStraightening.Axis.TriangleSheet

variable {s : Finset R3} (T : TriangleSheet s) (K : Mesh) (fin : K.faces.Finite)
    (side : K.space ⊆ convexHull ℝ (s : Set R3))

/-- View the triangles of a spatial refinement lying in one coarse triangle
as a planar mesh, using precisely the original common vertices. -/
noncomputable abbrev planarMesh : TriangleMesh := by
  classical
  let V := K.vertices
  let inc : V ↪ R3 := Function.Embedding.subtype _
  letI : Fintype V := (show K.vertices.Finite from K.vertices_eq ▸ fin.biUnion fun v _ => v.finite_toSet).fintype
  let triangles := Finset.univ.filter fun v : Finset V => v.card = 3 ∧ v.map inc ∈ K.faces
  let pos (i : V) := T.project i.val
  have criterion (v : Finset V) : v ∈ triangles ↔ v.card = 3 ∧ v.map inc ∈ K.faces := by simp [triangles]
  have hull (v : Finset V) : convexHull ℝ (pos '' (v : Set V)) =
      T.project '' convexHull ℝ ((v.map inc : Finset R3):Set R3) := by
    rw [T.project.image_convexHull,Finset.coe_map,← Set.image_comp]
    rfl
  refine {
    Vertex := V
    position := pos
    position_injective := ?_
    triangles := triangles
    card_triangle := fun v h => ((criterion v).mp h).1
    affineIndependent_triangle := ?_
    triangle_inter := ?_ }
  · intro x y h
    exact Subtype.ext (T.project_inj (side (K.vertices_subset_space x.property))
      (side (K.vertices_subset_space y.property)) h)
  · intro v hv
    have face := ((criterion v).mp hv).2
    let lift : v ↪ v.map inc := ⟨fun x => ⟨inc x.val,Finset.mem_map_of_mem inc x.property⟩,fun _ _ eq =>
      Subtype.ext (inc.injective (congrArg (fun y : v.map inc => y.val) eq))⟩
    have hi := (K.indep face).comp_embedding lift
    apply AffineIndependent.of_comp T.place
    convert hi using 1
    funext i
    exact T.place_project (side (K.vertices_subset_space i.val.property))
  · intro u hu v hv
    have fu := ((criterion u).mp hu).2
    have fv := ((criterion v).mp hv).2
    rw [hull,hull,hull,← Set.image_inter_on (fun x hx y hy => T.project_inj
      (side (K.convexHull_subset_space fv hx)) (side (K.convexHull_subset_space fu hy))),
      K.convexHull_inter_convexHull fu fv,Finset.map_inter,Finset.coe_inter]

private theorem planarMesh_mem {v : Finset K.vertices} : v ∈ (T.planarMesh K fin side).triangles ↔
    v.card = 3 ∧ v.map (Function.Embedding.subtype (· ∈ K.vertices)) ∈ K.faces := by
  classical
  unfold planarMesh
  dsimp only
  rw [Finset.mem_filter]
  simp only [Finset.mem_univ,true_and]

private theorem planarMesh_triangle_subset (t : (T.planarMesh K fin side).Triangle) :
    (T.planarMesh K fin side).triangleCarrier t.val ⊆ T.body := by
  classical
  let inc : K.vertices ↪ R3 := Function.Embedding.subtype _
  let v : Finset K.vertices := t.val
  have ht := ((T.planarMesh_mem K fin side).mp t.property).2
  rw [← T.image_hull]
  change convexHull ℝ ((fun v : K.vertices => T.project v.val) '' (v:Set K.vertices)) ⊆ _
  rw [show (fun v : K.vertices => T.project v.val) = T.project ∘ inc from rfl,
    Set.image_comp,← Finset.coe_map,← T.project.image_convexHull]
  exact image_mono ((K.convexHull_subset_space ht).trans side)

include fin side in
/-- Two fine triangles in one coarse face cannot share a regular edge on
its frontier. Two pages would put a whole planar neighborhood in the face. -/
theorem one_page_at_rim {q : R3 → ℝ} {c : ℝ} (e : LevelEdge K q c) (aff : AffineOnMesh K q)
    (reg : ∀ z ∈ K.vertices, q z ≠ c) (rim : T.project e.point ∈ frontier T.body) :
    (thirds K e.low e.high).Subsingleton := by
  classical
  intro u hu v hv
  by_contra ne
  let M := T.planarMesh K fin side
  let a : K.vertices := ⟨e.low,vertex_of_face e.edge (by simp)⟩
  let b : K.vertices := ⟨e.high,vertex_of_face e.edge (by simp)⟩
  let z (w : thirds K e.low e.high) : K.vertices := ⟨w.val,vertex_of_face w.property.2.2 (by simp)⟩
  have ab : a ≠ b := fun eq => e.different (congrArg Subtype.val eq)
  have za (w) : z w ≠ a := fun eq => w.property.1 (congrArg Subtype.val eq)
  have zb (w) : z w ≠ b := fun eq => w.property.2.1 (congrArg Subtype.val eq)
  let face (w : thirds K e.low e.high) : Finset K.vertices := {a,b,z w}
  have member (w) : face w ∈ M.triangles := by
    apply (T.planarMesh_mem K fin side).mpr
    constructor
    · simp [face,ab,(za w).symm,(zb w).symm]
    · simpa only [face,Finset.map_insert,Finset.map_singleton,Function.Embedding.coe_subtype,a,b,z]
        using w.property.2.2
  let tri (w : thirds K e.low e.high) : M.Triangle := ⟨face w,member w⟩
  let U := tri ⟨u,hu⟩
  let V := tri ⟨v,hv⟩
  have diff : U.val ≠ V.val := by
    intro eq
    have mem : z ⟨u,hu⟩ ∈ V.val := eq ▸ (by change z ⟨u,hu⟩ ∈ face ⟨u,hu⟩; simp [face] : z ⟨u,hu⟩ ∈ U.val)
    change z ⟨u,hu⟩ ∈ face ⟨v,hv⟩ at mem
    simp only [face,Finset.mem_insert,Finset.mem_singleton] at mem
    exact ne (congrArg Subtype.val ((mem.resolve_left (za _)).resolve_left (zb _)))
  let E : Finset K.vertices := {a,b}
  have disk : ∀ w : thirds K e.low e.high, E ⊆ (tri w).val := by
    intro w
    change E ⊆ face w
    intro x hx
    rcases Finset.mem_insert.mp hx with rfl | hx
    · simp [face]
    · simp [face,Finset.mem_singleton.mp hx]
  have line : M.position '' (E:Set M.Vertex) = {T.project e.low,T.project e.high} := by
    change (fun i : K.vertices => T.project i.val) '' (({a,b} : Finset K.vertices) : Set K.vertices) = _
    rw [Finset.coe_insert,Finset.coe_singleton,Set.image_pair]
  have ex := side (K.convexHull_subset_space e.edge (by simpa [convexHull_pair] using e.point_mem))
  have interior := M.mem_interior_union_triangleCarrier_of_shared_edge_of_not_mem_edgeVertices diff
    (show E.card = 2 from Finset.card_pair ab) (disk ⟨u,hu⟩) (disk ⟨v,hv⟩)
    (p := T.project e.point) (by rw [line,convexHull_pair,← image_segment ℝ T.project]; exact mem_image_of_mem _ e.point_mem)
    (by
      rw [line]
      rintro (h | h)
      · have eq := T.project_inj ex (side (K.vertices_subset_space a.property)) h
        exact reg _ a.property (eq ▸ e.point_height aff)
      · have eq := T.project_inj ex (side (K.vertices_subset_space b.property)) (mem_singleton_iff.mp h)
        exact reg _ b.property (eq ▸ e.point_height aff))
  exact Set.disjoint_left.mp disjoint_interior_frontier
    (interior_mono (union_subset (T.planarMesh_triangle_subset K fin side U)
      (T.planarMesh_triangle_subset K fin side V)) interior) rim

end Submission.Obl.Piccirillo__rankOneOfSliceBraid.LinkStraightening.Axis.TriangleSheet
