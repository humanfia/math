-- Adapted from o088, Piccirillo__plApproximationOnOpenSet/SectionCount.lean.
import Submission.Obl.Piccirillo__plBallOfPolyhedralBoundaryImage.LevelDisks

/-! A regular plane has a neighborhood of levels with the same number of polygons. -/

open Set Geometry LeanEval.KnotTheory Filter
open scoped Topology
open Submission.Obl.Piccirillo__collarTriangulatedRegion.Moise

namespace Submission.Obl.Piccirillo__plBallOfPolyhedralBoundaryImage.Slicing

/-- A presentation of the complete plane section by disjoint polygons. -/
structure PolygonSection {ι : Type*} (V : Set SlicePlane) (C : ι → PolygonalCircle) : Prop where
  disjoint : Pairwise (fun i j => Disjoint (C i).carrier (C j).carrier)
  cover : V = ⋃ i, (C i).carrier

theorem PolygonSection.subset {ι : Type*} {V : Set SlicePlane} {C : ι → PolygonalCircle}
    (h : PolygonSection V C) (i : ι) : (C i).carrier ⊆ V := by rw [h.cover]; exact subset_iUnion (fun j => (C j).carrier) i

private theorem same_graph (B : Mesh) (l : R3 →ᵃ[ℝ] ℝ) (c d : ℝ)
    (h₁ : ∀ v ∈ B.vertices, l v < c ↔ l v < d)
    (h₂ : ∀ v ∈ B.vertices, c < l v ↔ d < l v) :
    Nonempty (cutGraph B l c ≃g cutGraph B l d) := by
  let move {r t : ℝ} (hr : ∀ v ∈ B.vertices, l v < r ↔ l v < t)
      (ht : ∀ v ∈ B.vertices, r < l v ↔ t < l v) (e : CutEdge B l r) : CutEdge B l t :=
    ⟨e.lo,e.hi,(hr _ (vertex_of_face e.edge_face (by simp [nodes]))).mp e.below,
      (ht _ (vertex_of_face e.edge_face (by simp [nodes]))).mp e.above,e.incident⟩
  exact ⟨{ toFun := move h₁ h₂, invFun := move (fun v hv => (h₁ v hv).symm) (fun v hv => (h₂ v hv).symm)
           left_inv := fun _ => rfl, right_inv := fun _ => rfl, map_rel_iff' := Iff.rfl }⟩

/-- On a neighborhood of a regular level all sections have polygon families
indexed by the very same finite set of crossing-graph components. -/
theorem section_count_near (B : Mesh) (hb : B.faces.Finite) (hT : SurfaceTriangles B)
    [ChartedSpace SlicePlane B.space] (q : Frame) (c : ℝ) (hr : Regular B (height q) c) :
    ∃ (ι : Type) (_ : Finite ι), ∀ᶠ t in 𝓝 c,
      ∃ C : ι → PolygonalCircle, PolygonSection ((level q t) ⁻¹' B.space) C := by
  classical
  let l := height q
  have hv : B.vertices.Finite := B.vertices_eq ▸ hb.biUnion (fun s _ => s.finite_toSet)
  let _ := finite_crossings (B := B) (l := l) (c := c) hb
  refine ⟨(cutGraph B l c).ConnectedComponent,inferInstance,?_⟩
  have hs (v) (hv : v ∈ B.vertices) : ∀ᶠ t in 𝓝 c,
      (l v < c ↔ l v < t) ∧ (c < l v ↔ t < l v) := by
    rcases (hr v hv).lt_or_gt with h | h
    · filter_upwards [lt_mem_nhds h] with t ht
      exact ⟨iff_of_true h ht,iff_of_false h.not_gt ht.not_gt⟩
    · filter_upwards [gt_mem_nhds h] with t ht
      exact ⟨iff_of_false h.not_gt ht.not_gt,iff_of_true h ht⟩
  filter_upwards [(eventually_all_finite hv).mpr hs] with t ht
  obtain ⟨e⟩ := same_graph B l c t (fun v hv => (ht v hv).1) (fun v hv => (ht v hv).2)
  have hrt : Regular B l t := by
    intro v hv
    rcases (hr v hv).lt_or_gt with h | h
    · exact ((ht v hv).1.mp h).ne
    · exact ((ht v hv).2.mp h).ne'
  obtain ⟨C,hd,hcov⟩ := graph_section_polygons B hb hT q t hrt
  let E := e.connectedComponentEquiv
  exact ⟨C ∘ E,fun _ _ hn => hd (E.injective.ne hn),hcov.trans (E.surjective.iUnion_comp _).symm⟩

end Submission.Obl.Piccirillo__plBallOfPolyhedralBoundaryImage.Slicing
