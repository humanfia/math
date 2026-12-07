-- Adapted from this LOT tree, o014 (x0096, x0043), f1bea47, Submission/Obl/Piccirillo__vertexMovesOfTopEquivalence/GraphMesh.lean.
import Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.Compression.GraphSkeleton
import Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.Compression.GraphMarks
import Submission.Lib.CubicalNeighborhood.Cuts

namespace Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.Compression

open Set Metric Geometry LeanEval.KnotTheory
open Submission.Lib.AffineArrangement Submission.Lib.PolyhedralRegions
open Submission.Lib.CubicalNeighborhood (boxRegion exists_boxRegion boxRegion_cuts)
open Submission.Obl.Piccirillo__mapTriangleMoveThroughFinitePL

/-- Cut a compact source finely enough that each closed cell is mapped to a
single target ball. Any further affine cuts preserve the estimate. -/
theorem cuts_for_small_images {X : Set R3} (hX : IsCompact X) {h : R3 → R3}
    (hc : Continuous h) {ε : ℝ} (hε : 0 < ε) :
    ∃ G : Finset (R3 →ᵃ[ℝ] ℝ), ∀ T : Arrangement, G ⊆ T.forms →
      ∀ x ∈ X, ∃ z : R3, MapsTo h (Dc T x) (ball z ε) := by
  classical
  have localBox (x : X) : ∃ D : Set R3, x.val ∈ interior D ∧ HasCutPlanes D ∧ MapsTo h D (ball (h x) ε) := by
    let U := h ⁻¹' ball (h x) ε
    have memU : x.val ∈ U := show h x.val ∈ ball (h x.val) ε from mem_ball_self hε
    have opU : IsOpen U := hc.isOpen_preimage _ isOpen_ball
    obtain ⟨C,r,_,hin,hout,_⟩ := exists_boxRegion (S := ({x.val} : Set R3)) (U := U)
      isCompact_singleton opU (singleton_subset_iff.mpr memU)
    obtain ⟨F,hF,_⟩ := boxRegion_cuts C r
    refine ⟨boxRegion C r, hin (mem_singleton x.val), ?_, hout⟩
    refine ⟨F, ?_⟩
    intro T hsub y hy w hw
    apply hF y hy w
    intro L hL hLy
    exact hw L (hsub hL) hLy
  choose D inside cuts control using localBox
  obtain ⟨C,hC⟩ := hX.elim_finite_subcover (fun x : X => interior (D x)) (fun _ => isOpen_interior)
    (fun y hy => mem_iUnion.mpr ⟨⟨y,hy⟩,inside ⟨y,hy⟩⟩)
  obtain ⟨G,hG⟩ := HasCutPlanes.finite_family (fun j : C => D j.val) (fun j => cuts j.val)
  refine ⟨G,fun T hG' x hx => ?_⟩
  obtain ⟨j,hj,hy⟩ := mem_iUnion₂.mp (hC hx)
  exact ⟨h j,(control j).mono (hG T hG' ⟨j,hj⟩ x (interior_subset hy)) Subset.rfl⟩

private theorem hull_in_segment_card {K : SimplicialComplex ℝ R3} {s : Finset R3} (hs : s ∈ K.faces)
    {a b : R3} (h : convexHull ℝ (s : Set R3) ⊆ side a b) : s.card ≤ 2 := by
  have hc : Collinear ℝ (side a b) := by
    apply (collinear_iff_of_mem (left_mem_segment ℝ a b)).mpr
    refine ⟨b-a,?_⟩
    intro p hp
    change p ∈ segment ℝ a b at hp
    rw [segment_eq_image_lineMap] at hp
    obtain ⟨t,_,rfl⟩ := hp
    exact ⟨t,AffineMap.lineMap_apply_module' ..⟩
  have h₁ := (Collinear.subset ((subset_convexHull ℝ _).trans h) hc).finrank_le_one
  have h₂ := (K.indep hs).card_le_finrank_succ
  have span : range ((↑) : s → R3) = (s : Set R3) := Subtype.range_coe
  rw [Fintype.card_coe,span] at h₂
  omega

private theorem subcomplex_of_subset (T : Arrangement) {S X : Set R3} (inc : S ⊆ X) :
    complex T S ≤ complex T X := by
  rintro v ⟨hne,hch,x,hx,hD⟩
  exact ⟨hne,hch,x,inc hx,hD⟩

private theorem graph_of_edge_faces (K M : SimplicialComplex ℝ R3) (inc : M ≤ K)
    (hc : ∀ s ∈ M.faces, s.card ≤ 2) : M.space ⊆ graphSkeleton K := by
  intro x hx
  obtain ⟨s,hs,hm⟩ := M.mem_space_iff.mp hx
  by_cases he : s.card = 2
  · exact Or.inr (mem_iUnion₂.mpr ⟨s,inc hs,mem_iUnion.mpr ⟨he,hm⟩⟩)
  · have hc' := hc s hs
    have hn := (M.nonempty_of_mem_faces hs).card_pos
    obtain ⟨a,rfl⟩ := Finset.card_eq_one.mp (by omega : s.card = 1)
    obtain rfl : x = a := by simpa using hm
    exact Or.inl (inc hs)

/-- Triangulate the swept faces and the prescribed polygonal subgraph
simultaneously. Every new simplex lies in an original closed triangle and
the ambient target has arbitrarily small oscillation on it. -/
theorem marked_face_mesh {F : Finset (Set R3)} (hF : TriangleFamily F) {S : Set R3}
    (hin : S ⊆ faceUnion F) {g h : R3 → R3} (drawing : SegmentDrawing g S) (hc : Continuous h)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ K M : SimplicialComplex ℝ R3, M ≤ K ∧ K.faces.Finite ∧
      K.space = faceUnion F ∧ M.space = S ∧ M.space ⊆ graphSkeleton K ∧
      (∀ s ∈ K.faces, ∃ D ∈ F, convexHull ℝ (s : Set R3) ⊆ D) ∧
      (∀ s ∈ K.faces, ∃ z : R3, MapsTo h (convexHull ℝ (s : Set R3)) (ball z ε)) ∧
      ∀ s ∈ M.faces, ∃ A : R3 →ᵃ[ℝ] R3, EqOn g A (convexHull ℝ (s : Set R3)) := by
  classical
  obtain ⟨E,hE,form⟩ := drawing
  obtain ⟨A,hA⟩ := HasCutPlanes.finite_family (fun d : F => d.val) (by
    intro d
    obtain ⟨a,b,c,eq⟩ := hF d d.property
    rw [eq]
    simpa only [disk,Finset.coe_insert,Finset.coe_singleton] using cuts_convexHull ({a,b,c} : Finset R3))
  obtain ⟨B,hB⟩ := HasCutPlanes.finite_family (fun e : E => side e.val.1 e.val.2) (by
    intro e
    simpa only [Finset.coe_insert,Finset.coe_singleton,convexHull_pair] using
      cuts_convexHull ({e.val.1,e.val.2} : Finset R3))
  obtain ⟨C,hC⟩ := cuts_for_small_images hF.compact hc hε
  let T := ofForms (A ∪ B ∪ C)
  have hA' := hA T (fun _ h => mem_ofForms (Finset.mem_union_left _ (Finset.mem_union_left _ h)))
  have hB' := hB T (fun _ h => mem_ofForms (Finset.mem_union_left _ (Finset.mem_union_right _ h)))
  have hsmall := hC T (fun _ h => mem_ofForms (Finset.mem_union_right _ h))
  let K := complex T (faceUnion F)
  let M := complex T S
  have subsetF (x : R3) (hx : x ∈ faceUnion F) : ∃ D ∈ F, Dc T x ⊆ D := by
    obtain ⟨D,hd,hm⟩ := mem_iUnion₂.mp hx
    exact ⟨D,hd,hA' ⟨D,hd⟩ x hm⟩
  have subsetS (x : R3) (hx : x ∈ S) : ∃ e ∈ E, Dc T x ⊆ side e.1 e.2 := by
    obtain ⟨e,he,hm⟩ := mem_iUnion₂.mp (hE ▸ hx)
    exact ⟨e,he,hB' ⟨e,he⟩ x hm⟩
  have inc : M ≤ K := subcomplex_of_subset T hin
  refine ⟨K,M,inc,faces_finite _ _,space_eq_of_cells hF.compact.isBounded ?_,
    space_eq_of_cells (hF.compact.isBounded.subset hin) ?_,graph_of_edge_faces K M inc ?_,?_,?_,?_⟩
  · intro x hx
    obtain ⟨d,hd,sub⟩ := subsetF x hx
    exact sub.trans (subset_faceUnion hd)
  · intro x hx
    obtain ⟨e,he,sub⟩ := subsetS x hx
    exact hE.symm ▸ sub.trans (subset_iUnion₂_of_subset e he Subset.rfl)
  · intro s hs
    obtain ⟨x,hx,sub⟩ := hull_subset_cell_of_face hs
    obtain ⟨e,_,he⟩ := subsetS x hx
    exact hull_in_segment_card hs (sub.trans he)
  · intro s hs
    obtain ⟨x,hx,sub⟩ := hull_subset_cell_of_face hs
    obtain ⟨d,hd,he⟩ := subsetF x hx
    exact ⟨d,hd,sub.trans he⟩
  · intro s hs
    obtain ⟨x,hx,sub⟩ := hull_subset_cell_of_face hs
    obtain ⟨z,hz⟩ := hsmall x hx
    exact ⟨z,hz.mono sub Subset.rfl⟩
  · intro s hs
    obtain ⟨x,hx,sub⟩ := hull_subset_cell_of_face hs
    obtain ⟨e,he,hseg⟩ := subsetS x hx
    obtain ⟨L,hL⟩ := form e he
    exact ⟨L,hL.mono (sub.trans hseg)⟩

/-- Keep the polygonal marks pointwise fixed and approximate the ambient
homeomorphism on the entire one-skeleton of a triangulation by an embedding.
Every original vertex of this triangulation keeps its ambient image. -/
theorem approximate_marked_face_graph {F : Finset (Set R3)} (hF : TriangleFamily F) {P R : PLKnot}
    (h : R3 ≃ₜ R3) (hin : P.image ∪ R.image ⊆ faceUnion F)
    (hpl : AffineOnPolytopes h (P.image ∪ R.image)) {ε : ℝ} (hε : 0 < ε) :
    ∃ (K M : SimplicialComplex ℝ R3) (g : R3 → R3), M ≤ K ∧ K.faces.Finite ∧
      K.space = faceUnion F ∧ M.space = P.image ∪ R.image ∧ M.space ⊆ graphSkeleton K ∧
      (∀ s ∈ K.faces, ∃ D ∈ F, convexHull ℝ (s : Set R3) ⊆ D) ∧
      EqOn g h ((P.image ∪ R.image) ∪ K.vertices) ∧
      InjOn g (graphSkeleton K) ∧ SegmentDrawing g (graphSkeleton K) ∧
      ∀ x ∈ graphSkeleton K, dist (g x) (h x) < ε := by
  classical
  let S := P.image ∪ R.image
  have draw := segmentDrawing_of_polytope_formulas ((polygon_segmentDrawing P).union (polygon_segmentDrawing R)) hpl
  obtain ⟨K,M,inc,fin,space,mark,graph,orig,small,_⟩ := marked_face_mesh hF hin draw h.continuous (half_pos hε)
  choose z hz using small
  let V (s : Finset R3) := if hs : s ∈ K.faces then ball (z s hs) (ε/2) else univ
  have maps (s) (hs : s ∈ K.faces) : MapsTo h (convexHull ℝ (s : Set R3)) (V s) := by
    simpa [V,hs] using hz s hs
  obtain ⟨g,hg,ginj,seg,control⟩ := draw_simplicial_graph K M inc fin graph h.injective.injOn
    (mark.symm ▸ draw) V (by
      intro s hs _ _
      exact ⟨by simp [V,hs,isOpen_ball], by simpa [V,hs] using convex_ball (z s hs) (ε/2),
        fun p hp => maps s hs (subset_convexHull ℝ _ hp)⟩)
  refine ⟨K,M,g,inc,fin,space,mark,graph,orig,mark ▸ hg,ginj,seg,?_⟩
  rintro x (hx|hx)
  · simpa only [hg (Or.inr hx),dist_self] using hε
  · obtain ⟨s,hs,hm⟩ := mem_iUnion₂.mp hx
    obtain ⟨card,hx⟩ := mem_iUnion.mp hm
    by_cases hm : s ∈ M.faces
    · simpa only [hg (Or.inl (M.convexHull_subset_space hm hx)),dist_self] using hε
    · have hgx := control s hs card hm hx
      have hhx := maps s hs hx
      simp only [V,dite_eq_left hs,mem_ball] at hgx hhx
      exact (dist_triangle_right (g x) (h x) (z s hs)).trans_lt (by linarith)

end Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.Compression
