-- Adapted from this LOT tree, o154/efd26ca at efd26ca, Submission/Obl/Piccirillo__approximateEdgeTubeRelativeToCaps/RefinedFaceCuts.lean.
import Submission.Obl.Piccirillo__rankOneOfSliceBraid.LinkStraightening.Axis.FineTriangleSide
import Submission.Obl.Piccirillo__rankOneOfSliceBraid.LinkStraightening.Axis.FaceGaps

open Set Geometry Filter Topology LeanEval.KnotTheory
open Submission.Obl.Piccirillo__plBallOfPolyhedralBoundaryImage.Slicing

namespace Submission.Obl.Piccirillo__rankOneOfSliceBraid.LinkStraightening.Axis

/-- A regular level point on a marked coarse edge lies in a fine edge.
The assertion allows the coarse edge itself to be subdivided arbitrarily. -/
theorem fine_edge_on_segment {K B : Mesh} (sub : K ≤ B) {a b x : R3}
    (line : K.space ⊆ segment ℝ a b) (hit : x ∈ K.space) (away : x ∉ B.vertices) :
    ∃ u v : R3, ({u,v} : Finset R3) ∈ K.faces ∧ x ∈ segment ℝ u v := by
  classical
  obtain ⟨s,hs,hx⟩ := K.mem_space_iff.mp hit
  let t : Finset R3 := {a,b}
  have lt : (s : Set R3) ⊆ affineSpan ℝ (t:Set R3) := by
    apply ((K.subset_space hs).trans line).trans
    simpa only [t,Finset.coe_insert,Finset.coe_singleton,convexHull_pair]
      using (convexHull_subset_affineSpan (𝕜 := ℝ) (t:Set R3))
  have small := ((K.indep hs).card_le_card_of_subset_affineSpan lt).trans (Finset.card_le_two (a := a) (b := b))
  rcases small.eq_or_lt with two | one
  · obtain ⟨u,v,_,rfl⟩ := Finset.card_eq_two.mp two
    exact ⟨u,v,hs,by simpa only [Finset.coe_insert,Finset.coe_singleton,convexHull_pair] using hx⟩
  · rw [convexHull_eq_self.mpr (Finset.card_le_one_iff_subsingleton.mp (by omega)).convex] at hx
    exact (away (vertex_of_face (sub hs) hx)).elim

/-- A coarse edge meeting a closed face away from all vertices is itself
an edge of that face. -/
theorem coarse_side_of_skeleton {K : Mesh} {s : Finset R3} (face : s ∈ K.faces)
    {x : R3} (nonvertex : x ∉ K.vertices) (inside : x ∈ convexHull ℝ (s : Set R3))
    (edge : x ∈ edgeSkeleton K) : ∃ u ∈ s, ∃ v ∈ s, u ≠ v ∧ x ∈ segment ℝ u v := by
  classical
  obtain ⟨u,v,uv,pt⟩ := edge
  let t : Finset R3 := {u,v}
  have ht : x ∈ convexHull ℝ (t:Set R3) := by simpa [t,convexHull_pair] using pt
  have inter := K.inter_subset_convexHull uv face ⟨ht,inside⟩
  change x ∈ convexHull ℝ ((t : Set R3) ∩ s) at inter
  rw [← Finset.coe_inter] at inter
  have big : 2 ≤ (t ∩ s).card := by
    by_contra! h
    rw [convexHull_eq_self.mpr (Finset.card_le_one_iff_subsingleton.mp (by omega)).convex] at inter
    exact nonvertex (vertex_of_face face (Finset.mem_inter.mp inter).2)
  have sub : t ⊆ s := Finset.inter_eq_left.mp (Finset.eq_of_subset_of_card_le Finset.inter_subset_left
    (Finset.card_le_two.trans big))
  have ne : u ≠ v := by
    rintro rfl
    exact nonvertex (vertex_of_face uv (by simpa [segment_same] using (show x ∈ segment ℝ u u from pt)))
  exact ⟨u,sub (by simp [t]),v,sub (by simp [t]),ne,pt⟩

private theorem LevelEdge.no_page_segment {K : Mesh} (fin : K.faces.Finite) {q : R3 → ℝ} {c : ℝ}
    (e : LevelEdge K q c) (aff : AffineOnMesh K q) (reg : ∀ z ∈ K.vertices, q z ≠ c)
    (empty : ¬ (thirds K e.low e.high).Nonempty) :
    ∀ᶠ y in 𝓝 e.point, y ∈ K.space → q y = c → y ∈ segment ℝ e.point e.point := by
  classical
  filter_upwards [eventually_in_incident_faces fin e.point] with y near hy level
  obtain ⟨s,hs,hys⟩ := K.mem_space_iff.mp hy
  obtain ⟨lo,hi⟩ := e.vertices_of_incident aff reg hs (near s hs hys)
  have se : s = {e.low,e.high} := by
    apply Finset.Subset.antisymm _ (Finset.insert_subset_iff.mpr ⟨lo,Finset.singleton_subset_iff.mpr hi⟩)
    intro z hz
    by_contra miss
    simp only [Finset.mem_insert,Finset.mem_singleton,not_or] at miss
    exact empty ⟨z,miss.1,miss.2,K.down_closed hs (Finset.insert_subset_iff.mpr ⟨lo,Finset.insert_subset_iff.mpr ⟨hi,Finset.singleton_subset_iff.mpr hz⟩⟩) (by simp)⟩
  rw [se,Finset.coe_insert,Finset.coe_singleton,convexHull_pair] at hys
  obtain ⟨L,eq⟩ := aff _ e.edge
  rw [Finset.coe_insert,Finset.coe_singleton,convexHull_pair] at eq
  have diff : L e.low ≠ L e.high := by
    rw [← eq (left_mem_segment ..),← eq (right_mem_segment ..)]
    exact (e.below.trans e.above).ne
  have here := cutPoint_unique diff hys ((eq hys).symm.trans level)
  have ep := cutPoint_unique diff e.point_mem ((eq e.point_mem).symm.trans (e.point_height aff))
  exact (here.trans ep.symm) ▸ left_mem_segment ..

/-- A measured arc crosses every coarse boundary seam it visits in its open
parameter interval. Only the coarse faces need to occur as exact subcomplexes
in the measured mesh. -/
theorem switches_marked_triangles {K B : Mesh} (fin : B.faces.Finite)
    (mark : ∀ s ∈ K.faces, ∃ J : Mesh, J ≤ B ∧ J.space = convexHull ℝ (s : Set R3))
    {q : R3 → ℝ} {c : ℝ} (aff : AffineOnMesh B q) (reg : ∀ z ∈ B.vertices, q z ≠ c)
    {f : ℝ → R3} (con : Continuous f) (inj : InjOn f (Icc 0 1))
    (level : ∀ u ∈ Icc (0:ℝ) 1, q (f u) = c) (off : ∀ u ∈ Icc (0:ℝ) 1, f u ∉ K.vertices)
    {t : ℝ} (ht : t ∈ Ioo 0 1) (skeleton : f t ∈ edgeSkeleton K) {s : Finset R3}
    (face : s ∈ K.faces) (card : s.card = 3) : ¬ ∀ᶠ u in 𝓝 t, f u ∈ convexHull ℝ (s:Set R3) := by
  classical
  intro localFace
  have atTime : f t ∈ convexHull ℝ (s:Set R3) := (show t ∈ {u | f u ∈ convexHull ℝ (s:Set R3)} from mem_of_mem_nhds localFace)
  have sidePt := coarse_side_of_skeleton face (off _ (Ioo_subset_Icc_self ht)) atTime skeleton
  obtain ⟨u,us,v,vs,ne,inseg⟩ := sidePt
  obtain ⟨E,leE,sE⟩ := mark {u,v} (K.down_closed face (Finset.insert_subset_iff.mpr ⟨us,Finset.singleton_subset_iff.mpr vs⟩) (by simp))
  rw [Finset.coe_insert,Finset.coe_singleton,convexHull_pair] at sE
  have lev := level t (Ioo_subset_Icc_self ht)
  have notv : f t ∉ B.vertices := fun h => reg _ h lev
  obtain ⟨u',v',edge,pos⟩ := fine_edge_on_segment leE sE.subset (sE.symm ▸ inseg) notv
  obtain ⟨e,ft,_⟩ := LevelEdge.point_on_boundary_edge aff reg (leE edge) pos lev
  obtain ⟨J,leJ,sJ⟩ := mark s face
  obtain ⟨d,hd,hit⟩ := J.mem_space_iff.mp (sJ.symm ▸ atTime)
  have ep := e.vertices_of_incident aff reg (leJ hd) (ft ▸ hit)
  let a : LevelEdge J q c := ⟨e.low,e.high,e.below,e.above,J.down_closed hd (Finset.insert_subset_iff.mpr ⟨ep.1,Finset.singleton_subset_iff.mpr ep.2⟩) (by simp)⟩
  have atEdge : f t = a.point := ft
  have fj : J.faces.Finite := fin.subset leJ
  have aj : AffineOnMesh J q := fun v hv => aff v (leJ hv)
  have rj : ∀ z ∈ J.vertices, q z ≠ c := fun z hz => reg z (leJ hz)
  obtain ⟨T⟩ := triangle_sheet card (K.indep face)
  have rim := (T.on_frontier atTime).mpr ⟨u,us,v,vs,ne,inseg⟩
  rw [atEdge] at rim
  have one := T.one_page_at_rim J fj sJ.subset a aj rj rim
  have patch : ∃ z, ∀ᶠ y in 𝓝 a.point, y ∈ J.space → q y = c → y ∈ segment ℝ a.point z := by
    by_cases exist : (thirds J a.low a.high).Nonempty
    · obtain ⟨w,hw⟩ := exist
      exact a.one_side_segment fj aj rj hw one
    · exact ⟨_,a.no_page_segment fj aj rj exist⟩
  obtain ⟨z,near⟩ := patch
  rw [← atEdge] at near
  apply no_two_sides_in_segment con inj ht z
  filter_upwards [con.continuousAt.tendsto.eventually near,localFace,Ioo_mem_nhds ht.1 ht.2] with v h here hi
  exact h (sJ.symm ▸ here) (level _ (Ioo_subset_Icc_self hi))

/-- The measured simple crosscut, cut into its physical coarse triangles,
without any external transversality assumptions. -/
theorem face_gaps_of_refinement {K B : Mesh} (coarse : K.faces.Finite) (dim : ∀ s ∈ K.faces, s.card ≤ 3)
    (fine : B.faces.Finite)
    (mark : ∀ s ∈ K.faces, ∃ J : Mesh, J ≤ B ∧ J.space = convexHull ℝ (s : Set R3))
    {q : R3 → ℝ} {c : ℝ} (aff : AffineOnMesh B q) (reg : ∀ z ∈ B.vertices, q z ≠ c)
    {f : ℝ → R3} (con : Continuous f) (inj : InjOn f (Icc 0 1)) (inside : MapsTo f (Icc 0 1) K.space)
    (level : ∀ u ∈ Icc (0:ℝ) 1, q (f u) = c) (off : ∀ u ∈ Icc (0:ℝ) 1, f u ∉ K.vertices) :
    Nonempty (FaceGaps K f) := by
  have sub : (Ioo (0:ℝ) 1 ∩ f ⁻¹' edgeSkeleton K) ⊆ Icc 0 1 ∩ f ⁻¹' edgeSkeleton B := by
    rintro x ⟨tx,u,v,h,pt⟩
    obtain ⟨J,le,sJ⟩ := mark _ h
    rw [Finset.coe_insert,Finset.coe_singleton,convexHull_pair] at sJ
    obtain ⟨p,q,edge,seg⟩ := fine_edge_on_segment le sJ.subset (sJ.symm ▸ pt)
      (fun hz => reg _ hz (level _ (Ioo_subset_Icc_self tx)))
    exact ⟨Ioo_subset_Icc_self tx,p,q,le edge,seg⟩
  have finite := finite_seam_parameters fine aff reg inj (show MapsTo f (Icc 0 1) (q ⁻¹' {c}) from level)
    (Subset.rfl (s := edgeSkeleton B))
  exact subdivide_crosscut coarse dim con inj inside (finite.subset sub)
    (fun _ t sk _ sf cd => switches_marked_triangles fine mark aff reg con inj level off t sk sf cd)

end Submission.Obl.Piccirillo__rankOneOfSliceBraid.LinkStraightening.Axis
