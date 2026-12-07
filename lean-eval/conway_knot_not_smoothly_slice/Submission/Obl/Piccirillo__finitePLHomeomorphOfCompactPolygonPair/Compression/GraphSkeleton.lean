-- Adapted from this LOT tree, o014 (x0096, x0043), f1bea47, Submission/Obl/Piccirillo__vertexMovesOfTopEquivalence/GraphSkeleton.lean.
import Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.Compression.GraphAssembly

namespace Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.Compression

open Set Geometry LeanEval.KnotTheory
open Submission.Obl.Piccirillo__mapTriangleMoveThroughFinitePL

/-- The vertices and closed edges of a geometric simplicial complex. -/
def graphSkeleton (K : SimplicialComplex ℝ R3) : Set R3 :=
  K.vertices ∪ ⋃ s ∈ K.faces, ⋃ (_ : s.card = 2), convexHull ℝ (s : Set R3)

private theorem edge_contact (K : SimplicialComplex ℝ R3) {s : Finset R3} {a b : R3}
    (hs : s ∈ K.faces) (he : {a,b} ∈ K.faces) (hn : ¬ ({a,b} : Finset R3) ⊆ s) :
    convexHull ℝ (s : Set R3) ∩ side a b ⊆ {a,b} := by
  classical
  intro z hz
  have h := K.inter_subset_convexHull hs he ⟨hz.1,by simpa only [Finset.coe_insert,
    Finset.coe_singleton,convexHull_pair] using hz.2⟩
  have single {x y : R3} (hsub : (s : Set R3) ∩ ({a,b} : Finset R3) ⊆ ({x} : Set R3))
      (hy : y ∈ convexHull ℝ ((s : Set R3) ∩ ({a,b} : Finset R3))) : y = x := by
    have := convexHull_mono (𝕜 := ℝ) hsub hy
    simpa only [convexHull_singleton,mem_singleton_iff] using this
  by_cases ha : a ∈ s
  · have hb : b ∉ s := fun hb => hn (Finset.insert_subset_iff.mpr ⟨ha,Finset.singleton_subset_iff.mpr hb⟩)
    apply Or.inl (single _ h)
    rintro p ⟨hp,hpab⟩
    exact (Finset.mem_insert.mp hpab).resolve_right (fun hh => hb ((Finset.mem_singleton.mp hh) ▸ hp))
  · apply Or.inr
    apply single _ h
    rintro z ⟨hsz,hz⟩
    exact Finset.mem_singleton.mp ((Finset.mem_insert.mp hz).resolve_left (fun he => ha (he ▸ hsz)))

theorem draw_simplicial_graph (K M : SimplicialComplex ℝ R3) (inc : M ≤ K)
    (hK : K.faces.Finite) (hm : M.space ⊆ graphSkeleton K)
    {f : R3 → R3} (hi : InjOn f (M.space ∪ K.vertices)) (hd : SegmentDrawing f M.space)
    (V : Finset R3 → Set R3) (targets : ∀ s ∈ K.faces, s.card = 2 → s ∉ M.faces →
      IsOpen (V s) ∧ Convex ℝ (V s) ∧ ∀ p ∈ s, f p ∈ V s) :
    ∃ g : R3 → R3, EqOn g f (M.space ∪ K.vertices) ∧ InjOn g (graphSkeleton K) ∧
      SegmentDrawing g (graphSkeleton K) ∧
      ∀ s ∈ K.faces, s.card = 2 → s ∉ M.faces → MapsTo g (convexHull ℝ (s : Set R3)) (V s) := by
  classical
  let J : Set (Finset R3) := {s | s ∈ K.faces ∧ s.card = 2 ∧ s ∉ M.faces}
  have hJ := hK.subset (show J ⊆ K.faces from fun _ h => h.1)
  let := hJ.fintype
  choose a b hn rep using fun j : J => Finset.card_eq_two.mp j.property.2.1
  let pair (j : J) := (a j,b j)
  let E := Finset.univ.image pair
  let S := M.space ∪ K.vertices
  have hv : K.vertices.Finite := by
    rw [K.vertices_eq]
    exact hK.biUnion fun s _ => s.finite_toSet
  have base : SegmentDrawing f S := hd.union (segmentDrawing_of_finite f hv)
  have endpoints (j : J) : a j ∈ K.vertices ∧ b j ∈ K.vertices := by
    have fac := j.property.1
    rw [rep j] at fac
    exact ⟨K.down_closed fac (by simp) (by simp),K.down_closed fac (by simp) (by simp)⟩
  have hull (j : J) : convexHull ℝ (j.val : Set R3) = side (a j) (b j) := by
    rw [rep j]
    simp [convexHull_pair,side]
  have cover : S ∪ segmentUnion E = graphSkeleton K := by
    apply Subset.antisymm
    · apply union_subset (union_subset hm subset_union_left)
      rintro x hx
      obtain ⟨e,he,hx⟩ := mem_iUnion₂.mp hx
      obtain ⟨j,_,rfl⟩ := Finset.mem_image.mp he
      exact Or.inr (mem_iUnion₂.mpr ⟨j.val,j.property.1,mem_iUnion.mpr ⟨j.property.2.1,(hull j).symm ▸ hx⟩⟩)
    · rintro x (hx|hx)
      · exact Or.inl (Or.inr hx)
      · obtain ⟨s,hs,hc⟩ := mem_iUnion₂.mp hx
        obtain ⟨hn,hx⟩ := mem_iUnion.mp hc
        by_cases hM : s ∈ M.faces
        · exact Or.inl (Or.inl (M.convexHull_subset_space hM hx))
        · let j : J := ⟨s,hs,hn,hM⟩
          exact Or.inr (mem_iUnion₂.mpr ⟨pair j,Finset.mem_image_of_mem pair (Finset.mem_univ _),hull j ▸ hx⟩)
  let W (e : R3 × R3) := V {e.1,e.2}
  have hW (j : J) : W (pair j) = V j.val := congrArg V (rep j).symm
  obtain ⟨g,hg,ginj,dg,gv⟩ := draw_graph_edges base hi E (by
    intro e he
    obtain ⟨j,_,rfl⟩ := Finset.mem_image.mp he
    exact ⟨hn j,Or.inr (endpoints j).1,Or.inr (endpoints j).2⟩) (by
    intro e he
    obtain ⟨j,_,rfl⟩ := Finset.mem_image.mp he
    rintro x ⟨hx,hedge⟩
    rcases hx with hx|hx
    · obtain ⟨s,hs,hx⟩ := M.mem_space_iff.mp hx
      apply edge_contact K (inc hs) (rep j ▸ j.property.1) _ ⟨hx,hedge⟩
      intro hs'
      exact j.property.2.2 (M.down_closed hs ((rep j).symm ▸ hs') (K.nonempty_of_mem_faces j.property.1))
    · have hxj := (K.vertex_mem_convexHull_iff hx j.property.1).mp ((hull j).symm ▸ hedge)
      change x = a j ∨ x = b j
      simpa only [rep j,Finset.mem_insert,Finset.mem_singleton] using hxj) (by
    intro e he d he' hne
    obtain ⟨j,_,rfl⟩ := Finset.mem_image.mp he
    obtain ⟨k,_,rfl⟩ := Finset.mem_image.mp he'
    apply (hull k) ▸ edge_contact K k.property.1 (rep j ▸ j.property.1) ?_
    intro hsub
    have sub : j.val ⊆ k.val := (rep j).symm ▸ hsub
    have eq := Finset.eq_of_subset_of_card_le sub (by rw [j.property.2.1,k.property.2.1])
    exact hne (congrArg pair (Subtype.ext eq.symm))) W (by
    intro e he
    obtain ⟨j,_,rfl⟩ := Finset.mem_image.mp he
    obtain ⟨ho,hc,hp⟩ := targets j.val j.property.1 j.property.2.1 j.property.2.2
    rw [hW]
    exact ⟨ho,hc,hp _ (rep j ▸ Finset.mem_insert_self ..),hp _ (rep j ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self _))⟩)
  refine ⟨g,hg,cover ▸ ginj,cover ▸ dg,?_⟩
  intro s hs hc hnot
  let j : J := ⟨s,hs,hc,hnot⟩
  exact (hull j).symm ▸ hW j ▸ gv (pair j) (Finset.mem_image_of_mem pair (Finset.mem_univ _))

end Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.Compression
