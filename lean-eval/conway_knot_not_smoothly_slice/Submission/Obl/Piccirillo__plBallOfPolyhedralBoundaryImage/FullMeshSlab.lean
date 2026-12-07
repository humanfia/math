-- Adapted from o088, Piccirillo__plApproximationOnOpenSet/FullMeshSlab.lean.
import Submission.Obl.Piccirillo__plBallOfPolyhedralBoundaryImage.MarkedMeshSlab
import Submission.Obl.Piccirillo__plBallOfPolyhedralBoundaryImage.FiniteSkeleton

open Set Geometry LeanEval.KnotTheory
open Submission.Obl.Piccirillo__collarTriangulatedRegion
open Submission.Obl.Piccirillo__plBallOfPolyhedralBoundaryImage.Slicing
namespace Submission.Obl.Piccirillo__plBallOfPolyhedralBoundaryImage.Slab

/-- Membership in a subface of a simplex is determined by membership in the
simplex and in the facets opposite its missing vertices. -/
private theorem mem_deleted_face {t : Finset R3} (hi : AffineIndependent ℝ ((↑) : t → R3))
    (u : Finset R3) (x : R3) :
    x ∈ faceHull (t \ u) ↔ x ∈ faceHull t ∧ ∀ a ∈ u, x ∈ faceHull (t.erase a) := by
  classical
  induction u using Finset.induction_on with
  | empty => simp
  | insert a u ha ih =>
    have eint : (t \ u) ∩ t.erase a = (t \ u).erase a := by
      rw [Finset.inter_erase, Finset.inter_eq_left.mpr Finset.sdiff_subset]
    have eh : faceHull ((t \ u).erase a) = faceHull (t \ u) ∩ faceHull (t.erase a) := by
      simpa only [faceHull, ← Finset.coe_inter, eint] using
        hi.convexHull_inter (Finset.sdiff_subset (s := t) (t := u)) (Finset.erase_subset a t)
    rw [Finset.sdiff_insert,eh,mem_inter_iff,ih]
    simp only [Finset.forall_mem_insert]
    tauto

/-- A single height-preserving ambient PL chart is a product on every
individual closed simplex of a regular closed mesh, in all dimensions. -/
theorem regular_full_mesh_slab (B : Mesh) (Q : R3 ≃ᵃ[ℝ] Space) (hB : B.faces.Finite)
    (hreg : closure (interior B.space) = B.space)
    (h : AvoidsVertices B (AffineMap.snd.comp Q.toAffineMap)) :
    ∃ F : Space ≃ₜ R3, AffineCharts F ∧ (∀ p, (Q (F p)).2 = p.2) ∧
      (∀ v, F (v,0) = Q.symm (v,0)) ∧
      ∀ s ∈ B.faces, ∀ (v : ModelPlane) (z : ℝ), z ∈ Icc 0 1 →
        (F (v,z) ∈ faceHull s ↔ Q.symm (v,0) ∈ faceHull s) := by
  classical
  obtain ⟨F,hF,hz,h0,htri⟩ := regular_marked_triangles B Q hB h
  refine ⟨F,hF,hz,h0,?_⟩
  have facet {t : Finset R3} (ht : t ∈ B.faces) (h4 : t.card = 4) {a : R3} (ha : a ∈ t) :
      ∀ v z, z ∈ Icc (0:ℝ) 1 → (F (v,z) ∈ faceHull (t.erase a) ↔ Q.symm (v,0) ∈ faceHull (t.erase a)) := by
    have hc : (t.erase a).card = 3 := by rw [Finset.card_erase_of_mem ha,h4]
    exact htri _ (B.down_closed ht (Finset.erase_subset _ _) (Finset.card_pos.mp (by omega))) hc
  have tetra {t : Finset R3} (ht : t ∈ B.faces) (h4 : t.card = 4) :
      ∀ v z, z ∈ Icc (0:ℝ) 1 → (F (v,z) ∈ faceHull t ↔ Q.symm (v,0) ∈ faceHull t) := by
    apply solid_in_coordinates F Q h0 (faceHull_compact t).isClosed
    intro v z hI
    rw [← faceRim_eq_frontier h4 (B.indep ht)]
    simp only [faceRim,mem_iUnion,exists_prop]
    exact exists_congr fun a => and_congr_right fun ha => facet ht h4 ha v z hI
  have subface {t s : Finset R3} (ht : t ∈ B.faces) (h4 : t.card = 4) (hs : s ⊆ t)
      (v : ModelPlane) (z : ℝ) (hI : z ∈ Icc 0 1) :
      F (v,z) ∈ faceHull s ↔ Q.symm (v,0) ∈ faceHull s := by
    have test (x : R3) := mem_deleted_face (B.indep ht) (t \ s) x
    simp only [Finset.sdiff_sdiff_eq_self hs] at test
    rw [test,test]
    exact and_congr (tetra ht h4 v z hI) (forall_congr' fun a => forall_congr' fun ha =>
      facet ht h4 (Finset.mem_sdiff.mp ha).1 v z hI)
  obtain ⟨T,hcover,hT,_⟩ := full_tetrahedral_mesh B hB hreg
  intro s hs v z hI
  have test (x : R3) : x ∈ faceHull s ↔ ∃ t ∈ B.faces, t.card = 4 ∧ x ∈ faceHull (s ∩ t) := by
    constructor
    · intro hx
      have hxB := B.convexHull_subset_space hs hx
      rw [← hcover,mem_iUnion₂] at hxB
      obtain ⟨q,hq,hxq⟩ := hxB
      obtain ⟨_,t,ht,h4,hqt⟩ := hT q hq
      have hxt : x ∈ faceHull t := by
        change x ∈ convexHull ℝ (range q) at hxq
        simpa only [faceHull,hqt] using hxq
      exact ⟨t,ht,h4,by simpa only [faceHull,Finset.coe_inter] using B.inter_subset_convexHull hs ht ⟨hx,hxt⟩⟩
    · rintro ⟨t,_,_,hx⟩
      exact convexHull_mono (Finset.coe_subset.mpr (Finset.inter_subset_left : s ∩ t ⊆ s)) hx
  rw [test,test]
  exact exists_congr fun t => and_congr_right fun ht => and_congr_right fun h4 =>
    subface ht h4 Finset.inter_subset_right v z hI

/-- A simultaneous chart for the realizations of all subcomplexes. -/
theorem regular_subcomplex_slab (B : Mesh) (Q : R3 ≃ᵃ[ℝ] Space) (hB : B.faces.Finite)
    (hreg : closure (interior B.space) = B.space)
    (h : AvoidsVertices B (AffineMap.snd.comp Q.toAffineMap)) :
    ∃ F : Space ≃ₜ R3, AffineCharts F ∧ (∀ p, (Q (F p)).2 = p.2) ∧
      (∀ v, F (v,0) = Q.symm (v,0)) ∧
      ∀ K : Mesh, K ≤ B → ∀ (v : ModelPlane) (z : ℝ), z ∈ Icc 0 1 →
        (F (v,z) ∈ K.space ↔ Q.symm (v,0) ∈ K.space) := by
  obtain ⟨F,hF,hz,h0,hs⟩ := regular_full_mesh_slab B Q hB hreg h
  refine ⟨F,hF,hz,h0,fun K hKB v z hI => ?_⟩
  rw [SimplicialComplex.mem_space_iff,SimplicialComplex.mem_space_iff]
  exact exists_congr fun s => and_congr_right fun hK => hs s (hKB hK) v z hI

end Submission.Obl.Piccirillo__plBallOfPolyhedralBoundaryImage.Slab
