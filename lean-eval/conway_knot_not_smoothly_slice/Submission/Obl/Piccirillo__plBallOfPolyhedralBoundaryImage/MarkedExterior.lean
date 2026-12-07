-- Adapted from o088, Piccirillo__plApproximationOnOpenSet/MarkedExterior.lean.
import Submission.Obl.Piccirillo__plBallOfPolyhedralBoundaryImage.SlabBands
import Submission.Obl.Piccirillo__plBallOfPolyhedralBoundaryImage.GenericHeight
import Submission.Lib.PolyhedralRegions.Polytopes

open Set Filter Metric Geometry LeanEval.KnotTheory
open scoped Topology
open Submission.Lib.AffineArrangement Submission.Lib.PolyhedralRegions
open Submission.Obl.Piccirillo__collarTriangulatedRegion
open Submission.Obl.Piccirillo__plBallOfPolyhedralBoundaryImage.Slicing
namespace Submission.Obl.Piccirillo__plBallOfPolyhedralBoundaryImage.Slab

/-- Triangulate all the marked subsets of a bounded polyhedral region in
one arrangement. The region can have an inner boundary. -/
theorem marked_region_mesh {ι : Type*} [Finite ι] {D : Set R3}
    (hD : Bornology.IsBounded D) (hd : HasCutPlanes D)
    (X : ι → Set R3) (hX : ∀ i, HasCutPlanes (X i)) :
    ∃ B : Mesh, B.faces.Finite ∧ B.space = D ∧
      ∀ i, ∃ K : Mesh, K ≤ B ∧ K.space = X i ∩ D := by
  classical
  obtain ⟨W,hW⟩ := hd
  obtain ⟨F,hF⟩ := HasCutPlanes.finite_family X hX
  let A := ofForms (W ∪ F)
  have hWA : W ⊆ A.forms := fun _ w => mem_ofForms (Finset.mem_union_left F w)
  have hFA : F ⊆ A.forms := fun _ f => mem_ofForms (Finset.mem_union_right W f)
  have hR := hW A hWA
  refine ⟨complex A D,faces_finite _ _,space_eq_of_cells hD hR,fun i => ?_⟩
  refine ⟨complex A (X i ∩ D),?_,space_eq_of_cells (hD.subset inter_subset_right) ((hF A hFA i).inter hR)⟩
  rintro s ⟨hn,hchain,x,hx,hsub⟩
  exact ⟨hn,hchain,x,hx.2,hsub⟩

private theorem misses_window {E : Set ℝ} (hE : E.Finite) {c : ℝ} (hc : c ∉ E) :
    ∃ r : ℝ, 0 < r ∧ Disjoint E (Icc (c-r) (c+r)) := by
  obtain ⟨d,hd,hball⟩ := Metric.mem_nhds_iff.mp (hE.isClosed.isOpen_compl.mem_nhds hc)
  refine ⟨d/2,by positivity,disjoint_left.mpr fun x hx hI => ?_⟩
  apply hball (a := x) _ hx
  rw [Metric.mem_ball,Real.dist_eq,abs_lt]
  exact ⟨by linarith [hI.1],by linarith [hI.2]⟩

/-- Choose one height direction for all critical points after choosing their
punctured neighborhoods and the markings. Over each resulting guarded band,
one ambient PL chart simultaneously straightens the entire exterior and
the restriction of every marking to the exterior. -/
theorem marked_exterior_bands {ι : Type*} [Finite ι] {V : Set R3} (hV : V.Finite)
    (D : V → Set R3) (X : V → ι → Set R3) (hD : ∀ v, Bornology.IsBounded (D v))
    (hreg : ∀ v, closure (interior (D v)) = D v) (hcuts : ∀ v, HasCutPlanes (D v))
    (hX : ∀ v i, HasCutPlanes (X v i)) (hole : ∀ v : V, v.val ∉ D v) :
    ∃ q : R3 ≃ᵃ[ℝ] Space, InjOn (fun x => (q x).2) V ∧
      ∀ v : V, ∃ r : ℝ, 0 < r ∧
        ∀ c ∈ Icc ((q v).2-r) ((q v).2+r), ∃ G : Space ≃ₜ R3, AffineCharts G ∧
          (∀ p, (q (G p)).2 = p.2) ∧ (∀ w, G (w,c) = q.symm (w,c)) ∧
          ∀ (w : ModelPlane) (t : ℝ), t ∈ Icc ((q v).2-r) ((q v).2+r) →
            (G (w,t) ∈ D v ↔ q.symm (w,c) ∈ D v) ∧
            ∀ i, (G (w,t) ∈ X v i ∩ D v ↔ q.symm (w,c) ∈ X v i ∩ D v) := by
  classical
  let _ := hV.to_subtype
  choose B hB heq marks using fun v => marked_region_mesh (hD v) (hcuts v) (X v) (hX v)
  let W := V ∪ ⋃ v : V, (B v).vertices
  have hf (v : V) : (B v).vertices.Finite := Submission.Lib.EdgeCirclePolygon.finite_vertices (hB v)
  have hW : W.Finite := hV.union (finite_iUnion hf)
  obtain ⟨e,he⟩ := separating_height hW
  let q := (e.trans Pyramid.pack.symm).toAffineEquiv
  let l (x : R3) := (q x).2
  have hinj : InjOn l W := he
  refine ⟨q,hinj.mono subset_union_left,fun v => ?_⟩
  have hgap : l v ∉ l '' (B v).vertices := by
    rintro ⟨u,hu,heq'⟩
    have hm : u ∈ W := Or.inr (mem_iUnion.mpr ⟨v,hu⟩)
    have eq := hinj hm (Or.inl v.2) heq'
    exact hole v (heq v ▸ (B v).vertices_subset_space (eq ▸ hu))
  obtain ⟨r,hr,hd⟩ := misses_window ((hf v).image l) hgap
  refine ⟨r,hr,fun c hc => ?_⟩
  have reg : closure (interior (B v).space) = (B v).space := by rw [heq,hreg]
  obtain ⟨G,hG,hz,hfix,hh⟩ := subcomplex_band (B v) q (hB v) reg
    (a := l v - r) (b := l v + r) (by linarith) hc
    (fun x hx => disjoint_left.mp hd (mem_image_of_mem l hx))
  refine ⟨G,hG,hz,hfix,fun w t ht => ⟨?_,fun i => ?_⟩⟩
  · rw [← heq v]
    exact hh (B v) le_rfl w t ht
  · obtain ⟨K,hK,hKi⟩ := marks v i
    rw [← hKi]
    exact hh K hK w t ht

end Submission.Obl.Piccirillo__plBallOfPolyhedralBoundaryImage.Slab
