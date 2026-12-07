-- Adapted from o088, Piccirillo__plApproximationOnOpenSet/CoreExterior.lean.
import Submission.Obl.Piccirillo__plBallOfPolyhedralBoundaryImage.MarkedExterior
import Submission.Obl.Piccirillo__plBallOfPolyhedralBoundaryImage.EnclosingTetrahedron
import Submission.Obl.Piccirillo__plBallOfPolyhedralBoundaryImage.SphereMesh

open Set Geometry LeanEval.KnotTheory
open Submission.Lib.PolyhedralPairs Submission.Lib.PolyhedralRegions
open Submission.Obl.Piccirillo__collarTriangulatedRegion
namespace Submission.Obl.Piccirillo__plBallOfPolyhedralBoundaryImage.Slab

/-- Each point on the chosen slice has constant membership on its entire
vertical fiber in the band. -/
def ProductOn (G : Space ≃ₜ R3) (q : R3 ≃ᵃ[ℝ] Space) (I : Set ℝ) (c : ℝ) (S : Set R3) : Prop :=
  ∀ (w : ModelPlane) (t : ℝ), t ∈ I → (G (w,t) ∈ S ↔ q.symm (w,c) ∈ S)

theorem ProductOn.of_frontier {G : Space ≃ₜ R3} {q : R3 ≃ᵃ[ℝ] Space} {a b c : ℝ}
    (hc : c ∈ Icc a b) (hfix : ∀ w, G (w,c) = q.symm (w,c))
    {S : Set R3} (hS : IsClosed S) (h : ProductOn G q (Icc a b) c (frontier S)) :
    ProductOn G q (Icc a b) c S := by
  let E := G ⁻¹' S
  have ha : a ∈ Icc a b := left_mem_Icc.mpr (hc.1.trans hc.2)
  have fr (v : ModelPlane) (z : ℝ) (hz : z ∈ Icc a b) :
      (v,z) ∈ frontier E ↔ (v,a) ∈ frontier E := by
    rw [← G.preimage_frontier S]
    exact (h v z hz).trans (h v a ha).symm
  have hd := membership_of_cylindrical_frontier (hS.preimage G.continuous) (hc.1.trans hc.2) fr
  intro v z hz
  rw [← hfix]
  exact (hd v z hz).trans (hd v c hc).symm

private theorem tetrahedron_cuts (b : AffineBasis (Fin 4) ℝ R3) : HasCutPlanes (frontier (solid b)) := by
  classical
  exact ⟨Finset.univ.image b.coord,fun A h => tetrahedron_frontier_cells b A (fun i =>
    h (Finset.mem_image_of_mem b.coord (Finset.mem_univ i)))⟩

private theorem regular_tetrahedron (b : AffineBasis (Fin 4) ℝ R3) : closure (interior (solid b)) = solid b :=
  ((convex_convexHull ℝ _).closure_interior_eq_closure_of_nonempty_interior
    ⟨_,b.centroid_mem_interior_convexHull⟩).trans ((finite_range b).isCompact_convexHull ℝ).isClosed.closure_eq

/-- For a preselected tetrahedral core at each vertex, one common height has
regular exterior coordinates at all vertices. They simultaneously mark the
full core, its boundary, the exterior solid, and the exterior surface. -/
theorem tetrahedron_exterior_bands {P V : Set R3} (hp : IsCompact P)
    (hfr : HasCutPlanes (frontier P)) (hV : V.Finite)
    (T : V → AffineBasis (Fin 4) ℝ R3) (hin : ∀ v : V, v.val ∈ interior (solid (T v))) :
    ∃ q : R3 ≃ᵃ[ℝ] Space, InjOn (fun x => (q x).2) V ∧
      ∀ v : V, ∃ r : ℝ, 0 < r ∧
        ∀ c ∈ Icc ((q v).2-r) ((q v).2+r), ∃ G : Space ≃ₜ R3, AffineCharts G ∧
          (∀ p, (q (G p)).2 = p.2) ∧ (∀ w, G (w,c) = q.symm (w,c)) ∧
          let pr := ProductOn G q (Icc ((q v).2-r) ((q v).2+r)) c
          pr (solid (T v)) ∧ pr (frontier (solid (T v))) ∧
          pr (P \ interior (solid (T v))) ∧ pr (frontier P \ interior (solid (T v))) := by
  classical
  let C (v : V) := solid (T v)
  have compact (b : AffineBasis (Fin 4) ℝ R3) : IsCompact (solid b) := (finite_range b).isCompact_convexHull ℝ
  choose A hA using fun v : V => compact_inside_tetrahedron (hp.union (compact (T v)))
  let D (v : V) := solid (A v) \ interior (C v)
  have outer (v : V) : C v ⊆ interior (solid (A v)) := subset_union_right.trans (hA v)
  have dc (v : V) : IsClosed (D v) := (compact (A v)).isClosed.sdiff isOpen_interior
  have reg v : closure (interior (D v)) = D v :=
    exterior_regular (regular_tetrahedron (A v)) (compact (T v)).isClosed (outer v)
  have cuts (v : V) : HasCutPlanes (D v) := by
    apply HasCutPlanes.of_frontier (dc v)
    rw [show frontier (D v) = _ from exterior_frontier (compact (A v)).isClosed (regular_tetrahedron (T v)) (outer v)]
    exact (tetrahedron_cuts (A v)).union (tetrahedron_cuts (T v))
  let X (v : V) : Fin 3 → Set R3 := ![frontier (C v),P,frontier P]
  have markers v (i : Fin 3) : HasCutPlanes (X v i) := by
    fin_cases i
    · exact tetrahedron_cuts (T v)
    · exact HasCutPlanes.of_frontier hp.isClosed hfr
    · exact hfr
  obtain ⟨q,hinj,hh⟩ := marked_exterior_bands hV D X (fun v => (compact (A v)).isBounded.subset sdiff_subset)
    reg cuts markers (fun v hv => hv.2 (hin v))
  refine ⟨q,hinj,fun v => ?_⟩
  obtain ⟨r,hr,h⟩ := hh v
  refine ⟨r,hr,fun c hc => ?_⟩
  obtain ⟨G,hG,hz,hfix,hm⟩ := h c hc
  let pr := ProductOn G q (Icc ((q v).2-r) ((q v).2+r)) c
  have sub : frontier (C v) ⊆ D v := fun x hx =>
    ⟨interior_subset (outer v ((compact (T v)).isClosed.frontier_subset hx)),hx.2⟩
  have mh (i : Fin 3) : pr (X v i ∩ D v) := fun w t ht => (hm w t ht).2 i
  have mf : pr (frontier (C v)) := by
    have he : X v 0 ∩ D v = frontier (C v) := inter_eq_left.mpr sub
    exact he ▸ mh 0
  have eext (S : Set R3) (hs : S ⊆ P) : S ∩ D v = S \ interior (C v) := by
    ext x
    exact ⟨fun h => ⟨h.1,h.2.2⟩,fun h => ⟨h.1,interior_subset (hA v (Or.inl (hs h.1))),h.2⟩⟩
  refine ⟨G,hG,hz,hfix,mf.of_frontier hc hfix (compact (T v)).isClosed,mf,?_,?_⟩
  · exact eext P Subset.rfl ▸ mh 1
  · exact eext (frontier P) hp.isClosed.frontier_subset ▸ mh 2

end Submission.Obl.Piccirillo__plBallOfPolyhedralBoundaryImage.Slab
