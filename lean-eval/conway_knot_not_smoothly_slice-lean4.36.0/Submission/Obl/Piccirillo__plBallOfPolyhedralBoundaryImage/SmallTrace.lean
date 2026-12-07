-- Adapted from o088, Piccirillo__plApproximationOnOpenSet/SmallTrace.lean.
-- Adapted from this LOT tree, o061/x0175, SmallTrace.lean at d928aaa.
import Submission.Obl.Piccirillo__plBallOfPolyhedralBoundaryImage.VertexMotion
import Submission.Obl.Piccirillo__plBallOfPolyhedralBoundaryImage.SphereMesh
import Submission.Obl.Piccirillo__collarTriangulatedRegion.Formulas
import Submission.Lib.EdgeCirclePolygon.EdgeArcs
import Submission.Lib.BoundaryTransport

namespace Submission.Obl.Piccirillo__plBallOfPolyhedralBoundaryImage

open Set Geometry LeanEval.KnotTheory Submission.Lib.PolyhedralPairs Submission.Lib.PolyhedralRegions
open Submission.Obl.Piccirillo__collarTriangulatedRegion
open Submission.Lib.AffineArrangement Submission.Lib.BoundaryTransport

private theorem selection_of_mesh (G : R3 ≃ₜ R3) (K : SimplicialComplex ℝ R3)
    (hK : K.faces.Finite) (hfix : EqOn G id K.spaceᶜ)
    (ha : ∀ s ∈ K.faces, ∃ A : R3 →ᵃ[ℝ] R3, EqOn G A (convexHull ℝ (s : Set R3))) :
    Formulas G := by
  classical
  let := hK.fintype
  choose L hL using fun s : K.faces => ha s.val s.property
  refine ⟨insert (AffineMap.id ℝ R3) (Finset.univ.image L), fun x => ?_⟩
  by_cases hx : x ∈ K.space
  · obtain ⟨s, hs, hy⟩ := SimplicialComplex.mem_space_iff.mp hx
    let t : K.faces := ⟨s, hs⟩
    exact ⟨L t, Finset.mem_insert_of_mem (Finset.mem_image_of_mem L (Finset.mem_univ _)), hL t hy⟩
  · exact ⟨_, Finset.mem_insert_self .., hfix hx⟩

/-- A sufficiently small affine motion on each member of a finite polyhedral
family inside a tetrahedron extends to an ambient PL homeomorphism. Smallness
is tested at a finite set of points that depends only on the source family. -/
theorem extend_small_trace_preserving (b : AffineBasis (Fin 4) ℝ R3) {ι : Type*} [Finite ι]
    (l : R3 →ᵃ[ℝ] ℝ) (P : ι → Set R3) (hcut : ∀ i, HasCutPlanes (P i)) (hin : ⋃ i, P i ⊆ interior (solid b)) :
    ∃ V : Finset R3, (V : Set R3) ⊆ ⋃ i, P i ∧
      ∃ ε : ℝ, 0 < ε ∧ ∀ f : R3 → R3, (∀ q ∈ V, dist (f q) q ≤ ε) →
        (∀ q ∈ V, l (f q) = l q) →
        (∀ i, ∃ L : R3 →ᵃ[ℝ] R3, EqOn f L (P i)) →
        ∃ G : R3 ≃ₜ R3, EqOn G id (interior (solid b))ᶜ ∧ EqOn G f (⋃ i, P i) ∧
          (∀ x, l (G x) = l x) ∧ AffineCharts G := by
  classical
  let D := solid b
  have hD : IsCompact D := (finite_range b).isCompact_convexHull ℝ
  obtain ⟨F, hF⟩ := HasCutPlanes.finite_family P hcut
  let F' := Finset.univ.image b.coord
  have hF' (A : Arrangement) (h : F' ⊆ A.forms) : IsUnionOfCells A (frontier D) :=
    tetrahedron_frontier_cells b A (fun i => h (Finset.mem_image_of_mem _ (Finset.mem_univ i)))
  let T := ofForms (F ∪ F')
  have hc := hF T (fun _ h => mem_ofForms (Finset.mem_union_left _ h))
  have hcD := hF' T (fun _ h => mem_ofForms (Finset.mem_union_right _ h))
  obtain ⟨hk, hb, hbk⟩ := triangulate_closed_region hD hcD
  let K := complex T D
  have hKD : K.space = D := hk
  have hK := faces_finite T D
  have hverts := Submission.Lib.EdgeCirclePolygon.finite_vertices (E := K) hK
  let V := hverts.toFinset.filter (fun x => x ∈ ⋃ i, P i)
  have hV {x : R3} : x ∈ V ↔ x ∈ K.vertices ∧ x ∈ ⋃ i, P i := by simp [V]
  have hVin : (V : Set R3) ⊆ ⋃ i, P i := fun _ h => (hV.mp h).2
  obtain ⟨ε, hε, hsmall⟩ := small_vertex_motion K (complex T (frontier D)) hK hbk
    (hKD.symm ▸ hb) V (hKD.symm ▸ hVin.trans hin)
  refine ⟨V, hVin, ε, hε, fun f hdisp hl hform => ?_⟩
  obtain ⟨G, hfix, ha⟩ := hsmall (fun q => f q - q) (fun q h => dist_eq_norm (f q) q ▸ hdisp q h)
  have he : EqOn G f (⋃ i, P i) := by
    intro x hx
    obtain ⟨i, hi⟩ := mem_iUnion.mp hx
    have hPi : P i ⊆ D := (subset_iUnion P i).trans (hin.trans interior_subset)
    have hiK := space_eq_of_cells (hD.isBounded.subset hPi) (hc i)
    obtain ⟨s, hs, hx⟩ := SimplicialComplex.mem_space_iff.mp (hiK.symm ▸ hi)
    obtain ⟨z, hz, hcell⟩ := hull_subset_cell_of_face hs
    have hsP := hcell.trans (hc i z hz)
    have hsK : s ∈ K.faces := by
      obtain ⟨hne, hchain, z, hz, hsub⟩ := hs
      exact ⟨hne, hchain, z, hPi hz, hsub⟩
    obtain ⟨A, hA, hv⟩ := ha s hsK
    obtain ⟨L, hL⟩ := hform i
    have agree : EqOn A L (s : Set R3) := by
      intro q hq
      have hqP := hsP (subset_convexHull ℝ _ hq)
      have hqV : q ∈ V := hV.mpr ⟨K.vertices_eq.symm ▸ mem_iUnion₂.mpr ⟨s, hsK, hq⟩,
        mem_iUnion.mpr ⟨i, hqP⟩⟩
      rw [hv q hq, ite_eq_left hqV, add_sub_cancel, hL hqP]
    exact (hA hx).trans ((AffineMap.eqOn_affineSpan agree (convexHull_subset_affineSpan _ hx)).trans
      (hL hi).symm)
  have hpiece (s) (hs : s ∈ K.faces) : ∃ A : R3 →ᵃ[ℝ] R3, EqOn G A (convexHull ℝ (s : Set R3)) := by
    obtain ⟨A, hA, _⟩ := ha s hs
    exact ⟨A, hA⟩
  have hout := hfix.mono (compl_subset_compl.mpr (interior_subset (s := K.space)))
  obtain ⟨J, hJ, hJK, hsymm⟩ := transport_triangulation G K hK hpiece
  have himage : G '' K.space = K.space := by
    apply compl_injective
    rw [← G.image_compl,hout.image_eq,image_id]
  have hrev : EqOn G.symm id J.spaceᶜ := by
    rw [hJK, himage]
    intro x hx
    exact G.symm_apply_eq.mpr (hout hx).symm
  have hheight (x : R3) : l (G x) = l x := by
    by_cases hx : x ∈ K.space
    · obtain ⟨s,hs,hxs⟩ := SimplicialComplex.mem_space_iff.mp hx
      obtain ⟨A,hA,hv⟩ := ha s hs
      have agree : EqOn (l.comp A) l (s : Set R3) := by
        intro p hp
        change l (A p) = l p
        rw [hv p hp]
        by_cases hpV : p ∈ V
        · simpa [hpV] using hl p hpV
        · simp [hpV]
      rw [hA hxs]
      exact AffineMap.eqOn_affineSpan agree (convexHull_subset_affineSpan _ hxs)
    · rw [hout hx,id_eq]
  rw [hKD] at hfix
  exact ⟨G,hfix,he,hheight,selection_of_mesh G K hK hout hpiece,
    selection_of_mesh G.symm J hJ hrev hsymm⟩

end Submission.Obl.Piccirillo__plBallOfPolyhedralBoundaryImage
