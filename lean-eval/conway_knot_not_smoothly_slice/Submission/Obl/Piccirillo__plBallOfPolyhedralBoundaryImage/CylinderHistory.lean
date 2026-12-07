-- Adapted from o088, Piccirillo__plApproximationOnOpenSet/CylinderHistory.lean.
import Submission.Obl.Piccirillo__plBallOfPolyhedralBoundaryImage.TransportCaps
import Submission.Obl.Piccirillo__plBallOfPolyhedralBoundaryImage.TerminalBand
import Submission.Obl.Piccirillo__plBallOfPolyhedralBoundaryImage.SurfaceCylinder

/-! A marked vertex-free terminal piece in a common system of cylinder coordinates. -/

open Set Filter LeanEval.KnotTheory
open scoped Topology
open Submission.Lib.PolyhedralPairs
open Submission.Obl.Piccirillo__collarTriangulatedRegion
open Submission.Obl.Piccirillo__collarTriangulatedRegion.Moise

namespace Submission.Obl.Piccirillo__plBallOfPolyhedralBoundaryImage.Slicing

/-- Transport the wall and all cap incidences at once. The supplied polygons may be
chosen from a previously fixed family of cross sections. -/
theorem CutHistory.map_disks {q r : Frame} {O S : Set R3} (h : CutHistory q O S)
    (G : R3 ≃ₜ R3) (f : h.caps → HorizontalDisk)
    (ht : Function.Injective (fun i => (f i).1))
    (hf : ∀ i, G '' i.val.face q = (f i).face r) (hr : ∀ i, G '' i.val.rim q = (f i).rim r) :
    ∃ d : CutHistory r (G '' O) (G '' S), d.wall = G '' h.wall ∧ d.caps = range f := by
  let _ : Finite h.caps := h.finite_caps.to_subtype
  refine ⟨{
    wall := G '' h.wall
    wall_closed := G.isClosedMap _ h.wall_closed
    wall_subset := image_mono h.wall_subset
    caps := range f
    finite_caps := finite_range _
    distinct_heights := ?_
    cover := ?_
    meet := ?_
    locally_original := ?_ },rfl,rfl⟩
  · rintro _ ⟨i,rfl⟩ _ ⟨j,rfl⟩ he
    exact congrArg f (ht he)
  · apply Subset.antisymm
    · rintro _ ⟨x,hx,rfl⟩
      rcases h.cover ▸ hx with hw | hp
      · exact Or.inl (mem_image_of_mem _ hw)
      · obtain ⟨a,ha,hm⟩ := mem_iUnion₂.mp hp
        let i : h.caps := ⟨a,ha⟩
        exact Or.inr (mem_iUnion₂.mpr ⟨f i,mem_range_self _,(hf i).subset (mem_image_of_mem _ hm)⟩)
    · rintro y (hw|hp)
      · exact image_mono h.wall_in hw
      · obtain ⟨_,⟨i,rfl⟩,hmem⟩ := mem_iUnion₂.mp hp
        exact image_mono (h.face_in i.2) ((hf i).symm.subset hmem)
  · rintro _ ⟨i,rfl⟩
    rw [← hf,← hr,← Set.image_inter G.injective,h.meet i.val i.2]
  · rintro _ ⟨x,hx,rfl⟩ havoid
    have old (a : HorizontalDisk) (ha : a ∈ h.caps) (hy : x ∈ a.rim q) : False :=
      havoid (f ⟨a,ha⟩) (mem_range_self _) ((hr ⟨a,ha⟩).subset (mem_image_of_mem _ hy))
    have hv : ∀ᶠ y in 𝓝 (G.symm (G x)), y ∈ h.wall ↔ y ∈ O := by
      rw [G.symm_apply_apply]
      exact h.locally_original x hx old
    simpa only [G.image_eq_preimage_symm,mem_preimage] using G.symm.continuous.continuousAt.eventually hv

/-- The level-preserving case keeps the original distinct height labels. -/
theorem CutHistory.map_caps {q r : Frame} {O S : Set R3} (h : CutHistory q O S)
    (G : R3 ≃ₜ R3) (f : h.caps → HorizontalDisk)
    (ht : ∀ i, (f i).1 = i.val.1)
    (hf : ∀ i, G '' i.val.face q = (f i).face r) (hr : ∀ i, G '' i.val.rim q = (f i).rim r) :
    ∃ d : CutHistory r (G '' O) (G '' S), d.wall = G '' h.wall ∧ d.caps = range f :=
  h.map_disks G f (fun i j he => Subtype.ext (h.distinct_heights i.2 j.2
    ((ht i).symm.trans (he.trans (ht j))))) hf hr

/-- The coordinate change keeps the marking of a surface piecewise affine. -/
theorem Marked.image {b : AffineBasis (Fin 4) ℝ R3} {S : Set R3}
    (hm : Marked b S) (G : R3 ≃ₜ R3) (hG : AffineCharts G) : Marked b (G '' S) := by
  obtain ⟨u,hu⟩ := hm
  exact ⟨u.trans (G.image S),hu.trans (.of_ambient hG.forward (fun _ => rfl))⟩

/-- One ambient PL coordinate system simultaneously straightens the original
wall throughout the terminal slab and matches every cap with a complete
cross-section polygon. The transformed history includes the exact intersections. -/
theorem normalize_vertex_free {b : AffineBasis (Fin 4) ℝ R3} {q : Frame} {B : Mesh}
    (hb : B.faces.Finite) (hT : SurfaceTriangles B) [ChartedSpace SlicePlane B.space]
    {S : Set R3} (hm : Marked b S) (h : CutHistory q B.space S)
    (hv : ∀ v ∈ B.vertices, height q v ∉ height q '' S) :
    ∃ (G : R3 ≃ₜ R3) (a b' : ℝ) (ι : Type) (_ : Finite ι) (F : ι → PolygonalCircle)
      (d : CutHistory q (G '' B.space) (G '' S)),
      AffineCharts G ∧ Marked b (G '' S) ∧ d.wall = G '' h.wall ∧ a < b' ∧
      (∀ x ∈ G '' S, height q x ∈ Ioo a b') ∧
      (∀ t ∈ Icc a b', PolygonSection ((level q t) ⁻¹' (G '' B.space)) F) ∧
      ∀ k ∈ d.caps, ∃ i, k.2 = F i := by
  classical
  obtain ⟨a,u,hau,hspan,hav⟩ := hm.vertex_free_band B hb q hv
  obtain ⟨G,hG,hheight,hsec⟩ := surface_cylinder B hb hT q hau hav
  have hra : Regular B (height q) a := fun v hv' he => hav v hv' (by rw [he]; exact left_mem_Icc.mpr hau.le)
  obtain ⟨ι,hι,F,hdis,hcov⟩ := regular_mesh_polygons B hb hT q a hra
  have stable (t : ℝ) (ht : t ∈ Icc a u) : PolygonSection ((level q t) ⁻¹' (G '' B.space)) F := by
    refine ⟨hdis,?_⟩
    exact (Set.ext (fun z => hsec z t ht)).trans hcov
  have ht (k : h.caps) : k.val.1 ∈ Icc a u := by
    obtain ⟨z,hz⟩ := k.val.2.isConnected_closedRegion.nonempty
    have hx := h.face_in k.2 (mem_image_of_mem (level q k.val.1) hz)
    have ht' := hspan _ hx
    rw [height_level] at ht'
    exact Ioo_subset_Icc_self ht'
  choose i hi hd using fun k : h.caps => h.transport_cap hheight hG k.2 (stable _ (ht k))
  let f (k : h.caps) : HorizontalDisk := (k.val.1,F (i k))
  obtain ⟨d,hw,hc⟩ := h.map_caps G f (fun _ => rfl) hd hi
  refine ⟨G,a,u,ι,hι,F,d,hG,hm.image G hG,hw,hau,?_,stable,?_⟩
  · rintro _ ⟨x,hx,rfl⟩
    exact (hheight x).symm ▸ hspan x hx
  · intro k hk
    obtain ⟨j,rfl⟩ := hc ▸ hk
    exact ⟨i j,rfl⟩

end Submission.Obl.Piccirillo__plBallOfPolyhedralBoundaryImage.Slicing
