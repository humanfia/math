-- Adapted from o088, Piccirillo__plApproximationOnOpenSet/SurfaceDisks.lean.
import Submission.Obl.Piccirillo__plBallOfPolyhedralBoundaryImage.PuncturedTetrahedron
import Submission.Obl.Piccirillo__plBallOfPolyhedralBoundaryImage.PolygonImages

open Set Topology LeanEval.KnotTheory Submission.Lib.PolyhedralPairs
open Submission.Obl.Piccirillo__collarTriangulatedRegion
open LeanEval.Topology.ClassificationOfSurfaces.Moise (IsTriangle)

namespace Submission.Obl.Piccirillo__plBallOfPolyhedralBoundaryImage
namespace SurfacePatch

variable {S : Set R3} (e : SurfacePatch S)

theorem source_subset : e.source ⊆ S := by
  obtain ⟨W,_,h⟩ := e.source_open
  exact h ▸ inter_subset_left

private abbrev relativeSource := (Subtype.val ⁻¹' e.source : Set S)

private theorem relativeSource_open : IsOpen e.relativeSource := by
  obtain ⟨W,hW,h⟩ := e.source_open
  exact (show e.relativeSource = Subtype.val ⁻¹' W by ext x; simp [relativeSource,h]).symm ▸
    hW.preimage continuous_subtype_val

private def chart : e.relativeSource ≃ₜ e.target where
  toFun x := ⟨e.toFun x.val.val,e.map_source' x.2⟩
  invFun y := ⟨⟨e.invFun y.val,e.source_subset (e.map_target' y.2)⟩,e.map_target' y.2⟩
  left_inv x := Subtype.ext (Subtype.ext (e.left_inv' x.2))
  right_inv y := Subtype.ext (e.right_inv' y.2)
  continuous_toFun := (e.continuous_forward.comp (continuous_subtype_val.comp continuous_subtype_val)).subtype_mk _
  continuous_invFun := ((e.continuous_backward.comp continuous_subtype_val).subtype_mk _).subtype_mk _

private theorem boundary_and_interior_of_open_embedding {X Y : Type*} [TopologicalSpace X]
    [TopologicalSpace Y] [T2Space Y] {f : X → Y} (hf : IsOpenEmbedding f) {K : Set X}
    (hc : IsCompact K) :
    f '' frontier K = frontier (f '' K) ∧ f '' interior K = interior (f '' K) := by
  have he : f ⁻¹' frontier (f '' K) = frontier K :=
    (hf.isOpenMap.preimage_frontier_eq_frontier_preimage hf.continuous _).trans
      (congrArg frontier (hf.injective.preimage_image K))
  have hi : f ⁻¹' interior (f '' K) = interior K :=
    (hf.isOpenMap.preimage_interior_eq_interior_preimage hf.continuous _).trans
      (congrArg interior (hf.injective.preimage_image K))
  constructor
  · rw [← he,image_preimage_eq_inter_range,inter_eq_left]
    exact (hc.image hf.continuous).isClosed.frontier_subset.trans (image_subset_range ..)
  · rw [← hi,image_preimage_eq_inter_range,inter_eq_left]
    exact interior_subset.trans (image_subset_range ..)

/-- Relative frontier and interior in the surface become the usual planar
frontier and interior of the image. Compactness excludes new limit points
at the edge of the chart. -/
theorem image_frontier_interior {K : Set R3} (hc : IsCompact K) (hin : K ⊆ e.source) :
    (fun x : S => e.toFun x.val) '' frontier (Subtype.val ⁻¹' K) = frontier (e.toFun '' K) ∧
    (fun x : S => e.toFun x.val) '' interior (Subtype.val ⁻¹' K) = interior (e.toFun '' K) := by
  let j : e.relativeSource → S := Subtype.val
  let v (x : e.relativeSource) : R3 := x.val.val
  let f (x : e.relativeSource) := e.toFun x.val.val
  let A : Set e.relativeSource := v ⁻¹' K
  have hK : v '' A = K := by
    refine (image_preimage_subset ..).antisymm fun x hx => ?_
    exact ⟨⟨⟨x,e.source_subset (hin hx)⟩,hin hx⟩,hx,rfl⟩
  have hv : IsEmbedding v := IsEmbedding.subtypeVal.comp IsEmbedding.subtypeVal
  have hA : IsCompact A := hv.isCompact_iff.mpr (hK.symm ▸ hc)
  have hj := boundary_and_interior_of_open_embedding e.relativeSource_open.isOpenEmbedding_subtypeVal hA
  have hf := boundary_and_interior_of_open_embedding
    (e.target_open.isOpenEmbedding_subtypeVal.comp e.chart.isOpenEmbedding) hA
  have hjA : j '' A = (Subtype.val ⁻¹' K : Set S) := by
    apply Set.Subset.antisymm
    · rintro x ⟨y,hy,rfl⟩
      exact hy
    · intro x hx
      let y : e.relativeSource := ⟨x,hin hx⟩
      exact ⟨y,hx,rfl⟩
  have hfA : f '' A = e.toFun '' K := by rw [← hK, image_image]
  change j '' frontier A = frontier (j '' A) ∧ j '' interior A = interior (j '' A) at hj
  change f '' frontier A = frontier (f '' A) ∧ f '' interior A = interior (f '' A) at hf
  rw [hjA] at hj
  rw [hfA] at hf
  rw [← hj.1,← hj.2,image_image,image_image]
  exact hf

/-- Postcompose a chart with a finite-affine change of plane coordinates. -/
def reparametrize (h : DiskPlane ≃ₜ DiskPlane) (hh : AffineCharts h) : SurfacePatch S where
  toFun := h ∘ e.toFun
  invFun := e.invFun ∘ h.symm
  source := e.source
  target := h.symm ⁻¹' e.target
  map_source' {x} hx := by change h.symm (h (e.toFun x)) ∈ e.target; simpa using e.map_source' hx
  map_target' {_} hy := e.map_target' hy
  left_inv' {x} hx := by change e.invFun (h.symm (h (e.toFun x))) = x; simpa using e.left_inv' hx
  right_inv' {y} hy := by change h (e.toFun (e.invFun (h.symm y))) = y; rw [e.right_inv' hy,h.apply_symm_apply]
  source_open := e.source_open
  target_open := e.target_open.preimage h.symm.continuous
  continuous_forward := h.continuous.comp e.continuous_forward
  continuous_backward := e.continuous_backward.comp h.symm.continuous
  forward_formulas := hh.forward.comp e.forward_formulas
  backward_formulas := e.backward_formulas.comp hh.backward

end SurfacePatch

/-- A proper compact region on a tetrahedral sphere whose sole boundary
is a finitely affine polygonal loop is a PL disk. Its chart extends
across the entire rim in the sphere. -/
theorem recognize_surface_disk (b : AffineBasis (Fin 4) ℝ R3) {K : Set R3}
    (hc : IsCompact K) (hK : K ⊆ frontier (solid b)) (hp : ¬ frontier (solid b) ⊆ K)
    (hne : (interior (Subtype.val ⁻¹' K : Set (frontier (solid b)))).Nonempty)
    (J : Moise.PolygonalCircle) (u : DiskPlane → R3) (hu : ContinuousOn u J.carrier)
    (hi : InjOn u J.carrier)
    (hrim : u '' J.carrier = Subtype.val '' frontier (Subtype.val ⁻¹' K : Set (frontier (solid b))))
    (F : Finset (DiskPlane →ᵃ[ℝ] R3)) (hF : ∀ x ∈ J.carrier, ∃ A ∈ F, u x = A x) :
    ∃ (e : SurfacePatch (frontier (solid b))) (C : Set DiskPlane),
      IsTriangle C ∧ K ⊆ e.source ∧ e.toFun '' K = C ∧
      (e.toFun ∘ u) '' J.carrier = frontier C := by
  classical
  obtain ⟨d,hd⟩ := tetrahedron_planar_patch b hc hK hp
  obtain ⟨hfr,hin⟩ := d.image_frontier_interior hc hd
  have heim : (d.toFun ∘ u) '' J.carrier = frontier (d.toFun '' K) := by
    rw [image_comp,hrim,image_image]; exact hfr
  have hsrc : MapsTo u J.carrier d.source := by
    intro x hx
    have h := hrim ▸ (mem_image_of_mem u hx : u x ∈ u '' J.carrier)
    obtain ⟨y,hy,he⟩ := h
    exact he ▸ hd ((hc.isClosed.preimage continuous_subtype_val).frontier_subset hy)
  obtain ⟨G,hG⟩ := d.forward_formulas
  have hGF (x) (hx : x ∈ J.carrier) : ∃ L ∈ Finset.image₂ AffineMap.comp G F,
      (d.toFun ∘ u) x = L x := by
    obtain ⟨M,hM,hm⟩ := hF x hx
    obtain ⟨N,hN,hn⟩ := hG (u x)
    exact ⟨N.comp M,Finset.mem_image₂.mpr ⟨N,hN,M,hM,rfl⟩,hn.trans (congrArg N hm)⟩
  obtain ⟨J',hJ⟩ := polygon_image_of_formulas J (d.continuous_forward.comp_continuousOn hu)
    (d.toPartialEquiv.injOn.comp hi hsrc) _ hGF
  have he := J'.eq_closedRegion_of_isCompact_frontier_eq (hc.image d.continuous_forward)
    (heim.symm.trans hJ.symm) (hin ▸ hne.image _)
  obtain ⟨m,hm,⟨C,hC,hmc,hmr⟩,_⟩ := J'.polygonal_schoenflies_rel univ isOpen_univ (subset_univ _)
  exact ⟨d.reparametrize m hm,C,hC,hd,
    (image_comp m d.toFun K).trans ((congrArg (m '' ·) he).trans hmr),by
      change (m ∘ (d.toFun ∘ u)) '' J.carrier = frontier C
      rw [image_comp,← hJ,hmc]⟩

end Submission.Obl.Piccirillo__plBallOfPolyhedralBoundaryImage
