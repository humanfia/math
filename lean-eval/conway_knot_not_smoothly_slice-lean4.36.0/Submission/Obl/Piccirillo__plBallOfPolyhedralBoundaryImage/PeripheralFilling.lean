-- Adapted from o088, Piccirillo__plApproximationOnOpenSet/PeripheralFilling.lean.
import Submission.Obl.Piccirillo__plBallOfPolyhedralBoundaryImage.PeripheralCylinder
import Submission.Obl.Piccirillo__plBallOfPolyhedralBoundaryImage.ReheightHistory

/-! Recognition and filling of a surviving peripheral circle in an exterior
product chart. Only inclusion of its cylinder in the original surface is needed. -/

open Set LeanEval.KnotTheory
open Submission.Obl.Piccirillo__collarTriangulatedRegion
open Submission.Obl.Piccirillo__collarTriangulatedRegion.Moise

namespace Submission.Obl.Piccirillo__plBallOfPolyhedralBoundaryImage.Slicing

theorem PolygonSection.image {ι : Type*} {V : Set SlicePlane} {P : ι → PolygonalCircle}
    (sec : PolygonSection V P) (p : SlicePlane ≃ₜ SlicePlane) (hp : Formulas p) :
    ∃ Q : ι → PolygonalCircle, PolygonSection (p '' V) Q := by
  obtain ⟨L,hL⟩ := hp
  choose Q hQ using fun i => polygon_image_of_formulas (P i) p.continuous.continuousOn
    p.injective.injOn L (fun x _ => hL x)
  refine ⟨Q,fun i j hij => ?_,?_⟩
  · change Disjoint (Q i).carrier (Q j).carrier
    rw [hQ i,hQ j]
    exact disjoint_left.mpr fun _ ⟨v,hv,he⟩ ⟨w,hw,hw'⟩ =>
      disjoint_left.mp (sec.disjoint hij) hv (p.injective (he.trans hw'.symm) ▸ hw)
  · rw [sec.cover,image_iUnion]
    exact iUnion_congr (fun i => (hQ i).symm)

theorem regular_image_polygons (B : Mesh) (hb : B.faces.Finite) (hT : SurfaceTriangles B)
    [ChartedSpace SlicePlane B.space] (q r : Frame) (G : R3 ≃ₜ R3) (hG : AffineCharts G)
    (hz : ∀ x, height r (G x) = height q x) (t : ℝ) (ht : Regular B (height q) t) :
    ∃ (ι : Type) (_ : Finite ι) (P : ι → PolygonalCircle),
      PolygonSection ((level r t) ⁻¹' (G '' B.space)) P := by
  obtain ⟨ι,hι,P,hd,hp⟩ := regular_mesh_polygons B hb hT q t ht
  let p := level_map q r G hz t
  have orig : PolygonSection ((level q t) ⁻¹' B.space) P := ⟨hd,hp⟩
  obtain ⟨Q,hQ⟩ := orig.image p (level_map_formulas hz hG t).forward
  have eq : (level r t) ⁻¹' (G '' B.space) = p '' ((level q t) ⁻¹' B.space) := by
    ext y
    obtain ⟨w,rfl⟩ := p.surjective y
    have he : level r t (p w) = G (level q t w) := level_flatten r ((hz _).trans (height_level q t w))
    rw [mem_preimage,he,G.injective.mem_set_image,p.injective.mem_set_image,mem_preimage]
  exact ⟨ι,hι,Q,eq.symm ▸ hQ⟩

/-- In any exterior product chart, one complete cylinder of original surface
through the slab and one surviving point on it at the central height suffice.
The rest of the original surface may contain singular sections. -/
theorem fill_peripheral {s : AffineBasis (Fin 4) ℝ R3} {B : Mesh}
    (hb : B.faces.Finite) (hT : SurfaceTriangles B) [ChartedSpace SlicePlane B.space]
    {S : Set R3} (hm : Marked s S) {q : Frame} (h : CutHistory q B.space S)
    (hav : Disjoint (Prod.fst '' h.caps) (height q '' B.vertices))
    (r : Frame) (G : R3 ≃ₜ R3) (hG : AffineCharts G) (hz : ∀ x, height r (G x) = height q x)
    (J : PolygonalCircle) {a c b : ℝ} (hc : c ∉ Prod.fst '' h.caps)
    (hspan : ∀ x ∈ S, height q x ∈ Ioo a b)
    (cylinder : ∀ z ∈ J.carrier, ∀ t ∈ Icc a b, level r t z ∈ G '' B.space)
    (hit : ∃ z ∈ J.carrier, level r c z ∈ G '' S) : BoundsPLBall S := by
  obtain ⟨d,_,hh⟩ := h.reheight G hG (Homeomorph.refl ℝ) AffineCharts.refl hz
  have hheights : Prod.fst '' d.caps = Prod.fst '' h.caps := by simpa using hh
  have span (x : R3) (hx : x ∈ G '' S) : height r x ∈ Ioo a b := by
    obtain ⟨y,hy,rfl⟩ := hx
    exact (hz y).symm ▸ hspan y hy
  have sep (k : HorizontalDisk) (hk : k ∈ d.caps) : k.2.carrier = J.carrier ∨ Disjoint k.2.carrier J.carrier := by
    have old := hheights.subset (mem_image_of_mem Prod.fst hk)
    have reg : Regular B (height q) k.1 := fun v hv eq =>
      disjoint_left.mp hav old ⟨v,hv,eq⟩
    obtain ⟨ι,_,P,sec⟩ := regular_image_polygons B hb hT q r G hG hz k.1 reg
    obtain ⟨i,hi⟩ := d.original_circle hk sec
    obtain ⟨z,hz'⟩ := k.2.isConnected_closedRegion.nonempty
    have ht := span _ (d.face_in hk (mem_image_of_mem (level r k.1) hz'))
    rw [height_level] at ht
    obtain ⟨j,hj⟩ := sec.index_of_circle J (fun y hy => cylinder y hy _ (Ioo_subset_Icc_self ht))
    by_cases he : i = j
    · exact Or.inl (hi.trans ((congrArg (fun n => (P n).carrier) he).trans hj.symm))
    · exact Or.inr (hi.symm ▸ hj.symm ▸ sec.disjoint he)
  obtain ⟨l,u,hl,hu,hs⟩ := d.peripheral_cylinder (hm.image G hG) J (hheights.symm ▸ hc) span cylinder sep hit
  let g := r.symm.toContinuousAffineEquiv.toHomeomorph
  have he : (g.trans G.symm) '' frontier (J.closedRegion ×ˢ Icc l u) = S := by
    exact (image_image G.symm g _).symm.trans ((congrArg (G.symm '' ·) hs).trans (by
      rw [G.symm.image_eq_preimage_symm,G.symm_symm,G.injective.preimage_image]))
  exact he ▸ Prism.polygon_prism_bounds J (hl.trans hu) (g.trans G.symm)
    (hG.backward.comp (Formulas.affine r.symm.toAffineMap))

end Submission.Obl.Piccirillo__plBallOfPolyhedralBoundaryImage.Slicing
