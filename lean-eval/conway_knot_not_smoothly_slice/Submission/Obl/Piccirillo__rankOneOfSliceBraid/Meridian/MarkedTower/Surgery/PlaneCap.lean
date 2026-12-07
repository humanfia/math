-- Adapted from this LOT tree, o156/dad7e10, Submission/Obl/Piccirillo__plDiskSpanningTetrahedronMeridian/MarkedTower/Surgery/PlaneCap.lean.
-- Adapted from o150/x0392 at 715ed45, Surgery/PlaneCap.lean.
-- Adapted from LOT o011, branch x0254, babb4d7, Submission/Obl/Piccirillo__commonFusionOfSliceBraid/Markov/Meridian/PlaneCap.lean.
import Submission.Obl.Piccirillo__plBallOfPolyhedralBoundaryImage.DiskMarkings

/-! Filling a polygonal correspondence between two marked planar rims. -/

namespace Submission.Obl.Piccirillo__rankOneOfSliceBraid.Meridian.MarkedTower.PolygonClocks.Meridian

open Set Topology
open Piccirillo__plBallOfPolyhedralBoundaryImage (DiskPlane ChartFormulas)
open Piccirillo__collarTriangulatedRegion

/-- The homeomorphism between the closed polygonal regions realizes the
specified affine formulas on the rim, including every individual parameter. -/
theorem extend_polygon_rim (J K : Moise.PolygonalCircle)
    (f : DiskPlane → DiskPlane) (hf : ContinuousOn f J.carrier) (hi : InjOn f J.carrier)
    (onto : f '' J.carrier = K.carrier) (F : Finset (DiskPlane →ᵃ[ℝ] DiskPlane))
    (hF : ∀ x ∈ J.carrier, ∃ L ∈ F, f x = L x) :
    ∃ d : J.closedRegion ≃ₜ K.closedRegion,
      (∀ x : J.closedRegion, x.val ∈ J.carrier → (d x).val = f x.val) ∧
      ChartFormulas d ∧ ChartFormulas d.symm := by
  classical
  obtain ⟨s,hs,⟨T,hT,rim,region⟩,_⟩ := K.polygonal_schoenflies_rel univ isOpen_univ (subset_univ _)
  let g := s ∘ f
  obtain ⟨G,hG⟩ := hs.forward
  have formulas (x : DiskPlane) (hx : x ∈ J.carrier) :
      ∃ L ∈ Finset.image₂ AffineMap.comp G F, g x = L x := by
    obtain ⟨A,hA,eqA⟩ := hF x hx
    obtain ⟨B,hB,eqB⟩ := hG (f x)
    exact ⟨B.comp A, Finset.mem_image₂.mpr ⟨B,hB,A,hA,rfl⟩,eqB.trans (congrArg B eqA)⟩
  have image : g '' J.carrier = frontier T := by rw [image_comp,onto,rim]
  obtain ⟨d,mark,df,di⟩ := Piccirillo__plBallOfPolyhedralBoundaryImage.mark_plane_polygon J hT g
    (s.continuous.comp_continuousOn hf) (s.injective.comp_injOn hi) image _ formulas
  let m := (s.image K.closedRegion).trans (Homeomorph.setCongr region)
  have mf : ChartFormulas m := .of_ambient hs.forward (fun _ => rfl)
  have mi : ChartFormulas m.symm := .of_ambient hs.backward (fun _ => rfl)
  refine ⟨d.trans m.symm,fun x hx => ?_,df.trans mi,mf.trans di⟩
  change s.symm (d x).val = f x.val
  rw [mark x hx]
  exact s.symm_apply_apply (f x.val)

/-- Extend the actual partner homeomorphism of two marked polygonal
double curves across their caps. Only the forward rim formulas are needed. -/
theorem extend_rim_homeomorph (J K : Moise.PolygonalCircle) (r : J.carrier ≃ₜ K.carrier)
    (affine : ChartFormulas r) :
    ∃ d : J.closedRegion ≃ₜ K.closedRegion,
      (∀ (x : J.closedRegion) (hx : x.val ∈ J.carrier), (d x).val = (r ⟨x.val,hx⟩).val) ∧
      ChartFormulas d ∧ ChartFormulas d.symm := by
  classical
  let f (x : DiskPlane) := if hx : x ∈ J.carrier then (r ⟨x,hx⟩).val else x
  have on (x : J.carrier) : f x.val = (r x).val := dite_eq_left x.property
  have cf : ContinuousOn f J.carrier := continuousOn_iff_continuous_domRestrict.mpr
    ((continuous_subtype_val.comp r.continuous).congr fun x => (on x).symm)
  have inj : InjOn f J.carrier := by
    intro x hx y hy eq
    exact congrArg Subtype.val (r.injective (Subtype.ext ((on ⟨x,hx⟩).symm.trans (eq.trans (on ⟨y,hy⟩)))))
  have onto : f '' J.carrier = K.carrier := by
    ext x
    constructor
    · rintro ⟨z,hz,rfl⟩
      exact on ⟨z,hz⟩ ▸ (r ⟨z,hz⟩).property
    · intro hx
      let z := r.symm ⟨x,hx⟩
      exact ⟨z.val,z.property,(on z).trans (congrArg Subtype.val (r.apply_symm_apply ⟨x,hx⟩))⟩
  obtain ⟨F,hF⟩ := affine
  obtain ⟨d,mark,fw,bw⟩ := extend_polygon_rim J K f cf inj onto F (fun x hx => by
    obtain ⟨L,hL,eq⟩ := hF ⟨x,hx⟩
    exact ⟨L,hL,(on ⟨x,hx⟩).trans eq⟩)
  exact ⟨d,fun x hx => (mark x hx).trans (on ⟨x.val,hx⟩),fw,bw⟩

end Submission.Obl.Piccirillo__rankOneOfSliceBraid.Meridian.MarkedTower.PolygonClocks.Meridian
