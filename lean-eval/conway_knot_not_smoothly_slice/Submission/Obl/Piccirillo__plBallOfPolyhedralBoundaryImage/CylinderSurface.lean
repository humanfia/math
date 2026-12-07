-- Adapted from o088, Piccirillo__plApproximationOnOpenSet/CylinderSurface.lean.
import Submission.Obl.Piccirillo__plBallOfPolyhedralBoundaryImage.DiskSection
import Submission.Obl.Piccirillo__plBallOfPolyhedralBoundaryImage.SphereFilling
import Submission.Obl.Piccirillo__plBallOfPolyhedralBoundaryImage.SurfaceOpenness

open Set Topology LeanEval.KnotTheory Submission.Lib.PolyhedralPairs
open Submission.Obl.Piccirillo__collarTriangulatedRegion
namespace Submission.Obl.Piccirillo__plBallOfPolyhedralBoundaryImage.Prism

abbrev Space := Plane × ℝ

theorem polygon_prism_frontier (J : Moise.PolygonalCircle) {a b : ℝ} (hab : a ≤ b) :
    frontier (J.closedRegion ×ˢ Icc a b) =
      J.closedRegion ×ˢ {a,b} ∪ J.carrier ×ˢ Icc a b := by
  rw [frontier_prod_eq,J.isCompact_closedRegion.isClosed.closure_eq,frontier_Icc hab,
    J.frontier_closedRegion,isClosed_Icc.closure_eq]

private theorem prism_solid_chart (J : Moise.PolygonalCircle) {a b : ℝ} (hab : a < b) :
    ∃ (s : AffineBasis (Fin 4) ℝ R3) (p : solid s ≃ₜ (J.closedRegion ×ˢ Icc a b : Set Space)),
      ChartFormulas p := by
  let Q := Pyramid.pack.symm.toAffineEquiv
  let g := Q.toContinuousAffineEquiv.toHomeomorph
  obtain ⟨t,d,hd⟩ := polygon_chart J
  let s := Pyramid.basis t
  obtain ⟨p,hp⟩ := disk_chart Q s t d hd hab
  let U := region Q J.closedRegion a b
  let e := (g.image U).trans (Homeomorph.setCongr (Q.surjective.image_preimage _))
  exact ⟨s,p.trans e,hp.trans (.of_ambient (.affine Q.toAffineMap) (fun _ => rfl))⟩

/-- The solid prism and its two-dimensional frontier transfer through any
ambient PL coordinates for the regular slab. -/
theorem polygon_prism_bounds (J : Moise.PolygonalCircle) {a b : ℝ} (hab : a < b)
    (g : Space ≃ₜ R3) (hg : Formulas g) :
    BoundsPLBall (g '' frontier (J.closedRegion ×ˢ Icc a b)) := by
  obtain ⟨s,p,hp⟩ := prism_solid_chart J hab
  let E := J.closedRegion ×ˢ Icc a b
  let k := g.image E
  exact ⟨g '' E,s,p.trans k,hp.trans (.of_ambient hg (fun _ => rfl)),(g.image_frontier E).symm⟩

theorem polygon_prism_surface (J : Moise.PolygonalCircle) {a b : ℝ} (hab : a < b) :
    Nonempty (ChartedSpace Plane (frontier (J.closedRegion ×ˢ Icc a b))) := by
  let g := Pyramid.pack.toContinuousLinearEquiv.toHomeomorph
  let E := J.closedRegion ×ˢ Icc a b
  obtain ⟨P,s,p,hp,he⟩ := polygon_prism_bounds J hab g (Formulas.affine Pyramid.pack.toAffineEquiv.toAffineMap)
  obtain ⟨_,_,hm,_⟩ := intrinsic_ball_boundary s p (solid_formulas_iff.mp hp)
  let k := (g.image (frontier E)).trans (Homeomorph.setCongr he.symm)
  let _ := hm.some
  exact ⟨k.symm.chartedSpace⟩

/-- Away from horizontal caps, a closed embedded surface supported on a
single polygonal cylinder occupies every strand at every intermediate height. -/
theorem full_vertical_band {S : Set Space} [ChartedSpace Plane S] (hs : IsClosed S)
    (J : Moise.PolygonalCircle) {a b : ℝ}
    (h : ∀ x ∈ S, x.2 ∈ Ioo a b → x.1 ∈ J.carrier)
    (hne : ∃ x ∈ S, x.2 ∈ Ioo a b) : J.carrier ×ˢ Ioo a b ⊆ S := by
  obtain ⟨x,hx,ht⟩ := hne
  have hab := ht.1.trans ht.2
  let F := frontier (J.closedRegion ×ˢ Icc a b)
  let _ := (polygon_prism_surface J hab).some
  have hv : J.carrier ×ˢ Ioo a b ⊆ F :=
    fun z hz => (polygon_prism_frontier J hab.le).symm.subset (Or.inr ⟨hz.1,Ioo_subset_Icc_self hz.2⟩)
  let W := (Prod.snd ⁻¹' Ioo a b : Set Space)
  have hw : S ∩ W ⊆ F := fun y hy => hv ⟨h _ hy.1 hy.2,hy.2⟩
  exact surface_patch_contains (N := F) hs (isOpen_Ioo.preimage continuous_snd) hw
    (fun y hy => ⟨hv hy,hy.2⟩) (J.isConnected_carrier.isPreconnected.prod isPreconnected_Ioo)
    ⟨x,hx,h _ hx ht,ht⟩

end Submission.Obl.Piccirillo__plBallOfPolyhedralBoundaryImage.Prism
