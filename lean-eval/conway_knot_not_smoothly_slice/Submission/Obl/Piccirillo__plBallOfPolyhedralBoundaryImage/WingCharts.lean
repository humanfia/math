import Submission.Obl.Piccirillo__plBallOfPolyhedralBoundaryImage.SurfaceCylinder
import Submission.Obl.Piccirillo__plBallOfPolyhedralBoundaryImage.RegularChartSection
import Submission.Obl.Piccirillo__plBallOfPolyhedralBoundaryImage.StationarySections
import Submission.Lib.PolyhedralPairs

open Set LeanEval.KnotTheory
open Submission.Obl.Piccirillo__collarTriangulatedRegion
open Submission.Obl.Piccirillo__plBallOfPolyhedralBoundaryImage.Slab (Space)
namespace Submission.Obl.Piccirillo__plBallOfPolyhedralBoundaryImage.Slicing

/-- Original height gives a product chart of a wing whose closed range
avoids all original vertices. -/
theorem regular_wing (B : Mesh) (hb : B.faces.Finite) (hT : SurfaceTriangles B)
    (q : Frame) {a b : ℝ} (hab : a < b) (hreg : ∀ v ∈ B.vertices, height q v ∉ Icc a b)
    :
    ∃ G : Space ≃ₜ R3, AffineCharts G ∧ (∀ x, height q (G x) = x.2) ∧
      Stationary (G ⁻¹' B.space) (Icc a b) := by
  obtain ⟨H,hH,hzH,sur⟩ := surface_cylinder B hb hT q hab hreg
  let Q := q.toContinuousAffineEquiv.toHomeomorph
  have hQ : AffineCharts Q := ⟨Formulas.affine q.toAffineMap,Formulas.affine q.symm.toAffineMap⟩
  let G := Q.symm.trans H.symm
  have hG : AffineCharts G := hQ.symm.trans hH.symm
  have hback (x : R3) : height q (H.symm x) = height q x := by
    simpa only [H.apply_symm_apply] using (hzH (H.symm x)).symm
  have leaves (x : Space) : height q (G x) = x.2 :=
    (hback (Q.symm x)).trans (congrArg Prod.snd (q.apply_symm_apply x))
  refine ⟨G,hG,leaves,?_⟩
  intro w y hy z hz
  change H.symm (level q y w) ∈ B.space ↔ H.symm (level q z w) ∈ B.space
  simpa only [H.image_eq_preimage_symm,mem_preimage] using (sur w y hy).trans (sur w z hz).symm

theorem family_of_marked {b : AffineBasis (Fin 4) ℝ R3} {S : Set R3} (m : Marked b S)
    (g : Space ≃ₜ R3) (hg : AffineCharts g) {I : Set ℝ} (stat : Stationary (g ⁻¹' S) I)
    {l u : ℝ} (h : l < u) (sub : Ioo l u ⊆ I) : Nonempty (SlabFamily (g ⁻¹' S) I) := by
  have marked : Marked b (g '' (g ⁻¹' S)) := (g.surjective.image_preimage S).symm ▸ m
  obtain ⟨t,ht,F,sep,cov⟩ := section_of_marked b g hg marked h
  exact ⟨⟨F,sep,fun w r hr => (stat w r hr t (sub ht)).trans (cov w)⟩⟩

theorem Stationary.closed_solid {P : Set Space} (hp : IsClosed P) {a b : ℝ} (hab : a ≤ b)
    (h : Stationary (frontier P) (Icc a b)) : Stationary P (Icc a b) := by
  have st := Slab.membership_of_cylindrical_frontier hp hab
    (fun w t ht => h w t ht a (left_mem_Icc.mpr hab))
  exact fun w t ht v hv => (st w t ht).trans (st w v hv).symm

end Submission.Obl.Piccirillo__plBallOfPolyhedralBoundaryImage.Slicing
