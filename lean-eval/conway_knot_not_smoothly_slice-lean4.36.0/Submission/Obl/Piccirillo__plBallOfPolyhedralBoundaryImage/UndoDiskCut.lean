-- Adapted from o088, Piccirillo__plApproximationOnOpenSet/UndoDiskCut.lean.
import Submission.Obl.Piccirillo__plBallOfPolyhedralBoundaryImage.EmbeddedCut

open Set Topology LeanEval.KnotTheory Submission.Lib.PolyhedralPairs
open Submission.Obl.Piccirillo__collarTriangulatedRegion
namespace Submission.Obl.Piccirillo__plBallOfPolyhedralBoundaryImage.Slicing

private theorem cap_contact (q : Frame) (c : ℝ) (J : Moise.PolygonalCircle) {S : Set R3}
    (hcut : J.closedRegion ∩ (level q c) ⁻¹' S = J.carrier) :
    S ∩ level q c '' J.closedRegion = level q c '' J.carrier ∧
      Disjoint (level q c '' J.interiorRegion) S := by
  constructor
  · apply Subset.antisymm
    · rintro _ ⟨hs,z,hz,rfl⟩
      exact mem_image_of_mem _ (hcut.subset ⟨hz,hs⟩)
    · rintro _ ⟨z,hz,rfl⟩
      have hh := hcut.symm.subset hz
      exact ⟨hh.2,mem_image_of_mem _ hh.1⟩
  · apply disjoint_left.mpr
    rintro _ ⟨z,hz,rfl⟩ hh
    have hbar : z ∈ J.carrier := hcut.subset ⟨subset_closure hz,hh⟩
    exact (show z ∈ J.carrierᶜ from J.interior_union_exterior ▸ (Or.inl hz : z ∈ J.interiorRegion ∪ J.exteriorRegion)) hbar

/-- Reconstruct the PL ball bounded by a marked sphere from fillings of its
two flat-capped disks. Disjoint interiors and both possible nestings are allowed. -/
theorem undo_disk_cut {S : Set R3} (b : AffineBasis (Fin 4) ℝ R3) (m : frontier (solid b) ≃ₜ S)
    (hm : ChartFormulas m) (q : Frame) (c : ℝ) (J : Moise.PolygonalCircle)
    (D : DiskDivision S J (level q c)) (hcut : J.closedRegion ∩ (level q c) ⁻¹' S = J.carrier)
    (fill : ∀ i, BoundsPLBall (D.side i ∪ level q c '' J.closedRegion)) : BoundsPLBall S := by
  obtain ⟨t,d,hd⟩ := Prism.polygon_chart J
  obtain ⟨e,he,_,_⟩ := level_disk_chart q c J
  exact undo_embedded_disk b m hm J (level q c) D (cap_contact q c J hcut).1 t
    (d.trans e) (hd.trans he) fill

end Submission.Obl.Piccirillo__plBallOfPolyhedralBoundaryImage.Slicing
