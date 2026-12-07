-- Adapted from o088, Piccirillo__plApproximationOnOpenSet/ReheightHistory.lean.
import Submission.Obl.Piccirillo__plBallOfPolyhedralBoundaryImage.SlabReparametrization
import Submission.Obl.Piccirillo__plBallOfPolyhedralBoundaryImage.CylinderHistory

/-! Transport the complete cap system under an ambient change of height. -/

open Set LeanEval.KnotTheory
open Submission.Obl.Piccirillo__collarTriangulatedRegion
open Submission.Obl.Piccirillo__collarTriangulatedRegion.Moise

namespace Submission.Obl.Piccirillo__plBallOfPolyhedralBoundaryImage.Slicing

theorem HorizontalDisk.image_at_new_height (q r : Frame) (a : HorizontalDisk)
    (M : R3 ≃ₜ R3) (hM : AffineCharts M) (e : ℝ ≃ₜ ℝ) (he : AffineCharts e)
    (hz : ∀ x, height r (M x) = e (height q x)) :
    ∃ k : HorizontalDisk, k.1 = e a.1 ∧ M '' a.face q = k.face r ∧ M '' a.rim q = k.rim r := by
  let V := vertical_map r e
  let G := M.trans V.symm
  have hG : AffineCharts G := hM.trans (vertical_map_charts r he).symm
  have h (x : R3) : height r (G x) = height q x := by
    apply e.injective
    rw [← height_vertical_map r e (G x)]
    exact (congrArg (height r) (V.apply_symm_apply (M x))).trans (hz x)
  let p := level_map q r G h a.1
  obtain ⟨L,hL⟩ := (level_map_formulas h hG a.1).forward
  obtain ⟨K,hK⟩ := polygon_image_of_formulas a.2 p.continuous.continuousOn
    p.injective.injOn L (fun x _ => hL x)
  have image_plane (Z : Set SlicePlane) : M '' (level q a.1 '' Z) = level r (e a.1) '' (p '' Z) := by
    calc
      M '' (level q a.1 '' Z) = V '' (G '' (level q a.1 '' Z)) := by
        conv_rhs => rw [image_image]
        exact image_congr fun x _ => (V.apply_symm_apply (M x)).symm
      _ = V '' (level r a.1 '' (p '' Z)) := congrArg (V '' ·) (image_level_set h a.1 Z)
      _ = _ := by rw [image_image]; exact image_congr fun z _ => vertical_map_level r e _ z
  refine ⟨(e a.1,K),rfl,?_,?_⟩
  · exact (image_plane _).trans (congrArg (level r (e a.1) '' ·) (planar_disk_image p hK.symm))
  · exact (image_plane _).trans (congrArg (level r (e a.1) '' ·) hK.symm)

/-- Distinct caps remain distinct; their heights are exactly the reparametrized
heights and their common ambient map also transports the retained wall. -/
theorem CutHistory.reheight {q r : Frame} {O S : Set R3} (h : CutHistory q O S)
    (M : R3 ≃ₜ R3) (hM : AffineCharts M) (e : ℝ ≃ₜ ℝ) (he : AffineCharts e)
    (hz : ∀ x, height r (M x) = e (height q x)) :
    ∃ d : CutHistory r (M '' O) (M '' S), d.wall = M '' h.wall ∧
      Prod.fst '' d.caps = e '' (Prod.fst '' h.caps) := by
  choose f ht hf hr using fun a : h.caps => a.val.image_at_new_height q r M hM e he hz
  obtain ⟨d,hw,hd⟩ := h.map_disks M f (fun i j eq => Subtype.ext (h.distinct_heights i.2 j.2
    (e.injective ((ht i).symm.trans (eq.trans (ht j)))))) hf hr
  refine ⟨d,hw,?_⟩
  rw [hd]
  ext t
  constructor
  · rintro ⟨_,⟨i,rfl⟩,rfl⟩
    exact ⟨_,mem_image_of_mem _ i.2,(ht i).symm⟩
  · rintro ⟨_,⟨a,ha,rfl⟩,rfl⟩
    exact ⟨_,mem_range_self (⟨a,ha⟩ : h.caps),ht ⟨a,ha⟩⟩

end Submission.Obl.Piccirillo__plBallOfPolyhedralBoundaryImage.Slicing
