-- Adapted from o088, Piccirillo__plApproximationOnOpenSet/EmbeddedCut.lean.
import Submission.Obl.Piccirillo__plBallOfPolyhedralBoundaryImage.NestedBall
import Submission.Obl.Piccirillo__plBallOfPolyhedralBoundaryImage.MarkedSurface
import Submission.Obl.Piccirillo__plBallOfPolyhedralBoundaryImage.DiskPatchData
import Submission.Obl.Piccirillo__plBallOfPolyhedralBoundaryImage.DiskSection
import Submission.Obl.Piccirillo__plBallOfPolyhedralBoundaryImage.BallContact

open Set Filter Topology LeanEval.KnotTheory Submission.Lib.PolyhedralPairs
open Submission.Obl.Piccirillo__collarTriangulatedRegion
namespace Submission.Obl.Piccirillo__plBallOfPolyhedralBoundaryImage.Slicing

private theorem free_frontier {P Q A B C : Set R3} (hp : frontier P = A ∪ C)
    (hq : frontier Q = B ∪ C) (hab : A ∩ B ⊆ C) : frontier P \ frontier Q = A \ C := by
  rw [hp,hq]
  ext x
  have hh : x ∈ A → x ∈ B → x ∈ C := fun h k => hab ⟨h,k⟩
  simp only [Set.mem_sdiff,Set.mem_union]
  tauto

/-- Undo surgery along an embedded PL disk. The disk may bend in space and
its chart may have been chosen independently of the sphere marking. -/
theorem undo_embedded_disk {S C : Set R3} (b : AffineBasis (Fin 4) ℝ R3) (m : frontier (solid b) ≃ₜ S)
    (hm : ChartFormulas m) (J : Moise.PolygonalCircle) (u : DiskPlane → R3) (D : DiskDivision S J u)
    (hcont : S ∩ C = u '' J.carrier) (c : AffineBasis (Fin 3) ℝ DiskPlane)
    (cap : convexHull ℝ (range c) ≃ₜ C) (hcap : ChartFormulas cap)
    (fill : ∀ i, BoundsPLBall (D.side i ∪ C)) : BoundsPLBall S := by
  let A := D.side false
  let B := D.side true
  let W := C \ S
  obtain ⟨P,s,p,hp,fp⟩ := fill false
  obtain ⟨Q,r,v,hv,fq⟩ := fill true
  have hab : A ∩ B ⊆ C := D.overlap.subset.trans (hcont.symm.subset.trans inter_subset_right)
  have hba : B ∩ A ⊆ C := (inter_comm B A).subset.trans hab
  have hmax : C ⊆ W ∪ (A ∩ B) := fun x hx => by
    by_cases hs : x ∈ S
    · exact Or.inr (D.overlap.symm.subset (hcont.subset ⟨hs,hx⟩))
    · exact Or.inl ⟨hx,hs⟩
  obtain ⟨ai,ac⟩ := D.free_patch hcont false
  obtain ⟨bi,bc⟩ := D.free_patch hcont true
  have hd : CutPatches P Q A B W := CutPatches.of_disks fp fq hab ac bc hmax
  have hi (x) (hw : x ∈ W) : x ∈ frontier P ∧ x ∈ frontier Q ∧
      ∀ᶠ y in 𝓝 x, y ∈ frontier P ↔ y ∈ frontier Q := by
    refine ⟨fp.symm.subset (Or.inr hw.1),fq.symm.subset (Or.inr hw.1),?_⟩
    have hnear := ((D.compact_side false).isClosed.union (D.compact_side true).isClosed).isOpen_compl.mem_nhds
      (fun hh => hw.2 (D.cover.subset hh))
    filter_upwards [hnear] with y hy
    rw [fp,fq]
    change y ∉ A ∪ B at hy
    simp only [mem_union] at *
    tauto
  have common : frontier P ∩ frontier Q = C := by
    rw [fp,fq]
    exact Subset.antisymm (fun _ h => (h.1.elim (fun ha => h.2.elim (fun hb => hab ⟨ha,hb⟩) id) id))
      (fun _ h => ⟨Or.inr h,Or.inr h⟩)
  obtain ⟨pc,pr,_,_⟩ := intrinsic_ball_boundary s p (solid_formulas_iff.mp hp)
  obtain ⟨qc,qr,_,_⟩ := intrinsic_ball_boundary r v (solid_formulas_iff.mp hv)
  have halt := ball_contact_cases s r p hp v hv ((free_frontier fp fq hab).symm ▸ ai)
    ((free_frontier fq fp hba).symm ▸ bi)
  obtain ⟨t,d,hdisk⟩ := Prism.polygon_chart J
  have hA : A ⊆ frontier P := subset_union_left.trans fp.symm.subset
  have hB : B ⊆ frontier Q := subset_union_left.trans fq.symm.subset
  obtain ⟨K,hK,hKS,_,_⟩ := marked_sphere_mesh b m hm
  let _ := (charted_tetrahedron_boundary b).some
  have hM : Nonempty (ChartedSpace DiskPlane S) := ⟨m.chartedSpace⟩
  rcases halt with ⟨hPQ,hQP,hjoin⟩ | hPQ | hQP
  · have he := hjoin.trans common
    let j := Homeomorph.setCongr he.symm
    have hj : ChartFormulas j := .of_ambient Formulas.id (fun _ => rfl)
    obtain ⟨g,hg,_⟩ := join_balls_along_disk s r p v (solid_formulas_iff.mp hp) (solid_formulas_iff.mp hv)
      c (cap.trans j) (hcap.trans hj)
      (hjoin.subset.trans inter_subset_left) (hjoin.subset.trans inter_subset_right)
    obtain ⟨_,_,hfr⟩ := union_cut_region_of_interior pc qc pr qr hd
      (fun x hw => contact_union s p hp qr (hi x hw).1 (hi x hw).2.1 hQP (hi x hw).2.2) hPQ hQP
    exact ⟨P ∪ Q,s,g,solid_formulas_iff.mpr hg,hfr.trans D.cover⟩
  · have hb := nested_ball_of_agreement s r p hp v hv K hK (D.cover.symm ▸ hM) (hKS.trans D.cover.symm)
      hd (fun x hw => contact_agreement s p hp qc.isClosed (hi x hw).1 (hi x hw).2.1 hPQ (hi x hw).2.2) hPQ hA t (d.trans (D.chart false)) (hdisk.trans (D.forward false))
    exact D.cover ▸ hb
  · have he : B ∪ A = S := (union_comm B A).trans D.cover
    have hb := nested_ball_of_agreement r s v hv p hp K hK (he.symm ▸ hM) (hKS.trans he.symm)
      hd.swap (fun x hw => contact_agreement r v hv pc.isClosed (hi x hw).2.1 (hi x hw).1 hQP
        ((hi x hw).2.2.mono fun _ hh => hh.symm)) hQP hB t (d.trans (D.chart true)) (hdisk.trans (D.forward true))
    exact he ▸ hb

end Submission.Obl.Piccirillo__plBallOfPolyhedralBoundaryImage.Slicing
