-- Adapted from o088, Piccirillo__plApproximationOnOpenSet/CoreReplacement.lean.
import Submission.Obl.Piccirillo__plBallOfPolyhedralBoundaryImage.BipyramidBlock
import Submission.Obl.Piccirillo__plBallOfPolyhedralBoundaryImage.RoofDisks
import Submission.Obl.Piccirillo__plBallOfPolyhedralBoundaryImage.DiskReplacement

open Set Topology LeanEval.KnotTheory
open Submission.Lib.PolyhedralPairs
open Submission.Obl.Piccirillo__collarTriangulatedRegion
namespace Submission.Obl.Piccirillo__plBallOfPolyhedralBoundaryImage.Slicing
open FacetRoof

/-- On a retained vertex block, replace the original surface by the part of
the block boundary inside the solid. The resulting sphere remains marked, and
a filling of it gives a filling of the original sphere. -/
theorem replace_halfspace_block (s : AffineBasis (Fin 4) ℝ R3) {P C S : Set R3}
    (m : Marked s S) (h : Radial.HalfspaceBlock P C) (agree : S ∩ C = frontier P ∩ C) :
    Marked s ((S \ interior C) ∪ (frontier C ∩ P)) ∧
      (BoundsPLBall ((S \ interior C) ∪ (frontier C ∩ P)) → BoundsPLBall S) := by
  obtain ⟨c,g,hg,gC,gs⟩ := h.roof_coordinates
  let J := trianglePolygon c
  let u := graphMap g (fun _ => 0)
  let E := u '' J.closedRegion
  let K := graphMap g (FacetRoof.height c) '' J.closedRegion
  obtain ⟨B,hE,hK,ball⟩ := marked_roof_disks c g hg
  have pre : g ⁻¹' C = doublePyramid c := Set.ext gC
  have face (w : RoofSpace) : g w ∈ frontier C ↔ w ∈ doublePyramid c ∧
      (w.2 = - FacetRoof.height c w.1 ∨ w.2 = FacetRoof.height c w.1) := by
    change w ∈ g ⁻¹' frontier C ↔ _
    rw [g.preimage_frontier,pre]
    exact between_frontier (continuous_height c).neg (continuous_height c) w
  have eqE : E = S ∩ C := by
    rw [agree]
    ext y
    obtain ⟨w,rfl⟩ := g.surjective y
    change g w ∈ graphMap g (fun _ => 0) '' (trianglePolygon c).closedRegion ↔ g w ∈ frontier P ∧ g w ∈ C
    rw [graph_mem,← height_nonneg,gC]
    constructor
    · rintro ⟨hn,hz⟩
      have hw : w ∈ doublePyramid c := ⟨hz ▸ neg_nonpos.mpr hn,hz ▸ hn⟩
      exact ⟨((gs w hw).2).mpr hz,hw⟩
    · rintro ⟨hs,hw⟩
      have hz := ((gs w hw).2).mp hs
      exact ⟨hz ▸ (show w.2 ≤ FacetRoof.height c w.1 from hw.2),hz⟩
  have eqK : K = frontier C ∩ P := by
    ext y
    obtain ⟨w,rfl⟩ := g.surjective y
    change g w ∈ graphMap g (FacetRoof.height c) '' (trianglePolygon c).closedRegion ↔ g w ∈ frontier C ∧ g w ∈ P
    rw [graph_mem,← height_nonneg,face]
    constructor
    · rintro ⟨hn,hz⟩
      have hw : w ∈ doublePyramid c := ⟨(neg_nonpos.mpr hn).trans (hn.trans hz.ge),hz.le⟩
      exact ⟨⟨hw,Or.inr hz⟩,((gs w hw).1).mpr (hn.trans hz.ge)⟩
    · rintro ⟨⟨hw,hz⟩,hp⟩
      have ht := ((gs w hw).1).mp hp
      have htop : w.2 ≤ FacetRoof.height c w.1 := hw.2
      refine ⟨ht.trans htop,hz.elim (fun e => ?_) id⟩
      linarith
  have kC : K ⊆ C := by
    rintro y hy
    obtain ⟨w,rfl⟩ := g.surjective y
    exact (gC _).mpr ((face _).mp (eqK.subset hy).1).1
  have eP : E ⊆ P := by
    rintro y hy
    obtain ⟨w,rfl⟩ := g.surjective y
    obtain ⟨hs,hc⟩ := agree.subset (eqE.subset hy)
    have p := gs w ((gC w).mp hc)
    exact p.1.mpr (p.2.mp hs).ge
  have co : S ∩ K = u '' J.carrier := by
    rw [← B.overlap,hE,hK]
    exact inter_subset_inter_left K (eqE.subset.trans inter_subset_left) |>.antisymm'
      (fun x hx => ⟨eqE.symm.subset ⟨hx.1,kC hx.2⟩,hx.2⟩)
  have eq : (S \ E) ∪ K = (S \ interior C) ∪ (frontier C ∩ P) := by
    rw [← eqK]
    ext x
    constructor
    · rintro (⟨hs,hn⟩|hk)
      · exact Or.inl ⟨hs,fun hi => hn (eqE.symm.subset ⟨hs,interior_subset hi⟩)⟩
      · exact Or.inr hk
    · rintro (⟨hs,hn⟩|hk)
      · by_cases he : x ∈ E
        · exact Or.inr (eqK.symm.subset ⟨⟨subset_closure (eqE.subset he).2,hn⟩,eP he⟩)
        · exact Or.inl ⟨hs,he⟩
      · exact Or.inr hk
  have cu : Continuous u := g.continuous.comp (continuous_id.prodMk continuous_const)
  have iu : Function.Injective u := fun x y he => congrArg Prod.fst (g.injective he)
  exact eq ▸ replace_surface_disk s m J u B hE hK (eqE.subset.trans inter_subset_left)
    co cu.continuousOn iu.injOn ball

end Submission.Obl.Piccirillo__plBallOfPolyhedralBoundaryImage.Slicing
