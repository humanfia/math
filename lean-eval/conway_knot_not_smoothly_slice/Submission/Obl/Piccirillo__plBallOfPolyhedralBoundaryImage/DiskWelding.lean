-- Adapted from o088, Piccirillo__plApproximationOnOpenSet/DiskWelding.lean.
import Submission.Obl.Piccirillo__plBallOfPolyhedralBoundaryImage.EmbeddedDisk
import Submission.Obl.Piccirillo__plBallOfPolyhedralBoundaryImage.BallGluing

noncomputable section
open Set Topology LeanEval.KnotTheory Submission.Lib.PolyhedralPairs Submission.Lib.PolyhedralTorus
open Submission.Obl.Piccirillo__collarTriangulatedRegion
namespace Submission.Obl.Piccirillo__plBallOfPolyhedralBoundaryImage

namespace DiskDivision
variable {S T : Set R3} {J : Moise.PolygonalCircle} {u v : DiskPlane → R3}

theorem side_subset (D : DiskDivision S J u) (i : Bool) : D.side i ⊆ S := by
  cases i
  · exact subset_union_left.trans D.cover.subset
  · exact subset_union_right.trans D.cover.subset

private theorem chart_cross (D : DiskDivision S J u) (x y : J.closedRegion) :
    (D.chart false x).val = (D.chart true y).val ↔ x = y ∧ x.val ∈ J.carrier := by
  constructor
  · intro h
    have hm : (D.chart false x).val ∈ D.side false ∩ D.side true := ⟨(D.chart false x).2,h.symm ▸ (D.chart true y).2⟩
    obtain ⟨z,hz,he⟩ := D.overlap ▸ hm
    let w : J.closedRegion := ⟨z,J.isCompact_closedRegion.isClosed.frontier_subset (J.frontier_closedRegion.symm ▸ hz)⟩
    have hx := (D.chart false).injective (Subtype.ext ((D.on_rim false w hz).trans he))
    have hy := (D.chart true).injective (Subtype.ext ((D.on_rim true w hz).trans (he.trans h)))
    exact ⟨hx.symm.trans hy,hx ▸ hz⟩
  · rintro ⟨rfl,hx⟩
    exact (D.on_rim false x hx).trans (D.on_rim true x hx).symm

/-- Match parametrizations of both sides of two divided spheres. The resulting map
has exactly the prescribed values on each closed disk, including its interior. -/
theorem compare (D : DiskDivision S J u) (E : DiskDivision T J v) :
    ∃ g : S ≃ₜ T, ChartFormulas g ∧ ∀ i x,
      (g ⟨(D.chart i x).val,D.side_subset i (D.chart i x).2⟩).val = (E.chart i x).val := by
  classical
  let f (i : Bool) := (D.chart i).symm.trans (E.chart i)
  have hc (i : Bool) : IsCompact (D.side i) := by
    let _ : CompactSpace J.closedRegion := isCompact_iff_compactSpace.mp J.isCompact_closedRegion
    exact isCompact_iff_compactSpace.mpr (D.chart i).compactSpace
  have hcross (x : D.side false) (y : D.side true) :
      x.val = y.val ↔ (f false x).val = (f true y).val := by
    obtain ⟨p,rfl⟩ := (D.chart false).surjective x
    obtain ⟨r,rfl⟩ := (D.chart true).surjective y
    simpa only [f,Homeomorph.trans_apply,Homeomorph.symm_apply_apply] using
      (D.chart_cross p r).trans (E.chart_cross p r).symm
  obtain ⟨w,hw₀,hw₁⟩ := paste_compact_charts (hc false) (hc true) (f false) (f true) hcross
  let g := (Homeomorph.setCongr D.cover.symm).trans (w.trans (Homeomorph.setCongr E.cover))
  have hw (i : Bool) (x : D.side i) :
      (g ⟨x.val,D.side_subset i x.2⟩).val = (f i x).val := by
    cases i
    · exact hw₀ x
    · exact hw₁ x
  have hf i : ChartFormulas (f i) := (D.backward i).trans (E.forward i)
  obtain ⟨F,hF⟩ := hf false
  obtain ⟨G,hG⟩ := hf true
  refine ⟨g,⟨F ∪ G,fun x => ?_⟩,fun i x => ?_⟩
  · rcases D.cover.symm.subset x.2 with h|h
    · obtain ⟨L,hL,he⟩ := hF ⟨x.val,h⟩
      exact ⟨L,Finset.mem_union_left _ hL,(hw false ⟨x.val,h⟩).trans he⟩
    · obtain ⟨L,hL,he⟩ := hG ⟨x.val,h⟩
      exact ⟨L,Finset.mem_union_right _ hL,(hw true ⟨x.val,h⟩).trans he⟩
  · simpa only [f,Homeomorph.trans_apply,Homeomorph.symm_apply_apply] using hw i (D.chart i x)

end DiskDivision

/-- A piecewise affine marking of a disk on one tetrahedral sphere by a disk on
another extends over the entire sphere. The disk can have arbitrary polygonal shape. -/
theorem match_tetrahedral_disks (b c : AffineBasis (Fin 4) ℝ R3) (J : Moise.PolygonalCircle)
    {K L : Set R3} (hK : K ⊆ frontier (solid b)) (hL : L ⊆ frontier (solid c))
    (d : J.closedRegion ≃ₜ K) (e : J.closedRegion ≃ₜ L) (hd : ChartFormulas d) (he : ChartFormulas e) :
    ∃ g : frontier (solid b) ≃ₜ frontier (solid c), ChartFormulas g ∧
      ∀ x, (g ⟨(d x).val,hK (d x).2⟩).val = (e x).val := by
  obtain ⟨D,_,hD⟩ := division_of_embedded_disk b J hK d hd
  obtain ⟨E,_,hE⟩ := division_of_embedded_disk c J hL e he
  obtain ⟨g,hg,h⟩ := D.compare E
  refine ⟨g,hg,fun x => ?_⟩
  have hx : (⟨(d x).val,hK (d x).2⟩ : frontier (solid b)) =
      ⟨(D.chart false x).val,D.side_subset false (D.chart false x).2⟩ := Subtype.ext (hD x).symm
  exact (congrArg (fun y => (g y).val) hx).trans ((h false x).trans (hE x))

/-- Reparametrize an unmarked spatial PL ball to prescribe the whole attaching
disk. The source disk can be a flat facet or any other embedded polygonal disk. -/
theorem mark_ball_disk (b : AffineBasis (Fin 4) ℝ R3) {Q : Set R3} (q : solid b ≃ₜ Q)
    (hq : HasAffineFormulas q (solid b)) (J : Moise.PolygonalCircle)
    {K L : Set R3} (hK : K ⊆ frontier (solid b)) (hL : L ⊆ frontier Q)
    (d : J.closedRegion ≃ₜ K) (e : J.closedRegion ≃ₜ L) (hd : ChartFormulas d) (he : ChartFormulas e) :
    ∃ g : solid b ≃ₜ Q, HasAffineFormulas g (solid b) ∧ ∀ x,
      (g ⟨(d x).val,((finite_range b).isCompact_convexHull ℝ).isClosed.frontier_subset (hK (d x).2)⟩).val =
        (e x).val := by
  classical
  let P := solid b
  have hc : IsCompact P := (finite_range b).isCompact_convexHull ℝ
  have ha : Finset.univ.centroid ℝ b ∈ interior P := b.centroid_mem_interior_convexHull
  have hv : Convex ℝ P := convex_convexHull ℝ _
  have hr := (hv.closure_interior_eq_closure_of_nonempty_interior ⟨_,ha⟩).trans hc.isClosed.closure_eq
  obtain ⟨hQ,_⟩ := compact_regular_image q hc hr
  let i : L → Q := inclusion (hL.trans hQ.isClosed.frontier_subset)
  let f (x : J.closedRegion) := (q.symm (i (e x))).val
  have hic : Continuous i := continuous_inclusion _
  have hii : Function.Injective i := inclusion_injective _
  have hcont : Continuous f := continuous_subtype_val.comp (q.symm.continuous.comp (hic.comp e.continuous))
  have hinj : Function.Injective f := Subtype.val_injective.comp (q.symm.injective.comp (hii.comp e.injective))
  let _ : CompactSpace J.closedRegion := isCompact_iff_compactSpace.mp J.isCompact_closedRegion
  let t := (hcont.isClosedEmbedding hinj).isEmbedding.toHomeomorph
  have htar : range f ⊆ frontier P := by
    rintro _ ⟨x,rfl⟩
    refine ⟨subset_closure (q.symm (i (e x))).2,fun hx => (hL (e x).2).2 ?_⟩
    simpa only [q.apply_symm_apply] using map_interior q (q.symm (i (e x))) hx
  obtain ⟨H,hH⟩ := hq
  obtain ⟨G,hG⟩ := inverse_formulas_of_regular_source q hc hr H (fun x => hH x x.2)
  obtain ⟨F,hF⟩ := he
  have ht : ChartFormulas t := by
    refine ⟨Finset.image₂ AffineMap.comp G F,fun x => ?_⟩
    obtain ⟨A,hA,ha⟩ := hF x
    obtain ⟨M,hM,hm⟩ := hG (i (e x))
    exact ⟨M.comp A,Finset.mem_image₂.mpr ⟨M,hM,A,hA,rfl⟩,hm.trans (congrArg M ha)⟩
  obtain ⟨p,⟨B,hB⟩,hp⟩ := match_tetrahedral_disks b b J hK htar d t hd ht
  obtain ⟨z,hz,C,hC⟩ := cone_basis_of_star_center b hc (radialCenter_of_convex hv ha) p B hB
  have hfwd : ChartFormulas (z.trans q) := (show ChartFormulas z from ⟨C,hC⟩).trans ⟨H,fun x => hH x x.2⟩
  obtain ⟨W,hW⟩ := hfwd
  refine ⟨z.trans q,⟨W,fun x _ => hW x⟩,fun x => ?_⟩
  let y : P := ⟨(d x).val,hc.isClosed.frontier_subset (hK (d x).2)⟩
  have hy : z y = q.symm (i (e x)) := Subtype.ext ((hz y (hK (d x).2)).trans (hp x))
  exact (congrArg (fun w => (q w).val) hy).trans (congrArg Subtype.val (q.apply_symm_apply _))

end Submission.Obl.Piccirillo__plBallOfPolyhedralBoundaryImage
