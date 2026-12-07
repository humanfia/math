-- Adapted from o088, Piccirillo__plApproximationOnOpenSet/MissedCore.lean.
import Submission.Obl.Piccirillo__plBallOfPolyhedralBoundaryImage.PeripheralFilling

/-! Filling a critical slab whose surviving central section misses the core. -/

open Set Filter LeanEval.KnotTheory
open scoped Topology
open Submission.Obl.Piccirillo__collarTriangulatedRegion

namespace Submission.Obl.Piccirillo__plBallOfPolyhedralBoundaryImage.Slicing

/-- The exterior product and the absence of any retained central point of the
core force a whole peripheral cylinder to survive. No classification of the
proper exterior arcs or of the link of the critical vertex is required. -/
theorem fill_missed_core {s : AffineBasis (Fin 4) ℝ R3} {B : Mesh}
    (hb : B.faces.Finite) (hT : SurfaceTriangles B) [ChartedSpace SlicePlane B.space]
    {S : Set R3} (hm : Marked s S) (q : Frame) (h : CutHistory q B.space S)
    (hav : Disjoint (Prod.fst '' h.caps) (height q '' B.vertices))
    {a c b : ℝ} (hspan : ∀ x ∈ S, height q x ∈ Ioo a b)
    (hc : c ∉ Prod.fst '' h.caps) (hit : c ∈ height q '' S) {C : Set R3} (hC : IsClosed C)
    (miss : ∀ x ∈ S, height q x = c → x ∉ C)
    (G : SlicePlane × ℝ ≃ₜ R3) (hG : AffineCharts G)
    (hz : ∀ p, (q (G p)).2 = p.2) (hfix : ∀ w, G (w,c) = q.symm (w,c))
    (core : ∀ w t, t ∈ Icc a b → (G (w,t) ∈ C ↔ q.symm (w,c) ∈ C))
    (exterior : ∀ w t, t ∈ Icc a b →
      (G (w,t) ∈ B.space \ interior C ↔ q.symm (w,c) ∈ B.space \ interior C)) :
    BoundsPLBall S := by
  classical
  let Q := q.toContinuousAffineEquiv.toHomeomorph
  let F := G.symm.trans Q.symm
  have hF : AffineCharts F := hG.symm.trans ⟨Formulas.affine q.symm.toAffineMap,Formulas.affine q.toAffineMap⟩
  have hheight (x : R3) : height q (F x) = height q x :=
    (congrArg Prod.snd (q.apply_symm_apply (G.symm x))).trans
      ((hz (G.symm x)).symm.trans (congrArg (height q) (G.apply_symm_apply x)))
  have test (Z : Set R3) (w : SlicePlane) (t : ℝ) :
      level q t w ∈ F '' Z ↔ G (w,t) ∈ Z := by
    have he : F (G (w,t)) = level q t w := congrArg Q.symm (G.symm_apply_apply _)
    rw [← he,F.injective.mem_set_image]
  obtain ⟨x,hx,hxc⟩ := hit
  let w := flatten q x
  have hw : level q c w = x := level_flatten q hxc
  have xo := h.wall_subset (h.at_fresh hc hx hxc)
  have X : q.symm (w,c) ∈ B.space \ interior C :=
    hw.symm ▸ (show x ∈ B.space \ interior C from ⟨xo,fun hy => miss x hx hxc (interior_subset hy)⟩)
  have hab := (hspan x hx).1.trans (hspan x hx).2
  have hV : B.vertices.Finite := B.vertices_eq ▸ hb.biUnion (fun j _ => j.finite_toSet)
  obtain ⟨t,ht,htv⟩ := not_subset.mp
    (show ¬ Ioo a b ⊆ height q '' B.vertices from fun hp => Ioo_infinite hab ((hV.image _).subset hp))
  have ht' := Ioo_subset_Icc_self ht
  obtain ⟨ι,_,P,sec⟩ := regular_image_polygons B hb hT q q F hF hheight t
    (fun v hv e => htv ⟨v,hv,e⟩)
  have wt : w ∈ (level q t) ⁻¹' (F '' B.space) := (test _ _ _).mpr ((exterior w t ht').mpr X).1
  obtain ⟨i,wi⟩ := mem_iUnion.mp (sec.cover ▸ wt)
  let J := P i
  have orig (v : SlicePlane) (hv : v ∈ J.carrier) (out : level q c v ∉ C) : level q c v ∈ B.space := by
    have good := (test B.space v t).mp (sec.subset i hv)
    exact ((exterior v t ht').mp ⟨good,fun hin => out ((core v t ht').mp (interior_subset hin))⟩).1
  let f (z : J.carrier) := level q c z.val
  have cont : Continuous f := (level q c).continuous_of_finiteDimensional.comp continuous_subtype_val
  have fresh (z : J.carrier) : height q (f z) ∉ Prod.fst '' h.caps := (height_level q c z.val).symm ▸ hc
  have clopen : IsClopen (f ⁻¹' S) := by
    refine ⟨hm.compact.isClosed.preimage cont,isOpen_iff_mem_nhds.mpr ?_⟩
    intro z hz'
    have external := hC.isOpen_compl.mem_nhds (miss (f z) hz' (height_level q c _))
    filter_upwards [cont.continuousAt.eventually (h.original_germ hz' (fresh z)),
      cont.continuousAt.preimage_mem_nhds external] with y hy hy'
    exact hy.mpr (orig y.val y.2 hy')
  let _ : ConnectedSpace J.carrier := isConnected_iff_connectedSpace.mp J.isConnected_carrier
  have all := clopen.eq_univ (show (f ⁻¹' S).Nonempty from ⟨⟨w,wi⟩,show level q c w ∈ S from hw.symm ▸ hx⟩)
  have retained (v : SlicePlane) (hv : v ∈ J.carrier) : level q c v ∈ S :=
    show (⟨v,hv⟩ : J.carrier) ∈ f ⁻¹' S from all.symm.subset (mem_univ _)
  apply fill_peripheral hb hT hm h hav q F hF hheight J hc hspan
  · intro v hv u hu
    have out := miss _ (retained v hv) (height_level q c v)
    exact (test _ _ _).mpr ((exterior v u hu).mpr ⟨orig v hv out,fun hy => out (interior_subset hy)⟩).1
  · refine ⟨w,wi,(test S w c).mpr ?_⟩
    rw [hfix]
    exact hw.symm ▸ hx

end Submission.Obl.Piccirillo__plBallOfPolyhedralBoundaryImage.Slicing
