-- Adapted from o088, Piccirillo__plApproximationOnOpenSet/CappedCylinder.lean.
import Submission.Obl.Piccirillo__plBallOfPolyhedralBoundaryImage.CylinderSurface

open Set Topology LeanEval.KnotTheory
open Submission.Obl.Piccirillo__collarTriangulatedRegion
namespace Submission.Obl.Piccirillo__plBallOfPolyhedralBoundaryImage.Prism

private theorem neighbors_off_caps {S : Set Space} [ChartedSpace Plane S] (hc : IsClosed S)
    (H : Finset ℝ) (J : Moise.PolygonalCircle) (side : ∀ x ∈ S, x.2 ∉ H → x.1 ∈ J.carrier)
    {x : Space} (hx : x ∈ S) (ht : x.2 ∉ H) :
    (∃ y ∈ S, y.2 < x.2) ∧ (∃ z ∈ S, x.2 < z.2) := by
  obtain ⟨a,b,hI,hs⟩ := mem_nhds_iff_exists_Ioo_subset.mp
    (H.finite_toSet.isClosed.isOpen_compl.mem_nhds ht)
  have full := full_vertical_band hc J (fun y hy ht' => side y hy (hs ht')) ⟨x,hx,hI⟩
  obtain ⟨u,hu,hux⟩ := exists_between hI.1
  obtain ⟨v,hxv,hv⟩ := exists_between hI.2
  exact ⟨⟨(x.1,u),full ⟨side x hx ht,hu,hux.trans hI.2⟩,hux⟩,
    ⟨(x.1,v),full ⟨side x hx ht,hI.1.trans hxv,hv⟩,hxv⟩⟩

/-- A compact connected surface supported on one vertical polygonal cylinder
with entire horizontal cap disks must be the boundary of one closed prism. -/
theorem capped_cylinder {S : Set Space} [ChartedSpace Plane S] (hc : IsCompact S)
    (hs : IsConnected S) (H : Finset ℝ) (J : Moise.PolygonalCircle)
    (side : ∀ x ∈ S, x.2 ∉ H → x.1 ∈ J.carrier)
    (caps : ∀ t ∈ H, J.closedRegion ×ˢ ({t} : Set ℝ) ⊆ S) :
    ∃ a ∈ H, ∃ b ∈ H, a < b ∧ frontier (J.closedRegion ×ˢ Icc a b) = S := by
  classical
  obtain ⟨p,hp,hmin⟩ := hc.exists_isMinOn hs.nonempty continuous_snd.continuousOn
  obtain ⟨q,hq,hmax⟩ := hc.exists_isMaxOn hs.nonempty continuous_snd.continuousOn
  have sep : p.2 < q.2 := by
    by_contra! hn
    have eq (x) (hx : x ∈ S) : x.2 = p.2 := le_antisymm ((hmax hx).trans hn) (hmin hx)
    let _ := isCompact_iff_compactSpace.mp hc
    let _ : Nonempty S := hs.nonempty.to_subtype
    apply compact_surface_no_plane (fun x : S => x.val.1) (continuous_fst.comp continuous_subtype_val)
    exact fun x y he => Subtype.ext (Prod.ext he ((eq x.val x.2).trans (eq y.val y.2).symm))
  have hpH : p.2 ∈ H := by
    by_contra hn
    obtain ⟨x,hx,hxp⟩ := (neighbors_off_caps hc.isClosed H J side hp hn).1
    exact hxp.not_ge (hmin hx)
  have hqH : q.2 ∈ H := by
    by_contra hn
    obtain ⟨x,hx,hqx⟩ := (neighbors_off_caps hc.isClosed H J side hq hn).2
    exact hqx.not_ge (hmax hx)
  let G := H.filter (p.2 < ·)
  let ne : G.Nonempty := ⟨q.2,Finset.mem_filter.mpr ⟨hqH,sep⟩⟩
  let b := G.min' ne
  obtain ⟨hbH,hpb⟩ := Finset.mem_filter.mp (G.min'_mem ne)
  have small (u : ℝ) (hu : u ∈ Ioo p.2 b) : u ∉ H := fun h =>
    hu.2.not_ge (G.min'_le u (Finset.mem_filter.mpr ⟨h,hu.1⟩))
  have hbq : b ≤ q.2 := G.min'_le q.2 (Finset.mem_filter.mpr ⟨hqH,sep⟩)
  obtain ⟨t,hpt,htb⟩ := exists_between hpb
  obtain ⟨z,hz,hzt⟩ := hs.isPreconnected.intermediate_value hp hq continuous_snd.continuousOn
    (show t ∈ Icc p.2 q.2 from ⟨hpt.le,htb.le.trans hbq⟩)
  have hw := full_vertical_band hc.isClosed J (fun y hy ht => side y hy (small _ ht))
    ⟨z,hz,show z.2 ∈ Ioo p.2 b from hzt.symm ▸ ⟨hpt,htb⟩⟩
  let C := J.closedRegion ×ˢ Icc p.2 b
  have hsC : frontier C ⊆ S := by
    rw [show C = _ from rfl,polygon_prism_frontier J hpb.le]
    rintro x (hx|hx)
    · rcases hx.2 with he|he
      · exact caps _ hpH ⟨hx.1,he⟩
      · exact caps _ hbH ⟨hx.1,he⟩
    · have hd : x.1 ∈ J.closedRegion := J.closedRegion_eq_union.symm.subset (Or.inr hx.1)
      rcases hx.2.1.eq_or_lt with he|ha
      · exact caps _ hpH ⟨hd,he.symm⟩
      rcases hx.2.2.eq_or_lt with he|hb
      · exact caps _ hbH ⟨hd,he⟩
      exact hw ⟨hx.1,ha,hb⟩
  have hcomp : IsCompact C := J.isCompact_closedRegion.prod isCompact_Icc
  obtain ⟨w,hw⟩ := J.isConnected_carrier.nonempty
  have hn : (frontier C).Nonempty := ⟨(w,p.2),(polygon_prism_frontier J hpb.le).symm.subset (Or.inr ⟨hw,le_rfl,hpb.le⟩)⟩
  let _ := (polygon_prism_surface J hpb).some
  exact ⟨p.2,hpH,b,hbH,hpb,compact_surface_eq (hcomp.of_isClosed_subset isClosed_frontier hcomp.isClosed.frontier_subset)
    hn hs.isPreconnected hsC⟩

end Submission.Obl.Piccirillo__plBallOfPolyhedralBoundaryImage.Prism
