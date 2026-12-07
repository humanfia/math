import Submission.Obl.Piccirillo__crossSaddleWithRibbonImmersion.Shape

namespace Submission.Obl.Piccirillo__crossSaddleWithRibbonImmersion

open Submission.Lib.RibbonSurface LeanEval.KnotTheory Set Metric Function Filter
open scoped ContDiff Topology

namespace SaddleBox

variable {D : Set Plane} {F : Plane → R3 × ℝ} {p : Plane} (B : SaddleBox D F p)

theorem middle_square {a b t : ℝ} (hb : 0 < b) (ba : b < a) (ht : 0 < t)
    (width : 4*t^2 < a^2) (room : 3*a^2 < B.size^2) (middle : b^2 ≤ a^2-t^2)
    {z : Plane} (hz : z ∈ Icc (-b) b ×ˢ Icc (-t) t) :
    z ∈ ball 0 B.size ∧
    B.bandPoint z ∈ B.piece a t \ upperRegion D F ((F p).2+a^2) ∧
    (B.bandPoint z ∈ frontier (upperRegion D F ((F p).2+a^2) ∪ B.piece a t) ↔ z.2 = -t ∨ z.2 = t) := by
  have hv : z.1^2 ≤ b^2 := by nlinarith [mul_nonneg (sub_nonneg.mpr hz.1.2) (show 0 ≤ b+z.1 by linarith [hz.1.1])]
  have hs : z.2^2 ≤ t^2 := by nlinarith [mul_nonneg (sub_nonneg.mpr hz.2.2) (show 0 ≤ t+z.2 by linarith [hz.2.1])]
  have zRoom : z ∈ ball 0 B.size := by
    rw [mem_ball_zero_iff,Prod.norm_def,max_lt_iff]
    have pos := B.size_pos
    exact ⟨(abs_le.mpr hz.1).trans_lt (by nlinarith),(abs_le.mpr hz.2).trans_lt (by nlinarith)⟩
  have zb := ball_subset_closedBall zRoom
  have tu : z ∈ B.tube a t := ⟨zb,by nlinarith [sq_nonneg t],by nlinarith [sq_nonneg t]⟩
  have cut := raisedHeight_middle ht (sq_pos_of_pos ht) (z := z.swap) (hv.trans middle)
  have raised : a^2 ≤ raisedHeight (a^2) t (t^2) z.swap := cut.1.mpr hs
  have u := B.band_inside zb
  let x := B.bandPoint z
  let G := B.movie (a^2) t (t^2)
  let c := (F p).2+a^2
  have inside : x ∈ interior D := B.inDomain u
  have high : c ≤ (G x).2 := by
    rw [show (G x).2 = _ from B.movie_band_height zb]
    linarith
  have edge : ((G x).2 = c) ↔ (z.2 = -t ∨ z.2 = t) := by
    rw [show (G x).2 = _ from B.movie_band_height zb]
    change (F p).2 + raisedHeight (a^2) t (t^2) z.swap = (F p).2+a^2 ↔ _
    rw [add_right_inj,cut.2,sq_eq_sq_iff_eq_or_eq_neg,or_comm]
    rfl
  refine ⟨zRoom,⟨⟨z,⟨tu,raised⟩,rfl⟩,?_⟩,?_⟩
  · intro old
    have low := old.2
    rw [B.band_height zb] at low
    nlinarith [sq_nonneg z.2]
  · rw [B.upper_decomposition (hb.trans ba) ht width room]
    change x ∈ frontier (upperRegion D G c) ↔ _
    refine Iff.trans ?_ edge
    constructor
    · intro xf
      apply Eq.symm
      apply high.eq_or_lt.resolve_right
      intro strict
      apply xf.2
      apply mem_interior_iff_mem_nhds.mpr
      have sr : ContDiff ℝ ∞ (raisedHeight (a^2) t (t^2)) :=
        ((contDiff_snd.pow 2).sub (contDiff_fst.pow 2)).add (saddleLift_smooth ..)
      have cont : ContinuousAt (Prod.snd ∘ G) x := by
        apply ((continuous_const.add (sr.continuous.comp B.sCoord.continuous)).continuousAt
          (x := x)).congr_of_eventuallyEq
        filter_upwards [B.openU.mem_nhds u] with y hy using B.on_source hy
      filter_upwards [mem_interior_iff_mem_nhds.mp inside,cont (Ioi_mem_nhds strict)] with y yd yh
      exact ⟨yd,yh.le⟩
    · intro eq
      exact mark_mem_frontier ⟨interior_subset inside,eq⟩
        (B.regular_below_upper (sq_pos_of_pos (hb.trans ba)) ht (sq_pos_of_pos ht) u eq.le)

end SaddleBox
end Submission.Obl.Piccirillo__crossSaddleWithRibbonImmersion
