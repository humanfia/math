-- Adapted from LOT o069/x0162, 9ead201, Submission/Obl/Surgery__normalizeFramedTorusPeriod/ExteriorTrace.lean.
import Submission.Obl.Surgery__localizedTetrahedronTori.Normalization.Exterior

namespace Submission.Obl.Surgery__localizedTetrahedronTori.Normalization.Exterior

open Submission.Lib TetrahedronIntegral ClutchingCylinder FramedTorusCharts
open Surgery__cutTorusClutchingPeriod Surgery__cutTorusClutchingPeriod.Panels
open Configuration__existsClutchingPropagator (pull_eq_of_value)
open Set Function Filter Topology
open scoped ContDiff

noncomputable section

def farRadius (C : Chart) := max C.exterior.choose (radius C + bound C + 3)

theorem farRadius_gt (C : Chart) : 2 < farRadius C :=
  lt_of_lt_of_le (by linarith [radius_pos C,show 1 < bound C from (exists_bound C).choose_spec.1]) (le_max_right ..)

theorem moved_far (C : Chart) {z : Pairs} (hq : z.2.1 ∈ square)
    (hr : farRadius C < max ‖z.2.2.1‖ ‖z.2.2.2‖) : moved C z = full C z := by
  by_cases hb : 1 < ‖z.2.2.1‖ ∧ 1 < ‖z.2.2.2‖
  · obtain ⟨fx,ox⟩ := frozen_fixed C hq hb.1
    obtain ⟨fy,oy⟩ := frozen_fixed C hq hb.2
    have he : target C z = old C z := by unfold target old chord; dsimp; rw [fx,ox,fy,oy]
    simp [moved,full,blend,he]
  have hbnd (x : E) (hx : ‖x‖ ≤ 1) : ‖frozen C (z.2.1,x)‖ ≤ bound C := ((exists_bound C).choose_spec.2 _ hq x).2 hx
  have hr' := (le_max_right C.exterior.choose (radius C + bound C + 3)).trans_lt hr
  have hpos := radius_pos C
  have hbig := (farRadius_gt C).trans hr
  have hh : radius C + 1 < ‖target C z‖ := by
    unfold target chord; dsimp
    rcases le_total ‖z.2.2.1‖ ‖z.2.2.2‖ with h|h
    · rw [max_eq_right h] at hr' hbig
      have hx : ‖z.2.2.1‖ ≤ 1 := le_of_not_gt (fun hh ↦ hb ⟨hh,by linarith⟩)
      rw [(frozen_fixed C hq (show 1 < ‖z.2.2.2‖ by linarith)).1]
      linarith [norm_sub_norm_le z.2.2.2 (frozen C (z.2.1,z.2.2.1)),hbnd _ hx]
    · rw [max_eq_left h] at hr' hbig
      have hy : ‖z.2.2.2‖ ≤ 1 := le_of_not_gt (fun hh ↦ hb ⟨by linarith,hh⟩)
      rw [(frozen_fixed C hq (show 1 < ‖z.2.2.1‖ by linarith)).1,norm_sub_rev]
      linarith [norm_sub_norm_le z.2.2.1 (frozen C (z.2.1,z.2.2.2)),hbnd _ hy]
  have hw : weight C z = 1 := Real.smoothTransition.one_of_one_le (by nlinarith [sq_nonneg (‖target C z‖-radius C-1)])
  simp [moved,full,hw]

def position (C : Chart) : ExteriorPosition where
  position z := C.far z.2 + z.1 • (frozen C z.2 - C.far z.2)
  smooth := (C.smooth_far.comp contDiff_snd).add (contDiff_fst.smul (((smooth_frozen C).comp contDiff_snd).sub (C.smooth_far.comp contDiff_snd)))
  outside a q hq x hx := by simp [(frozen_fixed C hq hx).1,(frozen_fixed C hq hx).2]

theorem position_chord (C : Chart) : (position C).chord = full C := by
  funext z
  unfold ExteriorPosition.chord position full blend target old chord; dsimp
  module

theorem ordinary (C : Chart) {z : Pairs} (hq : z.2.1 ∈ square) (hd : Good z)
    (hr : farRadius C < max ‖z.2.2.1‖ ‖z.2.2.2‖) :
    pairForm (original C + form C) z = ang (full C) z := by
  have ho : pairForm (original C) z = ang (old C) z :=
    (original_pair C hd).trans ((pull_eq_of_value Prod.snd (C.exterior.choose_spec.2 z.2 hq hd
      ((le_max_left ..).trans_lt hr))).trans (test_ang (chord C.far) differentiableAt_snd (smooth_chord C.smooth_far)))
  let S : Set Pairs := univ ×ˢ (square ×ˢ univ)
  have hs : z ∈ S := ⟨trivial,hq,trivial⟩
  have hm : ang (moved C) z = ang (full C) z := by
    apply ExteriorChord.pull_eq_nearWithin _ hs
      ((uniqueDiffOn_univ.prod (((uniqueDiffOn_Icc zero_lt_one).prod (uniqueDiffOn_Icc zero_lt_one)).prod uniqueDiffOn_univ)) z hs)
      _ ((smooth_moved C).differentiable (by simp) _) ((smooth_full C).differentiable (by simp) _)
    have hc : Continuous (fun w : Pairs ↦ max ‖w.2.2.1‖ ‖w.2.2.2‖) := by fun_prop
    filter_upwards [self_mem_nhdsWithin,nhdsWithin_le_nhds (hc.continuousAt.eventually_const_lt hr)] with w hw hf using moved_far C hw.2.1 hf
  rw [pair_add,Pi.add_apply,ho,on_pair C hd,pair,Pi.sub_apply,hm]
  abel

end
end Submission.Obl.Surgery__localizedTetrahedronTori.Normalization.Exterior
