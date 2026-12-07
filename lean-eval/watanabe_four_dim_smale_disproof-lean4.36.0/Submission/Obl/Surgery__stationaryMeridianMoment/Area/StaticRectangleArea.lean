-- Adapted from o050/x0157, eeb84c5, Submission/Lib/StationaryMeridianArea/StaticRectangleArea.lean.
-- Adapted from: here:o050
import Submission.Obl.Surgery__stationaryMeridianMoment.Area.StaticVertexFields
import Submission.Obl.Surgery__stationaryMeridianMoment.Area.MeridianRectangle

/-! # The signed area of the physical stationary meridian rectangle

For every allowed stationary motion and every allowed flag field, the
compressed positive and negative tunnel circles on every upper-cap ray
have normalized area minus one in height, inward-radius order. -/

namespace Submission.Obl.Surgery__stationaryMeridianMoment.Area.StaticRectangleArea

open Submission.Lib.SurgeryVertex
open Submission.Lib.StaticSurgeryCoordinates
open StaticVertexFields GreenRectangle Set Filter Topology MeasureTheory
open scoped unitInterval ContDiff
noncomputable section

variable (S : Stationary) (F : S.Flags)

private abbrev M := model S.push

def fields (w : ℂ) (q : Q) : ℂ × ℂ := tunnels S F (rayPoint S w q)

theorem fields_smooth (w : ℂ) : ContDiff ℝ ∞ (fields S F w) := by
  have h : ContDiff ℝ ∞ (fun q : Q ↦ StaticRayCone.rad (M S) q.2) :=
    ((contDiff_const.sub contDiff_snd).mul contDiff_const).add (contDiff_snd.mul contDiff_const)
  have hr : ContDiff ℝ ∞ (rayPoint S w) := contDiff_fst.prodMk (h.smul contDiff_const)
  exact (tunnels_smooth S F).comp hr

/-- Continuously extend the pair from a neighborhood of the closed
rectangle to the plane. The clamp only changes points far from the rectangle. -/
private def radius (t : ℝ) : ℝ :=
  max (S.push.r/4) (min (2*S.push.R) (StaticRayCone.rad (M S) t))

private theorem radius_continuous : Continuous (radius S) := by
  unfold radius StaticRayCone.rad
  fun_prop

private theorem radius_bounds (t : ℝ) : S.push.r/4 ≤ radius S t ∧ radius S t ≤ 2*S.push.R :=
  ⟨le_max_left _ _,max_le (by linarith [S.push.room,S.push.positive]) (min_le_left _ _)⟩

private def page (w : Cap S) (q : Q) : Page := (q.1,radius S q.2 • StaticRayCone.direction w)

private theorem page_cont (w : Cap S) : Continuous (page S w) :=
  continuous_fst.prodMk (((radius_continuous S).comp continuous_snd).smul continuous_const)

private theorem horiz (w : Cap S) (q : Q) : ‖(page S w q).2.fst‖ ≤ 1/2 := by
  have h := radius_bounds S q.2
  change ‖(radius S q.2 • StaticRayCone.direction w).fst‖ ≤ _
  rw [WithLp.smul_fst,norm_smul,Real.norm_eq_abs,abs_of_nonneg (by linarith [h.1,S.push.positive])]
  have he := mul_le_mul h.2 (StaticRayCone.direction_bound w.val) (norm_nonneg _)
    (show 0 ≤ 2*S.push.R by linarith [S.push.positive,S.push.room])
  have hw : S.push.R * ‖w.val‖ ≤ 1/4 := w.prop
  linarith only [he,show 2*S.push.R*‖w.val‖ ≤ 1/2 by linarith]

private theorem avoids (w : Cap S) (q : Q) :
    (tunnels S F (page S w q)).1 ≠ 0 ∧ (tunnels S F (page S w q)).2 ≠ 0 := by
  let p := page S w q
  have he {a : ℂ} (ha : ‖a‖ = 1) : 0 < ‖p.2.fst - a‖ := by
    have h := norm_sub_norm_le a p.2.fst
    rw [norm_sub_rev,ha] at h
    linarith [horiz S w q]
  have hp := trajectory_clear S F .peg (t := ⟨level p.1,level_mem _⟩) (p := p) (he norm_one)
  have ht := trajectory_clear S F .tunnel (t := ⟨level p.1,level_mem _⟩) (p := p) (he (a := -1) (by simp))
  refine ⟨TunnelAxes.coordinate_ne (sub_ne_zero.mp (norm_pos_iff.mp hp)),
    TunnelAxes.coordinate_ne (fun eq ↦ (sub_ne_zero.mp (norm_pos_iff.mp ht)) (neg_eq_iff_eq_neg.mp eq))⟩

private def extended (w : Cap S) : C(Q,TunnelAxes.Torus) where
  toFun q := (⟨_,(avoids S F w q).1⟩,⟨_,(avoids S F w q).2⟩)
  continuous_toFun := by
    have h := (tunnels_smooth S F).continuous.comp (page_cont S w)
    exact (h.fst.subtype_mk _).prodMk (h.snd.subtype_mk _)

private theorem page_germ (w : Cap S) {x : Q} (hx : x ∈ box) :
    page S w =ᶠ[𝓝 x] rayPoint S w := by
  have ht : x.2 ∈ Icc (0:ℝ) 1 := ⟨hx.1.2,hx.2.2⟩
  have h := StaticRayCone.rad_bounds (M S) ⟨x.2,ht⟩
  have lo : S.push.r/4 < StaticRayCone.rad (M S) x.2 := by
    have h₁ : S.push.r/2 ≤ StaticRayCone.rad (M S) x.2 := h.1
    linarith [S.push.positive]
  have hi : StaticRayCone.rad (M S) x.2 < 2*S.push.R := by
    have h₂ : StaticRayCone.rad (M S) x.2 ≤ S.push.R := h.2
    linarith [S.push.room,S.push.positive]
  have hc : Continuous (fun y : Q ↦ StaticRayCone.rad (M S) y.2) := by
    unfold StaticRayCone.rad; fun_prop
  filter_upwards [hc.continuousAt.eventually (lt_mem_nhds lo),
    hc.continuousAt.eventually (gt_mem_nhds hi)] with y hl hr
  change (y.1, max _ (min _ _) • _) = _
  rw [min_eq_right hr.le,max_eq_right hl.le]
  rfl

private theorem agrees (w : Cap S) (s t : I) : extended S F w (s,t) = rectangle S F w (s,t) := by
  have hx : ((s,t) : Q) ∈ box := ⟨⟨s.prop.1,t.prop.1⟩,⟨s.prop.2,t.prop.2⟩⟩
  have h := congrArg (tunnels S F) (page_germ S w hx).eq_of_nhds
  exact Prod.ext (Subtype.ext (congrArg Prod.fst h)) (Subtype.ext (congrArg Prod.snd h))

/-- The density uses the exact normalized rows of the public surgery
vertex definition. The first field is the positive tunnel and the radius
runs from the outer wall toward the marked ball. -/
theorem area (w : Cap S) :
    (∫ q in box, MeridianRectangle.density (fields S F w) q) = -1 := by
  refine MeridianRectangle.area (fields S F w) (fun _ _ ↦ (fields_smooth S F w).contDiffAt)
    (extended S F w) ?_ (StaticRayCone.top _ w) (StaticRayCone.top_homotopic _ w) ?_ ?_ ?_ ?_
  · intro x hx
    exact (page_germ S w hx).fun_comp (tunnels S F)
  · intro t; exact (agrees S F w 0 t).trans (rectangle_bottom S F w t)
  · intro s; exact (agrees S F w s 0).trans (rectangle_outer S F w s)
  · intro s; exact (agrees S F w s 1).trans (rectangle_inner S F w s)
  · intro t; exact (agrees S F w 1 t).trans (rectangle_top S F w t)

end
end Submission.Obl.Surgery__stationaryMeridianMoment.Area.StaticRectangleArea
