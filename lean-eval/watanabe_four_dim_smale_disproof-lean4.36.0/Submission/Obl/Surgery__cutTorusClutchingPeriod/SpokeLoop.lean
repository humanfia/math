import Submission.Obl.Surgery__cutTorusClutchingPeriod.SpokeForms
import Submission.Obl.Surgery__cutTorusClutchingPeriod.ExteriorNormalization

namespace Submission.Obl.Surgery__cutTorusClutchingPeriod.Spoke

open Submission.Lib TetrahedronIntegral TetrahedronTorus DiskCoordinates Set Function
open scoped ContDiff Manifold

noncomputable section

inductive Side where
  | bottom | top | left | right
  deriving DecidableEq

namespace Side

def base : Side → ℝ → Base
  | bottom,t => (0,t)
  | top,t => (1,t)
  | left,s => (s,0)
  | right,s => (s,1)

def clock : Side → Bool → ℝ → ℝ
  | top,_,t => angle t
  | right,true,_ => 1
  | _,_,_ => 0

theorem smooth_base (i : Side) : ContDiff ℝ ∞ i.base := by cases i <;> unfold base <;> fun_prop

theorem smooth_clock (i : Side) (b : Bool) : ContDiff ℝ ∞ (i.clock b) := by
  cases i <;> cases b <;> first | exact smooth_angle | exact contDiff_const

theorem clock_mem (i : Side) (b : Bool) (s : ℝ) : i.clock b s ∈ Icc (0:ℝ) 1 := by
  cases i <;> cases b <;> first | exact angle_mem _ | norm_num [clock]

theorem panel_side {i : Side} {b : Bool} {t : ℝ} (hv : valid b (i.base t)) (w : ℝ) :
    panel b (i.base w) = (1,i.clock b w) := by
  cases i <;> cases b
  · exact low_bottom _
  · norm_num [valid,base] at hv
  · norm_num [valid,base] at hv
  · exact high_top _
  · exact (ends_left _).1
  · exact (ends_left _).2
  · exact (ends_right _).1
  · exact (ends_right _).2

theorem clutch_clock (T : CutTorus) (i : Side) (b : Bool) (w : ℝ) :
    T.clutch (i.clock b w) = T.clutch (i.clock false w) := by
  cases i <;> cases b <;> try rfl
  simpa [clock] using T.periodic_clutch 0

end Side

variable (T : CutTorus)

def fiber : DiskDiffeomorphism := (T.clutch 0).symm
def fiberChange : DiskCoordinates Base := ⟨fun _ ↦ fiber T,(fiber T).contMDiff.contDiff.comp contDiff_snd⟩
def seam : DiskCoordinates ℝ := ⟨T.clutch,T.smooth_clutch⟩
def transition : DiskCoordinates ℝ :=
  ((seam T).symm.reparam (fun _ ↦ 0) contDiff_const).trans ((seam T).reparam angle smooth_angle)

theorem transition_zero : ⇑((transition T).map 0) = id := by
  funext x
  change T.clutch (angle 0) (fiber T x) = x
  rw [angle_zero (by norm_num),fiber,Diffeomorph.apply_symm_apply]

theorem transition_one : ⇑((transition T).map 1) = id := by
  funext x
  change T.clutch (angle 1) (fiber T x) = x
  rw [angle_one (by norm_num),show T.clutch 1 = T.clutch 0 by simpa using T.periodic_clutch 0,
    fiber,Diffeomorph.apply_symm_apply]

theorem seam_fixed : ∃ r < (1:ℝ), ∀ t ∈ Icc (0:ℝ) 1, FixedOutside (T.clutch t) r := by
  obtain ⟨r,hr,h⟩ := T.collar
  exact ⟨r,hr,fun t ht x hx ↦ (h (0,t) ⟨left_mem_Icc.mpr zero_le_one,ht⟩ x hx).1⟩

variable {T} (D : RadialCylinder T)

def basedFrame (z : Base × E) :=
  (gluedValue D.frame (z.1,fiber T z.2)).comp (fderiv ℝ (fiber T) z.2)

def basedCoord (z : Base × E) := gluedValue D.coord (z.1,fiber T z.2)

theorem smooth_basedFrame : ContDiff ℝ ∞ (basedFrame D) := by
  have hf := (fiber T).contMDiff.contDiff
  exact ((smooth_gluedValue D.smooth_frame).comp (contDiff_fst.prodMk (hf.comp contDiff_snd))).clm_comp
    ((hf.fderiv_right (by simp : ∞ + 1 ≤ ∞)).comp contDiff_snd)

theorem smooth_basedCoord : ContDiff ℝ ∞ (basedCoord D) :=
  (smooth_gluedValue D.smooth_coord).comp (contDiff_fst.prodMk ((fiber T).contMDiff.contDiff.comp contDiff_snd))

theorem side_frame (i : Side) (t : ℝ) (x : E) :
    basedFrame D (i.base t,x) = fderiv ℝ ((T.clutch (i.clock false t)) ∘ fiber T) x := by
  obtain ⟨b,hv⟩ := exists_valid (i.base t)
  rw [basedFrame,frame_eq D hv,i.panel_side hv,D.rim_frame _ (i.clock_mem b t),i.clutch_clock T b,
    fderiv_comp x ((T.clutch _).contMDiff.contDiff.differentiable (by simp) _)
      ((fiber T).contMDiff.contDiff.differentiable (by simp) _)]

theorem side_coord (i : Side) (t : ℝ) (x : E) :
    basedCoord D (i.base t,x) = T.clutch (i.clock false t) (fiber T x) := by
  obtain ⟨b,hv⟩ := exists_valid (i.base t)
  rw [basedCoord,coord_eq D hv,i.panel_side hv,D.rim_coord _ (i.clock_mem b t),i.clutch_clock T b]

theorem frame_mark {i : Side} (hi : i ≠ .top) (t : ℝ) (x : E) :
    basedFrame D (i.base t,x) = ContinuousLinearMap.id ℝ E := by
  rw [side_frame]
  have h : (T.clutch (i.clock false t)) ∘ fiber T = id := by
    cases i <;> first | contradiction | exact funext (T.clutch 0).apply_symm_apply
  rw [h,fderiv_id]

theorem based_collar : ∃ r < (1:ℝ), ∀ q ∈ square, ∀ x : E, r < ‖x‖ →
    (transition T).map q.2 x = x ∧ basedFrame D (q,x) = ContinuousLinearMap.id ℝ E := by
  obtain ⟨r,hr,h⟩ := seam_fixed T
  obtain ⟨c,hc,hF⟩ := D.collar
  refine ⟨max r c,max_lt hr hc,?_⟩
  intro q _ x hx
  obtain ⟨b,hv⟩ := exists_valid q
  have hf : FixedOutside (fiber T) r := (h 0 (left_mem_Icc.mpr zero_le_one)).symm
  have hxr := (le_max_left r c).trans_lt hx
  refine ⟨(hf.trans (h _ (angle_mem _))) x hxr,?_⟩
  simp only [basedFrame,frame_eq D hv,hf x hxr,hF _ (panel_mem ..) _ ((le_max_right r c).trans_lt hx),
    ← d_coe,hf.derivative x hxr]
  rfl

def loop : SmoothLoop :=
  smoothLoopFromChart (transition T).map (basedFrame D) (transition T).smooth (smooth_basedFrame D)
    (fun q _ x ↦ by
      obtain ⟨b,hv⟩ := exists_valid q
      unfold basedFrame
      rw [frame_eq D hv]
      exact (D.invertible _ (panel_mem ..) _).comp
        (show Bijective ⇑(fderiv ℝ (fiber T) x) from (d_coe _ _) ▸ (d (fiber T) x).bijective))
    (fun t _ x ↦ frame_mark D (i := .bottom) (by decide) t x)
    (fun t _ x ↦ side_frame D .top t x)
    (fun _ ht ↦ by
      rcases ht with rfl | rfl
      · exact ⟨congrFun (transition_zero T),fun s _ ↦ frame_mark D (i := .left) (by decide) s⟩
      · exact ⟨congrFun (transition_one T),fun s _ ↦ frame_mark D (i := .right) (by decide) s⟩)
    (based_collar D)

theorem loop_motion (t : ℝ) (x : E) : (loop D).motion (t,x) = T.clutch (angle t) (fiber T x) := rfl
theorem loop_frame : (loop D).frame = basedFrame D := rfl

def shift (z : Base × E) := basedCoord D z - z.2

theorem shift_supported : ∃ r : ℝ, ∀ q ∈ square, ∀ x, r < ‖x‖ → shift D (q,x) = 0 := by
  obtain ⟨r,_,h⟩ := seam_fixed T
  obtain ⟨c,hc⟩ := D.coord_fixed
  refine ⟨max r c,?_⟩
  intro q _ x hx
  obtain ⟨b,hv⟩ := exists_valid q
  have hf : FixedOutside (fiber T) r := (h 0 (left_mem_Icc.mpr zero_le_one)).symm
  simp only [shift,basedCoord,hf x ((le_max_left r c).trans_lt hx),coord_eq D hv,
    hc _ (panel_mem ..) _ ((le_max_right r c).trans_lt hx),sub_self]

def displacement : ExteriorChord.Displacement := by
  let r := (shift_supported D).choose
  have hr := (shift_supported D).choose_spec
  have hs : ContDiff ℝ ∞ (shift D) := (smooth_basedCoord D).sub contDiff_snd
  have hc : IsCompact (square ×ˢ Metric.closedBall (0:E) r) :=
    (isCompact_Icc.prod isCompact_Icc).prod (isCompact_closedBall _ _)
  have hb := hc.bddAbove_image hs.continuous.norm.continuousOn
  let C := hb.choose
  exact ⟨shift D,hs,max 0 C,fun q hq x ↦ by
    by_cases hx : ‖x‖ ≤ r
    · exact (hb.choose_spec (mem_image_of_mem _ (show (q,x) ∈ square ×ˢ Metric.closedBall (0:E) r from
        ⟨hq,by simpa using hx⟩))).trans (le_max_right _ _)
    · rw [hr _ hq _ (lt_of_not_ge hx),norm_zero]
      exact le_max_left _ _,r,hr⟩

theorem side_shift {q : Base} (hs : q.1 = 0 ∨ q.1 = 1 ∨ q.2 = 0 ∨ q.2 = 1) (x : E) :
    (ExteriorChord.frozen (loop D)).shift (q,x) = (displacement D).shift (q,x) := by
  rcases q with ⟨s,t⟩
  change s • ((loop D).motion (t,x) - x) = basedCoord D ((s,t),x) - x
  rcases hs with h | h | h | h
  · subst_vars
    rw [show basedCoord D ((0,t),x) = _ from side_coord D .bottom t x]
    simp [Side.clock,fiber]
  · subst_vars
    rw [show basedCoord D ((1,t),x) = _ from side_coord D .top t x]
    simp [Side.clock,loop_motion]
  · subst_vars
    rw [show basedCoord D ((s,0),x) = _ from side_coord D .left s x]
    simp [Side.clock,loop_motion,angle_zero (by norm_num : (0:ℝ) ≤ 3/8),fiber]
  · subst_vars
    rw [show basedCoord D ((s,1),x) = _ from side_coord D .right s x]
    simp [Side.clock,loop_motion,angle_one (by norm_num : (5/8:ℝ) ≤ 1),
      show T.clutch 1 = T.clutch 0 by simpa using T.periodic_clutch 0,fiber]

end
end Submission.Obl.Surgery__cutTorusClutchingPeriod.Spoke
