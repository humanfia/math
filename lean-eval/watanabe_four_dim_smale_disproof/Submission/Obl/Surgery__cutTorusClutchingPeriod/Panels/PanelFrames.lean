import Submission.Obl.Surgery__cutTorusClutchingPeriod.Panels.PanelRegularity

/- Adapted from this LOT tree, o003, x0014 at ca11e08, PanelFrames.lean. -/

/-! # The frame field on the radial cylinder -/

namespace Submission.Obl.Surgery__cutTorusClutchingPeriod.Panels.PanelFrames

open Set Filter Topology
open Submission.Lib Submission.Lib.TetrahedronIntegral Submission.Lib.TetrahedronTorus
open Submission.Obl.Surgery__cutTorusClutchingPeriod.Panels
open Submission.Obl.Surgery__cutTorusClutchingPeriod.Panels.CutPanelMaps
open Submission.Obl.Surgery__cutTorusClutchingPeriod.Panels.CutPanels
open scoped ContDiff Manifold

noncomputable section

abbrev Field := Base × E → E →L[ℝ] E

def radial (h : ℝ → ℝ) (A : Field) (z : Base × E) := A (base h z.1,z.2)
def fiber (T : CutTorus) (A : Field) (z : Base × E) :=
  (A (z.1,T.clutch z.1.2 z.2)).comp (spatial T (z.1.2,z.2))

theorem smooth_radial {h : ℝ → ℝ} (hh : ContDiff ℝ ∞ h) {A : Field} (ha : ContDiff ℝ ∞ A) :
    ContDiff ℝ ∞ (radial h A) := ha.comp (((smooth_base hh).comp contDiff_fst).prodMk contDiff_snd)

theorem smooth_fiber (T : CutTorus) {A : Field} (ha : ContDiff ℝ ∞ A) : ContDiff ℝ ∞ (fiber T A) := by
  have hj : ContDiff ℝ ∞ (fun z : Base × E ↦ (z.1.2,z.2)) := by fun_prop
  exact (ha.comp (contDiff_fst.prodMk (T.smooth_clutch.comp hj))).clm_comp ((smooth_spatial T).comp hj)

variable {T : CutTorus}

def inner (H : CutCap.Filling T) := radial leftClock (CutCap.capFrame H)
def band (T : CutTorus) := radial middleClock T.frame
def outer (H : CutCap.Filling T) := fiber T (radial rightClock (CutCap.capFrame H))

def frame (H : CutCap.Filling T) : Field :=
  inner H + band T + outer H - radial (fun _ ↦ 0) T.frame - radial (fun _ ↦ 1) T.frame

theorem smooth (H : CutCap.Filling T) : ContDiff ℝ ∞ (frame H) := by
  have hi : ContDiff ℝ ∞ (inner H) := smooth_radial smooth_leftClock (CutCap.smooth_capFrame H)
  have hm : ContDiff ℝ ∞ (band T) := smooth_radial smooth_middleClock T.smooth_frame
  have ho : ContDiff ℝ ∞ (outer H) := smooth_fiber T (smooth_radial smooth_rightClock (CutCap.smooth_capFrame H))
  exact (((hi.add hm).add ho).sub (smooth_radial contDiff_const T.smooth_frame)).sub
    (smooth_radial contDiff_const T.smooth_frame)

theorem inner_end (H : CutCap.Filling T) {z : Base × E} (hs : 1/3 ≤ z.1.1) :
    inner H z = T.frame ((0,z.1.2),z.2) := by
  simp [inner,radial,base,CutCap.capFrame,left_one hs,CutCap.delay_rim (s := 1) (by norm_num),H.rim]

theorem outer_end (H : CutCap.Filling T) {z : Base × E} (hs : z.1.1 ≤ 2/3) :
    outer H z = T.frame ((1,z.1.2),z.2) := by
  rw [T.frame_seam]
  simp [outer,fiber,radial,base,CutCap.capFrame,right_one hs,CutCap.delay_rim (s := 1) (by norm_num),H.rim,spatial]

theorem frame_left (H : CutCap.Filling T) {z : Base × E} (hs : z.1.1 ≤ 1/3) : frame H z = inner H z := by
  have h : middleClock z.1.1 = 0 := Real.smoothTransition.zero_of_nonpos (by linarith)
  simp only [frame,Pi.sub_apply,Pi.add_apply,outer_end H (by linarith : z.1.1 ≤ 2/3),band,radial,base,h]
  abel

theorem frame_middle (H : CutCap.Filling T) {z : Base × E} (h₀ : 1/3 ≤ z.1.1) (h₁ : z.1.1 ≤ 2/3) :
    frame H z = band T z := by
  simp only [frame,Pi.sub_apply,Pi.add_apply,inner_end H h₀,outer_end H h₁,radial,base]
  abel

theorem frame_right (H : CutCap.Filling T) {z : Base × E} (hs : 2/3 ≤ z.1.1) : frame H z = outer H z := by
  have h : middleClock z.1.1 = 1 := Real.smoothTransition.one_of_one_le (by linarith)
  simp only [frame,Pi.sub_apply,Pi.add_apply,inner_end H (by linarith : 1/3 ≤ z.1.1),band,radial,base,h]
  abel

theorem spatial_bijective (T : CutTorus) (t : ℝ) (x : E) : Function.Bijective (spatial T (t,x)) := by
  change Function.Bijective (fderiv ℝ (T.clutch t) x)
  rw [← show mfderiv 𝓘(ℝ,E) 𝓘(ℝ,E) (T.clutch t) x = fderiv ℝ (T.clutch t) x from mfderiv_eq_fderiv]
  exact ((T.clutch t).isInvertible_mfderiv (by simp)).bijective

theorem invertible (H : CutCap.Filling T) {z : Base × E} (ht : z.1.2 ∈ Icc 0 1) :
    Function.Bijective (frame H z) := by
  by_cases h : z.1.1 ≤ 1/3
  · rw [frame_left H h]
    exact H.bijective (CutCap.delay (leftClock z.1.1),z.1.2) ⟨CutCap.delay_mem _,ht⟩ _
  by_cases h' : 2/3 ≤ z.1.1
  · rw [frame_right H h']
    exact (H.bijective (CutCap.delay (rightClock z.1.1),z.1.2) ⟨CutCap.delay_mem _,ht⟩ _).comp (spatial_bijective T _ _)
  · rw [frame_middle H (le_of_not_ge h) (le_of_not_ge h')]
    exact T.frame_bijective (middleClock z.1.1,z.1.2) ⟨middle_mem _,ht⟩ _

def Periodic (A : Field) := ∀ s x, Function.Periodic (fun t ↦ A ((s,t),x)) 1

theorem Periodic.radial {A : Field} (ha : Periodic A) (h : ℝ → ℝ) : Periodic (PanelFrames.radial h A) :=
  fun s x ↦ ha (h s) x

theorem Periodic.fiber {A : Field} (ha : Periodic A) (T : CutTorus) : Periodic (PanelFrames.fiber T A) := by
  intro s x t
  have hg := T.periodic_clutch t
  change (A ((s,t+1),T.clutch (t+1) x)).comp (fderiv ℝ (T.clutch (t+1)) x) = _
  rw [hg,show A ((s,t+1),T.clutch t x) = A ((s,t),T.clutch t x) from ha _ _ _]
  rfl

theorem periodic (H : CutCap.Filling T) : Periodic (frame H) := by
  have hc : Periodic (CutCap.capFrame H) := fun s x ↦ H.periodic (CutCap.delay s) x
  have ht : Periodic T.frame := T.periodic_frame
  intro s x t
  change inner H _ + band T _ + outer H _ - radial (fun _ ↦ 0) T.frame _ - radial (fun _ ↦ 1) T.frame _ = _
  rw [show inner H ((s,t+1),x) = inner H ((s,t),x) from hc.radial leftClock _ _ _,
    show band T ((s,t+1),x) = band T ((s,t),x) from ht.radial middleClock _ _ _,
    show outer H ((s,t+1),x) = outer H ((s,t),x) from ((hc.radial rightClock).fiber T) _ _ _,
    show radial (fun _ ↦ 0) T.frame ((s,t+1),x) = radial (fun _ ↦ 0) T.frame ((s,t),x) from ht _ _ _,
    show radial (fun _ ↦ 1) T.frame ((s,t+1),x) = radial (fun _ ↦ 1) T.frame ((s,t),x) from ht _ _ _]
  rfl

theorem collar (H : CutCap.Filling T) : ∃ c < (1:ℝ), ∀ q ∈ square, ∀ x : E, c < ‖x‖ →
    frame H (q,x) = ContinuousLinearMap.id ℝ E := by
  obtain ⟨b,hb,hB⟩ := T.collar
  obtain ⟨c,hc,hC⟩ := H.collar
  refine ⟨max b c,max_lt hb hc,?_⟩
  intro q hq x hx
  have h₀ := (le_max_left b c).trans_lt hx
  have h₁ := (le_max_right b c).trans_lt hx
  have hg := (hB q hq x h₀).1
  have hD : spatial T (q.2,x) = ContinuousLinearMap.id ℝ E := by
    have he : (T.clutch q.2 : E → E) =ᶠ[𝓝 x] id := by
      filter_upwards [continuousAt_const.eventually_lt continuous_norm.continuousAt h₀] with y hy
      exact (hB q hq y hy).1
    exact he.fderiv_eq.trans (fderiv_id ..)
  by_cases hl : q.1 ≤ 1/3
  · rw [frame_left H (z := (q,x)) hl]
    exact hC (CutCap.delay (leftClock q.1),q.2) ⟨CutCap.delay_mem _,hq.2⟩ _ h₁
  by_cases hr : 2/3 ≤ q.1
  · rw [frame_right H (z := (q,x)) hr]
    change (H.frame ((CutCap.delay (rightClock q.1),q.2),T.clutch q.2 x)).comp (spatial T (q.2,x)) = _
    rw [hg,hC (CutCap.delay (rightClock q.1),q.2) ⟨CutCap.delay_mem _,hq.2⟩ _ h₁,hD]
    rfl
  · rw [frame_middle H (z := (q,x)) (le_of_not_ge hl) (le_of_not_ge hr)]
    exact (hB (middleClock q.1,q.2) ⟨middle_mem _,hq.2⟩ _ h₀).2

theorem center (H : CutCap.Filling T) {z : Base × E} (hs : z.1.1 ≤ 1/3) (hl : leftClock z.1.1 ≤ 1/3) :
    frame H z = ContinuousLinearMap.id ℝ E := by
  rw [frame_left H hs]
  simp [inner,radial,base,CutCap.capFrame,CutCap.delay_center hl,H.center]

theorem rim (H : CutCap.Filling T) {z : Base × E} (hs : 2/3 ≤ z.1.1) (hr : rightClock z.1.1 ≤ 1/3) :
    frame H z = spatial T (z.1.2,z.2) := by
  rw [frame_right H hs]
  simp [outer,fiber,radial,base,CutCap.capFrame,CutCap.delay_center hr,H.center]

end

end Submission.Obl.Surgery__cutTorusClutchingPeriod.Panels.PanelFrames
