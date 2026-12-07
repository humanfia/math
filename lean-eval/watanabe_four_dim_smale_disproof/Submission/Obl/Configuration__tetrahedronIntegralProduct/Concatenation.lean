import Submission.Obl.Configuration__tetrahedronIntegralProduct.TimeChange

namespace Submission.Obl.Configuration__tetrahedronIntegralProduct

open Set Submission.Lib Submission.Lib.TetrahedronIntegral
open scoped ContDiff

noncomputable section

def firstTime (t : ℝ) := Real.smoothTransition (2 * t)
def secondTime (t : ℝ) := Real.smoothTransition (2 * t - 1)

theorem firstTime_smooth : ContDiff ℝ ∞ firstTime := by unfold firstTime; fun_prop
theorem secondTime_smooth : ContDiff ℝ ∞ secondTime := by unfold secondTime; fun_prop

theorem firstTime_mem (t : ℝ) : firstTime t ∈ Icc 0 1 :=
  ⟨Real.smoothTransition.nonneg _, Real.smoothTransition.le_one _⟩
theorem secondTime_mem (t : ℝ) : secondTime t ∈ Icc 0 1 :=
  ⟨Real.smoothTransition.nonneg _, Real.smoothTransition.le_one _⟩

theorem firstTime_one {t : ℝ} (ht : 1 / 2 ≤ t) : firstTime t = 1 :=
  Real.smoothTransition.one_of_one_le (by linarith)
theorem secondTime_zero {t : ℝ} (ht : t ≤ 1 / 2) : secondTime t = 0 :=
  Real.smoothTransition.zero_of_nonpos (by linarith)

theorem firstTime_monotone : Monotone firstTime :=
  fun _ _ h ↦ Real.smoothTransition.monotone (by linarith)
theorem secondTime_monotone : Monotone secondTime :=
  fun _ _ h ↦ Real.smoothTransition.monotone (by linarith)

private theorem smoothTransition_strictMonoOn : StrictMonoOn Real.smoothTransition (Icc 0 1) := by
  intro x hx y hy hxy
  have hneg : expNegInvGlue x < expNegInvGlue y := by
    rcases hx.1.eq_or_lt with rfl | hx'
    · simpa using expNegInvGlue.pos_of_pos hxy
    · simp [expNegInvGlue, hx'.not_ge, (hx'.trans hxy).not_ge, inv_lt_inv₀ (hx'.trans hxy) hx', hxy]
  have hyx := expNegInvGlue.monotone (show 1 - y ≤ 1 - x by linarith)
  have hx1 := expNegInvGlue.pos_of_pos (show 0 < 1 - x from sub_pos.mpr (hxy.trans_le hy.2))
  unfold Real.smoothTransition
  rw [div_lt_div_iff₀ (Real.smoothTransition.pos_denom _) (Real.smoothTransition.pos_denom _)]
  nlinarith [mul_le_mul_of_nonneg_left hyx (expNegInvGlue.nonneg x), mul_lt_mul_of_pos_right hneg hx1]

theorem firstTime_injOn : InjOn firstTime (Icc 0 (1 / 2)) := by
  intro x hx y hy h
  have eq := smoothTransition_strictMonoOn.injOn (x₁ := 2 * x) (x₂ := 2 * y)
    ⟨by linarith [hx.1], by linarith [hx.2]⟩ ⟨by linarith [hy.1], by linarith [hy.2]⟩ h
  linarith

theorem secondTime_injOn : InjOn secondTime (Icc (1 / 2) 1) := by
  intro x hx y hy h
  have eq := smoothTransition_strictMonoOn.injOn (x₁ := 2 * x - 1) (x₂ := 2 * y - 1)
    ⟨by linarith [hx.1], by linarith [hx.2]⟩ ⟨by linarith [hy.1], by linarith [hy.2]⟩ h
  linarith

theorem firstTime_image : firstTime '' Icc 0 (1 / 2) = Icc 0 1 := by
  rw [firstTime_smooth.continuous.continuousOn.image_Icc_of_monotoneOn (by norm_num)
    (firstTime_monotone.monotoneOn _), firstTime_one le_rfl]
  simp [firstTime]

theorem secondTime_image : secondTime '' Icc (1 / 2) 1 = Icc 0 1 := by
  rw [secondTime_smooth.continuous.continuousOn.image_Icc_of_monotoneOn (by norm_num)
    (secondTime_monotone.monotoneOn _), secondTime_zero le_rfl]
  norm_num [secondTime]

private def slow (t : unitInterval) : unitInterval :=
  ⟨Real.smoothTransition t, Real.smoothTransition.nonneg _, Real.smoothTransition.le_one _⟩
private theorem continuous_slow : Continuous slow :=
  (Real.smoothTransition.continuous.comp continuous_subtype_val).subtype_mk _
private theorem slow_zero : slow 0 = 0 := Subtype.ext Real.smoothTransition.zero
private theorem slow_one : slow 1 = 1 := Subtype.ext Real.smoothTransition.one

private def slowPath {X : Type*} [TopologicalSpace X] {x y : X} (p : Path x y) : Path x y :=
  p.reparam slow continuous_slow slow_zero slow_one

private def joinPath (p q : SmoothLoop) := (slowPath p.path).trans (slowPath q.path)

private theorem joinPath_first (p q : SmoothLoop) {t : unitInterval} (ht : (t : ℝ) ≤ 1 / 2) :
    joinPath p q t = p.path ⟨firstTime t, firstTime_mem _⟩ := by
  unfold joinPath
  rw [Path.trans_apply, dite_eq_left ht]
  rfl

private theorem joinPath_second (p q : SmoothLoop) {t : unitInterval} (ht : 1 / 2 < (t : ℝ)) :
    joinPath p q t = q.path ⟨secondTime t, secondTime_mem _⟩ := by
  unfold joinPath
  rw [Path.trans_apply, dite_eq_right ht.not_ge]
  rfl

theorem motion_at_base {p : SmoothLoop} {t : unitInterval} (ht : p.path t = FramedDisk.basepoint 4)
    (x : E) : p.motion (t, x) = x := by
  rw [p.motion_eq t, ht]
  exact add_zero x

theorem frame_at_base {p : SmoothLoop} {t : unitInterval} (ht : p.path t = FramedDisk.basepoint 4)
    {s : ℝ} (hs : s ∈ Icc 0 1) (x : E) : p.frame ((s, t), x) = ContinuousLinearMap.id ℝ E := by
  by_cases hx : ‖x‖ ≤ 1
  · have hx' : x ∈ FixedDisk.ball 4 := by
      change dist x 0 ≤ 1
      rwa [dist_zero_right]
    rw [p.frame_eq ⟨s, hs⟩ t ⟨x, hx'⟩, ht]
    rfl
  · obtain ⟨r, hr, h⟩ := p.collar
    exact (h (s, t) ⟨hs, t.2⟩ x (hr.trans (lt_of_not_ge hx))).2

def joinMotion (p q : SmoothLoop) (z : ℝ × E) : E :=
  p.motion (firstTime z.1, z.2) + q.motion (secondTime z.1, z.2) - z.2

def joinFrame (p q : SmoothLoop) (z : Base × E) : E →L[ℝ] E :=
  p.frame (changeTime firstTime z) + q.frame (changeTime secondTime z) - ContinuousLinearMap.id ℝ E

theorem joinMotion_first (p q : SmoothLoop) {t : ℝ} (ht : t ≤ 1 / 2) (x : E) :
    joinMotion p q (t, x) = p.motion (firstTime t, x) := by
  have h : q.motion (0, x) = x := motion_at_base (p := q) q.path.source x
  simp [joinMotion, secondTime_zero ht, h]

theorem joinMotion_second (p q : SmoothLoop) {t : ℝ} (ht : 1 / 2 ≤ t) (x : E) :
    joinMotion p q (t, x) = q.motion (secondTime t, x) := by
  have h : p.motion (1, x) = x := motion_at_base (p := p) p.path.target x
  simp [joinMotion, firstTime_one ht, h]

theorem joinFrame_first (p q : SmoothLoop) {s t : ℝ} (hs : s ∈ Icc 0 1) (ht : t ≤ 1 / 2) (x : E) :
    joinFrame p q ((s, t), x) = p.frame ((s, firstTime t), x) := by
  have h : q.frame ((s, 0), x) = _ := frame_at_base (p := q) q.path.source hs x
  simp [joinFrame, changeTime, secondTime_zero ht, h]

theorem joinFrame_second (p q : SmoothLoop) {s t : ℝ} (hs : s ∈ Icc 0 1) (ht : 1 / 2 ≤ t) (x : E) :
    joinFrame p q ((s, t), x) = q.frame ((s, secondTime t), x) := by
  have h : p.frame ((s, 1), x) = _ := frame_at_base (p := p) p.path.target hs x
  simp [joinFrame, changeTime, firstTime_one ht, h]

/-- The smooth framed concatenation traverses the first argument first. -/
def joinLoop (p q : SmoothLoop) : SmoothLoop where
  path := joinPath p q
  motion := joinMotion p q
  frame := joinFrame p q
  smooth_motion := by
    unfold joinMotion
    have hp := p.smooth_motion
    have hq := q.smooth_motion
    have h₁ := firstTime_smooth
    have h₂ := secondTime_smooth
    fun_prop
  smooth_frame := ((p.smooth_frame.comp (contDiff_changeTime firstTime_smooth)).add
    (q.smooth_frame.comp (contDiff_changeTime secondTime_smooth))).sub contDiff_const
  motion_eq t x := by
    rcases le_or_gt (t : ℝ) (1 / 2) with ht | ht
    · rw [joinPath_first p q ht, joinMotion_first p q ht, p.motion_eq ⟨_, firstTime_mem _⟩]
    · rw [joinPath_second p q ht, joinMotion_second p q ht.le, q.motion_eq ⟨_, secondTime_mem _⟩]
  frame_eq s t x := by
    rcases le_or_gt (t : ℝ) (1 / 2) with ht | ht
    · rw [joinPath_first p q ht, joinFrame_first p q s.2 ht, p.frame_eq s ⟨_, firstTime_mem _⟩ x]
    · rw [joinPath_second p q ht, joinFrame_second p q s.2 ht.le, q.frame_eq s ⟨_, secondTime_mem _⟩ x]
  collar := by
    obtain ⟨r, hr, hp⟩ := p.collar
    obtain ⟨r', hr', hq⟩ := q.collar
    refine ⟨max r r', max_lt hr hr', ?_⟩
    rintro ⟨s, t⟩ h x hx
    obtain ⟨hm₁, hf₁⟩ := hp (s, firstTime t) ⟨h.1, firstTime_mem _⟩ x ((max_lt_iff.mp hx).1)
    obtain ⟨hm₂, hf₂⟩ := hq (s, secondTime t) ⟨h.1, secondTime_mem _⟩ x ((max_lt_iff.mp hx).2)
    simp [joinMotion, joinFrame, changeTime, hm₁, hf₁, hm₂, hf₂]

theorem joinLoop_class (p q : SmoothLoop) :
    (joinLoop p q).loopClass = q.loopClass * p.loopClass := by
  apply congrArg FundamentalGroup.fromPath
  apply Path.Homotopic.Quotient.eq.mpr
  apply Path.Homotopic.hcomp
  · exact ⟨(Path.Homotopy.reparam p.path slow continuous_slow slow_zero slow_one).symm⟩
  · exact ⟨(Path.Homotopy.reparam q.path slow continuous_slow slow_zero slow_one).symm⟩

end

end Submission.Obl.Configuration__tetrahedronIntegralProduct
