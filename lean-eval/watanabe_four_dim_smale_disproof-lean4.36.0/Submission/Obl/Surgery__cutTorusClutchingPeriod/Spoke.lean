import Submission.Obl.Surgery__cutTorusClutchingPeriod.ConfigurationChart

/-!
# A square with three marked sides parametrizing a capped cylinder

Each horizontal line follows the marked spoke, traverses a circle, and
returns along the spoke. During the first stage the motion on the circle
is constant. The two stages overlap where its radius is zero.
-/

namespace Submission.Obl.Surgery__cutTorusClutchingPeriod.Spoke

open Submission.Lib.TetrahedronIntegral Set Function Filter Topology
open Real (smoothTransition)
open scoped ContDiff

noncomputable section

def down (s : ℝ) := 1 - smoothTransition (4*s)
def up (s : ℝ) := smoothTransition (4*s-3)
def mix (s : ℝ) := smoothTransition (4*s-3/2)
def angle (t : ℝ) := smoothTransition (4*t-3/2)
def pulse (t : ℝ) := smoothTransition (8*t-1) * smoothTransition (7-8*t)
def radius (f : ℝ → ℝ) (q : Base) := 1 - pulse q.2 * (1-f q.1)
def low (q : Base) : Base := (radius down q,0)
def high (q : Base) : Base := (radius up q,angle q.2)
def core : Set Base := Ioo (3/4) 1 ×ˢ Ioo (3/8) (5/8)

theorem smooth_down : ContDiff ℝ ∞ down := by unfold down; fun_prop
theorem smooth_up : ContDiff ℝ ∞ up := by unfold up; fun_prop
theorem smooth_mix : ContDiff ℝ ∞ mix := by unfold mix; fun_prop
theorem smooth_angle : ContDiff ℝ ∞ angle := smooth_mix
theorem smooth_pulse : ContDiff ℝ ∞ pulse := by unfold pulse; fun_prop
theorem smooth_radius {f : ℝ → ℝ} (hf : ContDiff ℝ ∞ f) : ContDiff ℝ ∞ (radius f) := by
  have := smooth_pulse
  unfold radius
  fun_prop
theorem smooth_low : ContDiff ℝ ∞ low := (smooth_radius smooth_down).prodMk contDiff_const
theorem smooth_high : ContDiff ℝ ∞ high := (smooth_radius smooth_up).prodMk (smooth_angle.comp contDiff_snd)

theorem step_mem (s : ℝ) : smoothTransition s ∈ Icc (0:ℝ) 1 :=
  ⟨Real.smoothTransition.nonneg _, Real.smoothTransition.le_one _⟩

theorem down_mem (s : ℝ) : down s ∈ Icc (0:ℝ) 1 := by
  obtain ⟨ha,hb⟩ := step_mem (4*s)
  exact ⟨sub_nonneg.mpr hb, sub_le_self _ ha⟩

theorem up_mem (s : ℝ) : up s ∈ Icc (0:ℝ) 1 := step_mem _
theorem angle_mem (s : ℝ) : angle s ∈ Icc (0:ℝ) 1 := step_mem _

theorem pulse_mem (t : ℝ) : pulse t ∈ Icc (0:ℝ) 1 := by
  obtain ⟨ha,hb⟩ := step_mem (8*t-1)
  obtain ⟨hc,hd⟩ := step_mem (7-8*t)
  exact ⟨mul_nonneg ha hc, (mul_le_mul_of_nonneg_right hb hc).trans (by simpa using hd)⟩

theorem radius_mem {f : ℝ → ℝ} (hf : ∀ s, f s ∈ Icc (0:ℝ) 1) (q : Base) :
    radius f q ∈ Icc (0:ℝ) 1 := by
  obtain ⟨hp,hp'⟩ := pulse_mem q.2
  obtain ⟨hf,hf'⟩ := hf q.1
  have h := sub_nonneg.mpr hf'
  exact ⟨sub_nonneg.mpr ((mul_le_mul_of_nonneg_right hp' h).trans (by simpa using sub_le_self 1 hf)),
    sub_le_self _ (mul_nonneg hp h)⟩

theorem low_mem (q : Base) : low q ∈ square := ⟨radius_mem down_mem _,left_mem_Icc.mpr zero_le_one⟩
theorem high_mem (q : Base) : high q ∈ square := ⟨radius_mem up_mem _,angle_mem _⟩

theorem down_zero {s : ℝ} (h : 1/4 ≤ s) : down s = 0 := by
  simp [down,Real.smoothTransition.one_of_one_le (show 1 ≤ 4*s by linarith)]
theorem up_zero {s : ℝ} (h : s ≤ 3/4) : up s = 0 :=
  Real.smoothTransition.zero_of_nonpos (by linarith)
theorem mix_zero {s : ℝ} (h : s ≤ 3/8) : mix s = 0 :=
  Real.smoothTransition.zero_of_nonpos (by linarith)
theorem mix_one {s : ℝ} (h : 5/8 ≤ s) : mix s = 1 :=
  Real.smoothTransition.one_of_one_le (by linarith)
theorem angle_zero {t : ℝ} (h : t ≤ 3/8) : angle t = 0 := mix_zero h
theorem angle_one {t : ℝ} (h : 5/8 ≤ t) : angle t = 1 := mix_one h
theorem pulse_center {t : ℝ} (hl : 1/4 ≤ t) (hr : t ≤ 3/4) : pulse t = 1 := by
  simp [pulse,Real.smoothTransition.one_of_one_le (show 1 ≤ 8*t-1 by linarith),
    Real.smoothTransition.one_of_one_le (show 1 ≤ 7-8*t by linarith)]

theorem low_bottom (t : ℝ) : low (0,t) = (1,0) := by simp [low,radius,down]
theorem high_top (t : ℝ) : high (1,t) = (1,angle t) := by norm_num [high,radius,up]
theorem ends_left (s : ℝ) : low (s,0) = (1,0) ∧ high (s,0) = (1,0) := by
  norm_num [low,high,radius,pulse,angle_zero]
theorem ends_right (s : ℝ) : low (s,1) = (1,0) ∧ high (s,1) = (1,1) := by
  norm_num [low,high,radius,pulse,angle_one]

private theorem step_strict : StrictMonoOn smoothTransition (Ioo (0:ℝ) 1) := by
  intro x hx y hy hxy
  rw [Real.smoothTransition,Real.smoothTransition, div_lt_div_iff₀ (Real.smoothTransition.pos_denom _)
    (Real.smoothTransition.pos_denom _)]
  have ha : expNegInvGlue x < expNegInvGlue y := by
    simp only [expNegInvGlue,ite_eq_right hx.1.not_ge,ite_eq_right hy.1.not_ge, Real.exp_lt_exp, neg_lt_neg_iff]
    exact inv_lt_inv₀ hy.1 hx.1 |>.mpr hxy
  have hb := expNegInvGlue.monotone (show 1-y ≤ 1-x by linarith)
  have hd := mul_lt_mul_of_pos_right ha (expNegInvGlue.pos_of_pos (sub_pos.mpr hy.2))
  nlinarith [mul_le_mul_of_nonneg_left hb (expNegInvGlue.nonneg y)]

private theorem step_surj : SurjOn smoothTransition (Ioo (0:ℝ) 1) (Ioo (0:ℝ) 1) := by
  intro t ht
  obtain ⟨u,hu,he⟩ := intermediate_value_Icc (f := smoothTransition) zero_le_one
    Real.smoothTransition.continuous.continuousOn (by simpa using ⟨ht.1.le,ht.2.le⟩ :
      t ∈ Icc (smoothTransition 0) (smoothTransition 1))
  exact ⟨u,⟨lt_of_not_ge (fun h ↦ ht.1.ne (he ▸ Real.smoothTransition.zero_of_nonpos h).symm),
    lt_of_not_ge (fun h ↦ ht.2.ne (he ▸ Real.smoothTransition.one_of_one_le h))⟩,he⟩

theorem high_core {q : Base} (hq : q ∈ core) : high q = (up q.1,angle q.2) := by
  obtain ⟨hs,ht⟩ := hq
  rw [high,radius,pulse_center (by linarith [ht.1]) (by linarith [ht.2])]
  simp

theorem high_maps_core : MapsTo high core (Ioo 0 1 ×ˢ Ioo 0 1) := by
  intro q hq
  rw [high_core hq]
  obtain ⟨hs,ht⟩ := hq
  exact ⟨⟨Real.smoothTransition.pos_of_pos (by linarith [hs.1]),
    Real.smoothTransition.lt_one_of_lt_one (by linarith [hs.2])⟩,
    ⟨Real.smoothTransition.pos_of_pos (by linarith [ht.1]),
    Real.smoothTransition.lt_one_of_lt_one (by linarith [ht.2])⟩⟩

theorem high_inj : InjOn high core := by
  intro q hq w hw he
  rw [high_core hq,high_core hw] at he
  obtain ⟨hs,ht⟩ := hq
  obtain ⟨hs',ht'⟩ := hw
  have h1 := step_strict.injOn (x₁ := 4*q.1-3) (x₂ := 4*w.1-3)
    ⟨by linarith [hs.1],by linarith [hs.2]⟩ ⟨by linarith [hs'.1],by linarith [hs'.2]⟩
    (congrArg Prod.fst he)
  have h2 := step_strict.injOn (x₁ := 4*q.2-3/2) (x₂ := 4*w.2-3/2)
    ⟨by linarith [ht.1],by linarith [ht.2]⟩ ⟨by linarith [ht'.1],by linarith [ht'.2]⟩
    (congrArg Prod.snd he)
  exact Prod.ext (by linarith) (by linarith)

theorem high_surj : SurjOn high core (Ioo 0 1 ×ˢ Ioo 0 1) := by
  rintro ⟨r,t⟩ ⟨hr,ht⟩
  obtain ⟨v,hv,hv'⟩ := step_surj hr
  obtain ⟨w,hw,hw'⟩ := step_surj ht
  let q : Base := ((v+3)/4,(w+3/2)/4)
  have hq : q ∈ core := ⟨⟨by dsimp [q]; linarith [hv.1],by dsimp [q]; linarith [hv.2]⟩,
    ⟨by dsimp [q]; linarith [hw.1],by dsimp [q]; linarith [hw.2]⟩⟩
  refine ⟨q,hq,?_⟩
  rw [high_core hq]
  simp [up,angle,q,show 4*((v+3)/4)-3=v by ring,show 4*((w+3/2)/4)-3/2=w by ring,hv',hw']

theorem det_high (q : Base) : (fderiv ℝ high q).det =
    pulse q.2 * deriv up q.1 * deriv angle q.2 := by
  have dup := ((smooth_up.differentiable (by simp) q.1).hasDerivAt).comp_hasFDerivAt q (hasFDerivAt_fst (𝕜 := ℝ) (p := q))
  have dp := ((smooth_pulse.differentiable (by simp) q.2).hasDerivAt).comp_hasFDerivAt q (hasFDerivAt_snd (𝕜 := ℝ) (p := q))
  have da := ((smooth_angle.differentiable (by simp) q.2).hasDerivAt).comp_hasFDerivAt q (hasFDerivAt_snd (𝕜 := ℝ) (p := q))
  have hd := ((dp.mul (dup.const_sub 1)).const_sub 1).prodMk da
  have he : fderiv ℝ high q = _ := hd.fderiv
  rw [he]
  change LinearMap.det _ = _
  rw [← LinearMap.det_toMatrix (Module.Basis.finTwoProd ℝ), Matrix.det_fin_two]
  simp [LinearMap.toMatrix_apply, Module.Basis.coe_finTwoProd_repr]

theorem det_high_nonneg (q : Base) : 0 ≤ (fderiv ℝ high q).det := by
  have hu : Monotone up := Real.smoothTransition.monotone.comp (fun x y h ↦ by dsimp; linarith : Monotone (fun s : ℝ ↦ 4*s-3))
  have ha : Monotone angle := Real.smoothTransition.monotone.comp (fun x y h ↦ by dsimp; linarith : Monotone (fun t : ℝ ↦ 4*t-3/2))
  rw [det_high]
  exact mul_nonneg (mul_nonneg (pulse_mem _).1 hu.deriv_nonneg) ha.deriv_nonneg

private theorem clock_deriv_zero {f : ℝ → ℝ} (hf : ∀ s, f s ∈ Icc (0:ℝ) 1) {s : ℝ}
    (h : f s = 0 ∨ f s = 1) : deriv f s = 0 := by
  rcases h with h|h
  · exact (show IsLocalMin f s from (show IsMinOn f univ s from fun w _ ↦ h ▸ (hf w).1).isLocalMin univ_mem).deriv_eq_zero
  · exact (show IsLocalMax f s from (show IsMaxOn f univ s from fun w _ ↦ h ▸ (hf w).2).isLocalMax univ_mem).deriv_eq_zero

theorem det_high_zero {q : Base} (hq : q ∉ core) : (fderiv ℝ high q).det = 0 := by
  change ¬ (_ ∧ _) at hq
  rw [det_high]
  rcases not_and_or.mp hq with h|h
  · have hz : deriv up q.1 = 0 := by
      apply clock_deriv_zero up_mem
      by_cases hs : 3/4 < q.1
      · exact .inr (Real.smoothTransition.one_of_one_le (by linarith [le_of_not_gt (fun hh ↦ h ⟨hs,hh⟩)]))
      · exact .inl (up_zero (le_of_not_gt hs))
    simp [hz]
  · have hz : deriv angle q.2 = 0 := by
      apply clock_deriv_zero angle_mem
      by_cases ht : 3/8 < q.2
      · exact .inr (angle_one (le_of_not_gt (fun hh ↦ h ⟨ht,hh⟩)))
      · exact .inl (angle_zero (le_of_not_gt ht))
    simp [hz]

theorem det_low (q : Base) : (fderiv ℝ low q).det = 0 := by
  have he : fderiv ℝ low q = _ := (((smooth_radius smooth_down).differentiable (by simp) q).hasFDerivAt.prodMk
    (hasFDerivAt_const (0:ℝ) _)).fderiv
  rw [he]
  change LinearMap.det _ = _
  rw [← LinearMap.det_toMatrix (Module.Basis.finTwoProd ℝ), Matrix.det_fin_two]
  simp [LinearMap.toMatrix_apply,Module.Basis.coe_finTwoProd_repr]

end
end Submission.Obl.Surgery__cutTorusClutchingPeriod.Spoke
