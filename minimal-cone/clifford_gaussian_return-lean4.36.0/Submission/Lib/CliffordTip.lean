-- Adapted from: here:o043
import Submission.Lib.CliffordCenterDrive
import Submission.Lib.CliffordWindowSeed

/-! # Smooth comparison charts with any prescribed positive even germ at the tip

The window bounds on the logarithmic first derivatives permit a change of
tip germ in an arbitrarily short radial interval. The comparison chart can
also be made exact outside that interval.
-/

open Filter
open Set hiding center
open scoped ContDiff Topology
open Submission.Lib Submission.Lib.CliffordAngular.Angular
open Submission.Lib.CliffordTriangle.Triangle Submission.Lib.CliffordWindow
open Submission.Lib.CliffordWindowSeed Submission.Lib.CliffordWindowChart
open Submission.Lib.CliffordStripTrials (domain)

set_option autoImplicit false
noncomputable section
namespace Submission.Lib.CliffordTip

variable {B : Function2} {δ r z : ℝ} {p : ℝ × ℝ}

def mix (B : Function2) (δ : ℝ) (p : ℝ × ℝ) :=
  let c := Real.smoothTransition (p.1 / δ - 1)
  (1-c)*B p + c * trial 0 p

theorem small (B : Function2) (hd : 0 < δ) (hr : p.1 < δ) : mix B δ =ᶠ[𝓝 p] B := by
  filter_upwards [continuousAt_fst.eventually (gt_mem_nhds hr)] with q hq
  have h : q.1 / δ - 1 ≤ 0 := sub_nonpos.mpr ((div_le_iff₀ hd).mpr (by simpa using hq.le))
  simp [mix,Real.smoothTransition.zero_of_nonpos h]

theorem large (B : Function2) (hd : 0 < δ) (hr : 2*δ ≤ p.1) : mix B δ p = trial 0 p := by
  have h : 1 ≤ p.1 / δ - 1 := le_sub_iff_add_le.mpr
    ((le_div_iff₀ hd).mpr (by linarith))
  simp [mix,Real.smoothTransition.one_of_one_le h]

theorem regular_mix (hb : ContDiff ℝ ∞ B) (hd : 0 < δ) (hp : 0 ≤ p.1) :
    ∀ᶠ q in 𝓝 p, ContDiffAt ℝ ∞ (mix B δ) q := by
  rcases hp.eq_or_lt with h|h
  · filter_upwards [(small B hd (p := p) (h ▸ hd)).eventuallyEq_nhds] with q hq
    exact hb.contDiffAt.congr_of_eventuallyEq hq
  filter_upwards [continuousAt_fst.eventually (lt_mem_nhds h)] with q hq
  have ht : ContDiffAt ℝ ∞ (trial 0) q :=
    trial_smooth (by positivity) (by simpa using hq)
  have hc : ContDiffAt ℝ ∞ (fun x : ℝ × ℝ => Real.smoothTransition (x.1/δ-1)) q :=
    Real.smoothTransition.contDiffAt.comp q (by fun_prop)
  exact ((contDiffAt_const.sub hc).mul hb.contDiffAt).add (hc.mul ht)

theorem initial_pos (hp : p ∈ domain) (hr : 0 < p.1) : 0 < dt (time (trial 0)) p := by
  rcases p with ⟨r,q⟩
  change 0 < r at hr
  obtain ⟨z,rfl⟩ : ∃ z, q = r*z := ⟨q/r, (mul_div_cancel₀ _ hr.ne').symm⟩
  have hz : |z| ≤ 1 := by
    have hq : |r*z| ≤ r := hp.1
    rw [abs_mul,abs_of_pos hr] at hq
    exact le_of_mul_le_mul_left (by rwa [mul_one]) hr
  have hh := CliffordWindowBounds.center_slope hr hp.2 hz
  have hi : 0 < √(CliffordWindowBounds.coord r) * (8/100) := by
    delta CliffordWindowBounds.coord
    positivity
  have hf := trial_zero (z := z) hr
  have he := normalized_slope hr (z := z) (A := trial 0)
    (trial_smooth (by dsimp; positivity) (by simpa))
  have he' : dt (shape (trial 0)) (r,z) = dt center (r,z) := DFunLike.congr_fun hf.fderiv_eq _
  rw [hf.self_of_nhds,he'] at he
  exact pos_of_mul_pos_right (he.trans_gt (hi.trans_le hh)) (Real.sqrt_nonneg _)

theorem center_pos (hb : ContDiff ℝ ∞ B) (hp : 0 < B (0,0)) : 0 < dt (time B) (0,0) := by
  have ht := height_deriv (hb.contDiffAt (x := ((0,0) : ℝ × ℝ)))
  have h := ht.unique ((hasDerivAt_id' (0:ℝ)).fun_mul (CliffordAngularCenter.axis_dt hb 0 0))
  simpa using h.trans_gt (by simpa using hp)

theorem local_chart (hb : ContDiff ℝ ∞ B) (he : ∀ r q, B (r,-q) = B (r,q))
    (hp : 0 < B (0,0)) :
    ∀ᶠ δ in 𝓝[>] (0:ℝ), LocalChart (mix B δ) := by
  have hc := (dt_smooth (show ContDiff ℝ ∞ (time B) from contDiff_snd.mul hb)).continuous
  obtain ⟨e,he',h⟩ := Metric.mem_nhds_iff.mp
    (hc.continuousAt.eventually (lt_mem_nhds (center_pos hb hp)))
  filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds
    (gt_mem_nhds (half_pos he'))] with δ hd hu
  have hd : 0 < δ := hd
  refine ⟨fun _ ha => regular_mix hb hd ((abs_nonneg _).trans ha.1),?_,?_⟩
  · intro r q
    simp only [mix,trial,F,neg_div,CliffordWindowBounds.even,he]
  rintro ⟨r,q⟩ ha
  have hr : 0 ≤ r := (abs_nonneg _).trans ha.1
  have ha' : ContDiffAt ℝ ∞ (mix B δ) (r,q) := (regular_mix hb hd hr).self_of_nhds
  rcases hr.eq_or_lt with h₀|h₀
  · have h₁ : q = 0 := abs_nonpos_iff.mp (ha.1.trans h₀.ge)
    subst q r
    have ht : time (mix B δ) =ᶠ[𝓝 (0,0)] time B :=
      (small B hd hd).mono fun _ h => congrArg (_ * ·) h
    delta dt
    rw [ht.fderiv_eq]
    exact center_pos hb hp
  have ht := height_deriv ha'
  let c := Real.smoothTransition (r/δ-1)
  have h₁ : 0 ≤ c := Real.smoothTransition.nonneg _
  have h₂ : c ≤ 1 := Real.smoothTransition.le_one _
  have ht' := height_deriv (trial_smooth (δ := 0) (p := (r,q)) (by dsimp; positivity) (by simpa))
  have tv := (((height_deriv (hb.contDiffAt (x := (r,q)))).const_mul (1-c))).add
    (ht'.const_mul c)
  have eq : dt (time (mix B δ)) (r,q) =
      (1-c)*dt (time B) (r,q) + c * dt (time (trial 0)) (r,q) := by
    apply ht.unique
    apply tv.congr_of_eventuallyEq
    filter_upwards with y
    simp only [time,mix,Pi.add_apply,c]
    ring
  rw [eq]
  have hi := initial_pos ha h₀
  rcases h₂.eq_or_lt with h₂|h₂
  · simpa [h₂] using hi
  have h₃ : r < 2*δ := by
    by_contra! hn
    exact h₂.ne (Real.smoothTransition.one_of_one_le (le_sub_iff_add_le.mpr
      ((le_div_iff₀ hd).mpr (by linarith))))
  have h₄ : r < e := by linarith [show δ < e/2 from hu]
  have h₅ : 0 < dt (time B) (r,q) := by
    apply h
    rw [Metric.mem_ball,show ((0,0) : ℝ × ℝ) = 0 from rfl,dist_zero_right]
    simpa only [Prod.norm_def,Real.norm_eq_abs,abs_of_pos h₀] using
      (max_lt h₄ (lt_of_le_of_lt (show |q| ≤ r from ha.1) h₄))
  exact add_pos_of_pos_of_nonneg (mul_pos (sub_pos.mpr h₂) h₅) (mul_nonneg h₁ hi.le)


def deltaChart (B : Function2) (x : Triple) :=
  (1 - Real.smoothTransition (x.2.2 - 1)) *
    (B (x.1,x.1*x.2.1) - F (x.1,x.2.1))

theorem regular_delta (hb : ContDiff ℝ ∞ B) {x : Triple} (hr : 0 ≤ x.1) :
    ContDiffAt ℝ ∞ (deltaChart B) x := by
  have hf := F_smooth (z := x.2.1) (r := x.1) (by positivity)
  have h : ContDiffAt ℝ ∞ (fun p : Triple => Real.smoothTransition (p.2.2-1)) x :=
    Real.smoothTransition.contDiffAt.comp x (by fun_prop)
  exact (contDiffAt_const.sub h).mul
    ((hb.contDiffAt.comp (f := fun t : Triple => (t.1,t.1*t.2.1)) _ (by fun_prop)).sub
      (hf.comp (f := fun t : Triple => (t.1,t.2.1)) _ (by fun_prop)))

def pack (W : Triple → ℝ) (x : Triple) : Triple :=
  (√x.1 * W x, √x.1 *(1-x.1) * (W x + 2 * fderiv ℝ W x (x.1,0,x.2.2)),
    √x.1 * fderiv ℝ W x (0,1,0))

theorem pack_cont {W : Triple → ℝ} {x : Triple} (h : ContDiffAt ℝ ∞ W x) :
    ContinuousAt (pack W) x := by
  have hw := h.continuousAt
  have hd := h.continuousAt_fderiv (by simp)
  have hy := hd.clm_apply (show ContinuousAt (fun y : Triple => (y.1,(0:ℝ),y.2.2)) x by fun_prop)
  have hz := hd.clm_apply (continuousAt_const (y := ((0,1,0) : Triple)))
  exact (continuousAt_fst.sqrt.mul hw).prodMk_nhds
    (((continuousAt_fst.sqrt.mul (continuousAt_const.sub continuousAt_fst)).mul
      (hw.add (continuousAt_const.mul hy))).prodMk_nhds (continuousAt_fst.sqrt.mul hz))

theorem difference (B : Function2) (δ : ℝ) (hr : 0 < r) (z : ℝ) :
    shape (mix B δ) - center =ᶠ[𝓝 (r,z)]
      fun p => √p.1 * deltaChart B (p.1,p.2,p.1/δ) := by
  filter_upwards [trial_zero (z := z) hr,continuousAt_fst.eventually (lt_mem_nhds hr)]
    with p h hp
  have hp' : 0 < p.1 := hp
  rw [Pi.sub_apply,← h]
  simp only [shape,mix,deltaChart,trial,add_zero,mul_div_cancel_left₀ _ hp'.ne']
  ring

theorem error_formula (hb : ContDiff ℝ ∞ B) (hd : 0 < δ) (hr : 0 < r) (z : ℝ) :
    measure (shape (mix B δ)) r z - measure center r z =
      pack (deltaChart B) (r,z,r/δ) := by
  let W := deltaChart B
  let w (p : ℝ × ℝ) : Triple := (p.1,p.2,p.1/δ)
  let a := shape (mix B δ)
  have hw : DifferentiableAt ℝ W (w (r,z)) := (regular_delta hb hr.le).differentiableAt (by simp)
  have ha : DifferentiableAt ℝ a (r,z) :=
    (differentiableAt_fst.sqrt hr.ne').mul
      (((regular_mix hb hd (p := (r,r*z)) hr.le).self_of_nhds.differentiableAt (by simp)).comp
        (f := fun p : ℝ × ℝ => (p.1,p.1*p.2)) (r,z) (by fun_prop))
  have hc : DifferentiableAt ℝ center (r,z) := by
    refine DifferentiableAt.congr_of_eventuallyEq (𝕜 := ℝ) ?_ (trial_zero (z := z) hr).symm
    have ht : ContDiffAt ℝ ∞ (trial 0) (r,r*z) := trial_smooth (by dsimp; positivity) (by simpa)
    exact (differentiableAt_fst.sqrt hr.ne').mul
      ((ht.differentiableAt (by simp)).comp (f := fun p : ℝ × ℝ => (p.1,p.1*p.2)) (r,z)
        (by fun_prop))
  let D := fderiv ℝ W (w (r,z))
  have hwr : HasDerivAt (fun u => w (u,z)) (1,0,1/δ) r :=
    (hasDerivAt_id' r).prodMk ((hasDerivAt_const r z).prodMk ((hasDerivAt_id' r).div_const δ))
  have hwz : HasDerivAt (fun u => w (r,u)) (0,1,0) z :=
    (hasDerivAt_const z r).prodMk ((hasDerivAt_id' z).prodMk (hasDerivAt_const z (r/δ)))
  have h₁ : HasDerivAt (fun u => (a-center) (u,z)) _ r :=
    (((hasDerivAt_id' r).sqrt hr.ne').fun_mul
      (hw.hasFDerivAt.comp_hasDerivAt (f := fun u => w (u,z)) r hwr)).congr_of_eventuallyEq
        ((difference B δ hr z).comp_tendsto (tendsto_id.prodMk_nhds tendsto_const_nhds))
  have h₂ : HasDerivAt (fun u => (a-center) (r,u)) _ z :=
    ((hw.hasFDerivAt.comp_hasDerivAt (f := fun u => w (r,u)) z hwz).const_mul (√r)).congr_of_eventuallyEq
      ((difference B δ hr z).comp_tendsto (tendsto_const_nhds.prodMk_nhds tendsto_id))
  have er := ((ha.sub hc).hasFDerivAt.comp_hasDerivAt (f := fun u => (u,z)) r
    ((hasDerivAt_id' r).prodMk (hasDerivAt_const _ z))).unique h₁
  have ez := ((ha.sub hc).hasFDerivAt.comp_hasDerivAt (f := fun u => (r,u)) z
    ((hasDerivAt_const _ r).prodMk (hasDerivAt_id' z))).unique h₂
  rw [fderiv_sub ha hc,sub_apply] at er ez
  refine Prod.ext (difference B δ hr z).eq_of_nhds (Prod.ext ?_ ez)
  change 2*r*(1-r)*dr a (r,z) - 2*r*(1-r)*dr center (r,z) =
    √r*(1-r)*(W (w (r,z)) + 2*D (r,0,r/δ))
  have hp : 1/(2*√r) = √r/(2*r) := by
    have hs := Real.sqrt_pos.mpr hr
    field_simp
    nlinarith [Real.sq_sqrt hr.le]
  rw [← mul_sub,dr,dr,er,hp,show ((r,0,r/δ) : Triple) = r • ((1,0,1/δ) : Triple) by
    ext <;> simp [div_eq_mul_inv],map_smul,smul_eq_mul]
  dsimp only [W,D,w,Function.comp_apply]
  field_simp


theorem near_zero (hb : ContDiff ℝ ∞ B) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ r in 𝓝 (0:ℝ), ∀ z t : ℝ, |z| ≤ 1 → t ∈ Icc (0:ℝ) 2 →
      ‖pack (deltaChart B) (r,z,t)‖ < ε := by
  have hs : IsCompact (Icc (-1:ℝ) 1 ×ˢ Icc (0:ℝ) 2) := isCompact_Icc.prod isCompact_Icc
  have hu : ∀ᶠ r in 𝓝 (0:ℝ), ∀ p ∈ Icc (-1:ℝ) 1 ×ˢ Icc (0:ℝ) 2,
      ‖pack (deltaChart B) (r,p)‖ < ε := by
    apply hs.eventually_forall_of_forall_eventually (P := fun r p => ‖pack (deltaChart B) (r,p)‖ < ε)
    intro p _
    exact (pack_cont (regular_delta hb (x := (0,p)) le_rfl)).norm.eventually
      (gt_mem_nhds (by simpa [pack] using hε))
  filter_upwards [hu] with r h z t hz ht using h _ ⟨abs_le.mp hz,ht⟩

theorem outside (B : Function2) (hd : 0 < δ) (hr : 2*δ < r) (z : ℝ) :
    shape (mix B δ) =ᶠ[𝓝 (r,z)] center := by
  refine EventuallyEq.trans ?_ (trial_zero (by linarith))
  filter_upwards [continuousAt_fst.eventually (lt_mem_nhds hr)] with x hx
  exact congrArg (√x.1 * ·) (large B hd (p := (x.1,x.1*x.2)) hx.le)

theorem uniform_error (hb : ContDiff ℝ ∞ B) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ δ in 𝓝[>] (0:ℝ), ∀ r z : ℝ, 0 < r → r ≤ 1 → |z| ≤ 1 →
      ‖measure (shape (mix B δ)) r z - measure center r z‖ < ε := by
  obtain ⟨u,hu,h⟩ := Metric.mem_nhds_iff.mp (near_zero hb hε)
  filter_upwards [self_mem_nhdsWithin,
    mem_nhdsWithin_of_mem_nhds (gt_mem_nhds (half_pos hu))] with δ hd hu' r z hr _ hz
  have hd : 0 < δ := hd
  rcases le_or_gt r (2*δ) with he|he
  · rw [error_formula hb hd hr]
    have hm : r ∈ Metric.ball (0:ℝ) u := by
      rw [Metric.mem_ball,Real.dist_eq,sub_zero,abs_of_pos hr]
      linarith [show δ < u/2 from hu']
    exact h hm z (r/δ) hz ⟨by positivity,(div_le_iff₀ hd).mpr he⟩
  · have hw := outside B hd he z
    delta CliffordWindowSeed.measure dr dt
    rw [hw.eq_of_nhds,hw.fderiv_eq,sub_self,norm_zero]
    exact hε

/-- The germ of the amplitude can be freely specified. The same ε controls
the comparison error and the radius outside which the chart is exact. -/
theorem prescribe (hb : ContDiff ℝ ∞ B) (he : ∀ r q, B (r,-q) = B (r,q))
    (hp : 0 < B (0,0)) {ε : ℝ} (hε : 0 < ε) :
    ∃ A : Function2, Data A ∧ Window A ∧ A =ᶠ[𝓝 (0,0)] B ∧
      ∀ r z : ℝ, 0 < r → r ≤ 1 → |z| ≤ 1 →
        ‖measure (shape A) r z - measure center r z‖ < ε ∧
        (ε ≤ r → shape A =ᶠ[𝓝 (r,z)] center) := by
  have het : ∀ᶠ d in 𝓝[>] (0:ℝ), d < ε/2 := mem_nhdsWithin_of_mem_nhds (gt_mem_nhds (half_pos hε))
  obtain ⟨δ,hd,hδ,hc,hu,hw⟩ := (eventually_mem_nhdsWithin.and
    (het.and
      ((local_chart hb he hp).and ((uniform_error hb hε).and
        (uniform_error hb (show (0:ℝ)<1/100000 by norm_num)))))).exists
  obtain ⟨A,ha,hW,heq⟩ := hc.with_window (window_of_bound hw)
  have hd : 0 < δ := hd
  refine ⟨A,ha,hW,(heq _ (by simp [CliffordStripTrials.domain])).trans (small B hd hd),?_⟩
  intro r z hr hr' hz
  have hs := shape_germ heq hr hr' hz
  refine ⟨?_,fun h => hs.trans (outside B hd (by linarith) z)⟩
  delta CliffordWindowSeed.measure dr dt
  rw [hs.eq_of_nhds,hs.fderiv_eq]
  exact hu r z hr hr' hz


section Axial

open Submission.Lib.CliffordGraph (SmoothOdd Prescribed)
open Submission.Lib.CliffordAngularProfile (change)

variable {A G : Function2} {u v : ℝ}

theorem along_axis (ha : Data A) (hg : ContDiff ℝ ∞ G)
    (he : ∀ z, G (chart A z) = target A z) (r : ℝ) :
    dt G (r,0) * A (r,0) = 1-r*A (r,0)^2 := by
  have hd := (time_deriv ha r 0).unique
    ((hasDerivAt_id' (0:ℝ)).fun_mul (CliffordAngularCenter.axis_dt ha.smooth r 0))
  simp only [one_mul,zero_mul,add_zero] at hd
  have h := slope_eq ha he hg r 0
  rw [hd,show chart A (r,0) = (r,0) by simp [CliffordTriangle.Triangle.chart,time]] at h
  linarith

theorem mixed_tip (ha : Data A) (hg : ContDiff ℝ ∞ G)
    (he : ∀ z, G (chart A z) = target A z)
    (hb : A =ᶠ[𝓝 (0,0)] fun x => u + x.1*v) :
    dt G (0,0)*u = 1 ∧ dr (dt G) (0,0) * u + dt G (0,0)*v = -u^2 := by
  have hr := (hasDerivAt_id' (0:ℝ)).prodMk (hasDerivAt_const (0:ℝ) (0:ℝ))
  have hA : HasDerivAt (fun r => A (r,0)) v 0 := by
    have h := ((hasDerivAt_id' (0:ℝ)).mul_const v).const_add u
    rw [one_mul] at h
    exact h.congr_of_eventuallyEq (hb.comp_tendsto hr.continuousAt.tendsto)
  have hG : HasDerivAt (fun r => dt G (r,0)) (dr (dt G) (0,0)) 0 :=
    ((dt_smooth hg).differentiable (by simp) (0,0)).hasFDerivAt.comp_hasDerivAt
      (f := fun r : ℝ => (r,0)) 0 hr
  have h₁ := hG.fun_mul hA
  have h₂ := ((hasDerivAt_id' (0:ℝ)).fun_mul (hA.fun_pow 2)).const_sub 1
  simp_rw [along_axis ha hg he] at h₁
  have hu : A (0,0) = u := by simpa using hb.eq_of_nhds
  exact ⟨by simpa [hu] using along_axis ha hg he 0,by simpa [hu] using h₁.unique h₂⟩

theorem initial_force {f : Function2} (ha : Data A) (hg : ContDiff ℝ ∞ G)
    (he : ∀ z, G (chart A z) = target A z) (hb : A =ᶠ[𝓝 (0,0)] fun x => u + x.1*v)
    (hf : SmoothOdd f) (hp : Prescribed f 1 (change G)) :
    dt f (0,0)*u = (8*u^2-9)*u + 16*v := by
  have hpos := positive_center ha he hg
  have hA : SmoothOdd (change G) := ⟨CliffordAngularProfile.smooth_change hg,
    CliffordAngularProfile.change_turn ⟨hg,odd ha he⟩⟩
  have h := CliffordCenterDrive.imposed hA hf hp
    (by rw [CliffordAngularProfile.change_angular];exact hpos.ne')
  dsimp only at h
  rw [CliffordAngularProfile.change_angular,CliffordCenterDrive.axis_change hf.1,
    abs_of_pos hpos] at h
  obtain ⟨h₁,h₂⟩ := mixed_tip ha hg he hb
  let b := dt G (0,0)
  let c := dr (dt G) (0,0)
  let d := dt f (0,0)
  change b * (8 + 9*b^2 + 16*b*c) = -d*b^3 at h
  change b*u = 1 at h₁
  change c*u + b*v = -u^2 at h₂
  change d*u = _
  have hu : u ≠ 0 := right_ne_zero_of_mul (h₁.trans_ne one_ne_zero)
  have h₃ : b = 1/u := (eq_div_iff hu).mpr h₁
  rw [h₃] at h h₂
  field_simp at h h₂
  linear_combination u*h - 16*h₂

/-- The first-jet window is compatible with every prescribed force slope m
at the center, including exact Gaussian compatibility m = 0. -/
theorem anchors (hu : 0 < u) (m : ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∃ A G f η, Data A ∧ Window A ∧
      (∀ r z : ℝ, 0 < r → r ≤ 1 → |z| ≤ 1 →
        ‖measure (shape A) r z - measure center r z‖ < ε ∧
        (ε ≤ r → shape A =ᶠ[𝓝 (r,z)] center)) ∧
      (∀ z, G (chart A z) = target A z) ∧ dt G (0,0)*u = 1 ∧
      CliffordGraph.Shape (change G) ∧ SmoothOdd f ∧ Prescribed f 1 (change G) ∧
      dt f (0,0) = m ∧ 0 < η ∧
      ∀ g, CliffordTransport.Band (change G) η g → CliffordTransport.Guard g η := by
  let v := (m+9-8*u^2)*u/16
  let B : Function2 := fun x => u + x.1*v
  obtain ⟨A,ha,hw,hb,hat⟩ := prescribe (B := B) (by dsimp [B]; fun_prop)
    (fun _ _ => rfl) (by simpa [B]) hε
  obtain ⟨G,hg,he⟩ := exists_G ha
  have hr : CliffordStrip.Regular G := ⟨⟨hg,odd ha he⟩,positive_center ha he hg,
    fun y hy h => regular ha he hg _ _ h hy.1 hy.2⟩
  have hA := CliffordAngularProfile.shape hr
  obtain ⟨f,η,hη,_,hf,hp,hh⟩ := CliffordAnchor.anchor hA
  refine ⟨A,G,f,η,ha,hw,hat,he,(mixed_tip ha hg he hb).1,hA,hf,hp,?_,hη,hh⟩
  apply mul_right_cancel₀ hu.ne'
  rw [initial_force ha hg he hb hf hp]
  dsimp only [v]
  ring

end Axial
end Submission.Lib.CliffordTip
