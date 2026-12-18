-- Adapted from: here:o043
import Submission.Lib.CliffordAnchor

/-! # Necessary center tests for the driving force -/

open Set Filter
open scoped ContDiff Topology
open CliffordGaussianReturn hiding chart
open Submission.Lib Submission.Lib.CliffordGraph Submission.Lib.CliffordTransport
open Submission.Lib.CliffordAngular Submission.Lib.CliffordAngular.Angular
open Submission.Lib.CliffordProfile (gx)
open Submission.Lib.CliffordJacobi (Q)
open Submission.Lib.CliffordPolynomial (embed lift)
open Submission.Lib.CliffordAngularProfile (change total smooth_partial)
open Submission.Lib.CliffordStrip (Signed strict strip Plane)

noncomputable section
set_option autoImplicit false
namespace Submission.Lib.CliffordCenterDrive

variable {a k f : Scalar} {z : Base} {t b : ℝ} {G U F : Function2}

def normSq (G : Function2) (z : Base) : ℝ :=
  square z.1 z.2 (G z) (speed (jet G z) z.1 z.2 (G z)) (dt G z)

def operator (F : Function2) (t : ℝ) (G : Function2) (z : Base) : ℝ :=
  CliffordAngularCenter.defect 0 G z - t * F z * (Real.sqrt (normSq G z))^3

theorem norm_eq (ha : ContDiff ℝ ∞ a) (hz : z ∈ core a) :
    Q (profile a) (chart a z) = normSq (angular a) (total z) := by
  have hd := core_domain hz
  let p := chart a z
  let x := p.1
  have hs : 0 < p.2 := sub_pos.mpr hz.2
  have he : profile a =ᶠ[𝓝 p] -(lift (surface (angular a))) := by
    filter_upwards [continuousAt_snd.eventually (lt_mem_nhds hs)] with q hq
    exact profile_eq a (le_of_lt hq) (CliffordJacobi.point_ne hq)
  have hg : gx (profile a) p = -gx (lift (surface (angular a))) p := by
    funext i
    delta gx
    rw [he.fderiv_eq,fderiv_neg]
    rfl
  have hr : Mode.radius x = z.1 + z.2^2 := by
    change dot x x = _
    rw [dot_q,(chart_q hd).1]
    rfl
  have hx : embed x = p := Prod.ext rfl (congrArg (fun r : ℝ => 1-r) hr)
  have hq : BlockGraph.bX x = angular a (total z) := by
    simp only [angular,total,add_sub_cancel_right]
    exact (chart_q hd).2
  have hc : coordinates x = total z := Prod.ext hr rfl
  have hw := (SectionPDE.section_fields (smooth (angular_smooth ha)) x).1
  rw [hx,field_eq (angular_smooth ha),hc,hr,hq] at hw
  delta Q
  rw [hg,hw,show ∀ v : X, dot (-v) (-v) = dot v v by intro v; simp [dot],vector_square,hr,hq]
  rfl

theorem operator_eq (f : Scalar) (t : ℝ) (ha : ContDiff ℝ ∞ a) (hz : z ∈ core a) :
    operator (angular f) t (angular a) (total z) = -defect f t a z := by
  delta operator CliffordAngularCenter.defect defect CliffordGraph.residual
  rw [norm_eq ha hz,show angular a (total z) = -a z by simp [angular,total],
    show angular f (total z) = -f z by simp [angular,total]]
  dsimp only [total]
  ring

theorem signed_angular (ha : SmoothOdd a) : Signed (angular a) := by
  refine ⟨angular_smooth ha.1,fun r t => ?_⟩
  have ho := ha.2 (r-t^2,t)
  simp only [turn] at ho
  simp [angular,ho]

theorem angular_add (a k : Scalar) (s : ℝ) : angular (a + s • k) = angular a + s • angular k := by
  ext z
  simp [angular,add_comm]

theorem transfer (ha : SmoothOdd a) (hk : SmoothOdd k) (hl : Linearized f t a k b)
    {y : Base} (hy : y ∈ strict (angular a)) :
    deriv (fun s => operator (angular f) (t+s*b) (angular a + s • angular k) y) 0 = 0 := by
  let z : Base := (y.1-y.2^2,y.2)
  have he : total z = y := Prod.ext (sub_add_cancel _ _) rfl
  have hz : z ∈ core a := by
    rw [← CliffordAnchor.change_inverse a,CliffordAngularProfile.change_core,he]
    exact hy
  suffices (fun s => operator (angular f) (t+s*b) (angular a + s • angular k) y) =ᶠ[𝓝 0]
      (fun s => -defect f (t+s*b) (a+s • k) z) by
    rw [this.deriv_eq]
    change deriv (-(fun s => defect f (t+s*b) (a+s • k) z)) 0 = 0
    rw [deriv.neg,hl _ hz,neg_zero]
  have hc : Continuous (fun s : ℝ => |(a + s • k) z|) := by
    simp only [Pi.add_apply,Pi.smul_apply,smul_eq_mul]
    fun_prop
  have h0 : |(a + (0:ℝ) • k) z| < z.1 := by simpa using hz.1
  filter_upwards [hc.continuousAt.eventually (gt_mem_nhds h0)] with s hs
  rw [← angular_add,← he]
  exact operator_eq _ _ (ha.1.add (hk.1.const_smul s)) ⟨hs,hz.2⟩


set_option maxHeartbeats 1200000 in
theorem polynomial : ContDiff ℝ ∞ Angular.eval := by
  rw [contDiff_pi]
  intro i
  fin_cases i <;> dsimp [Angular.eval,Angular.read,value,laplace,quadratic,speed,drift,axial,
    square,difference,gram] <;> fun_prop

theorem samples_smooth (hg : Signed G) (hu : Signed U) :
    ContDiff ℝ ∞ (fun p : ℝ × Base =>
      ((G+p.1 • U) p.2, record 0 (jet (G+p.1 • U) p.2) p.2.1 p.2.2)) := by
  have hp : ContDiff ℝ ∞ (fun p : ℝ × Base => (G + p.1 • U) p.2) :=
    (hg.smooth.comp contDiff_snd).add (contDiff_fst.smul (hu.smooth.comp contDiff_snd))
  have hr : ContDiff ℝ ∞ (fun p : ℝ × Base => dr (G + p.1 • U) p.2) :=
    smooth_partial hp (1,0)
  have ht : ContDiff ℝ ∞ (fun p : ℝ × Base => dt (G + p.1 • U) p.2) :=
    smooth_partial hp (0,1)
  refine hp.prodMk ?_
  rw [contDiff_pi]
  intro i
  delta record jet
  fin_cases i
  · exact contDiff_const
  · exact contDiff_fst.comp contDiff_snd
  · exact contDiff_snd.comp contDiff_snd
  · exact hp
  · exact hr
  · exact ht
  · exact smooth_partial hr (1,0)
  · exact (smooth_partial hr (0,1)).add (smooth_partial ht (1,0))
  · exact smooth_partial ht (0,1)

theorem sq_center (hg : Signed G) : normSq G (0,0) = dt G (0,0)^2 := by
  simp [normSq,square,hg.axis]

def perturb (G U F : Function2) (t b : ℝ) (p : ℝ × Base) :=
  operator F (t+p.1*b) (G+p.1 • U) p.2

set_option maxHeartbeats 800000 in
theorem perturb_smooth (hg : Signed G) (hu : Signed U) (hf : Signed F)
    (hn : dt G (0,0) ≠ 0) (t b : ℝ) :
    ContDiffAt ℝ ∞ (perturb G U F t b) (0,0,0) := by
  have h := contDiff_pi.mp (polynomial.comp (samples_smooth hg hu))
  have he : ContDiff ℝ ∞ (fun p : ℝ × Base => CliffordAngularCenter.defect 0 (G+p.1 • U) p.2) := h 2
  have hs : ContDiff ℝ ∞ (fun p : ℝ × Base => normSq (G+p.1 • U) p.2) := h 0
  have hp : normSq (G+(0:ℝ) • U) (0,0) ≠ 0 := by
    rw [zero_smul,add_zero,sq_center hg]; exact pow_ne_zero 2 hn
  have hl : ContDiff ℝ ∞ (fun p : ℝ × Base => (t+p.1*b)*F p.2) :=
    (contDiff_const.add (contDiff_fst.mul contDiff_const)).mul (hf.smooth.comp contDiff_snd)
  exact he.contDiffAt.sub (hl.contDiffAt.mul (((hs.contDiffAt (x := ((0,0,0) : ℝ × Base))).sqrt hp).pow 3))

theorem axis_zero (hg : Signed G) {A : Function2} (hA : ContDiffAt ℝ ∞ A (0,0))
    (hv : ∀ᶠ z in 𝓝 ((0,0) : Base), z ∈ strict G → A z = 0) :
    dt A (0,0) = 0 := by
  have hd : ContinuousAt (dt A) (0,0) :=
    (hA.continuousAt_fderiv (by simp)).clm_apply continuousAt_const
  have hr : Tendsto (fun r : ℝ => (r,(0:ℝ))) (𝓝[>] 0) (𝓝 (0,0)) :=
    (tendsto_id.mono_left nhdsWithin_le_nhds).prodMk_nhds tendsto_const_nhds
  apply tendsto_nhds_unique_of_eventuallyEq (hd.tendsto.comp hr) tendsto_const_nhds
  filter_upwards [hr.eventually hv.eventually_nhds,self_mem_nhdsWithin,
    mem_nhdsWithin_of_mem_nhds (gt_mem_nhds zero_lt_one)] with r h hr hr'
  have ho : IsOpen (strict G) :=
    (isOpen_lt continuous_fst continuous_const).inter
      (isOpen_lt hg.smooth.continuous.abs (continuous_fst.sub (continuous_snd.pow 2)))
  have hm : (r,(0:ℝ)) ∈ strict G :=
    ⟨hr',by simpa [CliffordStrip.h,hg.axis] using (show 0 < r from hr)⟩
  have he : A =ᶠ[𝓝 (r,(0:ℝ))] fun _ => 0 := (h.and (ho.eventually_mem hm)).mono
    fun _ hx => hx.1 hx.2
  change dt A (r,0) = 0
  delta dt
  rw [he.fderiv_eq]
  simp


section Exchange

variable {P : ℝ × Base → ℝ}

theorem tangent_center (hg : Signed G) (hp : ContDiffAt ℝ ∞ P (0,0,0))
    (hz : ∀ z ∈ strict G, deriv (fun r => P (r,z)) 0 = 0) :
    HasDerivAt (fun s => dt (fun z => P (s,z)) (0,0)) 0 0 := by
  let S : ℝ × Base := (1,0,0)
  let T : ℝ × Base := (0,0,1)
  let w : ℝ × Base := (0,0,0)
  let D (v x : ℝ × Base) := fderiv ℝ P x v
  have hd (v) : ContDiffAt ℝ ∞ (D v) w :=
    (hp.fderiv_right (by simp)).clm_apply contDiffAt_const
  have he (v u) : fderiv ℝ (D v) w u = fderiv ℝ (fderiv ℝ P) w u v := by
    have h := (hp.fderiv_right (m := ∞) (by simp)).differentiableAt (by simp)
    dsimp only [D]
    rw [fderiv_clm_apply h (differentiableAt_const _)]
    simp [w]
  have hh := (hp.of_le (m := 1) (by simp)).eventually (by simp)
  let A (z : Base) := D S (0,z)
  have hc : ContDiffAt ℝ ∞ A (0,0) :=
    (hd S).comp (f := fun z : Base => ((0:ℝ),z)) _ (contDiffAt_const.prodMk contDiffAt_id)
  have hv : dt A (0,0) = 0 := by
    apply axis_zero hg hc
    have ht : Tendsto (fun z : Base => ((0:ℝ),z)) (𝓝 (0,0)) (𝓝 (0,0,0)) :=
      tendsto_const_nhds.prodMk_nhds tendsto_id
    filter_upwards [ht.eventually hh] with z hp' h
    have hq := (hp'.differentiableAt one_ne_zero).hasFDerivAt.comp_hasDerivAt
      (f := fun r : ℝ => (r,z)) 0 ((hasDerivAt_id' 0).prodMk (hasDerivAt_const _ z))
    exact hq.deriv.symm.trans (hz z h)
  have hv' : fderiv ℝ (D S) w T = 0 := by
    have h := ((hd S).differentiableAt (by simp)).hasFDerivAt.comp
      (f := fun z : Base => ((0:ℝ),z)) (0,0)
      ((hasFDerivAt_const (0:ℝ) ((0,0) : Base)).prodMk (hasFDerivAt_id _))
    exact (DFunLike.congr_fun h.fderiv (0,1)).symm.trans hv
  have ht : fderiv ℝ (D T) w S = 0 := by
    rw [he, (hp.isSymmSndFDerivAt (by simp)).eq,← he]
    exact hv'
  have h := ((hd T).differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt
    (f := fun s : ℝ => (s,((0,0) : Base))) 0
    ((hasDerivAt_id' 0).prodMk (hasDerivAt_const _ ((0,0) : Base)))
  change HasDerivAt (fun s => D T (s,0,0)) (fderiv ℝ (D T) w S) 0 at h
  rw [ht] at h
  apply h.congr_of_eventuallyEq
  have ht' : Tendsto (fun s : ℝ => (s,((0,0) : Base))) (𝓝 0) (𝓝 w) :=
    tendsto_id.prodMk_nhds tendsto_const_nhds
  filter_upwards [ht'.eventually hh] with s hs
  have hm := (hs.differentiableAt one_ne_zero).hasFDerivAt.comp
    (f := fun z : Base => (s,z)) (0,0) ((hasFDerivAt_const s _).prodMk (hasFDerivAt_id _))
  exact DFunLike.congr_fun hm.fderiv (0,1)

end Exchange

theorem cen_formula (hg : Signed G) (hf : Signed F) (hn : dt G (0,0) ≠ 0) (s : ℝ) :
    let B := dt G (0,0)
    let C := dr (dt G) (0,0)
    dt (operator F s G) (0,0) =
      B * (8 + 9*B^2 + 16*B*C) - s * dt F (0,0) * |B|^3 := by
  have h := CliffordAngularCenter.center_derivative hg.smooth hg.axis 0
  dsimp only at h
  rw [CliffordAngularCenter.mixed hg.smooth] at h
  have ha : ContDiff ℝ ∞ (normSq G) := by
    have he : ContDiff ℝ ∞ (fun p : ℝ × Base => normSq (G+p.1 • G) p.2) :=
      contDiff_pi.mp (polynomial.comp (samples_smooth hg hg)) 0
    have hj : ContDiff ℝ ∞ (fun z : Base => ((0:ℝ),z)) := contDiff_const.prodMk contDiff_id
    have hw := he.comp hj
    simpa only [Function.comp_def,zero_smul,add_zero] using hw
  have hr : ContDiffAt ℝ ∞ (fun z => (Real.sqrt (normSq G z))^3) (0,0) :=
    (ha.contDiffAt.sqrt (by rw [sq_center hg]; exact pow_ne_zero 2 hn)).pow 3
  have hf' : ContDiffAt ℝ ∞ (fun z => s * F z) (0,0) := contDiffAt_const.mul hf.smooth.contDiffAt
  have hR : DifferentiableAt ℝ (fun t => (Real.sqrt (normSq G (0,t)))^3) 0 :=
    (hr.differentiableAt (by simp)).comp 0 (f := fun t : ℝ => (0,t)) (by fun_prop)
  have h₁ := h.sub (((CliffordAngularCenter.axis_dt hf.smooth 0 0).const_mul s).fun_mul hR.hasDerivAt)
  have h₂ : DifferentiableAt ℝ (operator F s G) (0,0) :=
    ((CliffordAngularCenter.defect_smooth hg.smooth 0).differentiable one_ne_zero _).sub
      ((hf'.differentiableAt (by simp)).mul (hr.differentiableAt (by simp)))
  have h₃ := h₂.hasFDerivAt.comp_hasDerivAt (f := fun t : ℝ => (0,t)) 0
    ((hasDerivAt_const (0:ℝ) (0:ℝ)).prodMk (hasDerivAt_id' (0:ℝ)))
  have he := h₃.unique h₁
  simpa only [dt,sq_center hg,Real.sqrt_sq_eq_abs,hf.axis,mul_zero,zero_mul,
    sub_zero,zero_add,add_zero] using he

theorem imposed (ha : SmoothOdd a) (hf : SmoothOdd f) (hp : Prescribed f 1 a)
    (hn : dt (angular a) (0,0) ≠ 0) :
    let B := dt (angular a) (0,0)
    let C := dr (dt (angular a)) (0,0)
    B * (8 + 9*B^2 + 16*B*C) = dt (angular f) (0,0) * |B|^3 := by
  have hg := signed_angular ha
  have h := perturb_smooth hg hg (signed_angular hf) hn 1 0
  have hc := h.comp (f := fun z : Base => ((0:ℝ),z)) (0,0) (contDiffAt_const.prodMk contDiffAt_id)
  have hd : ContDiffAt ℝ ∞ (operator (angular f) 1 (angular a)) (0,0) := by
    simpa only [Function.comp_def,perturb,zero_smul,mul_zero,add_zero] using hc
  have hv : dt (operator (angular f) 1 (angular a)) (0,0) = 0 := by
    apply axis_zero hg hd
    filter_upwards with y hy
    let z : Base := (y.1-y.2^2,y.2)
    have he : total z = y := Prod.ext (sub_add_cancel _ _) rfl
    have hz : z ∈ core a := by
      rw [← CliffordAnchor.change_inverse a,CliffordAngularProfile.change_core,he]
      exact hy
    rw [← he,operator_eq _ _ ha.1 hz,hp _ (core_domain hz),neg_zero]
  rw [cen_formula hg (signed_angular hf) hn,one_mul] at hv
  exact sub_eq_zero.mp hv


theorem response_algebra {B C X Y P : ℝ}
    (hB : B ≠ 0) (hP : B * (8 + 9*B^2 + 16*B*C) = P * |B|^3)
    (h : HasDerivAt (fun s : ℝ =>
      (B+s*X)*(8+9*(B+s*X)^2+16*(B+s*X)*(C+s*Y))-(1+s)*P*|B+s*X|^3) 0 0) :
    16 * B^2 * Y - 16 * (1+B*C) * X = B*(8+9*B^2+16*B*C) := by
  have h' : HasDerivAt (fun s : ℝ =>
      (B+s*X)*(8+9*(B+s*X)^2+16*(B+s*X)*(C+s*Y)) -
        (1+s)*(B*(8+9*B^2+16*B*C))*(1+s*(X/B))^3) 0 0 := by
    apply h.congr_of_eventuallyEq
    have hc : Continuous (fun s : ℝ => 1+s*(X/B)) := by fun_prop
    filter_upwards [hc.continuousAt.eventually (lt_mem_nhds
      (show (0:ℝ) < 1+0*(X/B) by simp))] with s hs
    have he : |B+s*X| = |B| *(1+s*(X/B)) := by
      rw [show B+s*X = B*(1+s*(X/B)) by field_simp,abs_mul,abs_of_pos hs]
    rw [he,mul_pow,hP]
    ring
  have dx := ((hasDerivAt_id' (0:ℝ)).mul_const X).const_add B
  have dy := ((hasDerivAt_id' (0:ℝ)).mul_const Y).const_add C
  have dr := ((hasDerivAt_id' (0:ℝ)).mul_const (X/B)).const_add 1
  have h₁ := dx.fun_mul ((((dx.fun_pow 2).const_mul 9).const_add 8).add
    ((dx.const_mul 16).fun_mul dy))
  have h₂ := (((hasDerivAt_id' (0:ℝ)).const_add 1).mul_const
    (B*(8+9*B^2+16*B*C))).fun_mul (dr.fun_pow 3)
  have hv := (h₁.sub h₂).unique h'
  norm_num at hv
  field_simp at hv
  linarith

theorem dt_perturb (hg : ContDiff ℝ ∞ G) (hu : ContDiff ℝ ∞ U) (s : ℝ) :
    dt (G + s • U) = dt G + s • dt U := by
  ext z
  delta dt
  rw [fderiv_add (hg.differentiable (by simp) z)
    (show DifferentiableAt ℝ (s • U) z from (hu.const_smul s).differentiable (by simp) z),
    fderiv_const_smul (hu.differentiable (by simp) z)]
  rfl

theorem dr_perturb (hg : ContDiff ℝ ∞ G) (hu : ContDiff ℝ ∞ U) (s : ℝ) :
    dr (G + s • U) = dr G + s • dr U := by
  ext z
  delta dr
  rw [fderiv_add (hg.differentiable (by simp) z)
    (show DifferentiableAt ℝ (s • U) z from (hu.const_smul s).differentiable (by simp) z),
    fderiv_const_smul (hu.differentiable (by simp) z)]
  rfl

theorem constraint (ha : SmoothOdd a) (hf : SmoothOdd f) (hk : SmoothOdd k)
    (hp : Prescribed f 1 a) (hl : Linearized f 1 a k 1) (hn : dt (angular a) (0,0) ≠ 0) :
    let B := dt (angular a) (0,0)
    let C := dr (dt (angular a)) (0,0)
    let X := dt (angular k) (0,0)
    let Y := dr (dt (angular k)) (0,0)
    16*B^2*Y - 16*(1+B*C)*X = B*(8+9*B^2+16*B*C) := by
  have hg := signed_angular ha
  have hu := signed_angular hk
  have h := perturb_smooth hg hu (signed_angular hf) hn 1 1
  have hd := tangent_center hg h (fun _ hy => transfer ha hk hl hy)
  apply response_algebra hn (imposed ha hf hp hn)
  apply hd.congr_of_eventuallyEq
  have hh : Continuous (fun s : ℝ => dt (angular a) (0,0) + s * dt (angular k) (0,0)) :=
    continuous_const.add (continuous_id.mul continuous_const)
  filter_upwards [hh.continuousAt.eventually_ne
    (show dt (angular a) (0,0) + 0*dt (angular k) (0,0) ≠ 0 by simpa)] with s hs
  have hj : Signed (angular a + s • angular k) := by
    refine ⟨hg.smooth.add (hu.smooth.const_smul s),fun r t => ?_⟩
    simp only [Pi.add_apply,Pi.smul_apply,smul_eq_mul,hg.odd,hu.odd,mul_neg,neg_add]
  have hx : dt (angular a + s • angular k) (0,0) ≠ 0 := by
    rw [dt_perturb hg.smooth hu.smooth]; exact hs
  dsimp only [perturb]
  rw [cen_formula hj (signed_angular hf) hx,dt_perturb hg.smooth hu.smooth,
    dr_perturb (dt_smooth hg.smooth) (dt_smooth hu.smooth),mul_one]
  rfl


theorem axis_change (ha : ContDiff ℝ ∞ a) (r : ℝ) :
    dt (angular a) (r,0) = -dt a (r,0) := by
  have h := CliffordAngularProfile.change_velocity (angular_smooth ha) (r,0) 1
  rw [CliffordAnchor.change_inverse] at h
  simpa [total,dt] using congrArg Neg.neg h.symm

theorem mixed_change (ha : ContDiff ℝ ∞ a) :
    dr (dt (angular a)) (0,0) = -dr (dt a) (0,0) := by
  have hx := (hasDerivAt_id' (0:ℝ)).prodMk (hasDerivAt_const (0:ℝ) (0:ℝ))
  have h := ((dt_smooth (angular_smooth ha)).differentiable (by simp) (0,0)).hasFDerivAt
    |>.comp_hasDerivAt (f := fun r : ℝ => (r,0)) 0 hx
  have h' := ((dt_smooth ha).differentiable (by simp) (0,0)).hasFDerivAt
    |>.comp_hasDerivAt (f := fun r : ℝ => (r,0)) 0 hx
  exact h.unique (h'.neg.congr_of_eventuallyEq (Eventually.of_forall (axis_change ha)))

/-- Center identity for any actual response at the prescribed anchor. -/
theorem center_velocity (ha : Shape a) (hf : SmoothOdd f) (hk : SmoothOdd k)
    (hp : Prescribed f 1 a) (hl : Linearized f 1 a k 1) :
    let B := dt a (0,0)
    let C := dr (dt a) (0,0)
    let X := dt k (0,0)
    let Y := dr (dt k) (0,0)
    16*B^2*Y - 16*(1+B*C)*X = B*(8+9*B^2+16*B*C) := by
  have hn : dt (angular a) (0,0) ≠ 0 := by
    rw [axis_change ha.smooth,neg_ne_zero]
    exact ha.center
  have h := constraint ⟨ha.smooth,ha.odd⟩ hf hk hp hl hn
  dsimp only at h ⊢
  rw [axis_change ha.smooth,axis_change hk.1,mixed_change ha.smooth,mixed_change hk.1] at h
  linear_combination -h

theorem velocities (ha : Shape a) (hk : SmoothOdd k) {d : ℝ} (hs : Speed a k d) :
    |dt k (0,0)| ≤ d ∧ |dr (dt k) (0,0)| ≤ d := by
  have hp : (0,0) ∈ domain a := by
    have h := ha.odd (0,0)
    simp only [turn,neg_zero] at h
    have hz : a (0,0) = 0 := by linarith
    simp [domain,hz]
  constructor
  · have h := (hs _ hp).1 1 (by decide)
    rw [norm_iteratedFDeriv_one] at h
    have hi := (fderiv ℝ k (0,0)).le_opNorm ((0,1) : Base)
    simpa [dt,Prod.norm_def] using hi.trans (by simpa [Prod.norm_def] using h : _ ≤ d)
  · have h := (hs _ hp).1 2 (by decide)
    have he : dr (dt k) (0,0) =
        iteratedFDeriv ℝ 2 k (0,0) ![(1,0),(0,1)] := by
      have hd : DifferentiableAt ℝ (fderiv ℝ k) (0,0) :=
        ((hk.1.fderiv_right (m := ∞) (by simp)).differentiable (by simp)) _
      rw [iteratedFDeriv_two_apply]
      delta dr dt
      rw [fderiv_clm_apply hd (differentiableAt_const _)]
      simp
    rw [he,← Real.norm_eq_abs]
    apply ((iteratedFDeriv ℝ 2 k (0,0)).le_opNorm ![(1,0),(0,1)]).trans
    simpa [Fin.prod_univ_succ,Prod.norm_def] using h

theorem required_band (ha : Shape a) (hf : SmoothOdd f) (hk : SmoothOdd k)
    (hp : Prescribed f 1 a) (hl : Linearized f 1 a k 1) {η : ℝ} (hs : Speed a k (η/2)) :
    let B := dt a (0,0)
    let C := dr (dt a) (0,0)
    |B| * |8+9*B^2+16*B*C| ≤ 8 * (B^2 + |1+B*C|) * η := by
  obtain ⟨hx,hy⟩ := velocities ha hk hs
  dsimp only
  rw [← abs_mul,← center_velocity ha hf hk hp hl]
  apply (abs_sub _ _).trans
  rw [abs_mul,abs_mul (16 * (1 + _)),abs_mul,abs_mul,abs_of_nonneg (sq_nonneg (dt a (0,0))),
    abs_of_pos (by norm_num : (0:ℝ) < 16)]
  exact (add_le_add (mul_le_mul_of_nonneg_left hy (by positivity))
    (mul_le_mul_of_nonneg_left hx (by positivity))).trans_eq (by ring)


section Affine

def line (c : ℝ) (z : Base) := c * z.2

variable {c η δ : ℝ}

theorem line_deriv (c : ℝ) :
    fderiv ℝ (line c) = fun _ => c • ContinuousLinearMap.snd ℝ ℝ ℝ := by
  funext z
  exact (c • ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt.fderiv

theorem line_jets (hz : z ∈ domain (line c)) (j : ℕ) :
    ‖iteratedFDeriv ℝ j (line c) z‖ ≤ |c| := by
  rcases j with _|_|j
  · rw [norm_iteratedFDeriv_zero,Real.norm_eq_abs,line,abs_mul]
    exact mul_le_of_le_one_right (abs_nonneg _) (abs_le.mpr (CliffordAnchor.box hz).2)
  · rw [norm_iteratedFDeriv_one,line_deriv,norm_smul,Real.norm_eq_abs]
    exact mul_le_of_le_one_right (abs_nonneg _) (ContinuousLinearMap.norm_snd_le ℝ ℝ ℝ)
  · rw [← norm_iteratedFDeriv_fderiv,line_deriv,iteratedFDeriv_succ_const,
      Pi.zero_apply,norm_zero]
    exact abs_nonneg _

theorem partner (c : ℝ) (hz : z ∈ domain 0) :
    ∃ w ∈ domain (line c), ‖z - w‖ ≤ |c| := by
  let b := |c|
  have hb : 0 ≤ b := abs_nonneg c
  have hp : 0 < 1 + b := by positivity
  obtain ⟨⟨h₁,h₂⟩,h₃⟩ := CliffordAnchor.box hz
  have hy : |z.2| ≤ 1 := abs_le.mpr h₃
  refine ⟨((z.1+b)/(1+b),z.2/(1+b)),⟨?_,?_⟩,?_⟩
  · dsimp only [line]
    rw [abs_mul,abs_div,abs_of_pos hp,← mul_div_assoc]
    exact div_le_div_of_nonneg_right
      ((mul_le_of_le_one_right hb hy).trans (le_add_of_nonneg_left h₁)) hp.le
  · dsimp only
    rw [div_pow]
    have hs : z.1+z.2^2 ≤ 1 := hz.2
    field_simp
    nlinarith [mul_le_mul_of_nonneg_right h₂ hb]
  · simp only [Prod.norm_def,Prod.fst_sub,Prod.snd_sub,Real.norm_eq_abs,max_le_iff]
    constructor
    · rw [abs_le]
      change -b ≤ _ ∧ _ ≤ b
      constructor <;> field_simp <;>
        nlinarith [mul_nonneg h₁ hb,mul_le_mul_of_nonneg_right h₂ hb]
    · rw [abs_le]
      change -b ≤ _ ∧ _ ≤ b
      constructor <;> field_simp <;>
        nlinarith [mul_le_mul_of_nonneg_right h₃.1 hb,mul_le_mul_of_nonneg_right h₃.2 hb]

theorem zero_in_band (h : |c| ≤ η) : Band (line c) η 0 := by
  refine ⟨⟨contDiff_const,by simp⟩,?_,?_⟩
  · intro z hz
    have hz' : z ∈ domain 0 := ⟨by simpa using (CliffordAnchor.box hz).1.1,hz.2⟩
    refine ⟨z,hz',by simpa using (abs_nonneg c).trans h,fun j _ => ?_⟩
    rw [iteratedFDeriv_zero,Pi.zero_apply,sub_zero]
    exact (line_jets hz j).trans h
  · intro z hz
    obtain ⟨w,hw,he⟩ := partner c hz
    refine ⟨w,hw,he.trans h,fun j _ => ?_⟩
    rw [iteratedFDeriv_zero,Pi.zero_apply,zero_sub,norm_neg]
    exact (line_jets hw j).trans h

/-- An affine anchor cannot pass both tests if the driven equation admits
even one smooth odd solution at the anchor itself. -/
theorem line_excluded (ha : Shape (line c)) (hf : SmoothOdd f) (hp : Prescribed f 1 (line c))
    (hd : 0 < δ) (hg : ∀ g, Band (line c) η g → Guard g δ)
    (hv : DriveTest f 1 (line c) (η/2)) (hk : SmoothOdd k) (hl : Linearized f 1 (line c) k 1) :
    False := by
  have hb : dt (line c) = fun _ => c := by ext; simp [dt,line_deriv]
  have h := required_band ha hf hk hp hl (hv k hk hl)
  dsimp only at h
  rw [hb,show dr (fun _ => c) (0,0) = 0 by simp [dr],mul_zero,add_zero,mul_zero,add_zero,
    abs_one,abs_of_pos (by positivity : 0 < 8 + 9*c^2)] at h
  have he : |c| ≤ η := by
    by_contra! hu
    have he := mul_lt_mul_of_pos_left hu (by positivity : 0 < 8 * (c^2+1))
    linarith [mul_nonneg (abs_nonneg c) (sq_nonneg c)]
  have hw := (hg _ (zero_in_band he) (0,1) (by simp [domain])).1
  exact hd.not_ge (by simpa using hw)

end Affine
end Submission.Lib.CliffordCenterDrive
