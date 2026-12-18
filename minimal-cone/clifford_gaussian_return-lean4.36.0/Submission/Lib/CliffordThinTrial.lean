import Submission.Lib.CliffordStripTrial
import Submission.Lib.CliffordThinTrial.Box

/-! # A thin collar criterion for the Gaussian prescription -/

open Set Filter Metric
open scoped ContDiff Topology
open Submission.Lib.CliffordStripTrial (Plane JBound inverse_bound pull_bound perturbation mirror_twice)
open Submission.Lib.CliffordAngular.Angular (Function2 dr dt)
open Submission.Lib.CliffordTriangle.Triangle (chart time shape Data)
open Submission.Lib.CliffordStripSeed (mirror raw raw_odd Seed)
open Submission.Lib.CliffordStripTrials (domain Margins)
open Submission.Lib.CliffordStripDrive (Amplitude Bound Near Reference allowance)
open Submission.Lib.CliffordWindowChart (height_deriv)
open Submission.Lib.CliffordWindow (center Window)
open Submission.Lib.CliffordWindowSeed (measure)
open Submission.Lib.CliffordSliceFit (Small norm_measure measure_sum)
set_option autoImplicit false
noncomputable section
namespace Submission.Lib.CliffordThinTrial

def collar : Set Plane :=
  {p | |p.2| < p.1 + 1/50000 ∧ p.1 < 1 + 1/50000}

structure Sharp (a : Function2) : Prop where
  amplitude : Amplitude a
  slope : ∀ p ∈ collar, 1 + |dr (time a) p| ≤ 2 * dt (time a) p
  high : ∀ p ∈ collar, ∀ j : ℕ, 1 ≤ j → j ≤ 8 →
    ‖iteratedFDeriv ℝ (j+1) (time a) p‖ ≤ 1000^j
  upper : ∀ p ∈ domain, |p.2| * a p ^ 2 ≤ 989/1000
  size : Bound a (10^9-100)
  window : ∀ r z : ℝ, 0 < r → r ≤ 1 → |z| ≤ 1 →
    |shape a (r,z) - center (r,z)| ≤ 9/10^6 ∧
    |2*r*(1-r)*(dr (shape a) (r,z) - dr center (r,z))| ≤ 95/10^6 ∧
    |dt (shape a) (r,z) - dt center (r,z)| ≤ 95/10^6
  smooth : ∀ p ∈ collar, ContDiffAt ℝ ∞ (fun q => raw a (0,q)) p
  curvature : ∀ p ∈ collar, JBound 8 (1/10^37) 1000000 (fun q => raw a (0,q)) p


open Submission.Lib.CliffordWindowChart (average average_bound average_smooth average_slope reproduce)
open Submission.Lib.CliffordTriangle.Triangle (chart_smooth inverse_chart chart_surjective)

variable {a : Function2}

theorem inside : domain ⊆ collar := fun _ hp =>
  ⟨hp.1.trans_lt (lt_add_of_pos_right _ (by norm_num)),
    hp.2.trans_lt (lt_add_of_pos_right _ (by norm_num))⟩

theorem around : IsOpen collar :=
  (isOpen_lt continuous_snd.abs (continuous_fst.add continuous_const)).inter
    (isOpen_lt continuous_fst continuous_const)

theorem Sharp.dt_le (h : Sharp a) (x : Plane) (hx : x ∈ collar) :
    1/2 ≤ dt (time a) x := by
  linarith [h.slope x hx,abs_nonneg (dr (time a) x)]

/-- Clip the derivative of the height before integrating it, so that
the chart becomes globally invertible without changing on the collar. -/
theorem Sharp.global (h : Sharp a) : ∃ b, Data b ∧ EqOn b a collar ∧ ∀ x, 1/4 ≤ b x := by
  let clip (u : ℝ) := 1/4 + Real.smoothTransition (4*u-1) * (u-1/4)
  have hc : ContDiff ℝ ∞ clip := contDiff_const.add
    ((Real.smoothTransition.contDiff.comp ((contDiff_const.mul contDiff_id).sub
      contDiff_const)).mul (contDiff_id.sub contDiff_const))
  let d := clip ∘ dt (time a)
  have ht : ContDiff ℝ ∞ (time a) := contDiff_snd.mul h.amplitude.1
  have hd : ContDiff ℝ ∞ d := hc.comp (Submission.Lib.CliffordAngular.Angular.dt_smooth ht)
  have hb (x) : 1/4 ≤ d x := by
    change 1/4 ≤ clip (dt (time a) x)
    dsimp only [clip]
    rcases le_total (dt (time a) x) (1/4) with he|he
    · rw [Real.smoothTransition.zero_of_nonpos (by linarith),zero_mul,add_zero]
    exact le_add_of_nonneg_right (mul_nonneg (Real.smoothTransition.nonneg _) (sub_nonneg.mpr he))
  have he : EqOn (average d) a collar := by
    intro x hx
    apply reproduce hd
    intro t ht'
    refine ⟨h.amplitude.1.contDiffAt,?_⟩
    have hm : (x.1,t*x.2) ∈ collar := by
      refine ⟨?_,hx.2⟩
      change |t*x.2| < _
      rw [abs_mul,abs_of_nonneg ht'.1]
      exact (mul_le_of_le_one_left (abs_nonneg _) ht'.2).trans_lt hx.1
    dsimp only [d,Function.comp_apply,clip]
    rw [Real.smoothTransition.one_of_one_le (by linarith [h.dt_le _ hm]),one_mul,add_sub_cancel]
  refine ⟨average d,⟨average_smooth hd,?_,⟨1/4,by norm_num,average_bound hd hb⟩,
    fun x => ?_,?_⟩,he,average_bound hd hb⟩
  · have even (r q) : dt (time a) (r,-q) = dt (time a) (r,q) := by
      have e : (fun t => time a (r,-t)) = fun t => -time a (r,t) := by
        ext t; simp only [time,neg_mul,h.amplitude.2]
      have h' : HasDerivAt (fun t => time a (r,-t)) (dt (time a) (r,-q) * -1) q :=
        (height_deriv h.amplitude.1.contDiffAt).comp q (hasDerivAt_id' q).neg
      rw [e] at h'
      simpa using h'.unique (height_deriv h.amplitude.1.contDiffAt).neg
    intro r q
    apply intervalIntegral.integral_congr
    intro t _
    simp only [d,Function.comp_apply,mul_neg,even]
  · rw [average_slope hd]
    exact lt_of_lt_of_le (by norm_num) (hb x)
  · intro r q hq hr
    have hm : (r,q) ∈ domain := ⟨hq,hr⟩
    rw [he (inside hm)]
    exact (h.upper _ hm).trans_lt (by norm_num)

/-- Uniform localization at scale 10⁻⁵ with the reflection symmetry. -/
theorem thin_mask : ∃ g : Function2, ContDiff ℝ ∞ g ∧
    (∀ p, g (mirror p) = g p) ∧ (∀ x ∈ domain, g x = 1) ∧
    (∀ p ∉ collar, g =ᶠ[𝓝 p] 0) ∧ (∀ p, JBound 8 1 4000000 g p) := by
  obtain ⟨b,hb,h1,h0,hj⟩ := Box.cutoff domain (h := 1/2000000) (by norm_num)
  have hz (p : Plane) (hp : p ∉ collar) : b =ᶠ[𝓝 p] 0 := by
    apply h0
    intro hx
    apply hp
    obtain ⟨x,hd,he⟩ := mem_thickening_iff.mp hx
    rw [dist_eq_norm,Prod.norm_def,Prod.fst_sub,Prod.snd_sub,max_lt_iff,
      Real.norm_eq_abs,Real.norm_eq_abs,abs_lt,abs_lt] at he
    have hy := abs_le.mp hd.1
    exact ⟨abs_lt.mpr ⟨by linarith,by linarith⟩,by linarith [hd.2]⟩
  have hm : ContDiff ℝ ∞ (b ∘ mirror) := hb.comp mirror.contDiff
  refine ⟨(1/2:ℝ) • (b + b ∘ mirror),(hb.add hm).const_smul (1/2:ℝ),?_,?_,?_,?_⟩
  · intro p
    simp only [Pi.smul_apply,Pi.add_apply,Function.comp_apply,mirror_twice,add_comm]
  · intro p hp
    have hr : mirror p ∈ domain := ⟨by change |-p.2| ≤ _; rw [abs_neg]; exact hp.1,hp.2⟩
    simp only [Pi.smul_apply,Pi.add_apply,Function.comp_apply,h1 _ hp,h1 _ hr,smul_eq_mul]
    norm_num
  · intro p hp
    have hr : mirror p ∉ collar := by
      intro hy
      have ht : |-p.2| < p.1 + 1/50000 := hy.1
      rw [abs_neg] at ht
      exact hp ⟨ht,hy.2⟩
    filter_upwards [hz _ hp,(hz _ hr).comp_tendsto (mirror.continuous.tendsto p)] with y he he'
    change b y = 0 at he
    change b (mirror y) = 0 at he'
    simp [he,he']
  · have hn : ‖mirror‖ ≤ 1 := by
      apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one
      intro x
      change ‖(x.1,-x.2)‖ ≤ _
      simp only [Prod.norm_def,norm_neg,one_mul,le_refl]
    intro p i hi
    rw [iteratedFDeriv_const_smul_apply (f := b + b ∘ mirror) ((hb.add hm).contDiffAt.of_le (by simp)),
      iteratedFDeriv_add_apply (hb.contDiffAt.of_le (by simp)) (hm.contDiffAt.of_le (by simp)),
      norm_smul,Real.norm_eq_abs,abs_of_pos (by norm_num : (0:ℝ)<1/2)]
    have h' : ‖iteratedFDeriv ℝ i (b ∘ mirror) p‖ ≤ ‖iteratedFDeriv ℝ i b (mirror p)‖ := by
      rw [mirror.iteratedFDeriv_comp_right hb p (by simp)]
      refine (ContinuousMultilinearMap.norm_compContinuousLinearMap_le ..).trans
        (mul_le_of_le_one_right (norm_nonneg _) ?_)
      simp only [Finset.prod_const, Finset.card_univ,Fintype.card_fin]
      exact pow_le_one₀ (norm_nonneg _) hn
    have aux := add_le_add (hj _ hi p) (h'.trans (hj _ hi (mirror p)))
    norm_num at aux
    linarith [norm_add_le (iteratedFDeriv ℝ i b p) (iteratedFDeriv ℝ i (b ∘ mirror) p)]


theorem Sharp.change (h : Sharp a) {b : Function2} (hb : Data b) (he : EqOn b a collar)
    {Z : Plane → Plane} (hz : ContDiff ℝ ∞ Z) (hl : Function.LeftInverse Z (chart b))
    {p : Plane} (hp : p ∈ collar) {u : Function2} (hu : ContDiff ℝ ∞ u)
    (hd : JBound 8 (1/10^37) 5000000 u p) (j : ℕ) (hj : j ≤ 8) :
    ‖iteratedFDeriv ℝ j (u ∘ Z) (chart b p)‖ < (100000:ℝ)^j/10^20 := by
  let X := chart b
  let Y := fderiv ℝ Z ∘ X
  have hx : ContDiff ℝ ∞ X := chart_smooth hb
  have hr : Function.RightInverse Z X := hl.rightInverse_of_surjective (chart_surjective hb)
  have hy : ContDiff ℝ ∞ Y := (hz.fderiv_right (by simp)).comp hx
  have hxy (q : Plane) : (fderiv ℝ X q).comp (Y q) = ContinuousLinearMap.id ℝ Plane := by
    have eq : X ∘ Z = id := funext hr
    have d := fderiv_comp (X q) (hx.differentiable (by simp) (Z (X q)))
      (hz.differentiable (by simp) (X q))
    rw [eq,fderiv_id,show Z (X q) = q from hl q] at d
    exact d.symm
  have hyx : (Y p).comp (fderiv ℝ X p) = ContinuousLinearMap.id ℝ Plane := by
    have eq : Z ∘ X = id := funext hl
    have d := fderiv_comp p (hz.differentiable (by simp) (X p)) (hx.differentiable (by simp) p)
    rw [eq,fderiv_id] at d
    exact d.symm
  have het : time b =ᶠ[𝓝 p] time a := by
    filter_upwards [around.mem_nhds hp] with q hq
    exact congrArg (q.2 * ·) (he hq)
  have hc : ‖Y p‖ ≤ 2 := by
    apply ContinuousLinearMap.opNorm_le_bound _ (by norm_num)
    intro v
    let w := Y p v
    have ew : (w.1,w.1 * dr (time a) p + w.2 * dt (time a) p) = v := by
      have d := (hasFDerivAt_fst (𝕜 := ℝ) (p := p)).prodMk
        ((Submission.Lib.CliffordTriangle.Triangle.time_smooth hb).differentiable (by simp) p).hasFDerivAt
      have e : fderiv ℝ X p w = v := DFunLike.congr_fun (hxy p) v
      rw [show fderiv ℝ X p = _ from d.fderiv] at e
      change (w.1,fderiv ℝ (time b) p w) = v at e
      rw [het.fderiv_eq] at e
      rw [← Submission.Lib.CliffordTriangle.Cylinder.D_split]; exact e
    have h₁ : |w.1| ≤ ‖v‖ := (congrArg Prod.fst ew) ▸
      (show |v.1| ≤ ‖v‖ by rw [← Real.norm_eq_abs]; exact norm_fst_le _)
    have h₂ : |w.1*dr (time a) p + w.2*dt (time a) p| ≤ ‖v‖ := by
      rw [show w.1*dr (time a) p + w.2*dt (time a) p = v.2 from congrArg Prod.snd ew,
        ← Real.norm_eq_abs]
      exact norm_snd_le _
    have hd' : 0 < dt (time a) p := lt_of_lt_of_le (by norm_num) (h.dt_le p hp)
    change ‖w‖ ≤ _
    rw [Prod.norm_def,Real.norm_eq_abs,Real.norm_eq_abs]
    refine max_le (by linarith [norm_nonneg v]) (le_of_mul_le_mul_right ?_ hd')
    calc
      _ = |(w.1*dr (time a) p + w.2*dt (time a) p) - w.1*dr (time a) p| := by
        rw [add_sub_cancel_left,abs_mul,abs_of_pos hd']
      _ ≤ ‖v‖ + ‖v‖ * |dr (time a) p| := (abs_sub ..).trans
        (add_le_add h₂ (by rw [abs_mul]; gcongr))
      _ ≤ _ := by linarith [mul_le_mul_of_nonneg_left (h.slope p hp) (norm_nonneg v)]
  have hjets (i : ℕ) (hi : 1 ≤ i) (hi' : i ≤ 8) :
      ‖iteratedFDeriv ℝ i (fderiv ℝ X) p‖ ≤ 1000^i := by
    rw [norm_iteratedFDeriv_fderiv]
    have ht := Submission.Lib.CliffordTriangle.Triangle.time_smooth hb
    have hl' : ‖iteratedFDeriv ℝ (i+1) (time b) p‖ ≤ 1000^i := by
      rw [(het.iteratedFDeriv ℝ _).self_of_nhds]
      exact h.high p hp i hi hi'
    change ‖iteratedFDeriv ℝ (i+1) (fun q => (q.1,time b q)) p‖ ≤ _
    rw [iteratedFDeriv_prodMk contDiffAt_fst ht.contDiffAt (by simp)]
    apply ContinuousMultilinearMap.opNorm_le_bound (by positivity)
    intro m
    rw [ContinuousMultilinearMap.prod_apply,Prod.norm_def]
    refine max_le (((iteratedFDeriv ℝ (i+1) Prod.fst p).le_opNorm _).trans ?_)
      (((iteratedFDeriv ℝ (i+1) (time b) p).le_opNorm _).trans
        (mul_le_mul_of_nonneg_right hl' (by positivity)))
    rw [← norm_iteratedFDeriv_fderiv,show fderiv ℝ (Prod.fst : Plane → ℝ) =
      fun _ => ContinuousLinearMap.fst ℝ ℝ ℝ from funext fun _ => fderiv_fst,
      iteratedFDeriv_const_of_ne (by omega : i ≠ 0)]
    simp; positivity
  have hY : JBound 8 2 20000 Y p :=
    inverse_bound (hx.fderiv_right (m := ∞) (by simp)).contDiffAt hy.contDiffAt
      (Eventually.of_forall hxy) hyx (by norm_num) (by norm_num) (by norm_num)
      hjets hc (by intro i hi hi'; interval_cases i <;> norm_num)
  have eq : (u ∘ Z) ∘ X = u := funext (fun x => congrArg u (hl x))
  refine (pull_bound (n := j) (A := 1/10^37) (L := 5000000) (B := 2) (R := 20000)
    hx.contDiffAt hy.contDiffAt (Eventually.of_forall hxy)
    (Eventually.of_forall (hx.differentiable (by simp))) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (hu.comp hz) (by rw [eq]; exact fun i hi => hd _ (hi.trans hj))
    (fun i hi => hY _ (hi.trans hj))).trans_lt ?_
  interval_cases j <;> norm_num


theorem Sharp.prepare (h : Sharp a) :
    ∃ f : Function2, ContDiff ℝ ∞ f ∧ (∀ r y, f (r,-y) = -f (r,y)) ∧
      (∀ j : ℕ, j ≤ 8 → ∀ x, ‖iteratedFDeriv ℝ j f x‖ < (100000:ℝ)^j/10^20) ∧
      ∀ p ∈ domain, raw a (0,p) = f (chart a p) := by
  obtain ⟨g,hg,hm,h1,h0,hj⟩ := thin_mask
  obtain ⟨b,hb,he,_⟩ := h.global
  obtain ⟨Z,hz,hl⟩ := inverse_chart hb
  let u (p : Plane) := g p * raw a (0,p)
  have hu0 (p : Plane) (hp : p ∉ collar) : u =ᶠ[𝓝 p] fun _ => 0 := by
    filter_upwards [h0 p hp] with q hq
    exact mul_eq_zero_of_left hq _
  have hu : ContDiff ℝ ∞ u := by
    apply contDiff_iff_contDiffAt.mpr
    intro p
    by_cases hp : p ∈ collar
    · exact hg.contDiffAt.mul (h.smooth p hp)
    exact contDiffAt_const.congr_of_eventuallyEq (hu0 p hp)
  refine ⟨u ∘ Z,hu.comp hz,?_,?_,?_⟩
  · intro r y
    obtain ⟨p,hp⟩ := chart_surjective hb (r,y)
    have e : (r,-y) = chart b (mirror p) := by
      change mirror (r,y) = _
      rw [← hp]
      change (p.1,-(p.2*b (p.1,p.2))) = (p.1,-p.2*b (p.1,-p.2))
      rw [hb.even,neg_mul]
    rw [e,← hp,Function.comp_apply,Function.comp_apply,hl,hl]
    simp only [u,hm,raw_odd h.amplitude,mul_neg]
  · intro j hj' x
    obtain ⟨p,rfl⟩ := chart_surjective hb x
    by_cases hp : p ∈ collar
    · have hu' := JBound.mul hg.contDiffAt (h.smooth p hp) (hj p) (h.curvature p hp)
      simp only [one_mul,show (4000000:ℝ)+1000000 = 5000000 by norm_num] at hu'
      exact h.change hb he hz hl hp hu hu' j hj'
    have e : u ∘ Z =ᶠ[𝓝 (chart b p)] fun _ => 0 :=
      (hu0 (Z (chart b p)) (by rwa [hl])).comp_tendsto (hz.continuous.tendsto _)
    rw [(e.iteratedFDeriv ℝ j).self_of_nhds]
    cases j with
    | zero => rw [norm_iteratedFDeriv_zero,norm_zero]; positivity
    | succ j => rw [iteratedFDeriv_succ_const,Pi.zero_apply,norm_zero]; positivity
  · intro p hp
    have hh : chart a p = chart b p := by simp only [chart,time,he (inside hp)]
    rw [hh,Function.comp_apply,hl]
    simp only [u,h1 p hp,one_mul]

theorem Sharp.stable (h : Sharp a) {V : Function2} (hv : Small (1/10^6) V) :
    Window (a+V) := by
  intro r z hr hr' hz'
  obtain ⟨h₀,h₁,h₂⟩ := h.window r z hr hr' hz'
  have hm := norm_measure hv hr hr' hz'
  have he := measure_sum h.amplitude.1 hv.smooth hr z
  have hq : (r,r*z) ∈ domain := by
    refine ⟨?_,hr'⟩
    change |r*z| ≤ r
    rw [abs_mul,abs_of_pos hr]
    exact mul_le_of_le_one_right hr.le hz'
  have hb : |shape V (r,z)| ≤ 1/10^6 := by
    rw [shape,abs_mul,abs_of_nonneg (Real.sqrt_nonneg r)]
    exact (mul_le_of_le_one_left (abs_nonneg _) (Real.sqrt_le_one.mpr hr')).trans
      (hv.test _ hq).1
  simp only [CliffordWindowSeed.measure,Prod.norm_def,max_le_iff,Real.norm_eq_abs] at hm
  simp only [CliffordWindowSeed.measure,Prod.mk_add_mk,Prod.mk.injEq] at he
  have ha {x y z b c : ℝ} (hx : |x| ≤ b) (hy : |y-z| ≤ c) :
      |y+x-z| ≤ b+c := by
    rw [add_comm y x,add_sub_assoc]
    exact (abs_add_le ..).trans (add_le_add hx hy)
  rw [he.1,mul_sub,he.2.1,he.2.2]
  rw [mul_sub] at h₁
  exact ⟨(ha hb h₀).trans (by norm_num),(ha hm.2.1 h₁).trans (by norm_num),
    (ha hm.2.2 h₂).trans (by norm_num)⟩


theorem time_partial {A : Function2} (hA : Amplitude A) (p : Plane) :
    dt (time A) p = A p + p.2 * dt A p := by
  have h : HasDerivAt (fun t => A (p.1,t)) (dt A p) p.2 :=
    (hA.1.differentiable (by simp) p).hasFDerivAt.comp_hasDerivAt p.2
      ((hasDerivAt_const p.2 p.1).prodMk (hasDerivAt_id' _))
  simpa using (height_deriv (r := p.1) (q := p.2) hA.1.contDiffAt).unique
    ((hasDerivAt_id' _).fun_mul h)

theorem Sharp.room (h : Sharp a) (A : Function2) (hA : Amplitude A) (hn : Near a A 1) :
    Margins (1/100) A ∧ Bound A (10^9) := by
  have hv := perturbation h.amplitude hA hn
  have small (p) (hp : p ∈ domain) :
      |A p - a p| ≤ 1/10^6 ∧ |p.2 * (dt A p - dt a p)| ≤ 1/10^6 := by
    obtain ⟨h₀,h₁,_⟩ := hv.test p hp
    refine ⟨h₀,?_⟩
    have eq : dt (A-a) p = dt A p - dt a p := by
      delta dt
      rw [fderiv_sub (hA.1.differentiable (by simp) _) (h.amplitude.1.differentiable (by simp) _)]
      rfl
    rw [← eq,abs_mul]
    exact (mul_le_of_le_one_left (abs_nonneg _) (hp.1.trans hp.2)).trans h₁
  obtain ⟨b,_,he,hb⟩ := h.global
  have hw := h.stable hv
  rw [add_sub_cancel] at hw
  refine ⟨⟨hA.2,?_,?_,?_,hw⟩,?_⟩
  · intro p hp
    have hl := hb p
    rw [he (inside hp)] at hl
    linarith [(abs_le.mp (small p hp).1).1]
  · intro p hp
    have hl := h.dt_le _ (inside hp)
    rw [time_partial h.amplitude] at hl
    rw [time_partial hA]
    obtain ⟨h₀,h₁⟩ := small p hp
    linarith [(abs_le.mp h₀).1,(abs_le.mp h₁).1]
  · intro p hp
    have hx := abs_le.mp (small p hp).1
    have hs : (A p - a p)^2 ≤ (1/10^6)^2 := sq_le_sq' hx.1 hx.2
    have hsq : A p^2 ≤ (1001/1000) * a p ^ 2 + 1001*(A p-a p)^2 := by
      linarith [sq_nonneg (1000*(A p-a p)-a p)]
    have hm := mul_le_of_le_one_left (sq_nonneg (A p-a p)) (hp.1.trans hp.2)
    linarith [mul_le_mul_of_nonneg_left hsq (abs_nonneg p.2),h.upper p hp]
  · intro j hj p hp
    have he := h.size j hj p hp
    have hd := (hn j hj p hp).trans (show 1*allowance j ≤ 100 from by
      interval_cases j <;> norm_num [allowance])
    linarith [norm_le_insert' (iteratedFDeriv ℝ j A p) (iteratedFDeriv ℝ j a p)]

theorem Sharp.seed (h : Sharp a) : ∃ f, Seed a f := by
  obtain ⟨f,hs,ho,hb,hr⟩ := h.prepare
  exact ⟨f,h.amplitude,hs,ho,fun j hj p _ => hb j hj p,hr,h.room⟩

end Submission.Lib.CliffordThinTrial
