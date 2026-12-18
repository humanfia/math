import Submission.Lib.CliffordStripTrial.Extend
import Submission.Lib.CliffordSliceFit.Room

/-! # A quantitative local criterion for constructing the references -/

open Set Filter
open scoped ContDiff Topology
open Submission.Lib.CliffordAngular.Angular (Function2 dr dt)
open Submission.Lib.CliffordTriangle.Triangle (chart time shape)
open Submission.Lib.CliffordStripSeed (mirror raw raw_odd Seed)
open Submission.Lib.CliffordStripTrials (domain Margins)
open Submission.Lib.CliffordStripDrive (Amplitude Bound Near Reference allowance)
open Submission.Lib.CliffordWindowChart (height_deriv)
open Submission.Lib.CliffordWindow (center Window)
open Submission.Lib.CliffordWindowSeed (measure)
open Submission.Lib.CliffordSliceFit (Small norm_measure measure_sum)
set_option autoImplicit false
noncomputable section
namespace Submission.Lib.CliffordStripTrial

/-- All tests on the changes of variables are in the original triangle coordinates. -/
structure Trial (a : Function2) : Prop where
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
  curvature : ∀ p ∈ collar, JBound 8 (1/10^28) 100000 (fun q => raw a (0,q)) p

variable {a A : Function2} {p : Plane}

theorem Trial.half (h : Trial a) (hp : p ∈ collar) : 1/2 ≤ dt (time a) p := by
  linarith [h.slope p hp,abs_nonneg (dr (time a) p)]

theorem Trial.coordinates (h : Trial a) : Coordinates (chart a) := by
  have ht : ContDiff ℝ ∞ (time a) := contDiff_snd.mul h.amplitude.1
  refine ⟨fun _ _ => (contDiff_fst.prodMk ht).contDiffAt,?_,?_,?_,?_⟩
  · rintro ⟨r,q⟩ _
    change (r,-q*a (r,-q)) = (r,-(q*a (r,q)))
    rw [h.amplitude.2,neg_mul]
  · rintro ⟨r,q⟩ hp ⟨s,t⟩ ht' e
    obtain rfl : r = s := congrArg Prod.fst e
    have hm : StrictMonoOn (fun t => time a (r,t)) (Ioo (-(r+1/2000)) (r+1/2000)) := by
      apply strictMonoOn_of_deriv_pos (convex_Ioo ..)
        (ht.continuous.comp (continuous_const.prodMk continuous_id)).continuousOn
      intro x hx
      change 0 < deriv (fun y => time a (r,y)) x
      rw [(height_deriv h.amplitude.1.contDiffAt).deriv]
      exact lt_of_lt_of_le (by norm_num)
        (h.half (p := (r,x)) ⟨abs_lt.mpr (interior_subset hx),hp.2⟩)
    exact Prod.ext rfl (hm.injOn (abs_lt.mp hp.1) (abs_lt.mp ht'.1) (congrArg Prod.snd e))
  · intro p hp v
    let w := fderiv ℝ (chart a) p v
    have he : w = (v.1,v.1*dr (time a) p+v.2*dt (time a) p) := by
      have d := (hasFDerivAt_fst (𝕜 := ℝ) (p := p)).prodMk
        (ht.differentiable (by simp) p).hasFDerivAt
      change fderiv ℝ (fun x => (x.1,time a x)) p v = _
      rw [d.fderiv]
      exact Prod.ext rfl (Submission.Lib.CliffordTriangle.Cylinder.D_split (time a) v p)
    have hr : |v.1| ≤ ‖w‖ := by simp [← Real.norm_eq_abs,he]
    have hs : |v.1*dr (time a) p+v.2*dt (time a) p| ≤ ‖w‖ := by
      simp [← Real.norm_eq_abs,he]
    have hv := abs_sub (v.1*dr (time a) p+v.2*dt (time a) p) (v.1*dr (time a) p)
    rw [add_sub_cancel_left,abs_mul,abs_mul,abs_of_pos
      (lt_of_lt_of_le (by norm_num) (h.half hp))] at hv
    rw [Prod.norm_def,Real.norm_eq_abs,Real.norm_eq_abs]
    change max |v.1| |v.2| ≤ 2*‖w‖
    refine max_le (by linarith [norm_nonneg w]) ?_
    apply le_of_mul_le_mul_right _ (lt_of_lt_of_le (by norm_num) (h.half hp))
    linarith [mul_le_mul_of_nonneg_right hr (abs_nonneg (dr (time a) p)),
      mul_le_mul_of_nonneg_left (h.slope p hp) (norm_nonneg w)]
  · intro p hp j hj hj'
    have hf : ‖iteratedFDeriv ℝ (j+1) (Prod.fst : Plane → ℝ) p‖ = 0 := by
      rw [← norm_iteratedFDeriv_fderiv,show fderiv ℝ (Prod.fst : Plane → ℝ) =
        fun _ => ContinuousLinearMap.fst ℝ ℝ ℝ from funext fun _ => fderiv_fst,
        iteratedFDeriv_const_of_ne (by omega : j ≠ 0),Pi.zero_apply,norm_zero]
    change ‖iteratedFDeriv ℝ (j+1) (fun x => (x.1,time a x)) p‖ ≤ _
    rw [iteratedFDeriv_prodMk contDiffAt_fst ht.contDiffAt (by simp)]
    refine ContinuousMultilinearMap.opNorm_le_bound (by positivity) fun m => ?_
    rw [ContinuousMultilinearMap.prod_apply,Prod.norm_def]
    exact max_le (((iteratedFDeriv ℝ (j+1) Prod.fst p).le_opNorm m).trans
      (mul_le_mul_of_nonneg_right (hf.le.trans (by positivity)) (by positivity)))
      (((iteratedFDeriv ℝ (j+1) (time a) p).le_opNorm m).trans
        (mul_le_mul_of_nonneg_right (h.high p hp j hj hj') (by positivity)))

theorem Trial.lower (h : Trial a) (hp : p ∈ domain) : 1/2 ≤ a p := by
  obtain ⟨r,q⟩ := p
  have ht : ContDiff ℝ ∞ (time a) := contDiff_snd.mul h.amplitude.1
  have hq : |q| ≤ r := hp.1
  have hh : a (r,|q|) = a (r,q) := by
    rcases le_total 0 q with he|he
    · rw [abs_of_nonneg he]
    · rw [abs_of_nonpos he,h.amplitude.2]
  rcases (abs_nonneg q).eq_or_lt with he|he
  · obtain rfl := abs_eq_zero.mp he.symm
    have hs := h.half (collar_mem hp)
    have hd := (h.amplitude.1.differentiable (by simp) (r,0)).hasFDerivAt.comp_hasDerivAt
      (0:ℝ) ((hasDerivAt_const (0:ℝ) r).prodMk (hasDerivAt_id' 0))
    rw [(height_deriv h.amplitude.1.contDiffAt).unique ((hasDerivAt_id' _).mul hd)] at hs
    simpa using hs
  obtain ⟨x,hx,ex⟩ := exists_hasDerivAt_eq_slope (fun y => time a (r,y))
    (fun y => dt (time a) (r,y)) he
    (ht.continuous.comp (continuous_const.prodMk continuous_id)).continuousOn
    (fun _ _ => height_deriv h.amplitude.1.contDiffAt)
  have hs := h.half (collar_mem (p := (r,x)) ⟨by
    change |x| ≤ r; rw [abs_of_pos hx.1]; exact hx.2.le.trans hq,hp.2⟩)
  rw [ex,time,time,zero_mul,sub_zero,sub_zero,mul_div_cancel_left₀ _ he.ne',hh] at hs
  exact hs


theorem perturbation (ha : Amplitude a) (hA : Amplitude A) (hn : Near a A 1) :
    Small (1/10^6) (A-a) := by
  refine ⟨hA.1.sub ha.1,fun r q => by simp only [Pi.sub_apply,hA.2,ha.2],?_⟩
  intro p hp
  have hc (j : ℕ) (hj : j ≤ 3) :
      ‖iteratedFDeriv ℝ j (A-a) p‖ ≤ 1 * allowance j := by
    rw [iteratedFDeriv_sub_apply (hA.1.contDiffAt.of_le (by simp))
      (ha.1.contDiffAt.of_le (by simp))]
    exact hn j hj p hp
  have h0 := hc 0 (by decide)
  have h1 := hc 1 (by decide)
  rw [norm_iteratedFDeriv_one] at h1
  rw [norm_iteratedFDeriv_zero,Real.norm_eq_abs] at h0
  have hu (v : Plane) (hv : ‖v‖ = 1) :
      |fderiv ℝ (A-a) p v| ≤ 1/10^6 := by
    rw [← Real.norm_eq_abs]
    refine ((fderiv ℝ (A-a) p).le_opNorm v).trans ?_
    rw [hv,mul_one]
    exact h1.trans (by norm_num [allowance])
  refine ⟨h0.trans (by norm_num [allowance]),hu (0,1) (by simp),?_⟩
  rw [abs_mul]
  have hle : |p.1-1| ≤ 1 := abs_le.mpr
    ⟨by linarith [(abs_nonneg _).trans hp.1],by linarith [hp.2]⟩
  exact (mul_le_of_le_one_left (abs_nonneg _) hle).trans (hu (1,0) (by simp))

theorem Trial.perturb_window (h : Trial a) {V : Function2} (hv : Small (1/10^6) V) :
    Window (a+V) := by
  intro r z hr hr' hz
  have ht : |V (r,r*z)| ≤ 1/10^6 := (hv.test _ ⟨by
    change |r*z| ≤ r
    rw [abs_mul,abs_of_pos hr]; exact mul_le_of_le_one_right hr.le hz,hr'⟩).1
  have hme : ‖measure (shape (a+V)) r z - measure (shape a) r z‖ ≤ 5 * (1/10^6) := by
    rw [measure_sum h.amplitude.1 hv.smooth hr,add_sub_cancel_left]
    exact norm_measure hv hr hr' hz
  simp only [Submission.Lib.CliffordWindowSeed.measure,Prod.norm_def,Prod.fst_sub,Prod.snd_sub,Real.norm_eq_abs,max_le_iff,
    ← mul_sub] at hme
  obtain ⟨h0,h1,h2⟩ := h.window r z hr hr' hz
  have he : |shape (a+V) (r,z) - shape a (r,z)| ≤ 1/10^6 := by
    rw [shape,shape,Pi.add_apply,mul_add,add_sub_cancel_left,abs_mul,
      abs_of_nonneg (Real.sqrt_nonneg _)]
    exact (mul_le_of_le_one_left (abs_nonneg _) (Real.sqrt_le_one.mpr hr')).trans ht
  obtain ⟨_,hs,hd⟩ := hme
  rw [abs_le] at he h0 h1 h2 hs hd
  refine ⟨abs_le.mpr ⟨by linarith,by linarith⟩,abs_le.mpr ⟨by linarith,by linarith⟩,
    abs_le.mpr ⟨by linarith,by linarith⟩⟩

theorem Trial.perturb_upper (h : Trial a) {V : Function2} (hv : Small (1/10^6) V)
    (hp : p ∈ domain) :
    |p.2| * (a+V) p ^ 2 ≤ 1 - 1/100 := by
  have hb := (hv.test p hp).1
  have hv' : (V p)^2 ≤ (1/10^6)^2 := sq_le_sq.mpr (hb.trans (le_abs_self _))
  have hs : (a p + V p)^2 ≤ (10001/10000)*(a p)^2 + 10001*(V p)^2 := by
    nlinarith [sq_nonneg (a p - 10000 * V p)]
  rw [Pi.add_apply]
  refine (mul_le_mul_of_nonneg_left hs (abs_nonneg _)).trans ?_
  have hV := (mul_le_of_le_one_left (sq_nonneg (V p)) (hp.1.trans hp.2)).trans hv'
  linarith [h.upper p hp]

theorem Trial.room (h : Trial a) (A : Function2) (hA : Amplitude A) (hn : Near a A 1) :
    Margins (1/100) A ∧ Bound A (10^9) := by
  have hv := perturbation h.amplitude hA hn
  have he : a + (A-a) = A := add_sub_cancel ..
  constructor
  · rw [← he]
    refine ⟨by rw [he]; exact hA.2,?_,?_,fun p hp => h.perturb_upper hv hp,
      h.perturb_window hv⟩
    · intro p hp
      rw [Pi.add_apply]
      linarith [h.lower hp,(abs_le.mp (hv.test p hp).1).1]
    · rintro ⟨r,q⟩ hp
      let V := A-a
      have hd : ContDiff ℝ ∞ (time V) := contDiff_snd.mul hv.smooth
      have ha : ContDiff ℝ ∞ (time a) := contDiff_snd.mul h.amplitude.1
      have ht : time (a+V) = time a + time V := by ext; simp [time,mul_add]
      have d := (hv.smooth.differentiable (by simp) (r,q)).hasFDerivAt.comp_hasDerivAt
        q ((hasDerivAt_const q r).prodMk (hasDerivAt_id' q))
      have hV : dt (time V) (r,q) = V (r,q) + q * dt V (r,q) := by
        have h' : HasDerivAt (fun y => V (r,y)) (dt V (r,q)) q := d
        rw [(height_deriv hv.smooth.contDiffAt).unique ((hasDerivAt_id' q).mul h'),one_mul]
      change 1/100 ≤ dt (time (a+V)) (r,q)
      rw [ht]
      have add : dt (time a+time V) (r,q) = dt (time a) (r,q) + dt (time V) (r,q) := by
        simp only [dt,fderiv_add (ha.differentiable (by simp) _) (hd.differentiable (by simp) _),
          add_apply]
      rw [add,hV]
      have hv₀ : |V (r,q)| ≤ 1/10^6 := (hv.test _ hp).1
      have hv₁ : |q*dt V (r,q)| ≤ 1/10^6 := by
        rw [abs_mul]
        exact (mul_le_of_le_one_left (abs_nonneg _) (hp.1.trans hp.2)).trans (hv.test _ hp).2.1
      linarith [h.half (collar_mem hp), (abs_le.mp hv₀).1,(abs_le.mp hv₁).1]
  · intro j hj p hp
    refine (norm_le_insert' _ (iteratedFDeriv ℝ j a p)).trans
      ((add_le_add (h.size j hj p hp) (hn j hj p hp)).trans ?_)
    interval_cases j <;> norm_num [allowance]

theorem Trial.seed (h : Trial a) : ∃ f, Seed a f := by
  obtain ⟨f,hf,ho,hb,he⟩ := h.coordinates.extend (fun q => raw a (0,q))
    h.smooth (fun p _ => raw_odd h.amplitude 0 p) h.curvature
  exact ⟨f,h.amplitude,hf,ho,fun j hj p _ => hb j hj p,he,h.room⟩

theorem Trial.eventually (h : Trial a) :
    ∀ᶠ k : ℕ in atTop, ∃ A f, Reference k A f := by
  obtain ⟨f,hf⟩ := h.seed
  filter_upwards [hf.eventually] with k hk
  exact ⟨a,hk⟩

end Submission.Lib.CliffordStripTrial
