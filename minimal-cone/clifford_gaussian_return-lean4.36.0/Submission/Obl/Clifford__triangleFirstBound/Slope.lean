import Mathlib
import Submission.Lib.CliffordWindowChart
import Submission.Lib.CliffordStrip
import Submission.Lib.CliffordSupport

/-! Smooth division at the symmetry axis and the slope of the graph
constraint in the new unknown, the change of amplitude. -/

open Set Filter
open scoped Topology ContDiff
open Submission.Lib
open Submission.Lib.CliffordAngular.Angular
open Submission.Lib.CliffordSupport.Quadratic
open Submission.Lib.CliffordStripTrials (domain)
open Submission.Lib.CliffordTriangle.Triangle (chart time target)
open Submission.Lib.CliffordAngularCenter (defect)
set_option autoImplicit false
noncomputable section
namespace Submission.Obl.Clifford__triangleFirstBound

open CliffordStrip (Signed)
open CliffordWindowChart (average average_smooth average_time)
open CliffordAngularCenter (axis_dt)

variable {A G U : Shape}

def quotient (U : Shape) := average (dt U)

theorem quotient_smooth (hu : ContDiff ℝ ∞ U) : ContDiff ℝ ∞ (quotient U) :=
  average_smooth (dt_smooth hu)

theorem signed_dt (hu : Signed U) (r t : ℝ) : dt U (r,-t) = dt U (r,t) := by
  have h := (axis_dt hu.smooth r (-t)).comp (h := fun x => -x) t (hasDerivAt_id' t).neg
  have hh : (fun x => U (r,x)) ∘ (fun x => -x) = fun x => -U (r,x) :=
    funext (hu.odd r)
  rw [hh] at h
  linarith [h.unique (axis_dt hu.smooth r t).neg]

theorem quotient_even (hu : Signed U) (r t : ℝ) :
    quotient U (r,-t) = quotient U (r,t) := by
  simp only [quotient,average,mul_neg,signed_dt hu]

theorem quotient_mul (hu : Signed U) (r t : ℝ) :
    t * quotient U (r,t) = U (r,t) := by
  have h0 : U (r,0) = 0 := by
    have ho := hu.odd r 0
    rw [neg_zero] at ho
    linarith
  have hd : Continuous (fun y : ℝ => dt U (r,y)) :=
    (dt_smooth hu.smooth).continuous.comp (continuous_const.prodMk continuous_id)
  change time (average (dt U)) (r,t) = _
  rw [average_time,intervalIntegral.integral_eq_sub_of_hasDerivAt (f := fun y => U (r,y))
    (fun y _ => axis_dt hu.smooth r y) (hd.intervalIntegrable _ _),h0,sub_zero]

def atHeight (p : Pair) (d : ℝ) : Triple := (p.1,p.2,d)
def plane (x : Triple) : Pair := (x.1,x.2.1)
def level (A : Shape) (x : Triple) : ℝ := A (plane x) + x.2.2
def sample (A : Shape) (x : Triple) : Pair := (x.1,x.2.1 * level A x)
def reflectQ (x : Triple) : Triple := (x.1,-x.2.1,x.2.2)

def averageSlope (A G : Shape) (x : Triple) : ℝ :=
  ∫ s : ℝ in 0..1, dt G (x.1, x.2.1 * (A (plane x) + s*x.2.2))

def slope (A G : Shape) (x : Triple) : ℝ :=
  averageSlope A G x + x.1 * (2*A (plane x) + x.2.2)

variable (ha : CliffordTriangle.Triangle.Data A) (hg : Signed G)
    (hc : ∀ z, G (chart A z) = target A z)

theorem smooth_plane : ContDiff ℝ ∞ plane := contDiff_fst.prodMk contDiff_snd.fst

include ha in
theorem level_smooth : ContDiff ℝ ∞ (level A) :=
  (ha.smooth.comp smooth_plane).add contDiff_snd.snd

include ha in
theorem sample_smooth : ContDiff ℝ ∞ (sample A) :=
  contDiff_fst.prodMk (contDiff_snd.fst.mul (level_smooth ha))

include ha hg in
theorem slope_smooth : ContDiff ℝ ∞ (slope A G) := by
  have hs : ContDiff ℝ ∞ (fun x : Triple × ℝ =>
      dt G (x.1.1, x.1.2.1 * (A (plane x.1) + x.2*x.1.2.2))) :=
    (dt_smooth hg.smooth).comp (contDiff_fst.fst.prodMk (contDiff_fst.snd.fst.mul
      (((ha.smooth.comp smooth_plane).comp contDiff_fst).add
        (contDiff_snd.mul contDiff_fst.snd.snd))))
  exact hs.parametric_intervalIntegral.add (contDiff_fst.mul
    ((contDiff_const.mul (ha.smooth.comp smooth_plane)).add contDiff_snd.snd))

include ha hg in
theorem slope_even (x : Triple) : slope A G (reflectQ x) = slope A G x := by
  simp only [slope,averageSlope,reflectQ,plane,neg_mul,ha.even,signed_dt hg]

theorem slope_base (A G : Shape) (z : Pair) :
    slope A G (atHeight z 0) = dt G (chart A z) + 2*z.1*A z := by
  simp [slope,averageSlope,atHeight,chart,time,plane]
  ring

include ha hg hc in
theorem slope_pos {p : Pair} (hp : p ∈ domain) : 0 < slope A G (atHeight p 0) := by
  have h := CliffordTriangle.Triangle.slope_eq ha hc hg.smooth p.1 p.2
  have hr := (abs_nonneg _).trans hp.1
  have hh : slope A G (atHeight p 0) * dt (time A) p = 1+p.1*A p^2 := by
    rw [slope_base,add_mul,h]
    ring
  exact pos_of_mul_pos_left (hh.symm ▸ (show 0 < 1+p.1*A p^2 by positivity)) (ha.slope p).le

include hg in
theorem averageSlope_mul (A : Shape) (p : Pair) (d : ℝ) :
    (p.2*d) * averageSlope A G (atHeight p d) =
    G (sample A (atHeight p d)) - G (chart A p) := by
  let t := fun s : ℝ => p.2 * (A p + s*d)
  have h (s) : HasDerivAt (fun x => G (p.1,t x)) ((p.2*d)*dt G (p.1,t s)) s := by
    have ht : HasDerivAt t (p.2*d) s := by
      simpa only [one_mul] using!
        ((((hasDerivAt_id' s).mul_const d).const_add (A p)).const_mul p.2)
    rw [mul_comm]
    exact (axis_dt hg.smooth _ _).comp s ht
  have hd : Continuous (fun s => (p.2*d)*dt G (p.1,t s)) := by
    have ht : Continuous t := by unfold t; fun_prop
    exact continuous_const.mul ((dt_smooth hg.smooth).continuous.comp
      (continuous_const.prodMk ht))
  have e := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := 0) (b := 1)
    (fun s _ => h s) (hd.intervalIntegrable _ _)
  rw [intervalIntegral.integral_const_mul] at e
  simpa only [t,one_mul,zero_mul,add_zero] using! e

include hg hc in
theorem slope_mul (p : Pair) (d : ℝ) :
    p.2*d * slope A G (atHeight p d) = G (sample A (atHeight p d)) -
      p.2 * (1-p.1*(A p+d)^2) := by
  rw [slope,mul_add,averageSlope_mul hg,hc]
  simp only [target,atHeight,plane]
  ring


structure Reciprocal (A G : Shape) (m : Triple → ℝ) : Prop where
  smooth : ContDiff ℝ ∞ m
  even : ∀ x, m (reflectQ x) = m x
  outside : ∀ x, 2 ≤ ‖x‖ → m x = 0
  inverse : ∀ p ∈ domain, ∀ᶠ x in 𝓝 (atHeight p 0), m x * slope A G x = 1

theorem smooth_height : ContDiff ℝ ∞ (fun p => atHeight p 0) :=
  contDiff_fst.prodMk (contDiff_snd.prodMk contDiff_const)

include ha hg hc in
open scoped Manifold in
theorem reciprocal : ∃ m, Reciprocal A G m := by
  let S := (fun p => atHeight p 0) '' domain
  have hs : IsCompact S := CliffordWindowChart.compact.image smooth_height.continuous
  let W := {x : Triple | 0 < slope A G x ∧ ‖x‖ < 2}
  have hw : IsOpen W :=
    (isOpen_lt (continuous_const (y := (0 : ℝ))) (slope_smooth ha hg).continuous).inter
      (isOpen_lt continuous_norm (continuous_const (y := (2 : ℝ))))
  have hsub : S ⊆ W := by
    rintro _ ⟨p,hp,rfl⟩
    refine ⟨slope_pos ha hg hc hp,?_⟩
    have hr := (abs_nonneg _).trans hp.1
    have hq := hp.1.trans hp.2
    simp only [atHeight,Prod.norm_def,Real.norm_eq_abs,abs_of_nonneg hr,abs_zero,max_lt_iff]
    exact ⟨hp.2.trans_lt (by norm_num),hq.trans_lt (by norm_num),by norm_num⟩
  obtain ⟨b,h0,h1,_⟩ := exists_contMDiffMap_zero_one_nhds_of_isClosed 𝓘(ℝ,Triple)
    (n := ⊤) hw.isClosed_compl hs.isClosed
    (disjoint_right.mpr fun _ hx hy => hy (hsub hx))
  have hb : ContDiff ℝ ∞ ⇑b := contMDiff_iff_contDiff.mp b.contMDiff
  have ht : ContDiff ℝ ∞ reflectQ := by unfold reflectQ; fun_prop
  let m := fun x => b x * b (reflectQ x) / slope A G x
  refine ⟨m,contDiff_iff_contDiffAt.mpr ?_,?_,?_,?_⟩
  · intro x
    by_cases hx : x ∈ W
    · exact (hb.mul (hb.comp ht)).contDiffAt.div (slope_smooth ha hg).contDiffAt hx.1.ne'
    · apply (contDiffAt_const (c := (0:ℝ))).congr_of_eventuallyEq
      filter_upwards [h0.filter_mono (nhds_le_nhdsSet (show x ∈ Wᶜ from hx))] with y hy
      simp [m,hy]
  · intro x
    have he : reflectQ (reflectQ x) = x := by simp [reflectQ]
    dsimp only [m]
    rw [he,slope_even ha hg,mul_comm]
  · intro x hx
    have h : x ∈ Wᶜ := fun hw' => not_lt.mpr hx hw'.2
    simp [m,h0.self_of_nhdsSet _ h]
  · intro p hp
    have hp' : atHeight p 0 ∈ S := mem_image_of_mem _ hp
    have hy : reflectQ (atHeight p 0) ∈ S :=
      ⟨(p.1,-p.2),⟨by simpa using hp.1,hp.2⟩,rfl⟩
    filter_upwards [h1.filter_mono (nhds_le_nhdsSet hp'),
      ht.continuous.continuousAt.eventually (h1.filter_mono (nhds_le_nhdsSet hy)),
      hw.eventually_mem (hsub hp')] with x hx hx' hw'
    dsimp only [m]
    rw [div_mul_cancel₀ _ hw'.1.ne',hx,hx',one_mul]

def forcing (A U : Shape) (m : Triple → ℝ) (x : Triple) :=
  m x * (level A x * quotient U (sample A x))

variable {m : Triple → ℝ}

include ha in
theorem forcing_smooth (hu : ContDiff ℝ ∞ U) (hm : Reciprocal A G m) :
    ContDiff ℝ ∞ (forcing A U m) :=
  hm.smooth.mul ((level_smooth ha).mul ((quotient_smooth hu).comp (sample_smooth ha)))

include ha in
theorem forcing_even (hu : Signed U) (hm : Reciprocal A G m) (r q d : ℝ) :
    forcing A U m (r,-q,d) = forcing A U m (r,q,d) := by
  have h : m (r,-q,d) = m (r,q,d) := hm.even (r,q,d)
  simp only [forcing,h,sample,level,plane,ha.even,neg_mul,quotient_even hu]

theorem forcing_mul (hu : Signed U) {p : Pair} {d : ℝ}
    (hm : m (atHeight p d) * slope A G (atHeight p d) = 1) :
    p.2 * forcing A U m (atHeight p d) * slope A G (atHeight p d) =
      U (sample A (atHeight p d)) := by
  let x := atHeight p d
  have he : (p.2 * level A x) * quotient U (sample A x) = U (sample A x) :=
    quotient_mul hu _ _
  rw [← he]
  change p.2 * (m x * (level A x * quotient U (sample A x))) * slope A G x = _
  change m x * slope A G x = 1 at hm
  linear_combination p.2 * level A x * quotient U (sample A x) * hm

end Submission.Obl.Clifford__triangleFirstBound
