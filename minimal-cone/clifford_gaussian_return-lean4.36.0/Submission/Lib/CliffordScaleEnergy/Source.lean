import Submission.Lib.CliffordScaleEnergy.Basic
import Submission.Lib.CliffordWindowBounds

/-! # Control of the prescribed term by the mass of two amplitudes -/

open Set MeasureTheory
open scoped ContDiff
open Submission.Lib.CliffordAngular.Angular (Function2 dt dt_smooth)
open Submission.Lib.CliffordWindow (strip variation Window)
open Submission.Lib.CliffordEnergy (Point amp closedStrip strip_subset strip_measurable)
open Submission.Lib.CliffordStripTrials (Margins domain)
open Submission.Lib.CliffordStripDrive
open Submission.Lib.CliffordWindowBounds

noncomputable section
set_option autoImplicit false
namespace Submission.Lib.CliffordScaleEnergy

variable {k : ℕ} {a f A F G Y : Function2} {t d : ℝ} {p : Point}

theorem shape_bound (hw : Window A) (hp : p ∈ strip) : |variation (amp A) p| ≤ 3 := by
  obtain ⟨r,z⟩ := p
  have hr : r ∈ Ioo (0:ℝ) 1 := hp.1
  have hz : |z| ≤ 1 := abs_le.mpr (Ioo_subset_Icc_self hp.2)
  have h := (hw r z hr.1 hr.2.le hz).1
  rw [center_eq] at h
  have hy := coord_mem (Ioo_subset_Icc_self hr)
  have hs : √(coord r) ≤ 1 := by simpa using Real.sqrt_le_sqrt hy.2
  obtain ⟨hl,hu⟩ := range_P hy hz
  have hP := mul_nonneg (Real.sqrt_nonneg (coord r)) (le_trans (by norm_num) hl)
  have hU := mul_le_mul hs hu (by linarith) zero_le_one
  change |Submission.Lib.CliffordTriangle.Triangle.shape A (r,z)| ≤ _
  rw [abs_le] at h ⊢
  constructor <;> linarith

theorem small_prescription (ha : Reference k a f) {r y : ℝ} (hr : r ∈ Icc (0:ℝ) 1)
    (hy : |y| ≤ 1) :
    |f (r,y)| ≤ 1/10^20 ∧ |dt f (r,y)| ≤ 1/10^15 ∧ |f (r,y)| ≤ 1/10^15 * |y| := by
  have h1 (x : Point) (hx : x ∈ Metric.closedBall (0:Point) 2) :
      ‖fderiv ℝ f x‖ ≤ 1/10^15 := by
    rw [Metric.mem_closedBall,dist_zero_right] at hx
    have h := ha.small 1 (by decide) x hx
    rw [norm_iteratedFDeriv_one] at h
    norm_num at h ⊢
    exact h
  have hm (v : ℝ) (hv : |v| ≤ 1) : (r,v) ∈ Metric.closedBall (0:Point) 2 := by
    rw [Metric.mem_closedBall,dist_zero_right,Prod.norm_def,max_le_iff]
    simp only [Real.norm_eq_abs,abs_of_nonneg hr.1]
    constructor <;> linarith [hr.2]
  have hb := hm _ hy
  have he := hm 0 (by norm_num)
  refine ⟨?_,?_,?_⟩
  · rw [Metric.mem_closedBall,dist_zero_right] at hb
    have h := ha.small 0 (by decide) _ hb
    rwa [norm_iteratedFDeriv_zero,Real.norm_eq_abs,pow_zero] at h
  · have h := (fderiv ℝ f (r,y)).le_of_opNorm_le (h1 _ hb) (0,1)
    simpa [Prod.norm_def,Real.norm_eq_abs,dt] using h
  · have h := (convex_closedBall (0:Point) 2).norm_image_sub_le_of_norm_fderiv_le
      (fun x _ => ha.smooth.differentiable (by simp) x) h1 he hb
    have eq : f (r,0) = 0 := by
      have h0 := ha.odd r 0
      rw [neg_zero] at h0
      linarith
    simpa [eq,Prod.norm_def,Real.norm_eq_abs] using h

private theorem algebra {x y d b t u v : ℝ} (hb : |b| ≤ 3)
    (ht : |t| ≤ 1) (hu : |u| ≤ 1/10^20) (hv : |v| ≤ 1/10^12) :
    (d * u * (1+b^2) * (x+y) + t*v*(x^2-y^2)) ≤
      (x^2+y^2)/4000 + 4/10^35*d^2 := by
  have hn : |1+b^2| ≤ 10 := by
    rw [abs_of_nonneg (by positivity)]
    nlinarith [sq_abs b, abs_nonneg b]
  have h1 : |u*(1+b^2)| ≤ 1/10^19 := by
    rw [abs_mul]
    exact (mul_le_mul hu hn (abs_nonneg _) (by norm_num)).trans (by norm_num)
  have hu' : d*u*(1+b^2)*(x+y) ≤ |d| *(1/10^19)*|x+y| := by
    refine (le_abs_self _).trans ?_
    rw [mul_assoc d,abs_mul,abs_mul]
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h1 (abs_nonneg _)) (abs_nonneg _)
  have hv' : t*v*(x^2-y^2) ≤ 1/10^12*(x^2+y^2) := by
    refine (le_abs_self _).trans ?_
    rw [abs_mul,abs_mul]
    exact mul_le_mul ((mul_le_mul ht hv (abs_nonneg _) zero_le_one).trans (one_mul _).le)
      ((abs_sub _ _).trans (by rw [abs_of_nonneg (sq_nonneg x),abs_of_nonneg (sq_nonneg y)]))
      (abs_nonneg _) (by norm_num)
  have hh := sq_nonneg (|x+y| - (5/10^16)*|d|)
  rw [sub_sq,mul_pow,sq_abs,sq_abs] at hh
  linarith only [hu',hv',hh,sq_nonneg d,sq_nonneg (x-y),sq_nonneg x,sq_nonneg y]

theorem source_integrable (hk : 3 ≤ k) (ha : ContDiff ℝ ∞ A) (hf : ContDiff ℝ ∞ f)
    (hF : Continuous F) (hG : Continuous G) :
    IntegrableOn (source k f t d A F G) strip := by
  have hb : Continuous (amp A) := ha.continuous.comp (continuous_fst.prodMk
    (continuous_fst.mul continuous_snd))
  have hu := hf.continuous
  have hv := (dt_smooth hf).continuous
  have hw := density_strip hk
  apply on_strip
  have hy : Continuous (fun p : Point => (p.1,p.1*p.2*amp A p)) :=
    continuous_fst.prodMk ((continuous_fst.mul continuous_snd).mul hb)
  have hs : Continuous (fun p : Point => √p.1) := continuous_fst.sqrt
  exact (((hw.mul continuous_snd.continuousOn).mul hs.continuousOn).mul
    (((((continuous_const.mul (hu.comp hy)).add
      ((continuous_const.mul (hv.comp hy)).mul ((continuous_fst.mul continuous_snd).mul hF))).mul
       (continuous_const.add ((hs.mul hb).pow 2))).add
      ((continuous_const.mul (hu.comp hy)).mul
      ((continuous_const.mul (hs.mul hb)).mul (hs.mul hF)))).continuousOn)).mul
      (hs.mul hG).continuousOn

private theorem potential {b r v j s : ℝ} (hb : |b| ≤ 3) (hs : |s| ≤ 1)
    (hr : |r| ≤ 1) (hv : |v| ≤ 1/10^15) (hj : |j| ≤ 3/10^15) :
    |v*r*(1+b^2)+j*(2*b*s)| ≤ 1/10^12 := by
  have hn : |1+b^2| ≤ 10 := by
    rw [abs_of_nonneg (by positivity)]
    nlinarith [sq_abs b, abs_nonneg b]
  apply (abs_add_le _ _).trans
  rw [abs_mul, abs_mul, abs_mul j, abs_mul, abs_mul 2]
  refine le_trans (add_le_add
    (mul_le_mul (mul_le_mul hv hr (abs_nonneg _) (by norm_num)) hn (abs_nonneg _) (by norm_num))
    (mul_le_mul hj (mul_le_mul (mul_le_mul_of_nonneg_left hb (abs_nonneg (2:ℝ))) hs
      (abs_nonneg _) (by positivity)) (by positivity) (by norm_num))) (by norm_num)

set_option maxHeartbeats 600000 in
theorem source_bound (hk : 3 ≤ k) (ha : Reference k a f) (ht : t ∈ Ioc (0:ℝ) 1)
    (hm : Margins (1/100) A) (d : ℝ) (F Y : Function2) (hp : p ∈ strip) :
    source k f t d A F (F + Y + Y) p ≤
      (density k p.1 * p.1 * (p.2 * (F+Y) p)^2 + density k p.1 * p.1 * (p.2 * Y p)^2) / 4000 +
      density k p.1 * (4/10^35*d^2) := by
  let r := p.1
  let z := p.2
  let b := variation (amp A) p
  let y := r*z*amp A p
  have hr : r ∈ Icc (0:ℝ) 1 := (strip_subset hp).1
  have hz : |z| ≤ 1 := abs_le.mpr (strip_subset hp).2
  have hr' : |r| ≤ 1 := by rw [abs_of_nonneg hr.1]; exact hr.2
  have hs : |√r| ≤ 1 := by
    rw [abs_of_nonneg (Real.sqrt_nonneg _)]
    simpa using Real.sqrt_le_sqrt hr.2
  have hb : |b| ≤ 3 := shape_bound hm.window hp
  have hu : |r*z| ≤ r := by
    rw [abs_mul, abs_of_nonneg hr.1]
    exact mul_le_of_le_one_right hr.1 hz
  have hy : |y| ≤ 1 := by
    have h := hm.upper (r,r*z) ⟨hu,hr.2⟩
    change |r*z| * (amp A p)^2 ≤ _ at h
    have h' : y^2 ≤ 1 := by
      dsimp only [y]
      rw [mul_pow,← sq_abs (r*z),sq,mul_assoc]
      exact (mul_le_mul (hu.trans hr.2) h (by positivity) zero_le_one).trans (by norm_num)
    nlinarith [sq_abs y]
  obtain ⟨h1,h2,h3⟩ := small_prescription ha hr hy
  obtain ⟨j,hj,hj'⟩ : ∃ j, |j| ≤ 3/10^15 ∧ f (r,y) = z*j := by
    have e : y = z*(√r*b) := by
      dsimp only [y,b,variation,r,z]
      rw [← mul_assoc (√p.1),Real.mul_self_sqrt hp.1.1.le]
      ring
    have m : |f (r,y)| ≤ |z| * (3/10^15) := by
      apply h3.trans
      rw [e,abs_mul,abs_mul]
      have h' := mul_le_mul hs hb (abs_nonneg _) zero_le_one
      convert! mul_le_mul_of_nonneg_left h' (show 0 ≤ |z|/10^15 by positivity) using 1 <;> ring
    by_cases h : z = 0
    · rw [h, abs_zero,zero_mul] at m
      exact ⟨0,by norm_num,by rw [mul_zero];exact abs_nonpos_iff.mp m⟩
    exact ⟨f (r,y)/z, by rw [abs_div,div_le_iff₀ (abs_pos.mpr h),mul_comm];exact m,
      (mul_div_cancel₀ _ h).symm⟩
  let v := dt f (r,y)*r*(1+b^2)+j*(2*b*√r)
  have h := algebra (x := z*(F+Y) p) (y := z*Y p) (d := d) hb
    (abs_le.mpr ⟨by linarith [ht.1],ht.2⟩ : |t| ≤ 1) h1 (potential hb hs hr' h2 hj)
  have hw := density_pos hk hp.1
  have w := mul_le_mul_of_nonneg_left h (mul_pos hw hp.1.1).le
  have re : source k f t d A F (F + Y + Y) p =
      density k r * r * (d * f (r,y) * (1+b^2) * (z*(F+Y) p+z*Y p) +
        t*v*((z*(F+Y) p)^2-(z*Y p)^2)) := by
    change density k r * z * √r *
      ((d*f (r,y)+t*dt f (r,y)*(r*z*F p))*(1+b^2) + t*f (r,y)*(2*b*(√r*F p))) *
        (√r*(F+Y+Y) p) = _
    rw [show ∀ X H : ℝ, density k r * z * √r * X * (√r*H) =
      density k r * z * r * X * H from fun X H => by
        linear_combination (density k r*z*X*H)*Real.sq_sqrt hr.1]
    simp only [hj', v,Pi.add_apply]
    ring
  rw [re]
  refine w.trans ?_
  dsimp only [z]
  linarith only [mul_le_mul_of_nonneg_left hp.1.2.le
    (show 0 ≤ density k p.1 * (4/10^35*d^2) by positivity)]

theorem source_int (hk : 3 ≤ k) (ha : Reference k a f) (ht : t ∈ Ioc (0:ℝ) 1)
    (hA : Amplitude A) (hm : Margins (1/100) A) (hF : Continuous F) (hY : Continuous Y)
    (hw : (∫ p in strip, density k p.1) ≤ 1) (d : ℝ) :
    (∫ p in strip, source k f t d A F (F + Y + Y) p) ≤
      (N k (F+Y)+N k Y) / 4000 + 4/10^35*d^2 := by
  have hi := norm_integrable hk (hF.add hY)
  have hj := norm_integrable hk hY
  have hm' := on_strip (density_strip hk)
  have hh := source_integrable (d := d) (t := t) hk hA.1 ha.smooth hF ((hF.add hY).add hY)
  have h := setIntegral_mono_on hh (((hi.add hj).div_const 4000).add
    (hm'.mul_const (4/10^35*d^2))) strip_measurable (fun _ hp => source_bound hk ha ht hm d F Y hp)
  refine h.trans ?_
  rw [integral_add' ((hi.add hj).div_const _) (hm'.mul_const _), integral_div,
    integral_add' hi hj,integral_mul_const]
  exact add_le_add le_rfl (mul_le_of_le_one_left (by positivity) hw)

end Submission.Lib.CliffordScaleEnergy
