import Submission.Obl.Clifford__gaussianFirstBarrier.Reject
import Submission.Lib.CliffordMiddleWindow
import Submission.Lib.CliffordTipGradient
import Submission.Lib.CliffordStripSigned

/-! ## Reference amplitude and gradient throughout the central comparison -/
open Set
open scoped ContDiff
open Submission.Lib.CliffordAngular.Angular (Function2)
open Submission.Lib.CliffordStripTrials (domain Margins)
open Submission.Lib.CliffordStripDrive (Amplitude Bound allowance)
open Submission.Lib.CliffordThinTrial (Sharp)
open Submission.Lib.CliffordTriangle.Triangle (shape)
open Submission.Lib.CliffordWindow (Window)
open Submission.Lib.CliffordWindowBounds (coord coord_mem center_eq range_P envelope)
open Submission.Lib.CliffordTipGradient (root_bound gradient)
open Submission.Lib.CliffordMiddleWindow (first)
open Submission.Lib.CliffordStripSigned (domain_convex)
set_option autoImplicit false
noncomputable section
namespace Submission.Obl.Clifford__gaussianFirstBarrier.Cartesian.Base
open Drive
variable {a A f : Function2} {r q t : ℝ}

theorem trial_room (h : Prepared a f A t) : Margins (1/100) a ∧ Bound a (10^9) :=
  h.seed.room a h.seed.amplitude fun j _ p _ => by
    simp only [sub_self,norm_zero,allowance]; positivity

theorem near (h : Prepared a f A t) (hp : (r,q) ∈ domain) (hr : r ≤ 0.3) :
    ‖fderiv ℝ a (r,q)‖ ≤ 625 := by
  have g := Submission.Lib.CliffordTipGradient.gradient h.1.amplitude (trial_room h).1.window (trial_room h).2 hp hr
  have hu : 0 ≤ r := (abs_nonneg _).trans hp.1
  rw [norm_iteratedFDeriv_one] at g
  exact g.trans (div_le_self (by norm_num) (by dsimp; linarith))

theorem coarse (hw : Window a) (hp : (r,q) ∈ domain) (hr : 0 < r) :
    √r * |a (r,q)| ≤ 2.83*√r*(5/2)+1/100000 ∧ r*(a (r,q))^2 ≤ 2.25 := by
  let z := q/r
  have hz : |z| ≤ 1 := by
    rw [show z = q/r from rfl,abs_div,abs_of_pos hr,div_le_iff₀ hr,one_mul]
    exact hp.1
  have hu : r ≤ 1 := hp.2
  have hc := (hw r z hr hu hz).1
  rw [center_eq] at hc
  have he : shape a (r,z) = √r * a (r,q) := by
    change √r * a (r,r*(q/r)) = _
    rw [mul_div_cancel₀ _ hr.ne']
  rw [he] at hc
  have hh := coord_mem (show r ∈ Icc (0:ℝ) 1 from ⟨hr.le,hu⟩)
  have hl := abs_sub_abs_le_abs_sub (√r*a (r,q)) (√(coord r)*Submission.Lib.CliffordWindowBounds.P (coord r) z)
  have hh' := hl.trans hc
  have hm := envelope hh hz
  have hh'' : |√r*a (r,q)| ≤ 1.5 := by linarith only [hh',hm,abs_nonneg z]
  constructor
  · rw [abs_mul,abs_of_nonneg (Real.sqrt_nonneg r),abs_mul,abs_of_nonneg (Real.sqrt_nonneg _)] at hh'
    have hP := range_P hh hz
    have hP' := abs_le.mpr (And.intro (by linarith only [hP.1]) hP.2)
    have h₁ := mul_le_mul (root_bound hr) hP' (abs_nonneg _) (by positivity)
    linarith only [hh',h₁]
  · have hf := pow_le_pow_left₀ (abs_nonneg _) hh'' 2
    rw [sq_abs,mul_pow,Real.sq_sqrt hr.le] at hf
    exact hf.trans (by norm_num)

theorem away (hw : Window a) (hp : (r,q) ∈ domain) (hr : 0.0001 ≤ r) :
    |a (r,q)| ≤ 7.5 := by
  have hh := (coarse hw hp (by linarith)).1
  have hl : 0.01 ≤ √r := (Real.le_sqrt (by norm_num) (by linarith)).mpr (by linarith)
  exact le_of_mul_le_mul_left (by linarith only [hh,hl] : √r * |a (r,q)| ≤ √r * 7.5)
    (by linarith : 0 < √r)

theorem value (h : Prepared a f A t) (hp : (r,q) ∈ domain) : |a (r,q)| ≤ 8 := by
  have hw := (trial_room h).1.window
  rcases le_total 0.0001 r with hr|hr
  · exact (away hw hp hr).trans (by norm_num)
  have hq : |q| ≤ r := hp.1
  have hr₀ := (abs_nonneg _).trans hq
  have hq' : ((0.0001:ℝ),q) ∈ domain := ⟨hq.trans hr,by norm_num⟩
  let s := domain ∩ {x : ℝ × ℝ | x.1 ≤ 0.3}
  have hc : Convex ℝ s :=
    domain_convex.inter (convex_halfSpace_le (LinearMap.fst ℝ ℝ ℝ).isLinear (0.3:ℝ))
  have hd := hc.norm_image_sub_le_of_norm_fderiv_le
    (fun p _ => h.1.amplitude.1.differentiable (by simp) p)
    (fun p (hp : p ∈ s) => near h (r := p.1) (q := p.2) hp.1 hp.2)
    (show ((0.0001:ℝ),q) ∈ s from ⟨hq',by change (0.0001:ℝ) ≤ 0.3; norm_num⟩)
    (show (r,q) ∈ s from ⟨hp,by change r ≤ 0.3; linarith⟩)
  have hn : ‖((r,q) : ℝ × ℝ)-(0.0001,q)‖ ≤ 0.0001 := by
    simp only [Prod.norm_def,Prod.fst_sub,Prod.snd_sub,Real.norm_eq_abs,max_le_iff,abs_le]
    constructor <;> constructor <;> linarith
  rw [Real.norm_eq_abs] at hd
  linarith only [abs_sub_abs_le_abs_sub (a (r,q)) (a (0.0001,q)),hd,hn,away hw hq' le_rfl]

theorem middle (h : Prepared a f A t) (hp : (r,q) ∈ domain)
    (hr : 0.018 ≤ r) (hu : r ≤ 0.95) : |a (r,q)| ≤ 6 ∧ ‖fderiv ℝ a (r,q)‖ ≤ 1.66/r := by
  have hh := first h.1.amplitude (trial_room h).1.window (p := (r,q))
    (by dsimp; linarith) (by dsimp; linarith) hp.1
  rwa [norm_iteratedFDeriv_one] at hh

theorem slope (h : Prepared a f A t) (hp : (r,q) ∈ domain)
    (hr : r ≤ 0.95) : ‖fderiv ℝ a (r,q)‖ ≤ 625 := by
  rcases le_total r 0.3 with h₁|h₁
  · exact near h hp h₁
  · exact (middle h hp (by linarith) hr).2.trans ((div_le_iff₀ (by linarith : 0 < r)).mpr
      (by linarith))

end Submission.Obl.Clifford__gaussianFirstBarrier.Cartesian.Base
