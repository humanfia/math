import Submission.Obl.Clifford__gaussianFirstBarrier.Exterior
import Submission.Lib.CliffordSquare.Extrema

/-! ## Bound the pure radial third derivative by the amplitude bound -/
open Set Filter Real
open scoped ContDiff Topology
open Submission.Lib.CliffordAngular.Angular (Function2 Jet jet dr dt)
open Submission.Lib.CliffordTriangle.Triangle (shape)
open Submission.Lib.CliffordStripCommute (shape_near dr_at dt_at swap swap_rr swap_tt)
open Submission.Lib.CliffordStripDrive (Amplitude)
open Submission.Lib.CliffordStripTrials (domain)
open Submission.Lib.CliffordThinTrial (Sharp)
open Submission.Lib.CliffordSquare (along_r)
open Submission.Lib.CliffordStripVariation (strip_mem)
set_option autoImplicit false
noncomputable section
namespace Submission.Obl.Clifford__gaussianFirstBarrier.Spoke

def D (z : ℝ) (f : Function2) : Function2 := fun x => fderiv ℝ f x (1,z)
variable {a : Function2} {r z : ℝ} {p : ℝ × ℝ}

theorem regular (ha : ContDiff ℝ ∞ a) (z : ℝ) : ContDiff ℝ ∞ (D z a) :=
  (ha.fderiv_right (by simp)).clm_apply contDiff_const

theorem on_ray (ha : ContDiff ℝ ∞ a) (r z : ℝ) :
    HasDerivAt (fun t => a (t,t*z)) (D z a (r,r*z)) r :=
  (ha.differentiable (by simp) (r,r*z)).hasFDerivAt.comp_hasDerivAt (f := fun t => (t,t*z)) r
    ((hasDerivAt_id' r).prodMk (hasDerivAt_id' r |>.mul_const z |>.congr_deriv (one_mul z)))

theorem ray_bound (ha : ContDiff ℝ ∞ a) (hz : |z| ≤ 1) (n : ℕ) (p : ℝ × ℝ) :
    ‖iteratedFDeriv ℝ n (D z a) p‖ ≤ ‖iteratedFDeriv ℝ (n+1) a p‖ := by
  have hd : ContDiff ℝ ∞ (fderiv ℝ a) := ha.fderiv_right (by simp)
  have hn : ‖((1,z) : ℝ × ℝ)‖ = 1 := by simp [Prod.norm_def,Real.norm_eq_abs,max_eq_left hz]
  have he := norm_iteratedFDeriv_clm_apply_const (c := ((1,z) : ℝ × ℝ))
    (n := n) (N := ∞) (hd.contDiffAt (x := p)) (by simp)
  rw [norm_iteratedFDeriv_fderiv,hn] at he
  simpa using! he

def v (r : ℝ) := 1/(2*√r)
def w (r : ℝ) := -1/(4*(√r)^3)
def u (r : ℝ) := 3/(8*(√r)^5)

theorem roots (hr : 0 < r) :
    HasDerivAt Real.sqrt (v r) r ∧ HasDerivAt v (w r) r ∧ HasDerivAt w (u r) r := by
  have h := (hasDerivAt_id' r).sqrt hr.ne'
  have hs := sqrt_pos.mpr hr
  refine ⟨h,?_,?_⟩
  · apply ((hasDerivAt_const r (1:ℝ)).fun_div (h.const_mul 2) (by positivity)).congr_deriv
    simp only [w]
    field_simp
    ring
  · apply ((hasDerivAt_const r (-1:ℝ)).fun_div ((h.fun_pow 3).const_mul 4)
      (by positivity)).congr_deriv
    simp only [u,Nat.cast_ofNat]
    field_simp
    ring

theorem shape_one (ha : Amplitude a) (hr : 0 < r) (z : ℝ) :
    dr (shape a) (r,z) = v r * a (r,r*z) + √r * D z a (r,r*z) :=
  (along_r (shape_near ha.1 hr z).self_of_nhds).unique
    ((roots hr).1.fun_mul (on_ray ha.1 r z))

theorem shape_two (ha : Amplitude a) (hr : 0 < r) (z : ℝ) :
    dr (dr (shape a)) (r,z) =
      w r*a (r,r*z) + v r*D z a (r,r*z) + (v r*D z a (r,r*z)+√r*D z (D z a) (r,r*z)) := by
  have hh := on_ray ha.1 r z
  have hi := on_ray (regular ha.1 z) r z
  obtain ⟨hv,hw,_⟩ := roots hr
  apply (along_r (dr_at (shape_near ha.1 hr z).self_of_nhds)).unique
  apply ((hw.fun_mul hh).fun_add (hv.fun_mul hi)).congr_of_eventuallyEq
  filter_upwards [Ioi_mem_nhds hr] with s hs using shape_one ha hs _

theorem shape_three (ha : Amplitude a) (hr : 0 < r) (z : ℝ) :
    dr (dr (dr (shape a))) (r,z) =
      u r*a (r,r*z) + 3*w r*D z a (r,r*z) + 3*v r*D z (D z a) (r,r*z)
        + √r*D z (D z (D z a)) (r,r*z) := by
  have hh := on_ray ha.1 r z
  have hi := on_ray (regular ha.1 z) r z
  have hj := on_ray (regular (regular ha.1 z) z) r z
  obtain ⟨hv,hw,hu⟩ := roots hr
  apply (along_r (dr_at (dr_at (shape_near ha.1 hr z).self_of_nhds))).unique
  apply ((((hu.fun_mul hh).fun_add (hw.fun_mul hi)).fun_add
    ((hw.fun_mul hi).fun_add (hv.fun_mul hj))).congr_deriv (by ring)).congr_of_eventuallyEq
  filter_upwards [Ioi_mem_nhds hr] with s hs using shape_two ha hs _

theorem third (ha : Sharp a) (hr : r ∈ Ioc (0.93:ℝ) 1) (hz : z ∈ Ioc (0:ℝ) 1) :
    |dr (dr (dr (shape a))) (r,z)| ≤ 10^10 := by
  have hr₀ : 0 < r := by linarith [hr.1]
  have hz' : |z| ≤ 1 := by rw [abs_of_pos hz.1]; exact hz.2
  have hp : (r,r*z) ∈ domain := strip_mem hr₀ hr.2 hz'
  have hs := ha.amplitude.1
  have h (j : ℕ) (hj : j ≤ 3) : ‖iteratedFDeriv ℝ j a (r,r*z)‖ ≤ 10^9 :=
    (ha.size j hj _ hp).trans (by norm_num)
  have h₀ := h 0 (by decide)
  have h₁ := (ray_bound hs hz' 0 _).trans (h 1 (by decide))
  have h₂ := (ray_bound (regular hs z) hz' 0 _).trans
    ((ray_bound hs hz' 1 _).trans (h 2 (by decide)))
  have h₃ := (ray_bound (regular (regular hs z) z) hz' 0 _).trans
    ((ray_bound (regular hs z) hz' 1 _).trans ((ray_bound hs hz' 2 _).trans (h 3 (by decide))))
  simp only [norm_iteratedFDeriv_zero,Real.norm_eq_abs] at h₀ h₁ h₂ h₃
  have hl : 0.9 ≤ √r := Real.le_sqrt_of_sq_le (by linarith [hr.1])
  have hh := Real.sqrt_le_one.mpr hr.2
  have hu : |u r| ≤ 1 := by
    rw [u,abs_of_pos (by positivity)]
    exact (div_le_one (by positivity)).mpr (by linarith [pow_le_pow_left₀ (by norm_num) hl 5])
  have hv : |v r| ≤ 1 := by
    rw [v,abs_of_pos (by positivity)]
    exact (div_le_one (by positivity)).mpr (by linarith)
  have hw : |w r| ≤ 1 := by
    rw [w,neg_div,abs_neg,abs_of_pos (by positivity)]
    exact (div_le_one (by positivity)).mpr (by linarith [pow_le_pow_left₀ (by norm_num) hl 3])
  rw [shape_three ha.amplitude hr₀]
  apply (abs_add_le ..).trans
  apply (add_le_add (abs_add_le ..) le_rfl).trans
  apply (add_le_add (add_le_add (abs_add_le ..) le_rfl) le_rfl).trans
  simp only [abs_mul,abs_of_pos (by norm_num : (0:ℝ)<3),abs_of_nonneg (Real.sqrt_nonneg _)]
  calc
    _ ≤ 1*10^9+3*1*10^9+3*1*10^9+1*(10:ℝ)^9 := by gcongr
    _ ≤ _ := by norm_num


open Submission.Lib.CliffordFixed (U F)
open Submission.Lib.CliffordTrialChart (Model)
open Submission.Lib.CliffordTriangle.Cylinder (composeR)
open Submission.Obl.Clifford__trialComplexBound.RadialChart (radius)

theorem radial_mixed (ha : Model U a) (hr : r ∈ Ioc (0.93:ℝ) 1)
    (hz : z ∈ Ioc (0:ℝ) 1) : |dr (dt (shape a)) (r,z)| ≤ z*300 := by
  obtain ⟨s,hs,rfl⟩ := Rim.covers (by norm_num) hr
  have hm := (Rim.coefficients hs).1
  have hv : √s ∈ Icc (0.964:ℝ) 1 :=
    ⟨Real.le_sqrt_of_sq_le (by linarith [hs.1]),Real.sqrt_le_one.mpr hs.2⟩
  have hx : z^2 ∈ Icc (0:ℝ) 1 := ⟨sq_nonneg _,by nlinarith [hz.1,hz.2]⟩
  have h := Rim.third hs hx
  have hb : |(Rim.translate (√s) z (jet (dt F) (s,z^2))).a| ≤ 6 := by
    have ht := (Rim.transport hv hz (jet (dt F) (s,z^2))).1
    linarith only [ht,h.y,h.a]
  have he := congrArg Jet.a (Rim.slope_height ha hs hz)
  simp only [composeR,Rim.translateSlope,Submission.Lib.CliffordTriangle.Cylinder.prod,
    zero_mul,zero_add] at he
  have hh := Rim.scaled_bound hm (a := (jet (dt (shape a)) (radius s,z)).a)
  rw [he,abs_mul,abs_of_pos (mul_pos (by norm_num) hz.1)] at hh
  change |(jet (dt (shape a)) (radius s,z)).a| ≤ _
  linarith only [hh,hz.1,mul_le_mul_of_nonneg_left hb (mul_pos (by norm_num : (0:ℝ)<2) hz.1).le]

structure Consistent (p q : Jet) : Prop where
  height : q.y = p.a
  second : q.a = p.c
  mixed : p.d = 2*q.b

theorem consistent (h : ContDiffAt ℝ ∞ a p) : Consistent (jet a p) (jet (dr a) p) := by
  refine ⟨rfl,rfl,?_⟩
  change dt (dr a) p + dr (dt a) p = 2*dt (dr a) p
  rw [swap h,two_mul]

structure Regular (z w v : ℝ) (p q : Jet) : Prop where
  height : 0.93 ≤ p.y ∧ p.y ≤ 0.991 + 0.16*(1-z^2)
  a : |p.a| ≤ 0.5
  slope : w ∈ Icc (-0.32:ℝ) (-0.04)
  b : p.b = z*w
  c : |p.c| ≤ 500
  u : |q.b| ≤ 20
  diff : |v| ≤ 300
  mixed : q.b = z*v
  e : |p.e| ≤ 14
  cr : |q.c| ≤ 10^10
  dr : |q.d| ≤ 5000
  er : |q.e| ≤ 300

theorem regular_data (hs : Sharp a) (ha : Model U a) (hr : r ∈ Ioc (0.93:ℝ) 1)
    (hz : z ∈ Ioc (0:ℝ) 1) :
    ∃ w v, Regular z w v (jet (shape a) (r,z)) (jet (dr (shape a)) (r,z)) := by
  have h := Rim.ready ha r hr z hz
  obtain ⟨w,hw,he⟩ := h.v
  have hn := shape_near ha.amplitude.1 (lt_trans (by norm_num) hr.1 : 0 < r) z
  refine ⟨w,dr (dt (shape a)) (r,z)/z,h.height,h.a,hw,he,h.c,?_,?_,?_,h.e,third hs hr hz,?_,?_⟩
  · change |dt (dr (shape a)) (r,z)| ≤ _
    rw [swap hn.self_of_nhds]
    exact h.az
  · rw [abs_div,abs_of_pos hz.1,div_le_iff₀ hz.1,mul_comm (300:ℝ)]
    exact radial_mixed ha hr hz
  · change dt (dr (shape a)) (r,z) = _
    rw [swap hn.self_of_nhds,mul_div_cancel₀ _ hz.1.ne']
  · rw [(consistent (dr_at hn.self_of_nhds)).mixed]
    change |2*dt (dr (dr (shape a))) (r,z)| ≤ _
    rw [swap_rr hn,abs_mul,abs_of_pos (by norm_num : (0:ℝ)<2)]
    exact (mul_le_mul_of_nonneg_left h.cz (by norm_num : (0:ℝ)≤2)).trans (by norm_num)
  · have hx := h.dz
    rw [(Angle.consistent (dt_at hn.self_of_nhds)).mixed,abs_mul,
      abs_of_pos (by norm_num : (0:ℝ)<2)] at hx
    change |dt (dt (dr (shape a))) (r,z)| ≤ _
    change 2*|dr (dt (dt (shape a))) (r,z)| ≤ 600 at hx
    rw [swap_tt hn]
    linarith

end Submission.Obl.Clifford__gaussianFirstBarrier.Spoke
