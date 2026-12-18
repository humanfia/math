-- Adapted from o046, x0120 c95f367, Clifford__stripDescent/Complex/Radius.lean.
import Submission.Lib.CliffordTrialChart
import Submission.Obl.Clifford__trialGrowth.Algebra

/-! ## The two radial coordinates and the speed of log radius -/
open Real Set Filter Submission.Lib.CliffordTrialChart
open Submission.Lib.CliffordEllipse.Ellipse (Plane)
open Submission.Lib.CliffordJetTransport (band)
open scoped ContDiff Topology
open Submission.Obl.Clifford__trialGrowth
set_option autoImplicit false
noncomputable section
namespace Submission.Obl.Clifford__trialComplexBound.RadialChart

def radius (s : ℝ) := s / K s
def speed (s : ℝ) := 2*s*(1-s) * (Chart.q (3/2) s / w s)
def rate (r : ℝ) := 2*r*(1-r)

variable {s : ℝ} {p : Plane}

theorem q_pos (hp : p ∈ band) : 0 < 1 + 3*p.1/2 := by linarith [(range_band hp).1]

theorem k_analytic (hq : 0 < 1 + 3*s/2) : AnalyticAt ℝ K s := by
  unfold K
  fun_prop (disch := positivity)

theorem analytic (hp : p ∈ band) : AnalyticAt ℝ radius p.1 :=
  analyticAt_id.fun_div (k_analytic (q_pos hp)) (K_pos hp).ne'

theorem radius_deriv (hq : 0 < 1 + 3*s/2) (hk : 0 < K s) :
    deriv radius s = 32 * w s / (5 * (1 + 3*s/2)^3 * K s^2) := by
  have h := hasDerivAt_id' s
  have hh := ((h.const_mul 3).div_const 2).const_add 1
  have hd := h.fun_add (((h.const_sub 1).const_mul 32).fun_div
    ((hh.fun_pow 2).const_mul 5) (by dsimp; positivity))
  rw [show deriv radius s = _ from (h.fun_div hd hk.ne').deriv]
  norm_num only [Nat.cast_ofNat,Nat.reduceSub,pow_one]
  unfold K at hk ⊢
  set Q := 1+3*s/2 with hQ
  have hhQ : 0 < Q := hq
  have hkQ : 0 < s + 32*(1-s)/(5*Q^2) := hk
  field_simp
  unfold w
  rw [hQ]
  ring

theorem radius_regular (hp : p ∈ band) : deriv radius p.1 ≠ 0 := by
  rw [radius_deriv (q_pos hp) (K_pos hp)]
  have := w_pos hp
  have := q_pos hp
  have := K_pos hp
  positivity

theorem w_eq (s : ℝ) : w s = Chart.K (3/2) s := by
  unfold w Chart.K Chart.q
  ring

theorem speed_deriv (hw : 0 < w s) :
    deriv speed s = 2*(1-2*s)*(Chart.q (3/2) s / w s) +
      2*s*(1-s)*(Chart.I (3/2) s / w s^2) := by
  have h := hasDerivAt_id' s
  have hh := (h.const_mul (3/2)).const_add 1
  have hd := (((h.const_mul 9).div_const 2).const_add 1).fun_sub ((h.fun_pow 2).const_mul 3)
  rw [show deriv speed s = _ from
    (((h.const_mul 2).fun_mul (h.const_sub 1)).fun_mul (hh.fun_div hd hw.ne')).deriv]
  norm_num only [Nat.cast_ofNat,Nat.reduceSub,pow_one]
  unfold Chart.I
  rw [← w_eq]
  unfold Chart.q w at *
  field_simp
  ring

theorem first (hq : 0 < 1+3*s/2) (hk : 0 < K s) (hw : 0 < w s) :
    deriv radius s * speed s = rate (radius s) := by
  rw [radius_deriv hq hk]
  unfold rate radius speed Chart.q
  field_simp
  unfold K
  field_simp
  ring

theorem second (hp : p ∈ band) :
    speed p.1 ^ 2 * deriv (deriv radius) p.1 +
      (speed p.1 * deriv speed p.1) * deriv radius p.1 =
      (2-4*radius p.1) * rate (radius p.1) := by
  have hw := w_pos hp
  have hq := q_pos hp
  have hk := K_pos hp
  have hr := analytic hp
  have hs : DifferentiableAt ℝ speed p.1 := by
    unfold speed Chart.q w at *
    fun_prop (disch := positivity)
  have hg : HasDerivAt rate (2-4*radius p.1) (radius p.1) := by
    have h := hasDerivAt_id' (radius p.1)
    unfold rate
    convert (h.const_mul 2).fun_mul (h.const_sub 1) using 1
    ring
  have he : (fun x => deriv radius x * speed x) =ᶠ[𝓝 p.1] rate ∘ radius := by
    have h1 : ContinuousAt (fun x : ℝ => 1+3*x/2) p.1 := by fun_prop
    have h2 := (k_analytic hq).continuousAt
    have h3 : ContinuousAt w p.1 := by unfold w; fun_prop
    filter_upwards [h1 (Ioi_mem_nhds hq),h2 (Ioi_mem_nhds hk),h3 (Ioi_mem_nhds hw)]
      with x hx hy hz
    exact first hx hy hz
  have hh := (hr.deriv.differentiableAt.hasDerivAt.fun_mul hs.hasDerivAt).unique
    ((hg.comp p.1 hr.differentiableAt.hasDerivAt).congr_of_eventuallyEq he)
  rw [← first hq hk hw]
  linear_combination speed p.1 * hh

end Submission.Obl.Clifford__trialComplexBound.RadialChart
