-- Copied from qinz1yang/differential-geometry@fd2f07fb (Apache-2.0; see NOTICE and
-- LICENSES/differential-geometry/): DifferentialGeometry/Analysis/Calculus/SmoothExtension/JetGluing/FlatJoin.lean, DifferentialGeometry/Geometry/Flow/RicciFlow/Surgery/StandardCap/TerminalProfile.lean, DifferentialGeometry/Geometry/Flow/RicciFlow/Surgery/StandardCap/ConformalFactor.lean.
-- Changed: module names DifferentialGeometry.* -> Submission.DG.* in imports and `from`; `set_option maxSynthPendingDepth 3` (the library's lakefile option) added; files concatenated in import order, each in its own `section`.
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Submission.DG.Geometry.Flow.RicciFlow.Surgery.StandardCap.Profile
import Submission.DG.Geometry.Flow.RicciFlow.Surgery.StandardCap.ConformalCoordinate

set_option maxSynthPendingDepth 3

-- ====== begin DifferentialGeometry/Analysis/Calculus/SmoothExtension/JetGluing/FlatJoin.lean ======
section


set_option autoImplicit false

open Set
open scoped ContDiff Topology

namespace DifferentialGeometry.Analysis

theorem iteratedDeriv_eq_zero_of_eqOn_Ici
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {f : ℝ → F} {a : ℝ} (hf : ContDiff ℝ ∞ f)
    (hzero : EqOn f (fun _ => 0) (Ici a)) (n : ℕ) :
    iteratedDeriv n f a = 0 := by
  have heq : EqOn f (fun _ => 0) (Ioi a) := fun _ hx => hzero (Ioi_subset_Ici_self hx)
  have hd : EqOn (iteratedDeriv n f) (fun _ => 0) (Ioi a) := by
    intro x hx
    simpa only [iteratedDeriv_fun_const_zero] using
      heq.iteratedDeriv_of_isOpen isOpen_Ioi n hx
  have hc := hd.closure (hf.continuous_iteratedDeriv n
    (by exact_mod_cast (le_top : (n : ℕ∞) ≤ ⊤))) continuous_const
  exact hc (by simp only [closure_Ioi, mem_Ici, le_refl])

theorem abs_log_cos_le_sq {β : ℝ} (hcos : 1 / 2 ≤ Real.cos β) :
    |Real.log (Real.cos β)| ≤ β ^ 2 := by
  have hc : 0 < Real.cos β := lt_of_lt_of_le (by norm_num) hcos
  rw [abs_of_nonpos (Real.log_nonpos hc.le (Real.cos_le_one β))]
  calc
    -Real.log (Real.cos β) ≤ (1 - Real.cos β) / Real.cos β := by
      have hl := Real.one_sub_inv_le_log_of_pos hc
      rw [sub_div, div_self hc.ne', one_div]
      linarith
    _ ≤ β ^ 2 := by
      apply (div_le_iff₀ hc).mpr
      have hmul := mul_nonneg (sq_nonneg β) (sub_nonneg.mpr hcos)
      nlinarith [Real.one_sub_sq_div_two_le_cos (x := β)]

theorem relative_log_cos_bounds {β speed accel s : ℝ}
    (hβ : β ∈ Icc 0 (Real.pi / 2)) (hspeed : 0 < speed) (haccel : 0 ≤ accel)
    (hcos : 1 / 2 ≤ Real.cos β) (hwidth : β ≤ s * speed) :
    let D := Real.cos β * (accel * Real.sin β + speed ^ 2 * Real.cos β)
    0 < D ∧ |Real.log (Real.cos β)| ≤ 4 * s ^ 2 * D ∧
      speed * Real.sin β ≤ 4 * s * D := by
  let D := Real.cos β * (accel * Real.sin β + speed ^ 2 * Real.cos β)
  have hsin : 0 ≤ Real.sin β := Real.sin_nonneg_of_mem_Icc
    ⟨hβ.1, hβ.2.trans (half_le_self Real.pi_pos.le)⟩
  have hc : 0 < Real.cos β := lt_of_lt_of_le (by norm_num) hcos
  have hs : 0 ≤ s := by nlinarith [hβ.1]
  have hquarter : speed ^ 2 / 4 ≤ D := by
    have hterm := mul_nonneg hc.le (mul_nonneg haccel hsin)
    have hsq : 1 / 4 ≤ (Real.cos β) ^ 2 := by nlinarith
    have hmul := mul_nonneg (sq_nonneg speed) (sub_nonneg.mpr hsq)
    dsimp only [D]
    nlinarith
  refine ⟨(div_pos (sq_pos_of_pos hspeed) (by norm_num)).trans_le hquarter, ?_, ?_⟩
  · have hβsq : β ^ 2 ≤ (s * speed) ^ 2 :=
      pow_le_pow_left₀ hβ.1 hwidth 2
    have hmul := mul_le_mul_of_nonneg_left hquarter (sq_nonneg s)
    exact (abs_log_cos_le_sq hcos).trans (by nlinarith)
  · have hfirst := mul_le_mul_of_nonneg_left (Real.sin_le hβ.1) hspeed.le
    have hsecond := mul_le_mul_of_nonneg_left hwidth hspeed.le
    have hthird := mul_le_mul_of_nonneg_left hquarter hs
    nlinarith

end DifferentialGeometry.Analysis
end
-- ====== end DifferentialGeometry/Analysis/Calculus/SmoothExtension/JetGluing/FlatJoin.lean ======

-- ====== begin DifferentialGeometry/Geometry/Flow/RicciFlow/Surgery/StandardCap/TerminalProfile.lean ======
section


set_option autoImplicit false

noncomputable section

open Set Filter
open scoped ContDiff Topology

namespace DifferentialGeometry.PDE.RicciFlow.StandardCap

def terminalAngleDeficit (s : ℝ) : ℝ := Real.pi / 2 - angle (transitionEnd - s)

theorem contDiff_terminalAngleDeficit : ContDiff ℝ ∞ terminalAngleDeficit :=
  contDiff_const.sub (contDiff_angle.comp (contDiff_const.sub contDiff_id))

@[simp] theorem terminalAngleDeficit_zero : terminalAngleDeficit 0 = 0 := by
  simp [terminalAngleDeficit, angle_transitionEnd]

theorem terminalAngleDeficit_eq_zero_of_nonpos {s : ℝ} (hs : s ≤ 0) :
    terminalAngleDeficit s = 0 := by
  rw [terminalAngleDeficit, angle_eq_pi_div_two (by linarith), sub_self]

theorem hasDerivAt_terminalAngleDeficit (s : ℝ) :
    HasDerivAt terminalAngleDeficit (deriv angle (transitionEnd - s)) s := by
  have h := (((contDiff_angle.differentiable (by simp)) (transitionEnd - s)).hasDerivAt.comp s
    ((hasDerivAt_id s).const_sub transitionEnd)).const_sub (Real.pi / 2)
  convert! h using 1
  simp

theorem deriv_terminalAngleDeficit (s : ℝ) :
    deriv terminalAngleDeficit s = deriv angle (transitionEnd - s) :=
  (hasDerivAt_terminalAngleDeficit s).deriv

theorem deriv_deriv_terminalAngleDeficit (s : ℝ) :
    deriv (deriv terminalAngleDeficit) s = -deriv (deriv angle) (transitionEnd - s) := by
  have heq : deriv terminalAngleDeficit = fun t => deriv angle (transitionEnd - t) :=
    funext deriv_terminalAngleDeficit
  rw [heq]
  have hd := (contDiff_infty_iff_deriv.mp contDiff_angle).2
  convert! (((hd.differentiable (by simp)) (transitionEnd - s)).hasDerivAt.comp s
    ((hasDerivAt_id s).const_sub transitionEnd)).deriv using 1
  simp

theorem deriv_terminalAngleDeficit_pos {s : ℝ} (hs : 0 < s) :
    0 < deriv terminalAngleDeficit s := by
  rw [deriv_terminalAngleDeficit, deriv_angle]
  simp only [sub_sub_cancel]
  exact mul_pos (by positivity) (Real.smoothTransition.pos_of_pos hs)

@[simp] theorem deriv_terminalAngleDeficit_zero : deriv terminalAngleDeficit 0 = 0 := by
  rw [deriv_terminalAngleDeficit, deriv_angle]
  simp

theorem deriv_deriv_terminalAngleDeficit_nonneg (s : ℝ) :
    0 ≤ deriv (deriv terminalAngleDeficit) s := by
  rw [deriv_deriv_terminalAngleDeficit]
  exact neg_nonneg.mpr (deriv_deriv_angle_nonpos _)

theorem terminalAngleDeficit_nonneg (s : ℝ) : 0 ≤ terminalAngleDeficit s :=
  sub_nonneg.mpr (angle_le_pi_div_two _)

theorem terminalAngleDeficit_pos {s : ℝ} (hs : 0 < s) :
    0 < terminalAngleDeficit s := by
  have hmono : StrictMonoOn terminalAngleDeficit (Ici 0) :=
    strictMonoOn_of_deriv_pos (convex_Ici 0) contDiff_terminalAngleDeficit.continuous.continuousOn
      (fun t ht => deriv_terminalAngleDeficit_pos (by simpa only [interior_Ici, mem_Ioi] using ht))
  simpa only [terminalAngleDeficit_zero] using
    hmono (by simp only [mem_Ici, le_refl]) (show s ∈ Ici 0 from hs.le) hs

theorem terminalAngleDeficit_lt_pi_div_two {s : ℝ} (hs : s < transitionEnd) :
    terminalAngleDeficit s < Real.pi / 2 :=
  sub_lt_self _ (angle_pos (sub_pos.mpr hs))

private theorem integral_terminal_speed (s : ℝ) :
    (∫ t in (0 : ℝ)..s, deriv terminalAngleDeficit t) = terminalAngleDeficit s := by
  have hd := (contDiff_infty_iff_deriv.mp contDiff_terminalAngleDeficit).2
  have h := intervalIntegral.integral_deriv_eq_sub
    (fun t _ => (contDiff_terminalAngleDeficit.differentiable (by simp)) t)
    (hd.continuous.intervalIntegrable 0 s)
  simpa only [terminalAngleDeficit_zero, sub_zero] using h

theorem terminalAngleDeficit_le_mul_deriv {s : ℝ} (hs : 0 ≤ s) :
    terminalAngleDeficit s ≤ s * deriv terminalAngleDeficit s := by
  have hmono : Monotone (deriv terminalAngleDeficit) := by
    intro x y hxy
    simp only [deriv_terminalAngleDeficit]
    exact antitone_deriv_angle (by linarith)
  have hd := (contDiff_infty_iff_deriv.mp contDiff_terminalAngleDeficit).2
  have h := intervalIntegral.integral_mono_on hs
    (hd.continuous.intervalIntegrable (μ := MeasureTheory.volume) 0 s)
    (intervalIntegrable_const (c := deriv terminalAngleDeficit s))
    (fun t ht => hmono ht.2)
  simpa only [integral_terminal_speed, intervalIntegral.integral_const,
    sub_zero, smul_eq_mul] using h

theorem tendsto_terminalAngleDeficit_zero :
    Tendsto terminalAngleDeficit (𝓝 0) (𝓝 0) := by
  simpa only [terminalAngleDeficit_zero] using contDiff_terminalAngleDeficit.continuous.tendsto 0

def terminalGermCoefficient (s : ℝ) : ℝ :=
  1 / (Real.sqrt 2 * (Real.exp (-(1 - s)⁻¹) + expNegInvGlue s))

theorem terminalGermCoefficient_pos (s : ℝ) : 0 < terminalGermCoefficient s :=
  one_div_pos.mpr (mul_pos (by positivity)
    (add_pos_of_pos_of_nonneg (Real.exp_pos _) (expNegInvGlue.nonneg s)))

theorem contDiffOn_terminalGermCoefficient :
    ContDiffOn ℝ ∞ terminalGermCoefficient (Iio 1) := by
  intro s hs
  have hne : 1 - s ≠ 0 := sub_ne_zero.mpr (ne_of_gt hs)
  have he : ContDiffAt ℝ ∞ (fun t : ℝ => Real.exp (-(1 - t)⁻¹)) s :=
    (((contDiffAt_const.sub contDiffAt_id).inv hne).neg).exp
  have hden : Real.sqrt 2 * (Real.exp (-(1 - s)⁻¹) + expNegInvGlue s) ≠ 0 :=
    ne_of_gt (mul_pos (by positivity)
      (add_pos_of_pos_of_nonneg (Real.exp_pos _) (expNegInvGlue.nonneg s)))
  exact (contDiffAt_const.div (contDiffAt_const.mul
    (he.add expNegInvGlue.contDiff.contDiffAt)) hden).contDiffWithinAt

@[simp] theorem terminalGermCoefficient_zero :
    terminalGermCoefficient 0 = Real.exp 1 / Real.sqrt 2 := by
  simp [terminalGermCoefficient, Real.exp_neg, div_eq_mul_inv, mul_comm]

theorem deriv_terminalAngleDeficit_eq_germ {s : ℝ} (hs : s < 1) :
    deriv terminalAngleDeficit s = terminalGermCoefficient s * expNegInvGlue s := by
  have he : expNegInvGlue (1 - s) = Real.exp (-(1 - s)⁻¹) := by
    rw [expNegInvGlue, ite_eq_right (not_le.mpr (sub_pos.mpr hs))]
  rw [deriv_terminalAngleDeficit, deriv_angle]
  simp only [sub_sub_cancel, Real.smoothTransition, he, terminalGermCoefficient]
  simp only [mul_inv_rev, div_eq_mul_inv]
  ring

theorem deriv_terminalAngleDeficit_eq_exp {s : ℝ} (hs : 0 < s) (hsmall : s < 1) :
    deriv terminalAngleDeficit s = terminalGermCoefficient s * Real.exp (-1 / s) := by
  rw [deriv_terminalAngleDeficit_eq_germ hsmall, expNegInvGlue, ite_eq_right hs.not_ge]
  simp only [neg_div, one_div]

theorem terminalAngleDeficit_eq_integral_germ {s : ℝ} (hs : s < 1) :
    terminalAngleDeficit s =
      ∫ t in (0 : ℝ)..s, terminalGermCoefficient t * expNegInvGlue t := by
  rw [← integral_terminal_speed s]
  apply intervalIntegral.integral_congr
  intro t ht
  exact deriv_terminalAngleDeficit_eq_germ (ht.2.trans_lt (max_lt zero_lt_one hs))

end DifferentialGeometry.PDE.RicciFlow.StandardCap
end
end
-- ====== end DifferentialGeometry/Geometry/Flow/RicciFlow/Surgery/StandardCap/TerminalProfile.lean ======

-- ====== begin DifferentialGeometry/Geometry/Flow/RicciFlow/Surgery/StandardCap/ConformalFactor.lean ======
section


set_option autoImplicit false
noncomputable section
open Set
open scoped ContDiff Topology
namespace DifferentialGeometry.PDE.RicciFlow.StandardCap

def conformalFactor (z : ℝ) : ℝ :=
  Real.log (warpingFunction (conformalRadius z) / Real.sqrt 2)

private theorem conformalRatio_pos (z : ℝ) :
    0 < warpingFunction (conformalRadius z) / Real.sqrt 2 :=
  div_pos (warpingFunction_pos (conformalRadius_pos z)) (Real.sqrt_pos.mpr (by norm_num))

theorem contDiff_conformalFactor : ContDiff ℝ ∞ conformalFactor :=
  ((contDiff_warpingFunction.comp contDiff_conformalRadius).div_const (Real.sqrt 2)).log
    (fun z => (conformalRatio_pos z).ne')

theorem exp_two_conformalFactor (z : ℝ) :
    Real.exp (2 * conformalFactor z) =
      (warpingFunction (conformalRadius z) / Real.sqrt 2) ^ 2 := by
  rw [conformalFactor, two_mul, Real.exp_add, Real.exp_log (conformalRatio_pos z)]
  ring

theorem conformalFactor_eq_zero_of_nonneg {z : ℝ} (hz : 0 ≤ z) : conformalFactor z = 0 := by
  rw [conformalFactor, conformalRadius_cylindrical hz,
    warpingFunction_eq_sqrt_two (by linarith)]
  simp only [div_self (Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 2)).ne', Real.log_one]

@[simp] theorem conformalFactor_zero : conformalFactor 0 = 0 :=
  conformalFactor_eq_zero_of_nonneg le_rfl

theorem iteratedDeriv_conformalFactor_zero (n : ℕ) : iteratedDeriv n conformalFactor 0 = 0 :=
  DifferentialGeometry.Analysis.iteratedDeriv_eq_zero_of_eqOn_Ici contDiff_conformalFactor
    (fun _ hz => conformalFactor_eq_zero_of_nonneg hz) n

theorem hasDerivAt_conformalFactor (z : ℝ) :
    HasDerivAt conformalFactor (deriv warpingFunction (conformalRadius z) / Real.sqrt 2) z := by
  have ha := ((contDiff_warpingFunction.differentiable (by simp)) (conformalRadius z)).hasDerivAt
  have h := ((ha.comp z (hasDerivAt_conformalRadius z)).div_const (Real.sqrt 2)).log
    (conformalRatio_pos z).ne'
  simp only [Function.comp_apply] at h
  convert! h using 1
  have hs : Real.sqrt 2 ≠ 0 := (Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 2)).ne'
  have ha0 := (warpingFunction_pos (conformalRadius_pos z)).ne'
  field_simp

theorem deriv_conformalFactor (z : ℝ) :
    deriv conformalFactor z = deriv warpingFunction (conformalRadius z) / Real.sqrt 2 :=
  (hasDerivAt_conformalFactor z).deriv

theorem deriv_deriv_conformalFactor (z : ℝ) :
    deriv (deriv conformalFactor) z =
      warpingFunction (conformalRadius z) * deriv (deriv warpingFunction) (conformalRadius z) / 2 := by
  have heq : deriv conformalFactor =
      fun z => deriv warpingFunction (conformalRadius z) / Real.sqrt 2 := funext deriv_conformalFactor
  rw [heq]
  have hd := (contDiff_infty_iff_deriv.mp contDiff_warpingFunction).2
  have h := ((((hd.differentiable (by simp)) (conformalRadius z)).hasDerivAt.comp z
    (hasDerivAt_conformalRadius z)).div_const (Real.sqrt 2)).deriv
  simp only [Function.comp_apply] at h
  rw [h]
  have hs : Real.sqrt 2 ≠ 0 := (Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 2)).ne'
  have hs2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  field_simp
  rw [hs2]

theorem conformalFactor_eq_terminalAngleDeficit (z : ℝ) :
    conformalFactor z = Real.log (Real.cos (terminalAngleDeficit (transitionEnd - conformalRadius z))) := by
  rw [conformalFactor, terminalAngleDeficit, sub_sub_cancel, Real.cos_pi_div_two_sub,
    warpingFunction]
  have hs : Real.sqrt 2 ≠ 0 := (Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 2)).ne'
  congr 1
  field_simp

theorem deriv_conformalFactor_eq_terminalAngleDeficit (z : ℝ) :
    deriv conformalFactor z =
      deriv terminalAngleDeficit (transitionEnd - conformalRadius z) *
        Real.sin (terminalAngleDeficit (transitionEnd - conformalRadius z)) := by
  rw [deriv_conformalFactor, deriv_terminalAngleDeficit, terminalAngleDeficit,
    sub_sub_cancel, Real.sin_pi_div_two_sub, deriv_warpingFunction]
  have hs : Real.sqrt 2 ≠ 0 := (Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 2)).ne'
  field_simp

theorem neg_deriv_deriv_conformalFactor_eq_terminalAngleDeficit (z : ℝ) :
    -deriv (deriv conformalFactor) z =
      Real.cos (terminalAngleDeficit (transitionEnd - conformalRadius z)) *
        (deriv (deriv terminalAngleDeficit) (transitionEnd - conformalRadius z) *
            Real.sin (terminalAngleDeficit (transitionEnd - conformalRadius z)) +
          deriv terminalAngleDeficit (transitionEnd - conformalRadius z) ^ 2 *
            Real.cos (terminalAngleDeficit (transitionEnd - conformalRadius z))) := by
  rw [deriv_deriv_conformalFactor, deriv_deriv_terminalAngleDeficit,
    deriv_terminalAngleDeficit, terminalAngleDeficit, sub_sub_cancel,
    Real.cos_pi_div_two_sub, Real.sin_pi_div_two_sub, warpingFunction,
    deriv_deriv_warpingFunction]
  have hs : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have halg (t a b c d : ℝ) (ht : t ^ 2 = 2) :
      -(t * a * (t * (b * c - a * d ^ 2)) / 2) = a * (-c * b + d ^ 2 * a) := by
    calc
      _ = -(t ^ 2) * (a * (b * c - a * d ^ 2)) / 2 := by ring
      _ = _ := by rw [ht]; ring
  exact halg _ _ _ _ _ hs

end DifferentialGeometry.PDE.RicciFlow.StandardCap
end
end
-- ====== end DifferentialGeometry/Geometry/Flow/RicciFlow/Surgery/StandardCap/ConformalFactor.lean ======
