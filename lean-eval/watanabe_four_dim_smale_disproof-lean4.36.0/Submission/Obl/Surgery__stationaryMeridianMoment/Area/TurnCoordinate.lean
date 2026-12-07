-- Adapted from o050/x0157, eeb84c5, Submission/Lib/StationaryMeridianArea/TurnCoordinate.lean.
-- Adapted from: here:o050
import Submission.Lib.SurgeryVertex
import Submission.Obl.Surgery__stationaryMeridianMoment.Area.TurnGrid
import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv

/-! # The differential of a normalized turn lift

Continuous real lifts of the complex argument are smooth in each
nonvanishing smooth chart. Their differentials are exactly the circle
covectors in the frozen surgery moment. -/

namespace Submission.Obl.Surgery__stationaryMeridianMoment.Area.TurnCoordinate

open TunnelTurns TurnGrid Set Filter Topology
open Submission.Lib.SurgeryVertex
open scoped ContDiff
noncomputable section

def angle (z : ℂ) : C₁ := ((z.arg / (2*Real.pi) : ℝ) : C₁)

theorem angle_eq (z : TunnelAxes.NZ) : angle z.val = turns z := (turns_apply z).symm

private def localTurn (c z : ℂ) : ℝ := ((Complex.log (z/c)).im + c.arg)/(2*Real.pi)

private theorem localTurn_smooth {c : ℂ} (hc : c ≠ 0) : ContDiffAt ℝ ∞ (localTurn c) c := by
  have h : c / c ∈ Complex.slitPlane := by simp [hc,Complex.one_mem_slitPlane]
  have hl := ((Complex.contDiffAt_log (n := ∞) h).restrict_scalars ℝ).comp (f := fun z : ℂ ↦ z/c) c (contDiffAt_id.div_const c)
  exact ((Complex.imCLM.contDiff.contDiffAt.comp c hl).add contDiffAt_const).div_const _

private theorem project_local {c z : ℂ} (hc : c ≠ 0) (hz : z ≠ 0) :
    (localTurn c z : C₁) = angle z := by
  have h : (((Complex.log (z/c)).im + c.arg : ℝ) : Real.Angle) = (z.arg : Real.Angle) := by
    rw [Complex.log_im,Real.Angle.coe_add,Complex.arg_div_coe_angle hz hc,sub_add_cancel]
  exact (rescale_coe _).symm.trans ((congrArg rescale h).trans (rescale_coe _))

private def e (i : Fin 2) : Plane := EuclideanSpace.single i 1

def unit (t : ℝ) : Plane :=
  Real.cos (2*Real.pi*t) • e 0 + Real.sin (2*Real.pi*t) • e 1

private def tangent (t : ℝ) : Plane :=
  (-Real.sin (2*Real.pi*t)*(2*Real.pi)) • e 0 + (Real.cos (2*Real.pi*t)*(2*Real.pi)) • e 1

private theorem unit_deriv (t : ℝ) : HasDerivAt unit (tangent t) t := by
  have h : HasDerivAt (fun r : ℝ ↦ 2*Real.pi*r) (2*Real.pi) t := by
    simpa using (hasDerivAt_id t).const_mul (2*Real.pi)
  exact ((h.cos).smul_const (e 0)).add ((h.sin).smul_const (e 1))

private theorem row_eq (u : Plane) :
    circleRow u = (2*Real.pi)⁻¹ • (u 0 • EuclideanSpace.proj 1 - u 1 • EuclideanSpace.proj 0) := rfl

private theorem circle_eq (z : ℂ) :
    circle z = NormedSpace.normalize (WithLp.toLp 2 ![z.re,z.im]) := rfl

private theorem row_tangent (t : ℝ) : circleRow (unit t) (tangent t) = 1 := by
  simp [row_eq,unit,tangent,e,smul_eq_mul,Fin.isValue]
  field_simp
  nlinarith [Real.sin_sq_add_cos_sq (Real.pi*2*t),Real.pi_pos]

private theorem norm_vector (z : ℂ) : ‖(WithLp.toLp 2 ![z.re,z.im] : Plane)‖ = ‖z‖ := by
  have h := EuclideanSpace.norm_sq_eq (WithLp.toLp 2 ![z.re,z.im] : Plane)
  rw [Fin.sum_univ_two] at h
  have hc := Complex.sq_norm z
  rw [Complex.normSq_apply] at hc
  simp only [Matrix.cons_val_zero,Matrix.cons_val_one,
    Real.norm_eq_abs,sq_abs] at h
  nlinarith [norm_nonneg z,norm_nonneg (WithLp.toLp 2 ![z.re,z.im] : Plane)]

theorem unit_eq {z : ℂ} (hz : z ≠ 0) {r : ℝ} (hr : (r:C₁) = angle z) : unit r = circle z := by
  have h : ((2*Real.pi*r : ℝ) : Real.Angle) = (z.arg : Real.Angle) := by
    apply rescale.injective
    rw [rescale_coe,rescale_coe,show 2*Real.pi*r/(2*Real.pi) = r from
      by field_simp]
    exact hr
  have h₁ := (congrArg Real.Angle.cos h).trans (Complex.cos_arg hz)
  have h₂ := (congrArg Real.Angle.sin h).trans (Complex.sin_arg z)
  ext i
  fin_cases i <;> simp [unit,e,circle_eq,NormedSpace.normalize,norm_vector,smul_eq_mul]
  · simpa [div_eq_mul_inv,mul_comm,mul_assoc,mul_left_comm] using h₁
  · simpa [div_eq_mul_inv,mul_comm,mul_assoc,mul_left_comm] using h₂

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable {f : E → ℂ} {a : E → ℝ} {x : E}

/-- Real phase lifts have a smooth logarithm locally, including at points
whose phase is the negative real ray. -/
theorem lift_smooth (hf : ContDiffAt ℝ ∞ f x) (hz : f x ≠ 0) (ha : ContinuousAt a x)
    (h : (fun y ↦ (a y : C₁)) =ᶠ[𝓝 x] fun y ↦ angle (f y)) : ContDiffAt ℝ ∞ a x := by
  have hs := (localTurn_smooth hz).comp x hf
  have he : (fun y ↦ (a y : C₁)) =ᶠ[𝓝 x] fun y ↦ (localTurn (f x) (f y) : C₁) := by
    filter_upwards [h,hf.continuousAt.eventually_ne hz] with y hy hn
    exact hy.trans (project_local hz hn).symm
  exact (hs.add contDiffAt_const).congr_of_eventuallyEq (lift_germ ha hs.continuousAt he)

/-- The frozen normalized circle row is the derivative of the lift in
turns, with no residual factor of 2π. -/
theorem circle_row (hf : ContDiffAt ℝ ∞ f x) (hz : f x ≠ 0) (ha : ContinuousAt a x)
    (h : (fun y ↦ (a y : C₁)) =ᶠ[𝓝 x] fun y ↦ angle (f y)) :
    (circleRow (circle (f x))).comp (fderiv ℝ (fun y ↦ circle (f y)) x) = fderiv ℝ a x := by
  have hd := (lift_smooth hf hz ha h).differentiableAt (by simp)
  have he : (fun y ↦ circle (f y)) =ᶠ[𝓝 x] unit ∘ a := by
    filter_upwards [h,hf.continuousAt.eventually_ne hz] with y hy hn
    exact (unit_eq hn hy).symm
  rw [he.fderiv_eq,fderiv_comp x (unit_deriv _).differentiableAt hd,← unit_eq hz h.eq_of_nhds]
  ext v
  simp only [ContinuousLinearMap.comp_apply,(unit_deriv _).hasFDerivAt.fderiv,
    ContinuousLinearMap.toSpanSingleton_apply,map_smul,row_tangent,smul_eq_mul,mul_one]

end
end Submission.Obl.Surgery__stationaryMeridianMoment.Area.TurnCoordinate
