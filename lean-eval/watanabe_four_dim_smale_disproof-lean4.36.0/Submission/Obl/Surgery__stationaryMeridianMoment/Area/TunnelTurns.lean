-- Adapted from o050/x0157, eeb84c5, Submission/Lib/StationaryMeridianArea/TunnelTurns.lean.
-- Adapted from: here:o050
import Submission.Obl.Surgery__stationaryMeridianMoment.Area.TunnelAxes
import Mathlib.Topology.Covering.FundamentalGroupCircle
import Mathlib.Analysis.SpecialFunctions.Complex.Circle

/-! # An explicit logarithm of the compressed tunnel meridian

Angles here are measured in turns. The lift increases by one on the
actual compressed loop used for both sides of the commutator square. -/

namespace Submission.Obl.Surgery__stationaryMeridianMoment.Area.TunnelTurns
open TunnelAxes
open scoped unitInterval Topology
noncomputable section

abbrev Circle := AddCircle (1:ℝ)

def rescale := AddCircle.homeomorphAddCircle (2*Real.pi) 1 Real.two_pi_pos.ne' one_ne_zero

theorem rescale_coe (x : ℝ) : rescale (x : Real.Angle) = ((x/(2*Real.pi) : ℝ) : Circle) := by
  change AddCircle.homeomorphAddCircle (2*Real.pi) (1:ℝ) _ _ (x : AddCircle (2*Real.pi)) = _
  rw [AddCircle.homeomorphAddCircle_apply_mk,mul_one,div_eq_mul_inv]

def turns : C(NZ,Circle) where
  toFun z := rescale (z.val.arg : Real.Angle)
  continuous_toFun := rescale.continuous.comp (continuous_iff_continuousAt.mpr fun z ↦
    (Complex.continuousAt_arg_coe_angle z.prop).comp
      (f := fun v : NZ ↦ v.val) continuous_subtype_val.continuousAt)

theorem turns_apply (z : NZ) : turns z = ((z.val.arg/(2*Real.pi) : ℝ) : Circle)  := rescale_coe _

@[simp] theorem turns_base : turns base = 0 := by rw [turns_apply]; simp [base]

private def principal (t : I) := Real.arccos ((loop t).val.re / ‖(loop t).val‖)
private theorem principal_cont : Continuous principal :=
  Real.continuous_arccos.comp ((Complex.continuous_re.comp
    (continuous_subtype_val.comp loop_cont)).div (continuous_subtype_val.comp loop_cont).norm
    (fun t ↦ norm_ne_zero_iff.mpr (loop t).prop))

private theorem principal_middle : principal middle = Real.pi := by
  change Real.arccos _ = _
  rw [← Complex.arg_of_im_nonneg_of_ne_zero ((loop_im middle).1 le_rfl) (loop middle).prop,
    loop_middle_arg]

private def radians : C(I,ℝ) where
  toFun t := if (t:ℝ) ≤ 1/2 then principal t else 2*Real.pi-principal t
  continuous_toFun := principal_cont.if_le (continuous_const.sub principal_cont)
    continuous_subtype_val continuous_const (fun t ht ↦ by
      have e : t = middle := Subtype.ext ht
      rw [e,principal_middle]
      ring)

private theorem radians_spec (t : I) : ((radians t:ℝ) : Real.Angle) = ((loop t).val.arg : Real.Angle) := by
  change ((if (t:ℝ) ≤ 1/2 then principal t else 2*Real.pi-principal t : ℝ) : Real.Angle) = _
  split_ifs with ht
  · exact congrArg (fun r : ℝ ↦ (r : Real.Angle))
      (Complex.arg_of_im_nonneg_of_ne_zero ((loop_im t).1 ht) (loop t).prop).symm
  · rw [Real.Angle.coe_sub,Real.Angle.coe_two_pi,zero_sub]
    have hn : t ≠ middle := fun e ↦ ht (by subst t; rfl)
    rcases ((loop_im t).2 (le_of_not_ge ht)).lt_or_eq with hi | hi
    · rw [Complex.arg_of_im_neg hi,Real.Angle.coe_neg]; rfl
    · have hs := mt (negative_ray_iff t).mp hn
      have hz : 0 < (loop t).val.re := by
        rcases (not_not.mp hs) with hr | h
        · exact hr
        · exact (h hi).elim
      have ha := Complex.arg_eq_zero_iff.mpr ⟨hz.le,hi⟩
      have hp : principal t = 0 :=
        (Complex.arg_of_im_nonneg_of_ne_zero hi.ge (loop t).prop).symm.trans ha
      rw [ha,hp]; simp

/-- A real lift in normalized turns on the closed unit interval. -/
def lift : C(I,ℝ) := ⟨fun t ↦ radians t / (2*Real.pi),radians.continuous.div_const _⟩

theorem lift_spec (t : I) : (lift t : Circle) = turns (loop t) := by
  change ((radians t / (2*Real.pi) : ℝ) : Circle) = rescale ((loop t).val.arg : Real.Angle)
  rw [← rescale_coe,radians_spec]

@[simp] theorem lift_zero : lift 0 = 0 := by
  change (if (↑(0:I):ℝ) ≤ 1/2 then principal 0 else 2*Real.pi-principal 0)/(2*Real.pi) = 0
  simp [principal,loop_zero,base]

@[simp] theorem lift_one : lift 1 = 1 := by
  change (if (↑(1:I):ℝ) ≤ 1/2 then principal 1 else 2*Real.pi-principal 1)/(2*Real.pi) = 1
  norm_num [principal,loop_one,base,Real.pi_ne_zero]

end
end Submission.Obl.Surgery__stationaryMeridianMoment.Area.TunnelTurns
