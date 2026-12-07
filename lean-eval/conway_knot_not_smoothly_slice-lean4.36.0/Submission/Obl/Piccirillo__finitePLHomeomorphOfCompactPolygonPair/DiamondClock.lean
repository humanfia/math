import Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.DiamondPath
import Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.GridRefinement

open Set Function LeanEval.KnotTheory AffineMap
open Submission.Lib.KnotMotion
open Submission.Obl.Piccirillo__inscribedPolygonRoundings
open scoped Real

namespace Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair

noncomputable section

def diamondRim (s : ℝ) := diamondPoint 1 (diskCircle s)

theorem diamondRim_re (s : ℝ) : (diamondRim s).re = Real.arcsin (Real.cos s) / (π/2) := by
  change angularCoordinate 1 (diskCircle s).re = _
  rw [show (diskCircle s).re = Real.cos s from Complex.exp_ofReal_mul_I_re s]
  simp [angularCoordinate]

theorem diamondRim_im (s : ℝ) : (diamondRim s).im = Real.arcsin (Real.sin s) / (π/2) := by
  change angularCoordinate 1 (diskCircle s).im = _
  rw [show (diskCircle s).im = Real.sin s from Complex.exp_ofReal_mul_I_im s]
  simp [angularCoordinate]

theorem diamondRim_quarter (s : ℝ) : diamondRim (s+π/2) = Complex.I * diamondRim s := by
  apply Complex.ext <;>
    simp [diamondRim_re,diamondRim_im,Real.sin_add_pi_div_two,Real.cos_add_pi_div_two,
      Complex.mul_re,Complex.mul_im,Real.arcsin_neg,neg_div]

theorem diamondRim_first_quarter {u : ℝ} (hu : u ∈ Icc 0 1) :
    diamondRim (u*(π/2)) = lineMap (1:ℂ) Complex.I u := by
  have hq : 0 < π/2 := by positivity
  have lo : 0 ≤ u*(π/2) := mul_nonneg hu.1 hq.le
  have up : u*(π/2) ≤ π/2 := mul_le_of_le_one_left hq.le hu.2
  have ss := Real.arcsin_sin (show -(π/2) ≤ u*(π/2) by linarith) up
  have cs : Real.arcsin (Real.cos (u*(π/2))) = π/2-u*(π/2) := by
    rw [←Real.sin_pi_div_two_sub,Real.arcsin_sin] <;> linarith
  apply Complex.ext <;>
    simp [diamondRim_re,diamondRim_im,ss,cs,lineMap_apply_module',
      Complex.real_smul,Complex.mul_re,Complex.mul_im]
  field_simp [Real.pi_ne_zero]
  ring

private theorem diamondRim_shift (k : ℤ) :
    ∃ v : ℂ, ∀ s : ℝ, diamondRim (s+(k:ℝ)*(π/2)) = v * diamondRim s := by
  have back (s : ℝ) : diamondRim (s-π/2) = -Complex.I * diamondRim s := by
    have e := diamondRim_quarter (s-π/2)
    rw [sub_add_cancel] at e
    rw [e,←mul_assoc,neg_mul,Complex.I_mul_I,neg_neg,one_mul]
  induction k using Int.induction_on with
  | zero => exact ⟨1,fun s => by simp⟩
  | succ n ih =>
    obtain ⟨v,hv⟩ := ih
    refine ⟨Complex.I*v,fun s => ?_⟩
    rw [Int.cast_add,Int.cast_one,add_mul,one_mul,←add_assoc,diamondRim_quarter,hv,mul_assoc]
  | pred n ih =>
    obtain ⟨v,hv⟩ := ih
    refine ⟨-Complex.I*v,fun s => ?_⟩
    rw [Int.cast_sub,Int.cast_one,sub_mul,one_mul,←add_sub_assoc,back,hv,mul_assoc]

theorem affine_diamond_grid (a : R3) (A : ℂ →L[ℝ] R3) :
    GridAffine (fun s => a+A (diamondRim s)) (meshStep 4) := by
  intro k
  let q := π/2
  have hq : 0 < q := by dsimp [q]; positivity
  have step : meshStep 4 = q := by norm_num [meshStep,period,q]; ring
  obtain ⟨v,hv⟩ := diamondRim_shift k
  let multiply := ContinuousLinearMap.mul ℝ ℂ v
  let addr : ℂ →ᵃ[ℝ] R3 := AffineMap.const ℝ ℂ a + A.toLinearMap.toAffineMap
  let clk : ℝ →ᵃ[ℝ] ℝ := lineMap (-(k:ℝ)) (q⁻¹-k)
  have clkVal (s : ℝ) : clk s = s/q-k := by simp [clk,lineMap_apply_ring',div_eq_mul_inv,sub_eq_add_neg]
  let D := addr.comp (multiply.toLinearMap.toAffineMap.comp ((lineMap (1:ℂ) Complex.I).comp clk))
  refine ⟨D,fun s hs => ?_⟩
  have hmem : (k:ℝ)*q ≤ s ∧ s ≤ ((k:ℝ)+1)*q := by simpa [meshPoint,step] using hs
  let u := s/q-k
  have hu : u ∈ Icc 0 1 := ⟨sub_nonneg.mpr ((le_div_iff₀ hq).mpr hmem.1),
    by dsimp [u]; linarith [(div_le_iff₀ hq).mpr hmem.2]⟩
  have val : u*q+(k:ℝ)*q = s := by dsimp [u]; rw [sub_mul,div_mul_cancel₀ _ hq.ne']; ring
  change a + A (diamondRim s) = a + A (v * lineMap (1:ℂ) Complex.I (clk s))
  rw [clkVal,←diamondRim_first_quarter hu,←hv]
  exact congrArg (fun x => a+A (diamondRim x)) val.symm

/-- The four-cardinal-vertex polygon has exactly the affinely parametrized
straight sides of the arcsine image of the circle, at every real time. -/
theorem affine_diamond_parameter (a : R3) (A : ℂ →L[ℝ] R3) :
    parameter (sampledPolygon 4 (by decide) (fun s => a+A (diamondRim s))) =
      fun s => a+A (diamondRim s) := by
  let f (s : ℝ) := a + A (diamondRim s)
  have per : Periodic f period := fun s => congrArg (fun z => a+A (diamondPoint 1 z)) (diskCircle_periodic s)
  rw [sampled_parameter (by decide : 3 ≤ 4) per]
  apply gridInterpolation_refines (m := 1) (meshStep_pos (by decide : 0 < 4)) (by decide)
  simpa only [Nat.cast_one,one_mul] using affine_diamond_grid a A

end
end Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair
