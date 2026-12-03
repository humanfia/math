import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.MeasureTheory.Measure.Haar.Unique
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import Mathlib.MeasureTheory.Function.LpSeminorm.Basic
import Mathlib.MeasureTheory.Function.LpSeminorm.SMul
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.Analysis.Complex.Exponential
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
Adapted from: here:root

Exact L³ norm scaling in three dimensions, followed by convolution rescaling.
The final theorem turns a unit-shell estimate C R^(-1+ν) into the physical
Bochner–Riesz shell estimate C R^(-δ+ν).
-/

open MeasureTheory
open scoped ENNReal

namespace Submission.Lib.BR3Rescaling

local notation "R3" => EuclideanSpace ℝ (Fin 3)

theorem eLpNorm_three_comp_smul (f : R3 → ℂ) {R : ℝ} (hR : 0 < R) :
    eLpNorm (fun x => f (R • x)) 3 volume =
      ENNReal.ofReal R⁻¹ * eLpNorm f 3 volume := by
  let e : R3 ≃ₜ R3 := Homeomorph.smul (Units.mk0 R hR.ne')
  have he : MeasurableEmbedding (fun x : R3 => R • x) :=
    e.toMeasurableEquiv.measurableEmbedding
  have hd : Module.finrank ℝ R3 = 3 := by simp
  have ha : |(R ^ 3)⁻¹| = (R⁻¹) ^ 3 := by
    rw [abs_of_nonneg (inv_nonneg.mpr (pow_nonneg hR.le 3)), inv_pow]
  calc
    _ = eLpNorm f 3 (Measure.map (fun x : R3 => R • x) volume) :=
      he.eLpNorm_map_measure.symm
    _ = (ENNReal.ofReal (R⁻¹ ^ 3)) ^ (1 / 3 : ℝ) * eLpNorm f 3 volume := by
      rw [Measure.map_addHaar_smul volume hR.ne', hd, ha,
        eLpNorm_smul_measure_of_ne_zero_of_ne_top (by norm_num) (by norm_num)]
      norm_num
    _ = _ := by
      rw [ENNReal.ofReal_pow (inv_nonneg.mpr hR.le), ← ENNReal.rpow_natCast_mul]
      norm_num

theorem memLp_three_comp_smul {f : R3 → ℂ} (hf : MemLp f 3 volume)
    {R : ℝ} (hR : 0 < R) : MemLp (fun x => f (R • x)) 3 volume := by
  rw [MemLp, eLpNorm_three_comp_smul f hR]
  exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top hf

theorem convolution_comp_smul (K f : R3 → ℂ) {R : ℝ} (hR : 0 < R) (z : R3) :
    (∫ y, K (R⁻¹ • (R • z - y)) * f y) =
      R ^ 3 • ∫ y, K (z - y) * f (R • y) := by
  have hd : Module.finrank ℝ R3 = 3 := by simp
  have hi := Measure.integral_comp_inv_smul_of_nonneg volume
    (fun y => K (z - y) * f (R • y)) hR.le
  simpa only [hd, smul_sub, inv_smul_smul₀ hR.ne', smul_inv_smul₀ hR.ne'] using hi

theorem eLpNorm_three_convolution_dilate (K f : R3 → ℂ) {R : ℝ} (hR : 0 < R) :
    eLpNorm (fun x => ∫ y, K (R⁻¹ • (x - y)) * f y) 3 volume =
      ENNReal.ofReal (R ^ 4) *
        eLpNorm (fun z => ∫ y, K (z - y) * f (R • y)) 3 volume := by
  let u : R3 → ℂ := fun x => ∫ y, K (R⁻¹ • (x - y)) * f y
  let v : R3 → ℂ := fun z => ∫ y, K (z - y) * f (R • y)
  have hu : eLpNorm u 3 volume =
      ENNReal.ofReal R * eLpNorm (fun z => u (R • z)) 3 volume := by
    simpa only [smul_inv_smul₀ hR.ne', inv_inv] using
      eLpNorm_three_comp_smul (fun z => u (R • z)) (inv_pos.mpr hR)
  have hs : (fun z => u (R • z)) = R ^ 3 • v := by
    funext z
    exact convolution_comp_smul K f hR z
  change eLpNorm u 3 volume = ENNReal.ofReal (R ^ 4) * eLpNorm v 3 volume
  rw [hu, hs, eLpNorm_const_smul, Real.enorm_eq_ofReal_abs,
    abs_of_nonneg (pow_nonneg hR.le 3), ← mul_assoc,
    ← ENNReal.ofReal_mul hR.le]
  congr 2
  ring

theorem convolution_dilate_l3_bound (K : R3 → ℂ) {C : ℝ≥0∞}
    (hK : ∀ g : R3 → ℂ, MemLp g 3 volume →
      eLpNorm (fun z => ∫ y, K (z - y) * g y) 3 volume ≤ C * eLpNorm g 3 volume)
    {R : ℝ} (hR : 0 < R) {f : R3 → ℂ} (hf : MemLp f 3 volume) :
    eLpNorm (fun x => ∫ y, K (R⁻¹ • (x - y)) * f y) 3 volume ≤
      ENNReal.ofReal (R ^ 3) * C * eLpNorm f 3 volume := by
  rw [eLpNorm_three_convolution_dilate K f hR]
  have hv := hK (fun y => f (R • y)) (memLp_three_comp_smul hf hR)
  have hcancel : R ^ 4 * R⁻¹ = R ^ 3 := by
    calc
      _ = R ^ 3 * (R * R⁻¹) := by ring
      _ = _ := by rw [mul_inv_cancel₀ hR.ne', mul_one]
  calc
    _ ≤ ENNReal.ofReal (R ^ 4) *
        (C * eLpNorm (fun y => f (R • y)) 3 volume) := mul_le_mul_right hv _
    _ = ENNReal.ofReal (R ^ 3) * C * eLpNorm f 3 volume := by
      rw [eLpNorm_three_comp_smul f hR]
      calc
        _ = (ENNReal.ofReal (R ^ 4) * ENNReal.ofReal R⁻¹) * C * eLpNorm f 3 volume := by ring
        _ = _ := by rw [← ENNReal.ofReal_mul (pow_nonneg hR.le 4), hcancel]

theorem shell_l3_of_unit_shell (a : R3 → ℂ) {R C δ ν : ℝ} (hR : 0 < R)
    (hA : ∀ g : R3 → ℂ, MemLp g 3 volume →
      eLpNorm (fun z => ∫ y, Complex.exp
        (2 * Real.pi * Complex.I * ((R * ‖z - y‖ : ℝ) : ℂ)) * a (z - y) * g y) 3 volume ≤
        ENNReal.ofReal (C * R ^ (-1 + ν)) * eLpNorm g 3 volume)
    {f : R3 → ℂ} (hf : MemLp f 3 volume) :
    eLpNorm (fun x => ∫ y, ((R ^ (-2 - δ) : ℝ) : ℂ) *
      Complex.exp (2 * Real.pi * Complex.I * (‖x - y‖ : ℂ)) *
        a (R⁻¹ • (x - y)) * f y) 3 volume ≤
      ENNReal.ofReal (C * R ^ (-δ + ν)) * eLpNorm f 3 volume := by
  let K : R3 → ℂ := fun z =>
    Complex.exp (2 * Real.pi * Complex.I * ((R * ‖z‖ : ℝ) : ℂ)) * a z
  have hk (w : R3) : K (R⁻¹ • w) =
      Complex.exp (2 * Real.pi * Complex.I * (‖w‖ : ℂ)) * a (R⁻¹ • w) := by
    have hn : R * ‖R⁻¹ • w‖ = ‖w‖ := by
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hR),
        ← mul_assoc, mul_inv_cancel₀ hR.ne', one_mul]
    simp only [K, hn]
  have heq : (fun x => ∫ y, ((R ^ (-2 - δ) : ℝ) : ℂ) *
      Complex.exp (2 * Real.pi * Complex.I * (‖x - y‖ : ℂ)) *
        a (R⁻¹ • (x - y)) * f y) =
      R ^ (-2 - δ) • (fun x => ∫ y, K (R⁻¹ • (x - y)) * f y) := by
    funext x
    simp only [Pi.smul_apply, hk, ← integral_smul, Complex.real_smul]
    apply integral_congr_ae
    filter_upwards with y
    ring
  have hb := convolution_dilate_l3_bound K hA hR hf
  have hpow : R ^ (-2 - δ) * R ^ 3 * (C * R ^ (-1 + ν)) =
      C * R ^ (-δ + ν) := by
    calc
      _ = C * ((R ^ (-2 - δ) * R ^ (3 : ℝ)) * R ^ (-1 + ν)) := by
        rw [Real.rpow_ofNat]
        ring
      _ = C * R ^ ((-2 - δ) + 3 + (-1 + ν)) := by
        rw [← Real.rpow_add hR (-2 - δ) 3,
          ← Real.rpow_add hR ((-2 - δ) + 3) (-1 + ν)]
      _ = _ := by congr 2; ring
  rw [heq, eLpNorm_const_smul, Real.enorm_eq_ofReal_abs,
    abs_of_nonneg (Real.rpow_nonneg hR.le _)]
  calc
    _ ≤ ENNReal.ofReal (R ^ (-2 - δ)) *
        (ENNReal.ofReal (R ^ 3) * ENNReal.ofReal (C * R ^ (-1 + ν)) *
          eLpNorm f 3 volume) := mul_le_mul_right hb _
    _ = _ := by
      rw [← mul_assoc, ← mul_assoc,
        ← ENNReal.ofReal_mul (Real.rpow_nonneg hR.le _),
        ← ENNReal.ofReal_mul (mul_nonneg (Real.rpow_nonneg hR.le _) (pow_nonneg hR.le 3)), hpow]

theorem eLpNorm_three_conj (f : R3 → ℂ) :
    eLpNorm (fun x => (starRingEnd ℂ) (f x)) 3 volume = eLpNorm f 3 volume := by
  change eLpNorm (star f) 3 volume = eLpNorm f 3 volume
  exact eLpNorm_star

theorem eLpNorm_three_oscillatory_neg (a f : R3 → ℂ) (R : ℝ) :
    eLpNorm (fun x => ∫ y, Complex.exp
      (-(2 * Real.pi * Complex.I * ((R * ‖x - y‖ : ℝ) : ℂ))) * a (x - y) * f y) 3 volume =
    eLpNorm (fun x => ∫ y, Complex.exp
      (2 * Real.pi * Complex.I * ((R * ‖x - y‖ : ℝ) : ℂ)) *
        (starRingEnd ℂ) (a (x - y)) * (starRingEnd ℂ) (f y)) 3 volume := by
  have hexp (t : ℝ) : (starRingEnd ℂ)
      (Complex.exp (2 * Real.pi * Complex.I * (t : ℂ))) =
      Complex.exp (-(2 * Real.pi * Complex.I * (t : ℂ))) := by
    rw [← Complex.exp_conj]
    congr 1
    simp only [map_mul, map_ofNat, Complex.conj_ofReal, Complex.conj_I]
    ring
  let g : R3 → ℂ := fun x => ∫ y, Complex.exp
    (2 * Real.pi * Complex.I * ((R * ‖x - y‖ : ℝ) : ℂ)) *
      (starRingEnd ℂ) (a (x - y)) * (starRingEnd ℂ) (f y)
  have heq : (fun x => ∫ y, Complex.exp
      (-(2 * Real.pi * Complex.I * ((R * ‖x - y‖ : ℝ) : ℂ))) * a (x - y) * f y) =
      (fun x => (starRingEnd ℂ) (g x)) := by
    funext x
    rw [← integral_conj]
    apply integral_congr_ae
    filter_upwards with y
    simp only [map_mul, hexp, Complex.conj_conj]
  rw [heq, eLpNorm_three_conj]

end Submission.Lib.BR3Rescaling
