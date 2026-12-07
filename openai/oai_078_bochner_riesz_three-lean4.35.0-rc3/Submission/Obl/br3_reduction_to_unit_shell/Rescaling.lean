import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
import Mathlib.MeasureTheory.Function.LpSeminorm.SMul

/-!
# Dilations for the unit shell reduction

Change of scale for complex convolutions on three-dimensional Euclidean space.
-/

open MeasureTheory
open scoped ENNReal

namespace Submission.Obl.br3_reduction_to_unit_shell

abbrev R3 := EuclideanSpace ℝ (Fin 3)

/-- Dilation of the argument multiplies the `L³` norm by the inverse scale. -/
theorem eLpNorm_three_comp_smul (f : R3 → ℂ) {R : ℝ} (hR : 0 < R) :
    eLpNorm (fun x => f (R • x)) 3 volume =
      ENNReal.ofReal R⁻¹ * eLpNorm f 3 volume := by
  let e : R3 ≃ᵐ R3 := (Homeomorph.smul (Units.mk0 R hR.ne')).toMeasurableEquiv
  have he : eLpNorm (fun x => f (R • x)) 3 volume =
      eLpNorm f 3 (Measure.map (fun x : R3 => R • x) volume) :=
    (e.measurableEmbedding.eLpNorm_map_measure).symm
  rw [he, Measure.map_addHaar_smul volume hR.ne']
  simp only [finrank_euclideanSpace, Fintype.card_fin]
  rw [eLpNorm_smul_measure_of_ne_zero_of_ne_top (by norm_num) (by norm_num)]
  change ENNReal.ofReal |(R ^ 3)⁻¹| ^ (1 / (3 : ℝ≥0∞)).toReal * eLpNorm f 3 volume = _
  congr 1
  rw [abs_of_pos (inv_pos.mpr (pow_pos hR 3))]
  have hp : (1 / (3 : ℝ≥0∞)).toReal = (1 / 3 : ℝ) := by norm_num
  rw [hp, ENNReal.ofReal_rpow_of_pos (inv_pos.mpr (pow_pos hR 3)), ← inv_pow]
  congr 1
  rw [← Real.rpow_natCast_mul (inv_nonneg.mpr hR.le)]
  norm_num

/-- Nonzero dilations preserve membership in `L³`. -/
theorem memLp_three_comp_smul {f : R3 → ℂ} (hf : MemLp f 3 volume)
    {R : ℝ} (hR : R ≠ 0) : MemLp (fun x => f (R • x)) 3 volume := by
  let e : R3 ≃ᵐ R3 := (Homeomorph.smul (Units.mk0 R hR)).toMeasurableEquiv
  apply (e.memLp_map_measure_iff).mp
  change MemLp f 3 (Measure.map (fun x : R3 => R • x) volume)
  rw [Measure.map_addHaar_smul volume hR]
  exact hf.smul_measure ENNReal.ofReal_ne_top

/-- Rescale both variables of a convolution; the volume factor is `R³`. -/
theorem convolution_dilate (K f : R3 → ℂ) {R : ℝ} (hR : 0 < R) (x : R3) :
    (∫ y, K (R⁻¹ • (x - y)) * f y) =
      R ^ 3 • ∫ v, K (R⁻¹ • x - v) * f (R • v) := by
  calc
    _ = ∫ y, (fun v => K (R⁻¹ • x - v) * f (R • v)) (R⁻¹ • y) := by
      congr 1
      funext y
      simp only [smul_sub, smul_inv_smul₀ hR.ne']
    _ = _ := by
      simpa only [finrank_euclideanSpace, Fintype.card_fin] using
        Measure.integral_comp_inv_smul_of_nonneg volume
          (fun v => K (R⁻¹ • x - v) * f (R • v)) hR.le

/-- A convolution operator bound transports to a dilated kernel. -/
theorem convolution_dilate_bound (K : R3 → ℂ) (B : ℝ≥0∞)
    (hK : ∀ g : R3 → ℂ, MemLp g 3 volume →
      eLpNorm (fun x => ∫ y, K (x - y) * g y) 3 volume ≤ B * eLpNorm g 3 volume)
    {R : ℝ} (hR : 0 < R) {f : R3 → ℂ} (hf : MemLp f 3 volume) :
    eLpNorm (fun x => ∫ y, K (R⁻¹ • (x - y)) * f y) 3 volume ≤
      ENNReal.ofReal (R ^ 3) * B * eLpNorm f 3 volume := by
  have hfun : (fun x => ∫ y, K (R⁻¹ • (x - y)) * f y) =
      R ^ 3 • (fun x => (fun z => ∫ y, K (z - y) * f (R • y)) (R⁻¹ • x)) :=
    funext (convolution_dilate K f hR)
  rw [hfun, eLpNorm_const_smul, Real.enorm_eq_ofReal (pow_nonneg hR.le 3),
    eLpNorm_three_comp_smul (fun z => ∫ y, K (z - y) * f (R • y)) (inv_pos.mpr hR), inv_inv]
  calc
    _ ≤ ENNReal.ofReal (R ^ 3) * (ENNReal.ofReal R *
        (B * eLpNorm (fun y => f (R • y)) 3 volume)) := by
      gcongr
      exact hK _ (memLp_three_comp_smul hf hR.ne')
    _ = ENNReal.ofReal (R ^ 3) * B * eLpNorm f 3 volume := by
      rw [eLpNorm_three_comp_smul _ hR]
      calc
        _ = ENNReal.ofReal (R ^ 3) * B *
            ((ENNReal.ofReal R * ENNReal.ofReal R⁻¹) * eLpNorm f 3 volume) := by ac_rfl
        _ = _ := by rw [← ENNReal.ofReal_mul hR.le, mul_inv_cancel₀ hR.ne',
          ENNReal.ofReal_one, one_mul]

end Submission.Obl.br3_reduction_to_unit_shell
