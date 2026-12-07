import Mathlib.Analysis.Convolution
import Mathlib.MeasureTheory.Integral.MeanInequalities
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.MeasureTheory.Measure.Haar.Unique

open MeasureTheory
open scoped ENNReal NNReal Convolution

namespace Submission.Obl.br3_young_l1_l3

/-- Weighted Hölder in the form used in the cubic convolution bound. -/
theorem lintegral_mul_le_cubic
    {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {a b : α → ℝ≥0∞} (ha : Measurable a) (hb : Measurable b) :
    (∫⁻ x, a x * b x ∂μ) ^ (3 : ℝ) ≤
      (∫⁻ x, a x ∂μ) ^ (2 : ℝ) * ∫⁻ x, a x * b x ^ (3 : ℝ) ∂μ := by
  have h := ENNReal.lintegral_mul_norm_pow_le (μ := μ) ha.aemeasurable
    (ha.mul (hb.pow_const (3 : ℝ))).aemeasurable
    (by norm_num : 0 ≤ (2 / 3 : ℝ)) (by norm_num : 0 ≤ (1 / 3 : ℝ))
    (by norm_num : (2 / 3 : ℝ) + 1 / 3 = 1)
  have heq (x : α) :
      a x ^ (2 / 3 : ℝ) * (a x * b x ^ (3 : ℝ)) ^ (1 / 3 : ℝ) = a x * b x := by
    rw [ENNReal.mul_rpow_of_nonneg _ _ (by norm_num), ← mul_assoc,
      ← ENNReal.rpow_add_of_nonneg (2 / 3) (1 / 3) (by norm_num) (by norm_num),
      ← ENNReal.rpow_mul]
    norm_num
  change (∫⁻ x, a x ^ (2 / 3 : ℝ) * (a x * b x ^ (3 : ℝ)) ^ (1 / 3 : ℝ) ∂μ) ≤
    (∫⁻ x, a x ∂μ) ^ (2 / 3 : ℝ) *
      (∫⁻ x, a x * b x ^ (3 : ℝ) ∂μ) ^ (1 / 3 : ℝ) at h
  simp_rw [heq] at h
  have h' := ENNReal.rpow_le_rpow h (by norm_num : 0 ≤ (3 : ℝ))
  simpa only [ENNReal.mul_rpow_of_nonneg _ _ (by norm_num : 0 ≤ (3 : ℝ)),
    ← ENNReal.rpow_mul, show (2 / 3 : ℝ) * 3 = 2 by norm_num,
    show (1 / 3 : ℝ) * 3 = 1 by norm_num, ENNReal.rpow_one] using h'

/-- Young's inequality for complex convolution, with exponents `1,3,3`. -/
theorem eLpNorm_convolution_le
    {n : ℕ} {K f : EuclideanSpace ℝ (Fin n) → ℂ}
    (hK : Measurable K) (hf : Measurable f) :
    eLpNorm (K ⋆[ContinuousLinearMap.mul ℂ ℂ] f) 3 volume ≤
      eLpNorm K 1 volume * eLpNorm f 3 volume := by
  have hconv := hK.aestronglyMeasurable.convolution (μ := volume)
    (L := ContinuousLinearMap.mul ℂ ℂ) hf.aestronglyMeasurable
  rw [eLpNorm_eq_lintegral_rpow_enorm_toReal (by norm_num) (by norm_num) hconv,
    eLpNorm_eq_lintegral_rpow_enorm_toReal (by norm_num) (by norm_num)
      hf.aestronglyMeasurable,
    eLpNorm_eq_lintegral_rpow_enorm_toReal (by norm_num) (by norm_num)
      hK.aestronglyMeasurable]
  norm_num only [ENNReal.toReal_ofNat, ENNReal.toReal_one, div_one, ENNReal.rpow_one]
  have hpoint (x : EuclideanSpace ℝ (Fin n)) :
      ‖(K ⋆[ContinuousLinearMap.mul ℂ ℂ] f) x‖ₑ ^ (3 : ℝ) ≤
        (∫⁻ y, ‖K y‖ₑ) ^ (2 : ℝ) * ∫⁻ y, ‖K y‖ₑ * ‖f (x - y)‖ₑ ^ (3 : ℝ) := by
    refine (ENNReal.rpow_le_rpow (enorm_integral_le_lintegral_enorm _) (by norm_num)).trans ?_
    simpa only [enorm_mul, convolution_def, ContinuousLinearMap.mul_apply',
      Function.comp_apply, Pi.sub_apply, id_eq] using
      lintegral_mul_le_cubic (μ := volume) hK.enorm
        (hf.comp (measurable_const.sub measurable_id)).enorm
  have hTonelli :
      (∫⁻ x, ∫⁻ y, ‖K y‖ₑ * ‖f (x - y)‖ₑ ^ (3 : ℝ)) =
        (∫⁻ y, ‖K y‖ₑ) * ∫⁻ x, ‖f x‖ₑ ^ (3 : ℝ) := by
    rw [lintegral_lintegral_swap]
    · calc
        (∫⁻ y, ∫⁻ x, ‖K y‖ₑ * ‖f (x - y)‖ₑ ^ (3 : ℝ)) =
            ∫⁻ y, ‖K y‖ₑ * ∫⁻ x, ‖f (x - y)‖ₑ ^ (3 : ℝ) := by
          apply lintegral_congr
          intro y
          exact lintegral_const_mul' _ _ enorm_ne_top
        _ = (∫⁻ y, ‖K y‖ₑ) * ∫⁻ x, ‖f x‖ₑ ^ (3 : ℝ) := by
          simp_rw [show ∀ y : EuclideanSpace ℝ (Fin n),
            (∫⁻ x, ‖f (x - y)‖ₑ ^ (3 : ℝ)) = ∫⁻ x, ‖f x‖ₑ ^ (3 : ℝ) from
              fun y => lintegral_sub_right_eq_self (fun x => ‖f x‖ₑ ^ (3 : ℝ)) y]
          rw [lintegral_mul_const _ hK.enorm]
    · exact ((hK.comp measurable_snd).enorm.mul
        ((hf.comp (measurable_fst.sub measurable_snd)).enorm.pow_const (3 : ℝ))).aemeasurable
  calc
    (∫⁻ x, ‖(K ⋆[ContinuousLinearMap.mul ℂ ℂ] f) x‖ₑ ^ (3 : ℝ)) ^ (1 / 3 : ℝ) ≤
        ((∫⁻ y, ‖K y‖ₑ) ^ (2 : ℝ) *
          ∫⁻ x, ∫⁻ y, ‖K y‖ₑ * ‖f (x - y)‖ₑ ^ (3 : ℝ)) ^ (1 / 3 : ℝ) := by
      apply ENNReal.rpow_le_rpow _ (by norm_num)
      exact (lintegral_mono hpoint).trans_eq (lintegral_const_mul _
        (((hK.comp measurable_snd).enorm.mul
          ((hf.comp (measurable_fst.sub measurable_snd)).enorm.pow_const (3 : ℝ))).lintegral_prod_right))
    _ = (∫⁻ y, ‖K y‖ₑ) * (∫⁻ x, ‖f x‖ₑ ^ (3 : ℝ)) ^ (1 / 3 : ℝ) := by
      rw [hTonelli, ← mul_assoc,
        show (∫⁻ y, ‖K y‖ₑ) ^ (2 : ℝ) * (∫⁻ y, ‖K y‖ₑ) =
          (∫⁻ y, ‖K y‖ₑ) ^ (3 : ℝ) by
            simpa only [ENNReal.rpow_one, show (2 : ℝ) + 1 = 3 by norm_num] using
              (ENNReal.rpow_add_of_nonneg (x := ∫⁻ y, ‖K y‖ₑ)
              2 1 (by norm_num) (by norm_num)).symm,
        ENNReal.mul_rpow_of_nonneg _ _ (by norm_num), ← ENNReal.rpow_mul]
      norm_num

/-- The a.e. measurable version of Young's inequality. -/
theorem eLpNorm_convolution_le_of_aestronglyMeasurable
    {n : ℕ} {K f : EuclideanSpace ℝ (Fin n) → ℂ}
    (hK : AEStronglyMeasurable K volume) (hf : AEStronglyMeasurable f volume) :
    eLpNorm (K ⋆[ContinuousLinearMap.mul ℂ ℂ] f) 3 volume ≤
      eLpNorm K 1 volume * eLpNorm f 3 volume := by
  rw [convolution_congr (ContinuousLinearMap.mul ℂ ℂ) hK.ae_eq_mk hf.ae_eq_mk,
    eLpNorm_congr_ae hK.ae_eq_mk, eLpNorm_congr_ae hf.ae_eq_mk]
  exact eLpNorm_convolution_le hK.stronglyMeasurable_mk.measurable
    hf.stronglyMeasurable_mk.measurable

/-- Young's inequality in the variable order used by the Bochner–Riesz kernel. -/
theorem young_L1_L3 (K f : EuclideanSpace ℝ (Fin 3) → ℂ)
    (hK : Integrable K volume) (hf : MemLp f 3 volume) :
    eLpNorm (fun x => ∫ y, K (x - y) * f y) 3 volume ≤
      eLpNorm K 1 volume * eLpNorm f 3 volume := by
  have h := eLpNorm_convolution_le_of_aestronglyMeasurable
    hK.aestronglyMeasurable hf.aestronglyMeasurable
  rw [← convolution_flip] at h
  exact h

end Submission.Obl.br3_young_l1_l3

theorem Submission.br3_young_l1_l3 : ∀ (K f : EuclideanSpace ℝ (Fin 3) → ℂ), MeasureTheory.Integrable K MeasureTheory.volume → MeasureTheory.MemLp f 3 MeasureTheory.volume → MeasureTheory.eLpNorm (fun x : EuclideanSpace ℝ (Fin 3) => ∫ y : EuclideanSpace ℝ (Fin 3), K (x - y) * f y) 3 MeasureTheory.volume ≤ MeasureTheory.eLpNorm K 1 MeasureTheory.volume * MeasureTheory.eLpNorm f 3 MeasureTheory.volume :=
  Submission.Obl.br3_young_l1_l3.young_L1_L3
