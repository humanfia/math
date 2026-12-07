/-
Adapted from: here:o001
Checked workspace proofs by sessions x0011, x0018 and x0021.
-/

import Submission.Lib.ForrelationSupport.GaussianBasics

namespace Submission.Lib.ForrelationSupport

/-- The centered CDF of a symmetric atomless probability law is odd. -/
theorem centeredCDF_neg_of_symmetric (μ : MeasureTheory.Measure ℝ)
    [MeasureTheory.IsProbabilityMeasure μ] [MeasureTheory.NullSingletonClass μ]
    (hμ : μ.map (fun x => -x) = μ) (x : ℝ) :
    ProbabilityTheory.cdf μ (-x) - 1 / 2 = -(ProbabilityTheory.cdf μ x - 1 / 2) := by
  have hm : μ.real (Set.Iic (-x)) = μ.real (Set.Ici x) := by
    calc
      _ = (μ.map (fun y => -y)).real (Set.Iic (-x)) := by rw [hμ]
      _ = μ.real ((fun y => -y) ⁻¹' Set.Iic (-x)) :=
        MeasureTheory.map_measureReal_apply measurable_neg measurableSet_Iic
      _ = _ := by
        congr 1
        ext y
        simp only [Set.mem_preimage, Set.mem_Iic, Set.mem_Ici, neg_le_neg_iff]
  have heq : μ.real (Set.Iio x) = μ.real (Set.Iic x) :=
    MeasureTheory.measureReal_congr MeasureTheory.Iio_ae_eq_Iic
  have hc := MeasureTheory.probReal_compl_eq_one_sub (μ := μ) (s := Set.Iio x) measurableSet_Iio
  rw [Set.compl_Iio, heq] at hc
  rw [ProbabilityTheory.cdf_eq_real, ProbabilityTheory.cdf_eq_real, hm, hc]
  ring

theorem gaussianCDF_neg (x : ℝ) : gaussianCDF (-x) = -gaussianCDF x := by
  have : MeasureTheory.NullSingletonClass (ProbabilityTheory.gaussianReal 0 1) :=
    ProbabilityTheory.nullSingletonClass_gaussianReal (by norm_num)
  exact centeredCDF_neg_of_symmetric (ProbabilityTheory.gaussianReal 0 1)
    (by simpa only [neg_zero] using (ProbabilityTheory.gaussianReal_map_neg (μ := 0) (v := 1))) x

theorem gaussianCDF_zero : gaussianCDF 0 = 0 := by
  have h := gaussianCDF_neg 0
  rw [neg_zero] at h
  linarith

theorem integrable_gaussianCDF :
    MeasureTheory.Integrable gaussianCDF (ProbabilityTheory.gaussianReal 0 1) := by
  apply MeasureTheory.Integrable.of_bound measurable_gaussianCDF.aestronglyMeasurable (1 / 2)
  apply Filter.Eventually.of_forall
  intro x
  simpa only [Real.norm_eq_abs] using abs_gaussianCDF_le_half x

theorem integral_gaussianCDF :
    (∫ x, gaussianCDF x ∂ProbabilityTheory.gaussianReal 0 1) = 0 := by
  have hmap : (ProbabilityTheory.gaussianReal 0 1).map (fun x => -x) =
      ProbabilityTheory.gaussianReal 0 1 := by
    simpa only [neg_zero] using (ProbabilityTheory.gaussianReal_map_neg (μ := 0) (v := 1))
  have hi : (∫ x, gaussianCDF (-x) ∂ProbabilityTheory.gaussianReal 0 1) =
      ∫ x, gaussianCDF x ∂ProbabilityTheory.gaussianReal 0 1 := by
    calc
      _ = ∫ x, gaussianCDF x ∂(ProbabilityTheory.gaussianReal 0 1).map (fun x => -x) :=
        (MeasureTheory.integral_map measurable_neg.aemeasurable
          measurable_gaussianCDF.aestronglyMeasurable).symm
      _ = _ := by rw [hmap]
  simp only [gaussianCDF_neg, MeasureTheory.integral_neg] at hi
  linarith

end Submission.Lib.ForrelationSupport
