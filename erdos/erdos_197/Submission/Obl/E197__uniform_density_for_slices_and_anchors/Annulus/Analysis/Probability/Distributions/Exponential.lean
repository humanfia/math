-- Source in the supplied problem: Submission/Erdos197/Analysis/Probability/Distributions/Exponential.lean
import Mathlib
import Submission.Obl.E197__uniform_density_for_slices_and_anchors.Annulus.Analysis.MeasureTheory.Measure.WithDensity

namespace Submission.Obl.E197__uniform_density_for_slices_and_anchors.Annulus

open Submission.Obl.E197__uniform_density_for_slices_and_anchors.Annulus
open _root_.MeasureTheory Real Set
open MeasureTheory

namespace ProbabilityTheory

open _root_.ProbabilityTheory

theorem map_two_mul_expMeasure_withDensity :
    Measure.map (fun point : ℝ ↦ 2 * point)
      ((expMeasure 1).withDensity (fun point ↦ ENNReal.ofReal (Real.exp (-max point 0)))) =
      ENNReal.ofReal (1 / 2) • expMeasure 1 := by
  have hmap : Measurable (fun point : ℝ ↦ 2 * point) := by fun_prop
  have hdensity : Measurable
      (fun point : ℝ ↦ ENNReal.ofReal (Real.exp (-max point 0))) := by fun_prop
  have hpdf : Measurable (exponentialPDF 1) :=
    (measurable_exponentialPDFReal 1).ennreal_ofReal
  have hexp : expMeasure 1 = volume.withDensity (exponentialPDF 1) := rfl
  have hweighted :
      (expMeasure 1).withDensity (fun point ↦ ENNReal.ofReal (Real.exp (-max point 0))) =
        volume.withDensity (exponentialPDF 1 ∘ fun point : ℝ ↦ 2 * point) := by
    rw [hexp, ← withDensity_mul _ hpdf hdensity]
    congr 1
    funext point
    simp only [Pi.mul_apply, Function.comp_apply, exponentialPDF_eq, one_mul]
    by_cases hpoint : 0 ≤ point
    · have hdouble : 0 ≤ 2 * point := by positivity
      rw [ite_eq_left hpoint, ite_eq_left hdouble, max_eq_left hpoint,
        ← ENNReal.ofReal_mul (by positivity), ← Real.exp_add]
      ring_nf
    · have hdouble : ¬ 0 ≤ 2 * point := by linarith
      rw [ite_eq_right hpoint, ite_eq_right hdouble, ENNReal.ofReal_zero, zero_mul]
  rw [hweighted, map_withDensity_comp volume hmap hpdf,
    Real.map_volume_mul_left (by norm_num : (2 : ℝ) ≠ 0), withDensity_smul_measure]
  simp only [hexp, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ (2 : ℝ)⁻¹), one_div]

end ProbabilityTheory

end Submission.Obl.E197__uniform_density_for_slices_and_anchors.Annulus
