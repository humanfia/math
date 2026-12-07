import Submission.Obl.br3_disc_slicing.Disc
import Submission.Obl.br3_disc_slicing.Interval
import Submission.Obl.br3_disc_slicing.Phase
import Submission.Obl.br3_disc_slicing.Coordinates

open MeasureTheory

namespace Submission.Obl.br3_disc_slicing

/-- The slicing formula after aligning the phase with the first coordinate. -/
theorem aligned_slicing {δ : ℝ} (hδ : 0 < δ) (R : ℝ) :
    (∫ ξ : EuclideanSpace ℝ (Fin 3), ((max (1 - ‖ξ‖ ^ 2) 0 ^ δ : ℝ) : ℂ) *
      Complex.exp (2 * Real.pi * Complex.I * ((R * ξ 0 : ℝ) : ℂ))) =
      ((Real.pi / (δ + 1) : ℝ) : ℂ) *
        ∫ z in (-1 : ℝ)..1, (((1 - z ^ 2) ^ (δ + 1) : ℝ) : ℂ) *
          Complex.exp (2 * Real.pi * Complex.I * ((R * z : ℝ) : ℂ)) := by
  rw [integral_euclidean_three_split _ (integrable_multiplier_phase hδ (by fun_prop))]
  have hs (z : ℝ) :
      (∫ y : EuclideanSpace ℝ (Fin 2),
        ((max (1 - ‖consEquiv (z, y)‖ ^ 2) 0 ^ δ : ℝ) : ℂ) *
          Complex.exp (2 * Real.pi * Complex.I * ((R * consEquiv (z, y) 0 : ℝ) : ℂ))) =
      ((Real.pi / (δ + 1) : ℝ) : ℂ) *
        (((max (1 - z ^ 2) 0 ^ (δ + 1) : ℝ) : ℂ) *
          Complex.exp (2 * Real.pi * Complex.I * ((R * z : ℝ) : ℂ))) := by
    calc
      _ = (∫ y : EuclideanSpace ℝ (Fin 2),
          ((max ((1 - z ^ 2) - ‖y‖ ^ 2) 0 ^ δ : ℝ) : ℂ)) *
            Complex.exp (2 * Real.pi * Complex.I * ((R * z : ℝ) : ℂ)) := by
        rw [← integral_mul_const]
        apply integral_congr_ae
        filter_upwards with y
        rw [norm_consEquiv_sq]
        simp [consEquiv_apply, sub_add_eq_sub_sub]
      _ = _ := by
        rw [integral_complex_ofReal, integral_disc_rpow hδ]
        push_cast
        ring
  simp_rw [hs]
  rw [integral_const_mul,
    integral_pospart_mul_eq_interval (by linarith : 0 < δ + 1)]

end Submission.Obl.br3_disc_slicing
