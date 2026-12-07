import Submission.SieveMoebiusNewman
import Mathlib.NumberTheory.LSeries.SumCoeff

namespace Submission.SieveMoebiusMellin

open Asymptotics Complex Filter Finset MeasureTheory Set
open Submission.SieveMoebiusLSeries
open Submission.SieveMoebiusNewman

noncomputable def coprimeMoebiusSummatory
    (modulus bound : ℕ) : ℂ :=
  ∑ value ∈ Icc 1 bound, coprimeMoebiusCoefficient modulus value

lemma coprimeMoebiusSummatory_eq
    (modulus bound : ℕ) :
    coprimeMoebiusSummatory modulus bound =
      ∑ value ∈ Icc 1 bound,
        coprimeMoebiusCoefficient modulus value := rfl

theorem sum_norm_coprimeMoebiusCoefficient_isBigO
    (modulus : ℕ) :
    (fun bound : ℕ => ∑ value ∈ Icc 1 bound,
      ‖coprimeMoebiusCoefficient modulus value‖) =O[atTop]
        fun bound : ℕ => (bound : ℝ) ^ (1 : ℝ) := by
  apply isBigO_of_le
  intro bound
  rw [Real.norm_eq_abs,
    abs_of_nonneg (sum_nonneg fun _ _ => norm_nonneg _)]
  simpa using sum_norm_coprimeMoebiusCoefficient_le modulus bound

theorem coprimeMoebiusLSeries_eq_mellinSummatory
    (modulus : ℕ) {z : ℂ} (hz : 0 < z.re) :
    coprimeMoebiusLSeries modulus (1 + z) =
      (1 + z) * ∫ t in Ioi (1 : ℝ),
        coprimeMoebiusSummatory modulus ⌊t⌋₊ *
          (t : ℂ) ^ (-((1 + z) + 1)) := by
  unfold coprimeMoebiusLSeries
  simpa [coprimeMoebiusSummatory] using
    LSeries_eq_mul_integral'
      (coprimeMoebiusCoefficient modulus) zero_le_one
      (s := 1 + z) (by simpa using hz)
      (sum_norm_coprimeMoebiusCoefficient_isBigO modulus)

theorem newmanCoprimeMoebius_eq_mellinSummatory
    (modulus : ℕ) [NeZero modulus] {z : ℂ} (hz : 0 < z.re) :
    newmanCoprimeMoebius modulus z =
      ((1 + z) / z) * ∫ t in Ioi (1 : ℝ),
        coprimeMoebiusSummatory modulus ⌊t⌋₊ *
          (t : ℂ) ^ (-((1 + z) + 1)) := by
  rw [newmanCoprimeMoebius_eq_lSeries_div modulus hz,
    coprimeMoebiusLSeries_eq_mellinSummatory modulus hz]
  ring

lemma coprimeMoebiusCoefficient_modulus_zero (value : ℕ) :
    coprimeMoebiusCoefficient 0 value = if value = 1 then 1 else 0 := by
  rw [coprimeMoebiusCoefficient_eq_ite]
  by_cases hValue : value = 1
  · subst value
    simp
  · simp [hValue]

theorem newmanMoebius_eq_mellinSummatory_modulus_one
    {z : ℂ} (hz : 0 < z.re) :
    newmanCoprimeMoebius 1 z =
      ((1 + z) / z) * ∫ t in Ioi (1 : ℝ),
        coprimeMoebiusSummatory 1 ⌊t⌋₊ *
          (t : ℂ) ^ (-((1 + z) + 1)) :=
  newmanCoprimeMoebius_eq_mellinSummatory 1 hz

end Submission.SieveMoebiusMellin
