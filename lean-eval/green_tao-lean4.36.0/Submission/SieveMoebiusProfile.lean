import Submission.SieveMoebiusLaplace

namespace Submission.SieveMoebiusProfile

open Complex Finset MeasureTheory Set
open Submission.SieveMoebiusLSeries
open Submission.SieveMoebiusMellin
open Submission.SieveMoebiusNewman

theorem norm_coprimeMoebiusSummatory_le
    (modulus bound : ℕ) :
    ‖coprimeMoebiusSummatory modulus bound‖ ≤ bound := by
  rw [coprimeMoebiusSummatory]
  exact (norm_sum_le _ _).trans
    (sum_norm_coprimeMoebiusCoefficient_le modulus bound)

noncomputable def coprimeMoebiusProfile
    (modulus : ℕ) (t : ℝ) : ℂ :=
  if 1 ≤ t then coprimeMoebiusSummatory modulus ⌊t⌋₊ / t else 0

theorem norm_coprimeMoebiusProfile_le_one
    (modulus : ℕ) (t : ℝ) :
    ‖coprimeMoebiusProfile modulus t‖ ≤ 1 := by
  by_cases ht : 1 ≤ t
  · rw [coprimeMoebiusProfile, if_pos ht, norm_div, norm_real,
      Real.norm_of_nonneg (zero_le_one.trans ht)]
    calc
      ‖coprimeMoebiusSummatory modulus ⌊t⌋₊‖ / t ≤
          (⌊t⌋₊ : ℝ) / t :=
        div_le_div_of_nonneg_right
          (norm_coprimeMoebiusSummatory_le modulus ⌊t⌋₊)
          (zero_le_one.trans ht)
      _ ≤ 1 := (div_le_one (zero_lt_one.trans_le ht)).mpr
        (Nat.floor_le (zero_le_one.trans ht))
  · simp [coprimeMoebiusProfile, ht]

lemma coprimeMoebiusProfile_of_one_le
    (modulus : ℕ) {t : ℝ} (ht : 1 ≤ t) :
    coprimeMoebiusProfile modulus t =
      coprimeMoebiusSummatory modulus ⌊t⌋₊ / t := by
  simp [coprimeMoebiusProfile, ht]

lemma coprimeMoebiusProfile_zero (modulus : ℕ) :
    coprimeMoebiusProfile modulus 0 = 0 := by
  simp [coprimeMoebiusProfile]

lemma coprimeMoebiusProfile_one (modulus : ℕ) :
    coprimeMoebiusProfile modulus 1 = 1 := by
  simp [coprimeMoebiusProfile, coprimeMoebiusSummatory,
    coprimeMoebiusCoefficient_eq_ite]

lemma coprimeMoebiusProfile_modulus_zero (t : ℝ) :
    coprimeMoebiusProfile 0 t = if 1 ≤ t then 1 / t else 0 := by
  by_cases ht : 1 ≤ t
  · rw [coprimeMoebiusProfile, if_pos ht, if_pos ht]
    have hOneCast : ((1 : ℕ) : ℝ) ≤ t := by
      simpa only [Nat.cast_one] using ht
    have hFloor : 1 ≤ ⌊t⌋₊ := Nat.le_floor hOneCast
    simp [coprimeMoebiusSummatory, coprimeMoebiusCoefficient_modulus_zero,
      hFloor]
  · simp [coprimeMoebiusProfile, ht]

theorem newmanCoprimeMoebius_eq_mellinProfile
    (modulus : ℕ) [NeZero modulus] {z : ℂ} (hz : 0 < z.re) :
    newmanCoprimeMoebius modulus z =
      ((1 + z) / z) * ∫ t in Ioi (1 : ℝ),
        coprimeMoebiusProfile modulus t *
          (t : ℂ) ^ (-(1 + z)) := by
  rw [newmanCoprimeMoebius_eq_mellinSummatory modulus hz]
  refine congrArg (fun w => (1 + z) / z * w) ?_
  apply setIntegral_congr_fun measurableSet_Ioi
  intro t ht
  change coprimeMoebiusSummatory modulus ⌊t⌋₊ *
      (t : ℂ) ^ (-((1 + z) + 1)) =
    coprimeMoebiusProfile modulus t * (t : ℂ) ^ (-(1 + z))
  rw [coprimeMoebiusProfile_of_one_le modulus ht.le]
  have htZero : (t : ℂ) ≠ 0 := ofReal_ne_zero.mpr (ne_of_gt (zero_lt_one.trans ht))
  rw [show -((1 + z) + 1) = -(1 + z) + (-1) by ring,
    cpow_add _ _ htZero, cpow_neg_one]
  field_simp

end Submission.SieveMoebiusProfile
