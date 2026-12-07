import Submission.SieveMoebiusBoundarySegment

namespace Submission.SieveMoebiusLaplace

open Complex
open Submission.SieveMoebiusLSeries
open Submission.SieveMoebiusMellin
open Submission.SieveMoebiusNewman

noncomputable def coprimeMoebiusLaplaceTerm
    (modulus : ℕ) (z : ℂ) (value : ℕ) : ℂ :=
  if value = 0 then 0 else
    (coprimeMoebiusCoefficient modulus value / (value : ℂ)) *
      exp (-z * Real.log value)

lemma lSeriesTerm_one_add_eq_laplaceTerm
    (modulus : ℕ) (z : ℂ) (value : ℕ) :
    LSeries.term (coprimeMoebiusCoefficient modulus) (1 + z) value =
      coprimeMoebiusLaplaceTerm modulus z value := by
  by_cases hValue : value = 0
  · subst value
    simp [coprimeMoebiusLaplaceTerm]
  · rw [LSeries.term_of_ne_zero hValue, coprimeMoebiusLaplaceTerm,
      if_neg hValue, cpow_add 1 z (Nat.cast_ne_zero.mpr hValue), cpow_one,
      cpow_def_of_ne_zero (Nat.cast_ne_zero.mpr hValue),
      ← natCast_log, mul_comm (Real.log value : ℂ) z, neg_mul, exp_neg]
    field_simp

theorem summable_coprimeMoebiusLaplaceTerm
    (modulus : ℕ) {z : ℂ} (hz : 0 < z.re) :
    Summable (coprimeMoebiusLaplaceTerm modulus z) := by
  rw [← summable_congr (lSeriesTerm_one_add_eq_laplaceTerm modulus z)]
  exact coprimeMoebiusLSeries_summable modulus (by simpa using hz)

theorem coprimeMoebiusLSeries_one_add_eq_tsum_laplaceTerm
    (modulus : ℕ) (z : ℂ) :
    coprimeMoebiusLSeries modulus (1 + z) =
      ∑' value : ℕ, coprimeMoebiusLaplaceTerm modulus z value := by
  unfold coprimeMoebiusLSeries LSeries
  exact tsum_congr (lSeriesTerm_one_add_eq_laplaceTerm modulus z)

theorem newmanCoprimeMoebius_eq_tsum_laplaceTerm_div
    (modulus : ℕ) [NeZero modulus] {z : ℂ} (hz : 0 < z.re) :
    newmanCoprimeMoebius modulus z =
      (∑' value : ℕ, coprimeMoebiusLaplaceTerm modulus z value) / z := by
  rw [newmanCoprimeMoebius_eq_lSeries_div modulus hz,
    coprimeMoebiusLSeries_one_add_eq_tsum_laplaceTerm]

lemma coprimeMoebiusLaplaceTerm_zero
    (modulus : ℕ) (z : ℂ) :
    coprimeMoebiusLaplaceTerm modulus z 0 = 0 := by
  simp [coprimeMoebiusLaplaceTerm]

lemma coprimeMoebiusLaplaceTerm_one
    (modulus : ℕ) (z : ℂ) :
    coprimeMoebiusLaplaceTerm modulus z 1 = 1 := by
  simp [coprimeMoebiusLaplaceTerm, coprimeMoebiusCoefficient_eq_ite]

lemma coprimeMoebiusLaplaceTerm_modulus_zero
    (z : ℂ) (value : ℕ) :
    coprimeMoebiusLaplaceTerm 0 z value = if value = 1 then 1 else 0 := by
  rw [coprimeMoebiusLaplaceTerm]
  by_cases hValueZero : value = 0
  · subst value
    simp
  · rw [if_neg hValueZero, coprimeMoebiusCoefficient_modulus_zero]
    by_cases hValueOne : value = 1
    · subst value
      simp
    · simp [hValueOne]

end Submission.SieveMoebiusLaplace
