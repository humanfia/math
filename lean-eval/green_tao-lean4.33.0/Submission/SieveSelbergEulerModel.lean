import Submission.SieveMoebiusFloorScale

open scoped BigOperators

namespace Submission.SieveSelbergEulerModel

open Finset
open Submission.SieveExpansion
open Submission.SieveSelbergDiagonal

noncomputable def coprimeSquarefreeTotientReciprocalSum
    (level wModulus : ℕ) : ℝ :=
  ∑ divisor ∈ wCoprimeSquarefreeDivisorSupport level wModulus,
    (Nat.totient divisor : ℝ)⁻¹

noncomputable def oneFormSelbergEulerModel
    (level wModulus : ℕ) : ℝ :=
  ((wModulus : ℝ) / Nat.totient wModulus) ^ 2 *
    coprimeSquarefreeTotientReciprocalSum level wModulus

lemma ideal_diagonal_term_eq
    {wModulus divisor : ℕ} (hW : 0 < wModulus)
    (hDivisor : 0 < divisor) (hCoprime : wModulus.Coprime divisor) :
    ((Nat.totient divisor : ℝ) / (divisor : ℝ) ^ 2) *
        (((wModulus * divisor : ℕ) : ℝ) /
          Nat.totient (wModulus * divisor)) ^ 2 =
      ((wModulus : ℝ) / Nat.totient wModulus) ^ 2 *
        (Nat.totient divisor : ℝ)⁻¹ := by
  rw [Nat.totient_mul hCoprime]
  push_cast
  have hWReal : (wModulus : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hW.ne'
  have hDivisorReal : (divisor : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr hDivisor.ne'
  have hTotientW : (Nat.totient wModulus : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.ne_of_gt (Nat.totient_pos.mpr hW))
  have hTotientDivisor : (Nat.totient divisor : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.ne_of_gt (Nat.totient_pos.mpr hDivisor))
  field_simp

theorem sum_ideal_diagonal_terms_eq_eulerModel
    {level wModulus : ℕ} (hW : 0 < wModulus) :
    (∑ divisor ∈ wCoprimeSquarefreeDivisorSupport level wModulus,
        ((Nat.totient divisor : ℝ) / (divisor : ℝ) ^ 2) *
          (((wModulus * divisor : ℕ) : ℝ) /
            Nat.totient (wModulus * divisor)) ^ 2) =
      oneFormSelbergEulerModel level wModulus := by
  rw [oneFormSelbergEulerModel, coprimeSquarefreeTotientReciprocalSum,
    Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro divisor hDivisor
  have hData := mem_wCoprimeSquarefreeDivisorSupport.mp hDivisor
  exact ideal_diagonal_term_eq hW
    (mem_divisorSupport.mp hData.1).1 hData.2.2

lemma coprimeSquarefreeTotientReciprocalSum_nonnegative
    (level wModulus : ℕ) :
    0 ≤ coprimeSquarefreeTotientReciprocalSum level wModulus := by
  unfold coprimeSquarefreeTotientReciprocalSum
  positivity

lemma oneFormSelbergEulerModel_nonnegative
    (level wModulus : ℕ) :
    0 ≤ oneFormSelbergEulerModel level wModulus := by
  unfold oneFormSelbergEulerModel
  exact mul_nonneg (sq_nonneg _)
    (coprimeSquarefreeTotientReciprocalSum_nonnegative level wModulus)

theorem majorantNormalizer_mul_eulerModel
    {level wModulus : ℕ} (hW : 0 < wModulus) :
    majorantNormalizer wModulus level *
        oneFormSelbergEulerModel level wModulus =
      ((wModulus : ℝ) / Nat.totient wModulus) *
        (coprimeSquarefreeTotientReciprocalSum level wModulus /
          Real.log level) := by
  unfold majorantNormalizer oneFormSelbergEulerModel
  have hWReal : (wModulus : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hW.ne'
  have hTotientW : (Nat.totient wModulus : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.ne_of_gt (Nat.totient_pos.mpr hW))
  field_simp

end Submission.SieveSelbergEulerModel
