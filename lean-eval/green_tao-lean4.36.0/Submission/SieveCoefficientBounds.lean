import Submission.SieveEulerLocalProduct

open scoped BigOperators ArithmeticFunction.Moebius

namespace Submission.SieveCoefficientBounds

open Finset
open Submission.SieveEffective
open Submission.SieveExpansion

lemma sieveCoefficient_log_sub
    {level divisor : ℕ} (hDivisor : divisor ∈ divisorSupport level) :
    sieveCoefficient level divisor =
      (ArithmeticFunction.moebius divisor : ℝ) *
        (Real.log level - Real.log divisor) := by
  unfold sieveCoefficient
  rw [Real.log_div]
  · have hBounds := mem_divisorSupport.mp hDivisor
    exact_mod_cast (show level ≠ 0 by omega)
  · exact_mod_cast (ne_of_gt (mem_divisorSupport.mp hDivisor).1)

lemma abs_sieveCoefficient_le_log
    {level divisor : ℕ} (hLevel : 2 ≤ level)
    (hDivisor : divisor ∈ divisorSupport level) :
    |sieveCoefficient level divisor| ≤ Real.log level := by
  obtain ⟨hDivisorOne, hDivisorLevel⟩ := mem_divisorSupport.mp hDivisor
  have hDivisorPositive : (0 : ℝ) < divisor := by exact_mod_cast hDivisorOne
  have hLevelPositive : (0 : ℝ) < level := by positivity
  have hLogDivisorNonnegative : 0 ≤ Real.log divisor :=
    Real.log_nonneg (by exact_mod_cast hDivisorOne)
  have hLogOrder : Real.log divisor ≤ Real.log level :=
    Real.log_le_log hDivisorPositive (by exact_mod_cast hDivisorLevel)
  have hLogLevelNonnegative : 0 ≤ Real.log level :=
    Real.log_nonneg (by exact_mod_cast (show 1 ≤ level by omega))
  have hMoebius : |(ArithmeticFunction.moebius divisor : ℝ)| ≤ 1 := by
    exact_mod_cast ArithmeticFunction.abs_moebius_le_one (n := divisor)
  rw [sieveCoefficient_log_sub hDivisor, abs_mul,
    abs_of_nonneg (sub_nonneg.mpr hLogOrder)]
  calc
    |(ArithmeticFunction.moebius divisor : ℝ)| *
          (Real.log level - Real.log divisor) ≤
        1 * (Real.log level - Real.log divisor) :=
      mul_le_mul_of_nonneg_right hMoebius (sub_nonneg.mpr hLogOrder)
    _ ≤ Real.log level := by linarith

lemma abs_divisorPairCoefficient_le_log_sq
    {level : ℕ} (hLevel : 2 ≤ level) {pair : ℕ × ℕ}
    (hPair : pair ∈ divisorPairSupport level) :
    |divisorPairCoefficient level pair| ≤ Real.log level ^ 2 := by
  obtain ⟨hFirst, hSecond⟩ := Finset.mem_product.mp hPair
  unfold divisorPairCoefficient
  rw [abs_mul, sq]
  exact mul_le_mul (abs_sieveCoefficient_le_log hLevel hFirst)
    (abs_sieveCoefficient_le_log hLevel hSecond) (abs_nonneg _)
    (Real.log_nonneg (by exact_mod_cast (show 1 ≤ level by omega)))

theorem abs_assignmentCoefficient_le_log_pow
    {level forms : ℕ} (hLevel : 2 ≤ level)
    {assignment : Fin forms → ℕ × ℕ}
    (hAssignment : assignment ∈ divisorAssignments level forms) :
    |assignmentCoefficient level assignment| ≤ Real.log level ^ (2 * forms) := by
  unfold assignmentCoefficient
  rw [Finset.abs_prod]
  calc
    (∏ index, |divisorPairCoefficient level (assignment index)|) ≤
        ∏ _index : Fin forms, Real.log level ^ 2 := by
      apply Finset.prod_le_prod₀
      · intro index hIndex
        exact abs_nonneg _
      · intro index hIndex
        apply abs_divisorPairCoefficient_le_log_sq hLevel
        exact Fintype.mem_piFinset.mp hAssignment index
    _ = Real.log level ^ (2 * forms) := by
      simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
      rw [← pow_mul]

theorem abs_squarefreeAssignmentSum_le
    {level forms : ℕ} (hLevel : 2 ≤ level)
    (body : (Fin forms → ℕ × ℕ) → ℝ)
    (hBodyNonnegative : ∀ assignment, 0 ≤ body assignment)
    (hBodyLeOne : ∀ assignment, body assignment ≤ 1) :
    |∑ assignment ∈ squarefreeDivisorAssignments level forms,
        assignmentCoefficient level assignment * body assignment| ≤
      (squarefreeDivisorAssignments level forms).card *
        Real.log level ^ (2 * forms) := by
  calc
    |∑ assignment ∈ squarefreeDivisorAssignments level forms,
        assignmentCoefficient level assignment * body assignment| ≤
        ∑ assignment ∈ squarefreeDivisorAssignments level forms,
          |assignmentCoefficient level assignment * body assignment| :=
      Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _assignment ∈ squarefreeDivisorAssignments level forms,
          Real.log level ^ (2 * forms) := by
      apply Finset.sum_le_sum
      intro assignment hAssignment
      rw [abs_mul, abs_of_nonneg (hBodyNonnegative assignment)]
      calc
        |assignmentCoefficient level assignment| * body assignment ≤
            Real.log level ^ (2 * forms) * body assignment :=
          mul_le_mul_of_nonneg_right
            (abs_assignmentCoefficient_le_log_pow hLevel
              (mem_squarefreeDivisorAssignments.mp hAssignment).1)
            (hBodyNonnegative assignment)
        _ ≤ Real.log level ^ (2 * forms) * 1 :=
          mul_le_mul_of_nonneg_left (hBodyLeOne assignment) (by positivity)
        _ = Real.log level ^ (2 * forms) := by ring
    _ = (squarefreeDivisorAssignments level forms).card *
          Real.log level ^ (2 * forms) := by simp

end Submission.SieveCoefficientBounds
