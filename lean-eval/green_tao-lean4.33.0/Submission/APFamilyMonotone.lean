import Submission.APFamilyContinuity

namespace Submission.APFamilyMonotone

noncomputable section

open Submission.APFamilyRecursiveBound
open Submission.APFamilyContinuity

theorem familyCountingBound_mono (rank stage : ℕ)
    {error₁ error₂ capTolerance₁ capTolerance₂ strongTolerance₁ strongTolerance₂
      pairTolerance₁ pairTolerance₂ : ℝ}
    (hError : error₁ ≤ error₂) (hCapTolerance : capTolerance₁ ≤ capTolerance₂)
    (hStrongTolerance : strongTolerance₁ ≤ strongTolerance₂)
    (hPairTolerance : pairTolerance₁ ≤ pairTolerance₂) :
    familyCountingBound rank error₁ capTolerance₁ strongTolerance₁
        stage pairTolerance₁ ≤
      familyCountingBound rank error₂ capTolerance₂ strongTolerance₂
        stage pairTolerance₂ := by
  induction stage generalizing pairTolerance₁ pairTolerance₂ with
  | zero =>
      simp only [familyCountingBound]
      exact mul_le_mul_of_nonneg_left hPairTolerance (by positivity)
  | succ stage induction =>
      let comparisonCount₁ := familyCountingBound rank error₁ capTolerance₁
        strongTolerance₁ stage pairTolerance₁
      let comparisonCount₂ := familyCountingBound rank error₂ capTolerance₂
        strongTolerance₂ stage pairTolerance₂
      have hComparison : comparisonCount₁ ≤ comparisonCount₂ :=
        induction hPairTolerance
      let cappedPair₁ := max pairTolerance₁ (capTolerance₁ + comparisonCount₁)
      let cappedPair₂ := max pairTolerance₂ (capTolerance₂ + comparisonCount₂)
      have hCappedPair : cappedPair₁ ≤ cappedPair₂ :=
        max_le_max hPairTolerance (add_le_add hCapTolerance hComparison)
      let cappedCount₁ := familyCountingBound rank error₁ capTolerance₁
        strongTolerance₁ stage cappedPair₁
      let cappedCount₂ := familyCountingBound rank error₂ capTolerance₂
        strongTolerance₂ stage cappedPair₂
      have hCappedCount : cappedCount₁ ≤ cappedCount₂ := induction hCappedPair
      simp only [familyCountingBound]
      apply add_le_add hPairTolerance
      apply Real.sqrt_le_sqrt
      dsimp only [comparisonCount₁, comparisonCount₂, cappedPair₁, cappedPair₂,
        cappedCount₁, cappedCount₂] at hComparison hCappedCount ⊢
      gcongr

theorem exists_familyCountingBox_le (rank stage : ℕ) {tolerance : ℝ}
    (hTolerance : 0 < tolerance) :
    ∃ scale : ℝ, 0 < scale ∧
      ∀ error capTolerance strongTolerance pairTolerance : ℝ,
        error ≤ scale → capTolerance ≤ scale → strongTolerance ≤ scale →
        pairTolerance ≤ scale →
        familyCountingBound rank error capTolerance strongTolerance
          stage pairTolerance ≤ tolerance := by
  obtain ⟨scale, hScale, hDiagonal⟩ :=
    exists_familyCountingScale_le rank stage hTolerance
  refine ⟨scale, hScale, ?_⟩
  intro error capTolerance strongTolerance pairTolerance
    hError hCapTolerance hStrongTolerance hPairTolerance
  exact (familyCountingBound_mono rank stage hError hCapTolerance
    hStrongTolerance hPairTolerance).trans
      (hDiagonal scale hScale.le le_rfl)

end

end Submission.APFamilyMonotone
