import Submission.APFamilyRecursiveBound

namespace Submission.APFamilyContinuity

noncomputable section

open Submission.APFamilyRecursiveBound

theorem continuous_familyCountingBound_comp
    {α : Type*} [TopologicalSpace α]
    (rank stage : ℕ) {error capTolerance strongTolerance pairTolerance : α → ℝ}
    (hError : Continuous error) (hCapTolerance : Continuous capTolerance)
    (hStrongTolerance : Continuous strongTolerance)
    (hPairTolerance : Continuous pairTolerance) :
    Continuous (fun point => familyCountingBound rank (error point) (capTolerance point)
      (strongTolerance point) stage (pairTolerance point)) := by
  induction stage generalizing pairTolerance with
  | zero =>
      simp only [familyCountingBound]
      fun_prop
  | succ stage induction =>
      let comparisonCount := fun point => familyCountingBound rank (error point)
        (capTolerance point) (strongTolerance point) stage (pairTolerance point)
      have hComparison : Continuous comparisonCount := induction hPairTolerance
      let cappedPairTolerance := fun point => max (pairTolerance point)
        (capTolerance point + comparisonCount point)
      have hCappedPair : Continuous cappedPairTolerance := by
        dsimp only [cappedPairTolerance]
        fun_prop
      let cappedCount := fun point => familyCountingBound rank (error point)
        (capTolerance point) (strongTolerance point) stage (cappedPairTolerance point)
      have hCappedCount : Continuous cappedCount := induction hCappedPair
      simp only [familyCountingBound]
      change Continuous (fun point => pairTolerance point + Real.sqrt (2 *
        (((3 * error point + 2 * Real.sqrt (3 * error point)) + cappedCount point +
          2 * comparisonCount point + capTolerance point) +
            4 * strongTolerance point)))
      fun_prop

@[simp] theorem familyCountingBound_zero (rank stage : ℕ) :
    familyCountingBound rank 0 0 0 stage 0 = 0 := by
  induction stage with
  | zero => simp [familyCountingBound]
  | succ stage induction => simp [familyCountingBound, induction]

theorem exists_familyCountingScale_le (rank stage : ℕ) {tolerance : ℝ}
    (hTolerance : 0 < tolerance) :
    ∃ scale : ℝ, 0 < scale ∧ ∀ parameter : ℝ,
      0 ≤ parameter → parameter ≤ scale →
      familyCountingBound rank parameter parameter parameter stage parameter ≤ tolerance := by
  have hContinuous : Continuous (fun parameter : ℝ =>
      familyCountingBound rank parameter parameter parameter stage parameter) :=
    continuous_familyCountingBound_comp rank stage continuous_id continuous_id
      continuous_id continuous_id
  obtain ⟨delta, hDelta, hControl⟩ :=
    Metric.continuousAt_iff.mp hContinuous.continuousAt tolerance hTolerance
  refine ⟨delta / 2, by positivity, ?_⟩
  intro parameter hParameter hParameterScale
  have hDistance : dist parameter 0 < delta := by
    rw [Real.dist_eq, sub_zero, abs_of_nonneg hParameter]
    linarith
  have hOutput := hControl hDistance
  rw [familyCountingBound_zero] at hOutput
  have hOutputNonnegative : 0 ≤
      familyCountingBound rank parameter parameter parameter stage parameter :=
    familyCountingBound_nonnegative rank parameter parameter parameter
      stage parameter hParameter
  rw [Real.dist_eq, sub_zero, abs_of_nonneg hOutputNonnegative] at hOutput
  exact hOutput.le

end

end Submission.APFamilyContinuity
