/-
Adapted from: here:o084
The finite conditioning identities follow local LOT o149 x0546,
commit7458a36, Chain/Conditioning.lean, on raw weights instead of packet
records. The original carrier and every observable remain unchanged.
-/
import Mathlib

namespace Submission.Lib.BR3PreparedPrecision.Conditioning

open scoped BigOperators

variable {Ω : Type*} [Fintype Ω]

noncomputable def eventWeight (p : Ω → ℝ) (A : Ω → Prop) [DecidablePred A] : ℝ :=
  ∑ ω, if A ω then p ω else 0

noncomputable def conditionWeight (p : Ω → ℝ) (A : Ω → Prop) [DecidablePred A] (ω : Ω) : ℝ :=
  if A ω then p ω / eventWeight p A else 0

/-- The second event's probability is measured under the selected law. -/
theorem eventWeight_condition (p : Ω → ℝ) (A B : Ω → Prop) [DecidablePred A] [DecidablePred B] :
    eventWeight (conditionWeight p A) B = eventWeight p (fun ω => A ω ∧ B ω) / eventWeight p A := by
  unfold eventWeight conditionWeight
  rw [Finset.sum_div]
  apply Finset.sum_congr rfl
  intro ω _
  by_cases hA : A ω <;> by_cases hB : B ω <;> simp [hA, hB, eventWeight]

/-- Nested conditioning is exactly conditioning on the intersection,
including every stochastic observable carried by the original sample. -/
theorem conditionWeight_twice (p : Ω → ℝ) (A B : Ω → Prop) [DecidablePred A] [DecidablePred B]
    (hA : eventWeight p A ≠ 0) (hAB : eventWeight p (fun ω => A ω ∧ B ω) ≠ 0) :
    conditionWeight (conditionWeight p A) B = conditionWeight p (fun ω => A ω ∧ B ω) := by
  funext ω
  change (if B ω then (if A ω then p ω / eventWeight p A else 0) /
      eventWeight (conditionWeight p A) B else 0) =
    (if A ω ∧ B ω then p ω / eventWeight p (fun ω => A ω ∧ B ω) else 0)
  rw [eventWeight_condition]
  by_cases hAω : A ω <;> by_cases hBω : B ω <;>
    simp only [hAω, hBω, ite_true, ite_false, and_self, and_true, and_false, zero_div]
  field_simp [hA, hAB]

/-- A fixed relative retention fraction remains fixed even when the
first numerical event has vanishing probability. This is the probability
to use for the selected law's subsequent score/deficit budget. -/
theorem relative_retention (p : Ω → ℝ) (A B : Ω → Prop) [DecidablePred A] [DecidablePred B]
    {z : ℝ} (hA : 0 < eventWeight p A)
    (hret : eventWeight p A * (1 - z) ≤ eventWeight p (fun ω => A ω ∧ B ω)) :
    1 - z ≤ eventWeight (conditionWeight p A) B := by
  rw [eventWeight_condition]
  exact (le_div_iff₀ hA).mpr (by simpa only [mul_comm] using hret)

end Submission.Lib.BR3PreparedPrecision.Conditioning
