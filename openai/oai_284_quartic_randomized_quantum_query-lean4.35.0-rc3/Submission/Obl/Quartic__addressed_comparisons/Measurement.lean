import Submission.Obl.Quartic__addressed_comparisons.Probability

set_option autoImplicit false

namespace Submission.Obl.Quartic__addressed_comparisons

/-- The two Boolean outcome masses of a normalized finite state. -/
theorem boolean_outcome_mass {α : Type*} [Fintype α]
    (v : α → ℂ) (accept : α → Bool) (hnorm : (∑ z, Complex.normSq (v z)) = 1)
    (b : Bool) :
    (∑ z, if accept z = b then Complex.normSq (v z) else 0) =
      if b then (∑ z, if accept z then Complex.normSq (v z) else 0)
      else 1 - (∑ z, if accept z then Complex.normSq (v z) else 0) := by
  cases b
  · simp only [Bool.false_eq_true, ↓reduceIte]
    have hsum : (∑ z, if accept z = false then Complex.normSq (v z) else 0) +
        (∑ z, if accept z then Complex.normSq (v z) else 0) = 1 := by
      rw [← Finset.sum_add_distrib, ← hnorm]
      apply Finset.sum_congr rfl
      intro z _
      cases accept z <;> simp
    linarith
  · simp

/-- Probability bounds following just from normalization, without a model-specific lemma. -/
theorem acceptance_bounds {n w q : ℕ} (A : QueryComplexity.QuantumAlgorithm n w q)
    (x : Fin n → Bool) (hnorm : (∑ z, Complex.normSq (A.finalState x z)) = 1) :
    0 ≤ A.acceptProb x ∧ A.acceptProb x ≤ 1 := by
  constructor
  · unfold QueryComplexity.QuantumAlgorithm.acceptProb
    apply Finset.sum_nonneg
    intro z _
    split
    · exact Complex.normSq_nonneg _
    · exact le_rfl
  · rw [← hnorm]
    apply Finset.sum_le_sum
    intro z _
    split <;> simp [Complex.normSq_nonneg]

/-- Regroup a finite weighted sum by any finite retained label. -/
theorem sum_by_output {α β : Type*} [Fintype α] [Fintype β] [DecidableEq β]
    (w : α → ℝ) (out : α → β) (f : β → ℝ) :
    (∑ z, w z * f (out z)) = ∑ v, (∑ z, if out z = v then w z else 0) * f v := by
  classical
  simp only [Finset.sum_mul]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro z _
  simp

/-- Regroup the accepting probability of a classical continuation by its retained label. -/
theorem continuation_by_output {α β : Type*} [Fintype α] [Fintype β] [DecidableEq β]
    (w : α → ℝ) (out : α → β) (f : β → Bool) :
    (∑ z, if f (out z) then w z else 0) =
      ∑ v, if f v then (∑ z, if out z = v then w z else 0) else 0 := by
  have h := sum_by_output w out (fun v => if f v then (1 : ℝ) else 0)
  simpa only [mul_ite, mul_one, mul_zero] using h

end Submission.Obl.Quartic__addressed_comparisons
