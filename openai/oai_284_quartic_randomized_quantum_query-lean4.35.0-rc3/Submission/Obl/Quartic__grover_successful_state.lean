import Submission.Obl.Quartic__grover_successful_state.Core

set_option autoImplicit false

theorem Submission.Quartic.grover_successful_state : ∀ (n w c : ℕ) (A : QueryComplexity.QuantumAlgorithm n w c), ∃ a b : (Fin n → Bool) → ℕ → ℂ, (∀ x : Fin n → Bool, a x 0 = 1 ∧ b x 0 = 1 ∧ ∀ t : ℕ, a x (t + 1) = (1 - 2 * (A.acceptProb x : ℂ)) * a x t + 2 * (1 - (A.acceptProb x : ℂ)) * b x t ∧ b x (t + 1) = -2 * (A.acceptProb x : ℂ) * a x t + (1 - 2 * (A.acceptProb x : ℂ)) * b x t) ∧ ∀ t : ℕ, ∃ B : QueryComplexity.QuantumAlgorithm n w ((2 * t + 1) * c), ∀ (x : Fin n → Bool) (s : QueryComplexity.QBasis n w), A.accept s = true → Complex.normSq (B.finalState x s) = Complex.normSq (a x t) * Complex.normSq (A.finalState x s) := by
  intro n w c A
  let a := fun x t => (Submission.Obl.Quartic__grover_successful_state.groverCoefficients (A.acceptProb x) t).1
  let b := fun x t => (Submission.Obl.Quartic__grover_successful_state.groverCoefficients (A.acceptProb x) t).2
  refine ⟨a, b, ?_, ?_⟩
  · intro x
    exact ⟨rfl, rfl, fun t => ⟨rfl, rfl⟩⟩
  · intro t
    obtain ⟨q, B, hq, hB⟩ := Submission.Obl.Quartic__grover_successful_state.exists_fixed_amplification A t
    subst q
    refine ⟨B, ?_⟩
    intro x s hs
    simpa only [hs, ↓reduceIte, a] using hB x s
