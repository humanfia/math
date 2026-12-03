/-
Adapted from: here:o001
Checked workspace proofs by sessions x0011, x0018 and x0021.
-/

import Submission.Lib.ForrelationSupport.Definitions
import Submission.Lib.ForrelationSupport.Restriction

namespace Submission.Lib.ForrelationSupport

theorem coefficientLevel_eq_fourierLevel (n ell : ℕ) (f : (Fin n → Bool) → ℝ) :
    coefficientLevel ell f = fourierLevel n ell f := by
  simp only [coefficientLevel, fourierLevel, cubeCoefficient_eq, Fintype.card_fin, bitSign]

theorem derivativeLevel_le_fourierLevel_restrictions (n ell : ℕ)
    (f : (Fin n → Bool) → ℝ) (y : Fin n → ℝ) (hy : ∀ i, |y i| ≤ 1 / 2)
    (B : ℝ) (hB : ∀ rho : Fin n → Option Bool,
      fourierLevel n ell (fun a => f (restrictInput rho a)) ≤ B) :
    derivativeLevel ell f y ≤ (2 : ℝ) ^ ell * B := by
  apply derivativeLevel_le_of_restrictions ell f y hy B
  intro rho
  rw [coefficientLevel_eq_fourierLevel]
  exact hB rho

end Submission.Lib.ForrelationSupport
