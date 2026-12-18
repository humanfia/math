import Mathlib
import ChallengeDeps
import Submission.Lib.CliffordRound
import Submission.Lib.CliffordRotations

/-! # Uniform bounds on the projected solutions and their tests -/

theorem Submission.Clifford.roundEnergy :
    ∀ k : ℕ, 2 ≤ k → ∀ Q : Submission.Lib.CliffordRound.Operator k,
      Submission.Lib.CliffordRound.Regular Q →
      ∃ M : ℕ → ℝ, ∀ᶠ a in nhdsWithin (0 : ℝ) (Set.Ioi 0), ∀ b : ℝ, |b| ≤ a →
        ∀ (n : ℕ) (u : Submission.Lib.CliffordRound.Fn k),
          Submission.Lib.CliffordRound.Projected Q a b n u →
          Submission.Lib.CliffordRound.Energy M u ∧
          ∀ v : Submission.Lib.CliffordRound.Fn k,
            Submission.Lib.CliffordRound.Test Q a b n u v →
            Submission.Lib.CliffordRound.Energy M v :=
  fun k _ => Submission.Lib.CliffordRotations.roundEnergy k
