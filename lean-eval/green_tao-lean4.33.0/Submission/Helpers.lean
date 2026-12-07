import Mathlib

namespace Submission.Helpers

def ContainsProgression (E : Finset ℕ) (N d : ℕ) : Prop :=
  ∃ a n : ℕ,
    1 ≤ n ∧
      a + d * n < N ∧
        ∀ j ∈ Finset.Icc 0 d, a + j * n ∈ E

def FinitarySzemeredi : Prop :=
  ∀ q d : ℕ,
    1 ≤ q →
      1 ≤ d →
        ∃ N : ℕ,
          1 ≤ N ∧
            ∀ E : Finset ℕ,
              E ⊆ Finset.range N →
                N ≤ q * E.card →
                  ContainsProgression E N d

end Submission.Helpers
