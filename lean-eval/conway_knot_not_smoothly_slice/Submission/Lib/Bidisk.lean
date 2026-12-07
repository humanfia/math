import Mathlib
import ChallengeDeps

namespace Submission.Lib.Bidisk

open LeanEval.KnotTheory

/-- The prescribed values on the two faces extend across the bidisk in the punctured target. -/
def HasNonzeroFilling {E : Type*} [TopologicalSpace E] [Zero E]
    (f : (ℝ × ℝ) × (ℝ × ℝ) → E) : Prop :=
  ∃ F : (ℝ × ℝ) × (ℝ × ℝ) → E, ContinuousOn F (disk2 ×ˢ disk2) ∧
    (∀ z ∈ disk2 ×ˢ disk2, F z ≠ 0) ∧
    Set.EqOn F f ((circle1 ×ˢ disk2) ∪ (disk2 ×ˢ circle1))

end Submission.Lib.Bidisk
