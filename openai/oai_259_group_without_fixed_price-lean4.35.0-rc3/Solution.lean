import ChallengeDeps
import Submission

open FixedPrice MeasureTheory

theorem main_theorem :
    ∃ (Γ : Type) (_ : Group Γ) (_ : Countable Γ), Group.FG Γ ∧
      ∃ (X : Type) (_ : MeasurableSpace X) (_ : StandardBorelSpace X)
        (μ : Measure X) (_ : IsProbabilityMeasure μ) (_ : MulAction Γ X)
        (Y : Type) (_ : MeasurableSpace Y) (_ : StandardBorelSpace Y)
        (ν : Measure Y) (_ : IsProbabilityMeasure ν) (_ : MulAction Γ Y),
        IsPMPAction Γ μ ∧ IsEssentiallyFree Γ μ ∧
        IsPMPAction Γ ν ∧ IsEssentiallyFree Γ ν ∧
        actionCost Γ μ ≠ actionCost Γ ν := by
  exact Submission.main_theorem
