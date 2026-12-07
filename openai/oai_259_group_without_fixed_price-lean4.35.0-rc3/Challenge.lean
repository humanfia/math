import ChallengeDeps

open FixedPrice MeasureTheory

/-- Main theorem (Theorem 1.1 of "A group without fixed price"), existence form: there is a
finitely generated (countable) group `Γ` with two essentially free probability-measure-preserving
actions on standard Borel probability spaces whose costs differ. This answers Gaboriau's
fixed-price problem negatively. -/
theorem main_theorem :
    ∃ (Γ : Type) (_ : Group Γ) (_ : Countable Γ), Group.FG Γ ∧
      ∃ (X : Type) (_ : MeasurableSpace X) (_ : StandardBorelSpace X)
        (μ : Measure X) (_ : IsProbabilityMeasure μ) (_ : MulAction Γ X)
        (Y : Type) (_ : MeasurableSpace Y) (_ : StandardBorelSpace Y)
        (ν : Measure Y) (_ : IsProbabilityMeasure ν) (_ : MulAction Γ Y),
        IsPMPAction Γ μ ∧ IsEssentiallyFree Γ μ ∧
        IsPMPAction Γ ν ∧ IsEssentiallyFree Γ ν ∧
        actionCost Γ μ ≠ actionCost Γ ν := by
  sorry
