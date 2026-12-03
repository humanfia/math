import Submission.Obl.E197__dyadic_component_averaging_rigidity.ComponentSections

open MeasureTheory

theorem Submission.E197.dyadic_component_averaging_rigidity : ∀ (X : Submission.Lib.RankedDilation.System) (H : MeasureTheory.Measure Submission.Lib.RankedDilation.Phase) (F : Submission.Lib.ResidueMeans.BandFamily X) (w : X.states × ℝ × Submission.Lib.RankedDilation.Phase → ℝ), MeasureTheory.IsFiniteMeasure H → MeasureTheory.MeasurePreserving X.step (X.invariant : MeasureTheory.Measure X.states) (X.invariant : MeasureTheory.Measure X.states) → Submission.Lib.ResidueMeans.BandFamily.Covariant F H → Submission.Lib.ResidueMeans.WeightCovariant X H w → Measurable w → (∀ v, w v ∈ Set.Icc 0 1) → (∀ᵐ P ∂(X.invariant : MeasureTheory.Measure X.states), ∀ᵐ s ∂H, (fun O : Set ℝ ↦ Submission.Lib.ResidueMeans.BoundedComponents O ∧ Submission.Lib.ResidueMeans.StrictComponentMeans O (fun x ↦ w (P,x,s)) ∧ ∀ᵐ x ∂ProbabilityTheory.expMeasure 1, x ∉ O → w (P,x,s) ≤ 1/2) (Submission.Lib.ResidueMeans.BandFamily.region F P s)) → (∀ᵐ s ∂H, Submission.Lib.ResidueMeans.bandMean X w s ≤ 1/2) ∧ ∀ᵐ P ∂(X.invariant : MeasureTheory.Measure X.states), ∀ᵐ s ∂H, Submission.Lib.ResidueMeans.bandMean X w s = 1/2 → ∀ᵐ x ∂ProbabilityTheory.expMeasure 1, x ∉ Submission.Lib.ResidueMeans.BandFamily.region F P s ∧ w (P,x,s) = 1/2 := by
  intro X H F w hH hstep hF hW hw h01 hs
  let : IsFiniteMeasure H := hH
  exact Submission.Obl.E197__dyadic_component_averaging_rigidity.dyadic_component_averaging
    H F w hstep hF hW hw h01 hs
