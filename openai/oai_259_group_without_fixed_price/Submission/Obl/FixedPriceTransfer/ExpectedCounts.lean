import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.Data.Set.Card
import Mathlib.Algebra.BigOperators.Ring.Finset

namespace Submission.Obl.FixedPriceTransfer

open MeasureTheory Set
open scoped BigOperators

variable {Z V : Type*} [MeasurableSpace Z] [Fintype V]

/-- Count an event at each of finitely many sources by summing its indicators. -/
theorem sum_indicator_one_eq_ncard (E : V → Set Z) (z : Z) :
    (∑ v, (E v).indicator (fun _ => (1 : ℝ)) z) =
      (Set.ncard {v : V | z ∈ E v} : ℝ) := by
  classical
  simp [Set.indicator_apply, Set.ncard_eq_toFinset_card']

/-- Integrating a source count gives the sum of the source probabilities. -/
theorem integral_ncard_events (μ : Measure Z) [IsFiniteMeasure μ]
    (E : V → Set Z) (hE : ∀ v, MeasurableSet (E v)) :
    (∫ z, (Set.ncard {v : V | z ∈ E v} : ℝ) ∂μ) = ∑ v, μ.real (E v) := by
  simp_rw [← sum_indicator_one_eq_ncard E]
  rw [integral_finsetSum]
  · exact Finset.sum_congr rfl (fun v _ => integral_indicator_one (hE v))
  · intro v _
    exact (integrable_const (1 : ℝ)).indicator (hE v)

/-- A lower bound valid for every labeling also bounds the expected source count. -/
theorem le_sum_measureReal_of_le_ncard (μ : Measure Z) [IsProbabilityMeasure μ]
    (E : V → Set Z) (hE : ∀ v, MeasurableSet (E v)) (r : ℝ)
    (hbound : ∀ z, r ≤ (Set.ncard {v : V | z ∈ E v} : ℝ)) :
    r ≤ ∑ v, μ.real (E v) := by
  have hInt : Integrable (fun z => (Set.ncard {v : V | z ∈ E v} : ℝ)) μ := by
    simp_rw [← sum_indicator_one_eq_ncard E]
    exact integrable_finsetSum _ (fun v _ => (integrable_const (1 : ℝ)).indicator (hE v))
  calc
    r = ∫ _, r ∂μ := by simp
    _ ≤ ∫ z, (Set.ncard {v : V | z ∈ E v} : ℝ) ∂μ :=
      integral_mono (integrable_const r) hInt hbound
    _ = _ := integral_ncard_events μ E hE

/-- The count of finitely many measurable events is integrable in a finite measure. -/
theorem integrable_ncard_events (μ : Measure Z) [IsFiniteMeasure μ]
    (E : V → Set Z) (hE : ∀ v, MeasurableSet (E v)) :
    Integrable (fun z => (Set.ncard {v : V | z ∈ E v} : ℝ)) μ := by
  simp_rw [← sum_indicator_one_eq_ncard E]
  exact integrable_finsetSum _ (fun v _ => (integrable_const (1 : ℝ)).indicator (hE v))

/-- Integrate an aggregate count of paid events and an exceptional event. -/
theorem le_sum_measureReal_of_le_sum_ncard {I : Type*} [Fintype I]
    (μ : Measure Z) [IsProbabilityMeasure μ]
    (E : I → V → Set Z) (hE : ∀ i v, MeasurableSet (E i v))
    (B : V → Set Z) (hB : ∀ v, MeasurableSet (B v)) (r : ℝ)
    (hbound : ∀ z, r ≤
      (∑ i, (Set.ncard {v : V | z ∈ E i v} : ℝ)) + (Set.ncard {v : V | z ∈ B v} : ℝ)) :
    r ≤ (∑ i, ∑ v, μ.real (E i v)) + ∑ v, μ.real (B v) := by
  have hintE i := integrable_ncard_events μ (E i) (hE i)
  have hintB := integrable_ncard_events μ B hB
  calc
    r = ∫ _, r ∂μ := by simp
    _ ≤ ∫ z, ((∑ i, (Set.ncard {v : V | z ∈ E i v} : ℝ)) +
        (Set.ncard {v : V | z ∈ B v} : ℝ)) ∂μ :=
      integral_mono (integrable_const r)
        ((integrable_finsetSum _ (fun i _ => hintE i)).add hintB) hbound
    _ = _ := by
      rw [integral_add (integrable_finsetSum _ (fun i _ => hintE i)) hintB,
        integral_finsetSum _ (fun i _ => hintE i), integral_ncard_events μ B hB]
      congr 1
      exact Finset.sum_congr rfl (fun i _ => integral_ncard_events μ (E i) (hE i))

end Submission.Obl.FixedPriceTransfer
