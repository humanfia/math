import Submission.MeasureReduction

open MeasureTheory
open scoped ENNReal

namespace Submission

open Helpers

theorem furstenberg_measure_recurrence {Ω : Type*}
    [MeasurableSpace Ω] (μ : MeasureTheory.Measure Ω)
    [MeasureTheory.IsProbabilityMeasure μ]
    {T : Ω → Ω} (_hT : MeasureTheory.MeasurePreserving T μ μ)
    {A : Set Ω} (_hA : MeasurableSet A) (_h0 : 0 < μ A)
    (d : ℕ) (_hd : 1 ≤ d) :
    ∃ n : ℕ, 1 ≤ n ∧
      0 < μ (A ∩ ⋂ j ∈ Finset.Icc 1 d, T^[j * n] ⁻¹' A) := by
  obtain ⟨q, hqInverse⟩ := ENNReal.exists_inv_nat_lt _h0.ne'
  have hq : 1 ≤ q := by
    by_contra hq
    have hqZero : q = 0 := by omega
    subst q
    simp at hqInverse
  obtain ⟨N, hN, hSzemeredi⟩ := finitarySzemeredi q d hq _hd
  have hgoodPositive : 0 < μ (denseOrbitPoints T A q N) :=
    positiveMeasure_denseOrbitPoints _hT _hA hq hN hqInverse
  have hcover : denseOrbitPoints T A q N ⊆
      ⋃ pair ∈ admissibleProgressions N d,
        progressionEvent T A d pair.1 pair.2 :=
    denseOrbitPoints_subset_progressionEvents hSzemeredi _hd
  obtain ⟨pair, hpair, heventPositive⟩ :=
    exists_positiveMeasure_progressionEvent hgoodPositive hcover
  have hn : 1 ≤ pair.2 :=
    (Finset.mem_filter.mp hpair).2.1
  refine ⟨pair.2, hn, ?_⟩
  have htargetMeasurable :=
    measurableSet_recurrenceEvent _hT _hA d pair.2
  rw [progressionEvent_eq_preimage_recurrenceEvent] at heventPositive
  rw [(_hT.iterate pair.1).measure_preimage
    htargetMeasurable.nullMeasurableSet] at heventPositive
  simpa only [recurrenceEvent] using heventPositive

end Submission
