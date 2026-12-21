/- Adapted from: here:o250
Session x0877; original source Submission/Obl/k4_horizontal_wide_interval_return/StateMasks.lean. -/
import Mathlib

namespace Submission.Lib.K4CommonFieldCore

open MeasureTheory Set
open scoped Classical
open scoped ENNReal

/-- Selecting whole state fibers preserves their original unnormalized
measures, including the measure of any measurable event within a fiber. -/
theorem restrict_whole_state_measure {Ω Q : Type*}
    [MeasurableSpace Ω] [MeasurableSpace Q] [MeasurableSingletonClass Q]
    (μ : Measure Ω) (state : Ω → Q) (hstate : Measurable state)
    (keep : Q → Prop) (q : Q) (E : Set Ω) (hE : MeasurableSet E) :
    (μ.restrict {p | keep (state p)}) {p | state p=q ∧ p ∈ E} =
      if keep q then μ {p | state p=q ∧ p ∈ E} else 0 := by
  have hm : MeasurableSet {p | state p=q ∧ p ∈ E} := by
    convert (hstate (measurableSet_singleton q)).inter hE using 1
    ext p
    simp
  rw [Measure.restrict_apply hm]
  by_cases hq : keep q
  · rw [ite_eq_left hq]
    congr 1
    apply inter_eq_left.mpr
    rintro p ⟨hp, _⟩
    simpa only [mem_ofPred_eq, hp] using hq
  · rw [ite_eq_right hq]
    convert measure_empty (μ := μ) using 2
    apply eq_empty_iff_forall_notMem.mpr
    rintro p ⟨⟨hp, _⟩, hk⟩
    exact hq (by simpa only [mem_ofPred_eq, hp] using hk)

/-- Conditional palette ceilings survive every selection determined by the
old state. No new palette pruning or mass renormalization is required. -/
theorem restrict_whole_state_palette {Ω Q : Type*}
    [MeasurableSpace Ω] [MeasurableSpace Q] [MeasurableSingletonClass Q]
    (μ : Measure Ω) (state : Ω → Q) (hstate : Measurable state)
    (keep : Q → Prop) (q : Q) (E : Set Ω) (hE : MeasurableSet E)
    (C p : ℝ≥0∞)
    (hcap : μ {ω | state ω=q ∧ ω ∈ E} ≤ C*μ {ω | state ω=q}*p) :
    (μ.restrict {ω | keep (state ω)}) {ω | state ω=q ∧ ω ∈ E} ≤
      C*(μ.restrict {ω | keep (state ω)}) {ω | state ω=q}*p := by
  have htotal := restrict_whole_state_measure μ state hstate keep q univ MeasurableSet.univ
  simp only [mem_univ, and_true] at htotal
  rw [restrict_whole_state_measure μ state hstate keep q E hE, htotal]
  by_cases hq : keep q
  · simpa only [ite_eq_left hq] using hcap
  · simp only [ite_eq_right hq, mul_zero, zero_mul, le_refl]

end Submission.Lib.K4CommonFieldCore
