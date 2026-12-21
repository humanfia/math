-- Adapted from o232 (k4_finite_positive_prepared_models), session branches merged: x0891 1eea2098, x0807 96b53fe0, x0812 ed32fd12, x0923 e804508c; namespace and module path renamed to k4_finite_affine_parent_sources.
import Submission.Obl.k4_finite_affine_parent_sources.ModelMeasures

namespace Submission.Obl.k4_finite_affine_parent_sources

open MeasureTheory Set

/-- Conditioning the original finite E-world law on a subset of E is
exactly conditioning the untruncated original incidence measure there. -/
theorem nuE_restrict_of_subset {Ω : Type} [MeasurableSpace Ω]
    (μ : Measure Ω) {E R : Set Ω} (hR : MeasurableSet R) (hRE : R ⊆ E) :
    nuE (μ.restrict E) R = nuE μ R := by
  unfold nuE
  rw [Measure.restrict_apply hR, inter_eq_left.mpr hRE,
    Measure.restrict_restrict_of_subset hRE]

theorem nuE_eq_cond {Ω : Type} [MeasurableSpace Ω] (μ : Measure Ω) (R : Set Ω) :
    nuE μ R = ProbabilityTheory.cond μ R := rfl

end Submission.Obl.k4_finite_affine_parent_sources
