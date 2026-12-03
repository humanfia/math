import Submission.Obl.Root.MeasuredSpectralExpectation

/-! Integrability and essential boundedness of continuous spectral observations. -/

open MeasureTheory
open scoped Matrix.Norms.L2Operator

namespace Submission.Obl.Root.MeasuredSpectralIntegrability

variable {Ω ι : Type*} [MeasurableSpace Ω] [Fintype ι] [DecidableEq ι]
local notation "Mat" => Matrix ι ι ℝ

/-- A continuous spectral function is integrable on a common compact spectrum,
for any finite measure and merely ae measurable Hermitian field. -/
theorem integrable_cfc {μ : Measure Ω} [IsFiniteMeasure μ] {A : Ω → Mat}
    {a b : ℝ} {f : ℝ → ℝ} (hAm : AEStronglyMeasurable A μ)
    (hf : ContinuousOn f (Set.Icc a b))
    (hA : ∀ᵐ x ∂μ, (A x).IsHermitian ∧ spectrum ℝ (A x) ⊆ Set.Icc a b) :
    Integrable (fun x => cfc f (A x)) μ := by
  obtain ⟨R,hR⟩ := isCompact_Icc.exists_bound_of_continuousOn hf
  apply Integrable.of_bound (MeasuredSpectralExpectation.aestronglyMeasurable_cfc hAm hf hA) (max R 0)
  filter_upwards [hA] with x hx
  exact norm_cfc_le (le_max_right _ _) (fun t ht => (hR t (hx.2 ht)).trans (le_max_left _ _))

end Submission.Obl.Root.MeasuredSpectralIntegrability
