import Submission.Obl.Root.LipschitzChangeVariables
import Submission.Obl.Entropy__transport_covariance_completion.GaussianDensity

/-!
# Density identity for Lipschitz transport

A Lipschitz homeomorphism transporting one density to another satisfies the
Jacobian identity almost everywhere, with no continuous-derivative assumption.
-/

open MeasureTheory Set
open scoped Topology ENNReal NNReal

namespace Submission.Obl.Root.LipschitzChangeVariables

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

lemma measurable_abs_jacobian (F : E → E) : Measurable (fun x => |(fderiv ℝ F x).det|) :=
  (ContinuousLinearMap.continuous_det.measurable.comp (measurable_fderiv ℝ F)).abs

/-- Extended-valued densities satisfy the Jacobian identity under Lipschitz
homeomorphisms. -/
theorem density_eq_jacobian_mul (F : E ≃ₜ E) {K : ℝ≥0} (hF : LipschitzWith K F)
    (μ : Measure E) [μ.IsAddHaarMeasure] {f g : E → ℝ≥0∞}
    (hf : Measurable f) (hg : Measurable g)
    (hlaw : Measure.map F (μ.withDensity f) = μ.withDensity g) :
    f =ᵐ[μ] fun x => ENNReal.ofReal |(fderiv ℝ F x).det| * g (F x) := by
  let j : E → ℝ≥0∞ := fun x => ENNReal.ofReal |(fderiv ℝ F x).det|
  have hj : Measurable j := (measurable_abs_jacobian F).ennreal_ofReal
  have hcomp : Measurable (g ∘ F) := hg.comp F.continuous.measurable
  apply (withDensity_eq_iff_of_sigmaFinite hf.aemeasurable
    (hj.mul hcomp).aemeasurable).mp
  apply F.toMeasurableEquiv.measurableEmbedding.map_injective
  change Measure.map F (μ.withDensity f) = Measure.map F (μ.withDensity (j * (g ∘ F)))
  rw [withDensity_mul μ hj hcomp]
  change Measure.map F (μ.withDensity f) =
    Measure.map F ((μ.withDensity j).withDensity (fun x => g (F x)))
  rw [
    Submission.Obl.Entropy__transport_covariance_completion.map_withDensity_comp
      F.continuous.measurable hg,
    show Measure.map F (μ.withDensity j) = μ from map_jacobian_withDensity F hF μ]
  exact hlaw

/-- Real nonnegative densities satisfy the usual multiplicative Jacobian identity. -/
theorem real_density_eq_jacobian_mul (F : E ≃ₜ E) {K : ℝ≥0} (hF : LipschitzWith K F)
    (μ : Measure E) [μ.IsAddHaarMeasure] {f g : E → ℝ}
    (hf : Measurable f) (hg : Measurable g) (hf0 : ∀ x, 0 ≤ f x) (hg0 : ∀ x, 0 ≤ g x)
    (hlaw : Measure.map F (μ.withDensity (fun x => ENNReal.ofReal (f x))) =
      μ.withDensity (fun x => ENNReal.ofReal (g x))) :
    f =ᵐ[μ] fun x => |(fderiv ℝ F x).det| * g (F x) := by
  filter_upwards [density_eq_jacobian_mul F hF μ hf.ennreal_ofReal hg.ennreal_ofReal hlaw]
    with x hx
  have hh := congrArg ENNReal.toReal hx
  simpa only [ENNReal.toReal_mul, ENNReal.toReal_ofReal (hf0 x),
    ENNReal.toReal_ofReal (hg0 (F x)), ENNReal.toReal_ofReal (abs_nonneg _)] using hh

/-- Positive transported densities give the logarithmic Jacobian identity. -/
theorem log_density_eq_log_jacobian_add (F : E ≃ₜ E) {K : ℝ≥0} (hF : LipschitzWith K F)
    (μ : Measure E) [μ.IsAddHaarMeasure] {f g : E → ℝ}
    (hf : Measurable f) (hg : Measurable g) (hf0 : ∀ x, 0 < f x) (hg0 : ∀ x, 0 < g x)
    (hlaw : Measure.map F (μ.withDensity (fun x => ENNReal.ofReal (f x))) =
      μ.withDensity (fun x => ENNReal.ofReal (g x))) :
    ∀ᵐ x ∂μ, 0 < |(fderiv ℝ F x).det| ∧
      Real.log (f x) = Real.log |(fderiv ℝ F x).det| + Real.log (g (F x)) := by
  filter_upwards [real_density_eq_jacobian_mul F hF μ hf hg
    (fun x => (hf0 x).le) (fun x => (hg0 x).le) hlaw] with x hx
  have hj : 0 < |(fderiv ℝ F x).det| := by
    have hp : 0 < |(fderiv ℝ F x).det| * g (F x) := hx ▸ hf0 x
    exact (mul_pos_iff_of_pos_right (hg0 (F x))).mp hp
  refine ⟨hj, ?_⟩
  rw [hx, Real.log_mul hj.ne' (hg0 (F x)).ne']

end Submission.Obl.Root.LipschitzChangeVariables
