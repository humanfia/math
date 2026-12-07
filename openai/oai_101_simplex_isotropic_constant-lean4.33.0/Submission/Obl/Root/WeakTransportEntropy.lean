import Submission.Obl.Root.LipschitzDensity
import Submission.Obl.Entropy__transport_covariance_completion.Spectral

open MeasureTheory ProbabilityTheory Set
open scoped BigOperators Matrix NNReal

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace Submission.Obl.Root.WeakTransportEntropy

open Submission.Obl.Entropy__transport_covariance_completion

variable {m : ℕ}
local notation "E" => EuclideanSpace ℝ (Fin m)
local notation "Mat" => Matrix (Fin m) (Fin m) ℝ
local notation "γ" => stdGaussian E

/-- An almost-everywhere logarithmic density relation suffices to integrate
entropy; the transport need only be measurable. -/
theorem entropy_of_log_density_relation {F : E → E} (hF : Measurable F)
    {f ℓ : E → ℝ} (hfm : Measurable f) (hf0 : ∀ x, 0 ≤ f x)
    (hfent : Integrable (fun x => f x * Real.log (f x)) volume)
    (hlaw : Measure.map F γ = volume.withDensity (fun x => ENNReal.ofReal (f x)))
    (hrel : ∀ᵐ x ∂γ, ℓ x = Real.log (gaussianDensity x) - Real.log (f (F x))) :
    Integrable ℓ γ ∧
      (∫ x, f x * Real.log (f x)) =
        -(m : ℝ) * Real.log (2 * Real.pi) / 2 - (m : ℝ) / 2 - ∫ x, ℓ x ∂γ := by
  have hfNN : AEMeasurable (fun x => (f x).toNNReal) volume :=
    measurable_real_toNNReal.comp_aemeasurable hfm.aemeasurable
  have hlog : Integrable (fun x => Real.log (f x))
      (volume.withDensity (fun x => ENNReal.ofReal (f x))) := by
    apply (integrable_withDensity_iff_integrable_smul₀ hfNN).mpr
    simpa only [NNReal.smul_def, Real.coe_toNNReal _ (hf0 _), smul_eq_mul] using hfent
  have hlogmap : Integrable (fun x => Real.log (f x)) (Measure.map F γ) := hlaw ▸ hlog
  have hlogcomp := hlogmap.comp_measurable hF
  have hi : Integrable ℓ γ := by
    apply ((integrable_log_gaussianDensity m).sub hlogcomp).congr
    filter_upwards [hrel] with x hx
    exact hx.symm
  have hint : (∫ x, f x * Real.log (f x)) = ∫ x, Real.log (f (F x)) ∂γ := by
    have hh := integral_map hF.aemeasurable hlogmap.aestronglyMeasurable
    rw [hlaw, integral_withDensity_eq_integral_toReal_smul₀ hfm.aemeasurable.ennreal_ofReal
      (Filter.Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)] at hh
    simpa only [ENNReal.toReal_ofReal (hf0 _), smul_eq_mul] using hh
  refine ⟨hi, ?_⟩
  rw [hint]
  have he : (fun x => Real.log (f (F x))) =ᵐ[γ]
      fun x => Real.log (gaussianDensity x) - ℓ x := by
    filter_upwards [hrel] with x hx
    linarith
  rw [integral_congr_ae he, integral_sub (integrable_log_gaussianDensity m) hi,
    integral_log_gaussianDensity]

/-- Entropy change of variables for a Lipschitz homeomorphism transporting the
Gaussian to a positive measurable density. No C1 assumption is used. -/
theorem entropy_change_of_variables (F : E ≃ₜ E) {K : ℝ≥0} (hF : LipschitzWith K F)
    {f : E → ℝ} (hfm : Measurable f) (hf0 : ∀ x, 0 < f x)
    (hfent : Integrable (fun x => f x * Real.log (f x)) volume)
    (hlaw : Measure.map F γ = volume.withDensity (fun x => ENNReal.ofReal (f x))) :
    Integrable (fun x => Real.log |(fderiv ℝ F x).det|) γ ∧
      (∫ x, f x * Real.log (f x)) =
        -(m : ℝ) * Real.log (2 * Real.pi) / 2 - (m : ℝ) / 2 -
          ∫ x, Real.log |(fderiv ℝ F x).det| ∂γ := by
  have hlaw' : Measure.map F (volume.withDensity (fun x => ENNReal.ofReal (gaussianDensity x))) =
      volume.withDensity (fun x => ENNReal.ofReal (f x)) := by
    rwa [← stdGaussian_eq_withDensity]
  have he := LipschitzChangeVariables.log_density_eq_log_jacobian_add F hF volume
    (continuous_gaussianDensity m).measurable hfm gaussianDensity_pos hf0 hlaw'
  have hac : γ ≪ volume := by
    rw [stdGaussian_eq_withDensity]
    exact withDensity_absolutelyContinuous _ _
  apply entropy_of_log_density_relation F.continuous.measurable hfm (fun x => (hf0 x).le)
    hfent hlaw
  filter_upwards [hac.ae_le he] with x hx
  linarith [hx.2]

/-- The exact spectral entropy deficit remains valid for a merely measurable
matrix parameter with square-integrable entries and an almost-everywhere Jacobian. -/
theorem entropy_deficit_identity (F : E ≃ₜ E) {K : ℝ≥0} (hF : LipschitzWith K F)
    {A : E → Mat} (hA : ∀ᵐ x ∂γ, (A x).IsHermitian)
    (hAL : ∀ i j, MemLp (fun x => A x i j) 2 γ)
    {f : E → ℝ} (hfm : Measurable f) (hf0 : ∀ x, 0 < f x)
    (hfent : Integrable (fun x => f x * Real.log (f x)) volume)
    (hlaw : Measure.map F γ = volume.withDensity (fun x => ENNReal.ofReal (f x)))
    (hJ : ∀ᵐ x ∂γ, HasFDerivAt F
      (Matrix.toEuclideanCLM (𝕜 := ℝ) (cfc hazard (A x))) x) :
    Integrable (fun x => (cfc tailLog (A x)).trace) γ ∧
      2 * (m : ℝ) + 2 * (∫ x, f x * Real.log (f x)) =
        (∫ x, ∑ i, ∑ j, (A x i j) ^ 2 ∂γ) -
          2 * (∫ x, (cfc tailLog (A x)).trace ∂γ) + m := by
  obtain ⟨hlint, hent⟩ := entropy_change_of_variables F hF hfm hf0 hfent hlaw
  have hlog : (fun x => Real.log |(fderiv ℝ F x).det|) =ᵐ[γ]
      fun x => -(∑ i, ∑ j, (A x i j) ^ 2) / 2 -
        (m : ℝ) * Real.log (2 * Real.pi) / 2 + (cfc tailLog (A x)).trace := by
    filter_upwards [hA, hJ] with x hx hj
    have hd : (fderiv ℝ F x).det = (cfc hazard (A x)).det := by
      rw [hj.fderiv]
      exact LinearMap.det_toLpLin 2 _
    rw [hd, abs_of_pos (cfc_hazard_posDef hx).det_pos]
    simpa only [Fintype.card_fin] using log_det_hazard hx
  have hiA : Integrable (fun x => ∑ i, ∑ j, (A x i j) ^ 2) γ :=
    integrable_finsetSum _ fun i _ => integrable_finsetSum _ fun j _ => (hAL i j).integrable_sq
  have ht : Integrable (fun x => (cfc tailLog (A x)).trace) γ := by
    refine ((hlint.add (hiA.div_const 2)).add (integrable_const
      ((m : ℝ) * Real.log (2 * Real.pi) / 2))).congr ?_
    filter_upwards [hlog] with x hx
    simp only [Pi.add_apply]
    linarith
  have hilog : (∫ x, Real.log |(fderiv ℝ F x).det| ∂γ) =
      -(∫ x, ∑ i, ∑ j, (A x i j) ^ 2 ∂γ) / 2 -
        (m : ℝ) * Real.log (2 * Real.pi) / 2 + ∫ x, (cfc tailLog (A x)).trace ∂γ := by
    have hia : Integrable (fun x => -(∑ i, ∑ j, (A x i j) ^ 2) / 2) γ :=
      hiA.neg.div_const 2
    have hib : Integrable (fun x => -(∑ i, ∑ j, (A x i j) ^ 2) / 2 -
        (m : ℝ) * Real.log (2 * Real.pi) / 2) γ := hia.sub (integrable_const _)
    rw [integral_congr_ae hlog, integral_add hib ht,
      integral_sub hia (integrable_const ((m : ℝ) * Real.log (2 * Real.pi) / 2)), integral_div, integral_neg,
      integral_const]
    simp
  refine ⟨ht, ?_⟩
  rw [hilog] at hent
  linarith

end Submission.Obl.Root.WeakTransportEntropy
