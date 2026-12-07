import Submission.Lib.Brenier
import Submission.Lib.EntropyRemainder.GaussianDensity
import Submission.Obl.Entropy__smooth_approximation.Normalization

/-!
# Weak Gaussian transport to a regular density

The full-support source and moment hypotheses of Brenier existence are discharged
for the standard Gaussian and the regular target densities in the problem.
-/

open MeasureTheory ProbabilityTheory Set
open scoped Topology

namespace Submission.Obl.Root.WeakGaussianTransport

variable {m : ℕ}
local notation "E" => EuclideanSpace ℝ (Fin m)
local notation "γ" => stdGaussian E

lemma gaussian_absolutelyContinuous : γ ≪ volume := by
  rw [Submission.Lib.EntropyRemainder.stdGaussian_eq_withDensity]
  exact withDensity_absolutelyContinuous _ _

lemma volume_absolutelyContinuous_gaussian : (volume : Measure E) ≪ γ := by
  rw [Submission.Lib.EntropyRemainder.stdGaussian_eq_withDensity]
  apply withDensity_absolutelyContinuous'
    Submission.Lib.EntropyRemainder.gaussianDensity_continuous.measurable.ennreal_ofReal.aemeasurable
  exact Filter.Eventually.of_forall (fun x =>
    (ENNReal.ofReal_pos.mpr (Submission.Lib.EntropyRemainder.gaussianDensity_pos x)).ne')

lemma support_gaussian : (γ : Measure E).support = univ := by
  have h := (volume_absolutelyContinuous_gaussian (m := m)).support_mono
  rw [Measure.support_eq_univ (μ := (volume : Measure E))] at h
  exact eq_univ_of_univ_subset h

/-- A continuous probability density of finite second moment has a measurable
convex-gradient transport from the standard Gaussian. -/
theorem exists_gradient_of_density (f : E → ℝ) (hf : Continuous f)
    (hf0 : ∀ x, 0 ≤ f x) (hfi : Integrable f volume) (hmass : (∫ x, f x) = 1)
    (hf2 : Integrable (fun x => f x * ‖x‖^2) volume) :
    ∃ φ : E → ℝ, ConvexOn ℝ univ φ ∧ Continuous φ ∧ Measurable (gradient φ) ∧
      Measure.map (gradient φ) γ = volume.withDensity (fun x => ENNReal.ofReal (f x)) := by
  let ν : Measure E := volume.withDensity (fun x => ENNReal.ofReal (f x))
  haveI : IsProbabilityMeasure ν := ⟨by
    rw [show ν = volume.withDensity (fun x => ENNReal.ofReal (f x)) from rfl,
      withDensity_apply _ MeasurableSet.univ, setLIntegral_univ,
      ← ofReal_integral_eq_lintegral_ofReal hfi (Filter.Eventually.of_forall hf0), hmass]
    simp⟩
  have hν2 : MemLp (id : E → E) 2 ν := by
    rw [memLp_two_iff_integrable_sq_norm (by fun_prop)]
    change Integrable (fun x : E => ‖x‖^2)
      (volume.withDensity (fun x => ENNReal.ofReal (f x)))
    rw [integrable_withDensity_iff_integrable_smul' hf.measurable.ennreal_ofReal
      (Filter.Eventually.of_forall (fun _ => ENNReal.ofReal_lt_top))]
    simpa only [ENNReal.toReal_ofReal (hf0 _), smul_eq_mul] using hf2
  exact Submission.Lib.Brenier.exists_convex_gradient_transport
    ⟨γ, inferInstance⟩ ⟨ν, inferInstance⟩ (IsGaussian.memLp_two_id (μ := γ)) hν2
    gaussian_absolutelyContinuous support_gaussian

/-- In particular every regular target potential in the problem has a finite
convex Brenier potential; this endpoint asserts no further transport smoothness. -/
theorem exists_gradient_of_regular {V : E → ℝ}
    (hV : Submission.Obl.Entropy__smooth_approximation.Regular V) :
    ∃ φ : E → ℝ, ConvexOn ℝ univ φ ∧ Continuous φ ∧ Measurable (gradient φ) ∧
      Measure.map (gradient φ) γ = volume.withDensity (fun x => ENNReal.ofReal (Real.exp (-V x))) := by
  obtain ⟨hV, hi, hm, hi2, _⟩ := hV
  apply exists_gradient_of_density (fun x => Real.exp (-V x))
    (Real.continuous_exp.comp hV.1.continuous.neg)
    (fun x => (Real.exp_pos _).le) hi hm hi2

end Submission.Obl.Root.WeakGaussianTransport
