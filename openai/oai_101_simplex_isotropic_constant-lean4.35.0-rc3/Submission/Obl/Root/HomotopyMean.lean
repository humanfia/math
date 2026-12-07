import Submission.Obl.Root.DensityLone
import Submission.Obl.Entropy__gaussian_covariance_variational.Density

open MeasureTheory ProbabilityTheory Set

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace Submission.Obl.Root.HomotopyMean

open ExponentialInterpolation HomotopyPotential InterpolationEntropy DensityLone
open Submission.Obl.Entropy__smooth_approximation
open Submission.Obl.Entropy__affine_exponential_moments
open Submission.Lib.EntropyTools

variable {m : ℕ}
local notation "E" => EuclideanSpace ℝ (Fin m)

theorem density_normalizedPotential_eq {V : E → ℝ}
    (hVc : Continuous V) (hVi : Integrable (fun x => Real.exp (-V x)) volume)
    {θ : ℝ} (hθ : θ ∈ Icc (0 : ℝ) 1) (x : E) :
    density (normalizedPotential V θ) x =
      normalized (interpolatedDensity (fun x => ‖x‖ ^ 2 / 2) V θ) x := by
  have hZ := (interpolated_mass_continuous_and_pos (by fun_prop) hVc
    (gaussian_endpoint_moments m).1 hVi).2 θ hθ
  exact density_normalize (potential V θ) hZ x

theorem continuousOn_mean_normalizedPotential {V : E → ℝ} (hV : Regular V) :
    ContinuousOn (fun θ => ∫ x, density (normalizedPotential V θ) x • x) (Icc (0 : ℝ) 1) := by
  have hVc : Continuous V := hV.1.1.continuous
  let U : E → ℝ := fun x => ‖x‖ ^ 2 / 2
  let B := fun x => (Real.exp (-U x) + Real.exp (-V x)) * (1 + ‖x‖ ^ 2)
  have hG := gaussian_endpoint_moments m
  have hB : Integrable B volume := by
    have heq : B = fun x => (Real.exp (-U x) + Real.exp (-V x)) +
        (Real.exp (-U x) * ‖x‖ ^ 2 + Real.exp (-V x) * ‖x‖ ^ 2) := by
      ext x
      dsimp [B]
      ring
    rw [heq]
    exact (hG.1.add hV.2.1).add (hG.2.add hV.2.2.2.1)
  have hc (x) : ContinuousOn (fun θ => interpolatedDensity U V θ x) (Icc (0 : ℝ) 1) := by
    unfold interpolatedDensity
    fun_prop
  have hm (θ : ℝ) (_ : θ ∈ Icc (0 : ℝ) 1) :
      AEStronglyMeasurable (interpolatedDensity U V θ) volume := by
    have hcont : Continuous (interpolatedDensity U V θ) := by
      unfold interpolatedDensity U
      fun_prop
    exact hcont.aestronglyMeasurable
  have hb (θ : ℝ) (hθ : θ ∈ Icc (0 : ℝ) 1) :
      ∀ᵐ x, |interpolatedDensity U V θ x| * (1 + ‖x‖ ^ 2) ≤ B x := by
    filter_upwards [] with x
    rw [abs_of_pos (show 0 < interpolatedDensity U V θ x from Real.exp_pos _)]
    exact mul_le_mul_of_nonneg_right (interpolatedDensity_le_sum U V hθ x) (by positivity)
  have hZ := (interpolated_mass_continuous_and_pos (show Continuous U by fun_prop)
    hV.1.1.continuous hG.1 hV.2.1).2
  apply (continuousOn_normalized_mean isCompact_Icc hc hm hB hb hZ).congr
  intro θ hθ
  apply integral_congr_ae
  filter_upwards [] with x
  rw [density_normalizedPotential_eq hV.1.1.continuous hV.2.1 hθ]

/-- The target homotopy has a common finite bound on its mean. -/
theorem uniform_mean_bound {V : E → ℝ} (hV : Regular V) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ θ ∈ Icc (0 : ℝ) 1,
      ‖∫ x, density (normalizedPotential V θ) x • x‖ ≤ M := by
  obtain ⟨M, hM⟩ := isCompact_Icc.bddAbove_image (continuousOn_mean_normalizedPotential hV).norm
  refine ⟨max 0 M, le_max_left _ _, ?_⟩
  intro θ hθ
  exact (hM ⟨θ, hθ, rfl⟩).trans (le_max_right _ _)

/-- The Gaussian means of transports obey the same uniform bound after affine transformation. -/
theorem uniform_affine_transport_mean_bound {V : E → ℝ} (hV : Regular V) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ θ ∈ Icc (0 : ℝ) 1, ∀ (L : E ≃L[ℝ] E) (b : E) (F : E → E),
      Continuous F →
      Measure.map F (stdGaussian E) = volume.withDensity
        (fun x => ENNReal.ofReal (affineDensity L b (density (normalizedPotential V θ)) x)) →
      ‖∫ x, F x ∂stdGaussian E‖ ≤ ‖(L : E →L[ℝ] E)‖ * M + ‖b‖ := by
  obtain ⟨M, hM, hmean⟩ := uniform_mean_bound hV
  refine ⟨M, hM, ?_⟩
  intro θ hθ L b F hF hmap
  have hr := regular_normalizedPotential hV hθ
  have hp (x : E) : 0 ≤ density (normalizedPotential V θ) x := (Real.exp_pos _).le
  have hfirst : Integrable (fun x : E => density (normalizedPotential V θ) x • x) volume :=
    integrable_density_smul (m := m) hp hr.2.1 hr.2.2.2.1
  have htransport := Submission.Obl.Entropy__gaussian_covariance_variational.transport_mean
    (m := m) (affineDensity_nonneg L b hp) (integrable_affineDensity L b hr.2.1) hF hmap
  have haff := mean_affineDensity (n := m) L b hr.2.1 hfirst hr.2.2.1
  rw [htransport, haff]
  let z : E := ∫ x, density (normalizedPotential V θ) x • x
  change ‖L z + b‖ ≤ ‖(L : E →L[ℝ] E)‖ * M + ‖b‖
  have hz : ‖z‖ ≤ M := hmean θ hθ
  have hnorm : ‖L z‖ ≤ ‖(L : E →L[ℝ] E)‖ * M :=
    ((L : E →L[ℝ] E).le_opNorm z).trans
      (mul_le_mul_of_nonneg_left hz (norm_nonneg (L : E →L[ℝ] E)))
  exact (norm_add_le (L z) b).trans (add_le_add hnorm le_rfl)

end Submission.Obl.Root.HomotopyMean
