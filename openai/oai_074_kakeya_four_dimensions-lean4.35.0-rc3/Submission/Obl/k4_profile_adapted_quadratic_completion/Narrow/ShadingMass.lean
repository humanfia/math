import Submission.Obl.k4_initial_horizon_bound.Duration

/-! Long retained trajectories convert their actual prior mass into incidence mass. -/

namespace Submission.Obl.k4_profile_adapted_quadratic_completion.Narrow

open MeasureTheory Set
open Submission.Obl.k4_initial_horizon_bound

noncomputable section

/-- The selected incidences have at least the duration floor times the retained original
trajectory mass in every measurable assignment. There is no normalization by selected mass. -/
theorem shading_mass_of_duration {X : Type*} [MeasurableSpace X]
    (μ : Measure X) [IsFiniteMeasure μ] (S : Set X) (hS : MeasurableSet S)
    (E : Set (X × ℝ)) (hE : MeasurableSet E) (hunit : E ⊆ univ ×ˢ Icc (0 : ℝ) 1)
    {θ : ℝ} (hθ : 0 ≤ θ) (hdur : ∀ x ∈ S, ENNReal.ofReal θ ≤ incidenceDuration E x)
    (A : Set X) (hA : MeasurableSet A) :
    θ * (μ.restrict S).real A ≤ (μ.prod volume).real (E ∩ (A ×ˢ univ)) := by
  have hh := retained_duration_prior_bound μ hE hA hS (ENNReal.ofReal θ)
    (fun x hx => hdur x hx.2)
  rw [duration_withDensity_apply μ hE hA] at hh
  have hfin : (μ.prod volume) (E ∩ (A ×ˢ univ)) ≠ ⊤ := by
    apply ne_top_of_le_ne_top _ (measure_mono (inter_subset_left.trans hunit))
    rw [Measure.prod_prod, Real.volume_Icc]
    exact ENNReal.mul_ne_top (measure_ne_top μ univ) ENNReal.ofReal_ne_top
  have hh' := ENNReal.toReal_mono hfin hh
  change θ * ((μ.restrict S) A).toReal ≤ ((μ.prod volume) (E ∩ (A ×ˢ univ))).toReal
  simpa only [ENNReal.toReal_mul, ENNReal.toReal_ofReal hθ] using hh'

end

end Submission.Obl.k4_profile_adapted_quadratic_completion.Narrow
