import Mathlib

open MeasureTheory

namespace Submission.Obl.br3_disc_slicing

/-- Rotate a radial integral by reflecting the phase vector onto the first coordinate. -/
theorem radial_phase_reflection (x : EuclideanSpace ℝ (Fin 3))
    (f g : ℝ → ℂ) :
    (∫ ξ : EuclideanSpace ℝ (Fin 3), f ‖ξ‖ * g (inner ℝ x ξ)) =
      ∫ ξ : EuclideanSpace ℝ (Fin 3), f ‖ξ‖ * g (‖x‖ * ξ 0) := by
  let u : EuclideanSpace ℝ (Fin 3) := EuclideanSpace.single 0 ‖x‖
  have hu : ‖u‖ = ‖x‖ := by simp [u, PiLp.norm_single]
  let e := Submodule.reflection (ℝ ∙ (x - u))ᗮ
  have he : e x = u := Submodule.reflection_sub hu.symm
  have hi (ξ : EuclideanSpace ℝ (Fin 3)) : inner ℝ x (e ξ) = ‖x‖ * ξ 0 := by
    calc
      _ = inner ℝ (e x) ξ := by
        simpa only [e, Submodule.reflection_symm] using (e.inner_map_eq_flip x ξ).symm
      _ = _ := by rw [he]; simp [u, EuclideanSpace.inner_single_left]
  rw [← e.measurePreserving.integral_comp e.toMeasurableEquiv.measurableEmbedding
    (fun ξ => f ‖ξ‖ * g (inner ℝ x ξ))]
  apply integral_congr_ae
  filter_upwards with ξ
  rw [e.norm_map, hi]

end Submission.Obl.br3_disc_slicing
