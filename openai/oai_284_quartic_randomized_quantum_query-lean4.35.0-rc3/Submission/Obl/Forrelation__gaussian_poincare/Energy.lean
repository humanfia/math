import Submission.Obl.Forrelation__gaussian_poincare.Rotation

open MeasureTheory ProbabilityTheory
open scoped BigOperators

namespace Submission.Obl.Forrelation__gaussian_poincare

variable {I : Type} [Fintype I] [DecidableEq I]

theorem integrable_directional_sq (A : (I → ℝ) → (I → ℝ) →L[ℝ] ℝ)
    (hA : Continuous A)
    (hE : Integrable (fun x => ∑ i, (A x (Pi.single i 1)) ^ 2) (gamma I)) :
    Integrable (fun p : (I → ℝ) × (I → ℝ) => (A p.1 p.2) ^ 2)
      ((gamma I).prod (gamma I)) := by
  apply (integrable_prod_iff (by fun_prop)).2
  refine ⟨ae_of_all _ fun x => (dual_memLp (A x)).integrable_sq, ?_⟩
  have he : (fun x => ∫ y, ‖(A x y) ^ 2‖ ∂gamma I) =
      (fun x => ∑ i, (A x (Pi.single i 1)) ^ 2) := by
    funext x
    simp only [Real.norm_of_nonneg (sq_nonneg _)]
    exact dual_second_moment (A x)
  rwa [he]

theorem integral_directional_sq (A : (I → ℝ) → (I → ℝ) →L[ℝ] ℝ)
    (hA : Continuous A)
    (hE : Integrable (fun x => ∑ i, (A x (Pi.single i 1)) ^ 2) (gamma I)) :
    (∫ p : (I → ℝ) × (I → ℝ), (A p.1 p.2) ^ 2 ∂((gamma I).prod (gamma I))) =
      ∫ x, (∑ i, (A x (Pi.single i 1)) ^ 2) ∂gamma I := by
  rw [integral_prod _ (integrable_directional_sq A hA hE)]
  simp only [dual_second_moment]

theorem integrable_rotated_directional_sq
    (A : (I → ℝ) → (I → ℝ) →L[ℝ] ℝ) (hA : Continuous A)
    (hE : Integrable (fun x => ∑ i, (A x (Pi.single i 1)) ^ 2) (gamma I)) (t : ℝ) :
    Integrable (fun p : (I → ℝ) × (I → ℝ) =>
      (A (rotation (Real.cos t) (Real.sin t) p).1
        (rotation (Real.cos t) (Real.sin t) p).2) ^ 2)
      ((gamma I).prod (gamma I)) :=
  (trig_rotation_measurePreserving t).integrable_comp_of_integrable
    (integrable_directional_sq A hA hE)

theorem integral_rotated_directional_sq
    (A : (I → ℝ) → (I → ℝ) →L[ℝ] ℝ) (hA : Continuous A)
    (hE : Integrable (fun x => ∑ i, (A x (Pi.single i 1)) ^ 2) (gamma I)) (t : ℝ) :
    (∫ p : (I → ℝ) × (I → ℝ),
      (A (rotation (Real.cos t) (Real.sin t) p).1
        (rotation (Real.cos t) (Real.sin t) p).2) ^ 2
      ∂((gamma I).prod (gamma I))) =
      ∫ x, (∑ i, (A x (Pi.single i 1)) ^ 2) ∂gamma I := by
  calc
    _ = ∫ p : (I → ℝ) × (I → ℝ), (A p.1 p.2) ^ 2
        ∂(((gamma I).prod (gamma I)).map (rotation (Real.cos t) (Real.sin t))) :=
      (integral_map (by fun_prop) (by fun_prop)).symm
    _ = ∫ p : (I → ℝ) × (I → ℝ), (A p.1 p.2) ^ 2
        ∂((gamma I).prod (gamma I)) := by
      rw [(trig_rotation_measurePreserving (I := I) t).map_eq]
    _ = _ := integral_directional_sq A hA hE

end Submission.Obl.Forrelation__gaussian_poincare
