import Mathlib
import ChallengeDeps
import Submission.Obl.Forrelation__gaussian_poincare.Poincare
import Submission.Obl.Forrelation__gaussian_poincare.Energy
set_option linter.unusedVariables false

/-!
# `Submission.Forrelation.gaussian_poincare`

Prove the theorem at the end of this file and keep its statement exactly as
it is. Put helper declarations in `namespace Submission.Obl.Forrelation__gaussian_poincare`, where others can
reuse them, or make them `private`. Only this file and `Submission/Obl/Forrelation__gaussian_poincare/`
belong to this obligation.
-/

theorem Submission.Forrelation.gaussian_poincare : ∀ (I : Type) [Fintype I] [DecidableEq I] (f : (I → ℝ) → ℝ), ContDiff ℝ 1 f → (∀ x, |f x| ≤ 1) → (fun (γ : MeasureTheory.Measure (I → ℝ)) => MeasureTheory.Integrable (fun x : I → ℝ => ∑ i : I, (fderiv ℝ f x (Pi.single i 1)) ^ 2) γ → (∫ x, (f x - ∫ y, f y ∂γ) ^ 2 ∂γ) ≤ 4 * ∫ x, (∑ i : I, (fderiv ℝ f x (Pi.single i 1)) ^ 2) ∂γ) (MeasureTheory.Measure.pi (fun _ : I => ProbabilityTheory.gaussianReal 0 1)) := by
  intro I _ _ f hf hbound hE
  have hA : Continuous (fderiv ℝ f) := hf.continuous_fderiv (by norm_num)
  have hrot (t : ℝ) :
      Submission.Obl.Forrelation__gaussian_poincare.rotation
        (I := I) (Real.cos t) (Real.sin t) = ContinuousLinearMap.rotation t := by
    ext z <;> rfl
  refine Submission.Obl.Forrelation__gaussian_poincare.poincare_of_rotation_energy
    (μ := Submission.Obl.Forrelation__gaussian_poincare.gamma I) hf hbound ?_ ?_
  · intro t
    simpa only [hrot] using
      Submission.Obl.Forrelation__gaussian_poincare.integrable_rotated_directional_sq
        (fderiv ℝ f) hA hE t
  · intro t
    simpa only [hrot] using
      Submission.Obl.Forrelation__gaussian_poincare.integral_rotated_directional_sq
        (fderiv ℝ f) hA hE t
