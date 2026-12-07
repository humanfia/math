import Mathlib
import Submission.Lib.ForrelationSupport.GaussianExtension

namespace Submission.Obl.Forrelation__gaussian_block_gradient_moment

open MeasureTheory
open Submission.Lib.ForrelationSupport

/-- Squared mixed derivatives of any finite multilinear extension are integrable
under the Gaussian chain. -/
lemma integrable_extensionDerivative_sq_gaussian (k t : ℕ) (f : Input k t → ℝ)
    (S : Finset (Fin ((k + 2) * 4 ^ t))) :
    Integrable
      (fun G : Fin (k + 1) × Fin (4 ^ t) → ℝ =>
        extensionDerivative f (flatGaussianBias k t G) S ^ 2)
      (Measure.pi (fun _ : Fin (k + 1) × Fin (4 ^ t) =>
        ProbabilityTheory.gaussianReal 0 1)) := by
  let C : ℝ := ∑ a, |f a|
  have hf (a : Input k t) : |f a| ≤ C :=
    Finset.single_le_sum (fun b _ => abs_nonneg (f b)) (Finset.mem_univ a)
  apply Integrable.of_bound
    ((((continuous_extensionDerivative f S).measurable).comp
      (measurable_flatGaussianBias k t)).pow_const 2).aestronglyMeasurable (C ^ 2)
  apply Filter.Eventually.of_forall
  intro G
  simp only [Real.norm_eq_abs, abs_pow]
  exact pow_le_pow_left₀ (abs_nonneg _) (extensionDerivative_abs_le f C hf
    (flatGaussianBias k t G)
    (fun j => (flatGaussianBias_halfBox k t G j).trans (by norm_num)) S) 2

lemma integrable_sum_extensionDerivative_sq_gaussian (k t : ℕ) (f : Input k t → ℝ)
    {J : Type*} [Fintype J] (S : J → Finset (Fin ((k + 2) * 4 ^ t))) :
    Integrable
      (fun G : Fin (k + 1) × Fin (4 ^ t) → ℝ =>
        ∑ j, extensionDerivative f (flatGaussianBias k t G) (S j) ^ 2)
      (Measure.pi (fun _ : Fin (k + 1) × Fin (4 ^ t) =>
        ProbabilityTheory.gaussianReal 0 1)) := by
  exact integrable_finsetSum _ (fun j _ => integrable_extensionDerivative_sq_gaussian k t f (S j))

end Submission.Obl.Forrelation__gaussian_block_gradient_moment
