import Submission.Obl.Root.SpectralExpectation
import Submission.Obl.Root.GaussianLocalLimit

open MeasureTheory ProbabilityTheory Filter Topology Metric
open scoped BigOperators Matrix.Norms.L2Operator

namespace Submission.Obl.Root

/-- Uniformly bounded positive spectra let local Jacobian L2 convergence pass
through the Gaussian expectation of the inverse hazard. -/
theorem normalization_expectation_of_local_LTwo
    {m : ℕ} {α : Type*} {l : Filter α} [l.IsCountablyGenerated]
    {A : EuclideanSpace ℝ (Fin m) → Matrix (Fin m) (Fin m) ℝ}
    {C : α → EuclideanSpace ℝ (Fin m) → Matrix (Fin m) (Fin m) ℝ}
    {a b R : ℝ} (ha : 0 < a)
    (hA : ∀ x, (A x).IsHermitian) (hC : ∀ n x, (C n x).IsHermitian)
    (hAc : Continuous A) (hCc : ∀ n, Continuous (C n))
    (hAs : ∀ x, spectrum ℝ (A x) ⊆ Set.Icc a b)
    (hCs : ∀ n x, spectrum ℝ (C n x) ⊆ Set.Icc a b)
    (hAb : ∀ x i j, |A x i j| ≤ R) (hCb : ∀ n x i j, |C n x i j| ≤ R)
    (hloc : ∀ r : ℕ,
      (∀ n, IntegrableOn (fun x => frobSq (C n x - A x)) (closedBall 0 r) volume) ∧
      Tendsto (fun n => ∫ x in closedBall 0 r, frobSq (C n x - A x)) l (𝓝 0)) :
    Tendsto (fun n => ∫ x, cfc Submission.Lib.GaussianTransport.inverseGaussianHazard (C n x)
        ∂stdGaussian (EuclideanSpace ℝ (Fin m))) l
      (𝓝 (∫ x, cfc Submission.Lib.GaussianTransport.inverseGaussianHazard (A x)
        ∂stdGaussian (EuclideanSpace ℝ (Fin m)))) := by
  have herror (n x) : frobSq (C n x - A x) ≤ (m : ℝ) ^ 2 * (2 * R) ^ 2 := by
    have hij (i j : Fin m) : (C n x i j - A x i j) ^ 2 ≤ (2 * R) ^ 2 := by
      have h := (abs_sub _ _).trans (add_le_add (hCb n x i j) (hAb x i j))
      have hs := pow_le_pow_left₀ (abs_nonneg _) h 2
      nlinarith [sq_abs (C n x i j - A x i j)]
    have hsum := Finset.sum_le_sum (s := Finset.univ)
      (fun i _ => Finset.sum_le_sum (s := Finset.univ) (fun j _ => hij i j))
    simpa [frobSq, pow_two, mul_assoc] using hsum
  have hglob := gaussian_integral_zero_of_local_bounded
    (fun n => (continuous_frobSq.comp ((hCc n).sub hAc)).aestronglyMeasurable)
    (fun n x => frobSq_nonneg _) herror (fun n r => (hloc r).1 n) (fun r => (hloc r).2)
  apply tendsto_integral_inverse_hazard_cfc_of_LTwo ha
    (fun n i j => MemLp.of_bound (by fun_prop) R (Filter.Eventually.of_forall fun x => ?_))
    (fun i j => MemLp.of_bound (by fun_prop) R (Filter.Eventually.of_forall fun x => ?_))
    hCc hC hA hCs hAs hglob.2
  · simpa only [Real.norm_eq_abs] using hCb n x i j
  · simpa only [Real.norm_eq_abs] using hAb x i j

end Submission.Obl.Root
