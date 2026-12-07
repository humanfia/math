import Submission.Obl.Forrelation__gaussian_rounding_noise.Integration
import Submission.Obl.Forrelation__gaussian_rounding_noise.MissingBlock
import Submission.Obl.Forrelation__gaussian_rounding_noise.Coefficients
import Submission.Obl.Forrelation__gaussian_rounding_noise.BlockDerivative

set_option autoImplicit false

namespace Submission.Obl.Forrelation__gaussian_rounding_noise

private theorem signs_eq_fun (k t : ℕ) (a : Input k t) :
    signs k t a = (fun x : Coord k t => if a (finProdFinEquiv x) then (-1 : ℝ) else 1) := rfl

theorem missing_block_marginal (k t : ℕ) (h : Fin (k + 2)) (f : Input k t → ℝ)
    (hf : ∀ a a' : Input k t,
      (∀ x : Coord k t, x.1 ≠ h → a (finProdFinEquiv x) = a' (finProdFinEquiv x)) →
        f a = f a') :
    (∫ G, average k t f G ∂gaussianMeasure k t) =
      (∑ a : Input k t, f a) / (2 : ℝ) ^ ((k + 2) * (4 ^ t)) := by
  calc
    (∫ G, average k t f G ∂gaussianMeasure k t) =
        ∑ a : Input k t, Submission.Lib.ForrelationSupport.gaussianLaw k t a * f a :=
      (Submission.Lib.ForrelationSupport.gaussianLaw_expectation k t f).symm
    _ = _ := by
      simpa only [Submission.Lib.ForrelationSupport.cubeMean, Fintype.card_fin] using
        gaussianLaw_expectation_missing_block k t h f hf

theorem coordinateDifference_eq_blockDerivative (k t : ℕ) (h : Fin (k + 2))
    (j : Fin (4 ^ t)) (a : Input k t) :
    coordinateDifference k t h j a = blockDerivative (pathCoeff k t) (h, j) (signs k t a) := by
  simpa only [blockPolynomial_pathCoeff, coordinateDifference] using
    blockPolynomial_half_difference (pathCoeff k t) (h, j) (signs k t a)

theorem coordinateDifference_ignores_block (k t : ℕ) (h : Fin (k + 2)) (j : Fin (4 ^ t))
    (a a' : Input k t)
    (ha : ∀ x : Coord k t, x.1 ≠ h → a (finProdFinEquiv x) = a' (finProdFinEquiv x)) :
    coordinateDifference k t h j a = coordinateDifference k t h j a' := by
  rw [coordinateDifference_eq_blockDerivative, coordinateDifference_eq_blockDerivative]
  apply blockDerivative_congr
  intro y hy
  simp only [signs, ha y hy]

theorem uniform_influence_sum (k t : ℕ) :
    (∑ x : Coord k t, (∑ a : Input k t, (coordinateDifference k t x.1 x.2 a) ^ 2) /
      (2 : ℝ) ^ ((k + 2) * (4 ^ t))) = (k + 2 : ℝ) / (4 : ℝ) ^ t := by
  calc
    (∑ x : Coord k t, (∑ a : Input k t, (coordinateDifference k t x.1 x.2 a) ^ 2) /
        (2 : ℝ) ^ ((k + 2) * (4 ^ t))) =
        ∑ x : Coord k t, Submission.Lib.ForrelationSupport.cubeMean
          (fun a : Input k t => (blockDerivative (pathCoeff k t) x (signs k t a)) ^ 2) := by
      simp only [Submission.Lib.ForrelationSupport.cubeMean, Fintype.card_fin,
        coordinateDifference_eq_blockDerivative, Prod.eta]
    _ = (k + 2 : ℝ) * ∑ p : Fin (k + 2) → Fin (4 ^ t), pathCoeff k t p ^ 2 := by
      simpa only [Nat.cast_add, Nat.cast_ofNat, signs_eq_fun, roundingSign] using
        sum_cubeMean_blockDerivative_sq (pathCoeff k t)
    _ = (k + 2 : ℝ) / (4 : ℝ) ^ t := by rw [pathCoeff_sq_sum]; ring

theorem pointwise_variance_bound (k t : ℕ) (G : GaussianSpace k t) :
    roundingVariance k t G ≤
      ∑ x : Coord k t, average k t (fun a => (coordinateDifference k t x.1 x.2 a) ^ 2) G := by
  have hv := blockPolynomial_rounding_variance_equiv
    (finProdFinEquiv : Coord k t ≃ Fin ((k + 2) * (4 ^ t)))
    (pathCoeff k t) (bias k t G) (abs_bias_le_one k t G)
  simpa only [blockPolynomial_pathCoeff, roundingSign, roundingVariance, average,
    coordinateDifference, signs_eq_fun, density, roundingMass, Prod.eta] using hv

theorem integrated_coordinateDifference (k t : ℕ) (h : Fin (k + 2)) (j : Fin (4 ^ t)) :
    (∫ G, average k t (fun a => (coordinateDifference k t h j a) ^ 2) G
      ∂gaussianMeasure k t) =
      (∑ a : Input k t, (coordinateDifference k t h j a) ^ 2) /
        (2 : ℝ) ^ ((k + 2) * (4 ^ t)) := by
  apply missing_block_marginal k t h
  intro a a' ha
  rw [coordinateDifference_ignores_block k t h j a a' ha]

theorem integrated_variance_bound (k t : ℕ) :
    (∫ G, roundingVariance k t G ∂gaussianMeasure k t) ≤ (k + 2 : ℝ) / (4 : ℝ) ^ t := by
  classical
  have hi (x : Coord k t) := average_integrable k t
    (fun a => (coordinateDifference k t x.1 x.2 a) ^ 2)
  calc
    (∫ G, roundingVariance k t G ∂gaussianMeasure k t) ≤
        ∫ G, (∑ x : Coord k t,
          average k t (fun a => (coordinateDifference k t x.1 x.2 a) ^ 2) G)
            ∂gaussianMeasure k t := by
      apply MeasureTheory.integral_mono_of_nonneg
        (Filter.Eventually.of_forall (roundingVariance_nonneg k t))
        (MeasureTheory.integrable_finsetSum _ (fun x _ => hi x))
      exact Filter.Eventually.of_forall (pointwise_variance_bound k t)
    _ = ∑ x : Coord k t, ∫ G,
        average k t (fun a => (coordinateDifference k t x.1 x.2 a) ^ 2) G
          ∂gaussianMeasure k t :=
      MeasureTheory.integral_finsetSum _ (fun x _ => hi x)
    _ = ∑ x : Coord k t, (∑ a : Input k t, (coordinateDifference k t x.1 x.2 a) ^ 2) /
        (2 : ℝ) ^ ((k + 2) * (4 ^ t)) := by
      apply Finset.sum_congr rfl
      intro x _
      exact integrated_coordinateDifference k t x.1 x.2
    _ = (k + 2 : ℝ) / (4 : ℝ) ^ t := uniform_influence_sum k t

end Submission.Obl.Forrelation__gaussian_rounding_noise
