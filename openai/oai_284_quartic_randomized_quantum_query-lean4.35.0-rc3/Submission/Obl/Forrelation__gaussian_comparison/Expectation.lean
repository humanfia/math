import Submission.Obl.Forrelation__gaussian_comparison.Shared
import Submission.Lib.ForrelationSupport.GaussianExtension

namespace Submission.Obl.Forrelation__gaussian_comparison

noncomputable section

abbrev comparisonLaw := Submission.Lib.ForrelationSupport.gaussianLaw

def comparisonBaseBias (k t : ℕ) (G : Fin (k + 1) × Fin (4 ^ t) → ℝ)
    (h : Fin (k + 2)) (j : Fin (4 ^ t)) : ℝ :=
  (if h.val = k + 1 then 1 else comparisonCDF (G (Fin.ofNat (k + 1) h.val, j))) *
    (if h.val = 0 then 1 else comparisonCDF
      (∑ i : Fin (4 ^ t), comparisonWalsh t i j *
        G (Fin.ofNat (k + 1) (h.val - 1), i)))

theorem abs_comparisonCDF_le_half (x : ℝ) : |comparisonCDF x| ≤ 1 / 2 :=
  Submission.Lib.ForrelationSupport.abs_gaussianCDF_le_half x

theorem measurable_comparisonCDF : Measurable comparisonCDF :=
  Submission.Lib.ForrelationSupport.measurable_gaussianCDF

theorem measurable_comparisonBaseBias (k t : ℕ) (h : Fin (k + 2))
    (j : Fin (4 ^ t)) :
    Measurable (fun G => comparisonBaseBias k t G h j) :=
  Submission.Lib.ForrelationSupport.measurable_gaussianBias k t h j

theorem abs_comparisonBaseBias_le_one (k t : ℕ)
    (G : Fin (k + 1) × Fin (4 ^ t) → ℝ) (h : Fin (k + 2)) (j : Fin (4 ^ t)) :
    |comparisonBaseBias k t G h j| ≤ 1 :=
  Submission.Lib.ForrelationSupport.abs_gaussianBias_le_one k t G h j

@[simp]
theorem comparisonBias_one (k t : ℕ) (G : Fin (k + 1) × Fin (4 ^ t) → ℝ)
    (i : Fin ((k + 2) * (4 ^ t))) :
    comparisonBias k t 1 G i =
      comparisonBaseBias k t G (finProdFinEquiv.symm i).1 (finProdFinEquiv.symm i).2 := by
  simp [comparisonBias, comparisonBaseBias]

/-- At full amplitude the frozen means are the accepted Gaussian-chain means. -/
theorem comparisonBias_one_eq_flat (k t : ℕ)
    (G : Fin (k + 1) × Fin (4 ^ t) → ℝ) :
    comparisonBias k t 1 G = Submission.Lib.ForrelationSupport.flatGaussianBias k t G := by
  funext i
  simp [comparisonBias, comparisonCDF, comparisonWalsh,
    Submission.Lib.ForrelationSupport.flatGaussianBias,
    Submission.Lib.ForrelationSupport.gaussianBias,
    Submission.Lib.ForrelationSupport.gaussianCDF,
    Submission.Lib.ForrelationSupport.walsh]

/-- Import the accepted law-to-extension identity with the frozen normalization. -/
theorem comparisonLaw_extension (k t : ℕ)
    (f : (Fin ((k + 2) * (4 ^ t)) → Bool) → ℝ) :
    (∑ a, comparisonLaw k t a * f a) =
      ∫ G : Fin (k + 1) × Fin (4 ^ t) → ℝ,
        comparisonDerivative k t f (comparisonBias k t 1 G) ∅
        ∂MeasureTheory.Measure.pi
          (fun _ : Fin (k + 1) × Fin (4 ^ t) => ProbabilityTheory.gaussianReal 0 1) := by
  simp only [comparisonDerivative_eq_extension, comparisonBias_one_eq_flat]
  exact Submission.Lib.ForrelationSupport.gaussianLaw_extension k t f

/-- The origin of the multilinear extension is the normalized uniform average. -/
theorem comparisonDerivative_zero (k t : ℕ)
    (f : (Fin ((k + 2) * (4 ^ t)) → Bool) → ℝ) :
    comparisonDerivative k t f (fun _ => 0) ∅ =
      ∑ a, (1 / (2 : ℝ) ^ ((k + 2) * (4 ^ t))) * f a := by
  simp [comparisonDerivative, div_eq_mul_inv, Finset.mul_sum, mul_comm]

end
end Submission.Obl.Forrelation__gaussian_comparison
