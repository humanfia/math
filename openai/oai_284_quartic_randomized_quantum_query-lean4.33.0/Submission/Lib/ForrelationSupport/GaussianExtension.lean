/-
Adapted from: here:o001
Own proofs developed by session x0011, using the checked
Gaussian-moment API developed by session x0018 in the same workspace.
-/
import Submission.Lib.ForrelationSupport.GaussianMoments
import Submission.Lib.ForrelationSupport.ExtensionCalculus

namespace Submission.Lib.ForrelationSupport

/-- The input-indexed version of the latent Gaussian bias vector. -/
noncomputable def flatGaussianBias (k t : ℕ)
    (G : Fin (k + 1) × Fin (4 ^ t) → ℝ) : Fin ((k + 2) * 4 ^ t) → ℝ :=
  fun j => gaussianBias k t G (finProdFinEquiv.symm j).1 (finProdFinEquiv.symm j).2

theorem abs_gaussianBias_le_half (k t : ℕ)
    (G : Fin (k + 1) × Fin (4 ^ t) → ℝ) (h : Fin (k + 2)) (j : Fin (4 ^ t)) :
    |gaussianBias k t G h j| ≤ 1 / 2 := by
  unfold gaussianBias
  by_cases hlast : h.val = k + 1
  · have hfirst : h.val ≠ 0 := by omega
    simp only [if_pos hlast, if_neg hfirst, one_mul]
    exact abs_gaussianCDF_le_half _
  · simp only [if_neg hlast, abs_mul]
    have h0 := abs_gaussianCDF_le_half (G (Fin.ofNat (k + 1) h.val, j))
    have h1 : |if h.val = 0 then (1 : ℝ) else gaussianCDF
        (∑ i : Fin (4 ^ t), walsh t i j * G (Fin.ofNat (k + 1) (h.val - 1), i))| ≤ 1 := by
      split_ifs
      · norm_num
      · exact (abs_gaussianCDF_le_half _).trans (by norm_num)
    calc
      _ ≤ (1 / 2 : ℝ) * 1 := mul_le_mul h0 h1 (abs_nonneg _) (by norm_num)
      _ = _ := by ring

theorem flatGaussianBias_halfBox (k t : ℕ)
    (G : Fin (k + 1) × Fin (4 ^ t) → ℝ) (j : Fin ((k + 2) * 4 ^ t)) :
    |flatGaussianBias k t G j| ≤ 1 / 2 :=
  abs_gaussianBias_le_half _ _ _ _ _

theorem measurable_flatGaussianBias (k t : ℕ) :
    Measurable (flatGaussianBias k t) := by
  apply measurable_pi_lambda
  intro j
  exact measurable_gaussianBias k t _ _

theorem roundingDensity_pullback {I J : Type*} [Fintype I] [Fintype J]
    [DecidableEq I] [DecidableEq J] (e : I ≃ J) (b : I → ℝ) (a : J → Bool) :
    roundingDensity b (fun i => a (e i)) = roundingDensity (fun j => b (e.symm j)) a := by
  unfold roundingDensity
  apply Fintype.prod_equiv e
  intro i
  simp only [Equiv.symm_apply_apply]

theorem extensionDerivative_empty {ι : Type*} [Fintype ι] [DecidableEq ι]
    (f : (ι → Bool) → ℝ) (y : ι → ℝ) :
    extensionDerivative f y ∅ = ∑ a, roundingDensity y a * f a := by
  simp [extensionDerivative, roundingDensity, bitSign]

/-- The Gaussian-chain law is the latent expectation of the multilinear extension. -/
theorem gaussianLaw_extension (k t : ℕ) (f : Input k t → ℝ) :
    (∑ a, gaussianLaw k t a * f a) =
      ∫ G : Fin (k + 1) × Fin (4 ^ t) → ℝ,
        extensionDerivative f (flatGaussianBias k t G) ∅
      ∂MeasureTheory.Measure.pi (fun _ : Fin (k + 1) × Fin (4 ^ t) =>
        ProbabilityTheory.gaussianReal 0 1) := by
  rw [gaussianLaw_expectation]
  apply MeasureTheory.integral_congr_ae
  apply Filter.Eventually.of_forall
  intro G
  dsimp only
  rw [extensionDerivative_empty]
  apply Finset.sum_congr rfl
  intro a _
  rw [roundingDensity_pullback finProdFinEquiv]
  rfl

/-- Every mixed derivative evaluated at the Gaussian mean vector is integrable. -/
theorem integrable_extensionDerivative_gaussian (k t : ℕ) (f : Input k t → ℝ)
    (S : Finset (Fin ((k + 2) * 4 ^ t))) :
    MeasureTheory.Integrable
      (fun G : Fin (k + 1) × Fin (4 ^ t) → ℝ =>
        extensionDerivative f (flatGaussianBias k t G) S)
      (MeasureTheory.Measure.pi (fun _ : Fin (k + 1) × Fin (4 ^ t) =>
        ProbabilityTheory.gaussianReal 0 1)) := by
  let C : ℝ := ∑ a, |f a|
  have hf (a : Input k t) : |f a| ≤ C := by
    exact Finset.single_le_sum (fun b _ => abs_nonneg (f b)) (Finset.mem_univ a)
  apply MeasureTheory.Integrable.of_bound
    (((continuous_extensionDerivative f S).measurable).comp
      (measurable_flatGaussianBias k t)).aestronglyMeasurable C
  apply Filter.Eventually.of_forall
  intro G
  change ‖extensionDerivative f (flatGaussianBias k t G) S‖ ≤ C
  rw [Real.norm_eq_abs]
  exact extensionDerivative_abs_le f C hf
    (flatGaussianBias k t G) (fun j => (flatGaussianBias_halfBox k t G j).trans (by norm_num)) S

end Submission.Lib.ForrelationSupport
