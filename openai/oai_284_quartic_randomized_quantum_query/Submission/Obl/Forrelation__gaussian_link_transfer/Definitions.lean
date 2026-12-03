/-
Original workspace proof by session x0041 on o012. The multilinear calculus
is adapted from x0077/bd0bc97 and 160bc13; the frozen comparison definitions
are from x0052. Shared accepted Gaussian results are imported directly.
-/

import Mathlib
import ChallengeDeps
import Submission.Lib.ForrelationSupport.GaussianBasics

namespace Submission.Obl.Forrelation__gaussian_link_transfer

noncomputable section

def comparisonWalsh (t : ℕ) : Fin (4 ^ t) → Fin (4 ^ t) → ℝ :=
  fun (i j : Fin (4 ^ t)) => (∏ b : Fin (2 * t), if i.val.testBit b.val && j.val.testBit b.val then (-1 : ℝ) else 1) / (2 : ℝ) ^ t

def comparisonCDF : ℝ → ℝ :=
  fun x : ℝ => ProbabilityTheory.cdf (ProbabilityTheory.gaussianReal 0 1) x - 1 / 2

def comparisonKernel : ℝ → ℝ :=
  fun x : ℝ => (ProbabilityTheory.cdf (ProbabilityTheory.gaussianReal 0 1) x * (1 - ProbabilityTheory.cdf (ProbabilityTheory.gaussianReal 0 1) x)) / (2 * ProbabilityTheory.gaussianPDFReal 0 1 x)

def comparisonDerivative (k t : ℕ) (f : (Fin ((k + 2) * (4 ^ t)) → Bool) → ℝ) : (Fin ((k + 2) * (4 ^ t)) → ℝ) → Finset (Fin ((k + 2) * (4 ^ t))) → ℝ :=
  fun (y : Fin ((k + 2) * (4 ^ t)) → ℝ) (S : Finset (Fin ((k + 2) * (4 ^ t)))) => (∑ a : Fin ((k + 2) * (4 ^ t)) → Bool, f a * (∏ i ∈ S, if a i then (-1 : ℝ) else 1) * (∏ i ∈ Finset.univ \ S, (1 + (if a i then (-1 : ℝ) else 1) * y i))) / (2 : ℝ) ^ ((k + 2) * (4 ^ t))

def comparisonBias (k t : ℕ) : ℝ → (Fin (k + 1) × Fin (4 ^ t) → ℝ) → (Fin ((k + 2) * (4 ^ t)) → ℝ) :=
  fun (s : ℝ) (G : (Fin (k + 1) × Fin (4 ^ t) → ℝ)) (i : Fin ((k + 2) * (4 ^ t))) => ((fun hj : Fin (k + 2) × Fin (4 ^ t) => (if hj.1.val = 0 then s else 1) * ((if hj.1.val = k + 1 then 1 else comparisonCDF (G (Fin.ofNat (k + 1) hj.1.val, hj.2))) * (if hj.1.val = 0 then 1 else comparisonCDF (∑ j : Fin (4 ^ t), comparisonWalsh t j hj.2 * G (Fin.ofNat (k + 1) (hj.1.val - 1), j))))) (finProdFinEquiv.symm i))

def LocalTransfer (k t : ℕ) (f : (Fin ((k + 2) * (4 ^ t)) → Bool) → ℝ) : Prop :=
  ∀ (s : ℝ), 0 ≤ s → s ≤ 1 → ∀ (h : Fin (k + 1)) (j : Fin (4 ^ t)) (S : Finset (Fin ((k + 2) * (4 ^ t)))), finProdFinEquiv (h.castSucc, j) ∈ S → ∀ A : (Fin (k + 1) × Fin (4 ^ t) → ℝ) → ℝ, Continuous A → (∃ M : ℝ, ∀ G, |A G| ≤ M) → (∀ (G : (Fin (k + 1) × Fin (4 ^ t) → ℝ)) (x : ℝ), A (Function.update G (h, j) x) = A G) → (∫ G : (Fin (k + 1) × Fin (4 ^ t) → ℝ), A G * comparisonCDF (G (h, j)) * comparisonDerivative k t f (comparisonBias k t s G) S ∂(MeasureTheory.Measure.pi (fun _ : Fin (k + 1) × Fin (4 ^ t) => ProbabilityTheory.gaussianReal 0 1))) = ∑ b ∈ (Finset.univ : Finset (Fin (4 ^ t))).filter (fun b => finProdFinEquiv (h.succ, b) ∉ S), comparisonWalsh t j b * (∫ G : (Fin (k + 1) × Fin (4 ^ t) → ℝ), A G * comparisonKernel (G (h, j)) * ProbabilityTheory.gaussianPDFReal 0 1 (∑ i : Fin (4 ^ t), comparisonWalsh t i b * G (h, i)) * (if h.val = k then 1 else comparisonCDF (G (Fin.ofNat (k + 1) (h.val + 1), b))) * comparisonDerivative k t f (comparisonBias k t s G) (insert (finProdFinEquiv (h.succ, b)) S) ∂(MeasureTheory.Measure.pi (fun _ : Fin (k + 1) × Fin (4 ^ t) => ProbabilityTheory.gaussianReal 0 1)))


def comparisonBaseBias (k t : ℕ) (G : Fin (k + 1) × Fin (4 ^ t) → ℝ)
    (h : Fin (k + 2)) (j : Fin (4 ^ t)) : ℝ :=
  Submission.Lib.ForrelationSupport.gaussianBias k t G h j

theorem abs_comparisonCDF_le_half (x : ℝ) : |comparisonCDF x| ≤ 1 / 2 :=
  Submission.Lib.ForrelationSupport.abs_gaussianCDF_le_half x

theorem measurable_comparisonCDF : Measurable comparisonCDF :=
  Submission.Lib.ForrelationSupport.measurable_gaussianCDF

theorem abs_comparisonBaseBias_le_one (k t : ℕ)
    (G : Fin (k + 1) × Fin (4 ^ t) → ℝ) (h : Fin (k + 2)) (j : Fin (4 ^ t)) :
    |comparisonBaseBias k t G h j| ≤ 1 :=
  Submission.Lib.ForrelationSupport.abs_gaussianBias_le_one k t G h j

theorem measurable_comparisonBaseBias (k t : ℕ) (h : Fin (k + 2)) (j : Fin (4 ^ t)) :
    Measurable (fun G => comparisonBaseBias k t G h j) :=
  Submission.Lib.ForrelationSupport.measurable_gaussianBias k t h j

end
end Submission.Obl.Forrelation__gaussian_link_transfer
