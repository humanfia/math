import Mathlib
import ChallengeDeps
import Submission.Obl.Forrelation__gaussian_link_transfer
import Submission.Obl.Forrelation__gaussian_path_assembly
import Submission.Obl.Forrelation__gaussian_comparison.Expectation
import Submission.Obl.Forrelation__gaussian_comparison.Scale
set_option linter.unusedVariables false

/-!
# `Submission.Forrelation.gaussian_comparison`

Prove the theorem at the end of this file and keep its statement exactly as
it is. Put helper declarations in `namespace Submission.Obl.Forrelation__gaussian_comparison`, where others can
reuse them, or make them `private`. Only this file and `Submission/Obl/Forrelation__gaussian_comparison/`
belong to this obligation.
-/

open Submission.Obl.Forrelation__gaussian_comparison

theorem Submission.Forrelation.gaussian_comparison : ∀ k : ℕ, ∃ c : ℝ, 0 < c ∧ ∀ t : ℕ, ((fun (nu : (Fin ((k + 2) * (4 ^ t)) → Bool) → ℝ) => ∀ f : (Fin ((k + 2) * (4 ^ t)) → Bool) → ℝ, (∀ a, 0 ≤ f a ∧ f a ≤ 1) → (∀ (rho : Fin ((k + 2) * (4 ^ t)) → Option Bool) (ell : ℕ), (k + 2) ≤ ell → ell ≤ (k + 2) * (k + 1) → ((fun (f : (Fin ((k + 2) * (4 ^ t)) → Bool) → ℝ) => ∑ S ∈ (Finset.univ : Finset (Fin ((k + 2) * (4 ^ t)))).powersetCard ell, |(∑ a : (Fin ((k + 2) * (4 ^ t)) → Bool), f a * (∏ i ∈ S, if a i then (-1 : ℝ) else 1)) / (2 : ℝ) ^ ((k + 2) * (4 ^ t))|) (fun a => f (fun i => (rho i).getD (a i)))) ≤ c * (((4 : ℝ) ^ t) ^ ((1 - 1 / (k + 2 : ℝ)) * (ell : ℝ) / 2))) → |(∑ a, nu a * f a) - (∑ a, (1 / (2 : ℝ) ^ ((k + 2) * (4 ^ t))) * f a)| ≤ (1 / 10 : ℝ)) ((fun (H : (Fin (4 ^ t) → Fin (4 ^ t) → ℝ)) => (fun (g : ℝ → ℝ) => fun a : (Fin ((k + 2) * (4 ^ t)) → Bool) => ∫ G : (Fin (k + 1) × Fin (4 ^ t) → ℝ), (∏ hj : Fin (k + 2) × Fin (4 ^ t), (1 + (if a (finProdFinEquiv hj) then (-1 : ℝ) else 1) * ((if hj.1.val = k + 1 then 1 else g (G (Fin.ofNat (k + 1) hj.1.val, hj.2))) * (if hj.1.val = 0 then 1 else g (∑ i : Fin (4 ^ t), H i hj.2 * G (Fin.ofNat (k + 1) (hj.1.val - 1), i))))) / 2) ∂MeasureTheory.Measure.pi (fun _ : Fin (k + 1) × Fin (4 ^ t) => ProbabilityTheory.gaussianReal 0 1)) (fun x : ℝ => ProbabilityTheory.cdf (ProbabilityTheory.gaussianReal 0 1) x - 1 / 2)) (fun (i j : Fin (4 ^ t)) => (∏ b : Fin (2 * t), if i.val.testBit b.val && j.val.testBit b.val then (-1 : ℝ) else 1) / (2 : ℝ) ^ t))) := by
  classical
  intro k
  refine ⟨1 / 20, by norm_num, ?_⟩
  intro t f hf hF
  change |(∑ a, comparisonLaw k t a * f a) -
    (∑ a, (1 / (2 : ℝ) ^ ((k + 2) * (4 ^ t))) * f a)| ≤ (1 / 10 : ℝ)
  rw [comparisonLaw_extension, ← comparisonDerivative_zero]
  have hsmall (rho : Fin ((k + 2) * (4 ^ t)) → Option Bool) :
      (∑ S ∈ (Finset.univ : Finset (Fin ((k + 2) * (4 ^ t)))).powersetCard (k + 2),
        |(∑ a : Fin ((k + 2) * (4 ^ t)) → Bool,
          f (fun i => (rho i).getD (a i)) *
            (∏ i ∈ S, if a i then (-1 : ℝ) else 1)) /
              (2 : ℝ) ^ ((k + 2) * (4 ^ t))|) ≤
        (1 / 20 : ℝ) * ((2 : ℝ) ^ t) ^ (k + 1) := by
    have h := hF rho (k + 2) le_rfl (by nlinarith)
    simpa only [Nat.cast_add, Nat.cast_ofNat, comparison_growth_scale] using h
  have hlevel := comparison_derivative_level_bound k t f ((1 / 20 : ℝ) * ((2 : ℝ) ^ t) ^ (k + 1)) hsmall
  have hcomparison : DerivativeComparison k t f :=
    Submission.Forrelation.gaussian_path_assembly k t f
      (Submission.Forrelation.gaussian_link_transfer k t f)
  have hbound := hcomparison
    ((2 : ℝ) ^ (k + 2) * ((1 / 20 : ℝ) * ((2 : ℝ) ^ t) ^ (k + 1)))
    (by positivity) hlevel
  simpa only [comparison_constant] using hbound
