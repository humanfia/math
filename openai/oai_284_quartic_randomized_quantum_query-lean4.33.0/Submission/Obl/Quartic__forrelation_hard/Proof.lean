import Submission.Obl.Quartic__forrelation_hard.GaussianBasics
import Submission.Obl.Quartic__forrelation_hard.Uniform
import Submission.Obl.Quartic__forrelation_hard.WalshMatrix
import Submission.Obl.Quartic__forrelation_hard.Fooling
import Mathlib.Tactic

namespace Submission.Obl.Quartic__forrelation_hard

/-- Assemble the independent analytic estimates, then use the proved finite
minimax bridge to move the input distribution onto the exact promise. -/
theorem of_components
    (hPromise : ∀ k : ℕ, ∃ t0 : ℕ, ∀ t : ℕ, t0 ≤ t →
      (99 / 100 : ℝ) ≤ (∑ a, if promise k t a = some true then gaussianLaw k t a else 0))
    (hComparison : ∀ k : ℕ, ∃ c : ℝ, 0 < c ∧ ∀ t : ℕ,
      ∀ f : Input k t → ℝ, (∀ a, 0 ≤ f a ∧ f a ≤ 1) →
      (∀ (rho : Fin ((k + 2) * (4 ^ t)) → Option Bool) (ell : ℕ),
        k + 2 ≤ ell → ell ≤ (k + 2) * (k + 1) →
        fourierLevel ((k + 2) * (4 ^ t)) ell (fun a => f (restrictInput rho a)) ≤
          c * (((4 : ℝ) ^ t) ^ ((1 - 1 / (k + 2 : ℝ)) * (ell : ℝ) / 2))) →
      |(∑ a, gaussianLaw k t a * f a) -
        (∑ a, uniform ((k + 2) * (4 ^ t)) a * f a)| ≤ (1 / 10 : ℝ))
    (hFourier : ∀ (k : ℕ) (c : ℝ), 0 < c → ∃ t0 : ℕ, ∀ t : ℕ, t0 ≤ t →
      ∀ T : QueryComplexity.DecisionTree ((k + 2) * (4 ^ t)), T.depth ≤ budget k t →
      ∀ (rho : Fin ((k + 2) * (4 ^ t)) → Option Bool) (ell : ℕ),
        k + 2 ≤ ell → ell ≤ (k + 2) * (k + 1) →
        fourierLevel ((k + 2) * (4 ^ t)) ell
          (fun a => if T.eval (restrictInput rho a) then (1 : ℝ) else 0) ≤
          c * (((4 : ℝ) ^ t) ^ ((1 - 1 / (k + 2 : ℝ)) * (ell : ℝ) / 2))) :
    ∀ k : ℕ, ∃ t0 : ℕ, ∀ t : ℕ, t0 ≤ t →
      ∃ mu : Input k t → ℝ, (∀ a, 0 ≤ mu a) ∧ (∑ a, mu a) = 1 ∧
        (∀ a, promise k t a = none → mu a = 0) ∧
        ∀ T : QueryComplexity.DecisionTree ((k + 2) * (4 ^ t)), T.depth ≤ budget k t →
          (∑ a, if promise k t a = some (T.eval a) then mu a else 0) ≤ (2 / 3 : ℝ) := by
  classical
  intro k
  obtain ⟨tP, htP⟩ := hPromise k
  obtain ⟨c, hc, hCompare⟩ := hComparison k
  obtain ⟨tF, htF⟩ := hFourier k c hc
  obtain ⟨tU, htU⟩ := eventually_uniform_false k
  refine ⟨max tP (max tF tU), ?_⟩
  intro t ht
  have hPt := htP t ((le_max_left _ _).trans ht)
  have hFt := htF t ((le_max_left tF tU).trans ((le_max_right _ _).trans ht))
  have hUt := htU t ((le_max_right tF tU).trans ((le_max_right _ _).trans ht))
  apply hard_distribution_of_approximate_fooling_pair
    (promise k t) (uniform ((k + 2) * (4 ^ t))) (gaussianLaw k t)
    (uniform_weight_nonneg _) (gaussianLaw_nonneg k t)
    (uniform_weight_sum _) (gaussianLaw_sum k t) hUt hPt
  intro T hT
  have hf : ∀ a : Input k t, 0 ≤ (if T.eval a then (1 : ℝ) else 0) ∧
      (if T.eval a then (1 : ℝ) else 0) ≤ 1 := by
    intro a
    cases T.eval a <;> norm_num
  have hh := hCompare t (fun a => if T.eval a then (1 : ℝ) else 0) hf
    (fun rho ell hlo hhi => hFt T hT rho ell hlo hhi)
  simpa only [mul_ite, mul_one, mul_zero] using hh

end Submission.Obl.Quartic__forrelation_hard
