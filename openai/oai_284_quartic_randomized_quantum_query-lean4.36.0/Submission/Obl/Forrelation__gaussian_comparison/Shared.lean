import Submission.Obl.Forrelation__gaussian_comparison.Interfaces
import Submission.Lib.ForrelationSupport.FourierBridge

namespace Submission.Obl.Forrelation__gaussian_comparison

/-- Match the frozen normalized formula to the accepted extension calculus. -/
theorem comparisonDerivative_eq_extension (k t : ℕ)
    (f : (Fin ((k + 2) * (4 ^ t)) → Bool) → ℝ)
    (y : Fin ((k + 2) * (4 ^ t)) → ℝ)
    (S : Finset (Fin ((k + 2) * (4 ^ t)))) :
    comparisonDerivative k t f y S =
      Submission.Lib.ForrelationSupport.extensionDerivative f y S := by
  classical
  have hprod (a : Fin ((k + 2) * (4 ^ t)) → Bool) :
      (∏ i, if i ∈ S then Submission.Lib.ForrelationSupport.bitSign (a i) / 2 else
        (1 + Submission.Lib.ForrelationSupport.bitSign (a i) * y i) / 2) =
      ((∏ i ∈ S, if a i then (-1 : ℝ) else 1) *
        (∏ i ∈ Finset.univ \ S, (1 + (if a i then (-1 : ℝ) else 1) * y i))) /
          (2 : ℝ) ^ ((k + 2) * (4 ^ t)) := by
    simp_rw [← ite_div]
    rw [Finset.prod_div_distrib]
    simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    have h₁ : (Finset.univ : Finset (Fin ((k + 2) * (4 ^ t)))).filter
        (fun i => i ∈ S) = S := by ext i; simp
    have h₂ : (Finset.univ : Finset (Fin ((k + 2) * (4 ^ t)))).filter
        (fun i => i ∉ S) = Finset.univ \ S := by ext i; simp
    rw [Finset.prod_ite (p := fun i => i ∈ S), h₁, h₂]
    rfl
  unfold comparisonDerivative Submission.Lib.ForrelationSupport.extensionDerivative
  rw [Finset.sum_div]
  apply Finset.sum_congr rfl
  intro a _
  rw [hprod]
  ring

/-- Use the accepted restriction estimate at the sole degree needed by the path proof. -/
theorem comparison_derivative_level_bound (k t : ℕ)
    (f : (Fin ((k + 2) * (4 ^ t)) → Bool) → ℝ) (B : ℝ)
    (hB : ∀ rho : Fin ((k + 2) * (4 ^ t)) → Option Bool,
      (∑ S ∈ (Finset.univ : Finset (Fin ((k + 2) * (4 ^ t)))).powersetCard (k + 2),
        |(∑ a : Fin ((k + 2) * (4 ^ t)) → Bool,
          f (fun i => (rho i).getD (a i)) *
            (∏ i ∈ S, if a i then (-1 : ℝ) else 1)) /
              (2 : ℝ) ^ ((k + 2) * (4 ^ t))|) ≤ B)
    (y : Fin ((k + 2) * (4 ^ t)) → ℝ)
    (hy : ∀ i, |y i| ≤ (1 / 2 : ℝ)) :
    (∑ S ∈ (Finset.univ : Finset (Fin ((k + 2) * (4 ^ t)))).powersetCard (k + 2),
      |comparisonDerivative k t f y S|) ≤ (2 : ℝ) ^ (k + 2) * B := by
  have h := Submission.Lib.ForrelationSupport.derivativeLevel_le_fourierLevel_restrictions
    ((k + 2) * (4 ^ t)) (k + 2) f y hy B hB
  simpa only [Submission.Lib.ForrelationSupport.derivativeLevel,
    comparisonDerivative_eq_extension] using h

end Submission.Obl.Forrelation__gaussian_comparison
