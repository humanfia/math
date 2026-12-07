import Submission.Obl.Forrelation__gaussian_chain_differential.Chain

set_option autoImplicit false

namespace Submission.Obl.Forrelation__gaussian_chain_differential

noncomputable section

open Submission.Obl.Quartic__forrelation_integer_program

/-- The frozen path polynomial, with `r` edges and `r+1` vertex blocks. -/
def pathPolynomial (t r : ℕ) (z : Fin (r + 1) × Fin (4 ^ t) → ℝ) : ℝ :=
  (∑ p : Fin (r + 1) → Fin (4 ^ t), (∏ h, z (h, p h)) *
    (∏ h : Fin r, ∏ b : Fin (2 * t),
      if (p h.castSucc).val.testBit b.val && (p h.succ).val.testBit b.val
      then (-1 : ℝ) else 1)) / ((4 : ℝ) ^ t * (2 : ℝ) ^ (t * r))

/-- A path polynomial is smooth on all block inputs. -/
theorem pathPolynomial_contDiff (t r : ℕ) : ContDiff ℝ 1 (pathPolynomial t r) := by
  unfold pathPolynomial
  fun_prop

/-- Moving the edge normalization into the kernel turns the path polynomial into a matrix chain. -/
theorem pathPolynomial_eq_chain (t r : ℕ) (z : Fin (r + 1) × Fin (4 ^ t) → ℝ) :
    pathPolynomial t r z =
      (∑ i, WeightedChain.vector (walsh t) r (fun h i => z (h, i)) i) / (4 : ℝ) ^ t := by
  rw [← WeightedChain.path_sum]
  simp only [walsh_def, Finset.prod_div_distrib, Finset.prod_const, Finset.card_univ,
    Fintype.card_fin, ← pow_mul, ← Finset.sum_div, ← mul_div_assoc, div_div]
  simp only [pathPolynomial, mul_comm]

/-- Bounded block inputs give a bounded normalized path polynomial. -/
theorem pathPolynomial_abs_le_one (t r : ℕ) (z : Fin (r + 1) × Fin (4 ^ t) → ℝ)
    (hz : ∀ h i, |z (h, i)| ≤ 1) : |pathPolynomial t r z| ≤ 1 := by
  rw [pathPolynomial_eq_chain]
  simpa using chain_average_abs_le_one (walsh t)
    (fun v => by simpa only [walsh_symm] using walsh_sum_sq t v) r (fun h i => z (h, i)) hz

end

end Submission.Obl.Forrelation__gaussian_chain_differential
