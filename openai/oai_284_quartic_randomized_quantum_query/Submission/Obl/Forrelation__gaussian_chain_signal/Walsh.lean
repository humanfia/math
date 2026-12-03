import Submission.Obl.Forrelation__gaussian_chain_signal.Path
import Submission.Lib.ForrelationSupport.GaussianBasics
import Submission.Lib.ForrelationSupport.WalshMatrix

/-!
Walsh normalization, adapted from our own tree: here:o024, x0076/440d63a.
-/

namespace Submission.Obl.Forrelation__gaussian_chain_signal

noncomputable def walsh (t : ℕ) (i j : Fin (4 ^ t)) : ℝ :=
  ∏ b : Fin (2 * t), if i.val.testBit b.val && j.val.testBit b.val then (-1 : ℝ) else 1

noncomputable def hadamard (t : ℕ) (i j : Fin (4 ^ t)) : ℝ :=
  walsh t i j / (2 : ℝ) ^ t

noncomputable def centeredCDF (x : ℝ) : ℝ :=
  ProbabilityTheory.cdf (ProbabilityTheory.gaussianReal 0 1) x - 1 / 2

noncomputable def frozenPolynomial (k t : ℕ)
    (z : Fin (k + 2) × Fin (4 ^ t) → ℝ) : ℝ :=
  (∑ p : Fin (k + 2) → Fin (4 ^ t), (∏ h : Fin (k + 2), z (h, p h)) *
    (∏ h : Fin (k + 1), walsh t (p h.castSucc) (p h.succ))) /
    ((4 : ℝ) ^ t * (2 : ℝ) ^ (t * (k + 1)))

lemma walsh_sq (t : ℕ) (i j : Fin (4 ^ t)) : (walsh t i j) ^ 2 = 1 :=
  Submission.Lib.ForrelationSupport.walshKernel_sq t i j

lemma two_pow_sq (t : ℕ) : ((2 : ℝ) ^ t) ^ 2 = (4 : ℝ) ^ t :=
  Submission.Lib.ForrelationSupport.square_two_pow t

lemma hadamard_sq (t : ℕ) (i j : Fin (4 ^ t)) :
    (hadamard t i j) ^ 2 = 1 / (4 : ℝ) ^ t := by
  rw [hadamard, div_pow, walsh_sq, two_pow_sq]

lemma hadamard_column_unit (t : ℕ) (j : Fin (4 ^ t)) :
    (∑ i : Fin (4 ^ t), (hadamard t i j) ^ 2) = 1 :=
  Submission.Lib.ForrelationSupport.walsh_column_sq_sum t j

lemma measurable_centeredCDF : Measurable centeredCDF :=
  Submission.Lib.ForrelationSupport.measurable_gaussianCDF

lemma abs_centeredCDF_le_one (x : ℝ) : |centeredCDF x| ≤ 1 := by
  exact (Submission.Lib.ForrelationSupport.abs_gaussianCDF_le_half x).trans (by norm_num)

lemma frozenPolynomial_eq (k t : ℕ)
    (z : Fin (k + 2) × Fin (4 ^ t) → ℝ) :
    frozenPolynomial k t z = pathStatistic k (hadamard t) z := by
  have hp (p : Fin (k + 2) → Fin (4 ^ t)) :
      (∏ h : Fin (k + 1), hadamard t (p h.castSucc) (p h.succ)) =
        (∏ h : Fin (k + 1), walsh t (p h.castSucc) (p h.succ)) /
          (2 : ℝ) ^ (t * (k + 1)) := by
    simp only [hadamard, Finset.prod_div_distrib, Finset.prod_const,
      Finset.card_univ, Fintype.card_fin, ← pow_mul]
  unfold frozenPolynomial pathStatistic
  simp_rw [hp, ← mul_div_assoc]
  rw [← Finset.sum_div, div_div]
  simp only [Nat.cast_pow, Nat.cast_ofNat]
  rw [mul_comm ((2 : ℝ) ^ (t * (k + 1))) ((4 : ℝ) ^ t)]


end Submission.Obl.Forrelation__gaussian_chain_signal
