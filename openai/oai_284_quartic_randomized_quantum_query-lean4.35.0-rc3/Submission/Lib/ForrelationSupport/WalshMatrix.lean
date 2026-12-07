/-
Adapted from: here:o001
Checked workspace proofs by sessions x0011, x0018 and x0021.
-/

import Submission.Lib.ForrelationSupport.Definitions
import Submission.Lib.ForrelationSupport.Forrelation
import Mathlib.Data.Matrix.Mul

namespace Submission.Lib.ForrelationSupport

theorem walsh_eq_kernel_div (t : ℕ) (i j : Fin (4 ^ t)) :
    walsh t i j = walshKernel t i j / (2 : ℝ) ^ t := rfl

theorem walsh_symm (t : ℕ) (i j : Fin (4 ^ t)) : walsh t i j = walsh t j i := by
  rw [walsh_eq_kernel_div, walsh_eq_kernel_div, walshKernel_comm]

/-- Orthogonality of the normalized Walsh matrix in the shared Gaussian definition. -/
theorem walsh_orthogonal (t : ℕ) (i j : Fin (4 ^ t)) :
    (∑ p : Fin (4 ^ t), walsh t p i * walsh t p j) = if i = j then 1 else 0 := by
  classical
  simp only [walsh_eq_kernel_div, div_mul_div_comm, ← Finset.sum_div]
  rw [walshKernel_orthogonality, ← pow_two, square_two_pow]
  split_ifs <;> simp

theorem walsh_column_sq_sum (t : ℕ) (i : Fin (4 ^ t)) :
    (∑ p : Fin (4 ^ t), walsh t p i ^ 2) = 1 := by
  simpa [pow_two] using walsh_orthogonal t i i

noncomputable def walshMatrix (t : ℕ) : Matrix (Fin (4 ^ t)) (Fin (4 ^ t)) ℝ :=
  Matrix.of (walsh t)

theorem walshMatrix_transpose (t : ℕ) : (walshMatrix t).transpose = walshMatrix t := by
  ext i j
  exact walsh_symm t j i

theorem walshMatrix_mul_self (t : ℕ) : walshMatrix t * walshMatrix t = 1 := by
  ext i j
  change (∑ p, walsh t i p * walsh t p j) = (1 : Matrix _ _ ℝ) i j
  simp_rw [walsh_symm t i]
  rw [walsh_orthogonal]
  rfl

/-- The Walsh transform preserves Euclidean inner products. -/
theorem walsh_preserves_dotProduct (t : ℕ) (v w : Fin (4 ^ t) → ℝ) :
    dotProduct (Matrix.mulVec (walshMatrix t) v) (Matrix.mulVec (walshMatrix t) w) =
      dotProduct v w := by
  rw [dotProduct_comm (Matrix.mulVec (walshMatrix t) v) (Matrix.mulVec (walshMatrix t) w),
    ← Matrix.dotProduct_transpose_mulVec (walshMatrix t) v (Matrix.mulVec (walshMatrix t) w),
    walshMatrix_transpose, Matrix.mulVec_mulVec, walshMatrix_mul_self, Matrix.one_mulVec]

end Submission.Lib.ForrelationSupport
