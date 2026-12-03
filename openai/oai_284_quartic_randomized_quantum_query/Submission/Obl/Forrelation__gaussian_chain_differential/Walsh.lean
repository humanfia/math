import Mathlib
import Submission.Lib.ForrelationSupport.WalshMatrix

set_option autoImplicit false

namespace Submission.Obl.Forrelation__gaussian_chain_differential

noncomputable section

/-- The shared real Walsh matrix, with the frozen bit-address convention. -/
abbrev walsh := Submission.Lib.ForrelationSupport.walsh

@[simp] theorem walsh_def (t : ℕ) (i j : Fin (4 ^ t)) :
    walsh t i j =
      (∏ b : Fin (2 * t), if i.val.testBit b.val && j.val.testBit b.val
        then (-1 : ℝ) else 1) / (2 : ℝ) ^ t := rfl

theorem walsh_symm (t : ℕ) (i j : Fin (4 ^ t)) : walsh t i j = walsh t j i :=
  Submission.Lib.ForrelationSupport.walsh_symm t i j

@[simp] theorem walsh_sq (t : ℕ) (i j : Fin (4 ^ t)) :
    walsh t i j ^ 2 = 1 / (4 : ℝ) ^ t := by
  change Submission.Lib.ForrelationSupport.walsh t i j ^ 2 = 1 / (4 : ℝ) ^ t
  rw [Submission.Lib.ForrelationSupport.walsh_eq_kernel_div, div_pow,
    Submission.Lib.ForrelationSupport.walshKernel_sq,
    Submission.Lib.ForrelationSupport.square_two_pow]

/-- Row orthogonality, in the orientation used by the frontier calculation. -/
theorem walsh_orthogonal (t : ℕ) (i j : Fin (4 ^ t)) :
    (∑ a, walsh t i a * walsh t j a) = if i = j then 1 else 0 := by
  simpa only [walsh_symm] using Submission.Lib.ForrelationSupport.walsh_orthogonal t i j

/-- The shared Walsh isometry, expressed as an elementary sum of squares. -/
theorem walsh_sum_sq (t : ℕ) (v : Fin (4 ^ t) → ℝ) :
    (∑ j, (∑ i, walsh t i j * v i) ^ 2) = ∑ i, v i ^ 2 := by
  simpa only [dotProduct, Matrix.mulVec, Submission.Lib.ForrelationSupport.walshMatrix,
    Matrix.of_apply, pow_two, walsh_symm] using
      Submission.Lib.ForrelationSupport.walsh_preserves_dotProduct t v v

end

end Submission.Obl.Forrelation__gaussian_chain_differential
