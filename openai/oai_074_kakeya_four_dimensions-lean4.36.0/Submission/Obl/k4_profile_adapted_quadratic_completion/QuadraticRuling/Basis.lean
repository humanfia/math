import Submission.Obl.k4_profile_adapted_quadratic_completion.QuadraticRuling.Determinant
import Submission.Obl.k4_profile_adapted_quadratic_completion.QuadraticRuling.Pencil

namespace Submission.Obl.k4_profile_adapted_quadratic_completion.QuadraticRuling

open Matrix

def affinePoint (x : Fin 4 → ℝ) : Fin 5 → ℝ := ![x 0,x 1,x 2,x 3,1]
def affineDirection (v : Fin 3 → ℝ) : Fin 5 → ℝ := ![1,v 0,v 1,v 2,0]
def pencilDirection (e : Fin 3 → ℝ) : Fin 5 → ℝ := ![0,e 0,e 1,e 2,0]

/-- Complete a genuine affine pencil by the two unused coordinate axes.
Its determinant is the first spatial separation in the pencil. -/
def pencilBasis (x : Fin 4 → ℝ) (v e : Fin 3 → ℝ) :
    Matrix (Fin 5) (Fin 5) ℝ :=
  !![x 0, 1,   0,   0, 0;
     x 1, v 0, e 0, 0, 0;
     x 2, v 1, e 1, 1, 0;
     x 3, v 2, e 2, 0, 1;
     1,   0,   0,   0, 0]

theorem det_pencilBasis (x : Fin 4 → ℝ) (v e : Fin 3 → ℝ) :
    (pencilBasis x v e).det = e 0 := by
  have hfour : (4 : Fin 5).succAbove = (Fin.castSucc : Fin 4 → Fin 5) := by
    funext i
    fin_cases i <;> rfl
  rw [Matrix.det_succ_row _ 4]
  simp [pencilBasis, hfour, Fin.sum_univ_succ, Matrix.submatrix_apply,
    Matrix.det_succ_row_zero]
  norm_num

/-- Matrix congruence is the Gram matrix of its ACTUAL columns. -/
theorem gram_entry (A T : Matrix (Fin 5) (Fin 5) ℝ) (i j : Fin 5) :
    (T.transpose * A * T) i j =
      A.toBilin' (fun k => T k i) (fun k => T k j) := by
  simp only [Matrix.toBilin'_apply, Matrix.mul_apply, Matrix.transpose_apply,
    Finset.sum_mul, Finset.mul_sum, mul_assoc]
  rw [Finset.sum_comm]

/-- The first three columns are the point, one genuine line direction,
and its genuine velocity difference. -/
theorem pencilBasis_column (x : Fin 4 → ℝ) (v e : Fin 3 → ℝ) (i : Fin 3) :
    (fun k => pencilBasis x v e k i.castSucc.castSucc) =
      ![affinePoint x, affineDirection v, pencilDirection e] i := by
  funext k
  fin_cases i <;> fin_cases k <;> rfl

/-- An actual three by three grid of fitted row values produces a
small homogeneous determinant. The ambient Gram bound is explicit. -/
theorem determinant_of_pencil_fits (A : Matrix (Fin 5) (Fin 5) ℝ)
    (hA : A.IsSymm) (x : Fin 4 → ℝ) (v e : Fin 3 → ℝ)
    {E M : ℝ} (hE : 0 ≤ E) (hM : 0 ≤ M)
    (hfit : ∀ i j : Fin 3,
      |A.toBilin' (affinePoint x + signedGrid j •
          (affineDirection v + signedGrid i • pencilDirection e))
        (affinePoint x + signedGrid j •
          (affineDirection v + signedGrid i • pencilDirection e))| ≤ E)
    (hbound : ∀ i j, |((pencilBasis x v e).transpose * A * pencilBasis x v e) i j| ≤ M) :
    |e 0| ^ 2 * |A.det| ≤ 480 * E * M ^ 4 := by
  have hsym : ∀ a b, A.toBilin' a b = A.toBilin' b a := by
    intro a b
    simp only [Matrix.toBilin'_apply]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro i _
    apply Finset.sum_congr rfl
    intro j _
    rw [hA.apply i j]
    ring
  have hgram := pencil_gram_bounds A.toBilin' hsym (affinePoint x)
    (affineDirection v) (pencilDirection e) hE hfit
  have hcorner : ∀ i j : Fin 5, i.val < 3 → j.val < 3 →
      |((pencilBasis x v e).transpose * A * pencilBasis x v e) i j| ≤ 4*E := by
    intro i j hi hj
    let i' : Fin 3 := ⟨i.val,hi⟩
    let j' : Fin 3 := ⟨j.val,hj⟩
    have hi' : i'.castSucc.castSucc = i := rfl
    have hj' : j'.castSucc.castSucc = j := rfl
    rw [gram_entry, ← hi', ← hj', pencilBasis_column, pencilBasis_column]
    exact hgram i' j'
  have h := abs_det_le_of_small_gram_corner A (pencilBasis x v e)
    (by positivity : 0 ≤ 4*E) hM hbound hcorner
  rw [det_pencilBasis] at h
  convert h using 1 <;> ring

end Submission.Obl.k4_profile_adapted_quadratic_completion.QuadraticRuling
