import Mathlib

/-! The homogeneous determinant of a quadratic level is affine in its
intercept. A nonsingular affine Hessian therefore has one critical level. -/
namespace Submission.Obl.k4_profile_adapted_quadratic_completion.QuadraticRuling

open Matrix

/-- The four by four quadratic part of a homogeneous five-variable form. -/
def quadraticBlock (A : Matrix (Fin 5) (Fin 5) ℝ) : Matrix (Fin 4) (Fin 4) ℝ :=
  A.submatrix Fin.castSucc Fin.castSucc

/-- Subtraction of a scalar from the affine quadratic polynomial. -/
def levelMatrix (A : Matrix (Fin 5) (Fin 5) ℝ) (c : ℝ) :
    Matrix (Fin 5) (Fin 5) ℝ :=
  A.updateRow 4 (A 4 + (-c) • Pi.single 4 1)

@[simp] theorem levelMatrix_apply (A : Matrix (Fin 5) (Fin 5) ℝ) (c : ℝ)
    (i j : Fin 5) : levelMatrix A c i j = A i j - if i = 4 ∧ j = 4 then c else 0 := by
  by_cases hi : i=4 <;> by_cases hj : j=4 <;>
    simp [levelMatrix, Matrix.updateRow, Function.update, Pi.single_apply, hi, hj, sub_eq_add_neg]

theorem levelMatrix_symm (A : Matrix (Fin 5) (Fin 5) ℝ) (hA : A.IsSymm) (c : ℝ) :
    (levelMatrix A c).IsSymm := by
  apply Matrix.IsSymm.ext
  intro i j
  simp only [levelMatrix_apply, hA.apply i j, and_comm]

theorem levelMatrix_bound (A : Matrix (Fin 5) (Fin 5) ℝ) (c : ℝ) {H : ℝ}
    (hH : 0 ≤ H) (hA : ∀ i j, |A i j| ≤ H) (hc : |c| ≤ H) :
    ∀ i j, |levelMatrix A c i j| ≤ 2*H := by
  intro i j
  rw [levelMatrix_apply]
  split_ifs
  · exact (abs_sub _ _).trans (by linarith [hA i j])
  · simpa only [sub_zero] using (hA i j).trans (by linarith)

theorem bilinear_levelMatrix (A : Matrix (Fin 5) (Fin 5) ℝ) (c : ℝ)
    (x y : Fin 5 → ℝ) :
    (levelMatrix A c).toBilin' x y = A.toBilin' x y - c*x 4*y 4 := by
  simp only [Matrix.toBilin'_apply, levelMatrix_apply, Fin.sum_univ_succ]
  norm_num
  ring

private theorem det_single_last_row (A : Matrix (Fin 5) (Fin 5) ℝ) :
    (A.updateRow 4 (Pi.single 4 1)).det = (quadraticBlock A).det := by
  have hfour : (4 : Fin 5).succAbove = (Fin.castSucc : Fin 4 → Fin 5) := by
    funext i
    fin_cases i <;> rfl
  have hsub : (A.updateRow 4 (Pi.single 4 1)).submatrix
      (4 : Fin 5).succAbove (4 : Fin 5).succAbove = quadraticBlock A := by
    ext i j
    fin_cases i <;> fin_cases j <;> rfl
  rw [Matrix.det_succ_row _ 4]
  simp only [Fin.sum_univ_succ, Fin.val_zero, Fin.val_succ]
  norm_num [Matrix.updateRow, Function.update, Pi.single_apply] at *
  exact hsub.symm ▸ rfl

/-- The determinant identity has no eigenvalue choices and keeps the
actual original homogeneous matrix. -/
theorem det_levelMatrix (A : Matrix (Fin 5) (Fin 5) ℝ) (c : ℝ) :
    (levelMatrix A c).det = A.det - c * (quadraticBlock A).det := by
  rw [levelMatrix, Matrix.det_updateRow_add, Matrix.updateRow_eq_self,
    Matrix.det_updateRow_smul, det_single_last_row]
  ring

/-- Away from singular Hessians, a small homogeneous determinant puts the
intercept close to a SINGLE center determined before selecting the source. -/
theorem critical_intercept_bound (A : Matrix (Fin 5) (Fin 5) ℝ) (c : ℝ)
    (hdet : (quadraticBlock A).det ≠ 0) {M : ℝ}
    (hM : |(levelMatrix A c).det| ≤ M) :
    |c - A.det / (quadraticBlock A).det| ≤ M / |(quadraticBlock A).det| := by
  have hpos : 0 < |(quadraticBlock A).det| := abs_pos.mpr hdet
  apply (le_div_iff₀ hpos).mpr
  calc
    |c - A.det / (quadraticBlock A).det| * |(quadraticBlock A).det| =
        |(levelMatrix A c).det| := by
      rw [← abs_mul, det_levelMatrix]
      have he : (c - A.det / (quadraticBlock A).det) * (quadraticBlock A).det =
          -(A.det - c * (quadraticBlock A).det) := by field_simp; ring
      rw [he, abs_neg]
    _ ≤ M := hM

end Submission.Obl.k4_profile_adapted_quadratic_completion.QuadraticRuling
