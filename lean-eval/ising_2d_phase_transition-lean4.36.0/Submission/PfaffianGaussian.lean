import Submission.PfaffianDet

open scoped BigOperators

namespace Submission.PfaffianGaussian

open Submission.ExteriorPfaffian Submission.PfaffianDet

noncomputable def finSkewPfaffian (n : ℕ)
    (A : Matrix (Fin (2 * n)) (Fin (2 * n)) ℝ) : ℝ :=
  skewPfaffian n (by simp) A

theorem finSkewPfaffian_zero
    (A : Matrix (Fin 0) (Fin 0) ℝ) :
    finSkewPfaffian 0 A = 1 := by
  rw [finSkewPfaffian, skewPfaffian,
    topExteriorCoefficient_eq_topCoefficient]
  change topCoefficient
      (1 : ExteriorAlgebra ℝ (Coordinate (Fin 0))) /
        ((0 : ℕ).factorial : ℝ) = 1
  have hone : (1 : ExteriorAlgebra ℝ (Coordinate (Fin 0))) =
      wedgeBasis (α := Fin 0) Finset.univ := by
    rw [wedgeBasis, ExteriorAlgebra.basis_apply]
    symm
    apply ExteriorAlgebra.ιMulti_zero_apply
  rw [hone, topCoefficient_wedgeBasis_univ]
  norm_num

def tailIndex (m : ℕ) (i : Fin m) : Fin (m + 2) :=
  ⟨i.val + 2, by omega⟩

noncomputable def eliminationCoeffZero {m : ℕ}
    (A : Matrix (Fin (m + 2)) (Fin (m + 2)) ℝ)
    (r : Fin (m + 2)) : ℝ :=
  if 2 ≤ r.val then -A r 1 / A 0 1 else 0

noncomputable def eliminationCoeffOne {m : ℕ}
    (A : Matrix (Fin (m + 2)) (Fin (m + 2)) ℝ)
    (r : Fin (m + 2)) : ℝ :=
  if 2 ≤ r.val then A r 0 / A 0 1 else 0

noncomputable def eliminationMatrix {m : ℕ}
    (A : Matrix (Fin (m + 2)) (Fin (m + 2)) ℝ) :
    Matrix (Fin (m + 2)) (Fin (m + 2)) ℝ :=
  fun r c =>
    (if r = c then 1 else 0) +
      eliminationCoeffZero A r * (if c = 0 then 1 else 0) +
      eliminationCoeffOne A r * (if c = 1 then 1 else 0)

@[simp]
theorem eliminationCoeffZero_zero {m : ℕ}
    (A : Matrix (Fin (m + 2)) (Fin (m + 2)) ℝ) :
    eliminationCoeffZero A 0 = 0 := by
  simp [eliminationCoeffZero]

@[simp]
theorem eliminationCoeffZero_one {m : ℕ}
    (A : Matrix (Fin (m + 2)) (Fin (m + 2)) ℝ) :
    eliminationCoeffZero A 1 = 0 := by
  simp [eliminationCoeffZero]

@[simp]
theorem eliminationCoeffOne_zero {m : ℕ}
    (A : Matrix (Fin (m + 2)) (Fin (m + 2)) ℝ) :
    eliminationCoeffOne A 0 = 0 := by
  simp [eliminationCoeffOne]

@[simp]
theorem eliminationCoeffOne_one {m : ℕ}
    (A : Matrix (Fin (m + 2)) (Fin (m + 2)) ℝ) :
    eliminationCoeffOne A 1 = 0 := by
  simp [eliminationCoeffOne]

@[simp]
theorem eliminationMatrix_apply_self {m : ℕ}
    (A : Matrix (Fin (m + 2)) (Fin (m + 2)) ℝ)
    (r : Fin (m + 2)) :
    eliminationMatrix A r r = 1 := by
  by_cases hr0 : r = 0
  · subst r
    simp [eliminationMatrix]
  · by_cases hr1 : r = 1
    · subst r
      simp [eliminationMatrix]
    · simp [eliminationMatrix, hr0, hr1]

theorem eliminationMatrix_lowerTriangular {m : ℕ}
    (A : Matrix (Fin (m + 2)) (Fin (m + 2)) ℝ) :
    (eliminationMatrix A).BlockTriangular OrderDual.toDual := by
  intro r c hrc
  have hlt : r < c := hrc
  have hne : r ≠ c := ne_of_lt hlt
  have hc0 : c ≠ 0 := by
    intro hc
    subst c
    exact Fin.not_lt_zero r hlt
  by_cases hc1 : c = 1
  · subst c
    have hr0 : r = 0 := by
      apply Fin.ext
      simp only [Fin.val_zero]
      change r.val < 1 at hlt
      omega
    subst r
    simp [eliminationMatrix]
  · simp [eliminationMatrix, hne, hc0, hc1]

theorem det_eliminationMatrix {m : ℕ}
    (A : Matrix (Fin (m + 2)) (Fin (m + 2)) ℝ) :
    (eliminationMatrix A).det = 1 := by
  rw [Matrix.det_of_lowerTriangular _
    (eliminationMatrix_lowerTriangular A)]
  simp

theorem eliminationMatrix_mul_apply {m : ℕ}
    (A B : Matrix (Fin (m + 2)) (Fin (m + 2)) ℝ)
    (r c : Fin (m + 2)) :
    (eliminationMatrix A * B) r c =
      B r c + eliminationCoeffZero A r * B 0 c +
        eliminationCoeffOne A r * B 1 c := by
  classical
  rw [Matrix.mul_apply]
  simp_rw [eliminationMatrix, add_mul]
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib]
  simp

theorem mul_eliminationMatrix_transpose_apply {m : ℕ}
    (A B : Matrix (Fin (m + 2)) (Fin (m + 2)) ℝ)
    (r c : Fin (m + 2)) :
    (B * (eliminationMatrix A).transpose) r c =
      B r c + eliminationCoeffZero A c * B r 0 +
        eliminationCoeffOne A c * B r 1 := by
  classical
  rw [Matrix.mul_apply]
  simp_rw [Matrix.transpose_apply, eliminationMatrix, mul_add]
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib]
  simp
  ring

noncomputable def eliminatedMatrix {m : ℕ}
    (A : Matrix (Fin (m + 2)) (Fin (m + 2)) ℝ) :
    Matrix (Fin (m + 2)) (Fin (m + 2)) ℝ :=
  eliminationMatrix A * A * (eliminationMatrix A).transpose

theorem eliminatedMatrix_apply {m : ℕ}
    (A : Matrix (Fin (m + 2)) (Fin (m + 2)) ℝ)
    (r c : Fin (m + 2)) :
    eliminatedMatrix A r c =
      (A r c + eliminationCoeffZero A r * A 0 c +
          eliminationCoeffOne A r * A 1 c) +
        eliminationCoeffZero A c *
          (A r 0 + eliminationCoeffZero A r * A 0 0 +
            eliminationCoeffOne A r * A 1 0) +
        eliminationCoeffOne A c *
          (A r 1 + eliminationCoeffZero A r * A 0 1 +
            eliminationCoeffOne A r * A 1 1) := by
  rw [eliminatedMatrix, mul_eliminationMatrix_transpose_apply,
    eliminationMatrix_mul_apply, eliminationMatrix_mul_apply,
    eliminationMatrix_mul_apply]

theorem skew_diagonal_zero {m : ℕ}
    (A : Matrix (Fin (m + 2)) (Fin (m + 2)) ℝ)
    (hskew : ∀ r c, A c r = -A r c) (r : Fin (m + 2)) :
    A r r = 0 := by
  have h := hskew r r
  linarith

def headIndex (m : ℕ) (i : Fin 2) : Fin (m + 2) :=
  ⟨i.val, by omega⟩

theorem eliminatedMatrix_head {m : ℕ}
    (A : Matrix (Fin (m + 2)) (Fin (m + 2)) ℝ)
    (r c : Fin 2) :
    eliminatedMatrix A (headIndex m r) (headIndex m c) =
      A (headIndex m r) (headIndex m c) := by
  fin_cases r <;> fin_cases c <;>
    simp [headIndex, eliminatedMatrix_apply]

theorem tailIndex_val (m : ℕ) (i : Fin m) :
    (tailIndex m i).val = i.val + 2 := rfl

theorem eliminatedMatrix_tail_zero {m : ℕ}
    (A : Matrix (Fin (m + 2)) (Fin (m + 2)) ℝ)
    (hskew : ∀ r c, A c r = -A r c) (hpivot : A 0 1 ≠ 0)
    (i : Fin m) :
    eliminatedMatrix A (tailIndex m i) 0 = 0 := by
  rw [eliminatedMatrix_apply]
  have h00 := skew_diagonal_zero A hskew 0
  have h10 := hskew 0 1
  simp [eliminationCoeffZero, eliminationCoeffOne, tailIndex_val, h00, h10]
  field_simp
  ring

theorem eliminatedMatrix_tail_one {m : ℕ}
    (A : Matrix (Fin (m + 2)) (Fin (m + 2)) ℝ)
    (hskew : ∀ r c, A c r = -A r c) (hpivot : A 0 1 ≠ 0)
    (i : Fin m) :
    eliminatedMatrix A (tailIndex m i) 1 = 0 := by
  rw [eliminatedMatrix_apply]
  have h11 := skew_diagonal_zero A hskew 1
  simp [eliminationCoeffZero, eliminationCoeffOne, tailIndex_val, h11]
  field_simp
  ring

theorem eliminatedMatrix_swap {m : ℕ}
    (A : Matrix (Fin (m + 2)) (Fin (m + 2)) ℝ)
    (hskew : ∀ r c, A c r = -A r c) (r c : Fin (m + 2)) :
    eliminatedMatrix A c r = -eliminatedMatrix A r c := by
  have hA : A.transpose = -A := by
    ext x y
    exact hskew x y
  have htranspose : (eliminatedMatrix A).transpose = -eliminatedMatrix A := by
    calc
      (eliminatedMatrix A).transpose =
          (eliminationMatrix A).transpose.transpose *
            (eliminationMatrix A * A).transpose := by
        rw [eliminatedMatrix, Matrix.transpose_mul]
      _ = eliminationMatrix A *
          (A.transpose * (eliminationMatrix A).transpose) := by
        rw [Matrix.transpose_transpose, Matrix.transpose_mul]
      _ = (eliminationMatrix A * A.transpose) *
          (eliminationMatrix A).transpose := by
        rw [Matrix.mul_assoc]
      _ = -eliminatedMatrix A := by
        rw [hA, Matrix.mul_neg, Matrix.neg_mul, eliminatedMatrix]
  have h := congrArg (fun B => B r c) htranspose
  simpa [Matrix.transpose_apply] using h

theorem eliminatedMatrix_zero_tail {m : ℕ}
    (A : Matrix (Fin (m + 2)) (Fin (m + 2)) ℝ)
    (hskew : ∀ r c, A c r = -A r c) (hpivot : A 0 1 ≠ 0)
    (i : Fin m) :
    eliminatedMatrix A 0 (tailIndex m i) = 0 := by
  have h := eliminatedMatrix_tail_zero A hskew hpivot i
  have hs := eliminatedMatrix_swap A hskew 0 (tailIndex m i)
  linarith

theorem eliminatedMatrix_one_tail {m : ℕ}
    (A : Matrix (Fin (m + 2)) (Fin (m + 2)) ℝ)
    (hskew : ∀ r c, A c r = -A r c) (hpivot : A 0 1 ≠ 0)
    (i : Fin m) :
    eliminatedMatrix A 1 (tailIndex m i) = 0 := by
  have h := eliminatedMatrix_tail_one A hskew hpivot i
  have hs := eliminatedMatrix_swap A hskew 1 (tailIndex m i)
  linarith

noncomputable def eliminatedTail {m : ℕ}
    (A : Matrix (Fin (m + 2)) (Fin (m + 2)) ℝ) :
    Matrix (Fin m) (Fin m) ℝ :=
  fun i j => eliminatedMatrix A (tailIndex m i) (tailIndex m j)

theorem det_eliminatedMatrix {m : ℕ}
    (A : Matrix (Fin (m + 2)) (Fin (m + 2)) ℝ) :
    (eliminatedMatrix A).det = A.det := by
  rw [eliminatedMatrix, Matrix.det_mul, Matrix.det_mul,
    Matrix.det_transpose, det_eliminationMatrix]
  ring

end Submission.PfaffianGaussian
