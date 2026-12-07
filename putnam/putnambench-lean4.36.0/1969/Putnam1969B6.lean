import Mathlib

open Matrix Filter Topology Set Nat

/--
Let $A$ be a $3 \times 2$ matrix and $B$ be a $2 \times 3$ matrix such that $$AB =
\begin{pmatrix}
8 & 2 & -2 \\
2 & 5 & 4 \\
-2 & 4 & 5
\end{pmatrix}.
$$ Prove that $$BA =
\begin{pmatrix}
9 & 0 \\
0 & 9
\end{pmatrix}.$$
-/
theorem putnam_1969_b6
(A : Matrix (Fin 3) (Fin 2) ℝ)
(B : Matrix (Fin 2) (Fin 3) ℝ)
(p : Fin 3 → Fin 3 → ℝ)
(hp : p 0 0 = 8 ∧ p 0 1 = 2 ∧ p 0 2 = -2 ∧
p 1 0 = 2 ∧ p 1 1 = 5 ∧ p 1 2 = 4 ∧
p 2 0 = -2 ∧ p 2 1 = 4 ∧ p 2 2 = 5)
(hAB : A * B = Matrix.of p)
: B * A = 9 * (1 : Matrix (Fin 2) (Fin 2) ℝ) :=
by
  rcases hp with ⟨hp00, hp01, hp02, hp10, hp11, hp12, hp20, hp21, hp22⟩
  let r : Fin 2 → Fin 3 := fun i => Fin.castLE (by decide : 2 ≤ 3) i
  let X : Matrix (Fin 2) (Fin 2) ℝ := A.submatrix r id
  let Y : Matrix (Fin 2) (Fin 2) ℝ := B.submatrix id r
  let Q : Matrix (Fin 2) (Fin 2) ℝ := (Matrix.of p).submatrix r r
  let C : Matrix (Fin 2) (Fin 2) ℝ := B * A
  have hXY : X * Y = Q := by
    dsimp [X, Y, Q]
    rw [← Matrix.submatrix_mul A B r id r Function.bijective_id, hAB]
  have hQdet : Q.det = 36 := by
    dsimp [Q, r]
    rw [Matrix.det_fin_two]
    simp only [Matrix.submatrix_apply, Matrix.of_apply]
    simp [hp00, hp01, hp10, hp11]
    norm_num
  have hdetXY : X.det * Y.det = 36 := by
    rw [← Matrix.det_mul, hXY, hQdet]
  have hXdet_ne : X.det ≠ 0 := by
    intro h
    rw [h, zero_mul] at hdetXY
    norm_num at hdetXY
  have hYdet_ne : Y.det ≠ 0 := by
    intro h
    rw [h, mul_zero] at hdetXY
    norm_num at hdetXY
  have hXunit : IsUnit X.det := isUnit_iff_ne_zero.mpr hXdet_ne
  have hYunit : IsUnit Y.det := isUnit_iff_ne_zero.mpr hYdet_ne
  have hP2 : Matrix.of p * Matrix.of p = 9 * Matrix.of p := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [Matrix.mul_apply, Fin.sum_univ_three, Matrix.of_apply, Matrix.ofNat_apply,
        hp00, hp01, hp02, hp10, hp11, hp12, hp20, hp21, hp22]
    all_goals norm_num
  have hXBall : X * B = (A * B).submatrix r id := by
    simpa [X] using (Matrix.submatrix_mul A B r id id Function.bijective_id).symm
  have hAY : A * Y = (A * B).submatrix id r := by
    simpa [Y] using (Matrix.submatrix_mul A B id id r Function.bijective_id).symm
  have hXCY_sub : X * C * Y = ((A * B) * (A * B)).submatrix r r := by
    calc
      X * C * Y = (X * B) * (A * Y) := by
        dsimp [C]
        simp [Matrix.mul_assoc]
      _ = (A * B).submatrix r id * (A * B).submatrix id r := by
        rw [hXBall, hAY]
      _ = ((A * B) * (A * B)).submatrix r r := by
        rw [← Matrix.submatrix_mul (A * B) (A * B) r id r Function.bijective_id]
  have hXCY : X * C * Y = 9 * Q := by
    rw [hXCY_sub, hAB, hP2]
    dsimp [Q]
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [Matrix.submatrix_apply, Matrix.mul_apply, Matrix.of_apply, Matrix.ofNat_apply]
  have hXCY' : X * C * Y = X * (9 * (1 : Matrix (Fin 2) (Fin 2) ℝ)) * Y := by
    rw [hXCY, ← hXY]
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [Matrix.mul_apply, Fin.sum_univ_two, Matrix.ofNat_apply]
    all_goals ring
  have hcancel : C = 9 * (1 : Matrix (Fin 2) (Fin 2) ℝ) := by
    have hleft : C * Y = (9 * (1 : Matrix (Fin 2) (Fin 2) ℝ)) * Y := by
      have h := congrArg (fun M => X⁻¹ * M) hXCY'
      simpa [← Matrix.mul_assoc, Matrix.nonsing_inv_mul X hXunit] using h
    have hright := congrArg (fun M => M * Y⁻¹) hleft
    simpa [Matrix.mul_assoc, Matrix.mul_nonsing_inv Y hYunit] using hright
  exact hcancel
