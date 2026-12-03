import Mathlib

open Filter Topology Nat

abbrev putnam_1990_a5_solution : Prop := False
-- False
/--
If $\mathbf{A}$ and $\mathbf{B}$ are square matrices of the same size such that $\mathbf{ABAB}=\mathbf{0}$, does it follow that $\mathbf{BABA}=\mathbf{0}$?
-/
theorem putnam_1990_a5 :
  putnam_1990_a5_solution ↔
  (∀ n ≥ 1, ∀ A B : Matrix (Fin n) (Fin n) ℝ,
    A * B * A * B = 0 → B * A * B * A = 0) :=
by
  rw [putnam_1990_a5_solution]
  constructor
  · intro h
    exact False.elim h
  · intro h
    let A : Matrix (Fin 3) (Fin 3) ℝ := !![0, 0, 0; 0, 0, 1; 0, 1, 0]
    let B : Matrix (Fin 3) (Fin 3) ℝ := !![0, 0, 1; 0, 1, 0; 0, 0, 0]
    have hABAB : A * B * A * B = 0 := by
      ext i j
      fin_cases i <;> fin_cases j <;> simp [A, B, Matrix.mul_apply, Fin.sum_univ_three]
    have hBABA : B * A * B * A = 0 := h 3 (by norm_num) A B hABAB
    have hentry : (B * A * B * A) 0 2 = (1 : ℝ) := by
      simp [A, B, Matrix.mul_apply, Fin.sum_univ_three]
    have hzero_entry : (B * A * B * A) 0 2 = (0 : ℝ) := by
      simpa using congr_fun (congr_fun hBABA 0) 2
    norm_num [hentry] at hzero_entry
