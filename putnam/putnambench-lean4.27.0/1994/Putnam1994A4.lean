import Mathlib

open Filter Topology

private lemma putnam_1994_a4_unit_det_of_invertible
    {M : Matrix (Fin 2) (Fin 2) ℤ} (hM : Nonempty (Invertible M)) : IsUnit M.det := by
  rcases hM with ⟨hM⟩
  letI := hM
  exact Matrix.isUnit_det_of_invertible M

private lemma putnam_1994_a4_det_formula
    (A B : Matrix (Fin 2) (Fin 2) ℤ) (n : ℤ) :
    Matrix.det (A + n • B) =
      (A 0 0 + n * B 0 0) * (A 1 1 + n * B 1 1) -
      (A 0 1 + n * B 0 1) * (A 1 0 + n * B 1 0) := by
  simp [Matrix.det_fin_two, Matrix.mul_apply, Matrix.intCast_apply]

private lemma putnam_1994_a4_integer_units_next
    {x0 x1 x2 x3 x4 x5 : ℤ}
    (h0 : IsUnit x0) (h1 : IsUnit x1) (h2 : IsUnit x2)
    (h3 : IsUnit x3) (h4 : IsUnit x4)
    (r0 : x3 - 3 * x2 + 3 * x1 - x0 = 0)
    (r1 : x4 - 3 * x3 + 3 * x2 - x1 = 0)
    (r2 : x5 - 3 * x4 + 3 * x3 - x2 = 0) : IsUnit x5 := by
  rw [Int.isUnit_iff]
  rcases Int.isUnit_eq_one_or h0 with rfl | rfl <;>
  rcases Int.isUnit_eq_one_or h1 with rfl | rfl <;>
  rcases Int.isUnit_eq_one_or h2 with rfl | rfl <;>
  rcases Int.isUnit_eq_one_or h3 with rfl | rfl <;>
  rcases Int.isUnit_eq_one_or h4 with rfl | rfl <;>
  omega

/--
Let $A$ and $B$ be $2 \times 2$ matrices with integer entries such that $A$, $A+B$, $A+2B$, $A+3B$, and $A+4B$ are all invertible matrices whose inverses have integer entries. Show that $A+5B$ is invertible and that its inverse has integer entries.
-/
theorem putnam_1994_a4
  (A B : Matrix (Fin 2) (Fin 2) ℤ)
  (ABinv : Nonempty (Invertible A) ∧
    Nonempty (Invertible (A + B)) ∧
    Nonempty (Invertible (A + 2 * B)) ∧
    Nonempty (Invertible (A + 3 * B)) ∧
    Nonempty (Invertible (A + 4 * B)))
  : Nonempty (Invertible (A + 5 * B)) :=
by
  let D : ℤ → ℤ := fun n => Matrix.det (A + n • B)
  have hD0 : IsUnit (D 0) := by
    simpa [D] using putnam_1994_a4_unit_det_of_invertible ABinv.1
  have hD1 : IsUnit (D 1) := by
    simpa [D] using putnam_1994_a4_unit_det_of_invertible ABinv.2.1
  have hD2 : IsUnit (D 2) := by
    simpa [D] using putnam_1994_a4_unit_det_of_invertible ABinv.2.2.1
  have hD3 : IsUnit (D 3) := by
    simpa [D] using putnam_1994_a4_unit_det_of_invertible ABinv.2.2.2.1
  have hD4 : IsUnit (D 4) := by
    simpa [D] using putnam_1994_a4_unit_det_of_invertible ABinv.2.2.2.2
  have hrel (n : ℤ) : D (n + 3) - 3 * D (n + 2) + 3 * D (n + 1) - D n = 0 := by
    dsimp [D]
    rw [putnam_1994_a4_det_formula A B (n + 3),
      putnam_1994_a4_det_formula A B (n + 2),
      putnam_1994_a4_det_formula A B (n + 1), putnam_1994_a4_det_formula A B n]
    ring
  have hrel0 : D 3 - 3 * D 2 + 3 * D 1 - D 0 = 0 := by
    simpa using hrel 0
  have hrel1 : D 4 - 3 * D 3 + 3 * D 2 - D 1 = 0 := by
    simpa using hrel 1
  have hrel2 : D 5 - 3 * D 4 + 3 * D 3 - D 2 = 0 := by
    simpa using hrel 2
  have hD5 : IsUnit (D 5) :=
    putnam_1994_a4_integer_units_next hD0 hD1 hD2 hD3 hD4 hrel0 hrel1 hrel2
  refine ⟨Matrix.invertibleOfIsUnitDet (A + 5 * B) ?_⟩
  simpa [D] using hD5
