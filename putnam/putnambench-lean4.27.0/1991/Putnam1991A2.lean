import Mathlib

open Filter Topology

abbrev putnam_1991_a2_solution : Prop := False
-- False
/--
Let $\mathbf{A}$ and $\mathbf{B}$ be different $n \times n$ matrices with real entries. If $\mathbf{A}^3=\mathbf{B}^3$ and $\mathbf{A}^2\mathbf{B}=\mathbf{B}^2\mathbf{A}$, can $\mathbf{A}^2+\mathbf{B}^2$ be invertible?
-/
theorem putnam_1991_a2
  (n : ℕ) (hn : 1 ≤ n) :
  putnam_1991_a2_solution ↔ (∃ A B : Matrix (Fin n) (Fin n) ℝ,
    A ≠ B ∧ A ^ 3 = B ^ 3 ∧
    A ^ 2 * B = B ^ 2 * A ∧
    Nonempty (Invertible (A ^ 2 + B ^ 2))) :=
by
  have _hn : 1 ≤ n := hn
  constructor
  · exact False.elim
  · rintro ⟨A, B, hne, hcube, hmul, hInv⟩
    rcases hInv with ⟨hInv⟩
    letI : Invertible (A ^ 2 + B ^ 2) := hInv
    have hzero : (A ^ 2 + B ^ 2) * (A - B) = 0 := by
      calc
        (A ^ 2 + B ^ 2) * (A - B)
            = A ^ 3 - A ^ 2 * B + (B ^ 2 * A - B ^ 3) := by
              noncomm_ring
        _ = B ^ 3 - B ^ 2 * A + (B ^ 2 * A - B ^ 3) := by
              rw [hcube, hmul]
        _ = 0 := by
              noncomm_ring
    have hsub : A - B = 0 := by
      calc
        A - B = 1 * (A - B) := by simp
        _ = ⅟(A ^ 2 + B ^ 2) * ((A ^ 2 + B ^ 2) * (A - B)) := by
          rw [← mul_assoc, invOf_mul_self]
        _ = 0 := by simp [hzero]
    exact hne (sub_eq_zero.mp hsub)
