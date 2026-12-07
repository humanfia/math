import Mathlib

open Real Equiv

noncomputable abbrev putnam_1986_b2_solution : Finset (ℂ × ℂ × ℂ) :=
  {((0 : ℂ), (0 : ℂ), (0 : ℂ)), ((0 : ℂ), (-1 : ℂ), (1 : ℂ)),
    ((1 : ℂ), (0 : ℂ), (-1 : ℂ)), ((-1 : ℂ), (1 : ℂ), (0 : ℂ))}
-- {(0, 0, 0), (0, -1, 1), (1, 0, -1), (-1, 1, 0)}
/--
Prove that there are only a finite number of possibilities for the ordered triple $T=(x-y,y-z,z-x)$, where $x,y,z$ are complex numbers satisfying the simultaneous equations
\[
x(x-1)+2yz = y(y-1)+2zx = z(z-1)+2xy,
\]
and list all such triples $T$.
-/
theorem putnam_1986_b2
: ({T : ℂ × ℂ × ℂ | ∃ x y z : ℂ, T = (x - y, y - z, z - x) ∧ x * (x - 1) + 2 * y * z = y * (y - 1) + 2 * z * x ∧ y * (y - 1) + 2 * z * x = z * (z - 1) + 2 * x * y} = putnam_1986_b2_solution) :=
by
  classical
  ext T
  constructor
  · rintro ⟨x, y, z, rfl, hxy, hyz⟩
    let A : ℂ := x - y
    let B : ℂ := y - z
    let C : ℂ := z - x
    have hsum : A + B + C = 0 := by
      dsimp [A, B, C]
      ring
    have hA : A * (A + 2 * B - 1) = 0 := by
      have hdiff :
          x * (x - 1) + 2 * y * z - (y * (y - 1) + 2 * z * x) = 0 :=
        sub_eq_zero.mpr hxy
      dsimp [A, B]
      ring_nf at hdiff ⊢
      exact hdiff
    have hB : B * (B + 2 * C - 1) = 0 := by
      have hdiff :
          y * (y - 1) + 2 * z * x - (z * (z - 1) + 2 * x * y) = 0 :=
        sub_eq_zero.mpr hyz
      dsimp [B, C]
      ring_nf at hdiff ⊢
      exact hdiff
    have hzx :
        z * (z - 1) + 2 * x * y = x * (x - 1) + 2 * y * z := by
      exact hyz.symm.trans hxy.symm
    have hC : C * (C + 2 * A - 1) = 0 := by
      have hdiff :
          z * (z - 1) + 2 * x * y - (x * (x - 1) + 2 * y * z) = 0 :=
        sub_eq_zero.mpr hzx
      dsimp [C, A]
      ring_nf at hdiff ⊢
      exact hdiff
    have hcases :
        (A, B, C) = ((0 : ℂ), (0 : ℂ), (0 : ℂ)) ∨
          (A, B, C) = ((0 : ℂ), (-1 : ℂ), (1 : ℂ)) ∨
          (A, B, C) = ((1 : ℂ), (0 : ℂ), (-1 : ℂ)) ∨
          (A, B, C) = ((-1 : ℂ), (1 : ℂ), (0 : ℂ)) := by
      rcases mul_eq_zero.mp hA with hA0 | hA1
      · rcases mul_eq_zero.mp hC with hC0 | hC1
        · have hB0 : B = 0 := by
            calc
              B = A + B + C - A - C := by ring
              _ = 0 := by rw [hsum, hA0, hC0]; ring
          left
          simp [hA0, hB0, hC0]
        · have hCeq : C = 1 := by
            calc
              C = C + 2 * A - 1 + 1 - 2 * A := by ring
              _ = 1 := by rw [hC1, hA0]; ring
          have hBeq : B = -1 := by
            calc
              B = A + B + C - A - C := by ring
              _ = -1 := by rw [hsum, hA0, hCeq]; ring
          right
          left
          simp [hA0, hBeq, hCeq]
      · rcases mul_eq_zero.mp hB with hB0 | hB1
        · have hAeq : A = 1 := by
            calc
              A = A + 2 * B - 1 + 1 - 2 * B := by ring
              _ = 1 := by rw [hA1, hB0]; ring
          have hCeq : C = -1 := by
            calc
              C = A + B + C - A - B := by ring
              _ = -1 := by rw [hsum, hAeq, hB0]; ring
          right
          right
          left
          simp [hAeq, hB0, hCeq]
        · rcases mul_eq_zero.mp hC with hC0 | hC1
          · have hBeq : B = 1 := by
              calc
                B = B + 2 * C - 1 + 1 - 2 * C := by ring
                _ = 1 := by rw [hB1, hC0]; ring
            have hAeq : A = -1 := by
              calc
                A = A + B + C - B - C := by ring
                _ = -1 := by rw [hsum, hBeq, hC0]; ring
            right
            right
            right
            simp [hAeq, hBeq, hC0]
          · have hbad : (-3 : ℂ) = 0 := by
              calc
                (-3 : ℂ) =
                    (A + 2 * B - 1) + (B + 2 * C - 1) +
                      (C + 2 * A - 1) - 3 * (A + B + C) := by ring
                _ = 0 := by rw [hA1, hB1, hC1, hsum]; ring
            norm_num at hbad
    simpa [putnam_1986_b2_solution, A, B, C] using hcases
  · intro hT
    simp [putnam_1986_b2_solution] at hT
    rcases hT with rfl | rfl | rfl | rfl
    · exact ⟨0, 0, 0, by norm_num, by norm_num, by norm_num⟩
    · exact ⟨0, 0, 1, by norm_num, by norm_num, by norm_num⟩
    · exact ⟨1, 0, 0, by norm_num, by norm_num, by norm_num⟩
    · exact ⟨0, 1, 0, by norm_num, by norm_num, by norm_num⟩
