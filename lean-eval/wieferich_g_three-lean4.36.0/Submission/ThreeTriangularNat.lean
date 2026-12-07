import Submission.ThreeSquareNat

namespace Submission.ThreeTriangularNat

private theorem square_mod_four_le_one (n : ℕ) : n ^ 2 % 4 ≤ 1 := by
  rcases n.even_or_odd with ⟨k, rfl⟩ | ⟨k, rfl⟩
  · rw [show (k + k) ^ 2 = 4 * k ^ 2 by ring]
    simp
  · rw [show (2 * k + 1) ^ 2 = 4 * (k ^ 2 + k) + 1 by ring]
    simp

private theorem odd_of_square_mod_four_eq_one
    (n : ℕ) (hn : n ^ 2 % 4 = 1) :
    ∃ k : ℕ, n = 2 * k + 1 := by
  rcases n.even_or_odd with ⟨k, rfl⟩ | ⟨k, rfl⟩
  · rw [show (k + k) ^ 2 = 4 * k ^ 2 by ring] at hn
    simp at hn
  · exact ⟨k, rfl⟩

/-- Gauss's three-triangular-number theorem in the odd-square form needed by
the offset cube-pair identity. -/
theorem exists_three_odd_squares (m : ℕ) :
    ∃ p q r : ℕ,
      (2 * p + 1) ^ 2 + (2 * q + 1) ^ 2 + (2 * r + 1) ^ 2 =
        8 * m + 3 := by
  have hnot :
      ¬Submission.ThreeSquares.IsThreeSquareException (8 * m + 3) :=
    Submission.ThreeSquares.not_exception_of_mod_four_mod_eight
      (by omega) (by omega)
  obtain ⟨x, y, z, hxyz⟩ :=
    Submission.ThreeSquareNat.exists_nat_three_squares hnot
  have hxle : x ^ 2 % 4 ≤ 1 := square_mod_four_le_one x
  have hyle : y ^ 2 % 4 ≤ 1 := square_mod_four_le_one y
  have hzle : z ^ 2 % 4 ≤ 1 := square_mod_four_le_one z
  have hmod :
      ((x ^ 2 % 4 + y ^ 2 % 4) % 4 + z ^ 2 % 4) % 4 = 3 := by
    calc
      _ = (x ^ 2 + y ^ 2 + z ^ 2) % 4 := by
        calc
          ((x ^ 2 % 4 + y ^ 2 % 4) % 4 + z ^ 2 % 4) % 4 =
              ((x ^ 2 + y ^ 2) % 4 + z ^ 2 % 4) % 4 :=
            congrArg (fun t ↦ (t + z ^ 2 % 4) % 4)
              (Nat.add_mod (x ^ 2) (y ^ 2) 4).symm
          _ = (x ^ 2 + y ^ 2 + z ^ 2) % 4 :=
            (Nat.add_mod (x ^ 2 + y ^ 2) (z ^ 2) 4).symm
      _ = (8 * m + 3) % 4 := by rw [hxyz]
      _ = 3 := by omega
  have hxylt : x ^ 2 % 4 + y ^ 2 % 4 < 4 := by omega
  have hxyzlt : x ^ 2 % 4 + y ^ 2 % 4 + z ^ 2 % 4 < 4 := by omega
  rw [Nat.mod_eq_of_lt hxylt, Nat.mod_eq_of_lt hxyzlt] at hmod
  have hx : x ^ 2 % 4 = 1 := by omega
  have hy : y ^ 2 % 4 = 1 := by omega
  have hz : z ^ 2 % 4 = 1 := by omega
  obtain ⟨p, rfl⟩ := odd_of_square_mod_four_eq_one x hx
  obtain ⟨q, rfl⟩ := odd_of_square_mod_four_eq_one y hy
  obtain ⟨r, rfl⟩ := odd_of_square_mod_four_eq_one z hz
  exact ⟨p, q, r, hxyz⟩

end Submission.ThreeTriangularNat
