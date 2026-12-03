import Mathlib

namespace Submission.Obl.br3_regular_iterated_sumset_saturation

/-- The integer cell containing `z` at the indicated block level. -/
def blockIndex (m l j : ℕ) (z : ℤ) : ℤ :=
  z / (2 : ℤ) ^ (m * (l - j))

theorem blockIndex_terminal (m l : ℕ) (z : ℤ) : blockIndex m l l z = z := by
  simp [blockIndex]

/-- Integer division by a positive integer is real division followed by a floor. -/
theorem blockIndex_floor (m l j : ℕ) (z : ℤ) :
    blockIndex m l j z = ⌊(z : ℝ) / (2 : ℝ) ^ (m * (l - j))⌋ := by
  simpa [blockIndex] using (Int.floor_div_natCast (z : ℝ) (2 ^ (m * (l - j)))).symm

/-- The block grids form a nested filtration, including the levels after its end. -/
theorem blockIndex_nested (m l k j : ℕ) (hkj : k ≤ j) {z w : ℤ}
    (h : blockIndex m l j z = blockIndex m l j w) :
    blockIndex m l k z = blockIndex m l k w := by
  have hexp : m * (l - j) ≤ m * (l - k) :=
    Nat.mul_le_mul_left m (Nat.sub_le_sub_left hkj l)
  have heq (a : ℤ) :
      blockIndex m l j a / (2 : ℤ) ^ (m * (l - k) - m * (l - j)) =
        blockIndex m l k a := by
    unfold blockIndex
    rw [Int.ediv_ediv_of_nonneg (by positivity), ← pow_add, Nat.add_sub_of_le hexp]
  rw [← heq z, ← heq w, h]

/-- Adjacent block widths have ratio `2^m`. -/
theorem blockWidth_previous (m l j : ℕ) (hj : 0 < j) (hjl : j ≤ l) :
    (2 : ℝ) ^ (m * (l - (j - 1))) =
      (2 : ℝ) ^ m * (2 : ℝ) ^ (m * (l - j)) := by
  have heq : l - (j - 1) = 1 + (l - j) := by omega
  rw [heq, Nat.mul_add, Nat.mul_one, pow_add]

theorem blockIndex_previous_floor (m l j : ℕ) (hj : 0 < j) (hjl : j ≤ l) (z : ℤ) :
    blockIndex m l (j - 1) z =
      ⌊(z : ℝ) / ((2 : ℝ) ^ m * (2 : ℝ) ^ (m * (l - j)))⌋ := by
  rw [blockIndex_floor, blockWidth_previous m l j hj hjl]

end Submission.Obl.br3_regular_iterated_sumset_saturation
