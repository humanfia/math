import Submission.ThreeSquareTheorem

namespace Submission.ThreeSquareNat

open Submission.ThreeSquares

theorem exists_nat_three_squares {m : ℕ} (hm : ¬IsThreeSquareException m) :
    ∃ x y z : ℕ, x ^ 2 + y ^ 2 + z ^ 2 = m := by
  obtain ⟨x, y, z, hxyz⟩ :=
    Submission.ThreeSquareTheorem.threeSquareSufficiency m hm
  refine ⟨x.natAbs, y.natAbs, z.natAbs, ?_⟩
  have hxyz' :
      (x.natAbs : ℤ) ^ 2 + (y.natAbs : ℤ) ^ 2 + (z.natAbs : ℤ) ^ 2 =
        (m : ℤ) := by
    simpa only [Int.natCast_natAbs, sq_abs] using hxyz
  exact_mod_cast hxyz'

theorem exists_nat_three_squares_of_mod_eight_one
    (m : ℕ) (hm : m % 8 = 1) :
    ∃ x y z : ℕ, x ^ 2 + y ^ 2 + z ^ 2 = m := by
  apply exists_nat_three_squares
  apply not_exception_of_mod_four_mod_eight
  · omega
  · omega

theorem exists_nat_three_squares_of_mod_four_one
    (m : ℕ) (hm : m % 4 = 1) :
    ∃ x y z : ℕ, x ^ 2 + y ^ 2 + z ^ 2 = m := by
  apply exists_nat_three_squares
  apply not_exception_of_mod_four_mod_eight
  · omega
  · omega

end Submission.ThreeSquareNat
