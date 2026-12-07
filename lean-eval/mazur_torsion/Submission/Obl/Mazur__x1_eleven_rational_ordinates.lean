import Submission.Obl.Mazur__x1_eleven_rational_ordinates.Squareclass
import Submission.Obl.Mazur__x1_eleven_rational_ordinates.Halves
import Submission.Obl.Mazur__x1_eleven_rational_ordinates.Height
open Submission.Obl.Mazur__x1_eleven_rational_ordinates
/-- The rational affine points of the level-eleven cubic have ordinate zero or minus one. -/
theorem Submission.Mazur.x1_eleven_rational_ordinates :
    ∀ x y : ℚ, y ^ 2 + y = x ^ 3 - x ^ 2 → y = 0 ∨ y = -1 :=
  ordinates_of_predecessors fun x y he ↦ predecessor_of_square x (rational_square x y he)
