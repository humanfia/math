import Submission.E8ShiftRow0
import Submission.E8ShiftRow1
import Submission.E8ShiftRow2
import Submission.E8ShiftRow3
import Submission.E8ShiftRow4
import Submission.E8ShiftRow5
import Submission.E8ShiftRow6
import Submission.E8ShiftRow7
import Submission.E8ShiftRow8
import Submission.E8ShiftRow9

namespace Submission.E8ShiftCertificate

open Submission.E8WeightLabels Submission.E8WeylReduce

set_option maxHeartbeats 0
set_option maxRecDepth 100000

theorem shifted_packed_certificate (d : Fin 10) : ShiftedStatement d := by
  fin_cases d
  · exact shifted_zero
  · exact shifted_one
  · exact shifted_two
  · exact shifted_three
  · exact shifted_four
  · exact shifted_five
  · exact shifted_six
  · exact shifted_seven
  · exact shifted_eight
  · exact shifted_nine

theorem shifted_reduce_dominant (d : Fin 10)
    (a : E8RootSystem.Index)
    (ha : a ∈ HighestWeightData.positiveRoots)
    (k : ℕ) (hk : k < 8) (i : Fin 8) :
    0 ≤ reduce 100 (shiftLabel (ambientLabel d) a (k + 1)) i := by
  rw [← reducePacked_eq_reduce]
  exact (shifted_packed_certificate d a ha k hk).1 i

theorem shifted_eight_reduce_not_ambient (d : Fin 10)
    (a : E8RootSystem.Index)
    (ha : a ∈ HighestWeightData.positiveRoots)
    (n : Fin 10) :
    reduce 100 (shiftLabel (ambientLabel d) a 8) ≠ ambientLabel n := by
  rw [← reducePacked_eq_reduce]
  exact (shifted_packed_certificate d a ha 7 (by decide)).2 rfl n

end Submission.E8ShiftCertificate
