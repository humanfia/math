import Submission.Lib.BraidBands.KnotTarget

namespace Submission.Obl.Piccirillo__filteredBraidOfShearedBand

open Submission.Lib

/-- The underpasses read in column order on the 19-mark grid. -/
def gridWord : List ℤ :=
  [6,5,4,3,-1,-2,-3,-4,-5,-6,5,4,3,2,1,8,7,-6,-7,-8,7,6,-2,-3,-4,-5,-6,-7,
   -4,-5,-6,-7,-8,-1,-2,-3,-4,-5,-5,-6,-7,-8,7,6,5,4,3,-2,-3,-4,3,2,-1,-2,
   -3,2,1,2,1,7,6,5,4,7,6,5,4,-3,-4,-5,-6,-7]

/-- The return permutation visits 1,9,8,2,3,6,7,5,4, in this order. -/
def gridBraid : BraidLee.KnotBraid where
  strands := 9
  word := gridWord
  nonempty := by decide
  valid := by decide
  oneComponent := by
    intro p hp hq
    suffices h : ∃ k : Fin 9, (BraidLee.endPos gridWord)^[k.val] 1 = p by
      exact h.elim fun k hk => ⟨k.val, hk⟩
    interval_cases p <;> decide
  three_le := BraidBands.three_le_closure (by decide) _

end Submission.Obl.Piccirillo__filteredBraidOfShearedBand
