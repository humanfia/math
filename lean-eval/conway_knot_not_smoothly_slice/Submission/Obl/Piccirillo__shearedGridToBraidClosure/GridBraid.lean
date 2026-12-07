-- Adapted from o134, session x0290, e963bbf, GridBraid.lean.
import Submission.Lib.KirbyMovieChecks.RationalBraid
import Submission.Obl.Piccirillo__matchSplitRims.BraidLoops
import Submission.Lib.KirbyRealization.RationalEdges
import Submission.Lib.BraidBands.KnotTarget

namespace Submission.Obl.Piccirillo__shearedGridToBraidClosure

open Submission.Lib BraidLee KirbyBands KirbyMovieChecks

/-- Column reading of ShearedBandGrid.polygon. -/
def gridWord : List ℤ :=
  [6, 5, 4, 3, -1, -2, -3, -4, -5, -6, 5, 4, 3, 2, 1, 8, 7, -6, -7, -8, 7, 6, -2, -3, -4, -5, -6, -7, -4, -5, -6, -7, -8, -1, -2, -3, -4, -5, -5, -6, -7, -8, 7, 6, 5, 4, 3, -2, -3, -4, 3, 2, -1, -2, -3, 2, 1, 2, 1, 7, 6, 5, 4, 7, 6, 5, 4, -3, -4, -5, -6, -7]

def gridBraid : KnotBraid where
  strands := 9
  word := gridWord
  nonempty := by decide
  valid := by decide +kernel
  oneComponent p hlo hhi := by
    have cover : ∀ j : Fin 9, ∃ k : Fin 9, (endPos gridWord)^[k.val] 1 = j.val + 1 := by
      decide +kernel
    obtain ⟨k,hk⟩ := cover ⟨p-1,by omega⟩
    exact ⟨k.val,by simpa [Nat.sub_add_cancel hlo] using hk⟩
  three_le := BraidBands.three_le_closure (by decide) gridWord

theorem grid_closure_simple : Simple (RationalBraid.closure 9 gridWord) :=
  (KirbyRealization.simple_iff_rationalSimple (RationalBraid.braid_vertices gridBraid).symm).mp
    (Submission.Obl.Piccirillo__matchSplitRims.braid_polygon_simple gridBraid)

end Submission.Obl.Piccirillo__shearedGridToBraidClosure
