-- Adapted from LOT o145, 8620f1f at 8620f1f10c8b, Submission/Obl/Piccirillo__shearedGridReducedLeeRank/Braid.lean.
import Submission.Lib.BraidBands.KnotTarget
import Submission.Lib.LeeMovieRank

namespace Submission.Obl.Piccirillo__shearedUpperUnitVanishes

open Submission.Lib BraidLee

def braidWord : List ℤ :=
  [-6, -7, -8, 5, 4, 3, -2, -3, -4, 3, 2, -1, -2, -3, 2, 1, 2, 7, 6, 5, 4, 7, 6, 5, 4, -3, -4, -5, -6, -7, 6, 5, 4, 3, -2, -3, -4, -5, -6, 5, 4, -1, 8, 7, -6, -7, -8, 7, 6, -2, 3, -4, -5, -6, -7, -4, -5, -6, -3, -4, -5, -5]

def braid : KnotBraid where
  strands := 9
  word := braidWord
  nonempty := by decide
  valid := by decide
  oneComponent p hp hq := by
    have h : ∀ j : Fin 9, ∃ i : Fin 9, (endPos braidWord)^[i.val] 1 = j.val + 1 := by decide
    obtain ⟨i, hi⟩ := h ⟨p-1, by omega⟩
    exact ⟨i.val, hi.trans (by simp; omega)⟩
  three_le := BraidBands.three_le_closure (by decide) _

end Submission.Obl.Piccirillo__shearedUpperUnitVanishes
