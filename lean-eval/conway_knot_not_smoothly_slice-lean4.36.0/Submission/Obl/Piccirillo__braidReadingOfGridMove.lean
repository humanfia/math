import Mathlib
import ChallengeDeps
import Submission.Lib.RectangularDiagrams
import Submission.Obl.Piccirillo__braidReadingOfGridMove.NormalizeCorner

/-! The signed column reading carries each elementary grid move to a chain of braid moves. -/

open Submission.Obl.Piccirillo__braidReadingOfGridMove

theorem Submission.Piccirillo.braidReadingOfGridMove : ∀ G H : Submission.Lib.RectangularDiagrams.Grid, Submission.Lib.RectangularDiagrams.Move G H → Relation.EqvGen Submission.Lib.RectangularDiagrams.BraidMove (Submission.Lib.RectangularDiagrams.Grid.value G) (Submission.Lib.RectangularDiagrams.Grid.value H) := by
  intro G H move
  cases move with
  | columns h => exact columns_related G H h
  | rows h => exact RowCut.rows_related G H h
  | stabilize h => exact RowCut.stabilization_related G H h
