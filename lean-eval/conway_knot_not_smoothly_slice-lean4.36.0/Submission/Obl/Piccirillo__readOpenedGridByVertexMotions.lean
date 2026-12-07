import Mathlib
import ChallengeDeps
import Submission.Lib.GridReturnMarks
import Submission.Lib.RectangularDiagrams
import Submission.Obl.Piccirillo__readOpenedGridByVertexMotions.SpreadEndpoint
import Submission.Obl.Piccirillo__readOpenedGridByVertexMotions.SpreadInterpolation
import Submission.Obl.Piccirillo__readOpenedGridByVertexMotions.Schedule

open Submission.Obl.Piccirillo__readOpenedGridByVertexMotions in
theorem Submission.Piccirillo.readOpenedGridByVertexMotions : ∀ G : Submission.Lib.RectangularDiagrams.Grid, Relation.EqvGen Submission.Lib.GridReturnMarks.VertexMotion (Submission.Lib.GridReturnMarks.opened G) (Submission.Lib.GridReturnMarks.reading G) := by
  intro G
  exact .trans _ _ _ (opened_to_spread G)
    (.trans _ _ _ (.rel _ _ (spread_to_padded G)) (padded_to_reading G))
