import Mathlib
import ChallengeDeps
import Submission.Lib.GridReturnMarks
import Submission.Lib.OrientedPolygonMoves
import Submission.Lib.RectangularDiagrams
import Submission.Obl.Piccirillo__openBackwardGridRows.OpenGridRows

theorem Submission.Piccirillo.openBackwardGridRows :
    ∀ G : Submission.Lib.RectangularDiagrams.Grid,
      Submission.Lib.OrientedPolygonMoves.IsLink (Submission.Lib.RectangularDiagrams.Grid.link G) →
      Relation.EqvGen Submission.Lib.GridReturnMarks.VertexMotion
        (Submission.Lib.GridReturnMarks.spatial G) (Submission.Lib.GridReturnMarks.opened G) := by
  intro G _
  exact .rel _ _ (Submission.Obl.Piccirillo__openBackwardGridRows.grid_row_opening G)
