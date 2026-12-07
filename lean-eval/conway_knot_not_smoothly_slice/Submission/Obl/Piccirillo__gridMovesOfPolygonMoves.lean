import Mathlib
import ChallengeDeps
import Submission.Lib.OrientedPolygonMoves
import Submission.Lib.RectangularDiagrams
import Submission.Obl.Piccirillo__gridMovesOfPolygonMoves.AxesPresentation
import Submission.Obl.Piccirillo__gridMovesOfPolygonMoves.ChangeDirection
import Submission.Obl.Piccirillo__gridMovesOfPolygonMoves.HorizontalInvariance

open Submission.Obl.Piccirillo__gridMovesOfPolygonMoves

theorem Submission.Piccirillo.gridMovesOfPolygonMoves :
    ∀ G H : Submission.Lib.RectangularDiagrams.Grid,
      Relation.EqvGen Submission.Lib.OrientedPolygonMoves.Step
        (Submission.Lib.RectangularDiagrams.Grid.link G) (Submission.Lib.RectangularDiagrams.Grid.link H) →
      Relation.EqvGen Submission.Lib.RectangularDiagrams.Move G H := by
  intro G H movie
  exact GridAxes.moves_of_direction_invariance G (SliceFrame.direction_of_horizontal SliceFrame.horizontal_invariance) H movie
