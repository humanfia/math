import Mathlib
import ChallengeDeps
import Submission.Lib.OrientedPolygonMoves
import Submission.Lib.PolygonalMoves
import Submission.Lib.RectangularDiagrams
import Submission.Obl.Piccirillo__rectangularLinkOfGridReading.MarkedMotion
import Submission.Obl.Piccirillo__rectangularLinkOfGridReading.SpatialLink
import Submission.Obl.Piccirillo__openBackwardGridRows
import Submission.Obl.Piccirillo__readOpenedGridByVertexMotions
import Submission.Obl.Piccirillo__carriesGridLinkOfReturnMarks

/-! The inverse of the marked motion from spatial rows through opened rows to
the braid slabs matches the original oriented polygon families. -/

open Submission.Obl.Piccirillo__rectangularLinkOfGridReading

theorem Submission.Piccirillo.rectangularLinkOfGridReading : ∀ (G : Submission.Lib.RectangularDiagrams.Grid) (L : Set LeanEval.KnotTheory.PLKnot), Submission.Lib.OrientedPolygonMoves.IsLink L → Submission.Lib.OrientedPolygonMoves.Represents (Submission.Lib.RectangularDiagrams.Grid.diagram G) L → Submission.Lib.OrientedPolygonMoves.IsLink (Submission.Lib.RectangularDiagrams.Grid.link G) ∧ ∃ g : LeanEval.KnotTheory.R3 ≃ₜ LeanEval.KnotTheory.R3, Submission.Lib.PolygonalMoves.FinitePL g ∧ Submission.Lib.OrientedPolygonMoves.CarriesLink g L (Submission.Lib.RectangularDiagrams.Grid.link G) := by
  intro G L hL hRep
  have gridLink := spatialGrid_isLink G
  have openRows := Submission.Piccirillo.openBackwardGridRows G gridLink
  have slabs := Submission.Piccirillo.readOpenedGridByVertexMotions G
  obtain ⟨g, finite, marks⟩ := realize_motion_chain (.symm _ _ (.trans _ _ _ openRows slabs))
  exact ⟨gridLink, g, finite,
    Submission.Piccirillo.carriesGridLinkOfReturnMarks G L g hL hRep gridLink marks⟩
