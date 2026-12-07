import Mathlib
import ChallengeDeps
import Submission.Lib.RectangularDiagrams
import Submission.Lib.RibbonPresentation
import Submission.Obl.Piccirillo__gridReadingRealizesWord.Word

open Submission.Obl.Piccirillo__gridReadingRealizesWord

theorem Submission.Piccirillo.gridReadingRealizesWord : ∀ d : Submission.Lib.RibbonPresentation.Diagram, Submission.Lib.RibbonPresentation.Diagram.Valid d → ∃ G : Submission.Lib.RectangularDiagrams.Grid, Submission.Lib.RectangularDiagrams.Grid.diagram G = d := by
  intro d hd
  let P := fromWord d hd
  exact ⟨P.grid, congrArg₂ Submission.Lib.RibbonPresentation.Diagram.mk
    P.index_grid (word_fromWord d hd)⟩
