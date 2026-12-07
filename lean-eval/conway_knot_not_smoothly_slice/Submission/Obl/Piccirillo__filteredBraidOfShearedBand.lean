import Mathlib
import ChallengeDeps
import Submission.Lib.BraidLee
import Submission.Lib.ConwayTorusBand
import Submission.Lib.KirbyBands
import Submission.Lib.KirbyMovieChecks
import Submission.Lib.LeeMovieRank
import Submission.Lib.RibbonPresentation
import Submission.Obl.Piccirillo__shearedBandToGrid
import Submission.Obl.Piccirillo__shearedGridToBraidClosure
import Submission.Obl.Piccirillo__shearedGridReducedLeeRank
import Submission.Obl.Piccirillo__filteredBraidOfShearedBand.RankTransport
import Submission.Obl.Piccirillo__filteredBraidOfShearedBand.WordMovie
set_option linter.unusedVariables false

/-!
The two spatial movies meet at the 19-mark grid. Its column reading is the
braid returned here. A zero-cost word movie transfers the filtered rank of
the shorter presentation to that reading.
-/

open Submission.Obl.Piccirillo__filteredBraidOfShearedBand in
theorem Submission.Piccirillo.filteredBraidOfShearedBand : ∃ (b : Submission.Lib.BraidLee.KnotBraid) (dual : Bool), Relation.ReflTransGen (fun u w => Submission.Lib.KirbyBands.IsotopyStep u w ∅ ∧ Submission.Lib.KirbyBands.Simple w) (Submission.Lib.ConwayTorusBand.knot 1) (Submission.Lib.KirbyMovieChecks.RationalBraid.closure b.strands b.word) ∧ 0 < Submission.Lib.LeeMovieRank.rank (Submission.Lib.RibbonPresentation.Diagram.mk b.strands b.word) dual 3 := by
  obtain ⟨dual, positive⟩ := Submission.Piccirillo.shearedGridReducedLeeRank
  exact ⟨gridBraid, dual,
    Submission.Piccirillo.shearedBandToGrid.trans Submission.Piccirillo.shearedGridToBraidClosure,
    lt_of_lt_of_eq positive (rank_eq_of_movie gridWord_movie dual 3).symm⟩
