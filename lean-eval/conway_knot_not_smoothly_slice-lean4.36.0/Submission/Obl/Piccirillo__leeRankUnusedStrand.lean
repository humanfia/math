import Submission.Lib.RibbonPresentation
import Submission.Lib.LeeMovieRank
import Submission.Obl.Piccirillo__leeRankUnusedStrand.BirthRank

open Submission.Lib.RibbonPresentation Submission.Lib.LeeMovieRank

theorem Submission.Piccirillo.leeRankUnusedStrand (d : Diagram) (hd : d.Valid) (dual : Bool) (k : ℤ) :
    rank d dual k ≤ rank ⟨d.strands + 1, d.word⟩ dual (k + 1) :=
  Submission.Obl.Piccirillo__leeRankUnusedStrand.Birth.rank_addCircle hd dual k
