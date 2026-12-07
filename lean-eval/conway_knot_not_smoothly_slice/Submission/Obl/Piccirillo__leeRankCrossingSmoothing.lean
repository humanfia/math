-- The band maps and their rank comparison were developed on o004 at 83e02f9.
import Submission.Lib.LeeMovieRank
import Submission.Lib.RibbonPresentation
import Submission.Obl.Piccirillo__leeRankCrossingSmoothing.BandRank

theorem Submission.Piccirillo.leeRankCrossingSmoothing :
    ∀ (a b : Submission.Lib.RibbonPresentation.Diagram), Submission.Lib.RibbonPresentation.Move a b 1 →
      a.Valid → b.Valid → ∀ (dual : Bool) (k : ℤ),
        Submission.Lib.LeeMovieRank.rank a dual k ≤ Submission.Lib.LeeMovieRank.rank b dual (k - 1) ∧
        Submission.Lib.LeeMovieRank.rank b dual k ≤ Submission.Lib.LeeMovieRank.rank a dual (k - 1) :=
  Submission.Obl.Piccirillo__leeRankCrossingSmoothing.band_rank
