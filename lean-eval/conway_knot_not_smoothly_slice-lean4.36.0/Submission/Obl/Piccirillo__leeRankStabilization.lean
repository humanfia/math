import Mathlib
import ChallengeDeps
import Submission.Lib.LeeMovieRank
import Submission.Lib.RibbonPresentation
import Submission.Obl.Piccirillo__leeRankStabilization.Comparison

/-- Appending a Markov curl preserves both filtered orientation ranks. -/
theorem Submission.Piccirillo.leeRankStabilization : ∀ (d : Submission.Lib.RibbonPresentation.Diagram) (g : ℤ), Submission.Lib.RibbonPresentation.Diagram.Valid d → g.natAbs = d.strands → ∀ (dual : Bool) (k : ℤ), Submission.Lib.LeeMovieRank.rank d dual k = Submission.Lib.LeeMovieRank.rank ⟨d.strands + 1, d.word ++ [g]⟩ dual k := by
  intro d g hd hg dual k
  exact (Submission.Obl.Piccirillo__leeRankStabilization.Curl.mk d g hd hg).rank_eq dual k
