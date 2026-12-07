import Submission.Lib.BraidBands.BandWords
import Submission.Obl.Piccirillo__leeRankBraidRelation
import Submission.Obl.Piccirillo__leeRankStabilization

namespace Submission.Obl.Piccirillo__filteredBraidOfShearedBand

open Submission.Lib Submission.Lib.RibbonPresentation Submission.Piccirillo

private theorem rank_eq_of_move {a b : Diagram} (h : Move a b 0)
    (ha : a.Valid) (hb : b.Valid) (dual : Bool) (k : ℤ) :
    LeeMovieRank.rank a dual k = LeeMovieRank.rank b dual k := by
  by_cases same : a.strands = b.strands
  · exact leeRankBraidRelation a b h same ha hb dual k
  cases h with
  | stabilize _ _ g hg => exact leeRankStabilization _ g ha hg dual k
  | _ => exact (same rfl).elim

/-- Every intermediate move of a movie with total cost zero preserves the rank. -/
theorem rank_eq_of_movie {a b : Diagram} (h : Movie a b 0) (dual : Bool) (k : ℤ) :
    LeeMovieRank.rank a dual k = LeeMovieRank.rank b dual k := by
  generalize he : 0 = cost at h
  induction h with
  | refl => rfl
  | @snoc b c s t prev step hc ih =>
    obtain rfl : s = 0 := by omega
    obtain rfl : t = 0 := by omega
    have hb := BraidBands.movie_target_valid prev
    apply (ih rfl).trans
    exact step.elim (fun m => rank_eq_of_move m hb hc dual k)
      (fun m => (rank_eq_of_move m hc hb dual k).symm)

end Submission.Obl.Piccirillo__filteredBraidOfShearedBand
