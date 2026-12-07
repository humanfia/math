import Mathlib
import ChallengeDeps
import Submission.Lib.LeeMovieRank
import Submission.Lib.RibbonPresentation
import Submission.Obl.Piccirillo__shearedGridReducedLeeRank.Braid
import Submission.Obl.Piccirillo__shearedGridReducedLeeRank.Regions
import Submission.Obl.Piccirillo__shearedDoubleZeroExact
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes

namespace Submission.Obl.Piccirillo__shearedGridReducedLeeRank

open Submission.Lib BraidLee
open scoped Classical

/-- A predecessor in the cube has zero at every bit where the target has zero. -/
private theorem predecessor_false {b : KnotBraid} {a z : Enhancement b}
    (hc : coefficient a z ≠ 0) (i : Crossing b) (hz : z.1 i = false) : a.1 i = false := by
  unfold coefficient at hc
  obtain ⟨j, _, hj⟩ := Finset.exists_ne_zero_of_sum_ne_zero hc
  split_ifs at hj with he
  · obtain ⟨ha, _, rest⟩ := he.1
    by_cases h : i = j
    · exact h ▸ ha
    · exact (rest i h).trans hz
  · exact (hj rfl).elim

end Submission.Obl.Piccirillo__shearedGridReducedLeeRank

open Submission.Obl.Piccirillo__shearedGridReducedLeeRank in
theorem Submission.Piccirillo.shearedGridReducedLeeRank : ∃ dual : Bool, 0 < Submission.Lib.LeeMovieRank.rank (Submission.Lib.RibbonPresentation.Diagram.mk 9 [-6, -7, -8, 5, 4, 3, -2, -3, -4, 3, 2, -1, -2, -3, 2, 1, 2, 7, 6, 5, 4, 7, 6, 5, 4, -3, -4, -5, -6, -7, 6, 5, 4, 3, -2, -3, -4, -5, -6, 5, 4, -1, 8, 7, -6, -7, -8, 7, 6, -2, 3, -4, -5, -6, -7, -4, -5, -6, -3, -4, -5, -5]) dual 3 := by
  let d : Submission.Lib.RibbonPresentation.Diagram := ⟨braid.strands, braid.word⟩
  let i : Submission.Lib.LeeMovieRank.Crossing d := ⟨51, by decide⟩
  let j : Submission.Lib.LeeMovieRank.Crossing d := ⟨58, by decide⟩
  let L : Set (Submission.Lib.LeeMovieRank.Resolution d) := {s | s i = false ∧ s j = false}
  have hd : ∀ a z : Submission.Lib.BraidLee.Enhancement braid, z.1 ∈ L →
      Submission.Lib.BraidLee.coefficient a z ≠ 0 → a.1 ∈ L := by
    intro a z hz hc
    exact ⟨predecessor_false hc i hz.1, predecessor_false hc j hz.2⟩
  have hu : (allUnit braid).1 ∉ L := by decide
  have fill := Submission.Piccirillo.shearedDoubleZeroExact d i j rfl rfl rfl
  have kill := Submission.Piccirillo.shearedUpperUnitVanishes d i j rfl rfl rfl
  exact ⟨true, Regions.rank_of_cut (b := braid) L hd hu fill kill⟩
