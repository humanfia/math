-- Adapted from LOT o145, 8620f1f at 8620f1f10c8b, Submission/Obl/Piccirillo__shearedGridReducedLeeRank/DiskMatchingChecks.lean.
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskMatchLeft0
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskMatchLeft1
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskMatchLeft2
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskMatchRight0
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskMatchRight1
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskMatchRight2

namespace Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskMatchingChecks

open Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskMatchingData

theorem verified (right : Bool) (i : Fin 31) : (stage right i).Valid := by
  cases right
  · fin_cases i
    · exact checkLeft0
    · exact checkLeft1
    · exact checkLeft2
    · exact checkLeft3
    · exact checkLeft4
    · exact checkLeft5
    · exact checkLeft6
    · exact checkLeft7
    · exact checkLeft8
    · exact checkLeft9
    · exact checkLeft10
    · exact checkLeft11
    · exact checkLeft12
    · exact checkLeft13
    · exact checkLeft14
    · exact checkLeft15
    · exact checkLeft16
    · exact checkLeft17
    · exact checkLeft18
    · exact checkLeft19
    · exact checkLeft20
    · exact checkLeft21
    · exact checkLeft22
    · exact checkLeft23
    · exact checkLeft24
    · exact checkLeft25
    · exact checkLeft26
    · exact checkLeft27
    · exact checkLeft28
    · exact checkLeft29
    · exact checkLeft30
  · fin_cases i
    · exact checkRight0
    · exact checkRight1
    · exact checkRight2
    · exact checkRight3
    · exact checkRight4
    · exact checkRight5
    · exact checkRight6
    · exact checkRight7
    · exact checkRight8
    · exact checkRight9
    · exact checkRight10
    · exact checkRight11
    · exact checkRight12
    · exact checkRight13
    · exact checkRight14
    · exact checkRight15
    · exact checkRight16
    · exact checkRight17
    · exact checkRight18
    · exact checkRight19
    · exact checkRight20
    · exact checkRight21
    · exact checkRight22
    · exact checkRight23
    · exact checkRight24
    · exact checkRight25
    · exact checkRight26
    · exact checkRight27
    · exact checkRight28
    · exact checkRight29
    · exact checkRight30

theorem initial : ∀ right, codes right 0 = #[0] := by decide +kernel

theorem final_count : ∀ right, (codes right 31).size = 132 := by decide +kernel

theorem transition_counts : (List.finRange 31).foldl (fun n i => n + 2*(stage false i).before.size) 0 = 5152 ∧
    (List.finRange 31).foldl (fun n i => n + 2*(stage true i).before.size) 0 = 3680 := by decide +kernel

end Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskMatchingChecks
