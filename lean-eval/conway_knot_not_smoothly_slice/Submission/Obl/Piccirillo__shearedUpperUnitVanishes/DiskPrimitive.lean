import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.BraidRestriction
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.Closing.ScanPrimitive

namespace Submission.Obl.Piccirillo__shearedUpperUnitVanishes

open CompanionScan ColorBundle DiskReplay
open scoped Classical
noncomputable section
attribute [local instance] ColorBundle.finiteGen ColorBundle.fiberFinite

local instance {b : Submission.Lib.BraidLee.KnotBraid} (s : Submission.Lib.BraidLee.Resolution b) :
    Fintype (Submission.Lib.BraidLee.Circle s) := Fintype.ofFinite _

set_option maxRecDepth 6000
set_option maxHeartbeats 1500000

/-- Lift the checked terminal row through the two reductions and the signed
chart to obtain the ordinary marked-row identity on the original braid. The
disk assembly and terminal chart are from this LOT tree, o145/x0319. -/
theorem fullPrimitive_of_disk_reductions (L : Valid false) (R : Valid true)
    (left : Reduces ((stages false L).raw 31).marked (stageRead false 31 L left31Reduced))
    (right : Reduces ((stages true R).raw 31).marked (stageRead true 31 R right31Reduced)) :
    HasFullPrimitive braid := by
  let P : AllPairs := fun ha hb => Closing.terminal_pair ha hb
  obtain ⟨T, ht, lift⟩ := (terminal_reduction L R left31Reduced right31Reduced left right).trace
    (realize L R P)
  have q : (realize L R P).problem.Q = 1 := by
    change topDegree braid = 1
    decide +kernel
  exact ((fullChart L R P).signed CompanionWord.order exterior).solved (FilteredProblem.braidProblem braid)
    (lift (Closing.scan_terminal_solved L R T (ht.trans q)))

end
end Submission.Obl.Piccirillo__shearedUpperUnitVanishes
