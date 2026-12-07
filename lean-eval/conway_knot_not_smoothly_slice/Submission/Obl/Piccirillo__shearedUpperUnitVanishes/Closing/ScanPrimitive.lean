-- Adapted from LOT o145, 8620f1f at 8620f1f10c8b, Submission/Obl/Piccirillo__shearedGridReducedLeeRank/Closing/ScanPrimitive.lean.
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.Closing.ScanEndpoint
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.Closing.TerminalSolution

namespace Submission.Obl.Piccirillo__shearedUpperUnitVanishes.Closing

open ColorBundle CompanionScan DiskReplay
open scoped Classical
noncomputable section
attribute [local instance] ColorBundle.finiteGen ColorBundle.fiberFinite

set_option maxRecDepth 6000
set_option maxHeartbeats 1500000

theorem scan_terminal_solved (HL : Valid false) (HR : Valid true)
    (X : Realization (terminal HL HR left31Reduced right31Reduced) exterior (target HL HR))
    (Q : X.problem.Q = 1) : X.problem.Solved := by
  obtain ⟨Y,eq⟩ := scan_realization HL HR X
  have hQ := (congrArg FilteredProblem.Q eq).trans Q
  exact eq ▸ replay_terminal_solved exterior Y hQ

/-- It suffices to certify the two given sequences of 31 crossing extensions
and unit cancellations, with their original generator numbers. -/
theorem rank_of_disk_reductions (HL : Valid false) (HR : Valid true)
    (l : Reduces ((stages false HL).raw 31).marked (stageRead false 31 HL left31Reduced))
    (r : Reduces ((stages true HR).raw 31).marked (stageRead true 31 HR right31Reduced)) :
    0 < Submission.Lib.LeeMovieRank.rank
      (Submission.Obl.Piccirillo__sparsePairingOfExtremalChain.diagram braid) true 3 :=
  rank_of_terminal HL HR _ _ (fun ha hb => terminal_pair ha hb) l r (scan_terminal_solved HL HR)

end
end Submission.Obl.Piccirillo__shearedUpperUnitVanishes.Closing
