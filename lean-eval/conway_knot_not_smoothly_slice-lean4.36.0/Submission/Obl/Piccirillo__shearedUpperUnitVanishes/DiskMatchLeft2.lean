-- Adapted from LOT o145, a1661424 at a1661424d574, Submission/Obl/Piccirillo__shearedGridReducedLeeRank/DiskMatchLeft2.lean.
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskMatchingData
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskForestAudit

namespace Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskMatchingChecks

open scoped Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskMatchingLedger

open Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskMatchingData

set_option maxRecDepth 60000
set_option maxHeartbeats 10000000

theorem checkLeft22 : (stage false 22).Valid :=
  DiskForestAudit.valid (n := 132) (by decide +kernel) (by decide +kernel)
theorem checkLeft23 : (stage false 23).Valid :=
  DiskForestAudit.valid (n := 132) (by decide +kernel) (by decide +kernel)
theorem checkLeft24 : (stage false 24).Valid :=
  DiskForestAudit.valid (n := 132) (by decide +kernel) (by decide +kernel)
theorem checkLeft25 : (stage false 25).Valid :=
  DiskForestAudit.valid (n := 132) (by decide +kernel) (by decide +kernel)
theorem checkLeft26 : (stage false 26).Valid :=
  DiskForestAudit.valid (n := 132) (by decide +kernel) (by decide +kernel)
theorem checkLeft27 : (stage false 27).Valid :=
  DiskForestAudit.valid (n := 132) (by decide +kernel) (by decide +kernel)
theorem checkLeft28 : (stage false 28).Valid :=
  DiskForestAudit.valid (n := 132) (by decide +kernel) (by decide +kernel)
theorem checkLeft29 : (stage false 29).Valid :=
  DiskForestAudit.valid (n := 132) (by decide +kernel) (by decide +kernel)
theorem checkLeft30 : (stage false 30).Valid :=
  DiskForestAudit.valid (n := 132) (by decide +kernel) (by decide +kernel)

end Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskMatchingChecks
