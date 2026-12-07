-- Adapted from LOT o145, a1661424 at a1661424d574, Submission/Obl/Piccirillo__shearedGridReducedLeeRank/DiskMatchRight2.lean.
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskMatchingData
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskForestAudit

namespace Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskMatchingChecks

open scoped Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskMatchingLedger

open Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskMatchingData

set_option maxRecDepth 60000
set_option maxHeartbeats 10000000

theorem checkRight22 : (stage true 22).Valid :=
  DiskForestAudit.valid (n := 126) (by decide +kernel) (by decide +kernel)
theorem checkRight23 : (stage true 23).Valid :=
  DiskForestAudit.valid (n := 131) (by decide +kernel) (by decide +kernel)
theorem checkRight24 : (stage true 24).Valid :=
  DiskForestAudit.valid (n := 132) (by decide +kernel) (by decide +kernel)
theorem checkRight25 : (stage true 25).Valid :=
  DiskForestAudit.valid (n := 132) (by decide +kernel) (by decide +kernel)
theorem checkRight26 : (stage true 26).Valid :=
  DiskForestAudit.valid (n := 132) (by decide +kernel) (by decide +kernel)
theorem checkRight27 : (stage true 27).Valid :=
  DiskForestAudit.valid (n := 132) (by decide +kernel) (by decide +kernel)
theorem checkRight28 : (stage true 28).Valid :=
  DiskForestAudit.valid (n := 132) (by decide +kernel) (by decide +kernel)
theorem checkRight29 : (stage true 29).Valid :=
  DiskForestAudit.valid (n := 132) (by decide +kernel) (by decide +kernel)
theorem checkRight30 : (stage true 30).Valid :=
  DiskForestAudit.valid (n := 132) (by decide +kernel) (by decide +kernel)

end Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskMatchingChecks
