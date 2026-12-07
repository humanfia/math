-- Adapted from LOT o145, a1661424 at a1661424d574, Submission/Obl/Piccirillo__shearedGridReducedLeeRank/DiskMatchRight1.lean.
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskMatchingData
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskForestAudit

namespace Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskMatchingChecks

open scoped Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskMatchingLedger

open Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskMatchingData

set_option maxRecDepth 60000
set_option maxHeartbeats 10000000

theorem checkRight13 : (stage true 13).Valid :=
  DiskForestAudit.valid (n := 41) (by decide +kernel) (by decide +kernel)
theorem checkRight14 : (stage true 14).Valid :=
  DiskForestAudit.valid (n := 42) (by decide +kernel) (by decide +kernel)
theorem checkRight15 : (stage true 15).Valid :=
  DiskForestAudit.valid (n := 42) (by decide +kernel) (by decide +kernel)
theorem checkRight16 : (stage true 16).Valid :=
  DiskForestAudit.valid (n := 42) (by decide +kernel) (by decide +kernel)
theorem checkRight17 : (stage true 17).Valid :=
  DiskForestAudit.valid (n := 42) (by decide +kernel) (by decide +kernel)
theorem checkRight18 : (stage true 18).Valid :=
  DiskForestAudit.valid (n := 42) (by decide +kernel) (by decide +kernel)
theorem checkRight19 : (stage true 19).Valid :=
  DiskForestAudit.valid (n := 42) (by decide +kernel) (by decide +kernel)
theorem checkRight20 : (stage true 20).Valid :=
  DiskForestAudit.valid (n := 84) (by decide +kernel) (by decide +kernel)
theorem checkRight21 : (stage true 21).Valid :=
  DiskForestAudit.valid (n := 112) (by decide +kernel) (by decide +kernel)

end Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskMatchingChecks
