-- Adapted from LOT o145, a1661424 at a1661424d574, Submission/Obl/Piccirillo__shearedGridReducedLeeRank/DiskMatchLeft1.lean.
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskMatchingData
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskForestAudit

namespace Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskMatchingChecks

open scoped Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskMatchingLedger

open Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskMatchingData

set_option maxRecDepth 60000
set_option maxHeartbeats 10000000

theorem checkLeft13 : (stage false 13).Valid :=
  DiskForestAudit.valid (n := 111) (by decide +kernel) (by decide +kernel)
theorem checkLeft14 : (stage false 14).Valid :=
  DiskForestAudit.valid (n := 112) (by decide +kernel) (by decide +kernel)
theorem checkLeft15 : (stage false 15).Valid :=
  DiskForestAudit.valid (n := 126) (by decide +kernel) (by decide +kernel)
theorem checkLeft16 : (stage false 16).Valid :=
  DiskForestAudit.valid (n := 126) (by decide +kernel) (by decide +kernel)
theorem checkLeft17 : (stage false 17).Valid :=
  DiskForestAudit.valid (n := 126) (by decide +kernel) (by decide +kernel)
theorem checkLeft18 : (stage false 18).Valid :=
  DiskForestAudit.valid (n := 126) (by decide +kernel) (by decide +kernel)
theorem checkLeft19 : (stage false 19).Valid :=
  DiskForestAudit.valid (n := 131) (by decide +kernel) (by decide +kernel)
theorem checkLeft20 : (stage false 20).Valid :=
  DiskForestAudit.valid (n := 131) (by decide +kernel) (by decide +kernel)
theorem checkLeft21 : (stage false 21).Valid :=
  DiskForestAudit.valid (n := 132) (by decide +kernel) (by decide +kernel)

end Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskMatchingChecks
