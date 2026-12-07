-- Adapted from LOT o145, a1661424 at a1661424d574, Submission/Obl/Piccirillo__shearedGridReducedLeeRank/DiskMatchLeft0.lean.
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskMatchingData
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskForestAudit

namespace Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskMatchingChecks

open scoped Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskMatchingLedger

open Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskMatchingData

set_option maxRecDepth 60000
set_option maxHeartbeats 10000000

theorem checkLeft0 : (stage false 0).Valid :=
  DiskForestAudit.valid (n := 1) (by decide +kernel) (by decide +kernel)
theorem checkLeft1 : (stage false 1).Valid :=
  DiskForestAudit.valid (n := 2) (by decide +kernel) (by decide +kernel)
theorem checkLeft2 : (stage false 2).Valid :=
  DiskForestAudit.valid (n := 2) (by decide +kernel) (by decide +kernel)
theorem checkLeft3 : (stage false 3).Valid :=
  DiskForestAudit.valid (n := 4) (by decide +kernel) (by decide +kernel)
theorem checkLeft4 : (stage false 4).Valid :=
  DiskForestAudit.valid (n := 5) (by decide +kernel) (by decide +kernel)
theorem checkLeft5 : (stage false 5).Valid :=
  DiskForestAudit.valid (n := 5) (by decide +kernel) (by decide +kernel)
theorem checkLeft6 : (stage false 6).Valid :=
  DiskForestAudit.valid (n := 10) (by decide +kernel) (by decide +kernel)
theorem checkLeft7 : (stage false 7).Valid :=
  DiskForestAudit.valid (n := 13) (by decide +kernel) (by decide +kernel)
theorem checkLeft8 : (stage false 8).Valid :=
  DiskForestAudit.valid (n := 26) (by decide +kernel) (by decide +kernel)
theorem checkLeft9 : (stage false 9).Valid :=
  DiskForestAudit.valid (n := 36) (by decide +kernel) (by decide +kernel)
theorem checkLeft10 : (stage false 10).Valid :=
  DiskForestAudit.valid (n := 40) (by decide +kernel) (by decide +kernel)
theorem checkLeft11 : (stage false 11).Valid :=
  DiskForestAudit.valid (n := 41) (by decide +kernel) (by decide +kernel)
theorem checkLeft12 : (stage false 12).Valid :=
  DiskForestAudit.valid (n := 82) (by decide +kernel) (by decide +kernel)

end Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskMatchingChecks
