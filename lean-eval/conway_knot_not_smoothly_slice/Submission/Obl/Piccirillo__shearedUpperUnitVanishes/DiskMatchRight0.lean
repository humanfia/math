-- Adapted from LOT o145, a1661424 at a1661424d574, Submission/Obl/Piccirillo__shearedGridReducedLeeRank/DiskMatchRight0.lean.
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskMatchingData
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskForestAudit

namespace Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskMatchingChecks

open scoped Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskMatchingLedger

open Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskMatchingData

set_option maxRecDepth 60000
set_option maxHeartbeats 10000000

theorem checkRight0 : (stage true 0).Valid :=
  DiskForestAudit.valid (n := 1) (by decide +kernel) (by decide +kernel)
theorem checkRight1 : (stage true 1).Valid :=
  DiskForestAudit.valid (n := 2) (by decide +kernel) (by decide +kernel)
theorem checkRight2 : (stage true 2).Valid :=
  DiskForestAudit.valid (n := 4) (by decide +kernel) (by decide +kernel)
theorem checkRight3 : (stage true 3).Valid :=
  DiskForestAudit.valid (n := 5) (by decide +kernel) (by decide +kernel)
theorem checkRight4 : (stage true 4).Valid :=
  DiskForestAudit.valid (n := 10) (by decide +kernel) (by decide +kernel)
theorem checkRight5 : (stage true 5).Valid :=
  DiskForestAudit.valid (n := 13) (by decide +kernel) (by decide +kernel)
theorem checkRight6 : (stage true 6).Valid :=
  DiskForestAudit.valid (n := 14) (by decide +kernel) (by decide +kernel)
theorem checkRight7 : (stage true 7).Valid :=
  DiskForestAudit.valid (n := 14) (by decide +kernel) (by decide +kernel)
theorem checkRight8 : (stage true 8).Valid :=
  DiskForestAudit.valid (n := 14) (by decide +kernel) (by decide +kernel)
theorem checkRight9 : (stage true 9).Valid :=
  DiskForestAudit.valid (n := 14) (by decide +kernel) (by decide +kernel)
theorem checkRight10 : (stage true 10).Valid :=
  DiskForestAudit.valid (n := 14) (by decide +kernel) (by decide +kernel)
theorem checkRight11 : (stage true 11).Valid :=
  DiskForestAudit.valid (n := 28) (by decide +kernel) (by decide +kernel)
theorem checkRight12 : (stage true 12).Valid :=
  DiskForestAudit.valid (n := 37) (by decide +kernel) (by decide +kernel)

end Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskMatchingChecks
