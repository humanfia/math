-- Adapted from LOT o145, 15bdda61 at 15bdda615153, Submission/Obl/Piccirillo__shearedGridReducedLeeRank/DiskLabelChecks/Left01To04.lean.
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskStageAudit
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskData.Left01
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskHints.Left01
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskData.Left02
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskHints.Left02
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskData.Left03
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskHints.Left03
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskData.Left04
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskHints.Left04

section

/- Ported from this LOT tree, o134/x0351, e7a49bd, DiskLabelChecks/Left01.lean. -/

/-! Integer data from the two-disk computation of o145/x0319 (989b770). -/
namespace Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskReplay

set_option maxRecDepth 65536
set_option maxHeartbeats 0

private theorem left01Labels0 : audit (labelCheck left01Crossing left01Layout left01Cache) 0 2 = true := by decide +kernel

theorem left01Labels : ∀ i < left01Cache.liftBook.size, labelCheck left01Crossing left01Layout left01Cache i = true :=
  fun i hi => audit_at left01Labels0 (Nat.zero_le i) hi

end Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskReplay

end

section

/- Ported from this LOT tree, o134/x0351, e7a49bd, DiskLabelChecks/Left02.lean. -/

/-! Integer data from the two-disk computation of o145/x0319 (989b770). -/
namespace Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskReplay

set_option maxRecDepth 65536
set_option maxHeartbeats 0

private theorem left02Labels0 : audit (labelCheck left02Crossing left02Layout left02Cache) 0 5 = true := by decide +kernel

theorem left02Labels : ∀ i < left02Cache.liftBook.size, labelCheck left02Crossing left02Layout left02Cache i = true :=
  fun i hi => audit_at left02Labels0 (Nat.zero_le i) hi

end Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskReplay

end

section

/- Ported from this LOT tree, o134/x0351, e7a49bd, DiskLabelChecks/Left03.lean. -/

/-! Integer data from the two-disk computation of o145/x0319 (989b770). -/
namespace Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskReplay

set_option maxRecDepth 65536
set_option maxHeartbeats 0

private theorem left03Labels0 : audit (labelCheck left03Crossing left03Layout left03Cache) 0 9 = true := by decide +kernel

theorem left03Labels : ∀ i < left03Cache.liftBook.size, labelCheck left03Crossing left03Layout left03Cache i = true :=
  fun i hi => audit_at left03Labels0 (Nat.zero_le i) hi

end Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskReplay

end

section

/- Ported from this LOT tree, o134/x0351, e7a49bd, DiskLabelChecks/Left04.lean. -/

/-! Integer data from the two-disk computation of o145/x0319 (989b770). -/
namespace Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskReplay

set_option maxRecDepth 65536
set_option maxHeartbeats 0

private theorem left04Labels0 : audit (labelCheck left04Crossing left04Layout left04Cache) 0 25 = true := by decide +kernel

theorem left04Labels : ∀ i < left04Cache.liftBook.size, labelCheck left04Crossing left04Layout left04Cache i = true :=
  fun i hi => audit_at left04Labels0 (Nat.zero_le i) hi

end Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskReplay

end
