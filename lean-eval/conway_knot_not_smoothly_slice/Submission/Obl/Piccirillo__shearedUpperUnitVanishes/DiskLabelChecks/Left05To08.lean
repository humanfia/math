-- Adapted from LOT o145, 15bdda61 at 15bdda615153, Submission/Obl/Piccirillo__shearedGridReducedLeeRank/DiskLabelChecks/Left05To08.lean.
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskStageAudit
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskData.Left05
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskHints.Left05
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskData.Left06
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskHints.Left06
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskData.Left07
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskHints.Left07
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskData.Left08
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskHints.Left08

section

/- Ported from this LOT tree, o134/x0351, e7a49bd, DiskLabelChecks/Left05.lean. -/

/-! Integer data from the two-disk computation of o145/x0319 (989b770). -/
namespace Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskReplay

set_option maxRecDepth 65536
set_option maxHeartbeats 0

private theorem left05Labels0 : audit (labelCheck left05Crossing left05Layout left05Cache) 0 31 = true := by decide +kernel

theorem left05Labels : ∀ i < left05Cache.liftBook.size, labelCheck left05Crossing left05Layout left05Cache i = true :=
  fun i hi => audit_at left05Labels0 (Nat.zero_le i) hi

end Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskReplay

end

section

/- Ported from this LOT tree, o134/x0351, e7a49bd, DiskLabelChecks/Left06.lean. -/

/-! Integer data from the two-disk computation of o145/x0319 (989b770). -/
namespace Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskReplay

set_option maxRecDepth 65536
set_option maxHeartbeats 0

private theorem left06Labels0 : audit (labelCheck left06Crossing left06Layout left06Cache) 0 36 = true := by decide +kernel

theorem left06Labels : ∀ i < left06Cache.liftBook.size, labelCheck left06Crossing left06Layout left06Cache i = true :=
  fun i hi => audit_at left06Labels0 (Nat.zero_le i) hi

end Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskReplay

end

section

/- Ported from this LOT tree, o134/x0351, e7a49bd, DiskLabelChecks/Left07.lean. -/

/-! Integer data from the two-disk computation of o145/x0319 (989b770). -/
namespace Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskReplay

set_option maxRecDepth 65536
set_option maxHeartbeats 0

private theorem left07Labels0 : audit (labelCheck left07Crossing left07Layout left07Cache) 0 88 = true := by decide +kernel

theorem left07Labels : ∀ i < left07Cache.liftBook.size, labelCheck left07Crossing left07Layout left07Cache i = true :=
  fun i hi => audit_at left07Labels0 (Nat.zero_le i) hi

end Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskReplay

end

section

/- Ported from this LOT tree, o134/x0351, e7a49bd, DiskLabelChecks/Left08.lean. -/

/-! Integer data from the two-disk computation of o145/x0319 (989b770). -/
namespace Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskReplay

set_option maxRecDepth 65536
set_option maxHeartbeats 0

private theorem left08Labels0 : audit (labelCheck left08Crossing left08Layout left08Cache) 0 138 = true := by decide +kernel

theorem left08Labels : ∀ i < left08Cache.liftBook.size, labelCheck left08Crossing left08Layout left08Cache i = true :=
  fun i hi => audit_at left08Labels0 (Nat.zero_le i) hi

end Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskReplay

end
