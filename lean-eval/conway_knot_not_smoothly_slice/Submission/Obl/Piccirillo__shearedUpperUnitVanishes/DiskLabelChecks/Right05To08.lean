-- Adapted from LOT o145, 15bdda61 at 15bdda615153, Submission/Obl/Piccirillo__shearedGridReducedLeeRank/DiskLabelChecks/Right05To08.lean.
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskStageAudit
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskData.Right05
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskHints.Right05
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskData.Right06
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskHints.Right06
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskData.Right07
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskHints.Right07
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskData.Right08
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskHints.Right08

section

/- Ported from this LOT tree, o134/x0351, e7a49bd, DiskLabelChecks/Right05.lean. -/

/-! Integer data from the two-disk computation of o145/x0319 (989b770). -/
namespace Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskReplay

set_option maxRecDepth 65536
set_option maxHeartbeats 0

private theorem right05Labels0 : audit (labelCheck right05Crossing right05Layout right05Cache) 0 50 = true := by decide +kernel

theorem right05Labels : ∀ i < right05Cache.liftBook.size, labelCheck right05Crossing right05Layout right05Cache i = true :=
  fun i hi => audit_at right05Labels0 (Nat.zero_le i) hi

end Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskReplay

end

section

/- Ported from this LOT tree, o134/x0351, e7a49bd, DiskLabelChecks/Right06.lean. -/

/-! Integer data from the two-disk computation of o145/x0319 (989b770). -/
namespace Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskReplay

set_option maxRecDepth 65536
set_option maxHeartbeats 0

private theorem right06Labels0 : audit (labelCheck right06Crossing right06Layout right06Cache) 0 85 = true := by decide +kernel

theorem right06Labels : ∀ i < right06Cache.liftBook.size, labelCheck right06Crossing right06Layout right06Cache i = true :=
  fun i hi => audit_at right06Labels0 (Nat.zero_le i) hi

end Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskReplay

end

section

/- Ported from this LOT tree, o134/x0351, e7a49bd, DiskLabelChecks/Right07.lean. -/

/-! Integer data from the two-disk computation of o145/x0319 (989b770). -/
namespace Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskReplay

set_option maxRecDepth 65536
set_option maxHeartbeats 0

private theorem right07Labels0 : audit (labelCheck right07Crossing right07Layout right07Cache) 0 108 = true := by decide +kernel

theorem right07Labels : ∀ i < right07Cache.liftBook.size, labelCheck right07Crossing right07Layout right07Cache i = true :=
  fun i hi => audit_at right07Labels0 (Nat.zero_le i) hi

end Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskReplay

end

section

/- Ported from this LOT tree, o134/x0351, e7a49bd, DiskLabelChecks/Right08.lean. -/

/-! Integer data from the two-disk computation of o145/x0319 (989b770). -/
namespace Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskReplay

set_option maxRecDepth 65536
set_option maxHeartbeats 0

private theorem right08Labels0 : audit (labelCheck right08Crossing right08Layout right08Cache) 0 132 = true := by decide +kernel

theorem right08Labels : ∀ i < right08Cache.liftBook.size, labelCheck right08Crossing right08Layout right08Cache i = true :=
  fun i hi => audit_at right08Labels0 (Nat.zero_le i) hi

end Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskReplay

end
