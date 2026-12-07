-- Adapted from LOT o145, 15bdda61 at 15bdda615153, Submission/Obl/Piccirillo__shearedGridReducedLeeRank/DiskLabelChecks/Right09To11.lean.
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskStageAudit
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskData.Right09
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskHints.Right09
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskData.Right10
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskHints.Right10
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskData.Right11
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskHints.Right11

section

/- Ported from this LOT tree, o134/x0351, e7a49bd, DiskLabelChecks/Right09.lean. -/

/-! Integer data from the two-disk computation of o145/x0319 (989b770). -/
namespace Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskReplay

set_option maxRecDepth 65536
set_option maxHeartbeats 0

private theorem right09Labels0 : audit (labelCheck right09Crossing right09Layout right09Cache) 0 157 = true := by decide +kernel

theorem right09Labels : ∀ i < right09Cache.liftBook.size, labelCheck right09Crossing right09Layout right09Cache i = true :=
  fun i hi => audit_at right09Labels0 (Nat.zero_le i) hi

end Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskReplay

end

section

/- Ported from this LOT tree, o134/x0351, e7a49bd, DiskLabelChecks/Right10.lean. -/

/-! Integer data from the two-disk computation of o145/x0319 (989b770). -/
namespace Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskReplay

set_option maxRecDepth 65536
set_option maxHeartbeats 0

private theorem right10Labels0 : audit (labelCheck right10Crossing right10Layout right10Cache) 0 189 = true := by decide +kernel

theorem right10Labels : ∀ i < right10Cache.liftBook.size, labelCheck right10Crossing right10Layout right10Cache i = true :=
  fun i hi => audit_at right10Labels0 (Nat.zero_le i) hi

end Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskReplay

end

section

/- Ported from this LOT tree, o134/x0351, e7a49bd, DiskLabelChecks/Right11.lean. -/

/-! Integer data from the two-disk computation of o145/x0319 (989b770). -/
namespace Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskReplay

set_option maxRecDepth 65536
set_option maxHeartbeats 0

private theorem right11Labels0 : audit (labelCheck right11Crossing right11Layout right11Cache) 0 177 = true := by decide +kernel

theorem right11Labels : ∀ i < right11Cache.liftBook.size, labelCheck right11Crossing right11Layout right11Cache i = true :=
  fun i hi => audit_at right11Labels0 (Nat.zero_le i) hi

end Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskReplay

end
