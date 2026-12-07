-- Adapted from LOT o145, 15bdda61 at 15bdda615153, Submission/Obl/Piccirillo__shearedGridReducedLeeRank/DiskLabelChecks/Right01To04.lean.
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskStageAudit
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskData.Right01
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskHints.Right01
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskData.Right02
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskHints.Right02
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskData.Right03
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskHints.Right03
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskData.Right04
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskHints.Right04

section

/- Ported from this LOT tree, o134/x0351, e7a49bd, DiskLabelChecks/Right01.lean. -/

/-! Integer data from the two-disk computation of o145/x0319 (989b770). -/
namespace Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskReplay

set_option maxRecDepth 65536
set_option maxHeartbeats 0

private theorem right01Labels0 : audit (labelCheck right01Crossing right01Layout right01Cache) 0 2 = true := by decide +kernel

theorem right01Labels : ∀ i < right01Cache.liftBook.size, labelCheck right01Crossing right01Layout right01Cache i = true :=
  fun i hi => audit_at right01Labels0 (Nat.zero_le i) hi

end Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskReplay

end

section

/- Ported from this LOT tree, o134/x0351, e7a49bd, DiskLabelChecks/Right02.lean. -/

/-! Integer data from the two-disk computation of o145/x0319 (989b770). -/
namespace Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskReplay

set_option maxRecDepth 65536
set_option maxHeartbeats 0

private theorem right02Labels0 : audit (labelCheck right02Crossing right02Layout right02Cache) 0 5 = true := by decide +kernel

theorem right02Labels : ∀ i < right02Cache.liftBook.size, labelCheck right02Crossing right02Layout right02Cache i = true :=
  fun i hi => audit_at right02Labels0 (Nat.zero_le i) hi

end Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskReplay

end

section

/- Ported from this LOT tree, o134/x0351, e7a49bd, DiskLabelChecks/Right03.lean. -/

/-! Integer data from the two-disk computation of o145/x0319 (989b770). -/
namespace Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskReplay

set_option maxRecDepth 65536
set_option maxHeartbeats 0

private theorem right03Labels0 : audit (labelCheck right03Crossing right03Layout right03Cache) 0 15 = true := by decide +kernel

theorem right03Labels : ∀ i < right03Cache.liftBook.size, labelCheck right03Crossing right03Layout right03Cache i = true :=
  fun i hi => audit_at right03Labels0 (Nat.zero_le i) hi

end Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskReplay

end

section

/- Ported from this LOT tree, o134/x0351, e7a49bd, DiskLabelChecks/Right04.lean. -/

/-! Integer data from the two-disk computation of o145/x0319 (989b770). -/
namespace Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskReplay

set_option maxRecDepth 65536
set_option maxHeartbeats 0

private theorem right04Labels0 : audit (labelCheck right04Crossing right04Layout right04Cache) 0 18 = true := by decide +kernel

theorem right04Labels : ∀ i < right04Cache.liftBook.size, labelCheck right04Crossing right04Layout right04Cache i = true :=
  fun i hi => audit_at right04Labels0 (Nat.zero_le i) hi

end Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskReplay

end
