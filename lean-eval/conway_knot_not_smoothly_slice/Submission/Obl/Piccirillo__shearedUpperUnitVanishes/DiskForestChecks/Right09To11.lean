-- Adapted from LOT o145, 15bdda61 at 15bdda615153, Submission/Obl/Piccirillo__shearedGridReducedLeeRank/DiskForestChecks/Right09To11.lean.
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskForest
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskForestData.Right09
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskHints.Right09
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskData.Right09
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskForestData.Right10
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskHints.Right10
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskData.Right10
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskForestData.Right11
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskHints.Right11
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskData.Right11

section

/- Ported from this LOT tree, o134/x0351, d08cc0d, DiskForestChecks/Right09.lean. -/

/-! Integer data from the two-disk computation of o145/x0319 (989b770). -/
namespace Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskReplay

set_option maxRecDepth 65536
set_option maxHeartbeats 0

private theorem right09ForestOK0 : audit (Forest.checkPort right09Forest right09Crossing right09Layout right09Cache) 0 28 = true := by decide +kernel

theorem right09ForestOK : ∀ i < right09Cache.portBook.size, (Forest.checkPort right09Forest right09Crossing right09Layout right09Cache) i = true :=
  fun i hi => audit_at right09ForestOK0 (Nat.zero_le i) hi

end Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskReplay

end

section

/- Ported from this LOT tree, o134/x0351, d08cc0d, DiskForestChecks/Right10.lean. -/

/-! Integer data from the two-disk computation of o145/x0319 (989b770). -/
namespace Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskReplay

set_option maxRecDepth 65536
set_option maxHeartbeats 0

private theorem right10ForestOK0 : audit (Forest.checkPort right10Forest right10Crossing right10Layout right10Cache) 0 28 = true := by decide +kernel

theorem right10ForestOK : ∀ i < right10Cache.portBook.size, (Forest.checkPort right10Forest right10Crossing right10Layout right10Cache) i = true :=
  fun i hi => audit_at right10ForestOK0 (Nat.zero_le i) hi

end Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskReplay

end

section

/- Ported from this LOT tree, o134/x0351, d08cc0d, DiskForestChecks/Right11.lean. -/

/-! Integer data from the two-disk computation of o145/x0319 (989b770). -/
namespace Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskReplay

set_option maxRecDepth 65536
set_option maxHeartbeats 0

private theorem right11ForestOK0 : audit (Forest.checkPort right11Forest right11Crossing right11Layout right11Cache) 0 28 = true := by decide +kernel

theorem right11ForestOK : ∀ i < right11Cache.portBook.size, (Forest.checkPort right11Forest right11Crossing right11Layout right11Cache) i = true :=
  fun i hi => audit_at right11ForestOK0 (Nat.zero_le i) hi

end Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskReplay

end
