-- Adapted from LOT o145, 15bdda61 at 15bdda615153, Submission/Obl/Piccirillo__shearedGridReducedLeeRank/DiskForestChecks/Right01To04.lean.
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskForest
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskForestData.Right01
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskHints.Right01
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskData.Right01
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskForestData.Right02
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskHints.Right02
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskData.Right02
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskForestData.Right03
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskHints.Right03
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskData.Right03
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskForestData.Right04
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskHints.Right04
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskData.Right04

section

/- Ported from this LOT tree, o134/x0351, d08cc0d, DiskForestChecks/Right01.lean. -/

/-! Integer data from the two-disk computation of o145/x0319 (989b770). -/
namespace Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskReplay

set_option maxRecDepth 65536
set_option maxHeartbeats 0

private theorem right01ForestOK0 : audit (Forest.checkPort right01Forest right01Crossing right01Layout right01Cache) 0 2 = true := by decide +kernel

theorem right01ForestOK : ∀ i < right01Cache.portBook.size, (Forest.checkPort right01Forest right01Crossing right01Layout right01Cache) i = true :=
  fun i hi => audit_at right01ForestOK0 (Nat.zero_le i) hi

end Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskReplay

end

section

/- Ported from this LOT tree, o134/x0351, d08cc0d, DiskForestChecks/Right02.lean. -/

/-! Integer data from the two-disk computation of o145/x0319 (989b770). -/
namespace Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskReplay

set_option maxRecDepth 65536
set_option maxHeartbeats 0

private theorem right02ForestOK0 : audit (Forest.checkPort right02Forest right02Crossing right02Layout right02Cache) 0 4 = true := by decide +kernel

theorem right02ForestOK : ∀ i < right02Cache.portBook.size, (Forest.checkPort right02Forest right02Crossing right02Layout right02Cache) i = true :=
  fun i hi => audit_at right02ForestOK0 (Nat.zero_le i) hi

end Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskReplay

end

section

/- Ported from this LOT tree, o134/x0351, d08cc0d, DiskForestChecks/Right03.lean. -/

/-! Integer data from the two-disk computation of o145/x0319 (989b770). -/
namespace Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskReplay

set_option maxRecDepth 65536
set_option maxHeartbeats 0

private theorem right03ForestOK0 : audit (Forest.checkPort right03Forest right03Crossing right03Layout right03Cache) 0 8 = true := by decide +kernel

theorem right03ForestOK : ∀ i < right03Cache.portBook.size, (Forest.checkPort right03Forest right03Crossing right03Layout right03Cache) i = true :=
  fun i hi => audit_at right03ForestOK0 (Nat.zero_le i) hi

end Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskReplay

end

section

/- Ported from this LOT tree, o134/x0351, d08cc0d, DiskForestChecks/Right04.lean. -/

/-! Integer data from the two-disk computation of o145/x0319 (989b770). -/
namespace Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskReplay

set_option maxRecDepth 65536
set_option maxHeartbeats 0

private theorem right04ForestOK0 : audit (Forest.checkPort right04Forest right04Crossing right04Layout right04Cache) 0 10 = true := by decide +kernel

theorem right04ForestOK : ∀ i < right04Cache.portBook.size, (Forest.checkPort right04Forest right04Crossing right04Layout right04Cache) i = true :=
  fun i hi => audit_at right04ForestOK0 (Nat.zero_le i) hi

end Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskReplay

end
