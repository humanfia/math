-- Adapted from LOT o145, 15bdda61 at 15bdda615153, Submission/Obl/Piccirillo__shearedGridReducedLeeRank/DiskForestChecks/Right05To08.lean.
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskForest
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskForestData.Right05
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskHints.Right05
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskData.Right05
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskForestData.Right06
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskHints.Right06
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskData.Right06
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskForestData.Right07
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskHints.Right07
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskData.Right07
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskForestData.Right08
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskHints.Right08
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskData.Right08

section

/- Ported from this LOT tree, o134/x0351, d08cc0d, DiskForestChecks/Right05.lean. -/

/-! Integer data from the two-disk computation of o145/x0319 (989b770). -/
namespace Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskReplay

set_option maxRecDepth 65536
set_option maxHeartbeats 0

private theorem right05ForestOK0 : audit (Forest.checkPort right05Forest right05Crossing right05Layout right05Cache) 0 20 = true := by decide +kernel

theorem right05ForestOK : ∀ i < right05Cache.portBook.size, (Forest.checkPort right05Forest right05Crossing right05Layout right05Cache) i = true :=
  fun i hi => audit_at right05ForestOK0 (Nat.zero_le i) hi

end Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskReplay

end

section

/- Ported from this LOT tree, o134/x0351, d08cc0d, DiskForestChecks/Right06.lean. -/

/-! Integer data from the two-disk computation of o145/x0319 (989b770). -/
namespace Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskReplay

set_option maxRecDepth 65536
set_option maxHeartbeats 0

private theorem right06ForestOK0 : audit (Forest.checkPort right06Forest right06Crossing right06Layout right06Cache) 0 26 = true := by decide +kernel

theorem right06ForestOK : ∀ i < right06Cache.portBook.size, (Forest.checkPort right06Forest right06Crossing right06Layout right06Cache) i = true :=
  fun i hi => audit_at right06ForestOK0 (Nat.zero_le i) hi

end Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskReplay

end

section

/- Ported from this LOT tree, o134/x0351, d08cc0d, DiskForestChecks/Right07.lean. -/

/-! Integer data from the two-disk computation of o145/x0319 (989b770). -/
namespace Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskReplay

set_option maxRecDepth 65536
set_option maxHeartbeats 0

private theorem right07ForestOK0 : audit (Forest.checkPort right07Forest right07Crossing right07Layout right07Cache) 0 28 = true := by decide +kernel

theorem right07ForestOK : ∀ i < right07Cache.portBook.size, (Forest.checkPort right07Forest right07Crossing right07Layout right07Cache) i = true :=
  fun i hi => audit_at right07ForestOK0 (Nat.zero_le i) hi

end Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskReplay

end

section

/- Ported from this LOT tree, o134/x0351, d08cc0d, DiskForestChecks/Right08.lean. -/

/-! Integer data from the two-disk computation of o145/x0319 (989b770). -/
namespace Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskReplay

set_option maxRecDepth 65536
set_option maxHeartbeats 0

private theorem right08ForestOK0 : audit (Forest.checkPort right08Forest right08Crossing right08Layout right08Cache) 0 28 = true := by decide +kernel

theorem right08ForestOK : ∀ i < right08Cache.portBook.size, (Forest.checkPort right08Forest right08Crossing right08Layout right08Cache) i = true :=
  fun i hi => audit_at right08ForestOK0 (Nat.zero_le i) hi

end Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskReplay

end
