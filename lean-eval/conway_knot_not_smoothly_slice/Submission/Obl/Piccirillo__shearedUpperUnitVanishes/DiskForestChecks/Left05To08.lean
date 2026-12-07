-- Adapted from LOT o145, 15bdda61 at 15bdda615153, Submission/Obl/Piccirillo__shearedGridReducedLeeRank/DiskForestChecks/Left05To08.lean.
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskForest
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskForestData.Left05
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskHints.Left05
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskData.Left05
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskForestData.Left06
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskHints.Left06
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskData.Left06
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskForestData.Left07
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskHints.Left07
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskData.Left07
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskForestData.Left08
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskHints.Left08
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskData.Left08

section

/- Ported from this LOT tree, o134/x0351, d08cc0d, DiskForestChecks/Left05.lean. -/

/-! Integer data from the two-disk computation of o145/x0319 (989b770). -/
namespace Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskReplay

set_option maxRecDepth 65536
set_option maxHeartbeats 0

private theorem left05ForestOK0 : audit (Forest.checkPort left05Forest left05Crossing left05Layout left05Cache) 0 10 = true := by decide +kernel

theorem left05ForestOK : ∀ i < left05Cache.portBook.size, (Forest.checkPort left05Forest left05Crossing left05Layout left05Cache) i = true :=
  fun i hi => audit_at left05ForestOK0 (Nat.zero_le i) hi

end Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskReplay

end

section

/- Ported from this LOT tree, o134/x0351, d08cc0d, DiskForestChecks/Left06.lean. -/

/-! Integer data from the two-disk computation of o145/x0319 (989b770). -/
namespace Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskReplay

set_option maxRecDepth 65536
set_option maxHeartbeats 0

private theorem left06ForestOK0 : audit (Forest.checkPort left06Forest left06Crossing left06Layout left06Cache) 0 10 = true := by decide +kernel

theorem left06ForestOK : ∀ i < left06Cache.portBook.size, (Forest.checkPort left06Forest left06Crossing left06Layout left06Cache) i = true :=
  fun i hi => audit_at left06ForestOK0 (Nat.zero_le i) hi

end Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskReplay

end

section

/- Ported from this LOT tree, o134/x0351, d08cc0d, DiskForestChecks/Left07.lean. -/

/-! Integer data from the two-disk computation of o145/x0319 (989b770). -/
namespace Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskReplay

set_option maxRecDepth 65536
set_option maxHeartbeats 0

private theorem left07ForestOK0 : audit (Forest.checkPort left07Forest left07Crossing left07Layout left07Cache) 0 20 = true := by decide +kernel

theorem left07ForestOK : ∀ i < left07Cache.portBook.size, (Forest.checkPort left07Forest left07Crossing left07Layout left07Cache) i = true :=
  fun i hi => audit_at left07ForestOK0 (Nat.zero_le i) hi

end Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskReplay

end

section

/- Ported from this LOT tree, o134/x0351, d08cc0d, DiskForestChecks/Left08.lean. -/

/-! Integer data from the two-disk computation of o145/x0319 (989b770). -/
namespace Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskReplay

set_option maxRecDepth 65536
set_option maxHeartbeats 0

private theorem left08ForestOK0 : audit (Forest.checkPort left08Forest left08Crossing left08Layout left08Cache) 0 26 = true := by decide +kernel

theorem left08ForestOK : ∀ i < left08Cache.portBook.size, (Forest.checkPort left08Forest left08Crossing left08Layout left08Cache) i = true :=
  fun i hi => audit_at left08ForestOK0 (Nat.zero_le i) hi

end Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskReplay

end
