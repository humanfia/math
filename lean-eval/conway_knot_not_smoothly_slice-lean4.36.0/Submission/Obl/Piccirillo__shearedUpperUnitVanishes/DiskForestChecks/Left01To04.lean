-- Adapted from LOT o145, 15bdda61 at 15bdda615153, Submission/Obl/Piccirillo__shearedGridReducedLeeRank/DiskForestChecks/Left01To04.lean.
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskForest
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskForestData.Left01
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskHints.Left01
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskData.Left01
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskForestData.Left02
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskHints.Left02
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskData.Left02
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskForestData.Left03
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskHints.Left03
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskData.Left03
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskForestData.Left04
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskHints.Left04
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskData.Left04

section

/- Ported from this LOT tree, o134/x0351, d08cc0d, DiskForestChecks/Left01.lean. -/

/-! Integer data from the two-disk computation of o145/x0319 (989b770). -/
namespace Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskReplay

set_option maxRecDepth 65536
set_option maxHeartbeats 0

private theorem left01ForestOK0 : audit (Forest.checkPort left01Forest left01Crossing left01Layout left01Cache) 0 2 = true := by decide +kernel

theorem left01ForestOK : ∀ i < left01Cache.portBook.size, (Forest.checkPort left01Forest left01Crossing left01Layout left01Cache) i = true :=
  fun i hi => audit_at left01ForestOK0 (Nat.zero_le i) hi

end Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskReplay

end

section

/- Ported from this LOT tree, o134/x0351, d08cc0d, DiskForestChecks/Left02.lean. -/

/-! Integer data from the two-disk computation of o145/x0319 (989b770). -/
namespace Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskReplay

set_option maxRecDepth 65536
set_option maxHeartbeats 0

private theorem left02ForestOK0 : audit (Forest.checkPort left02Forest left02Crossing left02Layout left02Cache) 0 4 = true := by decide +kernel

theorem left02ForestOK : ∀ i < left02Cache.portBook.size, (Forest.checkPort left02Forest left02Crossing left02Layout left02Cache) i = true :=
  fun i hi => audit_at left02ForestOK0 (Nat.zero_le i) hi

end Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskReplay

end

section

/- Ported from this LOT tree, o134/x0351, d08cc0d, DiskForestChecks/Left03.lean. -/

/-! Integer data from the two-disk computation of o145/x0319 (989b770). -/
namespace Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskReplay

set_option maxRecDepth 65536
set_option maxHeartbeats 0

private theorem left03ForestOK0 : audit (Forest.checkPort left03Forest left03Crossing left03Layout left03Cache) 0 4 = true := by decide +kernel

theorem left03ForestOK : ∀ i < left03Cache.portBook.size, (Forest.checkPort left03Forest left03Crossing left03Layout left03Cache) i = true :=
  fun i hi => audit_at left03ForestOK0 (Nat.zero_le i) hi

end Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskReplay

end

section

/- Ported from this LOT tree, o134/x0351, d08cc0d, DiskForestChecks/Left04.lean. -/

/-! Integer data from the two-disk computation of o145/x0319 (989b770). -/
namespace Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskReplay

set_option maxRecDepth 65536
set_option maxHeartbeats 0

private theorem left04ForestOK0 : audit (Forest.checkPort left04Forest left04Crossing left04Layout left04Cache) 0 8 = true := by decide +kernel

theorem left04ForestOK : ∀ i < left04Cache.portBook.size, (Forest.checkPort left04Forest left04Crossing left04Layout left04Cache) i = true :=
  fun i hi => audit_at left04ForestOK0 (Nat.zero_le i) hi

end Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskReplay

end
