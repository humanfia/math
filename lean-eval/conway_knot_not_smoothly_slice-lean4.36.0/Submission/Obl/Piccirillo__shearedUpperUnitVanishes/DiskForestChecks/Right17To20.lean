-- Adapted from LOT o145, 15bdda61 at 15bdda615153, Submission/Obl/Piccirillo__shearedGridReducedLeeRank/DiskForestChecks/Right17To20.lean.
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskCachedForest
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskForestData.Right17
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.ShapeStages.Sides.Right17To20
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskForestData.Right18
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskForestData.Right19
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskForestData.Right20

section

/- Ported from this LOT tree, o134/x0351, d08cc0d, DiskForestChecks/Right17.lean. -/

/-! Integer data from the two-disk computation of o145/x0319 (989b770). -/
namespace Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskReplay

set_option maxRecDepth 65536
set_option maxHeartbeats 0

private theorem right17ForestOK0 : audit (Forest.cachedPort right17Sides right17Forest right17Crossing right17Layout right17Cache) 0 84 = true := by decide +kernel

theorem right17ForestOK : ∀ i < right17Cache.portBook.size, (Forest.checkPort right17Forest right17Crossing right17Layout right17Cache) i = true :=
  fun i hi => Forest.cachedPort_sound hi (right17SideChecked i hi)
    (audit_at right17ForestOK0 (Nat.zero_le i) hi)

end Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskReplay

end

section

/- Ported from this LOT tree, o134/x0351, d08cc0d, DiskForestChecks/Right18.lean. -/

/-! Integer data from the two-disk computation of o145/x0319 (989b770). -/
namespace Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskReplay

set_option maxRecDepth 65536
set_option maxHeartbeats 0

private theorem right18ForestOK0 : audit (Forest.cachedPort right18Sides right18Forest right18Crossing right18Layout right18Cache) 0 84 = true := by decide +kernel

theorem right18ForestOK : ∀ i < right18Cache.portBook.size, (Forest.checkPort right18Forest right18Crossing right18Layout right18Cache) i = true :=
  fun i hi => Forest.cachedPort_sound hi (right18SideChecked i hi)
    (audit_at right18ForestOK0 (Nat.zero_le i) hi)

end Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskReplay

end

section

/- Ported from this LOT tree, o134/x0351, d08cc0d, DiskForestChecks/Right19.lean. -/

/-! Integer data from the two-disk computation of o145/x0319 (989b770). -/
namespace Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskReplay

set_option maxRecDepth 65536
set_option maxHeartbeats 0

private theorem right19ForestOK0 : audit (Forest.cachedPort right19Sides right19Forest right19Crossing right19Layout right19Cache) 0 84 = true := by decide +kernel

theorem right19ForestOK : ∀ i < right19Cache.portBook.size, (Forest.checkPort right19Forest right19Crossing right19Layout right19Cache) i = true :=
  fun i hi => Forest.cachedPort_sound hi (right19SideChecked i hi)
    (audit_at right19ForestOK0 (Nat.zero_le i) hi)

end Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskReplay

end

section

/- Ported from this LOT tree, o134/x0351, d08cc0d, DiskForestChecks/Right20.lean. -/

/-! Integer data from the two-disk computation of o145/x0319 (989b770). -/
namespace Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskReplay

set_option maxRecDepth 65536
set_option maxHeartbeats 0

private theorem right20ForestOK0 : audit (Forest.cachedPort right20Sides right20Forest right20Crossing right20Layout right20Cache) 0 84 = true := by decide +kernel

theorem right20ForestOK : ∀ i < right20Cache.portBook.size, (Forest.checkPort right20Forest right20Crossing right20Layout right20Cache) i = true :=
  fun i hi => Forest.cachedPort_sound hi (right20SideChecked i hi)
    (audit_at right20ForestOK0 (Nat.zero_le i) hi)

end Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskReplay

end
