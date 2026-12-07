-- Adapted from LOT o145, 15bdda61 at 15bdda615153, Submission/Obl/Piccirillo__shearedGridReducedLeeRank/ShapeStages/Sides/Right17To20.lean.
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskSideCache
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskHints.Right17
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.ShapeStages.Data.Right17
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskHints.Right18
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.ShapeStages.Data.Right18
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskHints.Right19
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.ShapeStages.Data.Right19
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskHints.Right20
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.ShapeStages.Data.Right20

section

namespace Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskReplay

set_option maxRecDepth 65536
set_option maxHeartbeats 0

private theorem right17SideCheckedAt0 : audit (SideCache.validAt right17Sides right17Crossing right17Layout right17Cache) 0 16 = true := by decide +kernel

private theorem right17SideCheckedAt16 : audit (SideCache.validAt right17Sides right17Crossing right17Layout right17Cache) 16 16 = true := by decide +kernel

private theorem right17SideCheckedAt32 : audit (SideCache.validAt right17Sides right17Crossing right17Layout right17Cache) 32 16 = true := by decide +kernel

private theorem right17SideCheckedAt48 : audit (SideCache.validAt right17Sides right17Crossing right17Layout right17Cache) 48 16 = true := by decide +kernel

private theorem right17SideCheckedAt64 : audit (SideCache.validAt right17Sides right17Crossing right17Layout right17Cache) 64 16 = true := by decide +kernel

private theorem right17SideCheckedAt80 : audit (SideCache.validAt right17Sides right17Crossing right17Layout right17Cache) 80 4 = true := by decide +kernel

private theorem right17SideCheckedAt0Size32 : audit (SideCache.validAt right17Sides right17Crossing right17Layout right17Cache) 0 32 = true :=
  @audit_join _ 0 16 16 right17SideCheckedAt0 right17SideCheckedAt16

private theorem right17SideCheckedAt32Size32 : audit (SideCache.validAt right17Sides right17Crossing right17Layout right17Cache) 32 32 = true :=
  @audit_join _ 32 16 16 right17SideCheckedAt32 right17SideCheckedAt48

private theorem right17SideCheckedAt64Size20 : audit (SideCache.validAt right17Sides right17Crossing right17Layout right17Cache) 64 20 = true :=
  @audit_join _ 64 16 4 right17SideCheckedAt64 right17SideCheckedAt80

private theorem right17SideCheckedAt0Size64 : audit (SideCache.validAt right17Sides right17Crossing right17Layout right17Cache) 0 64 = true :=
  @audit_join _ 0 32 32 right17SideCheckedAt0Size32 right17SideCheckedAt32Size32

private theorem right17SideCheckedAt0Size84 : audit (SideCache.validAt right17Sides right17Crossing right17Layout right17Cache) 0 84 = true :=
  @audit_join _ 0 64 20 right17SideCheckedAt0Size64 right17SideCheckedAt64Size20

theorem right17SideChecked : ∀ i < right17Cache.portBook.size, (SideCache.validAt right17Sides right17Crossing right17Layout right17Cache) i = true :=
  fun i hi => audit_at right17SideCheckedAt0Size84 (Nat.zero_le i) hi

end Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskReplay

end

section

namespace Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskReplay

set_option maxRecDepth 65536
set_option maxHeartbeats 0

private theorem right18SideCheckedAt0 : audit (SideCache.validAt right18Sides right18Crossing right18Layout right18Cache) 0 16 = true := by decide +kernel

private theorem right18SideCheckedAt16 : audit (SideCache.validAt right18Sides right18Crossing right18Layout right18Cache) 16 16 = true := by decide +kernel

private theorem right18SideCheckedAt32 : audit (SideCache.validAt right18Sides right18Crossing right18Layout right18Cache) 32 16 = true := by decide +kernel

private theorem right18SideCheckedAt48 : audit (SideCache.validAt right18Sides right18Crossing right18Layout right18Cache) 48 16 = true := by decide +kernel

private theorem right18SideCheckedAt64 : audit (SideCache.validAt right18Sides right18Crossing right18Layout right18Cache) 64 16 = true := by decide +kernel

private theorem right18SideCheckedAt80 : audit (SideCache.validAt right18Sides right18Crossing right18Layout right18Cache) 80 4 = true := by decide +kernel

private theorem right18SideCheckedAt0Size32 : audit (SideCache.validAt right18Sides right18Crossing right18Layout right18Cache) 0 32 = true :=
  @audit_join _ 0 16 16 right18SideCheckedAt0 right18SideCheckedAt16

private theorem right18SideCheckedAt32Size32 : audit (SideCache.validAt right18Sides right18Crossing right18Layout right18Cache) 32 32 = true :=
  @audit_join _ 32 16 16 right18SideCheckedAt32 right18SideCheckedAt48

private theorem right18SideCheckedAt64Size20 : audit (SideCache.validAt right18Sides right18Crossing right18Layout right18Cache) 64 20 = true :=
  @audit_join _ 64 16 4 right18SideCheckedAt64 right18SideCheckedAt80

private theorem right18SideCheckedAt0Size64 : audit (SideCache.validAt right18Sides right18Crossing right18Layout right18Cache) 0 64 = true :=
  @audit_join _ 0 32 32 right18SideCheckedAt0Size32 right18SideCheckedAt32Size32

private theorem right18SideCheckedAt0Size84 : audit (SideCache.validAt right18Sides right18Crossing right18Layout right18Cache) 0 84 = true :=
  @audit_join _ 0 64 20 right18SideCheckedAt0Size64 right18SideCheckedAt64Size20

theorem right18SideChecked : ∀ i < right18Cache.portBook.size, (SideCache.validAt right18Sides right18Crossing right18Layout right18Cache) i = true :=
  fun i hi => audit_at right18SideCheckedAt0Size84 (Nat.zero_le i) hi

end Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskReplay

end

section

namespace Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskReplay

set_option maxRecDepth 65536
set_option maxHeartbeats 0

private theorem right19SideCheckedAt0 : audit (SideCache.validAt right19Sides right19Crossing right19Layout right19Cache) 0 16 = true := by decide +kernel

private theorem right19SideCheckedAt16 : audit (SideCache.validAt right19Sides right19Crossing right19Layout right19Cache) 16 16 = true := by decide +kernel

private theorem right19SideCheckedAt32 : audit (SideCache.validAt right19Sides right19Crossing right19Layout right19Cache) 32 16 = true := by decide +kernel

private theorem right19SideCheckedAt48 : audit (SideCache.validAt right19Sides right19Crossing right19Layout right19Cache) 48 16 = true := by decide +kernel

private theorem right19SideCheckedAt64 : audit (SideCache.validAt right19Sides right19Crossing right19Layout right19Cache) 64 16 = true := by decide +kernel

private theorem right19SideCheckedAt80 : audit (SideCache.validAt right19Sides right19Crossing right19Layout right19Cache) 80 4 = true := by decide +kernel

private theorem right19SideCheckedAt0Size32 : audit (SideCache.validAt right19Sides right19Crossing right19Layout right19Cache) 0 32 = true :=
  @audit_join _ 0 16 16 right19SideCheckedAt0 right19SideCheckedAt16

private theorem right19SideCheckedAt32Size32 : audit (SideCache.validAt right19Sides right19Crossing right19Layout right19Cache) 32 32 = true :=
  @audit_join _ 32 16 16 right19SideCheckedAt32 right19SideCheckedAt48

private theorem right19SideCheckedAt64Size20 : audit (SideCache.validAt right19Sides right19Crossing right19Layout right19Cache) 64 20 = true :=
  @audit_join _ 64 16 4 right19SideCheckedAt64 right19SideCheckedAt80

private theorem right19SideCheckedAt0Size64 : audit (SideCache.validAt right19Sides right19Crossing right19Layout right19Cache) 0 64 = true :=
  @audit_join _ 0 32 32 right19SideCheckedAt0Size32 right19SideCheckedAt32Size32

private theorem right19SideCheckedAt0Size84 : audit (SideCache.validAt right19Sides right19Crossing right19Layout right19Cache) 0 84 = true :=
  @audit_join _ 0 64 20 right19SideCheckedAt0Size64 right19SideCheckedAt64Size20

theorem right19SideChecked : ∀ i < right19Cache.portBook.size, (SideCache.validAt right19Sides right19Crossing right19Layout right19Cache) i = true :=
  fun i hi => audit_at right19SideCheckedAt0Size84 (Nat.zero_le i) hi

end Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskReplay

end

section

namespace Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskReplay

set_option maxRecDepth 65536
set_option maxHeartbeats 0

private theorem right20SideCheckedAt0 : audit (SideCache.validAt right20Sides right20Crossing right20Layout right20Cache) 0 16 = true := by decide +kernel

private theorem right20SideCheckedAt16 : audit (SideCache.validAt right20Sides right20Crossing right20Layout right20Cache) 16 16 = true := by decide +kernel

private theorem right20SideCheckedAt32 : audit (SideCache.validAt right20Sides right20Crossing right20Layout right20Cache) 32 16 = true := by decide +kernel

private theorem right20SideCheckedAt48 : audit (SideCache.validAt right20Sides right20Crossing right20Layout right20Cache) 48 16 = true := by decide +kernel

private theorem right20SideCheckedAt64 : audit (SideCache.validAt right20Sides right20Crossing right20Layout right20Cache) 64 16 = true := by decide +kernel

private theorem right20SideCheckedAt80 : audit (SideCache.validAt right20Sides right20Crossing right20Layout right20Cache) 80 4 = true := by decide +kernel

private theorem right20SideCheckedAt0Size32 : audit (SideCache.validAt right20Sides right20Crossing right20Layout right20Cache) 0 32 = true :=
  @audit_join _ 0 16 16 right20SideCheckedAt0 right20SideCheckedAt16

private theorem right20SideCheckedAt32Size32 : audit (SideCache.validAt right20Sides right20Crossing right20Layout right20Cache) 32 32 = true :=
  @audit_join _ 32 16 16 right20SideCheckedAt32 right20SideCheckedAt48

private theorem right20SideCheckedAt64Size20 : audit (SideCache.validAt right20Sides right20Crossing right20Layout right20Cache) 64 20 = true :=
  @audit_join _ 64 16 4 right20SideCheckedAt64 right20SideCheckedAt80

private theorem right20SideCheckedAt0Size64 : audit (SideCache.validAt right20Sides right20Crossing right20Layout right20Cache) 0 64 = true :=
  @audit_join _ 0 32 32 right20SideCheckedAt0Size32 right20SideCheckedAt32Size32

private theorem right20SideCheckedAt0Size84 : audit (SideCache.validAt right20Sides right20Crossing right20Layout right20Cache) 0 84 = true :=
  @audit_join _ 0 64 20 right20SideCheckedAt0Size64 right20SideCheckedAt64Size20

theorem right20SideChecked : ∀ i < right20Cache.portBook.size, (SideCache.validAt right20Sides right20Crossing right20Layout right20Cache) i = true :=
  fun i hi => audit_at right20SideCheckedAt0Size84 (Nat.zero_le i) hi

end Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskReplay

end
