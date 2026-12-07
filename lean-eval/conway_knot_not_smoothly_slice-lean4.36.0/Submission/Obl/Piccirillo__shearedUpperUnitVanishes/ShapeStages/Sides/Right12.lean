-- Adapted from LOT o145, 08bbd42e at 08bbd42ec69b, Submission/Obl/Piccirillo__shearedGridReducedLeeRank/ShapeStages/Sides/Right12.lean.
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskSideCache
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskHints.Right12
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.ShapeStages.Data.Right12

namespace Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskReplay

set_option maxRecDepth 65536
set_option maxHeartbeats 0

private theorem right12SideCheckedAt0 : audit (SideCache.validAt right12Sides right12Crossing right12Layout right12Cache) 0 16 = true := by decide +kernel

private theorem right12SideCheckedAt16 : audit (SideCache.validAt right12Sides right12Crossing right12Layout right12Cache) 16 16 = true := by decide +kernel

private theorem right12SideCheckedAt32 : audit (SideCache.validAt right12Sides right12Crossing right12Layout right12Cache) 32 16 = true := by decide +kernel

private theorem right12SideCheckedAt48 : audit (SideCache.validAt right12Sides right12Crossing right12Layout right12Cache) 48 8 = true := by decide +kernel

private theorem right12SideCheckedAt0Size32 : audit (SideCache.validAt right12Sides right12Crossing right12Layout right12Cache) 0 32 = true :=
  @audit_join _ 0 16 16 right12SideCheckedAt0 right12SideCheckedAt16

private theorem right12SideCheckedAt32Size24 : audit (SideCache.validAt right12Sides right12Crossing right12Layout right12Cache) 32 24 = true :=
  @audit_join _ 32 16 8 right12SideCheckedAt32 right12SideCheckedAt48

private theorem right12SideCheckedAt0Size56 : audit (SideCache.validAt right12Sides right12Crossing right12Layout right12Cache) 0 56 = true :=
  @audit_join _ 0 32 24 right12SideCheckedAt0Size32 right12SideCheckedAt32Size24

theorem right12SideChecked : ∀ i < right12Cache.portBook.size, (SideCache.validAt right12Sides right12Crossing right12Layout right12Cache) i = true :=
  fun i hi => audit_at right12SideCheckedAt0Size56 (Nat.zero_le i) hi

end Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskReplay
