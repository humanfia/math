-- Adapted from LOT o145, 15bdda61 at 15bdda615153, Submission/Obl/Piccirillo__shearedGridReducedLeeRank/ShapeStages/Sides/Left09To12.lean.
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskSideCache
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskHints.Left09
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.ShapeStages.Data.Left09
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskHints.Left10
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.ShapeStages.Data.Left10
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskHints.Left11
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.ShapeStages.Data.Left11
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskHints.Left12
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.ShapeStages.Data.Left12

section

namespace Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskReplay

set_option maxRecDepth 65536
set_option maxHeartbeats 0

private theorem left09SideCheckedAt0 : audit (SideCache.validAt left09Sides left09Crossing left09Layout left09Cache) 0 16 = true := by decide +kernel

private theorem left09SideCheckedAt16 : audit (SideCache.validAt left09Sides left09Crossing left09Layout left09Cache) 16 16 = true := by decide +kernel

private theorem left09SideCheckedAt32 : audit (SideCache.validAt left09Sides left09Crossing left09Layout left09Cache) 32 16 = true := by decide +kernel

private theorem left09SideCheckedAt48 : audit (SideCache.validAt left09Sides left09Crossing left09Layout left09Cache) 48 4 = true := by decide +kernel

private theorem left09SideCheckedAt0Size32 : audit (SideCache.validAt left09Sides left09Crossing left09Layout left09Cache) 0 32 = true :=
  @audit_join _ 0 16 16 left09SideCheckedAt0 left09SideCheckedAt16

private theorem left09SideCheckedAt32Size20 : audit (SideCache.validAt left09Sides left09Crossing left09Layout left09Cache) 32 20 = true :=
  @audit_join _ 32 16 4 left09SideCheckedAt32 left09SideCheckedAt48

private theorem left09SideCheckedAt0Size52 : audit (SideCache.validAt left09Sides left09Crossing left09Layout left09Cache) 0 52 = true :=
  @audit_join _ 0 32 20 left09SideCheckedAt0Size32 left09SideCheckedAt32Size20

theorem left09SideChecked : ∀ i < left09Cache.portBook.size, (SideCache.validAt left09Sides left09Crossing left09Layout left09Cache) i = true :=
  fun i hi => audit_at left09SideCheckedAt0Size52 (Nat.zero_le i) hi

end Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskReplay

end

section

namespace Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskReplay

set_option maxRecDepth 65536
set_option maxHeartbeats 0

private theorem left10SideCheckedAt0 : audit (SideCache.validAt left10Sides left10Crossing left10Layout left10Cache) 0 16 = true := by decide +kernel

private theorem left10SideCheckedAt16 : audit (SideCache.validAt left10Sides left10Crossing left10Layout left10Cache) 16 16 = true := by decide +kernel

private theorem left10SideCheckedAt32 : audit (SideCache.validAt left10Sides left10Crossing left10Layout left10Cache) 32 16 = true := by decide +kernel

private theorem left10SideCheckedAt48 : audit (SideCache.validAt left10Sides left10Crossing left10Layout left10Cache) 48 16 = true := by decide +kernel

private theorem left10SideCheckedAt64 : audit (SideCache.validAt left10Sides left10Crossing left10Layout left10Cache) 64 8 = true := by decide +kernel

private theorem left10SideCheckedAt0Size32 : audit (SideCache.validAt left10Sides left10Crossing left10Layout left10Cache) 0 32 = true :=
  @audit_join _ 0 16 16 left10SideCheckedAt0 left10SideCheckedAt16

private theorem left10SideCheckedAt32Size32 : audit (SideCache.validAt left10Sides left10Crossing left10Layout left10Cache) 32 32 = true :=
  @audit_join _ 32 16 16 left10SideCheckedAt32 left10SideCheckedAt48

private theorem left10SideCheckedAt0Size64 : audit (SideCache.validAt left10Sides left10Crossing left10Layout left10Cache) 0 64 = true :=
  @audit_join _ 0 32 32 left10SideCheckedAt0Size32 left10SideCheckedAt32Size32

private theorem left10SideCheckedAt0Size72 : audit (SideCache.validAt left10Sides left10Crossing left10Layout left10Cache) 0 72 = true :=
  @audit_join _ 0 64 8 left10SideCheckedAt0Size64 left10SideCheckedAt64

theorem left10SideChecked : ∀ i < left10Cache.portBook.size, (SideCache.validAt left10Sides left10Crossing left10Layout left10Cache) i = true :=
  fun i hi => audit_at left10SideCheckedAt0Size72 (Nat.zero_le i) hi

end Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskReplay

end

section

namespace Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskReplay

set_option maxRecDepth 65536
set_option maxHeartbeats 0

private theorem left11SideCheckedAt0 : audit (SideCache.validAt left11Sides left11Crossing left11Layout left11Cache) 0 16 = true := by decide +kernel

private theorem left11SideCheckedAt16 : audit (SideCache.validAt left11Sides left11Crossing left11Layout left11Cache) 16 16 = true := by decide +kernel

private theorem left11SideCheckedAt32 : audit (SideCache.validAt left11Sides left11Crossing left11Layout left11Cache) 32 16 = true := by decide +kernel

private theorem left11SideCheckedAt48 : audit (SideCache.validAt left11Sides left11Crossing left11Layout left11Cache) 48 16 = true := by decide +kernel

private theorem left11SideCheckedAt64 : audit (SideCache.validAt left11Sides left11Crossing left11Layout left11Cache) 64 16 = true := by decide +kernel

private theorem left11SideCheckedAt0Size32 : audit (SideCache.validAt left11Sides left11Crossing left11Layout left11Cache) 0 32 = true :=
  @audit_join _ 0 16 16 left11SideCheckedAt0 left11SideCheckedAt16

private theorem left11SideCheckedAt32Size32 : audit (SideCache.validAt left11Sides left11Crossing left11Layout left11Cache) 32 32 = true :=
  @audit_join _ 32 16 16 left11SideCheckedAt32 left11SideCheckedAt48

private theorem left11SideCheckedAt0Size64 : audit (SideCache.validAt left11Sides left11Crossing left11Layout left11Cache) 0 64 = true :=
  @audit_join _ 0 32 32 left11SideCheckedAt0Size32 left11SideCheckedAt32Size32

private theorem left11SideCheckedAt0Size80 : audit (SideCache.validAt left11Sides left11Crossing left11Layout left11Cache) 0 80 = true :=
  @audit_join _ 0 64 16 left11SideCheckedAt0Size64 left11SideCheckedAt64

theorem left11SideChecked : ∀ i < left11Cache.portBook.size, (SideCache.validAt left11Sides left11Crossing left11Layout left11Cache) i = true :=
  fun i hi => audit_at left11SideCheckedAt0Size80 (Nat.zero_le i) hi

end Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskReplay

end

section

namespace Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskReplay

set_option maxRecDepth 65536
set_option maxHeartbeats 0

private theorem left12SideCheckedAt0 : audit (SideCache.validAt left12Sides left12Crossing left12Layout left12Cache) 0 16 = true := by decide +kernel

private theorem left12SideCheckedAt16 : audit (SideCache.validAt left12Sides left12Crossing left12Layout left12Cache) 16 16 = true := by decide +kernel

private theorem left12SideCheckedAt32 : audit (SideCache.validAt left12Sides left12Crossing left12Layout left12Cache) 32 16 = true := by decide +kernel

private theorem left12SideCheckedAt48 : audit (SideCache.validAt left12Sides left12Crossing left12Layout left12Cache) 48 16 = true := by decide +kernel

private theorem left12SideCheckedAt64 : audit (SideCache.validAt left12Sides left12Crossing left12Layout left12Cache) 64 16 = true := by decide +kernel

private theorem left12SideCheckedAt80 : audit (SideCache.validAt left12Sides left12Crossing left12Layout left12Cache) 80 2 = true := by decide +kernel

private theorem left12SideCheckedAt0Size32 : audit (SideCache.validAt left12Sides left12Crossing left12Layout left12Cache) 0 32 = true :=
  @audit_join _ 0 16 16 left12SideCheckedAt0 left12SideCheckedAt16

private theorem left12SideCheckedAt32Size32 : audit (SideCache.validAt left12Sides left12Crossing left12Layout left12Cache) 32 32 = true :=
  @audit_join _ 32 16 16 left12SideCheckedAt32 left12SideCheckedAt48

private theorem left12SideCheckedAt64Size18 : audit (SideCache.validAt left12Sides left12Crossing left12Layout left12Cache) 64 18 = true :=
  @audit_join _ 64 16 2 left12SideCheckedAt64 left12SideCheckedAt80

private theorem left12SideCheckedAt0Size64 : audit (SideCache.validAt left12Sides left12Crossing left12Layout left12Cache) 0 64 = true :=
  @audit_join _ 0 32 32 left12SideCheckedAt0Size32 left12SideCheckedAt32Size32

private theorem left12SideCheckedAt0Size82 : audit (SideCache.validAt left12Sides left12Crossing left12Layout left12Cache) 0 82 = true :=
  @audit_join _ 0 64 18 left12SideCheckedAt0Size64 left12SideCheckedAt64Size18

theorem left12SideChecked : ∀ i < left12Cache.portBook.size, (SideCache.validAt left12Sides left12Crossing left12Layout left12Cache) i = true :=
  fun i hi => audit_at left12SideCheckedAt0Size82 (Nat.zero_le i) hi

end Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskReplay

end
