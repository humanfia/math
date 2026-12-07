-- Adapted from LOT o145, 15bdda61 at 15bdda615153, Submission/Obl/Piccirillo__shearedGridReducedLeeRank/ShapeStages/Sides/Left29To31.lean.
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskSideCache
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskHints.Left29
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.ShapeStages.Data.Left29
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskHints.Left30
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.ShapeStages.Data.Left30
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskHints.Left31
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.ShapeStages.Data.Left31

section

namespace Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskReplay

set_option maxRecDepth 65536
set_option maxHeartbeats 0

private theorem left29SideCheckedAt0 : audit (SideCache.validAt left29Sides left29Crossing left29Layout left29Cache) 0 16 = true := by decide +kernel

private theorem left29SideCheckedAt16 : audit (SideCache.validAt left29Sides left29Crossing left29Layout left29Cache) 16 16 = true := by decide +kernel

private theorem left29SideCheckedAt32 : audit (SideCache.validAt left29Sides left29Crossing left29Layout left29Cache) 32 16 = true := by decide +kernel

private theorem left29SideCheckedAt48 : audit (SideCache.validAt left29Sides left29Crossing left29Layout left29Cache) 48 16 = true := by decide +kernel

private theorem left29SideCheckedAt64 : audit (SideCache.validAt left29Sides left29Crossing left29Layout left29Cache) 64 16 = true := by decide +kernel

private theorem left29SideCheckedAt80 : audit (SideCache.validAt left29Sides left29Crossing left29Layout left29Cache) 80 16 = true := by decide +kernel

private theorem left29SideCheckedAt96 : audit (SideCache.validAt left29Sides left29Crossing left29Layout left29Cache) 96 16 = true := by decide +kernel

private theorem left29SideCheckedAt112 : audit (SideCache.validAt left29Sides left29Crossing left29Layout left29Cache) 112 16 = true := by decide +kernel

private theorem left29SideCheckedAt128 : audit (SideCache.validAt left29Sides left29Crossing left29Layout left29Cache) 128 16 = true := by decide +kernel

private theorem left29SideCheckedAt144 : audit (SideCache.validAt left29Sides left29Crossing left29Layout left29Cache) 144 16 = true := by decide +kernel

private theorem left29SideCheckedAt160 : audit (SideCache.validAt left29Sides left29Crossing left29Layout left29Cache) 160 16 = true := by decide +kernel

private theorem left29SideCheckedAt176 : audit (SideCache.validAt left29Sides left29Crossing left29Layout left29Cache) 176 16 = true := by decide +kernel

private theorem left29SideCheckedAt192 : audit (SideCache.validAt left29Sides left29Crossing left29Layout left29Cache) 192 16 = true := by decide +kernel

private theorem left29SideCheckedAt208 : audit (SideCache.validAt left29Sides left29Crossing left29Layout left29Cache) 208 16 = true := by decide +kernel

private theorem left29SideCheckedAt224 : audit (SideCache.validAt left29Sides left29Crossing left29Layout left29Cache) 224 16 = true := by decide +kernel

private theorem left29SideCheckedAt240 : audit (SideCache.validAt left29Sides left29Crossing left29Layout left29Cache) 240 16 = true := by decide +kernel

private theorem left29SideCheckedAt256 : audit (SideCache.validAt left29Sides left29Crossing left29Layout left29Cache) 256 8 = true := by decide +kernel

private theorem left29SideCheckedAt0Size32 : audit (SideCache.validAt left29Sides left29Crossing left29Layout left29Cache) 0 32 = true :=
  @audit_join _ 0 16 16 left29SideCheckedAt0 left29SideCheckedAt16

private theorem left29SideCheckedAt32Size32 : audit (SideCache.validAt left29Sides left29Crossing left29Layout left29Cache) 32 32 = true :=
  @audit_join _ 32 16 16 left29SideCheckedAt32 left29SideCheckedAt48

private theorem left29SideCheckedAt64Size32 : audit (SideCache.validAt left29Sides left29Crossing left29Layout left29Cache) 64 32 = true :=
  @audit_join _ 64 16 16 left29SideCheckedAt64 left29SideCheckedAt80

private theorem left29SideCheckedAt96Size32 : audit (SideCache.validAt left29Sides left29Crossing left29Layout left29Cache) 96 32 = true :=
  @audit_join _ 96 16 16 left29SideCheckedAt96 left29SideCheckedAt112

private theorem left29SideCheckedAt128Size32 : audit (SideCache.validAt left29Sides left29Crossing left29Layout left29Cache) 128 32 = true :=
  @audit_join _ 128 16 16 left29SideCheckedAt128 left29SideCheckedAt144

private theorem left29SideCheckedAt160Size32 : audit (SideCache.validAt left29Sides left29Crossing left29Layout left29Cache) 160 32 = true :=
  @audit_join _ 160 16 16 left29SideCheckedAt160 left29SideCheckedAt176

private theorem left29SideCheckedAt192Size32 : audit (SideCache.validAt left29Sides left29Crossing left29Layout left29Cache) 192 32 = true :=
  @audit_join _ 192 16 16 left29SideCheckedAt192 left29SideCheckedAt208

private theorem left29SideCheckedAt224Size32 : audit (SideCache.validAt left29Sides left29Crossing left29Layout left29Cache) 224 32 = true :=
  @audit_join _ 224 16 16 left29SideCheckedAt224 left29SideCheckedAt240

private theorem left29SideCheckedAt0Size64 : audit (SideCache.validAt left29Sides left29Crossing left29Layout left29Cache) 0 64 = true :=
  @audit_join _ 0 32 32 left29SideCheckedAt0Size32 left29SideCheckedAt32Size32

private theorem left29SideCheckedAt64Size64 : audit (SideCache.validAt left29Sides left29Crossing left29Layout left29Cache) 64 64 = true :=
  @audit_join _ 64 32 32 left29SideCheckedAt64Size32 left29SideCheckedAt96Size32

private theorem left29SideCheckedAt128Size64 : audit (SideCache.validAt left29Sides left29Crossing left29Layout left29Cache) 128 64 = true :=
  @audit_join _ 128 32 32 left29SideCheckedAt128Size32 left29SideCheckedAt160Size32

private theorem left29SideCheckedAt192Size64 : audit (SideCache.validAt left29Sides left29Crossing left29Layout left29Cache) 192 64 = true :=
  @audit_join _ 192 32 32 left29SideCheckedAt192Size32 left29SideCheckedAt224Size32

private theorem left29SideCheckedAt0Size128 : audit (SideCache.validAt left29Sides left29Crossing left29Layout left29Cache) 0 128 = true :=
  @audit_join _ 0 64 64 left29SideCheckedAt0Size64 left29SideCheckedAt64Size64

private theorem left29SideCheckedAt128Size128 : audit (SideCache.validAt left29Sides left29Crossing left29Layout left29Cache) 128 128 = true :=
  @audit_join _ 128 64 64 left29SideCheckedAt128Size64 left29SideCheckedAt192Size64

private theorem left29SideCheckedAt0Size256 : audit (SideCache.validAt left29Sides left29Crossing left29Layout left29Cache) 0 256 = true :=
  @audit_join _ 0 128 128 left29SideCheckedAt0Size128 left29SideCheckedAt128Size128

private theorem left29SideCheckedAt0Size264 : audit (SideCache.validAt left29Sides left29Crossing left29Layout left29Cache) 0 264 = true :=
  @audit_join _ 0 256 8 left29SideCheckedAt0Size256 left29SideCheckedAt256

theorem left29SideChecked : ∀ i < left29Cache.portBook.size, (SideCache.validAt left29Sides left29Crossing left29Layout left29Cache) i = true :=
  fun i hi => audit_at left29SideCheckedAt0Size264 (Nat.zero_le i) hi

end Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskReplay

end

section

namespace Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskReplay

set_option maxRecDepth 65536
set_option maxHeartbeats 0

private theorem left30SideCheckedAt0 : audit (SideCache.validAt left30Sides left30Crossing left30Layout left30Cache) 0 16 = true := by decide +kernel

private theorem left30SideCheckedAt16 : audit (SideCache.validAt left30Sides left30Crossing left30Layout left30Cache) 16 16 = true := by decide +kernel

private theorem left30SideCheckedAt32 : audit (SideCache.validAt left30Sides left30Crossing left30Layout left30Cache) 32 16 = true := by decide +kernel

private theorem left30SideCheckedAt48 : audit (SideCache.validAt left30Sides left30Crossing left30Layout left30Cache) 48 16 = true := by decide +kernel

private theorem left30SideCheckedAt64 : audit (SideCache.validAt left30Sides left30Crossing left30Layout left30Cache) 64 16 = true := by decide +kernel

private theorem left30SideCheckedAt80 : audit (SideCache.validAt left30Sides left30Crossing left30Layout left30Cache) 80 16 = true := by decide +kernel

private theorem left30SideCheckedAt96 : audit (SideCache.validAt left30Sides left30Crossing left30Layout left30Cache) 96 16 = true := by decide +kernel

private theorem left30SideCheckedAt112 : audit (SideCache.validAt left30Sides left30Crossing left30Layout left30Cache) 112 16 = true := by decide +kernel

private theorem left30SideCheckedAt128 : audit (SideCache.validAt left30Sides left30Crossing left30Layout left30Cache) 128 16 = true := by decide +kernel

private theorem left30SideCheckedAt144 : audit (SideCache.validAt left30Sides left30Crossing left30Layout left30Cache) 144 16 = true := by decide +kernel

private theorem left30SideCheckedAt160 : audit (SideCache.validAt left30Sides left30Crossing left30Layout left30Cache) 160 16 = true := by decide +kernel

private theorem left30SideCheckedAt176 : audit (SideCache.validAt left30Sides left30Crossing left30Layout left30Cache) 176 16 = true := by decide +kernel

private theorem left30SideCheckedAt192 : audit (SideCache.validAt left30Sides left30Crossing left30Layout left30Cache) 192 16 = true := by decide +kernel

private theorem left30SideCheckedAt208 : audit (SideCache.validAt left30Sides left30Crossing left30Layout left30Cache) 208 16 = true := by decide +kernel

private theorem left30SideCheckedAt224 : audit (SideCache.validAt left30Sides left30Crossing left30Layout left30Cache) 224 16 = true := by decide +kernel

private theorem left30SideCheckedAt240 : audit (SideCache.validAt left30Sides left30Crossing left30Layout left30Cache) 240 16 = true := by decide +kernel

private theorem left30SideCheckedAt256 : audit (SideCache.validAt left30Sides left30Crossing left30Layout left30Cache) 256 8 = true := by decide +kernel

private theorem left30SideCheckedAt0Size32 : audit (SideCache.validAt left30Sides left30Crossing left30Layout left30Cache) 0 32 = true :=
  @audit_join _ 0 16 16 left30SideCheckedAt0 left30SideCheckedAt16

private theorem left30SideCheckedAt32Size32 : audit (SideCache.validAt left30Sides left30Crossing left30Layout left30Cache) 32 32 = true :=
  @audit_join _ 32 16 16 left30SideCheckedAt32 left30SideCheckedAt48

private theorem left30SideCheckedAt64Size32 : audit (SideCache.validAt left30Sides left30Crossing left30Layout left30Cache) 64 32 = true :=
  @audit_join _ 64 16 16 left30SideCheckedAt64 left30SideCheckedAt80

private theorem left30SideCheckedAt96Size32 : audit (SideCache.validAt left30Sides left30Crossing left30Layout left30Cache) 96 32 = true :=
  @audit_join _ 96 16 16 left30SideCheckedAt96 left30SideCheckedAt112

private theorem left30SideCheckedAt128Size32 : audit (SideCache.validAt left30Sides left30Crossing left30Layout left30Cache) 128 32 = true :=
  @audit_join _ 128 16 16 left30SideCheckedAt128 left30SideCheckedAt144

private theorem left30SideCheckedAt160Size32 : audit (SideCache.validAt left30Sides left30Crossing left30Layout left30Cache) 160 32 = true :=
  @audit_join _ 160 16 16 left30SideCheckedAt160 left30SideCheckedAt176

private theorem left30SideCheckedAt192Size32 : audit (SideCache.validAt left30Sides left30Crossing left30Layout left30Cache) 192 32 = true :=
  @audit_join _ 192 16 16 left30SideCheckedAt192 left30SideCheckedAt208

private theorem left30SideCheckedAt224Size32 : audit (SideCache.validAt left30Sides left30Crossing left30Layout left30Cache) 224 32 = true :=
  @audit_join _ 224 16 16 left30SideCheckedAt224 left30SideCheckedAt240

private theorem left30SideCheckedAt0Size64 : audit (SideCache.validAt left30Sides left30Crossing left30Layout left30Cache) 0 64 = true :=
  @audit_join _ 0 32 32 left30SideCheckedAt0Size32 left30SideCheckedAt32Size32

private theorem left30SideCheckedAt64Size64 : audit (SideCache.validAt left30Sides left30Crossing left30Layout left30Cache) 64 64 = true :=
  @audit_join _ 64 32 32 left30SideCheckedAt64Size32 left30SideCheckedAt96Size32

private theorem left30SideCheckedAt128Size64 : audit (SideCache.validAt left30Sides left30Crossing left30Layout left30Cache) 128 64 = true :=
  @audit_join _ 128 32 32 left30SideCheckedAt128Size32 left30SideCheckedAt160Size32

private theorem left30SideCheckedAt192Size64 : audit (SideCache.validAt left30Sides left30Crossing left30Layout left30Cache) 192 64 = true :=
  @audit_join _ 192 32 32 left30SideCheckedAt192Size32 left30SideCheckedAt224Size32

private theorem left30SideCheckedAt0Size128 : audit (SideCache.validAt left30Sides left30Crossing left30Layout left30Cache) 0 128 = true :=
  @audit_join _ 0 64 64 left30SideCheckedAt0Size64 left30SideCheckedAt64Size64

private theorem left30SideCheckedAt128Size128 : audit (SideCache.validAt left30Sides left30Crossing left30Layout left30Cache) 128 128 = true :=
  @audit_join _ 128 64 64 left30SideCheckedAt128Size64 left30SideCheckedAt192Size64

private theorem left30SideCheckedAt0Size256 : audit (SideCache.validAt left30Sides left30Crossing left30Layout left30Cache) 0 256 = true :=
  @audit_join _ 0 128 128 left30SideCheckedAt0Size128 left30SideCheckedAt128Size128

private theorem left30SideCheckedAt0Size264 : audit (SideCache.validAt left30Sides left30Crossing left30Layout left30Cache) 0 264 = true :=
  @audit_join _ 0 256 8 left30SideCheckedAt0Size256 left30SideCheckedAt256

theorem left30SideChecked : ∀ i < left30Cache.portBook.size, (SideCache.validAt left30Sides left30Crossing left30Layout left30Cache) i = true :=
  fun i hi => audit_at left30SideCheckedAt0Size264 (Nat.zero_le i) hi

end Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskReplay

end

section

namespace Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskReplay

set_option maxRecDepth 65536
set_option maxHeartbeats 0

private theorem left31SideCheckedAt0 : audit (SideCache.validAt left31Sides left31Crossing left31Layout left31Cache) 0 16 = true := by decide +kernel

private theorem left31SideCheckedAt16 : audit (SideCache.validAt left31Sides left31Crossing left31Layout left31Cache) 16 16 = true := by decide +kernel

private theorem left31SideCheckedAt32 : audit (SideCache.validAt left31Sides left31Crossing left31Layout left31Cache) 32 16 = true := by decide +kernel

private theorem left31SideCheckedAt48 : audit (SideCache.validAt left31Sides left31Crossing left31Layout left31Cache) 48 16 = true := by decide +kernel

private theorem left31SideCheckedAt64 : audit (SideCache.validAt left31Sides left31Crossing left31Layout left31Cache) 64 16 = true := by decide +kernel

private theorem left31SideCheckedAt80 : audit (SideCache.validAt left31Sides left31Crossing left31Layout left31Cache) 80 16 = true := by decide +kernel

private theorem left31SideCheckedAt96 : audit (SideCache.validAt left31Sides left31Crossing left31Layout left31Cache) 96 16 = true := by decide +kernel

private theorem left31SideCheckedAt112 : audit (SideCache.validAt left31Sides left31Crossing left31Layout left31Cache) 112 16 = true := by decide +kernel

private theorem left31SideCheckedAt128 : audit (SideCache.validAt left31Sides left31Crossing left31Layout left31Cache) 128 16 = true := by decide +kernel

private theorem left31SideCheckedAt144 : audit (SideCache.validAt left31Sides left31Crossing left31Layout left31Cache) 144 16 = true := by decide +kernel

private theorem left31SideCheckedAt160 : audit (SideCache.validAt left31Sides left31Crossing left31Layout left31Cache) 160 16 = true := by decide +kernel

private theorem left31SideCheckedAt176 : audit (SideCache.validAt left31Sides left31Crossing left31Layout left31Cache) 176 16 = true := by decide +kernel

private theorem left31SideCheckedAt192 : audit (SideCache.validAt left31Sides left31Crossing left31Layout left31Cache) 192 16 = true := by decide +kernel

private theorem left31SideCheckedAt208 : audit (SideCache.validAt left31Sides left31Crossing left31Layout left31Cache) 208 16 = true := by decide +kernel

private theorem left31SideCheckedAt224 : audit (SideCache.validAt left31Sides left31Crossing left31Layout left31Cache) 224 16 = true := by decide +kernel

private theorem left31SideCheckedAt240 : audit (SideCache.validAt left31Sides left31Crossing left31Layout left31Cache) 240 16 = true := by decide +kernel

private theorem left31SideCheckedAt256 : audit (SideCache.validAt left31Sides left31Crossing left31Layout left31Cache) 256 8 = true := by decide +kernel

private theorem left31SideCheckedAt0Size32 : audit (SideCache.validAt left31Sides left31Crossing left31Layout left31Cache) 0 32 = true :=
  @audit_join _ 0 16 16 left31SideCheckedAt0 left31SideCheckedAt16

private theorem left31SideCheckedAt32Size32 : audit (SideCache.validAt left31Sides left31Crossing left31Layout left31Cache) 32 32 = true :=
  @audit_join _ 32 16 16 left31SideCheckedAt32 left31SideCheckedAt48

private theorem left31SideCheckedAt64Size32 : audit (SideCache.validAt left31Sides left31Crossing left31Layout left31Cache) 64 32 = true :=
  @audit_join _ 64 16 16 left31SideCheckedAt64 left31SideCheckedAt80

private theorem left31SideCheckedAt96Size32 : audit (SideCache.validAt left31Sides left31Crossing left31Layout left31Cache) 96 32 = true :=
  @audit_join _ 96 16 16 left31SideCheckedAt96 left31SideCheckedAt112

private theorem left31SideCheckedAt128Size32 : audit (SideCache.validAt left31Sides left31Crossing left31Layout left31Cache) 128 32 = true :=
  @audit_join _ 128 16 16 left31SideCheckedAt128 left31SideCheckedAt144

private theorem left31SideCheckedAt160Size32 : audit (SideCache.validAt left31Sides left31Crossing left31Layout left31Cache) 160 32 = true :=
  @audit_join _ 160 16 16 left31SideCheckedAt160 left31SideCheckedAt176

private theorem left31SideCheckedAt192Size32 : audit (SideCache.validAt left31Sides left31Crossing left31Layout left31Cache) 192 32 = true :=
  @audit_join _ 192 16 16 left31SideCheckedAt192 left31SideCheckedAt208

private theorem left31SideCheckedAt224Size32 : audit (SideCache.validAt left31Sides left31Crossing left31Layout left31Cache) 224 32 = true :=
  @audit_join _ 224 16 16 left31SideCheckedAt224 left31SideCheckedAt240

private theorem left31SideCheckedAt0Size64 : audit (SideCache.validAt left31Sides left31Crossing left31Layout left31Cache) 0 64 = true :=
  @audit_join _ 0 32 32 left31SideCheckedAt0Size32 left31SideCheckedAt32Size32

private theorem left31SideCheckedAt64Size64 : audit (SideCache.validAt left31Sides left31Crossing left31Layout left31Cache) 64 64 = true :=
  @audit_join _ 64 32 32 left31SideCheckedAt64Size32 left31SideCheckedAt96Size32

private theorem left31SideCheckedAt128Size64 : audit (SideCache.validAt left31Sides left31Crossing left31Layout left31Cache) 128 64 = true :=
  @audit_join _ 128 32 32 left31SideCheckedAt128Size32 left31SideCheckedAt160Size32

private theorem left31SideCheckedAt192Size64 : audit (SideCache.validAt left31Sides left31Crossing left31Layout left31Cache) 192 64 = true :=
  @audit_join _ 192 32 32 left31SideCheckedAt192Size32 left31SideCheckedAt224Size32

private theorem left31SideCheckedAt0Size128 : audit (SideCache.validAt left31Sides left31Crossing left31Layout left31Cache) 0 128 = true :=
  @audit_join _ 0 64 64 left31SideCheckedAt0Size64 left31SideCheckedAt64Size64

private theorem left31SideCheckedAt128Size128 : audit (SideCache.validAt left31Sides left31Crossing left31Layout left31Cache) 128 128 = true :=
  @audit_join _ 128 64 64 left31SideCheckedAt128Size64 left31SideCheckedAt192Size64

private theorem left31SideCheckedAt0Size256 : audit (SideCache.validAt left31Sides left31Crossing left31Layout left31Cache) 0 256 = true :=
  @audit_join _ 0 128 128 left31SideCheckedAt0Size128 left31SideCheckedAt128Size128

private theorem left31SideCheckedAt0Size264 : audit (SideCache.validAt left31Sides left31Crossing left31Layout left31Cache) 0 264 = true :=
  @audit_join _ 0 256 8 left31SideCheckedAt0Size256 left31SideCheckedAt256

theorem left31SideChecked : ∀ i < left31Cache.portBook.size, (SideCache.validAt left31Sides left31Crossing left31Layout left31Cache) i = true :=
  fun i hi => audit_at left31SideCheckedAt0Size264 (Nat.zero_le i) hi

end Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskReplay

end
