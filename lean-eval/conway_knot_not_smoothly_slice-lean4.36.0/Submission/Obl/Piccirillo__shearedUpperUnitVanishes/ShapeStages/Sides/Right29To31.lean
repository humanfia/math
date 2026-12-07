-- Adapted from LOT o145, 15bdda61 at 15bdda615153, Submission/Obl/Piccirillo__shearedGridReducedLeeRank/ShapeStages/Sides/Right29To31.lean.
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskSideCache
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskHints.Right29
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.ShapeStages.Data.Right29
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskHints.Right30
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.ShapeStages.Data.Right30
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskHints.Right31
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.ShapeStages.Data.Right31

section

namespace Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskReplay

set_option maxRecDepth 65536
set_option maxHeartbeats 0

private theorem right29SideCheckedAt0 : audit (SideCache.validAt right29Sides right29Crossing right29Layout right29Cache) 0 16 = true := by decide +kernel

private theorem right29SideCheckedAt16 : audit (SideCache.validAt right29Sides right29Crossing right29Layout right29Cache) 16 16 = true := by decide +kernel

private theorem right29SideCheckedAt32 : audit (SideCache.validAt right29Sides right29Crossing right29Layout right29Cache) 32 16 = true := by decide +kernel

private theorem right29SideCheckedAt48 : audit (SideCache.validAt right29Sides right29Crossing right29Layout right29Cache) 48 16 = true := by decide +kernel

private theorem right29SideCheckedAt64 : audit (SideCache.validAt right29Sides right29Crossing right29Layout right29Cache) 64 16 = true := by decide +kernel

private theorem right29SideCheckedAt80 : audit (SideCache.validAt right29Sides right29Crossing right29Layout right29Cache) 80 16 = true := by decide +kernel

private theorem right29SideCheckedAt96 : audit (SideCache.validAt right29Sides right29Crossing right29Layout right29Cache) 96 16 = true := by decide +kernel

private theorem right29SideCheckedAt112 : audit (SideCache.validAt right29Sides right29Crossing right29Layout right29Cache) 112 16 = true := by decide +kernel

private theorem right29SideCheckedAt128 : audit (SideCache.validAt right29Sides right29Crossing right29Layout right29Cache) 128 16 = true := by decide +kernel

private theorem right29SideCheckedAt144 : audit (SideCache.validAt right29Sides right29Crossing right29Layout right29Cache) 144 16 = true := by decide +kernel

private theorem right29SideCheckedAt160 : audit (SideCache.validAt right29Sides right29Crossing right29Layout right29Cache) 160 16 = true := by decide +kernel

private theorem right29SideCheckedAt176 : audit (SideCache.validAt right29Sides right29Crossing right29Layout right29Cache) 176 16 = true := by decide +kernel

private theorem right29SideCheckedAt192 : audit (SideCache.validAt right29Sides right29Crossing right29Layout right29Cache) 192 16 = true := by decide +kernel

private theorem right29SideCheckedAt208 : audit (SideCache.validAt right29Sides right29Crossing right29Layout right29Cache) 208 16 = true := by decide +kernel

private theorem right29SideCheckedAt224 : audit (SideCache.validAt right29Sides right29Crossing right29Layout right29Cache) 224 16 = true := by decide +kernel

private theorem right29SideCheckedAt240 : audit (SideCache.validAt right29Sides right29Crossing right29Layout right29Cache) 240 16 = true := by decide +kernel

private theorem right29SideCheckedAt256 : audit (SideCache.validAt right29Sides right29Crossing right29Layout right29Cache) 256 8 = true := by decide +kernel

private theorem right29SideCheckedAt0Size32 : audit (SideCache.validAt right29Sides right29Crossing right29Layout right29Cache) 0 32 = true :=
  @audit_join _ 0 16 16 right29SideCheckedAt0 right29SideCheckedAt16

private theorem right29SideCheckedAt32Size32 : audit (SideCache.validAt right29Sides right29Crossing right29Layout right29Cache) 32 32 = true :=
  @audit_join _ 32 16 16 right29SideCheckedAt32 right29SideCheckedAt48

private theorem right29SideCheckedAt64Size32 : audit (SideCache.validAt right29Sides right29Crossing right29Layout right29Cache) 64 32 = true :=
  @audit_join _ 64 16 16 right29SideCheckedAt64 right29SideCheckedAt80

private theorem right29SideCheckedAt96Size32 : audit (SideCache.validAt right29Sides right29Crossing right29Layout right29Cache) 96 32 = true :=
  @audit_join _ 96 16 16 right29SideCheckedAt96 right29SideCheckedAt112

private theorem right29SideCheckedAt128Size32 : audit (SideCache.validAt right29Sides right29Crossing right29Layout right29Cache) 128 32 = true :=
  @audit_join _ 128 16 16 right29SideCheckedAt128 right29SideCheckedAt144

private theorem right29SideCheckedAt160Size32 : audit (SideCache.validAt right29Sides right29Crossing right29Layout right29Cache) 160 32 = true :=
  @audit_join _ 160 16 16 right29SideCheckedAt160 right29SideCheckedAt176

private theorem right29SideCheckedAt192Size32 : audit (SideCache.validAt right29Sides right29Crossing right29Layout right29Cache) 192 32 = true :=
  @audit_join _ 192 16 16 right29SideCheckedAt192 right29SideCheckedAt208

private theorem right29SideCheckedAt224Size32 : audit (SideCache.validAt right29Sides right29Crossing right29Layout right29Cache) 224 32 = true :=
  @audit_join _ 224 16 16 right29SideCheckedAt224 right29SideCheckedAt240

private theorem right29SideCheckedAt0Size64 : audit (SideCache.validAt right29Sides right29Crossing right29Layout right29Cache) 0 64 = true :=
  @audit_join _ 0 32 32 right29SideCheckedAt0Size32 right29SideCheckedAt32Size32

private theorem right29SideCheckedAt64Size64 : audit (SideCache.validAt right29Sides right29Crossing right29Layout right29Cache) 64 64 = true :=
  @audit_join _ 64 32 32 right29SideCheckedAt64Size32 right29SideCheckedAt96Size32

private theorem right29SideCheckedAt128Size64 : audit (SideCache.validAt right29Sides right29Crossing right29Layout right29Cache) 128 64 = true :=
  @audit_join _ 128 32 32 right29SideCheckedAt128Size32 right29SideCheckedAt160Size32

private theorem right29SideCheckedAt192Size64 : audit (SideCache.validAt right29Sides right29Crossing right29Layout right29Cache) 192 64 = true :=
  @audit_join _ 192 32 32 right29SideCheckedAt192Size32 right29SideCheckedAt224Size32

private theorem right29SideCheckedAt0Size128 : audit (SideCache.validAt right29Sides right29Crossing right29Layout right29Cache) 0 128 = true :=
  @audit_join _ 0 64 64 right29SideCheckedAt0Size64 right29SideCheckedAt64Size64

private theorem right29SideCheckedAt128Size128 : audit (SideCache.validAt right29Sides right29Crossing right29Layout right29Cache) 128 128 = true :=
  @audit_join _ 128 64 64 right29SideCheckedAt128Size64 right29SideCheckedAt192Size64

private theorem right29SideCheckedAt0Size256 : audit (SideCache.validAt right29Sides right29Crossing right29Layout right29Cache) 0 256 = true :=
  @audit_join _ 0 128 128 right29SideCheckedAt0Size128 right29SideCheckedAt128Size128

private theorem right29SideCheckedAt0Size264 : audit (SideCache.validAt right29Sides right29Crossing right29Layout right29Cache) 0 264 = true :=
  @audit_join _ 0 256 8 right29SideCheckedAt0Size256 right29SideCheckedAt256

theorem right29SideChecked : ∀ i < right29Cache.portBook.size, (SideCache.validAt right29Sides right29Crossing right29Layout right29Cache) i = true :=
  fun i hi => audit_at right29SideCheckedAt0Size264 (Nat.zero_le i) hi

end Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskReplay

end

section

namespace Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskReplay

set_option maxRecDepth 65536
set_option maxHeartbeats 0

private theorem right30SideCheckedAt0 : audit (SideCache.validAt right30Sides right30Crossing right30Layout right30Cache) 0 16 = true := by decide +kernel

private theorem right30SideCheckedAt16 : audit (SideCache.validAt right30Sides right30Crossing right30Layout right30Cache) 16 16 = true := by decide +kernel

private theorem right30SideCheckedAt32 : audit (SideCache.validAt right30Sides right30Crossing right30Layout right30Cache) 32 16 = true := by decide +kernel

private theorem right30SideCheckedAt48 : audit (SideCache.validAt right30Sides right30Crossing right30Layout right30Cache) 48 16 = true := by decide +kernel

private theorem right30SideCheckedAt64 : audit (SideCache.validAt right30Sides right30Crossing right30Layout right30Cache) 64 16 = true := by decide +kernel

private theorem right30SideCheckedAt80 : audit (SideCache.validAt right30Sides right30Crossing right30Layout right30Cache) 80 16 = true := by decide +kernel

private theorem right30SideCheckedAt96 : audit (SideCache.validAt right30Sides right30Crossing right30Layout right30Cache) 96 16 = true := by decide +kernel

private theorem right30SideCheckedAt112 : audit (SideCache.validAt right30Sides right30Crossing right30Layout right30Cache) 112 16 = true := by decide +kernel

private theorem right30SideCheckedAt128 : audit (SideCache.validAt right30Sides right30Crossing right30Layout right30Cache) 128 16 = true := by decide +kernel

private theorem right30SideCheckedAt144 : audit (SideCache.validAt right30Sides right30Crossing right30Layout right30Cache) 144 16 = true := by decide +kernel

private theorem right30SideCheckedAt160 : audit (SideCache.validAt right30Sides right30Crossing right30Layout right30Cache) 160 16 = true := by decide +kernel

private theorem right30SideCheckedAt176 : audit (SideCache.validAt right30Sides right30Crossing right30Layout right30Cache) 176 16 = true := by decide +kernel

private theorem right30SideCheckedAt192 : audit (SideCache.validAt right30Sides right30Crossing right30Layout right30Cache) 192 16 = true := by decide +kernel

private theorem right30SideCheckedAt208 : audit (SideCache.validAt right30Sides right30Crossing right30Layout right30Cache) 208 16 = true := by decide +kernel

private theorem right30SideCheckedAt224 : audit (SideCache.validAt right30Sides right30Crossing right30Layout right30Cache) 224 16 = true := by decide +kernel

private theorem right30SideCheckedAt240 : audit (SideCache.validAt right30Sides right30Crossing right30Layout right30Cache) 240 16 = true := by decide +kernel

private theorem right30SideCheckedAt256 : audit (SideCache.validAt right30Sides right30Crossing right30Layout right30Cache) 256 8 = true := by decide +kernel

private theorem right30SideCheckedAt0Size32 : audit (SideCache.validAt right30Sides right30Crossing right30Layout right30Cache) 0 32 = true :=
  @audit_join _ 0 16 16 right30SideCheckedAt0 right30SideCheckedAt16

private theorem right30SideCheckedAt32Size32 : audit (SideCache.validAt right30Sides right30Crossing right30Layout right30Cache) 32 32 = true :=
  @audit_join _ 32 16 16 right30SideCheckedAt32 right30SideCheckedAt48

private theorem right30SideCheckedAt64Size32 : audit (SideCache.validAt right30Sides right30Crossing right30Layout right30Cache) 64 32 = true :=
  @audit_join _ 64 16 16 right30SideCheckedAt64 right30SideCheckedAt80

private theorem right30SideCheckedAt96Size32 : audit (SideCache.validAt right30Sides right30Crossing right30Layout right30Cache) 96 32 = true :=
  @audit_join _ 96 16 16 right30SideCheckedAt96 right30SideCheckedAt112

private theorem right30SideCheckedAt128Size32 : audit (SideCache.validAt right30Sides right30Crossing right30Layout right30Cache) 128 32 = true :=
  @audit_join _ 128 16 16 right30SideCheckedAt128 right30SideCheckedAt144

private theorem right30SideCheckedAt160Size32 : audit (SideCache.validAt right30Sides right30Crossing right30Layout right30Cache) 160 32 = true :=
  @audit_join _ 160 16 16 right30SideCheckedAt160 right30SideCheckedAt176

private theorem right30SideCheckedAt192Size32 : audit (SideCache.validAt right30Sides right30Crossing right30Layout right30Cache) 192 32 = true :=
  @audit_join _ 192 16 16 right30SideCheckedAt192 right30SideCheckedAt208

private theorem right30SideCheckedAt224Size32 : audit (SideCache.validAt right30Sides right30Crossing right30Layout right30Cache) 224 32 = true :=
  @audit_join _ 224 16 16 right30SideCheckedAt224 right30SideCheckedAt240

private theorem right30SideCheckedAt0Size64 : audit (SideCache.validAt right30Sides right30Crossing right30Layout right30Cache) 0 64 = true :=
  @audit_join _ 0 32 32 right30SideCheckedAt0Size32 right30SideCheckedAt32Size32

private theorem right30SideCheckedAt64Size64 : audit (SideCache.validAt right30Sides right30Crossing right30Layout right30Cache) 64 64 = true :=
  @audit_join _ 64 32 32 right30SideCheckedAt64Size32 right30SideCheckedAt96Size32

private theorem right30SideCheckedAt128Size64 : audit (SideCache.validAt right30Sides right30Crossing right30Layout right30Cache) 128 64 = true :=
  @audit_join _ 128 32 32 right30SideCheckedAt128Size32 right30SideCheckedAt160Size32

private theorem right30SideCheckedAt192Size64 : audit (SideCache.validAt right30Sides right30Crossing right30Layout right30Cache) 192 64 = true :=
  @audit_join _ 192 32 32 right30SideCheckedAt192Size32 right30SideCheckedAt224Size32

private theorem right30SideCheckedAt0Size128 : audit (SideCache.validAt right30Sides right30Crossing right30Layout right30Cache) 0 128 = true :=
  @audit_join _ 0 64 64 right30SideCheckedAt0Size64 right30SideCheckedAt64Size64

private theorem right30SideCheckedAt128Size128 : audit (SideCache.validAt right30Sides right30Crossing right30Layout right30Cache) 128 128 = true :=
  @audit_join _ 128 64 64 right30SideCheckedAt128Size64 right30SideCheckedAt192Size64

private theorem right30SideCheckedAt0Size256 : audit (SideCache.validAt right30Sides right30Crossing right30Layout right30Cache) 0 256 = true :=
  @audit_join _ 0 128 128 right30SideCheckedAt0Size128 right30SideCheckedAt128Size128

private theorem right30SideCheckedAt0Size264 : audit (SideCache.validAt right30Sides right30Crossing right30Layout right30Cache) 0 264 = true :=
  @audit_join _ 0 256 8 right30SideCheckedAt0Size256 right30SideCheckedAt256

theorem right30SideChecked : ∀ i < right30Cache.portBook.size, (SideCache.validAt right30Sides right30Crossing right30Layout right30Cache) i = true :=
  fun i hi => audit_at right30SideCheckedAt0Size264 (Nat.zero_le i) hi

end Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskReplay

end

section

namespace Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskReplay

set_option maxRecDepth 65536
set_option maxHeartbeats 0

private theorem right31SideCheckedAt0 : audit (SideCache.validAt right31Sides right31Crossing right31Layout right31Cache) 0 16 = true := by decide +kernel

private theorem right31SideCheckedAt16 : audit (SideCache.validAt right31Sides right31Crossing right31Layout right31Cache) 16 16 = true := by decide +kernel

private theorem right31SideCheckedAt32 : audit (SideCache.validAt right31Sides right31Crossing right31Layout right31Cache) 32 16 = true := by decide +kernel

private theorem right31SideCheckedAt48 : audit (SideCache.validAt right31Sides right31Crossing right31Layout right31Cache) 48 16 = true := by decide +kernel

private theorem right31SideCheckedAt64 : audit (SideCache.validAt right31Sides right31Crossing right31Layout right31Cache) 64 16 = true := by decide +kernel

private theorem right31SideCheckedAt80 : audit (SideCache.validAt right31Sides right31Crossing right31Layout right31Cache) 80 16 = true := by decide +kernel

private theorem right31SideCheckedAt96 : audit (SideCache.validAt right31Sides right31Crossing right31Layout right31Cache) 96 16 = true := by decide +kernel

private theorem right31SideCheckedAt112 : audit (SideCache.validAt right31Sides right31Crossing right31Layout right31Cache) 112 16 = true := by decide +kernel

private theorem right31SideCheckedAt128 : audit (SideCache.validAt right31Sides right31Crossing right31Layout right31Cache) 128 16 = true := by decide +kernel

private theorem right31SideCheckedAt144 : audit (SideCache.validAt right31Sides right31Crossing right31Layout right31Cache) 144 16 = true := by decide +kernel

private theorem right31SideCheckedAt160 : audit (SideCache.validAt right31Sides right31Crossing right31Layout right31Cache) 160 16 = true := by decide +kernel

private theorem right31SideCheckedAt176 : audit (SideCache.validAt right31Sides right31Crossing right31Layout right31Cache) 176 16 = true := by decide +kernel

private theorem right31SideCheckedAt192 : audit (SideCache.validAt right31Sides right31Crossing right31Layout right31Cache) 192 16 = true := by decide +kernel

private theorem right31SideCheckedAt208 : audit (SideCache.validAt right31Sides right31Crossing right31Layout right31Cache) 208 16 = true := by decide +kernel

private theorem right31SideCheckedAt224 : audit (SideCache.validAt right31Sides right31Crossing right31Layout right31Cache) 224 16 = true := by decide +kernel

private theorem right31SideCheckedAt240 : audit (SideCache.validAt right31Sides right31Crossing right31Layout right31Cache) 240 16 = true := by decide +kernel

private theorem right31SideCheckedAt256 : audit (SideCache.validAt right31Sides right31Crossing right31Layout right31Cache) 256 8 = true := by decide +kernel

private theorem right31SideCheckedAt0Size32 : audit (SideCache.validAt right31Sides right31Crossing right31Layout right31Cache) 0 32 = true :=
  @audit_join _ 0 16 16 right31SideCheckedAt0 right31SideCheckedAt16

private theorem right31SideCheckedAt32Size32 : audit (SideCache.validAt right31Sides right31Crossing right31Layout right31Cache) 32 32 = true :=
  @audit_join _ 32 16 16 right31SideCheckedAt32 right31SideCheckedAt48

private theorem right31SideCheckedAt64Size32 : audit (SideCache.validAt right31Sides right31Crossing right31Layout right31Cache) 64 32 = true :=
  @audit_join _ 64 16 16 right31SideCheckedAt64 right31SideCheckedAt80

private theorem right31SideCheckedAt96Size32 : audit (SideCache.validAt right31Sides right31Crossing right31Layout right31Cache) 96 32 = true :=
  @audit_join _ 96 16 16 right31SideCheckedAt96 right31SideCheckedAt112

private theorem right31SideCheckedAt128Size32 : audit (SideCache.validAt right31Sides right31Crossing right31Layout right31Cache) 128 32 = true :=
  @audit_join _ 128 16 16 right31SideCheckedAt128 right31SideCheckedAt144

private theorem right31SideCheckedAt160Size32 : audit (SideCache.validAt right31Sides right31Crossing right31Layout right31Cache) 160 32 = true :=
  @audit_join _ 160 16 16 right31SideCheckedAt160 right31SideCheckedAt176

private theorem right31SideCheckedAt192Size32 : audit (SideCache.validAt right31Sides right31Crossing right31Layout right31Cache) 192 32 = true :=
  @audit_join _ 192 16 16 right31SideCheckedAt192 right31SideCheckedAt208

private theorem right31SideCheckedAt224Size32 : audit (SideCache.validAt right31Sides right31Crossing right31Layout right31Cache) 224 32 = true :=
  @audit_join _ 224 16 16 right31SideCheckedAt224 right31SideCheckedAt240

private theorem right31SideCheckedAt0Size64 : audit (SideCache.validAt right31Sides right31Crossing right31Layout right31Cache) 0 64 = true :=
  @audit_join _ 0 32 32 right31SideCheckedAt0Size32 right31SideCheckedAt32Size32

private theorem right31SideCheckedAt64Size64 : audit (SideCache.validAt right31Sides right31Crossing right31Layout right31Cache) 64 64 = true :=
  @audit_join _ 64 32 32 right31SideCheckedAt64Size32 right31SideCheckedAt96Size32

private theorem right31SideCheckedAt128Size64 : audit (SideCache.validAt right31Sides right31Crossing right31Layout right31Cache) 128 64 = true :=
  @audit_join _ 128 32 32 right31SideCheckedAt128Size32 right31SideCheckedAt160Size32

private theorem right31SideCheckedAt192Size64 : audit (SideCache.validAt right31Sides right31Crossing right31Layout right31Cache) 192 64 = true :=
  @audit_join _ 192 32 32 right31SideCheckedAt192Size32 right31SideCheckedAt224Size32

private theorem right31SideCheckedAt0Size128 : audit (SideCache.validAt right31Sides right31Crossing right31Layout right31Cache) 0 128 = true :=
  @audit_join _ 0 64 64 right31SideCheckedAt0Size64 right31SideCheckedAt64Size64

private theorem right31SideCheckedAt128Size128 : audit (SideCache.validAt right31Sides right31Crossing right31Layout right31Cache) 128 128 = true :=
  @audit_join _ 128 64 64 right31SideCheckedAt128Size64 right31SideCheckedAt192Size64

private theorem right31SideCheckedAt0Size256 : audit (SideCache.validAt right31Sides right31Crossing right31Layout right31Cache) 0 256 = true :=
  @audit_join _ 0 128 128 right31SideCheckedAt0Size128 right31SideCheckedAt128Size128

private theorem right31SideCheckedAt0Size264 : audit (SideCache.validAt right31Sides right31Crossing right31Layout right31Cache) 0 264 = true :=
  @audit_join _ 0 256 8 right31SideCheckedAt0Size256 right31SideCheckedAt256

theorem right31SideChecked : ∀ i < right31Cache.portBook.size, (SideCache.validAt right31Sides right31Crossing right31Layout right31Cache) i = true :=
  fun i hi => audit_at right31SideCheckedAt0Size264 (Nat.zero_le i) hi

end Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskReplay

end
