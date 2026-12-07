-- Adapted from LOT o145, 15bdda61 at 15bdda615153, Submission/Obl/Piccirillo__shearedGridReducedLeeRank/ShapeStages/Sides/Left25To28.lean.
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskSideCache
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskHints.Left25
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.ShapeStages.Data.Left25
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskHints.Left26
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.ShapeStages.Data.Left26
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskHints.Left27
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.ShapeStages.Data.Left27
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskHints.Left28
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.ShapeStages.Data.Left28

section

namespace Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskReplay

set_option maxRecDepth 65536
set_option maxHeartbeats 0

private theorem left25SideCheckedAt0 : audit (SideCache.validAt left25Sides left25Crossing left25Layout left25Cache) 0 16 = true := by decide +kernel

private theorem left25SideCheckedAt16 : audit (SideCache.validAt left25Sides left25Crossing left25Layout left25Cache) 16 16 = true := by decide +kernel

private theorem left25SideCheckedAt32 : audit (SideCache.validAt left25Sides left25Crossing left25Layout left25Cache) 32 16 = true := by decide +kernel

private theorem left25SideCheckedAt48 : audit (SideCache.validAt left25Sides left25Crossing left25Layout left25Cache) 48 16 = true := by decide +kernel

private theorem left25SideCheckedAt64 : audit (SideCache.validAt left25Sides left25Crossing left25Layout left25Cache) 64 16 = true := by decide +kernel

private theorem left25SideCheckedAt80 : audit (SideCache.validAt left25Sides left25Crossing left25Layout left25Cache) 80 16 = true := by decide +kernel

private theorem left25SideCheckedAt96 : audit (SideCache.validAt left25Sides left25Crossing left25Layout left25Cache) 96 16 = true := by decide +kernel

private theorem left25SideCheckedAt112 : audit (SideCache.validAt left25Sides left25Crossing left25Layout left25Cache) 112 16 = true := by decide +kernel

private theorem left25SideCheckedAt128 : audit (SideCache.validAt left25Sides left25Crossing left25Layout left25Cache) 128 16 = true := by decide +kernel

private theorem left25SideCheckedAt144 : audit (SideCache.validAt left25Sides left25Crossing left25Layout left25Cache) 144 16 = true := by decide +kernel

private theorem left25SideCheckedAt160 : audit (SideCache.validAt left25Sides left25Crossing left25Layout left25Cache) 160 16 = true := by decide +kernel

private theorem left25SideCheckedAt176 : audit (SideCache.validAt left25Sides left25Crossing left25Layout left25Cache) 176 16 = true := by decide +kernel

private theorem left25SideCheckedAt192 : audit (SideCache.validAt left25Sides left25Crossing left25Layout left25Cache) 192 16 = true := by decide +kernel

private theorem left25SideCheckedAt208 : audit (SideCache.validAt left25Sides left25Crossing left25Layout left25Cache) 208 16 = true := by decide +kernel

private theorem left25SideCheckedAt224 : audit (SideCache.validAt left25Sides left25Crossing left25Layout left25Cache) 224 16 = true := by decide +kernel

private theorem left25SideCheckedAt240 : audit (SideCache.validAt left25Sides left25Crossing left25Layout left25Cache) 240 16 = true := by decide +kernel

private theorem left25SideCheckedAt256 : audit (SideCache.validAt left25Sides left25Crossing left25Layout left25Cache) 256 8 = true := by decide +kernel

private theorem left25SideCheckedAt0Size32 : audit (SideCache.validAt left25Sides left25Crossing left25Layout left25Cache) 0 32 = true :=
  @audit_join _ 0 16 16 left25SideCheckedAt0 left25SideCheckedAt16

private theorem left25SideCheckedAt32Size32 : audit (SideCache.validAt left25Sides left25Crossing left25Layout left25Cache) 32 32 = true :=
  @audit_join _ 32 16 16 left25SideCheckedAt32 left25SideCheckedAt48

private theorem left25SideCheckedAt64Size32 : audit (SideCache.validAt left25Sides left25Crossing left25Layout left25Cache) 64 32 = true :=
  @audit_join _ 64 16 16 left25SideCheckedAt64 left25SideCheckedAt80

private theorem left25SideCheckedAt96Size32 : audit (SideCache.validAt left25Sides left25Crossing left25Layout left25Cache) 96 32 = true :=
  @audit_join _ 96 16 16 left25SideCheckedAt96 left25SideCheckedAt112

private theorem left25SideCheckedAt128Size32 : audit (SideCache.validAt left25Sides left25Crossing left25Layout left25Cache) 128 32 = true :=
  @audit_join _ 128 16 16 left25SideCheckedAt128 left25SideCheckedAt144

private theorem left25SideCheckedAt160Size32 : audit (SideCache.validAt left25Sides left25Crossing left25Layout left25Cache) 160 32 = true :=
  @audit_join _ 160 16 16 left25SideCheckedAt160 left25SideCheckedAt176

private theorem left25SideCheckedAt192Size32 : audit (SideCache.validAt left25Sides left25Crossing left25Layout left25Cache) 192 32 = true :=
  @audit_join _ 192 16 16 left25SideCheckedAt192 left25SideCheckedAt208

private theorem left25SideCheckedAt224Size32 : audit (SideCache.validAt left25Sides left25Crossing left25Layout left25Cache) 224 32 = true :=
  @audit_join _ 224 16 16 left25SideCheckedAt224 left25SideCheckedAt240

private theorem left25SideCheckedAt0Size64 : audit (SideCache.validAt left25Sides left25Crossing left25Layout left25Cache) 0 64 = true :=
  @audit_join _ 0 32 32 left25SideCheckedAt0Size32 left25SideCheckedAt32Size32

private theorem left25SideCheckedAt64Size64 : audit (SideCache.validAt left25Sides left25Crossing left25Layout left25Cache) 64 64 = true :=
  @audit_join _ 64 32 32 left25SideCheckedAt64Size32 left25SideCheckedAt96Size32

private theorem left25SideCheckedAt128Size64 : audit (SideCache.validAt left25Sides left25Crossing left25Layout left25Cache) 128 64 = true :=
  @audit_join _ 128 32 32 left25SideCheckedAt128Size32 left25SideCheckedAt160Size32

private theorem left25SideCheckedAt192Size64 : audit (SideCache.validAt left25Sides left25Crossing left25Layout left25Cache) 192 64 = true :=
  @audit_join _ 192 32 32 left25SideCheckedAt192Size32 left25SideCheckedAt224Size32

private theorem left25SideCheckedAt0Size128 : audit (SideCache.validAt left25Sides left25Crossing left25Layout left25Cache) 0 128 = true :=
  @audit_join _ 0 64 64 left25SideCheckedAt0Size64 left25SideCheckedAt64Size64

private theorem left25SideCheckedAt128Size128 : audit (SideCache.validAt left25Sides left25Crossing left25Layout left25Cache) 128 128 = true :=
  @audit_join _ 128 64 64 left25SideCheckedAt128Size64 left25SideCheckedAt192Size64

private theorem left25SideCheckedAt0Size256 : audit (SideCache.validAt left25Sides left25Crossing left25Layout left25Cache) 0 256 = true :=
  @audit_join _ 0 128 128 left25SideCheckedAt0Size128 left25SideCheckedAt128Size128

private theorem left25SideCheckedAt0Size264 : audit (SideCache.validAt left25Sides left25Crossing left25Layout left25Cache) 0 264 = true :=
  @audit_join _ 0 256 8 left25SideCheckedAt0Size256 left25SideCheckedAt256

theorem left25SideChecked : ∀ i < left25Cache.portBook.size, (SideCache.validAt left25Sides left25Crossing left25Layout left25Cache) i = true :=
  fun i hi => audit_at left25SideCheckedAt0Size264 (Nat.zero_le i) hi

end Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskReplay

end

section

namespace Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskReplay

set_option maxRecDepth 65536
set_option maxHeartbeats 0

private theorem left26SideCheckedAt0 : audit (SideCache.validAt left26Sides left26Crossing left26Layout left26Cache) 0 16 = true := by decide +kernel

private theorem left26SideCheckedAt16 : audit (SideCache.validAt left26Sides left26Crossing left26Layout left26Cache) 16 16 = true := by decide +kernel

private theorem left26SideCheckedAt32 : audit (SideCache.validAt left26Sides left26Crossing left26Layout left26Cache) 32 16 = true := by decide +kernel

private theorem left26SideCheckedAt48 : audit (SideCache.validAt left26Sides left26Crossing left26Layout left26Cache) 48 16 = true := by decide +kernel

private theorem left26SideCheckedAt64 : audit (SideCache.validAt left26Sides left26Crossing left26Layout left26Cache) 64 16 = true := by decide +kernel

private theorem left26SideCheckedAt80 : audit (SideCache.validAt left26Sides left26Crossing left26Layout left26Cache) 80 16 = true := by decide +kernel

private theorem left26SideCheckedAt96 : audit (SideCache.validAt left26Sides left26Crossing left26Layout left26Cache) 96 16 = true := by decide +kernel

private theorem left26SideCheckedAt112 : audit (SideCache.validAt left26Sides left26Crossing left26Layout left26Cache) 112 16 = true := by decide +kernel

private theorem left26SideCheckedAt128 : audit (SideCache.validAt left26Sides left26Crossing left26Layout left26Cache) 128 16 = true := by decide +kernel

private theorem left26SideCheckedAt144 : audit (SideCache.validAt left26Sides left26Crossing left26Layout left26Cache) 144 16 = true := by decide +kernel

private theorem left26SideCheckedAt160 : audit (SideCache.validAt left26Sides left26Crossing left26Layout left26Cache) 160 16 = true := by decide +kernel

private theorem left26SideCheckedAt176 : audit (SideCache.validAt left26Sides left26Crossing left26Layout left26Cache) 176 16 = true := by decide +kernel

private theorem left26SideCheckedAt192 : audit (SideCache.validAt left26Sides left26Crossing left26Layout left26Cache) 192 16 = true := by decide +kernel

private theorem left26SideCheckedAt208 : audit (SideCache.validAt left26Sides left26Crossing left26Layout left26Cache) 208 16 = true := by decide +kernel

private theorem left26SideCheckedAt224 : audit (SideCache.validAt left26Sides left26Crossing left26Layout left26Cache) 224 16 = true := by decide +kernel

private theorem left26SideCheckedAt240 : audit (SideCache.validAt left26Sides left26Crossing left26Layout left26Cache) 240 16 = true := by decide +kernel

private theorem left26SideCheckedAt256 : audit (SideCache.validAt left26Sides left26Crossing left26Layout left26Cache) 256 8 = true := by decide +kernel

private theorem left26SideCheckedAt0Size32 : audit (SideCache.validAt left26Sides left26Crossing left26Layout left26Cache) 0 32 = true :=
  @audit_join _ 0 16 16 left26SideCheckedAt0 left26SideCheckedAt16

private theorem left26SideCheckedAt32Size32 : audit (SideCache.validAt left26Sides left26Crossing left26Layout left26Cache) 32 32 = true :=
  @audit_join _ 32 16 16 left26SideCheckedAt32 left26SideCheckedAt48

private theorem left26SideCheckedAt64Size32 : audit (SideCache.validAt left26Sides left26Crossing left26Layout left26Cache) 64 32 = true :=
  @audit_join _ 64 16 16 left26SideCheckedAt64 left26SideCheckedAt80

private theorem left26SideCheckedAt96Size32 : audit (SideCache.validAt left26Sides left26Crossing left26Layout left26Cache) 96 32 = true :=
  @audit_join _ 96 16 16 left26SideCheckedAt96 left26SideCheckedAt112

private theorem left26SideCheckedAt128Size32 : audit (SideCache.validAt left26Sides left26Crossing left26Layout left26Cache) 128 32 = true :=
  @audit_join _ 128 16 16 left26SideCheckedAt128 left26SideCheckedAt144

private theorem left26SideCheckedAt160Size32 : audit (SideCache.validAt left26Sides left26Crossing left26Layout left26Cache) 160 32 = true :=
  @audit_join _ 160 16 16 left26SideCheckedAt160 left26SideCheckedAt176

private theorem left26SideCheckedAt192Size32 : audit (SideCache.validAt left26Sides left26Crossing left26Layout left26Cache) 192 32 = true :=
  @audit_join _ 192 16 16 left26SideCheckedAt192 left26SideCheckedAt208

private theorem left26SideCheckedAt224Size32 : audit (SideCache.validAt left26Sides left26Crossing left26Layout left26Cache) 224 32 = true :=
  @audit_join _ 224 16 16 left26SideCheckedAt224 left26SideCheckedAt240

private theorem left26SideCheckedAt0Size64 : audit (SideCache.validAt left26Sides left26Crossing left26Layout left26Cache) 0 64 = true :=
  @audit_join _ 0 32 32 left26SideCheckedAt0Size32 left26SideCheckedAt32Size32

private theorem left26SideCheckedAt64Size64 : audit (SideCache.validAt left26Sides left26Crossing left26Layout left26Cache) 64 64 = true :=
  @audit_join _ 64 32 32 left26SideCheckedAt64Size32 left26SideCheckedAt96Size32

private theorem left26SideCheckedAt128Size64 : audit (SideCache.validAt left26Sides left26Crossing left26Layout left26Cache) 128 64 = true :=
  @audit_join _ 128 32 32 left26SideCheckedAt128Size32 left26SideCheckedAt160Size32

private theorem left26SideCheckedAt192Size64 : audit (SideCache.validAt left26Sides left26Crossing left26Layout left26Cache) 192 64 = true :=
  @audit_join _ 192 32 32 left26SideCheckedAt192Size32 left26SideCheckedAt224Size32

private theorem left26SideCheckedAt0Size128 : audit (SideCache.validAt left26Sides left26Crossing left26Layout left26Cache) 0 128 = true :=
  @audit_join _ 0 64 64 left26SideCheckedAt0Size64 left26SideCheckedAt64Size64

private theorem left26SideCheckedAt128Size128 : audit (SideCache.validAt left26Sides left26Crossing left26Layout left26Cache) 128 128 = true :=
  @audit_join _ 128 64 64 left26SideCheckedAt128Size64 left26SideCheckedAt192Size64

private theorem left26SideCheckedAt0Size256 : audit (SideCache.validAt left26Sides left26Crossing left26Layout left26Cache) 0 256 = true :=
  @audit_join _ 0 128 128 left26SideCheckedAt0Size128 left26SideCheckedAt128Size128

private theorem left26SideCheckedAt0Size264 : audit (SideCache.validAt left26Sides left26Crossing left26Layout left26Cache) 0 264 = true :=
  @audit_join _ 0 256 8 left26SideCheckedAt0Size256 left26SideCheckedAt256

theorem left26SideChecked : ∀ i < left26Cache.portBook.size, (SideCache.validAt left26Sides left26Crossing left26Layout left26Cache) i = true :=
  fun i hi => audit_at left26SideCheckedAt0Size264 (Nat.zero_le i) hi

end Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskReplay

end

section

namespace Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskReplay

set_option maxRecDepth 65536
set_option maxHeartbeats 0

private theorem left27SideCheckedAt0 : audit (SideCache.validAt left27Sides left27Crossing left27Layout left27Cache) 0 16 = true := by decide +kernel

private theorem left27SideCheckedAt16 : audit (SideCache.validAt left27Sides left27Crossing left27Layout left27Cache) 16 16 = true := by decide +kernel

private theorem left27SideCheckedAt32 : audit (SideCache.validAt left27Sides left27Crossing left27Layout left27Cache) 32 16 = true := by decide +kernel

private theorem left27SideCheckedAt48 : audit (SideCache.validAt left27Sides left27Crossing left27Layout left27Cache) 48 16 = true := by decide +kernel

private theorem left27SideCheckedAt64 : audit (SideCache.validAt left27Sides left27Crossing left27Layout left27Cache) 64 16 = true := by decide +kernel

private theorem left27SideCheckedAt80 : audit (SideCache.validAt left27Sides left27Crossing left27Layout left27Cache) 80 16 = true := by decide +kernel

private theorem left27SideCheckedAt96 : audit (SideCache.validAt left27Sides left27Crossing left27Layout left27Cache) 96 16 = true := by decide +kernel

private theorem left27SideCheckedAt112 : audit (SideCache.validAt left27Sides left27Crossing left27Layout left27Cache) 112 16 = true := by decide +kernel

private theorem left27SideCheckedAt128 : audit (SideCache.validAt left27Sides left27Crossing left27Layout left27Cache) 128 16 = true := by decide +kernel

private theorem left27SideCheckedAt144 : audit (SideCache.validAt left27Sides left27Crossing left27Layout left27Cache) 144 16 = true := by decide +kernel

private theorem left27SideCheckedAt160 : audit (SideCache.validAt left27Sides left27Crossing left27Layout left27Cache) 160 16 = true := by decide +kernel

private theorem left27SideCheckedAt176 : audit (SideCache.validAt left27Sides left27Crossing left27Layout left27Cache) 176 16 = true := by decide +kernel

private theorem left27SideCheckedAt192 : audit (SideCache.validAt left27Sides left27Crossing left27Layout left27Cache) 192 16 = true := by decide +kernel

private theorem left27SideCheckedAt208 : audit (SideCache.validAt left27Sides left27Crossing left27Layout left27Cache) 208 16 = true := by decide +kernel

private theorem left27SideCheckedAt224 : audit (SideCache.validAt left27Sides left27Crossing left27Layout left27Cache) 224 16 = true := by decide +kernel

private theorem left27SideCheckedAt240 : audit (SideCache.validAt left27Sides left27Crossing left27Layout left27Cache) 240 16 = true := by decide +kernel

private theorem left27SideCheckedAt256 : audit (SideCache.validAt left27Sides left27Crossing left27Layout left27Cache) 256 8 = true := by decide +kernel

private theorem left27SideCheckedAt0Size32 : audit (SideCache.validAt left27Sides left27Crossing left27Layout left27Cache) 0 32 = true :=
  @audit_join _ 0 16 16 left27SideCheckedAt0 left27SideCheckedAt16

private theorem left27SideCheckedAt32Size32 : audit (SideCache.validAt left27Sides left27Crossing left27Layout left27Cache) 32 32 = true :=
  @audit_join _ 32 16 16 left27SideCheckedAt32 left27SideCheckedAt48

private theorem left27SideCheckedAt64Size32 : audit (SideCache.validAt left27Sides left27Crossing left27Layout left27Cache) 64 32 = true :=
  @audit_join _ 64 16 16 left27SideCheckedAt64 left27SideCheckedAt80

private theorem left27SideCheckedAt96Size32 : audit (SideCache.validAt left27Sides left27Crossing left27Layout left27Cache) 96 32 = true :=
  @audit_join _ 96 16 16 left27SideCheckedAt96 left27SideCheckedAt112

private theorem left27SideCheckedAt128Size32 : audit (SideCache.validAt left27Sides left27Crossing left27Layout left27Cache) 128 32 = true :=
  @audit_join _ 128 16 16 left27SideCheckedAt128 left27SideCheckedAt144

private theorem left27SideCheckedAt160Size32 : audit (SideCache.validAt left27Sides left27Crossing left27Layout left27Cache) 160 32 = true :=
  @audit_join _ 160 16 16 left27SideCheckedAt160 left27SideCheckedAt176

private theorem left27SideCheckedAt192Size32 : audit (SideCache.validAt left27Sides left27Crossing left27Layout left27Cache) 192 32 = true :=
  @audit_join _ 192 16 16 left27SideCheckedAt192 left27SideCheckedAt208

private theorem left27SideCheckedAt224Size32 : audit (SideCache.validAt left27Sides left27Crossing left27Layout left27Cache) 224 32 = true :=
  @audit_join _ 224 16 16 left27SideCheckedAt224 left27SideCheckedAt240

private theorem left27SideCheckedAt0Size64 : audit (SideCache.validAt left27Sides left27Crossing left27Layout left27Cache) 0 64 = true :=
  @audit_join _ 0 32 32 left27SideCheckedAt0Size32 left27SideCheckedAt32Size32

private theorem left27SideCheckedAt64Size64 : audit (SideCache.validAt left27Sides left27Crossing left27Layout left27Cache) 64 64 = true :=
  @audit_join _ 64 32 32 left27SideCheckedAt64Size32 left27SideCheckedAt96Size32

private theorem left27SideCheckedAt128Size64 : audit (SideCache.validAt left27Sides left27Crossing left27Layout left27Cache) 128 64 = true :=
  @audit_join _ 128 32 32 left27SideCheckedAt128Size32 left27SideCheckedAt160Size32

private theorem left27SideCheckedAt192Size64 : audit (SideCache.validAt left27Sides left27Crossing left27Layout left27Cache) 192 64 = true :=
  @audit_join _ 192 32 32 left27SideCheckedAt192Size32 left27SideCheckedAt224Size32

private theorem left27SideCheckedAt0Size128 : audit (SideCache.validAt left27Sides left27Crossing left27Layout left27Cache) 0 128 = true :=
  @audit_join _ 0 64 64 left27SideCheckedAt0Size64 left27SideCheckedAt64Size64

private theorem left27SideCheckedAt128Size128 : audit (SideCache.validAt left27Sides left27Crossing left27Layout left27Cache) 128 128 = true :=
  @audit_join _ 128 64 64 left27SideCheckedAt128Size64 left27SideCheckedAt192Size64

private theorem left27SideCheckedAt0Size256 : audit (SideCache.validAt left27Sides left27Crossing left27Layout left27Cache) 0 256 = true :=
  @audit_join _ 0 128 128 left27SideCheckedAt0Size128 left27SideCheckedAt128Size128

private theorem left27SideCheckedAt0Size264 : audit (SideCache.validAt left27Sides left27Crossing left27Layout left27Cache) 0 264 = true :=
  @audit_join _ 0 256 8 left27SideCheckedAt0Size256 left27SideCheckedAt256

theorem left27SideChecked : ∀ i < left27Cache.portBook.size, (SideCache.validAt left27Sides left27Crossing left27Layout left27Cache) i = true :=
  fun i hi => audit_at left27SideCheckedAt0Size264 (Nat.zero_le i) hi

end Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskReplay

end

section

namespace Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskReplay

set_option maxRecDepth 65536
set_option maxHeartbeats 0

private theorem left28SideCheckedAt0 : audit (SideCache.validAt left28Sides left28Crossing left28Layout left28Cache) 0 16 = true := by decide +kernel

private theorem left28SideCheckedAt16 : audit (SideCache.validAt left28Sides left28Crossing left28Layout left28Cache) 16 16 = true := by decide +kernel

private theorem left28SideCheckedAt32 : audit (SideCache.validAt left28Sides left28Crossing left28Layout left28Cache) 32 16 = true := by decide +kernel

private theorem left28SideCheckedAt48 : audit (SideCache.validAt left28Sides left28Crossing left28Layout left28Cache) 48 16 = true := by decide +kernel

private theorem left28SideCheckedAt64 : audit (SideCache.validAt left28Sides left28Crossing left28Layout left28Cache) 64 16 = true := by decide +kernel

private theorem left28SideCheckedAt80 : audit (SideCache.validAt left28Sides left28Crossing left28Layout left28Cache) 80 16 = true := by decide +kernel

private theorem left28SideCheckedAt96 : audit (SideCache.validAt left28Sides left28Crossing left28Layout left28Cache) 96 16 = true := by decide +kernel

private theorem left28SideCheckedAt112 : audit (SideCache.validAt left28Sides left28Crossing left28Layout left28Cache) 112 16 = true := by decide +kernel

private theorem left28SideCheckedAt128 : audit (SideCache.validAt left28Sides left28Crossing left28Layout left28Cache) 128 16 = true := by decide +kernel

private theorem left28SideCheckedAt144 : audit (SideCache.validAt left28Sides left28Crossing left28Layout left28Cache) 144 16 = true := by decide +kernel

private theorem left28SideCheckedAt160 : audit (SideCache.validAt left28Sides left28Crossing left28Layout left28Cache) 160 16 = true := by decide +kernel

private theorem left28SideCheckedAt176 : audit (SideCache.validAt left28Sides left28Crossing left28Layout left28Cache) 176 16 = true := by decide +kernel

private theorem left28SideCheckedAt192 : audit (SideCache.validAt left28Sides left28Crossing left28Layout left28Cache) 192 16 = true := by decide +kernel

private theorem left28SideCheckedAt208 : audit (SideCache.validAt left28Sides left28Crossing left28Layout left28Cache) 208 16 = true := by decide +kernel

private theorem left28SideCheckedAt224 : audit (SideCache.validAt left28Sides left28Crossing left28Layout left28Cache) 224 16 = true := by decide +kernel

private theorem left28SideCheckedAt240 : audit (SideCache.validAt left28Sides left28Crossing left28Layout left28Cache) 240 16 = true := by decide +kernel

private theorem left28SideCheckedAt256 : audit (SideCache.validAt left28Sides left28Crossing left28Layout left28Cache) 256 8 = true := by decide +kernel

private theorem left28SideCheckedAt0Size32 : audit (SideCache.validAt left28Sides left28Crossing left28Layout left28Cache) 0 32 = true :=
  @audit_join _ 0 16 16 left28SideCheckedAt0 left28SideCheckedAt16

private theorem left28SideCheckedAt32Size32 : audit (SideCache.validAt left28Sides left28Crossing left28Layout left28Cache) 32 32 = true :=
  @audit_join _ 32 16 16 left28SideCheckedAt32 left28SideCheckedAt48

private theorem left28SideCheckedAt64Size32 : audit (SideCache.validAt left28Sides left28Crossing left28Layout left28Cache) 64 32 = true :=
  @audit_join _ 64 16 16 left28SideCheckedAt64 left28SideCheckedAt80

private theorem left28SideCheckedAt96Size32 : audit (SideCache.validAt left28Sides left28Crossing left28Layout left28Cache) 96 32 = true :=
  @audit_join _ 96 16 16 left28SideCheckedAt96 left28SideCheckedAt112

private theorem left28SideCheckedAt128Size32 : audit (SideCache.validAt left28Sides left28Crossing left28Layout left28Cache) 128 32 = true :=
  @audit_join _ 128 16 16 left28SideCheckedAt128 left28SideCheckedAt144

private theorem left28SideCheckedAt160Size32 : audit (SideCache.validAt left28Sides left28Crossing left28Layout left28Cache) 160 32 = true :=
  @audit_join _ 160 16 16 left28SideCheckedAt160 left28SideCheckedAt176

private theorem left28SideCheckedAt192Size32 : audit (SideCache.validAt left28Sides left28Crossing left28Layout left28Cache) 192 32 = true :=
  @audit_join _ 192 16 16 left28SideCheckedAt192 left28SideCheckedAt208

private theorem left28SideCheckedAt224Size32 : audit (SideCache.validAt left28Sides left28Crossing left28Layout left28Cache) 224 32 = true :=
  @audit_join _ 224 16 16 left28SideCheckedAt224 left28SideCheckedAt240

private theorem left28SideCheckedAt0Size64 : audit (SideCache.validAt left28Sides left28Crossing left28Layout left28Cache) 0 64 = true :=
  @audit_join _ 0 32 32 left28SideCheckedAt0Size32 left28SideCheckedAt32Size32

private theorem left28SideCheckedAt64Size64 : audit (SideCache.validAt left28Sides left28Crossing left28Layout left28Cache) 64 64 = true :=
  @audit_join _ 64 32 32 left28SideCheckedAt64Size32 left28SideCheckedAt96Size32

private theorem left28SideCheckedAt128Size64 : audit (SideCache.validAt left28Sides left28Crossing left28Layout left28Cache) 128 64 = true :=
  @audit_join _ 128 32 32 left28SideCheckedAt128Size32 left28SideCheckedAt160Size32

private theorem left28SideCheckedAt192Size64 : audit (SideCache.validAt left28Sides left28Crossing left28Layout left28Cache) 192 64 = true :=
  @audit_join _ 192 32 32 left28SideCheckedAt192Size32 left28SideCheckedAt224Size32

private theorem left28SideCheckedAt0Size128 : audit (SideCache.validAt left28Sides left28Crossing left28Layout left28Cache) 0 128 = true :=
  @audit_join _ 0 64 64 left28SideCheckedAt0Size64 left28SideCheckedAt64Size64

private theorem left28SideCheckedAt128Size128 : audit (SideCache.validAt left28Sides left28Crossing left28Layout left28Cache) 128 128 = true :=
  @audit_join _ 128 64 64 left28SideCheckedAt128Size64 left28SideCheckedAt192Size64

private theorem left28SideCheckedAt0Size256 : audit (SideCache.validAt left28Sides left28Crossing left28Layout left28Cache) 0 256 = true :=
  @audit_join _ 0 128 128 left28SideCheckedAt0Size128 left28SideCheckedAt128Size128

private theorem left28SideCheckedAt0Size264 : audit (SideCache.validAt left28Sides left28Crossing left28Layout left28Cache) 0 264 = true :=
  @audit_join _ 0 256 8 left28SideCheckedAt0Size256 left28SideCheckedAt256

theorem left28SideChecked : ∀ i < left28Cache.portBook.size, (SideCache.validAt left28Sides left28Crossing left28Layout left28Cache) i = true :=
  fun i hi => audit_at left28SideCheckedAt0Size264 (Nat.zero_le i) hi

end Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskReplay

end
