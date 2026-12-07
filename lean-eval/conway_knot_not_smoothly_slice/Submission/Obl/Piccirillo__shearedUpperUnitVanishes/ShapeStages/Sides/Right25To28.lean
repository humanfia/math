-- Adapted from LOT o145, 15bdda61 at 15bdda615153, Submission/Obl/Piccirillo__shearedGridReducedLeeRank/ShapeStages/Sides/Right25To28.lean.
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskSideCache
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskHints.Right25
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.ShapeStages.Data.Right25
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskHints.Right26
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.ShapeStages.Data.Right26
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskHints.Right27
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.ShapeStages.Data.Right27
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskHints.Right28
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.ShapeStages.Data.Right28

section

namespace Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskReplay

set_option maxRecDepth 65536
set_option maxHeartbeats 0

private theorem right25SideCheckedAt0 : audit (SideCache.validAt right25Sides right25Crossing right25Layout right25Cache) 0 16 = true := by decide +kernel

private theorem right25SideCheckedAt16 : audit (SideCache.validAt right25Sides right25Crossing right25Layout right25Cache) 16 16 = true := by decide +kernel

private theorem right25SideCheckedAt32 : audit (SideCache.validAt right25Sides right25Crossing right25Layout right25Cache) 32 16 = true := by decide +kernel

private theorem right25SideCheckedAt48 : audit (SideCache.validAt right25Sides right25Crossing right25Layout right25Cache) 48 16 = true := by decide +kernel

private theorem right25SideCheckedAt64 : audit (SideCache.validAt right25Sides right25Crossing right25Layout right25Cache) 64 16 = true := by decide +kernel

private theorem right25SideCheckedAt80 : audit (SideCache.validAt right25Sides right25Crossing right25Layout right25Cache) 80 16 = true := by decide +kernel

private theorem right25SideCheckedAt96 : audit (SideCache.validAt right25Sides right25Crossing right25Layout right25Cache) 96 16 = true := by decide +kernel

private theorem right25SideCheckedAt112 : audit (SideCache.validAt right25Sides right25Crossing right25Layout right25Cache) 112 16 = true := by decide +kernel

private theorem right25SideCheckedAt128 : audit (SideCache.validAt right25Sides right25Crossing right25Layout right25Cache) 128 16 = true := by decide +kernel

private theorem right25SideCheckedAt144 : audit (SideCache.validAt right25Sides right25Crossing right25Layout right25Cache) 144 16 = true := by decide +kernel

private theorem right25SideCheckedAt160 : audit (SideCache.validAt right25Sides right25Crossing right25Layout right25Cache) 160 16 = true := by decide +kernel

private theorem right25SideCheckedAt176 : audit (SideCache.validAt right25Sides right25Crossing right25Layout right25Cache) 176 16 = true := by decide +kernel

private theorem right25SideCheckedAt192 : audit (SideCache.validAt right25Sides right25Crossing right25Layout right25Cache) 192 16 = true := by decide +kernel

private theorem right25SideCheckedAt208 : audit (SideCache.validAt right25Sides right25Crossing right25Layout right25Cache) 208 16 = true := by decide +kernel

private theorem right25SideCheckedAt224 : audit (SideCache.validAt right25Sides right25Crossing right25Layout right25Cache) 224 16 = true := by decide +kernel

private theorem right25SideCheckedAt240 : audit (SideCache.validAt right25Sides right25Crossing right25Layout right25Cache) 240 16 = true := by decide +kernel

private theorem right25SideCheckedAt256 : audit (SideCache.validAt right25Sides right25Crossing right25Layout right25Cache) 256 8 = true := by decide +kernel

private theorem right25SideCheckedAt0Size32 : audit (SideCache.validAt right25Sides right25Crossing right25Layout right25Cache) 0 32 = true :=
  @audit_join _ 0 16 16 right25SideCheckedAt0 right25SideCheckedAt16

private theorem right25SideCheckedAt32Size32 : audit (SideCache.validAt right25Sides right25Crossing right25Layout right25Cache) 32 32 = true :=
  @audit_join _ 32 16 16 right25SideCheckedAt32 right25SideCheckedAt48

private theorem right25SideCheckedAt64Size32 : audit (SideCache.validAt right25Sides right25Crossing right25Layout right25Cache) 64 32 = true :=
  @audit_join _ 64 16 16 right25SideCheckedAt64 right25SideCheckedAt80

private theorem right25SideCheckedAt96Size32 : audit (SideCache.validAt right25Sides right25Crossing right25Layout right25Cache) 96 32 = true :=
  @audit_join _ 96 16 16 right25SideCheckedAt96 right25SideCheckedAt112

private theorem right25SideCheckedAt128Size32 : audit (SideCache.validAt right25Sides right25Crossing right25Layout right25Cache) 128 32 = true :=
  @audit_join _ 128 16 16 right25SideCheckedAt128 right25SideCheckedAt144

private theorem right25SideCheckedAt160Size32 : audit (SideCache.validAt right25Sides right25Crossing right25Layout right25Cache) 160 32 = true :=
  @audit_join _ 160 16 16 right25SideCheckedAt160 right25SideCheckedAt176

private theorem right25SideCheckedAt192Size32 : audit (SideCache.validAt right25Sides right25Crossing right25Layout right25Cache) 192 32 = true :=
  @audit_join _ 192 16 16 right25SideCheckedAt192 right25SideCheckedAt208

private theorem right25SideCheckedAt224Size32 : audit (SideCache.validAt right25Sides right25Crossing right25Layout right25Cache) 224 32 = true :=
  @audit_join _ 224 16 16 right25SideCheckedAt224 right25SideCheckedAt240

private theorem right25SideCheckedAt0Size64 : audit (SideCache.validAt right25Sides right25Crossing right25Layout right25Cache) 0 64 = true :=
  @audit_join _ 0 32 32 right25SideCheckedAt0Size32 right25SideCheckedAt32Size32

private theorem right25SideCheckedAt64Size64 : audit (SideCache.validAt right25Sides right25Crossing right25Layout right25Cache) 64 64 = true :=
  @audit_join _ 64 32 32 right25SideCheckedAt64Size32 right25SideCheckedAt96Size32

private theorem right25SideCheckedAt128Size64 : audit (SideCache.validAt right25Sides right25Crossing right25Layout right25Cache) 128 64 = true :=
  @audit_join _ 128 32 32 right25SideCheckedAt128Size32 right25SideCheckedAt160Size32

private theorem right25SideCheckedAt192Size64 : audit (SideCache.validAt right25Sides right25Crossing right25Layout right25Cache) 192 64 = true :=
  @audit_join _ 192 32 32 right25SideCheckedAt192Size32 right25SideCheckedAt224Size32

private theorem right25SideCheckedAt0Size128 : audit (SideCache.validAt right25Sides right25Crossing right25Layout right25Cache) 0 128 = true :=
  @audit_join _ 0 64 64 right25SideCheckedAt0Size64 right25SideCheckedAt64Size64

private theorem right25SideCheckedAt128Size128 : audit (SideCache.validAt right25Sides right25Crossing right25Layout right25Cache) 128 128 = true :=
  @audit_join _ 128 64 64 right25SideCheckedAt128Size64 right25SideCheckedAt192Size64

private theorem right25SideCheckedAt0Size256 : audit (SideCache.validAt right25Sides right25Crossing right25Layout right25Cache) 0 256 = true :=
  @audit_join _ 0 128 128 right25SideCheckedAt0Size128 right25SideCheckedAt128Size128

private theorem right25SideCheckedAt0Size264 : audit (SideCache.validAt right25Sides right25Crossing right25Layout right25Cache) 0 264 = true :=
  @audit_join _ 0 256 8 right25SideCheckedAt0Size256 right25SideCheckedAt256

theorem right25SideChecked : ∀ i < right25Cache.portBook.size, (SideCache.validAt right25Sides right25Crossing right25Layout right25Cache) i = true :=
  fun i hi => audit_at right25SideCheckedAt0Size264 (Nat.zero_le i) hi

end Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskReplay

end

section

namespace Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskReplay

set_option maxRecDepth 65536
set_option maxHeartbeats 0

private theorem right26SideCheckedAt0 : audit (SideCache.validAt right26Sides right26Crossing right26Layout right26Cache) 0 16 = true := by decide +kernel

private theorem right26SideCheckedAt16 : audit (SideCache.validAt right26Sides right26Crossing right26Layout right26Cache) 16 16 = true := by decide +kernel

private theorem right26SideCheckedAt32 : audit (SideCache.validAt right26Sides right26Crossing right26Layout right26Cache) 32 16 = true := by decide +kernel

private theorem right26SideCheckedAt48 : audit (SideCache.validAt right26Sides right26Crossing right26Layout right26Cache) 48 16 = true := by decide +kernel

private theorem right26SideCheckedAt64 : audit (SideCache.validAt right26Sides right26Crossing right26Layout right26Cache) 64 16 = true := by decide +kernel

private theorem right26SideCheckedAt80 : audit (SideCache.validAt right26Sides right26Crossing right26Layout right26Cache) 80 16 = true := by decide +kernel

private theorem right26SideCheckedAt96 : audit (SideCache.validAt right26Sides right26Crossing right26Layout right26Cache) 96 16 = true := by decide +kernel

private theorem right26SideCheckedAt112 : audit (SideCache.validAt right26Sides right26Crossing right26Layout right26Cache) 112 16 = true := by decide +kernel

private theorem right26SideCheckedAt128 : audit (SideCache.validAt right26Sides right26Crossing right26Layout right26Cache) 128 16 = true := by decide +kernel

private theorem right26SideCheckedAt144 : audit (SideCache.validAt right26Sides right26Crossing right26Layout right26Cache) 144 16 = true := by decide +kernel

private theorem right26SideCheckedAt160 : audit (SideCache.validAt right26Sides right26Crossing right26Layout right26Cache) 160 16 = true := by decide +kernel

private theorem right26SideCheckedAt176 : audit (SideCache.validAt right26Sides right26Crossing right26Layout right26Cache) 176 16 = true := by decide +kernel

private theorem right26SideCheckedAt192 : audit (SideCache.validAt right26Sides right26Crossing right26Layout right26Cache) 192 16 = true := by decide +kernel

private theorem right26SideCheckedAt208 : audit (SideCache.validAt right26Sides right26Crossing right26Layout right26Cache) 208 16 = true := by decide +kernel

private theorem right26SideCheckedAt224 : audit (SideCache.validAt right26Sides right26Crossing right26Layout right26Cache) 224 16 = true := by decide +kernel

private theorem right26SideCheckedAt240 : audit (SideCache.validAt right26Sides right26Crossing right26Layout right26Cache) 240 16 = true := by decide +kernel

private theorem right26SideCheckedAt256 : audit (SideCache.validAt right26Sides right26Crossing right26Layout right26Cache) 256 8 = true := by decide +kernel

private theorem right26SideCheckedAt0Size32 : audit (SideCache.validAt right26Sides right26Crossing right26Layout right26Cache) 0 32 = true :=
  @audit_join _ 0 16 16 right26SideCheckedAt0 right26SideCheckedAt16

private theorem right26SideCheckedAt32Size32 : audit (SideCache.validAt right26Sides right26Crossing right26Layout right26Cache) 32 32 = true :=
  @audit_join _ 32 16 16 right26SideCheckedAt32 right26SideCheckedAt48

private theorem right26SideCheckedAt64Size32 : audit (SideCache.validAt right26Sides right26Crossing right26Layout right26Cache) 64 32 = true :=
  @audit_join _ 64 16 16 right26SideCheckedAt64 right26SideCheckedAt80

private theorem right26SideCheckedAt96Size32 : audit (SideCache.validAt right26Sides right26Crossing right26Layout right26Cache) 96 32 = true :=
  @audit_join _ 96 16 16 right26SideCheckedAt96 right26SideCheckedAt112

private theorem right26SideCheckedAt128Size32 : audit (SideCache.validAt right26Sides right26Crossing right26Layout right26Cache) 128 32 = true :=
  @audit_join _ 128 16 16 right26SideCheckedAt128 right26SideCheckedAt144

private theorem right26SideCheckedAt160Size32 : audit (SideCache.validAt right26Sides right26Crossing right26Layout right26Cache) 160 32 = true :=
  @audit_join _ 160 16 16 right26SideCheckedAt160 right26SideCheckedAt176

private theorem right26SideCheckedAt192Size32 : audit (SideCache.validAt right26Sides right26Crossing right26Layout right26Cache) 192 32 = true :=
  @audit_join _ 192 16 16 right26SideCheckedAt192 right26SideCheckedAt208

private theorem right26SideCheckedAt224Size32 : audit (SideCache.validAt right26Sides right26Crossing right26Layout right26Cache) 224 32 = true :=
  @audit_join _ 224 16 16 right26SideCheckedAt224 right26SideCheckedAt240

private theorem right26SideCheckedAt0Size64 : audit (SideCache.validAt right26Sides right26Crossing right26Layout right26Cache) 0 64 = true :=
  @audit_join _ 0 32 32 right26SideCheckedAt0Size32 right26SideCheckedAt32Size32

private theorem right26SideCheckedAt64Size64 : audit (SideCache.validAt right26Sides right26Crossing right26Layout right26Cache) 64 64 = true :=
  @audit_join _ 64 32 32 right26SideCheckedAt64Size32 right26SideCheckedAt96Size32

private theorem right26SideCheckedAt128Size64 : audit (SideCache.validAt right26Sides right26Crossing right26Layout right26Cache) 128 64 = true :=
  @audit_join _ 128 32 32 right26SideCheckedAt128Size32 right26SideCheckedAt160Size32

private theorem right26SideCheckedAt192Size64 : audit (SideCache.validAt right26Sides right26Crossing right26Layout right26Cache) 192 64 = true :=
  @audit_join _ 192 32 32 right26SideCheckedAt192Size32 right26SideCheckedAt224Size32

private theorem right26SideCheckedAt0Size128 : audit (SideCache.validAt right26Sides right26Crossing right26Layout right26Cache) 0 128 = true :=
  @audit_join _ 0 64 64 right26SideCheckedAt0Size64 right26SideCheckedAt64Size64

private theorem right26SideCheckedAt128Size128 : audit (SideCache.validAt right26Sides right26Crossing right26Layout right26Cache) 128 128 = true :=
  @audit_join _ 128 64 64 right26SideCheckedAt128Size64 right26SideCheckedAt192Size64

private theorem right26SideCheckedAt0Size256 : audit (SideCache.validAt right26Sides right26Crossing right26Layout right26Cache) 0 256 = true :=
  @audit_join _ 0 128 128 right26SideCheckedAt0Size128 right26SideCheckedAt128Size128

private theorem right26SideCheckedAt0Size264 : audit (SideCache.validAt right26Sides right26Crossing right26Layout right26Cache) 0 264 = true :=
  @audit_join _ 0 256 8 right26SideCheckedAt0Size256 right26SideCheckedAt256

theorem right26SideChecked : ∀ i < right26Cache.portBook.size, (SideCache.validAt right26Sides right26Crossing right26Layout right26Cache) i = true :=
  fun i hi => audit_at right26SideCheckedAt0Size264 (Nat.zero_le i) hi

end Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskReplay

end

section

namespace Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskReplay

set_option maxRecDepth 65536
set_option maxHeartbeats 0

private theorem right27SideCheckedAt0 : audit (SideCache.validAt right27Sides right27Crossing right27Layout right27Cache) 0 16 = true := by decide +kernel

private theorem right27SideCheckedAt16 : audit (SideCache.validAt right27Sides right27Crossing right27Layout right27Cache) 16 16 = true := by decide +kernel

private theorem right27SideCheckedAt32 : audit (SideCache.validAt right27Sides right27Crossing right27Layout right27Cache) 32 16 = true := by decide +kernel

private theorem right27SideCheckedAt48 : audit (SideCache.validAt right27Sides right27Crossing right27Layout right27Cache) 48 16 = true := by decide +kernel

private theorem right27SideCheckedAt64 : audit (SideCache.validAt right27Sides right27Crossing right27Layout right27Cache) 64 16 = true := by decide +kernel

private theorem right27SideCheckedAt80 : audit (SideCache.validAt right27Sides right27Crossing right27Layout right27Cache) 80 16 = true := by decide +kernel

private theorem right27SideCheckedAt96 : audit (SideCache.validAt right27Sides right27Crossing right27Layout right27Cache) 96 16 = true := by decide +kernel

private theorem right27SideCheckedAt112 : audit (SideCache.validAt right27Sides right27Crossing right27Layout right27Cache) 112 16 = true := by decide +kernel

private theorem right27SideCheckedAt128 : audit (SideCache.validAt right27Sides right27Crossing right27Layout right27Cache) 128 16 = true := by decide +kernel

private theorem right27SideCheckedAt144 : audit (SideCache.validAt right27Sides right27Crossing right27Layout right27Cache) 144 16 = true := by decide +kernel

private theorem right27SideCheckedAt160 : audit (SideCache.validAt right27Sides right27Crossing right27Layout right27Cache) 160 16 = true := by decide +kernel

private theorem right27SideCheckedAt176 : audit (SideCache.validAt right27Sides right27Crossing right27Layout right27Cache) 176 16 = true := by decide +kernel

private theorem right27SideCheckedAt192 : audit (SideCache.validAt right27Sides right27Crossing right27Layout right27Cache) 192 16 = true := by decide +kernel

private theorem right27SideCheckedAt208 : audit (SideCache.validAt right27Sides right27Crossing right27Layout right27Cache) 208 16 = true := by decide +kernel

private theorem right27SideCheckedAt224 : audit (SideCache.validAt right27Sides right27Crossing right27Layout right27Cache) 224 16 = true := by decide +kernel

private theorem right27SideCheckedAt240 : audit (SideCache.validAt right27Sides right27Crossing right27Layout right27Cache) 240 16 = true := by decide +kernel

private theorem right27SideCheckedAt256 : audit (SideCache.validAt right27Sides right27Crossing right27Layout right27Cache) 256 8 = true := by decide +kernel

private theorem right27SideCheckedAt0Size32 : audit (SideCache.validAt right27Sides right27Crossing right27Layout right27Cache) 0 32 = true :=
  @audit_join _ 0 16 16 right27SideCheckedAt0 right27SideCheckedAt16

private theorem right27SideCheckedAt32Size32 : audit (SideCache.validAt right27Sides right27Crossing right27Layout right27Cache) 32 32 = true :=
  @audit_join _ 32 16 16 right27SideCheckedAt32 right27SideCheckedAt48

private theorem right27SideCheckedAt64Size32 : audit (SideCache.validAt right27Sides right27Crossing right27Layout right27Cache) 64 32 = true :=
  @audit_join _ 64 16 16 right27SideCheckedAt64 right27SideCheckedAt80

private theorem right27SideCheckedAt96Size32 : audit (SideCache.validAt right27Sides right27Crossing right27Layout right27Cache) 96 32 = true :=
  @audit_join _ 96 16 16 right27SideCheckedAt96 right27SideCheckedAt112

private theorem right27SideCheckedAt128Size32 : audit (SideCache.validAt right27Sides right27Crossing right27Layout right27Cache) 128 32 = true :=
  @audit_join _ 128 16 16 right27SideCheckedAt128 right27SideCheckedAt144

private theorem right27SideCheckedAt160Size32 : audit (SideCache.validAt right27Sides right27Crossing right27Layout right27Cache) 160 32 = true :=
  @audit_join _ 160 16 16 right27SideCheckedAt160 right27SideCheckedAt176

private theorem right27SideCheckedAt192Size32 : audit (SideCache.validAt right27Sides right27Crossing right27Layout right27Cache) 192 32 = true :=
  @audit_join _ 192 16 16 right27SideCheckedAt192 right27SideCheckedAt208

private theorem right27SideCheckedAt224Size32 : audit (SideCache.validAt right27Sides right27Crossing right27Layout right27Cache) 224 32 = true :=
  @audit_join _ 224 16 16 right27SideCheckedAt224 right27SideCheckedAt240

private theorem right27SideCheckedAt0Size64 : audit (SideCache.validAt right27Sides right27Crossing right27Layout right27Cache) 0 64 = true :=
  @audit_join _ 0 32 32 right27SideCheckedAt0Size32 right27SideCheckedAt32Size32

private theorem right27SideCheckedAt64Size64 : audit (SideCache.validAt right27Sides right27Crossing right27Layout right27Cache) 64 64 = true :=
  @audit_join _ 64 32 32 right27SideCheckedAt64Size32 right27SideCheckedAt96Size32

private theorem right27SideCheckedAt128Size64 : audit (SideCache.validAt right27Sides right27Crossing right27Layout right27Cache) 128 64 = true :=
  @audit_join _ 128 32 32 right27SideCheckedAt128Size32 right27SideCheckedAt160Size32

private theorem right27SideCheckedAt192Size64 : audit (SideCache.validAt right27Sides right27Crossing right27Layout right27Cache) 192 64 = true :=
  @audit_join _ 192 32 32 right27SideCheckedAt192Size32 right27SideCheckedAt224Size32

private theorem right27SideCheckedAt0Size128 : audit (SideCache.validAt right27Sides right27Crossing right27Layout right27Cache) 0 128 = true :=
  @audit_join _ 0 64 64 right27SideCheckedAt0Size64 right27SideCheckedAt64Size64

private theorem right27SideCheckedAt128Size128 : audit (SideCache.validAt right27Sides right27Crossing right27Layout right27Cache) 128 128 = true :=
  @audit_join _ 128 64 64 right27SideCheckedAt128Size64 right27SideCheckedAt192Size64

private theorem right27SideCheckedAt0Size256 : audit (SideCache.validAt right27Sides right27Crossing right27Layout right27Cache) 0 256 = true :=
  @audit_join _ 0 128 128 right27SideCheckedAt0Size128 right27SideCheckedAt128Size128

private theorem right27SideCheckedAt0Size264 : audit (SideCache.validAt right27Sides right27Crossing right27Layout right27Cache) 0 264 = true :=
  @audit_join _ 0 256 8 right27SideCheckedAt0Size256 right27SideCheckedAt256

theorem right27SideChecked : ∀ i < right27Cache.portBook.size, (SideCache.validAt right27Sides right27Crossing right27Layout right27Cache) i = true :=
  fun i hi => audit_at right27SideCheckedAt0Size264 (Nat.zero_le i) hi

end Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskReplay

end

section

namespace Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskReplay

set_option maxRecDepth 65536
set_option maxHeartbeats 0

private theorem right28SideCheckedAt0 : audit (SideCache.validAt right28Sides right28Crossing right28Layout right28Cache) 0 16 = true := by decide +kernel

private theorem right28SideCheckedAt16 : audit (SideCache.validAt right28Sides right28Crossing right28Layout right28Cache) 16 16 = true := by decide +kernel

private theorem right28SideCheckedAt32 : audit (SideCache.validAt right28Sides right28Crossing right28Layout right28Cache) 32 16 = true := by decide +kernel

private theorem right28SideCheckedAt48 : audit (SideCache.validAt right28Sides right28Crossing right28Layout right28Cache) 48 16 = true := by decide +kernel

private theorem right28SideCheckedAt64 : audit (SideCache.validAt right28Sides right28Crossing right28Layout right28Cache) 64 16 = true := by decide +kernel

private theorem right28SideCheckedAt80 : audit (SideCache.validAt right28Sides right28Crossing right28Layout right28Cache) 80 16 = true := by decide +kernel

private theorem right28SideCheckedAt96 : audit (SideCache.validAt right28Sides right28Crossing right28Layout right28Cache) 96 16 = true := by decide +kernel

private theorem right28SideCheckedAt112 : audit (SideCache.validAt right28Sides right28Crossing right28Layout right28Cache) 112 16 = true := by decide +kernel

private theorem right28SideCheckedAt128 : audit (SideCache.validAt right28Sides right28Crossing right28Layout right28Cache) 128 16 = true := by decide +kernel

private theorem right28SideCheckedAt144 : audit (SideCache.validAt right28Sides right28Crossing right28Layout right28Cache) 144 16 = true := by decide +kernel

private theorem right28SideCheckedAt160 : audit (SideCache.validAt right28Sides right28Crossing right28Layout right28Cache) 160 16 = true := by decide +kernel

private theorem right28SideCheckedAt176 : audit (SideCache.validAt right28Sides right28Crossing right28Layout right28Cache) 176 16 = true := by decide +kernel

private theorem right28SideCheckedAt192 : audit (SideCache.validAt right28Sides right28Crossing right28Layout right28Cache) 192 16 = true := by decide +kernel

private theorem right28SideCheckedAt208 : audit (SideCache.validAt right28Sides right28Crossing right28Layout right28Cache) 208 16 = true := by decide +kernel

private theorem right28SideCheckedAt224 : audit (SideCache.validAt right28Sides right28Crossing right28Layout right28Cache) 224 16 = true := by decide +kernel

private theorem right28SideCheckedAt240 : audit (SideCache.validAt right28Sides right28Crossing right28Layout right28Cache) 240 16 = true := by decide +kernel

private theorem right28SideCheckedAt256 : audit (SideCache.validAt right28Sides right28Crossing right28Layout right28Cache) 256 8 = true := by decide +kernel

private theorem right28SideCheckedAt0Size32 : audit (SideCache.validAt right28Sides right28Crossing right28Layout right28Cache) 0 32 = true :=
  @audit_join _ 0 16 16 right28SideCheckedAt0 right28SideCheckedAt16

private theorem right28SideCheckedAt32Size32 : audit (SideCache.validAt right28Sides right28Crossing right28Layout right28Cache) 32 32 = true :=
  @audit_join _ 32 16 16 right28SideCheckedAt32 right28SideCheckedAt48

private theorem right28SideCheckedAt64Size32 : audit (SideCache.validAt right28Sides right28Crossing right28Layout right28Cache) 64 32 = true :=
  @audit_join _ 64 16 16 right28SideCheckedAt64 right28SideCheckedAt80

private theorem right28SideCheckedAt96Size32 : audit (SideCache.validAt right28Sides right28Crossing right28Layout right28Cache) 96 32 = true :=
  @audit_join _ 96 16 16 right28SideCheckedAt96 right28SideCheckedAt112

private theorem right28SideCheckedAt128Size32 : audit (SideCache.validAt right28Sides right28Crossing right28Layout right28Cache) 128 32 = true :=
  @audit_join _ 128 16 16 right28SideCheckedAt128 right28SideCheckedAt144

private theorem right28SideCheckedAt160Size32 : audit (SideCache.validAt right28Sides right28Crossing right28Layout right28Cache) 160 32 = true :=
  @audit_join _ 160 16 16 right28SideCheckedAt160 right28SideCheckedAt176

private theorem right28SideCheckedAt192Size32 : audit (SideCache.validAt right28Sides right28Crossing right28Layout right28Cache) 192 32 = true :=
  @audit_join _ 192 16 16 right28SideCheckedAt192 right28SideCheckedAt208

private theorem right28SideCheckedAt224Size32 : audit (SideCache.validAt right28Sides right28Crossing right28Layout right28Cache) 224 32 = true :=
  @audit_join _ 224 16 16 right28SideCheckedAt224 right28SideCheckedAt240

private theorem right28SideCheckedAt0Size64 : audit (SideCache.validAt right28Sides right28Crossing right28Layout right28Cache) 0 64 = true :=
  @audit_join _ 0 32 32 right28SideCheckedAt0Size32 right28SideCheckedAt32Size32

private theorem right28SideCheckedAt64Size64 : audit (SideCache.validAt right28Sides right28Crossing right28Layout right28Cache) 64 64 = true :=
  @audit_join _ 64 32 32 right28SideCheckedAt64Size32 right28SideCheckedAt96Size32

private theorem right28SideCheckedAt128Size64 : audit (SideCache.validAt right28Sides right28Crossing right28Layout right28Cache) 128 64 = true :=
  @audit_join _ 128 32 32 right28SideCheckedAt128Size32 right28SideCheckedAt160Size32

private theorem right28SideCheckedAt192Size64 : audit (SideCache.validAt right28Sides right28Crossing right28Layout right28Cache) 192 64 = true :=
  @audit_join _ 192 32 32 right28SideCheckedAt192Size32 right28SideCheckedAt224Size32

private theorem right28SideCheckedAt0Size128 : audit (SideCache.validAt right28Sides right28Crossing right28Layout right28Cache) 0 128 = true :=
  @audit_join _ 0 64 64 right28SideCheckedAt0Size64 right28SideCheckedAt64Size64

private theorem right28SideCheckedAt128Size128 : audit (SideCache.validAt right28Sides right28Crossing right28Layout right28Cache) 128 128 = true :=
  @audit_join _ 128 64 64 right28SideCheckedAt128Size64 right28SideCheckedAt192Size64

private theorem right28SideCheckedAt0Size256 : audit (SideCache.validAt right28Sides right28Crossing right28Layout right28Cache) 0 256 = true :=
  @audit_join _ 0 128 128 right28SideCheckedAt0Size128 right28SideCheckedAt128Size128

private theorem right28SideCheckedAt0Size264 : audit (SideCache.validAt right28Sides right28Crossing right28Layout right28Cache) 0 264 = true :=
  @audit_join _ 0 256 8 right28SideCheckedAt0Size256 right28SideCheckedAt256

theorem right28SideChecked : ∀ i < right28Cache.portBook.size, (SideCache.validAt right28Sides right28Crossing right28Layout right28Cache) i = true :=
  fun i hi => audit_at right28SideCheckedAt0Size264 (Nat.zero_le i) hi

end Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskReplay

end
