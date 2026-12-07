-- Adapted from LOT o145, 15bdda61 at 15bdda615153, Submission/Obl/Piccirillo__shearedGridReducedLeeRank/ShapeTables/Check/P060To063.lean.
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskShapeBank
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.ShapeTables.Data.P060To063

section

namespace Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskReplay.ShapeTables

set_option maxRecDepth 65536
set_option maxHeartbeats 0

private theorem p060CheckedAt0 : audit (ShapeBank.check p060) 0 16 = true := by decide +kernel

private theorem p060CheckedAt16 : audit (ShapeBank.check p060) 16 16 = true := by decide +kernel

private theorem p060CheckedAt32 : audit (ShapeBank.check p060) 32 16 = true := by decide +kernel

private theorem p060CheckedAt48 : audit (ShapeBank.check p060) 48 16 = true := by decide +kernel

private theorem p060CheckedAt64 : audit (ShapeBank.check p060) 64 16 = true := by decide +kernel

private theorem p060CheckedAt80 : audit (ShapeBank.check p060) 80 16 = true := by decide +kernel

private theorem p060CheckedAt96 : audit (ShapeBank.check p060) 96 16 = true := by decide +kernel

private theorem p060CheckedAt112 : audit (ShapeBank.check p060) 112 16 = true := by decide +kernel

private theorem p060CheckedAt128 : audit (ShapeBank.check p060) 128 16 = true := by decide +kernel

private theorem p060CheckedAt144 : audit (ShapeBank.check p060) 144 16 = true := by decide +kernel

private theorem p060CheckedAt160 : audit (ShapeBank.check p060) 160 16 = true := by decide +kernel

private theorem p060CheckedAt176 : audit (ShapeBank.check p060) 176 16 = true := by decide +kernel

private theorem p060CheckedAt192 : audit (ShapeBank.check p060) 192 16 = true := by decide +kernel

private theorem p060CheckedAt208 : audit (ShapeBank.check p060) 208 16 = true := by decide +kernel

private theorem p060CheckedAt224 : audit (ShapeBank.check p060) 224 16 = true := by decide +kernel

private theorem p060CheckedAt240 : audit (ShapeBank.check p060) 240 16 = true := by decide +kernel

private theorem p060CheckedAt0Size32 : audit (ShapeBank.check p060) 0 32 = true :=
  @audit_join _ 0 16 16 p060CheckedAt0 p060CheckedAt16

private theorem p060CheckedAt32Size32 : audit (ShapeBank.check p060) 32 32 = true :=
  @audit_join _ 32 16 16 p060CheckedAt32 p060CheckedAt48

private theorem p060CheckedAt64Size32 : audit (ShapeBank.check p060) 64 32 = true :=
  @audit_join _ 64 16 16 p060CheckedAt64 p060CheckedAt80

private theorem p060CheckedAt96Size32 : audit (ShapeBank.check p060) 96 32 = true :=
  @audit_join _ 96 16 16 p060CheckedAt96 p060CheckedAt112

private theorem p060CheckedAt128Size32 : audit (ShapeBank.check p060) 128 32 = true :=
  @audit_join _ 128 16 16 p060CheckedAt128 p060CheckedAt144

private theorem p060CheckedAt160Size32 : audit (ShapeBank.check p060) 160 32 = true :=
  @audit_join _ 160 16 16 p060CheckedAt160 p060CheckedAt176

private theorem p060CheckedAt192Size32 : audit (ShapeBank.check p060) 192 32 = true :=
  @audit_join _ 192 16 16 p060CheckedAt192 p060CheckedAt208

private theorem p060CheckedAt224Size32 : audit (ShapeBank.check p060) 224 32 = true :=
  @audit_join _ 224 16 16 p060CheckedAt224 p060CheckedAt240

private theorem p060CheckedAt0Size64 : audit (ShapeBank.check p060) 0 64 = true :=
  @audit_join _ 0 32 32 p060CheckedAt0Size32 p060CheckedAt32Size32

private theorem p060CheckedAt64Size64 : audit (ShapeBank.check p060) 64 64 = true :=
  @audit_join _ 64 32 32 p060CheckedAt64Size32 p060CheckedAt96Size32

private theorem p060CheckedAt128Size64 : audit (ShapeBank.check p060) 128 64 = true :=
  @audit_join _ 128 32 32 p060CheckedAt128Size32 p060CheckedAt160Size32

private theorem p060CheckedAt192Size64 : audit (ShapeBank.check p060) 192 64 = true :=
  @audit_join _ 192 32 32 p060CheckedAt192Size32 p060CheckedAt224Size32

private theorem p060CheckedAt0Size128 : audit (ShapeBank.check p060) 0 128 = true :=
  @audit_join _ 0 64 64 p060CheckedAt0Size64 p060CheckedAt64Size64

private theorem p060CheckedAt128Size128 : audit (ShapeBank.check p060) 128 128 = true :=
  @audit_join _ 128 64 64 p060CheckedAt128Size64 p060CheckedAt192Size64

private theorem p060CheckedAt0Size256 : audit (ShapeBank.check p060) 0 256 = true :=
  @audit_join _ 0 128 128 p060CheckedAt0Size128 p060CheckedAt128Size128

theorem p060Checked : ShapeBank.Valid p060 256 :=
  fun i hi => audit_at p060CheckedAt0Size256 (Nat.zero_le i) hi

end Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskReplay.ShapeTables

end

section

namespace Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskReplay.ShapeTables

set_option maxRecDepth 65536
set_option maxHeartbeats 0

private theorem p061CheckedAt0 : audit (ShapeBank.check p061) 0 16 = true := by decide +kernel

private theorem p061CheckedAt16 : audit (ShapeBank.check p061) 16 16 = true := by decide +kernel

private theorem p061CheckedAt32 : audit (ShapeBank.check p061) 32 16 = true := by decide +kernel

private theorem p061CheckedAt48 : audit (ShapeBank.check p061) 48 16 = true := by decide +kernel

private theorem p061CheckedAt64 : audit (ShapeBank.check p061) 64 16 = true := by decide +kernel

private theorem p061CheckedAt80 : audit (ShapeBank.check p061) 80 16 = true := by decide +kernel

private theorem p061CheckedAt96 : audit (ShapeBank.check p061) 96 16 = true := by decide +kernel

private theorem p061CheckedAt112 : audit (ShapeBank.check p061) 112 16 = true := by decide +kernel

private theorem p061CheckedAt128 : audit (ShapeBank.check p061) 128 16 = true := by decide +kernel

private theorem p061CheckedAt144 : audit (ShapeBank.check p061) 144 16 = true := by decide +kernel

private theorem p061CheckedAt160 : audit (ShapeBank.check p061) 160 16 = true := by decide +kernel

private theorem p061CheckedAt176 : audit (ShapeBank.check p061) 176 16 = true := by decide +kernel

private theorem p061CheckedAt192 : audit (ShapeBank.check p061) 192 16 = true := by decide +kernel

private theorem p061CheckedAt208 : audit (ShapeBank.check p061) 208 16 = true := by decide +kernel

private theorem p061CheckedAt224 : audit (ShapeBank.check p061) 224 16 = true := by decide +kernel

private theorem p061CheckedAt240 : audit (ShapeBank.check p061) 240 16 = true := by decide +kernel

private theorem p061CheckedAt0Size32 : audit (ShapeBank.check p061) 0 32 = true :=
  @audit_join _ 0 16 16 p061CheckedAt0 p061CheckedAt16

private theorem p061CheckedAt32Size32 : audit (ShapeBank.check p061) 32 32 = true :=
  @audit_join _ 32 16 16 p061CheckedAt32 p061CheckedAt48

private theorem p061CheckedAt64Size32 : audit (ShapeBank.check p061) 64 32 = true :=
  @audit_join _ 64 16 16 p061CheckedAt64 p061CheckedAt80

private theorem p061CheckedAt96Size32 : audit (ShapeBank.check p061) 96 32 = true :=
  @audit_join _ 96 16 16 p061CheckedAt96 p061CheckedAt112

private theorem p061CheckedAt128Size32 : audit (ShapeBank.check p061) 128 32 = true :=
  @audit_join _ 128 16 16 p061CheckedAt128 p061CheckedAt144

private theorem p061CheckedAt160Size32 : audit (ShapeBank.check p061) 160 32 = true :=
  @audit_join _ 160 16 16 p061CheckedAt160 p061CheckedAt176

private theorem p061CheckedAt192Size32 : audit (ShapeBank.check p061) 192 32 = true :=
  @audit_join _ 192 16 16 p061CheckedAt192 p061CheckedAt208

private theorem p061CheckedAt224Size32 : audit (ShapeBank.check p061) 224 32 = true :=
  @audit_join _ 224 16 16 p061CheckedAt224 p061CheckedAt240

private theorem p061CheckedAt0Size64 : audit (ShapeBank.check p061) 0 64 = true :=
  @audit_join _ 0 32 32 p061CheckedAt0Size32 p061CheckedAt32Size32

private theorem p061CheckedAt64Size64 : audit (ShapeBank.check p061) 64 64 = true :=
  @audit_join _ 64 32 32 p061CheckedAt64Size32 p061CheckedAt96Size32

private theorem p061CheckedAt128Size64 : audit (ShapeBank.check p061) 128 64 = true :=
  @audit_join _ 128 32 32 p061CheckedAt128Size32 p061CheckedAt160Size32

private theorem p061CheckedAt192Size64 : audit (ShapeBank.check p061) 192 64 = true :=
  @audit_join _ 192 32 32 p061CheckedAt192Size32 p061CheckedAt224Size32

private theorem p061CheckedAt0Size128 : audit (ShapeBank.check p061) 0 128 = true :=
  @audit_join _ 0 64 64 p061CheckedAt0Size64 p061CheckedAt64Size64

private theorem p061CheckedAt128Size128 : audit (ShapeBank.check p061) 128 128 = true :=
  @audit_join _ 128 64 64 p061CheckedAt128Size64 p061CheckedAt192Size64

private theorem p061CheckedAt0Size256 : audit (ShapeBank.check p061) 0 256 = true :=
  @audit_join _ 0 128 128 p061CheckedAt0Size128 p061CheckedAt128Size128

theorem p061Checked : ShapeBank.Valid p061 256 :=
  fun i hi => audit_at p061CheckedAt0Size256 (Nat.zero_le i) hi

end Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskReplay.ShapeTables

end

section

namespace Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskReplay.ShapeTables

set_option maxRecDepth 65536
set_option maxHeartbeats 0

private theorem p062CheckedAt0 : audit (ShapeBank.check p062) 0 16 = true := by decide +kernel

private theorem p062CheckedAt16 : audit (ShapeBank.check p062) 16 16 = true := by decide +kernel

private theorem p062CheckedAt32 : audit (ShapeBank.check p062) 32 16 = true := by decide +kernel

private theorem p062CheckedAt48 : audit (ShapeBank.check p062) 48 16 = true := by decide +kernel

private theorem p062CheckedAt64 : audit (ShapeBank.check p062) 64 16 = true := by decide +kernel

private theorem p062CheckedAt80 : audit (ShapeBank.check p062) 80 16 = true := by decide +kernel

private theorem p062CheckedAt96 : audit (ShapeBank.check p062) 96 16 = true := by decide +kernel

private theorem p062CheckedAt112 : audit (ShapeBank.check p062) 112 16 = true := by decide +kernel

private theorem p062CheckedAt128 : audit (ShapeBank.check p062) 128 16 = true := by decide +kernel

private theorem p062CheckedAt144 : audit (ShapeBank.check p062) 144 16 = true := by decide +kernel

private theorem p062CheckedAt160 : audit (ShapeBank.check p062) 160 16 = true := by decide +kernel

private theorem p062CheckedAt176 : audit (ShapeBank.check p062) 176 16 = true := by decide +kernel

private theorem p062CheckedAt192 : audit (ShapeBank.check p062) 192 16 = true := by decide +kernel

private theorem p062CheckedAt208 : audit (ShapeBank.check p062) 208 16 = true := by decide +kernel

private theorem p062CheckedAt224 : audit (ShapeBank.check p062) 224 16 = true := by decide +kernel

private theorem p062CheckedAt240 : audit (ShapeBank.check p062) 240 16 = true := by decide +kernel

private theorem p062CheckedAt0Size32 : audit (ShapeBank.check p062) 0 32 = true :=
  @audit_join _ 0 16 16 p062CheckedAt0 p062CheckedAt16

private theorem p062CheckedAt32Size32 : audit (ShapeBank.check p062) 32 32 = true :=
  @audit_join _ 32 16 16 p062CheckedAt32 p062CheckedAt48

private theorem p062CheckedAt64Size32 : audit (ShapeBank.check p062) 64 32 = true :=
  @audit_join _ 64 16 16 p062CheckedAt64 p062CheckedAt80

private theorem p062CheckedAt96Size32 : audit (ShapeBank.check p062) 96 32 = true :=
  @audit_join _ 96 16 16 p062CheckedAt96 p062CheckedAt112

private theorem p062CheckedAt128Size32 : audit (ShapeBank.check p062) 128 32 = true :=
  @audit_join _ 128 16 16 p062CheckedAt128 p062CheckedAt144

private theorem p062CheckedAt160Size32 : audit (ShapeBank.check p062) 160 32 = true :=
  @audit_join _ 160 16 16 p062CheckedAt160 p062CheckedAt176

private theorem p062CheckedAt192Size32 : audit (ShapeBank.check p062) 192 32 = true :=
  @audit_join _ 192 16 16 p062CheckedAt192 p062CheckedAt208

private theorem p062CheckedAt224Size32 : audit (ShapeBank.check p062) 224 32 = true :=
  @audit_join _ 224 16 16 p062CheckedAt224 p062CheckedAt240

private theorem p062CheckedAt0Size64 : audit (ShapeBank.check p062) 0 64 = true :=
  @audit_join _ 0 32 32 p062CheckedAt0Size32 p062CheckedAt32Size32

private theorem p062CheckedAt64Size64 : audit (ShapeBank.check p062) 64 64 = true :=
  @audit_join _ 64 32 32 p062CheckedAt64Size32 p062CheckedAt96Size32

private theorem p062CheckedAt128Size64 : audit (ShapeBank.check p062) 128 64 = true :=
  @audit_join _ 128 32 32 p062CheckedAt128Size32 p062CheckedAt160Size32

private theorem p062CheckedAt192Size64 : audit (ShapeBank.check p062) 192 64 = true :=
  @audit_join _ 192 32 32 p062CheckedAt192Size32 p062CheckedAt224Size32

private theorem p062CheckedAt0Size128 : audit (ShapeBank.check p062) 0 128 = true :=
  @audit_join _ 0 64 64 p062CheckedAt0Size64 p062CheckedAt64Size64

private theorem p062CheckedAt128Size128 : audit (ShapeBank.check p062) 128 128 = true :=
  @audit_join _ 128 64 64 p062CheckedAt128Size64 p062CheckedAt192Size64

private theorem p062CheckedAt0Size256 : audit (ShapeBank.check p062) 0 256 = true :=
  @audit_join _ 0 128 128 p062CheckedAt0Size128 p062CheckedAt128Size128

theorem p062Checked : ShapeBank.Valid p062 256 :=
  fun i hi => audit_at p062CheckedAt0Size256 (Nat.zero_le i) hi

end Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskReplay.ShapeTables

end

section

namespace Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskReplay.ShapeTables

set_option maxRecDepth 65536
set_option maxHeartbeats 0

private theorem p063CheckedAt0 : audit (ShapeBank.check p063) 0 16 = true := by decide +kernel

private theorem p063CheckedAt16 : audit (ShapeBank.check p063) 16 16 = true := by decide +kernel

private theorem p063CheckedAt32 : audit (ShapeBank.check p063) 32 16 = true := by decide +kernel

private theorem p063CheckedAt48 : audit (ShapeBank.check p063) 48 16 = true := by decide +kernel

private theorem p063CheckedAt64 : audit (ShapeBank.check p063) 64 16 = true := by decide +kernel

private theorem p063CheckedAt80 : audit (ShapeBank.check p063) 80 16 = true := by decide +kernel

private theorem p063CheckedAt96 : audit (ShapeBank.check p063) 96 16 = true := by decide +kernel

private theorem p063CheckedAt112 : audit (ShapeBank.check p063) 112 16 = true := by decide +kernel

private theorem p063CheckedAt128 : audit (ShapeBank.check p063) 128 16 = true := by decide +kernel

private theorem p063CheckedAt144 : audit (ShapeBank.check p063) 144 16 = true := by decide +kernel

private theorem p063CheckedAt160 : audit (ShapeBank.check p063) 160 16 = true := by decide +kernel

private theorem p063CheckedAt176 : audit (ShapeBank.check p063) 176 16 = true := by decide +kernel

private theorem p063CheckedAt192 : audit (ShapeBank.check p063) 192 16 = true := by decide +kernel

private theorem p063CheckedAt208 : audit (ShapeBank.check p063) 208 16 = true := by decide +kernel

private theorem p063CheckedAt224 : audit (ShapeBank.check p063) 224 16 = true := by decide +kernel

private theorem p063CheckedAt240 : audit (ShapeBank.check p063) 240 16 = true := by decide +kernel

private theorem p063CheckedAt0Size32 : audit (ShapeBank.check p063) 0 32 = true :=
  @audit_join _ 0 16 16 p063CheckedAt0 p063CheckedAt16

private theorem p063CheckedAt32Size32 : audit (ShapeBank.check p063) 32 32 = true :=
  @audit_join _ 32 16 16 p063CheckedAt32 p063CheckedAt48

private theorem p063CheckedAt64Size32 : audit (ShapeBank.check p063) 64 32 = true :=
  @audit_join _ 64 16 16 p063CheckedAt64 p063CheckedAt80

private theorem p063CheckedAt96Size32 : audit (ShapeBank.check p063) 96 32 = true :=
  @audit_join _ 96 16 16 p063CheckedAt96 p063CheckedAt112

private theorem p063CheckedAt128Size32 : audit (ShapeBank.check p063) 128 32 = true :=
  @audit_join _ 128 16 16 p063CheckedAt128 p063CheckedAt144

private theorem p063CheckedAt160Size32 : audit (ShapeBank.check p063) 160 32 = true :=
  @audit_join _ 160 16 16 p063CheckedAt160 p063CheckedAt176

private theorem p063CheckedAt192Size32 : audit (ShapeBank.check p063) 192 32 = true :=
  @audit_join _ 192 16 16 p063CheckedAt192 p063CheckedAt208

private theorem p063CheckedAt224Size32 : audit (ShapeBank.check p063) 224 32 = true :=
  @audit_join _ 224 16 16 p063CheckedAt224 p063CheckedAt240

private theorem p063CheckedAt0Size64 : audit (ShapeBank.check p063) 0 64 = true :=
  @audit_join _ 0 32 32 p063CheckedAt0Size32 p063CheckedAt32Size32

private theorem p063CheckedAt64Size64 : audit (ShapeBank.check p063) 64 64 = true :=
  @audit_join _ 64 32 32 p063CheckedAt64Size32 p063CheckedAt96Size32

private theorem p063CheckedAt128Size64 : audit (ShapeBank.check p063) 128 64 = true :=
  @audit_join _ 128 32 32 p063CheckedAt128Size32 p063CheckedAt160Size32

private theorem p063CheckedAt192Size64 : audit (ShapeBank.check p063) 192 64 = true :=
  @audit_join _ 192 32 32 p063CheckedAt192Size32 p063CheckedAt224Size32

private theorem p063CheckedAt0Size128 : audit (ShapeBank.check p063) 0 128 = true :=
  @audit_join _ 0 64 64 p063CheckedAt0Size64 p063CheckedAt64Size64

private theorem p063CheckedAt128Size128 : audit (ShapeBank.check p063) 128 128 = true :=
  @audit_join _ 128 64 64 p063CheckedAt128Size64 p063CheckedAt192Size64

private theorem p063CheckedAt0Size256 : audit (ShapeBank.check p063) 0 256 = true :=
  @audit_join _ 0 128 128 p063CheckedAt0Size128 p063CheckedAt128Size128

theorem p063Checked : ShapeBank.Valid p063 256 :=
  fun i hi => audit_at p063CheckedAt0Size256 (Nat.zero_le i) hi

end Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskReplay.ShapeTables

end
