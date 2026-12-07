-- Adapted from LOT o145, 15bdda61 at 15bdda615153, Submission/Obl/Piccirillo__shearedGridReducedLeeRank/ShapeTables/Check/P120To123.lean.
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskShapeBank
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.ShapeTables.Data.P120To123

section

namespace Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskReplay.ShapeTables

set_option maxRecDepth 65536
set_option maxHeartbeats 0

private theorem p120CheckedAt0 : audit (ShapeBank.check p120) 0 16 = true := by decide +kernel

private theorem p120CheckedAt16 : audit (ShapeBank.check p120) 16 16 = true := by decide +kernel

private theorem p120CheckedAt32 : audit (ShapeBank.check p120) 32 16 = true := by decide +kernel

private theorem p120CheckedAt48 : audit (ShapeBank.check p120) 48 16 = true := by decide +kernel

private theorem p120CheckedAt64 : audit (ShapeBank.check p120) 64 16 = true := by decide +kernel

private theorem p120CheckedAt80 : audit (ShapeBank.check p120) 80 16 = true := by decide +kernel

private theorem p120CheckedAt96 : audit (ShapeBank.check p120) 96 16 = true := by decide +kernel

private theorem p120CheckedAt112 : audit (ShapeBank.check p120) 112 16 = true := by decide +kernel

private theorem p120CheckedAt128 : audit (ShapeBank.check p120) 128 16 = true := by decide +kernel

private theorem p120CheckedAt144 : audit (ShapeBank.check p120) 144 16 = true := by decide +kernel

private theorem p120CheckedAt160 : audit (ShapeBank.check p120) 160 16 = true := by decide +kernel

private theorem p120CheckedAt176 : audit (ShapeBank.check p120) 176 16 = true := by decide +kernel

private theorem p120CheckedAt192 : audit (ShapeBank.check p120) 192 16 = true := by decide +kernel

private theorem p120CheckedAt208 : audit (ShapeBank.check p120) 208 16 = true := by decide +kernel

private theorem p120CheckedAt224 : audit (ShapeBank.check p120) 224 16 = true := by decide +kernel

private theorem p120CheckedAt240 : audit (ShapeBank.check p120) 240 16 = true := by decide +kernel

private theorem p120CheckedAt0Size32 : audit (ShapeBank.check p120) 0 32 = true :=
  @audit_join _ 0 16 16 p120CheckedAt0 p120CheckedAt16

private theorem p120CheckedAt32Size32 : audit (ShapeBank.check p120) 32 32 = true :=
  @audit_join _ 32 16 16 p120CheckedAt32 p120CheckedAt48

private theorem p120CheckedAt64Size32 : audit (ShapeBank.check p120) 64 32 = true :=
  @audit_join _ 64 16 16 p120CheckedAt64 p120CheckedAt80

private theorem p120CheckedAt96Size32 : audit (ShapeBank.check p120) 96 32 = true :=
  @audit_join _ 96 16 16 p120CheckedAt96 p120CheckedAt112

private theorem p120CheckedAt128Size32 : audit (ShapeBank.check p120) 128 32 = true :=
  @audit_join _ 128 16 16 p120CheckedAt128 p120CheckedAt144

private theorem p120CheckedAt160Size32 : audit (ShapeBank.check p120) 160 32 = true :=
  @audit_join _ 160 16 16 p120CheckedAt160 p120CheckedAt176

private theorem p120CheckedAt192Size32 : audit (ShapeBank.check p120) 192 32 = true :=
  @audit_join _ 192 16 16 p120CheckedAt192 p120CheckedAt208

private theorem p120CheckedAt224Size32 : audit (ShapeBank.check p120) 224 32 = true :=
  @audit_join _ 224 16 16 p120CheckedAt224 p120CheckedAt240

private theorem p120CheckedAt0Size64 : audit (ShapeBank.check p120) 0 64 = true :=
  @audit_join _ 0 32 32 p120CheckedAt0Size32 p120CheckedAt32Size32

private theorem p120CheckedAt64Size64 : audit (ShapeBank.check p120) 64 64 = true :=
  @audit_join _ 64 32 32 p120CheckedAt64Size32 p120CheckedAt96Size32

private theorem p120CheckedAt128Size64 : audit (ShapeBank.check p120) 128 64 = true :=
  @audit_join _ 128 32 32 p120CheckedAt128Size32 p120CheckedAt160Size32

private theorem p120CheckedAt192Size64 : audit (ShapeBank.check p120) 192 64 = true :=
  @audit_join _ 192 32 32 p120CheckedAt192Size32 p120CheckedAt224Size32

private theorem p120CheckedAt0Size128 : audit (ShapeBank.check p120) 0 128 = true :=
  @audit_join _ 0 64 64 p120CheckedAt0Size64 p120CheckedAt64Size64

private theorem p120CheckedAt128Size128 : audit (ShapeBank.check p120) 128 128 = true :=
  @audit_join _ 128 64 64 p120CheckedAt128Size64 p120CheckedAt192Size64

private theorem p120CheckedAt0Size256 : audit (ShapeBank.check p120) 0 256 = true :=
  @audit_join _ 0 128 128 p120CheckedAt0Size128 p120CheckedAt128Size128

theorem p120Checked : ShapeBank.Valid p120 256 :=
  fun i hi => audit_at p120CheckedAt0Size256 (Nat.zero_le i) hi

end Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskReplay.ShapeTables

end

section

namespace Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskReplay.ShapeTables

set_option maxRecDepth 65536
set_option maxHeartbeats 0

private theorem p121CheckedAt0 : audit (ShapeBank.check p121) 0 16 = true := by decide +kernel

private theorem p121CheckedAt16 : audit (ShapeBank.check p121) 16 16 = true := by decide +kernel

private theorem p121CheckedAt32 : audit (ShapeBank.check p121) 32 16 = true := by decide +kernel

private theorem p121CheckedAt48 : audit (ShapeBank.check p121) 48 16 = true := by decide +kernel

private theorem p121CheckedAt64 : audit (ShapeBank.check p121) 64 16 = true := by decide +kernel

private theorem p121CheckedAt80 : audit (ShapeBank.check p121) 80 16 = true := by decide +kernel

private theorem p121CheckedAt96 : audit (ShapeBank.check p121) 96 16 = true := by decide +kernel

private theorem p121CheckedAt112 : audit (ShapeBank.check p121) 112 16 = true := by decide +kernel

private theorem p121CheckedAt128 : audit (ShapeBank.check p121) 128 16 = true := by decide +kernel

private theorem p121CheckedAt144 : audit (ShapeBank.check p121) 144 16 = true := by decide +kernel

private theorem p121CheckedAt160 : audit (ShapeBank.check p121) 160 16 = true := by decide +kernel

private theorem p121CheckedAt176 : audit (ShapeBank.check p121) 176 16 = true := by decide +kernel

private theorem p121CheckedAt192 : audit (ShapeBank.check p121) 192 16 = true := by decide +kernel

private theorem p121CheckedAt208 : audit (ShapeBank.check p121) 208 16 = true := by decide +kernel

private theorem p121CheckedAt224 : audit (ShapeBank.check p121) 224 16 = true := by decide +kernel

private theorem p121CheckedAt240 : audit (ShapeBank.check p121) 240 16 = true := by decide +kernel

private theorem p121CheckedAt0Size32 : audit (ShapeBank.check p121) 0 32 = true :=
  @audit_join _ 0 16 16 p121CheckedAt0 p121CheckedAt16

private theorem p121CheckedAt32Size32 : audit (ShapeBank.check p121) 32 32 = true :=
  @audit_join _ 32 16 16 p121CheckedAt32 p121CheckedAt48

private theorem p121CheckedAt64Size32 : audit (ShapeBank.check p121) 64 32 = true :=
  @audit_join _ 64 16 16 p121CheckedAt64 p121CheckedAt80

private theorem p121CheckedAt96Size32 : audit (ShapeBank.check p121) 96 32 = true :=
  @audit_join _ 96 16 16 p121CheckedAt96 p121CheckedAt112

private theorem p121CheckedAt128Size32 : audit (ShapeBank.check p121) 128 32 = true :=
  @audit_join _ 128 16 16 p121CheckedAt128 p121CheckedAt144

private theorem p121CheckedAt160Size32 : audit (ShapeBank.check p121) 160 32 = true :=
  @audit_join _ 160 16 16 p121CheckedAt160 p121CheckedAt176

private theorem p121CheckedAt192Size32 : audit (ShapeBank.check p121) 192 32 = true :=
  @audit_join _ 192 16 16 p121CheckedAt192 p121CheckedAt208

private theorem p121CheckedAt224Size32 : audit (ShapeBank.check p121) 224 32 = true :=
  @audit_join _ 224 16 16 p121CheckedAt224 p121CheckedAt240

private theorem p121CheckedAt0Size64 : audit (ShapeBank.check p121) 0 64 = true :=
  @audit_join _ 0 32 32 p121CheckedAt0Size32 p121CheckedAt32Size32

private theorem p121CheckedAt64Size64 : audit (ShapeBank.check p121) 64 64 = true :=
  @audit_join _ 64 32 32 p121CheckedAt64Size32 p121CheckedAt96Size32

private theorem p121CheckedAt128Size64 : audit (ShapeBank.check p121) 128 64 = true :=
  @audit_join _ 128 32 32 p121CheckedAt128Size32 p121CheckedAt160Size32

private theorem p121CheckedAt192Size64 : audit (ShapeBank.check p121) 192 64 = true :=
  @audit_join _ 192 32 32 p121CheckedAt192Size32 p121CheckedAt224Size32

private theorem p121CheckedAt0Size128 : audit (ShapeBank.check p121) 0 128 = true :=
  @audit_join _ 0 64 64 p121CheckedAt0Size64 p121CheckedAt64Size64

private theorem p121CheckedAt128Size128 : audit (ShapeBank.check p121) 128 128 = true :=
  @audit_join _ 128 64 64 p121CheckedAt128Size64 p121CheckedAt192Size64

private theorem p121CheckedAt0Size256 : audit (ShapeBank.check p121) 0 256 = true :=
  @audit_join _ 0 128 128 p121CheckedAt0Size128 p121CheckedAt128Size128

theorem p121Checked : ShapeBank.Valid p121 256 :=
  fun i hi => audit_at p121CheckedAt0Size256 (Nat.zero_le i) hi

end Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskReplay.ShapeTables

end

section

namespace Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskReplay.ShapeTables

set_option maxRecDepth 65536
set_option maxHeartbeats 0

private theorem p122CheckedAt0 : audit (ShapeBank.check p122) 0 16 = true := by decide +kernel

private theorem p122CheckedAt16 : audit (ShapeBank.check p122) 16 16 = true := by decide +kernel

private theorem p122CheckedAt32 : audit (ShapeBank.check p122) 32 16 = true := by decide +kernel

private theorem p122CheckedAt48 : audit (ShapeBank.check p122) 48 16 = true := by decide +kernel

private theorem p122CheckedAt64 : audit (ShapeBank.check p122) 64 16 = true := by decide +kernel

private theorem p122CheckedAt80 : audit (ShapeBank.check p122) 80 16 = true := by decide +kernel

private theorem p122CheckedAt96 : audit (ShapeBank.check p122) 96 16 = true := by decide +kernel

private theorem p122CheckedAt112 : audit (ShapeBank.check p122) 112 16 = true := by decide +kernel

private theorem p122CheckedAt128 : audit (ShapeBank.check p122) 128 16 = true := by decide +kernel

private theorem p122CheckedAt144 : audit (ShapeBank.check p122) 144 16 = true := by decide +kernel

private theorem p122CheckedAt160 : audit (ShapeBank.check p122) 160 16 = true := by decide +kernel

private theorem p122CheckedAt176 : audit (ShapeBank.check p122) 176 16 = true := by decide +kernel

private theorem p122CheckedAt192 : audit (ShapeBank.check p122) 192 16 = true := by decide +kernel

private theorem p122CheckedAt208 : audit (ShapeBank.check p122) 208 16 = true := by decide +kernel

private theorem p122CheckedAt224 : audit (ShapeBank.check p122) 224 16 = true := by decide +kernel

private theorem p122CheckedAt240 : audit (ShapeBank.check p122) 240 16 = true := by decide +kernel

private theorem p122CheckedAt0Size32 : audit (ShapeBank.check p122) 0 32 = true :=
  @audit_join _ 0 16 16 p122CheckedAt0 p122CheckedAt16

private theorem p122CheckedAt32Size32 : audit (ShapeBank.check p122) 32 32 = true :=
  @audit_join _ 32 16 16 p122CheckedAt32 p122CheckedAt48

private theorem p122CheckedAt64Size32 : audit (ShapeBank.check p122) 64 32 = true :=
  @audit_join _ 64 16 16 p122CheckedAt64 p122CheckedAt80

private theorem p122CheckedAt96Size32 : audit (ShapeBank.check p122) 96 32 = true :=
  @audit_join _ 96 16 16 p122CheckedAt96 p122CheckedAt112

private theorem p122CheckedAt128Size32 : audit (ShapeBank.check p122) 128 32 = true :=
  @audit_join _ 128 16 16 p122CheckedAt128 p122CheckedAt144

private theorem p122CheckedAt160Size32 : audit (ShapeBank.check p122) 160 32 = true :=
  @audit_join _ 160 16 16 p122CheckedAt160 p122CheckedAt176

private theorem p122CheckedAt192Size32 : audit (ShapeBank.check p122) 192 32 = true :=
  @audit_join _ 192 16 16 p122CheckedAt192 p122CheckedAt208

private theorem p122CheckedAt224Size32 : audit (ShapeBank.check p122) 224 32 = true :=
  @audit_join _ 224 16 16 p122CheckedAt224 p122CheckedAt240

private theorem p122CheckedAt0Size64 : audit (ShapeBank.check p122) 0 64 = true :=
  @audit_join _ 0 32 32 p122CheckedAt0Size32 p122CheckedAt32Size32

private theorem p122CheckedAt64Size64 : audit (ShapeBank.check p122) 64 64 = true :=
  @audit_join _ 64 32 32 p122CheckedAt64Size32 p122CheckedAt96Size32

private theorem p122CheckedAt128Size64 : audit (ShapeBank.check p122) 128 64 = true :=
  @audit_join _ 128 32 32 p122CheckedAt128Size32 p122CheckedAt160Size32

private theorem p122CheckedAt192Size64 : audit (ShapeBank.check p122) 192 64 = true :=
  @audit_join _ 192 32 32 p122CheckedAt192Size32 p122CheckedAt224Size32

private theorem p122CheckedAt0Size128 : audit (ShapeBank.check p122) 0 128 = true :=
  @audit_join _ 0 64 64 p122CheckedAt0Size64 p122CheckedAt64Size64

private theorem p122CheckedAt128Size128 : audit (ShapeBank.check p122) 128 128 = true :=
  @audit_join _ 128 64 64 p122CheckedAt128Size64 p122CheckedAt192Size64

private theorem p122CheckedAt0Size256 : audit (ShapeBank.check p122) 0 256 = true :=
  @audit_join _ 0 128 128 p122CheckedAt0Size128 p122CheckedAt128Size128

theorem p122Checked : ShapeBank.Valid p122 256 :=
  fun i hi => audit_at p122CheckedAt0Size256 (Nat.zero_le i) hi

end Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskReplay.ShapeTables

end

section

namespace Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskReplay.ShapeTables

set_option maxRecDepth 65536
set_option maxHeartbeats 0

private theorem p123CheckedAt0 : audit (ShapeBank.check p123) 0 16 = true := by decide +kernel

private theorem p123CheckedAt16 : audit (ShapeBank.check p123) 16 16 = true := by decide +kernel

private theorem p123CheckedAt32 : audit (ShapeBank.check p123) 32 16 = true := by decide +kernel

private theorem p123CheckedAt48 : audit (ShapeBank.check p123) 48 16 = true := by decide +kernel

private theorem p123CheckedAt64 : audit (ShapeBank.check p123) 64 16 = true := by decide +kernel

private theorem p123CheckedAt80 : audit (ShapeBank.check p123) 80 16 = true := by decide +kernel

private theorem p123CheckedAt96 : audit (ShapeBank.check p123) 96 16 = true := by decide +kernel

private theorem p123CheckedAt112 : audit (ShapeBank.check p123) 112 16 = true := by decide +kernel

private theorem p123CheckedAt128 : audit (ShapeBank.check p123) 128 16 = true := by decide +kernel

private theorem p123CheckedAt144 : audit (ShapeBank.check p123) 144 16 = true := by decide +kernel

private theorem p123CheckedAt160 : audit (ShapeBank.check p123) 160 16 = true := by decide +kernel

private theorem p123CheckedAt176 : audit (ShapeBank.check p123) 176 16 = true := by decide +kernel

private theorem p123CheckedAt192 : audit (ShapeBank.check p123) 192 16 = true := by decide +kernel

private theorem p123CheckedAt208 : audit (ShapeBank.check p123) 208 16 = true := by decide +kernel

private theorem p123CheckedAt224 : audit (ShapeBank.check p123) 224 16 = true := by decide +kernel

private theorem p123CheckedAt240 : audit (ShapeBank.check p123) 240 16 = true := by decide +kernel

private theorem p123CheckedAt0Size32 : audit (ShapeBank.check p123) 0 32 = true :=
  @audit_join _ 0 16 16 p123CheckedAt0 p123CheckedAt16

private theorem p123CheckedAt32Size32 : audit (ShapeBank.check p123) 32 32 = true :=
  @audit_join _ 32 16 16 p123CheckedAt32 p123CheckedAt48

private theorem p123CheckedAt64Size32 : audit (ShapeBank.check p123) 64 32 = true :=
  @audit_join _ 64 16 16 p123CheckedAt64 p123CheckedAt80

private theorem p123CheckedAt96Size32 : audit (ShapeBank.check p123) 96 32 = true :=
  @audit_join _ 96 16 16 p123CheckedAt96 p123CheckedAt112

private theorem p123CheckedAt128Size32 : audit (ShapeBank.check p123) 128 32 = true :=
  @audit_join _ 128 16 16 p123CheckedAt128 p123CheckedAt144

private theorem p123CheckedAt160Size32 : audit (ShapeBank.check p123) 160 32 = true :=
  @audit_join _ 160 16 16 p123CheckedAt160 p123CheckedAt176

private theorem p123CheckedAt192Size32 : audit (ShapeBank.check p123) 192 32 = true :=
  @audit_join _ 192 16 16 p123CheckedAt192 p123CheckedAt208

private theorem p123CheckedAt224Size32 : audit (ShapeBank.check p123) 224 32 = true :=
  @audit_join _ 224 16 16 p123CheckedAt224 p123CheckedAt240

private theorem p123CheckedAt0Size64 : audit (ShapeBank.check p123) 0 64 = true :=
  @audit_join _ 0 32 32 p123CheckedAt0Size32 p123CheckedAt32Size32

private theorem p123CheckedAt64Size64 : audit (ShapeBank.check p123) 64 64 = true :=
  @audit_join _ 64 32 32 p123CheckedAt64Size32 p123CheckedAt96Size32

private theorem p123CheckedAt128Size64 : audit (ShapeBank.check p123) 128 64 = true :=
  @audit_join _ 128 32 32 p123CheckedAt128Size32 p123CheckedAt160Size32

private theorem p123CheckedAt192Size64 : audit (ShapeBank.check p123) 192 64 = true :=
  @audit_join _ 192 32 32 p123CheckedAt192Size32 p123CheckedAt224Size32

private theorem p123CheckedAt0Size128 : audit (ShapeBank.check p123) 0 128 = true :=
  @audit_join _ 0 64 64 p123CheckedAt0Size64 p123CheckedAt64Size64

private theorem p123CheckedAt128Size128 : audit (ShapeBank.check p123) 128 128 = true :=
  @audit_join _ 128 64 64 p123CheckedAt128Size64 p123CheckedAt192Size64

private theorem p123CheckedAt0Size256 : audit (ShapeBank.check p123) 0 256 = true :=
  @audit_join _ 0 128 128 p123CheckedAt0Size128 p123CheckedAt128Size128

theorem p123Checked : ShapeBank.Valid p123 256 :=
  fun i hi => audit_at p123CheckedAt0Size256 (Nat.zero_le i) hi

end Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskReplay.ShapeTables

end
