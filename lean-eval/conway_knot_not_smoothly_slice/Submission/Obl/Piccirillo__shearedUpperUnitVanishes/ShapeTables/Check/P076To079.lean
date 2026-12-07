-- Adapted from LOT o145, 15bdda61 at 15bdda615153, Submission/Obl/Piccirillo__shearedGridReducedLeeRank/ShapeTables/Check/P076To079.lean.
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskShapeBank
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.ShapeTables.Data.P076To079

section

namespace Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskReplay.ShapeTables

set_option maxRecDepth 65536
set_option maxHeartbeats 0

private theorem p076CheckedAt0 : audit (ShapeBank.check p076) 0 16 = true := by decide +kernel

private theorem p076CheckedAt16 : audit (ShapeBank.check p076) 16 16 = true := by decide +kernel

private theorem p076CheckedAt32 : audit (ShapeBank.check p076) 32 16 = true := by decide +kernel

private theorem p076CheckedAt48 : audit (ShapeBank.check p076) 48 16 = true := by decide +kernel

private theorem p076CheckedAt64 : audit (ShapeBank.check p076) 64 16 = true := by decide +kernel

private theorem p076CheckedAt80 : audit (ShapeBank.check p076) 80 16 = true := by decide +kernel

private theorem p076CheckedAt96 : audit (ShapeBank.check p076) 96 16 = true := by decide +kernel

private theorem p076CheckedAt112 : audit (ShapeBank.check p076) 112 16 = true := by decide +kernel

private theorem p076CheckedAt128 : audit (ShapeBank.check p076) 128 16 = true := by decide +kernel

private theorem p076CheckedAt144 : audit (ShapeBank.check p076) 144 16 = true := by decide +kernel

private theorem p076CheckedAt160 : audit (ShapeBank.check p076) 160 16 = true := by decide +kernel

private theorem p076CheckedAt176 : audit (ShapeBank.check p076) 176 16 = true := by decide +kernel

private theorem p076CheckedAt192 : audit (ShapeBank.check p076) 192 16 = true := by decide +kernel

private theorem p076CheckedAt208 : audit (ShapeBank.check p076) 208 16 = true := by decide +kernel

private theorem p076CheckedAt224 : audit (ShapeBank.check p076) 224 16 = true := by decide +kernel

private theorem p076CheckedAt240 : audit (ShapeBank.check p076) 240 16 = true := by decide +kernel

private theorem p076CheckedAt0Size32 : audit (ShapeBank.check p076) 0 32 = true :=
  @audit_join _ 0 16 16 p076CheckedAt0 p076CheckedAt16

private theorem p076CheckedAt32Size32 : audit (ShapeBank.check p076) 32 32 = true :=
  @audit_join _ 32 16 16 p076CheckedAt32 p076CheckedAt48

private theorem p076CheckedAt64Size32 : audit (ShapeBank.check p076) 64 32 = true :=
  @audit_join _ 64 16 16 p076CheckedAt64 p076CheckedAt80

private theorem p076CheckedAt96Size32 : audit (ShapeBank.check p076) 96 32 = true :=
  @audit_join _ 96 16 16 p076CheckedAt96 p076CheckedAt112

private theorem p076CheckedAt128Size32 : audit (ShapeBank.check p076) 128 32 = true :=
  @audit_join _ 128 16 16 p076CheckedAt128 p076CheckedAt144

private theorem p076CheckedAt160Size32 : audit (ShapeBank.check p076) 160 32 = true :=
  @audit_join _ 160 16 16 p076CheckedAt160 p076CheckedAt176

private theorem p076CheckedAt192Size32 : audit (ShapeBank.check p076) 192 32 = true :=
  @audit_join _ 192 16 16 p076CheckedAt192 p076CheckedAt208

private theorem p076CheckedAt224Size32 : audit (ShapeBank.check p076) 224 32 = true :=
  @audit_join _ 224 16 16 p076CheckedAt224 p076CheckedAt240

private theorem p076CheckedAt0Size64 : audit (ShapeBank.check p076) 0 64 = true :=
  @audit_join _ 0 32 32 p076CheckedAt0Size32 p076CheckedAt32Size32

private theorem p076CheckedAt64Size64 : audit (ShapeBank.check p076) 64 64 = true :=
  @audit_join _ 64 32 32 p076CheckedAt64Size32 p076CheckedAt96Size32

private theorem p076CheckedAt128Size64 : audit (ShapeBank.check p076) 128 64 = true :=
  @audit_join _ 128 32 32 p076CheckedAt128Size32 p076CheckedAt160Size32

private theorem p076CheckedAt192Size64 : audit (ShapeBank.check p076) 192 64 = true :=
  @audit_join _ 192 32 32 p076CheckedAt192Size32 p076CheckedAt224Size32

private theorem p076CheckedAt0Size128 : audit (ShapeBank.check p076) 0 128 = true :=
  @audit_join _ 0 64 64 p076CheckedAt0Size64 p076CheckedAt64Size64

private theorem p076CheckedAt128Size128 : audit (ShapeBank.check p076) 128 128 = true :=
  @audit_join _ 128 64 64 p076CheckedAt128Size64 p076CheckedAt192Size64

private theorem p076CheckedAt0Size256 : audit (ShapeBank.check p076) 0 256 = true :=
  @audit_join _ 0 128 128 p076CheckedAt0Size128 p076CheckedAt128Size128

theorem p076Checked : ShapeBank.Valid p076 256 :=
  fun i hi => audit_at p076CheckedAt0Size256 (Nat.zero_le i) hi

end Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskReplay.ShapeTables

end

section

namespace Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskReplay.ShapeTables

set_option maxRecDepth 65536
set_option maxHeartbeats 0

private theorem p077CheckedAt0 : audit (ShapeBank.check p077) 0 16 = true := by decide +kernel

private theorem p077CheckedAt16 : audit (ShapeBank.check p077) 16 16 = true := by decide +kernel

private theorem p077CheckedAt32 : audit (ShapeBank.check p077) 32 16 = true := by decide +kernel

private theorem p077CheckedAt48 : audit (ShapeBank.check p077) 48 16 = true := by decide +kernel

private theorem p077CheckedAt64 : audit (ShapeBank.check p077) 64 16 = true := by decide +kernel

private theorem p077CheckedAt80 : audit (ShapeBank.check p077) 80 16 = true := by decide +kernel

private theorem p077CheckedAt96 : audit (ShapeBank.check p077) 96 16 = true := by decide +kernel

private theorem p077CheckedAt112 : audit (ShapeBank.check p077) 112 16 = true := by decide +kernel

private theorem p077CheckedAt128 : audit (ShapeBank.check p077) 128 16 = true := by decide +kernel

private theorem p077CheckedAt144 : audit (ShapeBank.check p077) 144 16 = true := by decide +kernel

private theorem p077CheckedAt160 : audit (ShapeBank.check p077) 160 16 = true := by decide +kernel

private theorem p077CheckedAt176 : audit (ShapeBank.check p077) 176 16 = true := by decide +kernel

private theorem p077CheckedAt192 : audit (ShapeBank.check p077) 192 16 = true := by decide +kernel

private theorem p077CheckedAt208 : audit (ShapeBank.check p077) 208 16 = true := by decide +kernel

private theorem p077CheckedAt224 : audit (ShapeBank.check p077) 224 16 = true := by decide +kernel

private theorem p077CheckedAt240 : audit (ShapeBank.check p077) 240 16 = true := by decide +kernel

private theorem p077CheckedAt0Size32 : audit (ShapeBank.check p077) 0 32 = true :=
  @audit_join _ 0 16 16 p077CheckedAt0 p077CheckedAt16

private theorem p077CheckedAt32Size32 : audit (ShapeBank.check p077) 32 32 = true :=
  @audit_join _ 32 16 16 p077CheckedAt32 p077CheckedAt48

private theorem p077CheckedAt64Size32 : audit (ShapeBank.check p077) 64 32 = true :=
  @audit_join _ 64 16 16 p077CheckedAt64 p077CheckedAt80

private theorem p077CheckedAt96Size32 : audit (ShapeBank.check p077) 96 32 = true :=
  @audit_join _ 96 16 16 p077CheckedAt96 p077CheckedAt112

private theorem p077CheckedAt128Size32 : audit (ShapeBank.check p077) 128 32 = true :=
  @audit_join _ 128 16 16 p077CheckedAt128 p077CheckedAt144

private theorem p077CheckedAt160Size32 : audit (ShapeBank.check p077) 160 32 = true :=
  @audit_join _ 160 16 16 p077CheckedAt160 p077CheckedAt176

private theorem p077CheckedAt192Size32 : audit (ShapeBank.check p077) 192 32 = true :=
  @audit_join _ 192 16 16 p077CheckedAt192 p077CheckedAt208

private theorem p077CheckedAt224Size32 : audit (ShapeBank.check p077) 224 32 = true :=
  @audit_join _ 224 16 16 p077CheckedAt224 p077CheckedAt240

private theorem p077CheckedAt0Size64 : audit (ShapeBank.check p077) 0 64 = true :=
  @audit_join _ 0 32 32 p077CheckedAt0Size32 p077CheckedAt32Size32

private theorem p077CheckedAt64Size64 : audit (ShapeBank.check p077) 64 64 = true :=
  @audit_join _ 64 32 32 p077CheckedAt64Size32 p077CheckedAt96Size32

private theorem p077CheckedAt128Size64 : audit (ShapeBank.check p077) 128 64 = true :=
  @audit_join _ 128 32 32 p077CheckedAt128Size32 p077CheckedAt160Size32

private theorem p077CheckedAt192Size64 : audit (ShapeBank.check p077) 192 64 = true :=
  @audit_join _ 192 32 32 p077CheckedAt192Size32 p077CheckedAt224Size32

private theorem p077CheckedAt0Size128 : audit (ShapeBank.check p077) 0 128 = true :=
  @audit_join _ 0 64 64 p077CheckedAt0Size64 p077CheckedAt64Size64

private theorem p077CheckedAt128Size128 : audit (ShapeBank.check p077) 128 128 = true :=
  @audit_join _ 128 64 64 p077CheckedAt128Size64 p077CheckedAt192Size64

private theorem p077CheckedAt0Size256 : audit (ShapeBank.check p077) 0 256 = true :=
  @audit_join _ 0 128 128 p077CheckedAt0Size128 p077CheckedAt128Size128

theorem p077Checked : ShapeBank.Valid p077 256 :=
  fun i hi => audit_at p077CheckedAt0Size256 (Nat.zero_le i) hi

end Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskReplay.ShapeTables

end

section

namespace Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskReplay.ShapeTables

set_option maxRecDepth 65536
set_option maxHeartbeats 0

private theorem p078CheckedAt0 : audit (ShapeBank.check p078) 0 16 = true := by decide +kernel

private theorem p078CheckedAt16 : audit (ShapeBank.check p078) 16 16 = true := by decide +kernel

private theorem p078CheckedAt32 : audit (ShapeBank.check p078) 32 16 = true := by decide +kernel

private theorem p078CheckedAt48 : audit (ShapeBank.check p078) 48 16 = true := by decide +kernel

private theorem p078CheckedAt64 : audit (ShapeBank.check p078) 64 16 = true := by decide +kernel

private theorem p078CheckedAt80 : audit (ShapeBank.check p078) 80 16 = true := by decide +kernel

private theorem p078CheckedAt96 : audit (ShapeBank.check p078) 96 16 = true := by decide +kernel

private theorem p078CheckedAt112 : audit (ShapeBank.check p078) 112 16 = true := by decide +kernel

private theorem p078CheckedAt128 : audit (ShapeBank.check p078) 128 16 = true := by decide +kernel

private theorem p078CheckedAt144 : audit (ShapeBank.check p078) 144 16 = true := by decide +kernel

private theorem p078CheckedAt160 : audit (ShapeBank.check p078) 160 16 = true := by decide +kernel

private theorem p078CheckedAt176 : audit (ShapeBank.check p078) 176 16 = true := by decide +kernel

private theorem p078CheckedAt192 : audit (ShapeBank.check p078) 192 16 = true := by decide +kernel

private theorem p078CheckedAt208 : audit (ShapeBank.check p078) 208 16 = true := by decide +kernel

private theorem p078CheckedAt224 : audit (ShapeBank.check p078) 224 16 = true := by decide +kernel

private theorem p078CheckedAt240 : audit (ShapeBank.check p078) 240 16 = true := by decide +kernel

private theorem p078CheckedAt0Size32 : audit (ShapeBank.check p078) 0 32 = true :=
  @audit_join _ 0 16 16 p078CheckedAt0 p078CheckedAt16

private theorem p078CheckedAt32Size32 : audit (ShapeBank.check p078) 32 32 = true :=
  @audit_join _ 32 16 16 p078CheckedAt32 p078CheckedAt48

private theorem p078CheckedAt64Size32 : audit (ShapeBank.check p078) 64 32 = true :=
  @audit_join _ 64 16 16 p078CheckedAt64 p078CheckedAt80

private theorem p078CheckedAt96Size32 : audit (ShapeBank.check p078) 96 32 = true :=
  @audit_join _ 96 16 16 p078CheckedAt96 p078CheckedAt112

private theorem p078CheckedAt128Size32 : audit (ShapeBank.check p078) 128 32 = true :=
  @audit_join _ 128 16 16 p078CheckedAt128 p078CheckedAt144

private theorem p078CheckedAt160Size32 : audit (ShapeBank.check p078) 160 32 = true :=
  @audit_join _ 160 16 16 p078CheckedAt160 p078CheckedAt176

private theorem p078CheckedAt192Size32 : audit (ShapeBank.check p078) 192 32 = true :=
  @audit_join _ 192 16 16 p078CheckedAt192 p078CheckedAt208

private theorem p078CheckedAt224Size32 : audit (ShapeBank.check p078) 224 32 = true :=
  @audit_join _ 224 16 16 p078CheckedAt224 p078CheckedAt240

private theorem p078CheckedAt0Size64 : audit (ShapeBank.check p078) 0 64 = true :=
  @audit_join _ 0 32 32 p078CheckedAt0Size32 p078CheckedAt32Size32

private theorem p078CheckedAt64Size64 : audit (ShapeBank.check p078) 64 64 = true :=
  @audit_join _ 64 32 32 p078CheckedAt64Size32 p078CheckedAt96Size32

private theorem p078CheckedAt128Size64 : audit (ShapeBank.check p078) 128 64 = true :=
  @audit_join _ 128 32 32 p078CheckedAt128Size32 p078CheckedAt160Size32

private theorem p078CheckedAt192Size64 : audit (ShapeBank.check p078) 192 64 = true :=
  @audit_join _ 192 32 32 p078CheckedAt192Size32 p078CheckedAt224Size32

private theorem p078CheckedAt0Size128 : audit (ShapeBank.check p078) 0 128 = true :=
  @audit_join _ 0 64 64 p078CheckedAt0Size64 p078CheckedAt64Size64

private theorem p078CheckedAt128Size128 : audit (ShapeBank.check p078) 128 128 = true :=
  @audit_join _ 128 64 64 p078CheckedAt128Size64 p078CheckedAt192Size64

private theorem p078CheckedAt0Size256 : audit (ShapeBank.check p078) 0 256 = true :=
  @audit_join _ 0 128 128 p078CheckedAt0Size128 p078CheckedAt128Size128

theorem p078Checked : ShapeBank.Valid p078 256 :=
  fun i hi => audit_at p078CheckedAt0Size256 (Nat.zero_le i) hi

end Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskReplay.ShapeTables

end

section

namespace Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskReplay.ShapeTables

set_option maxRecDepth 65536
set_option maxHeartbeats 0

private theorem p079CheckedAt0 : audit (ShapeBank.check p079) 0 16 = true := by decide +kernel

private theorem p079CheckedAt16 : audit (ShapeBank.check p079) 16 16 = true := by decide +kernel

private theorem p079CheckedAt32 : audit (ShapeBank.check p079) 32 16 = true := by decide +kernel

private theorem p079CheckedAt48 : audit (ShapeBank.check p079) 48 16 = true := by decide +kernel

private theorem p079CheckedAt64 : audit (ShapeBank.check p079) 64 16 = true := by decide +kernel

private theorem p079CheckedAt80 : audit (ShapeBank.check p079) 80 16 = true := by decide +kernel

private theorem p079CheckedAt96 : audit (ShapeBank.check p079) 96 16 = true := by decide +kernel

private theorem p079CheckedAt112 : audit (ShapeBank.check p079) 112 16 = true := by decide +kernel

private theorem p079CheckedAt128 : audit (ShapeBank.check p079) 128 16 = true := by decide +kernel

private theorem p079CheckedAt144 : audit (ShapeBank.check p079) 144 16 = true := by decide +kernel

private theorem p079CheckedAt160 : audit (ShapeBank.check p079) 160 16 = true := by decide +kernel

private theorem p079CheckedAt176 : audit (ShapeBank.check p079) 176 16 = true := by decide +kernel

private theorem p079CheckedAt192 : audit (ShapeBank.check p079) 192 16 = true := by decide +kernel

private theorem p079CheckedAt208 : audit (ShapeBank.check p079) 208 16 = true := by decide +kernel

private theorem p079CheckedAt224 : audit (ShapeBank.check p079) 224 16 = true := by decide +kernel

private theorem p079CheckedAt240 : audit (ShapeBank.check p079) 240 16 = true := by decide +kernel

private theorem p079CheckedAt0Size32 : audit (ShapeBank.check p079) 0 32 = true :=
  @audit_join _ 0 16 16 p079CheckedAt0 p079CheckedAt16

private theorem p079CheckedAt32Size32 : audit (ShapeBank.check p079) 32 32 = true :=
  @audit_join _ 32 16 16 p079CheckedAt32 p079CheckedAt48

private theorem p079CheckedAt64Size32 : audit (ShapeBank.check p079) 64 32 = true :=
  @audit_join _ 64 16 16 p079CheckedAt64 p079CheckedAt80

private theorem p079CheckedAt96Size32 : audit (ShapeBank.check p079) 96 32 = true :=
  @audit_join _ 96 16 16 p079CheckedAt96 p079CheckedAt112

private theorem p079CheckedAt128Size32 : audit (ShapeBank.check p079) 128 32 = true :=
  @audit_join _ 128 16 16 p079CheckedAt128 p079CheckedAt144

private theorem p079CheckedAt160Size32 : audit (ShapeBank.check p079) 160 32 = true :=
  @audit_join _ 160 16 16 p079CheckedAt160 p079CheckedAt176

private theorem p079CheckedAt192Size32 : audit (ShapeBank.check p079) 192 32 = true :=
  @audit_join _ 192 16 16 p079CheckedAt192 p079CheckedAt208

private theorem p079CheckedAt224Size32 : audit (ShapeBank.check p079) 224 32 = true :=
  @audit_join _ 224 16 16 p079CheckedAt224 p079CheckedAt240

private theorem p079CheckedAt0Size64 : audit (ShapeBank.check p079) 0 64 = true :=
  @audit_join _ 0 32 32 p079CheckedAt0Size32 p079CheckedAt32Size32

private theorem p079CheckedAt64Size64 : audit (ShapeBank.check p079) 64 64 = true :=
  @audit_join _ 64 32 32 p079CheckedAt64Size32 p079CheckedAt96Size32

private theorem p079CheckedAt128Size64 : audit (ShapeBank.check p079) 128 64 = true :=
  @audit_join _ 128 32 32 p079CheckedAt128Size32 p079CheckedAt160Size32

private theorem p079CheckedAt192Size64 : audit (ShapeBank.check p079) 192 64 = true :=
  @audit_join _ 192 32 32 p079CheckedAt192Size32 p079CheckedAt224Size32

private theorem p079CheckedAt0Size128 : audit (ShapeBank.check p079) 0 128 = true :=
  @audit_join _ 0 64 64 p079CheckedAt0Size64 p079CheckedAt64Size64

private theorem p079CheckedAt128Size128 : audit (ShapeBank.check p079) 128 128 = true :=
  @audit_join _ 128 64 64 p079CheckedAt128Size64 p079CheckedAt192Size64

private theorem p079CheckedAt0Size256 : audit (ShapeBank.check p079) 0 256 = true :=
  @audit_join _ 0 128 128 p079CheckedAt0Size128 p079CheckedAt128Size128

theorem p079Checked : ShapeBank.Valid p079 256 :=
  fun i hi => audit_at p079CheckedAt0Size256 (Nat.zero_le i) hi

end Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskReplay.ShapeTables

end
