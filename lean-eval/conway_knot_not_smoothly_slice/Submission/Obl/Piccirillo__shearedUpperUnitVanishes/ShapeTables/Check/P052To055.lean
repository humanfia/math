-- Adapted from LOT o145, 15bdda61 at 15bdda615153, Submission/Obl/Piccirillo__shearedGridReducedLeeRank/ShapeTables/Check/P052To055.lean.
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskShapeBank
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.ShapeTables.Data.P052To055

section

namespace Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskReplay.ShapeTables

set_option maxRecDepth 65536
set_option maxHeartbeats 0

private theorem p052CheckedAt0 : audit (ShapeBank.check p052) 0 16 = true := by decide +kernel

private theorem p052CheckedAt16 : audit (ShapeBank.check p052) 16 16 = true := by decide +kernel

private theorem p052CheckedAt32 : audit (ShapeBank.check p052) 32 16 = true := by decide +kernel

private theorem p052CheckedAt48 : audit (ShapeBank.check p052) 48 16 = true := by decide +kernel

private theorem p052CheckedAt64 : audit (ShapeBank.check p052) 64 16 = true := by decide +kernel

private theorem p052CheckedAt80 : audit (ShapeBank.check p052) 80 16 = true := by decide +kernel

private theorem p052CheckedAt96 : audit (ShapeBank.check p052) 96 16 = true := by decide +kernel

private theorem p052CheckedAt112 : audit (ShapeBank.check p052) 112 16 = true := by decide +kernel

private theorem p052CheckedAt128 : audit (ShapeBank.check p052) 128 16 = true := by decide +kernel

private theorem p052CheckedAt144 : audit (ShapeBank.check p052) 144 16 = true := by decide +kernel

private theorem p052CheckedAt160 : audit (ShapeBank.check p052) 160 16 = true := by decide +kernel

private theorem p052CheckedAt176 : audit (ShapeBank.check p052) 176 16 = true := by decide +kernel

private theorem p052CheckedAt192 : audit (ShapeBank.check p052) 192 16 = true := by decide +kernel

private theorem p052CheckedAt208 : audit (ShapeBank.check p052) 208 16 = true := by decide +kernel

private theorem p052CheckedAt224 : audit (ShapeBank.check p052) 224 16 = true := by decide +kernel

private theorem p052CheckedAt240 : audit (ShapeBank.check p052) 240 16 = true := by decide +kernel

private theorem p052CheckedAt0Size32 : audit (ShapeBank.check p052) 0 32 = true :=
  @audit_join _ 0 16 16 p052CheckedAt0 p052CheckedAt16

private theorem p052CheckedAt32Size32 : audit (ShapeBank.check p052) 32 32 = true :=
  @audit_join _ 32 16 16 p052CheckedAt32 p052CheckedAt48

private theorem p052CheckedAt64Size32 : audit (ShapeBank.check p052) 64 32 = true :=
  @audit_join _ 64 16 16 p052CheckedAt64 p052CheckedAt80

private theorem p052CheckedAt96Size32 : audit (ShapeBank.check p052) 96 32 = true :=
  @audit_join _ 96 16 16 p052CheckedAt96 p052CheckedAt112

private theorem p052CheckedAt128Size32 : audit (ShapeBank.check p052) 128 32 = true :=
  @audit_join _ 128 16 16 p052CheckedAt128 p052CheckedAt144

private theorem p052CheckedAt160Size32 : audit (ShapeBank.check p052) 160 32 = true :=
  @audit_join _ 160 16 16 p052CheckedAt160 p052CheckedAt176

private theorem p052CheckedAt192Size32 : audit (ShapeBank.check p052) 192 32 = true :=
  @audit_join _ 192 16 16 p052CheckedAt192 p052CheckedAt208

private theorem p052CheckedAt224Size32 : audit (ShapeBank.check p052) 224 32 = true :=
  @audit_join _ 224 16 16 p052CheckedAt224 p052CheckedAt240

private theorem p052CheckedAt0Size64 : audit (ShapeBank.check p052) 0 64 = true :=
  @audit_join _ 0 32 32 p052CheckedAt0Size32 p052CheckedAt32Size32

private theorem p052CheckedAt64Size64 : audit (ShapeBank.check p052) 64 64 = true :=
  @audit_join _ 64 32 32 p052CheckedAt64Size32 p052CheckedAt96Size32

private theorem p052CheckedAt128Size64 : audit (ShapeBank.check p052) 128 64 = true :=
  @audit_join _ 128 32 32 p052CheckedAt128Size32 p052CheckedAt160Size32

private theorem p052CheckedAt192Size64 : audit (ShapeBank.check p052) 192 64 = true :=
  @audit_join _ 192 32 32 p052CheckedAt192Size32 p052CheckedAt224Size32

private theorem p052CheckedAt0Size128 : audit (ShapeBank.check p052) 0 128 = true :=
  @audit_join _ 0 64 64 p052CheckedAt0Size64 p052CheckedAt64Size64

private theorem p052CheckedAt128Size128 : audit (ShapeBank.check p052) 128 128 = true :=
  @audit_join _ 128 64 64 p052CheckedAt128Size64 p052CheckedAt192Size64

private theorem p052CheckedAt0Size256 : audit (ShapeBank.check p052) 0 256 = true :=
  @audit_join _ 0 128 128 p052CheckedAt0Size128 p052CheckedAt128Size128

theorem p052Checked : ShapeBank.Valid p052 256 :=
  fun i hi => audit_at p052CheckedAt0Size256 (Nat.zero_le i) hi

end Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskReplay.ShapeTables

end

section

namespace Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskReplay.ShapeTables

set_option maxRecDepth 65536
set_option maxHeartbeats 0

private theorem p053CheckedAt0 : audit (ShapeBank.check p053) 0 16 = true := by decide +kernel

private theorem p053CheckedAt16 : audit (ShapeBank.check p053) 16 16 = true := by decide +kernel

private theorem p053CheckedAt32 : audit (ShapeBank.check p053) 32 16 = true := by decide +kernel

private theorem p053CheckedAt48 : audit (ShapeBank.check p053) 48 16 = true := by decide +kernel

private theorem p053CheckedAt64 : audit (ShapeBank.check p053) 64 16 = true := by decide +kernel

private theorem p053CheckedAt80 : audit (ShapeBank.check p053) 80 16 = true := by decide +kernel

private theorem p053CheckedAt96 : audit (ShapeBank.check p053) 96 16 = true := by decide +kernel

private theorem p053CheckedAt112 : audit (ShapeBank.check p053) 112 16 = true := by decide +kernel

private theorem p053CheckedAt128 : audit (ShapeBank.check p053) 128 16 = true := by decide +kernel

private theorem p053CheckedAt144 : audit (ShapeBank.check p053) 144 16 = true := by decide +kernel

private theorem p053CheckedAt160 : audit (ShapeBank.check p053) 160 16 = true := by decide +kernel

private theorem p053CheckedAt176 : audit (ShapeBank.check p053) 176 16 = true := by decide +kernel

private theorem p053CheckedAt192 : audit (ShapeBank.check p053) 192 16 = true := by decide +kernel

private theorem p053CheckedAt208 : audit (ShapeBank.check p053) 208 16 = true := by decide +kernel

private theorem p053CheckedAt224 : audit (ShapeBank.check p053) 224 16 = true := by decide +kernel

private theorem p053CheckedAt240 : audit (ShapeBank.check p053) 240 16 = true := by decide +kernel

private theorem p053CheckedAt0Size32 : audit (ShapeBank.check p053) 0 32 = true :=
  @audit_join _ 0 16 16 p053CheckedAt0 p053CheckedAt16

private theorem p053CheckedAt32Size32 : audit (ShapeBank.check p053) 32 32 = true :=
  @audit_join _ 32 16 16 p053CheckedAt32 p053CheckedAt48

private theorem p053CheckedAt64Size32 : audit (ShapeBank.check p053) 64 32 = true :=
  @audit_join _ 64 16 16 p053CheckedAt64 p053CheckedAt80

private theorem p053CheckedAt96Size32 : audit (ShapeBank.check p053) 96 32 = true :=
  @audit_join _ 96 16 16 p053CheckedAt96 p053CheckedAt112

private theorem p053CheckedAt128Size32 : audit (ShapeBank.check p053) 128 32 = true :=
  @audit_join _ 128 16 16 p053CheckedAt128 p053CheckedAt144

private theorem p053CheckedAt160Size32 : audit (ShapeBank.check p053) 160 32 = true :=
  @audit_join _ 160 16 16 p053CheckedAt160 p053CheckedAt176

private theorem p053CheckedAt192Size32 : audit (ShapeBank.check p053) 192 32 = true :=
  @audit_join _ 192 16 16 p053CheckedAt192 p053CheckedAt208

private theorem p053CheckedAt224Size32 : audit (ShapeBank.check p053) 224 32 = true :=
  @audit_join _ 224 16 16 p053CheckedAt224 p053CheckedAt240

private theorem p053CheckedAt0Size64 : audit (ShapeBank.check p053) 0 64 = true :=
  @audit_join _ 0 32 32 p053CheckedAt0Size32 p053CheckedAt32Size32

private theorem p053CheckedAt64Size64 : audit (ShapeBank.check p053) 64 64 = true :=
  @audit_join _ 64 32 32 p053CheckedAt64Size32 p053CheckedAt96Size32

private theorem p053CheckedAt128Size64 : audit (ShapeBank.check p053) 128 64 = true :=
  @audit_join _ 128 32 32 p053CheckedAt128Size32 p053CheckedAt160Size32

private theorem p053CheckedAt192Size64 : audit (ShapeBank.check p053) 192 64 = true :=
  @audit_join _ 192 32 32 p053CheckedAt192Size32 p053CheckedAt224Size32

private theorem p053CheckedAt0Size128 : audit (ShapeBank.check p053) 0 128 = true :=
  @audit_join _ 0 64 64 p053CheckedAt0Size64 p053CheckedAt64Size64

private theorem p053CheckedAt128Size128 : audit (ShapeBank.check p053) 128 128 = true :=
  @audit_join _ 128 64 64 p053CheckedAt128Size64 p053CheckedAt192Size64

private theorem p053CheckedAt0Size256 : audit (ShapeBank.check p053) 0 256 = true :=
  @audit_join _ 0 128 128 p053CheckedAt0Size128 p053CheckedAt128Size128

theorem p053Checked : ShapeBank.Valid p053 256 :=
  fun i hi => audit_at p053CheckedAt0Size256 (Nat.zero_le i) hi

end Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskReplay.ShapeTables

end

section

namespace Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskReplay.ShapeTables

set_option maxRecDepth 65536
set_option maxHeartbeats 0

private theorem p054CheckedAt0 : audit (ShapeBank.check p054) 0 16 = true := by decide +kernel

private theorem p054CheckedAt16 : audit (ShapeBank.check p054) 16 16 = true := by decide +kernel

private theorem p054CheckedAt32 : audit (ShapeBank.check p054) 32 16 = true := by decide +kernel

private theorem p054CheckedAt48 : audit (ShapeBank.check p054) 48 16 = true := by decide +kernel

private theorem p054CheckedAt64 : audit (ShapeBank.check p054) 64 16 = true := by decide +kernel

private theorem p054CheckedAt80 : audit (ShapeBank.check p054) 80 16 = true := by decide +kernel

private theorem p054CheckedAt96 : audit (ShapeBank.check p054) 96 16 = true := by decide +kernel

private theorem p054CheckedAt112 : audit (ShapeBank.check p054) 112 16 = true := by decide +kernel

private theorem p054CheckedAt128 : audit (ShapeBank.check p054) 128 16 = true := by decide +kernel

private theorem p054CheckedAt144 : audit (ShapeBank.check p054) 144 16 = true := by decide +kernel

private theorem p054CheckedAt160 : audit (ShapeBank.check p054) 160 16 = true := by decide +kernel

private theorem p054CheckedAt176 : audit (ShapeBank.check p054) 176 16 = true := by decide +kernel

private theorem p054CheckedAt192 : audit (ShapeBank.check p054) 192 16 = true := by decide +kernel

private theorem p054CheckedAt208 : audit (ShapeBank.check p054) 208 16 = true := by decide +kernel

private theorem p054CheckedAt224 : audit (ShapeBank.check p054) 224 16 = true := by decide +kernel

private theorem p054CheckedAt240 : audit (ShapeBank.check p054) 240 16 = true := by decide +kernel

private theorem p054CheckedAt0Size32 : audit (ShapeBank.check p054) 0 32 = true :=
  @audit_join _ 0 16 16 p054CheckedAt0 p054CheckedAt16

private theorem p054CheckedAt32Size32 : audit (ShapeBank.check p054) 32 32 = true :=
  @audit_join _ 32 16 16 p054CheckedAt32 p054CheckedAt48

private theorem p054CheckedAt64Size32 : audit (ShapeBank.check p054) 64 32 = true :=
  @audit_join _ 64 16 16 p054CheckedAt64 p054CheckedAt80

private theorem p054CheckedAt96Size32 : audit (ShapeBank.check p054) 96 32 = true :=
  @audit_join _ 96 16 16 p054CheckedAt96 p054CheckedAt112

private theorem p054CheckedAt128Size32 : audit (ShapeBank.check p054) 128 32 = true :=
  @audit_join _ 128 16 16 p054CheckedAt128 p054CheckedAt144

private theorem p054CheckedAt160Size32 : audit (ShapeBank.check p054) 160 32 = true :=
  @audit_join _ 160 16 16 p054CheckedAt160 p054CheckedAt176

private theorem p054CheckedAt192Size32 : audit (ShapeBank.check p054) 192 32 = true :=
  @audit_join _ 192 16 16 p054CheckedAt192 p054CheckedAt208

private theorem p054CheckedAt224Size32 : audit (ShapeBank.check p054) 224 32 = true :=
  @audit_join _ 224 16 16 p054CheckedAt224 p054CheckedAt240

private theorem p054CheckedAt0Size64 : audit (ShapeBank.check p054) 0 64 = true :=
  @audit_join _ 0 32 32 p054CheckedAt0Size32 p054CheckedAt32Size32

private theorem p054CheckedAt64Size64 : audit (ShapeBank.check p054) 64 64 = true :=
  @audit_join _ 64 32 32 p054CheckedAt64Size32 p054CheckedAt96Size32

private theorem p054CheckedAt128Size64 : audit (ShapeBank.check p054) 128 64 = true :=
  @audit_join _ 128 32 32 p054CheckedAt128Size32 p054CheckedAt160Size32

private theorem p054CheckedAt192Size64 : audit (ShapeBank.check p054) 192 64 = true :=
  @audit_join _ 192 32 32 p054CheckedAt192Size32 p054CheckedAt224Size32

private theorem p054CheckedAt0Size128 : audit (ShapeBank.check p054) 0 128 = true :=
  @audit_join _ 0 64 64 p054CheckedAt0Size64 p054CheckedAt64Size64

private theorem p054CheckedAt128Size128 : audit (ShapeBank.check p054) 128 128 = true :=
  @audit_join _ 128 64 64 p054CheckedAt128Size64 p054CheckedAt192Size64

private theorem p054CheckedAt0Size256 : audit (ShapeBank.check p054) 0 256 = true :=
  @audit_join _ 0 128 128 p054CheckedAt0Size128 p054CheckedAt128Size128

theorem p054Checked : ShapeBank.Valid p054 256 :=
  fun i hi => audit_at p054CheckedAt0Size256 (Nat.zero_le i) hi

end Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskReplay.ShapeTables

end

section

namespace Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskReplay.ShapeTables

set_option maxRecDepth 65536
set_option maxHeartbeats 0

private theorem p055CheckedAt0 : audit (ShapeBank.check p055) 0 16 = true := by decide +kernel

private theorem p055CheckedAt16 : audit (ShapeBank.check p055) 16 16 = true := by decide +kernel

private theorem p055CheckedAt32 : audit (ShapeBank.check p055) 32 16 = true := by decide +kernel

private theorem p055CheckedAt48 : audit (ShapeBank.check p055) 48 16 = true := by decide +kernel

private theorem p055CheckedAt64 : audit (ShapeBank.check p055) 64 16 = true := by decide +kernel

private theorem p055CheckedAt80 : audit (ShapeBank.check p055) 80 16 = true := by decide +kernel

private theorem p055CheckedAt96 : audit (ShapeBank.check p055) 96 16 = true := by decide +kernel

private theorem p055CheckedAt112 : audit (ShapeBank.check p055) 112 16 = true := by decide +kernel

private theorem p055CheckedAt128 : audit (ShapeBank.check p055) 128 16 = true := by decide +kernel

private theorem p055CheckedAt144 : audit (ShapeBank.check p055) 144 16 = true := by decide +kernel

private theorem p055CheckedAt160 : audit (ShapeBank.check p055) 160 16 = true := by decide +kernel

private theorem p055CheckedAt176 : audit (ShapeBank.check p055) 176 16 = true := by decide +kernel

private theorem p055CheckedAt192 : audit (ShapeBank.check p055) 192 16 = true := by decide +kernel

private theorem p055CheckedAt208 : audit (ShapeBank.check p055) 208 16 = true := by decide +kernel

private theorem p055CheckedAt224 : audit (ShapeBank.check p055) 224 16 = true := by decide +kernel

private theorem p055CheckedAt240 : audit (ShapeBank.check p055) 240 16 = true := by decide +kernel

private theorem p055CheckedAt0Size32 : audit (ShapeBank.check p055) 0 32 = true :=
  @audit_join _ 0 16 16 p055CheckedAt0 p055CheckedAt16

private theorem p055CheckedAt32Size32 : audit (ShapeBank.check p055) 32 32 = true :=
  @audit_join _ 32 16 16 p055CheckedAt32 p055CheckedAt48

private theorem p055CheckedAt64Size32 : audit (ShapeBank.check p055) 64 32 = true :=
  @audit_join _ 64 16 16 p055CheckedAt64 p055CheckedAt80

private theorem p055CheckedAt96Size32 : audit (ShapeBank.check p055) 96 32 = true :=
  @audit_join _ 96 16 16 p055CheckedAt96 p055CheckedAt112

private theorem p055CheckedAt128Size32 : audit (ShapeBank.check p055) 128 32 = true :=
  @audit_join _ 128 16 16 p055CheckedAt128 p055CheckedAt144

private theorem p055CheckedAt160Size32 : audit (ShapeBank.check p055) 160 32 = true :=
  @audit_join _ 160 16 16 p055CheckedAt160 p055CheckedAt176

private theorem p055CheckedAt192Size32 : audit (ShapeBank.check p055) 192 32 = true :=
  @audit_join _ 192 16 16 p055CheckedAt192 p055CheckedAt208

private theorem p055CheckedAt224Size32 : audit (ShapeBank.check p055) 224 32 = true :=
  @audit_join _ 224 16 16 p055CheckedAt224 p055CheckedAt240

private theorem p055CheckedAt0Size64 : audit (ShapeBank.check p055) 0 64 = true :=
  @audit_join _ 0 32 32 p055CheckedAt0Size32 p055CheckedAt32Size32

private theorem p055CheckedAt64Size64 : audit (ShapeBank.check p055) 64 64 = true :=
  @audit_join _ 64 32 32 p055CheckedAt64Size32 p055CheckedAt96Size32

private theorem p055CheckedAt128Size64 : audit (ShapeBank.check p055) 128 64 = true :=
  @audit_join _ 128 32 32 p055CheckedAt128Size32 p055CheckedAt160Size32

private theorem p055CheckedAt192Size64 : audit (ShapeBank.check p055) 192 64 = true :=
  @audit_join _ 192 32 32 p055CheckedAt192Size32 p055CheckedAt224Size32

private theorem p055CheckedAt0Size128 : audit (ShapeBank.check p055) 0 128 = true :=
  @audit_join _ 0 64 64 p055CheckedAt0Size64 p055CheckedAt64Size64

private theorem p055CheckedAt128Size128 : audit (ShapeBank.check p055) 128 128 = true :=
  @audit_join _ 128 64 64 p055CheckedAt128Size64 p055CheckedAt192Size64

private theorem p055CheckedAt0Size256 : audit (ShapeBank.check p055) 0 256 = true :=
  @audit_join _ 0 128 128 p055CheckedAt0Size128 p055CheckedAt128Size128

theorem p055Checked : ShapeBank.Valid p055 256 :=
  fun i hi => audit_at p055CheckedAt0Size256 (Nat.zero_le i) hi

end Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskReplay.ShapeTables

end
