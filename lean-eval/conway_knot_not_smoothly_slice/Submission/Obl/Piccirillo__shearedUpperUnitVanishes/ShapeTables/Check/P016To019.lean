-- Adapted from LOT o145, 15bdda61 at 15bdda615153, Submission/Obl/Piccirillo__shearedGridReducedLeeRank/ShapeTables/Check/P016To019.lean.
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskShapeBank
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.ShapeTables.Data.P016To019

section

namespace Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskReplay.ShapeTables

set_option maxRecDepth 65536
set_option maxHeartbeats 0

private theorem p016CheckedAt0 : audit (ShapeBank.check p016) 0 16 = true := by decide +kernel

private theorem p016CheckedAt16 : audit (ShapeBank.check p016) 16 16 = true := by decide +kernel

private theorem p016CheckedAt32 : audit (ShapeBank.check p016) 32 16 = true := by decide +kernel

private theorem p016CheckedAt48 : audit (ShapeBank.check p016) 48 16 = true := by decide +kernel

private theorem p016CheckedAt64 : audit (ShapeBank.check p016) 64 16 = true := by decide +kernel

private theorem p016CheckedAt80 : audit (ShapeBank.check p016) 80 16 = true := by decide +kernel

private theorem p016CheckedAt96 : audit (ShapeBank.check p016) 96 16 = true := by decide +kernel

private theorem p016CheckedAt112 : audit (ShapeBank.check p016) 112 16 = true := by decide +kernel

private theorem p016CheckedAt128 : audit (ShapeBank.check p016) 128 16 = true := by decide +kernel

private theorem p016CheckedAt144 : audit (ShapeBank.check p016) 144 16 = true := by decide +kernel

private theorem p016CheckedAt160 : audit (ShapeBank.check p016) 160 16 = true := by decide +kernel

private theorem p016CheckedAt176 : audit (ShapeBank.check p016) 176 16 = true := by decide +kernel

private theorem p016CheckedAt192 : audit (ShapeBank.check p016) 192 16 = true := by decide +kernel

private theorem p016CheckedAt208 : audit (ShapeBank.check p016) 208 16 = true := by decide +kernel

private theorem p016CheckedAt224 : audit (ShapeBank.check p016) 224 16 = true := by decide +kernel

private theorem p016CheckedAt240 : audit (ShapeBank.check p016) 240 16 = true := by decide +kernel

private theorem p016CheckedAt0Size32 : audit (ShapeBank.check p016) 0 32 = true :=
  @audit_join _ 0 16 16 p016CheckedAt0 p016CheckedAt16

private theorem p016CheckedAt32Size32 : audit (ShapeBank.check p016) 32 32 = true :=
  @audit_join _ 32 16 16 p016CheckedAt32 p016CheckedAt48

private theorem p016CheckedAt64Size32 : audit (ShapeBank.check p016) 64 32 = true :=
  @audit_join _ 64 16 16 p016CheckedAt64 p016CheckedAt80

private theorem p016CheckedAt96Size32 : audit (ShapeBank.check p016) 96 32 = true :=
  @audit_join _ 96 16 16 p016CheckedAt96 p016CheckedAt112

private theorem p016CheckedAt128Size32 : audit (ShapeBank.check p016) 128 32 = true :=
  @audit_join _ 128 16 16 p016CheckedAt128 p016CheckedAt144

private theorem p016CheckedAt160Size32 : audit (ShapeBank.check p016) 160 32 = true :=
  @audit_join _ 160 16 16 p016CheckedAt160 p016CheckedAt176

private theorem p016CheckedAt192Size32 : audit (ShapeBank.check p016) 192 32 = true :=
  @audit_join _ 192 16 16 p016CheckedAt192 p016CheckedAt208

private theorem p016CheckedAt224Size32 : audit (ShapeBank.check p016) 224 32 = true :=
  @audit_join _ 224 16 16 p016CheckedAt224 p016CheckedAt240

private theorem p016CheckedAt0Size64 : audit (ShapeBank.check p016) 0 64 = true :=
  @audit_join _ 0 32 32 p016CheckedAt0Size32 p016CheckedAt32Size32

private theorem p016CheckedAt64Size64 : audit (ShapeBank.check p016) 64 64 = true :=
  @audit_join _ 64 32 32 p016CheckedAt64Size32 p016CheckedAt96Size32

private theorem p016CheckedAt128Size64 : audit (ShapeBank.check p016) 128 64 = true :=
  @audit_join _ 128 32 32 p016CheckedAt128Size32 p016CheckedAt160Size32

private theorem p016CheckedAt192Size64 : audit (ShapeBank.check p016) 192 64 = true :=
  @audit_join _ 192 32 32 p016CheckedAt192Size32 p016CheckedAt224Size32

private theorem p016CheckedAt0Size128 : audit (ShapeBank.check p016) 0 128 = true :=
  @audit_join _ 0 64 64 p016CheckedAt0Size64 p016CheckedAt64Size64

private theorem p016CheckedAt128Size128 : audit (ShapeBank.check p016) 128 128 = true :=
  @audit_join _ 128 64 64 p016CheckedAt128Size64 p016CheckedAt192Size64

private theorem p016CheckedAt0Size256 : audit (ShapeBank.check p016) 0 256 = true :=
  @audit_join _ 0 128 128 p016CheckedAt0Size128 p016CheckedAt128Size128

theorem p016Checked : ShapeBank.Valid p016 256 :=
  fun i hi => audit_at p016CheckedAt0Size256 (Nat.zero_le i) hi

end Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskReplay.ShapeTables

end

section

namespace Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskReplay.ShapeTables

set_option maxRecDepth 65536
set_option maxHeartbeats 0

private theorem p017CheckedAt0 : audit (ShapeBank.check p017) 0 16 = true := by decide +kernel

private theorem p017CheckedAt16 : audit (ShapeBank.check p017) 16 16 = true := by decide +kernel

private theorem p017CheckedAt32 : audit (ShapeBank.check p017) 32 16 = true := by decide +kernel

private theorem p017CheckedAt48 : audit (ShapeBank.check p017) 48 16 = true := by decide +kernel

private theorem p017CheckedAt64 : audit (ShapeBank.check p017) 64 16 = true := by decide +kernel

private theorem p017CheckedAt80 : audit (ShapeBank.check p017) 80 16 = true := by decide +kernel

private theorem p017CheckedAt96 : audit (ShapeBank.check p017) 96 16 = true := by decide +kernel

private theorem p017CheckedAt112 : audit (ShapeBank.check p017) 112 16 = true := by decide +kernel

private theorem p017CheckedAt128 : audit (ShapeBank.check p017) 128 16 = true := by decide +kernel

private theorem p017CheckedAt144 : audit (ShapeBank.check p017) 144 16 = true := by decide +kernel

private theorem p017CheckedAt160 : audit (ShapeBank.check p017) 160 16 = true := by decide +kernel

private theorem p017CheckedAt176 : audit (ShapeBank.check p017) 176 16 = true := by decide +kernel

private theorem p017CheckedAt192 : audit (ShapeBank.check p017) 192 16 = true := by decide +kernel

private theorem p017CheckedAt208 : audit (ShapeBank.check p017) 208 16 = true := by decide +kernel

private theorem p017CheckedAt224 : audit (ShapeBank.check p017) 224 16 = true := by decide +kernel

private theorem p017CheckedAt240 : audit (ShapeBank.check p017) 240 16 = true := by decide +kernel

private theorem p017CheckedAt0Size32 : audit (ShapeBank.check p017) 0 32 = true :=
  @audit_join _ 0 16 16 p017CheckedAt0 p017CheckedAt16

private theorem p017CheckedAt32Size32 : audit (ShapeBank.check p017) 32 32 = true :=
  @audit_join _ 32 16 16 p017CheckedAt32 p017CheckedAt48

private theorem p017CheckedAt64Size32 : audit (ShapeBank.check p017) 64 32 = true :=
  @audit_join _ 64 16 16 p017CheckedAt64 p017CheckedAt80

private theorem p017CheckedAt96Size32 : audit (ShapeBank.check p017) 96 32 = true :=
  @audit_join _ 96 16 16 p017CheckedAt96 p017CheckedAt112

private theorem p017CheckedAt128Size32 : audit (ShapeBank.check p017) 128 32 = true :=
  @audit_join _ 128 16 16 p017CheckedAt128 p017CheckedAt144

private theorem p017CheckedAt160Size32 : audit (ShapeBank.check p017) 160 32 = true :=
  @audit_join _ 160 16 16 p017CheckedAt160 p017CheckedAt176

private theorem p017CheckedAt192Size32 : audit (ShapeBank.check p017) 192 32 = true :=
  @audit_join _ 192 16 16 p017CheckedAt192 p017CheckedAt208

private theorem p017CheckedAt224Size32 : audit (ShapeBank.check p017) 224 32 = true :=
  @audit_join _ 224 16 16 p017CheckedAt224 p017CheckedAt240

private theorem p017CheckedAt0Size64 : audit (ShapeBank.check p017) 0 64 = true :=
  @audit_join _ 0 32 32 p017CheckedAt0Size32 p017CheckedAt32Size32

private theorem p017CheckedAt64Size64 : audit (ShapeBank.check p017) 64 64 = true :=
  @audit_join _ 64 32 32 p017CheckedAt64Size32 p017CheckedAt96Size32

private theorem p017CheckedAt128Size64 : audit (ShapeBank.check p017) 128 64 = true :=
  @audit_join _ 128 32 32 p017CheckedAt128Size32 p017CheckedAt160Size32

private theorem p017CheckedAt192Size64 : audit (ShapeBank.check p017) 192 64 = true :=
  @audit_join _ 192 32 32 p017CheckedAt192Size32 p017CheckedAt224Size32

private theorem p017CheckedAt0Size128 : audit (ShapeBank.check p017) 0 128 = true :=
  @audit_join _ 0 64 64 p017CheckedAt0Size64 p017CheckedAt64Size64

private theorem p017CheckedAt128Size128 : audit (ShapeBank.check p017) 128 128 = true :=
  @audit_join _ 128 64 64 p017CheckedAt128Size64 p017CheckedAt192Size64

private theorem p017CheckedAt0Size256 : audit (ShapeBank.check p017) 0 256 = true :=
  @audit_join _ 0 128 128 p017CheckedAt0Size128 p017CheckedAt128Size128

theorem p017Checked : ShapeBank.Valid p017 256 :=
  fun i hi => audit_at p017CheckedAt0Size256 (Nat.zero_le i) hi

end Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskReplay.ShapeTables

end

section

namespace Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskReplay.ShapeTables

set_option maxRecDepth 65536
set_option maxHeartbeats 0

private theorem p018CheckedAt0 : audit (ShapeBank.check p018) 0 16 = true := by decide +kernel

private theorem p018CheckedAt16 : audit (ShapeBank.check p018) 16 16 = true := by decide +kernel

private theorem p018CheckedAt32 : audit (ShapeBank.check p018) 32 16 = true := by decide +kernel

private theorem p018CheckedAt48 : audit (ShapeBank.check p018) 48 16 = true := by decide +kernel

private theorem p018CheckedAt64 : audit (ShapeBank.check p018) 64 16 = true := by decide +kernel

private theorem p018CheckedAt80 : audit (ShapeBank.check p018) 80 16 = true := by decide +kernel

private theorem p018CheckedAt96 : audit (ShapeBank.check p018) 96 16 = true := by decide +kernel

private theorem p018CheckedAt112 : audit (ShapeBank.check p018) 112 16 = true := by decide +kernel

private theorem p018CheckedAt128 : audit (ShapeBank.check p018) 128 16 = true := by decide +kernel

private theorem p018CheckedAt144 : audit (ShapeBank.check p018) 144 16 = true := by decide +kernel

private theorem p018CheckedAt160 : audit (ShapeBank.check p018) 160 16 = true := by decide +kernel

private theorem p018CheckedAt176 : audit (ShapeBank.check p018) 176 16 = true := by decide +kernel

private theorem p018CheckedAt192 : audit (ShapeBank.check p018) 192 16 = true := by decide +kernel

private theorem p018CheckedAt208 : audit (ShapeBank.check p018) 208 16 = true := by decide +kernel

private theorem p018CheckedAt224 : audit (ShapeBank.check p018) 224 16 = true := by decide +kernel

private theorem p018CheckedAt240 : audit (ShapeBank.check p018) 240 16 = true := by decide +kernel

private theorem p018CheckedAt0Size32 : audit (ShapeBank.check p018) 0 32 = true :=
  @audit_join _ 0 16 16 p018CheckedAt0 p018CheckedAt16

private theorem p018CheckedAt32Size32 : audit (ShapeBank.check p018) 32 32 = true :=
  @audit_join _ 32 16 16 p018CheckedAt32 p018CheckedAt48

private theorem p018CheckedAt64Size32 : audit (ShapeBank.check p018) 64 32 = true :=
  @audit_join _ 64 16 16 p018CheckedAt64 p018CheckedAt80

private theorem p018CheckedAt96Size32 : audit (ShapeBank.check p018) 96 32 = true :=
  @audit_join _ 96 16 16 p018CheckedAt96 p018CheckedAt112

private theorem p018CheckedAt128Size32 : audit (ShapeBank.check p018) 128 32 = true :=
  @audit_join _ 128 16 16 p018CheckedAt128 p018CheckedAt144

private theorem p018CheckedAt160Size32 : audit (ShapeBank.check p018) 160 32 = true :=
  @audit_join _ 160 16 16 p018CheckedAt160 p018CheckedAt176

private theorem p018CheckedAt192Size32 : audit (ShapeBank.check p018) 192 32 = true :=
  @audit_join _ 192 16 16 p018CheckedAt192 p018CheckedAt208

private theorem p018CheckedAt224Size32 : audit (ShapeBank.check p018) 224 32 = true :=
  @audit_join _ 224 16 16 p018CheckedAt224 p018CheckedAt240

private theorem p018CheckedAt0Size64 : audit (ShapeBank.check p018) 0 64 = true :=
  @audit_join _ 0 32 32 p018CheckedAt0Size32 p018CheckedAt32Size32

private theorem p018CheckedAt64Size64 : audit (ShapeBank.check p018) 64 64 = true :=
  @audit_join _ 64 32 32 p018CheckedAt64Size32 p018CheckedAt96Size32

private theorem p018CheckedAt128Size64 : audit (ShapeBank.check p018) 128 64 = true :=
  @audit_join _ 128 32 32 p018CheckedAt128Size32 p018CheckedAt160Size32

private theorem p018CheckedAt192Size64 : audit (ShapeBank.check p018) 192 64 = true :=
  @audit_join _ 192 32 32 p018CheckedAt192Size32 p018CheckedAt224Size32

private theorem p018CheckedAt0Size128 : audit (ShapeBank.check p018) 0 128 = true :=
  @audit_join _ 0 64 64 p018CheckedAt0Size64 p018CheckedAt64Size64

private theorem p018CheckedAt128Size128 : audit (ShapeBank.check p018) 128 128 = true :=
  @audit_join _ 128 64 64 p018CheckedAt128Size64 p018CheckedAt192Size64

private theorem p018CheckedAt0Size256 : audit (ShapeBank.check p018) 0 256 = true :=
  @audit_join _ 0 128 128 p018CheckedAt0Size128 p018CheckedAt128Size128

theorem p018Checked : ShapeBank.Valid p018 256 :=
  fun i hi => audit_at p018CheckedAt0Size256 (Nat.zero_le i) hi

end Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskReplay.ShapeTables

end

section

namespace Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskReplay.ShapeTables

set_option maxRecDepth 65536
set_option maxHeartbeats 0

private theorem p019CheckedAt0 : audit (ShapeBank.check p019) 0 16 = true := by decide +kernel

private theorem p019CheckedAt16 : audit (ShapeBank.check p019) 16 16 = true := by decide +kernel

private theorem p019CheckedAt32 : audit (ShapeBank.check p019) 32 16 = true := by decide +kernel

private theorem p019CheckedAt48 : audit (ShapeBank.check p019) 48 16 = true := by decide +kernel

private theorem p019CheckedAt64 : audit (ShapeBank.check p019) 64 16 = true := by decide +kernel

private theorem p019CheckedAt80 : audit (ShapeBank.check p019) 80 16 = true := by decide +kernel

private theorem p019CheckedAt96 : audit (ShapeBank.check p019) 96 16 = true := by decide +kernel

private theorem p019CheckedAt112 : audit (ShapeBank.check p019) 112 16 = true := by decide +kernel

private theorem p019CheckedAt128 : audit (ShapeBank.check p019) 128 16 = true := by decide +kernel

private theorem p019CheckedAt144 : audit (ShapeBank.check p019) 144 16 = true := by decide +kernel

private theorem p019CheckedAt160 : audit (ShapeBank.check p019) 160 16 = true := by decide +kernel

private theorem p019CheckedAt176 : audit (ShapeBank.check p019) 176 16 = true := by decide +kernel

private theorem p019CheckedAt192 : audit (ShapeBank.check p019) 192 16 = true := by decide +kernel

private theorem p019CheckedAt208 : audit (ShapeBank.check p019) 208 16 = true := by decide +kernel

private theorem p019CheckedAt224 : audit (ShapeBank.check p019) 224 16 = true := by decide +kernel

private theorem p019CheckedAt240 : audit (ShapeBank.check p019) 240 16 = true := by decide +kernel

private theorem p019CheckedAt0Size32 : audit (ShapeBank.check p019) 0 32 = true :=
  @audit_join _ 0 16 16 p019CheckedAt0 p019CheckedAt16

private theorem p019CheckedAt32Size32 : audit (ShapeBank.check p019) 32 32 = true :=
  @audit_join _ 32 16 16 p019CheckedAt32 p019CheckedAt48

private theorem p019CheckedAt64Size32 : audit (ShapeBank.check p019) 64 32 = true :=
  @audit_join _ 64 16 16 p019CheckedAt64 p019CheckedAt80

private theorem p019CheckedAt96Size32 : audit (ShapeBank.check p019) 96 32 = true :=
  @audit_join _ 96 16 16 p019CheckedAt96 p019CheckedAt112

private theorem p019CheckedAt128Size32 : audit (ShapeBank.check p019) 128 32 = true :=
  @audit_join _ 128 16 16 p019CheckedAt128 p019CheckedAt144

private theorem p019CheckedAt160Size32 : audit (ShapeBank.check p019) 160 32 = true :=
  @audit_join _ 160 16 16 p019CheckedAt160 p019CheckedAt176

private theorem p019CheckedAt192Size32 : audit (ShapeBank.check p019) 192 32 = true :=
  @audit_join _ 192 16 16 p019CheckedAt192 p019CheckedAt208

private theorem p019CheckedAt224Size32 : audit (ShapeBank.check p019) 224 32 = true :=
  @audit_join _ 224 16 16 p019CheckedAt224 p019CheckedAt240

private theorem p019CheckedAt0Size64 : audit (ShapeBank.check p019) 0 64 = true :=
  @audit_join _ 0 32 32 p019CheckedAt0Size32 p019CheckedAt32Size32

private theorem p019CheckedAt64Size64 : audit (ShapeBank.check p019) 64 64 = true :=
  @audit_join _ 64 32 32 p019CheckedAt64Size32 p019CheckedAt96Size32

private theorem p019CheckedAt128Size64 : audit (ShapeBank.check p019) 128 64 = true :=
  @audit_join _ 128 32 32 p019CheckedAt128Size32 p019CheckedAt160Size32

private theorem p019CheckedAt192Size64 : audit (ShapeBank.check p019) 192 64 = true :=
  @audit_join _ 192 32 32 p019CheckedAt192Size32 p019CheckedAt224Size32

private theorem p019CheckedAt0Size128 : audit (ShapeBank.check p019) 0 128 = true :=
  @audit_join _ 0 64 64 p019CheckedAt0Size64 p019CheckedAt64Size64

private theorem p019CheckedAt128Size128 : audit (ShapeBank.check p019) 128 128 = true :=
  @audit_join _ 128 64 64 p019CheckedAt128Size64 p019CheckedAt192Size64

private theorem p019CheckedAt0Size256 : audit (ShapeBank.check p019) 0 256 = true :=
  @audit_join _ 0 128 128 p019CheckedAt0Size128 p019CheckedAt128Size128

theorem p019Checked : ShapeBank.Valid p019 256 :=
  fun i hi => audit_at p019CheckedAt0Size256 (Nat.zero_le i) hi

end Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskReplay.ShapeTables

end
