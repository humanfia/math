-- Adapted from LOT o145, 15bdda61 at 15bdda615153, Submission/Obl/Piccirillo__shearedGridReducedLeeRank/ShapeTables/Check/P004To007.lean.
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskShapeBank
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.ShapeTables.Data.P004To007

section

namespace Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskReplay.ShapeTables

set_option maxRecDepth 65536
set_option maxHeartbeats 0

private theorem p004CheckedAt0 : audit (ShapeBank.check p004) 0 16 = true := by decide +kernel

private theorem p004CheckedAt16 : audit (ShapeBank.check p004) 16 16 = true := by decide +kernel

private theorem p004CheckedAt32 : audit (ShapeBank.check p004) 32 16 = true := by decide +kernel

private theorem p004CheckedAt48 : audit (ShapeBank.check p004) 48 16 = true := by decide +kernel

private theorem p004CheckedAt64 : audit (ShapeBank.check p004) 64 16 = true := by decide +kernel

private theorem p004CheckedAt80 : audit (ShapeBank.check p004) 80 16 = true := by decide +kernel

private theorem p004CheckedAt96 : audit (ShapeBank.check p004) 96 16 = true := by decide +kernel

private theorem p004CheckedAt112 : audit (ShapeBank.check p004) 112 16 = true := by decide +kernel

private theorem p004CheckedAt128 : audit (ShapeBank.check p004) 128 16 = true := by decide +kernel

private theorem p004CheckedAt144 : audit (ShapeBank.check p004) 144 16 = true := by decide +kernel

private theorem p004CheckedAt160 : audit (ShapeBank.check p004) 160 16 = true := by decide +kernel

private theorem p004CheckedAt176 : audit (ShapeBank.check p004) 176 16 = true := by decide +kernel

private theorem p004CheckedAt192 : audit (ShapeBank.check p004) 192 16 = true := by decide +kernel

private theorem p004CheckedAt208 : audit (ShapeBank.check p004) 208 16 = true := by decide +kernel

private theorem p004CheckedAt224 : audit (ShapeBank.check p004) 224 16 = true := by decide +kernel

private theorem p004CheckedAt240 : audit (ShapeBank.check p004) 240 16 = true := by decide +kernel

private theorem p004CheckedAt0Size32 : audit (ShapeBank.check p004) 0 32 = true :=
  @audit_join _ 0 16 16 p004CheckedAt0 p004CheckedAt16

private theorem p004CheckedAt32Size32 : audit (ShapeBank.check p004) 32 32 = true :=
  @audit_join _ 32 16 16 p004CheckedAt32 p004CheckedAt48

private theorem p004CheckedAt64Size32 : audit (ShapeBank.check p004) 64 32 = true :=
  @audit_join _ 64 16 16 p004CheckedAt64 p004CheckedAt80

private theorem p004CheckedAt96Size32 : audit (ShapeBank.check p004) 96 32 = true :=
  @audit_join _ 96 16 16 p004CheckedAt96 p004CheckedAt112

private theorem p004CheckedAt128Size32 : audit (ShapeBank.check p004) 128 32 = true :=
  @audit_join _ 128 16 16 p004CheckedAt128 p004CheckedAt144

private theorem p004CheckedAt160Size32 : audit (ShapeBank.check p004) 160 32 = true :=
  @audit_join _ 160 16 16 p004CheckedAt160 p004CheckedAt176

private theorem p004CheckedAt192Size32 : audit (ShapeBank.check p004) 192 32 = true :=
  @audit_join _ 192 16 16 p004CheckedAt192 p004CheckedAt208

private theorem p004CheckedAt224Size32 : audit (ShapeBank.check p004) 224 32 = true :=
  @audit_join _ 224 16 16 p004CheckedAt224 p004CheckedAt240

private theorem p004CheckedAt0Size64 : audit (ShapeBank.check p004) 0 64 = true :=
  @audit_join _ 0 32 32 p004CheckedAt0Size32 p004CheckedAt32Size32

private theorem p004CheckedAt64Size64 : audit (ShapeBank.check p004) 64 64 = true :=
  @audit_join _ 64 32 32 p004CheckedAt64Size32 p004CheckedAt96Size32

private theorem p004CheckedAt128Size64 : audit (ShapeBank.check p004) 128 64 = true :=
  @audit_join _ 128 32 32 p004CheckedAt128Size32 p004CheckedAt160Size32

private theorem p004CheckedAt192Size64 : audit (ShapeBank.check p004) 192 64 = true :=
  @audit_join _ 192 32 32 p004CheckedAt192Size32 p004CheckedAt224Size32

private theorem p004CheckedAt0Size128 : audit (ShapeBank.check p004) 0 128 = true :=
  @audit_join _ 0 64 64 p004CheckedAt0Size64 p004CheckedAt64Size64

private theorem p004CheckedAt128Size128 : audit (ShapeBank.check p004) 128 128 = true :=
  @audit_join _ 128 64 64 p004CheckedAt128Size64 p004CheckedAt192Size64

private theorem p004CheckedAt0Size256 : audit (ShapeBank.check p004) 0 256 = true :=
  @audit_join _ 0 128 128 p004CheckedAt0Size128 p004CheckedAt128Size128

theorem p004Checked : ShapeBank.Valid p004 256 :=
  fun i hi => audit_at p004CheckedAt0Size256 (Nat.zero_le i) hi

end Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskReplay.ShapeTables

end

section

namespace Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskReplay.ShapeTables

set_option maxRecDepth 65536
set_option maxHeartbeats 0

private theorem p005CheckedAt0 : audit (ShapeBank.check p005) 0 16 = true := by decide +kernel

private theorem p005CheckedAt16 : audit (ShapeBank.check p005) 16 16 = true := by decide +kernel

private theorem p005CheckedAt32 : audit (ShapeBank.check p005) 32 16 = true := by decide +kernel

private theorem p005CheckedAt48 : audit (ShapeBank.check p005) 48 16 = true := by decide +kernel

private theorem p005CheckedAt64 : audit (ShapeBank.check p005) 64 16 = true := by decide +kernel

private theorem p005CheckedAt80 : audit (ShapeBank.check p005) 80 16 = true := by decide +kernel

private theorem p005CheckedAt96 : audit (ShapeBank.check p005) 96 16 = true := by decide +kernel

private theorem p005CheckedAt112 : audit (ShapeBank.check p005) 112 16 = true := by decide +kernel

private theorem p005CheckedAt128 : audit (ShapeBank.check p005) 128 16 = true := by decide +kernel

private theorem p005CheckedAt144 : audit (ShapeBank.check p005) 144 16 = true := by decide +kernel

private theorem p005CheckedAt160 : audit (ShapeBank.check p005) 160 16 = true := by decide +kernel

private theorem p005CheckedAt176 : audit (ShapeBank.check p005) 176 16 = true := by decide +kernel

private theorem p005CheckedAt192 : audit (ShapeBank.check p005) 192 16 = true := by decide +kernel

private theorem p005CheckedAt208 : audit (ShapeBank.check p005) 208 16 = true := by decide +kernel

private theorem p005CheckedAt224 : audit (ShapeBank.check p005) 224 16 = true := by decide +kernel

private theorem p005CheckedAt240 : audit (ShapeBank.check p005) 240 16 = true := by decide +kernel

private theorem p005CheckedAt0Size32 : audit (ShapeBank.check p005) 0 32 = true :=
  @audit_join _ 0 16 16 p005CheckedAt0 p005CheckedAt16

private theorem p005CheckedAt32Size32 : audit (ShapeBank.check p005) 32 32 = true :=
  @audit_join _ 32 16 16 p005CheckedAt32 p005CheckedAt48

private theorem p005CheckedAt64Size32 : audit (ShapeBank.check p005) 64 32 = true :=
  @audit_join _ 64 16 16 p005CheckedAt64 p005CheckedAt80

private theorem p005CheckedAt96Size32 : audit (ShapeBank.check p005) 96 32 = true :=
  @audit_join _ 96 16 16 p005CheckedAt96 p005CheckedAt112

private theorem p005CheckedAt128Size32 : audit (ShapeBank.check p005) 128 32 = true :=
  @audit_join _ 128 16 16 p005CheckedAt128 p005CheckedAt144

private theorem p005CheckedAt160Size32 : audit (ShapeBank.check p005) 160 32 = true :=
  @audit_join _ 160 16 16 p005CheckedAt160 p005CheckedAt176

private theorem p005CheckedAt192Size32 : audit (ShapeBank.check p005) 192 32 = true :=
  @audit_join _ 192 16 16 p005CheckedAt192 p005CheckedAt208

private theorem p005CheckedAt224Size32 : audit (ShapeBank.check p005) 224 32 = true :=
  @audit_join _ 224 16 16 p005CheckedAt224 p005CheckedAt240

private theorem p005CheckedAt0Size64 : audit (ShapeBank.check p005) 0 64 = true :=
  @audit_join _ 0 32 32 p005CheckedAt0Size32 p005CheckedAt32Size32

private theorem p005CheckedAt64Size64 : audit (ShapeBank.check p005) 64 64 = true :=
  @audit_join _ 64 32 32 p005CheckedAt64Size32 p005CheckedAt96Size32

private theorem p005CheckedAt128Size64 : audit (ShapeBank.check p005) 128 64 = true :=
  @audit_join _ 128 32 32 p005CheckedAt128Size32 p005CheckedAt160Size32

private theorem p005CheckedAt192Size64 : audit (ShapeBank.check p005) 192 64 = true :=
  @audit_join _ 192 32 32 p005CheckedAt192Size32 p005CheckedAt224Size32

private theorem p005CheckedAt0Size128 : audit (ShapeBank.check p005) 0 128 = true :=
  @audit_join _ 0 64 64 p005CheckedAt0Size64 p005CheckedAt64Size64

private theorem p005CheckedAt128Size128 : audit (ShapeBank.check p005) 128 128 = true :=
  @audit_join _ 128 64 64 p005CheckedAt128Size64 p005CheckedAt192Size64

private theorem p005CheckedAt0Size256 : audit (ShapeBank.check p005) 0 256 = true :=
  @audit_join _ 0 128 128 p005CheckedAt0Size128 p005CheckedAt128Size128

theorem p005Checked : ShapeBank.Valid p005 256 :=
  fun i hi => audit_at p005CheckedAt0Size256 (Nat.zero_le i) hi

end Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskReplay.ShapeTables

end

section

namespace Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskReplay.ShapeTables

set_option maxRecDepth 65536
set_option maxHeartbeats 0

private theorem p006CheckedAt0 : audit (ShapeBank.check p006) 0 16 = true := by decide +kernel

private theorem p006CheckedAt16 : audit (ShapeBank.check p006) 16 16 = true := by decide +kernel

private theorem p006CheckedAt32 : audit (ShapeBank.check p006) 32 16 = true := by decide +kernel

private theorem p006CheckedAt48 : audit (ShapeBank.check p006) 48 16 = true := by decide +kernel

private theorem p006CheckedAt64 : audit (ShapeBank.check p006) 64 16 = true := by decide +kernel

private theorem p006CheckedAt80 : audit (ShapeBank.check p006) 80 16 = true := by decide +kernel

private theorem p006CheckedAt96 : audit (ShapeBank.check p006) 96 16 = true := by decide +kernel

private theorem p006CheckedAt112 : audit (ShapeBank.check p006) 112 16 = true := by decide +kernel

private theorem p006CheckedAt128 : audit (ShapeBank.check p006) 128 16 = true := by decide +kernel

private theorem p006CheckedAt144 : audit (ShapeBank.check p006) 144 16 = true := by decide +kernel

private theorem p006CheckedAt160 : audit (ShapeBank.check p006) 160 16 = true := by decide +kernel

private theorem p006CheckedAt176 : audit (ShapeBank.check p006) 176 16 = true := by decide +kernel

private theorem p006CheckedAt192 : audit (ShapeBank.check p006) 192 16 = true := by decide +kernel

private theorem p006CheckedAt208 : audit (ShapeBank.check p006) 208 16 = true := by decide +kernel

private theorem p006CheckedAt224 : audit (ShapeBank.check p006) 224 16 = true := by decide +kernel

private theorem p006CheckedAt240 : audit (ShapeBank.check p006) 240 16 = true := by decide +kernel

private theorem p006CheckedAt0Size32 : audit (ShapeBank.check p006) 0 32 = true :=
  @audit_join _ 0 16 16 p006CheckedAt0 p006CheckedAt16

private theorem p006CheckedAt32Size32 : audit (ShapeBank.check p006) 32 32 = true :=
  @audit_join _ 32 16 16 p006CheckedAt32 p006CheckedAt48

private theorem p006CheckedAt64Size32 : audit (ShapeBank.check p006) 64 32 = true :=
  @audit_join _ 64 16 16 p006CheckedAt64 p006CheckedAt80

private theorem p006CheckedAt96Size32 : audit (ShapeBank.check p006) 96 32 = true :=
  @audit_join _ 96 16 16 p006CheckedAt96 p006CheckedAt112

private theorem p006CheckedAt128Size32 : audit (ShapeBank.check p006) 128 32 = true :=
  @audit_join _ 128 16 16 p006CheckedAt128 p006CheckedAt144

private theorem p006CheckedAt160Size32 : audit (ShapeBank.check p006) 160 32 = true :=
  @audit_join _ 160 16 16 p006CheckedAt160 p006CheckedAt176

private theorem p006CheckedAt192Size32 : audit (ShapeBank.check p006) 192 32 = true :=
  @audit_join _ 192 16 16 p006CheckedAt192 p006CheckedAt208

private theorem p006CheckedAt224Size32 : audit (ShapeBank.check p006) 224 32 = true :=
  @audit_join _ 224 16 16 p006CheckedAt224 p006CheckedAt240

private theorem p006CheckedAt0Size64 : audit (ShapeBank.check p006) 0 64 = true :=
  @audit_join _ 0 32 32 p006CheckedAt0Size32 p006CheckedAt32Size32

private theorem p006CheckedAt64Size64 : audit (ShapeBank.check p006) 64 64 = true :=
  @audit_join _ 64 32 32 p006CheckedAt64Size32 p006CheckedAt96Size32

private theorem p006CheckedAt128Size64 : audit (ShapeBank.check p006) 128 64 = true :=
  @audit_join _ 128 32 32 p006CheckedAt128Size32 p006CheckedAt160Size32

private theorem p006CheckedAt192Size64 : audit (ShapeBank.check p006) 192 64 = true :=
  @audit_join _ 192 32 32 p006CheckedAt192Size32 p006CheckedAt224Size32

private theorem p006CheckedAt0Size128 : audit (ShapeBank.check p006) 0 128 = true :=
  @audit_join _ 0 64 64 p006CheckedAt0Size64 p006CheckedAt64Size64

private theorem p006CheckedAt128Size128 : audit (ShapeBank.check p006) 128 128 = true :=
  @audit_join _ 128 64 64 p006CheckedAt128Size64 p006CheckedAt192Size64

private theorem p006CheckedAt0Size256 : audit (ShapeBank.check p006) 0 256 = true :=
  @audit_join _ 0 128 128 p006CheckedAt0Size128 p006CheckedAt128Size128

theorem p006Checked : ShapeBank.Valid p006 256 :=
  fun i hi => audit_at p006CheckedAt0Size256 (Nat.zero_le i) hi

end Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskReplay.ShapeTables

end

section

namespace Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskReplay.ShapeTables

set_option maxRecDepth 65536
set_option maxHeartbeats 0

private theorem p007CheckedAt0 : audit (ShapeBank.check p007) 0 16 = true := by decide +kernel

private theorem p007CheckedAt16 : audit (ShapeBank.check p007) 16 16 = true := by decide +kernel

private theorem p007CheckedAt32 : audit (ShapeBank.check p007) 32 16 = true := by decide +kernel

private theorem p007CheckedAt48 : audit (ShapeBank.check p007) 48 16 = true := by decide +kernel

private theorem p007CheckedAt64 : audit (ShapeBank.check p007) 64 16 = true := by decide +kernel

private theorem p007CheckedAt80 : audit (ShapeBank.check p007) 80 16 = true := by decide +kernel

private theorem p007CheckedAt96 : audit (ShapeBank.check p007) 96 16 = true := by decide +kernel

private theorem p007CheckedAt112 : audit (ShapeBank.check p007) 112 16 = true := by decide +kernel

private theorem p007CheckedAt128 : audit (ShapeBank.check p007) 128 16 = true := by decide +kernel

private theorem p007CheckedAt144 : audit (ShapeBank.check p007) 144 16 = true := by decide +kernel

private theorem p007CheckedAt160 : audit (ShapeBank.check p007) 160 16 = true := by decide +kernel

private theorem p007CheckedAt176 : audit (ShapeBank.check p007) 176 16 = true := by decide +kernel

private theorem p007CheckedAt192 : audit (ShapeBank.check p007) 192 16 = true := by decide +kernel

private theorem p007CheckedAt208 : audit (ShapeBank.check p007) 208 16 = true := by decide +kernel

private theorem p007CheckedAt224 : audit (ShapeBank.check p007) 224 16 = true := by decide +kernel

private theorem p007CheckedAt240 : audit (ShapeBank.check p007) 240 16 = true := by decide +kernel

private theorem p007CheckedAt0Size32 : audit (ShapeBank.check p007) 0 32 = true :=
  @audit_join _ 0 16 16 p007CheckedAt0 p007CheckedAt16

private theorem p007CheckedAt32Size32 : audit (ShapeBank.check p007) 32 32 = true :=
  @audit_join _ 32 16 16 p007CheckedAt32 p007CheckedAt48

private theorem p007CheckedAt64Size32 : audit (ShapeBank.check p007) 64 32 = true :=
  @audit_join _ 64 16 16 p007CheckedAt64 p007CheckedAt80

private theorem p007CheckedAt96Size32 : audit (ShapeBank.check p007) 96 32 = true :=
  @audit_join _ 96 16 16 p007CheckedAt96 p007CheckedAt112

private theorem p007CheckedAt128Size32 : audit (ShapeBank.check p007) 128 32 = true :=
  @audit_join _ 128 16 16 p007CheckedAt128 p007CheckedAt144

private theorem p007CheckedAt160Size32 : audit (ShapeBank.check p007) 160 32 = true :=
  @audit_join _ 160 16 16 p007CheckedAt160 p007CheckedAt176

private theorem p007CheckedAt192Size32 : audit (ShapeBank.check p007) 192 32 = true :=
  @audit_join _ 192 16 16 p007CheckedAt192 p007CheckedAt208

private theorem p007CheckedAt224Size32 : audit (ShapeBank.check p007) 224 32 = true :=
  @audit_join _ 224 16 16 p007CheckedAt224 p007CheckedAt240

private theorem p007CheckedAt0Size64 : audit (ShapeBank.check p007) 0 64 = true :=
  @audit_join _ 0 32 32 p007CheckedAt0Size32 p007CheckedAt32Size32

private theorem p007CheckedAt64Size64 : audit (ShapeBank.check p007) 64 64 = true :=
  @audit_join _ 64 32 32 p007CheckedAt64Size32 p007CheckedAt96Size32

private theorem p007CheckedAt128Size64 : audit (ShapeBank.check p007) 128 64 = true :=
  @audit_join _ 128 32 32 p007CheckedAt128Size32 p007CheckedAt160Size32

private theorem p007CheckedAt192Size64 : audit (ShapeBank.check p007) 192 64 = true :=
  @audit_join _ 192 32 32 p007CheckedAt192Size32 p007CheckedAt224Size32

private theorem p007CheckedAt0Size128 : audit (ShapeBank.check p007) 0 128 = true :=
  @audit_join _ 0 64 64 p007CheckedAt0Size64 p007CheckedAt64Size64

private theorem p007CheckedAt128Size128 : audit (ShapeBank.check p007) 128 128 = true :=
  @audit_join _ 128 64 64 p007CheckedAt128Size64 p007CheckedAt192Size64

private theorem p007CheckedAt0Size256 : audit (ShapeBank.check p007) 0 256 = true :=
  @audit_join _ 0 128 128 p007CheckedAt0Size128 p007CheckedAt128Size128

theorem p007Checked : ShapeBank.Valid p007 256 :=
  fun i hi => audit_at p007CheckedAt0Size256 (Nat.zero_le i) hi

end Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskReplay.ShapeTables

end
