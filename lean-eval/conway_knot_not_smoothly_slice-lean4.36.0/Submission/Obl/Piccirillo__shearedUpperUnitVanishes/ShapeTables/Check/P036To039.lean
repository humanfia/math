-- Adapted from LOT o145, 15bdda61 at 15bdda615153, Submission/Obl/Piccirillo__shearedGridReducedLeeRank/ShapeTables/Check/P036To039.lean.
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskShapeBank
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.ShapeTables.Data.P036To039

section

namespace Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskReplay.ShapeTables

set_option maxRecDepth 65536
set_option maxHeartbeats 0

private theorem p036CheckedAt0 : audit (ShapeBank.check p036) 0 16 = true := by decide +kernel

private theorem p036CheckedAt16 : audit (ShapeBank.check p036) 16 16 = true := by decide +kernel

private theorem p036CheckedAt32 : audit (ShapeBank.check p036) 32 16 = true := by decide +kernel

private theorem p036CheckedAt48 : audit (ShapeBank.check p036) 48 16 = true := by decide +kernel

private theorem p036CheckedAt64 : audit (ShapeBank.check p036) 64 16 = true := by decide +kernel

private theorem p036CheckedAt80 : audit (ShapeBank.check p036) 80 16 = true := by decide +kernel

private theorem p036CheckedAt96 : audit (ShapeBank.check p036) 96 16 = true := by decide +kernel

private theorem p036CheckedAt112 : audit (ShapeBank.check p036) 112 16 = true := by decide +kernel

private theorem p036CheckedAt128 : audit (ShapeBank.check p036) 128 16 = true := by decide +kernel

private theorem p036CheckedAt144 : audit (ShapeBank.check p036) 144 16 = true := by decide +kernel

private theorem p036CheckedAt160 : audit (ShapeBank.check p036) 160 16 = true := by decide +kernel

private theorem p036CheckedAt176 : audit (ShapeBank.check p036) 176 16 = true := by decide +kernel

private theorem p036CheckedAt192 : audit (ShapeBank.check p036) 192 16 = true := by decide +kernel

private theorem p036CheckedAt208 : audit (ShapeBank.check p036) 208 16 = true := by decide +kernel

private theorem p036CheckedAt224 : audit (ShapeBank.check p036) 224 16 = true := by decide +kernel

private theorem p036CheckedAt240 : audit (ShapeBank.check p036) 240 16 = true := by decide +kernel

private theorem p036CheckedAt0Size32 : audit (ShapeBank.check p036) 0 32 = true :=
  @audit_join _ 0 16 16 p036CheckedAt0 p036CheckedAt16

private theorem p036CheckedAt32Size32 : audit (ShapeBank.check p036) 32 32 = true :=
  @audit_join _ 32 16 16 p036CheckedAt32 p036CheckedAt48

private theorem p036CheckedAt64Size32 : audit (ShapeBank.check p036) 64 32 = true :=
  @audit_join _ 64 16 16 p036CheckedAt64 p036CheckedAt80

private theorem p036CheckedAt96Size32 : audit (ShapeBank.check p036) 96 32 = true :=
  @audit_join _ 96 16 16 p036CheckedAt96 p036CheckedAt112

private theorem p036CheckedAt128Size32 : audit (ShapeBank.check p036) 128 32 = true :=
  @audit_join _ 128 16 16 p036CheckedAt128 p036CheckedAt144

private theorem p036CheckedAt160Size32 : audit (ShapeBank.check p036) 160 32 = true :=
  @audit_join _ 160 16 16 p036CheckedAt160 p036CheckedAt176

private theorem p036CheckedAt192Size32 : audit (ShapeBank.check p036) 192 32 = true :=
  @audit_join _ 192 16 16 p036CheckedAt192 p036CheckedAt208

private theorem p036CheckedAt224Size32 : audit (ShapeBank.check p036) 224 32 = true :=
  @audit_join _ 224 16 16 p036CheckedAt224 p036CheckedAt240

private theorem p036CheckedAt0Size64 : audit (ShapeBank.check p036) 0 64 = true :=
  @audit_join _ 0 32 32 p036CheckedAt0Size32 p036CheckedAt32Size32

private theorem p036CheckedAt64Size64 : audit (ShapeBank.check p036) 64 64 = true :=
  @audit_join _ 64 32 32 p036CheckedAt64Size32 p036CheckedAt96Size32

private theorem p036CheckedAt128Size64 : audit (ShapeBank.check p036) 128 64 = true :=
  @audit_join _ 128 32 32 p036CheckedAt128Size32 p036CheckedAt160Size32

private theorem p036CheckedAt192Size64 : audit (ShapeBank.check p036) 192 64 = true :=
  @audit_join _ 192 32 32 p036CheckedAt192Size32 p036CheckedAt224Size32

private theorem p036CheckedAt0Size128 : audit (ShapeBank.check p036) 0 128 = true :=
  @audit_join _ 0 64 64 p036CheckedAt0Size64 p036CheckedAt64Size64

private theorem p036CheckedAt128Size128 : audit (ShapeBank.check p036) 128 128 = true :=
  @audit_join _ 128 64 64 p036CheckedAt128Size64 p036CheckedAt192Size64

private theorem p036CheckedAt0Size256 : audit (ShapeBank.check p036) 0 256 = true :=
  @audit_join _ 0 128 128 p036CheckedAt0Size128 p036CheckedAt128Size128

theorem p036Checked : ShapeBank.Valid p036 256 :=
  fun i hi => audit_at p036CheckedAt0Size256 (Nat.zero_le i) hi

end Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskReplay.ShapeTables

end

section

namespace Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskReplay.ShapeTables

set_option maxRecDepth 65536
set_option maxHeartbeats 0

private theorem p037CheckedAt0 : audit (ShapeBank.check p037) 0 16 = true := by decide +kernel

private theorem p037CheckedAt16 : audit (ShapeBank.check p037) 16 16 = true := by decide +kernel

private theorem p037CheckedAt32 : audit (ShapeBank.check p037) 32 16 = true := by decide +kernel

private theorem p037CheckedAt48 : audit (ShapeBank.check p037) 48 16 = true := by decide +kernel

private theorem p037CheckedAt64 : audit (ShapeBank.check p037) 64 16 = true := by decide +kernel

private theorem p037CheckedAt80 : audit (ShapeBank.check p037) 80 16 = true := by decide +kernel

private theorem p037CheckedAt96 : audit (ShapeBank.check p037) 96 16 = true := by decide +kernel

private theorem p037CheckedAt112 : audit (ShapeBank.check p037) 112 16 = true := by decide +kernel

private theorem p037CheckedAt128 : audit (ShapeBank.check p037) 128 16 = true := by decide +kernel

private theorem p037CheckedAt144 : audit (ShapeBank.check p037) 144 16 = true := by decide +kernel

private theorem p037CheckedAt160 : audit (ShapeBank.check p037) 160 16 = true := by decide +kernel

private theorem p037CheckedAt176 : audit (ShapeBank.check p037) 176 16 = true := by decide +kernel

private theorem p037CheckedAt192 : audit (ShapeBank.check p037) 192 16 = true := by decide +kernel

private theorem p037CheckedAt208 : audit (ShapeBank.check p037) 208 16 = true := by decide +kernel

private theorem p037CheckedAt224 : audit (ShapeBank.check p037) 224 16 = true := by decide +kernel

private theorem p037CheckedAt240 : audit (ShapeBank.check p037) 240 16 = true := by decide +kernel

private theorem p037CheckedAt0Size32 : audit (ShapeBank.check p037) 0 32 = true :=
  @audit_join _ 0 16 16 p037CheckedAt0 p037CheckedAt16

private theorem p037CheckedAt32Size32 : audit (ShapeBank.check p037) 32 32 = true :=
  @audit_join _ 32 16 16 p037CheckedAt32 p037CheckedAt48

private theorem p037CheckedAt64Size32 : audit (ShapeBank.check p037) 64 32 = true :=
  @audit_join _ 64 16 16 p037CheckedAt64 p037CheckedAt80

private theorem p037CheckedAt96Size32 : audit (ShapeBank.check p037) 96 32 = true :=
  @audit_join _ 96 16 16 p037CheckedAt96 p037CheckedAt112

private theorem p037CheckedAt128Size32 : audit (ShapeBank.check p037) 128 32 = true :=
  @audit_join _ 128 16 16 p037CheckedAt128 p037CheckedAt144

private theorem p037CheckedAt160Size32 : audit (ShapeBank.check p037) 160 32 = true :=
  @audit_join _ 160 16 16 p037CheckedAt160 p037CheckedAt176

private theorem p037CheckedAt192Size32 : audit (ShapeBank.check p037) 192 32 = true :=
  @audit_join _ 192 16 16 p037CheckedAt192 p037CheckedAt208

private theorem p037CheckedAt224Size32 : audit (ShapeBank.check p037) 224 32 = true :=
  @audit_join _ 224 16 16 p037CheckedAt224 p037CheckedAt240

private theorem p037CheckedAt0Size64 : audit (ShapeBank.check p037) 0 64 = true :=
  @audit_join _ 0 32 32 p037CheckedAt0Size32 p037CheckedAt32Size32

private theorem p037CheckedAt64Size64 : audit (ShapeBank.check p037) 64 64 = true :=
  @audit_join _ 64 32 32 p037CheckedAt64Size32 p037CheckedAt96Size32

private theorem p037CheckedAt128Size64 : audit (ShapeBank.check p037) 128 64 = true :=
  @audit_join _ 128 32 32 p037CheckedAt128Size32 p037CheckedAt160Size32

private theorem p037CheckedAt192Size64 : audit (ShapeBank.check p037) 192 64 = true :=
  @audit_join _ 192 32 32 p037CheckedAt192Size32 p037CheckedAt224Size32

private theorem p037CheckedAt0Size128 : audit (ShapeBank.check p037) 0 128 = true :=
  @audit_join _ 0 64 64 p037CheckedAt0Size64 p037CheckedAt64Size64

private theorem p037CheckedAt128Size128 : audit (ShapeBank.check p037) 128 128 = true :=
  @audit_join _ 128 64 64 p037CheckedAt128Size64 p037CheckedAt192Size64

private theorem p037CheckedAt0Size256 : audit (ShapeBank.check p037) 0 256 = true :=
  @audit_join _ 0 128 128 p037CheckedAt0Size128 p037CheckedAt128Size128

theorem p037Checked : ShapeBank.Valid p037 256 :=
  fun i hi => audit_at p037CheckedAt0Size256 (Nat.zero_le i) hi

end Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskReplay.ShapeTables

end

section

namespace Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskReplay.ShapeTables

set_option maxRecDepth 65536
set_option maxHeartbeats 0

private theorem p038CheckedAt0 : audit (ShapeBank.check p038) 0 16 = true := by decide +kernel

private theorem p038CheckedAt16 : audit (ShapeBank.check p038) 16 16 = true := by decide +kernel

private theorem p038CheckedAt32 : audit (ShapeBank.check p038) 32 16 = true := by decide +kernel

private theorem p038CheckedAt48 : audit (ShapeBank.check p038) 48 16 = true := by decide +kernel

private theorem p038CheckedAt64 : audit (ShapeBank.check p038) 64 16 = true := by decide +kernel

private theorem p038CheckedAt80 : audit (ShapeBank.check p038) 80 16 = true := by decide +kernel

private theorem p038CheckedAt96 : audit (ShapeBank.check p038) 96 16 = true := by decide +kernel

private theorem p038CheckedAt112 : audit (ShapeBank.check p038) 112 16 = true := by decide +kernel

private theorem p038CheckedAt128 : audit (ShapeBank.check p038) 128 16 = true := by decide +kernel

private theorem p038CheckedAt144 : audit (ShapeBank.check p038) 144 16 = true := by decide +kernel

private theorem p038CheckedAt160 : audit (ShapeBank.check p038) 160 16 = true := by decide +kernel

private theorem p038CheckedAt176 : audit (ShapeBank.check p038) 176 16 = true := by decide +kernel

private theorem p038CheckedAt192 : audit (ShapeBank.check p038) 192 16 = true := by decide +kernel

private theorem p038CheckedAt208 : audit (ShapeBank.check p038) 208 16 = true := by decide +kernel

private theorem p038CheckedAt224 : audit (ShapeBank.check p038) 224 16 = true := by decide +kernel

private theorem p038CheckedAt240 : audit (ShapeBank.check p038) 240 16 = true := by decide +kernel

private theorem p038CheckedAt0Size32 : audit (ShapeBank.check p038) 0 32 = true :=
  @audit_join _ 0 16 16 p038CheckedAt0 p038CheckedAt16

private theorem p038CheckedAt32Size32 : audit (ShapeBank.check p038) 32 32 = true :=
  @audit_join _ 32 16 16 p038CheckedAt32 p038CheckedAt48

private theorem p038CheckedAt64Size32 : audit (ShapeBank.check p038) 64 32 = true :=
  @audit_join _ 64 16 16 p038CheckedAt64 p038CheckedAt80

private theorem p038CheckedAt96Size32 : audit (ShapeBank.check p038) 96 32 = true :=
  @audit_join _ 96 16 16 p038CheckedAt96 p038CheckedAt112

private theorem p038CheckedAt128Size32 : audit (ShapeBank.check p038) 128 32 = true :=
  @audit_join _ 128 16 16 p038CheckedAt128 p038CheckedAt144

private theorem p038CheckedAt160Size32 : audit (ShapeBank.check p038) 160 32 = true :=
  @audit_join _ 160 16 16 p038CheckedAt160 p038CheckedAt176

private theorem p038CheckedAt192Size32 : audit (ShapeBank.check p038) 192 32 = true :=
  @audit_join _ 192 16 16 p038CheckedAt192 p038CheckedAt208

private theorem p038CheckedAt224Size32 : audit (ShapeBank.check p038) 224 32 = true :=
  @audit_join _ 224 16 16 p038CheckedAt224 p038CheckedAt240

private theorem p038CheckedAt0Size64 : audit (ShapeBank.check p038) 0 64 = true :=
  @audit_join _ 0 32 32 p038CheckedAt0Size32 p038CheckedAt32Size32

private theorem p038CheckedAt64Size64 : audit (ShapeBank.check p038) 64 64 = true :=
  @audit_join _ 64 32 32 p038CheckedAt64Size32 p038CheckedAt96Size32

private theorem p038CheckedAt128Size64 : audit (ShapeBank.check p038) 128 64 = true :=
  @audit_join _ 128 32 32 p038CheckedAt128Size32 p038CheckedAt160Size32

private theorem p038CheckedAt192Size64 : audit (ShapeBank.check p038) 192 64 = true :=
  @audit_join _ 192 32 32 p038CheckedAt192Size32 p038CheckedAt224Size32

private theorem p038CheckedAt0Size128 : audit (ShapeBank.check p038) 0 128 = true :=
  @audit_join _ 0 64 64 p038CheckedAt0Size64 p038CheckedAt64Size64

private theorem p038CheckedAt128Size128 : audit (ShapeBank.check p038) 128 128 = true :=
  @audit_join _ 128 64 64 p038CheckedAt128Size64 p038CheckedAt192Size64

private theorem p038CheckedAt0Size256 : audit (ShapeBank.check p038) 0 256 = true :=
  @audit_join _ 0 128 128 p038CheckedAt0Size128 p038CheckedAt128Size128

theorem p038Checked : ShapeBank.Valid p038 256 :=
  fun i hi => audit_at p038CheckedAt0Size256 (Nat.zero_le i) hi

end Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskReplay.ShapeTables

end

section

namespace Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskReplay.ShapeTables

set_option maxRecDepth 65536
set_option maxHeartbeats 0

private theorem p039CheckedAt0 : audit (ShapeBank.check p039) 0 16 = true := by decide +kernel

private theorem p039CheckedAt16 : audit (ShapeBank.check p039) 16 16 = true := by decide +kernel

private theorem p039CheckedAt32 : audit (ShapeBank.check p039) 32 16 = true := by decide +kernel

private theorem p039CheckedAt48 : audit (ShapeBank.check p039) 48 16 = true := by decide +kernel

private theorem p039CheckedAt64 : audit (ShapeBank.check p039) 64 16 = true := by decide +kernel

private theorem p039CheckedAt80 : audit (ShapeBank.check p039) 80 16 = true := by decide +kernel

private theorem p039CheckedAt96 : audit (ShapeBank.check p039) 96 16 = true := by decide +kernel

private theorem p039CheckedAt112 : audit (ShapeBank.check p039) 112 16 = true := by decide +kernel

private theorem p039CheckedAt128 : audit (ShapeBank.check p039) 128 16 = true := by decide +kernel

private theorem p039CheckedAt144 : audit (ShapeBank.check p039) 144 16 = true := by decide +kernel

private theorem p039CheckedAt160 : audit (ShapeBank.check p039) 160 16 = true := by decide +kernel

private theorem p039CheckedAt176 : audit (ShapeBank.check p039) 176 16 = true := by decide +kernel

private theorem p039CheckedAt192 : audit (ShapeBank.check p039) 192 16 = true := by decide +kernel

private theorem p039CheckedAt208 : audit (ShapeBank.check p039) 208 16 = true := by decide +kernel

private theorem p039CheckedAt224 : audit (ShapeBank.check p039) 224 16 = true := by decide +kernel

private theorem p039CheckedAt240 : audit (ShapeBank.check p039) 240 16 = true := by decide +kernel

private theorem p039CheckedAt0Size32 : audit (ShapeBank.check p039) 0 32 = true :=
  @audit_join _ 0 16 16 p039CheckedAt0 p039CheckedAt16

private theorem p039CheckedAt32Size32 : audit (ShapeBank.check p039) 32 32 = true :=
  @audit_join _ 32 16 16 p039CheckedAt32 p039CheckedAt48

private theorem p039CheckedAt64Size32 : audit (ShapeBank.check p039) 64 32 = true :=
  @audit_join _ 64 16 16 p039CheckedAt64 p039CheckedAt80

private theorem p039CheckedAt96Size32 : audit (ShapeBank.check p039) 96 32 = true :=
  @audit_join _ 96 16 16 p039CheckedAt96 p039CheckedAt112

private theorem p039CheckedAt128Size32 : audit (ShapeBank.check p039) 128 32 = true :=
  @audit_join _ 128 16 16 p039CheckedAt128 p039CheckedAt144

private theorem p039CheckedAt160Size32 : audit (ShapeBank.check p039) 160 32 = true :=
  @audit_join _ 160 16 16 p039CheckedAt160 p039CheckedAt176

private theorem p039CheckedAt192Size32 : audit (ShapeBank.check p039) 192 32 = true :=
  @audit_join _ 192 16 16 p039CheckedAt192 p039CheckedAt208

private theorem p039CheckedAt224Size32 : audit (ShapeBank.check p039) 224 32 = true :=
  @audit_join _ 224 16 16 p039CheckedAt224 p039CheckedAt240

private theorem p039CheckedAt0Size64 : audit (ShapeBank.check p039) 0 64 = true :=
  @audit_join _ 0 32 32 p039CheckedAt0Size32 p039CheckedAt32Size32

private theorem p039CheckedAt64Size64 : audit (ShapeBank.check p039) 64 64 = true :=
  @audit_join _ 64 32 32 p039CheckedAt64Size32 p039CheckedAt96Size32

private theorem p039CheckedAt128Size64 : audit (ShapeBank.check p039) 128 64 = true :=
  @audit_join _ 128 32 32 p039CheckedAt128Size32 p039CheckedAt160Size32

private theorem p039CheckedAt192Size64 : audit (ShapeBank.check p039) 192 64 = true :=
  @audit_join _ 192 32 32 p039CheckedAt192Size32 p039CheckedAt224Size32

private theorem p039CheckedAt0Size128 : audit (ShapeBank.check p039) 0 128 = true :=
  @audit_join _ 0 64 64 p039CheckedAt0Size64 p039CheckedAt64Size64

private theorem p039CheckedAt128Size128 : audit (ShapeBank.check p039) 128 128 = true :=
  @audit_join _ 128 64 64 p039CheckedAt128Size64 p039CheckedAt192Size64

private theorem p039CheckedAt0Size256 : audit (ShapeBank.check p039) 0 256 = true :=
  @audit_join _ 0 128 128 p039CheckedAt0Size128 p039CheckedAt128Size128

theorem p039Checked : ShapeBank.Valid p039 256 :=
  fun i hi => audit_at p039CheckedAt0Size256 (Nat.zero_le i) hi

end Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskReplay.ShapeTables

end
