-- Adapted from LOT o145, 15bdda61 at 15bdda615153, Submission/Obl/Piccirillo__shearedGridReducedLeeRank/ShapeTables/Check/P080To083.lean.
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskShapeBank
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.ShapeTables.Data.P080To083

section

namespace Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskReplay.ShapeTables

set_option maxRecDepth 65536
set_option maxHeartbeats 0

private theorem p080CheckedAt0 : audit (ShapeBank.check p080) 0 16 = true := by decide +kernel

private theorem p080CheckedAt16 : audit (ShapeBank.check p080) 16 16 = true := by decide +kernel

private theorem p080CheckedAt32 : audit (ShapeBank.check p080) 32 16 = true := by decide +kernel

private theorem p080CheckedAt48 : audit (ShapeBank.check p080) 48 16 = true := by decide +kernel

private theorem p080CheckedAt64 : audit (ShapeBank.check p080) 64 16 = true := by decide +kernel

private theorem p080CheckedAt80 : audit (ShapeBank.check p080) 80 16 = true := by decide +kernel

private theorem p080CheckedAt96 : audit (ShapeBank.check p080) 96 16 = true := by decide +kernel

private theorem p080CheckedAt112 : audit (ShapeBank.check p080) 112 16 = true := by decide +kernel

private theorem p080CheckedAt128 : audit (ShapeBank.check p080) 128 16 = true := by decide +kernel

private theorem p080CheckedAt144 : audit (ShapeBank.check p080) 144 16 = true := by decide +kernel

private theorem p080CheckedAt160 : audit (ShapeBank.check p080) 160 16 = true := by decide +kernel

private theorem p080CheckedAt176 : audit (ShapeBank.check p080) 176 16 = true := by decide +kernel

private theorem p080CheckedAt192 : audit (ShapeBank.check p080) 192 16 = true := by decide +kernel

private theorem p080CheckedAt208 : audit (ShapeBank.check p080) 208 16 = true := by decide +kernel

private theorem p080CheckedAt224 : audit (ShapeBank.check p080) 224 16 = true := by decide +kernel

private theorem p080CheckedAt240 : audit (ShapeBank.check p080) 240 16 = true := by decide +kernel

private theorem p080CheckedAt0Size32 : audit (ShapeBank.check p080) 0 32 = true :=
  @audit_join _ 0 16 16 p080CheckedAt0 p080CheckedAt16

private theorem p080CheckedAt32Size32 : audit (ShapeBank.check p080) 32 32 = true :=
  @audit_join _ 32 16 16 p080CheckedAt32 p080CheckedAt48

private theorem p080CheckedAt64Size32 : audit (ShapeBank.check p080) 64 32 = true :=
  @audit_join _ 64 16 16 p080CheckedAt64 p080CheckedAt80

private theorem p080CheckedAt96Size32 : audit (ShapeBank.check p080) 96 32 = true :=
  @audit_join _ 96 16 16 p080CheckedAt96 p080CheckedAt112

private theorem p080CheckedAt128Size32 : audit (ShapeBank.check p080) 128 32 = true :=
  @audit_join _ 128 16 16 p080CheckedAt128 p080CheckedAt144

private theorem p080CheckedAt160Size32 : audit (ShapeBank.check p080) 160 32 = true :=
  @audit_join _ 160 16 16 p080CheckedAt160 p080CheckedAt176

private theorem p080CheckedAt192Size32 : audit (ShapeBank.check p080) 192 32 = true :=
  @audit_join _ 192 16 16 p080CheckedAt192 p080CheckedAt208

private theorem p080CheckedAt224Size32 : audit (ShapeBank.check p080) 224 32 = true :=
  @audit_join _ 224 16 16 p080CheckedAt224 p080CheckedAt240

private theorem p080CheckedAt0Size64 : audit (ShapeBank.check p080) 0 64 = true :=
  @audit_join _ 0 32 32 p080CheckedAt0Size32 p080CheckedAt32Size32

private theorem p080CheckedAt64Size64 : audit (ShapeBank.check p080) 64 64 = true :=
  @audit_join _ 64 32 32 p080CheckedAt64Size32 p080CheckedAt96Size32

private theorem p080CheckedAt128Size64 : audit (ShapeBank.check p080) 128 64 = true :=
  @audit_join _ 128 32 32 p080CheckedAt128Size32 p080CheckedAt160Size32

private theorem p080CheckedAt192Size64 : audit (ShapeBank.check p080) 192 64 = true :=
  @audit_join _ 192 32 32 p080CheckedAt192Size32 p080CheckedAt224Size32

private theorem p080CheckedAt0Size128 : audit (ShapeBank.check p080) 0 128 = true :=
  @audit_join _ 0 64 64 p080CheckedAt0Size64 p080CheckedAt64Size64

private theorem p080CheckedAt128Size128 : audit (ShapeBank.check p080) 128 128 = true :=
  @audit_join _ 128 64 64 p080CheckedAt128Size64 p080CheckedAt192Size64

private theorem p080CheckedAt0Size256 : audit (ShapeBank.check p080) 0 256 = true :=
  @audit_join _ 0 128 128 p080CheckedAt0Size128 p080CheckedAt128Size128

theorem p080Checked : ShapeBank.Valid p080 256 :=
  fun i hi => audit_at p080CheckedAt0Size256 (Nat.zero_le i) hi

end Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskReplay.ShapeTables

end

section

namespace Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskReplay.ShapeTables

set_option maxRecDepth 65536
set_option maxHeartbeats 0

private theorem p081CheckedAt0 : audit (ShapeBank.check p081) 0 16 = true := by decide +kernel

private theorem p081CheckedAt16 : audit (ShapeBank.check p081) 16 16 = true := by decide +kernel

private theorem p081CheckedAt32 : audit (ShapeBank.check p081) 32 16 = true := by decide +kernel

private theorem p081CheckedAt48 : audit (ShapeBank.check p081) 48 16 = true := by decide +kernel

private theorem p081CheckedAt64 : audit (ShapeBank.check p081) 64 16 = true := by decide +kernel

private theorem p081CheckedAt80 : audit (ShapeBank.check p081) 80 16 = true := by decide +kernel

private theorem p081CheckedAt96 : audit (ShapeBank.check p081) 96 16 = true := by decide +kernel

private theorem p081CheckedAt112 : audit (ShapeBank.check p081) 112 16 = true := by decide +kernel

private theorem p081CheckedAt128 : audit (ShapeBank.check p081) 128 16 = true := by decide +kernel

private theorem p081CheckedAt144 : audit (ShapeBank.check p081) 144 16 = true := by decide +kernel

private theorem p081CheckedAt160 : audit (ShapeBank.check p081) 160 16 = true := by decide +kernel

private theorem p081CheckedAt176 : audit (ShapeBank.check p081) 176 16 = true := by decide +kernel

private theorem p081CheckedAt192 : audit (ShapeBank.check p081) 192 16 = true := by decide +kernel

private theorem p081CheckedAt208 : audit (ShapeBank.check p081) 208 16 = true := by decide +kernel

private theorem p081CheckedAt224 : audit (ShapeBank.check p081) 224 16 = true := by decide +kernel

private theorem p081CheckedAt240 : audit (ShapeBank.check p081) 240 16 = true := by decide +kernel

private theorem p081CheckedAt0Size32 : audit (ShapeBank.check p081) 0 32 = true :=
  @audit_join _ 0 16 16 p081CheckedAt0 p081CheckedAt16

private theorem p081CheckedAt32Size32 : audit (ShapeBank.check p081) 32 32 = true :=
  @audit_join _ 32 16 16 p081CheckedAt32 p081CheckedAt48

private theorem p081CheckedAt64Size32 : audit (ShapeBank.check p081) 64 32 = true :=
  @audit_join _ 64 16 16 p081CheckedAt64 p081CheckedAt80

private theorem p081CheckedAt96Size32 : audit (ShapeBank.check p081) 96 32 = true :=
  @audit_join _ 96 16 16 p081CheckedAt96 p081CheckedAt112

private theorem p081CheckedAt128Size32 : audit (ShapeBank.check p081) 128 32 = true :=
  @audit_join _ 128 16 16 p081CheckedAt128 p081CheckedAt144

private theorem p081CheckedAt160Size32 : audit (ShapeBank.check p081) 160 32 = true :=
  @audit_join _ 160 16 16 p081CheckedAt160 p081CheckedAt176

private theorem p081CheckedAt192Size32 : audit (ShapeBank.check p081) 192 32 = true :=
  @audit_join _ 192 16 16 p081CheckedAt192 p081CheckedAt208

private theorem p081CheckedAt224Size32 : audit (ShapeBank.check p081) 224 32 = true :=
  @audit_join _ 224 16 16 p081CheckedAt224 p081CheckedAt240

private theorem p081CheckedAt0Size64 : audit (ShapeBank.check p081) 0 64 = true :=
  @audit_join _ 0 32 32 p081CheckedAt0Size32 p081CheckedAt32Size32

private theorem p081CheckedAt64Size64 : audit (ShapeBank.check p081) 64 64 = true :=
  @audit_join _ 64 32 32 p081CheckedAt64Size32 p081CheckedAt96Size32

private theorem p081CheckedAt128Size64 : audit (ShapeBank.check p081) 128 64 = true :=
  @audit_join _ 128 32 32 p081CheckedAt128Size32 p081CheckedAt160Size32

private theorem p081CheckedAt192Size64 : audit (ShapeBank.check p081) 192 64 = true :=
  @audit_join _ 192 32 32 p081CheckedAt192Size32 p081CheckedAt224Size32

private theorem p081CheckedAt0Size128 : audit (ShapeBank.check p081) 0 128 = true :=
  @audit_join _ 0 64 64 p081CheckedAt0Size64 p081CheckedAt64Size64

private theorem p081CheckedAt128Size128 : audit (ShapeBank.check p081) 128 128 = true :=
  @audit_join _ 128 64 64 p081CheckedAt128Size64 p081CheckedAt192Size64

private theorem p081CheckedAt0Size256 : audit (ShapeBank.check p081) 0 256 = true :=
  @audit_join _ 0 128 128 p081CheckedAt0Size128 p081CheckedAt128Size128

theorem p081Checked : ShapeBank.Valid p081 256 :=
  fun i hi => audit_at p081CheckedAt0Size256 (Nat.zero_le i) hi

end Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskReplay.ShapeTables

end

section

namespace Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskReplay.ShapeTables

set_option maxRecDepth 65536
set_option maxHeartbeats 0

private theorem p082CheckedAt0 : audit (ShapeBank.check p082) 0 16 = true := by decide +kernel

private theorem p082CheckedAt16 : audit (ShapeBank.check p082) 16 16 = true := by decide +kernel

private theorem p082CheckedAt32 : audit (ShapeBank.check p082) 32 16 = true := by decide +kernel

private theorem p082CheckedAt48 : audit (ShapeBank.check p082) 48 16 = true := by decide +kernel

private theorem p082CheckedAt64 : audit (ShapeBank.check p082) 64 16 = true := by decide +kernel

private theorem p082CheckedAt80 : audit (ShapeBank.check p082) 80 16 = true := by decide +kernel

private theorem p082CheckedAt96 : audit (ShapeBank.check p082) 96 16 = true := by decide +kernel

private theorem p082CheckedAt112 : audit (ShapeBank.check p082) 112 16 = true := by decide +kernel

private theorem p082CheckedAt128 : audit (ShapeBank.check p082) 128 16 = true := by decide +kernel

private theorem p082CheckedAt144 : audit (ShapeBank.check p082) 144 16 = true := by decide +kernel

private theorem p082CheckedAt160 : audit (ShapeBank.check p082) 160 16 = true := by decide +kernel

private theorem p082CheckedAt176 : audit (ShapeBank.check p082) 176 16 = true := by decide +kernel

private theorem p082CheckedAt192 : audit (ShapeBank.check p082) 192 16 = true := by decide +kernel

private theorem p082CheckedAt208 : audit (ShapeBank.check p082) 208 16 = true := by decide +kernel

private theorem p082CheckedAt224 : audit (ShapeBank.check p082) 224 16 = true := by decide +kernel

private theorem p082CheckedAt240 : audit (ShapeBank.check p082) 240 16 = true := by decide +kernel

private theorem p082CheckedAt0Size32 : audit (ShapeBank.check p082) 0 32 = true :=
  @audit_join _ 0 16 16 p082CheckedAt0 p082CheckedAt16

private theorem p082CheckedAt32Size32 : audit (ShapeBank.check p082) 32 32 = true :=
  @audit_join _ 32 16 16 p082CheckedAt32 p082CheckedAt48

private theorem p082CheckedAt64Size32 : audit (ShapeBank.check p082) 64 32 = true :=
  @audit_join _ 64 16 16 p082CheckedAt64 p082CheckedAt80

private theorem p082CheckedAt96Size32 : audit (ShapeBank.check p082) 96 32 = true :=
  @audit_join _ 96 16 16 p082CheckedAt96 p082CheckedAt112

private theorem p082CheckedAt128Size32 : audit (ShapeBank.check p082) 128 32 = true :=
  @audit_join _ 128 16 16 p082CheckedAt128 p082CheckedAt144

private theorem p082CheckedAt160Size32 : audit (ShapeBank.check p082) 160 32 = true :=
  @audit_join _ 160 16 16 p082CheckedAt160 p082CheckedAt176

private theorem p082CheckedAt192Size32 : audit (ShapeBank.check p082) 192 32 = true :=
  @audit_join _ 192 16 16 p082CheckedAt192 p082CheckedAt208

private theorem p082CheckedAt224Size32 : audit (ShapeBank.check p082) 224 32 = true :=
  @audit_join _ 224 16 16 p082CheckedAt224 p082CheckedAt240

private theorem p082CheckedAt0Size64 : audit (ShapeBank.check p082) 0 64 = true :=
  @audit_join _ 0 32 32 p082CheckedAt0Size32 p082CheckedAt32Size32

private theorem p082CheckedAt64Size64 : audit (ShapeBank.check p082) 64 64 = true :=
  @audit_join _ 64 32 32 p082CheckedAt64Size32 p082CheckedAt96Size32

private theorem p082CheckedAt128Size64 : audit (ShapeBank.check p082) 128 64 = true :=
  @audit_join _ 128 32 32 p082CheckedAt128Size32 p082CheckedAt160Size32

private theorem p082CheckedAt192Size64 : audit (ShapeBank.check p082) 192 64 = true :=
  @audit_join _ 192 32 32 p082CheckedAt192Size32 p082CheckedAt224Size32

private theorem p082CheckedAt0Size128 : audit (ShapeBank.check p082) 0 128 = true :=
  @audit_join _ 0 64 64 p082CheckedAt0Size64 p082CheckedAt64Size64

private theorem p082CheckedAt128Size128 : audit (ShapeBank.check p082) 128 128 = true :=
  @audit_join _ 128 64 64 p082CheckedAt128Size64 p082CheckedAt192Size64

private theorem p082CheckedAt0Size256 : audit (ShapeBank.check p082) 0 256 = true :=
  @audit_join _ 0 128 128 p082CheckedAt0Size128 p082CheckedAt128Size128

theorem p082Checked : ShapeBank.Valid p082 256 :=
  fun i hi => audit_at p082CheckedAt0Size256 (Nat.zero_le i) hi

end Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskReplay.ShapeTables

end

section

namespace Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskReplay.ShapeTables

set_option maxRecDepth 65536
set_option maxHeartbeats 0

private theorem p083CheckedAt0 : audit (ShapeBank.check p083) 0 16 = true := by decide +kernel

private theorem p083CheckedAt16 : audit (ShapeBank.check p083) 16 16 = true := by decide +kernel

private theorem p083CheckedAt32 : audit (ShapeBank.check p083) 32 16 = true := by decide +kernel

private theorem p083CheckedAt48 : audit (ShapeBank.check p083) 48 16 = true := by decide +kernel

private theorem p083CheckedAt64 : audit (ShapeBank.check p083) 64 16 = true := by decide +kernel

private theorem p083CheckedAt80 : audit (ShapeBank.check p083) 80 16 = true := by decide +kernel

private theorem p083CheckedAt96 : audit (ShapeBank.check p083) 96 16 = true := by decide +kernel

private theorem p083CheckedAt112 : audit (ShapeBank.check p083) 112 16 = true := by decide +kernel

private theorem p083CheckedAt128 : audit (ShapeBank.check p083) 128 16 = true := by decide +kernel

private theorem p083CheckedAt144 : audit (ShapeBank.check p083) 144 16 = true := by decide +kernel

private theorem p083CheckedAt160 : audit (ShapeBank.check p083) 160 16 = true := by decide +kernel

private theorem p083CheckedAt176 : audit (ShapeBank.check p083) 176 16 = true := by decide +kernel

private theorem p083CheckedAt192 : audit (ShapeBank.check p083) 192 16 = true := by decide +kernel

private theorem p083CheckedAt208 : audit (ShapeBank.check p083) 208 16 = true := by decide +kernel

private theorem p083CheckedAt224 : audit (ShapeBank.check p083) 224 16 = true := by decide +kernel

private theorem p083CheckedAt240 : audit (ShapeBank.check p083) 240 16 = true := by decide +kernel

private theorem p083CheckedAt0Size32 : audit (ShapeBank.check p083) 0 32 = true :=
  @audit_join _ 0 16 16 p083CheckedAt0 p083CheckedAt16

private theorem p083CheckedAt32Size32 : audit (ShapeBank.check p083) 32 32 = true :=
  @audit_join _ 32 16 16 p083CheckedAt32 p083CheckedAt48

private theorem p083CheckedAt64Size32 : audit (ShapeBank.check p083) 64 32 = true :=
  @audit_join _ 64 16 16 p083CheckedAt64 p083CheckedAt80

private theorem p083CheckedAt96Size32 : audit (ShapeBank.check p083) 96 32 = true :=
  @audit_join _ 96 16 16 p083CheckedAt96 p083CheckedAt112

private theorem p083CheckedAt128Size32 : audit (ShapeBank.check p083) 128 32 = true :=
  @audit_join _ 128 16 16 p083CheckedAt128 p083CheckedAt144

private theorem p083CheckedAt160Size32 : audit (ShapeBank.check p083) 160 32 = true :=
  @audit_join _ 160 16 16 p083CheckedAt160 p083CheckedAt176

private theorem p083CheckedAt192Size32 : audit (ShapeBank.check p083) 192 32 = true :=
  @audit_join _ 192 16 16 p083CheckedAt192 p083CheckedAt208

private theorem p083CheckedAt224Size32 : audit (ShapeBank.check p083) 224 32 = true :=
  @audit_join _ 224 16 16 p083CheckedAt224 p083CheckedAt240

private theorem p083CheckedAt0Size64 : audit (ShapeBank.check p083) 0 64 = true :=
  @audit_join _ 0 32 32 p083CheckedAt0Size32 p083CheckedAt32Size32

private theorem p083CheckedAt64Size64 : audit (ShapeBank.check p083) 64 64 = true :=
  @audit_join _ 64 32 32 p083CheckedAt64Size32 p083CheckedAt96Size32

private theorem p083CheckedAt128Size64 : audit (ShapeBank.check p083) 128 64 = true :=
  @audit_join _ 128 32 32 p083CheckedAt128Size32 p083CheckedAt160Size32

private theorem p083CheckedAt192Size64 : audit (ShapeBank.check p083) 192 64 = true :=
  @audit_join _ 192 32 32 p083CheckedAt192Size32 p083CheckedAt224Size32

private theorem p083CheckedAt0Size128 : audit (ShapeBank.check p083) 0 128 = true :=
  @audit_join _ 0 64 64 p083CheckedAt0Size64 p083CheckedAt64Size64

private theorem p083CheckedAt128Size128 : audit (ShapeBank.check p083) 128 128 = true :=
  @audit_join _ 128 64 64 p083CheckedAt128Size64 p083CheckedAt192Size64

private theorem p083CheckedAt0Size256 : audit (ShapeBank.check p083) 0 256 = true :=
  @audit_join _ 0 128 128 p083CheckedAt0Size128 p083CheckedAt128Size128

theorem p083Checked : ShapeBank.Valid p083 256 :=
  fun i hi => audit_at p083CheckedAt0Size256 (Nat.zero_le i) hi

end Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskReplay.ShapeTables

end
