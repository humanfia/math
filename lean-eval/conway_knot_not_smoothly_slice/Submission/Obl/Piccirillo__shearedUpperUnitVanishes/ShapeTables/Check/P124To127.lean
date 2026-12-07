-- Adapted from LOT o145, 15bdda61 at 15bdda615153, Submission/Obl/Piccirillo__shearedGridReducedLeeRank/ShapeTables/Check/P124To127.lean.
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskShapeBank
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.ShapeTables.Data.P124To127

section

namespace Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskReplay.ShapeTables

set_option maxRecDepth 65536
set_option maxHeartbeats 0

private theorem p124CheckedAt0 : audit (ShapeBank.check p124) 0 16 = true := by decide +kernel

private theorem p124CheckedAt16 : audit (ShapeBank.check p124) 16 16 = true := by decide +kernel

private theorem p124CheckedAt32 : audit (ShapeBank.check p124) 32 16 = true := by decide +kernel

private theorem p124CheckedAt48 : audit (ShapeBank.check p124) 48 16 = true := by decide +kernel

private theorem p124CheckedAt64 : audit (ShapeBank.check p124) 64 16 = true := by decide +kernel

private theorem p124CheckedAt80 : audit (ShapeBank.check p124) 80 16 = true := by decide +kernel

private theorem p124CheckedAt96 : audit (ShapeBank.check p124) 96 16 = true := by decide +kernel

private theorem p124CheckedAt112 : audit (ShapeBank.check p124) 112 16 = true := by decide +kernel

private theorem p124CheckedAt128 : audit (ShapeBank.check p124) 128 16 = true := by decide +kernel

private theorem p124CheckedAt144 : audit (ShapeBank.check p124) 144 16 = true := by decide +kernel

private theorem p124CheckedAt160 : audit (ShapeBank.check p124) 160 16 = true := by decide +kernel

private theorem p124CheckedAt176 : audit (ShapeBank.check p124) 176 16 = true := by decide +kernel

private theorem p124CheckedAt192 : audit (ShapeBank.check p124) 192 16 = true := by decide +kernel

private theorem p124CheckedAt208 : audit (ShapeBank.check p124) 208 16 = true := by decide +kernel

private theorem p124CheckedAt224 : audit (ShapeBank.check p124) 224 16 = true := by decide +kernel

private theorem p124CheckedAt240 : audit (ShapeBank.check p124) 240 16 = true := by decide +kernel

private theorem p124CheckedAt0Size32 : audit (ShapeBank.check p124) 0 32 = true :=
  @audit_join _ 0 16 16 p124CheckedAt0 p124CheckedAt16

private theorem p124CheckedAt32Size32 : audit (ShapeBank.check p124) 32 32 = true :=
  @audit_join _ 32 16 16 p124CheckedAt32 p124CheckedAt48

private theorem p124CheckedAt64Size32 : audit (ShapeBank.check p124) 64 32 = true :=
  @audit_join _ 64 16 16 p124CheckedAt64 p124CheckedAt80

private theorem p124CheckedAt96Size32 : audit (ShapeBank.check p124) 96 32 = true :=
  @audit_join _ 96 16 16 p124CheckedAt96 p124CheckedAt112

private theorem p124CheckedAt128Size32 : audit (ShapeBank.check p124) 128 32 = true :=
  @audit_join _ 128 16 16 p124CheckedAt128 p124CheckedAt144

private theorem p124CheckedAt160Size32 : audit (ShapeBank.check p124) 160 32 = true :=
  @audit_join _ 160 16 16 p124CheckedAt160 p124CheckedAt176

private theorem p124CheckedAt192Size32 : audit (ShapeBank.check p124) 192 32 = true :=
  @audit_join _ 192 16 16 p124CheckedAt192 p124CheckedAt208

private theorem p124CheckedAt224Size32 : audit (ShapeBank.check p124) 224 32 = true :=
  @audit_join _ 224 16 16 p124CheckedAt224 p124CheckedAt240

private theorem p124CheckedAt0Size64 : audit (ShapeBank.check p124) 0 64 = true :=
  @audit_join _ 0 32 32 p124CheckedAt0Size32 p124CheckedAt32Size32

private theorem p124CheckedAt64Size64 : audit (ShapeBank.check p124) 64 64 = true :=
  @audit_join _ 64 32 32 p124CheckedAt64Size32 p124CheckedAt96Size32

private theorem p124CheckedAt128Size64 : audit (ShapeBank.check p124) 128 64 = true :=
  @audit_join _ 128 32 32 p124CheckedAt128Size32 p124CheckedAt160Size32

private theorem p124CheckedAt192Size64 : audit (ShapeBank.check p124) 192 64 = true :=
  @audit_join _ 192 32 32 p124CheckedAt192Size32 p124CheckedAt224Size32

private theorem p124CheckedAt0Size128 : audit (ShapeBank.check p124) 0 128 = true :=
  @audit_join _ 0 64 64 p124CheckedAt0Size64 p124CheckedAt64Size64

private theorem p124CheckedAt128Size128 : audit (ShapeBank.check p124) 128 128 = true :=
  @audit_join _ 128 64 64 p124CheckedAt128Size64 p124CheckedAt192Size64

private theorem p124CheckedAt0Size256 : audit (ShapeBank.check p124) 0 256 = true :=
  @audit_join _ 0 128 128 p124CheckedAt0Size128 p124CheckedAt128Size128

theorem p124Checked : ShapeBank.Valid p124 256 :=
  fun i hi => audit_at p124CheckedAt0Size256 (Nat.zero_le i) hi

end Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskReplay.ShapeTables

end

section

namespace Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskReplay.ShapeTables

set_option maxRecDepth 65536
set_option maxHeartbeats 0

private theorem p125CheckedAt0 : audit (ShapeBank.check p125) 0 16 = true := by decide +kernel

private theorem p125CheckedAt16 : audit (ShapeBank.check p125) 16 16 = true := by decide +kernel

private theorem p125CheckedAt32 : audit (ShapeBank.check p125) 32 16 = true := by decide +kernel

private theorem p125CheckedAt48 : audit (ShapeBank.check p125) 48 16 = true := by decide +kernel

private theorem p125CheckedAt64 : audit (ShapeBank.check p125) 64 16 = true := by decide +kernel

private theorem p125CheckedAt80 : audit (ShapeBank.check p125) 80 16 = true := by decide +kernel

private theorem p125CheckedAt96 : audit (ShapeBank.check p125) 96 16 = true := by decide +kernel

private theorem p125CheckedAt112 : audit (ShapeBank.check p125) 112 16 = true := by decide +kernel

private theorem p125CheckedAt128 : audit (ShapeBank.check p125) 128 16 = true := by decide +kernel

private theorem p125CheckedAt144 : audit (ShapeBank.check p125) 144 16 = true := by decide +kernel

private theorem p125CheckedAt160 : audit (ShapeBank.check p125) 160 16 = true := by decide +kernel

private theorem p125CheckedAt176 : audit (ShapeBank.check p125) 176 16 = true := by decide +kernel

private theorem p125CheckedAt192 : audit (ShapeBank.check p125) 192 16 = true := by decide +kernel

private theorem p125CheckedAt208 : audit (ShapeBank.check p125) 208 16 = true := by decide +kernel

private theorem p125CheckedAt224 : audit (ShapeBank.check p125) 224 16 = true := by decide +kernel

private theorem p125CheckedAt240 : audit (ShapeBank.check p125) 240 16 = true := by decide +kernel

private theorem p125CheckedAt0Size32 : audit (ShapeBank.check p125) 0 32 = true :=
  @audit_join _ 0 16 16 p125CheckedAt0 p125CheckedAt16

private theorem p125CheckedAt32Size32 : audit (ShapeBank.check p125) 32 32 = true :=
  @audit_join _ 32 16 16 p125CheckedAt32 p125CheckedAt48

private theorem p125CheckedAt64Size32 : audit (ShapeBank.check p125) 64 32 = true :=
  @audit_join _ 64 16 16 p125CheckedAt64 p125CheckedAt80

private theorem p125CheckedAt96Size32 : audit (ShapeBank.check p125) 96 32 = true :=
  @audit_join _ 96 16 16 p125CheckedAt96 p125CheckedAt112

private theorem p125CheckedAt128Size32 : audit (ShapeBank.check p125) 128 32 = true :=
  @audit_join _ 128 16 16 p125CheckedAt128 p125CheckedAt144

private theorem p125CheckedAt160Size32 : audit (ShapeBank.check p125) 160 32 = true :=
  @audit_join _ 160 16 16 p125CheckedAt160 p125CheckedAt176

private theorem p125CheckedAt192Size32 : audit (ShapeBank.check p125) 192 32 = true :=
  @audit_join _ 192 16 16 p125CheckedAt192 p125CheckedAt208

private theorem p125CheckedAt224Size32 : audit (ShapeBank.check p125) 224 32 = true :=
  @audit_join _ 224 16 16 p125CheckedAt224 p125CheckedAt240

private theorem p125CheckedAt0Size64 : audit (ShapeBank.check p125) 0 64 = true :=
  @audit_join _ 0 32 32 p125CheckedAt0Size32 p125CheckedAt32Size32

private theorem p125CheckedAt64Size64 : audit (ShapeBank.check p125) 64 64 = true :=
  @audit_join _ 64 32 32 p125CheckedAt64Size32 p125CheckedAt96Size32

private theorem p125CheckedAt128Size64 : audit (ShapeBank.check p125) 128 64 = true :=
  @audit_join _ 128 32 32 p125CheckedAt128Size32 p125CheckedAt160Size32

private theorem p125CheckedAt192Size64 : audit (ShapeBank.check p125) 192 64 = true :=
  @audit_join _ 192 32 32 p125CheckedAt192Size32 p125CheckedAt224Size32

private theorem p125CheckedAt0Size128 : audit (ShapeBank.check p125) 0 128 = true :=
  @audit_join _ 0 64 64 p125CheckedAt0Size64 p125CheckedAt64Size64

private theorem p125CheckedAt128Size128 : audit (ShapeBank.check p125) 128 128 = true :=
  @audit_join _ 128 64 64 p125CheckedAt128Size64 p125CheckedAt192Size64

private theorem p125CheckedAt0Size256 : audit (ShapeBank.check p125) 0 256 = true :=
  @audit_join _ 0 128 128 p125CheckedAt0Size128 p125CheckedAt128Size128

theorem p125Checked : ShapeBank.Valid p125 256 :=
  fun i hi => audit_at p125CheckedAt0Size256 (Nat.zero_le i) hi

end Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskReplay.ShapeTables

end

section

namespace Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskReplay.ShapeTables

set_option maxRecDepth 65536
set_option maxHeartbeats 0

private theorem p126CheckedAt0 : audit (ShapeBank.check p126) 0 16 = true := by decide +kernel

private theorem p126CheckedAt16 : audit (ShapeBank.check p126) 16 16 = true := by decide +kernel

private theorem p126CheckedAt32 : audit (ShapeBank.check p126) 32 16 = true := by decide +kernel

private theorem p126CheckedAt48 : audit (ShapeBank.check p126) 48 16 = true := by decide +kernel

private theorem p126CheckedAt64 : audit (ShapeBank.check p126) 64 16 = true := by decide +kernel

private theorem p126CheckedAt80 : audit (ShapeBank.check p126) 80 16 = true := by decide +kernel

private theorem p126CheckedAt96 : audit (ShapeBank.check p126) 96 16 = true := by decide +kernel

private theorem p126CheckedAt112 : audit (ShapeBank.check p126) 112 16 = true := by decide +kernel

private theorem p126CheckedAt128 : audit (ShapeBank.check p126) 128 16 = true := by decide +kernel

private theorem p126CheckedAt144 : audit (ShapeBank.check p126) 144 16 = true := by decide +kernel

private theorem p126CheckedAt160 : audit (ShapeBank.check p126) 160 16 = true := by decide +kernel

private theorem p126CheckedAt176 : audit (ShapeBank.check p126) 176 16 = true := by decide +kernel

private theorem p126CheckedAt192 : audit (ShapeBank.check p126) 192 16 = true := by decide +kernel

private theorem p126CheckedAt208 : audit (ShapeBank.check p126) 208 16 = true := by decide +kernel

private theorem p126CheckedAt224 : audit (ShapeBank.check p126) 224 16 = true := by decide +kernel

private theorem p126CheckedAt240 : audit (ShapeBank.check p126) 240 16 = true := by decide +kernel

private theorem p126CheckedAt0Size32 : audit (ShapeBank.check p126) 0 32 = true :=
  @audit_join _ 0 16 16 p126CheckedAt0 p126CheckedAt16

private theorem p126CheckedAt32Size32 : audit (ShapeBank.check p126) 32 32 = true :=
  @audit_join _ 32 16 16 p126CheckedAt32 p126CheckedAt48

private theorem p126CheckedAt64Size32 : audit (ShapeBank.check p126) 64 32 = true :=
  @audit_join _ 64 16 16 p126CheckedAt64 p126CheckedAt80

private theorem p126CheckedAt96Size32 : audit (ShapeBank.check p126) 96 32 = true :=
  @audit_join _ 96 16 16 p126CheckedAt96 p126CheckedAt112

private theorem p126CheckedAt128Size32 : audit (ShapeBank.check p126) 128 32 = true :=
  @audit_join _ 128 16 16 p126CheckedAt128 p126CheckedAt144

private theorem p126CheckedAt160Size32 : audit (ShapeBank.check p126) 160 32 = true :=
  @audit_join _ 160 16 16 p126CheckedAt160 p126CheckedAt176

private theorem p126CheckedAt192Size32 : audit (ShapeBank.check p126) 192 32 = true :=
  @audit_join _ 192 16 16 p126CheckedAt192 p126CheckedAt208

private theorem p126CheckedAt224Size32 : audit (ShapeBank.check p126) 224 32 = true :=
  @audit_join _ 224 16 16 p126CheckedAt224 p126CheckedAt240

private theorem p126CheckedAt0Size64 : audit (ShapeBank.check p126) 0 64 = true :=
  @audit_join _ 0 32 32 p126CheckedAt0Size32 p126CheckedAt32Size32

private theorem p126CheckedAt64Size64 : audit (ShapeBank.check p126) 64 64 = true :=
  @audit_join _ 64 32 32 p126CheckedAt64Size32 p126CheckedAt96Size32

private theorem p126CheckedAt128Size64 : audit (ShapeBank.check p126) 128 64 = true :=
  @audit_join _ 128 32 32 p126CheckedAt128Size32 p126CheckedAt160Size32

private theorem p126CheckedAt192Size64 : audit (ShapeBank.check p126) 192 64 = true :=
  @audit_join _ 192 32 32 p126CheckedAt192Size32 p126CheckedAt224Size32

private theorem p126CheckedAt0Size128 : audit (ShapeBank.check p126) 0 128 = true :=
  @audit_join _ 0 64 64 p126CheckedAt0Size64 p126CheckedAt64Size64

private theorem p126CheckedAt128Size128 : audit (ShapeBank.check p126) 128 128 = true :=
  @audit_join _ 128 64 64 p126CheckedAt128Size64 p126CheckedAt192Size64

private theorem p126CheckedAt0Size256 : audit (ShapeBank.check p126) 0 256 = true :=
  @audit_join _ 0 128 128 p126CheckedAt0Size128 p126CheckedAt128Size128

theorem p126Checked : ShapeBank.Valid p126 256 :=
  fun i hi => audit_at p126CheckedAt0Size256 (Nat.zero_le i) hi

end Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskReplay.ShapeTables

end

section

namespace Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskReplay.ShapeTables

set_option maxRecDepth 65536
set_option maxHeartbeats 0

private theorem p127CheckedAt0 : audit (ShapeBank.check p127) 0 16 = true := by decide +kernel

private theorem p127CheckedAt16 : audit (ShapeBank.check p127) 16 16 = true := by decide +kernel

private theorem p127CheckedAt32 : audit (ShapeBank.check p127) 32 16 = true := by decide +kernel

private theorem p127CheckedAt48 : audit (ShapeBank.check p127) 48 16 = true := by decide +kernel

private theorem p127CheckedAt64 : audit (ShapeBank.check p127) 64 16 = true := by decide +kernel

private theorem p127CheckedAt80 : audit (ShapeBank.check p127) 80 16 = true := by decide +kernel

private theorem p127CheckedAt96 : audit (ShapeBank.check p127) 96 16 = true := by decide +kernel

private theorem p127CheckedAt112 : audit (ShapeBank.check p127) 112 16 = true := by decide +kernel

private theorem p127CheckedAt128 : audit (ShapeBank.check p127) 128 16 = true := by decide +kernel

private theorem p127CheckedAt144 : audit (ShapeBank.check p127) 144 16 = true := by decide +kernel

private theorem p127CheckedAt160 : audit (ShapeBank.check p127) 160 16 = true := by decide +kernel

private theorem p127CheckedAt176 : audit (ShapeBank.check p127) 176 16 = true := by decide +kernel

private theorem p127CheckedAt192 : audit (ShapeBank.check p127) 192 16 = true := by decide +kernel

private theorem p127CheckedAt208 : audit (ShapeBank.check p127) 208 16 = true := by decide +kernel

private theorem p127CheckedAt224 : audit (ShapeBank.check p127) 224 16 = true := by decide +kernel

private theorem p127CheckedAt240 : audit (ShapeBank.check p127) 240 16 = true := by decide +kernel

private theorem p127CheckedAt0Size32 : audit (ShapeBank.check p127) 0 32 = true :=
  @audit_join _ 0 16 16 p127CheckedAt0 p127CheckedAt16

private theorem p127CheckedAt32Size32 : audit (ShapeBank.check p127) 32 32 = true :=
  @audit_join _ 32 16 16 p127CheckedAt32 p127CheckedAt48

private theorem p127CheckedAt64Size32 : audit (ShapeBank.check p127) 64 32 = true :=
  @audit_join _ 64 16 16 p127CheckedAt64 p127CheckedAt80

private theorem p127CheckedAt96Size32 : audit (ShapeBank.check p127) 96 32 = true :=
  @audit_join _ 96 16 16 p127CheckedAt96 p127CheckedAt112

private theorem p127CheckedAt128Size32 : audit (ShapeBank.check p127) 128 32 = true :=
  @audit_join _ 128 16 16 p127CheckedAt128 p127CheckedAt144

private theorem p127CheckedAt160Size32 : audit (ShapeBank.check p127) 160 32 = true :=
  @audit_join _ 160 16 16 p127CheckedAt160 p127CheckedAt176

private theorem p127CheckedAt192Size32 : audit (ShapeBank.check p127) 192 32 = true :=
  @audit_join _ 192 16 16 p127CheckedAt192 p127CheckedAt208

private theorem p127CheckedAt224Size32 : audit (ShapeBank.check p127) 224 32 = true :=
  @audit_join _ 224 16 16 p127CheckedAt224 p127CheckedAt240

private theorem p127CheckedAt0Size64 : audit (ShapeBank.check p127) 0 64 = true :=
  @audit_join _ 0 32 32 p127CheckedAt0Size32 p127CheckedAt32Size32

private theorem p127CheckedAt64Size64 : audit (ShapeBank.check p127) 64 64 = true :=
  @audit_join _ 64 32 32 p127CheckedAt64Size32 p127CheckedAt96Size32

private theorem p127CheckedAt128Size64 : audit (ShapeBank.check p127) 128 64 = true :=
  @audit_join _ 128 32 32 p127CheckedAt128Size32 p127CheckedAt160Size32

private theorem p127CheckedAt192Size64 : audit (ShapeBank.check p127) 192 64 = true :=
  @audit_join _ 192 32 32 p127CheckedAt192Size32 p127CheckedAt224Size32

private theorem p127CheckedAt0Size128 : audit (ShapeBank.check p127) 0 128 = true :=
  @audit_join _ 0 64 64 p127CheckedAt0Size64 p127CheckedAt64Size64

private theorem p127CheckedAt128Size128 : audit (ShapeBank.check p127) 128 128 = true :=
  @audit_join _ 128 64 64 p127CheckedAt128Size64 p127CheckedAt192Size64

private theorem p127CheckedAt0Size256 : audit (ShapeBank.check p127) 0 256 = true :=
  @audit_join _ 0 128 128 p127CheckedAt0Size128 p127CheckedAt128Size128

theorem p127Checked : ShapeBank.Valid p127 256 :=
  fun i hi => audit_at p127CheckedAt0Size256 (Nat.zero_le i) hi

end Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskReplay.ShapeTables

end
