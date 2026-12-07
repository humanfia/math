-- Adapted from LOT o145, 15bdda61 at 15bdda615153, Submission/Obl/Piccirillo__shearedGridReducedLeeRank/ShapeTables/Check/P140To143.lean.
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskShapeBank
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.ShapeTables.Data.P140To143

section

namespace Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskReplay.ShapeTables

set_option maxRecDepth 65536
set_option maxHeartbeats 0

private theorem p140CheckedAt0 : audit (ShapeBank.check p140) 0 16 = true := by decide +kernel

private theorem p140CheckedAt16 : audit (ShapeBank.check p140) 16 16 = true := by decide +kernel

private theorem p140CheckedAt32 : audit (ShapeBank.check p140) 32 16 = true := by decide +kernel

private theorem p140CheckedAt48 : audit (ShapeBank.check p140) 48 16 = true := by decide +kernel

private theorem p140CheckedAt64 : audit (ShapeBank.check p140) 64 16 = true := by decide +kernel

private theorem p140CheckedAt80 : audit (ShapeBank.check p140) 80 16 = true := by decide +kernel

private theorem p140CheckedAt96 : audit (ShapeBank.check p140) 96 16 = true := by decide +kernel

private theorem p140CheckedAt112 : audit (ShapeBank.check p140) 112 16 = true := by decide +kernel

private theorem p140CheckedAt128 : audit (ShapeBank.check p140) 128 16 = true := by decide +kernel

private theorem p140CheckedAt144 : audit (ShapeBank.check p140) 144 16 = true := by decide +kernel

private theorem p140CheckedAt160 : audit (ShapeBank.check p140) 160 16 = true := by decide +kernel

private theorem p140CheckedAt176 : audit (ShapeBank.check p140) 176 16 = true := by decide +kernel

private theorem p140CheckedAt192 : audit (ShapeBank.check p140) 192 16 = true := by decide +kernel

private theorem p140CheckedAt208 : audit (ShapeBank.check p140) 208 16 = true := by decide +kernel

private theorem p140CheckedAt224 : audit (ShapeBank.check p140) 224 16 = true := by decide +kernel

private theorem p140CheckedAt240 : audit (ShapeBank.check p140) 240 16 = true := by decide +kernel

private theorem p140CheckedAt0Size32 : audit (ShapeBank.check p140) 0 32 = true :=
  @audit_join _ 0 16 16 p140CheckedAt0 p140CheckedAt16

private theorem p140CheckedAt32Size32 : audit (ShapeBank.check p140) 32 32 = true :=
  @audit_join _ 32 16 16 p140CheckedAt32 p140CheckedAt48

private theorem p140CheckedAt64Size32 : audit (ShapeBank.check p140) 64 32 = true :=
  @audit_join _ 64 16 16 p140CheckedAt64 p140CheckedAt80

private theorem p140CheckedAt96Size32 : audit (ShapeBank.check p140) 96 32 = true :=
  @audit_join _ 96 16 16 p140CheckedAt96 p140CheckedAt112

private theorem p140CheckedAt128Size32 : audit (ShapeBank.check p140) 128 32 = true :=
  @audit_join _ 128 16 16 p140CheckedAt128 p140CheckedAt144

private theorem p140CheckedAt160Size32 : audit (ShapeBank.check p140) 160 32 = true :=
  @audit_join _ 160 16 16 p140CheckedAt160 p140CheckedAt176

private theorem p140CheckedAt192Size32 : audit (ShapeBank.check p140) 192 32 = true :=
  @audit_join _ 192 16 16 p140CheckedAt192 p140CheckedAt208

private theorem p140CheckedAt224Size32 : audit (ShapeBank.check p140) 224 32 = true :=
  @audit_join _ 224 16 16 p140CheckedAt224 p140CheckedAt240

private theorem p140CheckedAt0Size64 : audit (ShapeBank.check p140) 0 64 = true :=
  @audit_join _ 0 32 32 p140CheckedAt0Size32 p140CheckedAt32Size32

private theorem p140CheckedAt64Size64 : audit (ShapeBank.check p140) 64 64 = true :=
  @audit_join _ 64 32 32 p140CheckedAt64Size32 p140CheckedAt96Size32

private theorem p140CheckedAt128Size64 : audit (ShapeBank.check p140) 128 64 = true :=
  @audit_join _ 128 32 32 p140CheckedAt128Size32 p140CheckedAt160Size32

private theorem p140CheckedAt192Size64 : audit (ShapeBank.check p140) 192 64 = true :=
  @audit_join _ 192 32 32 p140CheckedAt192Size32 p140CheckedAt224Size32

private theorem p140CheckedAt0Size128 : audit (ShapeBank.check p140) 0 128 = true :=
  @audit_join _ 0 64 64 p140CheckedAt0Size64 p140CheckedAt64Size64

private theorem p140CheckedAt128Size128 : audit (ShapeBank.check p140) 128 128 = true :=
  @audit_join _ 128 64 64 p140CheckedAt128Size64 p140CheckedAt192Size64

private theorem p140CheckedAt0Size256 : audit (ShapeBank.check p140) 0 256 = true :=
  @audit_join _ 0 128 128 p140CheckedAt0Size128 p140CheckedAt128Size128

theorem p140Checked : ShapeBank.Valid p140 256 :=
  fun i hi => audit_at p140CheckedAt0Size256 (Nat.zero_le i) hi

end Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskReplay.ShapeTables

end

section

namespace Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskReplay.ShapeTables

set_option maxRecDepth 65536
set_option maxHeartbeats 0

private theorem p141CheckedAt0 : audit (ShapeBank.check p141) 0 16 = true := by decide +kernel

private theorem p141CheckedAt16 : audit (ShapeBank.check p141) 16 16 = true := by decide +kernel

private theorem p141CheckedAt32 : audit (ShapeBank.check p141) 32 16 = true := by decide +kernel

private theorem p141CheckedAt48 : audit (ShapeBank.check p141) 48 16 = true := by decide +kernel

private theorem p141CheckedAt64 : audit (ShapeBank.check p141) 64 16 = true := by decide +kernel

private theorem p141CheckedAt80 : audit (ShapeBank.check p141) 80 16 = true := by decide +kernel

private theorem p141CheckedAt96 : audit (ShapeBank.check p141) 96 16 = true := by decide +kernel

private theorem p141CheckedAt112 : audit (ShapeBank.check p141) 112 16 = true := by decide +kernel

private theorem p141CheckedAt128 : audit (ShapeBank.check p141) 128 16 = true := by decide +kernel

private theorem p141CheckedAt144 : audit (ShapeBank.check p141) 144 16 = true := by decide +kernel

private theorem p141CheckedAt160 : audit (ShapeBank.check p141) 160 16 = true := by decide +kernel

private theorem p141CheckedAt176 : audit (ShapeBank.check p141) 176 16 = true := by decide +kernel

private theorem p141CheckedAt192 : audit (ShapeBank.check p141) 192 16 = true := by decide +kernel

private theorem p141CheckedAt208 : audit (ShapeBank.check p141) 208 16 = true := by decide +kernel

private theorem p141CheckedAt224 : audit (ShapeBank.check p141) 224 16 = true := by decide +kernel

private theorem p141CheckedAt240 : audit (ShapeBank.check p141) 240 16 = true := by decide +kernel

private theorem p141CheckedAt0Size32 : audit (ShapeBank.check p141) 0 32 = true :=
  @audit_join _ 0 16 16 p141CheckedAt0 p141CheckedAt16

private theorem p141CheckedAt32Size32 : audit (ShapeBank.check p141) 32 32 = true :=
  @audit_join _ 32 16 16 p141CheckedAt32 p141CheckedAt48

private theorem p141CheckedAt64Size32 : audit (ShapeBank.check p141) 64 32 = true :=
  @audit_join _ 64 16 16 p141CheckedAt64 p141CheckedAt80

private theorem p141CheckedAt96Size32 : audit (ShapeBank.check p141) 96 32 = true :=
  @audit_join _ 96 16 16 p141CheckedAt96 p141CheckedAt112

private theorem p141CheckedAt128Size32 : audit (ShapeBank.check p141) 128 32 = true :=
  @audit_join _ 128 16 16 p141CheckedAt128 p141CheckedAt144

private theorem p141CheckedAt160Size32 : audit (ShapeBank.check p141) 160 32 = true :=
  @audit_join _ 160 16 16 p141CheckedAt160 p141CheckedAt176

private theorem p141CheckedAt192Size32 : audit (ShapeBank.check p141) 192 32 = true :=
  @audit_join _ 192 16 16 p141CheckedAt192 p141CheckedAt208

private theorem p141CheckedAt224Size32 : audit (ShapeBank.check p141) 224 32 = true :=
  @audit_join _ 224 16 16 p141CheckedAt224 p141CheckedAt240

private theorem p141CheckedAt0Size64 : audit (ShapeBank.check p141) 0 64 = true :=
  @audit_join _ 0 32 32 p141CheckedAt0Size32 p141CheckedAt32Size32

private theorem p141CheckedAt64Size64 : audit (ShapeBank.check p141) 64 64 = true :=
  @audit_join _ 64 32 32 p141CheckedAt64Size32 p141CheckedAt96Size32

private theorem p141CheckedAt128Size64 : audit (ShapeBank.check p141) 128 64 = true :=
  @audit_join _ 128 32 32 p141CheckedAt128Size32 p141CheckedAt160Size32

private theorem p141CheckedAt192Size64 : audit (ShapeBank.check p141) 192 64 = true :=
  @audit_join _ 192 32 32 p141CheckedAt192Size32 p141CheckedAt224Size32

private theorem p141CheckedAt0Size128 : audit (ShapeBank.check p141) 0 128 = true :=
  @audit_join _ 0 64 64 p141CheckedAt0Size64 p141CheckedAt64Size64

private theorem p141CheckedAt128Size128 : audit (ShapeBank.check p141) 128 128 = true :=
  @audit_join _ 128 64 64 p141CheckedAt128Size64 p141CheckedAt192Size64

private theorem p141CheckedAt0Size256 : audit (ShapeBank.check p141) 0 256 = true :=
  @audit_join _ 0 128 128 p141CheckedAt0Size128 p141CheckedAt128Size128

theorem p141Checked : ShapeBank.Valid p141 256 :=
  fun i hi => audit_at p141CheckedAt0Size256 (Nat.zero_le i) hi

end Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskReplay.ShapeTables

end

section

namespace Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskReplay.ShapeTables

set_option maxRecDepth 65536
set_option maxHeartbeats 0

private theorem p142CheckedAt0 : audit (ShapeBank.check p142) 0 16 = true := by decide +kernel

private theorem p142CheckedAt16 : audit (ShapeBank.check p142) 16 16 = true := by decide +kernel

private theorem p142CheckedAt32 : audit (ShapeBank.check p142) 32 16 = true := by decide +kernel

private theorem p142CheckedAt48 : audit (ShapeBank.check p142) 48 16 = true := by decide +kernel

private theorem p142CheckedAt64 : audit (ShapeBank.check p142) 64 16 = true := by decide +kernel

private theorem p142CheckedAt80 : audit (ShapeBank.check p142) 80 16 = true := by decide +kernel

private theorem p142CheckedAt96 : audit (ShapeBank.check p142) 96 16 = true := by decide +kernel

private theorem p142CheckedAt112 : audit (ShapeBank.check p142) 112 16 = true := by decide +kernel

private theorem p142CheckedAt128 : audit (ShapeBank.check p142) 128 16 = true := by decide +kernel

private theorem p142CheckedAt144 : audit (ShapeBank.check p142) 144 16 = true := by decide +kernel

private theorem p142CheckedAt160 : audit (ShapeBank.check p142) 160 16 = true := by decide +kernel

private theorem p142CheckedAt176 : audit (ShapeBank.check p142) 176 16 = true := by decide +kernel

private theorem p142CheckedAt192 : audit (ShapeBank.check p142) 192 16 = true := by decide +kernel

private theorem p142CheckedAt208 : audit (ShapeBank.check p142) 208 16 = true := by decide +kernel

private theorem p142CheckedAt224 : audit (ShapeBank.check p142) 224 16 = true := by decide +kernel

private theorem p142CheckedAt240 : audit (ShapeBank.check p142) 240 16 = true := by decide +kernel

private theorem p142CheckedAt0Size32 : audit (ShapeBank.check p142) 0 32 = true :=
  @audit_join _ 0 16 16 p142CheckedAt0 p142CheckedAt16

private theorem p142CheckedAt32Size32 : audit (ShapeBank.check p142) 32 32 = true :=
  @audit_join _ 32 16 16 p142CheckedAt32 p142CheckedAt48

private theorem p142CheckedAt64Size32 : audit (ShapeBank.check p142) 64 32 = true :=
  @audit_join _ 64 16 16 p142CheckedAt64 p142CheckedAt80

private theorem p142CheckedAt96Size32 : audit (ShapeBank.check p142) 96 32 = true :=
  @audit_join _ 96 16 16 p142CheckedAt96 p142CheckedAt112

private theorem p142CheckedAt128Size32 : audit (ShapeBank.check p142) 128 32 = true :=
  @audit_join _ 128 16 16 p142CheckedAt128 p142CheckedAt144

private theorem p142CheckedAt160Size32 : audit (ShapeBank.check p142) 160 32 = true :=
  @audit_join _ 160 16 16 p142CheckedAt160 p142CheckedAt176

private theorem p142CheckedAt192Size32 : audit (ShapeBank.check p142) 192 32 = true :=
  @audit_join _ 192 16 16 p142CheckedAt192 p142CheckedAt208

private theorem p142CheckedAt224Size32 : audit (ShapeBank.check p142) 224 32 = true :=
  @audit_join _ 224 16 16 p142CheckedAt224 p142CheckedAt240

private theorem p142CheckedAt0Size64 : audit (ShapeBank.check p142) 0 64 = true :=
  @audit_join _ 0 32 32 p142CheckedAt0Size32 p142CheckedAt32Size32

private theorem p142CheckedAt64Size64 : audit (ShapeBank.check p142) 64 64 = true :=
  @audit_join _ 64 32 32 p142CheckedAt64Size32 p142CheckedAt96Size32

private theorem p142CheckedAt128Size64 : audit (ShapeBank.check p142) 128 64 = true :=
  @audit_join _ 128 32 32 p142CheckedAt128Size32 p142CheckedAt160Size32

private theorem p142CheckedAt192Size64 : audit (ShapeBank.check p142) 192 64 = true :=
  @audit_join _ 192 32 32 p142CheckedAt192Size32 p142CheckedAt224Size32

private theorem p142CheckedAt0Size128 : audit (ShapeBank.check p142) 0 128 = true :=
  @audit_join _ 0 64 64 p142CheckedAt0Size64 p142CheckedAt64Size64

private theorem p142CheckedAt128Size128 : audit (ShapeBank.check p142) 128 128 = true :=
  @audit_join _ 128 64 64 p142CheckedAt128Size64 p142CheckedAt192Size64

private theorem p142CheckedAt0Size256 : audit (ShapeBank.check p142) 0 256 = true :=
  @audit_join _ 0 128 128 p142CheckedAt0Size128 p142CheckedAt128Size128

theorem p142Checked : ShapeBank.Valid p142 256 :=
  fun i hi => audit_at p142CheckedAt0Size256 (Nat.zero_le i) hi

end Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskReplay.ShapeTables

end

section

namespace Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskReplay.ShapeTables

set_option maxRecDepth 65536
set_option maxHeartbeats 0

private theorem p143CheckedAt0 : audit (ShapeBank.check p143) 0 16 = true := by decide +kernel

private theorem p143CheckedAt16 : audit (ShapeBank.check p143) 16 16 = true := by decide +kernel

private theorem p143CheckedAt32 : audit (ShapeBank.check p143) 32 16 = true := by decide +kernel

private theorem p143CheckedAt48 : audit (ShapeBank.check p143) 48 16 = true := by decide +kernel

private theorem p143CheckedAt64 : audit (ShapeBank.check p143) 64 16 = true := by decide +kernel

private theorem p143CheckedAt80 : audit (ShapeBank.check p143) 80 16 = true := by decide +kernel

private theorem p143CheckedAt96 : audit (ShapeBank.check p143) 96 16 = true := by decide +kernel

private theorem p143CheckedAt112 : audit (ShapeBank.check p143) 112 16 = true := by decide +kernel

private theorem p143CheckedAt128 : audit (ShapeBank.check p143) 128 16 = true := by decide +kernel

private theorem p143CheckedAt144 : audit (ShapeBank.check p143) 144 16 = true := by decide +kernel

private theorem p143CheckedAt160 : audit (ShapeBank.check p143) 160 16 = true := by decide +kernel

private theorem p143CheckedAt176 : audit (ShapeBank.check p143) 176 16 = true := by decide +kernel

private theorem p143CheckedAt192 : audit (ShapeBank.check p143) 192 16 = true := by decide +kernel

private theorem p143CheckedAt208 : audit (ShapeBank.check p143) 208 16 = true := by decide +kernel

private theorem p143CheckedAt224 : audit (ShapeBank.check p143) 224 16 = true := by decide +kernel

private theorem p143CheckedAt240 : audit (ShapeBank.check p143) 240 16 = true := by decide +kernel

private theorem p143CheckedAt0Size32 : audit (ShapeBank.check p143) 0 32 = true :=
  @audit_join _ 0 16 16 p143CheckedAt0 p143CheckedAt16

private theorem p143CheckedAt32Size32 : audit (ShapeBank.check p143) 32 32 = true :=
  @audit_join _ 32 16 16 p143CheckedAt32 p143CheckedAt48

private theorem p143CheckedAt64Size32 : audit (ShapeBank.check p143) 64 32 = true :=
  @audit_join _ 64 16 16 p143CheckedAt64 p143CheckedAt80

private theorem p143CheckedAt96Size32 : audit (ShapeBank.check p143) 96 32 = true :=
  @audit_join _ 96 16 16 p143CheckedAt96 p143CheckedAt112

private theorem p143CheckedAt128Size32 : audit (ShapeBank.check p143) 128 32 = true :=
  @audit_join _ 128 16 16 p143CheckedAt128 p143CheckedAt144

private theorem p143CheckedAt160Size32 : audit (ShapeBank.check p143) 160 32 = true :=
  @audit_join _ 160 16 16 p143CheckedAt160 p143CheckedAt176

private theorem p143CheckedAt192Size32 : audit (ShapeBank.check p143) 192 32 = true :=
  @audit_join _ 192 16 16 p143CheckedAt192 p143CheckedAt208

private theorem p143CheckedAt224Size32 : audit (ShapeBank.check p143) 224 32 = true :=
  @audit_join _ 224 16 16 p143CheckedAt224 p143CheckedAt240

private theorem p143CheckedAt0Size64 : audit (ShapeBank.check p143) 0 64 = true :=
  @audit_join _ 0 32 32 p143CheckedAt0Size32 p143CheckedAt32Size32

private theorem p143CheckedAt64Size64 : audit (ShapeBank.check p143) 64 64 = true :=
  @audit_join _ 64 32 32 p143CheckedAt64Size32 p143CheckedAt96Size32

private theorem p143CheckedAt128Size64 : audit (ShapeBank.check p143) 128 64 = true :=
  @audit_join _ 128 32 32 p143CheckedAt128Size32 p143CheckedAt160Size32

private theorem p143CheckedAt192Size64 : audit (ShapeBank.check p143) 192 64 = true :=
  @audit_join _ 192 32 32 p143CheckedAt192Size32 p143CheckedAt224Size32

private theorem p143CheckedAt0Size128 : audit (ShapeBank.check p143) 0 128 = true :=
  @audit_join _ 0 64 64 p143CheckedAt0Size64 p143CheckedAt64Size64

private theorem p143CheckedAt128Size128 : audit (ShapeBank.check p143) 128 128 = true :=
  @audit_join _ 128 64 64 p143CheckedAt128Size64 p143CheckedAt192Size64

private theorem p143CheckedAt0Size256 : audit (ShapeBank.check p143) 0 256 = true :=
  @audit_join _ 0 128 128 p143CheckedAt0Size128 p143CheckedAt128Size128

theorem p143Checked : ShapeBank.Valid p143 256 :=
  fun i hi => audit_at p143CheckedAt0Size256 (Nat.zero_le i) hi

end Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskReplay.ShapeTables

end
