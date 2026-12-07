-- Adapted from LOT o145, 15bdda61 at 15bdda615153, Submission/Obl/Piccirillo__shearedGridReducedLeeRank/ShapeTables/Check/P116To119.lean.
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskShapeBank
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.ShapeTables.Data.P116To119

section

namespace Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskReplay.ShapeTables

set_option maxRecDepth 65536
set_option maxHeartbeats 0

private theorem p116CheckedAt0 : audit (ShapeBank.check p116) 0 16 = true := by decide +kernel

private theorem p116CheckedAt16 : audit (ShapeBank.check p116) 16 16 = true := by decide +kernel

private theorem p116CheckedAt32 : audit (ShapeBank.check p116) 32 16 = true := by decide +kernel

private theorem p116CheckedAt48 : audit (ShapeBank.check p116) 48 16 = true := by decide +kernel

private theorem p116CheckedAt64 : audit (ShapeBank.check p116) 64 16 = true := by decide +kernel

private theorem p116CheckedAt80 : audit (ShapeBank.check p116) 80 16 = true := by decide +kernel

private theorem p116CheckedAt96 : audit (ShapeBank.check p116) 96 16 = true := by decide +kernel

private theorem p116CheckedAt112 : audit (ShapeBank.check p116) 112 16 = true := by decide +kernel

private theorem p116CheckedAt128 : audit (ShapeBank.check p116) 128 16 = true := by decide +kernel

private theorem p116CheckedAt144 : audit (ShapeBank.check p116) 144 16 = true := by decide +kernel

private theorem p116CheckedAt160 : audit (ShapeBank.check p116) 160 16 = true := by decide +kernel

private theorem p116CheckedAt176 : audit (ShapeBank.check p116) 176 16 = true := by decide +kernel

private theorem p116CheckedAt192 : audit (ShapeBank.check p116) 192 16 = true := by decide +kernel

private theorem p116CheckedAt208 : audit (ShapeBank.check p116) 208 16 = true := by decide +kernel

private theorem p116CheckedAt224 : audit (ShapeBank.check p116) 224 16 = true := by decide +kernel

private theorem p116CheckedAt240 : audit (ShapeBank.check p116) 240 16 = true := by decide +kernel

private theorem p116CheckedAt0Size32 : audit (ShapeBank.check p116) 0 32 = true :=
  @audit_join _ 0 16 16 p116CheckedAt0 p116CheckedAt16

private theorem p116CheckedAt32Size32 : audit (ShapeBank.check p116) 32 32 = true :=
  @audit_join _ 32 16 16 p116CheckedAt32 p116CheckedAt48

private theorem p116CheckedAt64Size32 : audit (ShapeBank.check p116) 64 32 = true :=
  @audit_join _ 64 16 16 p116CheckedAt64 p116CheckedAt80

private theorem p116CheckedAt96Size32 : audit (ShapeBank.check p116) 96 32 = true :=
  @audit_join _ 96 16 16 p116CheckedAt96 p116CheckedAt112

private theorem p116CheckedAt128Size32 : audit (ShapeBank.check p116) 128 32 = true :=
  @audit_join _ 128 16 16 p116CheckedAt128 p116CheckedAt144

private theorem p116CheckedAt160Size32 : audit (ShapeBank.check p116) 160 32 = true :=
  @audit_join _ 160 16 16 p116CheckedAt160 p116CheckedAt176

private theorem p116CheckedAt192Size32 : audit (ShapeBank.check p116) 192 32 = true :=
  @audit_join _ 192 16 16 p116CheckedAt192 p116CheckedAt208

private theorem p116CheckedAt224Size32 : audit (ShapeBank.check p116) 224 32 = true :=
  @audit_join _ 224 16 16 p116CheckedAt224 p116CheckedAt240

private theorem p116CheckedAt0Size64 : audit (ShapeBank.check p116) 0 64 = true :=
  @audit_join _ 0 32 32 p116CheckedAt0Size32 p116CheckedAt32Size32

private theorem p116CheckedAt64Size64 : audit (ShapeBank.check p116) 64 64 = true :=
  @audit_join _ 64 32 32 p116CheckedAt64Size32 p116CheckedAt96Size32

private theorem p116CheckedAt128Size64 : audit (ShapeBank.check p116) 128 64 = true :=
  @audit_join _ 128 32 32 p116CheckedAt128Size32 p116CheckedAt160Size32

private theorem p116CheckedAt192Size64 : audit (ShapeBank.check p116) 192 64 = true :=
  @audit_join _ 192 32 32 p116CheckedAt192Size32 p116CheckedAt224Size32

private theorem p116CheckedAt0Size128 : audit (ShapeBank.check p116) 0 128 = true :=
  @audit_join _ 0 64 64 p116CheckedAt0Size64 p116CheckedAt64Size64

private theorem p116CheckedAt128Size128 : audit (ShapeBank.check p116) 128 128 = true :=
  @audit_join _ 128 64 64 p116CheckedAt128Size64 p116CheckedAt192Size64

private theorem p116CheckedAt0Size256 : audit (ShapeBank.check p116) 0 256 = true :=
  @audit_join _ 0 128 128 p116CheckedAt0Size128 p116CheckedAt128Size128

theorem p116Checked : ShapeBank.Valid p116 256 :=
  fun i hi => audit_at p116CheckedAt0Size256 (Nat.zero_le i) hi

end Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskReplay.ShapeTables

end

section

namespace Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskReplay.ShapeTables

set_option maxRecDepth 65536
set_option maxHeartbeats 0

private theorem p117CheckedAt0 : audit (ShapeBank.check p117) 0 16 = true := by decide +kernel

private theorem p117CheckedAt16 : audit (ShapeBank.check p117) 16 16 = true := by decide +kernel

private theorem p117CheckedAt32 : audit (ShapeBank.check p117) 32 16 = true := by decide +kernel

private theorem p117CheckedAt48 : audit (ShapeBank.check p117) 48 16 = true := by decide +kernel

private theorem p117CheckedAt64 : audit (ShapeBank.check p117) 64 16 = true := by decide +kernel

private theorem p117CheckedAt80 : audit (ShapeBank.check p117) 80 16 = true := by decide +kernel

private theorem p117CheckedAt96 : audit (ShapeBank.check p117) 96 16 = true := by decide +kernel

private theorem p117CheckedAt112 : audit (ShapeBank.check p117) 112 16 = true := by decide +kernel

private theorem p117CheckedAt128 : audit (ShapeBank.check p117) 128 16 = true := by decide +kernel

private theorem p117CheckedAt144 : audit (ShapeBank.check p117) 144 16 = true := by decide +kernel

private theorem p117CheckedAt160 : audit (ShapeBank.check p117) 160 16 = true := by decide +kernel

private theorem p117CheckedAt176 : audit (ShapeBank.check p117) 176 16 = true := by decide +kernel

private theorem p117CheckedAt192 : audit (ShapeBank.check p117) 192 16 = true := by decide +kernel

private theorem p117CheckedAt208 : audit (ShapeBank.check p117) 208 16 = true := by decide +kernel

private theorem p117CheckedAt224 : audit (ShapeBank.check p117) 224 16 = true := by decide +kernel

private theorem p117CheckedAt240 : audit (ShapeBank.check p117) 240 16 = true := by decide +kernel

private theorem p117CheckedAt0Size32 : audit (ShapeBank.check p117) 0 32 = true :=
  @audit_join _ 0 16 16 p117CheckedAt0 p117CheckedAt16

private theorem p117CheckedAt32Size32 : audit (ShapeBank.check p117) 32 32 = true :=
  @audit_join _ 32 16 16 p117CheckedAt32 p117CheckedAt48

private theorem p117CheckedAt64Size32 : audit (ShapeBank.check p117) 64 32 = true :=
  @audit_join _ 64 16 16 p117CheckedAt64 p117CheckedAt80

private theorem p117CheckedAt96Size32 : audit (ShapeBank.check p117) 96 32 = true :=
  @audit_join _ 96 16 16 p117CheckedAt96 p117CheckedAt112

private theorem p117CheckedAt128Size32 : audit (ShapeBank.check p117) 128 32 = true :=
  @audit_join _ 128 16 16 p117CheckedAt128 p117CheckedAt144

private theorem p117CheckedAt160Size32 : audit (ShapeBank.check p117) 160 32 = true :=
  @audit_join _ 160 16 16 p117CheckedAt160 p117CheckedAt176

private theorem p117CheckedAt192Size32 : audit (ShapeBank.check p117) 192 32 = true :=
  @audit_join _ 192 16 16 p117CheckedAt192 p117CheckedAt208

private theorem p117CheckedAt224Size32 : audit (ShapeBank.check p117) 224 32 = true :=
  @audit_join _ 224 16 16 p117CheckedAt224 p117CheckedAt240

private theorem p117CheckedAt0Size64 : audit (ShapeBank.check p117) 0 64 = true :=
  @audit_join _ 0 32 32 p117CheckedAt0Size32 p117CheckedAt32Size32

private theorem p117CheckedAt64Size64 : audit (ShapeBank.check p117) 64 64 = true :=
  @audit_join _ 64 32 32 p117CheckedAt64Size32 p117CheckedAt96Size32

private theorem p117CheckedAt128Size64 : audit (ShapeBank.check p117) 128 64 = true :=
  @audit_join _ 128 32 32 p117CheckedAt128Size32 p117CheckedAt160Size32

private theorem p117CheckedAt192Size64 : audit (ShapeBank.check p117) 192 64 = true :=
  @audit_join _ 192 32 32 p117CheckedAt192Size32 p117CheckedAt224Size32

private theorem p117CheckedAt0Size128 : audit (ShapeBank.check p117) 0 128 = true :=
  @audit_join _ 0 64 64 p117CheckedAt0Size64 p117CheckedAt64Size64

private theorem p117CheckedAt128Size128 : audit (ShapeBank.check p117) 128 128 = true :=
  @audit_join _ 128 64 64 p117CheckedAt128Size64 p117CheckedAt192Size64

private theorem p117CheckedAt0Size256 : audit (ShapeBank.check p117) 0 256 = true :=
  @audit_join _ 0 128 128 p117CheckedAt0Size128 p117CheckedAt128Size128

theorem p117Checked : ShapeBank.Valid p117 256 :=
  fun i hi => audit_at p117CheckedAt0Size256 (Nat.zero_le i) hi

end Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskReplay.ShapeTables

end

section

namespace Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskReplay.ShapeTables

set_option maxRecDepth 65536
set_option maxHeartbeats 0

private theorem p118CheckedAt0 : audit (ShapeBank.check p118) 0 16 = true := by decide +kernel

private theorem p118CheckedAt16 : audit (ShapeBank.check p118) 16 16 = true := by decide +kernel

private theorem p118CheckedAt32 : audit (ShapeBank.check p118) 32 16 = true := by decide +kernel

private theorem p118CheckedAt48 : audit (ShapeBank.check p118) 48 16 = true := by decide +kernel

private theorem p118CheckedAt64 : audit (ShapeBank.check p118) 64 16 = true := by decide +kernel

private theorem p118CheckedAt80 : audit (ShapeBank.check p118) 80 16 = true := by decide +kernel

private theorem p118CheckedAt96 : audit (ShapeBank.check p118) 96 16 = true := by decide +kernel

private theorem p118CheckedAt112 : audit (ShapeBank.check p118) 112 16 = true := by decide +kernel

private theorem p118CheckedAt128 : audit (ShapeBank.check p118) 128 16 = true := by decide +kernel

private theorem p118CheckedAt144 : audit (ShapeBank.check p118) 144 16 = true := by decide +kernel

private theorem p118CheckedAt160 : audit (ShapeBank.check p118) 160 16 = true := by decide +kernel

private theorem p118CheckedAt176 : audit (ShapeBank.check p118) 176 16 = true := by decide +kernel

private theorem p118CheckedAt192 : audit (ShapeBank.check p118) 192 16 = true := by decide +kernel

private theorem p118CheckedAt208 : audit (ShapeBank.check p118) 208 16 = true := by decide +kernel

private theorem p118CheckedAt224 : audit (ShapeBank.check p118) 224 16 = true := by decide +kernel

private theorem p118CheckedAt240 : audit (ShapeBank.check p118) 240 16 = true := by decide +kernel

private theorem p118CheckedAt0Size32 : audit (ShapeBank.check p118) 0 32 = true :=
  @audit_join _ 0 16 16 p118CheckedAt0 p118CheckedAt16

private theorem p118CheckedAt32Size32 : audit (ShapeBank.check p118) 32 32 = true :=
  @audit_join _ 32 16 16 p118CheckedAt32 p118CheckedAt48

private theorem p118CheckedAt64Size32 : audit (ShapeBank.check p118) 64 32 = true :=
  @audit_join _ 64 16 16 p118CheckedAt64 p118CheckedAt80

private theorem p118CheckedAt96Size32 : audit (ShapeBank.check p118) 96 32 = true :=
  @audit_join _ 96 16 16 p118CheckedAt96 p118CheckedAt112

private theorem p118CheckedAt128Size32 : audit (ShapeBank.check p118) 128 32 = true :=
  @audit_join _ 128 16 16 p118CheckedAt128 p118CheckedAt144

private theorem p118CheckedAt160Size32 : audit (ShapeBank.check p118) 160 32 = true :=
  @audit_join _ 160 16 16 p118CheckedAt160 p118CheckedAt176

private theorem p118CheckedAt192Size32 : audit (ShapeBank.check p118) 192 32 = true :=
  @audit_join _ 192 16 16 p118CheckedAt192 p118CheckedAt208

private theorem p118CheckedAt224Size32 : audit (ShapeBank.check p118) 224 32 = true :=
  @audit_join _ 224 16 16 p118CheckedAt224 p118CheckedAt240

private theorem p118CheckedAt0Size64 : audit (ShapeBank.check p118) 0 64 = true :=
  @audit_join _ 0 32 32 p118CheckedAt0Size32 p118CheckedAt32Size32

private theorem p118CheckedAt64Size64 : audit (ShapeBank.check p118) 64 64 = true :=
  @audit_join _ 64 32 32 p118CheckedAt64Size32 p118CheckedAt96Size32

private theorem p118CheckedAt128Size64 : audit (ShapeBank.check p118) 128 64 = true :=
  @audit_join _ 128 32 32 p118CheckedAt128Size32 p118CheckedAt160Size32

private theorem p118CheckedAt192Size64 : audit (ShapeBank.check p118) 192 64 = true :=
  @audit_join _ 192 32 32 p118CheckedAt192Size32 p118CheckedAt224Size32

private theorem p118CheckedAt0Size128 : audit (ShapeBank.check p118) 0 128 = true :=
  @audit_join _ 0 64 64 p118CheckedAt0Size64 p118CheckedAt64Size64

private theorem p118CheckedAt128Size128 : audit (ShapeBank.check p118) 128 128 = true :=
  @audit_join _ 128 64 64 p118CheckedAt128Size64 p118CheckedAt192Size64

private theorem p118CheckedAt0Size256 : audit (ShapeBank.check p118) 0 256 = true :=
  @audit_join _ 0 128 128 p118CheckedAt0Size128 p118CheckedAt128Size128

theorem p118Checked : ShapeBank.Valid p118 256 :=
  fun i hi => audit_at p118CheckedAt0Size256 (Nat.zero_le i) hi

end Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskReplay.ShapeTables

end

section

namespace Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskReplay.ShapeTables

set_option maxRecDepth 65536
set_option maxHeartbeats 0

private theorem p119CheckedAt0 : audit (ShapeBank.check p119) 0 16 = true := by decide +kernel

private theorem p119CheckedAt16 : audit (ShapeBank.check p119) 16 16 = true := by decide +kernel

private theorem p119CheckedAt32 : audit (ShapeBank.check p119) 32 16 = true := by decide +kernel

private theorem p119CheckedAt48 : audit (ShapeBank.check p119) 48 16 = true := by decide +kernel

private theorem p119CheckedAt64 : audit (ShapeBank.check p119) 64 16 = true := by decide +kernel

private theorem p119CheckedAt80 : audit (ShapeBank.check p119) 80 16 = true := by decide +kernel

private theorem p119CheckedAt96 : audit (ShapeBank.check p119) 96 16 = true := by decide +kernel

private theorem p119CheckedAt112 : audit (ShapeBank.check p119) 112 16 = true := by decide +kernel

private theorem p119CheckedAt128 : audit (ShapeBank.check p119) 128 16 = true := by decide +kernel

private theorem p119CheckedAt144 : audit (ShapeBank.check p119) 144 16 = true := by decide +kernel

private theorem p119CheckedAt160 : audit (ShapeBank.check p119) 160 16 = true := by decide +kernel

private theorem p119CheckedAt176 : audit (ShapeBank.check p119) 176 16 = true := by decide +kernel

private theorem p119CheckedAt192 : audit (ShapeBank.check p119) 192 16 = true := by decide +kernel

private theorem p119CheckedAt208 : audit (ShapeBank.check p119) 208 16 = true := by decide +kernel

private theorem p119CheckedAt224 : audit (ShapeBank.check p119) 224 16 = true := by decide +kernel

private theorem p119CheckedAt240 : audit (ShapeBank.check p119) 240 16 = true := by decide +kernel

private theorem p119CheckedAt0Size32 : audit (ShapeBank.check p119) 0 32 = true :=
  @audit_join _ 0 16 16 p119CheckedAt0 p119CheckedAt16

private theorem p119CheckedAt32Size32 : audit (ShapeBank.check p119) 32 32 = true :=
  @audit_join _ 32 16 16 p119CheckedAt32 p119CheckedAt48

private theorem p119CheckedAt64Size32 : audit (ShapeBank.check p119) 64 32 = true :=
  @audit_join _ 64 16 16 p119CheckedAt64 p119CheckedAt80

private theorem p119CheckedAt96Size32 : audit (ShapeBank.check p119) 96 32 = true :=
  @audit_join _ 96 16 16 p119CheckedAt96 p119CheckedAt112

private theorem p119CheckedAt128Size32 : audit (ShapeBank.check p119) 128 32 = true :=
  @audit_join _ 128 16 16 p119CheckedAt128 p119CheckedAt144

private theorem p119CheckedAt160Size32 : audit (ShapeBank.check p119) 160 32 = true :=
  @audit_join _ 160 16 16 p119CheckedAt160 p119CheckedAt176

private theorem p119CheckedAt192Size32 : audit (ShapeBank.check p119) 192 32 = true :=
  @audit_join _ 192 16 16 p119CheckedAt192 p119CheckedAt208

private theorem p119CheckedAt224Size32 : audit (ShapeBank.check p119) 224 32 = true :=
  @audit_join _ 224 16 16 p119CheckedAt224 p119CheckedAt240

private theorem p119CheckedAt0Size64 : audit (ShapeBank.check p119) 0 64 = true :=
  @audit_join _ 0 32 32 p119CheckedAt0Size32 p119CheckedAt32Size32

private theorem p119CheckedAt64Size64 : audit (ShapeBank.check p119) 64 64 = true :=
  @audit_join _ 64 32 32 p119CheckedAt64Size32 p119CheckedAt96Size32

private theorem p119CheckedAt128Size64 : audit (ShapeBank.check p119) 128 64 = true :=
  @audit_join _ 128 32 32 p119CheckedAt128Size32 p119CheckedAt160Size32

private theorem p119CheckedAt192Size64 : audit (ShapeBank.check p119) 192 64 = true :=
  @audit_join _ 192 32 32 p119CheckedAt192Size32 p119CheckedAt224Size32

private theorem p119CheckedAt0Size128 : audit (ShapeBank.check p119) 0 128 = true :=
  @audit_join _ 0 64 64 p119CheckedAt0Size64 p119CheckedAt64Size64

private theorem p119CheckedAt128Size128 : audit (ShapeBank.check p119) 128 128 = true :=
  @audit_join _ 128 64 64 p119CheckedAt128Size64 p119CheckedAt192Size64

private theorem p119CheckedAt0Size256 : audit (ShapeBank.check p119) 0 256 = true :=
  @audit_join _ 0 128 128 p119CheckedAt0Size128 p119CheckedAt128Size128

theorem p119Checked : ShapeBank.Valid p119 256 :=
  fun i hi => audit_at p119CheckedAt0Size256 (Nat.zero_le i) hi

end Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskReplay.ShapeTables

end
