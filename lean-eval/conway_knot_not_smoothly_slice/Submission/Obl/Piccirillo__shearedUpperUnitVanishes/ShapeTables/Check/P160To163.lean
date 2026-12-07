-- Adapted from LOT o145, 15bdda61 at 15bdda615153, Submission/Obl/Piccirillo__shearedGridReducedLeeRank/ShapeTables/Check/P160To163.lean.
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskShapeBank
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.ShapeTables.Data.P160To163

section

namespace Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskReplay.ShapeTables

set_option maxRecDepth 65536
set_option maxHeartbeats 0

private theorem p160CheckedAt0 : audit (ShapeBank.check p160) 0 16 = true := by decide +kernel

private theorem p160CheckedAt16 : audit (ShapeBank.check p160) 16 16 = true := by decide +kernel

private theorem p160CheckedAt32 : audit (ShapeBank.check p160) 32 16 = true := by decide +kernel

private theorem p160CheckedAt48 : audit (ShapeBank.check p160) 48 16 = true := by decide +kernel

private theorem p160CheckedAt64 : audit (ShapeBank.check p160) 64 16 = true := by decide +kernel

private theorem p160CheckedAt80 : audit (ShapeBank.check p160) 80 16 = true := by decide +kernel

private theorem p160CheckedAt96 : audit (ShapeBank.check p160) 96 16 = true := by decide +kernel

private theorem p160CheckedAt112 : audit (ShapeBank.check p160) 112 16 = true := by decide +kernel

private theorem p160CheckedAt128 : audit (ShapeBank.check p160) 128 16 = true := by decide +kernel

private theorem p160CheckedAt144 : audit (ShapeBank.check p160) 144 16 = true := by decide +kernel

private theorem p160CheckedAt160 : audit (ShapeBank.check p160) 160 16 = true := by decide +kernel

private theorem p160CheckedAt176 : audit (ShapeBank.check p160) 176 16 = true := by decide +kernel

private theorem p160CheckedAt192 : audit (ShapeBank.check p160) 192 16 = true := by decide +kernel

private theorem p160CheckedAt208 : audit (ShapeBank.check p160) 208 16 = true := by decide +kernel

private theorem p160CheckedAt224 : audit (ShapeBank.check p160) 224 16 = true := by decide +kernel

private theorem p160CheckedAt240 : audit (ShapeBank.check p160) 240 16 = true := by decide +kernel

private theorem p160CheckedAt0Size32 : audit (ShapeBank.check p160) 0 32 = true :=
  @audit_join _ 0 16 16 p160CheckedAt0 p160CheckedAt16

private theorem p160CheckedAt32Size32 : audit (ShapeBank.check p160) 32 32 = true :=
  @audit_join _ 32 16 16 p160CheckedAt32 p160CheckedAt48

private theorem p160CheckedAt64Size32 : audit (ShapeBank.check p160) 64 32 = true :=
  @audit_join _ 64 16 16 p160CheckedAt64 p160CheckedAt80

private theorem p160CheckedAt96Size32 : audit (ShapeBank.check p160) 96 32 = true :=
  @audit_join _ 96 16 16 p160CheckedAt96 p160CheckedAt112

private theorem p160CheckedAt128Size32 : audit (ShapeBank.check p160) 128 32 = true :=
  @audit_join _ 128 16 16 p160CheckedAt128 p160CheckedAt144

private theorem p160CheckedAt160Size32 : audit (ShapeBank.check p160) 160 32 = true :=
  @audit_join _ 160 16 16 p160CheckedAt160 p160CheckedAt176

private theorem p160CheckedAt192Size32 : audit (ShapeBank.check p160) 192 32 = true :=
  @audit_join _ 192 16 16 p160CheckedAt192 p160CheckedAt208

private theorem p160CheckedAt224Size32 : audit (ShapeBank.check p160) 224 32 = true :=
  @audit_join _ 224 16 16 p160CheckedAt224 p160CheckedAt240

private theorem p160CheckedAt0Size64 : audit (ShapeBank.check p160) 0 64 = true :=
  @audit_join _ 0 32 32 p160CheckedAt0Size32 p160CheckedAt32Size32

private theorem p160CheckedAt64Size64 : audit (ShapeBank.check p160) 64 64 = true :=
  @audit_join _ 64 32 32 p160CheckedAt64Size32 p160CheckedAt96Size32

private theorem p160CheckedAt128Size64 : audit (ShapeBank.check p160) 128 64 = true :=
  @audit_join _ 128 32 32 p160CheckedAt128Size32 p160CheckedAt160Size32

private theorem p160CheckedAt192Size64 : audit (ShapeBank.check p160) 192 64 = true :=
  @audit_join _ 192 32 32 p160CheckedAt192Size32 p160CheckedAt224Size32

private theorem p160CheckedAt0Size128 : audit (ShapeBank.check p160) 0 128 = true :=
  @audit_join _ 0 64 64 p160CheckedAt0Size64 p160CheckedAt64Size64

private theorem p160CheckedAt128Size128 : audit (ShapeBank.check p160) 128 128 = true :=
  @audit_join _ 128 64 64 p160CheckedAt128Size64 p160CheckedAt192Size64

private theorem p160CheckedAt0Size256 : audit (ShapeBank.check p160) 0 256 = true :=
  @audit_join _ 0 128 128 p160CheckedAt0Size128 p160CheckedAt128Size128

theorem p160Checked : ShapeBank.Valid p160 256 :=
  fun i hi => audit_at p160CheckedAt0Size256 (Nat.zero_le i) hi

end Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskReplay.ShapeTables

end

section

namespace Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskReplay.ShapeTables

set_option maxRecDepth 65536
set_option maxHeartbeats 0

private theorem p161CheckedAt0 : audit (ShapeBank.check p161) 0 16 = true := by decide +kernel

private theorem p161CheckedAt16 : audit (ShapeBank.check p161) 16 16 = true := by decide +kernel

private theorem p161CheckedAt32 : audit (ShapeBank.check p161) 32 16 = true := by decide +kernel

private theorem p161CheckedAt48 : audit (ShapeBank.check p161) 48 16 = true := by decide +kernel

private theorem p161CheckedAt64 : audit (ShapeBank.check p161) 64 16 = true := by decide +kernel

private theorem p161CheckedAt80 : audit (ShapeBank.check p161) 80 16 = true := by decide +kernel

private theorem p161CheckedAt96 : audit (ShapeBank.check p161) 96 16 = true := by decide +kernel

private theorem p161CheckedAt112 : audit (ShapeBank.check p161) 112 16 = true := by decide +kernel

private theorem p161CheckedAt128 : audit (ShapeBank.check p161) 128 16 = true := by decide +kernel

private theorem p161CheckedAt144 : audit (ShapeBank.check p161) 144 16 = true := by decide +kernel

private theorem p161CheckedAt160 : audit (ShapeBank.check p161) 160 16 = true := by decide +kernel

private theorem p161CheckedAt176 : audit (ShapeBank.check p161) 176 16 = true := by decide +kernel

private theorem p161CheckedAt192 : audit (ShapeBank.check p161) 192 16 = true := by decide +kernel

private theorem p161CheckedAt208 : audit (ShapeBank.check p161) 208 16 = true := by decide +kernel

private theorem p161CheckedAt224 : audit (ShapeBank.check p161) 224 16 = true := by decide +kernel

private theorem p161CheckedAt240 : audit (ShapeBank.check p161) 240 16 = true := by decide +kernel

private theorem p161CheckedAt0Size32 : audit (ShapeBank.check p161) 0 32 = true :=
  @audit_join _ 0 16 16 p161CheckedAt0 p161CheckedAt16

private theorem p161CheckedAt32Size32 : audit (ShapeBank.check p161) 32 32 = true :=
  @audit_join _ 32 16 16 p161CheckedAt32 p161CheckedAt48

private theorem p161CheckedAt64Size32 : audit (ShapeBank.check p161) 64 32 = true :=
  @audit_join _ 64 16 16 p161CheckedAt64 p161CheckedAt80

private theorem p161CheckedAt96Size32 : audit (ShapeBank.check p161) 96 32 = true :=
  @audit_join _ 96 16 16 p161CheckedAt96 p161CheckedAt112

private theorem p161CheckedAt128Size32 : audit (ShapeBank.check p161) 128 32 = true :=
  @audit_join _ 128 16 16 p161CheckedAt128 p161CheckedAt144

private theorem p161CheckedAt160Size32 : audit (ShapeBank.check p161) 160 32 = true :=
  @audit_join _ 160 16 16 p161CheckedAt160 p161CheckedAt176

private theorem p161CheckedAt192Size32 : audit (ShapeBank.check p161) 192 32 = true :=
  @audit_join _ 192 16 16 p161CheckedAt192 p161CheckedAt208

private theorem p161CheckedAt224Size32 : audit (ShapeBank.check p161) 224 32 = true :=
  @audit_join _ 224 16 16 p161CheckedAt224 p161CheckedAt240

private theorem p161CheckedAt0Size64 : audit (ShapeBank.check p161) 0 64 = true :=
  @audit_join _ 0 32 32 p161CheckedAt0Size32 p161CheckedAt32Size32

private theorem p161CheckedAt64Size64 : audit (ShapeBank.check p161) 64 64 = true :=
  @audit_join _ 64 32 32 p161CheckedAt64Size32 p161CheckedAt96Size32

private theorem p161CheckedAt128Size64 : audit (ShapeBank.check p161) 128 64 = true :=
  @audit_join _ 128 32 32 p161CheckedAt128Size32 p161CheckedAt160Size32

private theorem p161CheckedAt192Size64 : audit (ShapeBank.check p161) 192 64 = true :=
  @audit_join _ 192 32 32 p161CheckedAt192Size32 p161CheckedAt224Size32

private theorem p161CheckedAt0Size128 : audit (ShapeBank.check p161) 0 128 = true :=
  @audit_join _ 0 64 64 p161CheckedAt0Size64 p161CheckedAt64Size64

private theorem p161CheckedAt128Size128 : audit (ShapeBank.check p161) 128 128 = true :=
  @audit_join _ 128 64 64 p161CheckedAt128Size64 p161CheckedAt192Size64

private theorem p161CheckedAt0Size256 : audit (ShapeBank.check p161) 0 256 = true :=
  @audit_join _ 0 128 128 p161CheckedAt0Size128 p161CheckedAt128Size128

theorem p161Checked : ShapeBank.Valid p161 256 :=
  fun i hi => audit_at p161CheckedAt0Size256 (Nat.zero_le i) hi

end Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskReplay.ShapeTables

end

section

namespace Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskReplay.ShapeTables

set_option maxRecDepth 65536
set_option maxHeartbeats 0

private theorem p162CheckedAt0 : audit (ShapeBank.check p162) 0 16 = true := by decide +kernel

private theorem p162CheckedAt16 : audit (ShapeBank.check p162) 16 16 = true := by decide +kernel

private theorem p162CheckedAt32 : audit (ShapeBank.check p162) 32 16 = true := by decide +kernel

private theorem p162CheckedAt48 : audit (ShapeBank.check p162) 48 16 = true := by decide +kernel

private theorem p162CheckedAt64 : audit (ShapeBank.check p162) 64 16 = true := by decide +kernel

private theorem p162CheckedAt80 : audit (ShapeBank.check p162) 80 16 = true := by decide +kernel

private theorem p162CheckedAt96 : audit (ShapeBank.check p162) 96 16 = true := by decide +kernel

private theorem p162CheckedAt112 : audit (ShapeBank.check p162) 112 16 = true := by decide +kernel

private theorem p162CheckedAt128 : audit (ShapeBank.check p162) 128 16 = true := by decide +kernel

private theorem p162CheckedAt144 : audit (ShapeBank.check p162) 144 16 = true := by decide +kernel

private theorem p162CheckedAt160 : audit (ShapeBank.check p162) 160 16 = true := by decide +kernel

private theorem p162CheckedAt176 : audit (ShapeBank.check p162) 176 16 = true := by decide +kernel

private theorem p162CheckedAt192 : audit (ShapeBank.check p162) 192 16 = true := by decide +kernel

private theorem p162CheckedAt208 : audit (ShapeBank.check p162) 208 16 = true := by decide +kernel

private theorem p162CheckedAt224 : audit (ShapeBank.check p162) 224 16 = true := by decide +kernel

private theorem p162CheckedAt240 : audit (ShapeBank.check p162) 240 16 = true := by decide +kernel

private theorem p162CheckedAt0Size32 : audit (ShapeBank.check p162) 0 32 = true :=
  @audit_join _ 0 16 16 p162CheckedAt0 p162CheckedAt16

private theorem p162CheckedAt32Size32 : audit (ShapeBank.check p162) 32 32 = true :=
  @audit_join _ 32 16 16 p162CheckedAt32 p162CheckedAt48

private theorem p162CheckedAt64Size32 : audit (ShapeBank.check p162) 64 32 = true :=
  @audit_join _ 64 16 16 p162CheckedAt64 p162CheckedAt80

private theorem p162CheckedAt96Size32 : audit (ShapeBank.check p162) 96 32 = true :=
  @audit_join _ 96 16 16 p162CheckedAt96 p162CheckedAt112

private theorem p162CheckedAt128Size32 : audit (ShapeBank.check p162) 128 32 = true :=
  @audit_join _ 128 16 16 p162CheckedAt128 p162CheckedAt144

private theorem p162CheckedAt160Size32 : audit (ShapeBank.check p162) 160 32 = true :=
  @audit_join _ 160 16 16 p162CheckedAt160 p162CheckedAt176

private theorem p162CheckedAt192Size32 : audit (ShapeBank.check p162) 192 32 = true :=
  @audit_join _ 192 16 16 p162CheckedAt192 p162CheckedAt208

private theorem p162CheckedAt224Size32 : audit (ShapeBank.check p162) 224 32 = true :=
  @audit_join _ 224 16 16 p162CheckedAt224 p162CheckedAt240

private theorem p162CheckedAt0Size64 : audit (ShapeBank.check p162) 0 64 = true :=
  @audit_join _ 0 32 32 p162CheckedAt0Size32 p162CheckedAt32Size32

private theorem p162CheckedAt64Size64 : audit (ShapeBank.check p162) 64 64 = true :=
  @audit_join _ 64 32 32 p162CheckedAt64Size32 p162CheckedAt96Size32

private theorem p162CheckedAt128Size64 : audit (ShapeBank.check p162) 128 64 = true :=
  @audit_join _ 128 32 32 p162CheckedAt128Size32 p162CheckedAt160Size32

private theorem p162CheckedAt192Size64 : audit (ShapeBank.check p162) 192 64 = true :=
  @audit_join _ 192 32 32 p162CheckedAt192Size32 p162CheckedAt224Size32

private theorem p162CheckedAt0Size128 : audit (ShapeBank.check p162) 0 128 = true :=
  @audit_join _ 0 64 64 p162CheckedAt0Size64 p162CheckedAt64Size64

private theorem p162CheckedAt128Size128 : audit (ShapeBank.check p162) 128 128 = true :=
  @audit_join _ 128 64 64 p162CheckedAt128Size64 p162CheckedAt192Size64

private theorem p162CheckedAt0Size256 : audit (ShapeBank.check p162) 0 256 = true :=
  @audit_join _ 0 128 128 p162CheckedAt0Size128 p162CheckedAt128Size128

theorem p162Checked : ShapeBank.Valid p162 256 :=
  fun i hi => audit_at p162CheckedAt0Size256 (Nat.zero_le i) hi

end Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskReplay.ShapeTables

end

section

namespace Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskReplay.ShapeTables

set_option maxRecDepth 65536
set_option maxHeartbeats 0

private theorem p163CheckedAt0 : audit (ShapeBank.check p163) 0 16 = true := by decide +kernel

private theorem p163CheckedAt16 : audit (ShapeBank.check p163) 16 16 = true := by decide +kernel

private theorem p163CheckedAt32 : audit (ShapeBank.check p163) 32 16 = true := by decide +kernel

private theorem p163CheckedAt48 : audit (ShapeBank.check p163) 48 16 = true := by decide +kernel

private theorem p163CheckedAt64 : audit (ShapeBank.check p163) 64 16 = true := by decide +kernel

private theorem p163CheckedAt80 : audit (ShapeBank.check p163) 80 16 = true := by decide +kernel

private theorem p163CheckedAt96 : audit (ShapeBank.check p163) 96 16 = true := by decide +kernel

private theorem p163CheckedAt112 : audit (ShapeBank.check p163) 112 16 = true := by decide +kernel

private theorem p163CheckedAt128 : audit (ShapeBank.check p163) 128 16 = true := by decide +kernel

private theorem p163CheckedAt144 : audit (ShapeBank.check p163) 144 16 = true := by decide +kernel

private theorem p163CheckedAt160 : audit (ShapeBank.check p163) 160 16 = true := by decide +kernel

private theorem p163CheckedAt176 : audit (ShapeBank.check p163) 176 16 = true := by decide +kernel

private theorem p163CheckedAt192 : audit (ShapeBank.check p163) 192 16 = true := by decide +kernel

private theorem p163CheckedAt208 : audit (ShapeBank.check p163) 208 16 = true := by decide +kernel

private theorem p163CheckedAt224 : audit (ShapeBank.check p163) 224 16 = true := by decide +kernel

private theorem p163CheckedAt240 : audit (ShapeBank.check p163) 240 16 = true := by decide +kernel

private theorem p163CheckedAt0Size32 : audit (ShapeBank.check p163) 0 32 = true :=
  @audit_join _ 0 16 16 p163CheckedAt0 p163CheckedAt16

private theorem p163CheckedAt32Size32 : audit (ShapeBank.check p163) 32 32 = true :=
  @audit_join _ 32 16 16 p163CheckedAt32 p163CheckedAt48

private theorem p163CheckedAt64Size32 : audit (ShapeBank.check p163) 64 32 = true :=
  @audit_join _ 64 16 16 p163CheckedAt64 p163CheckedAt80

private theorem p163CheckedAt96Size32 : audit (ShapeBank.check p163) 96 32 = true :=
  @audit_join _ 96 16 16 p163CheckedAt96 p163CheckedAt112

private theorem p163CheckedAt128Size32 : audit (ShapeBank.check p163) 128 32 = true :=
  @audit_join _ 128 16 16 p163CheckedAt128 p163CheckedAt144

private theorem p163CheckedAt160Size32 : audit (ShapeBank.check p163) 160 32 = true :=
  @audit_join _ 160 16 16 p163CheckedAt160 p163CheckedAt176

private theorem p163CheckedAt192Size32 : audit (ShapeBank.check p163) 192 32 = true :=
  @audit_join _ 192 16 16 p163CheckedAt192 p163CheckedAt208

private theorem p163CheckedAt224Size32 : audit (ShapeBank.check p163) 224 32 = true :=
  @audit_join _ 224 16 16 p163CheckedAt224 p163CheckedAt240

private theorem p163CheckedAt0Size64 : audit (ShapeBank.check p163) 0 64 = true :=
  @audit_join _ 0 32 32 p163CheckedAt0Size32 p163CheckedAt32Size32

private theorem p163CheckedAt64Size64 : audit (ShapeBank.check p163) 64 64 = true :=
  @audit_join _ 64 32 32 p163CheckedAt64Size32 p163CheckedAt96Size32

private theorem p163CheckedAt128Size64 : audit (ShapeBank.check p163) 128 64 = true :=
  @audit_join _ 128 32 32 p163CheckedAt128Size32 p163CheckedAt160Size32

private theorem p163CheckedAt192Size64 : audit (ShapeBank.check p163) 192 64 = true :=
  @audit_join _ 192 32 32 p163CheckedAt192Size32 p163CheckedAt224Size32

private theorem p163CheckedAt0Size128 : audit (ShapeBank.check p163) 0 128 = true :=
  @audit_join _ 0 64 64 p163CheckedAt0Size64 p163CheckedAt64Size64

private theorem p163CheckedAt128Size128 : audit (ShapeBank.check p163) 128 128 = true :=
  @audit_join _ 128 64 64 p163CheckedAt128Size64 p163CheckedAt192Size64

private theorem p163CheckedAt0Size256 : audit (ShapeBank.check p163) 0 256 = true :=
  @audit_join _ 0 128 128 p163CheckedAt0Size128 p163CheckedAt128Size128

theorem p163Checked : ShapeBank.Valid p163 256 :=
  fun i hi => audit_at p163CheckedAt0Size256 (Nat.zero_le i) hi

end Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskReplay.ShapeTables

end
