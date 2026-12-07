-- Adapted from LOT o145, 15bdda61 at 15bdda615153, Submission/Obl/Piccirillo__shearedGridReducedLeeRank/ShapeTables/Check/P048To051.lean.
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskShapeBank
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.ShapeTables.Data.P048To051

section

namespace Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskReplay.ShapeTables

set_option maxRecDepth 65536
set_option maxHeartbeats 0

private theorem p048CheckedAt0 : audit (ShapeBank.check p048) 0 16 = true := by decide +kernel

private theorem p048CheckedAt16 : audit (ShapeBank.check p048) 16 16 = true := by decide +kernel

private theorem p048CheckedAt32 : audit (ShapeBank.check p048) 32 16 = true := by decide +kernel

private theorem p048CheckedAt48 : audit (ShapeBank.check p048) 48 16 = true := by decide +kernel

private theorem p048CheckedAt64 : audit (ShapeBank.check p048) 64 16 = true := by decide +kernel

private theorem p048CheckedAt80 : audit (ShapeBank.check p048) 80 16 = true := by decide +kernel

private theorem p048CheckedAt96 : audit (ShapeBank.check p048) 96 16 = true := by decide +kernel

private theorem p048CheckedAt112 : audit (ShapeBank.check p048) 112 16 = true := by decide +kernel

private theorem p048CheckedAt128 : audit (ShapeBank.check p048) 128 16 = true := by decide +kernel

private theorem p048CheckedAt144 : audit (ShapeBank.check p048) 144 16 = true := by decide +kernel

private theorem p048CheckedAt160 : audit (ShapeBank.check p048) 160 16 = true := by decide +kernel

private theorem p048CheckedAt176 : audit (ShapeBank.check p048) 176 16 = true := by decide +kernel

private theorem p048CheckedAt192 : audit (ShapeBank.check p048) 192 16 = true := by decide +kernel

private theorem p048CheckedAt208 : audit (ShapeBank.check p048) 208 16 = true := by decide +kernel

private theorem p048CheckedAt224 : audit (ShapeBank.check p048) 224 16 = true := by decide +kernel

private theorem p048CheckedAt240 : audit (ShapeBank.check p048) 240 16 = true := by decide +kernel

private theorem p048CheckedAt0Size32 : audit (ShapeBank.check p048) 0 32 = true :=
  @audit_join _ 0 16 16 p048CheckedAt0 p048CheckedAt16

private theorem p048CheckedAt32Size32 : audit (ShapeBank.check p048) 32 32 = true :=
  @audit_join _ 32 16 16 p048CheckedAt32 p048CheckedAt48

private theorem p048CheckedAt64Size32 : audit (ShapeBank.check p048) 64 32 = true :=
  @audit_join _ 64 16 16 p048CheckedAt64 p048CheckedAt80

private theorem p048CheckedAt96Size32 : audit (ShapeBank.check p048) 96 32 = true :=
  @audit_join _ 96 16 16 p048CheckedAt96 p048CheckedAt112

private theorem p048CheckedAt128Size32 : audit (ShapeBank.check p048) 128 32 = true :=
  @audit_join _ 128 16 16 p048CheckedAt128 p048CheckedAt144

private theorem p048CheckedAt160Size32 : audit (ShapeBank.check p048) 160 32 = true :=
  @audit_join _ 160 16 16 p048CheckedAt160 p048CheckedAt176

private theorem p048CheckedAt192Size32 : audit (ShapeBank.check p048) 192 32 = true :=
  @audit_join _ 192 16 16 p048CheckedAt192 p048CheckedAt208

private theorem p048CheckedAt224Size32 : audit (ShapeBank.check p048) 224 32 = true :=
  @audit_join _ 224 16 16 p048CheckedAt224 p048CheckedAt240

private theorem p048CheckedAt0Size64 : audit (ShapeBank.check p048) 0 64 = true :=
  @audit_join _ 0 32 32 p048CheckedAt0Size32 p048CheckedAt32Size32

private theorem p048CheckedAt64Size64 : audit (ShapeBank.check p048) 64 64 = true :=
  @audit_join _ 64 32 32 p048CheckedAt64Size32 p048CheckedAt96Size32

private theorem p048CheckedAt128Size64 : audit (ShapeBank.check p048) 128 64 = true :=
  @audit_join _ 128 32 32 p048CheckedAt128Size32 p048CheckedAt160Size32

private theorem p048CheckedAt192Size64 : audit (ShapeBank.check p048) 192 64 = true :=
  @audit_join _ 192 32 32 p048CheckedAt192Size32 p048CheckedAt224Size32

private theorem p048CheckedAt0Size128 : audit (ShapeBank.check p048) 0 128 = true :=
  @audit_join _ 0 64 64 p048CheckedAt0Size64 p048CheckedAt64Size64

private theorem p048CheckedAt128Size128 : audit (ShapeBank.check p048) 128 128 = true :=
  @audit_join _ 128 64 64 p048CheckedAt128Size64 p048CheckedAt192Size64

private theorem p048CheckedAt0Size256 : audit (ShapeBank.check p048) 0 256 = true :=
  @audit_join _ 0 128 128 p048CheckedAt0Size128 p048CheckedAt128Size128

theorem p048Checked : ShapeBank.Valid p048 256 :=
  fun i hi => audit_at p048CheckedAt0Size256 (Nat.zero_le i) hi

end Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskReplay.ShapeTables

end

section

namespace Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskReplay.ShapeTables

set_option maxRecDepth 65536
set_option maxHeartbeats 0

private theorem p049CheckedAt0 : audit (ShapeBank.check p049) 0 16 = true := by decide +kernel

private theorem p049CheckedAt16 : audit (ShapeBank.check p049) 16 16 = true := by decide +kernel

private theorem p049CheckedAt32 : audit (ShapeBank.check p049) 32 16 = true := by decide +kernel

private theorem p049CheckedAt48 : audit (ShapeBank.check p049) 48 16 = true := by decide +kernel

private theorem p049CheckedAt64 : audit (ShapeBank.check p049) 64 16 = true := by decide +kernel

private theorem p049CheckedAt80 : audit (ShapeBank.check p049) 80 16 = true := by decide +kernel

private theorem p049CheckedAt96 : audit (ShapeBank.check p049) 96 16 = true := by decide +kernel

private theorem p049CheckedAt112 : audit (ShapeBank.check p049) 112 16 = true := by decide +kernel

private theorem p049CheckedAt128 : audit (ShapeBank.check p049) 128 16 = true := by decide +kernel

private theorem p049CheckedAt144 : audit (ShapeBank.check p049) 144 16 = true := by decide +kernel

private theorem p049CheckedAt160 : audit (ShapeBank.check p049) 160 16 = true := by decide +kernel

private theorem p049CheckedAt176 : audit (ShapeBank.check p049) 176 16 = true := by decide +kernel

private theorem p049CheckedAt192 : audit (ShapeBank.check p049) 192 16 = true := by decide +kernel

private theorem p049CheckedAt208 : audit (ShapeBank.check p049) 208 16 = true := by decide +kernel

private theorem p049CheckedAt224 : audit (ShapeBank.check p049) 224 16 = true := by decide +kernel

private theorem p049CheckedAt240 : audit (ShapeBank.check p049) 240 16 = true := by decide +kernel

private theorem p049CheckedAt0Size32 : audit (ShapeBank.check p049) 0 32 = true :=
  @audit_join _ 0 16 16 p049CheckedAt0 p049CheckedAt16

private theorem p049CheckedAt32Size32 : audit (ShapeBank.check p049) 32 32 = true :=
  @audit_join _ 32 16 16 p049CheckedAt32 p049CheckedAt48

private theorem p049CheckedAt64Size32 : audit (ShapeBank.check p049) 64 32 = true :=
  @audit_join _ 64 16 16 p049CheckedAt64 p049CheckedAt80

private theorem p049CheckedAt96Size32 : audit (ShapeBank.check p049) 96 32 = true :=
  @audit_join _ 96 16 16 p049CheckedAt96 p049CheckedAt112

private theorem p049CheckedAt128Size32 : audit (ShapeBank.check p049) 128 32 = true :=
  @audit_join _ 128 16 16 p049CheckedAt128 p049CheckedAt144

private theorem p049CheckedAt160Size32 : audit (ShapeBank.check p049) 160 32 = true :=
  @audit_join _ 160 16 16 p049CheckedAt160 p049CheckedAt176

private theorem p049CheckedAt192Size32 : audit (ShapeBank.check p049) 192 32 = true :=
  @audit_join _ 192 16 16 p049CheckedAt192 p049CheckedAt208

private theorem p049CheckedAt224Size32 : audit (ShapeBank.check p049) 224 32 = true :=
  @audit_join _ 224 16 16 p049CheckedAt224 p049CheckedAt240

private theorem p049CheckedAt0Size64 : audit (ShapeBank.check p049) 0 64 = true :=
  @audit_join _ 0 32 32 p049CheckedAt0Size32 p049CheckedAt32Size32

private theorem p049CheckedAt64Size64 : audit (ShapeBank.check p049) 64 64 = true :=
  @audit_join _ 64 32 32 p049CheckedAt64Size32 p049CheckedAt96Size32

private theorem p049CheckedAt128Size64 : audit (ShapeBank.check p049) 128 64 = true :=
  @audit_join _ 128 32 32 p049CheckedAt128Size32 p049CheckedAt160Size32

private theorem p049CheckedAt192Size64 : audit (ShapeBank.check p049) 192 64 = true :=
  @audit_join _ 192 32 32 p049CheckedAt192Size32 p049CheckedAt224Size32

private theorem p049CheckedAt0Size128 : audit (ShapeBank.check p049) 0 128 = true :=
  @audit_join _ 0 64 64 p049CheckedAt0Size64 p049CheckedAt64Size64

private theorem p049CheckedAt128Size128 : audit (ShapeBank.check p049) 128 128 = true :=
  @audit_join _ 128 64 64 p049CheckedAt128Size64 p049CheckedAt192Size64

private theorem p049CheckedAt0Size256 : audit (ShapeBank.check p049) 0 256 = true :=
  @audit_join _ 0 128 128 p049CheckedAt0Size128 p049CheckedAt128Size128

theorem p049Checked : ShapeBank.Valid p049 256 :=
  fun i hi => audit_at p049CheckedAt0Size256 (Nat.zero_le i) hi

end Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskReplay.ShapeTables

end

section

namespace Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskReplay.ShapeTables

set_option maxRecDepth 65536
set_option maxHeartbeats 0

private theorem p050CheckedAt0 : audit (ShapeBank.check p050) 0 16 = true := by decide +kernel

private theorem p050CheckedAt16 : audit (ShapeBank.check p050) 16 16 = true := by decide +kernel

private theorem p050CheckedAt32 : audit (ShapeBank.check p050) 32 16 = true := by decide +kernel

private theorem p050CheckedAt48 : audit (ShapeBank.check p050) 48 16 = true := by decide +kernel

private theorem p050CheckedAt64 : audit (ShapeBank.check p050) 64 16 = true := by decide +kernel

private theorem p050CheckedAt80 : audit (ShapeBank.check p050) 80 16 = true := by decide +kernel

private theorem p050CheckedAt96 : audit (ShapeBank.check p050) 96 16 = true := by decide +kernel

private theorem p050CheckedAt112 : audit (ShapeBank.check p050) 112 16 = true := by decide +kernel

private theorem p050CheckedAt128 : audit (ShapeBank.check p050) 128 16 = true := by decide +kernel

private theorem p050CheckedAt144 : audit (ShapeBank.check p050) 144 16 = true := by decide +kernel

private theorem p050CheckedAt160 : audit (ShapeBank.check p050) 160 16 = true := by decide +kernel

private theorem p050CheckedAt176 : audit (ShapeBank.check p050) 176 16 = true := by decide +kernel

private theorem p050CheckedAt192 : audit (ShapeBank.check p050) 192 16 = true := by decide +kernel

private theorem p050CheckedAt208 : audit (ShapeBank.check p050) 208 16 = true := by decide +kernel

private theorem p050CheckedAt224 : audit (ShapeBank.check p050) 224 16 = true := by decide +kernel

private theorem p050CheckedAt240 : audit (ShapeBank.check p050) 240 16 = true := by decide +kernel

private theorem p050CheckedAt0Size32 : audit (ShapeBank.check p050) 0 32 = true :=
  @audit_join _ 0 16 16 p050CheckedAt0 p050CheckedAt16

private theorem p050CheckedAt32Size32 : audit (ShapeBank.check p050) 32 32 = true :=
  @audit_join _ 32 16 16 p050CheckedAt32 p050CheckedAt48

private theorem p050CheckedAt64Size32 : audit (ShapeBank.check p050) 64 32 = true :=
  @audit_join _ 64 16 16 p050CheckedAt64 p050CheckedAt80

private theorem p050CheckedAt96Size32 : audit (ShapeBank.check p050) 96 32 = true :=
  @audit_join _ 96 16 16 p050CheckedAt96 p050CheckedAt112

private theorem p050CheckedAt128Size32 : audit (ShapeBank.check p050) 128 32 = true :=
  @audit_join _ 128 16 16 p050CheckedAt128 p050CheckedAt144

private theorem p050CheckedAt160Size32 : audit (ShapeBank.check p050) 160 32 = true :=
  @audit_join _ 160 16 16 p050CheckedAt160 p050CheckedAt176

private theorem p050CheckedAt192Size32 : audit (ShapeBank.check p050) 192 32 = true :=
  @audit_join _ 192 16 16 p050CheckedAt192 p050CheckedAt208

private theorem p050CheckedAt224Size32 : audit (ShapeBank.check p050) 224 32 = true :=
  @audit_join _ 224 16 16 p050CheckedAt224 p050CheckedAt240

private theorem p050CheckedAt0Size64 : audit (ShapeBank.check p050) 0 64 = true :=
  @audit_join _ 0 32 32 p050CheckedAt0Size32 p050CheckedAt32Size32

private theorem p050CheckedAt64Size64 : audit (ShapeBank.check p050) 64 64 = true :=
  @audit_join _ 64 32 32 p050CheckedAt64Size32 p050CheckedAt96Size32

private theorem p050CheckedAt128Size64 : audit (ShapeBank.check p050) 128 64 = true :=
  @audit_join _ 128 32 32 p050CheckedAt128Size32 p050CheckedAt160Size32

private theorem p050CheckedAt192Size64 : audit (ShapeBank.check p050) 192 64 = true :=
  @audit_join _ 192 32 32 p050CheckedAt192Size32 p050CheckedAt224Size32

private theorem p050CheckedAt0Size128 : audit (ShapeBank.check p050) 0 128 = true :=
  @audit_join _ 0 64 64 p050CheckedAt0Size64 p050CheckedAt64Size64

private theorem p050CheckedAt128Size128 : audit (ShapeBank.check p050) 128 128 = true :=
  @audit_join _ 128 64 64 p050CheckedAt128Size64 p050CheckedAt192Size64

private theorem p050CheckedAt0Size256 : audit (ShapeBank.check p050) 0 256 = true :=
  @audit_join _ 0 128 128 p050CheckedAt0Size128 p050CheckedAt128Size128

theorem p050Checked : ShapeBank.Valid p050 256 :=
  fun i hi => audit_at p050CheckedAt0Size256 (Nat.zero_le i) hi

end Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskReplay.ShapeTables

end

section

namespace Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskReplay.ShapeTables

set_option maxRecDepth 65536
set_option maxHeartbeats 0

private theorem p051CheckedAt0 : audit (ShapeBank.check p051) 0 16 = true := by decide +kernel

private theorem p051CheckedAt16 : audit (ShapeBank.check p051) 16 16 = true := by decide +kernel

private theorem p051CheckedAt32 : audit (ShapeBank.check p051) 32 16 = true := by decide +kernel

private theorem p051CheckedAt48 : audit (ShapeBank.check p051) 48 16 = true := by decide +kernel

private theorem p051CheckedAt64 : audit (ShapeBank.check p051) 64 16 = true := by decide +kernel

private theorem p051CheckedAt80 : audit (ShapeBank.check p051) 80 16 = true := by decide +kernel

private theorem p051CheckedAt96 : audit (ShapeBank.check p051) 96 16 = true := by decide +kernel

private theorem p051CheckedAt112 : audit (ShapeBank.check p051) 112 16 = true := by decide +kernel

private theorem p051CheckedAt128 : audit (ShapeBank.check p051) 128 16 = true := by decide +kernel

private theorem p051CheckedAt144 : audit (ShapeBank.check p051) 144 16 = true := by decide +kernel

private theorem p051CheckedAt160 : audit (ShapeBank.check p051) 160 16 = true := by decide +kernel

private theorem p051CheckedAt176 : audit (ShapeBank.check p051) 176 16 = true := by decide +kernel

private theorem p051CheckedAt192 : audit (ShapeBank.check p051) 192 16 = true := by decide +kernel

private theorem p051CheckedAt208 : audit (ShapeBank.check p051) 208 16 = true := by decide +kernel

private theorem p051CheckedAt224 : audit (ShapeBank.check p051) 224 16 = true := by decide +kernel

private theorem p051CheckedAt240 : audit (ShapeBank.check p051) 240 16 = true := by decide +kernel

private theorem p051CheckedAt0Size32 : audit (ShapeBank.check p051) 0 32 = true :=
  @audit_join _ 0 16 16 p051CheckedAt0 p051CheckedAt16

private theorem p051CheckedAt32Size32 : audit (ShapeBank.check p051) 32 32 = true :=
  @audit_join _ 32 16 16 p051CheckedAt32 p051CheckedAt48

private theorem p051CheckedAt64Size32 : audit (ShapeBank.check p051) 64 32 = true :=
  @audit_join _ 64 16 16 p051CheckedAt64 p051CheckedAt80

private theorem p051CheckedAt96Size32 : audit (ShapeBank.check p051) 96 32 = true :=
  @audit_join _ 96 16 16 p051CheckedAt96 p051CheckedAt112

private theorem p051CheckedAt128Size32 : audit (ShapeBank.check p051) 128 32 = true :=
  @audit_join _ 128 16 16 p051CheckedAt128 p051CheckedAt144

private theorem p051CheckedAt160Size32 : audit (ShapeBank.check p051) 160 32 = true :=
  @audit_join _ 160 16 16 p051CheckedAt160 p051CheckedAt176

private theorem p051CheckedAt192Size32 : audit (ShapeBank.check p051) 192 32 = true :=
  @audit_join _ 192 16 16 p051CheckedAt192 p051CheckedAt208

private theorem p051CheckedAt224Size32 : audit (ShapeBank.check p051) 224 32 = true :=
  @audit_join _ 224 16 16 p051CheckedAt224 p051CheckedAt240

private theorem p051CheckedAt0Size64 : audit (ShapeBank.check p051) 0 64 = true :=
  @audit_join _ 0 32 32 p051CheckedAt0Size32 p051CheckedAt32Size32

private theorem p051CheckedAt64Size64 : audit (ShapeBank.check p051) 64 64 = true :=
  @audit_join _ 64 32 32 p051CheckedAt64Size32 p051CheckedAt96Size32

private theorem p051CheckedAt128Size64 : audit (ShapeBank.check p051) 128 64 = true :=
  @audit_join _ 128 32 32 p051CheckedAt128Size32 p051CheckedAt160Size32

private theorem p051CheckedAt192Size64 : audit (ShapeBank.check p051) 192 64 = true :=
  @audit_join _ 192 32 32 p051CheckedAt192Size32 p051CheckedAt224Size32

private theorem p051CheckedAt0Size128 : audit (ShapeBank.check p051) 0 128 = true :=
  @audit_join _ 0 64 64 p051CheckedAt0Size64 p051CheckedAt64Size64

private theorem p051CheckedAt128Size128 : audit (ShapeBank.check p051) 128 128 = true :=
  @audit_join _ 128 64 64 p051CheckedAt128Size64 p051CheckedAt192Size64

private theorem p051CheckedAt0Size256 : audit (ShapeBank.check p051) 0 256 = true :=
  @audit_join _ 0 128 128 p051CheckedAt0Size128 p051CheckedAt128Size128

theorem p051Checked : ShapeBank.Valid p051 256 :=
  fun i hi => audit_at p051CheckedAt0Size256 (Nat.zero_le i) hi

end Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskReplay.ShapeTables

end
