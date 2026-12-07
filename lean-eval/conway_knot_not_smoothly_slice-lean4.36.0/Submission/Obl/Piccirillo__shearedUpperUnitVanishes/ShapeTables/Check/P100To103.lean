-- Adapted from LOT o145, 15bdda61 at 15bdda615153, Submission/Obl/Piccirillo__shearedGridReducedLeeRank/ShapeTables/Check/P100To103.lean.
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskShapeBank
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.ShapeTables.Data.P100To103

section

namespace Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskReplay.ShapeTables

set_option maxRecDepth 65536
set_option maxHeartbeats 0

private theorem p100CheckedAt0 : audit (ShapeBank.check p100) 0 16 = true := by decide +kernel

private theorem p100CheckedAt16 : audit (ShapeBank.check p100) 16 16 = true := by decide +kernel

private theorem p100CheckedAt32 : audit (ShapeBank.check p100) 32 16 = true := by decide +kernel

private theorem p100CheckedAt48 : audit (ShapeBank.check p100) 48 16 = true := by decide +kernel

private theorem p100CheckedAt64 : audit (ShapeBank.check p100) 64 16 = true := by decide +kernel

private theorem p100CheckedAt80 : audit (ShapeBank.check p100) 80 16 = true := by decide +kernel

private theorem p100CheckedAt96 : audit (ShapeBank.check p100) 96 16 = true := by decide +kernel

private theorem p100CheckedAt112 : audit (ShapeBank.check p100) 112 16 = true := by decide +kernel

private theorem p100CheckedAt128 : audit (ShapeBank.check p100) 128 16 = true := by decide +kernel

private theorem p100CheckedAt144 : audit (ShapeBank.check p100) 144 16 = true := by decide +kernel

private theorem p100CheckedAt160 : audit (ShapeBank.check p100) 160 16 = true := by decide +kernel

private theorem p100CheckedAt176 : audit (ShapeBank.check p100) 176 16 = true := by decide +kernel

private theorem p100CheckedAt192 : audit (ShapeBank.check p100) 192 16 = true := by decide +kernel

private theorem p100CheckedAt208 : audit (ShapeBank.check p100) 208 16 = true := by decide +kernel

private theorem p100CheckedAt224 : audit (ShapeBank.check p100) 224 16 = true := by decide +kernel

private theorem p100CheckedAt240 : audit (ShapeBank.check p100) 240 16 = true := by decide +kernel

private theorem p100CheckedAt0Size32 : audit (ShapeBank.check p100) 0 32 = true :=
  @audit_join _ 0 16 16 p100CheckedAt0 p100CheckedAt16

private theorem p100CheckedAt32Size32 : audit (ShapeBank.check p100) 32 32 = true :=
  @audit_join _ 32 16 16 p100CheckedAt32 p100CheckedAt48

private theorem p100CheckedAt64Size32 : audit (ShapeBank.check p100) 64 32 = true :=
  @audit_join _ 64 16 16 p100CheckedAt64 p100CheckedAt80

private theorem p100CheckedAt96Size32 : audit (ShapeBank.check p100) 96 32 = true :=
  @audit_join _ 96 16 16 p100CheckedAt96 p100CheckedAt112

private theorem p100CheckedAt128Size32 : audit (ShapeBank.check p100) 128 32 = true :=
  @audit_join _ 128 16 16 p100CheckedAt128 p100CheckedAt144

private theorem p100CheckedAt160Size32 : audit (ShapeBank.check p100) 160 32 = true :=
  @audit_join _ 160 16 16 p100CheckedAt160 p100CheckedAt176

private theorem p100CheckedAt192Size32 : audit (ShapeBank.check p100) 192 32 = true :=
  @audit_join _ 192 16 16 p100CheckedAt192 p100CheckedAt208

private theorem p100CheckedAt224Size32 : audit (ShapeBank.check p100) 224 32 = true :=
  @audit_join _ 224 16 16 p100CheckedAt224 p100CheckedAt240

private theorem p100CheckedAt0Size64 : audit (ShapeBank.check p100) 0 64 = true :=
  @audit_join _ 0 32 32 p100CheckedAt0Size32 p100CheckedAt32Size32

private theorem p100CheckedAt64Size64 : audit (ShapeBank.check p100) 64 64 = true :=
  @audit_join _ 64 32 32 p100CheckedAt64Size32 p100CheckedAt96Size32

private theorem p100CheckedAt128Size64 : audit (ShapeBank.check p100) 128 64 = true :=
  @audit_join _ 128 32 32 p100CheckedAt128Size32 p100CheckedAt160Size32

private theorem p100CheckedAt192Size64 : audit (ShapeBank.check p100) 192 64 = true :=
  @audit_join _ 192 32 32 p100CheckedAt192Size32 p100CheckedAt224Size32

private theorem p100CheckedAt0Size128 : audit (ShapeBank.check p100) 0 128 = true :=
  @audit_join _ 0 64 64 p100CheckedAt0Size64 p100CheckedAt64Size64

private theorem p100CheckedAt128Size128 : audit (ShapeBank.check p100) 128 128 = true :=
  @audit_join _ 128 64 64 p100CheckedAt128Size64 p100CheckedAt192Size64

private theorem p100CheckedAt0Size256 : audit (ShapeBank.check p100) 0 256 = true :=
  @audit_join _ 0 128 128 p100CheckedAt0Size128 p100CheckedAt128Size128

theorem p100Checked : ShapeBank.Valid p100 256 :=
  fun i hi => audit_at p100CheckedAt0Size256 (Nat.zero_le i) hi

end Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskReplay.ShapeTables

end

section

namespace Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskReplay.ShapeTables

set_option maxRecDepth 65536
set_option maxHeartbeats 0

private theorem p101CheckedAt0 : audit (ShapeBank.check p101) 0 16 = true := by decide +kernel

private theorem p101CheckedAt16 : audit (ShapeBank.check p101) 16 16 = true := by decide +kernel

private theorem p101CheckedAt32 : audit (ShapeBank.check p101) 32 16 = true := by decide +kernel

private theorem p101CheckedAt48 : audit (ShapeBank.check p101) 48 16 = true := by decide +kernel

private theorem p101CheckedAt64 : audit (ShapeBank.check p101) 64 16 = true := by decide +kernel

private theorem p101CheckedAt80 : audit (ShapeBank.check p101) 80 16 = true := by decide +kernel

private theorem p101CheckedAt96 : audit (ShapeBank.check p101) 96 16 = true := by decide +kernel

private theorem p101CheckedAt112 : audit (ShapeBank.check p101) 112 16 = true := by decide +kernel

private theorem p101CheckedAt128 : audit (ShapeBank.check p101) 128 16 = true := by decide +kernel

private theorem p101CheckedAt144 : audit (ShapeBank.check p101) 144 16 = true := by decide +kernel

private theorem p101CheckedAt160 : audit (ShapeBank.check p101) 160 16 = true := by decide +kernel

private theorem p101CheckedAt176 : audit (ShapeBank.check p101) 176 16 = true := by decide +kernel

private theorem p101CheckedAt192 : audit (ShapeBank.check p101) 192 16 = true := by decide +kernel

private theorem p101CheckedAt208 : audit (ShapeBank.check p101) 208 16 = true := by decide +kernel

private theorem p101CheckedAt224 : audit (ShapeBank.check p101) 224 16 = true := by decide +kernel

private theorem p101CheckedAt240 : audit (ShapeBank.check p101) 240 16 = true := by decide +kernel

private theorem p101CheckedAt0Size32 : audit (ShapeBank.check p101) 0 32 = true :=
  @audit_join _ 0 16 16 p101CheckedAt0 p101CheckedAt16

private theorem p101CheckedAt32Size32 : audit (ShapeBank.check p101) 32 32 = true :=
  @audit_join _ 32 16 16 p101CheckedAt32 p101CheckedAt48

private theorem p101CheckedAt64Size32 : audit (ShapeBank.check p101) 64 32 = true :=
  @audit_join _ 64 16 16 p101CheckedAt64 p101CheckedAt80

private theorem p101CheckedAt96Size32 : audit (ShapeBank.check p101) 96 32 = true :=
  @audit_join _ 96 16 16 p101CheckedAt96 p101CheckedAt112

private theorem p101CheckedAt128Size32 : audit (ShapeBank.check p101) 128 32 = true :=
  @audit_join _ 128 16 16 p101CheckedAt128 p101CheckedAt144

private theorem p101CheckedAt160Size32 : audit (ShapeBank.check p101) 160 32 = true :=
  @audit_join _ 160 16 16 p101CheckedAt160 p101CheckedAt176

private theorem p101CheckedAt192Size32 : audit (ShapeBank.check p101) 192 32 = true :=
  @audit_join _ 192 16 16 p101CheckedAt192 p101CheckedAt208

private theorem p101CheckedAt224Size32 : audit (ShapeBank.check p101) 224 32 = true :=
  @audit_join _ 224 16 16 p101CheckedAt224 p101CheckedAt240

private theorem p101CheckedAt0Size64 : audit (ShapeBank.check p101) 0 64 = true :=
  @audit_join _ 0 32 32 p101CheckedAt0Size32 p101CheckedAt32Size32

private theorem p101CheckedAt64Size64 : audit (ShapeBank.check p101) 64 64 = true :=
  @audit_join _ 64 32 32 p101CheckedAt64Size32 p101CheckedAt96Size32

private theorem p101CheckedAt128Size64 : audit (ShapeBank.check p101) 128 64 = true :=
  @audit_join _ 128 32 32 p101CheckedAt128Size32 p101CheckedAt160Size32

private theorem p101CheckedAt192Size64 : audit (ShapeBank.check p101) 192 64 = true :=
  @audit_join _ 192 32 32 p101CheckedAt192Size32 p101CheckedAt224Size32

private theorem p101CheckedAt0Size128 : audit (ShapeBank.check p101) 0 128 = true :=
  @audit_join _ 0 64 64 p101CheckedAt0Size64 p101CheckedAt64Size64

private theorem p101CheckedAt128Size128 : audit (ShapeBank.check p101) 128 128 = true :=
  @audit_join _ 128 64 64 p101CheckedAt128Size64 p101CheckedAt192Size64

private theorem p101CheckedAt0Size256 : audit (ShapeBank.check p101) 0 256 = true :=
  @audit_join _ 0 128 128 p101CheckedAt0Size128 p101CheckedAt128Size128

theorem p101Checked : ShapeBank.Valid p101 256 :=
  fun i hi => audit_at p101CheckedAt0Size256 (Nat.zero_le i) hi

end Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskReplay.ShapeTables

end

section

namespace Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskReplay.ShapeTables

set_option maxRecDepth 65536
set_option maxHeartbeats 0

private theorem p102CheckedAt0 : audit (ShapeBank.check p102) 0 16 = true := by decide +kernel

private theorem p102CheckedAt16 : audit (ShapeBank.check p102) 16 16 = true := by decide +kernel

private theorem p102CheckedAt32 : audit (ShapeBank.check p102) 32 16 = true := by decide +kernel

private theorem p102CheckedAt48 : audit (ShapeBank.check p102) 48 16 = true := by decide +kernel

private theorem p102CheckedAt64 : audit (ShapeBank.check p102) 64 16 = true := by decide +kernel

private theorem p102CheckedAt80 : audit (ShapeBank.check p102) 80 16 = true := by decide +kernel

private theorem p102CheckedAt96 : audit (ShapeBank.check p102) 96 16 = true := by decide +kernel

private theorem p102CheckedAt112 : audit (ShapeBank.check p102) 112 16 = true := by decide +kernel

private theorem p102CheckedAt128 : audit (ShapeBank.check p102) 128 16 = true := by decide +kernel

private theorem p102CheckedAt144 : audit (ShapeBank.check p102) 144 16 = true := by decide +kernel

private theorem p102CheckedAt160 : audit (ShapeBank.check p102) 160 16 = true := by decide +kernel

private theorem p102CheckedAt176 : audit (ShapeBank.check p102) 176 16 = true := by decide +kernel

private theorem p102CheckedAt192 : audit (ShapeBank.check p102) 192 16 = true := by decide +kernel

private theorem p102CheckedAt208 : audit (ShapeBank.check p102) 208 16 = true := by decide +kernel

private theorem p102CheckedAt224 : audit (ShapeBank.check p102) 224 16 = true := by decide +kernel

private theorem p102CheckedAt240 : audit (ShapeBank.check p102) 240 16 = true := by decide +kernel

private theorem p102CheckedAt0Size32 : audit (ShapeBank.check p102) 0 32 = true :=
  @audit_join _ 0 16 16 p102CheckedAt0 p102CheckedAt16

private theorem p102CheckedAt32Size32 : audit (ShapeBank.check p102) 32 32 = true :=
  @audit_join _ 32 16 16 p102CheckedAt32 p102CheckedAt48

private theorem p102CheckedAt64Size32 : audit (ShapeBank.check p102) 64 32 = true :=
  @audit_join _ 64 16 16 p102CheckedAt64 p102CheckedAt80

private theorem p102CheckedAt96Size32 : audit (ShapeBank.check p102) 96 32 = true :=
  @audit_join _ 96 16 16 p102CheckedAt96 p102CheckedAt112

private theorem p102CheckedAt128Size32 : audit (ShapeBank.check p102) 128 32 = true :=
  @audit_join _ 128 16 16 p102CheckedAt128 p102CheckedAt144

private theorem p102CheckedAt160Size32 : audit (ShapeBank.check p102) 160 32 = true :=
  @audit_join _ 160 16 16 p102CheckedAt160 p102CheckedAt176

private theorem p102CheckedAt192Size32 : audit (ShapeBank.check p102) 192 32 = true :=
  @audit_join _ 192 16 16 p102CheckedAt192 p102CheckedAt208

private theorem p102CheckedAt224Size32 : audit (ShapeBank.check p102) 224 32 = true :=
  @audit_join _ 224 16 16 p102CheckedAt224 p102CheckedAt240

private theorem p102CheckedAt0Size64 : audit (ShapeBank.check p102) 0 64 = true :=
  @audit_join _ 0 32 32 p102CheckedAt0Size32 p102CheckedAt32Size32

private theorem p102CheckedAt64Size64 : audit (ShapeBank.check p102) 64 64 = true :=
  @audit_join _ 64 32 32 p102CheckedAt64Size32 p102CheckedAt96Size32

private theorem p102CheckedAt128Size64 : audit (ShapeBank.check p102) 128 64 = true :=
  @audit_join _ 128 32 32 p102CheckedAt128Size32 p102CheckedAt160Size32

private theorem p102CheckedAt192Size64 : audit (ShapeBank.check p102) 192 64 = true :=
  @audit_join _ 192 32 32 p102CheckedAt192Size32 p102CheckedAt224Size32

private theorem p102CheckedAt0Size128 : audit (ShapeBank.check p102) 0 128 = true :=
  @audit_join _ 0 64 64 p102CheckedAt0Size64 p102CheckedAt64Size64

private theorem p102CheckedAt128Size128 : audit (ShapeBank.check p102) 128 128 = true :=
  @audit_join _ 128 64 64 p102CheckedAt128Size64 p102CheckedAt192Size64

private theorem p102CheckedAt0Size256 : audit (ShapeBank.check p102) 0 256 = true :=
  @audit_join _ 0 128 128 p102CheckedAt0Size128 p102CheckedAt128Size128

theorem p102Checked : ShapeBank.Valid p102 256 :=
  fun i hi => audit_at p102CheckedAt0Size256 (Nat.zero_le i) hi

end Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskReplay.ShapeTables

end

section

namespace Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskReplay.ShapeTables

set_option maxRecDepth 65536
set_option maxHeartbeats 0

private theorem p103CheckedAt0 : audit (ShapeBank.check p103) 0 16 = true := by decide +kernel

private theorem p103CheckedAt16 : audit (ShapeBank.check p103) 16 16 = true := by decide +kernel

private theorem p103CheckedAt32 : audit (ShapeBank.check p103) 32 16 = true := by decide +kernel

private theorem p103CheckedAt48 : audit (ShapeBank.check p103) 48 16 = true := by decide +kernel

private theorem p103CheckedAt64 : audit (ShapeBank.check p103) 64 16 = true := by decide +kernel

private theorem p103CheckedAt80 : audit (ShapeBank.check p103) 80 16 = true := by decide +kernel

private theorem p103CheckedAt96 : audit (ShapeBank.check p103) 96 16 = true := by decide +kernel

private theorem p103CheckedAt112 : audit (ShapeBank.check p103) 112 16 = true := by decide +kernel

private theorem p103CheckedAt128 : audit (ShapeBank.check p103) 128 16 = true := by decide +kernel

private theorem p103CheckedAt144 : audit (ShapeBank.check p103) 144 16 = true := by decide +kernel

private theorem p103CheckedAt160 : audit (ShapeBank.check p103) 160 16 = true := by decide +kernel

private theorem p103CheckedAt176 : audit (ShapeBank.check p103) 176 16 = true := by decide +kernel

private theorem p103CheckedAt192 : audit (ShapeBank.check p103) 192 16 = true := by decide +kernel

private theorem p103CheckedAt208 : audit (ShapeBank.check p103) 208 16 = true := by decide +kernel

private theorem p103CheckedAt224 : audit (ShapeBank.check p103) 224 16 = true := by decide +kernel

private theorem p103CheckedAt240 : audit (ShapeBank.check p103) 240 16 = true := by decide +kernel

private theorem p103CheckedAt0Size32 : audit (ShapeBank.check p103) 0 32 = true :=
  @audit_join _ 0 16 16 p103CheckedAt0 p103CheckedAt16

private theorem p103CheckedAt32Size32 : audit (ShapeBank.check p103) 32 32 = true :=
  @audit_join _ 32 16 16 p103CheckedAt32 p103CheckedAt48

private theorem p103CheckedAt64Size32 : audit (ShapeBank.check p103) 64 32 = true :=
  @audit_join _ 64 16 16 p103CheckedAt64 p103CheckedAt80

private theorem p103CheckedAt96Size32 : audit (ShapeBank.check p103) 96 32 = true :=
  @audit_join _ 96 16 16 p103CheckedAt96 p103CheckedAt112

private theorem p103CheckedAt128Size32 : audit (ShapeBank.check p103) 128 32 = true :=
  @audit_join _ 128 16 16 p103CheckedAt128 p103CheckedAt144

private theorem p103CheckedAt160Size32 : audit (ShapeBank.check p103) 160 32 = true :=
  @audit_join _ 160 16 16 p103CheckedAt160 p103CheckedAt176

private theorem p103CheckedAt192Size32 : audit (ShapeBank.check p103) 192 32 = true :=
  @audit_join _ 192 16 16 p103CheckedAt192 p103CheckedAt208

private theorem p103CheckedAt224Size32 : audit (ShapeBank.check p103) 224 32 = true :=
  @audit_join _ 224 16 16 p103CheckedAt224 p103CheckedAt240

private theorem p103CheckedAt0Size64 : audit (ShapeBank.check p103) 0 64 = true :=
  @audit_join _ 0 32 32 p103CheckedAt0Size32 p103CheckedAt32Size32

private theorem p103CheckedAt64Size64 : audit (ShapeBank.check p103) 64 64 = true :=
  @audit_join _ 64 32 32 p103CheckedAt64Size32 p103CheckedAt96Size32

private theorem p103CheckedAt128Size64 : audit (ShapeBank.check p103) 128 64 = true :=
  @audit_join _ 128 32 32 p103CheckedAt128Size32 p103CheckedAt160Size32

private theorem p103CheckedAt192Size64 : audit (ShapeBank.check p103) 192 64 = true :=
  @audit_join _ 192 32 32 p103CheckedAt192Size32 p103CheckedAt224Size32

private theorem p103CheckedAt0Size128 : audit (ShapeBank.check p103) 0 128 = true :=
  @audit_join _ 0 64 64 p103CheckedAt0Size64 p103CheckedAt64Size64

private theorem p103CheckedAt128Size128 : audit (ShapeBank.check p103) 128 128 = true :=
  @audit_join _ 128 64 64 p103CheckedAt128Size64 p103CheckedAt192Size64

private theorem p103CheckedAt0Size256 : audit (ShapeBank.check p103) 0 256 = true :=
  @audit_join _ 0 128 128 p103CheckedAt0Size128 p103CheckedAt128Size128

theorem p103Checked : ShapeBank.Valid p103 256 :=
  fun i hi => audit_at p103CheckedAt0Size256 (Nat.zero_le i) hi

end Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskReplay.ShapeTables

end
