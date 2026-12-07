-- Adapted from LOT o145, 15bdda61 at 15bdda615153, Submission/Obl/Piccirillo__shearedGridReducedLeeRank/ShapeTables/Check/P096To099.lean.
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskShapeBank
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.ShapeTables.Data.P096To099

section

namespace Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskReplay.ShapeTables

set_option maxRecDepth 65536
set_option maxHeartbeats 0

private theorem p096CheckedAt0 : audit (ShapeBank.check p096) 0 16 = true := by decide +kernel

private theorem p096CheckedAt16 : audit (ShapeBank.check p096) 16 16 = true := by decide +kernel

private theorem p096CheckedAt32 : audit (ShapeBank.check p096) 32 16 = true := by decide +kernel

private theorem p096CheckedAt48 : audit (ShapeBank.check p096) 48 16 = true := by decide +kernel

private theorem p096CheckedAt64 : audit (ShapeBank.check p096) 64 16 = true := by decide +kernel

private theorem p096CheckedAt80 : audit (ShapeBank.check p096) 80 16 = true := by decide +kernel

private theorem p096CheckedAt96 : audit (ShapeBank.check p096) 96 16 = true := by decide +kernel

private theorem p096CheckedAt112 : audit (ShapeBank.check p096) 112 16 = true := by decide +kernel

private theorem p096CheckedAt128 : audit (ShapeBank.check p096) 128 16 = true := by decide +kernel

private theorem p096CheckedAt144 : audit (ShapeBank.check p096) 144 16 = true := by decide +kernel

private theorem p096CheckedAt160 : audit (ShapeBank.check p096) 160 16 = true := by decide +kernel

private theorem p096CheckedAt176 : audit (ShapeBank.check p096) 176 16 = true := by decide +kernel

private theorem p096CheckedAt192 : audit (ShapeBank.check p096) 192 16 = true := by decide +kernel

private theorem p096CheckedAt208 : audit (ShapeBank.check p096) 208 16 = true := by decide +kernel

private theorem p096CheckedAt224 : audit (ShapeBank.check p096) 224 16 = true := by decide +kernel

private theorem p096CheckedAt240 : audit (ShapeBank.check p096) 240 16 = true := by decide +kernel

private theorem p096CheckedAt0Size32 : audit (ShapeBank.check p096) 0 32 = true :=
  @audit_join _ 0 16 16 p096CheckedAt0 p096CheckedAt16

private theorem p096CheckedAt32Size32 : audit (ShapeBank.check p096) 32 32 = true :=
  @audit_join _ 32 16 16 p096CheckedAt32 p096CheckedAt48

private theorem p096CheckedAt64Size32 : audit (ShapeBank.check p096) 64 32 = true :=
  @audit_join _ 64 16 16 p096CheckedAt64 p096CheckedAt80

private theorem p096CheckedAt96Size32 : audit (ShapeBank.check p096) 96 32 = true :=
  @audit_join _ 96 16 16 p096CheckedAt96 p096CheckedAt112

private theorem p096CheckedAt128Size32 : audit (ShapeBank.check p096) 128 32 = true :=
  @audit_join _ 128 16 16 p096CheckedAt128 p096CheckedAt144

private theorem p096CheckedAt160Size32 : audit (ShapeBank.check p096) 160 32 = true :=
  @audit_join _ 160 16 16 p096CheckedAt160 p096CheckedAt176

private theorem p096CheckedAt192Size32 : audit (ShapeBank.check p096) 192 32 = true :=
  @audit_join _ 192 16 16 p096CheckedAt192 p096CheckedAt208

private theorem p096CheckedAt224Size32 : audit (ShapeBank.check p096) 224 32 = true :=
  @audit_join _ 224 16 16 p096CheckedAt224 p096CheckedAt240

private theorem p096CheckedAt0Size64 : audit (ShapeBank.check p096) 0 64 = true :=
  @audit_join _ 0 32 32 p096CheckedAt0Size32 p096CheckedAt32Size32

private theorem p096CheckedAt64Size64 : audit (ShapeBank.check p096) 64 64 = true :=
  @audit_join _ 64 32 32 p096CheckedAt64Size32 p096CheckedAt96Size32

private theorem p096CheckedAt128Size64 : audit (ShapeBank.check p096) 128 64 = true :=
  @audit_join _ 128 32 32 p096CheckedAt128Size32 p096CheckedAt160Size32

private theorem p096CheckedAt192Size64 : audit (ShapeBank.check p096) 192 64 = true :=
  @audit_join _ 192 32 32 p096CheckedAt192Size32 p096CheckedAt224Size32

private theorem p096CheckedAt0Size128 : audit (ShapeBank.check p096) 0 128 = true :=
  @audit_join _ 0 64 64 p096CheckedAt0Size64 p096CheckedAt64Size64

private theorem p096CheckedAt128Size128 : audit (ShapeBank.check p096) 128 128 = true :=
  @audit_join _ 128 64 64 p096CheckedAt128Size64 p096CheckedAt192Size64

private theorem p096CheckedAt0Size256 : audit (ShapeBank.check p096) 0 256 = true :=
  @audit_join _ 0 128 128 p096CheckedAt0Size128 p096CheckedAt128Size128

theorem p096Checked : ShapeBank.Valid p096 256 :=
  fun i hi => audit_at p096CheckedAt0Size256 (Nat.zero_le i) hi

end Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskReplay.ShapeTables

end

section

namespace Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskReplay.ShapeTables

set_option maxRecDepth 65536
set_option maxHeartbeats 0

private theorem p097CheckedAt0 : audit (ShapeBank.check p097) 0 16 = true := by decide +kernel

private theorem p097CheckedAt16 : audit (ShapeBank.check p097) 16 16 = true := by decide +kernel

private theorem p097CheckedAt32 : audit (ShapeBank.check p097) 32 16 = true := by decide +kernel

private theorem p097CheckedAt48 : audit (ShapeBank.check p097) 48 16 = true := by decide +kernel

private theorem p097CheckedAt64 : audit (ShapeBank.check p097) 64 16 = true := by decide +kernel

private theorem p097CheckedAt80 : audit (ShapeBank.check p097) 80 16 = true := by decide +kernel

private theorem p097CheckedAt96 : audit (ShapeBank.check p097) 96 16 = true := by decide +kernel

private theorem p097CheckedAt112 : audit (ShapeBank.check p097) 112 16 = true := by decide +kernel

private theorem p097CheckedAt128 : audit (ShapeBank.check p097) 128 16 = true := by decide +kernel

private theorem p097CheckedAt144 : audit (ShapeBank.check p097) 144 16 = true := by decide +kernel

private theorem p097CheckedAt160 : audit (ShapeBank.check p097) 160 16 = true := by decide +kernel

private theorem p097CheckedAt176 : audit (ShapeBank.check p097) 176 16 = true := by decide +kernel

private theorem p097CheckedAt192 : audit (ShapeBank.check p097) 192 16 = true := by decide +kernel

private theorem p097CheckedAt208 : audit (ShapeBank.check p097) 208 16 = true := by decide +kernel

private theorem p097CheckedAt224 : audit (ShapeBank.check p097) 224 16 = true := by decide +kernel

private theorem p097CheckedAt240 : audit (ShapeBank.check p097) 240 16 = true := by decide +kernel

private theorem p097CheckedAt0Size32 : audit (ShapeBank.check p097) 0 32 = true :=
  @audit_join _ 0 16 16 p097CheckedAt0 p097CheckedAt16

private theorem p097CheckedAt32Size32 : audit (ShapeBank.check p097) 32 32 = true :=
  @audit_join _ 32 16 16 p097CheckedAt32 p097CheckedAt48

private theorem p097CheckedAt64Size32 : audit (ShapeBank.check p097) 64 32 = true :=
  @audit_join _ 64 16 16 p097CheckedAt64 p097CheckedAt80

private theorem p097CheckedAt96Size32 : audit (ShapeBank.check p097) 96 32 = true :=
  @audit_join _ 96 16 16 p097CheckedAt96 p097CheckedAt112

private theorem p097CheckedAt128Size32 : audit (ShapeBank.check p097) 128 32 = true :=
  @audit_join _ 128 16 16 p097CheckedAt128 p097CheckedAt144

private theorem p097CheckedAt160Size32 : audit (ShapeBank.check p097) 160 32 = true :=
  @audit_join _ 160 16 16 p097CheckedAt160 p097CheckedAt176

private theorem p097CheckedAt192Size32 : audit (ShapeBank.check p097) 192 32 = true :=
  @audit_join _ 192 16 16 p097CheckedAt192 p097CheckedAt208

private theorem p097CheckedAt224Size32 : audit (ShapeBank.check p097) 224 32 = true :=
  @audit_join _ 224 16 16 p097CheckedAt224 p097CheckedAt240

private theorem p097CheckedAt0Size64 : audit (ShapeBank.check p097) 0 64 = true :=
  @audit_join _ 0 32 32 p097CheckedAt0Size32 p097CheckedAt32Size32

private theorem p097CheckedAt64Size64 : audit (ShapeBank.check p097) 64 64 = true :=
  @audit_join _ 64 32 32 p097CheckedAt64Size32 p097CheckedAt96Size32

private theorem p097CheckedAt128Size64 : audit (ShapeBank.check p097) 128 64 = true :=
  @audit_join _ 128 32 32 p097CheckedAt128Size32 p097CheckedAt160Size32

private theorem p097CheckedAt192Size64 : audit (ShapeBank.check p097) 192 64 = true :=
  @audit_join _ 192 32 32 p097CheckedAt192Size32 p097CheckedAt224Size32

private theorem p097CheckedAt0Size128 : audit (ShapeBank.check p097) 0 128 = true :=
  @audit_join _ 0 64 64 p097CheckedAt0Size64 p097CheckedAt64Size64

private theorem p097CheckedAt128Size128 : audit (ShapeBank.check p097) 128 128 = true :=
  @audit_join _ 128 64 64 p097CheckedAt128Size64 p097CheckedAt192Size64

private theorem p097CheckedAt0Size256 : audit (ShapeBank.check p097) 0 256 = true :=
  @audit_join _ 0 128 128 p097CheckedAt0Size128 p097CheckedAt128Size128

theorem p097Checked : ShapeBank.Valid p097 256 :=
  fun i hi => audit_at p097CheckedAt0Size256 (Nat.zero_le i) hi

end Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskReplay.ShapeTables

end

section

namespace Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskReplay.ShapeTables

set_option maxRecDepth 65536
set_option maxHeartbeats 0

private theorem p098CheckedAt0 : audit (ShapeBank.check p098) 0 16 = true := by decide +kernel

private theorem p098CheckedAt16 : audit (ShapeBank.check p098) 16 16 = true := by decide +kernel

private theorem p098CheckedAt32 : audit (ShapeBank.check p098) 32 16 = true := by decide +kernel

private theorem p098CheckedAt48 : audit (ShapeBank.check p098) 48 16 = true := by decide +kernel

private theorem p098CheckedAt64 : audit (ShapeBank.check p098) 64 16 = true := by decide +kernel

private theorem p098CheckedAt80 : audit (ShapeBank.check p098) 80 16 = true := by decide +kernel

private theorem p098CheckedAt96 : audit (ShapeBank.check p098) 96 16 = true := by decide +kernel

private theorem p098CheckedAt112 : audit (ShapeBank.check p098) 112 16 = true := by decide +kernel

private theorem p098CheckedAt128 : audit (ShapeBank.check p098) 128 16 = true := by decide +kernel

private theorem p098CheckedAt144 : audit (ShapeBank.check p098) 144 16 = true := by decide +kernel

private theorem p098CheckedAt160 : audit (ShapeBank.check p098) 160 16 = true := by decide +kernel

private theorem p098CheckedAt176 : audit (ShapeBank.check p098) 176 16 = true := by decide +kernel

private theorem p098CheckedAt192 : audit (ShapeBank.check p098) 192 16 = true := by decide +kernel

private theorem p098CheckedAt208 : audit (ShapeBank.check p098) 208 16 = true := by decide +kernel

private theorem p098CheckedAt224 : audit (ShapeBank.check p098) 224 16 = true := by decide +kernel

private theorem p098CheckedAt240 : audit (ShapeBank.check p098) 240 16 = true := by decide +kernel

private theorem p098CheckedAt0Size32 : audit (ShapeBank.check p098) 0 32 = true :=
  @audit_join _ 0 16 16 p098CheckedAt0 p098CheckedAt16

private theorem p098CheckedAt32Size32 : audit (ShapeBank.check p098) 32 32 = true :=
  @audit_join _ 32 16 16 p098CheckedAt32 p098CheckedAt48

private theorem p098CheckedAt64Size32 : audit (ShapeBank.check p098) 64 32 = true :=
  @audit_join _ 64 16 16 p098CheckedAt64 p098CheckedAt80

private theorem p098CheckedAt96Size32 : audit (ShapeBank.check p098) 96 32 = true :=
  @audit_join _ 96 16 16 p098CheckedAt96 p098CheckedAt112

private theorem p098CheckedAt128Size32 : audit (ShapeBank.check p098) 128 32 = true :=
  @audit_join _ 128 16 16 p098CheckedAt128 p098CheckedAt144

private theorem p098CheckedAt160Size32 : audit (ShapeBank.check p098) 160 32 = true :=
  @audit_join _ 160 16 16 p098CheckedAt160 p098CheckedAt176

private theorem p098CheckedAt192Size32 : audit (ShapeBank.check p098) 192 32 = true :=
  @audit_join _ 192 16 16 p098CheckedAt192 p098CheckedAt208

private theorem p098CheckedAt224Size32 : audit (ShapeBank.check p098) 224 32 = true :=
  @audit_join _ 224 16 16 p098CheckedAt224 p098CheckedAt240

private theorem p098CheckedAt0Size64 : audit (ShapeBank.check p098) 0 64 = true :=
  @audit_join _ 0 32 32 p098CheckedAt0Size32 p098CheckedAt32Size32

private theorem p098CheckedAt64Size64 : audit (ShapeBank.check p098) 64 64 = true :=
  @audit_join _ 64 32 32 p098CheckedAt64Size32 p098CheckedAt96Size32

private theorem p098CheckedAt128Size64 : audit (ShapeBank.check p098) 128 64 = true :=
  @audit_join _ 128 32 32 p098CheckedAt128Size32 p098CheckedAt160Size32

private theorem p098CheckedAt192Size64 : audit (ShapeBank.check p098) 192 64 = true :=
  @audit_join _ 192 32 32 p098CheckedAt192Size32 p098CheckedAt224Size32

private theorem p098CheckedAt0Size128 : audit (ShapeBank.check p098) 0 128 = true :=
  @audit_join _ 0 64 64 p098CheckedAt0Size64 p098CheckedAt64Size64

private theorem p098CheckedAt128Size128 : audit (ShapeBank.check p098) 128 128 = true :=
  @audit_join _ 128 64 64 p098CheckedAt128Size64 p098CheckedAt192Size64

private theorem p098CheckedAt0Size256 : audit (ShapeBank.check p098) 0 256 = true :=
  @audit_join _ 0 128 128 p098CheckedAt0Size128 p098CheckedAt128Size128

theorem p098Checked : ShapeBank.Valid p098 256 :=
  fun i hi => audit_at p098CheckedAt0Size256 (Nat.zero_le i) hi

end Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskReplay.ShapeTables

end

section

namespace Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskReplay.ShapeTables

set_option maxRecDepth 65536
set_option maxHeartbeats 0

private theorem p099CheckedAt0 : audit (ShapeBank.check p099) 0 16 = true := by decide +kernel

private theorem p099CheckedAt16 : audit (ShapeBank.check p099) 16 16 = true := by decide +kernel

private theorem p099CheckedAt32 : audit (ShapeBank.check p099) 32 16 = true := by decide +kernel

private theorem p099CheckedAt48 : audit (ShapeBank.check p099) 48 16 = true := by decide +kernel

private theorem p099CheckedAt64 : audit (ShapeBank.check p099) 64 16 = true := by decide +kernel

private theorem p099CheckedAt80 : audit (ShapeBank.check p099) 80 16 = true := by decide +kernel

private theorem p099CheckedAt96 : audit (ShapeBank.check p099) 96 16 = true := by decide +kernel

private theorem p099CheckedAt112 : audit (ShapeBank.check p099) 112 16 = true := by decide +kernel

private theorem p099CheckedAt128 : audit (ShapeBank.check p099) 128 16 = true := by decide +kernel

private theorem p099CheckedAt144 : audit (ShapeBank.check p099) 144 16 = true := by decide +kernel

private theorem p099CheckedAt160 : audit (ShapeBank.check p099) 160 16 = true := by decide +kernel

private theorem p099CheckedAt176 : audit (ShapeBank.check p099) 176 16 = true := by decide +kernel

private theorem p099CheckedAt192 : audit (ShapeBank.check p099) 192 16 = true := by decide +kernel

private theorem p099CheckedAt208 : audit (ShapeBank.check p099) 208 16 = true := by decide +kernel

private theorem p099CheckedAt224 : audit (ShapeBank.check p099) 224 16 = true := by decide +kernel

private theorem p099CheckedAt240 : audit (ShapeBank.check p099) 240 16 = true := by decide +kernel

private theorem p099CheckedAt0Size32 : audit (ShapeBank.check p099) 0 32 = true :=
  @audit_join _ 0 16 16 p099CheckedAt0 p099CheckedAt16

private theorem p099CheckedAt32Size32 : audit (ShapeBank.check p099) 32 32 = true :=
  @audit_join _ 32 16 16 p099CheckedAt32 p099CheckedAt48

private theorem p099CheckedAt64Size32 : audit (ShapeBank.check p099) 64 32 = true :=
  @audit_join _ 64 16 16 p099CheckedAt64 p099CheckedAt80

private theorem p099CheckedAt96Size32 : audit (ShapeBank.check p099) 96 32 = true :=
  @audit_join _ 96 16 16 p099CheckedAt96 p099CheckedAt112

private theorem p099CheckedAt128Size32 : audit (ShapeBank.check p099) 128 32 = true :=
  @audit_join _ 128 16 16 p099CheckedAt128 p099CheckedAt144

private theorem p099CheckedAt160Size32 : audit (ShapeBank.check p099) 160 32 = true :=
  @audit_join _ 160 16 16 p099CheckedAt160 p099CheckedAt176

private theorem p099CheckedAt192Size32 : audit (ShapeBank.check p099) 192 32 = true :=
  @audit_join _ 192 16 16 p099CheckedAt192 p099CheckedAt208

private theorem p099CheckedAt224Size32 : audit (ShapeBank.check p099) 224 32 = true :=
  @audit_join _ 224 16 16 p099CheckedAt224 p099CheckedAt240

private theorem p099CheckedAt0Size64 : audit (ShapeBank.check p099) 0 64 = true :=
  @audit_join _ 0 32 32 p099CheckedAt0Size32 p099CheckedAt32Size32

private theorem p099CheckedAt64Size64 : audit (ShapeBank.check p099) 64 64 = true :=
  @audit_join _ 64 32 32 p099CheckedAt64Size32 p099CheckedAt96Size32

private theorem p099CheckedAt128Size64 : audit (ShapeBank.check p099) 128 64 = true :=
  @audit_join _ 128 32 32 p099CheckedAt128Size32 p099CheckedAt160Size32

private theorem p099CheckedAt192Size64 : audit (ShapeBank.check p099) 192 64 = true :=
  @audit_join _ 192 32 32 p099CheckedAt192Size32 p099CheckedAt224Size32

private theorem p099CheckedAt0Size128 : audit (ShapeBank.check p099) 0 128 = true :=
  @audit_join _ 0 64 64 p099CheckedAt0Size64 p099CheckedAt64Size64

private theorem p099CheckedAt128Size128 : audit (ShapeBank.check p099) 128 128 = true :=
  @audit_join _ 128 64 64 p099CheckedAt128Size64 p099CheckedAt192Size64

private theorem p099CheckedAt0Size256 : audit (ShapeBank.check p099) 0 256 = true :=
  @audit_join _ 0 128 128 p099CheckedAt0Size128 p099CheckedAt128Size128

theorem p099Checked : ShapeBank.Valid p099 256 :=
  fun i hi => audit_at p099CheckedAt0Size256 (Nat.zero_le i) hi

end Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskReplay.ShapeTables

end
