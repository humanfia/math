-- Adapted from LOT o145, 15bdda61 at 15bdda615153, Submission/Obl/Piccirillo__shearedGridReducedLeeRank/ShapeTables/Check/P056To059.lean.
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskShapeBank
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.ShapeTables.Data.P056To059

section

namespace Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskReplay.ShapeTables

set_option maxRecDepth 65536
set_option maxHeartbeats 0

private theorem p056CheckedAt0 : audit (ShapeBank.check p056) 0 16 = true := by decide +kernel

private theorem p056CheckedAt16 : audit (ShapeBank.check p056) 16 16 = true := by decide +kernel

private theorem p056CheckedAt32 : audit (ShapeBank.check p056) 32 16 = true := by decide +kernel

private theorem p056CheckedAt48 : audit (ShapeBank.check p056) 48 16 = true := by decide +kernel

private theorem p056CheckedAt64 : audit (ShapeBank.check p056) 64 16 = true := by decide +kernel

private theorem p056CheckedAt80 : audit (ShapeBank.check p056) 80 16 = true := by decide +kernel

private theorem p056CheckedAt96 : audit (ShapeBank.check p056) 96 16 = true := by decide +kernel

private theorem p056CheckedAt112 : audit (ShapeBank.check p056) 112 16 = true := by decide +kernel

private theorem p056CheckedAt128 : audit (ShapeBank.check p056) 128 16 = true := by decide +kernel

private theorem p056CheckedAt144 : audit (ShapeBank.check p056) 144 16 = true := by decide +kernel

private theorem p056CheckedAt160 : audit (ShapeBank.check p056) 160 16 = true := by decide +kernel

private theorem p056CheckedAt176 : audit (ShapeBank.check p056) 176 16 = true := by decide +kernel

private theorem p056CheckedAt192 : audit (ShapeBank.check p056) 192 16 = true := by decide +kernel

private theorem p056CheckedAt208 : audit (ShapeBank.check p056) 208 16 = true := by decide +kernel

private theorem p056CheckedAt224 : audit (ShapeBank.check p056) 224 16 = true := by decide +kernel

private theorem p056CheckedAt240 : audit (ShapeBank.check p056) 240 16 = true := by decide +kernel

private theorem p056CheckedAt0Size32 : audit (ShapeBank.check p056) 0 32 = true :=
  @audit_join _ 0 16 16 p056CheckedAt0 p056CheckedAt16

private theorem p056CheckedAt32Size32 : audit (ShapeBank.check p056) 32 32 = true :=
  @audit_join _ 32 16 16 p056CheckedAt32 p056CheckedAt48

private theorem p056CheckedAt64Size32 : audit (ShapeBank.check p056) 64 32 = true :=
  @audit_join _ 64 16 16 p056CheckedAt64 p056CheckedAt80

private theorem p056CheckedAt96Size32 : audit (ShapeBank.check p056) 96 32 = true :=
  @audit_join _ 96 16 16 p056CheckedAt96 p056CheckedAt112

private theorem p056CheckedAt128Size32 : audit (ShapeBank.check p056) 128 32 = true :=
  @audit_join _ 128 16 16 p056CheckedAt128 p056CheckedAt144

private theorem p056CheckedAt160Size32 : audit (ShapeBank.check p056) 160 32 = true :=
  @audit_join _ 160 16 16 p056CheckedAt160 p056CheckedAt176

private theorem p056CheckedAt192Size32 : audit (ShapeBank.check p056) 192 32 = true :=
  @audit_join _ 192 16 16 p056CheckedAt192 p056CheckedAt208

private theorem p056CheckedAt224Size32 : audit (ShapeBank.check p056) 224 32 = true :=
  @audit_join _ 224 16 16 p056CheckedAt224 p056CheckedAt240

private theorem p056CheckedAt0Size64 : audit (ShapeBank.check p056) 0 64 = true :=
  @audit_join _ 0 32 32 p056CheckedAt0Size32 p056CheckedAt32Size32

private theorem p056CheckedAt64Size64 : audit (ShapeBank.check p056) 64 64 = true :=
  @audit_join _ 64 32 32 p056CheckedAt64Size32 p056CheckedAt96Size32

private theorem p056CheckedAt128Size64 : audit (ShapeBank.check p056) 128 64 = true :=
  @audit_join _ 128 32 32 p056CheckedAt128Size32 p056CheckedAt160Size32

private theorem p056CheckedAt192Size64 : audit (ShapeBank.check p056) 192 64 = true :=
  @audit_join _ 192 32 32 p056CheckedAt192Size32 p056CheckedAt224Size32

private theorem p056CheckedAt0Size128 : audit (ShapeBank.check p056) 0 128 = true :=
  @audit_join _ 0 64 64 p056CheckedAt0Size64 p056CheckedAt64Size64

private theorem p056CheckedAt128Size128 : audit (ShapeBank.check p056) 128 128 = true :=
  @audit_join _ 128 64 64 p056CheckedAt128Size64 p056CheckedAt192Size64

private theorem p056CheckedAt0Size256 : audit (ShapeBank.check p056) 0 256 = true :=
  @audit_join _ 0 128 128 p056CheckedAt0Size128 p056CheckedAt128Size128

theorem p056Checked : ShapeBank.Valid p056 256 :=
  fun i hi => audit_at p056CheckedAt0Size256 (Nat.zero_le i) hi

end Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskReplay.ShapeTables

end

section

namespace Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskReplay.ShapeTables

set_option maxRecDepth 65536
set_option maxHeartbeats 0

private theorem p057CheckedAt0 : audit (ShapeBank.check p057) 0 16 = true := by decide +kernel

private theorem p057CheckedAt16 : audit (ShapeBank.check p057) 16 16 = true := by decide +kernel

private theorem p057CheckedAt32 : audit (ShapeBank.check p057) 32 16 = true := by decide +kernel

private theorem p057CheckedAt48 : audit (ShapeBank.check p057) 48 16 = true := by decide +kernel

private theorem p057CheckedAt64 : audit (ShapeBank.check p057) 64 16 = true := by decide +kernel

private theorem p057CheckedAt80 : audit (ShapeBank.check p057) 80 16 = true := by decide +kernel

private theorem p057CheckedAt96 : audit (ShapeBank.check p057) 96 16 = true := by decide +kernel

private theorem p057CheckedAt112 : audit (ShapeBank.check p057) 112 16 = true := by decide +kernel

private theorem p057CheckedAt128 : audit (ShapeBank.check p057) 128 16 = true := by decide +kernel

private theorem p057CheckedAt144 : audit (ShapeBank.check p057) 144 16 = true := by decide +kernel

private theorem p057CheckedAt160 : audit (ShapeBank.check p057) 160 16 = true := by decide +kernel

private theorem p057CheckedAt176 : audit (ShapeBank.check p057) 176 16 = true := by decide +kernel

private theorem p057CheckedAt192 : audit (ShapeBank.check p057) 192 16 = true := by decide +kernel

private theorem p057CheckedAt208 : audit (ShapeBank.check p057) 208 16 = true := by decide +kernel

private theorem p057CheckedAt224 : audit (ShapeBank.check p057) 224 16 = true := by decide +kernel

private theorem p057CheckedAt240 : audit (ShapeBank.check p057) 240 16 = true := by decide +kernel

private theorem p057CheckedAt0Size32 : audit (ShapeBank.check p057) 0 32 = true :=
  @audit_join _ 0 16 16 p057CheckedAt0 p057CheckedAt16

private theorem p057CheckedAt32Size32 : audit (ShapeBank.check p057) 32 32 = true :=
  @audit_join _ 32 16 16 p057CheckedAt32 p057CheckedAt48

private theorem p057CheckedAt64Size32 : audit (ShapeBank.check p057) 64 32 = true :=
  @audit_join _ 64 16 16 p057CheckedAt64 p057CheckedAt80

private theorem p057CheckedAt96Size32 : audit (ShapeBank.check p057) 96 32 = true :=
  @audit_join _ 96 16 16 p057CheckedAt96 p057CheckedAt112

private theorem p057CheckedAt128Size32 : audit (ShapeBank.check p057) 128 32 = true :=
  @audit_join _ 128 16 16 p057CheckedAt128 p057CheckedAt144

private theorem p057CheckedAt160Size32 : audit (ShapeBank.check p057) 160 32 = true :=
  @audit_join _ 160 16 16 p057CheckedAt160 p057CheckedAt176

private theorem p057CheckedAt192Size32 : audit (ShapeBank.check p057) 192 32 = true :=
  @audit_join _ 192 16 16 p057CheckedAt192 p057CheckedAt208

private theorem p057CheckedAt224Size32 : audit (ShapeBank.check p057) 224 32 = true :=
  @audit_join _ 224 16 16 p057CheckedAt224 p057CheckedAt240

private theorem p057CheckedAt0Size64 : audit (ShapeBank.check p057) 0 64 = true :=
  @audit_join _ 0 32 32 p057CheckedAt0Size32 p057CheckedAt32Size32

private theorem p057CheckedAt64Size64 : audit (ShapeBank.check p057) 64 64 = true :=
  @audit_join _ 64 32 32 p057CheckedAt64Size32 p057CheckedAt96Size32

private theorem p057CheckedAt128Size64 : audit (ShapeBank.check p057) 128 64 = true :=
  @audit_join _ 128 32 32 p057CheckedAt128Size32 p057CheckedAt160Size32

private theorem p057CheckedAt192Size64 : audit (ShapeBank.check p057) 192 64 = true :=
  @audit_join _ 192 32 32 p057CheckedAt192Size32 p057CheckedAt224Size32

private theorem p057CheckedAt0Size128 : audit (ShapeBank.check p057) 0 128 = true :=
  @audit_join _ 0 64 64 p057CheckedAt0Size64 p057CheckedAt64Size64

private theorem p057CheckedAt128Size128 : audit (ShapeBank.check p057) 128 128 = true :=
  @audit_join _ 128 64 64 p057CheckedAt128Size64 p057CheckedAt192Size64

private theorem p057CheckedAt0Size256 : audit (ShapeBank.check p057) 0 256 = true :=
  @audit_join _ 0 128 128 p057CheckedAt0Size128 p057CheckedAt128Size128

theorem p057Checked : ShapeBank.Valid p057 256 :=
  fun i hi => audit_at p057CheckedAt0Size256 (Nat.zero_le i) hi

end Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskReplay.ShapeTables

end

section

namespace Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskReplay.ShapeTables

set_option maxRecDepth 65536
set_option maxHeartbeats 0

private theorem p058CheckedAt0 : audit (ShapeBank.check p058) 0 16 = true := by decide +kernel

private theorem p058CheckedAt16 : audit (ShapeBank.check p058) 16 16 = true := by decide +kernel

private theorem p058CheckedAt32 : audit (ShapeBank.check p058) 32 16 = true := by decide +kernel

private theorem p058CheckedAt48 : audit (ShapeBank.check p058) 48 16 = true := by decide +kernel

private theorem p058CheckedAt64 : audit (ShapeBank.check p058) 64 16 = true := by decide +kernel

private theorem p058CheckedAt80 : audit (ShapeBank.check p058) 80 16 = true := by decide +kernel

private theorem p058CheckedAt96 : audit (ShapeBank.check p058) 96 16 = true := by decide +kernel

private theorem p058CheckedAt112 : audit (ShapeBank.check p058) 112 16 = true := by decide +kernel

private theorem p058CheckedAt128 : audit (ShapeBank.check p058) 128 16 = true := by decide +kernel

private theorem p058CheckedAt144 : audit (ShapeBank.check p058) 144 16 = true := by decide +kernel

private theorem p058CheckedAt160 : audit (ShapeBank.check p058) 160 16 = true := by decide +kernel

private theorem p058CheckedAt176 : audit (ShapeBank.check p058) 176 16 = true := by decide +kernel

private theorem p058CheckedAt192 : audit (ShapeBank.check p058) 192 16 = true := by decide +kernel

private theorem p058CheckedAt208 : audit (ShapeBank.check p058) 208 16 = true := by decide +kernel

private theorem p058CheckedAt224 : audit (ShapeBank.check p058) 224 16 = true := by decide +kernel

private theorem p058CheckedAt240 : audit (ShapeBank.check p058) 240 16 = true := by decide +kernel

private theorem p058CheckedAt0Size32 : audit (ShapeBank.check p058) 0 32 = true :=
  @audit_join _ 0 16 16 p058CheckedAt0 p058CheckedAt16

private theorem p058CheckedAt32Size32 : audit (ShapeBank.check p058) 32 32 = true :=
  @audit_join _ 32 16 16 p058CheckedAt32 p058CheckedAt48

private theorem p058CheckedAt64Size32 : audit (ShapeBank.check p058) 64 32 = true :=
  @audit_join _ 64 16 16 p058CheckedAt64 p058CheckedAt80

private theorem p058CheckedAt96Size32 : audit (ShapeBank.check p058) 96 32 = true :=
  @audit_join _ 96 16 16 p058CheckedAt96 p058CheckedAt112

private theorem p058CheckedAt128Size32 : audit (ShapeBank.check p058) 128 32 = true :=
  @audit_join _ 128 16 16 p058CheckedAt128 p058CheckedAt144

private theorem p058CheckedAt160Size32 : audit (ShapeBank.check p058) 160 32 = true :=
  @audit_join _ 160 16 16 p058CheckedAt160 p058CheckedAt176

private theorem p058CheckedAt192Size32 : audit (ShapeBank.check p058) 192 32 = true :=
  @audit_join _ 192 16 16 p058CheckedAt192 p058CheckedAt208

private theorem p058CheckedAt224Size32 : audit (ShapeBank.check p058) 224 32 = true :=
  @audit_join _ 224 16 16 p058CheckedAt224 p058CheckedAt240

private theorem p058CheckedAt0Size64 : audit (ShapeBank.check p058) 0 64 = true :=
  @audit_join _ 0 32 32 p058CheckedAt0Size32 p058CheckedAt32Size32

private theorem p058CheckedAt64Size64 : audit (ShapeBank.check p058) 64 64 = true :=
  @audit_join _ 64 32 32 p058CheckedAt64Size32 p058CheckedAt96Size32

private theorem p058CheckedAt128Size64 : audit (ShapeBank.check p058) 128 64 = true :=
  @audit_join _ 128 32 32 p058CheckedAt128Size32 p058CheckedAt160Size32

private theorem p058CheckedAt192Size64 : audit (ShapeBank.check p058) 192 64 = true :=
  @audit_join _ 192 32 32 p058CheckedAt192Size32 p058CheckedAt224Size32

private theorem p058CheckedAt0Size128 : audit (ShapeBank.check p058) 0 128 = true :=
  @audit_join _ 0 64 64 p058CheckedAt0Size64 p058CheckedAt64Size64

private theorem p058CheckedAt128Size128 : audit (ShapeBank.check p058) 128 128 = true :=
  @audit_join _ 128 64 64 p058CheckedAt128Size64 p058CheckedAt192Size64

private theorem p058CheckedAt0Size256 : audit (ShapeBank.check p058) 0 256 = true :=
  @audit_join _ 0 128 128 p058CheckedAt0Size128 p058CheckedAt128Size128

theorem p058Checked : ShapeBank.Valid p058 256 :=
  fun i hi => audit_at p058CheckedAt0Size256 (Nat.zero_le i) hi

end Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskReplay.ShapeTables

end

section

namespace Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskReplay.ShapeTables

set_option maxRecDepth 65536
set_option maxHeartbeats 0

private theorem p059CheckedAt0 : audit (ShapeBank.check p059) 0 16 = true := by decide +kernel

private theorem p059CheckedAt16 : audit (ShapeBank.check p059) 16 16 = true := by decide +kernel

private theorem p059CheckedAt32 : audit (ShapeBank.check p059) 32 16 = true := by decide +kernel

private theorem p059CheckedAt48 : audit (ShapeBank.check p059) 48 16 = true := by decide +kernel

private theorem p059CheckedAt64 : audit (ShapeBank.check p059) 64 16 = true := by decide +kernel

private theorem p059CheckedAt80 : audit (ShapeBank.check p059) 80 16 = true := by decide +kernel

private theorem p059CheckedAt96 : audit (ShapeBank.check p059) 96 16 = true := by decide +kernel

private theorem p059CheckedAt112 : audit (ShapeBank.check p059) 112 16 = true := by decide +kernel

private theorem p059CheckedAt128 : audit (ShapeBank.check p059) 128 16 = true := by decide +kernel

private theorem p059CheckedAt144 : audit (ShapeBank.check p059) 144 16 = true := by decide +kernel

private theorem p059CheckedAt160 : audit (ShapeBank.check p059) 160 16 = true := by decide +kernel

private theorem p059CheckedAt176 : audit (ShapeBank.check p059) 176 16 = true := by decide +kernel

private theorem p059CheckedAt192 : audit (ShapeBank.check p059) 192 16 = true := by decide +kernel

private theorem p059CheckedAt208 : audit (ShapeBank.check p059) 208 16 = true := by decide +kernel

private theorem p059CheckedAt224 : audit (ShapeBank.check p059) 224 16 = true := by decide +kernel

private theorem p059CheckedAt240 : audit (ShapeBank.check p059) 240 16 = true := by decide +kernel

private theorem p059CheckedAt0Size32 : audit (ShapeBank.check p059) 0 32 = true :=
  @audit_join _ 0 16 16 p059CheckedAt0 p059CheckedAt16

private theorem p059CheckedAt32Size32 : audit (ShapeBank.check p059) 32 32 = true :=
  @audit_join _ 32 16 16 p059CheckedAt32 p059CheckedAt48

private theorem p059CheckedAt64Size32 : audit (ShapeBank.check p059) 64 32 = true :=
  @audit_join _ 64 16 16 p059CheckedAt64 p059CheckedAt80

private theorem p059CheckedAt96Size32 : audit (ShapeBank.check p059) 96 32 = true :=
  @audit_join _ 96 16 16 p059CheckedAt96 p059CheckedAt112

private theorem p059CheckedAt128Size32 : audit (ShapeBank.check p059) 128 32 = true :=
  @audit_join _ 128 16 16 p059CheckedAt128 p059CheckedAt144

private theorem p059CheckedAt160Size32 : audit (ShapeBank.check p059) 160 32 = true :=
  @audit_join _ 160 16 16 p059CheckedAt160 p059CheckedAt176

private theorem p059CheckedAt192Size32 : audit (ShapeBank.check p059) 192 32 = true :=
  @audit_join _ 192 16 16 p059CheckedAt192 p059CheckedAt208

private theorem p059CheckedAt224Size32 : audit (ShapeBank.check p059) 224 32 = true :=
  @audit_join _ 224 16 16 p059CheckedAt224 p059CheckedAt240

private theorem p059CheckedAt0Size64 : audit (ShapeBank.check p059) 0 64 = true :=
  @audit_join _ 0 32 32 p059CheckedAt0Size32 p059CheckedAt32Size32

private theorem p059CheckedAt64Size64 : audit (ShapeBank.check p059) 64 64 = true :=
  @audit_join _ 64 32 32 p059CheckedAt64Size32 p059CheckedAt96Size32

private theorem p059CheckedAt128Size64 : audit (ShapeBank.check p059) 128 64 = true :=
  @audit_join _ 128 32 32 p059CheckedAt128Size32 p059CheckedAt160Size32

private theorem p059CheckedAt192Size64 : audit (ShapeBank.check p059) 192 64 = true :=
  @audit_join _ 192 32 32 p059CheckedAt192Size32 p059CheckedAt224Size32

private theorem p059CheckedAt0Size128 : audit (ShapeBank.check p059) 0 128 = true :=
  @audit_join _ 0 64 64 p059CheckedAt0Size64 p059CheckedAt64Size64

private theorem p059CheckedAt128Size128 : audit (ShapeBank.check p059) 128 128 = true :=
  @audit_join _ 128 64 64 p059CheckedAt128Size64 p059CheckedAt192Size64

private theorem p059CheckedAt0Size256 : audit (ShapeBank.check p059) 0 256 = true :=
  @audit_join _ 0 128 128 p059CheckedAt0Size128 p059CheckedAt128Size128

theorem p059Checked : ShapeBank.Valid p059 256 :=
  fun i hi => audit_at p059CheckedAt0Size256 (Nat.zero_le i) hi

end Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskReplay.ShapeTables

end
