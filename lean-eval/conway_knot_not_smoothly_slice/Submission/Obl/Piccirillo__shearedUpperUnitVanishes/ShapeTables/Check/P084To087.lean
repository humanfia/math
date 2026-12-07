-- Adapted from LOT o145, 15bdda61 at 15bdda615153, Submission/Obl/Piccirillo__shearedGridReducedLeeRank/ShapeTables/Check/P084To087.lean.
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskShapeBank
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.ShapeTables.Data.P084To087

section

namespace Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskReplay.ShapeTables

set_option maxRecDepth 65536
set_option maxHeartbeats 0

private theorem p084CheckedAt0 : audit (ShapeBank.check p084) 0 16 = true := by decide +kernel

private theorem p084CheckedAt16 : audit (ShapeBank.check p084) 16 16 = true := by decide +kernel

private theorem p084CheckedAt32 : audit (ShapeBank.check p084) 32 16 = true := by decide +kernel

private theorem p084CheckedAt48 : audit (ShapeBank.check p084) 48 16 = true := by decide +kernel

private theorem p084CheckedAt64 : audit (ShapeBank.check p084) 64 16 = true := by decide +kernel

private theorem p084CheckedAt80 : audit (ShapeBank.check p084) 80 16 = true := by decide +kernel

private theorem p084CheckedAt96 : audit (ShapeBank.check p084) 96 16 = true := by decide +kernel

private theorem p084CheckedAt112 : audit (ShapeBank.check p084) 112 16 = true := by decide +kernel

private theorem p084CheckedAt128 : audit (ShapeBank.check p084) 128 16 = true := by decide +kernel

private theorem p084CheckedAt144 : audit (ShapeBank.check p084) 144 16 = true := by decide +kernel

private theorem p084CheckedAt160 : audit (ShapeBank.check p084) 160 16 = true := by decide +kernel

private theorem p084CheckedAt176 : audit (ShapeBank.check p084) 176 16 = true := by decide +kernel

private theorem p084CheckedAt192 : audit (ShapeBank.check p084) 192 16 = true := by decide +kernel

private theorem p084CheckedAt208 : audit (ShapeBank.check p084) 208 16 = true := by decide +kernel

private theorem p084CheckedAt224 : audit (ShapeBank.check p084) 224 16 = true := by decide +kernel

private theorem p084CheckedAt240 : audit (ShapeBank.check p084) 240 16 = true := by decide +kernel

private theorem p084CheckedAt0Size32 : audit (ShapeBank.check p084) 0 32 = true :=
  @audit_join _ 0 16 16 p084CheckedAt0 p084CheckedAt16

private theorem p084CheckedAt32Size32 : audit (ShapeBank.check p084) 32 32 = true :=
  @audit_join _ 32 16 16 p084CheckedAt32 p084CheckedAt48

private theorem p084CheckedAt64Size32 : audit (ShapeBank.check p084) 64 32 = true :=
  @audit_join _ 64 16 16 p084CheckedAt64 p084CheckedAt80

private theorem p084CheckedAt96Size32 : audit (ShapeBank.check p084) 96 32 = true :=
  @audit_join _ 96 16 16 p084CheckedAt96 p084CheckedAt112

private theorem p084CheckedAt128Size32 : audit (ShapeBank.check p084) 128 32 = true :=
  @audit_join _ 128 16 16 p084CheckedAt128 p084CheckedAt144

private theorem p084CheckedAt160Size32 : audit (ShapeBank.check p084) 160 32 = true :=
  @audit_join _ 160 16 16 p084CheckedAt160 p084CheckedAt176

private theorem p084CheckedAt192Size32 : audit (ShapeBank.check p084) 192 32 = true :=
  @audit_join _ 192 16 16 p084CheckedAt192 p084CheckedAt208

private theorem p084CheckedAt224Size32 : audit (ShapeBank.check p084) 224 32 = true :=
  @audit_join _ 224 16 16 p084CheckedAt224 p084CheckedAt240

private theorem p084CheckedAt0Size64 : audit (ShapeBank.check p084) 0 64 = true :=
  @audit_join _ 0 32 32 p084CheckedAt0Size32 p084CheckedAt32Size32

private theorem p084CheckedAt64Size64 : audit (ShapeBank.check p084) 64 64 = true :=
  @audit_join _ 64 32 32 p084CheckedAt64Size32 p084CheckedAt96Size32

private theorem p084CheckedAt128Size64 : audit (ShapeBank.check p084) 128 64 = true :=
  @audit_join _ 128 32 32 p084CheckedAt128Size32 p084CheckedAt160Size32

private theorem p084CheckedAt192Size64 : audit (ShapeBank.check p084) 192 64 = true :=
  @audit_join _ 192 32 32 p084CheckedAt192Size32 p084CheckedAt224Size32

private theorem p084CheckedAt0Size128 : audit (ShapeBank.check p084) 0 128 = true :=
  @audit_join _ 0 64 64 p084CheckedAt0Size64 p084CheckedAt64Size64

private theorem p084CheckedAt128Size128 : audit (ShapeBank.check p084) 128 128 = true :=
  @audit_join _ 128 64 64 p084CheckedAt128Size64 p084CheckedAt192Size64

private theorem p084CheckedAt0Size256 : audit (ShapeBank.check p084) 0 256 = true :=
  @audit_join _ 0 128 128 p084CheckedAt0Size128 p084CheckedAt128Size128

theorem p084Checked : ShapeBank.Valid p084 256 :=
  fun i hi => audit_at p084CheckedAt0Size256 (Nat.zero_le i) hi

end Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskReplay.ShapeTables

end

section

namespace Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskReplay.ShapeTables

set_option maxRecDepth 65536
set_option maxHeartbeats 0

private theorem p085CheckedAt0 : audit (ShapeBank.check p085) 0 16 = true := by decide +kernel

private theorem p085CheckedAt16 : audit (ShapeBank.check p085) 16 16 = true := by decide +kernel

private theorem p085CheckedAt32 : audit (ShapeBank.check p085) 32 16 = true := by decide +kernel

private theorem p085CheckedAt48 : audit (ShapeBank.check p085) 48 16 = true := by decide +kernel

private theorem p085CheckedAt64 : audit (ShapeBank.check p085) 64 16 = true := by decide +kernel

private theorem p085CheckedAt80 : audit (ShapeBank.check p085) 80 16 = true := by decide +kernel

private theorem p085CheckedAt96 : audit (ShapeBank.check p085) 96 16 = true := by decide +kernel

private theorem p085CheckedAt112 : audit (ShapeBank.check p085) 112 16 = true := by decide +kernel

private theorem p085CheckedAt128 : audit (ShapeBank.check p085) 128 16 = true := by decide +kernel

private theorem p085CheckedAt144 : audit (ShapeBank.check p085) 144 16 = true := by decide +kernel

private theorem p085CheckedAt160 : audit (ShapeBank.check p085) 160 16 = true := by decide +kernel

private theorem p085CheckedAt176 : audit (ShapeBank.check p085) 176 16 = true := by decide +kernel

private theorem p085CheckedAt192 : audit (ShapeBank.check p085) 192 16 = true := by decide +kernel

private theorem p085CheckedAt208 : audit (ShapeBank.check p085) 208 16 = true := by decide +kernel

private theorem p085CheckedAt224 : audit (ShapeBank.check p085) 224 16 = true := by decide +kernel

private theorem p085CheckedAt240 : audit (ShapeBank.check p085) 240 16 = true := by decide +kernel

private theorem p085CheckedAt0Size32 : audit (ShapeBank.check p085) 0 32 = true :=
  @audit_join _ 0 16 16 p085CheckedAt0 p085CheckedAt16

private theorem p085CheckedAt32Size32 : audit (ShapeBank.check p085) 32 32 = true :=
  @audit_join _ 32 16 16 p085CheckedAt32 p085CheckedAt48

private theorem p085CheckedAt64Size32 : audit (ShapeBank.check p085) 64 32 = true :=
  @audit_join _ 64 16 16 p085CheckedAt64 p085CheckedAt80

private theorem p085CheckedAt96Size32 : audit (ShapeBank.check p085) 96 32 = true :=
  @audit_join _ 96 16 16 p085CheckedAt96 p085CheckedAt112

private theorem p085CheckedAt128Size32 : audit (ShapeBank.check p085) 128 32 = true :=
  @audit_join _ 128 16 16 p085CheckedAt128 p085CheckedAt144

private theorem p085CheckedAt160Size32 : audit (ShapeBank.check p085) 160 32 = true :=
  @audit_join _ 160 16 16 p085CheckedAt160 p085CheckedAt176

private theorem p085CheckedAt192Size32 : audit (ShapeBank.check p085) 192 32 = true :=
  @audit_join _ 192 16 16 p085CheckedAt192 p085CheckedAt208

private theorem p085CheckedAt224Size32 : audit (ShapeBank.check p085) 224 32 = true :=
  @audit_join _ 224 16 16 p085CheckedAt224 p085CheckedAt240

private theorem p085CheckedAt0Size64 : audit (ShapeBank.check p085) 0 64 = true :=
  @audit_join _ 0 32 32 p085CheckedAt0Size32 p085CheckedAt32Size32

private theorem p085CheckedAt64Size64 : audit (ShapeBank.check p085) 64 64 = true :=
  @audit_join _ 64 32 32 p085CheckedAt64Size32 p085CheckedAt96Size32

private theorem p085CheckedAt128Size64 : audit (ShapeBank.check p085) 128 64 = true :=
  @audit_join _ 128 32 32 p085CheckedAt128Size32 p085CheckedAt160Size32

private theorem p085CheckedAt192Size64 : audit (ShapeBank.check p085) 192 64 = true :=
  @audit_join _ 192 32 32 p085CheckedAt192Size32 p085CheckedAt224Size32

private theorem p085CheckedAt0Size128 : audit (ShapeBank.check p085) 0 128 = true :=
  @audit_join _ 0 64 64 p085CheckedAt0Size64 p085CheckedAt64Size64

private theorem p085CheckedAt128Size128 : audit (ShapeBank.check p085) 128 128 = true :=
  @audit_join _ 128 64 64 p085CheckedAt128Size64 p085CheckedAt192Size64

private theorem p085CheckedAt0Size256 : audit (ShapeBank.check p085) 0 256 = true :=
  @audit_join _ 0 128 128 p085CheckedAt0Size128 p085CheckedAt128Size128

theorem p085Checked : ShapeBank.Valid p085 256 :=
  fun i hi => audit_at p085CheckedAt0Size256 (Nat.zero_le i) hi

end Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskReplay.ShapeTables

end

section

namespace Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskReplay.ShapeTables

set_option maxRecDepth 65536
set_option maxHeartbeats 0

private theorem p086CheckedAt0 : audit (ShapeBank.check p086) 0 16 = true := by decide +kernel

private theorem p086CheckedAt16 : audit (ShapeBank.check p086) 16 16 = true := by decide +kernel

private theorem p086CheckedAt32 : audit (ShapeBank.check p086) 32 16 = true := by decide +kernel

private theorem p086CheckedAt48 : audit (ShapeBank.check p086) 48 16 = true := by decide +kernel

private theorem p086CheckedAt64 : audit (ShapeBank.check p086) 64 16 = true := by decide +kernel

private theorem p086CheckedAt80 : audit (ShapeBank.check p086) 80 16 = true := by decide +kernel

private theorem p086CheckedAt96 : audit (ShapeBank.check p086) 96 16 = true := by decide +kernel

private theorem p086CheckedAt112 : audit (ShapeBank.check p086) 112 16 = true := by decide +kernel

private theorem p086CheckedAt128 : audit (ShapeBank.check p086) 128 16 = true := by decide +kernel

private theorem p086CheckedAt144 : audit (ShapeBank.check p086) 144 16 = true := by decide +kernel

private theorem p086CheckedAt160 : audit (ShapeBank.check p086) 160 16 = true := by decide +kernel

private theorem p086CheckedAt176 : audit (ShapeBank.check p086) 176 16 = true := by decide +kernel

private theorem p086CheckedAt192 : audit (ShapeBank.check p086) 192 16 = true := by decide +kernel

private theorem p086CheckedAt208 : audit (ShapeBank.check p086) 208 16 = true := by decide +kernel

private theorem p086CheckedAt224 : audit (ShapeBank.check p086) 224 16 = true := by decide +kernel

private theorem p086CheckedAt240 : audit (ShapeBank.check p086) 240 16 = true := by decide +kernel

private theorem p086CheckedAt0Size32 : audit (ShapeBank.check p086) 0 32 = true :=
  @audit_join _ 0 16 16 p086CheckedAt0 p086CheckedAt16

private theorem p086CheckedAt32Size32 : audit (ShapeBank.check p086) 32 32 = true :=
  @audit_join _ 32 16 16 p086CheckedAt32 p086CheckedAt48

private theorem p086CheckedAt64Size32 : audit (ShapeBank.check p086) 64 32 = true :=
  @audit_join _ 64 16 16 p086CheckedAt64 p086CheckedAt80

private theorem p086CheckedAt96Size32 : audit (ShapeBank.check p086) 96 32 = true :=
  @audit_join _ 96 16 16 p086CheckedAt96 p086CheckedAt112

private theorem p086CheckedAt128Size32 : audit (ShapeBank.check p086) 128 32 = true :=
  @audit_join _ 128 16 16 p086CheckedAt128 p086CheckedAt144

private theorem p086CheckedAt160Size32 : audit (ShapeBank.check p086) 160 32 = true :=
  @audit_join _ 160 16 16 p086CheckedAt160 p086CheckedAt176

private theorem p086CheckedAt192Size32 : audit (ShapeBank.check p086) 192 32 = true :=
  @audit_join _ 192 16 16 p086CheckedAt192 p086CheckedAt208

private theorem p086CheckedAt224Size32 : audit (ShapeBank.check p086) 224 32 = true :=
  @audit_join _ 224 16 16 p086CheckedAt224 p086CheckedAt240

private theorem p086CheckedAt0Size64 : audit (ShapeBank.check p086) 0 64 = true :=
  @audit_join _ 0 32 32 p086CheckedAt0Size32 p086CheckedAt32Size32

private theorem p086CheckedAt64Size64 : audit (ShapeBank.check p086) 64 64 = true :=
  @audit_join _ 64 32 32 p086CheckedAt64Size32 p086CheckedAt96Size32

private theorem p086CheckedAt128Size64 : audit (ShapeBank.check p086) 128 64 = true :=
  @audit_join _ 128 32 32 p086CheckedAt128Size32 p086CheckedAt160Size32

private theorem p086CheckedAt192Size64 : audit (ShapeBank.check p086) 192 64 = true :=
  @audit_join _ 192 32 32 p086CheckedAt192Size32 p086CheckedAt224Size32

private theorem p086CheckedAt0Size128 : audit (ShapeBank.check p086) 0 128 = true :=
  @audit_join _ 0 64 64 p086CheckedAt0Size64 p086CheckedAt64Size64

private theorem p086CheckedAt128Size128 : audit (ShapeBank.check p086) 128 128 = true :=
  @audit_join _ 128 64 64 p086CheckedAt128Size64 p086CheckedAt192Size64

private theorem p086CheckedAt0Size256 : audit (ShapeBank.check p086) 0 256 = true :=
  @audit_join _ 0 128 128 p086CheckedAt0Size128 p086CheckedAt128Size128

theorem p086Checked : ShapeBank.Valid p086 256 :=
  fun i hi => audit_at p086CheckedAt0Size256 (Nat.zero_le i) hi

end Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskReplay.ShapeTables

end

section

namespace Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskReplay.ShapeTables

set_option maxRecDepth 65536
set_option maxHeartbeats 0

private theorem p087CheckedAt0 : audit (ShapeBank.check p087) 0 16 = true := by decide +kernel

private theorem p087CheckedAt16 : audit (ShapeBank.check p087) 16 16 = true := by decide +kernel

private theorem p087CheckedAt32 : audit (ShapeBank.check p087) 32 16 = true := by decide +kernel

private theorem p087CheckedAt48 : audit (ShapeBank.check p087) 48 16 = true := by decide +kernel

private theorem p087CheckedAt64 : audit (ShapeBank.check p087) 64 16 = true := by decide +kernel

private theorem p087CheckedAt80 : audit (ShapeBank.check p087) 80 16 = true := by decide +kernel

private theorem p087CheckedAt96 : audit (ShapeBank.check p087) 96 16 = true := by decide +kernel

private theorem p087CheckedAt112 : audit (ShapeBank.check p087) 112 16 = true := by decide +kernel

private theorem p087CheckedAt128 : audit (ShapeBank.check p087) 128 16 = true := by decide +kernel

private theorem p087CheckedAt144 : audit (ShapeBank.check p087) 144 16 = true := by decide +kernel

private theorem p087CheckedAt160 : audit (ShapeBank.check p087) 160 16 = true := by decide +kernel

private theorem p087CheckedAt176 : audit (ShapeBank.check p087) 176 16 = true := by decide +kernel

private theorem p087CheckedAt192 : audit (ShapeBank.check p087) 192 16 = true := by decide +kernel

private theorem p087CheckedAt208 : audit (ShapeBank.check p087) 208 16 = true := by decide +kernel

private theorem p087CheckedAt224 : audit (ShapeBank.check p087) 224 16 = true := by decide +kernel

private theorem p087CheckedAt240 : audit (ShapeBank.check p087) 240 16 = true := by decide +kernel

private theorem p087CheckedAt0Size32 : audit (ShapeBank.check p087) 0 32 = true :=
  @audit_join _ 0 16 16 p087CheckedAt0 p087CheckedAt16

private theorem p087CheckedAt32Size32 : audit (ShapeBank.check p087) 32 32 = true :=
  @audit_join _ 32 16 16 p087CheckedAt32 p087CheckedAt48

private theorem p087CheckedAt64Size32 : audit (ShapeBank.check p087) 64 32 = true :=
  @audit_join _ 64 16 16 p087CheckedAt64 p087CheckedAt80

private theorem p087CheckedAt96Size32 : audit (ShapeBank.check p087) 96 32 = true :=
  @audit_join _ 96 16 16 p087CheckedAt96 p087CheckedAt112

private theorem p087CheckedAt128Size32 : audit (ShapeBank.check p087) 128 32 = true :=
  @audit_join _ 128 16 16 p087CheckedAt128 p087CheckedAt144

private theorem p087CheckedAt160Size32 : audit (ShapeBank.check p087) 160 32 = true :=
  @audit_join _ 160 16 16 p087CheckedAt160 p087CheckedAt176

private theorem p087CheckedAt192Size32 : audit (ShapeBank.check p087) 192 32 = true :=
  @audit_join _ 192 16 16 p087CheckedAt192 p087CheckedAt208

private theorem p087CheckedAt224Size32 : audit (ShapeBank.check p087) 224 32 = true :=
  @audit_join _ 224 16 16 p087CheckedAt224 p087CheckedAt240

private theorem p087CheckedAt0Size64 : audit (ShapeBank.check p087) 0 64 = true :=
  @audit_join _ 0 32 32 p087CheckedAt0Size32 p087CheckedAt32Size32

private theorem p087CheckedAt64Size64 : audit (ShapeBank.check p087) 64 64 = true :=
  @audit_join _ 64 32 32 p087CheckedAt64Size32 p087CheckedAt96Size32

private theorem p087CheckedAt128Size64 : audit (ShapeBank.check p087) 128 64 = true :=
  @audit_join _ 128 32 32 p087CheckedAt128Size32 p087CheckedAt160Size32

private theorem p087CheckedAt192Size64 : audit (ShapeBank.check p087) 192 64 = true :=
  @audit_join _ 192 32 32 p087CheckedAt192Size32 p087CheckedAt224Size32

private theorem p087CheckedAt0Size128 : audit (ShapeBank.check p087) 0 128 = true :=
  @audit_join _ 0 64 64 p087CheckedAt0Size64 p087CheckedAt64Size64

private theorem p087CheckedAt128Size128 : audit (ShapeBank.check p087) 128 128 = true :=
  @audit_join _ 128 64 64 p087CheckedAt128Size64 p087CheckedAt192Size64

private theorem p087CheckedAt0Size256 : audit (ShapeBank.check p087) 0 256 = true :=
  @audit_join _ 0 128 128 p087CheckedAt0Size128 p087CheckedAt128Size128

theorem p087Checked : ShapeBank.Valid p087 256 :=
  fun i hi => audit_at p087CheckedAt0Size256 (Nat.zero_le i) hi

end Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskReplay.ShapeTables

end
