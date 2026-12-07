-- Adapted from LOT o145, 15bdda61 at 15bdda615153, Submission/Obl/Piccirillo__shearedGridReducedLeeRank/ShapeTables/Check/P068To071.lean.
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskShapeBank
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.ShapeTables.Data.P068To071

section

namespace Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskReplay.ShapeTables

set_option maxRecDepth 65536
set_option maxHeartbeats 0

private theorem p068CheckedAt0 : audit (ShapeBank.check p068) 0 16 = true := by decide +kernel

private theorem p068CheckedAt16 : audit (ShapeBank.check p068) 16 16 = true := by decide +kernel

private theorem p068CheckedAt32 : audit (ShapeBank.check p068) 32 16 = true := by decide +kernel

private theorem p068CheckedAt48 : audit (ShapeBank.check p068) 48 16 = true := by decide +kernel

private theorem p068CheckedAt64 : audit (ShapeBank.check p068) 64 16 = true := by decide +kernel

private theorem p068CheckedAt80 : audit (ShapeBank.check p068) 80 16 = true := by decide +kernel

private theorem p068CheckedAt96 : audit (ShapeBank.check p068) 96 16 = true := by decide +kernel

private theorem p068CheckedAt112 : audit (ShapeBank.check p068) 112 16 = true := by decide +kernel

private theorem p068CheckedAt128 : audit (ShapeBank.check p068) 128 16 = true := by decide +kernel

private theorem p068CheckedAt144 : audit (ShapeBank.check p068) 144 16 = true := by decide +kernel

private theorem p068CheckedAt160 : audit (ShapeBank.check p068) 160 16 = true := by decide +kernel

private theorem p068CheckedAt176 : audit (ShapeBank.check p068) 176 16 = true := by decide +kernel

private theorem p068CheckedAt192 : audit (ShapeBank.check p068) 192 16 = true := by decide +kernel

private theorem p068CheckedAt208 : audit (ShapeBank.check p068) 208 16 = true := by decide +kernel

private theorem p068CheckedAt224 : audit (ShapeBank.check p068) 224 16 = true := by decide +kernel

private theorem p068CheckedAt240 : audit (ShapeBank.check p068) 240 16 = true := by decide +kernel

private theorem p068CheckedAt0Size32 : audit (ShapeBank.check p068) 0 32 = true :=
  @audit_join _ 0 16 16 p068CheckedAt0 p068CheckedAt16

private theorem p068CheckedAt32Size32 : audit (ShapeBank.check p068) 32 32 = true :=
  @audit_join _ 32 16 16 p068CheckedAt32 p068CheckedAt48

private theorem p068CheckedAt64Size32 : audit (ShapeBank.check p068) 64 32 = true :=
  @audit_join _ 64 16 16 p068CheckedAt64 p068CheckedAt80

private theorem p068CheckedAt96Size32 : audit (ShapeBank.check p068) 96 32 = true :=
  @audit_join _ 96 16 16 p068CheckedAt96 p068CheckedAt112

private theorem p068CheckedAt128Size32 : audit (ShapeBank.check p068) 128 32 = true :=
  @audit_join _ 128 16 16 p068CheckedAt128 p068CheckedAt144

private theorem p068CheckedAt160Size32 : audit (ShapeBank.check p068) 160 32 = true :=
  @audit_join _ 160 16 16 p068CheckedAt160 p068CheckedAt176

private theorem p068CheckedAt192Size32 : audit (ShapeBank.check p068) 192 32 = true :=
  @audit_join _ 192 16 16 p068CheckedAt192 p068CheckedAt208

private theorem p068CheckedAt224Size32 : audit (ShapeBank.check p068) 224 32 = true :=
  @audit_join _ 224 16 16 p068CheckedAt224 p068CheckedAt240

private theorem p068CheckedAt0Size64 : audit (ShapeBank.check p068) 0 64 = true :=
  @audit_join _ 0 32 32 p068CheckedAt0Size32 p068CheckedAt32Size32

private theorem p068CheckedAt64Size64 : audit (ShapeBank.check p068) 64 64 = true :=
  @audit_join _ 64 32 32 p068CheckedAt64Size32 p068CheckedAt96Size32

private theorem p068CheckedAt128Size64 : audit (ShapeBank.check p068) 128 64 = true :=
  @audit_join _ 128 32 32 p068CheckedAt128Size32 p068CheckedAt160Size32

private theorem p068CheckedAt192Size64 : audit (ShapeBank.check p068) 192 64 = true :=
  @audit_join _ 192 32 32 p068CheckedAt192Size32 p068CheckedAt224Size32

private theorem p068CheckedAt0Size128 : audit (ShapeBank.check p068) 0 128 = true :=
  @audit_join _ 0 64 64 p068CheckedAt0Size64 p068CheckedAt64Size64

private theorem p068CheckedAt128Size128 : audit (ShapeBank.check p068) 128 128 = true :=
  @audit_join _ 128 64 64 p068CheckedAt128Size64 p068CheckedAt192Size64

private theorem p068CheckedAt0Size256 : audit (ShapeBank.check p068) 0 256 = true :=
  @audit_join _ 0 128 128 p068CheckedAt0Size128 p068CheckedAt128Size128

theorem p068Checked : ShapeBank.Valid p068 256 :=
  fun i hi => audit_at p068CheckedAt0Size256 (Nat.zero_le i) hi

end Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskReplay.ShapeTables

end

section

namespace Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskReplay.ShapeTables

set_option maxRecDepth 65536
set_option maxHeartbeats 0

private theorem p069CheckedAt0 : audit (ShapeBank.check p069) 0 16 = true := by decide +kernel

private theorem p069CheckedAt16 : audit (ShapeBank.check p069) 16 16 = true := by decide +kernel

private theorem p069CheckedAt32 : audit (ShapeBank.check p069) 32 16 = true := by decide +kernel

private theorem p069CheckedAt48 : audit (ShapeBank.check p069) 48 16 = true := by decide +kernel

private theorem p069CheckedAt64 : audit (ShapeBank.check p069) 64 16 = true := by decide +kernel

private theorem p069CheckedAt80 : audit (ShapeBank.check p069) 80 16 = true := by decide +kernel

private theorem p069CheckedAt96 : audit (ShapeBank.check p069) 96 16 = true := by decide +kernel

private theorem p069CheckedAt112 : audit (ShapeBank.check p069) 112 16 = true := by decide +kernel

private theorem p069CheckedAt128 : audit (ShapeBank.check p069) 128 16 = true := by decide +kernel

private theorem p069CheckedAt144 : audit (ShapeBank.check p069) 144 16 = true := by decide +kernel

private theorem p069CheckedAt160 : audit (ShapeBank.check p069) 160 16 = true := by decide +kernel

private theorem p069CheckedAt176 : audit (ShapeBank.check p069) 176 16 = true := by decide +kernel

private theorem p069CheckedAt192 : audit (ShapeBank.check p069) 192 16 = true := by decide +kernel

private theorem p069CheckedAt208 : audit (ShapeBank.check p069) 208 16 = true := by decide +kernel

private theorem p069CheckedAt224 : audit (ShapeBank.check p069) 224 16 = true := by decide +kernel

private theorem p069CheckedAt240 : audit (ShapeBank.check p069) 240 16 = true := by decide +kernel

private theorem p069CheckedAt0Size32 : audit (ShapeBank.check p069) 0 32 = true :=
  @audit_join _ 0 16 16 p069CheckedAt0 p069CheckedAt16

private theorem p069CheckedAt32Size32 : audit (ShapeBank.check p069) 32 32 = true :=
  @audit_join _ 32 16 16 p069CheckedAt32 p069CheckedAt48

private theorem p069CheckedAt64Size32 : audit (ShapeBank.check p069) 64 32 = true :=
  @audit_join _ 64 16 16 p069CheckedAt64 p069CheckedAt80

private theorem p069CheckedAt96Size32 : audit (ShapeBank.check p069) 96 32 = true :=
  @audit_join _ 96 16 16 p069CheckedAt96 p069CheckedAt112

private theorem p069CheckedAt128Size32 : audit (ShapeBank.check p069) 128 32 = true :=
  @audit_join _ 128 16 16 p069CheckedAt128 p069CheckedAt144

private theorem p069CheckedAt160Size32 : audit (ShapeBank.check p069) 160 32 = true :=
  @audit_join _ 160 16 16 p069CheckedAt160 p069CheckedAt176

private theorem p069CheckedAt192Size32 : audit (ShapeBank.check p069) 192 32 = true :=
  @audit_join _ 192 16 16 p069CheckedAt192 p069CheckedAt208

private theorem p069CheckedAt224Size32 : audit (ShapeBank.check p069) 224 32 = true :=
  @audit_join _ 224 16 16 p069CheckedAt224 p069CheckedAt240

private theorem p069CheckedAt0Size64 : audit (ShapeBank.check p069) 0 64 = true :=
  @audit_join _ 0 32 32 p069CheckedAt0Size32 p069CheckedAt32Size32

private theorem p069CheckedAt64Size64 : audit (ShapeBank.check p069) 64 64 = true :=
  @audit_join _ 64 32 32 p069CheckedAt64Size32 p069CheckedAt96Size32

private theorem p069CheckedAt128Size64 : audit (ShapeBank.check p069) 128 64 = true :=
  @audit_join _ 128 32 32 p069CheckedAt128Size32 p069CheckedAt160Size32

private theorem p069CheckedAt192Size64 : audit (ShapeBank.check p069) 192 64 = true :=
  @audit_join _ 192 32 32 p069CheckedAt192Size32 p069CheckedAt224Size32

private theorem p069CheckedAt0Size128 : audit (ShapeBank.check p069) 0 128 = true :=
  @audit_join _ 0 64 64 p069CheckedAt0Size64 p069CheckedAt64Size64

private theorem p069CheckedAt128Size128 : audit (ShapeBank.check p069) 128 128 = true :=
  @audit_join _ 128 64 64 p069CheckedAt128Size64 p069CheckedAt192Size64

private theorem p069CheckedAt0Size256 : audit (ShapeBank.check p069) 0 256 = true :=
  @audit_join _ 0 128 128 p069CheckedAt0Size128 p069CheckedAt128Size128

theorem p069Checked : ShapeBank.Valid p069 256 :=
  fun i hi => audit_at p069CheckedAt0Size256 (Nat.zero_le i) hi

end Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskReplay.ShapeTables

end

section

namespace Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskReplay.ShapeTables

set_option maxRecDepth 65536
set_option maxHeartbeats 0

private theorem p070CheckedAt0 : audit (ShapeBank.check p070) 0 16 = true := by decide +kernel

private theorem p070CheckedAt16 : audit (ShapeBank.check p070) 16 16 = true := by decide +kernel

private theorem p070CheckedAt32 : audit (ShapeBank.check p070) 32 16 = true := by decide +kernel

private theorem p070CheckedAt48 : audit (ShapeBank.check p070) 48 16 = true := by decide +kernel

private theorem p070CheckedAt64 : audit (ShapeBank.check p070) 64 16 = true := by decide +kernel

private theorem p070CheckedAt80 : audit (ShapeBank.check p070) 80 16 = true := by decide +kernel

private theorem p070CheckedAt96 : audit (ShapeBank.check p070) 96 16 = true := by decide +kernel

private theorem p070CheckedAt112 : audit (ShapeBank.check p070) 112 16 = true := by decide +kernel

private theorem p070CheckedAt128 : audit (ShapeBank.check p070) 128 16 = true := by decide +kernel

private theorem p070CheckedAt144 : audit (ShapeBank.check p070) 144 16 = true := by decide +kernel

private theorem p070CheckedAt160 : audit (ShapeBank.check p070) 160 16 = true := by decide +kernel

private theorem p070CheckedAt176 : audit (ShapeBank.check p070) 176 16 = true := by decide +kernel

private theorem p070CheckedAt192 : audit (ShapeBank.check p070) 192 16 = true := by decide +kernel

private theorem p070CheckedAt208 : audit (ShapeBank.check p070) 208 16 = true := by decide +kernel

private theorem p070CheckedAt224 : audit (ShapeBank.check p070) 224 16 = true := by decide +kernel

private theorem p070CheckedAt240 : audit (ShapeBank.check p070) 240 16 = true := by decide +kernel

private theorem p070CheckedAt0Size32 : audit (ShapeBank.check p070) 0 32 = true :=
  @audit_join _ 0 16 16 p070CheckedAt0 p070CheckedAt16

private theorem p070CheckedAt32Size32 : audit (ShapeBank.check p070) 32 32 = true :=
  @audit_join _ 32 16 16 p070CheckedAt32 p070CheckedAt48

private theorem p070CheckedAt64Size32 : audit (ShapeBank.check p070) 64 32 = true :=
  @audit_join _ 64 16 16 p070CheckedAt64 p070CheckedAt80

private theorem p070CheckedAt96Size32 : audit (ShapeBank.check p070) 96 32 = true :=
  @audit_join _ 96 16 16 p070CheckedAt96 p070CheckedAt112

private theorem p070CheckedAt128Size32 : audit (ShapeBank.check p070) 128 32 = true :=
  @audit_join _ 128 16 16 p070CheckedAt128 p070CheckedAt144

private theorem p070CheckedAt160Size32 : audit (ShapeBank.check p070) 160 32 = true :=
  @audit_join _ 160 16 16 p070CheckedAt160 p070CheckedAt176

private theorem p070CheckedAt192Size32 : audit (ShapeBank.check p070) 192 32 = true :=
  @audit_join _ 192 16 16 p070CheckedAt192 p070CheckedAt208

private theorem p070CheckedAt224Size32 : audit (ShapeBank.check p070) 224 32 = true :=
  @audit_join _ 224 16 16 p070CheckedAt224 p070CheckedAt240

private theorem p070CheckedAt0Size64 : audit (ShapeBank.check p070) 0 64 = true :=
  @audit_join _ 0 32 32 p070CheckedAt0Size32 p070CheckedAt32Size32

private theorem p070CheckedAt64Size64 : audit (ShapeBank.check p070) 64 64 = true :=
  @audit_join _ 64 32 32 p070CheckedAt64Size32 p070CheckedAt96Size32

private theorem p070CheckedAt128Size64 : audit (ShapeBank.check p070) 128 64 = true :=
  @audit_join _ 128 32 32 p070CheckedAt128Size32 p070CheckedAt160Size32

private theorem p070CheckedAt192Size64 : audit (ShapeBank.check p070) 192 64 = true :=
  @audit_join _ 192 32 32 p070CheckedAt192Size32 p070CheckedAt224Size32

private theorem p070CheckedAt0Size128 : audit (ShapeBank.check p070) 0 128 = true :=
  @audit_join _ 0 64 64 p070CheckedAt0Size64 p070CheckedAt64Size64

private theorem p070CheckedAt128Size128 : audit (ShapeBank.check p070) 128 128 = true :=
  @audit_join _ 128 64 64 p070CheckedAt128Size64 p070CheckedAt192Size64

private theorem p070CheckedAt0Size256 : audit (ShapeBank.check p070) 0 256 = true :=
  @audit_join _ 0 128 128 p070CheckedAt0Size128 p070CheckedAt128Size128

theorem p070Checked : ShapeBank.Valid p070 256 :=
  fun i hi => audit_at p070CheckedAt0Size256 (Nat.zero_le i) hi

end Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskReplay.ShapeTables

end

section

namespace Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskReplay.ShapeTables

set_option maxRecDepth 65536
set_option maxHeartbeats 0

private theorem p071CheckedAt0 : audit (ShapeBank.check p071) 0 16 = true := by decide +kernel

private theorem p071CheckedAt16 : audit (ShapeBank.check p071) 16 16 = true := by decide +kernel

private theorem p071CheckedAt32 : audit (ShapeBank.check p071) 32 16 = true := by decide +kernel

private theorem p071CheckedAt48 : audit (ShapeBank.check p071) 48 16 = true := by decide +kernel

private theorem p071CheckedAt64 : audit (ShapeBank.check p071) 64 16 = true := by decide +kernel

private theorem p071CheckedAt80 : audit (ShapeBank.check p071) 80 16 = true := by decide +kernel

private theorem p071CheckedAt96 : audit (ShapeBank.check p071) 96 16 = true := by decide +kernel

private theorem p071CheckedAt112 : audit (ShapeBank.check p071) 112 16 = true := by decide +kernel

private theorem p071CheckedAt128 : audit (ShapeBank.check p071) 128 16 = true := by decide +kernel

private theorem p071CheckedAt144 : audit (ShapeBank.check p071) 144 16 = true := by decide +kernel

private theorem p071CheckedAt160 : audit (ShapeBank.check p071) 160 16 = true := by decide +kernel

private theorem p071CheckedAt176 : audit (ShapeBank.check p071) 176 16 = true := by decide +kernel

private theorem p071CheckedAt192 : audit (ShapeBank.check p071) 192 16 = true := by decide +kernel

private theorem p071CheckedAt208 : audit (ShapeBank.check p071) 208 16 = true := by decide +kernel

private theorem p071CheckedAt224 : audit (ShapeBank.check p071) 224 16 = true := by decide +kernel

private theorem p071CheckedAt240 : audit (ShapeBank.check p071) 240 16 = true := by decide +kernel

private theorem p071CheckedAt0Size32 : audit (ShapeBank.check p071) 0 32 = true :=
  @audit_join _ 0 16 16 p071CheckedAt0 p071CheckedAt16

private theorem p071CheckedAt32Size32 : audit (ShapeBank.check p071) 32 32 = true :=
  @audit_join _ 32 16 16 p071CheckedAt32 p071CheckedAt48

private theorem p071CheckedAt64Size32 : audit (ShapeBank.check p071) 64 32 = true :=
  @audit_join _ 64 16 16 p071CheckedAt64 p071CheckedAt80

private theorem p071CheckedAt96Size32 : audit (ShapeBank.check p071) 96 32 = true :=
  @audit_join _ 96 16 16 p071CheckedAt96 p071CheckedAt112

private theorem p071CheckedAt128Size32 : audit (ShapeBank.check p071) 128 32 = true :=
  @audit_join _ 128 16 16 p071CheckedAt128 p071CheckedAt144

private theorem p071CheckedAt160Size32 : audit (ShapeBank.check p071) 160 32 = true :=
  @audit_join _ 160 16 16 p071CheckedAt160 p071CheckedAt176

private theorem p071CheckedAt192Size32 : audit (ShapeBank.check p071) 192 32 = true :=
  @audit_join _ 192 16 16 p071CheckedAt192 p071CheckedAt208

private theorem p071CheckedAt224Size32 : audit (ShapeBank.check p071) 224 32 = true :=
  @audit_join _ 224 16 16 p071CheckedAt224 p071CheckedAt240

private theorem p071CheckedAt0Size64 : audit (ShapeBank.check p071) 0 64 = true :=
  @audit_join _ 0 32 32 p071CheckedAt0Size32 p071CheckedAt32Size32

private theorem p071CheckedAt64Size64 : audit (ShapeBank.check p071) 64 64 = true :=
  @audit_join _ 64 32 32 p071CheckedAt64Size32 p071CheckedAt96Size32

private theorem p071CheckedAt128Size64 : audit (ShapeBank.check p071) 128 64 = true :=
  @audit_join _ 128 32 32 p071CheckedAt128Size32 p071CheckedAt160Size32

private theorem p071CheckedAt192Size64 : audit (ShapeBank.check p071) 192 64 = true :=
  @audit_join _ 192 32 32 p071CheckedAt192Size32 p071CheckedAt224Size32

private theorem p071CheckedAt0Size128 : audit (ShapeBank.check p071) 0 128 = true :=
  @audit_join _ 0 64 64 p071CheckedAt0Size64 p071CheckedAt64Size64

private theorem p071CheckedAt128Size128 : audit (ShapeBank.check p071) 128 128 = true :=
  @audit_join _ 128 64 64 p071CheckedAt128Size64 p071CheckedAt192Size64

private theorem p071CheckedAt0Size256 : audit (ShapeBank.check p071) 0 256 = true :=
  @audit_join _ 0 128 128 p071CheckedAt0Size128 p071CheckedAt128Size128

theorem p071Checked : ShapeBank.Valid p071 256 :=
  fun i hi => audit_at p071CheckedAt0Size256 (Nat.zero_le i) hi

end Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskReplay.ShapeTables

end
