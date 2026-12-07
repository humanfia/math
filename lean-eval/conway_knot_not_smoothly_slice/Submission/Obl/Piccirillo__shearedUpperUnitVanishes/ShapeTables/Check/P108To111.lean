-- Adapted from LOT o145, 15bdda61 at 15bdda615153, Submission/Obl/Piccirillo__shearedGridReducedLeeRank/ShapeTables/Check/P108To111.lean.
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskShapeBank
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.ShapeTables.Data.P108To111

section

namespace Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskReplay.ShapeTables

set_option maxRecDepth 65536
set_option maxHeartbeats 0

private theorem p108CheckedAt0 : audit (ShapeBank.check p108) 0 16 = true := by decide +kernel

private theorem p108CheckedAt16 : audit (ShapeBank.check p108) 16 16 = true := by decide +kernel

private theorem p108CheckedAt32 : audit (ShapeBank.check p108) 32 16 = true := by decide +kernel

private theorem p108CheckedAt48 : audit (ShapeBank.check p108) 48 16 = true := by decide +kernel

private theorem p108CheckedAt64 : audit (ShapeBank.check p108) 64 16 = true := by decide +kernel

private theorem p108CheckedAt80 : audit (ShapeBank.check p108) 80 16 = true := by decide +kernel

private theorem p108CheckedAt96 : audit (ShapeBank.check p108) 96 16 = true := by decide +kernel

private theorem p108CheckedAt112 : audit (ShapeBank.check p108) 112 16 = true := by decide +kernel

private theorem p108CheckedAt128 : audit (ShapeBank.check p108) 128 16 = true := by decide +kernel

private theorem p108CheckedAt144 : audit (ShapeBank.check p108) 144 16 = true := by decide +kernel

private theorem p108CheckedAt160 : audit (ShapeBank.check p108) 160 16 = true := by decide +kernel

private theorem p108CheckedAt176 : audit (ShapeBank.check p108) 176 16 = true := by decide +kernel

private theorem p108CheckedAt192 : audit (ShapeBank.check p108) 192 16 = true := by decide +kernel

private theorem p108CheckedAt208 : audit (ShapeBank.check p108) 208 16 = true := by decide +kernel

private theorem p108CheckedAt224 : audit (ShapeBank.check p108) 224 16 = true := by decide +kernel

private theorem p108CheckedAt240 : audit (ShapeBank.check p108) 240 16 = true := by decide +kernel

private theorem p108CheckedAt0Size32 : audit (ShapeBank.check p108) 0 32 = true :=
  @audit_join _ 0 16 16 p108CheckedAt0 p108CheckedAt16

private theorem p108CheckedAt32Size32 : audit (ShapeBank.check p108) 32 32 = true :=
  @audit_join _ 32 16 16 p108CheckedAt32 p108CheckedAt48

private theorem p108CheckedAt64Size32 : audit (ShapeBank.check p108) 64 32 = true :=
  @audit_join _ 64 16 16 p108CheckedAt64 p108CheckedAt80

private theorem p108CheckedAt96Size32 : audit (ShapeBank.check p108) 96 32 = true :=
  @audit_join _ 96 16 16 p108CheckedAt96 p108CheckedAt112

private theorem p108CheckedAt128Size32 : audit (ShapeBank.check p108) 128 32 = true :=
  @audit_join _ 128 16 16 p108CheckedAt128 p108CheckedAt144

private theorem p108CheckedAt160Size32 : audit (ShapeBank.check p108) 160 32 = true :=
  @audit_join _ 160 16 16 p108CheckedAt160 p108CheckedAt176

private theorem p108CheckedAt192Size32 : audit (ShapeBank.check p108) 192 32 = true :=
  @audit_join _ 192 16 16 p108CheckedAt192 p108CheckedAt208

private theorem p108CheckedAt224Size32 : audit (ShapeBank.check p108) 224 32 = true :=
  @audit_join _ 224 16 16 p108CheckedAt224 p108CheckedAt240

private theorem p108CheckedAt0Size64 : audit (ShapeBank.check p108) 0 64 = true :=
  @audit_join _ 0 32 32 p108CheckedAt0Size32 p108CheckedAt32Size32

private theorem p108CheckedAt64Size64 : audit (ShapeBank.check p108) 64 64 = true :=
  @audit_join _ 64 32 32 p108CheckedAt64Size32 p108CheckedAt96Size32

private theorem p108CheckedAt128Size64 : audit (ShapeBank.check p108) 128 64 = true :=
  @audit_join _ 128 32 32 p108CheckedAt128Size32 p108CheckedAt160Size32

private theorem p108CheckedAt192Size64 : audit (ShapeBank.check p108) 192 64 = true :=
  @audit_join _ 192 32 32 p108CheckedAt192Size32 p108CheckedAt224Size32

private theorem p108CheckedAt0Size128 : audit (ShapeBank.check p108) 0 128 = true :=
  @audit_join _ 0 64 64 p108CheckedAt0Size64 p108CheckedAt64Size64

private theorem p108CheckedAt128Size128 : audit (ShapeBank.check p108) 128 128 = true :=
  @audit_join _ 128 64 64 p108CheckedAt128Size64 p108CheckedAt192Size64

private theorem p108CheckedAt0Size256 : audit (ShapeBank.check p108) 0 256 = true :=
  @audit_join _ 0 128 128 p108CheckedAt0Size128 p108CheckedAt128Size128

theorem p108Checked : ShapeBank.Valid p108 256 :=
  fun i hi => audit_at p108CheckedAt0Size256 (Nat.zero_le i) hi

end Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskReplay.ShapeTables

end

section

namespace Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskReplay.ShapeTables

set_option maxRecDepth 65536
set_option maxHeartbeats 0

private theorem p109CheckedAt0 : audit (ShapeBank.check p109) 0 16 = true := by decide +kernel

private theorem p109CheckedAt16 : audit (ShapeBank.check p109) 16 16 = true := by decide +kernel

private theorem p109CheckedAt32 : audit (ShapeBank.check p109) 32 16 = true := by decide +kernel

private theorem p109CheckedAt48 : audit (ShapeBank.check p109) 48 16 = true := by decide +kernel

private theorem p109CheckedAt64 : audit (ShapeBank.check p109) 64 16 = true := by decide +kernel

private theorem p109CheckedAt80 : audit (ShapeBank.check p109) 80 16 = true := by decide +kernel

private theorem p109CheckedAt96 : audit (ShapeBank.check p109) 96 16 = true := by decide +kernel

private theorem p109CheckedAt112 : audit (ShapeBank.check p109) 112 16 = true := by decide +kernel

private theorem p109CheckedAt128 : audit (ShapeBank.check p109) 128 16 = true := by decide +kernel

private theorem p109CheckedAt144 : audit (ShapeBank.check p109) 144 16 = true := by decide +kernel

private theorem p109CheckedAt160 : audit (ShapeBank.check p109) 160 16 = true := by decide +kernel

private theorem p109CheckedAt176 : audit (ShapeBank.check p109) 176 16 = true := by decide +kernel

private theorem p109CheckedAt192 : audit (ShapeBank.check p109) 192 16 = true := by decide +kernel

private theorem p109CheckedAt208 : audit (ShapeBank.check p109) 208 16 = true := by decide +kernel

private theorem p109CheckedAt224 : audit (ShapeBank.check p109) 224 16 = true := by decide +kernel

private theorem p109CheckedAt240 : audit (ShapeBank.check p109) 240 16 = true := by decide +kernel

private theorem p109CheckedAt0Size32 : audit (ShapeBank.check p109) 0 32 = true :=
  @audit_join _ 0 16 16 p109CheckedAt0 p109CheckedAt16

private theorem p109CheckedAt32Size32 : audit (ShapeBank.check p109) 32 32 = true :=
  @audit_join _ 32 16 16 p109CheckedAt32 p109CheckedAt48

private theorem p109CheckedAt64Size32 : audit (ShapeBank.check p109) 64 32 = true :=
  @audit_join _ 64 16 16 p109CheckedAt64 p109CheckedAt80

private theorem p109CheckedAt96Size32 : audit (ShapeBank.check p109) 96 32 = true :=
  @audit_join _ 96 16 16 p109CheckedAt96 p109CheckedAt112

private theorem p109CheckedAt128Size32 : audit (ShapeBank.check p109) 128 32 = true :=
  @audit_join _ 128 16 16 p109CheckedAt128 p109CheckedAt144

private theorem p109CheckedAt160Size32 : audit (ShapeBank.check p109) 160 32 = true :=
  @audit_join _ 160 16 16 p109CheckedAt160 p109CheckedAt176

private theorem p109CheckedAt192Size32 : audit (ShapeBank.check p109) 192 32 = true :=
  @audit_join _ 192 16 16 p109CheckedAt192 p109CheckedAt208

private theorem p109CheckedAt224Size32 : audit (ShapeBank.check p109) 224 32 = true :=
  @audit_join _ 224 16 16 p109CheckedAt224 p109CheckedAt240

private theorem p109CheckedAt0Size64 : audit (ShapeBank.check p109) 0 64 = true :=
  @audit_join _ 0 32 32 p109CheckedAt0Size32 p109CheckedAt32Size32

private theorem p109CheckedAt64Size64 : audit (ShapeBank.check p109) 64 64 = true :=
  @audit_join _ 64 32 32 p109CheckedAt64Size32 p109CheckedAt96Size32

private theorem p109CheckedAt128Size64 : audit (ShapeBank.check p109) 128 64 = true :=
  @audit_join _ 128 32 32 p109CheckedAt128Size32 p109CheckedAt160Size32

private theorem p109CheckedAt192Size64 : audit (ShapeBank.check p109) 192 64 = true :=
  @audit_join _ 192 32 32 p109CheckedAt192Size32 p109CheckedAt224Size32

private theorem p109CheckedAt0Size128 : audit (ShapeBank.check p109) 0 128 = true :=
  @audit_join _ 0 64 64 p109CheckedAt0Size64 p109CheckedAt64Size64

private theorem p109CheckedAt128Size128 : audit (ShapeBank.check p109) 128 128 = true :=
  @audit_join _ 128 64 64 p109CheckedAt128Size64 p109CheckedAt192Size64

private theorem p109CheckedAt0Size256 : audit (ShapeBank.check p109) 0 256 = true :=
  @audit_join _ 0 128 128 p109CheckedAt0Size128 p109CheckedAt128Size128

theorem p109Checked : ShapeBank.Valid p109 256 :=
  fun i hi => audit_at p109CheckedAt0Size256 (Nat.zero_le i) hi

end Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskReplay.ShapeTables

end

section

namespace Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskReplay.ShapeTables

set_option maxRecDepth 65536
set_option maxHeartbeats 0

private theorem p110CheckedAt0 : audit (ShapeBank.check p110) 0 16 = true := by decide +kernel

private theorem p110CheckedAt16 : audit (ShapeBank.check p110) 16 16 = true := by decide +kernel

private theorem p110CheckedAt32 : audit (ShapeBank.check p110) 32 16 = true := by decide +kernel

private theorem p110CheckedAt48 : audit (ShapeBank.check p110) 48 16 = true := by decide +kernel

private theorem p110CheckedAt64 : audit (ShapeBank.check p110) 64 16 = true := by decide +kernel

private theorem p110CheckedAt80 : audit (ShapeBank.check p110) 80 16 = true := by decide +kernel

private theorem p110CheckedAt96 : audit (ShapeBank.check p110) 96 16 = true := by decide +kernel

private theorem p110CheckedAt112 : audit (ShapeBank.check p110) 112 16 = true := by decide +kernel

private theorem p110CheckedAt128 : audit (ShapeBank.check p110) 128 16 = true := by decide +kernel

private theorem p110CheckedAt144 : audit (ShapeBank.check p110) 144 16 = true := by decide +kernel

private theorem p110CheckedAt160 : audit (ShapeBank.check p110) 160 16 = true := by decide +kernel

private theorem p110CheckedAt176 : audit (ShapeBank.check p110) 176 16 = true := by decide +kernel

private theorem p110CheckedAt192 : audit (ShapeBank.check p110) 192 16 = true := by decide +kernel

private theorem p110CheckedAt208 : audit (ShapeBank.check p110) 208 16 = true := by decide +kernel

private theorem p110CheckedAt224 : audit (ShapeBank.check p110) 224 16 = true := by decide +kernel

private theorem p110CheckedAt240 : audit (ShapeBank.check p110) 240 16 = true := by decide +kernel

private theorem p110CheckedAt0Size32 : audit (ShapeBank.check p110) 0 32 = true :=
  @audit_join _ 0 16 16 p110CheckedAt0 p110CheckedAt16

private theorem p110CheckedAt32Size32 : audit (ShapeBank.check p110) 32 32 = true :=
  @audit_join _ 32 16 16 p110CheckedAt32 p110CheckedAt48

private theorem p110CheckedAt64Size32 : audit (ShapeBank.check p110) 64 32 = true :=
  @audit_join _ 64 16 16 p110CheckedAt64 p110CheckedAt80

private theorem p110CheckedAt96Size32 : audit (ShapeBank.check p110) 96 32 = true :=
  @audit_join _ 96 16 16 p110CheckedAt96 p110CheckedAt112

private theorem p110CheckedAt128Size32 : audit (ShapeBank.check p110) 128 32 = true :=
  @audit_join _ 128 16 16 p110CheckedAt128 p110CheckedAt144

private theorem p110CheckedAt160Size32 : audit (ShapeBank.check p110) 160 32 = true :=
  @audit_join _ 160 16 16 p110CheckedAt160 p110CheckedAt176

private theorem p110CheckedAt192Size32 : audit (ShapeBank.check p110) 192 32 = true :=
  @audit_join _ 192 16 16 p110CheckedAt192 p110CheckedAt208

private theorem p110CheckedAt224Size32 : audit (ShapeBank.check p110) 224 32 = true :=
  @audit_join _ 224 16 16 p110CheckedAt224 p110CheckedAt240

private theorem p110CheckedAt0Size64 : audit (ShapeBank.check p110) 0 64 = true :=
  @audit_join _ 0 32 32 p110CheckedAt0Size32 p110CheckedAt32Size32

private theorem p110CheckedAt64Size64 : audit (ShapeBank.check p110) 64 64 = true :=
  @audit_join _ 64 32 32 p110CheckedAt64Size32 p110CheckedAt96Size32

private theorem p110CheckedAt128Size64 : audit (ShapeBank.check p110) 128 64 = true :=
  @audit_join _ 128 32 32 p110CheckedAt128Size32 p110CheckedAt160Size32

private theorem p110CheckedAt192Size64 : audit (ShapeBank.check p110) 192 64 = true :=
  @audit_join _ 192 32 32 p110CheckedAt192Size32 p110CheckedAt224Size32

private theorem p110CheckedAt0Size128 : audit (ShapeBank.check p110) 0 128 = true :=
  @audit_join _ 0 64 64 p110CheckedAt0Size64 p110CheckedAt64Size64

private theorem p110CheckedAt128Size128 : audit (ShapeBank.check p110) 128 128 = true :=
  @audit_join _ 128 64 64 p110CheckedAt128Size64 p110CheckedAt192Size64

private theorem p110CheckedAt0Size256 : audit (ShapeBank.check p110) 0 256 = true :=
  @audit_join _ 0 128 128 p110CheckedAt0Size128 p110CheckedAt128Size128

theorem p110Checked : ShapeBank.Valid p110 256 :=
  fun i hi => audit_at p110CheckedAt0Size256 (Nat.zero_le i) hi

end Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskReplay.ShapeTables

end

section

namespace Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskReplay.ShapeTables

set_option maxRecDepth 65536
set_option maxHeartbeats 0

private theorem p111CheckedAt0 : audit (ShapeBank.check p111) 0 16 = true := by decide +kernel

private theorem p111CheckedAt16 : audit (ShapeBank.check p111) 16 16 = true := by decide +kernel

private theorem p111CheckedAt32 : audit (ShapeBank.check p111) 32 16 = true := by decide +kernel

private theorem p111CheckedAt48 : audit (ShapeBank.check p111) 48 16 = true := by decide +kernel

private theorem p111CheckedAt64 : audit (ShapeBank.check p111) 64 16 = true := by decide +kernel

private theorem p111CheckedAt80 : audit (ShapeBank.check p111) 80 16 = true := by decide +kernel

private theorem p111CheckedAt96 : audit (ShapeBank.check p111) 96 16 = true := by decide +kernel

private theorem p111CheckedAt112 : audit (ShapeBank.check p111) 112 16 = true := by decide +kernel

private theorem p111CheckedAt128 : audit (ShapeBank.check p111) 128 16 = true := by decide +kernel

private theorem p111CheckedAt144 : audit (ShapeBank.check p111) 144 16 = true := by decide +kernel

private theorem p111CheckedAt160 : audit (ShapeBank.check p111) 160 16 = true := by decide +kernel

private theorem p111CheckedAt176 : audit (ShapeBank.check p111) 176 16 = true := by decide +kernel

private theorem p111CheckedAt192 : audit (ShapeBank.check p111) 192 16 = true := by decide +kernel

private theorem p111CheckedAt208 : audit (ShapeBank.check p111) 208 16 = true := by decide +kernel

private theorem p111CheckedAt224 : audit (ShapeBank.check p111) 224 16 = true := by decide +kernel

private theorem p111CheckedAt240 : audit (ShapeBank.check p111) 240 16 = true := by decide +kernel

private theorem p111CheckedAt0Size32 : audit (ShapeBank.check p111) 0 32 = true :=
  @audit_join _ 0 16 16 p111CheckedAt0 p111CheckedAt16

private theorem p111CheckedAt32Size32 : audit (ShapeBank.check p111) 32 32 = true :=
  @audit_join _ 32 16 16 p111CheckedAt32 p111CheckedAt48

private theorem p111CheckedAt64Size32 : audit (ShapeBank.check p111) 64 32 = true :=
  @audit_join _ 64 16 16 p111CheckedAt64 p111CheckedAt80

private theorem p111CheckedAt96Size32 : audit (ShapeBank.check p111) 96 32 = true :=
  @audit_join _ 96 16 16 p111CheckedAt96 p111CheckedAt112

private theorem p111CheckedAt128Size32 : audit (ShapeBank.check p111) 128 32 = true :=
  @audit_join _ 128 16 16 p111CheckedAt128 p111CheckedAt144

private theorem p111CheckedAt160Size32 : audit (ShapeBank.check p111) 160 32 = true :=
  @audit_join _ 160 16 16 p111CheckedAt160 p111CheckedAt176

private theorem p111CheckedAt192Size32 : audit (ShapeBank.check p111) 192 32 = true :=
  @audit_join _ 192 16 16 p111CheckedAt192 p111CheckedAt208

private theorem p111CheckedAt224Size32 : audit (ShapeBank.check p111) 224 32 = true :=
  @audit_join _ 224 16 16 p111CheckedAt224 p111CheckedAt240

private theorem p111CheckedAt0Size64 : audit (ShapeBank.check p111) 0 64 = true :=
  @audit_join _ 0 32 32 p111CheckedAt0Size32 p111CheckedAt32Size32

private theorem p111CheckedAt64Size64 : audit (ShapeBank.check p111) 64 64 = true :=
  @audit_join _ 64 32 32 p111CheckedAt64Size32 p111CheckedAt96Size32

private theorem p111CheckedAt128Size64 : audit (ShapeBank.check p111) 128 64 = true :=
  @audit_join _ 128 32 32 p111CheckedAt128Size32 p111CheckedAt160Size32

private theorem p111CheckedAt192Size64 : audit (ShapeBank.check p111) 192 64 = true :=
  @audit_join _ 192 32 32 p111CheckedAt192Size32 p111CheckedAt224Size32

private theorem p111CheckedAt0Size128 : audit (ShapeBank.check p111) 0 128 = true :=
  @audit_join _ 0 64 64 p111CheckedAt0Size64 p111CheckedAt64Size64

private theorem p111CheckedAt128Size128 : audit (ShapeBank.check p111) 128 128 = true :=
  @audit_join _ 128 64 64 p111CheckedAt128Size64 p111CheckedAt192Size64

private theorem p111CheckedAt0Size256 : audit (ShapeBank.check p111) 0 256 = true :=
  @audit_join _ 0 128 128 p111CheckedAt0Size128 p111CheckedAt128Size128

theorem p111Checked : ShapeBank.Valid p111 256 :=
  fun i hi => audit_at p111CheckedAt0Size256 (Nat.zero_le i) hi

end Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskReplay.ShapeTables

end
