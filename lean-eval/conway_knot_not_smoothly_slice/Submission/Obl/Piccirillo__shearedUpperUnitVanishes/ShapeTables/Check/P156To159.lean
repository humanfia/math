-- Adapted from LOT o145, 15bdda61 at 15bdda615153, Submission/Obl/Piccirillo__shearedGridReducedLeeRank/ShapeTables/Check/P156To159.lean.
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskShapeBank
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.ShapeTables.Data.P156To159

section

namespace Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskReplay.ShapeTables

set_option maxRecDepth 65536
set_option maxHeartbeats 0

private theorem p156CheckedAt0 : audit (ShapeBank.check p156) 0 16 = true := by decide +kernel

private theorem p156CheckedAt16 : audit (ShapeBank.check p156) 16 16 = true := by decide +kernel

private theorem p156CheckedAt32 : audit (ShapeBank.check p156) 32 16 = true := by decide +kernel

private theorem p156CheckedAt48 : audit (ShapeBank.check p156) 48 16 = true := by decide +kernel

private theorem p156CheckedAt64 : audit (ShapeBank.check p156) 64 16 = true := by decide +kernel

private theorem p156CheckedAt80 : audit (ShapeBank.check p156) 80 16 = true := by decide +kernel

private theorem p156CheckedAt96 : audit (ShapeBank.check p156) 96 16 = true := by decide +kernel

private theorem p156CheckedAt112 : audit (ShapeBank.check p156) 112 16 = true := by decide +kernel

private theorem p156CheckedAt128 : audit (ShapeBank.check p156) 128 16 = true := by decide +kernel

private theorem p156CheckedAt144 : audit (ShapeBank.check p156) 144 16 = true := by decide +kernel

private theorem p156CheckedAt160 : audit (ShapeBank.check p156) 160 16 = true := by decide +kernel

private theorem p156CheckedAt176 : audit (ShapeBank.check p156) 176 16 = true := by decide +kernel

private theorem p156CheckedAt192 : audit (ShapeBank.check p156) 192 16 = true := by decide +kernel

private theorem p156CheckedAt208 : audit (ShapeBank.check p156) 208 16 = true := by decide +kernel

private theorem p156CheckedAt224 : audit (ShapeBank.check p156) 224 16 = true := by decide +kernel

private theorem p156CheckedAt240 : audit (ShapeBank.check p156) 240 16 = true := by decide +kernel

private theorem p156CheckedAt0Size32 : audit (ShapeBank.check p156) 0 32 = true :=
  @audit_join _ 0 16 16 p156CheckedAt0 p156CheckedAt16

private theorem p156CheckedAt32Size32 : audit (ShapeBank.check p156) 32 32 = true :=
  @audit_join _ 32 16 16 p156CheckedAt32 p156CheckedAt48

private theorem p156CheckedAt64Size32 : audit (ShapeBank.check p156) 64 32 = true :=
  @audit_join _ 64 16 16 p156CheckedAt64 p156CheckedAt80

private theorem p156CheckedAt96Size32 : audit (ShapeBank.check p156) 96 32 = true :=
  @audit_join _ 96 16 16 p156CheckedAt96 p156CheckedAt112

private theorem p156CheckedAt128Size32 : audit (ShapeBank.check p156) 128 32 = true :=
  @audit_join _ 128 16 16 p156CheckedAt128 p156CheckedAt144

private theorem p156CheckedAt160Size32 : audit (ShapeBank.check p156) 160 32 = true :=
  @audit_join _ 160 16 16 p156CheckedAt160 p156CheckedAt176

private theorem p156CheckedAt192Size32 : audit (ShapeBank.check p156) 192 32 = true :=
  @audit_join _ 192 16 16 p156CheckedAt192 p156CheckedAt208

private theorem p156CheckedAt224Size32 : audit (ShapeBank.check p156) 224 32 = true :=
  @audit_join _ 224 16 16 p156CheckedAt224 p156CheckedAt240

private theorem p156CheckedAt0Size64 : audit (ShapeBank.check p156) 0 64 = true :=
  @audit_join _ 0 32 32 p156CheckedAt0Size32 p156CheckedAt32Size32

private theorem p156CheckedAt64Size64 : audit (ShapeBank.check p156) 64 64 = true :=
  @audit_join _ 64 32 32 p156CheckedAt64Size32 p156CheckedAt96Size32

private theorem p156CheckedAt128Size64 : audit (ShapeBank.check p156) 128 64 = true :=
  @audit_join _ 128 32 32 p156CheckedAt128Size32 p156CheckedAt160Size32

private theorem p156CheckedAt192Size64 : audit (ShapeBank.check p156) 192 64 = true :=
  @audit_join _ 192 32 32 p156CheckedAt192Size32 p156CheckedAt224Size32

private theorem p156CheckedAt0Size128 : audit (ShapeBank.check p156) 0 128 = true :=
  @audit_join _ 0 64 64 p156CheckedAt0Size64 p156CheckedAt64Size64

private theorem p156CheckedAt128Size128 : audit (ShapeBank.check p156) 128 128 = true :=
  @audit_join _ 128 64 64 p156CheckedAt128Size64 p156CheckedAt192Size64

private theorem p156CheckedAt0Size256 : audit (ShapeBank.check p156) 0 256 = true :=
  @audit_join _ 0 128 128 p156CheckedAt0Size128 p156CheckedAt128Size128

theorem p156Checked : ShapeBank.Valid p156 256 :=
  fun i hi => audit_at p156CheckedAt0Size256 (Nat.zero_le i) hi

end Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskReplay.ShapeTables

end

section

namespace Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskReplay.ShapeTables

set_option maxRecDepth 65536
set_option maxHeartbeats 0

private theorem p157CheckedAt0 : audit (ShapeBank.check p157) 0 16 = true := by decide +kernel

private theorem p157CheckedAt16 : audit (ShapeBank.check p157) 16 16 = true := by decide +kernel

private theorem p157CheckedAt32 : audit (ShapeBank.check p157) 32 16 = true := by decide +kernel

private theorem p157CheckedAt48 : audit (ShapeBank.check p157) 48 16 = true := by decide +kernel

private theorem p157CheckedAt64 : audit (ShapeBank.check p157) 64 16 = true := by decide +kernel

private theorem p157CheckedAt80 : audit (ShapeBank.check p157) 80 16 = true := by decide +kernel

private theorem p157CheckedAt96 : audit (ShapeBank.check p157) 96 16 = true := by decide +kernel

private theorem p157CheckedAt112 : audit (ShapeBank.check p157) 112 16 = true := by decide +kernel

private theorem p157CheckedAt128 : audit (ShapeBank.check p157) 128 16 = true := by decide +kernel

private theorem p157CheckedAt144 : audit (ShapeBank.check p157) 144 16 = true := by decide +kernel

private theorem p157CheckedAt160 : audit (ShapeBank.check p157) 160 16 = true := by decide +kernel

private theorem p157CheckedAt176 : audit (ShapeBank.check p157) 176 16 = true := by decide +kernel

private theorem p157CheckedAt192 : audit (ShapeBank.check p157) 192 16 = true := by decide +kernel

private theorem p157CheckedAt208 : audit (ShapeBank.check p157) 208 16 = true := by decide +kernel

private theorem p157CheckedAt224 : audit (ShapeBank.check p157) 224 16 = true := by decide +kernel

private theorem p157CheckedAt240 : audit (ShapeBank.check p157) 240 16 = true := by decide +kernel

private theorem p157CheckedAt0Size32 : audit (ShapeBank.check p157) 0 32 = true :=
  @audit_join _ 0 16 16 p157CheckedAt0 p157CheckedAt16

private theorem p157CheckedAt32Size32 : audit (ShapeBank.check p157) 32 32 = true :=
  @audit_join _ 32 16 16 p157CheckedAt32 p157CheckedAt48

private theorem p157CheckedAt64Size32 : audit (ShapeBank.check p157) 64 32 = true :=
  @audit_join _ 64 16 16 p157CheckedAt64 p157CheckedAt80

private theorem p157CheckedAt96Size32 : audit (ShapeBank.check p157) 96 32 = true :=
  @audit_join _ 96 16 16 p157CheckedAt96 p157CheckedAt112

private theorem p157CheckedAt128Size32 : audit (ShapeBank.check p157) 128 32 = true :=
  @audit_join _ 128 16 16 p157CheckedAt128 p157CheckedAt144

private theorem p157CheckedAt160Size32 : audit (ShapeBank.check p157) 160 32 = true :=
  @audit_join _ 160 16 16 p157CheckedAt160 p157CheckedAt176

private theorem p157CheckedAt192Size32 : audit (ShapeBank.check p157) 192 32 = true :=
  @audit_join _ 192 16 16 p157CheckedAt192 p157CheckedAt208

private theorem p157CheckedAt224Size32 : audit (ShapeBank.check p157) 224 32 = true :=
  @audit_join _ 224 16 16 p157CheckedAt224 p157CheckedAt240

private theorem p157CheckedAt0Size64 : audit (ShapeBank.check p157) 0 64 = true :=
  @audit_join _ 0 32 32 p157CheckedAt0Size32 p157CheckedAt32Size32

private theorem p157CheckedAt64Size64 : audit (ShapeBank.check p157) 64 64 = true :=
  @audit_join _ 64 32 32 p157CheckedAt64Size32 p157CheckedAt96Size32

private theorem p157CheckedAt128Size64 : audit (ShapeBank.check p157) 128 64 = true :=
  @audit_join _ 128 32 32 p157CheckedAt128Size32 p157CheckedAt160Size32

private theorem p157CheckedAt192Size64 : audit (ShapeBank.check p157) 192 64 = true :=
  @audit_join _ 192 32 32 p157CheckedAt192Size32 p157CheckedAt224Size32

private theorem p157CheckedAt0Size128 : audit (ShapeBank.check p157) 0 128 = true :=
  @audit_join _ 0 64 64 p157CheckedAt0Size64 p157CheckedAt64Size64

private theorem p157CheckedAt128Size128 : audit (ShapeBank.check p157) 128 128 = true :=
  @audit_join _ 128 64 64 p157CheckedAt128Size64 p157CheckedAt192Size64

private theorem p157CheckedAt0Size256 : audit (ShapeBank.check p157) 0 256 = true :=
  @audit_join _ 0 128 128 p157CheckedAt0Size128 p157CheckedAt128Size128

theorem p157Checked : ShapeBank.Valid p157 256 :=
  fun i hi => audit_at p157CheckedAt0Size256 (Nat.zero_le i) hi

end Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskReplay.ShapeTables

end

section

namespace Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskReplay.ShapeTables

set_option maxRecDepth 65536
set_option maxHeartbeats 0

private theorem p158CheckedAt0 : audit (ShapeBank.check p158) 0 16 = true := by decide +kernel

private theorem p158CheckedAt16 : audit (ShapeBank.check p158) 16 16 = true := by decide +kernel

private theorem p158CheckedAt32 : audit (ShapeBank.check p158) 32 16 = true := by decide +kernel

private theorem p158CheckedAt48 : audit (ShapeBank.check p158) 48 16 = true := by decide +kernel

private theorem p158CheckedAt64 : audit (ShapeBank.check p158) 64 16 = true := by decide +kernel

private theorem p158CheckedAt80 : audit (ShapeBank.check p158) 80 16 = true := by decide +kernel

private theorem p158CheckedAt96 : audit (ShapeBank.check p158) 96 16 = true := by decide +kernel

private theorem p158CheckedAt112 : audit (ShapeBank.check p158) 112 16 = true := by decide +kernel

private theorem p158CheckedAt128 : audit (ShapeBank.check p158) 128 16 = true := by decide +kernel

private theorem p158CheckedAt144 : audit (ShapeBank.check p158) 144 16 = true := by decide +kernel

private theorem p158CheckedAt160 : audit (ShapeBank.check p158) 160 16 = true := by decide +kernel

private theorem p158CheckedAt176 : audit (ShapeBank.check p158) 176 16 = true := by decide +kernel

private theorem p158CheckedAt192 : audit (ShapeBank.check p158) 192 16 = true := by decide +kernel

private theorem p158CheckedAt208 : audit (ShapeBank.check p158) 208 16 = true := by decide +kernel

private theorem p158CheckedAt224 : audit (ShapeBank.check p158) 224 16 = true := by decide +kernel

private theorem p158CheckedAt240 : audit (ShapeBank.check p158) 240 16 = true := by decide +kernel

private theorem p158CheckedAt0Size32 : audit (ShapeBank.check p158) 0 32 = true :=
  @audit_join _ 0 16 16 p158CheckedAt0 p158CheckedAt16

private theorem p158CheckedAt32Size32 : audit (ShapeBank.check p158) 32 32 = true :=
  @audit_join _ 32 16 16 p158CheckedAt32 p158CheckedAt48

private theorem p158CheckedAt64Size32 : audit (ShapeBank.check p158) 64 32 = true :=
  @audit_join _ 64 16 16 p158CheckedAt64 p158CheckedAt80

private theorem p158CheckedAt96Size32 : audit (ShapeBank.check p158) 96 32 = true :=
  @audit_join _ 96 16 16 p158CheckedAt96 p158CheckedAt112

private theorem p158CheckedAt128Size32 : audit (ShapeBank.check p158) 128 32 = true :=
  @audit_join _ 128 16 16 p158CheckedAt128 p158CheckedAt144

private theorem p158CheckedAt160Size32 : audit (ShapeBank.check p158) 160 32 = true :=
  @audit_join _ 160 16 16 p158CheckedAt160 p158CheckedAt176

private theorem p158CheckedAt192Size32 : audit (ShapeBank.check p158) 192 32 = true :=
  @audit_join _ 192 16 16 p158CheckedAt192 p158CheckedAt208

private theorem p158CheckedAt224Size32 : audit (ShapeBank.check p158) 224 32 = true :=
  @audit_join _ 224 16 16 p158CheckedAt224 p158CheckedAt240

private theorem p158CheckedAt0Size64 : audit (ShapeBank.check p158) 0 64 = true :=
  @audit_join _ 0 32 32 p158CheckedAt0Size32 p158CheckedAt32Size32

private theorem p158CheckedAt64Size64 : audit (ShapeBank.check p158) 64 64 = true :=
  @audit_join _ 64 32 32 p158CheckedAt64Size32 p158CheckedAt96Size32

private theorem p158CheckedAt128Size64 : audit (ShapeBank.check p158) 128 64 = true :=
  @audit_join _ 128 32 32 p158CheckedAt128Size32 p158CheckedAt160Size32

private theorem p158CheckedAt192Size64 : audit (ShapeBank.check p158) 192 64 = true :=
  @audit_join _ 192 32 32 p158CheckedAt192Size32 p158CheckedAt224Size32

private theorem p158CheckedAt0Size128 : audit (ShapeBank.check p158) 0 128 = true :=
  @audit_join _ 0 64 64 p158CheckedAt0Size64 p158CheckedAt64Size64

private theorem p158CheckedAt128Size128 : audit (ShapeBank.check p158) 128 128 = true :=
  @audit_join _ 128 64 64 p158CheckedAt128Size64 p158CheckedAt192Size64

private theorem p158CheckedAt0Size256 : audit (ShapeBank.check p158) 0 256 = true :=
  @audit_join _ 0 128 128 p158CheckedAt0Size128 p158CheckedAt128Size128

theorem p158Checked : ShapeBank.Valid p158 256 :=
  fun i hi => audit_at p158CheckedAt0Size256 (Nat.zero_le i) hi

end Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskReplay.ShapeTables

end

section

namespace Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskReplay.ShapeTables

set_option maxRecDepth 65536
set_option maxHeartbeats 0

private theorem p159CheckedAt0 : audit (ShapeBank.check p159) 0 16 = true := by decide +kernel

private theorem p159CheckedAt16 : audit (ShapeBank.check p159) 16 16 = true := by decide +kernel

private theorem p159CheckedAt32 : audit (ShapeBank.check p159) 32 16 = true := by decide +kernel

private theorem p159CheckedAt48 : audit (ShapeBank.check p159) 48 16 = true := by decide +kernel

private theorem p159CheckedAt64 : audit (ShapeBank.check p159) 64 16 = true := by decide +kernel

private theorem p159CheckedAt80 : audit (ShapeBank.check p159) 80 16 = true := by decide +kernel

private theorem p159CheckedAt96 : audit (ShapeBank.check p159) 96 16 = true := by decide +kernel

private theorem p159CheckedAt112 : audit (ShapeBank.check p159) 112 16 = true := by decide +kernel

private theorem p159CheckedAt128 : audit (ShapeBank.check p159) 128 16 = true := by decide +kernel

private theorem p159CheckedAt144 : audit (ShapeBank.check p159) 144 16 = true := by decide +kernel

private theorem p159CheckedAt160 : audit (ShapeBank.check p159) 160 16 = true := by decide +kernel

private theorem p159CheckedAt176 : audit (ShapeBank.check p159) 176 16 = true := by decide +kernel

private theorem p159CheckedAt192 : audit (ShapeBank.check p159) 192 16 = true := by decide +kernel

private theorem p159CheckedAt208 : audit (ShapeBank.check p159) 208 16 = true := by decide +kernel

private theorem p159CheckedAt224 : audit (ShapeBank.check p159) 224 16 = true := by decide +kernel

private theorem p159CheckedAt240 : audit (ShapeBank.check p159) 240 16 = true := by decide +kernel

private theorem p159CheckedAt0Size32 : audit (ShapeBank.check p159) 0 32 = true :=
  @audit_join _ 0 16 16 p159CheckedAt0 p159CheckedAt16

private theorem p159CheckedAt32Size32 : audit (ShapeBank.check p159) 32 32 = true :=
  @audit_join _ 32 16 16 p159CheckedAt32 p159CheckedAt48

private theorem p159CheckedAt64Size32 : audit (ShapeBank.check p159) 64 32 = true :=
  @audit_join _ 64 16 16 p159CheckedAt64 p159CheckedAt80

private theorem p159CheckedAt96Size32 : audit (ShapeBank.check p159) 96 32 = true :=
  @audit_join _ 96 16 16 p159CheckedAt96 p159CheckedAt112

private theorem p159CheckedAt128Size32 : audit (ShapeBank.check p159) 128 32 = true :=
  @audit_join _ 128 16 16 p159CheckedAt128 p159CheckedAt144

private theorem p159CheckedAt160Size32 : audit (ShapeBank.check p159) 160 32 = true :=
  @audit_join _ 160 16 16 p159CheckedAt160 p159CheckedAt176

private theorem p159CheckedAt192Size32 : audit (ShapeBank.check p159) 192 32 = true :=
  @audit_join _ 192 16 16 p159CheckedAt192 p159CheckedAt208

private theorem p159CheckedAt224Size32 : audit (ShapeBank.check p159) 224 32 = true :=
  @audit_join _ 224 16 16 p159CheckedAt224 p159CheckedAt240

private theorem p159CheckedAt0Size64 : audit (ShapeBank.check p159) 0 64 = true :=
  @audit_join _ 0 32 32 p159CheckedAt0Size32 p159CheckedAt32Size32

private theorem p159CheckedAt64Size64 : audit (ShapeBank.check p159) 64 64 = true :=
  @audit_join _ 64 32 32 p159CheckedAt64Size32 p159CheckedAt96Size32

private theorem p159CheckedAt128Size64 : audit (ShapeBank.check p159) 128 64 = true :=
  @audit_join _ 128 32 32 p159CheckedAt128Size32 p159CheckedAt160Size32

private theorem p159CheckedAt192Size64 : audit (ShapeBank.check p159) 192 64 = true :=
  @audit_join _ 192 32 32 p159CheckedAt192Size32 p159CheckedAt224Size32

private theorem p159CheckedAt0Size128 : audit (ShapeBank.check p159) 0 128 = true :=
  @audit_join _ 0 64 64 p159CheckedAt0Size64 p159CheckedAt64Size64

private theorem p159CheckedAt128Size128 : audit (ShapeBank.check p159) 128 128 = true :=
  @audit_join _ 128 64 64 p159CheckedAt128Size64 p159CheckedAt192Size64

private theorem p159CheckedAt0Size256 : audit (ShapeBank.check p159) 0 256 = true :=
  @audit_join _ 0 128 128 p159CheckedAt0Size128 p159CheckedAt128Size128

theorem p159Checked : ShapeBank.Valid p159 256 :=
  fun i hi => audit_at p159CheckedAt0Size256 (Nat.zero_le i) hi

end Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskReplay.ShapeTables

end
