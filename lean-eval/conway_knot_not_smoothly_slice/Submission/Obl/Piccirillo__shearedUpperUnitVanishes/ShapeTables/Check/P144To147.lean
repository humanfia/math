-- Adapted from LOT o145, 15bdda61 at 15bdda615153, Submission/Obl/Piccirillo__shearedGridReducedLeeRank/ShapeTables/Check/P144To147.lean.
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskShapeBank
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.ShapeTables.Data.P144To147

section

namespace Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskReplay.ShapeTables

set_option maxRecDepth 65536
set_option maxHeartbeats 0

private theorem p144CheckedAt0 : audit (ShapeBank.check p144) 0 16 = true := by decide +kernel

private theorem p144CheckedAt16 : audit (ShapeBank.check p144) 16 16 = true := by decide +kernel

private theorem p144CheckedAt32 : audit (ShapeBank.check p144) 32 16 = true := by decide +kernel

private theorem p144CheckedAt48 : audit (ShapeBank.check p144) 48 16 = true := by decide +kernel

private theorem p144CheckedAt64 : audit (ShapeBank.check p144) 64 16 = true := by decide +kernel

private theorem p144CheckedAt80 : audit (ShapeBank.check p144) 80 16 = true := by decide +kernel

private theorem p144CheckedAt96 : audit (ShapeBank.check p144) 96 16 = true := by decide +kernel

private theorem p144CheckedAt112 : audit (ShapeBank.check p144) 112 16 = true := by decide +kernel

private theorem p144CheckedAt128 : audit (ShapeBank.check p144) 128 16 = true := by decide +kernel

private theorem p144CheckedAt144 : audit (ShapeBank.check p144) 144 16 = true := by decide +kernel

private theorem p144CheckedAt160 : audit (ShapeBank.check p144) 160 16 = true := by decide +kernel

private theorem p144CheckedAt176 : audit (ShapeBank.check p144) 176 16 = true := by decide +kernel

private theorem p144CheckedAt192 : audit (ShapeBank.check p144) 192 16 = true := by decide +kernel

private theorem p144CheckedAt208 : audit (ShapeBank.check p144) 208 16 = true := by decide +kernel

private theorem p144CheckedAt224 : audit (ShapeBank.check p144) 224 16 = true := by decide +kernel

private theorem p144CheckedAt240 : audit (ShapeBank.check p144) 240 16 = true := by decide +kernel

private theorem p144CheckedAt0Size32 : audit (ShapeBank.check p144) 0 32 = true :=
  @audit_join _ 0 16 16 p144CheckedAt0 p144CheckedAt16

private theorem p144CheckedAt32Size32 : audit (ShapeBank.check p144) 32 32 = true :=
  @audit_join _ 32 16 16 p144CheckedAt32 p144CheckedAt48

private theorem p144CheckedAt64Size32 : audit (ShapeBank.check p144) 64 32 = true :=
  @audit_join _ 64 16 16 p144CheckedAt64 p144CheckedAt80

private theorem p144CheckedAt96Size32 : audit (ShapeBank.check p144) 96 32 = true :=
  @audit_join _ 96 16 16 p144CheckedAt96 p144CheckedAt112

private theorem p144CheckedAt128Size32 : audit (ShapeBank.check p144) 128 32 = true :=
  @audit_join _ 128 16 16 p144CheckedAt128 p144CheckedAt144

private theorem p144CheckedAt160Size32 : audit (ShapeBank.check p144) 160 32 = true :=
  @audit_join _ 160 16 16 p144CheckedAt160 p144CheckedAt176

private theorem p144CheckedAt192Size32 : audit (ShapeBank.check p144) 192 32 = true :=
  @audit_join _ 192 16 16 p144CheckedAt192 p144CheckedAt208

private theorem p144CheckedAt224Size32 : audit (ShapeBank.check p144) 224 32 = true :=
  @audit_join _ 224 16 16 p144CheckedAt224 p144CheckedAt240

private theorem p144CheckedAt0Size64 : audit (ShapeBank.check p144) 0 64 = true :=
  @audit_join _ 0 32 32 p144CheckedAt0Size32 p144CheckedAt32Size32

private theorem p144CheckedAt64Size64 : audit (ShapeBank.check p144) 64 64 = true :=
  @audit_join _ 64 32 32 p144CheckedAt64Size32 p144CheckedAt96Size32

private theorem p144CheckedAt128Size64 : audit (ShapeBank.check p144) 128 64 = true :=
  @audit_join _ 128 32 32 p144CheckedAt128Size32 p144CheckedAt160Size32

private theorem p144CheckedAt192Size64 : audit (ShapeBank.check p144) 192 64 = true :=
  @audit_join _ 192 32 32 p144CheckedAt192Size32 p144CheckedAt224Size32

private theorem p144CheckedAt0Size128 : audit (ShapeBank.check p144) 0 128 = true :=
  @audit_join _ 0 64 64 p144CheckedAt0Size64 p144CheckedAt64Size64

private theorem p144CheckedAt128Size128 : audit (ShapeBank.check p144) 128 128 = true :=
  @audit_join _ 128 64 64 p144CheckedAt128Size64 p144CheckedAt192Size64

private theorem p144CheckedAt0Size256 : audit (ShapeBank.check p144) 0 256 = true :=
  @audit_join _ 0 128 128 p144CheckedAt0Size128 p144CheckedAt128Size128

theorem p144Checked : ShapeBank.Valid p144 256 :=
  fun i hi => audit_at p144CheckedAt0Size256 (Nat.zero_le i) hi

end Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskReplay.ShapeTables

end

section

namespace Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskReplay.ShapeTables

set_option maxRecDepth 65536
set_option maxHeartbeats 0

private theorem p145CheckedAt0 : audit (ShapeBank.check p145) 0 16 = true := by decide +kernel

private theorem p145CheckedAt16 : audit (ShapeBank.check p145) 16 16 = true := by decide +kernel

private theorem p145CheckedAt32 : audit (ShapeBank.check p145) 32 16 = true := by decide +kernel

private theorem p145CheckedAt48 : audit (ShapeBank.check p145) 48 16 = true := by decide +kernel

private theorem p145CheckedAt64 : audit (ShapeBank.check p145) 64 16 = true := by decide +kernel

private theorem p145CheckedAt80 : audit (ShapeBank.check p145) 80 16 = true := by decide +kernel

private theorem p145CheckedAt96 : audit (ShapeBank.check p145) 96 16 = true := by decide +kernel

private theorem p145CheckedAt112 : audit (ShapeBank.check p145) 112 16 = true := by decide +kernel

private theorem p145CheckedAt128 : audit (ShapeBank.check p145) 128 16 = true := by decide +kernel

private theorem p145CheckedAt144 : audit (ShapeBank.check p145) 144 16 = true := by decide +kernel

private theorem p145CheckedAt160 : audit (ShapeBank.check p145) 160 16 = true := by decide +kernel

private theorem p145CheckedAt176 : audit (ShapeBank.check p145) 176 16 = true := by decide +kernel

private theorem p145CheckedAt192 : audit (ShapeBank.check p145) 192 16 = true := by decide +kernel

private theorem p145CheckedAt208 : audit (ShapeBank.check p145) 208 16 = true := by decide +kernel

private theorem p145CheckedAt224 : audit (ShapeBank.check p145) 224 16 = true := by decide +kernel

private theorem p145CheckedAt240 : audit (ShapeBank.check p145) 240 16 = true := by decide +kernel

private theorem p145CheckedAt0Size32 : audit (ShapeBank.check p145) 0 32 = true :=
  @audit_join _ 0 16 16 p145CheckedAt0 p145CheckedAt16

private theorem p145CheckedAt32Size32 : audit (ShapeBank.check p145) 32 32 = true :=
  @audit_join _ 32 16 16 p145CheckedAt32 p145CheckedAt48

private theorem p145CheckedAt64Size32 : audit (ShapeBank.check p145) 64 32 = true :=
  @audit_join _ 64 16 16 p145CheckedAt64 p145CheckedAt80

private theorem p145CheckedAt96Size32 : audit (ShapeBank.check p145) 96 32 = true :=
  @audit_join _ 96 16 16 p145CheckedAt96 p145CheckedAt112

private theorem p145CheckedAt128Size32 : audit (ShapeBank.check p145) 128 32 = true :=
  @audit_join _ 128 16 16 p145CheckedAt128 p145CheckedAt144

private theorem p145CheckedAt160Size32 : audit (ShapeBank.check p145) 160 32 = true :=
  @audit_join _ 160 16 16 p145CheckedAt160 p145CheckedAt176

private theorem p145CheckedAt192Size32 : audit (ShapeBank.check p145) 192 32 = true :=
  @audit_join _ 192 16 16 p145CheckedAt192 p145CheckedAt208

private theorem p145CheckedAt224Size32 : audit (ShapeBank.check p145) 224 32 = true :=
  @audit_join _ 224 16 16 p145CheckedAt224 p145CheckedAt240

private theorem p145CheckedAt0Size64 : audit (ShapeBank.check p145) 0 64 = true :=
  @audit_join _ 0 32 32 p145CheckedAt0Size32 p145CheckedAt32Size32

private theorem p145CheckedAt64Size64 : audit (ShapeBank.check p145) 64 64 = true :=
  @audit_join _ 64 32 32 p145CheckedAt64Size32 p145CheckedAt96Size32

private theorem p145CheckedAt128Size64 : audit (ShapeBank.check p145) 128 64 = true :=
  @audit_join _ 128 32 32 p145CheckedAt128Size32 p145CheckedAt160Size32

private theorem p145CheckedAt192Size64 : audit (ShapeBank.check p145) 192 64 = true :=
  @audit_join _ 192 32 32 p145CheckedAt192Size32 p145CheckedAt224Size32

private theorem p145CheckedAt0Size128 : audit (ShapeBank.check p145) 0 128 = true :=
  @audit_join _ 0 64 64 p145CheckedAt0Size64 p145CheckedAt64Size64

private theorem p145CheckedAt128Size128 : audit (ShapeBank.check p145) 128 128 = true :=
  @audit_join _ 128 64 64 p145CheckedAt128Size64 p145CheckedAt192Size64

private theorem p145CheckedAt0Size256 : audit (ShapeBank.check p145) 0 256 = true :=
  @audit_join _ 0 128 128 p145CheckedAt0Size128 p145CheckedAt128Size128

theorem p145Checked : ShapeBank.Valid p145 256 :=
  fun i hi => audit_at p145CheckedAt0Size256 (Nat.zero_le i) hi

end Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskReplay.ShapeTables

end

section

namespace Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskReplay.ShapeTables

set_option maxRecDepth 65536
set_option maxHeartbeats 0

private theorem p146CheckedAt0 : audit (ShapeBank.check p146) 0 16 = true := by decide +kernel

private theorem p146CheckedAt16 : audit (ShapeBank.check p146) 16 16 = true := by decide +kernel

private theorem p146CheckedAt32 : audit (ShapeBank.check p146) 32 16 = true := by decide +kernel

private theorem p146CheckedAt48 : audit (ShapeBank.check p146) 48 16 = true := by decide +kernel

private theorem p146CheckedAt64 : audit (ShapeBank.check p146) 64 16 = true := by decide +kernel

private theorem p146CheckedAt80 : audit (ShapeBank.check p146) 80 16 = true := by decide +kernel

private theorem p146CheckedAt96 : audit (ShapeBank.check p146) 96 16 = true := by decide +kernel

private theorem p146CheckedAt112 : audit (ShapeBank.check p146) 112 16 = true := by decide +kernel

private theorem p146CheckedAt128 : audit (ShapeBank.check p146) 128 16 = true := by decide +kernel

private theorem p146CheckedAt144 : audit (ShapeBank.check p146) 144 16 = true := by decide +kernel

private theorem p146CheckedAt160 : audit (ShapeBank.check p146) 160 16 = true := by decide +kernel

private theorem p146CheckedAt176 : audit (ShapeBank.check p146) 176 16 = true := by decide +kernel

private theorem p146CheckedAt192 : audit (ShapeBank.check p146) 192 16 = true := by decide +kernel

private theorem p146CheckedAt208 : audit (ShapeBank.check p146) 208 16 = true := by decide +kernel

private theorem p146CheckedAt224 : audit (ShapeBank.check p146) 224 16 = true := by decide +kernel

private theorem p146CheckedAt240 : audit (ShapeBank.check p146) 240 16 = true := by decide +kernel

private theorem p146CheckedAt0Size32 : audit (ShapeBank.check p146) 0 32 = true :=
  @audit_join _ 0 16 16 p146CheckedAt0 p146CheckedAt16

private theorem p146CheckedAt32Size32 : audit (ShapeBank.check p146) 32 32 = true :=
  @audit_join _ 32 16 16 p146CheckedAt32 p146CheckedAt48

private theorem p146CheckedAt64Size32 : audit (ShapeBank.check p146) 64 32 = true :=
  @audit_join _ 64 16 16 p146CheckedAt64 p146CheckedAt80

private theorem p146CheckedAt96Size32 : audit (ShapeBank.check p146) 96 32 = true :=
  @audit_join _ 96 16 16 p146CheckedAt96 p146CheckedAt112

private theorem p146CheckedAt128Size32 : audit (ShapeBank.check p146) 128 32 = true :=
  @audit_join _ 128 16 16 p146CheckedAt128 p146CheckedAt144

private theorem p146CheckedAt160Size32 : audit (ShapeBank.check p146) 160 32 = true :=
  @audit_join _ 160 16 16 p146CheckedAt160 p146CheckedAt176

private theorem p146CheckedAt192Size32 : audit (ShapeBank.check p146) 192 32 = true :=
  @audit_join _ 192 16 16 p146CheckedAt192 p146CheckedAt208

private theorem p146CheckedAt224Size32 : audit (ShapeBank.check p146) 224 32 = true :=
  @audit_join _ 224 16 16 p146CheckedAt224 p146CheckedAt240

private theorem p146CheckedAt0Size64 : audit (ShapeBank.check p146) 0 64 = true :=
  @audit_join _ 0 32 32 p146CheckedAt0Size32 p146CheckedAt32Size32

private theorem p146CheckedAt64Size64 : audit (ShapeBank.check p146) 64 64 = true :=
  @audit_join _ 64 32 32 p146CheckedAt64Size32 p146CheckedAt96Size32

private theorem p146CheckedAt128Size64 : audit (ShapeBank.check p146) 128 64 = true :=
  @audit_join _ 128 32 32 p146CheckedAt128Size32 p146CheckedAt160Size32

private theorem p146CheckedAt192Size64 : audit (ShapeBank.check p146) 192 64 = true :=
  @audit_join _ 192 32 32 p146CheckedAt192Size32 p146CheckedAt224Size32

private theorem p146CheckedAt0Size128 : audit (ShapeBank.check p146) 0 128 = true :=
  @audit_join _ 0 64 64 p146CheckedAt0Size64 p146CheckedAt64Size64

private theorem p146CheckedAt128Size128 : audit (ShapeBank.check p146) 128 128 = true :=
  @audit_join _ 128 64 64 p146CheckedAt128Size64 p146CheckedAt192Size64

private theorem p146CheckedAt0Size256 : audit (ShapeBank.check p146) 0 256 = true :=
  @audit_join _ 0 128 128 p146CheckedAt0Size128 p146CheckedAt128Size128

theorem p146Checked : ShapeBank.Valid p146 256 :=
  fun i hi => audit_at p146CheckedAt0Size256 (Nat.zero_le i) hi

end Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskReplay.ShapeTables

end

section

namespace Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskReplay.ShapeTables

set_option maxRecDepth 65536
set_option maxHeartbeats 0

private theorem p147CheckedAt0 : audit (ShapeBank.check p147) 0 16 = true := by decide +kernel

private theorem p147CheckedAt16 : audit (ShapeBank.check p147) 16 16 = true := by decide +kernel

private theorem p147CheckedAt32 : audit (ShapeBank.check p147) 32 16 = true := by decide +kernel

private theorem p147CheckedAt48 : audit (ShapeBank.check p147) 48 16 = true := by decide +kernel

private theorem p147CheckedAt64 : audit (ShapeBank.check p147) 64 16 = true := by decide +kernel

private theorem p147CheckedAt80 : audit (ShapeBank.check p147) 80 16 = true := by decide +kernel

private theorem p147CheckedAt96 : audit (ShapeBank.check p147) 96 16 = true := by decide +kernel

private theorem p147CheckedAt112 : audit (ShapeBank.check p147) 112 16 = true := by decide +kernel

private theorem p147CheckedAt128 : audit (ShapeBank.check p147) 128 16 = true := by decide +kernel

private theorem p147CheckedAt144 : audit (ShapeBank.check p147) 144 16 = true := by decide +kernel

private theorem p147CheckedAt160 : audit (ShapeBank.check p147) 160 16 = true := by decide +kernel

private theorem p147CheckedAt176 : audit (ShapeBank.check p147) 176 16 = true := by decide +kernel

private theorem p147CheckedAt192 : audit (ShapeBank.check p147) 192 16 = true := by decide +kernel

private theorem p147CheckedAt208 : audit (ShapeBank.check p147) 208 16 = true := by decide +kernel

private theorem p147CheckedAt224 : audit (ShapeBank.check p147) 224 16 = true := by decide +kernel

private theorem p147CheckedAt240 : audit (ShapeBank.check p147) 240 16 = true := by decide +kernel

private theorem p147CheckedAt0Size32 : audit (ShapeBank.check p147) 0 32 = true :=
  @audit_join _ 0 16 16 p147CheckedAt0 p147CheckedAt16

private theorem p147CheckedAt32Size32 : audit (ShapeBank.check p147) 32 32 = true :=
  @audit_join _ 32 16 16 p147CheckedAt32 p147CheckedAt48

private theorem p147CheckedAt64Size32 : audit (ShapeBank.check p147) 64 32 = true :=
  @audit_join _ 64 16 16 p147CheckedAt64 p147CheckedAt80

private theorem p147CheckedAt96Size32 : audit (ShapeBank.check p147) 96 32 = true :=
  @audit_join _ 96 16 16 p147CheckedAt96 p147CheckedAt112

private theorem p147CheckedAt128Size32 : audit (ShapeBank.check p147) 128 32 = true :=
  @audit_join _ 128 16 16 p147CheckedAt128 p147CheckedAt144

private theorem p147CheckedAt160Size32 : audit (ShapeBank.check p147) 160 32 = true :=
  @audit_join _ 160 16 16 p147CheckedAt160 p147CheckedAt176

private theorem p147CheckedAt192Size32 : audit (ShapeBank.check p147) 192 32 = true :=
  @audit_join _ 192 16 16 p147CheckedAt192 p147CheckedAt208

private theorem p147CheckedAt224Size32 : audit (ShapeBank.check p147) 224 32 = true :=
  @audit_join _ 224 16 16 p147CheckedAt224 p147CheckedAt240

private theorem p147CheckedAt0Size64 : audit (ShapeBank.check p147) 0 64 = true :=
  @audit_join _ 0 32 32 p147CheckedAt0Size32 p147CheckedAt32Size32

private theorem p147CheckedAt64Size64 : audit (ShapeBank.check p147) 64 64 = true :=
  @audit_join _ 64 32 32 p147CheckedAt64Size32 p147CheckedAt96Size32

private theorem p147CheckedAt128Size64 : audit (ShapeBank.check p147) 128 64 = true :=
  @audit_join _ 128 32 32 p147CheckedAt128Size32 p147CheckedAt160Size32

private theorem p147CheckedAt192Size64 : audit (ShapeBank.check p147) 192 64 = true :=
  @audit_join _ 192 32 32 p147CheckedAt192Size32 p147CheckedAt224Size32

private theorem p147CheckedAt0Size128 : audit (ShapeBank.check p147) 0 128 = true :=
  @audit_join _ 0 64 64 p147CheckedAt0Size64 p147CheckedAt64Size64

private theorem p147CheckedAt128Size128 : audit (ShapeBank.check p147) 128 128 = true :=
  @audit_join _ 128 64 64 p147CheckedAt128Size64 p147CheckedAt192Size64

private theorem p147CheckedAt0Size256 : audit (ShapeBank.check p147) 0 256 = true :=
  @audit_join _ 0 128 128 p147CheckedAt0Size128 p147CheckedAt128Size128

theorem p147Checked : ShapeBank.Valid p147 256 :=
  fun i hi => audit_at p147CheckedAt0Size256 (Nat.zero_le i) hi

end Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskReplay.ShapeTables

end
