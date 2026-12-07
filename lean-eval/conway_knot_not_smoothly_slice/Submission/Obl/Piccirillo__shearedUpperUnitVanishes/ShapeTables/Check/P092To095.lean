-- Adapted from LOT o145, 15bdda61 at 15bdda615153, Submission/Obl/Piccirillo__shearedGridReducedLeeRank/ShapeTables/Check/P092To095.lean.
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskShapeBank
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.ShapeTables.Data.P092To095

section

namespace Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskReplay.ShapeTables

set_option maxRecDepth 65536
set_option maxHeartbeats 0

private theorem p092CheckedAt0 : audit (ShapeBank.check p092) 0 16 = true := by decide +kernel

private theorem p092CheckedAt16 : audit (ShapeBank.check p092) 16 16 = true := by decide +kernel

private theorem p092CheckedAt32 : audit (ShapeBank.check p092) 32 16 = true := by decide +kernel

private theorem p092CheckedAt48 : audit (ShapeBank.check p092) 48 16 = true := by decide +kernel

private theorem p092CheckedAt64 : audit (ShapeBank.check p092) 64 16 = true := by decide +kernel

private theorem p092CheckedAt80 : audit (ShapeBank.check p092) 80 16 = true := by decide +kernel

private theorem p092CheckedAt96 : audit (ShapeBank.check p092) 96 16 = true := by decide +kernel

private theorem p092CheckedAt112 : audit (ShapeBank.check p092) 112 16 = true := by decide +kernel

private theorem p092CheckedAt128 : audit (ShapeBank.check p092) 128 16 = true := by decide +kernel

private theorem p092CheckedAt144 : audit (ShapeBank.check p092) 144 16 = true := by decide +kernel

private theorem p092CheckedAt160 : audit (ShapeBank.check p092) 160 16 = true := by decide +kernel

private theorem p092CheckedAt176 : audit (ShapeBank.check p092) 176 16 = true := by decide +kernel

private theorem p092CheckedAt192 : audit (ShapeBank.check p092) 192 16 = true := by decide +kernel

private theorem p092CheckedAt208 : audit (ShapeBank.check p092) 208 16 = true := by decide +kernel

private theorem p092CheckedAt224 : audit (ShapeBank.check p092) 224 16 = true := by decide +kernel

private theorem p092CheckedAt240 : audit (ShapeBank.check p092) 240 16 = true := by decide +kernel

private theorem p092CheckedAt0Size32 : audit (ShapeBank.check p092) 0 32 = true :=
  @audit_join _ 0 16 16 p092CheckedAt0 p092CheckedAt16

private theorem p092CheckedAt32Size32 : audit (ShapeBank.check p092) 32 32 = true :=
  @audit_join _ 32 16 16 p092CheckedAt32 p092CheckedAt48

private theorem p092CheckedAt64Size32 : audit (ShapeBank.check p092) 64 32 = true :=
  @audit_join _ 64 16 16 p092CheckedAt64 p092CheckedAt80

private theorem p092CheckedAt96Size32 : audit (ShapeBank.check p092) 96 32 = true :=
  @audit_join _ 96 16 16 p092CheckedAt96 p092CheckedAt112

private theorem p092CheckedAt128Size32 : audit (ShapeBank.check p092) 128 32 = true :=
  @audit_join _ 128 16 16 p092CheckedAt128 p092CheckedAt144

private theorem p092CheckedAt160Size32 : audit (ShapeBank.check p092) 160 32 = true :=
  @audit_join _ 160 16 16 p092CheckedAt160 p092CheckedAt176

private theorem p092CheckedAt192Size32 : audit (ShapeBank.check p092) 192 32 = true :=
  @audit_join _ 192 16 16 p092CheckedAt192 p092CheckedAt208

private theorem p092CheckedAt224Size32 : audit (ShapeBank.check p092) 224 32 = true :=
  @audit_join _ 224 16 16 p092CheckedAt224 p092CheckedAt240

private theorem p092CheckedAt0Size64 : audit (ShapeBank.check p092) 0 64 = true :=
  @audit_join _ 0 32 32 p092CheckedAt0Size32 p092CheckedAt32Size32

private theorem p092CheckedAt64Size64 : audit (ShapeBank.check p092) 64 64 = true :=
  @audit_join _ 64 32 32 p092CheckedAt64Size32 p092CheckedAt96Size32

private theorem p092CheckedAt128Size64 : audit (ShapeBank.check p092) 128 64 = true :=
  @audit_join _ 128 32 32 p092CheckedAt128Size32 p092CheckedAt160Size32

private theorem p092CheckedAt192Size64 : audit (ShapeBank.check p092) 192 64 = true :=
  @audit_join _ 192 32 32 p092CheckedAt192Size32 p092CheckedAt224Size32

private theorem p092CheckedAt0Size128 : audit (ShapeBank.check p092) 0 128 = true :=
  @audit_join _ 0 64 64 p092CheckedAt0Size64 p092CheckedAt64Size64

private theorem p092CheckedAt128Size128 : audit (ShapeBank.check p092) 128 128 = true :=
  @audit_join _ 128 64 64 p092CheckedAt128Size64 p092CheckedAt192Size64

private theorem p092CheckedAt0Size256 : audit (ShapeBank.check p092) 0 256 = true :=
  @audit_join _ 0 128 128 p092CheckedAt0Size128 p092CheckedAt128Size128

theorem p092Checked : ShapeBank.Valid p092 256 :=
  fun i hi => audit_at p092CheckedAt0Size256 (Nat.zero_le i) hi

end Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskReplay.ShapeTables

end

section

namespace Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskReplay.ShapeTables

set_option maxRecDepth 65536
set_option maxHeartbeats 0

private theorem p093CheckedAt0 : audit (ShapeBank.check p093) 0 16 = true := by decide +kernel

private theorem p093CheckedAt16 : audit (ShapeBank.check p093) 16 16 = true := by decide +kernel

private theorem p093CheckedAt32 : audit (ShapeBank.check p093) 32 16 = true := by decide +kernel

private theorem p093CheckedAt48 : audit (ShapeBank.check p093) 48 16 = true := by decide +kernel

private theorem p093CheckedAt64 : audit (ShapeBank.check p093) 64 16 = true := by decide +kernel

private theorem p093CheckedAt80 : audit (ShapeBank.check p093) 80 16 = true := by decide +kernel

private theorem p093CheckedAt96 : audit (ShapeBank.check p093) 96 16 = true := by decide +kernel

private theorem p093CheckedAt112 : audit (ShapeBank.check p093) 112 16 = true := by decide +kernel

private theorem p093CheckedAt128 : audit (ShapeBank.check p093) 128 16 = true := by decide +kernel

private theorem p093CheckedAt144 : audit (ShapeBank.check p093) 144 16 = true := by decide +kernel

private theorem p093CheckedAt160 : audit (ShapeBank.check p093) 160 16 = true := by decide +kernel

private theorem p093CheckedAt176 : audit (ShapeBank.check p093) 176 16 = true := by decide +kernel

private theorem p093CheckedAt192 : audit (ShapeBank.check p093) 192 16 = true := by decide +kernel

private theorem p093CheckedAt208 : audit (ShapeBank.check p093) 208 16 = true := by decide +kernel

private theorem p093CheckedAt224 : audit (ShapeBank.check p093) 224 16 = true := by decide +kernel

private theorem p093CheckedAt240 : audit (ShapeBank.check p093) 240 16 = true := by decide +kernel

private theorem p093CheckedAt0Size32 : audit (ShapeBank.check p093) 0 32 = true :=
  @audit_join _ 0 16 16 p093CheckedAt0 p093CheckedAt16

private theorem p093CheckedAt32Size32 : audit (ShapeBank.check p093) 32 32 = true :=
  @audit_join _ 32 16 16 p093CheckedAt32 p093CheckedAt48

private theorem p093CheckedAt64Size32 : audit (ShapeBank.check p093) 64 32 = true :=
  @audit_join _ 64 16 16 p093CheckedAt64 p093CheckedAt80

private theorem p093CheckedAt96Size32 : audit (ShapeBank.check p093) 96 32 = true :=
  @audit_join _ 96 16 16 p093CheckedAt96 p093CheckedAt112

private theorem p093CheckedAt128Size32 : audit (ShapeBank.check p093) 128 32 = true :=
  @audit_join _ 128 16 16 p093CheckedAt128 p093CheckedAt144

private theorem p093CheckedAt160Size32 : audit (ShapeBank.check p093) 160 32 = true :=
  @audit_join _ 160 16 16 p093CheckedAt160 p093CheckedAt176

private theorem p093CheckedAt192Size32 : audit (ShapeBank.check p093) 192 32 = true :=
  @audit_join _ 192 16 16 p093CheckedAt192 p093CheckedAt208

private theorem p093CheckedAt224Size32 : audit (ShapeBank.check p093) 224 32 = true :=
  @audit_join _ 224 16 16 p093CheckedAt224 p093CheckedAt240

private theorem p093CheckedAt0Size64 : audit (ShapeBank.check p093) 0 64 = true :=
  @audit_join _ 0 32 32 p093CheckedAt0Size32 p093CheckedAt32Size32

private theorem p093CheckedAt64Size64 : audit (ShapeBank.check p093) 64 64 = true :=
  @audit_join _ 64 32 32 p093CheckedAt64Size32 p093CheckedAt96Size32

private theorem p093CheckedAt128Size64 : audit (ShapeBank.check p093) 128 64 = true :=
  @audit_join _ 128 32 32 p093CheckedAt128Size32 p093CheckedAt160Size32

private theorem p093CheckedAt192Size64 : audit (ShapeBank.check p093) 192 64 = true :=
  @audit_join _ 192 32 32 p093CheckedAt192Size32 p093CheckedAt224Size32

private theorem p093CheckedAt0Size128 : audit (ShapeBank.check p093) 0 128 = true :=
  @audit_join _ 0 64 64 p093CheckedAt0Size64 p093CheckedAt64Size64

private theorem p093CheckedAt128Size128 : audit (ShapeBank.check p093) 128 128 = true :=
  @audit_join _ 128 64 64 p093CheckedAt128Size64 p093CheckedAt192Size64

private theorem p093CheckedAt0Size256 : audit (ShapeBank.check p093) 0 256 = true :=
  @audit_join _ 0 128 128 p093CheckedAt0Size128 p093CheckedAt128Size128

theorem p093Checked : ShapeBank.Valid p093 256 :=
  fun i hi => audit_at p093CheckedAt0Size256 (Nat.zero_le i) hi

end Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskReplay.ShapeTables

end

section

namespace Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskReplay.ShapeTables

set_option maxRecDepth 65536
set_option maxHeartbeats 0

private theorem p094CheckedAt0 : audit (ShapeBank.check p094) 0 16 = true := by decide +kernel

private theorem p094CheckedAt16 : audit (ShapeBank.check p094) 16 16 = true := by decide +kernel

private theorem p094CheckedAt32 : audit (ShapeBank.check p094) 32 16 = true := by decide +kernel

private theorem p094CheckedAt48 : audit (ShapeBank.check p094) 48 16 = true := by decide +kernel

private theorem p094CheckedAt64 : audit (ShapeBank.check p094) 64 16 = true := by decide +kernel

private theorem p094CheckedAt80 : audit (ShapeBank.check p094) 80 16 = true := by decide +kernel

private theorem p094CheckedAt96 : audit (ShapeBank.check p094) 96 16 = true := by decide +kernel

private theorem p094CheckedAt112 : audit (ShapeBank.check p094) 112 16 = true := by decide +kernel

private theorem p094CheckedAt128 : audit (ShapeBank.check p094) 128 16 = true := by decide +kernel

private theorem p094CheckedAt144 : audit (ShapeBank.check p094) 144 16 = true := by decide +kernel

private theorem p094CheckedAt160 : audit (ShapeBank.check p094) 160 16 = true := by decide +kernel

private theorem p094CheckedAt176 : audit (ShapeBank.check p094) 176 16 = true := by decide +kernel

private theorem p094CheckedAt192 : audit (ShapeBank.check p094) 192 16 = true := by decide +kernel

private theorem p094CheckedAt208 : audit (ShapeBank.check p094) 208 16 = true := by decide +kernel

private theorem p094CheckedAt224 : audit (ShapeBank.check p094) 224 16 = true := by decide +kernel

private theorem p094CheckedAt240 : audit (ShapeBank.check p094) 240 16 = true := by decide +kernel

private theorem p094CheckedAt0Size32 : audit (ShapeBank.check p094) 0 32 = true :=
  @audit_join _ 0 16 16 p094CheckedAt0 p094CheckedAt16

private theorem p094CheckedAt32Size32 : audit (ShapeBank.check p094) 32 32 = true :=
  @audit_join _ 32 16 16 p094CheckedAt32 p094CheckedAt48

private theorem p094CheckedAt64Size32 : audit (ShapeBank.check p094) 64 32 = true :=
  @audit_join _ 64 16 16 p094CheckedAt64 p094CheckedAt80

private theorem p094CheckedAt96Size32 : audit (ShapeBank.check p094) 96 32 = true :=
  @audit_join _ 96 16 16 p094CheckedAt96 p094CheckedAt112

private theorem p094CheckedAt128Size32 : audit (ShapeBank.check p094) 128 32 = true :=
  @audit_join _ 128 16 16 p094CheckedAt128 p094CheckedAt144

private theorem p094CheckedAt160Size32 : audit (ShapeBank.check p094) 160 32 = true :=
  @audit_join _ 160 16 16 p094CheckedAt160 p094CheckedAt176

private theorem p094CheckedAt192Size32 : audit (ShapeBank.check p094) 192 32 = true :=
  @audit_join _ 192 16 16 p094CheckedAt192 p094CheckedAt208

private theorem p094CheckedAt224Size32 : audit (ShapeBank.check p094) 224 32 = true :=
  @audit_join _ 224 16 16 p094CheckedAt224 p094CheckedAt240

private theorem p094CheckedAt0Size64 : audit (ShapeBank.check p094) 0 64 = true :=
  @audit_join _ 0 32 32 p094CheckedAt0Size32 p094CheckedAt32Size32

private theorem p094CheckedAt64Size64 : audit (ShapeBank.check p094) 64 64 = true :=
  @audit_join _ 64 32 32 p094CheckedAt64Size32 p094CheckedAt96Size32

private theorem p094CheckedAt128Size64 : audit (ShapeBank.check p094) 128 64 = true :=
  @audit_join _ 128 32 32 p094CheckedAt128Size32 p094CheckedAt160Size32

private theorem p094CheckedAt192Size64 : audit (ShapeBank.check p094) 192 64 = true :=
  @audit_join _ 192 32 32 p094CheckedAt192Size32 p094CheckedAt224Size32

private theorem p094CheckedAt0Size128 : audit (ShapeBank.check p094) 0 128 = true :=
  @audit_join _ 0 64 64 p094CheckedAt0Size64 p094CheckedAt64Size64

private theorem p094CheckedAt128Size128 : audit (ShapeBank.check p094) 128 128 = true :=
  @audit_join _ 128 64 64 p094CheckedAt128Size64 p094CheckedAt192Size64

private theorem p094CheckedAt0Size256 : audit (ShapeBank.check p094) 0 256 = true :=
  @audit_join _ 0 128 128 p094CheckedAt0Size128 p094CheckedAt128Size128

theorem p094Checked : ShapeBank.Valid p094 256 :=
  fun i hi => audit_at p094CheckedAt0Size256 (Nat.zero_le i) hi

end Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskReplay.ShapeTables

end

section

namespace Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskReplay.ShapeTables

set_option maxRecDepth 65536
set_option maxHeartbeats 0

private theorem p095CheckedAt0 : audit (ShapeBank.check p095) 0 16 = true := by decide +kernel

private theorem p095CheckedAt16 : audit (ShapeBank.check p095) 16 16 = true := by decide +kernel

private theorem p095CheckedAt32 : audit (ShapeBank.check p095) 32 16 = true := by decide +kernel

private theorem p095CheckedAt48 : audit (ShapeBank.check p095) 48 16 = true := by decide +kernel

private theorem p095CheckedAt64 : audit (ShapeBank.check p095) 64 16 = true := by decide +kernel

private theorem p095CheckedAt80 : audit (ShapeBank.check p095) 80 16 = true := by decide +kernel

private theorem p095CheckedAt96 : audit (ShapeBank.check p095) 96 16 = true := by decide +kernel

private theorem p095CheckedAt112 : audit (ShapeBank.check p095) 112 16 = true := by decide +kernel

private theorem p095CheckedAt128 : audit (ShapeBank.check p095) 128 16 = true := by decide +kernel

private theorem p095CheckedAt144 : audit (ShapeBank.check p095) 144 16 = true := by decide +kernel

private theorem p095CheckedAt160 : audit (ShapeBank.check p095) 160 16 = true := by decide +kernel

private theorem p095CheckedAt176 : audit (ShapeBank.check p095) 176 16 = true := by decide +kernel

private theorem p095CheckedAt192 : audit (ShapeBank.check p095) 192 16 = true := by decide +kernel

private theorem p095CheckedAt208 : audit (ShapeBank.check p095) 208 16 = true := by decide +kernel

private theorem p095CheckedAt224 : audit (ShapeBank.check p095) 224 16 = true := by decide +kernel

private theorem p095CheckedAt240 : audit (ShapeBank.check p095) 240 16 = true := by decide +kernel

private theorem p095CheckedAt0Size32 : audit (ShapeBank.check p095) 0 32 = true :=
  @audit_join _ 0 16 16 p095CheckedAt0 p095CheckedAt16

private theorem p095CheckedAt32Size32 : audit (ShapeBank.check p095) 32 32 = true :=
  @audit_join _ 32 16 16 p095CheckedAt32 p095CheckedAt48

private theorem p095CheckedAt64Size32 : audit (ShapeBank.check p095) 64 32 = true :=
  @audit_join _ 64 16 16 p095CheckedAt64 p095CheckedAt80

private theorem p095CheckedAt96Size32 : audit (ShapeBank.check p095) 96 32 = true :=
  @audit_join _ 96 16 16 p095CheckedAt96 p095CheckedAt112

private theorem p095CheckedAt128Size32 : audit (ShapeBank.check p095) 128 32 = true :=
  @audit_join _ 128 16 16 p095CheckedAt128 p095CheckedAt144

private theorem p095CheckedAt160Size32 : audit (ShapeBank.check p095) 160 32 = true :=
  @audit_join _ 160 16 16 p095CheckedAt160 p095CheckedAt176

private theorem p095CheckedAt192Size32 : audit (ShapeBank.check p095) 192 32 = true :=
  @audit_join _ 192 16 16 p095CheckedAt192 p095CheckedAt208

private theorem p095CheckedAt224Size32 : audit (ShapeBank.check p095) 224 32 = true :=
  @audit_join _ 224 16 16 p095CheckedAt224 p095CheckedAt240

private theorem p095CheckedAt0Size64 : audit (ShapeBank.check p095) 0 64 = true :=
  @audit_join _ 0 32 32 p095CheckedAt0Size32 p095CheckedAt32Size32

private theorem p095CheckedAt64Size64 : audit (ShapeBank.check p095) 64 64 = true :=
  @audit_join _ 64 32 32 p095CheckedAt64Size32 p095CheckedAt96Size32

private theorem p095CheckedAt128Size64 : audit (ShapeBank.check p095) 128 64 = true :=
  @audit_join _ 128 32 32 p095CheckedAt128Size32 p095CheckedAt160Size32

private theorem p095CheckedAt192Size64 : audit (ShapeBank.check p095) 192 64 = true :=
  @audit_join _ 192 32 32 p095CheckedAt192Size32 p095CheckedAt224Size32

private theorem p095CheckedAt0Size128 : audit (ShapeBank.check p095) 0 128 = true :=
  @audit_join _ 0 64 64 p095CheckedAt0Size64 p095CheckedAt64Size64

private theorem p095CheckedAt128Size128 : audit (ShapeBank.check p095) 128 128 = true :=
  @audit_join _ 128 64 64 p095CheckedAt128Size64 p095CheckedAt192Size64

private theorem p095CheckedAt0Size256 : audit (ShapeBank.check p095) 0 256 = true :=
  @audit_join _ 0 128 128 p095CheckedAt0Size128 p095CheckedAt128Size128

theorem p095Checked : ShapeBank.Valid p095 256 :=
  fun i hi => audit_at p095CheckedAt0Size256 (Nat.zero_le i) hi

end Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskReplay.ShapeTables

end
