-- Adapted from LOT o145, 15bdda61 at 15bdda615153, Submission/Obl/Piccirillo__shearedGridReducedLeeRank/ShapeTables/Check/P132To135.lean.
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskShapeBank
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.ShapeTables.Data.P132To135

section

namespace Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskReplay.ShapeTables

set_option maxRecDepth 65536
set_option maxHeartbeats 0

private theorem p132CheckedAt0 : audit (ShapeBank.check p132) 0 16 = true := by decide +kernel

private theorem p132CheckedAt16 : audit (ShapeBank.check p132) 16 16 = true := by decide +kernel

private theorem p132CheckedAt32 : audit (ShapeBank.check p132) 32 16 = true := by decide +kernel

private theorem p132CheckedAt48 : audit (ShapeBank.check p132) 48 16 = true := by decide +kernel

private theorem p132CheckedAt64 : audit (ShapeBank.check p132) 64 16 = true := by decide +kernel

private theorem p132CheckedAt80 : audit (ShapeBank.check p132) 80 16 = true := by decide +kernel

private theorem p132CheckedAt96 : audit (ShapeBank.check p132) 96 16 = true := by decide +kernel

private theorem p132CheckedAt112 : audit (ShapeBank.check p132) 112 16 = true := by decide +kernel

private theorem p132CheckedAt128 : audit (ShapeBank.check p132) 128 16 = true := by decide +kernel

private theorem p132CheckedAt144 : audit (ShapeBank.check p132) 144 16 = true := by decide +kernel

private theorem p132CheckedAt160 : audit (ShapeBank.check p132) 160 16 = true := by decide +kernel

private theorem p132CheckedAt176 : audit (ShapeBank.check p132) 176 16 = true := by decide +kernel

private theorem p132CheckedAt192 : audit (ShapeBank.check p132) 192 16 = true := by decide +kernel

private theorem p132CheckedAt208 : audit (ShapeBank.check p132) 208 16 = true := by decide +kernel

private theorem p132CheckedAt224 : audit (ShapeBank.check p132) 224 16 = true := by decide +kernel

private theorem p132CheckedAt240 : audit (ShapeBank.check p132) 240 16 = true := by decide +kernel

private theorem p132CheckedAt0Size32 : audit (ShapeBank.check p132) 0 32 = true :=
  @audit_join _ 0 16 16 p132CheckedAt0 p132CheckedAt16

private theorem p132CheckedAt32Size32 : audit (ShapeBank.check p132) 32 32 = true :=
  @audit_join _ 32 16 16 p132CheckedAt32 p132CheckedAt48

private theorem p132CheckedAt64Size32 : audit (ShapeBank.check p132) 64 32 = true :=
  @audit_join _ 64 16 16 p132CheckedAt64 p132CheckedAt80

private theorem p132CheckedAt96Size32 : audit (ShapeBank.check p132) 96 32 = true :=
  @audit_join _ 96 16 16 p132CheckedAt96 p132CheckedAt112

private theorem p132CheckedAt128Size32 : audit (ShapeBank.check p132) 128 32 = true :=
  @audit_join _ 128 16 16 p132CheckedAt128 p132CheckedAt144

private theorem p132CheckedAt160Size32 : audit (ShapeBank.check p132) 160 32 = true :=
  @audit_join _ 160 16 16 p132CheckedAt160 p132CheckedAt176

private theorem p132CheckedAt192Size32 : audit (ShapeBank.check p132) 192 32 = true :=
  @audit_join _ 192 16 16 p132CheckedAt192 p132CheckedAt208

private theorem p132CheckedAt224Size32 : audit (ShapeBank.check p132) 224 32 = true :=
  @audit_join _ 224 16 16 p132CheckedAt224 p132CheckedAt240

private theorem p132CheckedAt0Size64 : audit (ShapeBank.check p132) 0 64 = true :=
  @audit_join _ 0 32 32 p132CheckedAt0Size32 p132CheckedAt32Size32

private theorem p132CheckedAt64Size64 : audit (ShapeBank.check p132) 64 64 = true :=
  @audit_join _ 64 32 32 p132CheckedAt64Size32 p132CheckedAt96Size32

private theorem p132CheckedAt128Size64 : audit (ShapeBank.check p132) 128 64 = true :=
  @audit_join _ 128 32 32 p132CheckedAt128Size32 p132CheckedAt160Size32

private theorem p132CheckedAt192Size64 : audit (ShapeBank.check p132) 192 64 = true :=
  @audit_join _ 192 32 32 p132CheckedAt192Size32 p132CheckedAt224Size32

private theorem p132CheckedAt0Size128 : audit (ShapeBank.check p132) 0 128 = true :=
  @audit_join _ 0 64 64 p132CheckedAt0Size64 p132CheckedAt64Size64

private theorem p132CheckedAt128Size128 : audit (ShapeBank.check p132) 128 128 = true :=
  @audit_join _ 128 64 64 p132CheckedAt128Size64 p132CheckedAt192Size64

private theorem p132CheckedAt0Size256 : audit (ShapeBank.check p132) 0 256 = true :=
  @audit_join _ 0 128 128 p132CheckedAt0Size128 p132CheckedAt128Size128

theorem p132Checked : ShapeBank.Valid p132 256 :=
  fun i hi => audit_at p132CheckedAt0Size256 (Nat.zero_le i) hi

end Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskReplay.ShapeTables

end

section

namespace Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskReplay.ShapeTables

set_option maxRecDepth 65536
set_option maxHeartbeats 0

private theorem p133CheckedAt0 : audit (ShapeBank.check p133) 0 16 = true := by decide +kernel

private theorem p133CheckedAt16 : audit (ShapeBank.check p133) 16 16 = true := by decide +kernel

private theorem p133CheckedAt32 : audit (ShapeBank.check p133) 32 16 = true := by decide +kernel

private theorem p133CheckedAt48 : audit (ShapeBank.check p133) 48 16 = true := by decide +kernel

private theorem p133CheckedAt64 : audit (ShapeBank.check p133) 64 16 = true := by decide +kernel

private theorem p133CheckedAt80 : audit (ShapeBank.check p133) 80 16 = true := by decide +kernel

private theorem p133CheckedAt96 : audit (ShapeBank.check p133) 96 16 = true := by decide +kernel

private theorem p133CheckedAt112 : audit (ShapeBank.check p133) 112 16 = true := by decide +kernel

private theorem p133CheckedAt128 : audit (ShapeBank.check p133) 128 16 = true := by decide +kernel

private theorem p133CheckedAt144 : audit (ShapeBank.check p133) 144 16 = true := by decide +kernel

private theorem p133CheckedAt160 : audit (ShapeBank.check p133) 160 16 = true := by decide +kernel

private theorem p133CheckedAt176 : audit (ShapeBank.check p133) 176 16 = true := by decide +kernel

private theorem p133CheckedAt192 : audit (ShapeBank.check p133) 192 16 = true := by decide +kernel

private theorem p133CheckedAt208 : audit (ShapeBank.check p133) 208 16 = true := by decide +kernel

private theorem p133CheckedAt224 : audit (ShapeBank.check p133) 224 16 = true := by decide +kernel

private theorem p133CheckedAt240 : audit (ShapeBank.check p133) 240 16 = true := by decide +kernel

private theorem p133CheckedAt0Size32 : audit (ShapeBank.check p133) 0 32 = true :=
  @audit_join _ 0 16 16 p133CheckedAt0 p133CheckedAt16

private theorem p133CheckedAt32Size32 : audit (ShapeBank.check p133) 32 32 = true :=
  @audit_join _ 32 16 16 p133CheckedAt32 p133CheckedAt48

private theorem p133CheckedAt64Size32 : audit (ShapeBank.check p133) 64 32 = true :=
  @audit_join _ 64 16 16 p133CheckedAt64 p133CheckedAt80

private theorem p133CheckedAt96Size32 : audit (ShapeBank.check p133) 96 32 = true :=
  @audit_join _ 96 16 16 p133CheckedAt96 p133CheckedAt112

private theorem p133CheckedAt128Size32 : audit (ShapeBank.check p133) 128 32 = true :=
  @audit_join _ 128 16 16 p133CheckedAt128 p133CheckedAt144

private theorem p133CheckedAt160Size32 : audit (ShapeBank.check p133) 160 32 = true :=
  @audit_join _ 160 16 16 p133CheckedAt160 p133CheckedAt176

private theorem p133CheckedAt192Size32 : audit (ShapeBank.check p133) 192 32 = true :=
  @audit_join _ 192 16 16 p133CheckedAt192 p133CheckedAt208

private theorem p133CheckedAt224Size32 : audit (ShapeBank.check p133) 224 32 = true :=
  @audit_join _ 224 16 16 p133CheckedAt224 p133CheckedAt240

private theorem p133CheckedAt0Size64 : audit (ShapeBank.check p133) 0 64 = true :=
  @audit_join _ 0 32 32 p133CheckedAt0Size32 p133CheckedAt32Size32

private theorem p133CheckedAt64Size64 : audit (ShapeBank.check p133) 64 64 = true :=
  @audit_join _ 64 32 32 p133CheckedAt64Size32 p133CheckedAt96Size32

private theorem p133CheckedAt128Size64 : audit (ShapeBank.check p133) 128 64 = true :=
  @audit_join _ 128 32 32 p133CheckedAt128Size32 p133CheckedAt160Size32

private theorem p133CheckedAt192Size64 : audit (ShapeBank.check p133) 192 64 = true :=
  @audit_join _ 192 32 32 p133CheckedAt192Size32 p133CheckedAt224Size32

private theorem p133CheckedAt0Size128 : audit (ShapeBank.check p133) 0 128 = true :=
  @audit_join _ 0 64 64 p133CheckedAt0Size64 p133CheckedAt64Size64

private theorem p133CheckedAt128Size128 : audit (ShapeBank.check p133) 128 128 = true :=
  @audit_join _ 128 64 64 p133CheckedAt128Size64 p133CheckedAt192Size64

private theorem p133CheckedAt0Size256 : audit (ShapeBank.check p133) 0 256 = true :=
  @audit_join _ 0 128 128 p133CheckedAt0Size128 p133CheckedAt128Size128

theorem p133Checked : ShapeBank.Valid p133 256 :=
  fun i hi => audit_at p133CheckedAt0Size256 (Nat.zero_le i) hi

end Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskReplay.ShapeTables

end

section

namespace Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskReplay.ShapeTables

set_option maxRecDepth 65536
set_option maxHeartbeats 0

private theorem p134CheckedAt0 : audit (ShapeBank.check p134) 0 16 = true := by decide +kernel

private theorem p134CheckedAt16 : audit (ShapeBank.check p134) 16 16 = true := by decide +kernel

private theorem p134CheckedAt32 : audit (ShapeBank.check p134) 32 16 = true := by decide +kernel

private theorem p134CheckedAt48 : audit (ShapeBank.check p134) 48 16 = true := by decide +kernel

private theorem p134CheckedAt64 : audit (ShapeBank.check p134) 64 16 = true := by decide +kernel

private theorem p134CheckedAt80 : audit (ShapeBank.check p134) 80 16 = true := by decide +kernel

private theorem p134CheckedAt96 : audit (ShapeBank.check p134) 96 16 = true := by decide +kernel

private theorem p134CheckedAt112 : audit (ShapeBank.check p134) 112 16 = true := by decide +kernel

private theorem p134CheckedAt128 : audit (ShapeBank.check p134) 128 16 = true := by decide +kernel

private theorem p134CheckedAt144 : audit (ShapeBank.check p134) 144 16 = true := by decide +kernel

private theorem p134CheckedAt160 : audit (ShapeBank.check p134) 160 16 = true := by decide +kernel

private theorem p134CheckedAt176 : audit (ShapeBank.check p134) 176 16 = true := by decide +kernel

private theorem p134CheckedAt192 : audit (ShapeBank.check p134) 192 16 = true := by decide +kernel

private theorem p134CheckedAt208 : audit (ShapeBank.check p134) 208 16 = true := by decide +kernel

private theorem p134CheckedAt224 : audit (ShapeBank.check p134) 224 16 = true := by decide +kernel

private theorem p134CheckedAt240 : audit (ShapeBank.check p134) 240 16 = true := by decide +kernel

private theorem p134CheckedAt0Size32 : audit (ShapeBank.check p134) 0 32 = true :=
  @audit_join _ 0 16 16 p134CheckedAt0 p134CheckedAt16

private theorem p134CheckedAt32Size32 : audit (ShapeBank.check p134) 32 32 = true :=
  @audit_join _ 32 16 16 p134CheckedAt32 p134CheckedAt48

private theorem p134CheckedAt64Size32 : audit (ShapeBank.check p134) 64 32 = true :=
  @audit_join _ 64 16 16 p134CheckedAt64 p134CheckedAt80

private theorem p134CheckedAt96Size32 : audit (ShapeBank.check p134) 96 32 = true :=
  @audit_join _ 96 16 16 p134CheckedAt96 p134CheckedAt112

private theorem p134CheckedAt128Size32 : audit (ShapeBank.check p134) 128 32 = true :=
  @audit_join _ 128 16 16 p134CheckedAt128 p134CheckedAt144

private theorem p134CheckedAt160Size32 : audit (ShapeBank.check p134) 160 32 = true :=
  @audit_join _ 160 16 16 p134CheckedAt160 p134CheckedAt176

private theorem p134CheckedAt192Size32 : audit (ShapeBank.check p134) 192 32 = true :=
  @audit_join _ 192 16 16 p134CheckedAt192 p134CheckedAt208

private theorem p134CheckedAt224Size32 : audit (ShapeBank.check p134) 224 32 = true :=
  @audit_join _ 224 16 16 p134CheckedAt224 p134CheckedAt240

private theorem p134CheckedAt0Size64 : audit (ShapeBank.check p134) 0 64 = true :=
  @audit_join _ 0 32 32 p134CheckedAt0Size32 p134CheckedAt32Size32

private theorem p134CheckedAt64Size64 : audit (ShapeBank.check p134) 64 64 = true :=
  @audit_join _ 64 32 32 p134CheckedAt64Size32 p134CheckedAt96Size32

private theorem p134CheckedAt128Size64 : audit (ShapeBank.check p134) 128 64 = true :=
  @audit_join _ 128 32 32 p134CheckedAt128Size32 p134CheckedAt160Size32

private theorem p134CheckedAt192Size64 : audit (ShapeBank.check p134) 192 64 = true :=
  @audit_join _ 192 32 32 p134CheckedAt192Size32 p134CheckedAt224Size32

private theorem p134CheckedAt0Size128 : audit (ShapeBank.check p134) 0 128 = true :=
  @audit_join _ 0 64 64 p134CheckedAt0Size64 p134CheckedAt64Size64

private theorem p134CheckedAt128Size128 : audit (ShapeBank.check p134) 128 128 = true :=
  @audit_join _ 128 64 64 p134CheckedAt128Size64 p134CheckedAt192Size64

private theorem p134CheckedAt0Size256 : audit (ShapeBank.check p134) 0 256 = true :=
  @audit_join _ 0 128 128 p134CheckedAt0Size128 p134CheckedAt128Size128

theorem p134Checked : ShapeBank.Valid p134 256 :=
  fun i hi => audit_at p134CheckedAt0Size256 (Nat.zero_le i) hi

end Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskReplay.ShapeTables

end

section

namespace Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskReplay.ShapeTables

set_option maxRecDepth 65536
set_option maxHeartbeats 0

private theorem p135CheckedAt0 : audit (ShapeBank.check p135) 0 16 = true := by decide +kernel

private theorem p135CheckedAt16 : audit (ShapeBank.check p135) 16 16 = true := by decide +kernel

private theorem p135CheckedAt32 : audit (ShapeBank.check p135) 32 16 = true := by decide +kernel

private theorem p135CheckedAt48 : audit (ShapeBank.check p135) 48 16 = true := by decide +kernel

private theorem p135CheckedAt64 : audit (ShapeBank.check p135) 64 16 = true := by decide +kernel

private theorem p135CheckedAt80 : audit (ShapeBank.check p135) 80 16 = true := by decide +kernel

private theorem p135CheckedAt96 : audit (ShapeBank.check p135) 96 16 = true := by decide +kernel

private theorem p135CheckedAt112 : audit (ShapeBank.check p135) 112 16 = true := by decide +kernel

private theorem p135CheckedAt128 : audit (ShapeBank.check p135) 128 16 = true := by decide +kernel

private theorem p135CheckedAt144 : audit (ShapeBank.check p135) 144 16 = true := by decide +kernel

private theorem p135CheckedAt160 : audit (ShapeBank.check p135) 160 16 = true := by decide +kernel

private theorem p135CheckedAt176 : audit (ShapeBank.check p135) 176 16 = true := by decide +kernel

private theorem p135CheckedAt192 : audit (ShapeBank.check p135) 192 16 = true := by decide +kernel

private theorem p135CheckedAt208 : audit (ShapeBank.check p135) 208 16 = true := by decide +kernel

private theorem p135CheckedAt224 : audit (ShapeBank.check p135) 224 16 = true := by decide +kernel

private theorem p135CheckedAt240 : audit (ShapeBank.check p135) 240 16 = true := by decide +kernel

private theorem p135CheckedAt0Size32 : audit (ShapeBank.check p135) 0 32 = true :=
  @audit_join _ 0 16 16 p135CheckedAt0 p135CheckedAt16

private theorem p135CheckedAt32Size32 : audit (ShapeBank.check p135) 32 32 = true :=
  @audit_join _ 32 16 16 p135CheckedAt32 p135CheckedAt48

private theorem p135CheckedAt64Size32 : audit (ShapeBank.check p135) 64 32 = true :=
  @audit_join _ 64 16 16 p135CheckedAt64 p135CheckedAt80

private theorem p135CheckedAt96Size32 : audit (ShapeBank.check p135) 96 32 = true :=
  @audit_join _ 96 16 16 p135CheckedAt96 p135CheckedAt112

private theorem p135CheckedAt128Size32 : audit (ShapeBank.check p135) 128 32 = true :=
  @audit_join _ 128 16 16 p135CheckedAt128 p135CheckedAt144

private theorem p135CheckedAt160Size32 : audit (ShapeBank.check p135) 160 32 = true :=
  @audit_join _ 160 16 16 p135CheckedAt160 p135CheckedAt176

private theorem p135CheckedAt192Size32 : audit (ShapeBank.check p135) 192 32 = true :=
  @audit_join _ 192 16 16 p135CheckedAt192 p135CheckedAt208

private theorem p135CheckedAt224Size32 : audit (ShapeBank.check p135) 224 32 = true :=
  @audit_join _ 224 16 16 p135CheckedAt224 p135CheckedAt240

private theorem p135CheckedAt0Size64 : audit (ShapeBank.check p135) 0 64 = true :=
  @audit_join _ 0 32 32 p135CheckedAt0Size32 p135CheckedAt32Size32

private theorem p135CheckedAt64Size64 : audit (ShapeBank.check p135) 64 64 = true :=
  @audit_join _ 64 32 32 p135CheckedAt64Size32 p135CheckedAt96Size32

private theorem p135CheckedAt128Size64 : audit (ShapeBank.check p135) 128 64 = true :=
  @audit_join _ 128 32 32 p135CheckedAt128Size32 p135CheckedAt160Size32

private theorem p135CheckedAt192Size64 : audit (ShapeBank.check p135) 192 64 = true :=
  @audit_join _ 192 32 32 p135CheckedAt192Size32 p135CheckedAt224Size32

private theorem p135CheckedAt0Size128 : audit (ShapeBank.check p135) 0 128 = true :=
  @audit_join _ 0 64 64 p135CheckedAt0Size64 p135CheckedAt64Size64

private theorem p135CheckedAt128Size128 : audit (ShapeBank.check p135) 128 128 = true :=
  @audit_join _ 128 64 64 p135CheckedAt128Size64 p135CheckedAt192Size64

private theorem p135CheckedAt0Size256 : audit (ShapeBank.check p135) 0 256 = true :=
  @audit_join _ 0 128 128 p135CheckedAt0Size128 p135CheckedAt128Size128

theorem p135Checked : ShapeBank.Valid p135 256 :=
  fun i hi => audit_at p135CheckedAt0Size256 (Nat.zero_le i) hi

end Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskReplay.ShapeTables

end
