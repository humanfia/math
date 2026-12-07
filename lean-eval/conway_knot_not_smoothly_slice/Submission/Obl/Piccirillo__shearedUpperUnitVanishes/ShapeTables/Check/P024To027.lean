-- Adapted from LOT o145, 15bdda61 at 15bdda615153, Submission/Obl/Piccirillo__shearedGridReducedLeeRank/ShapeTables/Check/P024To027.lean.
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskShapeBank
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.ShapeTables.Data.P024To027

section

namespace Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskReplay.ShapeTables

set_option maxRecDepth 65536
set_option maxHeartbeats 0

private theorem p024CheckedAt0 : audit (ShapeBank.check p024) 0 16 = true := by decide +kernel

private theorem p024CheckedAt16 : audit (ShapeBank.check p024) 16 16 = true := by decide +kernel

private theorem p024CheckedAt32 : audit (ShapeBank.check p024) 32 16 = true := by decide +kernel

private theorem p024CheckedAt48 : audit (ShapeBank.check p024) 48 16 = true := by decide +kernel

private theorem p024CheckedAt64 : audit (ShapeBank.check p024) 64 16 = true := by decide +kernel

private theorem p024CheckedAt80 : audit (ShapeBank.check p024) 80 16 = true := by decide +kernel

private theorem p024CheckedAt96 : audit (ShapeBank.check p024) 96 16 = true := by decide +kernel

private theorem p024CheckedAt112 : audit (ShapeBank.check p024) 112 16 = true := by decide +kernel

private theorem p024CheckedAt128 : audit (ShapeBank.check p024) 128 16 = true := by decide +kernel

private theorem p024CheckedAt144 : audit (ShapeBank.check p024) 144 16 = true := by decide +kernel

private theorem p024CheckedAt160 : audit (ShapeBank.check p024) 160 16 = true := by decide +kernel

private theorem p024CheckedAt176 : audit (ShapeBank.check p024) 176 16 = true := by decide +kernel

private theorem p024CheckedAt192 : audit (ShapeBank.check p024) 192 16 = true := by decide +kernel

private theorem p024CheckedAt208 : audit (ShapeBank.check p024) 208 16 = true := by decide +kernel

private theorem p024CheckedAt224 : audit (ShapeBank.check p024) 224 16 = true := by decide +kernel

private theorem p024CheckedAt240 : audit (ShapeBank.check p024) 240 16 = true := by decide +kernel

private theorem p024CheckedAt0Size32 : audit (ShapeBank.check p024) 0 32 = true :=
  @audit_join _ 0 16 16 p024CheckedAt0 p024CheckedAt16

private theorem p024CheckedAt32Size32 : audit (ShapeBank.check p024) 32 32 = true :=
  @audit_join _ 32 16 16 p024CheckedAt32 p024CheckedAt48

private theorem p024CheckedAt64Size32 : audit (ShapeBank.check p024) 64 32 = true :=
  @audit_join _ 64 16 16 p024CheckedAt64 p024CheckedAt80

private theorem p024CheckedAt96Size32 : audit (ShapeBank.check p024) 96 32 = true :=
  @audit_join _ 96 16 16 p024CheckedAt96 p024CheckedAt112

private theorem p024CheckedAt128Size32 : audit (ShapeBank.check p024) 128 32 = true :=
  @audit_join _ 128 16 16 p024CheckedAt128 p024CheckedAt144

private theorem p024CheckedAt160Size32 : audit (ShapeBank.check p024) 160 32 = true :=
  @audit_join _ 160 16 16 p024CheckedAt160 p024CheckedAt176

private theorem p024CheckedAt192Size32 : audit (ShapeBank.check p024) 192 32 = true :=
  @audit_join _ 192 16 16 p024CheckedAt192 p024CheckedAt208

private theorem p024CheckedAt224Size32 : audit (ShapeBank.check p024) 224 32 = true :=
  @audit_join _ 224 16 16 p024CheckedAt224 p024CheckedAt240

private theorem p024CheckedAt0Size64 : audit (ShapeBank.check p024) 0 64 = true :=
  @audit_join _ 0 32 32 p024CheckedAt0Size32 p024CheckedAt32Size32

private theorem p024CheckedAt64Size64 : audit (ShapeBank.check p024) 64 64 = true :=
  @audit_join _ 64 32 32 p024CheckedAt64Size32 p024CheckedAt96Size32

private theorem p024CheckedAt128Size64 : audit (ShapeBank.check p024) 128 64 = true :=
  @audit_join _ 128 32 32 p024CheckedAt128Size32 p024CheckedAt160Size32

private theorem p024CheckedAt192Size64 : audit (ShapeBank.check p024) 192 64 = true :=
  @audit_join _ 192 32 32 p024CheckedAt192Size32 p024CheckedAt224Size32

private theorem p024CheckedAt0Size128 : audit (ShapeBank.check p024) 0 128 = true :=
  @audit_join _ 0 64 64 p024CheckedAt0Size64 p024CheckedAt64Size64

private theorem p024CheckedAt128Size128 : audit (ShapeBank.check p024) 128 128 = true :=
  @audit_join _ 128 64 64 p024CheckedAt128Size64 p024CheckedAt192Size64

private theorem p024CheckedAt0Size256 : audit (ShapeBank.check p024) 0 256 = true :=
  @audit_join _ 0 128 128 p024CheckedAt0Size128 p024CheckedAt128Size128

theorem p024Checked : ShapeBank.Valid p024 256 :=
  fun i hi => audit_at p024CheckedAt0Size256 (Nat.zero_le i) hi

end Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskReplay.ShapeTables

end

section

namespace Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskReplay.ShapeTables

set_option maxRecDepth 65536
set_option maxHeartbeats 0

private theorem p025CheckedAt0 : audit (ShapeBank.check p025) 0 16 = true := by decide +kernel

private theorem p025CheckedAt16 : audit (ShapeBank.check p025) 16 16 = true := by decide +kernel

private theorem p025CheckedAt32 : audit (ShapeBank.check p025) 32 16 = true := by decide +kernel

private theorem p025CheckedAt48 : audit (ShapeBank.check p025) 48 16 = true := by decide +kernel

private theorem p025CheckedAt64 : audit (ShapeBank.check p025) 64 16 = true := by decide +kernel

private theorem p025CheckedAt80 : audit (ShapeBank.check p025) 80 16 = true := by decide +kernel

private theorem p025CheckedAt96 : audit (ShapeBank.check p025) 96 16 = true := by decide +kernel

private theorem p025CheckedAt112 : audit (ShapeBank.check p025) 112 16 = true := by decide +kernel

private theorem p025CheckedAt128 : audit (ShapeBank.check p025) 128 16 = true := by decide +kernel

private theorem p025CheckedAt144 : audit (ShapeBank.check p025) 144 16 = true := by decide +kernel

private theorem p025CheckedAt160 : audit (ShapeBank.check p025) 160 16 = true := by decide +kernel

private theorem p025CheckedAt176 : audit (ShapeBank.check p025) 176 16 = true := by decide +kernel

private theorem p025CheckedAt192 : audit (ShapeBank.check p025) 192 16 = true := by decide +kernel

private theorem p025CheckedAt208 : audit (ShapeBank.check p025) 208 16 = true := by decide +kernel

private theorem p025CheckedAt224 : audit (ShapeBank.check p025) 224 16 = true := by decide +kernel

private theorem p025CheckedAt240 : audit (ShapeBank.check p025) 240 16 = true := by decide +kernel

private theorem p025CheckedAt0Size32 : audit (ShapeBank.check p025) 0 32 = true :=
  @audit_join _ 0 16 16 p025CheckedAt0 p025CheckedAt16

private theorem p025CheckedAt32Size32 : audit (ShapeBank.check p025) 32 32 = true :=
  @audit_join _ 32 16 16 p025CheckedAt32 p025CheckedAt48

private theorem p025CheckedAt64Size32 : audit (ShapeBank.check p025) 64 32 = true :=
  @audit_join _ 64 16 16 p025CheckedAt64 p025CheckedAt80

private theorem p025CheckedAt96Size32 : audit (ShapeBank.check p025) 96 32 = true :=
  @audit_join _ 96 16 16 p025CheckedAt96 p025CheckedAt112

private theorem p025CheckedAt128Size32 : audit (ShapeBank.check p025) 128 32 = true :=
  @audit_join _ 128 16 16 p025CheckedAt128 p025CheckedAt144

private theorem p025CheckedAt160Size32 : audit (ShapeBank.check p025) 160 32 = true :=
  @audit_join _ 160 16 16 p025CheckedAt160 p025CheckedAt176

private theorem p025CheckedAt192Size32 : audit (ShapeBank.check p025) 192 32 = true :=
  @audit_join _ 192 16 16 p025CheckedAt192 p025CheckedAt208

private theorem p025CheckedAt224Size32 : audit (ShapeBank.check p025) 224 32 = true :=
  @audit_join _ 224 16 16 p025CheckedAt224 p025CheckedAt240

private theorem p025CheckedAt0Size64 : audit (ShapeBank.check p025) 0 64 = true :=
  @audit_join _ 0 32 32 p025CheckedAt0Size32 p025CheckedAt32Size32

private theorem p025CheckedAt64Size64 : audit (ShapeBank.check p025) 64 64 = true :=
  @audit_join _ 64 32 32 p025CheckedAt64Size32 p025CheckedAt96Size32

private theorem p025CheckedAt128Size64 : audit (ShapeBank.check p025) 128 64 = true :=
  @audit_join _ 128 32 32 p025CheckedAt128Size32 p025CheckedAt160Size32

private theorem p025CheckedAt192Size64 : audit (ShapeBank.check p025) 192 64 = true :=
  @audit_join _ 192 32 32 p025CheckedAt192Size32 p025CheckedAt224Size32

private theorem p025CheckedAt0Size128 : audit (ShapeBank.check p025) 0 128 = true :=
  @audit_join _ 0 64 64 p025CheckedAt0Size64 p025CheckedAt64Size64

private theorem p025CheckedAt128Size128 : audit (ShapeBank.check p025) 128 128 = true :=
  @audit_join _ 128 64 64 p025CheckedAt128Size64 p025CheckedAt192Size64

private theorem p025CheckedAt0Size256 : audit (ShapeBank.check p025) 0 256 = true :=
  @audit_join _ 0 128 128 p025CheckedAt0Size128 p025CheckedAt128Size128

theorem p025Checked : ShapeBank.Valid p025 256 :=
  fun i hi => audit_at p025CheckedAt0Size256 (Nat.zero_le i) hi

end Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskReplay.ShapeTables

end

section

namespace Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskReplay.ShapeTables

set_option maxRecDepth 65536
set_option maxHeartbeats 0

private theorem p026CheckedAt0 : audit (ShapeBank.check p026) 0 16 = true := by decide +kernel

private theorem p026CheckedAt16 : audit (ShapeBank.check p026) 16 16 = true := by decide +kernel

private theorem p026CheckedAt32 : audit (ShapeBank.check p026) 32 16 = true := by decide +kernel

private theorem p026CheckedAt48 : audit (ShapeBank.check p026) 48 16 = true := by decide +kernel

private theorem p026CheckedAt64 : audit (ShapeBank.check p026) 64 16 = true := by decide +kernel

private theorem p026CheckedAt80 : audit (ShapeBank.check p026) 80 16 = true := by decide +kernel

private theorem p026CheckedAt96 : audit (ShapeBank.check p026) 96 16 = true := by decide +kernel

private theorem p026CheckedAt112 : audit (ShapeBank.check p026) 112 16 = true := by decide +kernel

private theorem p026CheckedAt128 : audit (ShapeBank.check p026) 128 16 = true := by decide +kernel

private theorem p026CheckedAt144 : audit (ShapeBank.check p026) 144 16 = true := by decide +kernel

private theorem p026CheckedAt160 : audit (ShapeBank.check p026) 160 16 = true := by decide +kernel

private theorem p026CheckedAt176 : audit (ShapeBank.check p026) 176 16 = true := by decide +kernel

private theorem p026CheckedAt192 : audit (ShapeBank.check p026) 192 16 = true := by decide +kernel

private theorem p026CheckedAt208 : audit (ShapeBank.check p026) 208 16 = true := by decide +kernel

private theorem p026CheckedAt224 : audit (ShapeBank.check p026) 224 16 = true := by decide +kernel

private theorem p026CheckedAt240 : audit (ShapeBank.check p026) 240 16 = true := by decide +kernel

private theorem p026CheckedAt0Size32 : audit (ShapeBank.check p026) 0 32 = true :=
  @audit_join _ 0 16 16 p026CheckedAt0 p026CheckedAt16

private theorem p026CheckedAt32Size32 : audit (ShapeBank.check p026) 32 32 = true :=
  @audit_join _ 32 16 16 p026CheckedAt32 p026CheckedAt48

private theorem p026CheckedAt64Size32 : audit (ShapeBank.check p026) 64 32 = true :=
  @audit_join _ 64 16 16 p026CheckedAt64 p026CheckedAt80

private theorem p026CheckedAt96Size32 : audit (ShapeBank.check p026) 96 32 = true :=
  @audit_join _ 96 16 16 p026CheckedAt96 p026CheckedAt112

private theorem p026CheckedAt128Size32 : audit (ShapeBank.check p026) 128 32 = true :=
  @audit_join _ 128 16 16 p026CheckedAt128 p026CheckedAt144

private theorem p026CheckedAt160Size32 : audit (ShapeBank.check p026) 160 32 = true :=
  @audit_join _ 160 16 16 p026CheckedAt160 p026CheckedAt176

private theorem p026CheckedAt192Size32 : audit (ShapeBank.check p026) 192 32 = true :=
  @audit_join _ 192 16 16 p026CheckedAt192 p026CheckedAt208

private theorem p026CheckedAt224Size32 : audit (ShapeBank.check p026) 224 32 = true :=
  @audit_join _ 224 16 16 p026CheckedAt224 p026CheckedAt240

private theorem p026CheckedAt0Size64 : audit (ShapeBank.check p026) 0 64 = true :=
  @audit_join _ 0 32 32 p026CheckedAt0Size32 p026CheckedAt32Size32

private theorem p026CheckedAt64Size64 : audit (ShapeBank.check p026) 64 64 = true :=
  @audit_join _ 64 32 32 p026CheckedAt64Size32 p026CheckedAt96Size32

private theorem p026CheckedAt128Size64 : audit (ShapeBank.check p026) 128 64 = true :=
  @audit_join _ 128 32 32 p026CheckedAt128Size32 p026CheckedAt160Size32

private theorem p026CheckedAt192Size64 : audit (ShapeBank.check p026) 192 64 = true :=
  @audit_join _ 192 32 32 p026CheckedAt192Size32 p026CheckedAt224Size32

private theorem p026CheckedAt0Size128 : audit (ShapeBank.check p026) 0 128 = true :=
  @audit_join _ 0 64 64 p026CheckedAt0Size64 p026CheckedAt64Size64

private theorem p026CheckedAt128Size128 : audit (ShapeBank.check p026) 128 128 = true :=
  @audit_join _ 128 64 64 p026CheckedAt128Size64 p026CheckedAt192Size64

private theorem p026CheckedAt0Size256 : audit (ShapeBank.check p026) 0 256 = true :=
  @audit_join _ 0 128 128 p026CheckedAt0Size128 p026CheckedAt128Size128

theorem p026Checked : ShapeBank.Valid p026 256 :=
  fun i hi => audit_at p026CheckedAt0Size256 (Nat.zero_le i) hi

end Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskReplay.ShapeTables

end

section

namespace Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskReplay.ShapeTables

set_option maxRecDepth 65536
set_option maxHeartbeats 0

private theorem p027CheckedAt0 : audit (ShapeBank.check p027) 0 16 = true := by decide +kernel

private theorem p027CheckedAt16 : audit (ShapeBank.check p027) 16 16 = true := by decide +kernel

private theorem p027CheckedAt32 : audit (ShapeBank.check p027) 32 16 = true := by decide +kernel

private theorem p027CheckedAt48 : audit (ShapeBank.check p027) 48 16 = true := by decide +kernel

private theorem p027CheckedAt64 : audit (ShapeBank.check p027) 64 16 = true := by decide +kernel

private theorem p027CheckedAt80 : audit (ShapeBank.check p027) 80 16 = true := by decide +kernel

private theorem p027CheckedAt96 : audit (ShapeBank.check p027) 96 16 = true := by decide +kernel

private theorem p027CheckedAt112 : audit (ShapeBank.check p027) 112 16 = true := by decide +kernel

private theorem p027CheckedAt128 : audit (ShapeBank.check p027) 128 16 = true := by decide +kernel

private theorem p027CheckedAt144 : audit (ShapeBank.check p027) 144 16 = true := by decide +kernel

private theorem p027CheckedAt160 : audit (ShapeBank.check p027) 160 16 = true := by decide +kernel

private theorem p027CheckedAt176 : audit (ShapeBank.check p027) 176 16 = true := by decide +kernel

private theorem p027CheckedAt192 : audit (ShapeBank.check p027) 192 16 = true := by decide +kernel

private theorem p027CheckedAt208 : audit (ShapeBank.check p027) 208 16 = true := by decide +kernel

private theorem p027CheckedAt224 : audit (ShapeBank.check p027) 224 16 = true := by decide +kernel

private theorem p027CheckedAt240 : audit (ShapeBank.check p027) 240 16 = true := by decide +kernel

private theorem p027CheckedAt0Size32 : audit (ShapeBank.check p027) 0 32 = true :=
  @audit_join _ 0 16 16 p027CheckedAt0 p027CheckedAt16

private theorem p027CheckedAt32Size32 : audit (ShapeBank.check p027) 32 32 = true :=
  @audit_join _ 32 16 16 p027CheckedAt32 p027CheckedAt48

private theorem p027CheckedAt64Size32 : audit (ShapeBank.check p027) 64 32 = true :=
  @audit_join _ 64 16 16 p027CheckedAt64 p027CheckedAt80

private theorem p027CheckedAt96Size32 : audit (ShapeBank.check p027) 96 32 = true :=
  @audit_join _ 96 16 16 p027CheckedAt96 p027CheckedAt112

private theorem p027CheckedAt128Size32 : audit (ShapeBank.check p027) 128 32 = true :=
  @audit_join _ 128 16 16 p027CheckedAt128 p027CheckedAt144

private theorem p027CheckedAt160Size32 : audit (ShapeBank.check p027) 160 32 = true :=
  @audit_join _ 160 16 16 p027CheckedAt160 p027CheckedAt176

private theorem p027CheckedAt192Size32 : audit (ShapeBank.check p027) 192 32 = true :=
  @audit_join _ 192 16 16 p027CheckedAt192 p027CheckedAt208

private theorem p027CheckedAt224Size32 : audit (ShapeBank.check p027) 224 32 = true :=
  @audit_join _ 224 16 16 p027CheckedAt224 p027CheckedAt240

private theorem p027CheckedAt0Size64 : audit (ShapeBank.check p027) 0 64 = true :=
  @audit_join _ 0 32 32 p027CheckedAt0Size32 p027CheckedAt32Size32

private theorem p027CheckedAt64Size64 : audit (ShapeBank.check p027) 64 64 = true :=
  @audit_join _ 64 32 32 p027CheckedAt64Size32 p027CheckedAt96Size32

private theorem p027CheckedAt128Size64 : audit (ShapeBank.check p027) 128 64 = true :=
  @audit_join _ 128 32 32 p027CheckedAt128Size32 p027CheckedAt160Size32

private theorem p027CheckedAt192Size64 : audit (ShapeBank.check p027) 192 64 = true :=
  @audit_join _ 192 32 32 p027CheckedAt192Size32 p027CheckedAt224Size32

private theorem p027CheckedAt0Size128 : audit (ShapeBank.check p027) 0 128 = true :=
  @audit_join _ 0 64 64 p027CheckedAt0Size64 p027CheckedAt64Size64

private theorem p027CheckedAt128Size128 : audit (ShapeBank.check p027) 128 128 = true :=
  @audit_join _ 128 64 64 p027CheckedAt128Size64 p027CheckedAt192Size64

private theorem p027CheckedAt0Size256 : audit (ShapeBank.check p027) 0 256 = true :=
  @audit_join _ 0 128 128 p027CheckedAt0Size128 p027CheckedAt128Size128

theorem p027Checked : ShapeBank.Valid p027 256 :=
  fun i hi => audit_at p027CheckedAt0Size256 (Nat.zero_le i) hi

end Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskReplay.ShapeTables

end
