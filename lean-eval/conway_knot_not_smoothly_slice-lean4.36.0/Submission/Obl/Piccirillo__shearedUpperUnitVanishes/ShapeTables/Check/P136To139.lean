-- Adapted from LOT o145, 15bdda61 at 15bdda615153, Submission/Obl/Piccirillo__shearedGridReducedLeeRank/ShapeTables/Check/P136To139.lean.
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskShapeBank
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.ShapeTables.Data.P136To139

section

namespace Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskReplay.ShapeTables

set_option maxRecDepth 65536
set_option maxHeartbeats 0

private theorem p136CheckedAt0 : audit (ShapeBank.check p136) 0 16 = true := by decide +kernel

private theorem p136CheckedAt16 : audit (ShapeBank.check p136) 16 16 = true := by decide +kernel

private theorem p136CheckedAt32 : audit (ShapeBank.check p136) 32 16 = true := by decide +kernel

private theorem p136CheckedAt48 : audit (ShapeBank.check p136) 48 16 = true := by decide +kernel

private theorem p136CheckedAt64 : audit (ShapeBank.check p136) 64 16 = true := by decide +kernel

private theorem p136CheckedAt80 : audit (ShapeBank.check p136) 80 16 = true := by decide +kernel

private theorem p136CheckedAt96 : audit (ShapeBank.check p136) 96 16 = true := by decide +kernel

private theorem p136CheckedAt112 : audit (ShapeBank.check p136) 112 16 = true := by decide +kernel

private theorem p136CheckedAt128 : audit (ShapeBank.check p136) 128 16 = true := by decide +kernel

private theorem p136CheckedAt144 : audit (ShapeBank.check p136) 144 16 = true := by decide +kernel

private theorem p136CheckedAt160 : audit (ShapeBank.check p136) 160 16 = true := by decide +kernel

private theorem p136CheckedAt176 : audit (ShapeBank.check p136) 176 16 = true := by decide +kernel

private theorem p136CheckedAt192 : audit (ShapeBank.check p136) 192 16 = true := by decide +kernel

private theorem p136CheckedAt208 : audit (ShapeBank.check p136) 208 16 = true := by decide +kernel

private theorem p136CheckedAt224 : audit (ShapeBank.check p136) 224 16 = true := by decide +kernel

private theorem p136CheckedAt240 : audit (ShapeBank.check p136) 240 16 = true := by decide +kernel

private theorem p136CheckedAt0Size32 : audit (ShapeBank.check p136) 0 32 = true :=
  @audit_join _ 0 16 16 p136CheckedAt0 p136CheckedAt16

private theorem p136CheckedAt32Size32 : audit (ShapeBank.check p136) 32 32 = true :=
  @audit_join _ 32 16 16 p136CheckedAt32 p136CheckedAt48

private theorem p136CheckedAt64Size32 : audit (ShapeBank.check p136) 64 32 = true :=
  @audit_join _ 64 16 16 p136CheckedAt64 p136CheckedAt80

private theorem p136CheckedAt96Size32 : audit (ShapeBank.check p136) 96 32 = true :=
  @audit_join _ 96 16 16 p136CheckedAt96 p136CheckedAt112

private theorem p136CheckedAt128Size32 : audit (ShapeBank.check p136) 128 32 = true :=
  @audit_join _ 128 16 16 p136CheckedAt128 p136CheckedAt144

private theorem p136CheckedAt160Size32 : audit (ShapeBank.check p136) 160 32 = true :=
  @audit_join _ 160 16 16 p136CheckedAt160 p136CheckedAt176

private theorem p136CheckedAt192Size32 : audit (ShapeBank.check p136) 192 32 = true :=
  @audit_join _ 192 16 16 p136CheckedAt192 p136CheckedAt208

private theorem p136CheckedAt224Size32 : audit (ShapeBank.check p136) 224 32 = true :=
  @audit_join _ 224 16 16 p136CheckedAt224 p136CheckedAt240

private theorem p136CheckedAt0Size64 : audit (ShapeBank.check p136) 0 64 = true :=
  @audit_join _ 0 32 32 p136CheckedAt0Size32 p136CheckedAt32Size32

private theorem p136CheckedAt64Size64 : audit (ShapeBank.check p136) 64 64 = true :=
  @audit_join _ 64 32 32 p136CheckedAt64Size32 p136CheckedAt96Size32

private theorem p136CheckedAt128Size64 : audit (ShapeBank.check p136) 128 64 = true :=
  @audit_join _ 128 32 32 p136CheckedAt128Size32 p136CheckedAt160Size32

private theorem p136CheckedAt192Size64 : audit (ShapeBank.check p136) 192 64 = true :=
  @audit_join _ 192 32 32 p136CheckedAt192Size32 p136CheckedAt224Size32

private theorem p136CheckedAt0Size128 : audit (ShapeBank.check p136) 0 128 = true :=
  @audit_join _ 0 64 64 p136CheckedAt0Size64 p136CheckedAt64Size64

private theorem p136CheckedAt128Size128 : audit (ShapeBank.check p136) 128 128 = true :=
  @audit_join _ 128 64 64 p136CheckedAt128Size64 p136CheckedAt192Size64

private theorem p136CheckedAt0Size256 : audit (ShapeBank.check p136) 0 256 = true :=
  @audit_join _ 0 128 128 p136CheckedAt0Size128 p136CheckedAt128Size128

theorem p136Checked : ShapeBank.Valid p136 256 :=
  fun i hi => audit_at p136CheckedAt0Size256 (Nat.zero_le i) hi

end Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskReplay.ShapeTables

end

section

namespace Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskReplay.ShapeTables

set_option maxRecDepth 65536
set_option maxHeartbeats 0

private theorem p137CheckedAt0 : audit (ShapeBank.check p137) 0 16 = true := by decide +kernel

private theorem p137CheckedAt16 : audit (ShapeBank.check p137) 16 16 = true := by decide +kernel

private theorem p137CheckedAt32 : audit (ShapeBank.check p137) 32 16 = true := by decide +kernel

private theorem p137CheckedAt48 : audit (ShapeBank.check p137) 48 16 = true := by decide +kernel

private theorem p137CheckedAt64 : audit (ShapeBank.check p137) 64 16 = true := by decide +kernel

private theorem p137CheckedAt80 : audit (ShapeBank.check p137) 80 16 = true := by decide +kernel

private theorem p137CheckedAt96 : audit (ShapeBank.check p137) 96 16 = true := by decide +kernel

private theorem p137CheckedAt112 : audit (ShapeBank.check p137) 112 16 = true := by decide +kernel

private theorem p137CheckedAt128 : audit (ShapeBank.check p137) 128 16 = true := by decide +kernel

private theorem p137CheckedAt144 : audit (ShapeBank.check p137) 144 16 = true := by decide +kernel

private theorem p137CheckedAt160 : audit (ShapeBank.check p137) 160 16 = true := by decide +kernel

private theorem p137CheckedAt176 : audit (ShapeBank.check p137) 176 16 = true := by decide +kernel

private theorem p137CheckedAt192 : audit (ShapeBank.check p137) 192 16 = true := by decide +kernel

private theorem p137CheckedAt208 : audit (ShapeBank.check p137) 208 16 = true := by decide +kernel

private theorem p137CheckedAt224 : audit (ShapeBank.check p137) 224 16 = true := by decide +kernel

private theorem p137CheckedAt240 : audit (ShapeBank.check p137) 240 16 = true := by decide +kernel

private theorem p137CheckedAt0Size32 : audit (ShapeBank.check p137) 0 32 = true :=
  @audit_join _ 0 16 16 p137CheckedAt0 p137CheckedAt16

private theorem p137CheckedAt32Size32 : audit (ShapeBank.check p137) 32 32 = true :=
  @audit_join _ 32 16 16 p137CheckedAt32 p137CheckedAt48

private theorem p137CheckedAt64Size32 : audit (ShapeBank.check p137) 64 32 = true :=
  @audit_join _ 64 16 16 p137CheckedAt64 p137CheckedAt80

private theorem p137CheckedAt96Size32 : audit (ShapeBank.check p137) 96 32 = true :=
  @audit_join _ 96 16 16 p137CheckedAt96 p137CheckedAt112

private theorem p137CheckedAt128Size32 : audit (ShapeBank.check p137) 128 32 = true :=
  @audit_join _ 128 16 16 p137CheckedAt128 p137CheckedAt144

private theorem p137CheckedAt160Size32 : audit (ShapeBank.check p137) 160 32 = true :=
  @audit_join _ 160 16 16 p137CheckedAt160 p137CheckedAt176

private theorem p137CheckedAt192Size32 : audit (ShapeBank.check p137) 192 32 = true :=
  @audit_join _ 192 16 16 p137CheckedAt192 p137CheckedAt208

private theorem p137CheckedAt224Size32 : audit (ShapeBank.check p137) 224 32 = true :=
  @audit_join _ 224 16 16 p137CheckedAt224 p137CheckedAt240

private theorem p137CheckedAt0Size64 : audit (ShapeBank.check p137) 0 64 = true :=
  @audit_join _ 0 32 32 p137CheckedAt0Size32 p137CheckedAt32Size32

private theorem p137CheckedAt64Size64 : audit (ShapeBank.check p137) 64 64 = true :=
  @audit_join _ 64 32 32 p137CheckedAt64Size32 p137CheckedAt96Size32

private theorem p137CheckedAt128Size64 : audit (ShapeBank.check p137) 128 64 = true :=
  @audit_join _ 128 32 32 p137CheckedAt128Size32 p137CheckedAt160Size32

private theorem p137CheckedAt192Size64 : audit (ShapeBank.check p137) 192 64 = true :=
  @audit_join _ 192 32 32 p137CheckedAt192Size32 p137CheckedAt224Size32

private theorem p137CheckedAt0Size128 : audit (ShapeBank.check p137) 0 128 = true :=
  @audit_join _ 0 64 64 p137CheckedAt0Size64 p137CheckedAt64Size64

private theorem p137CheckedAt128Size128 : audit (ShapeBank.check p137) 128 128 = true :=
  @audit_join _ 128 64 64 p137CheckedAt128Size64 p137CheckedAt192Size64

private theorem p137CheckedAt0Size256 : audit (ShapeBank.check p137) 0 256 = true :=
  @audit_join _ 0 128 128 p137CheckedAt0Size128 p137CheckedAt128Size128

theorem p137Checked : ShapeBank.Valid p137 256 :=
  fun i hi => audit_at p137CheckedAt0Size256 (Nat.zero_le i) hi

end Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskReplay.ShapeTables

end

section

namespace Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskReplay.ShapeTables

set_option maxRecDepth 65536
set_option maxHeartbeats 0

private theorem p138CheckedAt0 : audit (ShapeBank.check p138) 0 16 = true := by decide +kernel

private theorem p138CheckedAt16 : audit (ShapeBank.check p138) 16 16 = true := by decide +kernel

private theorem p138CheckedAt32 : audit (ShapeBank.check p138) 32 16 = true := by decide +kernel

private theorem p138CheckedAt48 : audit (ShapeBank.check p138) 48 16 = true := by decide +kernel

private theorem p138CheckedAt64 : audit (ShapeBank.check p138) 64 16 = true := by decide +kernel

private theorem p138CheckedAt80 : audit (ShapeBank.check p138) 80 16 = true := by decide +kernel

private theorem p138CheckedAt96 : audit (ShapeBank.check p138) 96 16 = true := by decide +kernel

private theorem p138CheckedAt112 : audit (ShapeBank.check p138) 112 16 = true := by decide +kernel

private theorem p138CheckedAt128 : audit (ShapeBank.check p138) 128 16 = true := by decide +kernel

private theorem p138CheckedAt144 : audit (ShapeBank.check p138) 144 16 = true := by decide +kernel

private theorem p138CheckedAt160 : audit (ShapeBank.check p138) 160 16 = true := by decide +kernel

private theorem p138CheckedAt176 : audit (ShapeBank.check p138) 176 16 = true := by decide +kernel

private theorem p138CheckedAt192 : audit (ShapeBank.check p138) 192 16 = true := by decide +kernel

private theorem p138CheckedAt208 : audit (ShapeBank.check p138) 208 16 = true := by decide +kernel

private theorem p138CheckedAt224 : audit (ShapeBank.check p138) 224 16 = true := by decide +kernel

private theorem p138CheckedAt240 : audit (ShapeBank.check p138) 240 16 = true := by decide +kernel

private theorem p138CheckedAt0Size32 : audit (ShapeBank.check p138) 0 32 = true :=
  @audit_join _ 0 16 16 p138CheckedAt0 p138CheckedAt16

private theorem p138CheckedAt32Size32 : audit (ShapeBank.check p138) 32 32 = true :=
  @audit_join _ 32 16 16 p138CheckedAt32 p138CheckedAt48

private theorem p138CheckedAt64Size32 : audit (ShapeBank.check p138) 64 32 = true :=
  @audit_join _ 64 16 16 p138CheckedAt64 p138CheckedAt80

private theorem p138CheckedAt96Size32 : audit (ShapeBank.check p138) 96 32 = true :=
  @audit_join _ 96 16 16 p138CheckedAt96 p138CheckedAt112

private theorem p138CheckedAt128Size32 : audit (ShapeBank.check p138) 128 32 = true :=
  @audit_join _ 128 16 16 p138CheckedAt128 p138CheckedAt144

private theorem p138CheckedAt160Size32 : audit (ShapeBank.check p138) 160 32 = true :=
  @audit_join _ 160 16 16 p138CheckedAt160 p138CheckedAt176

private theorem p138CheckedAt192Size32 : audit (ShapeBank.check p138) 192 32 = true :=
  @audit_join _ 192 16 16 p138CheckedAt192 p138CheckedAt208

private theorem p138CheckedAt224Size32 : audit (ShapeBank.check p138) 224 32 = true :=
  @audit_join _ 224 16 16 p138CheckedAt224 p138CheckedAt240

private theorem p138CheckedAt0Size64 : audit (ShapeBank.check p138) 0 64 = true :=
  @audit_join _ 0 32 32 p138CheckedAt0Size32 p138CheckedAt32Size32

private theorem p138CheckedAt64Size64 : audit (ShapeBank.check p138) 64 64 = true :=
  @audit_join _ 64 32 32 p138CheckedAt64Size32 p138CheckedAt96Size32

private theorem p138CheckedAt128Size64 : audit (ShapeBank.check p138) 128 64 = true :=
  @audit_join _ 128 32 32 p138CheckedAt128Size32 p138CheckedAt160Size32

private theorem p138CheckedAt192Size64 : audit (ShapeBank.check p138) 192 64 = true :=
  @audit_join _ 192 32 32 p138CheckedAt192Size32 p138CheckedAt224Size32

private theorem p138CheckedAt0Size128 : audit (ShapeBank.check p138) 0 128 = true :=
  @audit_join _ 0 64 64 p138CheckedAt0Size64 p138CheckedAt64Size64

private theorem p138CheckedAt128Size128 : audit (ShapeBank.check p138) 128 128 = true :=
  @audit_join _ 128 64 64 p138CheckedAt128Size64 p138CheckedAt192Size64

private theorem p138CheckedAt0Size256 : audit (ShapeBank.check p138) 0 256 = true :=
  @audit_join _ 0 128 128 p138CheckedAt0Size128 p138CheckedAt128Size128

theorem p138Checked : ShapeBank.Valid p138 256 :=
  fun i hi => audit_at p138CheckedAt0Size256 (Nat.zero_le i) hi

end Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskReplay.ShapeTables

end

section

namespace Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskReplay.ShapeTables

set_option maxRecDepth 65536
set_option maxHeartbeats 0

private theorem p139CheckedAt0 : audit (ShapeBank.check p139) 0 16 = true := by decide +kernel

private theorem p139CheckedAt16 : audit (ShapeBank.check p139) 16 16 = true := by decide +kernel

private theorem p139CheckedAt32 : audit (ShapeBank.check p139) 32 16 = true := by decide +kernel

private theorem p139CheckedAt48 : audit (ShapeBank.check p139) 48 16 = true := by decide +kernel

private theorem p139CheckedAt64 : audit (ShapeBank.check p139) 64 16 = true := by decide +kernel

private theorem p139CheckedAt80 : audit (ShapeBank.check p139) 80 16 = true := by decide +kernel

private theorem p139CheckedAt96 : audit (ShapeBank.check p139) 96 16 = true := by decide +kernel

private theorem p139CheckedAt112 : audit (ShapeBank.check p139) 112 16 = true := by decide +kernel

private theorem p139CheckedAt128 : audit (ShapeBank.check p139) 128 16 = true := by decide +kernel

private theorem p139CheckedAt144 : audit (ShapeBank.check p139) 144 16 = true := by decide +kernel

private theorem p139CheckedAt160 : audit (ShapeBank.check p139) 160 16 = true := by decide +kernel

private theorem p139CheckedAt176 : audit (ShapeBank.check p139) 176 16 = true := by decide +kernel

private theorem p139CheckedAt192 : audit (ShapeBank.check p139) 192 16 = true := by decide +kernel

private theorem p139CheckedAt208 : audit (ShapeBank.check p139) 208 16 = true := by decide +kernel

private theorem p139CheckedAt224 : audit (ShapeBank.check p139) 224 16 = true := by decide +kernel

private theorem p139CheckedAt240 : audit (ShapeBank.check p139) 240 16 = true := by decide +kernel

private theorem p139CheckedAt0Size32 : audit (ShapeBank.check p139) 0 32 = true :=
  @audit_join _ 0 16 16 p139CheckedAt0 p139CheckedAt16

private theorem p139CheckedAt32Size32 : audit (ShapeBank.check p139) 32 32 = true :=
  @audit_join _ 32 16 16 p139CheckedAt32 p139CheckedAt48

private theorem p139CheckedAt64Size32 : audit (ShapeBank.check p139) 64 32 = true :=
  @audit_join _ 64 16 16 p139CheckedAt64 p139CheckedAt80

private theorem p139CheckedAt96Size32 : audit (ShapeBank.check p139) 96 32 = true :=
  @audit_join _ 96 16 16 p139CheckedAt96 p139CheckedAt112

private theorem p139CheckedAt128Size32 : audit (ShapeBank.check p139) 128 32 = true :=
  @audit_join _ 128 16 16 p139CheckedAt128 p139CheckedAt144

private theorem p139CheckedAt160Size32 : audit (ShapeBank.check p139) 160 32 = true :=
  @audit_join _ 160 16 16 p139CheckedAt160 p139CheckedAt176

private theorem p139CheckedAt192Size32 : audit (ShapeBank.check p139) 192 32 = true :=
  @audit_join _ 192 16 16 p139CheckedAt192 p139CheckedAt208

private theorem p139CheckedAt224Size32 : audit (ShapeBank.check p139) 224 32 = true :=
  @audit_join _ 224 16 16 p139CheckedAt224 p139CheckedAt240

private theorem p139CheckedAt0Size64 : audit (ShapeBank.check p139) 0 64 = true :=
  @audit_join _ 0 32 32 p139CheckedAt0Size32 p139CheckedAt32Size32

private theorem p139CheckedAt64Size64 : audit (ShapeBank.check p139) 64 64 = true :=
  @audit_join _ 64 32 32 p139CheckedAt64Size32 p139CheckedAt96Size32

private theorem p139CheckedAt128Size64 : audit (ShapeBank.check p139) 128 64 = true :=
  @audit_join _ 128 32 32 p139CheckedAt128Size32 p139CheckedAt160Size32

private theorem p139CheckedAt192Size64 : audit (ShapeBank.check p139) 192 64 = true :=
  @audit_join _ 192 32 32 p139CheckedAt192Size32 p139CheckedAt224Size32

private theorem p139CheckedAt0Size128 : audit (ShapeBank.check p139) 0 128 = true :=
  @audit_join _ 0 64 64 p139CheckedAt0Size64 p139CheckedAt64Size64

private theorem p139CheckedAt128Size128 : audit (ShapeBank.check p139) 128 128 = true :=
  @audit_join _ 128 64 64 p139CheckedAt128Size64 p139CheckedAt192Size64

private theorem p139CheckedAt0Size256 : audit (ShapeBank.check p139) 0 256 = true :=
  @audit_join _ 0 128 128 p139CheckedAt0Size128 p139CheckedAt128Size128

theorem p139Checked : ShapeBank.Valid p139 256 :=
  fun i hi => audit_at p139CheckedAt0Size256 (Nat.zero_le i) hi

end Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskReplay.ShapeTables

end
