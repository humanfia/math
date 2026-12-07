-- Adapted from LOT o145, 15bdda61 at 15bdda615153, Submission/Obl/Piccirillo__shearedGridReducedLeeRank/ShapeTables/Check/P152To155.lean.
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskShapeBank
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.ShapeTables.Data.P152To155

section

namespace Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskReplay.ShapeTables

set_option maxRecDepth 65536
set_option maxHeartbeats 0

private theorem p152CheckedAt0 : audit (ShapeBank.check p152) 0 16 = true := by decide +kernel

private theorem p152CheckedAt16 : audit (ShapeBank.check p152) 16 16 = true := by decide +kernel

private theorem p152CheckedAt32 : audit (ShapeBank.check p152) 32 16 = true := by decide +kernel

private theorem p152CheckedAt48 : audit (ShapeBank.check p152) 48 16 = true := by decide +kernel

private theorem p152CheckedAt64 : audit (ShapeBank.check p152) 64 16 = true := by decide +kernel

private theorem p152CheckedAt80 : audit (ShapeBank.check p152) 80 16 = true := by decide +kernel

private theorem p152CheckedAt96 : audit (ShapeBank.check p152) 96 16 = true := by decide +kernel

private theorem p152CheckedAt112 : audit (ShapeBank.check p152) 112 16 = true := by decide +kernel

private theorem p152CheckedAt128 : audit (ShapeBank.check p152) 128 16 = true := by decide +kernel

private theorem p152CheckedAt144 : audit (ShapeBank.check p152) 144 16 = true := by decide +kernel

private theorem p152CheckedAt160 : audit (ShapeBank.check p152) 160 16 = true := by decide +kernel

private theorem p152CheckedAt176 : audit (ShapeBank.check p152) 176 16 = true := by decide +kernel

private theorem p152CheckedAt192 : audit (ShapeBank.check p152) 192 16 = true := by decide +kernel

private theorem p152CheckedAt208 : audit (ShapeBank.check p152) 208 16 = true := by decide +kernel

private theorem p152CheckedAt224 : audit (ShapeBank.check p152) 224 16 = true := by decide +kernel

private theorem p152CheckedAt240 : audit (ShapeBank.check p152) 240 16 = true := by decide +kernel

private theorem p152CheckedAt0Size32 : audit (ShapeBank.check p152) 0 32 = true :=
  @audit_join _ 0 16 16 p152CheckedAt0 p152CheckedAt16

private theorem p152CheckedAt32Size32 : audit (ShapeBank.check p152) 32 32 = true :=
  @audit_join _ 32 16 16 p152CheckedAt32 p152CheckedAt48

private theorem p152CheckedAt64Size32 : audit (ShapeBank.check p152) 64 32 = true :=
  @audit_join _ 64 16 16 p152CheckedAt64 p152CheckedAt80

private theorem p152CheckedAt96Size32 : audit (ShapeBank.check p152) 96 32 = true :=
  @audit_join _ 96 16 16 p152CheckedAt96 p152CheckedAt112

private theorem p152CheckedAt128Size32 : audit (ShapeBank.check p152) 128 32 = true :=
  @audit_join _ 128 16 16 p152CheckedAt128 p152CheckedAt144

private theorem p152CheckedAt160Size32 : audit (ShapeBank.check p152) 160 32 = true :=
  @audit_join _ 160 16 16 p152CheckedAt160 p152CheckedAt176

private theorem p152CheckedAt192Size32 : audit (ShapeBank.check p152) 192 32 = true :=
  @audit_join _ 192 16 16 p152CheckedAt192 p152CheckedAt208

private theorem p152CheckedAt224Size32 : audit (ShapeBank.check p152) 224 32 = true :=
  @audit_join _ 224 16 16 p152CheckedAt224 p152CheckedAt240

private theorem p152CheckedAt0Size64 : audit (ShapeBank.check p152) 0 64 = true :=
  @audit_join _ 0 32 32 p152CheckedAt0Size32 p152CheckedAt32Size32

private theorem p152CheckedAt64Size64 : audit (ShapeBank.check p152) 64 64 = true :=
  @audit_join _ 64 32 32 p152CheckedAt64Size32 p152CheckedAt96Size32

private theorem p152CheckedAt128Size64 : audit (ShapeBank.check p152) 128 64 = true :=
  @audit_join _ 128 32 32 p152CheckedAt128Size32 p152CheckedAt160Size32

private theorem p152CheckedAt192Size64 : audit (ShapeBank.check p152) 192 64 = true :=
  @audit_join _ 192 32 32 p152CheckedAt192Size32 p152CheckedAt224Size32

private theorem p152CheckedAt0Size128 : audit (ShapeBank.check p152) 0 128 = true :=
  @audit_join _ 0 64 64 p152CheckedAt0Size64 p152CheckedAt64Size64

private theorem p152CheckedAt128Size128 : audit (ShapeBank.check p152) 128 128 = true :=
  @audit_join _ 128 64 64 p152CheckedAt128Size64 p152CheckedAt192Size64

private theorem p152CheckedAt0Size256 : audit (ShapeBank.check p152) 0 256 = true :=
  @audit_join _ 0 128 128 p152CheckedAt0Size128 p152CheckedAt128Size128

theorem p152Checked : ShapeBank.Valid p152 256 :=
  fun i hi => audit_at p152CheckedAt0Size256 (Nat.zero_le i) hi

end Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskReplay.ShapeTables

end

section

namespace Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskReplay.ShapeTables

set_option maxRecDepth 65536
set_option maxHeartbeats 0

private theorem p153CheckedAt0 : audit (ShapeBank.check p153) 0 16 = true := by decide +kernel

private theorem p153CheckedAt16 : audit (ShapeBank.check p153) 16 16 = true := by decide +kernel

private theorem p153CheckedAt32 : audit (ShapeBank.check p153) 32 16 = true := by decide +kernel

private theorem p153CheckedAt48 : audit (ShapeBank.check p153) 48 16 = true := by decide +kernel

private theorem p153CheckedAt64 : audit (ShapeBank.check p153) 64 16 = true := by decide +kernel

private theorem p153CheckedAt80 : audit (ShapeBank.check p153) 80 16 = true := by decide +kernel

private theorem p153CheckedAt96 : audit (ShapeBank.check p153) 96 16 = true := by decide +kernel

private theorem p153CheckedAt112 : audit (ShapeBank.check p153) 112 16 = true := by decide +kernel

private theorem p153CheckedAt128 : audit (ShapeBank.check p153) 128 16 = true := by decide +kernel

private theorem p153CheckedAt144 : audit (ShapeBank.check p153) 144 16 = true := by decide +kernel

private theorem p153CheckedAt160 : audit (ShapeBank.check p153) 160 16 = true := by decide +kernel

private theorem p153CheckedAt176 : audit (ShapeBank.check p153) 176 16 = true := by decide +kernel

private theorem p153CheckedAt192 : audit (ShapeBank.check p153) 192 16 = true := by decide +kernel

private theorem p153CheckedAt208 : audit (ShapeBank.check p153) 208 16 = true := by decide +kernel

private theorem p153CheckedAt224 : audit (ShapeBank.check p153) 224 16 = true := by decide +kernel

private theorem p153CheckedAt240 : audit (ShapeBank.check p153) 240 16 = true := by decide +kernel

private theorem p153CheckedAt0Size32 : audit (ShapeBank.check p153) 0 32 = true :=
  @audit_join _ 0 16 16 p153CheckedAt0 p153CheckedAt16

private theorem p153CheckedAt32Size32 : audit (ShapeBank.check p153) 32 32 = true :=
  @audit_join _ 32 16 16 p153CheckedAt32 p153CheckedAt48

private theorem p153CheckedAt64Size32 : audit (ShapeBank.check p153) 64 32 = true :=
  @audit_join _ 64 16 16 p153CheckedAt64 p153CheckedAt80

private theorem p153CheckedAt96Size32 : audit (ShapeBank.check p153) 96 32 = true :=
  @audit_join _ 96 16 16 p153CheckedAt96 p153CheckedAt112

private theorem p153CheckedAt128Size32 : audit (ShapeBank.check p153) 128 32 = true :=
  @audit_join _ 128 16 16 p153CheckedAt128 p153CheckedAt144

private theorem p153CheckedAt160Size32 : audit (ShapeBank.check p153) 160 32 = true :=
  @audit_join _ 160 16 16 p153CheckedAt160 p153CheckedAt176

private theorem p153CheckedAt192Size32 : audit (ShapeBank.check p153) 192 32 = true :=
  @audit_join _ 192 16 16 p153CheckedAt192 p153CheckedAt208

private theorem p153CheckedAt224Size32 : audit (ShapeBank.check p153) 224 32 = true :=
  @audit_join _ 224 16 16 p153CheckedAt224 p153CheckedAt240

private theorem p153CheckedAt0Size64 : audit (ShapeBank.check p153) 0 64 = true :=
  @audit_join _ 0 32 32 p153CheckedAt0Size32 p153CheckedAt32Size32

private theorem p153CheckedAt64Size64 : audit (ShapeBank.check p153) 64 64 = true :=
  @audit_join _ 64 32 32 p153CheckedAt64Size32 p153CheckedAt96Size32

private theorem p153CheckedAt128Size64 : audit (ShapeBank.check p153) 128 64 = true :=
  @audit_join _ 128 32 32 p153CheckedAt128Size32 p153CheckedAt160Size32

private theorem p153CheckedAt192Size64 : audit (ShapeBank.check p153) 192 64 = true :=
  @audit_join _ 192 32 32 p153CheckedAt192Size32 p153CheckedAt224Size32

private theorem p153CheckedAt0Size128 : audit (ShapeBank.check p153) 0 128 = true :=
  @audit_join _ 0 64 64 p153CheckedAt0Size64 p153CheckedAt64Size64

private theorem p153CheckedAt128Size128 : audit (ShapeBank.check p153) 128 128 = true :=
  @audit_join _ 128 64 64 p153CheckedAt128Size64 p153CheckedAt192Size64

private theorem p153CheckedAt0Size256 : audit (ShapeBank.check p153) 0 256 = true :=
  @audit_join _ 0 128 128 p153CheckedAt0Size128 p153CheckedAt128Size128

theorem p153Checked : ShapeBank.Valid p153 256 :=
  fun i hi => audit_at p153CheckedAt0Size256 (Nat.zero_le i) hi

end Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskReplay.ShapeTables

end

section

namespace Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskReplay.ShapeTables

set_option maxRecDepth 65536
set_option maxHeartbeats 0

private theorem p154CheckedAt0 : audit (ShapeBank.check p154) 0 16 = true := by decide +kernel

private theorem p154CheckedAt16 : audit (ShapeBank.check p154) 16 16 = true := by decide +kernel

private theorem p154CheckedAt32 : audit (ShapeBank.check p154) 32 16 = true := by decide +kernel

private theorem p154CheckedAt48 : audit (ShapeBank.check p154) 48 16 = true := by decide +kernel

private theorem p154CheckedAt64 : audit (ShapeBank.check p154) 64 16 = true := by decide +kernel

private theorem p154CheckedAt80 : audit (ShapeBank.check p154) 80 16 = true := by decide +kernel

private theorem p154CheckedAt96 : audit (ShapeBank.check p154) 96 16 = true := by decide +kernel

private theorem p154CheckedAt112 : audit (ShapeBank.check p154) 112 16 = true := by decide +kernel

private theorem p154CheckedAt128 : audit (ShapeBank.check p154) 128 16 = true := by decide +kernel

private theorem p154CheckedAt144 : audit (ShapeBank.check p154) 144 16 = true := by decide +kernel

private theorem p154CheckedAt160 : audit (ShapeBank.check p154) 160 16 = true := by decide +kernel

private theorem p154CheckedAt176 : audit (ShapeBank.check p154) 176 16 = true := by decide +kernel

private theorem p154CheckedAt192 : audit (ShapeBank.check p154) 192 16 = true := by decide +kernel

private theorem p154CheckedAt208 : audit (ShapeBank.check p154) 208 16 = true := by decide +kernel

private theorem p154CheckedAt224 : audit (ShapeBank.check p154) 224 16 = true := by decide +kernel

private theorem p154CheckedAt240 : audit (ShapeBank.check p154) 240 16 = true := by decide +kernel

private theorem p154CheckedAt0Size32 : audit (ShapeBank.check p154) 0 32 = true :=
  @audit_join _ 0 16 16 p154CheckedAt0 p154CheckedAt16

private theorem p154CheckedAt32Size32 : audit (ShapeBank.check p154) 32 32 = true :=
  @audit_join _ 32 16 16 p154CheckedAt32 p154CheckedAt48

private theorem p154CheckedAt64Size32 : audit (ShapeBank.check p154) 64 32 = true :=
  @audit_join _ 64 16 16 p154CheckedAt64 p154CheckedAt80

private theorem p154CheckedAt96Size32 : audit (ShapeBank.check p154) 96 32 = true :=
  @audit_join _ 96 16 16 p154CheckedAt96 p154CheckedAt112

private theorem p154CheckedAt128Size32 : audit (ShapeBank.check p154) 128 32 = true :=
  @audit_join _ 128 16 16 p154CheckedAt128 p154CheckedAt144

private theorem p154CheckedAt160Size32 : audit (ShapeBank.check p154) 160 32 = true :=
  @audit_join _ 160 16 16 p154CheckedAt160 p154CheckedAt176

private theorem p154CheckedAt192Size32 : audit (ShapeBank.check p154) 192 32 = true :=
  @audit_join _ 192 16 16 p154CheckedAt192 p154CheckedAt208

private theorem p154CheckedAt224Size32 : audit (ShapeBank.check p154) 224 32 = true :=
  @audit_join _ 224 16 16 p154CheckedAt224 p154CheckedAt240

private theorem p154CheckedAt0Size64 : audit (ShapeBank.check p154) 0 64 = true :=
  @audit_join _ 0 32 32 p154CheckedAt0Size32 p154CheckedAt32Size32

private theorem p154CheckedAt64Size64 : audit (ShapeBank.check p154) 64 64 = true :=
  @audit_join _ 64 32 32 p154CheckedAt64Size32 p154CheckedAt96Size32

private theorem p154CheckedAt128Size64 : audit (ShapeBank.check p154) 128 64 = true :=
  @audit_join _ 128 32 32 p154CheckedAt128Size32 p154CheckedAt160Size32

private theorem p154CheckedAt192Size64 : audit (ShapeBank.check p154) 192 64 = true :=
  @audit_join _ 192 32 32 p154CheckedAt192Size32 p154CheckedAt224Size32

private theorem p154CheckedAt0Size128 : audit (ShapeBank.check p154) 0 128 = true :=
  @audit_join _ 0 64 64 p154CheckedAt0Size64 p154CheckedAt64Size64

private theorem p154CheckedAt128Size128 : audit (ShapeBank.check p154) 128 128 = true :=
  @audit_join _ 128 64 64 p154CheckedAt128Size64 p154CheckedAt192Size64

private theorem p154CheckedAt0Size256 : audit (ShapeBank.check p154) 0 256 = true :=
  @audit_join _ 0 128 128 p154CheckedAt0Size128 p154CheckedAt128Size128

theorem p154Checked : ShapeBank.Valid p154 256 :=
  fun i hi => audit_at p154CheckedAt0Size256 (Nat.zero_le i) hi

end Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskReplay.ShapeTables

end

section

namespace Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskReplay.ShapeTables

set_option maxRecDepth 65536
set_option maxHeartbeats 0

private theorem p155CheckedAt0 : audit (ShapeBank.check p155) 0 16 = true := by decide +kernel

private theorem p155CheckedAt16 : audit (ShapeBank.check p155) 16 16 = true := by decide +kernel

private theorem p155CheckedAt32 : audit (ShapeBank.check p155) 32 16 = true := by decide +kernel

private theorem p155CheckedAt48 : audit (ShapeBank.check p155) 48 16 = true := by decide +kernel

private theorem p155CheckedAt64 : audit (ShapeBank.check p155) 64 16 = true := by decide +kernel

private theorem p155CheckedAt80 : audit (ShapeBank.check p155) 80 16 = true := by decide +kernel

private theorem p155CheckedAt96 : audit (ShapeBank.check p155) 96 16 = true := by decide +kernel

private theorem p155CheckedAt112 : audit (ShapeBank.check p155) 112 16 = true := by decide +kernel

private theorem p155CheckedAt128 : audit (ShapeBank.check p155) 128 16 = true := by decide +kernel

private theorem p155CheckedAt144 : audit (ShapeBank.check p155) 144 16 = true := by decide +kernel

private theorem p155CheckedAt160 : audit (ShapeBank.check p155) 160 16 = true := by decide +kernel

private theorem p155CheckedAt176 : audit (ShapeBank.check p155) 176 16 = true := by decide +kernel

private theorem p155CheckedAt192 : audit (ShapeBank.check p155) 192 16 = true := by decide +kernel

private theorem p155CheckedAt208 : audit (ShapeBank.check p155) 208 16 = true := by decide +kernel

private theorem p155CheckedAt224 : audit (ShapeBank.check p155) 224 16 = true := by decide +kernel

private theorem p155CheckedAt240 : audit (ShapeBank.check p155) 240 16 = true := by decide +kernel

private theorem p155CheckedAt0Size32 : audit (ShapeBank.check p155) 0 32 = true :=
  @audit_join _ 0 16 16 p155CheckedAt0 p155CheckedAt16

private theorem p155CheckedAt32Size32 : audit (ShapeBank.check p155) 32 32 = true :=
  @audit_join _ 32 16 16 p155CheckedAt32 p155CheckedAt48

private theorem p155CheckedAt64Size32 : audit (ShapeBank.check p155) 64 32 = true :=
  @audit_join _ 64 16 16 p155CheckedAt64 p155CheckedAt80

private theorem p155CheckedAt96Size32 : audit (ShapeBank.check p155) 96 32 = true :=
  @audit_join _ 96 16 16 p155CheckedAt96 p155CheckedAt112

private theorem p155CheckedAt128Size32 : audit (ShapeBank.check p155) 128 32 = true :=
  @audit_join _ 128 16 16 p155CheckedAt128 p155CheckedAt144

private theorem p155CheckedAt160Size32 : audit (ShapeBank.check p155) 160 32 = true :=
  @audit_join _ 160 16 16 p155CheckedAt160 p155CheckedAt176

private theorem p155CheckedAt192Size32 : audit (ShapeBank.check p155) 192 32 = true :=
  @audit_join _ 192 16 16 p155CheckedAt192 p155CheckedAt208

private theorem p155CheckedAt224Size32 : audit (ShapeBank.check p155) 224 32 = true :=
  @audit_join _ 224 16 16 p155CheckedAt224 p155CheckedAt240

private theorem p155CheckedAt0Size64 : audit (ShapeBank.check p155) 0 64 = true :=
  @audit_join _ 0 32 32 p155CheckedAt0Size32 p155CheckedAt32Size32

private theorem p155CheckedAt64Size64 : audit (ShapeBank.check p155) 64 64 = true :=
  @audit_join _ 64 32 32 p155CheckedAt64Size32 p155CheckedAt96Size32

private theorem p155CheckedAt128Size64 : audit (ShapeBank.check p155) 128 64 = true :=
  @audit_join _ 128 32 32 p155CheckedAt128Size32 p155CheckedAt160Size32

private theorem p155CheckedAt192Size64 : audit (ShapeBank.check p155) 192 64 = true :=
  @audit_join _ 192 32 32 p155CheckedAt192Size32 p155CheckedAt224Size32

private theorem p155CheckedAt0Size128 : audit (ShapeBank.check p155) 0 128 = true :=
  @audit_join _ 0 64 64 p155CheckedAt0Size64 p155CheckedAt64Size64

private theorem p155CheckedAt128Size128 : audit (ShapeBank.check p155) 128 128 = true :=
  @audit_join _ 128 64 64 p155CheckedAt128Size64 p155CheckedAt192Size64

private theorem p155CheckedAt0Size256 : audit (ShapeBank.check p155) 0 256 = true :=
  @audit_join _ 0 128 128 p155CheckedAt0Size128 p155CheckedAt128Size128

theorem p155Checked : ShapeBank.Valid p155 256 :=
  fun i hi => audit_at p155CheckedAt0Size256 (Nat.zero_le i) hi

end Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskReplay.ShapeTables

end
