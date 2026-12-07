-- Adapted from LOT o145, 15bdda61 at 15bdda615153, Submission/Obl/Piccirillo__shearedGridReducedLeeRank/ShapeTables/Check/P104To107.lean.
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskShapeBank
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.ShapeTables.Data.P104To107

section

namespace Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskReplay.ShapeTables

set_option maxRecDepth 65536
set_option maxHeartbeats 0

private theorem p104CheckedAt0 : audit (ShapeBank.check p104) 0 16 = true := by decide +kernel

private theorem p104CheckedAt16 : audit (ShapeBank.check p104) 16 16 = true := by decide +kernel

private theorem p104CheckedAt32 : audit (ShapeBank.check p104) 32 16 = true := by decide +kernel

private theorem p104CheckedAt48 : audit (ShapeBank.check p104) 48 16 = true := by decide +kernel

private theorem p104CheckedAt64 : audit (ShapeBank.check p104) 64 16 = true := by decide +kernel

private theorem p104CheckedAt80 : audit (ShapeBank.check p104) 80 16 = true := by decide +kernel

private theorem p104CheckedAt96 : audit (ShapeBank.check p104) 96 16 = true := by decide +kernel

private theorem p104CheckedAt112 : audit (ShapeBank.check p104) 112 16 = true := by decide +kernel

private theorem p104CheckedAt128 : audit (ShapeBank.check p104) 128 16 = true := by decide +kernel

private theorem p104CheckedAt144 : audit (ShapeBank.check p104) 144 16 = true := by decide +kernel

private theorem p104CheckedAt160 : audit (ShapeBank.check p104) 160 16 = true := by decide +kernel

private theorem p104CheckedAt176 : audit (ShapeBank.check p104) 176 16 = true := by decide +kernel

private theorem p104CheckedAt192 : audit (ShapeBank.check p104) 192 16 = true := by decide +kernel

private theorem p104CheckedAt208 : audit (ShapeBank.check p104) 208 16 = true := by decide +kernel

private theorem p104CheckedAt224 : audit (ShapeBank.check p104) 224 16 = true := by decide +kernel

private theorem p104CheckedAt240 : audit (ShapeBank.check p104) 240 16 = true := by decide +kernel

private theorem p104CheckedAt0Size32 : audit (ShapeBank.check p104) 0 32 = true :=
  @audit_join _ 0 16 16 p104CheckedAt0 p104CheckedAt16

private theorem p104CheckedAt32Size32 : audit (ShapeBank.check p104) 32 32 = true :=
  @audit_join _ 32 16 16 p104CheckedAt32 p104CheckedAt48

private theorem p104CheckedAt64Size32 : audit (ShapeBank.check p104) 64 32 = true :=
  @audit_join _ 64 16 16 p104CheckedAt64 p104CheckedAt80

private theorem p104CheckedAt96Size32 : audit (ShapeBank.check p104) 96 32 = true :=
  @audit_join _ 96 16 16 p104CheckedAt96 p104CheckedAt112

private theorem p104CheckedAt128Size32 : audit (ShapeBank.check p104) 128 32 = true :=
  @audit_join _ 128 16 16 p104CheckedAt128 p104CheckedAt144

private theorem p104CheckedAt160Size32 : audit (ShapeBank.check p104) 160 32 = true :=
  @audit_join _ 160 16 16 p104CheckedAt160 p104CheckedAt176

private theorem p104CheckedAt192Size32 : audit (ShapeBank.check p104) 192 32 = true :=
  @audit_join _ 192 16 16 p104CheckedAt192 p104CheckedAt208

private theorem p104CheckedAt224Size32 : audit (ShapeBank.check p104) 224 32 = true :=
  @audit_join _ 224 16 16 p104CheckedAt224 p104CheckedAt240

private theorem p104CheckedAt0Size64 : audit (ShapeBank.check p104) 0 64 = true :=
  @audit_join _ 0 32 32 p104CheckedAt0Size32 p104CheckedAt32Size32

private theorem p104CheckedAt64Size64 : audit (ShapeBank.check p104) 64 64 = true :=
  @audit_join _ 64 32 32 p104CheckedAt64Size32 p104CheckedAt96Size32

private theorem p104CheckedAt128Size64 : audit (ShapeBank.check p104) 128 64 = true :=
  @audit_join _ 128 32 32 p104CheckedAt128Size32 p104CheckedAt160Size32

private theorem p104CheckedAt192Size64 : audit (ShapeBank.check p104) 192 64 = true :=
  @audit_join _ 192 32 32 p104CheckedAt192Size32 p104CheckedAt224Size32

private theorem p104CheckedAt0Size128 : audit (ShapeBank.check p104) 0 128 = true :=
  @audit_join _ 0 64 64 p104CheckedAt0Size64 p104CheckedAt64Size64

private theorem p104CheckedAt128Size128 : audit (ShapeBank.check p104) 128 128 = true :=
  @audit_join _ 128 64 64 p104CheckedAt128Size64 p104CheckedAt192Size64

private theorem p104CheckedAt0Size256 : audit (ShapeBank.check p104) 0 256 = true :=
  @audit_join _ 0 128 128 p104CheckedAt0Size128 p104CheckedAt128Size128

theorem p104Checked : ShapeBank.Valid p104 256 :=
  fun i hi => audit_at p104CheckedAt0Size256 (Nat.zero_le i) hi

end Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskReplay.ShapeTables

end

section

namespace Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskReplay.ShapeTables

set_option maxRecDepth 65536
set_option maxHeartbeats 0

private theorem p105CheckedAt0 : audit (ShapeBank.check p105) 0 16 = true := by decide +kernel

private theorem p105CheckedAt16 : audit (ShapeBank.check p105) 16 16 = true := by decide +kernel

private theorem p105CheckedAt32 : audit (ShapeBank.check p105) 32 16 = true := by decide +kernel

private theorem p105CheckedAt48 : audit (ShapeBank.check p105) 48 16 = true := by decide +kernel

private theorem p105CheckedAt64 : audit (ShapeBank.check p105) 64 16 = true := by decide +kernel

private theorem p105CheckedAt80 : audit (ShapeBank.check p105) 80 16 = true := by decide +kernel

private theorem p105CheckedAt96 : audit (ShapeBank.check p105) 96 16 = true := by decide +kernel

private theorem p105CheckedAt112 : audit (ShapeBank.check p105) 112 16 = true := by decide +kernel

private theorem p105CheckedAt128 : audit (ShapeBank.check p105) 128 16 = true := by decide +kernel

private theorem p105CheckedAt144 : audit (ShapeBank.check p105) 144 16 = true := by decide +kernel

private theorem p105CheckedAt160 : audit (ShapeBank.check p105) 160 16 = true := by decide +kernel

private theorem p105CheckedAt176 : audit (ShapeBank.check p105) 176 16 = true := by decide +kernel

private theorem p105CheckedAt192 : audit (ShapeBank.check p105) 192 16 = true := by decide +kernel

private theorem p105CheckedAt208 : audit (ShapeBank.check p105) 208 16 = true := by decide +kernel

private theorem p105CheckedAt224 : audit (ShapeBank.check p105) 224 16 = true := by decide +kernel

private theorem p105CheckedAt240 : audit (ShapeBank.check p105) 240 16 = true := by decide +kernel

private theorem p105CheckedAt0Size32 : audit (ShapeBank.check p105) 0 32 = true :=
  @audit_join _ 0 16 16 p105CheckedAt0 p105CheckedAt16

private theorem p105CheckedAt32Size32 : audit (ShapeBank.check p105) 32 32 = true :=
  @audit_join _ 32 16 16 p105CheckedAt32 p105CheckedAt48

private theorem p105CheckedAt64Size32 : audit (ShapeBank.check p105) 64 32 = true :=
  @audit_join _ 64 16 16 p105CheckedAt64 p105CheckedAt80

private theorem p105CheckedAt96Size32 : audit (ShapeBank.check p105) 96 32 = true :=
  @audit_join _ 96 16 16 p105CheckedAt96 p105CheckedAt112

private theorem p105CheckedAt128Size32 : audit (ShapeBank.check p105) 128 32 = true :=
  @audit_join _ 128 16 16 p105CheckedAt128 p105CheckedAt144

private theorem p105CheckedAt160Size32 : audit (ShapeBank.check p105) 160 32 = true :=
  @audit_join _ 160 16 16 p105CheckedAt160 p105CheckedAt176

private theorem p105CheckedAt192Size32 : audit (ShapeBank.check p105) 192 32 = true :=
  @audit_join _ 192 16 16 p105CheckedAt192 p105CheckedAt208

private theorem p105CheckedAt224Size32 : audit (ShapeBank.check p105) 224 32 = true :=
  @audit_join _ 224 16 16 p105CheckedAt224 p105CheckedAt240

private theorem p105CheckedAt0Size64 : audit (ShapeBank.check p105) 0 64 = true :=
  @audit_join _ 0 32 32 p105CheckedAt0Size32 p105CheckedAt32Size32

private theorem p105CheckedAt64Size64 : audit (ShapeBank.check p105) 64 64 = true :=
  @audit_join _ 64 32 32 p105CheckedAt64Size32 p105CheckedAt96Size32

private theorem p105CheckedAt128Size64 : audit (ShapeBank.check p105) 128 64 = true :=
  @audit_join _ 128 32 32 p105CheckedAt128Size32 p105CheckedAt160Size32

private theorem p105CheckedAt192Size64 : audit (ShapeBank.check p105) 192 64 = true :=
  @audit_join _ 192 32 32 p105CheckedAt192Size32 p105CheckedAt224Size32

private theorem p105CheckedAt0Size128 : audit (ShapeBank.check p105) 0 128 = true :=
  @audit_join _ 0 64 64 p105CheckedAt0Size64 p105CheckedAt64Size64

private theorem p105CheckedAt128Size128 : audit (ShapeBank.check p105) 128 128 = true :=
  @audit_join _ 128 64 64 p105CheckedAt128Size64 p105CheckedAt192Size64

private theorem p105CheckedAt0Size256 : audit (ShapeBank.check p105) 0 256 = true :=
  @audit_join _ 0 128 128 p105CheckedAt0Size128 p105CheckedAt128Size128

theorem p105Checked : ShapeBank.Valid p105 256 :=
  fun i hi => audit_at p105CheckedAt0Size256 (Nat.zero_le i) hi

end Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskReplay.ShapeTables

end

section

namespace Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskReplay.ShapeTables

set_option maxRecDepth 65536
set_option maxHeartbeats 0

private theorem p106CheckedAt0 : audit (ShapeBank.check p106) 0 16 = true := by decide +kernel

private theorem p106CheckedAt16 : audit (ShapeBank.check p106) 16 16 = true := by decide +kernel

private theorem p106CheckedAt32 : audit (ShapeBank.check p106) 32 16 = true := by decide +kernel

private theorem p106CheckedAt48 : audit (ShapeBank.check p106) 48 16 = true := by decide +kernel

private theorem p106CheckedAt64 : audit (ShapeBank.check p106) 64 16 = true := by decide +kernel

private theorem p106CheckedAt80 : audit (ShapeBank.check p106) 80 16 = true := by decide +kernel

private theorem p106CheckedAt96 : audit (ShapeBank.check p106) 96 16 = true := by decide +kernel

private theorem p106CheckedAt112 : audit (ShapeBank.check p106) 112 16 = true := by decide +kernel

private theorem p106CheckedAt128 : audit (ShapeBank.check p106) 128 16 = true := by decide +kernel

private theorem p106CheckedAt144 : audit (ShapeBank.check p106) 144 16 = true := by decide +kernel

private theorem p106CheckedAt160 : audit (ShapeBank.check p106) 160 16 = true := by decide +kernel

private theorem p106CheckedAt176 : audit (ShapeBank.check p106) 176 16 = true := by decide +kernel

private theorem p106CheckedAt192 : audit (ShapeBank.check p106) 192 16 = true := by decide +kernel

private theorem p106CheckedAt208 : audit (ShapeBank.check p106) 208 16 = true := by decide +kernel

private theorem p106CheckedAt224 : audit (ShapeBank.check p106) 224 16 = true := by decide +kernel

private theorem p106CheckedAt240 : audit (ShapeBank.check p106) 240 16 = true := by decide +kernel

private theorem p106CheckedAt0Size32 : audit (ShapeBank.check p106) 0 32 = true :=
  @audit_join _ 0 16 16 p106CheckedAt0 p106CheckedAt16

private theorem p106CheckedAt32Size32 : audit (ShapeBank.check p106) 32 32 = true :=
  @audit_join _ 32 16 16 p106CheckedAt32 p106CheckedAt48

private theorem p106CheckedAt64Size32 : audit (ShapeBank.check p106) 64 32 = true :=
  @audit_join _ 64 16 16 p106CheckedAt64 p106CheckedAt80

private theorem p106CheckedAt96Size32 : audit (ShapeBank.check p106) 96 32 = true :=
  @audit_join _ 96 16 16 p106CheckedAt96 p106CheckedAt112

private theorem p106CheckedAt128Size32 : audit (ShapeBank.check p106) 128 32 = true :=
  @audit_join _ 128 16 16 p106CheckedAt128 p106CheckedAt144

private theorem p106CheckedAt160Size32 : audit (ShapeBank.check p106) 160 32 = true :=
  @audit_join _ 160 16 16 p106CheckedAt160 p106CheckedAt176

private theorem p106CheckedAt192Size32 : audit (ShapeBank.check p106) 192 32 = true :=
  @audit_join _ 192 16 16 p106CheckedAt192 p106CheckedAt208

private theorem p106CheckedAt224Size32 : audit (ShapeBank.check p106) 224 32 = true :=
  @audit_join _ 224 16 16 p106CheckedAt224 p106CheckedAt240

private theorem p106CheckedAt0Size64 : audit (ShapeBank.check p106) 0 64 = true :=
  @audit_join _ 0 32 32 p106CheckedAt0Size32 p106CheckedAt32Size32

private theorem p106CheckedAt64Size64 : audit (ShapeBank.check p106) 64 64 = true :=
  @audit_join _ 64 32 32 p106CheckedAt64Size32 p106CheckedAt96Size32

private theorem p106CheckedAt128Size64 : audit (ShapeBank.check p106) 128 64 = true :=
  @audit_join _ 128 32 32 p106CheckedAt128Size32 p106CheckedAt160Size32

private theorem p106CheckedAt192Size64 : audit (ShapeBank.check p106) 192 64 = true :=
  @audit_join _ 192 32 32 p106CheckedAt192Size32 p106CheckedAt224Size32

private theorem p106CheckedAt0Size128 : audit (ShapeBank.check p106) 0 128 = true :=
  @audit_join _ 0 64 64 p106CheckedAt0Size64 p106CheckedAt64Size64

private theorem p106CheckedAt128Size128 : audit (ShapeBank.check p106) 128 128 = true :=
  @audit_join _ 128 64 64 p106CheckedAt128Size64 p106CheckedAt192Size64

private theorem p106CheckedAt0Size256 : audit (ShapeBank.check p106) 0 256 = true :=
  @audit_join _ 0 128 128 p106CheckedAt0Size128 p106CheckedAt128Size128

theorem p106Checked : ShapeBank.Valid p106 256 :=
  fun i hi => audit_at p106CheckedAt0Size256 (Nat.zero_le i) hi

end Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskReplay.ShapeTables

end

section

namespace Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskReplay.ShapeTables

set_option maxRecDepth 65536
set_option maxHeartbeats 0

private theorem p107CheckedAt0 : audit (ShapeBank.check p107) 0 16 = true := by decide +kernel

private theorem p107CheckedAt16 : audit (ShapeBank.check p107) 16 16 = true := by decide +kernel

private theorem p107CheckedAt32 : audit (ShapeBank.check p107) 32 16 = true := by decide +kernel

private theorem p107CheckedAt48 : audit (ShapeBank.check p107) 48 16 = true := by decide +kernel

private theorem p107CheckedAt64 : audit (ShapeBank.check p107) 64 16 = true := by decide +kernel

private theorem p107CheckedAt80 : audit (ShapeBank.check p107) 80 16 = true := by decide +kernel

private theorem p107CheckedAt96 : audit (ShapeBank.check p107) 96 16 = true := by decide +kernel

private theorem p107CheckedAt112 : audit (ShapeBank.check p107) 112 16 = true := by decide +kernel

private theorem p107CheckedAt128 : audit (ShapeBank.check p107) 128 16 = true := by decide +kernel

private theorem p107CheckedAt144 : audit (ShapeBank.check p107) 144 16 = true := by decide +kernel

private theorem p107CheckedAt160 : audit (ShapeBank.check p107) 160 16 = true := by decide +kernel

private theorem p107CheckedAt176 : audit (ShapeBank.check p107) 176 16 = true := by decide +kernel

private theorem p107CheckedAt192 : audit (ShapeBank.check p107) 192 16 = true := by decide +kernel

private theorem p107CheckedAt208 : audit (ShapeBank.check p107) 208 16 = true := by decide +kernel

private theorem p107CheckedAt224 : audit (ShapeBank.check p107) 224 16 = true := by decide +kernel

private theorem p107CheckedAt240 : audit (ShapeBank.check p107) 240 16 = true := by decide +kernel

private theorem p107CheckedAt0Size32 : audit (ShapeBank.check p107) 0 32 = true :=
  @audit_join _ 0 16 16 p107CheckedAt0 p107CheckedAt16

private theorem p107CheckedAt32Size32 : audit (ShapeBank.check p107) 32 32 = true :=
  @audit_join _ 32 16 16 p107CheckedAt32 p107CheckedAt48

private theorem p107CheckedAt64Size32 : audit (ShapeBank.check p107) 64 32 = true :=
  @audit_join _ 64 16 16 p107CheckedAt64 p107CheckedAt80

private theorem p107CheckedAt96Size32 : audit (ShapeBank.check p107) 96 32 = true :=
  @audit_join _ 96 16 16 p107CheckedAt96 p107CheckedAt112

private theorem p107CheckedAt128Size32 : audit (ShapeBank.check p107) 128 32 = true :=
  @audit_join _ 128 16 16 p107CheckedAt128 p107CheckedAt144

private theorem p107CheckedAt160Size32 : audit (ShapeBank.check p107) 160 32 = true :=
  @audit_join _ 160 16 16 p107CheckedAt160 p107CheckedAt176

private theorem p107CheckedAt192Size32 : audit (ShapeBank.check p107) 192 32 = true :=
  @audit_join _ 192 16 16 p107CheckedAt192 p107CheckedAt208

private theorem p107CheckedAt224Size32 : audit (ShapeBank.check p107) 224 32 = true :=
  @audit_join _ 224 16 16 p107CheckedAt224 p107CheckedAt240

private theorem p107CheckedAt0Size64 : audit (ShapeBank.check p107) 0 64 = true :=
  @audit_join _ 0 32 32 p107CheckedAt0Size32 p107CheckedAt32Size32

private theorem p107CheckedAt64Size64 : audit (ShapeBank.check p107) 64 64 = true :=
  @audit_join _ 64 32 32 p107CheckedAt64Size32 p107CheckedAt96Size32

private theorem p107CheckedAt128Size64 : audit (ShapeBank.check p107) 128 64 = true :=
  @audit_join _ 128 32 32 p107CheckedAt128Size32 p107CheckedAt160Size32

private theorem p107CheckedAt192Size64 : audit (ShapeBank.check p107) 192 64 = true :=
  @audit_join _ 192 32 32 p107CheckedAt192Size32 p107CheckedAt224Size32

private theorem p107CheckedAt0Size128 : audit (ShapeBank.check p107) 0 128 = true :=
  @audit_join _ 0 64 64 p107CheckedAt0Size64 p107CheckedAt64Size64

private theorem p107CheckedAt128Size128 : audit (ShapeBank.check p107) 128 128 = true :=
  @audit_join _ 128 64 64 p107CheckedAt128Size64 p107CheckedAt192Size64

private theorem p107CheckedAt0Size256 : audit (ShapeBank.check p107) 0 256 = true :=
  @audit_join _ 0 128 128 p107CheckedAt0Size128 p107CheckedAt128Size128

theorem p107Checked : ShapeBank.Valid p107 256 :=
  fun i hi => audit_at p107CheckedAt0Size256 (Nat.zero_le i) hi

end Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskReplay.ShapeTables

end
