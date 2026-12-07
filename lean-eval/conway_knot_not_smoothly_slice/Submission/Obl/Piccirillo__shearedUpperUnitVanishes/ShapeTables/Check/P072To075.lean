-- Adapted from LOT o145, 15bdda61 at 15bdda615153, Submission/Obl/Piccirillo__shearedGridReducedLeeRank/ShapeTables/Check/P072To075.lean.
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskShapeBank
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.ShapeTables.Data.P072To075

section

namespace Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskReplay.ShapeTables

set_option maxRecDepth 65536
set_option maxHeartbeats 0

private theorem p072CheckedAt0 : audit (ShapeBank.check p072) 0 16 = true := by decide +kernel

private theorem p072CheckedAt16 : audit (ShapeBank.check p072) 16 16 = true := by decide +kernel

private theorem p072CheckedAt32 : audit (ShapeBank.check p072) 32 16 = true := by decide +kernel

private theorem p072CheckedAt48 : audit (ShapeBank.check p072) 48 16 = true := by decide +kernel

private theorem p072CheckedAt64 : audit (ShapeBank.check p072) 64 16 = true := by decide +kernel

private theorem p072CheckedAt80 : audit (ShapeBank.check p072) 80 16 = true := by decide +kernel

private theorem p072CheckedAt96 : audit (ShapeBank.check p072) 96 16 = true := by decide +kernel

private theorem p072CheckedAt112 : audit (ShapeBank.check p072) 112 16 = true := by decide +kernel

private theorem p072CheckedAt128 : audit (ShapeBank.check p072) 128 16 = true := by decide +kernel

private theorem p072CheckedAt144 : audit (ShapeBank.check p072) 144 16 = true := by decide +kernel

private theorem p072CheckedAt160 : audit (ShapeBank.check p072) 160 16 = true := by decide +kernel

private theorem p072CheckedAt176 : audit (ShapeBank.check p072) 176 16 = true := by decide +kernel

private theorem p072CheckedAt192 : audit (ShapeBank.check p072) 192 16 = true := by decide +kernel

private theorem p072CheckedAt208 : audit (ShapeBank.check p072) 208 16 = true := by decide +kernel

private theorem p072CheckedAt224 : audit (ShapeBank.check p072) 224 16 = true := by decide +kernel

private theorem p072CheckedAt240 : audit (ShapeBank.check p072) 240 16 = true := by decide +kernel

private theorem p072CheckedAt0Size32 : audit (ShapeBank.check p072) 0 32 = true :=
  @audit_join _ 0 16 16 p072CheckedAt0 p072CheckedAt16

private theorem p072CheckedAt32Size32 : audit (ShapeBank.check p072) 32 32 = true :=
  @audit_join _ 32 16 16 p072CheckedAt32 p072CheckedAt48

private theorem p072CheckedAt64Size32 : audit (ShapeBank.check p072) 64 32 = true :=
  @audit_join _ 64 16 16 p072CheckedAt64 p072CheckedAt80

private theorem p072CheckedAt96Size32 : audit (ShapeBank.check p072) 96 32 = true :=
  @audit_join _ 96 16 16 p072CheckedAt96 p072CheckedAt112

private theorem p072CheckedAt128Size32 : audit (ShapeBank.check p072) 128 32 = true :=
  @audit_join _ 128 16 16 p072CheckedAt128 p072CheckedAt144

private theorem p072CheckedAt160Size32 : audit (ShapeBank.check p072) 160 32 = true :=
  @audit_join _ 160 16 16 p072CheckedAt160 p072CheckedAt176

private theorem p072CheckedAt192Size32 : audit (ShapeBank.check p072) 192 32 = true :=
  @audit_join _ 192 16 16 p072CheckedAt192 p072CheckedAt208

private theorem p072CheckedAt224Size32 : audit (ShapeBank.check p072) 224 32 = true :=
  @audit_join _ 224 16 16 p072CheckedAt224 p072CheckedAt240

private theorem p072CheckedAt0Size64 : audit (ShapeBank.check p072) 0 64 = true :=
  @audit_join _ 0 32 32 p072CheckedAt0Size32 p072CheckedAt32Size32

private theorem p072CheckedAt64Size64 : audit (ShapeBank.check p072) 64 64 = true :=
  @audit_join _ 64 32 32 p072CheckedAt64Size32 p072CheckedAt96Size32

private theorem p072CheckedAt128Size64 : audit (ShapeBank.check p072) 128 64 = true :=
  @audit_join _ 128 32 32 p072CheckedAt128Size32 p072CheckedAt160Size32

private theorem p072CheckedAt192Size64 : audit (ShapeBank.check p072) 192 64 = true :=
  @audit_join _ 192 32 32 p072CheckedAt192Size32 p072CheckedAt224Size32

private theorem p072CheckedAt0Size128 : audit (ShapeBank.check p072) 0 128 = true :=
  @audit_join _ 0 64 64 p072CheckedAt0Size64 p072CheckedAt64Size64

private theorem p072CheckedAt128Size128 : audit (ShapeBank.check p072) 128 128 = true :=
  @audit_join _ 128 64 64 p072CheckedAt128Size64 p072CheckedAt192Size64

private theorem p072CheckedAt0Size256 : audit (ShapeBank.check p072) 0 256 = true :=
  @audit_join _ 0 128 128 p072CheckedAt0Size128 p072CheckedAt128Size128

theorem p072Checked : ShapeBank.Valid p072 256 :=
  fun i hi => audit_at p072CheckedAt0Size256 (Nat.zero_le i) hi

end Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskReplay.ShapeTables

end

section

namespace Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskReplay.ShapeTables

set_option maxRecDepth 65536
set_option maxHeartbeats 0

private theorem p073CheckedAt0 : audit (ShapeBank.check p073) 0 16 = true := by decide +kernel

private theorem p073CheckedAt16 : audit (ShapeBank.check p073) 16 16 = true := by decide +kernel

private theorem p073CheckedAt32 : audit (ShapeBank.check p073) 32 16 = true := by decide +kernel

private theorem p073CheckedAt48 : audit (ShapeBank.check p073) 48 16 = true := by decide +kernel

private theorem p073CheckedAt64 : audit (ShapeBank.check p073) 64 16 = true := by decide +kernel

private theorem p073CheckedAt80 : audit (ShapeBank.check p073) 80 16 = true := by decide +kernel

private theorem p073CheckedAt96 : audit (ShapeBank.check p073) 96 16 = true := by decide +kernel

private theorem p073CheckedAt112 : audit (ShapeBank.check p073) 112 16 = true := by decide +kernel

private theorem p073CheckedAt128 : audit (ShapeBank.check p073) 128 16 = true := by decide +kernel

private theorem p073CheckedAt144 : audit (ShapeBank.check p073) 144 16 = true := by decide +kernel

private theorem p073CheckedAt160 : audit (ShapeBank.check p073) 160 16 = true := by decide +kernel

private theorem p073CheckedAt176 : audit (ShapeBank.check p073) 176 16 = true := by decide +kernel

private theorem p073CheckedAt192 : audit (ShapeBank.check p073) 192 16 = true := by decide +kernel

private theorem p073CheckedAt208 : audit (ShapeBank.check p073) 208 16 = true := by decide +kernel

private theorem p073CheckedAt224 : audit (ShapeBank.check p073) 224 16 = true := by decide +kernel

private theorem p073CheckedAt240 : audit (ShapeBank.check p073) 240 16 = true := by decide +kernel

private theorem p073CheckedAt0Size32 : audit (ShapeBank.check p073) 0 32 = true :=
  @audit_join _ 0 16 16 p073CheckedAt0 p073CheckedAt16

private theorem p073CheckedAt32Size32 : audit (ShapeBank.check p073) 32 32 = true :=
  @audit_join _ 32 16 16 p073CheckedAt32 p073CheckedAt48

private theorem p073CheckedAt64Size32 : audit (ShapeBank.check p073) 64 32 = true :=
  @audit_join _ 64 16 16 p073CheckedAt64 p073CheckedAt80

private theorem p073CheckedAt96Size32 : audit (ShapeBank.check p073) 96 32 = true :=
  @audit_join _ 96 16 16 p073CheckedAt96 p073CheckedAt112

private theorem p073CheckedAt128Size32 : audit (ShapeBank.check p073) 128 32 = true :=
  @audit_join _ 128 16 16 p073CheckedAt128 p073CheckedAt144

private theorem p073CheckedAt160Size32 : audit (ShapeBank.check p073) 160 32 = true :=
  @audit_join _ 160 16 16 p073CheckedAt160 p073CheckedAt176

private theorem p073CheckedAt192Size32 : audit (ShapeBank.check p073) 192 32 = true :=
  @audit_join _ 192 16 16 p073CheckedAt192 p073CheckedAt208

private theorem p073CheckedAt224Size32 : audit (ShapeBank.check p073) 224 32 = true :=
  @audit_join _ 224 16 16 p073CheckedAt224 p073CheckedAt240

private theorem p073CheckedAt0Size64 : audit (ShapeBank.check p073) 0 64 = true :=
  @audit_join _ 0 32 32 p073CheckedAt0Size32 p073CheckedAt32Size32

private theorem p073CheckedAt64Size64 : audit (ShapeBank.check p073) 64 64 = true :=
  @audit_join _ 64 32 32 p073CheckedAt64Size32 p073CheckedAt96Size32

private theorem p073CheckedAt128Size64 : audit (ShapeBank.check p073) 128 64 = true :=
  @audit_join _ 128 32 32 p073CheckedAt128Size32 p073CheckedAt160Size32

private theorem p073CheckedAt192Size64 : audit (ShapeBank.check p073) 192 64 = true :=
  @audit_join _ 192 32 32 p073CheckedAt192Size32 p073CheckedAt224Size32

private theorem p073CheckedAt0Size128 : audit (ShapeBank.check p073) 0 128 = true :=
  @audit_join _ 0 64 64 p073CheckedAt0Size64 p073CheckedAt64Size64

private theorem p073CheckedAt128Size128 : audit (ShapeBank.check p073) 128 128 = true :=
  @audit_join _ 128 64 64 p073CheckedAt128Size64 p073CheckedAt192Size64

private theorem p073CheckedAt0Size256 : audit (ShapeBank.check p073) 0 256 = true :=
  @audit_join _ 0 128 128 p073CheckedAt0Size128 p073CheckedAt128Size128

theorem p073Checked : ShapeBank.Valid p073 256 :=
  fun i hi => audit_at p073CheckedAt0Size256 (Nat.zero_le i) hi

end Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskReplay.ShapeTables

end

section

namespace Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskReplay.ShapeTables

set_option maxRecDepth 65536
set_option maxHeartbeats 0

private theorem p074CheckedAt0 : audit (ShapeBank.check p074) 0 16 = true := by decide +kernel

private theorem p074CheckedAt16 : audit (ShapeBank.check p074) 16 16 = true := by decide +kernel

private theorem p074CheckedAt32 : audit (ShapeBank.check p074) 32 16 = true := by decide +kernel

private theorem p074CheckedAt48 : audit (ShapeBank.check p074) 48 16 = true := by decide +kernel

private theorem p074CheckedAt64 : audit (ShapeBank.check p074) 64 16 = true := by decide +kernel

private theorem p074CheckedAt80 : audit (ShapeBank.check p074) 80 16 = true := by decide +kernel

private theorem p074CheckedAt96 : audit (ShapeBank.check p074) 96 16 = true := by decide +kernel

private theorem p074CheckedAt112 : audit (ShapeBank.check p074) 112 16 = true := by decide +kernel

private theorem p074CheckedAt128 : audit (ShapeBank.check p074) 128 16 = true := by decide +kernel

private theorem p074CheckedAt144 : audit (ShapeBank.check p074) 144 16 = true := by decide +kernel

private theorem p074CheckedAt160 : audit (ShapeBank.check p074) 160 16 = true := by decide +kernel

private theorem p074CheckedAt176 : audit (ShapeBank.check p074) 176 16 = true := by decide +kernel

private theorem p074CheckedAt192 : audit (ShapeBank.check p074) 192 16 = true := by decide +kernel

private theorem p074CheckedAt208 : audit (ShapeBank.check p074) 208 16 = true := by decide +kernel

private theorem p074CheckedAt224 : audit (ShapeBank.check p074) 224 16 = true := by decide +kernel

private theorem p074CheckedAt240 : audit (ShapeBank.check p074) 240 16 = true := by decide +kernel

private theorem p074CheckedAt0Size32 : audit (ShapeBank.check p074) 0 32 = true :=
  @audit_join _ 0 16 16 p074CheckedAt0 p074CheckedAt16

private theorem p074CheckedAt32Size32 : audit (ShapeBank.check p074) 32 32 = true :=
  @audit_join _ 32 16 16 p074CheckedAt32 p074CheckedAt48

private theorem p074CheckedAt64Size32 : audit (ShapeBank.check p074) 64 32 = true :=
  @audit_join _ 64 16 16 p074CheckedAt64 p074CheckedAt80

private theorem p074CheckedAt96Size32 : audit (ShapeBank.check p074) 96 32 = true :=
  @audit_join _ 96 16 16 p074CheckedAt96 p074CheckedAt112

private theorem p074CheckedAt128Size32 : audit (ShapeBank.check p074) 128 32 = true :=
  @audit_join _ 128 16 16 p074CheckedAt128 p074CheckedAt144

private theorem p074CheckedAt160Size32 : audit (ShapeBank.check p074) 160 32 = true :=
  @audit_join _ 160 16 16 p074CheckedAt160 p074CheckedAt176

private theorem p074CheckedAt192Size32 : audit (ShapeBank.check p074) 192 32 = true :=
  @audit_join _ 192 16 16 p074CheckedAt192 p074CheckedAt208

private theorem p074CheckedAt224Size32 : audit (ShapeBank.check p074) 224 32 = true :=
  @audit_join _ 224 16 16 p074CheckedAt224 p074CheckedAt240

private theorem p074CheckedAt0Size64 : audit (ShapeBank.check p074) 0 64 = true :=
  @audit_join _ 0 32 32 p074CheckedAt0Size32 p074CheckedAt32Size32

private theorem p074CheckedAt64Size64 : audit (ShapeBank.check p074) 64 64 = true :=
  @audit_join _ 64 32 32 p074CheckedAt64Size32 p074CheckedAt96Size32

private theorem p074CheckedAt128Size64 : audit (ShapeBank.check p074) 128 64 = true :=
  @audit_join _ 128 32 32 p074CheckedAt128Size32 p074CheckedAt160Size32

private theorem p074CheckedAt192Size64 : audit (ShapeBank.check p074) 192 64 = true :=
  @audit_join _ 192 32 32 p074CheckedAt192Size32 p074CheckedAt224Size32

private theorem p074CheckedAt0Size128 : audit (ShapeBank.check p074) 0 128 = true :=
  @audit_join _ 0 64 64 p074CheckedAt0Size64 p074CheckedAt64Size64

private theorem p074CheckedAt128Size128 : audit (ShapeBank.check p074) 128 128 = true :=
  @audit_join _ 128 64 64 p074CheckedAt128Size64 p074CheckedAt192Size64

private theorem p074CheckedAt0Size256 : audit (ShapeBank.check p074) 0 256 = true :=
  @audit_join _ 0 128 128 p074CheckedAt0Size128 p074CheckedAt128Size128

theorem p074Checked : ShapeBank.Valid p074 256 :=
  fun i hi => audit_at p074CheckedAt0Size256 (Nat.zero_le i) hi

end Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskReplay.ShapeTables

end

section

namespace Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskReplay.ShapeTables

set_option maxRecDepth 65536
set_option maxHeartbeats 0

private theorem p075CheckedAt0 : audit (ShapeBank.check p075) 0 16 = true := by decide +kernel

private theorem p075CheckedAt16 : audit (ShapeBank.check p075) 16 16 = true := by decide +kernel

private theorem p075CheckedAt32 : audit (ShapeBank.check p075) 32 16 = true := by decide +kernel

private theorem p075CheckedAt48 : audit (ShapeBank.check p075) 48 16 = true := by decide +kernel

private theorem p075CheckedAt64 : audit (ShapeBank.check p075) 64 16 = true := by decide +kernel

private theorem p075CheckedAt80 : audit (ShapeBank.check p075) 80 16 = true := by decide +kernel

private theorem p075CheckedAt96 : audit (ShapeBank.check p075) 96 16 = true := by decide +kernel

private theorem p075CheckedAt112 : audit (ShapeBank.check p075) 112 16 = true := by decide +kernel

private theorem p075CheckedAt128 : audit (ShapeBank.check p075) 128 16 = true := by decide +kernel

private theorem p075CheckedAt144 : audit (ShapeBank.check p075) 144 16 = true := by decide +kernel

private theorem p075CheckedAt160 : audit (ShapeBank.check p075) 160 16 = true := by decide +kernel

private theorem p075CheckedAt176 : audit (ShapeBank.check p075) 176 16 = true := by decide +kernel

private theorem p075CheckedAt192 : audit (ShapeBank.check p075) 192 16 = true := by decide +kernel

private theorem p075CheckedAt208 : audit (ShapeBank.check p075) 208 16 = true := by decide +kernel

private theorem p075CheckedAt224 : audit (ShapeBank.check p075) 224 16 = true := by decide +kernel

private theorem p075CheckedAt240 : audit (ShapeBank.check p075) 240 16 = true := by decide +kernel

private theorem p075CheckedAt0Size32 : audit (ShapeBank.check p075) 0 32 = true :=
  @audit_join _ 0 16 16 p075CheckedAt0 p075CheckedAt16

private theorem p075CheckedAt32Size32 : audit (ShapeBank.check p075) 32 32 = true :=
  @audit_join _ 32 16 16 p075CheckedAt32 p075CheckedAt48

private theorem p075CheckedAt64Size32 : audit (ShapeBank.check p075) 64 32 = true :=
  @audit_join _ 64 16 16 p075CheckedAt64 p075CheckedAt80

private theorem p075CheckedAt96Size32 : audit (ShapeBank.check p075) 96 32 = true :=
  @audit_join _ 96 16 16 p075CheckedAt96 p075CheckedAt112

private theorem p075CheckedAt128Size32 : audit (ShapeBank.check p075) 128 32 = true :=
  @audit_join _ 128 16 16 p075CheckedAt128 p075CheckedAt144

private theorem p075CheckedAt160Size32 : audit (ShapeBank.check p075) 160 32 = true :=
  @audit_join _ 160 16 16 p075CheckedAt160 p075CheckedAt176

private theorem p075CheckedAt192Size32 : audit (ShapeBank.check p075) 192 32 = true :=
  @audit_join _ 192 16 16 p075CheckedAt192 p075CheckedAt208

private theorem p075CheckedAt224Size32 : audit (ShapeBank.check p075) 224 32 = true :=
  @audit_join _ 224 16 16 p075CheckedAt224 p075CheckedAt240

private theorem p075CheckedAt0Size64 : audit (ShapeBank.check p075) 0 64 = true :=
  @audit_join _ 0 32 32 p075CheckedAt0Size32 p075CheckedAt32Size32

private theorem p075CheckedAt64Size64 : audit (ShapeBank.check p075) 64 64 = true :=
  @audit_join _ 64 32 32 p075CheckedAt64Size32 p075CheckedAt96Size32

private theorem p075CheckedAt128Size64 : audit (ShapeBank.check p075) 128 64 = true :=
  @audit_join _ 128 32 32 p075CheckedAt128Size32 p075CheckedAt160Size32

private theorem p075CheckedAt192Size64 : audit (ShapeBank.check p075) 192 64 = true :=
  @audit_join _ 192 32 32 p075CheckedAt192Size32 p075CheckedAt224Size32

private theorem p075CheckedAt0Size128 : audit (ShapeBank.check p075) 0 128 = true :=
  @audit_join _ 0 64 64 p075CheckedAt0Size64 p075CheckedAt64Size64

private theorem p075CheckedAt128Size128 : audit (ShapeBank.check p075) 128 128 = true :=
  @audit_join _ 128 64 64 p075CheckedAt128Size64 p075CheckedAt192Size64

private theorem p075CheckedAt0Size256 : audit (ShapeBank.check p075) 0 256 = true :=
  @audit_join _ 0 128 128 p075CheckedAt0Size128 p075CheckedAt128Size128

theorem p075Checked : ShapeBank.Valid p075 256 :=
  fun i hi => audit_at p075CheckedAt0Size256 (Nat.zero_le i) hi

end Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskReplay.ShapeTables

end
