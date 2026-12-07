-- Adapted from LOT o145, 15bdda61 at 15bdda615153, Submission/Obl/Piccirillo__shearedGridReducedLeeRank/ShapeTables/Check/P032To035.lean.
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskShapeBank
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.ShapeTables.Data.P032To035

section

namespace Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskReplay.ShapeTables

set_option maxRecDepth 65536
set_option maxHeartbeats 0

private theorem p032CheckedAt0 : audit (ShapeBank.check p032) 0 16 = true := by decide +kernel

private theorem p032CheckedAt16 : audit (ShapeBank.check p032) 16 16 = true := by decide +kernel

private theorem p032CheckedAt32 : audit (ShapeBank.check p032) 32 16 = true := by decide +kernel

private theorem p032CheckedAt48 : audit (ShapeBank.check p032) 48 16 = true := by decide +kernel

private theorem p032CheckedAt64 : audit (ShapeBank.check p032) 64 16 = true := by decide +kernel

private theorem p032CheckedAt80 : audit (ShapeBank.check p032) 80 16 = true := by decide +kernel

private theorem p032CheckedAt96 : audit (ShapeBank.check p032) 96 16 = true := by decide +kernel

private theorem p032CheckedAt112 : audit (ShapeBank.check p032) 112 16 = true := by decide +kernel

private theorem p032CheckedAt128 : audit (ShapeBank.check p032) 128 16 = true := by decide +kernel

private theorem p032CheckedAt144 : audit (ShapeBank.check p032) 144 16 = true := by decide +kernel

private theorem p032CheckedAt160 : audit (ShapeBank.check p032) 160 16 = true := by decide +kernel

private theorem p032CheckedAt176 : audit (ShapeBank.check p032) 176 16 = true := by decide +kernel

private theorem p032CheckedAt192 : audit (ShapeBank.check p032) 192 16 = true := by decide +kernel

private theorem p032CheckedAt208 : audit (ShapeBank.check p032) 208 16 = true := by decide +kernel

private theorem p032CheckedAt224 : audit (ShapeBank.check p032) 224 16 = true := by decide +kernel

private theorem p032CheckedAt240 : audit (ShapeBank.check p032) 240 16 = true := by decide +kernel

private theorem p032CheckedAt0Size32 : audit (ShapeBank.check p032) 0 32 = true :=
  @audit_join _ 0 16 16 p032CheckedAt0 p032CheckedAt16

private theorem p032CheckedAt32Size32 : audit (ShapeBank.check p032) 32 32 = true :=
  @audit_join _ 32 16 16 p032CheckedAt32 p032CheckedAt48

private theorem p032CheckedAt64Size32 : audit (ShapeBank.check p032) 64 32 = true :=
  @audit_join _ 64 16 16 p032CheckedAt64 p032CheckedAt80

private theorem p032CheckedAt96Size32 : audit (ShapeBank.check p032) 96 32 = true :=
  @audit_join _ 96 16 16 p032CheckedAt96 p032CheckedAt112

private theorem p032CheckedAt128Size32 : audit (ShapeBank.check p032) 128 32 = true :=
  @audit_join _ 128 16 16 p032CheckedAt128 p032CheckedAt144

private theorem p032CheckedAt160Size32 : audit (ShapeBank.check p032) 160 32 = true :=
  @audit_join _ 160 16 16 p032CheckedAt160 p032CheckedAt176

private theorem p032CheckedAt192Size32 : audit (ShapeBank.check p032) 192 32 = true :=
  @audit_join _ 192 16 16 p032CheckedAt192 p032CheckedAt208

private theorem p032CheckedAt224Size32 : audit (ShapeBank.check p032) 224 32 = true :=
  @audit_join _ 224 16 16 p032CheckedAt224 p032CheckedAt240

private theorem p032CheckedAt0Size64 : audit (ShapeBank.check p032) 0 64 = true :=
  @audit_join _ 0 32 32 p032CheckedAt0Size32 p032CheckedAt32Size32

private theorem p032CheckedAt64Size64 : audit (ShapeBank.check p032) 64 64 = true :=
  @audit_join _ 64 32 32 p032CheckedAt64Size32 p032CheckedAt96Size32

private theorem p032CheckedAt128Size64 : audit (ShapeBank.check p032) 128 64 = true :=
  @audit_join _ 128 32 32 p032CheckedAt128Size32 p032CheckedAt160Size32

private theorem p032CheckedAt192Size64 : audit (ShapeBank.check p032) 192 64 = true :=
  @audit_join _ 192 32 32 p032CheckedAt192Size32 p032CheckedAt224Size32

private theorem p032CheckedAt0Size128 : audit (ShapeBank.check p032) 0 128 = true :=
  @audit_join _ 0 64 64 p032CheckedAt0Size64 p032CheckedAt64Size64

private theorem p032CheckedAt128Size128 : audit (ShapeBank.check p032) 128 128 = true :=
  @audit_join _ 128 64 64 p032CheckedAt128Size64 p032CheckedAt192Size64

private theorem p032CheckedAt0Size256 : audit (ShapeBank.check p032) 0 256 = true :=
  @audit_join _ 0 128 128 p032CheckedAt0Size128 p032CheckedAt128Size128

theorem p032Checked : ShapeBank.Valid p032 256 :=
  fun i hi => audit_at p032CheckedAt0Size256 (Nat.zero_le i) hi

end Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskReplay.ShapeTables

end

section

namespace Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskReplay.ShapeTables

set_option maxRecDepth 65536
set_option maxHeartbeats 0

private theorem p033CheckedAt0 : audit (ShapeBank.check p033) 0 16 = true := by decide +kernel

private theorem p033CheckedAt16 : audit (ShapeBank.check p033) 16 16 = true := by decide +kernel

private theorem p033CheckedAt32 : audit (ShapeBank.check p033) 32 16 = true := by decide +kernel

private theorem p033CheckedAt48 : audit (ShapeBank.check p033) 48 16 = true := by decide +kernel

private theorem p033CheckedAt64 : audit (ShapeBank.check p033) 64 16 = true := by decide +kernel

private theorem p033CheckedAt80 : audit (ShapeBank.check p033) 80 16 = true := by decide +kernel

private theorem p033CheckedAt96 : audit (ShapeBank.check p033) 96 16 = true := by decide +kernel

private theorem p033CheckedAt112 : audit (ShapeBank.check p033) 112 16 = true := by decide +kernel

private theorem p033CheckedAt128 : audit (ShapeBank.check p033) 128 16 = true := by decide +kernel

private theorem p033CheckedAt144 : audit (ShapeBank.check p033) 144 16 = true := by decide +kernel

private theorem p033CheckedAt160 : audit (ShapeBank.check p033) 160 16 = true := by decide +kernel

private theorem p033CheckedAt176 : audit (ShapeBank.check p033) 176 16 = true := by decide +kernel

private theorem p033CheckedAt192 : audit (ShapeBank.check p033) 192 16 = true := by decide +kernel

private theorem p033CheckedAt208 : audit (ShapeBank.check p033) 208 16 = true := by decide +kernel

private theorem p033CheckedAt224 : audit (ShapeBank.check p033) 224 16 = true := by decide +kernel

private theorem p033CheckedAt240 : audit (ShapeBank.check p033) 240 16 = true := by decide +kernel

private theorem p033CheckedAt0Size32 : audit (ShapeBank.check p033) 0 32 = true :=
  @audit_join _ 0 16 16 p033CheckedAt0 p033CheckedAt16

private theorem p033CheckedAt32Size32 : audit (ShapeBank.check p033) 32 32 = true :=
  @audit_join _ 32 16 16 p033CheckedAt32 p033CheckedAt48

private theorem p033CheckedAt64Size32 : audit (ShapeBank.check p033) 64 32 = true :=
  @audit_join _ 64 16 16 p033CheckedAt64 p033CheckedAt80

private theorem p033CheckedAt96Size32 : audit (ShapeBank.check p033) 96 32 = true :=
  @audit_join _ 96 16 16 p033CheckedAt96 p033CheckedAt112

private theorem p033CheckedAt128Size32 : audit (ShapeBank.check p033) 128 32 = true :=
  @audit_join _ 128 16 16 p033CheckedAt128 p033CheckedAt144

private theorem p033CheckedAt160Size32 : audit (ShapeBank.check p033) 160 32 = true :=
  @audit_join _ 160 16 16 p033CheckedAt160 p033CheckedAt176

private theorem p033CheckedAt192Size32 : audit (ShapeBank.check p033) 192 32 = true :=
  @audit_join _ 192 16 16 p033CheckedAt192 p033CheckedAt208

private theorem p033CheckedAt224Size32 : audit (ShapeBank.check p033) 224 32 = true :=
  @audit_join _ 224 16 16 p033CheckedAt224 p033CheckedAt240

private theorem p033CheckedAt0Size64 : audit (ShapeBank.check p033) 0 64 = true :=
  @audit_join _ 0 32 32 p033CheckedAt0Size32 p033CheckedAt32Size32

private theorem p033CheckedAt64Size64 : audit (ShapeBank.check p033) 64 64 = true :=
  @audit_join _ 64 32 32 p033CheckedAt64Size32 p033CheckedAt96Size32

private theorem p033CheckedAt128Size64 : audit (ShapeBank.check p033) 128 64 = true :=
  @audit_join _ 128 32 32 p033CheckedAt128Size32 p033CheckedAt160Size32

private theorem p033CheckedAt192Size64 : audit (ShapeBank.check p033) 192 64 = true :=
  @audit_join _ 192 32 32 p033CheckedAt192Size32 p033CheckedAt224Size32

private theorem p033CheckedAt0Size128 : audit (ShapeBank.check p033) 0 128 = true :=
  @audit_join _ 0 64 64 p033CheckedAt0Size64 p033CheckedAt64Size64

private theorem p033CheckedAt128Size128 : audit (ShapeBank.check p033) 128 128 = true :=
  @audit_join _ 128 64 64 p033CheckedAt128Size64 p033CheckedAt192Size64

private theorem p033CheckedAt0Size256 : audit (ShapeBank.check p033) 0 256 = true :=
  @audit_join _ 0 128 128 p033CheckedAt0Size128 p033CheckedAt128Size128

theorem p033Checked : ShapeBank.Valid p033 256 :=
  fun i hi => audit_at p033CheckedAt0Size256 (Nat.zero_le i) hi

end Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskReplay.ShapeTables

end

section

namespace Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskReplay.ShapeTables

set_option maxRecDepth 65536
set_option maxHeartbeats 0

private theorem p034CheckedAt0 : audit (ShapeBank.check p034) 0 16 = true := by decide +kernel

private theorem p034CheckedAt16 : audit (ShapeBank.check p034) 16 16 = true := by decide +kernel

private theorem p034CheckedAt32 : audit (ShapeBank.check p034) 32 16 = true := by decide +kernel

private theorem p034CheckedAt48 : audit (ShapeBank.check p034) 48 16 = true := by decide +kernel

private theorem p034CheckedAt64 : audit (ShapeBank.check p034) 64 16 = true := by decide +kernel

private theorem p034CheckedAt80 : audit (ShapeBank.check p034) 80 16 = true := by decide +kernel

private theorem p034CheckedAt96 : audit (ShapeBank.check p034) 96 16 = true := by decide +kernel

private theorem p034CheckedAt112 : audit (ShapeBank.check p034) 112 16 = true := by decide +kernel

private theorem p034CheckedAt128 : audit (ShapeBank.check p034) 128 16 = true := by decide +kernel

private theorem p034CheckedAt144 : audit (ShapeBank.check p034) 144 16 = true := by decide +kernel

private theorem p034CheckedAt160 : audit (ShapeBank.check p034) 160 16 = true := by decide +kernel

private theorem p034CheckedAt176 : audit (ShapeBank.check p034) 176 16 = true := by decide +kernel

private theorem p034CheckedAt192 : audit (ShapeBank.check p034) 192 16 = true := by decide +kernel

private theorem p034CheckedAt208 : audit (ShapeBank.check p034) 208 16 = true := by decide +kernel

private theorem p034CheckedAt224 : audit (ShapeBank.check p034) 224 16 = true := by decide +kernel

private theorem p034CheckedAt240 : audit (ShapeBank.check p034) 240 16 = true := by decide +kernel

private theorem p034CheckedAt0Size32 : audit (ShapeBank.check p034) 0 32 = true :=
  @audit_join _ 0 16 16 p034CheckedAt0 p034CheckedAt16

private theorem p034CheckedAt32Size32 : audit (ShapeBank.check p034) 32 32 = true :=
  @audit_join _ 32 16 16 p034CheckedAt32 p034CheckedAt48

private theorem p034CheckedAt64Size32 : audit (ShapeBank.check p034) 64 32 = true :=
  @audit_join _ 64 16 16 p034CheckedAt64 p034CheckedAt80

private theorem p034CheckedAt96Size32 : audit (ShapeBank.check p034) 96 32 = true :=
  @audit_join _ 96 16 16 p034CheckedAt96 p034CheckedAt112

private theorem p034CheckedAt128Size32 : audit (ShapeBank.check p034) 128 32 = true :=
  @audit_join _ 128 16 16 p034CheckedAt128 p034CheckedAt144

private theorem p034CheckedAt160Size32 : audit (ShapeBank.check p034) 160 32 = true :=
  @audit_join _ 160 16 16 p034CheckedAt160 p034CheckedAt176

private theorem p034CheckedAt192Size32 : audit (ShapeBank.check p034) 192 32 = true :=
  @audit_join _ 192 16 16 p034CheckedAt192 p034CheckedAt208

private theorem p034CheckedAt224Size32 : audit (ShapeBank.check p034) 224 32 = true :=
  @audit_join _ 224 16 16 p034CheckedAt224 p034CheckedAt240

private theorem p034CheckedAt0Size64 : audit (ShapeBank.check p034) 0 64 = true :=
  @audit_join _ 0 32 32 p034CheckedAt0Size32 p034CheckedAt32Size32

private theorem p034CheckedAt64Size64 : audit (ShapeBank.check p034) 64 64 = true :=
  @audit_join _ 64 32 32 p034CheckedAt64Size32 p034CheckedAt96Size32

private theorem p034CheckedAt128Size64 : audit (ShapeBank.check p034) 128 64 = true :=
  @audit_join _ 128 32 32 p034CheckedAt128Size32 p034CheckedAt160Size32

private theorem p034CheckedAt192Size64 : audit (ShapeBank.check p034) 192 64 = true :=
  @audit_join _ 192 32 32 p034CheckedAt192Size32 p034CheckedAt224Size32

private theorem p034CheckedAt0Size128 : audit (ShapeBank.check p034) 0 128 = true :=
  @audit_join _ 0 64 64 p034CheckedAt0Size64 p034CheckedAt64Size64

private theorem p034CheckedAt128Size128 : audit (ShapeBank.check p034) 128 128 = true :=
  @audit_join _ 128 64 64 p034CheckedAt128Size64 p034CheckedAt192Size64

private theorem p034CheckedAt0Size256 : audit (ShapeBank.check p034) 0 256 = true :=
  @audit_join _ 0 128 128 p034CheckedAt0Size128 p034CheckedAt128Size128

theorem p034Checked : ShapeBank.Valid p034 256 :=
  fun i hi => audit_at p034CheckedAt0Size256 (Nat.zero_le i) hi

end Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskReplay.ShapeTables

end

section

namespace Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskReplay.ShapeTables

set_option maxRecDepth 65536
set_option maxHeartbeats 0

private theorem p035CheckedAt0 : audit (ShapeBank.check p035) 0 16 = true := by decide +kernel

private theorem p035CheckedAt16 : audit (ShapeBank.check p035) 16 16 = true := by decide +kernel

private theorem p035CheckedAt32 : audit (ShapeBank.check p035) 32 16 = true := by decide +kernel

private theorem p035CheckedAt48 : audit (ShapeBank.check p035) 48 16 = true := by decide +kernel

private theorem p035CheckedAt64 : audit (ShapeBank.check p035) 64 16 = true := by decide +kernel

private theorem p035CheckedAt80 : audit (ShapeBank.check p035) 80 16 = true := by decide +kernel

private theorem p035CheckedAt96 : audit (ShapeBank.check p035) 96 16 = true := by decide +kernel

private theorem p035CheckedAt112 : audit (ShapeBank.check p035) 112 16 = true := by decide +kernel

private theorem p035CheckedAt128 : audit (ShapeBank.check p035) 128 16 = true := by decide +kernel

private theorem p035CheckedAt144 : audit (ShapeBank.check p035) 144 16 = true := by decide +kernel

private theorem p035CheckedAt160 : audit (ShapeBank.check p035) 160 16 = true := by decide +kernel

private theorem p035CheckedAt176 : audit (ShapeBank.check p035) 176 16 = true := by decide +kernel

private theorem p035CheckedAt192 : audit (ShapeBank.check p035) 192 16 = true := by decide +kernel

private theorem p035CheckedAt208 : audit (ShapeBank.check p035) 208 16 = true := by decide +kernel

private theorem p035CheckedAt224 : audit (ShapeBank.check p035) 224 16 = true := by decide +kernel

private theorem p035CheckedAt240 : audit (ShapeBank.check p035) 240 16 = true := by decide +kernel

private theorem p035CheckedAt0Size32 : audit (ShapeBank.check p035) 0 32 = true :=
  @audit_join _ 0 16 16 p035CheckedAt0 p035CheckedAt16

private theorem p035CheckedAt32Size32 : audit (ShapeBank.check p035) 32 32 = true :=
  @audit_join _ 32 16 16 p035CheckedAt32 p035CheckedAt48

private theorem p035CheckedAt64Size32 : audit (ShapeBank.check p035) 64 32 = true :=
  @audit_join _ 64 16 16 p035CheckedAt64 p035CheckedAt80

private theorem p035CheckedAt96Size32 : audit (ShapeBank.check p035) 96 32 = true :=
  @audit_join _ 96 16 16 p035CheckedAt96 p035CheckedAt112

private theorem p035CheckedAt128Size32 : audit (ShapeBank.check p035) 128 32 = true :=
  @audit_join _ 128 16 16 p035CheckedAt128 p035CheckedAt144

private theorem p035CheckedAt160Size32 : audit (ShapeBank.check p035) 160 32 = true :=
  @audit_join _ 160 16 16 p035CheckedAt160 p035CheckedAt176

private theorem p035CheckedAt192Size32 : audit (ShapeBank.check p035) 192 32 = true :=
  @audit_join _ 192 16 16 p035CheckedAt192 p035CheckedAt208

private theorem p035CheckedAt224Size32 : audit (ShapeBank.check p035) 224 32 = true :=
  @audit_join _ 224 16 16 p035CheckedAt224 p035CheckedAt240

private theorem p035CheckedAt0Size64 : audit (ShapeBank.check p035) 0 64 = true :=
  @audit_join _ 0 32 32 p035CheckedAt0Size32 p035CheckedAt32Size32

private theorem p035CheckedAt64Size64 : audit (ShapeBank.check p035) 64 64 = true :=
  @audit_join _ 64 32 32 p035CheckedAt64Size32 p035CheckedAt96Size32

private theorem p035CheckedAt128Size64 : audit (ShapeBank.check p035) 128 64 = true :=
  @audit_join _ 128 32 32 p035CheckedAt128Size32 p035CheckedAt160Size32

private theorem p035CheckedAt192Size64 : audit (ShapeBank.check p035) 192 64 = true :=
  @audit_join _ 192 32 32 p035CheckedAt192Size32 p035CheckedAt224Size32

private theorem p035CheckedAt0Size128 : audit (ShapeBank.check p035) 0 128 = true :=
  @audit_join _ 0 64 64 p035CheckedAt0Size64 p035CheckedAt64Size64

private theorem p035CheckedAt128Size128 : audit (ShapeBank.check p035) 128 128 = true :=
  @audit_join _ 128 64 64 p035CheckedAt128Size64 p035CheckedAt192Size64

private theorem p035CheckedAt0Size256 : audit (ShapeBank.check p035) 0 256 = true :=
  @audit_join _ 0 128 128 p035CheckedAt0Size128 p035CheckedAt128Size128

theorem p035Checked : ShapeBank.Valid p035 256 :=
  fun i hi => audit_at p035CheckedAt0Size256 (Nat.zero_le i) hi

end Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskReplay.ShapeTables

end
