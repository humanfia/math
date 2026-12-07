-- Adapted from LOT o145, 15bdda61 at 15bdda615153, Submission/Obl/Piccirillo__shearedGridReducedLeeRank/ShapeTables/Check/P028To031.lean.
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskShapeBank
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.ShapeTables.Data.P028To031

section

namespace Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskReplay.ShapeTables

set_option maxRecDepth 65536
set_option maxHeartbeats 0

private theorem p028CheckedAt0 : audit (ShapeBank.check p028) 0 16 = true := by decide +kernel

private theorem p028CheckedAt16 : audit (ShapeBank.check p028) 16 16 = true := by decide +kernel

private theorem p028CheckedAt32 : audit (ShapeBank.check p028) 32 16 = true := by decide +kernel

private theorem p028CheckedAt48 : audit (ShapeBank.check p028) 48 16 = true := by decide +kernel

private theorem p028CheckedAt64 : audit (ShapeBank.check p028) 64 16 = true := by decide +kernel

private theorem p028CheckedAt80 : audit (ShapeBank.check p028) 80 16 = true := by decide +kernel

private theorem p028CheckedAt96 : audit (ShapeBank.check p028) 96 16 = true := by decide +kernel

private theorem p028CheckedAt112 : audit (ShapeBank.check p028) 112 16 = true := by decide +kernel

private theorem p028CheckedAt128 : audit (ShapeBank.check p028) 128 16 = true := by decide +kernel

private theorem p028CheckedAt144 : audit (ShapeBank.check p028) 144 16 = true := by decide +kernel

private theorem p028CheckedAt160 : audit (ShapeBank.check p028) 160 16 = true := by decide +kernel

private theorem p028CheckedAt176 : audit (ShapeBank.check p028) 176 16 = true := by decide +kernel

private theorem p028CheckedAt192 : audit (ShapeBank.check p028) 192 16 = true := by decide +kernel

private theorem p028CheckedAt208 : audit (ShapeBank.check p028) 208 16 = true := by decide +kernel

private theorem p028CheckedAt224 : audit (ShapeBank.check p028) 224 16 = true := by decide +kernel

private theorem p028CheckedAt240 : audit (ShapeBank.check p028) 240 16 = true := by decide +kernel

private theorem p028CheckedAt0Size32 : audit (ShapeBank.check p028) 0 32 = true :=
  @audit_join _ 0 16 16 p028CheckedAt0 p028CheckedAt16

private theorem p028CheckedAt32Size32 : audit (ShapeBank.check p028) 32 32 = true :=
  @audit_join _ 32 16 16 p028CheckedAt32 p028CheckedAt48

private theorem p028CheckedAt64Size32 : audit (ShapeBank.check p028) 64 32 = true :=
  @audit_join _ 64 16 16 p028CheckedAt64 p028CheckedAt80

private theorem p028CheckedAt96Size32 : audit (ShapeBank.check p028) 96 32 = true :=
  @audit_join _ 96 16 16 p028CheckedAt96 p028CheckedAt112

private theorem p028CheckedAt128Size32 : audit (ShapeBank.check p028) 128 32 = true :=
  @audit_join _ 128 16 16 p028CheckedAt128 p028CheckedAt144

private theorem p028CheckedAt160Size32 : audit (ShapeBank.check p028) 160 32 = true :=
  @audit_join _ 160 16 16 p028CheckedAt160 p028CheckedAt176

private theorem p028CheckedAt192Size32 : audit (ShapeBank.check p028) 192 32 = true :=
  @audit_join _ 192 16 16 p028CheckedAt192 p028CheckedAt208

private theorem p028CheckedAt224Size32 : audit (ShapeBank.check p028) 224 32 = true :=
  @audit_join _ 224 16 16 p028CheckedAt224 p028CheckedAt240

private theorem p028CheckedAt0Size64 : audit (ShapeBank.check p028) 0 64 = true :=
  @audit_join _ 0 32 32 p028CheckedAt0Size32 p028CheckedAt32Size32

private theorem p028CheckedAt64Size64 : audit (ShapeBank.check p028) 64 64 = true :=
  @audit_join _ 64 32 32 p028CheckedAt64Size32 p028CheckedAt96Size32

private theorem p028CheckedAt128Size64 : audit (ShapeBank.check p028) 128 64 = true :=
  @audit_join _ 128 32 32 p028CheckedAt128Size32 p028CheckedAt160Size32

private theorem p028CheckedAt192Size64 : audit (ShapeBank.check p028) 192 64 = true :=
  @audit_join _ 192 32 32 p028CheckedAt192Size32 p028CheckedAt224Size32

private theorem p028CheckedAt0Size128 : audit (ShapeBank.check p028) 0 128 = true :=
  @audit_join _ 0 64 64 p028CheckedAt0Size64 p028CheckedAt64Size64

private theorem p028CheckedAt128Size128 : audit (ShapeBank.check p028) 128 128 = true :=
  @audit_join _ 128 64 64 p028CheckedAt128Size64 p028CheckedAt192Size64

private theorem p028CheckedAt0Size256 : audit (ShapeBank.check p028) 0 256 = true :=
  @audit_join _ 0 128 128 p028CheckedAt0Size128 p028CheckedAt128Size128

theorem p028Checked : ShapeBank.Valid p028 256 :=
  fun i hi => audit_at p028CheckedAt0Size256 (Nat.zero_le i) hi

end Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskReplay.ShapeTables

end

section

namespace Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskReplay.ShapeTables

set_option maxRecDepth 65536
set_option maxHeartbeats 0

private theorem p029CheckedAt0 : audit (ShapeBank.check p029) 0 16 = true := by decide +kernel

private theorem p029CheckedAt16 : audit (ShapeBank.check p029) 16 16 = true := by decide +kernel

private theorem p029CheckedAt32 : audit (ShapeBank.check p029) 32 16 = true := by decide +kernel

private theorem p029CheckedAt48 : audit (ShapeBank.check p029) 48 16 = true := by decide +kernel

private theorem p029CheckedAt64 : audit (ShapeBank.check p029) 64 16 = true := by decide +kernel

private theorem p029CheckedAt80 : audit (ShapeBank.check p029) 80 16 = true := by decide +kernel

private theorem p029CheckedAt96 : audit (ShapeBank.check p029) 96 16 = true := by decide +kernel

private theorem p029CheckedAt112 : audit (ShapeBank.check p029) 112 16 = true := by decide +kernel

private theorem p029CheckedAt128 : audit (ShapeBank.check p029) 128 16 = true := by decide +kernel

private theorem p029CheckedAt144 : audit (ShapeBank.check p029) 144 16 = true := by decide +kernel

private theorem p029CheckedAt160 : audit (ShapeBank.check p029) 160 16 = true := by decide +kernel

private theorem p029CheckedAt176 : audit (ShapeBank.check p029) 176 16 = true := by decide +kernel

private theorem p029CheckedAt192 : audit (ShapeBank.check p029) 192 16 = true := by decide +kernel

private theorem p029CheckedAt208 : audit (ShapeBank.check p029) 208 16 = true := by decide +kernel

private theorem p029CheckedAt224 : audit (ShapeBank.check p029) 224 16 = true := by decide +kernel

private theorem p029CheckedAt240 : audit (ShapeBank.check p029) 240 16 = true := by decide +kernel

private theorem p029CheckedAt0Size32 : audit (ShapeBank.check p029) 0 32 = true :=
  @audit_join _ 0 16 16 p029CheckedAt0 p029CheckedAt16

private theorem p029CheckedAt32Size32 : audit (ShapeBank.check p029) 32 32 = true :=
  @audit_join _ 32 16 16 p029CheckedAt32 p029CheckedAt48

private theorem p029CheckedAt64Size32 : audit (ShapeBank.check p029) 64 32 = true :=
  @audit_join _ 64 16 16 p029CheckedAt64 p029CheckedAt80

private theorem p029CheckedAt96Size32 : audit (ShapeBank.check p029) 96 32 = true :=
  @audit_join _ 96 16 16 p029CheckedAt96 p029CheckedAt112

private theorem p029CheckedAt128Size32 : audit (ShapeBank.check p029) 128 32 = true :=
  @audit_join _ 128 16 16 p029CheckedAt128 p029CheckedAt144

private theorem p029CheckedAt160Size32 : audit (ShapeBank.check p029) 160 32 = true :=
  @audit_join _ 160 16 16 p029CheckedAt160 p029CheckedAt176

private theorem p029CheckedAt192Size32 : audit (ShapeBank.check p029) 192 32 = true :=
  @audit_join _ 192 16 16 p029CheckedAt192 p029CheckedAt208

private theorem p029CheckedAt224Size32 : audit (ShapeBank.check p029) 224 32 = true :=
  @audit_join _ 224 16 16 p029CheckedAt224 p029CheckedAt240

private theorem p029CheckedAt0Size64 : audit (ShapeBank.check p029) 0 64 = true :=
  @audit_join _ 0 32 32 p029CheckedAt0Size32 p029CheckedAt32Size32

private theorem p029CheckedAt64Size64 : audit (ShapeBank.check p029) 64 64 = true :=
  @audit_join _ 64 32 32 p029CheckedAt64Size32 p029CheckedAt96Size32

private theorem p029CheckedAt128Size64 : audit (ShapeBank.check p029) 128 64 = true :=
  @audit_join _ 128 32 32 p029CheckedAt128Size32 p029CheckedAt160Size32

private theorem p029CheckedAt192Size64 : audit (ShapeBank.check p029) 192 64 = true :=
  @audit_join _ 192 32 32 p029CheckedAt192Size32 p029CheckedAt224Size32

private theorem p029CheckedAt0Size128 : audit (ShapeBank.check p029) 0 128 = true :=
  @audit_join _ 0 64 64 p029CheckedAt0Size64 p029CheckedAt64Size64

private theorem p029CheckedAt128Size128 : audit (ShapeBank.check p029) 128 128 = true :=
  @audit_join _ 128 64 64 p029CheckedAt128Size64 p029CheckedAt192Size64

private theorem p029CheckedAt0Size256 : audit (ShapeBank.check p029) 0 256 = true :=
  @audit_join _ 0 128 128 p029CheckedAt0Size128 p029CheckedAt128Size128

theorem p029Checked : ShapeBank.Valid p029 256 :=
  fun i hi => audit_at p029CheckedAt0Size256 (Nat.zero_le i) hi

end Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskReplay.ShapeTables

end

section

namespace Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskReplay.ShapeTables

set_option maxRecDepth 65536
set_option maxHeartbeats 0

private theorem p030CheckedAt0 : audit (ShapeBank.check p030) 0 16 = true := by decide +kernel

private theorem p030CheckedAt16 : audit (ShapeBank.check p030) 16 16 = true := by decide +kernel

private theorem p030CheckedAt32 : audit (ShapeBank.check p030) 32 16 = true := by decide +kernel

private theorem p030CheckedAt48 : audit (ShapeBank.check p030) 48 16 = true := by decide +kernel

private theorem p030CheckedAt64 : audit (ShapeBank.check p030) 64 16 = true := by decide +kernel

private theorem p030CheckedAt80 : audit (ShapeBank.check p030) 80 16 = true := by decide +kernel

private theorem p030CheckedAt96 : audit (ShapeBank.check p030) 96 16 = true := by decide +kernel

private theorem p030CheckedAt112 : audit (ShapeBank.check p030) 112 16 = true := by decide +kernel

private theorem p030CheckedAt128 : audit (ShapeBank.check p030) 128 16 = true := by decide +kernel

private theorem p030CheckedAt144 : audit (ShapeBank.check p030) 144 16 = true := by decide +kernel

private theorem p030CheckedAt160 : audit (ShapeBank.check p030) 160 16 = true := by decide +kernel

private theorem p030CheckedAt176 : audit (ShapeBank.check p030) 176 16 = true := by decide +kernel

private theorem p030CheckedAt192 : audit (ShapeBank.check p030) 192 16 = true := by decide +kernel

private theorem p030CheckedAt208 : audit (ShapeBank.check p030) 208 16 = true := by decide +kernel

private theorem p030CheckedAt224 : audit (ShapeBank.check p030) 224 16 = true := by decide +kernel

private theorem p030CheckedAt240 : audit (ShapeBank.check p030) 240 16 = true := by decide +kernel

private theorem p030CheckedAt0Size32 : audit (ShapeBank.check p030) 0 32 = true :=
  @audit_join _ 0 16 16 p030CheckedAt0 p030CheckedAt16

private theorem p030CheckedAt32Size32 : audit (ShapeBank.check p030) 32 32 = true :=
  @audit_join _ 32 16 16 p030CheckedAt32 p030CheckedAt48

private theorem p030CheckedAt64Size32 : audit (ShapeBank.check p030) 64 32 = true :=
  @audit_join _ 64 16 16 p030CheckedAt64 p030CheckedAt80

private theorem p030CheckedAt96Size32 : audit (ShapeBank.check p030) 96 32 = true :=
  @audit_join _ 96 16 16 p030CheckedAt96 p030CheckedAt112

private theorem p030CheckedAt128Size32 : audit (ShapeBank.check p030) 128 32 = true :=
  @audit_join _ 128 16 16 p030CheckedAt128 p030CheckedAt144

private theorem p030CheckedAt160Size32 : audit (ShapeBank.check p030) 160 32 = true :=
  @audit_join _ 160 16 16 p030CheckedAt160 p030CheckedAt176

private theorem p030CheckedAt192Size32 : audit (ShapeBank.check p030) 192 32 = true :=
  @audit_join _ 192 16 16 p030CheckedAt192 p030CheckedAt208

private theorem p030CheckedAt224Size32 : audit (ShapeBank.check p030) 224 32 = true :=
  @audit_join _ 224 16 16 p030CheckedAt224 p030CheckedAt240

private theorem p030CheckedAt0Size64 : audit (ShapeBank.check p030) 0 64 = true :=
  @audit_join _ 0 32 32 p030CheckedAt0Size32 p030CheckedAt32Size32

private theorem p030CheckedAt64Size64 : audit (ShapeBank.check p030) 64 64 = true :=
  @audit_join _ 64 32 32 p030CheckedAt64Size32 p030CheckedAt96Size32

private theorem p030CheckedAt128Size64 : audit (ShapeBank.check p030) 128 64 = true :=
  @audit_join _ 128 32 32 p030CheckedAt128Size32 p030CheckedAt160Size32

private theorem p030CheckedAt192Size64 : audit (ShapeBank.check p030) 192 64 = true :=
  @audit_join _ 192 32 32 p030CheckedAt192Size32 p030CheckedAt224Size32

private theorem p030CheckedAt0Size128 : audit (ShapeBank.check p030) 0 128 = true :=
  @audit_join _ 0 64 64 p030CheckedAt0Size64 p030CheckedAt64Size64

private theorem p030CheckedAt128Size128 : audit (ShapeBank.check p030) 128 128 = true :=
  @audit_join _ 128 64 64 p030CheckedAt128Size64 p030CheckedAt192Size64

private theorem p030CheckedAt0Size256 : audit (ShapeBank.check p030) 0 256 = true :=
  @audit_join _ 0 128 128 p030CheckedAt0Size128 p030CheckedAt128Size128

theorem p030Checked : ShapeBank.Valid p030 256 :=
  fun i hi => audit_at p030CheckedAt0Size256 (Nat.zero_le i) hi

end Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskReplay.ShapeTables

end

section

namespace Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskReplay.ShapeTables

set_option maxRecDepth 65536
set_option maxHeartbeats 0

private theorem p031CheckedAt0 : audit (ShapeBank.check p031) 0 16 = true := by decide +kernel

private theorem p031CheckedAt16 : audit (ShapeBank.check p031) 16 16 = true := by decide +kernel

private theorem p031CheckedAt32 : audit (ShapeBank.check p031) 32 16 = true := by decide +kernel

private theorem p031CheckedAt48 : audit (ShapeBank.check p031) 48 16 = true := by decide +kernel

private theorem p031CheckedAt64 : audit (ShapeBank.check p031) 64 16 = true := by decide +kernel

private theorem p031CheckedAt80 : audit (ShapeBank.check p031) 80 16 = true := by decide +kernel

private theorem p031CheckedAt96 : audit (ShapeBank.check p031) 96 16 = true := by decide +kernel

private theorem p031CheckedAt112 : audit (ShapeBank.check p031) 112 16 = true := by decide +kernel

private theorem p031CheckedAt128 : audit (ShapeBank.check p031) 128 16 = true := by decide +kernel

private theorem p031CheckedAt144 : audit (ShapeBank.check p031) 144 16 = true := by decide +kernel

private theorem p031CheckedAt160 : audit (ShapeBank.check p031) 160 16 = true := by decide +kernel

private theorem p031CheckedAt176 : audit (ShapeBank.check p031) 176 16 = true := by decide +kernel

private theorem p031CheckedAt192 : audit (ShapeBank.check p031) 192 16 = true := by decide +kernel

private theorem p031CheckedAt208 : audit (ShapeBank.check p031) 208 16 = true := by decide +kernel

private theorem p031CheckedAt224 : audit (ShapeBank.check p031) 224 16 = true := by decide +kernel

private theorem p031CheckedAt240 : audit (ShapeBank.check p031) 240 16 = true := by decide +kernel

private theorem p031CheckedAt0Size32 : audit (ShapeBank.check p031) 0 32 = true :=
  @audit_join _ 0 16 16 p031CheckedAt0 p031CheckedAt16

private theorem p031CheckedAt32Size32 : audit (ShapeBank.check p031) 32 32 = true :=
  @audit_join _ 32 16 16 p031CheckedAt32 p031CheckedAt48

private theorem p031CheckedAt64Size32 : audit (ShapeBank.check p031) 64 32 = true :=
  @audit_join _ 64 16 16 p031CheckedAt64 p031CheckedAt80

private theorem p031CheckedAt96Size32 : audit (ShapeBank.check p031) 96 32 = true :=
  @audit_join _ 96 16 16 p031CheckedAt96 p031CheckedAt112

private theorem p031CheckedAt128Size32 : audit (ShapeBank.check p031) 128 32 = true :=
  @audit_join _ 128 16 16 p031CheckedAt128 p031CheckedAt144

private theorem p031CheckedAt160Size32 : audit (ShapeBank.check p031) 160 32 = true :=
  @audit_join _ 160 16 16 p031CheckedAt160 p031CheckedAt176

private theorem p031CheckedAt192Size32 : audit (ShapeBank.check p031) 192 32 = true :=
  @audit_join _ 192 16 16 p031CheckedAt192 p031CheckedAt208

private theorem p031CheckedAt224Size32 : audit (ShapeBank.check p031) 224 32 = true :=
  @audit_join _ 224 16 16 p031CheckedAt224 p031CheckedAt240

private theorem p031CheckedAt0Size64 : audit (ShapeBank.check p031) 0 64 = true :=
  @audit_join _ 0 32 32 p031CheckedAt0Size32 p031CheckedAt32Size32

private theorem p031CheckedAt64Size64 : audit (ShapeBank.check p031) 64 64 = true :=
  @audit_join _ 64 32 32 p031CheckedAt64Size32 p031CheckedAt96Size32

private theorem p031CheckedAt128Size64 : audit (ShapeBank.check p031) 128 64 = true :=
  @audit_join _ 128 32 32 p031CheckedAt128Size32 p031CheckedAt160Size32

private theorem p031CheckedAt192Size64 : audit (ShapeBank.check p031) 192 64 = true :=
  @audit_join _ 192 32 32 p031CheckedAt192Size32 p031CheckedAt224Size32

private theorem p031CheckedAt0Size128 : audit (ShapeBank.check p031) 0 128 = true :=
  @audit_join _ 0 64 64 p031CheckedAt0Size64 p031CheckedAt64Size64

private theorem p031CheckedAt128Size128 : audit (ShapeBank.check p031) 128 128 = true :=
  @audit_join _ 128 64 64 p031CheckedAt128Size64 p031CheckedAt192Size64

private theorem p031CheckedAt0Size256 : audit (ShapeBank.check p031) 0 256 = true :=
  @audit_join _ 0 128 128 p031CheckedAt0Size128 p031CheckedAt128Size128

theorem p031Checked : ShapeBank.Valid p031 256 :=
  fun i hi => audit_at p031CheckedAt0Size256 (Nat.zero_le i) hi

end Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskReplay.ShapeTables

end
