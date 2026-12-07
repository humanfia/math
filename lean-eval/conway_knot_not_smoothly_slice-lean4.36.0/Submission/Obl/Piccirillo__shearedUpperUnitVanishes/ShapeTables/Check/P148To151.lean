-- Adapted from LOT o145, 15bdda61 at 15bdda615153, Submission/Obl/Piccirillo__shearedGridReducedLeeRank/ShapeTables/Check/P148To151.lean.
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskShapeBank
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.ShapeTables.Data.P148To151

section

namespace Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskReplay.ShapeTables

set_option maxRecDepth 65536
set_option maxHeartbeats 0

private theorem p148CheckedAt0 : audit (ShapeBank.check p148) 0 16 = true := by decide +kernel

private theorem p148CheckedAt16 : audit (ShapeBank.check p148) 16 16 = true := by decide +kernel

private theorem p148CheckedAt32 : audit (ShapeBank.check p148) 32 16 = true := by decide +kernel

private theorem p148CheckedAt48 : audit (ShapeBank.check p148) 48 16 = true := by decide +kernel

private theorem p148CheckedAt64 : audit (ShapeBank.check p148) 64 16 = true := by decide +kernel

private theorem p148CheckedAt80 : audit (ShapeBank.check p148) 80 16 = true := by decide +kernel

private theorem p148CheckedAt96 : audit (ShapeBank.check p148) 96 16 = true := by decide +kernel

private theorem p148CheckedAt112 : audit (ShapeBank.check p148) 112 16 = true := by decide +kernel

private theorem p148CheckedAt128 : audit (ShapeBank.check p148) 128 16 = true := by decide +kernel

private theorem p148CheckedAt144 : audit (ShapeBank.check p148) 144 16 = true := by decide +kernel

private theorem p148CheckedAt160 : audit (ShapeBank.check p148) 160 16 = true := by decide +kernel

private theorem p148CheckedAt176 : audit (ShapeBank.check p148) 176 16 = true := by decide +kernel

private theorem p148CheckedAt192 : audit (ShapeBank.check p148) 192 16 = true := by decide +kernel

private theorem p148CheckedAt208 : audit (ShapeBank.check p148) 208 16 = true := by decide +kernel

private theorem p148CheckedAt224 : audit (ShapeBank.check p148) 224 16 = true := by decide +kernel

private theorem p148CheckedAt240 : audit (ShapeBank.check p148) 240 16 = true := by decide +kernel

private theorem p148CheckedAt0Size32 : audit (ShapeBank.check p148) 0 32 = true :=
  @audit_join _ 0 16 16 p148CheckedAt0 p148CheckedAt16

private theorem p148CheckedAt32Size32 : audit (ShapeBank.check p148) 32 32 = true :=
  @audit_join _ 32 16 16 p148CheckedAt32 p148CheckedAt48

private theorem p148CheckedAt64Size32 : audit (ShapeBank.check p148) 64 32 = true :=
  @audit_join _ 64 16 16 p148CheckedAt64 p148CheckedAt80

private theorem p148CheckedAt96Size32 : audit (ShapeBank.check p148) 96 32 = true :=
  @audit_join _ 96 16 16 p148CheckedAt96 p148CheckedAt112

private theorem p148CheckedAt128Size32 : audit (ShapeBank.check p148) 128 32 = true :=
  @audit_join _ 128 16 16 p148CheckedAt128 p148CheckedAt144

private theorem p148CheckedAt160Size32 : audit (ShapeBank.check p148) 160 32 = true :=
  @audit_join _ 160 16 16 p148CheckedAt160 p148CheckedAt176

private theorem p148CheckedAt192Size32 : audit (ShapeBank.check p148) 192 32 = true :=
  @audit_join _ 192 16 16 p148CheckedAt192 p148CheckedAt208

private theorem p148CheckedAt224Size32 : audit (ShapeBank.check p148) 224 32 = true :=
  @audit_join _ 224 16 16 p148CheckedAt224 p148CheckedAt240

private theorem p148CheckedAt0Size64 : audit (ShapeBank.check p148) 0 64 = true :=
  @audit_join _ 0 32 32 p148CheckedAt0Size32 p148CheckedAt32Size32

private theorem p148CheckedAt64Size64 : audit (ShapeBank.check p148) 64 64 = true :=
  @audit_join _ 64 32 32 p148CheckedAt64Size32 p148CheckedAt96Size32

private theorem p148CheckedAt128Size64 : audit (ShapeBank.check p148) 128 64 = true :=
  @audit_join _ 128 32 32 p148CheckedAt128Size32 p148CheckedAt160Size32

private theorem p148CheckedAt192Size64 : audit (ShapeBank.check p148) 192 64 = true :=
  @audit_join _ 192 32 32 p148CheckedAt192Size32 p148CheckedAt224Size32

private theorem p148CheckedAt0Size128 : audit (ShapeBank.check p148) 0 128 = true :=
  @audit_join _ 0 64 64 p148CheckedAt0Size64 p148CheckedAt64Size64

private theorem p148CheckedAt128Size128 : audit (ShapeBank.check p148) 128 128 = true :=
  @audit_join _ 128 64 64 p148CheckedAt128Size64 p148CheckedAt192Size64

private theorem p148CheckedAt0Size256 : audit (ShapeBank.check p148) 0 256 = true :=
  @audit_join _ 0 128 128 p148CheckedAt0Size128 p148CheckedAt128Size128

theorem p148Checked : ShapeBank.Valid p148 256 :=
  fun i hi => audit_at p148CheckedAt0Size256 (Nat.zero_le i) hi

end Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskReplay.ShapeTables

end

section

namespace Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskReplay.ShapeTables

set_option maxRecDepth 65536
set_option maxHeartbeats 0

private theorem p149CheckedAt0 : audit (ShapeBank.check p149) 0 16 = true := by decide +kernel

private theorem p149CheckedAt16 : audit (ShapeBank.check p149) 16 16 = true := by decide +kernel

private theorem p149CheckedAt32 : audit (ShapeBank.check p149) 32 16 = true := by decide +kernel

private theorem p149CheckedAt48 : audit (ShapeBank.check p149) 48 16 = true := by decide +kernel

private theorem p149CheckedAt64 : audit (ShapeBank.check p149) 64 16 = true := by decide +kernel

private theorem p149CheckedAt80 : audit (ShapeBank.check p149) 80 16 = true := by decide +kernel

private theorem p149CheckedAt96 : audit (ShapeBank.check p149) 96 16 = true := by decide +kernel

private theorem p149CheckedAt112 : audit (ShapeBank.check p149) 112 16 = true := by decide +kernel

private theorem p149CheckedAt128 : audit (ShapeBank.check p149) 128 16 = true := by decide +kernel

private theorem p149CheckedAt144 : audit (ShapeBank.check p149) 144 16 = true := by decide +kernel

private theorem p149CheckedAt160 : audit (ShapeBank.check p149) 160 16 = true := by decide +kernel

private theorem p149CheckedAt176 : audit (ShapeBank.check p149) 176 16 = true := by decide +kernel

private theorem p149CheckedAt192 : audit (ShapeBank.check p149) 192 16 = true := by decide +kernel

private theorem p149CheckedAt208 : audit (ShapeBank.check p149) 208 16 = true := by decide +kernel

private theorem p149CheckedAt224 : audit (ShapeBank.check p149) 224 16 = true := by decide +kernel

private theorem p149CheckedAt240 : audit (ShapeBank.check p149) 240 16 = true := by decide +kernel

private theorem p149CheckedAt0Size32 : audit (ShapeBank.check p149) 0 32 = true :=
  @audit_join _ 0 16 16 p149CheckedAt0 p149CheckedAt16

private theorem p149CheckedAt32Size32 : audit (ShapeBank.check p149) 32 32 = true :=
  @audit_join _ 32 16 16 p149CheckedAt32 p149CheckedAt48

private theorem p149CheckedAt64Size32 : audit (ShapeBank.check p149) 64 32 = true :=
  @audit_join _ 64 16 16 p149CheckedAt64 p149CheckedAt80

private theorem p149CheckedAt96Size32 : audit (ShapeBank.check p149) 96 32 = true :=
  @audit_join _ 96 16 16 p149CheckedAt96 p149CheckedAt112

private theorem p149CheckedAt128Size32 : audit (ShapeBank.check p149) 128 32 = true :=
  @audit_join _ 128 16 16 p149CheckedAt128 p149CheckedAt144

private theorem p149CheckedAt160Size32 : audit (ShapeBank.check p149) 160 32 = true :=
  @audit_join _ 160 16 16 p149CheckedAt160 p149CheckedAt176

private theorem p149CheckedAt192Size32 : audit (ShapeBank.check p149) 192 32 = true :=
  @audit_join _ 192 16 16 p149CheckedAt192 p149CheckedAt208

private theorem p149CheckedAt224Size32 : audit (ShapeBank.check p149) 224 32 = true :=
  @audit_join _ 224 16 16 p149CheckedAt224 p149CheckedAt240

private theorem p149CheckedAt0Size64 : audit (ShapeBank.check p149) 0 64 = true :=
  @audit_join _ 0 32 32 p149CheckedAt0Size32 p149CheckedAt32Size32

private theorem p149CheckedAt64Size64 : audit (ShapeBank.check p149) 64 64 = true :=
  @audit_join _ 64 32 32 p149CheckedAt64Size32 p149CheckedAt96Size32

private theorem p149CheckedAt128Size64 : audit (ShapeBank.check p149) 128 64 = true :=
  @audit_join _ 128 32 32 p149CheckedAt128Size32 p149CheckedAt160Size32

private theorem p149CheckedAt192Size64 : audit (ShapeBank.check p149) 192 64 = true :=
  @audit_join _ 192 32 32 p149CheckedAt192Size32 p149CheckedAt224Size32

private theorem p149CheckedAt0Size128 : audit (ShapeBank.check p149) 0 128 = true :=
  @audit_join _ 0 64 64 p149CheckedAt0Size64 p149CheckedAt64Size64

private theorem p149CheckedAt128Size128 : audit (ShapeBank.check p149) 128 128 = true :=
  @audit_join _ 128 64 64 p149CheckedAt128Size64 p149CheckedAt192Size64

private theorem p149CheckedAt0Size256 : audit (ShapeBank.check p149) 0 256 = true :=
  @audit_join _ 0 128 128 p149CheckedAt0Size128 p149CheckedAt128Size128

theorem p149Checked : ShapeBank.Valid p149 256 :=
  fun i hi => audit_at p149CheckedAt0Size256 (Nat.zero_le i) hi

end Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskReplay.ShapeTables

end

section

namespace Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskReplay.ShapeTables

set_option maxRecDepth 65536
set_option maxHeartbeats 0

private theorem p150CheckedAt0 : audit (ShapeBank.check p150) 0 16 = true := by decide +kernel

private theorem p150CheckedAt16 : audit (ShapeBank.check p150) 16 16 = true := by decide +kernel

private theorem p150CheckedAt32 : audit (ShapeBank.check p150) 32 16 = true := by decide +kernel

private theorem p150CheckedAt48 : audit (ShapeBank.check p150) 48 16 = true := by decide +kernel

private theorem p150CheckedAt64 : audit (ShapeBank.check p150) 64 16 = true := by decide +kernel

private theorem p150CheckedAt80 : audit (ShapeBank.check p150) 80 16 = true := by decide +kernel

private theorem p150CheckedAt96 : audit (ShapeBank.check p150) 96 16 = true := by decide +kernel

private theorem p150CheckedAt112 : audit (ShapeBank.check p150) 112 16 = true := by decide +kernel

private theorem p150CheckedAt128 : audit (ShapeBank.check p150) 128 16 = true := by decide +kernel

private theorem p150CheckedAt144 : audit (ShapeBank.check p150) 144 16 = true := by decide +kernel

private theorem p150CheckedAt160 : audit (ShapeBank.check p150) 160 16 = true := by decide +kernel

private theorem p150CheckedAt176 : audit (ShapeBank.check p150) 176 16 = true := by decide +kernel

private theorem p150CheckedAt192 : audit (ShapeBank.check p150) 192 16 = true := by decide +kernel

private theorem p150CheckedAt208 : audit (ShapeBank.check p150) 208 16 = true := by decide +kernel

private theorem p150CheckedAt224 : audit (ShapeBank.check p150) 224 16 = true := by decide +kernel

private theorem p150CheckedAt240 : audit (ShapeBank.check p150) 240 16 = true := by decide +kernel

private theorem p150CheckedAt0Size32 : audit (ShapeBank.check p150) 0 32 = true :=
  @audit_join _ 0 16 16 p150CheckedAt0 p150CheckedAt16

private theorem p150CheckedAt32Size32 : audit (ShapeBank.check p150) 32 32 = true :=
  @audit_join _ 32 16 16 p150CheckedAt32 p150CheckedAt48

private theorem p150CheckedAt64Size32 : audit (ShapeBank.check p150) 64 32 = true :=
  @audit_join _ 64 16 16 p150CheckedAt64 p150CheckedAt80

private theorem p150CheckedAt96Size32 : audit (ShapeBank.check p150) 96 32 = true :=
  @audit_join _ 96 16 16 p150CheckedAt96 p150CheckedAt112

private theorem p150CheckedAt128Size32 : audit (ShapeBank.check p150) 128 32 = true :=
  @audit_join _ 128 16 16 p150CheckedAt128 p150CheckedAt144

private theorem p150CheckedAt160Size32 : audit (ShapeBank.check p150) 160 32 = true :=
  @audit_join _ 160 16 16 p150CheckedAt160 p150CheckedAt176

private theorem p150CheckedAt192Size32 : audit (ShapeBank.check p150) 192 32 = true :=
  @audit_join _ 192 16 16 p150CheckedAt192 p150CheckedAt208

private theorem p150CheckedAt224Size32 : audit (ShapeBank.check p150) 224 32 = true :=
  @audit_join _ 224 16 16 p150CheckedAt224 p150CheckedAt240

private theorem p150CheckedAt0Size64 : audit (ShapeBank.check p150) 0 64 = true :=
  @audit_join _ 0 32 32 p150CheckedAt0Size32 p150CheckedAt32Size32

private theorem p150CheckedAt64Size64 : audit (ShapeBank.check p150) 64 64 = true :=
  @audit_join _ 64 32 32 p150CheckedAt64Size32 p150CheckedAt96Size32

private theorem p150CheckedAt128Size64 : audit (ShapeBank.check p150) 128 64 = true :=
  @audit_join _ 128 32 32 p150CheckedAt128Size32 p150CheckedAt160Size32

private theorem p150CheckedAt192Size64 : audit (ShapeBank.check p150) 192 64 = true :=
  @audit_join _ 192 32 32 p150CheckedAt192Size32 p150CheckedAt224Size32

private theorem p150CheckedAt0Size128 : audit (ShapeBank.check p150) 0 128 = true :=
  @audit_join _ 0 64 64 p150CheckedAt0Size64 p150CheckedAt64Size64

private theorem p150CheckedAt128Size128 : audit (ShapeBank.check p150) 128 128 = true :=
  @audit_join _ 128 64 64 p150CheckedAt128Size64 p150CheckedAt192Size64

private theorem p150CheckedAt0Size256 : audit (ShapeBank.check p150) 0 256 = true :=
  @audit_join _ 0 128 128 p150CheckedAt0Size128 p150CheckedAt128Size128

theorem p150Checked : ShapeBank.Valid p150 256 :=
  fun i hi => audit_at p150CheckedAt0Size256 (Nat.zero_le i) hi

end Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskReplay.ShapeTables

end

section

namespace Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskReplay.ShapeTables

set_option maxRecDepth 65536
set_option maxHeartbeats 0

private theorem p151CheckedAt0 : audit (ShapeBank.check p151) 0 16 = true := by decide +kernel

private theorem p151CheckedAt16 : audit (ShapeBank.check p151) 16 16 = true := by decide +kernel

private theorem p151CheckedAt32 : audit (ShapeBank.check p151) 32 16 = true := by decide +kernel

private theorem p151CheckedAt48 : audit (ShapeBank.check p151) 48 16 = true := by decide +kernel

private theorem p151CheckedAt64 : audit (ShapeBank.check p151) 64 16 = true := by decide +kernel

private theorem p151CheckedAt80 : audit (ShapeBank.check p151) 80 16 = true := by decide +kernel

private theorem p151CheckedAt96 : audit (ShapeBank.check p151) 96 16 = true := by decide +kernel

private theorem p151CheckedAt112 : audit (ShapeBank.check p151) 112 16 = true := by decide +kernel

private theorem p151CheckedAt128 : audit (ShapeBank.check p151) 128 16 = true := by decide +kernel

private theorem p151CheckedAt144 : audit (ShapeBank.check p151) 144 16 = true := by decide +kernel

private theorem p151CheckedAt160 : audit (ShapeBank.check p151) 160 16 = true := by decide +kernel

private theorem p151CheckedAt176 : audit (ShapeBank.check p151) 176 16 = true := by decide +kernel

private theorem p151CheckedAt192 : audit (ShapeBank.check p151) 192 16 = true := by decide +kernel

private theorem p151CheckedAt208 : audit (ShapeBank.check p151) 208 16 = true := by decide +kernel

private theorem p151CheckedAt224 : audit (ShapeBank.check p151) 224 16 = true := by decide +kernel

private theorem p151CheckedAt240 : audit (ShapeBank.check p151) 240 16 = true := by decide +kernel

private theorem p151CheckedAt0Size32 : audit (ShapeBank.check p151) 0 32 = true :=
  @audit_join _ 0 16 16 p151CheckedAt0 p151CheckedAt16

private theorem p151CheckedAt32Size32 : audit (ShapeBank.check p151) 32 32 = true :=
  @audit_join _ 32 16 16 p151CheckedAt32 p151CheckedAt48

private theorem p151CheckedAt64Size32 : audit (ShapeBank.check p151) 64 32 = true :=
  @audit_join _ 64 16 16 p151CheckedAt64 p151CheckedAt80

private theorem p151CheckedAt96Size32 : audit (ShapeBank.check p151) 96 32 = true :=
  @audit_join _ 96 16 16 p151CheckedAt96 p151CheckedAt112

private theorem p151CheckedAt128Size32 : audit (ShapeBank.check p151) 128 32 = true :=
  @audit_join _ 128 16 16 p151CheckedAt128 p151CheckedAt144

private theorem p151CheckedAt160Size32 : audit (ShapeBank.check p151) 160 32 = true :=
  @audit_join _ 160 16 16 p151CheckedAt160 p151CheckedAt176

private theorem p151CheckedAt192Size32 : audit (ShapeBank.check p151) 192 32 = true :=
  @audit_join _ 192 16 16 p151CheckedAt192 p151CheckedAt208

private theorem p151CheckedAt224Size32 : audit (ShapeBank.check p151) 224 32 = true :=
  @audit_join _ 224 16 16 p151CheckedAt224 p151CheckedAt240

private theorem p151CheckedAt0Size64 : audit (ShapeBank.check p151) 0 64 = true :=
  @audit_join _ 0 32 32 p151CheckedAt0Size32 p151CheckedAt32Size32

private theorem p151CheckedAt64Size64 : audit (ShapeBank.check p151) 64 64 = true :=
  @audit_join _ 64 32 32 p151CheckedAt64Size32 p151CheckedAt96Size32

private theorem p151CheckedAt128Size64 : audit (ShapeBank.check p151) 128 64 = true :=
  @audit_join _ 128 32 32 p151CheckedAt128Size32 p151CheckedAt160Size32

private theorem p151CheckedAt192Size64 : audit (ShapeBank.check p151) 192 64 = true :=
  @audit_join _ 192 32 32 p151CheckedAt192Size32 p151CheckedAt224Size32

private theorem p151CheckedAt0Size128 : audit (ShapeBank.check p151) 0 128 = true :=
  @audit_join _ 0 64 64 p151CheckedAt0Size64 p151CheckedAt64Size64

private theorem p151CheckedAt128Size128 : audit (ShapeBank.check p151) 128 128 = true :=
  @audit_join _ 128 64 64 p151CheckedAt128Size64 p151CheckedAt192Size64

private theorem p151CheckedAt0Size256 : audit (ShapeBank.check p151) 0 256 = true :=
  @audit_join _ 0 128 128 p151CheckedAt0Size128 p151CheckedAt128Size128

theorem p151Checked : ShapeBank.Valid p151 256 :=
  fun i hi => audit_at p151CheckedAt0Size256 (Nat.zero_le i) hi

end Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskReplay.ShapeTables

end
