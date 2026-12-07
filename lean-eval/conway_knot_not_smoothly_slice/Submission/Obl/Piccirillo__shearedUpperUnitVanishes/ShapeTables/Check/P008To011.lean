-- Adapted from LOT o145, 15bdda61 at 15bdda615153, Submission/Obl/Piccirillo__shearedGridReducedLeeRank/ShapeTables/Check/P008To011.lean.
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskShapeBank
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.ShapeTables.Data.P008To011

section

namespace Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskReplay.ShapeTables

set_option maxRecDepth 65536
set_option maxHeartbeats 0

private theorem p008CheckedAt0 : audit (ShapeBank.check p008) 0 16 = true := by decide +kernel

private theorem p008CheckedAt16 : audit (ShapeBank.check p008) 16 16 = true := by decide +kernel

private theorem p008CheckedAt32 : audit (ShapeBank.check p008) 32 16 = true := by decide +kernel

private theorem p008CheckedAt48 : audit (ShapeBank.check p008) 48 16 = true := by decide +kernel

private theorem p008CheckedAt64 : audit (ShapeBank.check p008) 64 16 = true := by decide +kernel

private theorem p008CheckedAt80 : audit (ShapeBank.check p008) 80 16 = true := by decide +kernel

private theorem p008CheckedAt96 : audit (ShapeBank.check p008) 96 16 = true := by decide +kernel

private theorem p008CheckedAt112 : audit (ShapeBank.check p008) 112 16 = true := by decide +kernel

private theorem p008CheckedAt128 : audit (ShapeBank.check p008) 128 16 = true := by decide +kernel

private theorem p008CheckedAt144 : audit (ShapeBank.check p008) 144 16 = true := by decide +kernel

private theorem p008CheckedAt160 : audit (ShapeBank.check p008) 160 16 = true := by decide +kernel

private theorem p008CheckedAt176 : audit (ShapeBank.check p008) 176 16 = true := by decide +kernel

private theorem p008CheckedAt192 : audit (ShapeBank.check p008) 192 16 = true := by decide +kernel

private theorem p008CheckedAt208 : audit (ShapeBank.check p008) 208 16 = true := by decide +kernel

private theorem p008CheckedAt224 : audit (ShapeBank.check p008) 224 16 = true := by decide +kernel

private theorem p008CheckedAt240 : audit (ShapeBank.check p008) 240 16 = true := by decide +kernel

private theorem p008CheckedAt0Size32 : audit (ShapeBank.check p008) 0 32 = true :=
  @audit_join _ 0 16 16 p008CheckedAt0 p008CheckedAt16

private theorem p008CheckedAt32Size32 : audit (ShapeBank.check p008) 32 32 = true :=
  @audit_join _ 32 16 16 p008CheckedAt32 p008CheckedAt48

private theorem p008CheckedAt64Size32 : audit (ShapeBank.check p008) 64 32 = true :=
  @audit_join _ 64 16 16 p008CheckedAt64 p008CheckedAt80

private theorem p008CheckedAt96Size32 : audit (ShapeBank.check p008) 96 32 = true :=
  @audit_join _ 96 16 16 p008CheckedAt96 p008CheckedAt112

private theorem p008CheckedAt128Size32 : audit (ShapeBank.check p008) 128 32 = true :=
  @audit_join _ 128 16 16 p008CheckedAt128 p008CheckedAt144

private theorem p008CheckedAt160Size32 : audit (ShapeBank.check p008) 160 32 = true :=
  @audit_join _ 160 16 16 p008CheckedAt160 p008CheckedAt176

private theorem p008CheckedAt192Size32 : audit (ShapeBank.check p008) 192 32 = true :=
  @audit_join _ 192 16 16 p008CheckedAt192 p008CheckedAt208

private theorem p008CheckedAt224Size32 : audit (ShapeBank.check p008) 224 32 = true :=
  @audit_join _ 224 16 16 p008CheckedAt224 p008CheckedAt240

private theorem p008CheckedAt0Size64 : audit (ShapeBank.check p008) 0 64 = true :=
  @audit_join _ 0 32 32 p008CheckedAt0Size32 p008CheckedAt32Size32

private theorem p008CheckedAt64Size64 : audit (ShapeBank.check p008) 64 64 = true :=
  @audit_join _ 64 32 32 p008CheckedAt64Size32 p008CheckedAt96Size32

private theorem p008CheckedAt128Size64 : audit (ShapeBank.check p008) 128 64 = true :=
  @audit_join _ 128 32 32 p008CheckedAt128Size32 p008CheckedAt160Size32

private theorem p008CheckedAt192Size64 : audit (ShapeBank.check p008) 192 64 = true :=
  @audit_join _ 192 32 32 p008CheckedAt192Size32 p008CheckedAt224Size32

private theorem p008CheckedAt0Size128 : audit (ShapeBank.check p008) 0 128 = true :=
  @audit_join _ 0 64 64 p008CheckedAt0Size64 p008CheckedAt64Size64

private theorem p008CheckedAt128Size128 : audit (ShapeBank.check p008) 128 128 = true :=
  @audit_join _ 128 64 64 p008CheckedAt128Size64 p008CheckedAt192Size64

private theorem p008CheckedAt0Size256 : audit (ShapeBank.check p008) 0 256 = true :=
  @audit_join _ 0 128 128 p008CheckedAt0Size128 p008CheckedAt128Size128

theorem p008Checked : ShapeBank.Valid p008 256 :=
  fun i hi => audit_at p008CheckedAt0Size256 (Nat.zero_le i) hi

end Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskReplay.ShapeTables

end

section

namespace Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskReplay.ShapeTables

set_option maxRecDepth 65536
set_option maxHeartbeats 0

private theorem p009CheckedAt0 : audit (ShapeBank.check p009) 0 16 = true := by decide +kernel

private theorem p009CheckedAt16 : audit (ShapeBank.check p009) 16 16 = true := by decide +kernel

private theorem p009CheckedAt32 : audit (ShapeBank.check p009) 32 16 = true := by decide +kernel

private theorem p009CheckedAt48 : audit (ShapeBank.check p009) 48 16 = true := by decide +kernel

private theorem p009CheckedAt64 : audit (ShapeBank.check p009) 64 16 = true := by decide +kernel

private theorem p009CheckedAt80 : audit (ShapeBank.check p009) 80 16 = true := by decide +kernel

private theorem p009CheckedAt96 : audit (ShapeBank.check p009) 96 16 = true := by decide +kernel

private theorem p009CheckedAt112 : audit (ShapeBank.check p009) 112 16 = true := by decide +kernel

private theorem p009CheckedAt128 : audit (ShapeBank.check p009) 128 16 = true := by decide +kernel

private theorem p009CheckedAt144 : audit (ShapeBank.check p009) 144 16 = true := by decide +kernel

private theorem p009CheckedAt160 : audit (ShapeBank.check p009) 160 16 = true := by decide +kernel

private theorem p009CheckedAt176 : audit (ShapeBank.check p009) 176 16 = true := by decide +kernel

private theorem p009CheckedAt192 : audit (ShapeBank.check p009) 192 16 = true := by decide +kernel

private theorem p009CheckedAt208 : audit (ShapeBank.check p009) 208 16 = true := by decide +kernel

private theorem p009CheckedAt224 : audit (ShapeBank.check p009) 224 16 = true := by decide +kernel

private theorem p009CheckedAt240 : audit (ShapeBank.check p009) 240 16 = true := by decide +kernel

private theorem p009CheckedAt0Size32 : audit (ShapeBank.check p009) 0 32 = true :=
  @audit_join _ 0 16 16 p009CheckedAt0 p009CheckedAt16

private theorem p009CheckedAt32Size32 : audit (ShapeBank.check p009) 32 32 = true :=
  @audit_join _ 32 16 16 p009CheckedAt32 p009CheckedAt48

private theorem p009CheckedAt64Size32 : audit (ShapeBank.check p009) 64 32 = true :=
  @audit_join _ 64 16 16 p009CheckedAt64 p009CheckedAt80

private theorem p009CheckedAt96Size32 : audit (ShapeBank.check p009) 96 32 = true :=
  @audit_join _ 96 16 16 p009CheckedAt96 p009CheckedAt112

private theorem p009CheckedAt128Size32 : audit (ShapeBank.check p009) 128 32 = true :=
  @audit_join _ 128 16 16 p009CheckedAt128 p009CheckedAt144

private theorem p009CheckedAt160Size32 : audit (ShapeBank.check p009) 160 32 = true :=
  @audit_join _ 160 16 16 p009CheckedAt160 p009CheckedAt176

private theorem p009CheckedAt192Size32 : audit (ShapeBank.check p009) 192 32 = true :=
  @audit_join _ 192 16 16 p009CheckedAt192 p009CheckedAt208

private theorem p009CheckedAt224Size32 : audit (ShapeBank.check p009) 224 32 = true :=
  @audit_join _ 224 16 16 p009CheckedAt224 p009CheckedAt240

private theorem p009CheckedAt0Size64 : audit (ShapeBank.check p009) 0 64 = true :=
  @audit_join _ 0 32 32 p009CheckedAt0Size32 p009CheckedAt32Size32

private theorem p009CheckedAt64Size64 : audit (ShapeBank.check p009) 64 64 = true :=
  @audit_join _ 64 32 32 p009CheckedAt64Size32 p009CheckedAt96Size32

private theorem p009CheckedAt128Size64 : audit (ShapeBank.check p009) 128 64 = true :=
  @audit_join _ 128 32 32 p009CheckedAt128Size32 p009CheckedAt160Size32

private theorem p009CheckedAt192Size64 : audit (ShapeBank.check p009) 192 64 = true :=
  @audit_join _ 192 32 32 p009CheckedAt192Size32 p009CheckedAt224Size32

private theorem p009CheckedAt0Size128 : audit (ShapeBank.check p009) 0 128 = true :=
  @audit_join _ 0 64 64 p009CheckedAt0Size64 p009CheckedAt64Size64

private theorem p009CheckedAt128Size128 : audit (ShapeBank.check p009) 128 128 = true :=
  @audit_join _ 128 64 64 p009CheckedAt128Size64 p009CheckedAt192Size64

private theorem p009CheckedAt0Size256 : audit (ShapeBank.check p009) 0 256 = true :=
  @audit_join _ 0 128 128 p009CheckedAt0Size128 p009CheckedAt128Size128

theorem p009Checked : ShapeBank.Valid p009 256 :=
  fun i hi => audit_at p009CheckedAt0Size256 (Nat.zero_le i) hi

end Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskReplay.ShapeTables

end

section

namespace Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskReplay.ShapeTables

set_option maxRecDepth 65536
set_option maxHeartbeats 0

private theorem p010CheckedAt0 : audit (ShapeBank.check p010) 0 16 = true := by decide +kernel

private theorem p010CheckedAt16 : audit (ShapeBank.check p010) 16 16 = true := by decide +kernel

private theorem p010CheckedAt32 : audit (ShapeBank.check p010) 32 16 = true := by decide +kernel

private theorem p010CheckedAt48 : audit (ShapeBank.check p010) 48 16 = true := by decide +kernel

private theorem p010CheckedAt64 : audit (ShapeBank.check p010) 64 16 = true := by decide +kernel

private theorem p010CheckedAt80 : audit (ShapeBank.check p010) 80 16 = true := by decide +kernel

private theorem p010CheckedAt96 : audit (ShapeBank.check p010) 96 16 = true := by decide +kernel

private theorem p010CheckedAt112 : audit (ShapeBank.check p010) 112 16 = true := by decide +kernel

private theorem p010CheckedAt128 : audit (ShapeBank.check p010) 128 16 = true := by decide +kernel

private theorem p010CheckedAt144 : audit (ShapeBank.check p010) 144 16 = true := by decide +kernel

private theorem p010CheckedAt160 : audit (ShapeBank.check p010) 160 16 = true := by decide +kernel

private theorem p010CheckedAt176 : audit (ShapeBank.check p010) 176 16 = true := by decide +kernel

private theorem p010CheckedAt192 : audit (ShapeBank.check p010) 192 16 = true := by decide +kernel

private theorem p010CheckedAt208 : audit (ShapeBank.check p010) 208 16 = true := by decide +kernel

private theorem p010CheckedAt224 : audit (ShapeBank.check p010) 224 16 = true := by decide +kernel

private theorem p010CheckedAt240 : audit (ShapeBank.check p010) 240 16 = true := by decide +kernel

private theorem p010CheckedAt0Size32 : audit (ShapeBank.check p010) 0 32 = true :=
  @audit_join _ 0 16 16 p010CheckedAt0 p010CheckedAt16

private theorem p010CheckedAt32Size32 : audit (ShapeBank.check p010) 32 32 = true :=
  @audit_join _ 32 16 16 p010CheckedAt32 p010CheckedAt48

private theorem p010CheckedAt64Size32 : audit (ShapeBank.check p010) 64 32 = true :=
  @audit_join _ 64 16 16 p010CheckedAt64 p010CheckedAt80

private theorem p010CheckedAt96Size32 : audit (ShapeBank.check p010) 96 32 = true :=
  @audit_join _ 96 16 16 p010CheckedAt96 p010CheckedAt112

private theorem p010CheckedAt128Size32 : audit (ShapeBank.check p010) 128 32 = true :=
  @audit_join _ 128 16 16 p010CheckedAt128 p010CheckedAt144

private theorem p010CheckedAt160Size32 : audit (ShapeBank.check p010) 160 32 = true :=
  @audit_join _ 160 16 16 p010CheckedAt160 p010CheckedAt176

private theorem p010CheckedAt192Size32 : audit (ShapeBank.check p010) 192 32 = true :=
  @audit_join _ 192 16 16 p010CheckedAt192 p010CheckedAt208

private theorem p010CheckedAt224Size32 : audit (ShapeBank.check p010) 224 32 = true :=
  @audit_join _ 224 16 16 p010CheckedAt224 p010CheckedAt240

private theorem p010CheckedAt0Size64 : audit (ShapeBank.check p010) 0 64 = true :=
  @audit_join _ 0 32 32 p010CheckedAt0Size32 p010CheckedAt32Size32

private theorem p010CheckedAt64Size64 : audit (ShapeBank.check p010) 64 64 = true :=
  @audit_join _ 64 32 32 p010CheckedAt64Size32 p010CheckedAt96Size32

private theorem p010CheckedAt128Size64 : audit (ShapeBank.check p010) 128 64 = true :=
  @audit_join _ 128 32 32 p010CheckedAt128Size32 p010CheckedAt160Size32

private theorem p010CheckedAt192Size64 : audit (ShapeBank.check p010) 192 64 = true :=
  @audit_join _ 192 32 32 p010CheckedAt192Size32 p010CheckedAt224Size32

private theorem p010CheckedAt0Size128 : audit (ShapeBank.check p010) 0 128 = true :=
  @audit_join _ 0 64 64 p010CheckedAt0Size64 p010CheckedAt64Size64

private theorem p010CheckedAt128Size128 : audit (ShapeBank.check p010) 128 128 = true :=
  @audit_join _ 128 64 64 p010CheckedAt128Size64 p010CheckedAt192Size64

private theorem p010CheckedAt0Size256 : audit (ShapeBank.check p010) 0 256 = true :=
  @audit_join _ 0 128 128 p010CheckedAt0Size128 p010CheckedAt128Size128

theorem p010Checked : ShapeBank.Valid p010 256 :=
  fun i hi => audit_at p010CheckedAt0Size256 (Nat.zero_le i) hi

end Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskReplay.ShapeTables

end

section

namespace Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskReplay.ShapeTables

set_option maxRecDepth 65536
set_option maxHeartbeats 0

private theorem p011CheckedAt0 : audit (ShapeBank.check p011) 0 16 = true := by decide +kernel

private theorem p011CheckedAt16 : audit (ShapeBank.check p011) 16 16 = true := by decide +kernel

private theorem p011CheckedAt32 : audit (ShapeBank.check p011) 32 16 = true := by decide +kernel

private theorem p011CheckedAt48 : audit (ShapeBank.check p011) 48 16 = true := by decide +kernel

private theorem p011CheckedAt64 : audit (ShapeBank.check p011) 64 16 = true := by decide +kernel

private theorem p011CheckedAt80 : audit (ShapeBank.check p011) 80 16 = true := by decide +kernel

private theorem p011CheckedAt96 : audit (ShapeBank.check p011) 96 16 = true := by decide +kernel

private theorem p011CheckedAt112 : audit (ShapeBank.check p011) 112 16 = true := by decide +kernel

private theorem p011CheckedAt128 : audit (ShapeBank.check p011) 128 16 = true := by decide +kernel

private theorem p011CheckedAt144 : audit (ShapeBank.check p011) 144 16 = true := by decide +kernel

private theorem p011CheckedAt160 : audit (ShapeBank.check p011) 160 16 = true := by decide +kernel

private theorem p011CheckedAt176 : audit (ShapeBank.check p011) 176 16 = true := by decide +kernel

private theorem p011CheckedAt192 : audit (ShapeBank.check p011) 192 16 = true := by decide +kernel

private theorem p011CheckedAt208 : audit (ShapeBank.check p011) 208 16 = true := by decide +kernel

private theorem p011CheckedAt224 : audit (ShapeBank.check p011) 224 16 = true := by decide +kernel

private theorem p011CheckedAt240 : audit (ShapeBank.check p011) 240 16 = true := by decide +kernel

private theorem p011CheckedAt0Size32 : audit (ShapeBank.check p011) 0 32 = true :=
  @audit_join _ 0 16 16 p011CheckedAt0 p011CheckedAt16

private theorem p011CheckedAt32Size32 : audit (ShapeBank.check p011) 32 32 = true :=
  @audit_join _ 32 16 16 p011CheckedAt32 p011CheckedAt48

private theorem p011CheckedAt64Size32 : audit (ShapeBank.check p011) 64 32 = true :=
  @audit_join _ 64 16 16 p011CheckedAt64 p011CheckedAt80

private theorem p011CheckedAt96Size32 : audit (ShapeBank.check p011) 96 32 = true :=
  @audit_join _ 96 16 16 p011CheckedAt96 p011CheckedAt112

private theorem p011CheckedAt128Size32 : audit (ShapeBank.check p011) 128 32 = true :=
  @audit_join _ 128 16 16 p011CheckedAt128 p011CheckedAt144

private theorem p011CheckedAt160Size32 : audit (ShapeBank.check p011) 160 32 = true :=
  @audit_join _ 160 16 16 p011CheckedAt160 p011CheckedAt176

private theorem p011CheckedAt192Size32 : audit (ShapeBank.check p011) 192 32 = true :=
  @audit_join _ 192 16 16 p011CheckedAt192 p011CheckedAt208

private theorem p011CheckedAt224Size32 : audit (ShapeBank.check p011) 224 32 = true :=
  @audit_join _ 224 16 16 p011CheckedAt224 p011CheckedAt240

private theorem p011CheckedAt0Size64 : audit (ShapeBank.check p011) 0 64 = true :=
  @audit_join _ 0 32 32 p011CheckedAt0Size32 p011CheckedAt32Size32

private theorem p011CheckedAt64Size64 : audit (ShapeBank.check p011) 64 64 = true :=
  @audit_join _ 64 32 32 p011CheckedAt64Size32 p011CheckedAt96Size32

private theorem p011CheckedAt128Size64 : audit (ShapeBank.check p011) 128 64 = true :=
  @audit_join _ 128 32 32 p011CheckedAt128Size32 p011CheckedAt160Size32

private theorem p011CheckedAt192Size64 : audit (ShapeBank.check p011) 192 64 = true :=
  @audit_join _ 192 32 32 p011CheckedAt192Size32 p011CheckedAt224Size32

private theorem p011CheckedAt0Size128 : audit (ShapeBank.check p011) 0 128 = true :=
  @audit_join _ 0 64 64 p011CheckedAt0Size64 p011CheckedAt64Size64

private theorem p011CheckedAt128Size128 : audit (ShapeBank.check p011) 128 128 = true :=
  @audit_join _ 128 64 64 p011CheckedAt128Size64 p011CheckedAt192Size64

private theorem p011CheckedAt0Size256 : audit (ShapeBank.check p011) 0 256 = true :=
  @audit_join _ 0 128 128 p011CheckedAt0Size128 p011CheckedAt128Size128

theorem p011Checked : ShapeBank.Valid p011 256 :=
  fun i hi => audit_at p011CheckedAt0Size256 (Nat.zero_le i) hi

end Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskReplay.ShapeTables

end
